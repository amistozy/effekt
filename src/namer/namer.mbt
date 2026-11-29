// The namer: resolves all names in a module and creates the corresponding
// symbols.
//
// Mirrors `effekt/namer/Namer.scala`. Upstream keeps the current `Scoping`,
// the stack of parent definitions and the hole counter in dynamically scoped
// variables on `Context`; in this port they are fields of the `Namer` struct,
// which is threaded through the traversal. All side tables are keyed by the
// `uid` of the tree node (upstream keys them by object identity).
//
// This phase does *not* infer effects or captures: those are the job of the
// typer. It only resolves names, creates symbols and maintains scopes.

///|
/// The result of running the namer on one module.
pub(all) struct ResolvedModule {
  /// The resolved module symbol: its exports and includes.
  module : Module
  /// The tree the module was resolved from.
  tree : @source.ModuleDecl
  /// The holes (`???`) of the module, in the order they were resolved.
  holes : Array[Sym]
}

///|
/// Resolves all names in `module`, writes symbols into `context`, and returns
/// the resolved module together with the resolved tree.
///
/// `deps` maps the include paths of the module (as written in `include "..."`)
/// to the modules they refer to. A dependency is imported fully qualified
/// (`foo::bar::baz`), under its last segment (`baz`) and opened, exactly like
/// upstream's `importDependency`. Includes that are not in `deps` are reported
/// as errors; a module without includes can be resolved with an empty map.
pub fn resolve_module(
  module : @source.ModuleDecl,
  context : @source.Context,
  deps : Map[String, ResolvedModule],
) -> ResolvedModule raise EffektError {
  context.set_phase("namer")
  let mod = Module(module.path, module.span)
  let namer = Namer(context, mod, deps)
  namer.resolve_toplevel(module)
  mod.exports = namer.scoping.exports()
  mod.defaults = namer.own_defaults
  { module: mod, tree: module, holes: namer.holes, }
}

///|
/// Resolves all names in `module` and publishes the resolved module symbol in
/// `context` (see `Context::resolved_module`). This is the entry point for
/// drivers that only need the annotations on the tree; use `resolve_module`
/// when you also need the exports, includes or holes.
pub fn resolve(
  module : @source.ModuleDecl,
  context : @source.Context,
) -> Unit raise EffektError {
  let resolved = resolve_module(module, context, Map([]))
  context.set_resolved_module(resolved.module)
}

// ---------------------------------------------------------------------------
// Namer state
// ---------------------------------------------------------------------------

///|
/// The state of one namer run.
priv struct Namer {
  context : @source.Context
  scoping : Scoping
  module : Module
  /// The namespace of the module itself, e.g. `["examples", "hello"]`. Used to
  /// resolve `<module>::foo` to `foo` (upstream: `Context.importSelfAs`).
  self_namespace : Array[String]
  /// The names imported from other modules (upstream: `Scope.imports`).
  /// Imports are deliberately kept *out* of the module's bindings: a local
  /// definition shadows an import of the same name instead of clashing with it,
  /// and a module does not re-export what it imports.
  imports : Bindings
  /// The `default::` definitions visible in this module: its own and the ones
  /// every module it imports contributes. They form a layer *below* the imports
  /// (upstream `Scope.Global.defaults`): a reference only reaches them when
  /// neither the scope chain nor the imports bind the name.
  defaults : Bindings
  /// The defaults this module *declares*, as opposed to the ones it sees. These
  /// are what its importers get (upstream `Scoping.ownDefaults`).
  own_defaults : Bindings
  /// The definitions we are currently inside, innermost last.
  /// (Upstream: `parentDefinitions`.)
  parent_definitions : Array[Def]
  /// Disambiguates hole identifiers. (Upstream: `holeCount`.)
  hole_count : Map[String, Int32]
  /// The holes of this module, for later phases (e.g. the LSP).
  holes : Array[Sym]
  /// Already resolved modules, by include path.
  deps : Map[String, ResolvedModule]
  /// The include paths that have already been imported. A module may be
  /// included more than once (the driver prepends the implicit prelude include,
  /// so `import effekt` shows up twice); importing is idempotent, but we only
  /// merge a dependency's exports once.
  imported : Array[String]
}

///|
fn Namer::Namer(
  context : @source.Context,
  module : Module,
  deps : Map[String, ResolvedModule],
) -> Namer {
  // The toplevel scope is the namespace of the module, e.g. `examples::hello`.
  let namespace = module.name.path + [module.name.name]
  {
    context,
    scoping: @symbols.toplevel(namespace),
    module,
    self_namespace: namespace,
    // The builtins are the imports of every module (upstream
    // `Scoping.toplevel` puts the prelude into the global scope's imports), so
    // they are found by every lookup but a definition of the same name shadows
    // them.
    imports: @symbols.root_bindings(),
    defaults: Bindings::empty(),
    own_defaults: Bindings::empty(),
    parent_definitions: [],
    hole_count: Map([]),
    holes: [],
    deps,
    imported: [],
  }
}

// ---------------------------------------------------------------------------
// Scoping
//
// `src/symbols/scope.mbt` provides the scope stack, but its `scoped`,
// `scopedWithName` and `namespace` take non-raising closures. Since resolving
// a module can fail, we re-implement the three combinators here on top of the
// public `Scoping`/`Scope`/`Bindings` API.
// ---------------------------------------------------------------------------

///|
fn[T] Namer::in_local_scope(
  self : Namer,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  let before = self.scoping.scope
  self.scoping.scope = @symbols.Scope::Local(None, Bindings::empty(), before, [])
  // `defer` restores the scope on the error path as well, so an abort in the
  // middle of a definition cannot leave the namer in a nested scope. The terms
  // whose scope ends are read off the scope that is current *now*: a nested
  // scope has already recorded its own ended terms in it (`Scope.withEnded`).
  defer {
    self.scoping.scope = before.with_ended(
      @symbols.ended_by(self.scoping.scope),
    )
  }
  f()
}

///|
fn[T] Namer::in_named_scope(
  self : Namer,
  name : String,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  let before = self.scoping.scope
  self.scoping.scope = @symbols.Scope::Local(
    Some(name),
    Bindings::empty(),
    before,
    [],
  )
  defer {
    self.scoping.scope = before.with_ended(
      @symbols.ended_by(self.scoping.scope),
    )
  }
  f()
}

///|
/// (Re-)enters the namespace `name`, making previously defined members visible
/// again. Namespaces are shared by reference, so definitions made inside stay
/// visible to the enclosing scope.
fn[T] Namer::in_namespace(
  self : Namer,
  name : String,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  let before = self.scoping.scope
  let child = before.bindings().namespace(name)
  self.scoping.scope = @symbols.Scope::Named(name, child, before)
  defer {
    self.scoping.scope = before
  }
  f()
}

///|
fn[T] Namer::in_namespace_path(
  self : Namer,
  path : ArrayView[String],
  f : () -> T raise EffektError,
) -> T raise EffektError {
  if path.is_empty() {
    f()
  } else {
    self.in_namespace(path[0], () => self.in_namespace_path(path[1:], f))
  }
}

///|
/// Records what a call site needs from the lexical environment: the scope chain,
/// the imports and the defaults. The type checker resolves name-based implicit
/// arguments at that site, which is the one lookup that happens without an
/// `IdRef`; all three are namer state.
fn Namer::record_call_site(self : Namer, uid : Int32) -> Unit {
  self.context.assign_call_scope(uid, self.scoping.scope)
  self.context.assign_call_imports(uid, self.imports)
  self.context.assign_call_defaults(uid, self.defaults)
}

// ---------------------------------------------------------------------------
// Module
// ---------------------------------------------------------------------------

///|
fn Namer::resolve_toplevel(
  self : Namer,
  decl : ModuleDecl,
) -> Unit raise EffektError {
  // Process all includes, updating the terms and types in scope.
  let includes : Array[Module] = []
  for inc in decl.includes {
    if self.import_dependency(inc.path, inc.span) is Some(dep) {
      if !includes.any(m => m.uid == dep.uid) {
        includes.push(dep)
      }
    }
  }
  self.module.includes = includes
  self.hole_count.clear()
  // To allow mutually recursive definitions, we first only resolve the
  // declarations, not the bodies of functions.
  for d in decl.defs {
    self.preresolve(d)
  }
  for d in decl.defs {
    self.resolve_def(d)
  }
}

///|
fn Namer::import_dependency(
  self : Namer,
  path : String,
  span : Span,
) -> Module? {
  if self.deps.get(path) is Some(dep) {
    let included = dep.module
    // Importing the same module twice is a no-op (the driver prepends the
    // implicit prelude include, so `import effekt` occurs twice).
    guard !self.imported.contains(path) else { return Some(included) }
    self.imported.push(path)
    // The routes below bind `default::...` when the module's path starts with
    // (or its name is) `default`, which is reserved for default definitions.
    if included.name.path.get(0) == Some("default") ||
      included.name.name == "default" {
      self.context.warning(
        span,
        "Module `\{included.name.name}` is imported under `default`, which is reserved for default definitions.",
      )
    }
    let namespace = included.name.path + [included.name.name]
    // Fully qualified:
    //   include "foo/bar/baz" as foo::bar::baz
    self.import_as(included.exports, namespace)
    // Bind the module itself:
    //   include "foo/bar/baz" as baz
    self.import_as(included.exports, [included.name.name])
    // Open it:
    //   import baz::*
    merge_bindings(self.imports, included.exports)
    // Its defaults, by the same three routes, but into the default layer.
    self.import_defaults_as(included.defaults, namespace)
    self.import_defaults_as(included.defaults, [included.name.name])
    self.import_defaults_as(included.defaults, [])
    Some(included)
  } else {
    self.context.error(span, "Cannot find module to include: \{path}")
    None
  }
}

// ---------------------------------------------------------------------------
// Imports
//
// Upstream keeps imports in a `Bindings` of their own, next to the bindings of
// the scope. Since `Scoping` in this port merges both, we keep the imports in
// the namer and consult them whenever a lookup in the scope chain fails. This
// also means a definition shadows an import (like upstream) instead of making
// the reference ambiguous.
// ---------------------------------------------------------------------------

///|
/// Imports `bindings` under `path` (upstream: `Scoping.importAs`).
fn Namer::import_as(
  self : Namer,
  bindings : Bindings,
  path : ArrayView[String],
) -> Unit {
  let target = path.fold(init=self.imports, (ns, segment) => {
    ns.namespace(segment)
  })
  merge_bindings(target, bindings)
}

///|
/// Imports `bindings` under `path` into the default layer (upstream:
/// `Scoping.importDefaultsAs`). The defaults of an imported module are reachable
/// both by their qualified and by their bare names, so `colors::default::show`
/// and `default::show` are the same definition.
fn Namer::import_defaults_as(
  self : Namer,
  bindings : Bindings,
  path : ArrayView[String],
) -> Unit {
  let target = path.fold(init=self.defaults, (ns, segment) => {
    ns.namespace(segment)
  })
  merge_bindings(target, bindings)
}

///|
/// Deep-merges `source` into `target`. Every level is snapshotted first, so
/// that a structure which (indirectly) contains `target` does not extend the
/// traversal indefinitely.
fn merge_bindings(target : Bindings, source : Bindings) -> Unit {
  let terms = source.terms.copy()
  let types = source.types.copy()
  let captures = source.captures.copy()
  let namespaces = source.namespaces.copy()
  for name, syms in terms {
    for sym in syms {
      target.add_term(name, sym)
    }
  }
  for name, tpe in types {
    target.set_type(name, tpe)
  }
  for name, capts in captures {
    for capt in capts {
      target.add_capture(name, capt)
    }
  }
  for name, child in namespaces {
    merge_bindings(target.namespace(name), child)
  }
}

///|
/// Navigates `path` in `bindings` and selects from the bindings found.
fn[T] in_bindings(
  bindings : Bindings,
  path : ArrayView[String],
  select : (Bindings) -> T? raise EffektError,
) -> T? raise EffektError {
  if path.is_empty() {
    select(bindings)
  } else if bindings.get_namespace(path[0]) is Some(child) {
    in_bindings(child, path[1:], select)
  } else {
    None
  }
}

///|
/// The paths a reference may use to reach the module's own definitions.
///
/// A module may refer to its own definitions by qualified name,
/// `<module>::foo` (upstream: `Context.importSelfAs`). The module's bindings
/// *are* the toplevel scope, so the path without the module's namespace is
/// looked up as usual and stays up to date; a path that *is* the module
/// namespace (`set::collect` in module `set`) strips to the empty path, i.e.
/// the toplevel scope.
///
/// The path *as written* is tried first: a program is registered under its
/// file name (`examples/stdlib/buffer.effekt` is the module `buffer`), which
/// may be the name of a module it imports. Stripping `buffer::examples` to
/// `examples` would then reach the *prelude's* `examples` namespace (opened by
/// `import stringbuffer`) and report the reference as ambiguous.
fn Namer::lookup_paths(
  self : Namer,
  path : Array[String],
) -> Array[Array[String]] {
  let ns = self.self_namespace
  guard path.length() >= ns.length() else { return [path] }
  for i in 0..<ns.length() {
    guard path[i] == ns[i] else { return [path] }
  }
  let stripped = path[ns.length():].to_owned()
  if stripped.length() == path.length() {
    [path]
  } else {
    [path, stripped]
  }
}

///|
/// Looks up a unique term in the scope chain, then in the imports, then in the
/// defaults.
fn Namer::lookup_term(
  self : Namer,
  path : Array[String],
  name : String,
) -> Sym? raise EffektError {
  for p in self.lookup_paths(path) {
    if self.scoping.lookup_first_term_option(p, name) is Some(sym) {
      return Some(sym)
    }
    let imported = in_bindings(self.imports, p, bindings => {
      @symbols.unique_term(bindings.terms, name)
    })
    if imported is Some(sym) {
      return Some(sym)
    }
    let declared = in_bindings(self.defaults, p, bindings => {
      @symbols.unique_term(bindings.terms, name)
    })
    if declared is Some(sym) {
      return Some(sym)
    }
  }
  None
}

///|
fn Namer::lookup_type(
  self : Namer,
  path : Array[String],
  name : String,
) -> Sym? raise EffektError {
  for p in self.lookup_paths(path) {
    if self.scoping.lookup_type_option(p, name) is Some(sym) {
      return Some(sym)
    }
    let imported = in_bindings(self.imports, p, bindings => {
      bindings.types.get(name)
    })
    if imported is Some(sym) {
      return Some(sym)
    }
  }
  None
}

///|
/// The capture parameters `name` denotes, in the nearest scope that binds the
/// name (upstream `Scoping.lookupCapture`). A scope can hold several — the two
/// block parameters of one function type are both called `s` — and then the name
/// does not denote one of them (see `resolve_capture_id`).
fn Namer::lookup_capture(
  self : Namer,
  path : Array[String],
  name : String,
) -> Array[Sym]? raise EffektError {
  for p in self.lookup_paths(path) {
    if self.scoping.lookup_capture(p, name) is Some(capts) {
      return Some(capts)
    }
    let imported = in_bindings(self.imports, p, bindings => {
      bindings.captures.get(name)
    })
    if imported is Some(capts) {
      return Some(capts)
    }
  }
  None
}

///|
/// All symbols bound to `name` under `path`, one group per scope, then one for
/// the imports and one for the defaults (upstream `Scoping.lookupOverloaded`).
/// The groups are in decreasing priority: the type checker only falls through to
/// the next one when no candidate of the current one type checks, which is what
/// makes a default a fallback rather than an ordinary overload.
fn Namer::lookup_overloaded_at(
  self : Namer,
  path : ArrayView[String],
  name : String,
  filter : (Sym) -> Bool,
) -> Array[Array[Sym]] raise EffektError {
  let groups = self.scoping.lookup_overloaded(path, name, filter)
  let imported = in_bindings(self.imports, path, bindings => {
    bindings.terms.get(name).map(syms => syms.filter(filter))
  })
  let declared = in_bindings(self.defaults, path, bindings => {
    bindings.terms.get(name).map(syms => syms.filter(filter))
  })
  match (imported, declared) {
    (Some(imported), Some(declared)) => groups + [imported, declared]
    (Some(imported), None) => groups + [imported]
    (None, Some(declared)) => groups + [declared]
    (None, None) => groups
  }
}

///|
/// All groups of candidates for `name`, see `lookup_paths` for the order of
/// the paths tried.
fn Namer::lookup_overloaded(
  self : Namer,
  path : Array[String],
  name : String,
  filter : (Sym) -> Bool,
) -> Array[Array[Sym]] raise EffektError {
  let mut result = self.lookup_overloaded_at(path, name, filter)
  if result.all(group => group.is_empty()) {
    let paths = self.lookup_paths(path)
    if paths.length() > 1 {
      result = self.lookup_overloaded_at(paths[1], name, filter)
    }
  }
  result
}

///|
/// Operations bound to `name` under `path` (upstream: `Scoping.lookupOperation`).
fn Namer::lookup_operation(
  self : Namer,
  path : Array[String],
  name : String,
) -> Array[Array[Sym]] raise EffektError {
  self
  .lookup_overloaded(path, name, sym => sym.is_operation())
  .filter(group => !group.is_empty())
}

///|
fn Namer::path(self : Namer) -> Array[String]? {
  self.scoping.path()
}

///|
/// The name of a definition, qualified with the current namespace path.
/// Mirrors upstream's `Context.nameFor`.
fn Namer::name_for(self : Namer, id : IdDef) -> Name {
  let prefix = self.path().unwrap_or([])
  let full = prefix + id.path
  if full.is_empty() {
    Name::local(id.name)
  } else {
    Name::qualified(full, id.name)
  }
}

///|
fn Namer::require_toplevel(self : Namer, kind : String, span : Span) -> Unit {
  if self.path() is None {
    self.context.error(
      span,
      "\{kind} declarations are only allowed on the toplevel of a module or in a namespace.",
    )
  }
}

///|
fn Namer::require_not_toplevel(
  self : Namer,
  kind : String,
  span : Span,
) -> Unit {
  if self.path() is Some(_) {
    self.context.error(
      span,
      "\{kind} declarations are not allowed on the toplevel of a module or in a namespace.",
    )
  }
}

///|
/// Defines `sym` under the name of `id`, in every suffix of the path of `id`
/// (so `def a::b::f` is also visible as `b::f` and `f`), mirroring upstream's
/// `defineInPaths`.
fn Namer::define_id(
  self : Namer,
  id : IdDef,
  sym : Sym,
) -> Unit raise EffektError {
  self.define_id_at(id, sym, id.span)
}

///|
/// `define_id`, with the span of the whole definition for the diagnostics that
/// are about the definition and not about its name (upstream reports them at
/// the current focus, which is the definition).
fn Namer::define_id_at(
  self : Namer,
  id : IdDef,
  sym : Sym,
  at : Span,
) -> Unit raise EffektError {
  self.context.assign_symbol(id.uid, sym)
  let is_type = sym.is_type_symbol()
  if !is_type && id.path.get(0) == Some("default") {
    // A definition under `default::` does not live in the module's bindings but
    // in the default layer, under every suffix of its path: `default::Color::f`
    // is reachable as `default::Color::f`, `Color::f`, `default::f` and `f`.
    self.define_default(id, sym, at)
    return
  }
  for i in 0..<=id.path.length() {
    self.in_namespace_path(id.path[i:], () => {
      if is_type {
        // Upstream `Scope.define(name, sym: TypeSymbol)`: a type may not be
        // declared twice in the *same* scope, and a type parameter that hides
        // an outer type of the same name is worth a warning.
        if self.scoping.current_type_for(id.name) is Some(_) {
          self.context.error(
            id.span,
            "Type \{id.name} already defined in the current scope.",
          )
        }
        if sym is @symbols.Sym::TypeParam(_) {
          // `Namer::lookup_type` also searches the imports, like upstream's
          // `lookupTypeOption` (the builtins are imports): a type parameter
          // named `Int` shadows the builtin and has to warn
          // (`examples/neg/namer/shadowing-types`).
          if self.lookup_type([], id.name) is Some(shadowed) {
            if !shadowed.is_type_var() {
              self.context.warning(
                id.span,
                "Type parameter \{id.name} shadows outer definition of \{shadowed.name().name}.",
              )
            }
          }
        }
        self.scoping.define_type(id.name, sym)
      } else {
        self.scoping.define_term(id.name, sym)
      }
    })
  }
}

///|
/// Declares a symbol as a default (upstream: `Scoping.defineDefault`): only at
/// the top level of a module, and under every suffix of the path, so that the
/// definition is also reachable without its module and without `default::`.
fn Namer::define_default(
  self : Namer,
  id : IdDef,
  sym : Sym,
  at : Span,
) -> Unit raise EffektError {
  guard self.scoping.scope is @symbols.Scope::Global(_) else {
    // Upstream aborts *at the definition* (`Context.abort` reports first, then
    // throws), so the diagnostic has a position.
    let msg = "A default must be declared at the top level of a module."
    self.context.error(at, msg)
    raise EffektError::Fatal(msg)
  }
  let in_scope = self.defaults.terms.get(id.name).unwrap_or([])
  if @symbols.value_or_block_clash(id.name, sym, in_scope) is Some(msg) {
    self.context.error(at, msg)
    raise EffektError::Fatal(msg)
  }
  for i in 0..<=id.path.length() {
    let suffix = id.path[i:]
    suffix
    .fold(init=self.defaults, (ns, segment) => ns.namespace(segment))
    .add_term(id.name, sym)
    suffix
    .fold(init=self.own_defaults, (ns, segment) => ns.namespace(segment))
    .add_term(id.name, sym)
  }
}

///|
/// Defines a symbol for a whole definition: the symbol is attached to the
/// identifier *and* to the definition node, so later phases can look either up.
fn Namer::define_def(
  self : Namer,
  d : Def,
  id : IdDef,
  sym : Sym,
) -> Unit raise EffektError {
  if sym.is_type_symbol() &&
    (id.name == "default" || id.path.get(0) == Some("default")) {
    // `default` is reserved for default definitions; a type under it would be
    // unreachable, since the layer only ever binds terms (upstream checks this
    // in `define`).
    self.context.error(
      d.span,
      "`default` is reserved for default definitions, so a type cannot be called or declared under it.",
    )
  }
  self.define_id_at(id, sym, d.span)
  self.context.assign_symbol(d.uid, sym)
}

///|
fn Namer::bind_term(self : Namer, sym : Sym) -> Unit raise EffektError {
  let name = sym.name()
  for i in 0..<=name.path.length() {
    self.in_namespace_path(name.path[i:], () => {
      self.scoping.define_term(name.name, sym)
    })
  }
}

///|
fn Namer::bind_type(self : Namer, sym : Sym) -> Unit raise EffektError {
  let name = sym.name()
  for i in 0..<=name.path.length() {
    self.in_namespace_path(name.path[i:], () => {
      self.scoping.define_type(name.name, sym)
    })
  }
}

///|
fn Namer::bind_capture(self : Namer, sym : Sym) -> Unit {
  self.scoping.define_capture(sym.name().name, sym)
}

///|
/// Binds a tracked block parameter as a term and its capture parameter.
fn Namer::bind_block(self : Namer, sym : Sym) -> Unit raise EffektError {
  self.bind_term(sym)
  self.bind_capture(capture_of(sym))
}

///|
fn Namer::bind_values(
  self : Namer,
  params : ArrayView[Sym],
) -> Unit raise EffektError {
  for p in params {
    self.bind_term(p)
  }
}

///|
fn Namer::bind_blocks(
  self : Namer,
  params : ArrayView[Sym],
) -> Unit raise EffektError {
  for p in params {
    self.bind_block(p)
  }
}

///|
/// The symbol of a tree node we have resolved before (a definition).
fn Namer::symbol_of_node(self : Namer, uid : Int32) -> Sym raise EffektError {
  if self.context.symbol_of(uid) is Some(sym) {
    sym
  } else {
    self.context.panic("Cannot find symbol for node \{uid}")
    @symbols.Sym::wildcard()
  }
}

// ---------------------------------------------------------------------------
// Declarations (first pass)
// ---------------------------------------------------------------------------

///|
fn Namer::preresolve(self : Namer, d : Def) -> Unit raise EffektError {
  match d.kind {
    @source.ValDef(_, _, _) => ()
    @source.VarDef(_, _, _) =>
      self.require_not_toplevel("Mutable variable", d.span)
    @source.RegDef(_, _, _, _) =>
      self.require_not_toplevel("Mutable variable in a region", d.span)
    @source.NamespaceDef(id, definitions) => {
      self.require_toplevel("Namespace", d.span)
      if id.name == "default" {
        // Upstream reports this at the definition, whose span is a point: the
        // carets underline the `namespace` keyword, not the name.
        self.context.error(
          d.span.at_start(),
          "A namespace cannot be called `default`: declare a default as `def default::...`.",
        )
      }
      self.in_namespace(id.name, () => {
        for inner in definitions {
          self.preresolve(inner)
        }
      })
    }
    // Allow recursive definitions of objects.
    @source.DefDef(id, captures, _, binding) =>
      if binding.kind is @source.New(implementation) {
        let tpe = self.resolve_block_ref(implementation.interface)
        let caps = captures.map(cs => self.resolve_capture_set(cs).to_array())
        self.define_def(
          d,
          id,
          mk_def_binder(self.name_for(id), caps, Some(tpe), d.span, id.span),
        )
      }
    @source.FunDef(id, tparams, vparams, bparams, captures, annot, _) => {
      let unique = self.name_for(id)
      let caps = captures.map(cs => self.resolve_capture_set(cs).to_array())
      // We create a new scope, since resolving type params introduces them.
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        let vps = vparams.map(p => self.resolve_value_param(p, true))
        let bps = bparams.map(p => self.resolve_block_param(p))
        let ret = self.in_local_scope(() => {
          self.bind_values(vps)
          self.bind_blocks(bps)
          annot.map(t => self.resolve_effectful(t))
        })
        mk_user_function(
          unique,
          tps,
          vps,
          bps,
          caps,
          ret.map(pair => pair.0),
          ret.map(pair => pair.1),
          d.span,
          id.span,
        )
      })
      self.define_def(d, id, sym)
    }
    @source.InterfaceDef(id, tparams, _) => {
      self.require_toplevel("Interface", d.span)
      let name = self.name_for(id)
      // We do not resolve the effect operations here to allow them to refer to
      // types that are defined later in the file.
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        mk_interface(name, tps, d.span)
      })
      self.define_def(d, id, sym)
    }
    @source.TypeDef(id, tparams, tpe) => {
      self.require_toplevel("Type", d.span)
      let tps = self.in_local_scope(() => {
        tparams.map(t => self.resolve_type_param(t))
      })
      let alias = self.in_local_scope(() => {
        for t in tps {
          self.bind_type(t)
        }
        mk_type_alias(
          self.name_for(id),
          tps,
          self.resolve_value_type(tpe, false),
          d.span,
        )
      })
      self.define_def(d, id, alias)
    }
    @source.EffectDef(id, tparams, effs) => {
      self.require_toplevel("Effect", d.span)
      let tps = self.in_local_scope(() => {
        tparams.map(t => self.resolve_type_param(t))
      })
      let alias = self.in_local_scope(() => {
        for t in tps {
          self.bind_type(t)
        }
        mk_effect_alias(
          self.name_for(id),
          tps,
          self.resolve_effects(effs),
          d.span,
        )
      })
      self.define_def(d, id, alias)
    }
    @source.DataDef(id, tparams, _) => {
      self.require_toplevel("Datatype", d.span)
      // We do not resolve the constructors here to allow them to refer to types
      // that are defined later in the file.
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        mk_data_type(self.name_for(id), tps, d.span)
      })
      self.define_def(d, id, sym)
    }
    @source.RecordDef(id, tparams, _) => {
      self.require_toplevel("Record", d.span)
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        mk_record(self.name_for(id), tps, d.span)
      })
      self.define_def(d, id, sym)
    }
    @source.ExternType(id, tparams, _) => {
      self.require_toplevel("Extern type", d.span)
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        mk_extern_type(self.name_for(id), tps, d.span)
      })
      self.define_def(d, id, sym)
    }
    @source.ExternInterface(id, tparams, _) => {
      self.require_toplevel("Extern interface", d.span)
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        mk_extern_interface(self.name_for(id), tps, d.span)
      })
      self.define_def(d, id, sym)
    }
    @source.ExternDef(id, tparams, vparams, bparams, captures, ret, _) => {
      self.require_toplevel("Extern definition", d.span)
      let name = self.name_for(id)
      let capt = self.resolve_capture_set(captures).to_array()
      let sym = self.in_local_scope(() => {
        let tps = tparams.map(t => self.resolve_type_param(t))
        let vps = vparams.map(p => self.resolve_value_param(p, true))
        let bps = bparams.map(p => self.resolve_block_param(p))
        let (tpe, eff) = self.in_local_scope(() => {
          self.bind_blocks(bps)
          self.resolve_effectful(ret)
        })
        mk_extern_function(name, tps, vps, bps, tpe, eff, capt, d.span, id.span)
      })
      self.define_def(d, id, sym)
    }
    @source.ExternResource(id, tpe) => {
      self.require_toplevel("Extern resource", d.span)
      let name = self.name_for(id)
      let btpe = self.resolve_block_type(tpe, false)
      let sym = mk_extern_resource(
        name,
        btpe,
        @symbols.Sym::resource(name),
        d.span,
      )
      self.define_def(d, id, sym)
      self.bind_block(sym)
    }
    @source.ExternInclude(_, _, _) =>
      self.require_toplevel("Extern include", d.span)
  }
}

// ---------------------------------------------------------------------------
// Bodies (second pass)
// ---------------------------------------------------------------------------

///|
/// Tracks the current toplevel definition (used for hole identifiers).
fn[T] Namer::with_definition(
  self : Namer,
  d : Def,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  self.parent_definitions.push(d)
  let result = f()
  ignore(self.parent_definitions.pop())
  result
}

///|
fn Namer::resolve_def(self : Namer, d : Def) -> Unit raise EffektError {
  self.with_definition(d, () => {
    match d.kind {
      @source.ValDef(id, annot, binding) => {
        let tpe = annot.map(t => self.resolve_value_type(t, false))
        self.resolve_stmt(binding)
        self.define_def(
          d,
          id,
          mk_val_binder(self.name_for(id), tpe, d.span, id.span),
        )
      }
      // Local mutable state
      @source.VarDef(id, annot, binding) => {
        let tpe = annot.map(t => self.resolve_value_type(t, false))
        self.resolve_stmt(binding)
        let name = self.name_for(id)
        let sym = mk_var_binder(
          name,
          tpe,
          @symbols.Sym::lexical_region(name, d.span),
          d.span,
          id.span,
        )
        self.define_def(d, id, sym)
        self.bind_capture(capture_of(sym))
      }
      // Allocation into a region
      @source.RegDef(id, annot, region, binding) => {
        let tpe = annot.map(t => self.resolve_value_type(t, false))
        let reg = self.resolve_id_ref(region)
        if !reg.is_block_symbol() {
          self.context.abort(region.span, "Region needs to be a block.")
        }
        self.resolve_stmt(binding)
        self.define_def(
          d,
          id,
          mk_reg_binder(self.name_for(id), tpe, reg, d.span, id.span),
        )
      }
      // Already has been preresolved (to enable recursive definitions).
      @source.DefDef(id, captures, annot, binding) =>
        match binding.kind {
          @source.New(implementation) =>
            self.resolve_implementation(implementation)
          _ => {
            let tpe = annot.map(t => self.resolve_block_type(t, false))
            self.resolve_term(binding)
            let caps = captures.map(cs => {
              self.resolve_capture_set(cs).to_array()
            })
            self.define_def(
              d,
              id,
              mk_def_binder(self.name_for(id), caps, tpe, d.span, id.span),
            )
          }
        }
      @source.FunDef(id, _, vparams, bparams, _, _, body) => {
        self.check_implicit_value_params(vparams, Optional)
        self.check_implicit_block_params(bparams, Optional)
        let sym = self.symbol_of_node(d.uid)
        if sym.as_callable() is Some(callable) {
          self.in_named_scope(id.name, () => {
            for tp in callable.tparams {
              self.bind_type(tp)
            }
            self.bind_values(callable.vparams)
            self.bind_blocks(callable.bparams)
            self.resolve_stmt(body)
          })
        } else {
          self.context.panic("Expected the symbol of a function definition.")
        }
      }
      @source.ExternDef(id, _, vparams, bparams, _, _, bodies) => {
        self.check_implicit_value_params(vparams, Optional)
        self.check_implicit_block_params(bparams, Optional)
        let sym = self.symbol_of_node(d.uid)
        if sym.as_callable() is Some(callable) {
          self.in_named_scope(id.name, () => {
            for tp in callable.tparams {
              self.bind_type(tp)
            }
            self.bind_values(callable.vparams)
            self.bind_blocks(callable.bparams)
            for body in bodies {
              match body {
                @source.StringExternBody(_, template) =>
                  for arg in template.args {
                    self.resolve_term(arg)
                  }
                @source.EffektExternBody(_, stmt) => self.resolve_stmt(stmt)
                @source.Unsupported(_) => ()
              }
            }
          })
        } else {
          self.context.panic("Expected the symbol of an extern definition.")
        }
      }
      @source.InterfaceDef(id, _, operations) => {
        let interface = self.symbol_of_node(d.uid)
        let ops = operations.map(op => {
          self.resolve_operation(op, interface, id.name)
        })
        set_interface_operations(interface, ops)
      }
      @source.NamespaceDef(id, definitions) =>
        self.in_namespace(id.name, () => {
          for inner in definitions {
            self.resolve_def(inner)
          }
        })
      // The type itself has already been resolved, now resolve constructors.
      @source.DataDef(id, _, ctors) => {
        let data = self.symbol_of_node(d.uid)
        let constructors : Array[Sym] = []
        for c in ctors {
          let ctor = self.in_local_scope(() => {
            let name = self.name_for(c.id)
            let tps = c.tparams.map(t => self.resolve_type_param(t))
            mk_constructor(name, data_tparams(data) + tps, data, c.span)
          })
          // DataType::Constructor()
          self.in_namespace(id.name, () => {
            self.define_id(c.id, ctor)
            self.context.assign_symbol(c.uid, ctor)
          })
          set_constructor_fields(
            ctor,
            self.resolve_fields(c.params, ctor, false),
          )
          constructors.push(ctor)
        }
        // export DataType::{Constructor1, ...}
        for c in constructors {
          self.bind_term(c)
        }
        set_data_constructors(data, constructors)
      }
      // The record has been resolved as part of the preresolution step.
      @source.RecordDef(id, _, fields) => {
        let record = self.symbol_of_node(d.uid)
        let name = self.name_for(id)
        let ctor = mk_constructor(name, data_tparams(record), record, d.span)
        // We define the constructor on a copy to avoid confusion with symbols.
        self.define_id(clone_id_def(id), ctor)
        set_record_constructor(record, ctor)
        set_constructor_fields(ctor, self.resolve_fields(fields, ctor, true))
      }
      _ => ()
    }
  })
}

///|
/// Resolves the constructors' fields, mirroring upstream's `resolveFields`.
/// For data types the field symbols are only recorded (selectors are resolved
/// through the constructor), for records they are also defined as accessors.
fn Namer::resolve_fields(
  self : Namer,
  params : ArrayView[ValueParam],
  ctor : Sym,
  define_accessors : Bool,
) -> Array[Sym] raise EffektError {
  let vps = self.in_local_scope(() => {
    // Bind the type parameters
    for t in @symbols.constructor_tparams(ctor) {
      self.bind_type(t)
    }
    params.map(p => self.resolve_nonfunction_value_param(p))
  })
  let fields : Array[Sym] = []
  for i in 0..<params.length() {
    let param_tree = params[i]
    let field_id = clone_id_def(param_tree.id)
    let field = mk_field(
      self.name_for(field_id),
      vps[i],
      ctor,
      param_tree.id.span,
    )
    if define_accessors {
      self.define_id(field_id, field)
    } else {
      self.context.assign_symbol(field_id.uid, field)
    }
    fields.push(field)
  }
  fields
}

///|
fn Namer::resolve_operation(
  self : Namer,
  op : Operation,
  interface : Sym,
  interface_name : String,
) -> Sym raise EffektError {
  self.check_implicit_value_params(op.vparams, Optional)
  self.check_implicit_block_params(op.bparams, Optional)
  let name = self.name_for(op.id)
  let op_sym = self.in_named_scope(op.id.name, () => {
    // The parameters of the interface are in scope.
    for tp in interface_tparams(interface) {
      self.bind_type(tp)
    }
    let tps = op.tparams.map(t => self.resolve_type_param(t))
    let vps = op.vparams.map(p => self.resolve_value_param(p, true))
    let bps = op.bparams.map(p => self.resolve_block_param(p))
    // Bring capture names in scope that are introduced by block parameters.
    for b in bps {
      self.bind_capture(capture_of(b))
    }
    // The type parameters of an effect op are all type parameters on the
    // effect, followed by the annotated type parameters on the operation.
    let (result, effects) = self.resolve_effectful(op.ret)
    mk_operation(
      name,
      interface_tparams(interface) + tps,
      vps,
      bps,
      result,
      effects,
      interface,
      op.span,
      op.id.span,
    )
  })
  // Define in namespace ... and bind outside.
  self.in_namespace(interface_name, () => {
    self.define_id(op.id, op_sym)
    self.context.assign_symbol(op.uid, op_sym)
  })
  self.bind_term(op_sym)
  op_sym
}

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

///|
fn Namer::resolve_stmt(self : Namer, s : Stmt) -> Unit raise EffektError {
  match s.kind {
    @source.DefStmt(d, rest) => {
      // Resolve declarations but do not resolve bodies (mutual recursion), then
      // resolve bodies.
      self.preresolve(d)
      self.resolve_def(d)
      self.resolve_stmt(rest)
    }
    @source.ExprStmt(term, rest) => {
      self.resolve_term(term)
      self.resolve_stmt(rest)
    }
    @source.Return(term) => self.resolve_term(term)
    @source.BlockStmt(stmts) =>
      self.in_local_scope(() => self.resolve_stmt(stmts))
  }
}

// ---------------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------------

///|
fn Namer::resolve_term(self : Namer, t : Term) -> Unit raise EffektError {
  match t.kind {
    @source.Literal(_, _) => ()
    @source.Hole(id, template) => {
      let hole = mk_hole(Name::local(self.fresh_hole_id()), t.span)
      self.holes.push(hole)
      self.context.assign_symbol(id.uid, hole)
      self.context.assign_symbol(t.uid, hole)
      self.in_local_scope(() => {
        for arg in template.args {
          self.resolve_stmt(arg)
        }
      })
    }
    @source.Unbox(inner) => self.resolve_term(inner)
    @source.New(implementation) => self.resolve_implementation(implementation)
    @source.Match(scrutinees, clauses, default) => {
      for scrutinee in scrutinees {
        self.resolve_term(scrutinee)
      }
      for clause in clauses {
        self.resolve_clause(clause)
      }
      self.in_local_scope(() => {
        if default is Some(stmt) {
          self.resolve_stmt(stmt)
        }
      })
    }
    @source.If(guards, thn, els) => {
      self.in_local_scope(() => {
        for g in guards {
          self.resolve_guard(g)
        }
        self.resolve_stmt(thn)
      })
      self.in_local_scope(() => self.resolve_stmt(els))
    }
    @source.While(guards, block, default) => {
      self.in_local_scope(() => {
        for g in guards {
          self.resolve_guard(g)
        }
        self.resolve_stmt(block)
      })
      self.in_local_scope(() => {
        if default is Some(stmt) {
          self.resolve_stmt(stmt)
        }
      })
    }
    @source.TryHandle(body, handlers) => {
      for handler in handlers {
        self.resolve_handler(handler)
      }
      self.in_local_scope(() => {
        // Bind all annotated capabilities.
        for handler in handlers {
          if handler.capability is Some(param) {
            self.bind_block(self.resolve_block_param(param))
          }
        }
        self.resolve_stmt(body)
      })
    }
    @source.Region(name, body) => {
      let region_name = Name::local(name.name)
      let region = mk_block_param(
        region_name,
        Some(@symbols.t_region()),
        @symbols.Sym::capture_param(region_name),
        false,
        name.span,
      )
      // Upstream `Context.assignSymbol`: the name is attached to the tree, but
      // the block itself is bound in the scope of the body only. A use after the
      // region has ended is therefore unresolvable, and the diagnostic points at
      // the binder (upstream `Scoping.noteEnded`).
      self.context.assign_symbol(name.uid, region)
      self.in_local_scope(() => {
        self.bind_block(region)
        self.resolve_stmt(body)
      })
    }
    @source.BlockLiteral(tparams, vparams, bparams, stmt) => {
      self.check_implicit_value_params(vparams, Forbidden)
      self.check_implicit_block_params(bparams, Forbidden)
      self.in_local_scope(() => {
        ignore(tparams.map(t => self.resolve_type_param(t)))
        let vps = vparams.map(p => self.resolve_value_param(p, true))
        let bps = bparams.map(p => self.resolve_block_param(p))
        self.bind_values(vps)
        self.bind_blocks(bps)
        self.resolve_stmt(stmt)
      })
    }
    @source.Box(capt, block) => {
      if capt is Some(cs) {
        ignore(self.resolve_capture_set(cs))
      }
      self.resolve_term(block)
    }
    // NOTE: upstream panics here, since `Select` is introduced by a later
    // phase. In this port the parser produces it, so we resolve it like a
    // method call on a field: the field selector is looked up as a call target.
    @source.Select(receiver, target) => {
      self.resolve_term(receiver)
      let sym = self.resolve_select(target)
      self.context.assign_symbol(t.uid, sym)
    }
    @source.MethodCall(receiver, target, targs, vargs, bargs) => {
      self.record_call_site(t.uid)
      self.resolve_term(receiver)
      // `x.f(...)` is not desugared here: every term bound to the name is a
      // candidate, and the typer decides whether it is a method of the
      // receiver's interface, a computation that takes the receiver as its
      // first block argument, or a function that takes it as its first value
      // argument (upstream `Namer.resolveReceiverCall`).
      let sym = self.resolve_receiver_call(target)
      self.context.assign_symbol(t.uid, sym)
      for arg in targs {
        ignore(self.resolve_value_type(arg, false))
      }
      for arg in vargs {
        self.resolve_value_arg(arg)
      }
      for arg in bargs {
        self.resolve_term(arg)
      }
    }
    @source.Do(target, targs, vargs, bargs) => {
      self.record_call_site(t.uid)
      let sym = self.resolve_effect_call(target)
      self.context.assign_symbol(t.uid, sym)
      for arg in targs {
        ignore(self.resolve_value_type(arg, false))
      }
      for arg in vargs {
        self.resolve_value_arg(arg)
      }
      for arg in bargs {
        self.resolve_term(arg)
      }
    }
    @source.Call(target, targs, vargs, bargs) => {
      self.record_call_site(t.uid)
      match target {
        @source.IdTarget(id) => {
          let sym = self.resolve_function_calltarget(id)
          self.context.assign_symbol(t.uid, sym)
        }
        @source.ExprTarget(expr) => self.resolve_term(expr)
      }
      for arg in targs {
        ignore(self.resolve_value_type(arg, false))
      }
      for arg in vargs {
        self.resolve_value_arg(arg)
      }
      for arg in bargs {
        self.resolve_term(arg)
      }
    }
    @source.Var(id) => {
      let sym = self.resolve_var(id)
      self.context.assign_symbol(t.uid, sym)
    }
    @source.Assign(id, expr) => {
      let sym = self.resolve_id_ref(id)
      self.context.assign_symbol(t.uid, sym)
      match sym {
        @symbols.Sym::VarBinder(_) | @symbols.Sym::RegBinder(_) =>
          self.resolve_term(expr)
        @symbols.Sym::ValBinder(_) | @symbols.Sym::ValueParam(_) =>
          // Upstream's `Context.abort` reports at the current focus, which is
          // the whole assignment.
          self.context.abort(
            t.span,
            "Can only assign to mutable variables, but \{id.name} is a constant.",
          )
        @symbols.Sym::Wildcard(_) =>
          self.context.abort(
            t.span,
            "Trying to assign to a wildcard, which is not allowed.",
          )
        _ => self.context.abort(t.span, "Can only assign to mutable variables.")
      }
    }
  }
}

///|
fn Namer::resolve_value_arg(
  self : Namer,
  arg : ValueArg,
) -> Unit raise EffektError {
  self.resolve_term(arg.value)
}

// ---------------------------------------------------------------------------
// Patterns, guards, clauses, handlers, implementations
// ---------------------------------------------------------------------------

///|
/// Resolves pattern matching and returns the value params it binds.
fn Namer::resolve_pattern(
  self : Namer,
  pattern : MatchPattern,
) -> Array[Sym] raise EffektError {
  match pattern.kind {
    @source.IgnorePattern => []
    @source.LiteralPattern(_, _) => []
    @source.AnyPattern(id) => {
      let sym = mk_value_param(name_of_id(id), None, false, id.span)
      self.context.assign_symbol(id.uid, sym)
      self.context.assign_symbol(pattern.uid, sym)
      [sym]
    }
    @source.TagPattern(id, patterns) => {
      let sym = self.resolve_id_ref(id)
      self.context.assign_symbol(pattern.uid, sym)
      match sym {
        @symbols.Sym::Constructor(_) => ()
        _ =>
          self.context.error(
            id.span,
            "Can only pattern match on constructors of data types.",
          )
      }
      let out = patterns.map(sub => self.resolve_pattern(sub)).flatten()
      out
    }
    @source.MultiPattern(patterns) => {
      let out = patterns.map(sub => self.resolve_pattern(sub)).flatten()
      out
    }
  }
}

///|
fn Namer::resolve_guard(self : Namer, g : MatchGuard) -> Unit raise EffektError {
  match g.kind {
    @source.BooleanGuard(condition) => self.resolve_term(condition)
    @source.PatternGuard(scrutinee, pattern) => {
      self.resolve_term(scrutinee)
      for p in self.resolve_pattern(pattern) {
        self.bind_term(p)
      }
    }
  }
}

///|
fn Namer::resolve_clause(
  self : Namer,
  clause : MatchClause,
) -> Unit raise EffektError {
  let ps = self.resolve_pattern(clause.pattern)
  self.in_local_scope(() => {
    // Variables bound by patterns are available in the guards.
    for p in ps {
      self.bind_term(p)
    }
    for g in clause.guards {
      self.resolve_guard(g)
    }
    // wellformedness: only linear patterns
    let names : Array[Name] = []
    for p in ps {
      let name = p.name()
      if names.contains(name) {
        self.context.error(
          clause.span,
          "Patterns have to be linear: names can only occur once, but \{name.name} shows up multiple times.",
        )
      }
      let cs = self.all_constructors_for(name)
      if !cs.is_empty() {
        self.context.warning(
          clause.span,
          "Pattern binds variable \{name.name}. Maybe you meant to match on equally named constructor of type \{constructor_type_text(cs[0])}?",
        )
      }
      names.push(name)
    }
    self.in_local_scope(() => self.resolve_stmt(clause.body))
  })
}

///|
fn Namer::resolve_handler(
  self : Namer,
  handler : Handler,
) -> Unit raise EffektError {
  self.resolve_implementation(handler.implementation)
  if handler.capability is Some(param) {
    self.bind_term(self.resolve_block_param(param))
  }
}

///|
fn Namer::resolve_implementation(
  self : Namer,
  implementation : Implementation,
) -> Unit raise EffektError {
  let eff = match self.resolve_block_ref(implementation.interface) {
    @symbols.InterfaceType(ctor, _) => ctor
    _ => {
      self.context.error(
        implementation.interface.span,
        "Expected an interface type.",
      )
      @symbols.Sym::error_block_type(implementation.interface.span)
    }
  }
  self.context.assign_symbol(implementation.uid, eff)
  for clause in implementation.clauses {
    // Try to find the operation in the handled effect.
    let mut found : Sym? = None
    for op in interface_operations(eff) {
      if op.name().name == clause.id.name {
        found = Some(op)
      }
    }
    let op_sym = if found is Some(op) {
      self.context.assign_symbol(clause.id.uid, op)
      op
    } else {
      self.context.abort(
        clause.span,
        "Operation \{id_text(clause.id)} is not part of interface \{eff.name().name}.",
      )
      @symbols.Sym::wildcard()
    }
    self.context.assign_symbol(clause.uid, op_sym)
    self.in_local_scope(() => {
      ignore(clause.tparams.map(t => self.resolve_type_param(t)))
      let vps = clause.vparams.map(p => self.resolve_value_param(p, true))
      let bps = clause.bparams.map(p => self.resolve_block_param(p))
      self.bind_values(vps)
      self.bind_blocks(bps)
      self.define_id(clause.resume, @symbols.Sym::resume_param())
      self.resolve_stmt(clause.body)
    })
  }
}

// ---------------------------------------------------------------------------
// Parameters
// ---------------------------------------------------------------------------

///|
fn Namer::resolve_value_param(
  self : Namer,
  param : ValueParam,
  is_param : Bool,
) -> Sym raise EffektError {
  let tpe = param.tpe.map(t => self.resolve_value_type(t, is_param))
  let sym = mk_value_param(
    name_of_id(param.id),
    tpe,
    param.is_implicit,
    param.id.span,
  )
  self.context.assign_symbol(param.id.uid, sym)
  sym
}

///|
/// Used for fields, where "please wrap this in braces" is not good advice.
fn Namer::resolve_nonfunction_value_param(
  self : Namer,
  param : ValueParam,
) -> Sym raise EffektError {
  self.resolve_value_param(param, false)
}

///|
fn Namer::resolve_block_param(
  self : Namer,
  param : BlockParam,
) -> Sym raise EffektError {
  let name = name_of_id(param.id)
  let tpe = param.tpe.map(t => self.resolve_block_type(t, true))
  let sym = mk_block_param(
    name,
    tpe,
    @symbols.Sym::capture_param(name),
    param.is_implicit,
    param.id.span,
  )
  self.context.assign_symbol(param.id.uid, sym)
  sym
}

///|
fn Namer::resolve_type_param(self : Namer, id : IdDef) -> Sym raise EffektError {
  if id.name == "default" {
    self.context.error(
      id.span,
      "`default` is reserved for default definitions, so a type cannot be called or declared under it.",
    )
  }
  let sym = @symbols.Sym::type_param(name_of_id(id), id.span)
  self.define_id(id, sym)
  sym
}

///|
/// How many implicit parameters are allowed at this position.
/// Mirrors `effekt.util.RequirementLevel`.
#derive(Eq)
priv enum RequirementLevel {
  Forbidden
  Optional
  Required
}

///|
/// Checks that there are no implicit parameters if there shouldn't be (or that
/// there are, if there must be), and that there are no non-implicit parameters
/// after implicit ones. Mirrors upstream's `checkImplicitParams`.
fn Namer::check_implicit_flags(
  self : Namer,
  flags : ArrayView[(Bool, String, Span)],
  level : RequirementLevel,
) -> Unit {
  let mut current = level
  for (is_implicit, name, span) in flags {
    let text = span.text().unwrap_or(name)
    if is_implicit && current == Forbidden {
      self.context.error(
        span,
        "Implicit parameter \{text} can never be passed implicitly to here.",
      )
      return
    }
    if !is_implicit && current == Required {
      self.context.error(
        span,
        "Parameter \{text} needs to be implicit so earlier implicit parameters can be passed implicitly.",
      )
      return
    }
    if is_implicit && current == Optional {
      current = Required
    }
  }
}

///|
fn Namer::check_implicit_value_params(
  self : Namer,
  params : ArrayView[ValueParam],
  level : RequirementLevel,
) -> Unit {
  self.check_implicit_flags(
    params.map(p => (p.is_implicit, p.id.name, p.id.span)),
    level,
  )
}

///|
fn Namer::check_implicit_block_params(
  self : Namer,
  params : ArrayView[BlockParam],
  level : RequirementLevel,
) -> Unit {
  self.check_implicit_flags(
    params.map(p => (p.is_implicit, p.id.name, p.id.span)),
    level,
  )
}

// ---------------------------------------------------------------------------
// Name resolution (upstream: the `resolve*` helpers of `NamerOps`)
// ---------------------------------------------------------------------------

///|
/// Tries to find a _unique_ term symbol in the current scope under `id`, and
/// stores the binding in the symbol table.
fn Namer::resolve_id_ref(self : Namer, id : IdRef) -> Sym raise EffektError {
  if self.lookup_term(id.path, id.name) is Some(sym) {
    self.context.assign_symbol(id.uid, sym)
    sym
  } else {
    let error = Message::error(id.span, "Could not resolve term \{id_text(id)}")
    self.context.abort_with(error.subdiagnostics(self.explain_missing_term(id)))
    @symbols.Sym::wildcard()
  }
}

///|
/// The notes and helps of a term that cannot be resolved: a binder whose scope
/// has ended, or a close name (upstream `Scope.explainMissingTerm`).
fn Namer::explain_missing_term(
  self : Namer,
  id : IdRef,
) -> Array[@util.Subdiagnostic] {
  @symbols.explain_missing_term(
    self.scoping.scope,
    self.imports,
    id.path,
    id.name,
  )
}

///|
/// Resolves a term that can be a value or a block (e.g. a region).
fn Namer::resolve_var(self : Namer, id : IdRef) -> Sym raise EffektError {
  self.resolve_id_ref(id)
}

///|
fn Namer::all_constructors_for(
  self : Namer,
  name : Name,
) -> Array[Sym] raise EffektError {
  flatten_syms(
    self.lookup_overloaded(name.path, name.name, sym => {
      sym is @symbols.Sym::Constructor(_)
    }),
  )
}

///|
/// Resolves a potentially overloaded function call.
fn Namer::resolve_function_calltarget(
  self : Namer,
  id : IdRef,
) -> Sym raise EffektError {
  let candidates = self.lookup_overloaded(id.path, id.name, sym => {
    !sym.is_operation()
  })
  match self.resolve_target_candidates(id, candidates) {
    SingleTarget(sym) => {
      self.context.assign_symbol(id.uid, sym)
      sym
    }
    BlockTargets(blocks) => {
      if blocks.is_empty() {
        let ops = flatten_syms(self.lookup_operation(id.path, id.name))
        // The operations of the same name are *help* items of the error, not
        // diagnostics of their own (upstream's
        // `Context.abort(msg) { help(...) }`).
        let mut error = Message::error(
          id.span,
          "Cannot find a function named `\{id_text(id)}`.",
        )
        for op in ops {
          error = error.help(
            "There is an equally named effect operation \{op.name().name} of interface \{op.operation_interface().unwrap_or(@symbols.Sym::wildcard()).name().name}. Use syntax `do \{id_text(id)}()` to call it.",
          )
        }
        // Only when there is no operation of that name does upstream look for a
        // close one (the two helps are alternatives, not companions).
        if ops.is_empty() {
          error = error.subdiagnostics(self.explain_missing_term(id))
        }
        self.context.abort_with(error)
      }
      let sym = @symbols.Sym::call_target(blocks, Some(self.scoping.scope))
      self.context.assign_symbol(id.uid, sym)
      sym
    }
  }
}

///|
/// Resolves the target of a method call `receiver.id(...)`: every term bound to
/// the name, whatever its kind (upstream `Namer.resolveReceiverCall`).
///
/// The typer decides per candidate whether `id` is a method of the receiver's
/// interface, a computation that takes the receiver as its first block
/// argument, or a function that takes it as its first value argument — so the
/// scoping rules of `resolve_target_candidates` do not apply here, and a
/// target without candidates is left to the typer to report.
fn Namer::resolve_receiver_call(
  self : Namer,
  id : IdRef,
) -> Sym raise EffektError {
  let candidates = self
    .lookup_overloaded(id.path, id.name, _ => true)
    .filter(group => !group.is_empty())
  let sym = @symbols.Sym::call_target(candidates, Some(self.scoping.scope))
  self.context.assign_symbol(id.uid, sym)
  sym
}

///|
/// Resolves a potentially overloaded field access.
fn Namer::resolve_select(self : Namer, id : IdRef) -> Sym raise EffektError {
  let syms = self.lookup_overloaded(id.path, id.name, sym => {
    sym is @symbols.Sym::Field(_)
  })
  if syms.is_empty() {
    self.context.abort(id.span, "Cannot resolve field access \{id_text(id)}")
  }
  let sym = @symbols.Sym::call_target(syms, Some(self.scoping.scope))
  self.context.assign_symbol(id.uid, sym)
  sym
}

///|
/// Resolves a potentially overloaded call to an effect.
fn Namer::resolve_effect_call(
  self : Namer,
  id : IdRef,
) -> Sym raise EffektError {
  let syms = self.lookup_operation(id.path, id.name)
  if syms.is_empty() {
    self.context.abort(
      id.span,
      "Cannot resolve effect operation \{id_text(id)}",
    )
  }
  let sym = @symbols.Sym::call_target(syms, Some(self.scoping.scope))
  self.context.assign_symbol(id.uid, sym)
  sym
}

///|
/// The result of applying the scoping rules for blocks and values.
priv enum TargetResolution {
  SingleTarget(Sym)
  BlockTargets(Array[Array[Sym]])
}

///|
/// Implements the scoping rules for blocks and values:
///
/// 1) A single value in the tightest scope shadows blocks.
/// 2) If the tightest scope contains blocks, then we ignore all values and
///    resolve to an overloaded target.
fn Namer::resolve_target_candidates(
  self : Namer,
  id : IdRef,
  candidates : ArrayView[Array[Sym]],
) -> TargetResolution raise EffektError {
  for terms in candidates {
    // Should not occur by construction.
    guard !terms.is_empty() else { continue }
    if terms.all(sym => @symbols.is_block_target(sym)) {
      let blocks : Array[Array[Sym]] = []
      for group in candidates {
        let bs = group.filter(sym => sym.is_block_symbol())
        if !bs.is_empty() {
          blocks.push(bs)
        }
      }
      return BlockTargets(blocks)
    }
    if terms.any(sym => @symbols.is_value_target(sym)) {
      if terms.any(sym => @symbols.is_block_target(sym)) {
        self.context.panic("Should not happen by construction.")
        return BlockTargets([])
      }
      // It is only a SINGLE value in the current scope => take it.
      guard terms.length() != 1 else { return SingleTarget(terms[0]) }
      self.context.abort(
        id.span,
        "Multiple values with the same name \{id_text(id)} in one scope. Values cannot be overloaded.",
      )
    }
  }
  BlockTargets([])
}

///|
/// Suggests a similar type name when a type reference cannot be resolved
/// (upstream `Scope.lookupType`'s `didYouMean`). The hint is a help item of the
/// error, not a message of its own.
fn Namer::suggest_type(self : Namer, id : IdRef) -> String? {
  let candidates = @symbols.available_type_names(
    self.scoping.scope,
    self.imports,
  )
  @util.did_you_mean(id.name, candidates, @util.did_you_mean_type)
}

///|
/// Resolves a type name, storing the symbol on the identifier and on the type
/// tree (so later phases can look up either).
fn Namer::resolve_type_ref(
  self : Namer,
  id : IdRef,
  node_uid : Int32,
) -> Sym raise EffektError {
  if self.lookup_type(id.path, id.name) is Some(sym) {
    self.context.assign_symbol(id.uid, sym)
    self.context.assign_symbol(node_uid, sym)
    sym
  } else {
    let error = @util.Message::error(
      id.span,
      "Could not resolve type \{id_text(id)}",
    )
    let error = if self.suggest_type(id) is Some(hint) {
      error.help(hint)
    } else {
      error
    }
    self.context.abort_with(error)
    @symbols.Sym::wildcard()
  }
}

///|
fn Namer::resolve_capture_id(self : Namer, id : IdRef) -> Sym raise EffektError {
  if self.lookup_capture(id.path, id.name) is Some(capts) {
    if capts.length() > 1 {
      // Upstream reports this inside `Scoping.lookupCapture`, at the reference.
      self.context.abort(
        id.span,
        "Ambiguous reference to capture \{id_text(id)}",
      )
    }
    let sym = capts[0]
    self.context.assign_symbol(id.uid, sym)
    sym
  } else {
    self.context.abort(id.span, "Could not resolve capture \{id_text(id)}")
    @symbols.Sym::wildcard()
  }
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

///|
/// Runs `f` and records the resulting value type on the tree, so the typer can
/// pick it up later (upstream: `Context.annotateResolvedType`).
fn Namer::resolving_value_type(
  self : Namer,
  tpe : TypeTree,
  f : (TypeTree) -> ValueType raise EffektError,
) -> ValueType raise EffektError {
  let res = f(tpe)
  self.context.assign_value_type(tpe.uid, res)
  wellformed_value_type(self.context, res, tpe.span)
  res
}

///|
fn Namer::resolving_block_type(
  self : Namer,
  tpe : TypeTree,
  f : (TypeTree) -> BlockType raise EffektError,
) -> BlockType raise EffektError {
  let res = f(tpe)
  self.context.assign_block_type(tpe.uid, res)
  wellformed_block_type(self.context, res, tpe.span)
  res
}

///|
/// Resolves a type in value position.
///
/// We dealias on the fly so that aliases can never show up again in the
/// remaining compiler, exactly like upstream.
fn Namer::resolve_value_type(
  self : Namer,
  tpe : TypeTree,
  is_param : Bool,
) -> ValueType raise EffektError {
  self.resolving_value_type(tpe, t => {
    match t.kind {
      @source.TypeRef(id, args) => {
        let sym = self.resolve_type_ref(id, t.uid)
        match sym {
          @symbols.Sym::TypeAlias(alias) => {
            let targs = args.map(a => self.resolve_value_type(a, false))
            if alias.tparams.length() != targs.length() {
              self.context.abort(
                t.span,
                "Type alias \{alias.base.name().name} expects \{alias.tparams.length()} type arguments, but got \{targs.length()}.",
              )
            }
            TypeSubst(alias.tparams, targs).value_type(alias.tpe)
          }
          _ =>
            if sym.is_value_type_constructor() {
              @symbols.ValueTypeApp(
                sym,
                args.map(a => self.resolve_value_type(a, false)),
              )
            } else if sym.is_type_var() {
              if !args.is_empty() {
                self.context.abort(
                  t.span,
                  "Type variables cannot be applied, but received \{args.length()} arguments.",
                )
              }
              @symbols.ValueTypeRef(sym)
            } else {
              let mut msg = Message::error(
                t.span,
                "Expected value type, but got block type \{sym.name().name}.",
              )
              if sym.is_block_type_constructor() {
                msg = msg.help(
                  "Did you mean to box the interface \{sym.name().name}, i.e. `\{sym.name().name} at {}`?",
                )
              }
              self.context.error_with(msg)
              // Dummy value type in order to aggregate more errors.
              @symbols.ValueTypeApp(@symbols.Sym::error_value_type(t.span), [])
            }
        }
      }
      @source.ValueTypeTree(tpe) => tpe
      @source.BoxedType(inner, capt) =>
        @symbols.BoxedType(
          self.resolve_block_type(inner, false),
          self.resolve_capture_set(capt),
        )
      _ => {
        let mut msg = Message::error(
          t.span,
          "Expected value type, but got \{describe_type(t)}.",
        )
        match t.kind {
          @source.FunctionType(_, _, _, _, _) => {
            if is_param {
              msg = msg.help(
                "Did you mean to use braces in order to receive a block type `\{tree_text(t)}`?",
              )
            }
            msg = msg.help(
              "Did you mean to use a first-class, boxed function type `\{tree_text(t)} at {}`?",
            )
          }
          @source.Effectful(inner, effects) =>
            match inner.kind {
              @source.FunctionType(_, _, _, _, fun_effects) => {
                let combined = pretty_source_effect_set(
                  fun_effects.effs + effects.effs,
                )
                msg = msg.help(
                  "A function type cannot have multiple effect sets, did you mean to use `/ \{combined}` instead of `/ \{span_text(fun_effects.span)} / \{span_text(effects.span)}`?",
                )
              }
              _ => {
                if is_param {
                  msg = msg.help(
                    "Did you mean to use braces and a function type `() => \{tree_text(inner)} / \{span_text(effects.span)}`?",
                  )
                }
                msg = msg.help(
                  "Did you mean to use a first-class, boxed type `() => \{tree_text(inner)} at {} / \{span_text(effects.span)}`?",
                )
              }
            }
          _ => ()
        }
        self.context.error_with(msg)
        // Dummy value type in order to aggregate more errors.
        @symbols.ValueTypeApp(@symbols.Sym::error_value_type(t.span), [])
      }
    }
  })
}

///|
/// Resolves a type in block position (function types and interfaces).
fn Namer::resolve_block_type(
  self : Namer,
  tpe : TypeTree,
  is_param : Bool,
) -> BlockType raise EffektError {
  self.resolving_block_type(tpe, t => {
    match t.kind {
      @source.FunctionType(_, _, _, _, _) => self.resolve_function_type(t)
      @source.BlockTypeTree(eff) => eff
      @source.TypeRef(_, _) => self.resolve_block_ref(t)
      _ => {
        let mut msg = Message::error(
          t.span,
          "Expected block type, but got \{describe_type(t)}.",
        )
        match t.kind {
          @source.BoxedType(inner, capts) => {
            if is_param {
              msg = msg.help(
                "Did you mean to use parentheses in order to receive a value type \{tree_text(t)}?",
              )
            }
            msg = msg.help(
              "Did you mean to use the block type \{tree_text(inner)} without 'at \{span_text(capts.span)}'?",
            )
          }
          @source.Effectful(inner, effects) =>
            match inner.kind {
              @source.FunctionType(_, _, _, _, fun_effects) => {
                let combined = pretty_source_effect_set(
                  fun_effects.effs + effects.effs,
                )
                msg = msg.help(
                  "A function type cannot have multiple effect sets, did you mean to use `/ \{combined}` instead of `/ \{span_text(fun_effects.span)} / \{span_text(effects.span)}`?",
                )
              }
              @source.BoxedType(inner_tpe, capts) =>
                msg = msg.help(
                  "Did you want to write a boxed type with effects, `\{tree_text(inner_tpe)} / \{span_text(effects.span)} at \{span_text(capts.span)}`?",
                )
              _ =>
                msg = msg.help(
                  "Did you mean to use a function type () => \{tree_text(inner)} / \{span_text(effects.span)}?",
                )
            }
          _ => ()
        }
        self.context.error_with(msg)
        // Dummy interface type in order to aggregate more errors.
        @symbols.InterfaceType(@symbols.Sym::error_block_type(t.span), [])
      }
    }
  })
}

///|
/// Resolves a (second-class) function type.
fn Namer::resolve_function_type(
  self : Namer,
  tpe : TypeTree,
) -> BlockType raise EffektError {
  self.resolving_block_type(tpe, t => {
    match t.kind {
      @source.FunctionType(tparams, vparams, bparams, ret, effects) =>
        self.in_local_scope(() => {
          let tps = tparams.map(tp => self.resolve_type_param(tp))
          let vps = vparams.map(v => self.resolve_value_type(v, false))
          // One capture parameter per block parameter, then one per effect.
          let caps : Array[Sym] = []
          let bps : Array[BlockType] = []
          for i in 0..<bparams.length() {
            let (id, btype) = bparams[i]
            let name = if id is Some(i) { name_of_id(i) } else { Name::anon() }
            caps.push(@symbols.Sym::capture_param(name))
            bps.push(self.resolve_block_type(btype, false))
          }
          let effs = self.resolve_effects(effects).distinct()
          for eff in @symbols.canonical_order(effs.effects) {
            let name = eff.interface_name().unwrap_or(Name::anon())
            caps.push(@symbols.Sym::capture_param(name))
          }
          for cap in caps {
            self.bind_capture(cap)
          }
          let res = self.resolve_value_type(ret, false)
          @symbols.FunctionType(
            tps,
            caps.map(c => @symbols.CaptureSetOf([c])),
            vps,
            bps,
            res,
            effs,
          )
        })
      _ => {
        self.context.error(t.span, "Expected a function type.")
        @symbols.InterfaceType(@symbols.Sym::error_block_type(t.span), [])
      }
    }
  })
}

///|
/// Resolves a block reference into an interface type, potentially with effect
/// aliases on the top level.
fn Namer::resolve_with_aliases(
  self : Namer,
  tpe : TypeTree,
) -> Array[BlockType] raise EffektError {
  let resolved : Array[BlockType] = match tpe.kind {
    @source.TypeRef(id, args) => {
      let sym = self.resolve_type_ref(id, tpe.uid)
      match sym {
        @symbols.Sym::EffectAlias(alias) => {
          if alias.tparams.length() != args.length() {
            self.context.abort(
              tpe.span,
              "Effect alias \{alias.base.name().name} expects \{alias.tparams.length()} type arguments, but got \{args.length()}.",
            )
          }
          let targs = args.map(a => self.resolve_value_type(a, false))
          let subst = TypeSubst(alias.tparams, targs)
          alias.effs.to_list().map(e => subst.block_type(e))
        }
        _ =>
          if sym.is_block_type_constructor() {
            [
              @symbols.InterfaceType(
                sym,
                args.map(a => self.resolve_value_type(a, false)),
              ),
            ]
          } else {
            self.context.error(
              tpe.span,
              "Expected an interface type, but got value type \{sym.name().name}.",
            )
            // Dummy interface type in order to aggregate more errors.
            [
              @symbols.InterfaceType(@symbols.Sym::error_block_type(tpe.span), []),
            ]
          }
      }
    }
    _ => {
      self.context.error(tpe.span, "Expected an interface type.")
      [@symbols.InterfaceType(@symbols.Sym::error_block_type(tpe.span), [])]
    }
  }
  for r in resolved {
    wellformed_block_type(self.context, r, tpe.span)
  }
  resolved
}

///|
fn Namer::resolve_block_ref(
  self : Namer,
  tpe : TypeTree,
) -> BlockType raise EffektError {
  self.resolving_block_type(tpe, t => {
    let resolved = self.resolve_with_aliases(t)
    if resolved.is_empty() {
      self.context.abort(
        t.span,
        "Expected a single interface type, not an empty effect set.",
      )
      @symbols.InterfaceType(@symbols.Sym::error_block_type(t.span), [])
    } else if resolved.length() == 1 {
      resolved[0]
    } else {
      self.context.abort(
        t.span,
        "Expected a single interface type, arbitrary effect aliases are not allowed.",
      )
      @symbols.InterfaceType(@symbols.Sym::error_block_type(t.span), [])
    }
  })
}

///|
fn Namer::resolve_effects(
  self : Namer,
  effs : EffectsTree,
) -> Effects raise EffektError {
  let all = effs.effs.map(eff => self.resolve_with_aliases(eff)).flatten()
  @symbols.Effects(all)
}

///|
/// Resolves a type together with its effects, i.e. `T / {E}`.
fn Namer::resolve_effectful(
  self : Namer,
  tpe : TypeTree,
) -> (ValueType, Effects) raise EffektError {
  match tpe.kind {
    @source.Effectful(inner, effs) =>
      (self.resolve_value_type(inner, false), self.resolve_effects(effs))
    // Synthesized annotations need not be wrapped in an `Effectful`.
    _ => (self.resolve_value_type(tpe, false), @symbols.Effects::empty())
  }
}

///|
fn Namer::resolve_capture_set(
  self : Namer,
  capt : CaptureSetTree,
) -> Captures raise EffektError {
  let syms = capt.captures.map(id => self.resolve_capture_id(id))
  @symbols.CaptureSetOf(@util.dedup(syms))
}

// ---------------------------------------------------------------------------
// Holes and diagnostics
// ---------------------------------------------------------------------------

///|
/// Generates a fresh hole id that is unique in the current module: the names of
/// the enclosing definitions, disambiguated by a counter that increments in
/// depth-first order as the namer traverses the syntax tree.
fn Namer::fresh_hole_id(self : Namer) -> String {
  let prefix = if self.parent_definitions.is_empty() {
    "hole"
  } else {
    let parts = self.parent_definitions.map(def_id_name)
    parts.join("_")
  }
  let count = self.hole_count.get(prefix).unwrap_or(0)
  self.hole_count.set(prefix, count + 1)
  "\{prefix}\{count}"
}

///|
/// The name of the identifier a definition binds, without creating a new
/// identifier for `ExternInclude`.
fn def_id_name(d : Def) -> String {
  match d.kind {
    @source.FunDef(id, _, _, _, _, _, _) => id.name
    @source.ValDef(id, _, _) => id.name
    @source.RegDef(id, _, _, _) => id.name
    @source.VarDef(id, _, _) => id.name
    @source.DefDef(id, _, _, _) => id.name
    @source.NamespaceDef(id, _) => id.name
    @source.InterfaceDef(id, _, _) => id.name
    @source.DataDef(id, _, _) => id.name
    @source.RecordDef(id, _, _) => id.name
    @source.TypeDef(id, _, _) => id.name
    @source.EffectDef(id, _, _) => id.name
    @source.ExternType(id, _, _) => id.name
    @source.ExternDef(id, _, _, _, _, _, _) => id.name
    @source.ExternResource(id, _) => id.name
    @source.ExternInterface(id, _, _) => id.name
    @source.ExternInclude(_, _, _) => ""
  }
}

///|
/// The name of a type tree for diagnostics. Without source text (synthesized
/// nodes), we fall back to a description of the tree.
fn tree_text(t : TypeTree) -> String {
  t.span.text().unwrap_or("<type>")
}

///|
fn span_text(span : Span) -> String {
  span.text().unwrap_or("<effect set>")
}

///|
/// Used for nice error messages in `resolve_value_type` / `resolve_block_type`.
fn describe_type(t : TypeTree) -> String {
  match t.kind {
    @source.TypeRef(_, _) => "a type reference \{tree_text(t)}"
    @source.BoxedType(_, _) => "a boxed type \{tree_text(t)}"
    @source.FunctionType(_, _, _, _, _) =>
      "a second-class function type \{tree_text(t)}"
    @source.Effectful(_, _) => "a type-and-effect annotation \{tree_text(t)}"
    @source.ValueTypeTree(tpe) => "a value type tree \{tpe}"
    @source.BlockTypeTree(eff) => "a block type tree \{eff}"
  }
}

///|
fn pretty_source_effect_set(effects : ArrayView[TypeTree]) -> String {
  let texts = effects.map(tree_text)
  if texts.is_empty() {
    "{}"
  } else if texts.length() == 1 {
    texts[0]
  } else {
    "{\{texts.join(", ")}}"
  }
}
