// The compiler context: diagnostics, cached annotations about type-checked
// phases, and compiler configuration.
//
// Upstream stores annotations in a side table keyed by object identity
// (`effekt/context/Annotations.scala`). Here every tree node has a unique
// `uid`, so plain maps do the job.

///|
/// The compiler configuration. Only the feature flags are read (by
/// `Context::supports` and `src/source/externs.mbt`); upstream's JS driver also
/// has `--debug` and `--optimize` switches, but this port has neither.
pub(all) struct Config {
  /// Feature flags enabled for the current backend, e.g. ["js", "jsNode"].
  feature_flags : Array[String]
}

///|
pub fn Config::default() -> Config {
  { feature_flags: ["js", "jsNode"], }
}

///|
pub(all) struct Context {
  mut messages : Array[Message]
  /// Resolved symbol of definition/reference nodes.
  symbols : Map[Int32, Sym]
  /// Inferred / resolved value types.
  value_types : Map[Int32, ValueType]
  /// Inferred / resolved block types.
  block_types : Map[Int32, BlockType]
  /// Resolved capture sets.
  captures : Map[Int32, Captures]
  /// Effect annotations on function types and effectful trees.
  effects : Map[Int32, Effects]
  // -- Annotations produced by the type checker and consumed by
  //    ExplicitCapabilities (mirroring `context.Annotations` upstream).
  /// Block parameters that a function / block literal / op clause has to bind
  /// because of the effects it performs.
  bound_capabilities : Map[Int32, Array[Sym]]
  /// Implicit *value* arguments to be inserted at a call site.
  implicit_value_args : Map[Int32, Array[Term]]
  /// Implicit *block* arguments to be inserted at a call site.
  implicit_block_args : Map[Int32, Array[Term]]
  /// The capability a `do op()` dispatches on.
  capability_receiver : Map[Int32, Sym]
  /// Additional capabilities passed to a bidirectional operation call.
  capability_arguments : Map[Int32, Array[Sym]]
  /// Type arguments to be inserted at a call site.
  type_arguments : Map[Int32, Array[ValueType]]
  /// The existential type parameters a constructor pattern binds, keyed by the
  /// pattern's uid. Each occurrence needs its *own* fresh parameters (a
  /// constructor's `Op[Z]` is shared by all its uses), so the wellformedness
  /// check cannot recompute them from the constructor and reads them here.
  pattern_existentials : Map[Int32, Array[Sym]]
  /// Why unbox inference inserted an `Unbox`, keyed by the synthesized node's
  /// uid (upstream's `Annotations.UnboxParent`). The diagnostic for an unbox
  /// that fails depends on it.
  unbox_parents : Map[Int32, UnboxParent]
  /// The lexical scope at a call site. The namer records it so that the type
  /// checker can resolve name-based implicit arguments, which is the only
  /// phase that needs to look a name up without an `IdRef`.
  call_scopes : Map[Int32, Scope]
  /// The imports at a call site. Name-based implicit arguments are resolved
  /// like ordinary references, i.e. in the scope chain *and* in the names
  /// opened from other modules (upstream's `Scoping` consults both), and the
  /// imports only live in the namer's state.
  call_imports : Map[Int32, @symbols.Bindings]
  /// The defaults visible at a call site: the `default::` definitions of the
  /// module and of the modules it imports, which a name-based implicit argument
  /// falls back to when neither the scope chain nor the imports bind its name.
  call_defaults : Map[Int32, @symbols.Bindings]
  /// Symbols of extern definitions whose preferred body is an *Effekt* body
  /// (`extern def f() = js { ... }`), keyed by symbol uid.
  ///
  /// `ResolveExternDefs` rewrites such a definition into an ordinary function,
  /// but the *symbol* stays an `ExternFunction`. Calls to it must not use a
  /// pure/direct calling convention (upstream's `callingConvention` returns
  /// `Control` for an extern with an Effekt body), or the call site emits a
  /// plain JavaScript call while the definition is compiled as a CPS function.
  effekt_externs : Map[Int32, Bool]
  /// The module produced by the namer phase (exports and includes), if the
  /// namer has run. See `resolve`/`resolve_module` in `src/namer`.
  mut resolved_module : @symbols.Module?
  /// The phase that is currently running, tagged onto the messages it reports
  /// (`[namer]`, `[typer]`, ...) and rendered after their first line.
  mut phase : String?
  config : Config
}

///|
pub fn Context::Context(config : Config) -> Context {
  {
    messages: [],
    symbols: Map([]),
    value_types: Map([]),
    block_types: Map([]),
    captures: Map([]),
    effects: Map([]),
    bound_capabilities: Map([]),
    implicit_value_args: Map([]),
    implicit_block_args: Map([]),
    capability_receiver: Map([]),
    capability_arguments: Map([]),
    type_arguments: Map([]),
    pattern_existentials: Map([]),
    unbox_parents: Map([]),
    call_scopes: Map([]),
    call_imports: Map([]),
    call_defaults: Map([]),
    effekt_externs: Map([]),
    resolved_module: None,
    phase: None,
    config,
  }
}

///|
pub fn Context::has_errors(self : Context) -> Bool {
  self.messages.any(m => m.severity == Error)
}

// Diagnostics
// -----------

///|
/// Records the phase whose diagnostics follow (upstream's `inPhase`). The phase
/// is tagged onto every message reported from now on.
pub fn Context::set_phase(self : Context, phase : String) -> Unit {
  self.phase = Some(phase)
}

///|
pub fn Context::report(self : Context, msg : Message) -> Unit {
  let msg = if msg.phase is Some(_) {
    msg
  } else {
    { ..msg, phase: self.phase, }
  }
  self.messages.push(msg)
}

///|
pub fn Context::error(self : Context, span : Span, msg : String) -> Unit {
  self.report(Message::error(span, msg))
}

///|
pub fn Context::warning(self : Context, span : Span, msg : String) -> Unit {
  self.report(Message::warning(span, msg))
}

///|
pub fn Context::info(self : Context, msg : String) -> Unit {
  self.report(Message::info(msg))
}

///|
/// An informational hint at `span` (upstream `ErrorReporter.info` reports at
/// the current focus, i.e. at a source position).
pub fn Context::info_at(self : Context, span : Span, msg : String) -> Unit {
  self.report(Message::info_at(span, msg))
}

///|
/// Reports an error and aborts the current phase.
pub fn Context::abort(
  self : Context,
  span : Span,
  msg : String,
) -> Unit raise EffektError {
  self.error(span, msg)
  raise EffektError::Fatal(msg)
}

///|
/// Reports a fully built message (with notes and helps) and aborts the phase.
/// Upstream's `E.abort(msg) { ...subdiagnostics... }`.
pub fn Context::abort_with(
  self : Context,
  msg : Message,
) -> Unit raise EffektError {
  self.report(msg)
  raise EffektError::Fatal(msg.text)
}

///|
/// Reports a fully built message (with notes and helps).
pub fn Context::error_with(self : Context, msg : Message) -> Unit {
  self.report(msg)
}

///|
/// Reports an internal invariant violation. These are compiler bugs.
pub fn Context::panic(self : Context, msg : String) -> Unit raise EffektError {
  self.info("Internal compiler error: \{msg}")
  raise EffektError::Internal(msg)
}

// Annotations
// -----------

///|
pub fn Context::assign_symbol(self : Context, uid : Int32, sym : Sym) -> Unit {
  self.symbols.set(uid, sym)
}

///|
pub fn Context::symbol_of(self : Context, uid : Int32) -> Sym? {
  self.symbols.get(uid)
}

///|
pub fn Context::assign_value_type(
  self : Context,
  uid : Int32,
  tpe : ValueType,
) -> Unit {
  self.value_types.set(uid, tpe)
}

///|
pub fn Context::value_type_of(self : Context, uid : Int32) -> ValueType? {
  self.value_types.get(uid)
}

///|
pub fn Context::assign_block_type(
  self : Context,
  uid : Int32,
  tpe : BlockType,
) -> Unit {
  self.block_types.set(uid, tpe)
}

///|
pub fn Context::block_type_of(self : Context, uid : Int32) -> BlockType? {
  self.block_types.get(uid)
}

///|
pub fn Context::assign_capture(
  self : Context,
  uid : Int32,
  capt : Captures,
) -> Unit {
  self.captures.set(uid, capt)
}

///|
pub fn Context::capture_of(self : Context, uid : Int32) -> Captures? {
  self.captures.get(uid)
}

///|
pub fn Context::assign_effects(
  self : Context,
  uid : Int32,
  effs : Effects,
) -> Unit {
  self.effects.set(uid, effs)
}

///|
pub fn Context::effects_of(self : Context, uid : Int32) -> Effects? {
  self.effects.get(uid)
}

///|
/// Copies a single annotation entry, keeping an existing annotation at `to`
/// (upstream `copyAnnotations`: `annotate(to, source ++ existing)`).
fn[V] copy_entry(
  from_map : Map[Int32, V],
  to_map : Map[Int32, V],
  from : Int32,
  to : Int32,
) -> Unit {
  if to_map.get(to) is None {
    if from_map.get(from) is Some(v) {
      to_map.set(to, v)
    }
  }
}

///|
/// Copies the *typing* annotations from one tree node to another (used by tree
/// rewriting passes that create new nodes, upstream `Context.copyAnnotations`).
/// Annotations the target already has are kept: a pass that replaced a node
/// with a more specific one wins over the node it replaces.
///
/// The elaboration annotations of `ExplicitCapabilities` are deliberately not
/// copied: they are *instructions* — "bind a capability for this block", "pass
/// these implicit arguments here" — and the hook that replaces the node has
/// already carried them out. Copying them would make a second traversal of the
/// same subtree (handler implementations are rewritten by `TryHandle` on top of
/// the generic traversal) apply them twice, e.g. adding a capability parameter
/// to a block literal twice and thus generating JavaScript with duplicate
/// parameter names.
fn Context::copy_annotations(self : Context, from : Int32, to : Int32) -> Unit {
  guard from != to else { return }
  copy_entry(self.symbols, self.symbols, from, to)
  copy_entry(self.value_types, self.value_types, from, to)
  copy_entry(self.block_types, self.block_types, from, to)
  copy_entry(self.captures, self.captures, from, to)
  copy_entry(self.effects, self.effects, from, to)
  copy_entry(self.type_arguments, self.type_arguments, from, to)
}

///|
/// Whether the target backend enables the feature flag `flag`
/// (`Config.feature_flags`): an extern body is only used when the flag it
/// carries is supported.
pub fn Context::supports(self : Context, flag : String) -> Bool {
  self.config.feature_flags.contains(flag)
}

// The result of the namer phase
// -----------------------------

///|
/// Publishes the module symbol produced by the namer phase.
pub fn Context::set_resolved_module(
  self : Context,
  module : @symbols.Module,
) -> Unit {
  self.resolved_module = Some(module)
}

///|
/// The module symbol produced by the namer phase, if the namer has run.
pub fn Context::resolved_module(self : Context) -> @symbols.Module? {
  self.resolved_module
}

// Capability / implicit-argument annotations
// ------------------------------------------

///|
pub fn Context::assign_bound_capabilities(
  self : Context,
  uid : Int32,
  caps : Array[Sym],
) -> Unit {
  self.bound_capabilities.set(uid, caps)
}

///|
pub fn Context::bound_capabilities_of(
  self : Context,
  uid : Int32,
) -> Array[Sym] {
  self.bound_capabilities.get(uid).unwrap_or([])
}

///|
pub fn Context::assign_implicit_value_args(
  self : Context,
  uid : Int32,
  args : Array[Term],
) -> Unit {
  self.implicit_value_args.set(uid, args)
}

///|
fn Context::implicit_value_args_of(self : Context, uid : Int32) -> Array[Term] {
  self.implicit_value_args.get(uid).unwrap_or([])
}

///|
pub fn Context::assign_implicit_block_args(
  self : Context,
  uid : Int32,
  args : Array[Term],
) -> Unit {
  self.implicit_block_args.set(uid, args)
}

///|
fn Context::implicit_block_args_of(self : Context, uid : Int32) -> Array[Term] {
  self.implicit_block_args.get(uid).unwrap_or([])
}

///|
pub fn Context::assign_call_scope(
  self : Context,
  uid : Int32,
  scope : Scope,
) -> Unit {
  self.call_scopes.set(uid, scope)
}

///|
pub fn Context::call_scope_of(self : Context, uid : Int32) -> Scope? {
  self.call_scopes.get(uid)
}

///|
pub fn Context::assign_call_imports(
  self : Context,
  uid : Int32,
  imports : @symbols.Bindings,
) -> Unit {
  self.call_imports.set(uid, imports)
}

///|
pub fn Context::call_imports_of(
  self : Context,
  uid : Int32,
) -> @symbols.Bindings? {
  self.call_imports.get(uid)
}

///|
pub fn Context::assign_call_defaults(
  self : Context,
  uid : Int32,
  defaults : @symbols.Bindings,
) -> Unit {
  self.call_defaults.set(uid, defaults)
}

///|
pub fn Context::call_defaults_of(
  self : Context,
  uid : Int32,
) -> @symbols.Bindings? {
  self.call_defaults.get(uid)
}

///|
fn Context::assign_effekt_extern(self : Context, uid : Int32) -> Unit {
  self.effekt_externs.set(uid, true)
}

///|
pub fn Context::is_effekt_extern(self : Context, uid : Int32) -> Bool {
  self.effekt_externs.get(uid).unwrap_or(false)
}

///|
pub fn Context::assign_capability_receiver(
  self : Context,
  uid : Int32,
  cap : Sym,
) -> Unit {
  self.capability_receiver.set(uid, cap)
}

///|
pub fn Context::capability_receiver_of(self : Context, uid : Int32) -> Sym? {
  self.capability_receiver.get(uid)
}

///|
pub fn Context::assign_capability_arguments(
  self : Context,
  uid : Int32,
  caps : Array[Sym],
) -> Unit {
  self.capability_arguments.set(uid, caps)
}

///|
pub fn Context::capability_arguments_of(
  self : Context,
  uid : Int32,
) -> Array[Sym] {
  self.capability_arguments.get(uid).unwrap_or([])
}

///|
pub fn Context::assign_type_arguments(
  self : Context,
  uid : Int32,
  args : Array[ValueType],
) -> Unit {
  self.type_arguments.set(uid, args)
}

///|
pub fn Context::type_arguments_of(
  self : Context,
  uid : Int32,
) -> Array[ValueType] {
  self.type_arguments.get(uid).unwrap_or([])
}

///|
pub fn Context::assign_pattern_existentials(
  self : Context,
  uid : Int32,
  params : Array[Sym],
) -> Unit {
  self.pattern_existentials.set(uid, params)
}

///|
pub fn Context::assign_unbox_parent(
  self : Context,
  uid : Int32,
  parent : UnboxParent,
) -> Unit {
  self.unbox_parents.set(uid, parent)
}

///|
pub fn Context::unbox_parent_of(self : Context, uid : Int32) -> UnboxParent? {
  self.unbox_parents.get(uid)
}

///|
pub fn Context::pattern_existentials_of(
  self : Context,
  uid : Int32,
) -> Array[Sym]? {
  self.pattern_existentials.get(uid)
}

// Diagnostics access
// ------------------

///|
/// All messages reported so far (errors, warnings, infos), in order.
pub fn Context::messages(self : Context) -> Array[Message] {
  self.messages
}
