// The type checker.
//
// Mirrors `effekt/Typer.scala` (the driver, expression / statement / definition
// checking) plus the state that upstream keeps in `Context` (`TyperOps`) and
// `Constraints`.
//
// Preconditions: all symbols are resolved by the Namer (`Context.symbol_of`)
// and every definition reachable from this module has been type checked.
//
// Postconditions: the local annotation tables are committed into the
// `Context` (inferred value / block types, effects, captures, and the
// elaboration info consumed by `ExplicitCapabilities`).

///|
/// Local annotations. Upstream keeps these in a backtrackable local table and
/// only commits them into the global DB when the phase finishes; we do the
/// same, which makes overload resolution (backtracking) sound.
///
/// The tables are persistent (`@hashmap.HashMap`): writing returns a new map
/// that shares its structure with the old one, so a `TyperState` inherits the
/// annotations of its backup without copying anything, and undoing a whole
/// overload candidate is a pointer assignment.
pub(all) struct Annotations {
  /// Inferred value types (terms, patterns, definitions).
  mut value : @hashmap.HashMap[Int32, ValueType]
  /// Inferred block types.
  mut block : @hashmap.HashMap[Int32, BlockType]
  /// Inferred effects.
  mut effect : @hashmap.HashMap[Int32, Effects]
  /// Inferred captures.
  mut capt : @hashmap.HashMap[Int32, Captures]
  /// Inferred type arguments at call sites.
  mut type_args : @hashmap.HashMap[Int32, Array[ValueType]]
  /// Capabilities a binder has to bind (see `ExplicitCapabilities`).
  mut bound_caps : @hashmap.HashMap[Int32, Array[Sym]]
  /// The capability a `Do` dispatches on.
  mut cap_receiver : @hashmap.HashMap[Int32, Sym]
  /// Call sites generated while instantiating an implicit argument. Overload
  /// resolution reports an ambiguity for those instead of picking the most
  /// specific candidate (upstream `GenerateImplicitArgs`).
  mut implicit_calls : @hashmap.HashMap[Int32, Bool]
  /// Capabilities passed to a call (bidirectional effects).
  mut cap_args : @hashmap.HashMap[Int32, Array[Sym]]
  /// Implicit value arguments inserted at a call site.
  mut impl_vargs : @hashmap.HashMap[Int32, Array[Term]]
  /// Implicit block arguments inserted at a call site.
  mut impl_bargs : @hashmap.HashMap[Int32, Array[Term]]
  /// The existential type parameters a constructor pattern binds. Every
  /// occurrence of the pattern binds its own fresh parameters, and an overload
  /// candidate re-checks the pattern it contains, so this belongs to the
  /// backtracked state: upstream #1618, where the parameters of the *last*
  /// attempt survived instead of the ones of the chosen candidate, and `#1129`
  /// reported a spurious escape.
  mut tparams : @hashmap.HashMap[Int32, Array[Sym]]
  /// Symbols the type checker resolved while checking (an overloaded call id
  /// resolved to one candidate, an implicit argument's callee). They are part
  /// of the backtrackable state: a rolled-back overload candidate must not
  /// leave its choice behind, or the *next* candidate sees a call that is no
  /// longer overloaded (upstream keeps them in the same backtracked DB).
  mut symbols : @hashmap.HashMap[Int32, Sym]
}

///|
pub fn Annotations::Annotations() -> Annotations {
  {
    value: @hashmap.HashMap::empty(),
    block: @hashmap.HashMap::empty(),
    effect: @hashmap.HashMap::empty(),
    capt: @hashmap.HashMap::empty(),
    type_args: @hashmap.HashMap::empty(),
    bound_caps: @hashmap.HashMap::empty(),
    cap_receiver: @hashmap.HashMap::empty(),
    implicit_calls: @hashmap.HashMap::empty(),
    cap_args: @hashmap.HashMap::empty(),
    impl_vargs: @hashmap.HashMap::empty(),
    impl_bargs: @hashmap.HashMap::empty(),
    tparams: @hashmap.HashMap::empty(),
    symbols: @hashmap.HashMap::empty(),
  }
}

///|
/// Everything that has to be backtracked when an overload candidate fails.
pub(all) struct TyperState {
  mut u : Unification
  mut scope : UnifScope
  mut cap_scope : CapScope
  mut current : Captures
  /// The name-based implicit arguments currently being instantiated, keyed by
  /// the name that is resolved: the number of nested instantiations and the
  /// size of the type of the last one (upstream
  /// `GenerateImplicitArgs.recursionStack`). An instantiation whose type is not
  /// smaller than the previous one counts as a recursion level; the guard in
  /// `with_implicit_guard` aborts a runaway chain.
  mut implicit_stack : Map[String, (Int32, Int32)]
  /// The typing context of symbols: value types, block types and captures. A
  /// backup shares these tables and the first write copies the one it writes
  /// (see `CowMap`).
  vt : CowMap[ValueType]
  bt : CowMap[BlockType]
  ct : CowMap[Captures]
  /// Persistent maps behind a mutable struct: a backup copies the struct, a
  /// write replaces one map (see `Annotations`).
  mut ann : Annotations
}

///|
fn TyperState::backup(self : TyperState) -> TyperState {
  {
    u: self.u.copy(),
    scope: self.scope.deep_copy(),
    // The capability scope is monotone (capabilities are only ever added), so
    // it is shared between a state and its backups: a candidate that is rolled
    // back may leave a capability behind, but the successful path binds every
    // capability it used from the enclosing frame's map anyway. Copying it
    // would orphan the frame installed by `binding_all_capabilities`, because
    // installing a successful candidate replaces the whole state.
    cap_scope: self.cap_scope,
    current: self.current,
    implicit_stack: self.implicit_stack.copy(),
    vt: self.vt.snapshot(),
    bt: self.bt.snapshot(),
    ct: self.ct.snapshot(),
    ann: { ..self.ann, },
  }
}

///|
fn UnifScope::deep_copy(self : UnifScope) -> UnifScope {
  match self {
    GlobalScope => GlobalScope
    LocalScope(ts, cs, parent) =>
      LocalScope(ts.copy(), cs.copy(), parent.deep_copy())
  }
}

///|
/// The type checker. A `Typer` is created per module and threaded through
/// every checking function (upstream passes `Context` and the current
/// `Captures` implicitly).
pub struct Typer {
  ctx : Context
  mut st : TyperState
  /// While set, diagnostics are not reported but only recorded in
  /// `muted_messages`; used to try overload candidates without side effects.
  mut muting : Bool
  /// How many error messages were recorded since the muted region was entered.
  /// A region that ends with an undecided error is only undecided if that one is
  /// its *only* error: an error of its own rejects the candidate for a reason
  /// (upstream `Try` compares against the thrown cause there).
  mut muted_errors : Int32
  /// The diagnostics that were suppressed while trying an overload candidate,
  /// with the span they were reported at: when the only candidate of a call
  /// fails, upstream reports them where they belong instead of folding them into
  /// the call's message (`Context.abortWith`).
  mut muted_messages : Array[Message]
  /// The hints that were suppressed while trying an overload candidate. They
  /// are replayed when the candidate is chosen: a hint that only a rejected
  /// candidate produced would point at code that type checks otherwise.
  mut muted_infos : Array[(Span, String)]
  /// Set when the error that ends the current muted region is not a decision: an
  /// implicit search was cut off at its depth bound, so whether the candidate
  /// would type check is unknown (upstream `Failure.Undecided`). An error of the
  /// region's own rejects the candidate for a reason even then, so only a region
  /// whose *only* error is that one is undecided (see `muted`).
  mut muted_cause_undecided : Bool
  /// The span of the tree currently being checked.
  mut focus : Span
  /// Where each fresh unification variable was created (by uid), so that an
  /// unsolved one can be reported at its own tree instead of at the definition
  /// whose scope closed last.
  type_var_spans : Map[Int32, Span]
  /// The matches whose exhaustiveness is checked after type checking (see
  /// exhaustivity.mbt).
  pending_matches : Array[PendingMatch]
  /// Set once the wellformedness pass has reported an escape: upstream's
  /// `wellformed` uses `E.abort`, so the first escaped capture or type
  /// parameter ends the pass and the remaining trees are not checked.
  mut wf_aborted : Bool
  /// The handler clause whose result is being checked (upstream's
  /// `Because.HandlerClauseResult`): a mismatch against the type of the handled
  /// statement reads better with `resume` explained than with "expected".
  mut handler_result : HandlerResult?
  /// The `main` functions of the module being checked (upstream
  /// `Context.findMain`), so that the capability frame of a definition can say
  /// that `main` cannot have effects.
  mut main_syms : Array[Sym]
}

///|
/// What a handler clause's result is checked against (upstream
/// `ErrorContext.Because.HandlerClauseResult`): the type of the handled
/// statement, the clause's `resume`, and the handled statement itself.
pub(all) struct HandlerResult {
  /// The type of the handled statement, which the clause's result has to have.
  tpe : ValueType
  resume : BlockType
  /// The handled statement itself, for the note that names its type.
  handled : Span
  /// The expression the clause body ends in: the comparison whose failure gets
  /// the explanation.
  result : Span
}

///|
pub fn Typer::Typer(ctx : Context) -> Typer {
  {
    ctx,
    st: {
      u: Unification(),
      scope: GlobalScope,
      cap_scope: GlobalCap,
      current: Captures::empty(),
      implicit_stack: Map([]),
      vt: CowMap::new(),
      bt: CowMap::new(),
      ct: CowMap::new(),
      ann: Annotations(),
    },
    muting: false,
    muted_errors: 0,
    muted_messages: [],
    muted_infos: [],
    muted_cause_undecided: false,
    focus: Span::missing(),
    type_var_spans: Map([]),
    pending_matches: [],
    wf_aborted: false,
    handler_result: None,
    main_syms: [],
  }
}

// ---------------------------------------------------------------------------
// Diagnostics
// ---------------------------------------------------------------------------

///|
fn Typer::error(self : Typer, span : Span, msg : String) -> Unit {
  self.error_message(Message::error(span, msg))
}

///|
/// Reports a fully built diagnostic (with notes and helps), honouring the
/// overload candidate muting.
fn Typer::error_message(self : Typer, msg : Message) -> Unit {
  if self.muting {
    self.muted_errors += 1
    self.muted_messages.push(msg)
  } else {
    self.ctx.report(msg)
  }
}

///|
/// Reports a warning. While a candidate of an overload resolution is checked the
/// warning is kept with the attempt: upstream discards the messages of an attempt
/// that succeeds (`Context.withMessages`), and the messages of a failing attempt
/// are part of its failure — which is how a warning every candidate reports is
/// reported once.
fn Typer::warning(self : Typer, span : Span, msg : String) -> Unit {
  if self.muting {
    self.muted_messages.push(Message::warning(span, msg))
  } else {
    self.ctx.warning(span, msg)
  }
}

///|
/// Reports a fully built warning (with notes and helps), kept with a muted
/// attempt like `warning`.
fn Typer::warning_message(self : Typer, msg : Message) -> Unit {
  if self.muting {
    self.muted_messages.push(msg)
  } else {
    self.ctx.report(msg)
  }
}

///|
fn Typer::info(self : Typer, span : Span, msg : String) -> Unit {
  if self.muting {
    self.muted_infos.push((span, msg))
  } else {
    self.ctx.info_at(span, msg)
  }
}

///|
/// Runs `f` with the diagnostics muted and returns what the region recorded —
/// `(value, failed, messages, infos, undecided)` — with the enclosing mute state
/// put back first, so that the caller may report the recorded diagnostics where
/// they belong. `failed` is the region's own verdict: `error`/`abort` set it, a
/// warning does not. `undecided` says that the region ended with an error that is
/// not a decision (upstream `Failure.Undecided`, see `abort_undecided`) and that
/// it recorded no error of its own.
///
/// `f` normally catches its own abort (that is the point of a muted region), so
/// a plain `f` keeps the call pure; one that lets the abort through still has
/// the mute state restored, because `defer` is block-scoped.
fn[T] Typer::muted(
  self : Typer,
  f : () -> T raise?,
) -> (T, Bool, Array[Message], Array[(Span, String)], Bool) raise? {
  let muting_before = self.muting
  let errors_before = self.muted_errors
  let undecided_before = self.muted_cause_undecided
  let messages_before = self.muted_messages
  let infos_before = self.muted_infos
  defer {
    self.muting = muting_before
    self.muted_errors = errors_before
    self.muted_cause_undecided = undecided_before
    self.muted_messages = messages_before
    self.muted_infos = infos_before
  }
  self.muting = true
  self.muted_errors = 0
  self.muted_cause_undecided = false
  self.muted_messages = []
  self.muted_infos = []
  let value = f()
  // The two buffers are handed out rather than copied: the `defer` above puts
  // the enclosing ones back, so nothing else can reach these any more.
  (
    value,
    self.muted_errors > 0,
    self.muted_messages,
    self.muted_infos,
    self.muted_cause_undecided && self.muted_errors == 1,
  )
}

///|
/// Reports an error and stops type checking. Generic in the result type so
/// that it can be used in any position.
fn[T] Typer::abort(
  self : Typer,
  span : Span,
  msg : String,
) -> T raise EffektError {
  self.error_message(Message::error(span, msg))
  raise EffektError::Fatal(msg)
}

///|
/// Aborts with a fully built diagnostic (upstream `E.abort(msg) { ... }`).
fn[T] Typer::abort_message(self : Typer, msg : Message) -> T raise EffektError {
  self.error_message(msg)
  raise EffektError::Fatal(msg.text)
}

///|
/// Aborts with a diagnostic that is not a *decision*: the search was cut off
/// before it could tell whether the candidate fits (upstream `Failure.Undecided`,
/// which an implicit search at its depth bound raises). An enclosing candidate
/// that ends with it is undecided too, so it competes with the candidates that do
/// type check instead of losing against them; an error recorded before it takes
/// that away again (see `muted`).
fn[T] Typer::abort_undecided(
  self : Typer,
  msg : Message,
) -> T raise EffektError {
  self.muted_cause_undecided = true
  self.abort_message(msg)
}

///|
fn[T] Typer::panic(self : Typer, msg : String) -> T raise EffektError {
  if self.muting {
    self.muted_errors += 1
    self.muted_messages.push(Message::error(self.focus, msg))
  } else {
    self.ctx.info("Internal compiler error: \{msg}")
  }
  raise EffektError::Internal(msg)
}

// ---------------------------------------------------------------------------
// Symbols and the typing context
// ---------------------------------------------------------------------------

///|
/// Records the symbol a tree node was resolved to (upstream
/// `Context.annotateSymbol`). Local to the typer so that a rolled-back overload
/// candidate does not leave its choice behind; `commit` flushes the table into
/// the `Context`.
fn Typer::assign_symbol(self : Typer, uid : Int32, sym : Sym) -> Unit {
  self.st.ann.symbols = self.st.ann.symbols.insert(uid, sym)
}

///|
/// The symbol of a tree node: the one the type checker resolved (local,
/// backtrackable) or the one the namer bound.
fn Typer::symbol_of_opt(self : Typer, uid : Int32) -> Sym? {
  if self.st.ann.symbols.get(uid) is Some(s) {
    Some(s)
  } else {
    self.ctx.symbol_of(uid)
  }
}

///|
/// The symbol of a reference. `what` is used in the diagnostic.
fn Typer::symbol_of(
  self : Typer,
  uid : Int32,
  what : String,
) -> Sym raise EffektError {
  if self.symbol_of_opt(uid) is Some(s) {
    s
  } else {
    self.panic("No symbol resolved for \{what} (uid \{uid})")
  }
}

///|
fn Typer::symbol_of_id(self : Typer, id : IdRef) -> Sym raise EffektError {
  self.symbol_of(id.uid, id.name)
}

///|
/// Like `symbol_of_id`, but returns `None` instead of reporting an error.
fn Typer::symbol_of_id_opt(self : Typer, id : IdRef) -> Sym? {
  self.symbol_of_opt(id.uid)
}

///|
fn Typer::symbol_of_def(self : Typer, id : IdDef) -> Sym raise EffektError {
  self.symbol_of(id.uid, id.name)
}

///|
/// Types of a symbol are looked up in the local typing context first and then
/// on the symbol itself (definitions of already checked dependencies).
pub fn Typer::bind_value(self : Typer, s : Sym, t : ValueType) -> Unit {
  self.st.vt.set(s.uid(), t)
}

///|
pub fn Typer::bind_block(self : Typer, s : Sym, t : BlockType) -> Unit {
  self.st.bt.set(s.uid(), t)
}

///|
pub fn Typer::bind_capture(self : Typer, s : Sym, c : Captures) -> Unit {
  self.st.ct.set(s.uid(), c)
}

///|
fn symbol_value_type(s : Sym) -> ValueType? {
  match s {
    @symbols.Sym::ValueParam(p) => p.tpe
    @symbols.Sym::ValBinder(v) => v.tpe
    @symbols.Sym::RegBinder(r) => r.tpe
    @symbols.Sym::VarBinder(v) => v.tpe
    @symbols.Sym::Hole(_) => Some(t_bottom())
    _ => None
  }
}

///|
fn symbol_block_type(s : Sym) -> BlockType? {
  match s {
    @symbols.Sym::BlockParam(p) => p.tpe
    @symbols.Sym::ExternResource(r) => Some(r.tpe)
    _ => s.annotated_type()
  }
}

///|
/// Types of a symbol are looked up in the local typing context first, then on
/// the symbol itself (declared annotations), and finally in the context
/// annotations committed by the module that *defined* it. The last step is what
/// makes a definition without an explicit result type usable across modules:
/// its inferred type was recorded by its own module's `commit`.
fn Typer::lookup_first_value(self : Typer, s : Sym) -> ValueType? {
  if self.st.vt.get(s.uid()) is Some(t) {
    Some(t)
  } else if symbol_value_type(s) is Some(t) {
    Some(t)
  } else {
    self.ctx.value_type_of(s.uid())
  }
}

///|
pub fn Typer::lookup_value(
  self : Typer,
  s : Sym,
) -> ValueType raise EffektError {
  if self.lookup_first_value(s) is Some(t) {
    t
  } else {
    self.abort(
      s.decl(),
      "Cannot find type for \{s.name().name} -- forward uses and recursive functions need annotated return types.",
    )
  }
}

///|
pub fn Typer::lookup_block(
  self : Typer,
  s : Sym,
) -> BlockType raise EffektError {
  if self.st.bt.get(s.uid()) is Some(t) {
    t
  } else if symbol_block_type(s) is Some(t) {
    t
  } else if self.ctx.block_type_of(s.uid()) is Some(t) {
    t
  } else if s.name().name == "resume" {
    // Upstream `lookupFunctionType`: `resume` has no type outside a
    // `try … with`, most commonly because the object literal that
    // contains it is not an operation clause.
    self.abort_message(
      Message::error(self.focus, "Cannot find `resume`.").help(
        "Maybe you are trying to resume inside of an object literal and not as part of `try { ... } with ...`?",
      ),
    )
  } else {
    self.abort(s.decl(), "Cannot find type for \{s.name().name}.")
  }
}

///|
fn Typer::lookup_function_type(
  self : Typer,
  s : Sym,
) -> BlockType raise EffektError {
  let t = self.st.u.prune_block(self.lookup_block(s))
  guard t is @symbols.BlockType::FunctionType(_, _, _, _, _, _) else {
    self.abort(s.decl(), "Expected function type, but got \{t}.")
  }
  t
}

///|
pub fn Typer::lookup_capture(self : Typer, s : Sym) -> Captures {
  if self.st.ct.get(s.uid()) is Some(c) {
    c
    // A definition of another module was checked by its own `Typer`; its
    // capture was committed to the context (upstream keeps the bindings of
    // every module in one place). Without this fallback a callee from the
    // standard library looks pure: `println` is an extern whose default
    // capture is `{io}`, and every library function calling it stores that
    // capture only in its own module's state.
  } else if self.ctx.capture_of(s.uid()) is Some(c) {
    c
  } else {
    match s {
      @symbols.Sym::BlockParam(p) =>
        @symbols.Captures::CaptureSetOf([p.capture])
      @symbols.Sym::ExternResource(r) =>
        @symbols.Captures::CaptureSetOf([r.capture])
      @symbols.Sym::VarBinder(v) => @symbols.Captures::CaptureSetOf([v.capture])
      // A reference binder's region is the *block symbol* that introduced
      // the region (`Binding.Alloc` needs it), but the capture the type
      // checker allocates into is that symbol's own capture parameter.
      @symbols.Sym::RegBinder(r) => self.lookup_capture(r.region)
      @symbols.Sym::ExternFunction(f) =>
        @symbols.Captures::CaptureSetOf(f.capture)
      _ => Captures::empty()
    }
  }
}

// ---------------------------------------------------------------------------
// Annotations
// ---------------------------------------------------------------------------

///|
fn Typer::annotate_value(self : Typer, uid : Int32, t : ValueType) -> Unit {
  self.st.ann.value = self.st.ann.value.insert(uid, t)
}

///|
fn Typer::annotate_block(self : Typer, uid : Int32, t : BlockType) -> Unit {
  self.st.ann.block = self.st.ann.block.insert(uid, t)
}

///|
fn Typer::annotate_effects(self : Typer, uid : Int32, e : Effects) -> Unit {
  self.st.ann.effect = self.st.ann.effect.insert(uid, e)
}

///|
fn Typer::annotate_capture(self : Typer, uid : Int32, c : Captures) -> Unit {
  self.st.ann.capt = self.st.ann.capt.insert(uid, c)
}

// ---------------------------------------------------------------------------
// Unification scopes and capabilities
// ---------------------------------------------------------------------------

///|
fn Typer::fresh_type_var(self : Typer, underlying : Sym) -> Sym {
  let x = self.st.u.fresh_type_var(underlying)
  self.st.scope.register_type_var(x)
  // Remember where the variable came from: if it is still unsolved when its
  // scope closes, the error belongs at that tree, not at the definition whose
  // scope happened to close (upstream reports it at `Context.rangeOf(focus)`
  // of the instantiation, e.g. the call site).
  self.type_var_spans.set(x.uid(), self.focus)
  x
}

///|
fn Typer::fresh_capt_var(self : Typer, role : String) -> Sym {
  let x = self.st.u.fresh_capt_var(role)
  self.st.scope.register_capt_var(x)
  x
}

///|
fn[T] Typer::with_unification_scope(
  self : Typer,
  additional : Array[Sym],
  f : () -> T raise EffektError,
) -> T raise EffektError {
  let parent = self.st.scope
  self.st.scope = LocalScope([], [], parent)
  let result = f() catch {
    EffektError::Fatal(m) => {
      self.st.scope = parent
      raise EffektError::Fatal(m)
    }
    EffektError::Internal(m) => {
      self.st.scope = parent
      raise EffektError::Internal(m)
    }
  }
  // An overload candidate that failed in between installed a *copy* of the
  // whole scope chain (`TyperState::backup` deep-copies it), so the scope that
  // was opened above is stale: variables created after the rollback went into
  // the live copy. Read the variables from the scope that is current now — it
  // is this one, because nested scopes are balanced — and restore its parent.
  let inner = self.st.scope
  self.st.scope = inner.parent()
  // Unification variables that went out of scope are solved (captures) or
  // reported (types).
  let capts = inner.capt_vars() + additional
  for msg in self.st.u.solve_all(capts) {
    self.error(self.focus, msg)
  }
  for x in inner.type_vars() {
    if !self.st.u.types.contains(x.uid()) {
      let underlying = self.st.u.underlying(x)
      let span = self.type_var_spans.get(x.uid()).unwrap_or(self.focus)
      self.error(
        span,
        "Cannot infer type argument \{underlying.name().name}, maybe consider annotating it?",
      )
    }
  }
  result
}

///|
/// Creates a capability for the given effect and binds it.
fn Typer::fresh_capability_for(
  self : Typer,
  tpe : BlockType,
  capt : Sym,
) -> Sym {
  let name = match tpe {
    @symbols.BlockType::InterfaceType(c, _) => c.name()
    @symbols.BlockType::FunctionType(_, _, _, _, _, _) => Name::local("cap")
  }
  let param = Sym::block_param(name, Some(tpe), capt, false, Span::missing())
  self.bind_block(param, tpe)
  self.bind_capture(param, @symbols.Captures::CaptureSetOf([capt]))
  param
}

///|
/// The capture a binder contributes: a capability's own capture parameter, or
/// the `LexicalRegion` of a mutable variable (upstream `Symbol.capture`). The
/// variable itself is a different symbol, and the use sites flow the region, so
/// subtracting the binder would leave the region behind.
fn capture_of_capability(cap : Sym) -> Sym {
  match cap {
    @symbols.Sym::BlockParam(p) => p.capture
    @symbols.Sym::ExternResource(r) => r.capture
    @symbols.Sym::VarBinder(v) => v.capture
    _ => cap
  }
}

///|
/// Unifies the interface arguments of an effect with those of the capability
/// bound for it (upstream `C.requireSubtype`): `do Go()` performs `Go[?T]`, and
/// the capability in scope is `Go[String]`, which solves `?T` before the effect
/// has to be concrete.
fn Typer::unify_capability_interface(
  self : Typer,
  target : BlockType,
  cap : Sym,
) -> Unit raise EffektError {
  let (ctor, args) = match self.st.u.prune_block(target) {
    @symbols.BlockType::InterfaceType(c, a) => (c, a)
    _ => return
  }
  guard capability_type(cap) is Some(cap_tpe) else { return }
  let cap_tpe = self.st.u.prune_block(cap_tpe)
  guard cap_tpe is @symbols.BlockType::InterfaceType(c2, args2) &&
    ctor == c2 &&
    args.length() == args2.length() else {
    return
  }
  for i in 0..<args.length() {
    self.unify_value_types(
      args[i],
      args2[i],
      MergeTypes(self.st.u.prune_value(args[i]), args2[i], NoArms),
    )
  }
}

///|
/// One capability a search tried, and why it did not fit (upstream's
/// `(candidate, failure)` pair).
priv struct TriedCapability {
  /// The frame that bound the capability, which is where it is shown.
  frame : CapScope
  cap : Sym
  errors : Array[Message]
}

///|
/// Whether the capability `cap` can be the one an effect of type `target`
/// performs (upstream `Context.tryCapability`): the interface types are unified
/// in a region that is rolled back again, so nothing is recorded — the caller
/// commits the unification of the capability it picked. `None` means it fits;
/// otherwise the diagnostics of the failed unification, which is what a
/// candidate of a resolution that failed shows.
fn Typer::try_capability(
  self : Typer,
  target : BlockType,
  cap : Sym,
) -> Array[Message]? {
  guard capability_type(cap) is Some(cap_tpe) else { return None }
  let before = self.st.backup()
  let (_, failed, messages, _, _) = self.muted(() => {
    self.unify_block_types(target, cap_tpe, ExpectedBlock(target, cap_tpe)) catch {
      _ => ()
    }
  })
  // Trying a capability leaves no trace: the state is put back before the
  // recorded diagnostics are handed out.
  self.st = before
  if failed {
    Some(messages)
  } else {
    None
  }
}

///|
/// Takes the capability a search settled on: unifying the interface for real is
/// what solves type arguments the effect may still have, and the effect that is
/// *performed* is the capability's type — which has to be concrete, because the
/// request may still have unknowns the capability solved (`pos/issue1211a`).
fn Typer::commit_capability(
  self : Typer,
  target : BlockType,
  cap : Sym,
  span : Span,
) -> Unit raise EffektError {
  self.unify_capability_interface(target, cap)
  if capability_type(cap) is Some(t) {
    self.assert_concrete_effect(self.st.u.prune_block(t), span)
  }
}

///|
/// How a capability reads as the candidate of an effect that did not resolve to
/// it: the line the handler bound it at, or its type when the binding has no
/// syntax of its own (upstream `CapabilityScope.candidate`).
fn capability_candidate(
  frame : CapScope,
  cap : Sym,
  errors : ArrayView[Message],
) -> Candidate {
  let text = if capability_type(cap) is Some(t) {
    "\{t}"
  } else {
    cap.name().name
  }
  { text, declaration: frame.place_of(cap), errors: errors.to_owned(), }
}

///|
/// The capability an effect of type `tpe` resolves to.
///
/// Capabilities are found like overloads (upstream `CapabilityScope`): from the
/// innermost scope outwards, the first scope with capabilities of the effect's
/// interface that *fit* wins, and exactly one may fit there. Trying a capability
/// is undone; only the winner is unified for real, which is what solves type
/// arguments an effect may still have — `result { action(candidate) }` binds
/// `Exception[?E]`, and the block's body then performs `Exception[E]`.
///
/// A capability that does not fit is not discarded quietly: when nothing fits,
/// the capabilities that were tried are the explanation (upstream
/// `CapabilityResolution`), which is what `neg/capabilities/other_types` reads.
fn Typer::capability_for(
  self : Typer,
  tpe : BlockType,
  span : Span,
) -> Sym raise EffektError {
  let target = self.st.u.prune_block(tpe)
  // An effect that is not an interface type (a function type used as one) has
  // no handler.
  guard target is @symbols.BlockType::InterfaceType(_, _) else {
    self.abort(span, "Effect \{tpe} is not allowed in this context.")
  }
  let frames = self.st.cap_scope.reached()
  // The capabilities that were tried and did not fit, innermost frame first
  // (upstream's `Outcome.Failed`).
  let tried : Array[TriedCapability] = []
  for frame in frames {
    let candidates = frame.candidates_for(target)
    if candidates.is_empty() {
      continue
    }
    let fits : Array[Sym] = []
    for cap in candidates {
      if self.try_capability(target, cap) is Some(errors) {
        tried.push({ frame, cap, errors, })
      } else {
        fits.push(cap)
      }
    }
    if fits.length() == 1 {
      self.commit_capability(target, fits[0], span)
      return fits[0]
    }
    if fits.length() > 1 {
      // Two capabilities of one interface in one scope: which one is meant is
      // decided by its type arguments, so several that fit are ambiguous.
      let mut msg = Message::error(span, "Ambiguous effect \{target}.")
      msg = msg.details([
        "There are multiple handlers in scope, which all could handle it:",
      ])
      msg = msg.candidates(
        fits.map(cap => capability_candidate(frame, cap, [])),
      )
      self.abort_message(msg)
    }
  }
  // No frame has a capability that fits. The scope of an unannotated function
  // hands out a fresh one; otherwise the effect is not handled here.
  if frames.last() is Some(CapScope::BindAll(_, _, _) as frame) {
    let cap = self.fresh_capability_for(
      target,
      Sym::capture_param(effect_name(target)),
    )
    frame.bind_fresh_capability(cap)
    // The capability keeps the request's type *as far as it is known*, unknowns
    // included (upstream `CapabilityScope`: "a capability's type may contain
    // unknowns"). A later use of the same interface finds this capability as a
    // candidate and unifying with it is what solves the unknowns — that is the
    // reuse `pos/capabilities/merge_unknown` is about.
    return cap
  }
  let mut note : @util.Subdiagnostic? = None
  if frames.last() is Some(frame) {
    note = frame.binding_note()
  }
  // The only capability that was tried is unified for real, so that the reason
  // it does not fit is reported (upstream `capabilityFor`, `Failed` with one
  // candidate).
  if tried.length() == 1 {
    self.commit_capability(target, tried[0].cap, span)
    return tried[0].cap
  }
  let mut msg = Message::error(
    span,
    "Effect \{target} is not allowed in this context.",
  )
  if !tried.is_empty() {
    msg = msg.details([
      "There are handlers for it in scope, but for other types:",
    ])
    msg = msg.candidates(
      tried.map(t => capability_candidate(t.frame, t.cap, t.errors)),
    )
  }
  if note is Some(note) {
    msg = msg.subdiagnostics([note])
  }
  self.abort_message(msg)
}

///|
/// Binds `caps` and runs `f` with a capability scope that resolves their
/// effects to them. `frame` says where the capabilities were written, which is
/// what a diagnostic that could not resolve an effect to one of them shows.
fn[T] Typer::binding_capabilities(
  self : Typer,
  uid : Int32,
  caps : Array[Sym],
  frame : CapabilityFrame,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  self.binding_capability_frame(uid, caps, frame, false, f)
}

///|
/// Binds the capabilities of the effects a definition *declares* it performs.
/// The frame is a `BindDeclared`, not a handler: an implementation created in
/// the definition's body gets a capability of its own for those effects instead
/// of capturing the definition's (`pos/issue603/issue603_5`), while the effect
/// still resolves to the declared one inside the body.
fn[T] Typer::binding_declared_capabilities(
  self : Typer,
  uid : Int32,
  caps : Array[Sym],
  frame : CapabilityFrame,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  self.binding_capability_frame(uid, caps, frame, true, f)
}

///|
fn[T] Typer::binding_capability_frame(
  self : Typer,
  uid : Int32,
  caps : Array[Sym],
  frame : CapabilityFrame,
  declared : Bool,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  self.bind_capabilities(uid, caps)
  let parent = self.st.cap_scope
  self.st.cap_scope = if declared {
    BindDeclared(caps.copy(), frame, parent)
  } else {
    BindSome(caps.copy(), frame, parent)
  }
  let result = f()
  self.st.cap_scope = parent
  result
}

///|
/// Binds capabilities and remembers them for `ExplicitCapabilities`.
fn Typer::bind_capabilities(
  self : Typer,
  uid : Int32,
  caps : Array[Sym],
) -> Unit raise EffektError {
  let types : Array[BlockType] = []
  for cap in caps {
    // A capability handed out by `CapScope::capability_for` has never been
    // registered in the typing context (the scope cannot reach it); take the
    // type from the symbol and register it.
    if capability_type(cap) is Some(t) {
      self.bind_block(cap, t)
      types.push(self.st.u.prune_block(t))
    } else {
      self.panic("Capability type needs to be known.")
    }
  }
  // Upstream checks concreteness in `InferredEffects.canonical`
  // (`assertOrderable`): an interface that occurs more than once in the set is
  // ordered by its type arguments, so those have to be known. A single
  // interface may stay open — binding it is what *makes* its arguments known
  // later (`result { action(candidate) }` infers `E` from the block's body).
  let span = if self.focus.is_missing() {
    caps.get(0).map(c => c.decl()).unwrap_or(self.focus)
  } else {
    self.focus
  }
  self.assert_orderable(types, span)
  self.st.ann.bound_caps = self.st.ann.bound_caps.insert(uid, caps)
}

///|
/// Fails when an interface occurs more than once among `effs` and its type
/// arguments are not concrete (upstream `assertOrderable`).
fn Typer::assert_orderable(
  self : Typer,
  effs : ArrayView[BlockType],
  span : Span,
) -> Unit raise EffektError {
  let seen : Map[Int32, Int32] = Map([])
  for eff in effs {
    if eff is @symbols.BlockType::InterfaceType(c, _) {
      seen.set(c.uid(), seen.get(c.uid()).unwrap_or(0) + 1)
    }
  }
  for eff in effs {
    if eff is @symbols.BlockType::InterfaceType(c, _) &&
      seen.get(c.uid()).unwrap_or(0) > 1 {
      self.assert_concrete_effect(eff, span)
    }
  }
}

///|
/// Runs `f` with a fresh `BindAll` frame: all effects are handled by the
/// enclosing definition, capabilities are created on demand.
fn[T] Typer::binding_all_capabilities(
  self : Typer,
  uid : Int32,
  f : () -> T raise EffektError,
) -> (T, Array[Sym]) raise EffektError {
  let parent = self.st.cap_scope
  let caps : Array[Sym] = []
  self.st.cap_scope = BindAll(caps, CapabilityFrame::anonymous(), parent)
  let result = f()
  // Installing a successful overload candidate replaces the whole state, so the
  // frame installed above is not necessarily the one that is current now; read
  // the capabilities back from the live frame. (The capability scope itself is
  // shared between a state and its backups, so this is normally the very same
  // frame.)
  let (caps, frame_parent) = match self.st.cap_scope {
    BindAll(caps, _, parent) => (caps, parent)
    _ => (caps, parent)
  }
  self.st.cap_scope = frame_parent
  self.st.ann.bound_caps = self.st.ann.bound_caps.insert(uid, [])
  (result, caps)
}

///|
/// The capability of `caps` that was created for exactly the effect `tpe`
/// (upstream keeps the capabilities of a definition and looks the effects up by
/// their type). The types are pruned on both sides: a capability created while
/// its effect still had an unsolved type argument is the one the body used, and
/// the argument has been solved since.
fn Typer::capability_bound_for(
  self : Typer,
  caps : ArrayView[Sym],
  tpe : BlockType,
) -> Sym? {
  let key = interface_key(self.st.u.prune_block(tpe))
  let mut found : Sym? = None
  for cap in caps {
    if capability_type(cap) is Some(t) &&
      interface_key(self.st.u.prune_block(t)) == key {
      found = Some(cap)
    }
  }
  found
}

// ---------------------------------------------------------------------------
// Captures
// ---------------------------------------------------------------------------

///|
fn[T] Typer::flowing_into(
  self : Typer,
  c : Captures,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  let saved = self.st.current
  self.st.current = c
  defer {
    self.st.current = saved
  }
  f()
}

///|
fn Typer::using_capture(self : Typer, c : Captures) -> Unit {
  self.require_subregion(c, self.st.current, self.focus)
}

///|
fn Typer::using_capture_without(
  self : Typer,
  c : Captures,
  filter : ArrayView[Sym],
) -> Unit {
  self.flows_into_without(c, self.st.current, filter, self.focus)
}

///|
fn Typer::flows_into(
  self : Typer,
  from : Captures,
  to : Captures,
  span : Span,
) -> Unit {
  self.require_subregion(from, to, span)
}

///|
fn Typer::flows_into_without(
  self : Typer,
  from : Captures,
  to : Captures,
  filter : ArrayView[Sym],
  span : Span,
) -> Unit {
  let from = self.without(from, filter)
  self.require_subregion(from, to, span)
}

///|
/// `caps - others`
fn Typer::without(
  self : Typer,
  caps : Captures,
  others : ArrayView[Sym],
) -> Captures {
  guard !others.is_empty() else { return caps }
  match caps {
    @symbols.Captures::CaptureSetOf(cs) =>
      @symbols.Captures::CaptureSetOf(cs.filter(c => !others.contains(c)))
    @symbols.Captures::CaptVar(x) => {
      // Upstream `Unification.without` links the two variables *both* ways
      // (`Constraints.connect(y, x, others)`): what `x` carries, minus the
      // excluded captures, flows into the result, and the result flows back
      // into `x`. A link here is one-directional (`lo - filter <: hi`), so both
      // directions have to be added explicitly — with only the reverse one
      // (`y - others <: x`) the result stays empty and every capture of an
      // unsolved `x` is lost, which is how an effect that a definition performs
      // without declaring it used to escape unnoticed.
      let y = self.fresh_capt_var("without")
      ignore(self.st.u.link_and_propagate(x.uid(), y.uid(), others.to_owned()))
      ignore(self.st.u.link_and_propagate(y.uid(), x.uid(), others.to_owned()))
      @symbols.Captures::CaptVar(y)
    }
  }
}

///|
/// What checking `from <: to` decided. The two callers below report it
/// differently, which is the only thing that differs between them.
priv enum SubregionCheck {
  /// nothing to check: the two sides are the same, or `from` is empty
  Consistent
  /// `from` has captures that `to` does not allow
  NotAllowed(Array[Sym], Captures)
  /// the constraint solver rejected the bound; the message carries no context of
  /// its own, so how it is reported is up to the caller
  Rejected(String)
}

///|
/// The verdict for a diagnostic of the constraint solver: it rejected the bound,
/// or there was nothing to reject.
fn rejected_or_consistent(diagnostic : String?) -> SubregionCheck {
  if diagnostic is Some(msg) {
    Rejected(msg)
  } else {
    Consistent
  }
}

///|
/// The diagnosis for captures that the allowed set does not have.
fn not_allowed_message(not_allowed : Array[Sym], to : Captures) -> String {
  "Used captures \{@symbols.Captures::CaptureSetOf(not_allowed)} are not in the allowed set \{to}"
}

///|
/// `from <: to`, mirrored from `Unification.requireSubregion`, as a decision that
/// the caller reports.
fn Typer::check_subregion(
  self : Typer,
  from : Captures,
  to : Captures,
) -> SubregionCheck {
  let from = self.st.u.prune_captures(from)
  let to = self.st.u.prune_captures(to)
  guard from != to else { return Consistent }
  match (from, to) {
    (@symbols.Captures::CaptureSetOf(ls), _) if ls.is_empty() => Consistent
    (@symbols.Captures::CaptureSetOf(ls), @symbols.Captures::CaptureSetOf(us)) => {
      let not_allowed = ls.filter(c => !us.contains(c))
      if not_allowed.is_empty() {
        Consistent
      } else {
        NotAllowed(not_allowed, to)
      }
    }
    (@symbols.Captures::CaptVar(x), @symbols.Captures::CaptureSetOf(us)) =>
      rejected_or_consistent(self.st.u.require_upper(us, x))
    (@symbols.Captures::CaptureSetOf(ls), @symbols.Captures::CaptVar(y)) =>
      rejected_or_consistent(self.st.u.require_lower(ls, y))
    (@symbols.Captures::CaptVar(x), @symbols.Captures::CaptVar(y)) =>
      rejected_or_consistent(self.st.u.link_and_propagate(x.uid(), y.uid(), []))
  }
}

///|
/// `require_subregion` with an error context: a capture that is not allowed is
/// reported as a *note* of the surrounding comparison (upstream's
/// `requireSubregion(c1, c2, ctx)`).
///
/// The two capture *variables* are a different matter: registering a bound only
/// detects the conflict later, in the constraint solver, and upstream's
/// `Constraints.checkConsistency` aborts with a diagnostic that has no context
/// at all — `Not allowed {io}` at the current focus, not a note of a claim.
/// That abort is the one thing this reporting differs in from
/// `require_subregion`, which reports every violation at its span.
fn Typer::require_subregion_ctx(
  self : Typer,
  from : Captures,
  to : Captures,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  match self.check_subregion(from, to) {
    Consistent => ()
    NotAllowed(not_allowed, to) =>
      self.error_issue(not_allowed_message(not_allowed, to), ctx)
    Rejected(msg) => self.abort_issue_plain(msg)
  }
}

///|
/// `from <: to`, reported at `span`.
fn Typer::require_subregion(
  self : Typer,
  from : Captures,
  to : Captures,
  span : Span,
) -> Unit {
  match self.check_subregion(from, to) {
    Consistent => ()
    NotAllowed(not_allowed, to) =>
      self.error(span, not_allowed_message(not_allowed, to))
    Rejected(msg) => self.error(span, msg)
  }
}

// ---------------------------------------------------------------------------
// Wellformedness of inferred types
// ---------------------------------------------------------------------------

///|
/// Effects need to be fully known before capabilities are passed for them.
fn Typer::assert_concrete_effect(
  self : Typer,
  eff : BlockType,
  span : Span,
) -> Unit raise EffektError {
  let eff = self.st.u.prune_block(eff)
  let unknowns = self.unknowns_block(eff)
  if !unknowns.is_empty() {
    let mut msg = Message::error(
      span,
      "Effects need to be fully known, but effect \{eff}'s type parameter(s) \{unknowns.join(", ")} could not be inferred.",
    )
    msg = msg.help("Maybe try annotating them?")
    // Upstream's `assertConcreteEffect` hints at the concrete interfaces of
    // the same effect that *are* in scope (see
    // `examples/neg/lexical_capability_selection_*`); an interface that still
    // has unsolved type arguments is not a hint.
    for hint in self.st.cap_scope.relevant_in_scope_for(eff) {
      if self.unknowns_block(hint).is_empty() {
        msg = msg.help(
          "Did you mean to use an operation of the concrete interface \{hint}?",
        )
      }
    }
    self.abort_message(msg)
  }
}

///|
fn Typer::assert_concrete_function(
  self : Typer,
  id : IdDef,
  span : Span,
  tpe : BlockType,
) -> Unit raise EffektError {
  if !self.unknowns_block(tpe).is_empty() {
    // Upstream reports this at the definition (its focus), whose span is a
    // point there: the caret underlines the `def`, not the name.
    self.abort(
      span.at_start(),
      "Cannot fully infer type for \{id.name}: \{tpe}",
    )
  }
}

///|
/// The names of type unification variables occurring in a type.
///
/// The type is pruned first: a unification variable that has already been
/// solved is *concrete* and must not be reported (upstream always inspects
/// substituted types).
fn Typer::unknowns_value(self : Typer, t : ValueType) -> Array[String] {
  match self.st.u.prune_value(t) {
    @symbols.ValueType::ValueTypeRef(x) =>
      if self.st.u.is_type_var(x) {
        let u = self.st.u.underlying(x)
        [u.name().name]
      } else {
        []
      }
    @symbols.ValueType::ValueTypeApp(_, args) => {
      let out = args.map(a => self.unknowns_value(a)).flatten()
      out
    }
    @symbols.ValueType::BoxedType(b, c) =>
      self.unknowns_block(b) + self.unknowns_captures(c)
  }
}

///|
fn Typer::unknowns_block(self : Typer, t : BlockType) -> Array[String] {
  match self.st.u.prune_block(t) {
    @symbols.BlockType::InterfaceType(_, args) => {
      let out = args.map(a => self.unknowns_value(a)).flatten()
      out
    }
    @symbols.BlockType::FunctionType(_, capts, vps, bps, ret, effs) => {
      let out = vps.map(v => self.unknowns_value(v)).flatten()
      for b in bps {
        out.append(self.unknowns_block(b))
      }
      for e in effs.effects {
        out.append(self.unknowns_block(e))
      }
      for c in capts {
        out.append(self.unknowns_captures(c))
      }
      out.append(self.unknowns_value(ret))
      @util.dedup(out)
    }
  }
}

///|
fn Typer::unknowns_captures(self : Typer, c : Captures) -> Array[String] {
  match c {
    @symbols.Captures::CaptVar(x) =>
      if self.st.u.capts.contains(x.uid()) {
        []
      } else {
        [x.name().name]
      }
    @symbols.Captures::CaptureSetOf(_) => []
  }
}

// ---------------------------------------------------------------------------
// The driver
// ---------------------------------------------------------------------------

///|
/// Type-checks the (already name-resolved) module. Annotations (inferred
/// types, effects, capture sets) are written into `context`.
///
/// Upstream's pipeline is `Parser andThen Namer andThen UnboxInference andThen
/// Typer`, so the caller is expected to pass the tree returned by
/// `unbox_inference`. To stay robust when a caller drops that result (and type
/// checks the original tree anyway), unboxing is repeated here and the
/// rewritten definitions are written back into `module` — the `defs` array is
/// mutated in place, so the caller's module (and everything downstream that
/// walks it) sees the rewritten tree together with the annotations produced
/// below.
pub fn typecheck(
  module : ModuleDecl,
  context : Context,
) -> Unit raise EffektError {
  let rewritten = unbox_inference(module, context)
  context.set_phase("typer")
  if rewritten.defs.length() == module.defs.length() {
    for i in 0..<rewritten.defs.length() {
      module.defs[i] = rewritten.defs[i]
    }
  }
  // Upstream's `UnboxInference` is a phase of its own and returns `None` when it
  // reported errors, so the type checker never sees the tree. A program that
  // uses a computation as a value gets the unbox diagnostic, not a type error on
  // top of it.
  guard !context.has_errors() else { return }
  let t = Typer(context)
  t.check_module(rewritten)
}

///|
fn Typer::check_module(
  self : Typer,
  module : ModuleDecl,
) -> Unit raise EffektError {
  // The `main` functions of the module, for the explanation a definition's
  // capabilities give (upstream `Context.isMain`, which looks up `findMain`).
  self.main_syms = []
  collect_mains(self.ctx, module.defs, self.main_syms)
  // (1) pre-check: store the annotated types of all definitions, so that
  // mutually recursive and forward references work.
  for d in module.defs {
    self.precheck_def(d)
  }
  // (2) check
  for d in module.defs {
    let res = self.synth_def(d)
    if res.effs.non_empty() {
      self.error(d.span, "Unhandled effects \{res.effs}")
    }
  }
  self.commit()
  // Upstream checks exhaustivity in its wellformedness phase, which only runs
  // when the typer did not report anything: a pattern-match error already
  // explains why a match is not exhaustive, so `examples/neg/patternmatch`
  // does not get the "missing case" diagnostic on top.
  self.ctx.set_phase("wellformedness")
  if !self.ctx.has_errors() {
    self.check_pending_matches()
  }
  self.check_capture_escapes(module)
  self.ctx.set_phase("typer")
  self.check_main(module)
}

///|
/// Commits the local annotations into the context, applying the final
/// substitution (upstream `commitTypeAnnotations`).
///
/// Two kinds of annotations are committed, both keyed by uid (nodes and
/// symbols draw from the same `fresh_uid` counter, so they never collide):
///   - the *typing context*: the type and capture of every symbol that was
///     bound while checking. Later phases look symbols up this way, e.g.
///     `context.block_type_of(resume.uid())` in the core transformation.
///   - the inferred types / effects / captures of tree nodes, plus the
///     elaboration info consumed by `ExplicitCapabilities`.
fn Typer::commit(self : Typer) -> Unit {
  let u = self.st.u
  // the typing context (symbols)
  for uid, t in self.st.vt {
    self.ctx.assign_value_type(uid, u.prune_value(t))
  }
  for uid, t in self.st.bt {
    self.ctx.assign_block_type(uid, u.prune_block(t))
  }
  for uid, c in self.st.ct {
    self.ctx.assign_capture(uid, u.prune_captures(c))
  }
  // inferred annotations (tree nodes)
  for uid, t in self.st.ann.value {
    self.ctx.assign_value_type(uid, u.prune_value(t))
  }
  for uid, t in self.st.ann.block {
    self.ctx.assign_block_type(uid, u.prune_block(t))
  }
  for uid, e in self.st.ann.effect {
    self.ctx.assign_effects(uid, u.prune_effects(e))
  }
  for uid, c in self.st.ann.capt {
    self.ctx.assign_capture(uid, u.prune_captures(c))
  }
  for uid, targs in self.st.ann.type_args {
    // In place: the array belongs to the annotation this loop hands over, and
    // every call has one, so a copy per call is not free.
    for i in 0..<targs.length() {
      targs[i] = u.prune_value(targs[i])
    }
    self.ctx.assign_type_arguments(uid, targs)
  }
  for uid, caps in self.st.ann.bound_caps {
    self.ctx.assign_bound_capabilities(uid, caps)
  }
  for uid, cap in self.st.ann.cap_receiver {
    self.ctx.assign_capability_receiver(uid, cap)
  }
  for uid, caps in self.st.ann.cap_args {
    self.ctx.assign_capability_arguments(uid, caps)
  }
  for uid, sym in self.st.ann.symbols {
    self.ctx.assign_symbol(uid, sym)
  }
  for uid, args in self.st.ann.impl_vargs {
    self.ctx.assign_implicit_value_args(uid, args)
  }
  for uid, args in self.st.ann.impl_bargs {
    self.ctx.assign_implicit_block_args(uid, args)
  }
  for uid, params in self.st.ann.tparams {
    self.ctx.assign_pattern_existentials(uid, params)
  }
}

///|
/// The top-level `main` functions of a module, including the ones inside
/// namespaces.
///
/// Upstream `Context.findMain` walks the exported bindings: the terms of the
/// module itself first, then its namespaces — the order shows up in the
/// "Multiple main functions defined" message.
fn collect_mains(
  ctx : Context,
  defs : ArrayView[Def],
  out : Array[Sym],
) -> Unit {
  for d in defs {
    if d.kind is @source.DefKind::FunDef(id, _, _, _, _, _, _) &&
      id.name == "main" &&
      ctx.symbol_of(id.uid) is Some(sym) {
      out.push(sym)
    }
  }
  for d in defs {
    if d.kind is @source.DefKind::NamespaceDef(_, inner) {
      collect_mains(ctx, inner, out)
    }
  }
}

///|
/// Checks the module's `main` functions (upstream `Typer.checkMain`): there is
/// at most one, and it takes no arguments, performs no effects and returns
/// `Unit`. This runs for every module; whether one *exists* is checked by the
/// backend (`Context.ensureMainExists`), which only knows the main module.
pub fn Typer::check_main(
  self : Typer,
  module : ModuleDecl,
) -> Unit raise EffektError {
  let mains : Array[Sym] = []
  collect_mains(self.ctx, module.defs, mains)
  if mains.length() > 1 {
    // Upstream interpolates the symbols' names, which for a module-level `main`
    // are qualified (`multiple_main::main`, `multiple_main::nested::main`).
    let names = mains.map(s => s.name().qualified_name()).join(", ")
    self.abort(module.span, "Multiple main functions defined: \{names}")
  }
  if mains.length() == 1 {
    let main = mains[0]
    guard self.ctx.block_type_of(main.uid())
      is Some(
        @symbols.BlockType::FunctionType(
          _,
          _,
          vparams,
          bparams,
          result,
          effects,
        ),
      ) else {
      return
    }
    if !vparams.is_empty() || !bparams.is_empty() {
      self.abort(main.decl(), "Main does not take arguments")
    }
    if effects.non_empty() {
      self.abort(
        main.decl(),
        "Main cannot have effects, but includes effects: \{effects}",
      )
    }
    if same_value_type(result, t_int()) {
      self.abort(
        main.decl(),
        "Main must return Unit, please use `exit(n)` to return an error code.",
      )
    }
    if !same_value_type(result, t_unit()) {
      self.match_expected(result, t_unit(), Some(main.decl()))
    }
  }
}

// ---------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------

///|
/// Stores the annotated types of definitions (needed for mutual recursion).
/// Does not check the bodies.
fn Typer::precheck_def(self : Typer, d : Def) -> Unit raise EffektError {
  match d.kind {
    @source.DefKind::FunDef(id, _, _, _, captures, _, _) => {
      let fun = self.symbol_of_def(id)
      // (1) fresh capture variable, or the annotated captures
      let cap = if captures is Some(cst) {
        self.resolve_captures(cst)
      } else {
        @symbols.Captures::CaptVar(self.fresh_capt_var("function"))
      }
      self.bind_capture(fun, cap)
      // (2) store the annotated type
      if fun.annotated_type() is Some(tpe) {
        self.bind_block(fun, tpe)
      }
    }
    @source.DefKind::DefDef(id, captures, _, body) => {
      let obj = self.symbol_of_def(id)
      let cap = if captures is Some(cst) {
        self.resolve_captures(cst)
      } else {
        @symbols.Captures::CaptVar(self.fresh_capt_var("block"))
      }
      match body.kind {
        @source.TermKind::New(implementation) => {
          let tpe = self.resolve_block_ref(implementation.interface)
          self.bind_block(obj, tpe)
          self.bind_capture(obj, cap)
        }
        _ => self.bind_capture(obj, cap)
      }
    }
    @source.DefKind::ExternDef(id, _, _, _, _, _, _) => {
      let fun = self.symbol_of_def(id)
      if fun.annotated_type() is Some(tpe) {
        self.bind_block(fun, tpe)
        let capture = match fun {
          @symbols.Sym::ExternFunction(f) => f.capture
          _ => []
        }
        self.bind_capture(fun, @symbols.Captures::CaptureSetOf(capture))
        if tpe is @symbols.BlockType::FunctionType(_, _, _, _, _, effs) &&
          effs.distinct().non_empty() {
          self.abort(
            d.span,
            "Unhandled control effects on extern defs not allowed",
          )
        }
      } else {
        self.abort(d.span, "Extern defs need a type annotation.")
      }
    }
    @source.DefKind::ExternResource(id, _) => {
      let res = self.symbol_of_def(id)
      self.bind_block(res, self.lookup_block(res))
      self.bind_capture(res, self.lookup_capture(res))
    }
    @source.DefKind::InterfaceDef(_, _, ops) =>
      for op in ops {
        let sym = self.symbol_of_def(op.id)
        if sym.annotated_type() is Some(tpe) {
          self.bind_block(sym, tpe)
        } else {
          self.abort(op.span, "Cannot find type for operation \{op.id.name}.")
        }
        // Bidirectional effects that mention the same effect recursively are
        // not (yet) supported.
        if sym is @symbols.Sym::Operation(o) &&
          eff_contains(
            o.effects,
            @symbols.BlockType::InterfaceType(
              o.interface,
              o.tparams.map(t => @symbols.ValueType::ValueTypeRef(t)),
            ),
          ) {
          self.error(
            d.span,
            "Bidirectional effects that mention the same effect recursively are not (yet) supported.",
          )
        }
      }
    @source.DefKind::DataDef(_, _, ctors) =>
      for c in ctors {
        let sym = self.symbol_of_def(c.id)
        if sym.annotated_type() is Some(tpe) {
          self.bind_block(sym, tpe)
        } else {
          self.abort(c.span, "Cannot find constructor type for \{c.id.name}.")
        }
        self.bind_capture(sym, Captures::empty())
      }
    @source.DefKind::RecordDef(id, _, _) => {
      let rec = self.symbol_of_def(id)
      if rec is @symbols.Sym::Record(r) {
        let ctor = r.constructor
        if ctor.annotated_type() is Some(tpe) {
          self.bind_block(ctor, tpe)
        }
        self.bind_capture(ctor, Captures::empty())
        if ctor.as_callable() is Some(c) {
          for v in c.vparams {
            if v is @symbols.Sym::ValueParam(_) {
              self.bind_capture(v, Captures::empty())
            }
          }
        }
      }
    }
    @source.DefKind::NamespaceDef(_, defs) =>
      for inner in defs {
        self.precheck_def(inner)
      }
    _ => ()
  }
}

///|
/// Where the effects of a definition are written, or its name when none are
/// (`T` alone declares no effects; upstream `BindSome.declaration`). A `/ {}`
/// written by the user counts: the annotation is what makes the definition a
/// boundary that handles nothing.
fn declared_effects_span(ret : @source.TypeTree?, name : Span) -> Span {
  guard ret is Some(t) else { return name }
  match t.kind {
    @source.TypeKind::Effectful(_, effs) =>
      if effs.span.origin == @util.Origin::Real {
        effs.span
      } else {
        name
      }
    _ => name
  }
}

///|
/// Checks a definition. Returns the effects that are not handled by the
/// definition itself.
fn Typer::synth_def(self : Typer, d : Def) -> TyRes[Unit] raise EffektError {
  self.focus = d.span
  match d.kind {
    @source.DefKind::FunDef(id, _, _, _, _, ret, body) => {
      let sym = self.symbol_of_def(id)
      let function_capture = self.lookup_capture(sym)
      // Provide the capture variable to the unification scope, so that it is
      // solved when the function has been checked.
      let capt_vars = match function_capture {
        @symbols.Captures::CaptVar(x) => [x]
        @symbols.Captures::CaptureSetOf(_) => []
      }
      let (unhandled, result) = self.with_unification_scope(capt_vars, () => {
        let view = sym.as_callable()
        if view is Some(v) {
          for vp in v.vparams {
            if self.lookup_first_value(vp) is Some(t) {
              self.bind_value(vp, t)
            }
          }
          for bp in v.bparams {
            if symbol_block_type(bp) is Some(t) {
              self.bind_block(bp, t)
            }
          }
          let inferred = @symbols.Captures::CaptVar(
            self.fresh_capt_var("function"),
          )
          self.flowing_into(inferred, () => {
            if sym.annotated_type() is Some(annotated) {
              // Upstream `Typer.synthDef`: `val bound = annotated.effects`
              // — *only* the effects the function declares. The effects
              // of a block parameter are not bound by the function that
              // takes it: whoever calls the block provides the capability,
              // and an effect the body performs without declaring it has
              // to be handled inside the body (otherwise the effect would
              // escape). Folding the parameter effects in here used to add
              // capability parameters that the call sites never passed,
              // so the generated JavaScript was one argument short.
              let (cps, bound, ret_t) = match annotated {
                @symbols.BlockType::FunctionType(_, capts, _, _, ret, effs) =>
                  (capture_params_of(capts), effs, ret)
                _ => ([], Effects::empty(), t_unit())
              }
              let capabilities = canonical_order(bound.distinct().effects).map(e => {
                self.fresh_capability_for(e, Sym::capture_param(effect_name(e)))
              })
              // Only the declared effects are bound as capabilities. A
              // result annotation without a `/ ...` clause is parsed as
              // `T / {}` (upstream `Parser.effectful` "pretends the effect
              // set is empty", and `src/source` does the same), so it binds
              // no capabilities and every effect of the body escapes the
              // definition -- including the effects of *nested* definitions,
              // which is what makes an unannotated effect of a local `def`
              // visible to an enclosing handler (see the `stop` and `fail`
              // loops of the standard library).
              let res = self.binding_declared_capabilities(
                d.uid,
                capabilities,
                {
                  places: [],
                  note: Some(
                    declared_effects_note(
                      id.name,
                      self.main_syms.contains(sym),
                      bound.effects,
                      declared_effects_span(ret, id.span),
                    ),
                  ),
                  span: id.span,
                },
                () => self.check_stmt(body, Some(ret_t)),
              )
              self.annotate_value(d.uid, res.tpe)
              self.annotate_effects(d.uid, res.effs)
              let filter = cps + capabilities.map(capture_of_capability)
              self.flows_into_without(
                inferred,
                function_capture,
                filter,
                d.span,
              )
              self.annotate_capture(d.uid, function_capture)
              // The inferred effects can still mention unification
              // variables (instantiating the declared effect `Exception[E]`
              // of a call gives `Exception[?E]`); prune before comparing,
              // otherwise the declared effect is never recognised.
              // Everything the body performs beyond the declared effects is
              // *not* handled by this definition: it escapes and is
              // attributed to the enclosing statement (upstream:
              // `Result(annotated, effs -- bound)`).
              let unhandled = eff_diff(self.st.u.prune_effects(res.effs), bound)
              (unhandled, annotated)
            } else {
              // All effects are handled by the function itself — except in
              // `main`, which cannot have effects at all: it is checked as if
              // it were declared with `Unit / {}`, so its scope binds no
              // capabilities and is a boundary, and an effect it performs is
              // reported where it is performed (upstream `Context.isMain`,
              // `neg/main_effect`).
              let (res, caps) = if self.main_syms.contains(sym) {
                let frame : CapabilityFrame = {
                  places: [],
                  note: Some(declared_effects_note(id.name, true, [], id.span)),
                  span: id.span,
                }
                let caps : Array[Sym] = []
                let res = self.binding_capabilities(d.uid, caps, frame, () => {
                  self.check_stmt(body, None)
                })
                (res, caps)
              } else {
                self.binding_all_capabilities(d.uid, () => {
                  self.check_stmt(body, None)
                })
              }
              // The capabilities in `caps` were created (and keyed) by the
              // *pruned* effect type the body asked for, while `res.effs`
              // may still mention a unification variable that has been
              // solved since. Prune before matching: otherwise the lookup
              // misses, a second capability is created for the definition,
              // and the body keeps referring to the first one — which then
              // is never bound in the generated code.
              let effects = self.st.u.prune_effects(res.effs)
              let capabilities = canonical_order(effects.distinct().effects).map(e => {
                  if self.capability_bound_for(caps, e) is Some(cap) {
                    cap
                  } else {
                    self.fresh_capability_for(
                      e,
                      Sym::capture_param(effect_name(e)),
                    )
                  }
                },
              )
              self.bind_capabilities(d.uid, capabilities)
              self.annotate_value(d.uid, res.tpe)
              self.annotate_effects(d.uid, effects)
              let filter = if view is Some(v) {
                v.bparams.map(capture_of_capability)
              } else {
                []
              }
              self.flows_into_without(
                inferred,
                function_capture,
                filter + capabilities.map(capture_of_capability),
                d.span,
              )
              self.annotate_capture(d.uid, function_capture)
              let fun_type = self.user_function_type(
                sym,
                res.tpe,
                effects,
                capabilities,
              )
              (Effects::empty(), fun_type)
            }
          })
        } else {
          self.abort(d.span, "Expected a function symbol.")
        }
      })
      let substituted = self.st.u.prune_block(result)
      self.assert_concrete_function(id, d.span, substituted)
      self.bind_block(sym, substituted)
      self.annotate_block(d.uid, substituted)
      TyRes((), unhandled)
    }
    @source.DefKind::ValDef(id, _, binding) => {
      let sym = self.symbol_of_def(id)
      let res = if self.lookup_first_value(sym) is Some(t) {
        let r = self.check_stmt(binding, Some(t))
        TyRes(t, r.effs)
      } else {
        self.check_stmt(binding, None)
      }
      self.bind_value(sym, res.tpe)
      self.annotate_value(d.uid, res.tpe)
      self.annotate_effects(d.uid, res.effs)
      TyRes((), res.effs)
    }
    @source.DefKind::RegDef(id, _, reg, binding) => {
      let sym = self.symbol_of_def(id)
      // A region may be introduced as a `RegBinder` (a `region r { ... }`)
      // or as a tracked parameter of type `Region` (a `var x in r = ...` whose
      // region is a block parameter); upstream accepts both by looking at the
      // block type of the symbol.
      let reg_sym = self.symbol_of_id(reg)
      let st_capt = match reg_sym {
        @symbols.Sym::RegBinder(r) => self.lookup_capture(r.region)
        _ =>
          if same_type(
              self.st.u.prune_block(self.lookup_block(reg_sym)),
              @symbols.t_region(),
            ) {
            self.lookup_capture(reg_sym)
          } else {
            self.abort(reg.span, "Expected a region.")
          }
      }
      self.bind_capture(sym, st_capt)
      let res = if self.lookup_first_value(sym) is Some(t) {
        let r = self.check_stmt(binding, Some(t))
        TyRes(t, r.effs)
      } else {
        self.check_stmt(binding, None)
      }
      // to allocate into the region, it needs to be live
      self.using_capture(st_capt)
      self.bind_value(sym, res.tpe)
      self.annotate_value(d.uid, res.tpe)
      self.annotate_effects(d.uid, res.effs)
      TyRes((), res.effs)
    }
    @source.DefKind::DefDef(id, _, _, binding) => {
      let sym = self.symbol_of_def(id)
      let symbol_captures = self.lookup_capture(sym)
      let capt_vars = match symbol_captures {
        @symbols.Captures::CaptVar(x) => [x]
        @symbols.Captures::CaptureSetOf(_) => []
      }
      let declared = self.st.bt.get(sym.uid())
      let res = self.with_unification_scope(capt_vars, () => {
        self.flowing_into(symbol_captures, () => {
          let r = self.check_expr_as_block(binding, declared, None)
          self.bind_block(sym, r.tpe)
          self.annotate_block(d.uid, r.tpe)
          self.annotate_effects(d.uid, r.effs)
          TyRes((), r.effs)
        })
      })
      res
    }
    @source.DefKind::ExternDef(id, _, _, _, _, _, bodies) => {
      let sym = self.symbol_of_def(id)
      let view = sym.as_callable()
      self.with_unification_scope([], () => {
        if view is Some(v) {
          for vp in v.vparams {
            if self.lookup_first_value(vp) is Some(t) {
              self.bind_value(vp, t)
            }
          }
          for bp in v.bparams {
            if symbol_block_type(bp) is Some(t) {
              self.bind_block(bp, t)
            }
          }
        }
        let function_capture = self.lookup_capture(sym)
        let inferred = @symbols.Captures::CaptVar(self.fresh_capt_var("extern"))
        let block_captures = if view is Some(v) {
          v.bparams.map(capture_of_capability)
        } else {
          []
        }
        self.flows_into_without(
          inferred,
          function_capture,
          block_captures,
          d.span,
        )
        self.flowing_into(inferred, () => {
          let expected_return = match sym.annotated_type() {
            Some(@symbols.BlockType::FunctionType(_, _, _, _, ret, _)) => ret
            _ => t_unit()
          }
          for body in bodies {
            match body {
              @source.ExternBody::StringExternBody(_, template) =>
                for arg in template.args {
                  ignore(self.check_expr(arg, None))
                }
              @source.ExternBody::EffektExternBody(_, stmt) =>
                ignore(self.check_stmt(stmt, Some(expected_return)))
              @source.ExternBody::Unsupported(_) => ()
            }
          }
        })
        self.annotate_effects(d.uid, Effects::empty())
      })
      TyRes((), Effects::empty())
    }
    @source.DefKind::NamespaceDef(_, defs) => {
      let mut acc = Effects::empty()
      for inner in defs {
        let r = self.synth_def(inner)
        acc = eff_union(acc, r.effs)
      }
      TyRes((), acc)
    }
    // all other definitions have already been prechecked
    _ => TyRes((), Effects::empty())
  }
}

///|
/// The name used for the capture parameter of an effect.
fn effect_name(e : BlockType) -> Name {
  match e {
    @symbols.BlockType::InterfaceType(c, _) => c.name()
    @symbols.BlockType::FunctionType(_, _, _, _, _, _) => Name::local("cap")
  }
}

///|
/// The type of a user function: `(vparams) { bparams } => result / effects`,
/// where the captures are the block parameters followed by the capabilities.
fn Typer::user_function_type(
  self : Typer,
  sym : Sym,
  result : ValueType,
  effs : Effects,
  capabilities : ArrayView[Sym],
) -> BlockType {
  let view = sym.as_callable()
  if view is Some(v) {
    let capts : Array[Captures] = []
    let bps : Array[BlockType] = []
    for b in v.bparams {
      if symbol_block_type(b) is Some(t) {
        bps.push(t)
        capts.push(@symbols.Captures::CaptureSetOf([capture_of_capability(b)]))
      }
    }
    let vps : Array[ValueType] = []
    for p in v.vparams {
      if self.lookup_first_value(p) is Some(t) {
        vps.push(t)
      }
    }
    for c in capabilities {
      capts.push(@symbols.Captures::CaptureSetOf([capture_of_capability(c)]))
    }
    @symbols.BlockType::FunctionType(
      v.tparams,
      capts,
      vps,
      bps,
      result,
      effs.distinct(),
    )
  } else {
    @symbols.BlockType::FunctionType([], [], [], [], result, effs.distinct())
  }
}

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

///|
fn Typer::check_stmt(
  self : Typer,
  s : Stmt,
  expected : ValueType?,
) -> TyRes[ValueType] raise EffektError {
  self.focus = s.span
  let res = self.check_stmt_kind(s, expected)
  self.annotate_value(s.uid, res.tpe)
  self.annotate_effects(s.uid, res.effs)
  if expected is Some(exp) {
    self.match_expected(res.tpe, exp, Some(s.span))
  }
  res
}

///|
fn Typer::check_stmt_kind(
  self : Typer,
  s : Stmt,
  expected : ValueType?,
) -> TyRes[ValueType] raise EffektError {
  match s.kind {
    @source.StmtKind::DefStmt(d, rest) =>
      match d.kind {
        @source.DefKind::VarDef(id, _, binding) => {
          let sym = self.symbol_of_def(id)
          let st_capt = @symbols.Captures::CaptureSetOf([
            capture_of_capability(sym),
          ])
          let bind_res = if self.lookup_first_value(sym) is Some(t) {
            self.check_stmt(binding, Some(t))
          } else {
            self.check_stmt(binding, None)
          }
          let st_tpe = bind_res.tpe
          self.bind_value(sym, st_tpe)
          self.bind_capture(sym, st_capt)
          let inferred = @symbols.Captures::CaptVar(self.fresh_capt_var("var"))
          self.using_capture(inferred)
          let rest_res = self.flowing_into(
            self.without(inferred, [capture_of_capability(sym)]),
            () => self.check_stmt(rest, expected),
          )
          self.annotate_value(d.uid, st_tpe)
          TyRes(rest_res.tpe, eff_union(bind_res.effs, rest_res.effs))
        }
        _ => {
          let bind_res = {
            let _r = self.precheck_def(d)
            self.synth_def(d)
          }
          let rest_res = self.check_stmt(rest, expected)
          TyRes(rest_res.tpe, eff_union(bind_res.effs, rest_res.effs))
        }
      }
    @source.StmtKind::ExprStmt(e, rest) => {
      let r1 = self.check_expr(e, None)
      let r2 = self.check_stmt(rest, expected)
      TyRes(r2.tpe, eff_union(r1.effs, r2.effs))
    }
    @source.StmtKind::Return(e) => self.check_expr(e, expected)
    @source.StmtKind::BlockStmt(inner) => self.check_stmt(inner, expected)
  }
}

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

///|
/// Checks an expression against an optional expected type.
///
/// The focus is set for the duration of the check and restored afterwards
/// (upstream's `Context.at`): a diagnostic that the *caller* reports after the
/// expression has been checked must point at the caller, not at the last
/// subexpression that happened to be checked. `usingCapture` of a call site is
/// the case the corpus pins down (`examples/neg/issue362`: "Not allowed {arr}"
/// belongs to `read {arr}`, not to its `{arr}` argument).
fn Typer::check_expr(
  self : Typer,
  e : Term,
  expected : ValueType?,
) -> TyRes[ValueType] raise EffektError {
  // `self.at(e.span, () => ...)`, written out: this runs once per expression
  // node, and the closure (plus the call) was pure overhead there.
  let saved = self.focus
  self.focus = e.span
  defer {
    self.focus = saved
  }
  let res = self.check_expr_kind(e, expected)
  self.annotate_value(e.uid, res.tpe)
  self.annotate_effects(e.uid, res.effs)
  if expected is Some(exp) {
    self.match_expected(res.tpe, exp, Some(e.span))
  }
  res
}

///|
/// Stops a candidate that has already recorded a diagnostic, without recording
/// another one: the diagnostics are muted while an overload candidate is tried
/// (or an implicit argument is instantiated), and checking goes on after a
/// mismatch so that one diagnostic is enough to explain it. A candidate that
/// recorded an error has lost, though, and letting it instantiate *its* implicit
/// arguments is what makes the implicit search explode: the eta-expanded call of
/// an implicit argument is resolved against every overload of the name, so a
/// rejected candidate for `?display: List[A] => String` still generates a
/// `?display: List[List[A]]` one (the `implicit_same_size_chain` tests: the
/// compiler did not terminate for a three-step chain). Upstream stops the
/// candidate at its first error (`Context.abort` inside `Try`).
fn Typer::reject_if_errors(
  self : Typer,
  errors_before : Int32,
) -> Unit raise EffektError {
  if self.muted_errors > errors_before {
    raise EffektError::Fatal("")
  }
}

///|
fn Typer::check_expr_kind(
  self : Typer,
  e : Term,
  expected : ValueType?,
) -> TyRes[ValueType] raise EffektError {
  match e.kind {
    @source.TermKind::Literal(_, tpe) => TyRes(tpe, Effects::empty())
    @source.TermKind::If(guards, thn, els) => {
      let geffs = self.check_guards(guards)
      let thn_res = self.check_stmt(thn, expected)
      let els_res = self.check_stmt(els, expected)
      let joined = self.at(e.span, () => {
        self.join(expected, IfKind, [
          (thn_res.tpe, Some(thn.span)),
          (els_res.tpe, Some(els.span)),
        ])
      })
      TyRes(joined, eff_union_of([geffs, thn_res.effs, els_res.effs]))
    }
    @source.TermKind::While(guards, body, default) => {
      let geffs = self.check_guards(guards)
      let expected_type = if default is Some(_) {
        expected
      } else {
        Some(t_unit())
      }
      let body_res = self.check_stmt(body, expected_type)
      let default_res = if default is Some(d) {
        self.check_stmt(d, expected_type)
      } else {
        TyRes(t_unit(), Effects::empty())
      }
      let joined = self.at(e.span, () => {
        self.join(expected, WhileKind, [
          (body_res.tpe, Some(body.span)),
          (default_res.tpe, None),
        ])
      })
      TyRes(joined, eff_union_of([geffs, body_res.effs, default_res.effs]))
    }
    @source.TermKind::Var(id) => {
      let sym = self.symbol_of_id(id)
      match sym {
        @symbols.Sym::RegBinder(_) => {
          let tpe = self.lookup_value(sym)
          self.using_capture(self.lookup_capture(sym))
          TyRes(tpe, Effects::empty())
        }
        @symbols.Sym::VarBinder(v) => {
          let tpe = self.lookup_value(sym)
          self.using_capture(@symbols.Captures::CaptureSetOf([v.capture]))
          TyRes(tpe, Effects::empty())
        }
        _ =>
          if sym.is_block_symbol() {
            self.abort(e.span, "Expected an expression, but got a block.")
          } else {
            TyRes(self.lookup_value(sym), Effects::empty())
          }
      }
    }
    @source.TermKind::Assign(id, expr) => {
      let sym = self.symbol_of_id(id)
      match sym {
        @symbols.Sym::RegBinder(_) => {
          let tpe = self.lookup_value(sym)
          self.using_capture(self.lookup_capture(sym))
          let r_res = self.check_expr(expr, Some(tpe))
          TyRes(t_unit(), r_res.effs)
        }
        @symbols.Sym::VarBinder(v) => {
          let tpe = self.lookup_value(sym)
          self.using_capture(@symbols.Captures::CaptureSetOf([v.capture]))
          let r_res = self.check_expr(expr, Some(tpe))
          TyRes(t_unit(), r_res.effs)
        }
        _ => self.abort(e.span, "Expected a mutable variable in assignment.")
      }
    }
    @source.TermKind::Box(annotated, block) => {
      // Upstream #1562 ("apply substitution when checking box"): the expected
      // type of a polymorphic call is a unification variable that has been
      // solved by the other arguments (`opt.getOrElse { box { s => ... } }`),
      // so it has to be substituted before the boxed block is checked.
      let expected_tpe = expected.bind(t => {
        match self.st.u.prune_value(t) {
          @symbols.ValueType::BoxedType(t, _) => Some(t)
          _ => None
        }
      })
      let inferred_cap = if annotated is Some(cst) {
        self.resolve_captures(cst)
      } else {
        @symbols.Captures::CaptVar(self.fresh_capt_var("box"))
      }
      let res = self.flowing_into(inferred_cap, () => {
        self.check_expr_as_block(block, expected_tpe, None)
      })
      let tpe = @symbols.ValueType::BoxedType(res.tpe, inferred_cap)
      // The capture set the box inferred from its body is compared with the
      // one the expected type demands; a conflict ("Not allowed {io}") is a
      // property of the box, so it is reported there (upstream's `focus` is
      // still the box when the comparison happens).
      if expected is Some(exp) {
        self.match_expected(tpe, exp, Some(e.span))
      }
      TyRes(tpe, res.effs)
    }
    @source.TermKind::Unbox(_) =>
      self.abort(
        e.span,
        "Expected an expression, but got an unbox (which is a block).",
      )
    @source.TermKind::Select(receiver, field) => {
      let call = { uid: e.uid, span: e.span, name: field.name, }
      self.check_overloaded_function_call(
        call,
        field,
        [],
        [ValueArg::unnamed(receiver)],
        [],
        expected,
      )
    }
    @source.TermKind::Do(id, targs, vargs, bargs) => {
      let call = { uid: e.uid, span: e.span, name: id.name, }
      let resolved_targs = targs.map(t => self.resolve_value_type(t))
      let res = self.check_overloaded_function_call(
        call, id, resolved_targs, vargs, bargs, expected,
      )
      // find the capability that handles this operation
      let operation = self.symbol_of_id(id)
      let type_args = self.st.ann.type_args.get(e.uid).unwrap_or([])
      let tparams = if operation.as_callable() is Some(v) {
        v.tparams
      } else {
        []
      }
      let subst = Substitutions::types(tparams, type_args)
      // The instantiated type arguments can still be unification variables
      // (e.g. `Exception[?E]` when calling an operation of a parameterized
      // interface); the effect that is recorded has to be the *concrete*
      // capability type, otherwise `eff_diff` against the declared effects
      // never recognises it as handled ("Unhandled effects {Exception[?E]}").
      let effect = self.st.u.prune_block(
        subst.substitute_block(applied_interface(operation)),
      )
      let capability = self.capability_for(effect, e.span)
      // What the call *performs* is the effect of the capability that handles
      // it, which is more specific than the requested type: `do sayHello(box
      // {})` requests `Greet[() => Unit at ?C]` and the handler in scope
      // provides `Greet[() => Unit at {}]`. Recording the request would leave a
      // capture variable the handler can never match, and the effect would look
      // unhandled (`pos/issue1211a`); upstream records the capability
      // (`InferredEffects`).
      let performed = if capability_type(capability) is Some(t) {
        self.st.u.prune_block(t)
      } else {
        effect
      }
      self.st.ann.cap_receiver = self.st.ann.cap_receiver.insert(
        e.uid,
        capability,
      )
      self.using_capture(
        @symbols.Captures::CaptureSetOf([capture_of_capability(capability)]),
      )
      TyRes(res.tpe, eff_union(res.effs, Effects([performed])))
    }
    @source.TermKind::Call(target, targs, vargs, bargs) => {
      let resolved_targs = targs.map(t => self.resolve_value_type(t))
      match target {
        @source.CallTarget::IdTarget(id) => {
          let call = { uid: e.uid, span: e.span, name: id.name, }
          self.check_overloaded_function_call(
            call, id, resolved_targs, vargs, bargs, expected,
          )
        }
        @source.CallTarget::ExprTarget(callee) => {
          let call = { uid: e.uid, span: e.span, name: "function", }
          self.check_call_of_expr(
            call, callee, resolved_targs, vargs, bargs, expected,
          )
        }
      }
    }
    @source.TermKind::MethodCall(receiver, id, targs, vargs, bargs) => {
      let resolved_targs = targs.map(t => self.resolve_value_type(t))
      self.check_overloaded_method_call(
        e, receiver, id, resolved_targs, vargs, bargs, expected,
      )
    }
    @source.TermKind::Region(id, body) => {
      let reg = self.symbol_of_def(id)
      // `region r { ... }` binds `r` as a block parameter of type `Region`
      // whose capture is the region's capture parameter (the namer creates it,
      // upstream's `symbols.Region.capture`); `var x in r` uses a
      // `RegBinder` whose region points at it.
      let capture = match reg {
        @symbols.Sym::RegBinder(r) => r.region
        @symbols.Sym::BlockParam(bp) => bp.capture
        _ => Sym::capture_param(Name::local("region"))
      }
      self.bind_capture(reg, @symbols.Captures::CaptureSetOf([capture]))
      let inferred = @symbols.Captures::CaptVar(self.fresh_capt_var("region"))
      self.using_capture(inferred)
      let res = self.flowing_into(self.without(inferred, [capture]), () => {
        self.check_stmt(body, expected)
      })
      TyRes(res.tpe, res.effs)
    }
    @source.TermKind::TryHandle(prog, handlers) =>
      self.check_try_handle(e, prog, handlers, expected)
    @source.TermKind::Match(scs, clauses, default) => {
      let results = scs.map(sc => self.check_expr(sc, None))
      let mut res_eff = eff_union_of(results.map(r => r.effs))
      let arity = scs.length()
      for cls in clauses {
        match cls.pattern.kind {
          @source.PatternKind::MultiPattern(patterns) =>
            if patterns.length() != arity {
              self.error(
                cls.span,
                "Number of patterns (\{patterns.length()}) does not match number of parameters / scrutinees (\{arity}).",
              )
            }
          _ =>
            if arity != 1 {
              self.error(
                cls.span,
                "Number of patterns (1) does not match number of parameters / scrutinees (\{arity}).",
              )
            }
        }
      }
      let tpes_and_terms : Array[(ValueType, Span?)] = []
      for cls in clauses {
        match cls.pattern.kind {
          @source.PatternKind::MultiPattern(patterns) =>
            for i in 0..<patterns.length().min(results.length()) {
              let bindings = self.check_pattern(results[i].tpe, patterns[i])
              self.bind_all(bindings)
            }
          _ =>
            if !results.is_empty() {
              let bindings = self.check_pattern(results[0].tpe, cls.pattern)
              self.bind_all(bindings)
            }
        }
        let guard_effs = self.check_guards(cls.guards)
        let body_res = self.check_stmt(cls.body, expected)
        res_eff = eff_union_of([res_eff, guard_effs, body_res.effs])
        tpes_and_terms.push((body_res.tpe, Some(cls.body.span)))
      }
      if default is Some(d) {
        let default_res = self.check_stmt(d, expected)
        res_eff = eff_union(res_eff, default_res.effs)
        tpes_and_terms.push((default_res.tpe, Some(d.span)))
      }
      // reporting at the match term (upstream's `C.at(tree)`) rather than at
      // whichever clause body happened to be checked last
      self.focus = e.span
      let joined = self.at(e.span, () => {
        self.join(expected, MatchKind, tpes_and_terms)
      })
      // Exhaustivity and unreachable cases are checked after the whole module
      // has been typed (see `exhaustivity.mbt`): the `default` branch of a
      // `with val` is passed as an irrefutable clause.
      self.defer_exhaustivity(
        e.uid,
        scs,
        results.map(r => r.tpe),
        clauses,
        default is Some(_),
        e.span,
      )
      TyRes(joined, res_eff)
    }
    @source.TermKind::Hole(id, template) => {
      let sym = self.symbol_of_def(id)
      guard sym is @symbols.Sym::Hole(h) else {
        self.abort(e.span, "Expected a hole.")
      }
      let arg_types : Array[ValueType?] = []
      for arg in template.args {
        let r = self.check_stmt(arg, None)
        arg_types.push(Some(r.tpe))
      }
      h.expected_type = expected
      h.arg_types = arg_types
      TyRes(expected.unwrap_or(t_bottom()), Effects::empty())
    }
    @source.TermKind::New(_) =>
      self.abort(
        e.span,
        "Expected an expression, but got an object implementation (which is a block).",
      )
    @source.TermKind::BlockLiteral(_, _, _, _) =>
      self.abort(e.span, "Expected an expression, but got a block literal.")
  }
}

///|
fn applied_interface(op : Sym) -> BlockType {
  match op {
    @symbols.Sym::Operation(o) => {
      let iface = match o.interface {
        @symbols.Sym::Interface(i) => i
        _ => {
          let base = o.interface.base()
          { base, tparams: [], operations: [], }
        }
      }
      @symbols.BlockType::InterfaceType(
        o.interface,
        iface.tparams.map(t => @symbols.ValueType::ValueTypeRef(t)),
      )
    }
    _ => @symbols.BlockType::InterfaceType(op, [])
  }
}

// ---------------------------------------------------------------------------
// Guards and patterns
// ---------------------------------------------------------------------------

///|
fn Typer::check_guards(
  self : Typer,
  guards : ArrayView[MatchGuard],
) -> Effects raise EffektError {
  let mut effs = Effects::empty()
  for g in guards {
    let (bindings, guard_effs) = self.check_guard(g)
    self.bind_all(bindings)
    effs = eff_union(effs, guard_effs)
  }
  effs
}

///|
fn Typer::check_guard(
  self : Typer,
  g : MatchGuard,
) -> (Array[(Sym, ValueType)], Effects) raise EffektError {
  match g.kind {
    @source.GuardKind::BooleanGuard(cond) => {
      let r = self.check_expr(cond, Some(t_bool()))
      ([], r.effs)
    }
    @source.GuardKind::PatternGuard(scrutinee, pattern) => {
      let r = self.check_expr(scrutinee, None)
      (self.check_pattern(r.tpe, pattern), r.effs)
    }
  }
}

///|
fn Typer::bind_all(
  self : Typer,
  bindings : ArrayView[(Sym, ValueType)],
) -> Unit {
  for (sym, tpe) in bindings {
    self.bind_value(sym, tpe)
  }
}

///|
/// Infers the types of the variables bound by a pattern and checks the
/// pattern against the scrutinee type.
/// Pattern-related diagnostics point at the pattern, not at the `match`
/// expression that contains it (upstream wraps the check in `C.at(pattern)`);
/// `focus` is the position every type error is reported at.
fn Typer::check_pattern(
  self : Typer,
  sc : ValueType,
  pattern : MatchPattern,
) -> Array[(Sym, ValueType)] raise EffektError {
  let res = self.at(pattern.span, () => self.check_pattern_kind(sc, pattern))
  self.annotate_value(pattern.uid, sc)
  res
}

///|
fn Typer::check_pattern_kind(
  self : Typer,
  sc : ValueType,
  pattern : MatchPattern,
) -> Array[(Sym, ValueType)] raise EffektError {
  match pattern.kind {
    IgnorePattern => []
    @source.PatternKind::AnyPattern(id) => {
      let sym = self.symbol_of_def(id)
      [(sym, sc)]
    }
    @source.PatternKind::LiteralPattern(_, tpe) => {
      self.match_pattern(sc, tpe)
      []
    }
    @source.PatternKind::TagPattern(id, patterns) => {
      let sym = self.symbol_of_id(id)
      let all_tparams = constructor_tparams(sym)
      let universals_count = if datatype_tparams(sym) is Some(ts) {
        ts.length()
      } else {
        0
      }
      let universals = all_tparams[0:universals_count].to_owned()
      let existentials = all_tparams[universals_count:].to_owned()
      let targs : Array[ValueType] = universals.map(t => {
        @symbols.ValueType::ValueTypeRef(self.fresh_type_var(t))
      })
      let fresh_existentials : Array[Sym] = []
      for e in existentials {
        // Every occurrence of a constructor pattern binds its own existentials:
        // the constructor's type parameters (`Op[Z]` in `type Exists { Op[Z] }`)
        // are shared by all its uses, so reusing them here would make two
        // patterns of the same match mention the same `Z`, and combining their
        // payloads would type check (`neg/exists_fresh`). The fresh symbol is a
        // type parameter, not a unification variable, so it stays rigid.
        let fresh = Sym::type_param(e.name(), pattern.span)
        fresh_existentials.push(fresh)
        targs.push(@symbols.ValueType::ValueTypeRef(fresh))
      }
      if !fresh_existentials.is_empty() {
        // The wellformedness pass scopes exactly these parameters over the
        // clause body, so it has to know the fresh symbols. They are kept in
        // the backtrackable annotations, not in the `Context`: a rolled-back
        // overload candidate must not leave its own parameters behind
        // (upstream #1618).
        self.st.ann.tparams = self.st.ann.tparams.insert(
          pattern.uid,
          fresh_existentials,
        )
      }
      let ctor_type = if sym.annotated_type() is Some(t) {
        t
      } else {
        self.abort(pattern.span, "Cannot find constructor type.")
      }
      let (vps, ret) = self.instantiate_value(ctor_type, all_tparams, targs, [])
      self.match_pattern(sc, ret)
      let mut bindings : Array[(Sym, ValueType)] = []
      if patterns.length() != vps.length() {
        self.abort(
          pattern.span,
          "Wrong number of pattern arguments, given \{patterns.length()}, expected \{vps.length()}.",
        )
      }
      for i in 0..<patterns.length() {
        bindings += self.check_pattern(vps[i], patterns[i])
      }
      bindings
    }
    @source.PatternKind::MultiPattern(_) =>
      self.panic("Multi-pattern should have been split at the match.")
  }
}

///|
fn datatype_tparams(ctor : Sym) -> Array[Sym]? {
  match ctor {
    @symbols.Sym::Constructor(c) =>
      match c.tpe {
        @symbols.Sym::DataType(d) => Some(d.tparams)
        @symbols.Sym::Record(r) => Some(r.tparams)
        _ => None
      }
    _ => None
  }
}

// ---------------------------------------------------------------------------
// Subtyping
// ---------------------------------------------------------------------------

///|
/// The context of a type comparison; only used to produce better messages.
///
/// Mirrors upstream's `ErrorContext`: the first group are the *roots* (they
/// name the comparison), the second group are wrappers that record how the
/// comparison descended into a component. The root's claim is the diagnostic's
/// message; the failing component becomes a `* note:` item when the claim does
/// not already say it (upstream's `ErrorContext.claim` / `explain`).
pub(all) enum ErrCtx {
  /// `Expected(got, exp)`: the compared type against the expected one.
  Expected(ValueType, ValueType)
  /// The same for a block type (a block argument against the expected one).
  ExpectedBlock(BlockType, BlockType)
  /// The arms of an `if`/`while`/`match` are joined.
  MergeTypes(ValueType, ValueType, MergeOrigin)
  /// A declared type against the type at the definition.
  Declaration(ValueType, ValueType)
  DeclarationBlock(BlockType, BlockType)
  /// A pattern against the scrutinee it matches.
  PatternMatch(ValueType, ValueType)
  MergeInvariant(ErrCtx)
  TypeConstructor(ErrCtx)
  TypeConstructorArgument(ErrCtx)
  BoxedTypeBlock(ErrCtx)
  BoxedTypeCapture(ErrCtx)
  FunctionArgument(BlockType, BlockType, ErrCtx)
  FunctionReturn(ErrCtx)
  FunctionEffects(ErrCtx)
  Other
}

///|
/// Where the arms of a `MergeTypes` comparison come from: the two spans (absent
/// for a `while` without an `else` branch) name the place of each arm.
///
/// Mirrors `ErrorContext.Arm`.
pub(all) enum MergeOrigin {
  IfArms(Span?, Span?)
  WhileArms(Span?, Span?)
  MatchArms(Span?, Span?)
  /// A merge that is not the arms of a syntactic construct. Upstream has no
  /// such context; it is the neutral context that the remaining port sites
  /// pass, and it renders like `Other`.
  NoArms
}

///|
/// "branch" or "clause", as the notes of a `MergeTypes` failure say it.
fn MergeOrigin::noun(self : MergeOrigin) -> String {
  match self {
    IfArms(_, _) => "branch"
    WhileArms(_, _) => "branch"
    MatchArms(_, _) => "clause"
    NoArms => "branch"
  }
}

///|
fn MergeOrigin::left_span(self : MergeOrigin) -> Span? {
  match self {
    IfArms(span, _) => span
    WhileArms(span, _) => span
    MatchArms(span, _) => span
    NoArms => None
  }
}

///|
fn MergeOrigin::right_span(self : MergeOrigin) -> Span? {
  match self {
    IfArms(_, span) => span
    WhileArms(_, span) => span
    MatchArms(_, span) => span
    NoArms => None
  }
}

///|
/// The root of a comparison context, i.e. the part that names the diagnostic
/// (upstream `ErrorContext.root`).
fn root_of(ctx : ErrCtx) -> ErrCtx {
  match ctx {
    MergeInvariant(outer)
    | TypeConstructor(outer)
    | TypeConstructorArgument(outer)
    | BoxedTypeBlock(outer)
    | BoxedTypeCapture(outer)
    | FunctionArgument(_, _, outer)
    | FunctionReturn(outer)
    | FunctionEffects(outer) => root_of(outer)
    other => other
  }
}

///|
/// The type inside a `box`, which is what `is_claimed` compares (upstream
/// `ErrorContext.isClaimed`'s `unboxed`).
fn same_unboxed(a : ValueType, b : ValueType) -> Bool {
  match (a, b) {
    (
      @symbols.ValueType::BoxedType(inner_a, _),
      @symbols.ValueType::BoxedType(inner_b, _),
    ) => inner_a == inner_b
    (@symbols.ValueType::BoxedType(_, _), _) => false
    (_, @symbols.ValueType::BoxedType(_, _)) => false
    _ => a == b
  }
}

///|
/// Does the root of `ctx` already claim this mismatch, i.e. does it talk about
/// exactly these two types? Then the note repeating them is dropped.
fn is_claimed(left : ValueType, right : ValueType, ctx : ErrCtx) -> Bool {
  match root_of(ctx) {
    Expected(got, exp) => same_unboxed(left, got) && same_unboxed(right, exp)
    Declaration(declared, defined) =>
      same_unboxed(left, defined) && same_unboxed(right, declared)
    PatternMatch(scrutinee, matched) =>
      same_unboxed(left, scrutinee) && same_unboxed(right, matched)
    MergeTypes(root_left, root_right, _) =>
      (same_unboxed(left, root_left) && same_unboxed(right, root_right)) ||
      (same_unboxed(left, root_right) && same_unboxed(right, root_left))
    _ => false
  }
}

///|
/// `is_claimed` for a comparison of two block types.
///
/// The root may be a *value* type comparison: `BoxedType(B, c)` against
/// `BoxedType(C, d)` compares the block types `B` and `C` under
/// `BoxedTypeBlock`, and upstream's `unboxed` then matches `B` against the
/// boxed type's inner block type.
fn is_claimed_block(left : BlockType, right : BlockType, ctx : ErrCtx) -> Bool {
  match root_of(ctx) {
    ExpectedBlock(got, exp) => left == got && right == exp
    DeclarationBlock(declared, defined) => left == defined && right == declared
    Expected(got, exp) =>
      block_is_inner_of(left, got) && block_is_inner_of(right, exp)
    Declaration(declared, defined) =>
      block_is_inner_of(left, defined) && block_is_inner_of(right, declared)
    _ => false
  }
}

///|
/// Is `v` the boxed version of the block type `b`?
fn block_is_inner_of(b : BlockType, v : ValueType) -> Bool {
  match v {
    @symbols.ValueType::BoxedType(inner, _) => inner == b
    _ => false
  }
}

///|
/// The message of a mismatch between two types (upstream's `TypeMismatch`,
/// which shows them aligned once they get long).
fn type_mismatch_text(exp : String, got : String) -> String {
  if exp.length() + got.length() < 25 {
    "Expected \{exp} but got \{got}."
  } else {
    (
      $|Expected type
      $|  \{exp}
      $|but got type
      $|  \{got}
    )
  }
}

///|
/// How a mismatch reads in a heading: the claim, or the aligned four-line form
/// once the types get long (upstream `TypeMismatch.show`).
fn show_of(issue : String, ctx : ErrCtx) -> String {
  match root_of(ctx) {
    Expected(got, exp) => type_mismatch_text("\{exp}", "\{got}")
    ExpectedBlock(got, exp) => type_mismatch_text("\{exp}", "\{got}")
    Declaration(declared, defined) =>
      "Type \{defined} does not match the declared type \{declared}."
    DeclarationBlock(declared, defined) =>
      "Type \{defined} does not match the declared type \{declared}."
    PatternMatch(scrutinee, matched) =>
      "Pattern matches against type \{matched} but scrutinee has type \{scrutinee}."
    MergeTypes(_, _, origin) =>
      match origin {
        IfArms(_, _) => "The branches of this `if` have incompatible types."
        WhileArms(_, _) =>
          "The branches of this `while` have incompatible types."
        MatchArms(_, _) =>
          "The clauses of this `match` have incompatible types."
        NoArms => issue
      }
    _ => issue
  }
}

///|
/// The claim of a failure: what the diagnostic says, which for a comparison
/// that descended into a component is the *root*'s summary, not the component's
/// (upstream `ErrorContext.claim`). It is always one line, so that a diagnostic
/// nested under another can hang it off a caret even where its own heading is
/// the aligned form.
fn claim_of(issue : String, ctx : ErrCtx) -> String {
  match root_of(ctx) {
    Expected(got, exp) => "Expected \{exp} but got \{got}."
    ExpectedBlock(got, exp) => "Expected \{exp} but got \{got}."
    _ => show_of(issue, ctx)
  }
}

///|
/// How a mismatch reads (upstream `ErrorContext.mismatch`).
fn mismatch_of(left : String, right : String, ctx : ErrCtx) -> String {
  match root_of(ctx) {
    MergeTypes(_, _, _) => "\{left} and \{right} differ"
    _ => "Expected \{right} but got \{left}"
  }
}

///|
/// The notes of a failure: for an arm merge, the two arms' types at their own
/// places, and otherwise (and additionally) the failing component, unless the
/// claim already names it.
fn failure_notes(
  ctx : ErrCtx,
  issue : String,
  claimed : Bool,
) -> Array[@util.Subdiagnostic] {
  let notes : Array[@util.Subdiagnostic] = []
  if root_of(ctx) is MergeTypes(left, right, origin) && !(origin is NoArms) {
    let noun = origin.noun()
    notes.push(@util.Note("This \{noun} has type \{left}.", origin.left_span()))
    notes.push(
      @util.Note("This \{noun} has type \{right}.", origin.right_span()),
    )
  }
  if !claimed {
    notes.push(@util.Note("\{issue}.", None))
  }
  notes
}

///|
/// The span of the expression a statement list ends in: that is where the type
/// of the statement is decided, and the only place where a handler clause's
/// result is compared against the type of the handled statement (upstream
/// attaches `Because.HandlerClauseResult` to exactly that comparison; a nested
/// one, e.g. inside a `val` of the clause, keeps the plain explanation).
fn result_span(stmt : Stmt) -> Span {
  match stmt.kind {
    BlockStmt(inner) => result_span(inner)
    DefStmt(_, rest) => result_span(rest)
    ExprStmt(term, _) => term.span
    Return(term) => term.span
  }
}

///|
/// Is the failure of this comparison the result of a handler clause, checked
/// against the type of the handled statement? (upstream's
/// `Expected(got, exp, _, _, Some(Because.HandlerClauseResult(...)))`).
///
/// The clause's expectation is passed down to the handled statement and to
/// everything the clause body is made of, so any comparison against the type of
/// the handled statement explains `resume`. Comparisons with an expectation of
/// their own — the result of a function literal, say — do not see it (the
/// literal's body is checked with the explanation cleared).
fn Typer::handler_clause_failure(
  self : Typer,
  ctx : ErrCtx,
  handler : HandlerResult,
) -> ValueType? {
  match root_of(ctx) {
    Expected(got, exp) =>
      if same_value_type(
          self.st.u.prune_value(exp),
          self.st.u.prune_value(handler.tpe),
        ) {
        Some(got)
      } else {
        None
      }
    _ => None
  }
}

///|
/// The type `resume` takes, if the clause can resume with a value of it, and how
/// that call reads (upstream `ErrorContext.resumesWith`).
fn resumes_with(resume : BlockType) -> (ValueType, String)? {
  match resume {
    @symbols.BlockType::FunctionType(_, _, vparams, bparams, _, _) =>
      match (vparams, bparams) {
        ([argument], []) => Some((argument, "resume(...)"))
        (
          [],
          [
            @symbols.BlockType::FunctionType(
              _,
              _,
              _,
              inner_bparams,
              argument,
              _,
            ),
          ],
        ) =>
          Some(
            (
              argument,
              if inner_bparams.is_empty() {
                "resume { ... }"
              } else {
                "resume { {...} => ... }"
              },
            ),
          )
        _ => None
      }
    _ => None
  }
}

///|
/// Why a handler clause's result does not fit, as subdiagnostics (upstream
/// `ErrorContext.explain` for `Because.HandlerClauseResult`): resuming with the
/// result is suggested when its type is the one `resume` takes, and otherwise
/// the clause is told what `resume` and the handled statement are.
fn handler_result_notes(
  handler : HandlerResult,
  got : ValueType,
  tpe : String,
  resume : String,
  issue : String,
  claimed : Bool,
) -> Array[@util.Subdiagnostic] {
  let notes : Array[@util.Subdiagnostic] = []
  // The claim already names the mismatch when it is the comparison itself that
  // failed (upstream's issue is only passed when the comparison descended into
  // a component).
  if !claimed {
    notes.push(@util.Note("\{issue}.", None))
  }
  match resumes_with(handler.resume) {
    Some((argument, syntax)) =>
      if same_value_type(got, argument) {
        notes.push(
          @util.Help(
            "Did you mean to resume with it, `\{syntax}`? Here, `resume` has type \{handler.resume}.",
          ),
        )
      } else {
        handler_notes(notes, handler, tpe, resume)
      }
    None => handler_notes(notes, handler, tpe, resume)
  }
  notes
}

///|
fn handler_notes(
  notes : Array[@util.Subdiagnostic],
  handler : HandlerResult,
  tpe : String,
  resume : String,
) -> Unit {
  notes.push(
    @util.Note(
      "\{tpe} is the type of the handled statement.",
      Some(handler.handled),
    ),
  )
  notes.push(
    @util.Note("In this handler clause, `resume` has type \{resume}.", None),
  )
}

///|
/// A message with the given notes attached, in order.
fn with_notes(msg : Message, notes : ArrayView[@util.Subdiagnostic]) -> Message {
  let mut out = msg
  for note in notes {
    out = match note {
      @util.Note(text, at) => out.note(text, at)
      @util.Help(text) => out.help(text)
    }
  }
  out
}

///|
/// Reports a mismatch between two value types (upstream
/// `error(left, right, ctx)`).
fn Typer::error_types(
  self : Typer,
  left : ValueType,
  right : ValueType,
  ctx : ErrCtx,
) -> Unit {
  let issue = mismatch_of("\{left}", "\{right}", ctx)
  let msg = Message::error(self.focus, show_of(issue, ctx)).with_claim(
    claim_of(issue, ctx),
  )
  self.error_message(
    with_notes(msg, self.failure_notes_of(left, right, ctx, issue)),
  )
}

///|
/// The notes of a failed comparison: the handler-clause explanation when the
/// failure is the result of a clause, and the general ones otherwise.
fn Typer::failure_notes_of(
  self : Typer,
  left : ValueType,
  right : ValueType,
  ctx : ErrCtx,
  issue : String,
) -> Array[@util.Subdiagnostic] {
  if self.handler_result is Some(handler) {
    if self.handler_clause_failure(ctx, handler) is Some(got) {
      return handler_result_notes(
        handler,
        got,
        "\{self.st.u.prune_value(handler.tpe)}",
        "\{self.st.u.prune_block(handler.resume)}",
        issue,
        is_claimed(left, right, ctx),
      )
    }
  }
  failure_notes(ctx, issue, is_claimed(left, right, ctx))
}

///|
/// Reports a mismatch between two value types and aborts (upstream
/// `abort(left, right, ctx)`).
fn[T] Typer::abort_types(
  self : Typer,
  left : ValueType,
  right : ValueType,
  ctx : ErrCtx,
) -> T raise EffektError {
  let issue = mismatch_of("\{left}", "\{right}", ctx)
  let msg = Message::error(self.focus, show_of(issue, ctx)).with_claim(
    claim_of(issue, ctx),
  )
  self.abort_message(
    with_notes(msg, self.failure_notes_of(left, right, ctx, issue)),
  )
}

///|
/// Reports a mismatch between two block types (upstream's block-type overload
/// of `error`, which can only reach the claim and the issue note).
fn Typer::error_blocks(
  self : Typer,
  left : BlockType,
  right : BlockType,
  ctx : ErrCtx,
) -> Unit {
  let issue = mismatch_of("\{left}", "\{right}", ctx)
  let msg = Message::error(self.focus, show_of(issue, ctx)).with_claim(
    claim_of(issue, ctx),
  )
  self.error_message(
    with_notes(
      msg,
      failure_notes(ctx, issue, is_claimed_block(left, right, ctx)),
    ),
  )
}

///|
/// Reports a failure that was found for a reason of its own (`issue` says what
/// it is, e.g. the two effect sets), with the claim of the surrounding context
/// (upstream `error(issue, ctx)`).
fn Typer::error_issue(self : Typer, issue : String, ctx : ErrCtx) -> Unit {
  let msg = Message::error(self.focus, show_of(issue, ctx)).with_claim(
    claim_of(issue, ctx),
  )
  self.error_message(with_notes(msg, failure_notes(ctx, issue, false)))
}

///|
/// Like `error_issue`, but aborts.
fn[T] Typer::abort_issue(
  self : Typer,
  issue : String,
  ctx : ErrCtx,
) -> T raise EffektError {
  let msg = Message::error(self.focus, show_of(issue, ctx)).with_claim(
    claim_of(issue, ctx),
  )
  self.abort_message(with_notes(msg, failure_notes(ctx, issue, false)))
}

///|
/// Aborts with a plain diagnostic at the current focus. The constraint solver
/// reports a violated capture bound this way: upstream's
/// `Constraints.checkConsistency` aborts without an `ErrorContext`, so the
/// message is just `Not allowed {io}`.
fn[T] Typer::abort_issue_plain(
  self : Typer,
  issue : String,
) -> T raise EffektError {
  self.abort_message(Message::error(self.focus, issue))
}

///|

///|
fn Typer::require_subtype_value(
  self : Typer,
  got : ValueType,
  expected : ValueType,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  self.unify_value_types(
    self.st.u.prune_value(got),
    self.st.u.prune_value(expected),
    ctx,
  )
}

///|
/// Checks that `got` can be unified with `expected`.
///
/// `span` (when given) becomes the focus while unifying: a capture-set
/// conflict is reported by `Unification` at the current focus, and without
/// this it would point at whatever term happened to be checked last (a `box`
/// whose inferred capture does not fit its expected type is the common case).
fn Typer::match_expected(
  self : Typer,
  got : ValueType,
  expected : ValueType,
  span : Span?,
) -> Unit raise EffektError {
  let saved = self.focus
  if span is Some(s) {
    self.focus = s
  }
  defer {
    self.focus = saved
  }
  let ctx = Expected(
    self.st.u.prune_value(got),
    self.st.u.prune_value(expected),
  )
  self.unify_value_types(
    self.st.u.prune_value(got),
    self.st.u.prune_value(expected),
    ctx,
  )
}

///|
/// `match_expected` for a block type (a block variable, a `new`, a literal
/// where a block is expected): upstream's `matchExpected(got, exp)` is
/// overloaded on value and block types.
fn Typer::match_expected_block(
  self : Typer,
  got : BlockType,
  expected : BlockType,
  span : Span?,
) -> Unit raise EffektError {
  let saved = self.focus
  if span is Some(s) {
    self.focus = s
  }
  defer {
    self.focus = saved
  }
  self.unify_block_types(
    self.st.u.prune_block(got),
    self.st.u.prune_block(expected),
    ExpectedBlock(self.st.u.prune_block(got), self.st.u.prune_block(expected)),
  )
}

///|
fn Typer::match_pattern(
  self : Typer,
  scrutinee : ValueType,
  pattern_tpe : ValueType,
) -> Unit raise EffektError {
  self.unify_value_types(
    self.st.u.prune_value(scrutinee),
    self.st.u.prune_value(pattern_tpe),
    PatternMatch(
      self.st.u.prune_value(scrutinee),
      self.st.u.prune_value(pattern_tpe),
    ),
  )
}

///|
/// Mirrors `TypeComparer.unifyValueTypes`. Coercions (`Any` / `Nothing`) are
/// checked structurally but not recorded, see the report.
///
/// Note: only *unification variables* are solved. A rigid type parameter
/// (e.g. `R` while checking `extern def f[R](x: R)`) is not — it takes part in
/// the structural comparison, and a unification variable on the *other* side is
/// solved instead. (Getting this wrong makes `f(x)` fail whenever the argument
/// has a rigid type.)
fn Typer::unify_value_types(
  self : Typer,
  tpe1 : ValueType,
  tpe2 : ValueType,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  guard tpe1 != tpe2 else { return }
  // solve the unification variable, whichever side it is on
  if tpe1 is @symbols.ValueType::ValueTypeRef(x) && self.st.u.is_type_var(x) {
    self.learn(x, tpe2, ctx)
    return
  }
  if tpe2 is @symbols.ValueType::ValueTypeRef(x) && self.st.u.is_type_var(x) {
    self.learn(x, tpe1, ctx)
    return
  }
  // coercions: `Nothing <: T` and `T <: Any`. Upstream only admits these in
  // covariant positions and records a coercion; we accept them everywhere and
  // do not record them (see the report).
  guard tpe1 != t_bottom() && tpe2 != t_top() else { return }
  match (tpe1, tpe2) {
    (
      @symbols.ValueType::ValueTypeApp(c1, args1),
      @symbols.ValueType::ValueTypeApp(c2, args2),
    ) =>
      if !(c1 == c2) {
        self.unify_fail(tpe1, tpe2, TypeConstructor(ctx))
      } else if args1.length() != args2.length() {
        self.abort(
          self.focus,
          "Argument count does not match \{tpe1} vs. \{tpe2}",
        )
      } else {
        for i in 0..<args1.length() {
          self.unify_value_types(
            args1[i],
            args2[i],
            TypeConstructorArgument(ctx),
          )
        }
      }
    (
      @symbols.ValueType::BoxedType(b1, c1),
      @symbols.ValueType::BoxedType(b2, c2),
    ) => {
      self.unify_block_types(b1, b2, BoxedTypeBlock(ctx))
      self.unify_captures(c1, c2, BoxedTypeCapture(ctx))
    }
    _ =>
      if tpe1 == t_bottom() || tpe2 == t_top() {
        ()
      } else {
        self.unify_fail(tpe1, tpe2, ctx)
      }
  }
}

///|
fn Typer::unify_fail(
  self : Typer,
  tpe1 : ValueType,
  tpe2 : ValueType,
  ctx : ErrCtx,
) -> Unit {
  self.error_types(tpe1, tpe2, ctx)
}

///|
/// Records that `x` is `t`; when `x` was solved already, the new type is
/// compared against the existing one (upstream `Constraints.learn`).
///
/// The comparison order follows upstream's two branches. A *variable* on the
/// other side connects the two nodes (`connectNodes`), which merges the types
/// the two nodes already know in the order (this one's, the other one's):
/// `examples/neg/patternmatch` merges two `Box` arguments this way and its note
/// says `Int and Bool differ`, not `Bool and Int`. A concrete type is merged as
/// `(new, existing)`.
///
/// The new type is learned in either case — upstream's `learnType` ends with
/// `typeConstraints.learn(x, tpe)` — so a conflicting learn leaves the variable
/// substituted by the most recent type. That is what turns the conflicting arm
/// of `examples/neg/inference`'s `test2` into the outer "Expected Int but got
/// String.": the merge recorded the "clauses have incompatible types"
/// diagnostic, the node now says `String`, and the `match` is checked against
/// `Int` afterwards.
fn Typer::learn(
  self : Typer,
  x : Sym,
  t : ValueType,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  if self.st.u.types.get(x.uid()) is Some(existing) {
    let other = match t {
      @symbols.ValueType::ValueTypeRef(y) =>
        if self.st.u.is_type_var(y) {
          self.st.u.types.get(y.uid())
        } else {
          None
        }
      _ => None
    }
    if other is Some(other_tpe) {
      self.unify_value_types(
        self.st.u.prune_value(existing),
        self.st.u.prune_value(other_tpe),
        MergeInvariant(ctx),
      )
    } else {
      self.unify_value_types(
        self.st.u.prune_value(t),
        self.st.u.prune_value(existing),
        MergeInvariant(ctx),
      )
    }
    self.st.u.set_type(x, t)
  } else {
    self.st.u.set_type(x, t)
  }
}

///|
fn Typer::unify_block_types(
  self : Typer,
  tpe1 : BlockType,
  tpe2 : BlockType,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  let tpe1 = self.st.u.prune_block(tpe1)
  let tpe2 = self.st.u.prune_block(tpe2)
  match (tpe1, tpe2) {
    (
      @symbols.BlockType::FunctionType(
        tparams1,
        capts1,
        vps1,
        bps1,
        ret1,
        effs1,
      ),
      @symbols.BlockType::FunctionType(
        tparams2,
        capts2,
        vps2,
        bps2,
        ret2,
        effs2,
      ),
    ) => {
      if tparams1.length() != tparams2.length() {
        self.abort_issue(
          "Expected \{pluralized(tparams2.length(), "type parameter")} but got \{tparams1.length()}",
          ctx,
        )
      }
      if vps1.length() != vps2.length() {
        self.abort_issue(
          "Expected \{pluralized(vps2.length(), "value parameter")} but got \{vps1.length()}",
          ctx,
        )
      }
      if bps1.length() != bps2.length() {
        self.abort_issue(
          "Expected \{pluralized(bps2.length(), "block parameter")} but got \{bps1.length()}",
          ctx,
        )
      }
      if capts1.length() != capts2.length() {
        // With as many block parameters, the capture parameters differ in
        // number only through the effects.
        self.abort_issue(
          "Expected the effects \{effs2} but got \{effs1}",
          FunctionEffects(ctx),
        )
      }
      // The parameters of the *given* type are the ones the comparison is
      // about: map the expected type's type and capture parameters to them
      // (upstream `unifyFunctionTypes`: `Substitutions(tparams2 zip targs1,
      // cparams2 zip cparams1.map(CaptureSet(_)))`). Without the type
      // substitution a generic function type never compares equal to itself
      // under a different name (`hofPoly {ConstructPoly}`).
      let params2 = capture_params_of(capts2)
      let subst = Substitutions::types(
        tparams2,
        tparams1.map(t => @symbols.ValueType::ValueTypeRef(t)),
      ).compose(Substitutions::captures(params2, capts1))
      for i in 0..<vps1.length() {
        self.unify_value_types(
          vps1[i],
          subst.substitute_value(vps2[i]),
          FunctionArgument(tpe1, tpe2, ctx),
        )
      }
      for i in 0..<bps1.length() {
        self.unify_block_types(
          bps1[i],
          subst.substitute_block(bps2[i]),
          FunctionArgument(tpe1, tpe2, ctx),
        )
      }
      self.unify_value_types(
        ret1,
        subst.substitute_value(ret2),
        FunctionReturn(ctx),
      )
      self.unify_effects(
        effs1,
        subst.substitute_effects(effs2),
        FunctionEffects(ctx),
      )
    }
    (
      @symbols.BlockType::InterfaceType(c1, args1),
      @symbols.BlockType::InterfaceType(c2, args2),
    ) =>
      if !(c1 == c2) {
        self.error_blocks(tpe1, tpe2, TypeConstructor(ctx))
      } else {
        for i in 0..<args1.length().min(args2.length()) {
          self.unify_value_types(
            args1[i],
            args2[i],
            TypeConstructorArgument(ctx),
          )
        }
      }
    _ => self.error_blocks(tpe1, tpe2, ctx)
  }
}

///|
/// Do two interface types have the same constructor and the same arguments?
fn same_interface_type(a : BlockType, b : BlockType) -> Bool {
  match (a, b) {
    (
      @symbols.BlockType::InterfaceType(c1, args1),
      @symbols.BlockType::InterfaceType(c2, args2),
    ) => c1 == c2 && args1 == args2
    _ => false
  }
}

///|
/// Do two effect sets contain the same interface types (in the same order)?
fn same_effects(a : ArrayView[BlockType], b : ArrayView[BlockType]) -> Bool {
  guard a.length() == b.length() else { return false }
  for i in 0..<a.length() {
    guard same_interface_type(a[i], b[i]) else { return false }
  }
  true
}

///|
/// Effects are compared for equality. Upstream's `unifyEffects` (since #1564,
/// "infer effects' type arguments more often") also *solves* an effect's type
/// arguments when an effect on one side can only equal one on the other:
/// `g(1) {act}` with `g[E] { act: Int => Int / Exception[E] }` learns `E` from
/// `act` that way. Without this, the capability lookup guesses the effect
/// argument from the closest handler and the core phase crashes.
fn Typer::unify_effects(
  self : Typer,
  effs1 : Effects,
  effs2 : Effects,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  // compare the *substituted* effect sets: two effects that only differ in an
  // already solved unification variable are the same effect
  let l1 = self.st.u.prune_effects(effs1).distinct().to_list()
  let l2 = self.st.u.prune_effects(effs2).distinct().to_list()
  // `mayEqual`: same constructor, and either the same interface type or one of
  // them still has an unknown argument.
  fn may_equal(e1 : BlockType, e2 : BlockType) -> Bool {
    match (e1, e2) {
      (
        @symbols.BlockType::InterfaceType(c1, _),
        @symbols.BlockType::InterfaceType(c2, _),
      ) =>
        c1 == c2 &&
        (
          same_interface_type(e1, e2) ||
          !self.unknowns_block(e1).is_empty() ||
          !self.unknowns_block(e2).is_empty()
        )
      _ => false
    }
  }
  // For every effect: the effects on the *other* side it may equal.
  let candidates : Array[(BlockType, Array[(BlockType, BlockType)])] = []
  for e1 in l1 {
    let pairs : Array[(BlockType, BlockType)] = []
    for e2 in l2 {
      if may_equal(e1, e2) {
        pairs.push((e1, e2))
      }
    }
    candidates.push((e1, pairs))
  }
  for e2 in l2 {
    let pairs : Array[(BlockType, BlockType)] = []
    for e1 in l1 {
      if may_equal(e1, e2) {
        pairs.push((e1, e2))
      }
    }
    candidates.push((e2, pairs))
  }
  let no_partner = candidates.any(entry => entry.1.is_empty())
  if no_partner {
    // The sets cannot be equal (a known mismatch), even if one side still has
    // an unknown. The message names the unsubstituted sets, like upstream.
    self.error_issue("Expected the effects \{effs2} but got \{effs1}", ctx)
    return
  }
  // If an effect may equal exactly one on the other side, it does: unify them
  // (this is what solves the type arguments).
  let forced : Array[(BlockType, BlockType)] = []
  for entry in candidates {
    let pairs = entry.1
    if pairs.length() == 1 {
      let (e1, e2) = pairs[0]
      @util.push_unique_by(forced, (e1, e2), (a, b) => {
        same_interface_type(a.0, b.0) && same_interface_type(a.1, b.1)
      })
    }
  }
  for (e1, e2) in forced {
    self.unify_block_types(e1, e2, ctx)
  }
  // If there is anything left, try progressing or defer to an existing error.
  let undecided : Array[BlockType] = []
  for (eff, pairs) in candidates {
    if pairs.length() > 1 {
      @util.push_unique_by(undecided, eff, same_interface_type)
    }
  }
  if !undecided.is_empty() {
    let progress = !same_effects(
        self.st.u.prune_effects(effs1).distinct().to_list(),
        l1,
      ) ||
      !same_effects(self.st.u.prune_effects(effs2).distinct().to_list(), l2)
    if progress {
      self.unify_effects(effs1, effs2, ctx)
    } else {
      for eff in undecided {
        self.assert_concrete_effect(eff, self.focus)
      }
    }
  }
}

///|
fn Typer::unify_captures(
  self : Typer,
  c1 : Captures,
  c2 : Captures,
  ctx : ErrCtx,
) -> Unit raise EffektError {
  self.require_subregion_ctx(c1, c2, ctx)
  self.require_subregion_ctx(c2, c1, ctx)
}

///|
/// Runs `f` with the focus set to `span`, restoring it afterwards (upstream's
/// `C.at(tree)`: the focus is lexically scoped, so a nested check does not
/// leak its own position into the enclosing one).
fn[T] Typer::at(
  self : Typer,
  span : Span,
  f : () -> T raise EffektError,
) -> T raise EffektError {
  let saved = self.focus
  self.focus = span
  // `defer` also runs when `f` raises, so a comparison that aborts cannot leak
  // its focus into an enclosing diagnostic.
  defer {
    self.focus = saved
  }
  f()
}

///|
/// Which construct's arms are joined (see `Typer::join`).
pub(all) enum JoinKind {
  IfKind
  WhileKind
  MatchKind
}

///|
fn JoinKind::origin(
  self : JoinKind,
  left : Span?,
  right : Span?,
) -> MergeOrigin {
  match self {
    IfKind => IfArms(left, right)
    WhileKind => WhileArms(left, right)
    MatchKind => MatchArms(left, right)
  }
}

///|
/// The join of all types, used to merge the arms of `if` and `match`.
pub fn Typer::join(
  self : Typer,
  expected : ValueType?,
  kind : JoinKind,
  tpes_and_terms : ArrayView[(ValueType, Span?)],
) -> ValueType raise EffektError {
  let mut result : ValueType? = None
  let mut first_span : Span? = None
  for (tpe, span) in tpes_and_terms {
    if result is Some(acc) {
      // The merge reports the arms' *substituted* types
      // (`MergeTypes(Context.unification(t1), unification(t2))`).
      //
      // A mismatch between two concrete arms is an `abort` (upstream
      // `TypeMerger.mergeValueTypes`), so the phase ends here: the arms' own
      // diagnostics were recorded while they were checked against the
      // expected type, and nothing after the join is reported
      // (`examples/neg/typer/if_without_else_position`: the `()` of the
      // missing else is the only other message). Only a merge that just
      // *constrains* a unification variable returns — it records through
      // `error` and checking goes on, which is why
      // `examples/neg/inference` reports later definitions and the join's
      // second pass.
      let merged = self.merge_value_types(
        acc,
        tpe,
        MergeTypes(
          self.st.u.prune_value(acc),
          self.st.u.prune_value(tpe),
          kind.origin(first_span, span),
        ),
      )
      result = Some(merged)
    } else {
      result = Some(tpe)
      first_span = span
    }
  }
  let joined = if result is Some(t) {
    t
  } else {
    expected.unwrap_or(t_bottom())
  }
  // Upstream checks every arm again against the join ("check again to insert
  // coercions; TODO this duplicates errors"). The context keeps the
  // *unsubstituted* arm and join types, which is why `examples/neg/patternmatch`
  // shows `Box[A]` on both sides and names the differing type arguments in the
  // note. The diagnostic is reported at the *join's* focus (the `if` or `match`
  // itself), not at the arm: upstream's `Expected` carries the arm's tree only
  // to attach a coercion to it.
  for (tpe, _) in tpes_and_terms {
    self.require_subtype_value(tpe, joined, Expected(tpe, joined))
  }
  joined
}

///|
/// Mirrors `TypeMerger.mergeValueTypes`.
///
/// Like upstream, the structural cases return the *unsubstituted* first
/// operand: `join` compares every arm against that result again with an
/// `Expected` context that renders the arm and the join, and a substituted
/// result would hide the type arguments the message is about.
///
/// The cases are also matched on the unsubstituted types. An arm that is still
/// a unification variable takes the constraint path even when the variable is
/// solved (`case Cons(a, rest) => a` in `examples/neg/inference`): the merge
/// then records through `error` and checking continues, which is what makes
/// that file report the join's second pass and later definitions. Only two
/// concrete, incompatible arms reach `abort`.
fn Typer::merge_value_types(
  self : Typer,
  old : ValueType,
  new : ValueType,
  ctx : ErrCtx,
) -> ValueType raise EffektError {
  guard old != new else { return old }
  guard old != t_top() && new != t_top() else { return t_top() }
  guard old != t_bottom() else { return new }
  guard new != t_bottom() else { return old }
  match (old, new) {
    // `old` is a unification variable: constrain it. This also covers a solved
    // variable — `learn` then merges the new type into the existing one
    // (`MergeInvariant`), which only records.
    (@symbols.ValueType::ValueTypeRef(x), t) =>
      if self.st.u.is_type_var(x) {
        self.learn(x, t, ctx)
        old
      } else {
        // a rigid type parameter is not a unification variable; the *other*
        // side may be one
        match t {
          @symbols.ValueType::ValueTypeRef(y) =>
            if self.st.u.is_type_var(y) {
              self.learn(y, old, ctx)
              new
            } else {
              self.abort_types(old, new, ctx)
            }
          _ => self.abort_types(old, new, ctx)
        }
      }
    (t, @symbols.ValueType::ValueTypeRef(x)) =>
      if self.st.u.is_type_var(x) {
        self.learn(x, t, ctx)
        new
      } else {
        self.abort_types(old, new, ctx)
      }
    (
      @symbols.ValueType::ValueTypeApp(c1, args1),
      @symbols.ValueType::ValueTypeApp(c2, args2),
    ) => {
      if !(c1 == c2) {
        // `MergeTypes` explains this as incompatible arms of an `if`/`match`,
        // which is the only context `join` passes in.
        self.abort_types(old, new, ctx)
      }
      for i in 0..<args1.length().min(args2.length()) {
        self.unify_value_types(args1[i], args2[i], TypeConstructorArgument(ctx))
      }
      old
    }
    (
      @symbols.ValueType::BoxedType(b1, c1),
      @symbols.ValueType::BoxedType(b2, c2),
    ) => {
      self.unify_block_types(b1, b2, BoxedTypeBlock(ctx))
      self.unify_captures(c1, c2, BoxedTypeCapture(ctx))
      old
    }
    _ => self.abort_types(old, new, ctx)
  }
}

// ---------------------------------------------------------------------------
// Instantiating type schemes
// ---------------------------------------------------------------------------

///|
/// The result of instantiating a function type.
pub(all) struct Instantiated {
  vparams : Array[ValueType]
  bparams : Array[BlockType]
  ret : ValueType
  effs : Effects
}

///|
/// The type and capture parameters of an instantiation together with what they
/// are instantiated with (upstream `Instantiation`).
priv struct Instantiation {
  tparams : Array[Sym]
  targs : Array[ValueType]
  cparams : Array[Sym]
  cargs : Array[Captures]
}

///|
/// Drops the binders a nested function type shadows (upstream
/// `TypeInstantiator.without`).
fn Instantiation::without(
  self : Instantiation,
  tparams : ArrayView[Sym],
  cparams : ArrayView[Sym],
) -> Instantiation {
  let ts : Array[Sym] = []
  let ta : Array[ValueType] = []
  for i in 0..<self.tparams.length() {
    if !tparams.contains(self.tparams[i]) {
      ts.push(self.tparams[i])
      ta.push(self.targs[i])
    }
  }
  let cs : Array[Sym] = []
  let ca : Array[Captures] = []
  for i in 0..<self.cparams.length() {
    if !cparams.contains(self.cparams[i]) {
      cs.push(self.cparams[i])
      ca.push(self.cargs[i])
    }
  }
  { tparams: ts, targs: ta, cparams: cs, cargs: ca, }
}

///|
/// Upstream `Unification.mergeCaptures` in the covariant `MergeCaptures`
/// context, which is what instantiation uses: the concrete elements become the
/// lower bound of a *fresh* capture variable, and the substituted capture
/// variables flow into it.
///
/// The fresh variable matters: substituting `{r}` with `r ↦ ?x` must not yield
/// the concrete set `{?x}`. A concrete set cannot grow, so a later constraint
/// that adds captures to the flow (the caller passes the region, for instance)
/// would be reported as "Used capture ?x is not in the allowed set …" even
/// though upstream simply widens the variable.
fn Typer::merge_captures(
  self : Typer,
  sets : ArrayView[Captures],
  concrete : Array[Sym],
) -> Captures {
  let concrete = concrete.copy()
  let variables : Array[Sym] = []
  for s in sets {
    match self.st.u.prune_captures(s) {
      @symbols.Captures::CaptureSetOf(cs) =>
        for x in cs {
          if !concrete.contains(x) {
            concrete.push(x)
          }
        }
      @symbols.Captures::CaptVar(x) =>
        if !variables.contains(x) {
          variables.push(x)
        }
    }
  }
  guard !variables.is_empty() else {
    return @symbols.Captures::CaptureSetOf(concrete)
  }
  let v = self.fresh_capt_var("substitution")
  ignore(self.st.u.require_lower(concrete, v))
  for b in variables {
    self.st.u.link(b.uid(), v.uid(), [])
  }
  ignore(self.st.u.propagate())
  @symbols.Captures::CaptVar(v)
}

///|
/// `instantiate(captures)`: replaces the capture parameters of a set by their
/// instantiation (upstream `TypeInstantiator.instantiate`).
fn Typer::instantiate_captures(
  self : Typer,
  c : Captures,
  inst : Instantiation,
) -> Captures {
  match self.st.u.prune_captures(c) {
    @symbols.Captures::CaptVar(_) as v => v
    @symbols.Captures::CaptureSetOf(cs) => {
      let contained : Array[Captures] = []
      let remaining : Array[Sym] = []
      for s in cs {
        if inst.cparams.search_by(p => p.uid() == s.uid()) is Some(i) {
          contained.push(inst.cargs[i])
        } else if !remaining.contains(s) {
          remaining.push(s)
        }
      }
      if contained.is_empty() {
        @symbols.Captures::CaptureSetOf(remaining)
      } else {
        self.merge_captures(contained, remaining)
      }
    }
  }
}

///|
/// `instantiate(tpe)` for value types (upstream `TypeInstantiator.instantiate`).
fn Typer::instantiate_value_type(
  self : Typer,
  t : ValueType,
  inst : Instantiation,
) -> ValueType {
  match t {
    @symbols.ValueType::ValueTypeRef(x) => {
      for i in 0..<inst.tparams.length() {
        if inst.tparams[i].uid() == x.uid() {
          return inst.targs[i]
        }
      }
      t
    }
    @symbols.ValueType::ValueTypeApp(c, args) =>
      @symbols.ValueType::ValueTypeApp(
        c,
        args.map(a => self.instantiate_value_type(a, inst)),
      )
    @symbols.ValueType::BoxedType(b, c) =>
      @symbols.ValueType::BoxedType(
        self.instantiate_block_type(b, inst),
        self.instantiate_captures(c, inst),
      )
  }
}

///|
/// `instantiate(tpe)` for block types (upstream `TypeInstantiator.instantiate`).
fn Typer::instantiate_block_type(
  self : Typer,
  t : BlockType,
  inst : Instantiation,
) -> BlockType {
  match t {
    @symbols.BlockType::InterfaceType(c, args) =>
      @symbols.BlockType::InterfaceType(
        c,
        args.map(a => self.instantiate_value_type(a, inst)),
      )
    @symbols.BlockType::FunctionType(tparams, capts, vps, bps, ret, effs) => {
      // do not substitute the parameters bound by this function type
      let inner = inst.without(tparams, capture_params_of(capts))
      @symbols.BlockType::FunctionType(
        tparams,
        capts.map(c => self.instantiate_captures(c, inner)),
        vps.map(v => self.instantiate_value_type(v, inner)),
        bps.map(b => self.instantiate_block_type(b, inner)),
        self.instantiate_value_type(ret, inner),
        Effects(effs.effects.map(e => self.instantiate_block_type(e, inner))),
      )
    }
  }
}

///|
/// `instantiate(tpe, tparams, targs, cargs)`: substitutes the type parameters
/// of a function type by the given type arguments and the capture parameters
/// by the given capture sets (upstream `Unification.instantiate`).
///
/// NOTE: in this port the first field of `BlockType::FunctionType` holds the
/// *type parameters* (see `Sym::annotated_type`), while the second holds one
/// capture set per block parameter and per effect.
pub fn Typer::instantiate(
  self : Typer,
  tpe : BlockType,
  tparams : Array[Sym],
  targs : Array[ValueType],
  cargs : Array[Captures],
) -> (Array[ValueType], Array[BlockType], ValueType, Effects) raise EffektError {
  match self.st.u.prune_block(tpe) {
    @symbols.BlockType::FunctionType(_, capts, vps, bps, ret, effs) => {
      if cargs.length() != capts.length() {
        self.abort(
          self.focus,
          "Capture arguments and parameter size mismatch: \{cargs.length()} vs. \{capts.length()}",
        )
      }
      if capts.length() != bps.length() + effs.distinct().size() {
        let message =
          $|Capture param count \{capts.length()} is not equal to bparam \{bps.length()} + control effects \{effs.distinct().size()}.
          $|  \{tpe}
        self.abort(self.focus, message)
      }
      let cparams : Array[Sym] = []
      for capt in capts {
        if capture_param_of(capt) is Some(x) {
          cparams.push(x)
        } else {
          cparams.push(Sym::wildcard())
        }
      }
      let inst = { tparams, targs, cparams, cargs, }
      (
        vps.map(v => self.instantiate_value_type(v, inst)),
        bps.map(b => self.instantiate_block_type(b, inst)),
        self.instantiate_value_type(ret, inst),
        Effects(effs.effects.map(e => self.instantiate_block_type(e, inst))),
      )
    }
    _ => self.abort(self.focus, "Expected function type.")
  }
}

///|
/// Instantiation of a constructor type: type arguments only.
fn Typer::instantiate_value(
  self : Typer,
  tpe : BlockType,
  tparams : Array[Sym],
  targs : Array[ValueType],
  cargs : Array[Captures],
) -> (Array[ValueType], ValueType) raise EffektError {
  let (vps, _, ret, _) = self.instantiate(tpe, tparams, targs, cargs)
  (vps, ret)
}

///|
/// Instantiation with fresh unification variables and capture variables.
fn Typer::instantiate_fresh(
  self : Typer,
  tpe : BlockType,
  tparams : Array[Sym],
) -> (Array[ValueType], Array[Captures], Instantiated) raise EffektError {
  let pruned = self.st.u.prune_block(tpe)
  match pruned {
    @symbols.BlockType::FunctionType(_, capts, _, _, _, _) => {
      let type_args = tparams.map(t => {
        @symbols.ValueType::ValueTypeRef(self.fresh_type_var(t))
      })
      let capt_args = capts.map(_c => {
        @symbols.Captures::CaptVar(self.fresh_capt_var("instantiation"))
      })
      let (vps, bps, ret, effs) = self.instantiate(
        pruned, tparams, type_args, capt_args,
      )
      (type_args, capt_args, { vparams: vps, bparams: bps, ret, effs, })
    }
    _ => self.abort(self.focus, "Expected function type.")
  }
}

// ---------------------------------------------------------------------------
// Type trees
// ---------------------------------------------------------------------------

///|
/// Resolves a source type to a value type.
pub fn Typer::resolve_value_type(
  self : Typer,
  t : TypeTree,
) -> ValueType raise EffektError {
  match t.kind {
    @source.TypeKind::ValueTypeTree(v) => v
    @source.TypeKind::BoxedType(inner, capts) => {
      let b = self.resolve_block_type(inner)
      let c = self.resolve_captures(capts)
      @symbols.ValueType::BoxedType(b, c)
    }
    @source.TypeKind::TypeRef(id, args) => {
      let sym = self.symbol_of_id(id)
      let resolved = args.map(a => self.resolve_value_type(a))
      self.type_symbol_application(sym, resolved, t.span)
    }
    @source.TypeKind::Effectful(_, _) =>
      self.abort(t.span, "Expected a value type, but got an effectful type.")
    @source.TypeKind::FunctionType(_, _, _, _, _) =>
      self.abort(t.span, "Expected a value type, but got a function type.")
    @source.TypeKind::BlockTypeTree(_) =>
      self.abort(t.span, "Expected a value type, but got a block type.")
  }
}

///|
pub fn Typer::resolve_block_type(
  self : Typer,
  t : TypeTree,
) -> BlockType raise EffektError {
  match t.kind {
    @source.TypeKind::ValueTypeTree(_) =>
      self.abort(t.span, "Expected a block type, but got a value type.")
    @source.TypeKind::BlockTypeTree(b) => b
    @source.TypeKind::TypeRef(id, args) => {
      let sym = self.symbol_of_id(id)
      let resolved = args.map(a => self.resolve_value_type(a))
      // An interface in block position keeps its type arguments, i.e.
      // `Exc[String]` resolves to `InterfaceType(Exc, [String])` (upstream:
      // `Namer.resolveBlockRef`). `type_symbol_application` is for value
      // positions and erases them, which used to make every handler for a
      // parameterized interface unable to find its own capability.
      if sym.is_block_type_constructor() {
        @symbols.BlockType::InterfaceType(sym, resolved)
      } else {
        match self.type_symbol_application(sym, resolved, t.span) {
          @symbols.ValueType::ValueTypeApp(_) as v =>
            self.abort(t.span, "Expected a block type, but got \{v}.")
          @symbols.ValueType::BoxedType(_, _) as v =>
            self.abort(t.span, "Expected a block type, but got \{v}.")
          @symbols.ValueType::ValueTypeRef(s) =>
            self.abort(
              t.span,
              "Expected a block type, but got \{@symbols.ValueType::ValueTypeRef(s)}.",
            )
        }
      }
    }
    @source.TypeKind::FunctionType(tparams, vparams, bparams, ret, effs) => {
      // capture parameters: one per block parameter and one per effect
      let cps : Array[Sym] = []
      let capts : Array[Captures] = []
      let bps : Array[BlockType] = []
      let tparam_syms : Array[Sym] = tparams.map(p => self.symbol_of_def(p))
      for (id, bpt) in bparams {
        let b = self.resolve_block_type(bpt)
        let capture = if id is Some(i) {
          match self.ctx.symbol_of(i.uid) {
            Some(@symbols.Sym::BlockParam(bp)) => bp.capture
            _ => Sym::capture_param(Name::local("anon"))
          }
        } else {
          Sym::capture_param(Name::local("anon"))
        }
        cps.push(capture)
        capts.push(@symbols.Captures::CaptureSetOf([capture]))
        bps.push(b)
      }
      let resolved_effs = effs.effs.map(e => self.resolve_block_type(e))
      let distinct_effs = @util.dedup_by(resolved_effs, same_type)
      for e in distinct_effs {
        let capture = Sym::capture_param(effect_name(e))
        cps.push(capture)
        capts.push(@symbols.Captures::CaptureSetOf([capture]))
      }
      let vps = vparams.map(v => self.resolve_value_type(v))
      let r = self.resolve_value_type(ret)
      @symbols.BlockType::FunctionType(
        tparam_syms,
        capts,
        vps,
        bps,
        r,
        Effects(distinct_effs),
      )
    }
    @source.TypeKind::Effectful(inner, effs) => {
      // `T / E` in block position: the type of a block with effects
      let b = self.resolve_block_type(inner)
      let resolved_effs = effs.effs.map(e => self.resolve_block_type(e))
      match b {
        @symbols.BlockType::FunctionType(
          tparams,
          capts,
          vps,
          bps,
          ret,
          inner_effs,
        ) =>
          @symbols.BlockType::FunctionType(
            tparams,
            capts,
            vps,
            bps,
            ret,
            eff_union(
              inner_effs,
              Effects(@util.dedup_by(resolved_effs, same_type)),
            ),
          )
        _ => b
      }
    }
    @source.TypeKind::BoxedType(_, _) =>
      self.abort(t.span, "Expected a block type, but got a boxed value type.")
  }
}

///|
pub fn Typer::resolve_block_ref(
  self : Typer,
  t : TypeTree,
) -> BlockType raise EffektError {
  let b = self.resolve_block_type(t)
  guard b is @symbols.BlockType::InterfaceType(_, _) else {
    self.abort(t.span, "Expected an interface type, but got \{b}.")
  }
  b
}

///|
fn Typer::resolve_captures(self : Typer, c : CaptureSetTree) -> Captures {
  let out : Array[Sym] = []
  for id in c.captures {
    if self.ctx.symbol_of(id.uid) is Some(s) {
      @util.push_unique(out, s)
    }
  }
  @symbols.Captures::CaptureSetOf(out)
}

///|
/// Applies a type constructor symbol to arguments.
fn Typer::type_symbol_application(
  self : Typer,
  sym : Sym,
  args : Array[ValueType],
  span : Span,
) -> ValueType raise EffektError {
  match sym {
    @symbols.Sym::TypeParam(_) | @symbols.Sym::UnificationVar(_) =>
      if !args.is_empty() {
        self.abort(span, "Type parameter cannot be applied to arguments.")
      } else {
        @symbols.ValueType::ValueTypeRef(sym)
      }
    @symbols.Sym::DataType(_)
    | @symbols.Sym::Record(_)
    | @symbols.Sym::ExternType(_)
    | @symbols.Sym::ErrorValueType(_) =>
      @symbols.ValueType::ValueTypeApp(sym, args)
    @symbols.Sym::Interface(_)
    | @symbols.Sym::ExternInterface(_)
    | @symbols.Sym::ErrorBlockType(_) =>
      if args.is_empty() {
        @symbols.ValueType::ValueTypeRef(sym)
      } else {
        // An interface used in a value position only makes sense through
        // `FunctionType` / `BoxedType`; keep it as a zero-argument reference.
        @symbols.ValueType::ValueTypeRef(sym)
      }
    @symbols.Sym::TypeAlias(a) => {
      if a.tparams.length() != args.length() {
        self.abort(span, "Wrong number of type arguments for the type alias.")
      }
      let subst = Substitutions::types(a.tparams, args)
      subst.substitute_value(a.tpe)
    }
    @symbols.Sym::EffectAlias(_) =>
      self.abort(span, "Expected a value type, but got an effect alias.")
    _ =>
      self.abort(
        span,
        "Expected a type constructor, but got \{sym.name().name}.",
      )
  }
}
