// Capability scopes.
//
// Mirrors `effekt/typer/CapabilityScope.scala`. The capability scope tracks
// which capabilities (block parameters of interface type) are in scope for a
// given effect, which is how effect operations find their receiver.

///|
/// A key that identifies an interface (effect) type: the capabilities bound for
/// an effect by its exact type are looked up with it (upstream keys them by
/// their interface type, which `==` cannot do for a type with parameters).
fn interface_key(t : BlockType) -> String {
  match t {
    @symbols.BlockType::InterfaceType(c, args) =>
      "\{c.uid()}[\{args.map(value_type_key).join(",")}]"
    @symbols.BlockType::FunctionType(_, _, _, _, _, _) => "fn:\{t}"
  }
}

///|
pub fn value_type_key(t : ValueType) -> String {
  match t {
    @symbols.ValueType::ValueTypeRef(s) => "t\{s.uid()}"
    @symbols.ValueType::ValueTypeApp(c, args) =>
      "c\{c.uid()}[\{args.map(value_type_key).join(",")}]"
    @symbols.ValueType::BoxedType(b, c) =>
      "@source.TermKind::Box(\{interface_key(b)},\{c})"
  }
}

///|
/// How a frame of capabilities is presented when an effect does not resolve to
/// one of them (upstream `CapabilityScope.candidate` and `BindSome.declaration`).
///
/// A `try { ... } with c: Exc { ... }` is the only binding form that *has* a
/// place per capability: the name `c` it was bound to, or the interface it
/// handles. The effects a definition declares have only the definition itself.
pub(all) struct CapabilityFrame {
  /// Where the capabilities of the frame were written, in the order they were
  /// bound. A capability without a place of its own is shown at `span`.
  places : Array[Span]
  /// The note about the binding itself ("main cannot have effects."), shown
  /// under a resolution that found no capability that fits.
  note : @util.Subdiagnostic?
  /// Where the frame bound its capabilities: the name of the definition whose
  /// effects they are, or the `try` itself. Missing for a frame without syntax.
  span : Span
}

///|
/// A frame without any syntax of its own: the capabilities it hands out are
/// created on demand, so they are shown by their type (upstream
/// `BindAll.candidate`).
fn CapabilityFrame::anonymous() -> CapabilityFrame {
  { places: [], note: None, span: Span::missing(), }
}

///|
/// The note about the effects a definition declares, for a resolution that
/// fails inside it (upstream `BindSome.declaration`). `at` is where the effects
/// are written, or the name of the definition when it declares none.
fn declared_effects_note(
  name : String,
  is_main : Bool,
  effects : ArrayView[BlockType],
  at : Span,
) -> @util.Subdiagnostic {
  if is_main {
    @util.Note("main cannot have effects.", Some(at))
  } else if effects.is_empty() {
    @util.Note("\{name} declares no effects.", Some(at))
  } else {
    @util.Note(
      "\{name} declares only the effects \{Effects(effects.to_owned())}.",
      Some(at),
    )
  }
}

///|
/// The capability scope: a stack of frames.
///   - `BindSome` fixes the capabilities for a set of effects (a `try ... with`
///     or an object / block literal that handles them).
///   - `BindDeclared` fixes the capabilities for the *declared* effects of a
///     definition. They are not handlers: a use of the effect inside the
///     definition still escapes it, and an implementation created in the body
///     must not capture them (`pos/issue603/issue603_5`).
///   - `BindAll` hands out fresh capabilities on demand (an unannotated
///     function: all effects it performs are handled by itself).
///
/// A frame keeps the capabilities in the order they were bound, not in a map:
/// one `try` may bind two capabilities of the same interface, and both are
/// candidates for an operation of it (`neg/capabilities/twice_explicit_*`).
pub(all) enum CapScope {
  GlobalCap
  BindDeclared(Array[Sym], CapabilityFrame, CapScope)
  BindSome(Array[Sym], CapabilityFrame, CapScope)
  BindAll(Array[Sym], CapabilityFrame, CapScope)
}

///|
/// The capabilities this frame bound, in the order they were bound.
fn CapScope::bound(self : CapScope) -> Array[Sym] {
  match self {
    GlobalCap => []
    BindDeclared(caps, _, _) | BindSome(caps, _, _) | BindAll(caps, _, _) =>
      caps
  }
}

///|
/// Where a capability of this frame is shown: the handler it was bound to, or
/// the binding itself. `Span::missing()` when the frame has no syntax.
fn CapScope::place_of(self : CapScope, cap : Sym) -> Span {
  match self {
    GlobalCap => Span::missing()
    BindDeclared(caps, frame, _)
    | BindSome(caps, frame, _)
    | BindAll(caps, frame, _) =>
      if caps.search_by(c => c == cap) is Some(i) && i < frame.places.length() {
        frame.places[i]
      } else {
        frame.span
      }
  }
}

///|
/// What the frame says about the binding itself, if anything.
fn CapScope::binding_note(self : CapScope) -> @util.Subdiagnostic? {
  match self {
    GlobalCap => None
    BindDeclared(_, frame, _) | BindSome(_, frame, _) | BindAll(_, frame, _) =>
      frame.note
  }
}

///|
/// The capability an enclosing *handler* bound explicitly for `tpe` (a
/// `BindSome` frame). `BindAll` and `BindDeclared` frames are skipped on
/// purpose: `BindAll` hands out fresh capabilities on demand, and `BindDeclared`
/// only models the effects a definition promises to perform, so reusing one
/// would make an implementation capture a capability that the enclosing context
/// does not actually provide (`pos/issue603/issue603_5`: an object whose
/// operation performs the function's own declared effect must not capture it).
fn CapScope::bound_capability_for(self : CapScope, tpe : BlockType) -> Sym? {
  let key = interface_key(tpe)
  match self {
    GlobalCap => None
    BindSome(caps, _, parent) => {
      // A frame may bind the same effect twice, so the last one wins: it is the
      // innermost handler of the two.
      let mut found : Sym? = None
      for cap in caps {
        if capability_type(cap) is Some(t) && interface_key(t) == key {
          found = Some(cap)
        }
      }
      if found is Some(cap) {
        Some(cap)
      } else {
        parent.bound_capability_for(tpe)
      }
    }
    BindDeclared(_, _, parent) => parent.bound_capability_for(tpe)
    BindAll(_, _, parent) => parent.bound_capability_for(tpe)
  }
}

///|
/// The frames a capability lookup asks, innermost first, stopping at the
/// outermost one that can answer (upstream `CapabilityScope.reached`): a
/// `BindAll` frame — an unannotated function — is the last one, because it can
/// always hand out a fresh capability, and a `BindDeclared` frame is a boundary
/// like a `BindSome` one.
fn CapScope::reached(self : CapScope) -> Array[CapScope] {
  let out : Array[CapScope] = []
  let mut scope = self
  while true {
    match scope {
      GlobalCap => break
      BindAll(_, _, _) => {
        out.push(scope)
        break
      }
      BindSome(_, _, parent) | BindDeclared(_, _, parent) => {
        out.push(scope)
        scope = parent
      }
    }
  }
  out
}

///|
/// The capabilities of this frame for effects of the interface of `tpe`, in the
/// order they were bound (upstream `ofInterface`). The type arguments are *not*
/// compared here: a capability that does not fit them is one of the candidates
/// that failed, and reporting why is how `neg/capabilities/other_types` reads.
fn CapScope::candidates_for(self : CapScope, tpe : BlockType) -> Array[Sym] {
  let ctor = match tpe {
    @symbols.BlockType::InterfaceType(c, _) => Some(c)
    @symbols.BlockType::FunctionType(_, _, _, _, _, _) => None
  }
  let out : Array[Sym] = []
  if ctor is Some(c) {
    for cap in self.bound() {
      if capability_type(cap)
        is Some(@symbols.BlockType::InterfaceType(other, _)) &&
        other == c &&
        !out.contains(cap) {
        out.push(cap)
      }
    }
  }
  out
}

///|
/// Appends a capability that was just created to the frame that hands them out
/// on demand (upstream `BindAll.fresh`).
fn CapScope::bind_fresh_capability(self : CapScope, cap : Sym) -> Unit {
  if self is BindAll(caps, _, _) {
    caps.push(cap)
  }
}

///|
/// All interface types in scope that have the same type constructor as `tpe`;
/// used for better error messages. The caller filters out the ones that still
/// have unsolved type arguments (upstream `unknowns(handlerTpe).isEmpty`).
fn CapScope::relevant_in_scope_for(
  self : CapScope,
  tpe : BlockType,
) -> Array[BlockType] {
  let ctor = match tpe {
    @symbols.BlockType::InterfaceType(c, _) => Some(c)
    @symbols.BlockType::FunctionType(_, _, _, _, _, _) => None
  }
  let out : Array[BlockType] = []
  if ctor is Some(c) {
    let mut scope = self
    while !scope.is_global() {
      match scope {
        BindDeclared(caps, _, parent)
        | BindSome(caps, _, parent)
        | BindAll(caps, _, parent) => {
          for cap in caps {
            if cap_type(cap)
              is Some(@symbols.BlockType::InterfaceType(other, _) as tpe) &&
              other == c {
              out.push(tpe)
            }
          }
          scope = parent
        }
        GlobalCap => scope = GlobalCap
      }
    }
  }
  out
}

///|
fn CapScope::is_global(self : CapScope) -> Bool {
  self is GlobalCap
}

///|
/// The block (interface) type of a capability.
pub fn capability_type(cap : Sym) -> BlockType? {
  match cap {
    @symbols.Sym::BlockParam(p) => p.tpe
    @symbols.Sym::ExternResource(r) => Some(r.tpe)
    _ => cap.annotated_type()
  }
}

///|
fn cap_type(cap : Sym) -> BlockType? {
  capability_type(cap)
}
