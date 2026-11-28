// Capability scopes.
//
// Mirrors `effekt/typer/CapabilityScope.scala`. The capability scope tracks
// which capabilities (block parameters of interface type) are in scope for a
// given effect, which is how effect operations find their receiver.

///|
/// A canonical key for an interface (effect) type, used to look capabilities
/// up in a `Map`.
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
/// The capability scope: a stack of frames.
///   - `BindSome` fixes the capabilities for a set of effects (a `try ... with`
///     or an object / block literal that handles them).
///   - `BindDeclared` fixes the capabilities for the *declared* effects of a
///     definition. They are not handlers: a use of the effect inside the
///     definition still escapes it, and an implementation created in the body
///     must not capture them (`pos/issue603/issue603_5`).
///   - `BindAll` hands out fresh capabilities on demand (an unannotated
///     function: all effects it performs are handled by itself).
pub(all) enum CapScope {
  GlobalCap
  BindDeclared(Map[String, Sym], CapScope)
  BindSome(Map[String, Sym], CapScope)
  BindAll(Map[String, Sym], CapScope)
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
    BindSome(caps, parent) =>
      match caps.get(key) {
        Some(cap) => Some(cap)
        None => parent.bound_capability_for(tpe)
      }
    BindDeclared(_, parent) => parent.bound_capability_for(tpe)
    BindAll(_caps, parent) => parent.bound_capability_for(tpe)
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
      BindAll(_, _) => {
        out.push(scope)
        break
      }
      BindSome(_, parent) | BindDeclared(_, parent) => {
        out.push(scope)
        scope = parent
      }
    }
  }
  out
}

///|
/// The capabilities this frame binds for an effect of the given interface,
/// in the order they were bound.
fn CapScope::candidates_for(self : CapScope, ctor : Sym) -> Array[Sym] {
  let caps = match self {
    GlobalCap => None
    BindDeclared(caps, _) | BindSome(caps, _) | BindAll(caps, _) => Some(caps)
  }
  let out : Array[Sym] = []
  match caps {
    Some(caps) =>
      for _, cap in caps {
        if !out.contains(cap) &&
          capability_type(cap) is Some(@symbols.BlockType::InterfaceType(c, _)) &&
          c == ctor {
          out.push(cap)
        }
      }
    None => ()
  }
  out
}

///|
/// Looks up (or, in a `BindAll` frame, creates) the capability for an effect.
/// Fails for `GlobalCap`, which is the "no handler in scope" case.
fn CapScope::capability_for(self : CapScope, tpe : BlockType) -> Sym? {
  let key = interface_key(tpe)
  match self {
    GlobalCap => None
    BindDeclared(caps, parent) | BindSome(caps, parent) =>
      match caps.get(key) {
        Some(cap) => Some(cap)
        None => parent.capability_for(tpe)
      }
    BindAll(caps, _parent) =>
      match caps.get(key) {
        Some(cap) => Some(cap)
        None => {
          // A fresh capability is allocated lazily and remembered.
          let name = match tpe {
            @symbols.BlockType::InterfaceType(c, _) => c.name()
            @symbols.BlockType::FunctionType(_, _, _, _, _, _) =>
              Name::local("cap")
          }
          let capture = Sym::capture_param(name)
          let cap = Sym::block_param(
            name,
            Some(tpe),
            capture,
            false,
            Span::missing(),
          )
          caps.set(key, cap)
          Some(cap)
        }
      }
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
        BindDeclared(caps, parent)
        | BindSome(caps, parent)
        | BindAll(caps, parent) => {
          for _, cap in caps {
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
