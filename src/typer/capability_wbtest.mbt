// Tests for capability scopes.
//
// A capability scope is what an effect operation's receiver is looked up in
// (`CapabilityScope.scala`): from the innermost frame outwards, the first frame
// with capabilities of the effect's interface decides. These tests cover what a
// frame *holds* and what it can say about it — the search itself is exercised
// by `examples/neg/capabilities` in the corpus.

///|
/// A source to put distinguishable spans in.
fn cap_source(text : String) -> @util.Source {
  @util.Source::Source("test.effekt", text)
}

///|
fn cap_span(source : @util.Source, start : Int32, end : Int32) -> Span {
  Span::Span(source, start, end)
}

///|
/// `Span` has no `Eq`, and the identity of a place is what the tests are about.
fn cap_span_is(span : Span, expected : Span) -> Bool {
  span.start == expected.start && span.end == expected.end
}

///|
/// An interface symbol, the type constructor of an effect.
fn cap_interface(name : String) -> Sym {
  @symbols.Sym::Interface({
    base: @symbols.SymBase::make(
      @symbols.Name::local(name),
      Span::missing(),
      Span::missing(),
    ),
    tparams: [],
    operations: [],
  })
}

///|
/// The effect `ctor`, without type arguments.
fn cap_effect(ctor : Sym) -> BlockType {
  @symbols.BlockType::InterfaceType(ctor, [])
}

///|
/// A capability of the effect `tpe`, the way a handler binds one.
fn cap_of(name : String, tpe : BlockType) -> Sym {
  Sym::block_param(
    Name::local(name),
    Some(tpe),
    Sym::capture_param(Name::local("\{name}@")),
    false,
    Span::missing(),
  )
}

///|
/// One frame of capabilities with no places attached, which is enough for the
/// tests that only care about which frames a lookup asks.
fn cap_frames(caps : Array[Sym], parent : CapScope) -> CapScope {
  BindSome(caps, CapabilityFrame::anonymous(), parent)
}

///|
test "a frame's candidates are all capabilities of the effect's interface" {
  // `try { ... } with e1: Exc { ... } with Exc { ... }`: two capabilities of
  // *one* interface in one frame, which is what `neg/capabilities/twice_explicit_*`
  // is ambiguous about.
  let exc = cap_interface("Exc")
  let other = cap_interface("Other")
  let e1 = cap_of("e1", cap_effect(exc))
  let o = cap_of("o", cap_effect(other))
  let e2 = cap_of("e2", cap_effect(exc))
  let frame = cap_frames([e1, o, e2], GlobalCap)
  let found = frame.candidates_for(cap_effect(exc))
  assert_eq(found.length(), 2)
  assert_true(found[0] == e1)
  assert_true(found[1] == e2)
}

///|
test "a lookup reaches an unannotated function's scope, but no further" {
  // An unannotated function handles every effect itself, so nothing outside it
  // provides capabilities to its body (upstream `CapabilityScope.reached`).
  let outer = cap_frames([], GlobalCap)
  let all = BindAll([], CapabilityFrame::anonymous(), outer)
  let declared = BindDeclared([], CapabilityFrame::anonymous(), all)
  let frames = declared.reached()
  assert_eq(frames.length(), 2)
  assert_true(frames[0] is BindDeclared(_, _, _))
  assert_true(frames[1] is BindAll(_, _, _))
}

///|
test "a candidate is drawn at the handler that bound the capability" {
  // `with e1: Exc { ... } with Exc { ... }`: the first handler's name, then the
  // interface it handles when the capability has no name of its own.
  let source = cap_source("with e1: Exc { () } with Exc { () }")
  let named = cap_span(source, 5, 7)
  let implicit = cap_span(source, 15, 18)
  let whole = cap_span(source, 0, 35)
  let exc = cap_interface("Exc")
  let e1 = cap_of("e1", cap_effect(exc))
  let e2 = cap_of("e2", cap_effect(exc))
  let stray = cap_of("stray", cap_effect(exc))
  let frame : CapScope = BindSome(
    [e1, e2],
    { places: [named, implicit], note: None, span: whole, },
    GlobalCap,
  )
  assert_true(cap_span_is(frame.place_of(e1), named))
  assert_true(cap_span_is(frame.place_of(e2), implicit))
  // A capability the frame did not bind has no place of its own.
  assert_true(cap_span_is(frame.place_of(stray), whole))
}

///|
test "a frame without syntax shows its capabilities by their type" {
  let exc = cap_interface("Exc")
  let cap = cap_of("c", cap_effect(exc))
  let frame = BindAll([cap], CapabilityFrame::anonymous(), GlobalCap)
  assert_true(frame.place_of(cap).is_missing())
  assert_true(frame.binding_note() is None)
}

///|
test "the note about a definition's effects reads like upstream's" {
  let exc = cap_interface("Exc")
  let at = Span::missing()
  assert_eq(
    declared_effects_note("main", true, [], at).text(),
    "main cannot have effects.",
  )
  assert_eq(
    declared_effects_note("greet", false, [], at).text(),
    "greet declares no effects.",
  )
  assert_eq(
    declared_effects_note("f", false, [cap_effect(exc)], at).text(),
    "f declares only the effects { Exc }.",
  )
}

///|
test "only a handler's capability is reused by an object implementation" {
  // `neg/issue603`: an object whose operation performs an effect that an
  // enclosing handler binds uses *that* capability. A `BindDeclared` frame is a
  // boundary and a `BindAll` frame hands out fresh ones, so neither provides a
  // capability to reuse.
  let exc = cap_interface("Exc")
  let target = cap_effect(exc)
  let declared = cap_of("declared", target)
  let inner = cap_of("inner", target)
  let handler : CapScope = cap_frames([declared], GlobalCap)
  assert_true(
    handler.bound_capability_for(target) is Some(cap) && cap == declared,
  )
  let boundary : CapScope = BindDeclared(
    [declared],
    CapabilityFrame::anonymous(),
    handler,
  )
  assert_true(
    boundary.bound_capability_for(target) is Some(cap) && cap == declared,
  )
  let skipped : CapScope = BindAll(
    [declared],
    CapabilityFrame::anonymous(),
    GlobalCap,
  )
  assert_true(skipped.bound_capability_for(target) is None)
  // With the same effect bound twice, the innermost handler is the one used.
  let twice : CapScope = cap_frames([declared, inner], GlobalCap)
  assert_true(twice.bound_capability_for(target) is Some(cap) && cap == inner)
}
