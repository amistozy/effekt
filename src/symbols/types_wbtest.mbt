// Tests for `same_type`, the relation effects are compared with.
//
// Every *written* function type binds its own type and capture parameters, so
// `==` — which compares symbols by identity — says that two occurrences of the
// same type differ. Upstream issue #727: an effect whose type argument is a
// function type, written once in a signature and once at a call site, has to be
// the same effect.

///|
/// An interface symbol, the type constructor of an effect.
fn test_interface(name : String) -> Sym {
  Sym::Interface({ base: anon_base(name), tparams: [], operations: [], })
}

///|
/// `() => Unit / {eff}`, binding `capture` for the effect — the shape a written
/// function type has.
fn test_function_type(capture : Sym, eff : Sym) -> BlockType {
  FunctionType(
    [],
    [CaptureSetOf([capture])],
    [],
    [],
    t_unit(),
    Effects([InterfaceType(eff, [])]),
  )
}

///|
/// `Foo[() => Unit / {Bar} at {}]`, the effect of `issue727b.effekt`.
fn test_effect_of_function_type(foo : Sym, bar : Sym) -> BlockType {
  let function = test_function_type(Sym::capture_param(Name::local("Bar")), bar)
  InterfaceType(foo, [BoxedType(function, CaptureSetOf([]))])
}

///|
test "two occurrences of an effect with a function-typed argument are the same type" {
  let foo = test_interface("Foo")
  let bar = test_interface("Bar")
  let first = test_effect_of_function_type(foo, bar)
  let second = test_effect_of_function_type(foo, bar)
  // the two `Bar` captures are different symbols, so the types are not `==` ...
  assert_false(first == second)
  // ... but they are the same effect.
  assert_true(same_type(first, second))
  assert_eq(@util.dedup_by([first, second], same_type).length(), 1)
}

///|
test "the binders of both sides are renamed, not just the outer one" {
  // `Foo[[A](A) => A at {}]` (issue727d): the argument binds a type parameter
  // that occurs in its own parameter and result.
  let foo = test_interface("Foo")
  let make = () => {
    let a = Sym::type_param(Name::local("A"), Span::missing())
    BoxedType(
      FunctionType(
        [a],
        [],
        [ValueTypeRef(a)],
        [],
        ValueTypeRef(a),
        Effects::empty(),
      ),
      CaptureSetOf([]),
    )
  }
  let first = InterfaceType(foo, [make()])
  let second = InterfaceType(foo, [make()])
  assert_false(first == second)
  assert_true(same_type(first, second))
}

///|
test "a capture bound by the function type is renamed too" {
  // `Foo[() => (() => Int at {A}) / {A} at {}]`: the `{A}` inside the result is
  // the capture parameter the same function type binds for its effect.
  let foo = test_interface("Foo")
  let a = test_interface("A")
  let make = () => {
    let capture = Sym::capture_param(Name::local("A"))
    let inner = BoxedType(
      FunctionType([], [], [], [], t_int(), Effects::empty()),
      CaptureSetOf([capture]),
    )
    BoxedType(
      FunctionType(
        [],
        [CaptureSetOf([capture])],
        [],
        [],
        inner,
        Effects([InterfaceType(a, [])]),
      ),
      CaptureSetOf([]),
    )
  }
  assert_true(
    same_type(InterfaceType(foo, [make()]), InterfaceType(foo, [make()])),
  )
}

///|
test "different effects are different types" {
  let foo = test_interface("Foo")
  let bar = test_interface("Bar")
  let baz = test_interface("Baz")
  assert_false(
    same_type(
      test_effect_of_function_type(foo, bar),
      test_effect_of_function_type(foo, baz),
    ),
  )
}

///|
test "a boxed function with a different capture set is a different type" {
  let foo = test_interface("Foo")
  let bar = test_interface("Bar")
  let wrap = capture => {
    let function = test_function_type(
      Sym::capture_param(Name::local("Bar")),
      bar,
    )
    InterfaceType(foo, [BoxedType(function, CaptureSetOf([capture]))])
  }
  // `{r}` here is *free* (not bound by the function type), so it is compared by
  // identity and not renamed.
  let r = Sym::capture_param(Name::local("r"))
  let s = Sym::capture_param(Name::local("s"))
  assert_true(same_type(wrap(r), wrap(r)))
  assert_false(same_type(wrap(r), wrap(s)))
}

///|
test "the effects of a function type compare as a set" {
  let foo = test_interface("Foo")
  let bar = test_interface("Bar")
  let baz = test_interface("Baz")
  // `Foo[() => Unit / {Bar, Baz} at {}]` and `Foo[() => Unit / {Baz, Bar} at {}]`
  // (issue727e): the written order does not matter.
  let make = (effs : Array[BlockType]) => {
    let captures = effs.map(_ => {
      CaptureSetOf([Sym::capture_param(Name::local("c"))])
    })
    FunctionType([], captures, [], [], t_unit(), Effects(effs))
  }
  let first = InterfaceType(foo, [
    BoxedType(
      make([InterfaceType(bar, []), InterfaceType(baz, [])]),
      CaptureSetOf([]),
    ),
  ])
  let second = InterfaceType(foo, [
    BoxedType(
      make([InterfaceType(baz, []), InterfaceType(bar, [])]),
      CaptureSetOf([]),
    ),
  ])
  assert_true(same_type(first, second))
}
