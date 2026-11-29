// Built-in types and capabilities.
//
// Mirrors `effekt/symbols/builtins.scala`.

///|
fn builtin_name(s : String) -> Name {
  Name::qualified(["effekt"], s)
}

///|
fn builtin_extern_type(s : String) -> Sym {
  ExternType({
    base: {
      uid: fresh_uid(),
      name: builtin_name(s),
      decl: Span::missing(),
      def_id: Span::missing(),
    },
    tparams: [],
  })
}

///|
fn builtin_data_type(s : String) -> Sym {
  DataType({
    base: {
      uid: fresh_uid(),
      name: builtin_name(s),
      decl: Span::missing(),
      def_id: Span::missing(),
    },
    tparams: [],
    constructors: [],
  })
}

///|
let unit_symbol : Sym = builtin_extern_type("Unit")

///|
let boolean_symbol : Sym = builtin_extern_type("Bool")

///|
let int_symbol : Sym = builtin_extern_type("Int")

///|
let double_symbol : Sym = builtin_extern_type("Double")

///|
let string_symbol : Sym = builtin_extern_type("String")

///|
let char_symbol : Sym = builtin_extern_type("Char")

///|
let byte_symbol : Sym = builtin_extern_type("Byte")

///|
let top_symbol : Sym = builtin_data_type("Any")

///|
let bottom_symbol : Sym = builtin_data_type("Nothing")

///|
let io_symbol : Sym = Interface({
  base: {
    uid: fresh_uid(),
    name: Name::local("IO"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tparams: [],
  operations: [],
})

///|
let async_symbol : Sym = Interface({
  base: {
    uid: fresh_uid(),
    name: Name::local("Async"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tparams: [],
  operations: [],
})

///|
let global_symbol : Sym = Interface({
  base: {
    uid: fresh_uid(),
    name: Name::local("Global"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tparams: [],
  operations: [],
})

///|
let region_symbol : Sym = Interface({
  base: {
    uid: fresh_uid(),
    name: Name::local("Region"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tparams: [],
  operations: [],
})

///|
let io_capability : Sym = ExternResource({
  base: {
    uid: fresh_uid(),
    name: Name::local("io"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tpe: InterfaceType(io_symbol, []),
  capture: Sym::resource(Name::local("io")),
})

///|
let async_capability : Sym = ExternResource({
  base: {
    uid: fresh_uid(),
    name: Name::local("async"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tpe: InterfaceType(async_symbol, []),
  capture: Sym::resource(Name::local("async")),
})

///|
let global_capability : Sym = ExternResource({
  base: {
    uid: fresh_uid(),
    name: Name::local("global"),
    decl: Span::missing(),
    def_id: Span::missing(),
  },
  tpe: InterfaceType(global_symbol, []),
  capture: Sym::resource(Name::local("global")),
})

///|
pub fn t_unit() -> ValueType {
  ValueTypeApp(unit_symbol, [])
}

///|
pub fn t_bool() -> ValueType {
  ValueTypeApp(boolean_symbol, [])
}

///|
pub fn t_int() -> ValueType {
  ValueTypeApp(int_symbol, [])
}

///|
pub fn t_double() -> ValueType {
  ValueTypeApp(double_symbol, [])
}

///|
pub fn t_string() -> ValueType {
  ValueTypeApp(string_symbol, [])
}

///|
pub fn t_char() -> ValueType {
  ValueTypeApp(char_symbol, [])
}

///|
pub fn t_byte() -> ValueType {
  ValueTypeApp(byte_symbol, [])
}

///|
pub fn t_top() -> ValueType {
  ValueTypeApp(top_symbol, [])
}

///|
pub fn t_bottom() -> ValueType {
  ValueTypeApp(bottom_symbol, [])
}

///|
pub fn t_region() -> BlockType {
  InterfaceType(region_symbol, [])
}

///|
pub fn t_io() -> BlockType {
  InterfaceType(io_symbol, [])
}

///|
/// The type constructor behind `t_unit` (and friends). `@core` has its own type
/// language (`core/Type.scala`), so it needs the symbols, not the source-level
/// `ValueType`/`BlockType`.
pub fn unit_type_sym() -> Sym {
  unit_symbol
}

///|
/// See `unit_type_sym`.
pub fn bool_type_sym() -> Sym {
  boolean_symbol
}

///|
/// See `unit_type_sym`.
pub fn int_type_sym() -> Sym {
  int_symbol
}

///|
/// See `unit_type_sym`.
pub fn double_type_sym() -> Sym {
  double_symbol
}

///|
/// See `unit_type_sym`.
pub fn string_type_sym() -> Sym {
  string_symbol
}

///|
/// See `unit_type_sym`.
pub fn char_type_sym() -> Sym {
  char_symbol
}

///|
/// See `unit_type_sym`.
pub fn byte_type_sym() -> Sym {
  byte_symbol
}

///|
/// See `unit_type_sym`.
pub fn top_type_sym() -> Sym {
  top_symbol
}

///|
/// See `unit_type_sym`.
pub fn bottom_type_sym() -> Sym {
  bottom_symbol
}

///|
/// See `unit_type_sym`.
pub fn region_type_sym() -> Sym {
  region_symbol
}

///|
pub fn io_capture() -> Sym {
  match io_capability {
    ExternResource(r) => r.capture
    _ => Sym::resource(Name::local("io"))
  }
}

///|
pub fn async_capture() -> Sym {
  match async_capability {
    ExternResource(r) => r.capture
    _ => Sym::resource(Name::local("async"))
  }
}

///|
fn global_capture() -> Sym {
  match global_capability {
    ExternResource(r) => r.capture
    _ => Sym::resource(Name::local("global"))
  }
}

///|
/// The built-in mutable reference effect `Ref[S]`: its interface symbol. The
/// `get` / `put` operations are reachable through `Interface.operations` of the
/// same symbol, so the interface is all that has to be kept.
fn make_state_interface() -> Sym {
  let s = Sym::type_param(Name::local("S"), Span::missing())
  let iface = Interface({
    base: {
      uid: fresh_uid(),
      name: Name::local("Ref"),
      decl: Span::missing(),
      def_id: Span::missing(),
    },
    tparams: [s],
    operations: [],
  })
  let get = Operation({
    base: {
      uid: fresh_uid(),
      name: builtin_name("get"),
      decl: Span::missing(),
      def_id: Span::missing(),
    },
    tparams: [s],
    vparams: [],
    bparams: [],
    result_type: ValueTypeRef(s),
    effects: Effects::empty(),
    interface: iface,
  })
  let put = Operation({
    base: {
      uid: fresh_uid(),
      name: builtin_name("put"),
      decl: Span::missing(),
      def_id: Span::missing(),
    },
    tparams: [s],
    vparams: [
      Sym::value_param(Name::local("s"), Some(ValueTypeRef(s)), Span::missing()),
    ],
    bparams: [],
    result_type: t_unit(),
    effects: Effects::empty(),
    interface: iface,
  })
  if iface is Interface(i) {
    i.operations = [get, put]
  }
  iface
}

///|
let state_interface : Sym = make_state_interface()

///|
pub fn t_state(state_type : ValueType) -> BlockType {
  InterfaceType(state_interface, [state_type])
}

///|
pub fn state_effect_sym() -> Sym {
  state_interface
}

///|
pub fn t_state_extract(s : BlockType) -> ValueType raise EffektError {
  guard s is InterfaceType(i, args) &&
    i.uid() == state_interface.uid() &&
    args.length() == 1 else {
    raise EffektError::Internal("Expected builtin state, but got \{s}")
  }
  args[0]
}

///|
/// The value types and effects every module sees by name. These are exactly the
/// names a *core* program may use (see `core_builtins`), and sharing the two
/// tables below is what keeps the two levels in step: the core level adds `Ref`
/// and nothing else.
fn builtin_types() -> Map[String, Sym] {
  {
    "Unit": unit_symbol,
    "Bool": boolean_symbol,
    "Int": int_symbol,
    "Double": double_symbol,
    "String": string_symbol,
    "Char": char_symbol,
    "Byte": byte_symbol,
    "Any": top_symbol,
    "Nothing": bottom_symbol,
    "IO": io_symbol,
    "Region": region_symbol,
  }
}

///|
/// The capture parameters that are visible in every module, one per capability.
fn builtin_captures() -> Array[(String, Sym)] {
  [
    ("io", io_capture()),
    ("async", async_capture()),
    ("global", global_capture()),
  ]
}

///|
/// The built-in map of names visible in every module.
///
/// Like upstream's `builtins.rootBindings`, this does *not* contain the core
/// `Ref` interface: `Ref` is a core builtin only (see `core_builtins`), so that
/// a program can define and import its own value type `Ref` (the standard
/// library's `ref` module does exactly that).
pub fn root_bindings() -> Bindings {
  let types = builtin_types()
  let captures : Map[String, Array[Sym]] = Map([])
  for entry in builtin_captures() {
    captures.set(entry.0, [entry.1])
  }
  let inner : Bindings = {
    terms: Map([]),
    types,
    captures,
    namespaces: Map([]),
  }
  let namespaces : Map[String, Bindings] = { "effekt": inner }
  { terms: Map([]), types, captures, namespaces, }
}

///|
/// The names that are also available at the core level: the builtins above plus
/// `Ref`, which only exists once the program is lowered.
fn core_builtins() -> Map[String, Sym] {
  let out = builtin_types()
  for entry in builtin_captures() {
    out.set(entry.0, entry.1)
  }
  out.set("Ref", state_interface)
  out
}

///|
fn is_core_builtin(s : Sym) -> Bool {
  core_builtins().get(s.name().name) is Some(other) && other.uid() == s.uid()
}

///|
pub fn core_builtin_to_string(s : Sym) -> String? {
  if is_core_builtin(s) {
    Some(s.name().name)
  } else {
    None
  }
}
