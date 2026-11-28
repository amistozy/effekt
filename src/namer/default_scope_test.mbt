// The `default::` scope: a definition declared as `def default::...` does not
// live in the module's bindings but in a *default* layer below its imports,
// which a reference only reaches when neither the module's own definitions nor
// its imports bind the name. `examples/{pos,neg}/defaults` are the corpus
// tests; these are the unit-level ones, on the namer's own data structures.

///|
fn id_def_path(path : Array[String], name : String) -> @source.IdDef {
  @source.IdDef::qualified(path, name, sp())
}

///|
/// The candidate scopes of the call target recorded for `uid`, innermost first.
fn call_target_scopes(
  context : @source.Context,
  uid : Int32,
) -> Array[Array[@symbols.Sym]] {
  match context.symbol_of(uid) {
    Some(@symbols.Sym::CallTarget(target)) => target.symbols
    _ => []
  }
}

///|
test "a default is not exported, but reachable under its name" {
  // def default::f(): Int = 1
  let context = fresh_context()
  let f_id = id_def_path(["default"], "f")
  let module = module_decl("test", [], [
    fun_def(f_id, [], Some(pure(type_ref("Int"))), returns(int_lit(1))),
  ])
  match resolve_ok(module, context) {
    None => {
      println(messages(context))
      fail("expected the module to resolve")
    }
    Some(resolved) => {
      // it is a default, not an export
      assert_true(has_term(resolved.module.defaults, "f"))
      assert_false(has_term(resolved.module.exports, "f"))
      // ... reachable under `default::` as well
      match resolved.module.defaults.namespaces.get("default") {
        Some(ns) => assert_true(has_term(ns, "f"))
        None => fail("expected the `default` namespace in the default layer")
      }
      match context.symbol_of(f_id.uid) {
        Some(sym) => {
          // the name records the namespace path *below the module*, so it can
          // be reached by a qualified reference from another module
          assert_true(
            is_user_function_named(context, f_id.uid, ["test", "default"], "f"),
          )
          ignore(sym)
        }
        None => fail("expected the default to have a symbol")
      }
    }
  }
}

///|
test "a default is the last candidate of a reference" {
  // def f(): Int = 1
  // def default::f(): Int = 2
  let context = fresh_context()
  let own_id = id_def("f")
  let default_id = id_def_path(["default"], "f")
  let call_site = call("f", [])
  let module = module_decl("test", [], [
    fun_def(own_id, [], Some(pure(type_ref("Int"))), returns(int_lit(1))),
    fun_def(default_id, [], Some(pure(type_ref("Int"))), returns(int_lit(2))),
    fun_def(id_def("main"), [], None, expr(call_site, returns(int_lit(0)))),
  ])
  match resolve_ok(module, context) {
    None => {
      println(messages(context))
      fail("expected the module to resolve")
    }
    Some(resolved) => {
      let own = context.symbol_of(own_id.uid)
      let declared = context.symbol_of(default_id.uid)
      match (own, declared) {
        (Some(own), Some(declared)) => {
          let scopes = call_target_scopes(context, call_site.uid)
          // the module's own definition comes first, the default last
          assert_eq(scopes.length(), 2)
          assert_true(scopes[0].any(s => s.uid() == own.uid()))
          assert_true(scopes[1].any(s => s.uid() == declared.uid()))
        }
        _ => fail("expected both definitions to have a symbol")
      }
      assert_true(has_term(resolved.module.exports, "f"))
      assert_true(has_term(resolved.module.defaults, "f"))
    }
  }
}

///|
test "imported defaults land in the default layer, not in the exports" {
  // lib: def default::g(): Int = 1
  let lib_context = fresh_context()
  let g_id = id_def_path(["default"], "g")
  let lib_module = module_decl("lib", [], [
    fun_def(g_id, [], Some(pure(type_ref("Int"))), returns(int_lit(1))),
  ])
  match resolve_ok(lib_module, lib_context) {
    None => {
      println(messages(lib_context))
      fail("expected the library to resolve")
    }
    Some(lib) => {
      let g_sym = lib_context.symbol_of(g_id.uid).unwrap()
      // functions are blocks, so the default cannot be called as a value: the
      // reference is a call target either way
      let context = fresh_context()
      let opened = call("g", [])
      let qualified = call_qualified(["lib"], "g", [])
      let by_default = call_qualified(["default"], "g", [])
      let main = fun_def(
        id_def("main"),
        [],
        None,
        expr(opened, expr(qualified, expr(by_default, returns(int_lit(0))))),
      )
      let module = module_decl(
        "app",
        [@source.Include::{ path: "lib", span: sp(), }],
        [main],
      )
      match resolve_with(module, context, { "lib": lib }) {
        Some(app) => {
          // the consumer does not re-export the default
          assert_false(has_term(app.module.exports, "g"))
          assert_true(call_target_contains(context, opened.uid, g_sym))
          assert_true(call_target_contains(context, qualified.uid, g_sym))
          assert_true(call_target_contains(context, by_default.uid, g_sym))
        }
        None => {
          println(messages(context))
          fail("expected the importer to resolve")
        }
      }
    }
  }
}

///|
test "two defaults of one name are one scope, so a reference is ambiguous" {
  // a: def default::h(): Int = 1
  // b: def default::h(): Int = 2
  let a_context = fresh_context()
  let a_id = id_def_path(["default"], "h")
  let a_module = module_decl("a", [], [
    fun_def(a_id, [], Some(pure(type_ref("Int"))), returns(int_lit(1))),
  ])
  match resolve_ok(a_module, a_context) {
    None => fail("expected module `a` to resolve")
    Some(a) => {
      let b_context = fresh_context()
      let b_id = id_def_path(["default"], "h")
      let b_module = module_decl("b", [], [
        fun_def(b_id, [], Some(pure(type_ref("Int"))), returns(int_lit(2))),
      ])
      match resolve_ok(b_module, b_context) {
        None => fail("expected module `b` to resolve")
        Some(b) => {
          let context = fresh_context()
          let call_site = call("h", [])
          let main = fun_def(
            id_def("main"),
            [],
            None,
            expr(call_site, returns(int_lit(0))),
          )
          let module = module_decl(
            "app",
            [
              @source.Include::{ path: "a", span: sp(), },
              @source.Include::{ path: "b", span: sp(), },
            ],
            [main],
          )
          match resolve_with(module, context, { "a": a, "b": b }) {
            Some(_) => {
              let scopes = call_target_scopes(context, call_site.uid)
              // both defaults are candidates of the *same* (last) scope: the
              // type checker reports them as ambiguous if both fit
              assert_eq(scopes.length(), 1)
              assert_eq(scopes[0].length(), 2)
            }
            None => {
              println(messages(context))
              fail("expected the importer to resolve")
            }
          }
        }
      }
    }
  }
}

///|
test "a type cannot be called or declared under `default`" {
  // type default { A() }
  let context = fresh_context()
  let module = module_decl("test", [], [
    @source.mk_def(
      sp(),
      @source.Info::empty(),
      @source.DefKind::DataDef(id_def("default"), [], [
        {
          uid: @util.fresh_uid(),
          span: sp(),
          id: id_def("A"),
          tparams: [],
          params: [],
          doc: None,
        },
      ]),
    ),
    fun_def(id_def("main"), [], None, returns(int_lit(0))),
  ])
  ignore(resolve_ok(module, context))
  assert_true(
    messages(context).contains(
      "`default` is reserved for default definitions, so a type cannot be called or declared under it.",
    ),
  )
}

///|
test "a namespace cannot be called `default`" {
  // namespace default { }
  let context = fresh_context()
  let module = module_decl("test", [], [
    @source.mk_def(
      sp(),
      @source.Info::empty(),
      @source.DefKind::NamespaceDef(id_def("default"), []),
    ),
    fun_def(id_def("main"), [], None, returns(int_lit(0))),
  ])
  ignore(resolve_ok(module, context))
  assert_true(
    messages(context).contains(
      "A namespace cannot be called `default`: declare a default as `def default::...`.",
    ),
  )
}

///|
test "a default has to be declared at the top level" {
  // def main() = { def default::x(): Int = 1; () }
  let context = fresh_context()
  let inner = fun_def(
    id_def_path(["default"], "x"),
    [],
    Some(pure(type_ref("Int"))),
    returns(int_lit(1)),
  )
  let block = @source.mk_term(
    sp(),
    @source.TermKind::BlockLiteral(
      [],
      [],
      [],
      @source.mk_stmt(
        sp(),
        @source.StmtKind::DefStmt(inner, returns(unit_lit())),
      ),
    ),
  )
  let module = module_decl("test", [], [
    fun_def(id_def("main"), [], None, expr(block, returns(unit_lit()))),
  ])
  match resolve_ok(module, context) {
    Some(_) => fail("expected resolving the module to abort")
    None => {
      assert_true(
        messages(context).contains(
          "A default must be declared at the top level of a module.",
        ),
      )
      // it is reported once, as an error
      assert_eq(context.messages.length(), 1)
      assert_true(context.messages[0].severity is @util.Severity::Error)
    }
  }
}
