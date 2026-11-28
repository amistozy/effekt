// Blocks: block literals, object / handler implementations and `try ... with`.
//
// Mirrors `checkExprAsBlock`, `checkFunctionArgument`,
// `inferFunctionArgument`, `checkImplementation` and the `TryHandle` case of
// `effekt/Typer.scala`.

///|
/// The diagnostic for an `Unbox` whose operand is not a boxed value. Upstream
/// distinguishes the unbox that a `def` binding forced (which suggests `val`) and
/// the one a call forced (whose callee is a value), and falls back to the plain
/// message (upstream's `Annotations.UnboxParent`).
fn Typer::unbox_error(self : Typer, e : Term, tpe : ValueType) -> Message {
  match self.ctx.unbox_parent_of(e.uid) {
    Some(@source.UnboxParent::DefBinding) =>
      Message::error(
        e.span,
        "Expected the right-hand side of a `def` binding to be a block, but got a value of type \{tpe}.",
      ).help("Maybe try `val` if you're defining a value.")
    Some(@source.UnboxParent::CallTarget(name)) =>
      Message::error(
        e.span,
        "Expected \{name} to be a function, but got a value of type \{tpe} instead, which cannot be called as a function.",
      )
    None =>
      Message::error(e.span, "Unbox requires a boxed type, but got \{tpe}.")
  }
}

///|
/// Checks a term in a *block* position, i.e. where a computation is expected.
///
/// Like `check_expr`, the focus is restored afterwards (`Context.at`), so a
/// capture conflict the caller reports points at the caller.
fn Typer::check_expr_as_block(
  self : Typer,
  e : Term,
  expected : BlockType?,
  hint : (Int32, ValueType)?,
) -> TyRes[BlockType] raise EffektError {
  self.at(e.span, () => {
    let res = self.check_expr_as_block_kind(e, expected, hint)
    self.annotate_block(e.uid, res.tpe)
    self.annotate_effects(e.uid, res.effs)
    res
  })
}

///|
fn Typer::check_expr_as_block_kind(
  self : Typer,
  e : Term,
  expected : BlockType?,
  hint : (Int32, ValueType)?,
) -> TyRes[BlockType] raise EffektError {
  match e.kind {
    @source.TermKind::Unbox(inner) => {
      // Use `expected` to guide the inference of the boxed type.
      let expected_tpe : ValueType? = expected.map(t => {
        @symbols.ValueType::BoxedType(
          t,
          @symbols.Captures::CaptVar(self.fresh_capt_var("unbox")),
        )
      })
      let res = self.check_expr(inner, expected_tpe)
      match self.st.u.prune_value(res.tpe) {
        @symbols.ValueType::BoxedType(btpe, capt2) => {
          self.using_capture(capt2)
          TyRes(btpe, res.effs)
        }
        @symbols.ValueType::ValueTypeRef(x) =>
          if self.st.u.is_type_var(x) {
            if hint is Some(h) {
              let (arity, ret_tpe) = h
              let vps : Array[ValueType] = []
              for _ in 0..<arity {
                vps.push(
                  @symbols.ValueType::ValueTypeRef(
                    self.fresh_type_var(
                      Sym::type_param(Name::local("_"), Span::missing()),
                    ),
                  ),
                )
              }
              let partial_fn = @symbols.BlockType::FunctionType(
                [],
                [],
                vps,
                [],
                ret_tpe,
                Effects::empty(),
              )
              let capt_var = @symbols.Captures::CaptVar(
                self.fresh_capt_var("unbox"),
              )
              self.match_expected(
                res.tpe,
                @symbols.ValueType::BoxedType(partial_fn, capt_var),
                None,
              )
              self.using_capture(capt_var)
              TyRes(partial_fn, res.effs)
            } else {
              self.abort_message(self.unbox_error(e, res.tpe))
            }
          } else {
            self.abort_message(self.unbox_error(e, res.tpe))
          }
        _ => self.abort_message(self.unbox_error(e, res.tpe))
      }
    }
    @source.TermKind::Var(id) => {
      let sym = self.symbol_of_id(id)
      if @symbols.is_block_target(sym) {
        let tpe = self.lookup_block(sym)
        if expected is Some(exp) {
          self.match_expected_block(tpe, exp, Some(id.span))
        }
        self.using_capture(self.lookup_capture(sym))
        TyRes(tpe, Effects::empty())
      } else {
        self.abort(
          e.span,
          "Expected a block variable, but \{id.name} is a value. Maybe use explicit syntax: { () => \{id.name} }",
        )
      }
    }
    @source.TermKind::New(implementation) => {
      let res = self.check_implementation(implementation, None, None)
      if expected is Some(exp) {
        self.match_expected_block(res.tpe, exp, Some(e.span))
      }
      res
    }
    @source.TermKind::MethodCall(_, _, _, _, _) =>
      self.panic("Nested capability selection not yet supported")
    @source.TermKind::BlockLiteral(_, _, _, _) =>
      if expected is Some(t) {
        match t {
          @symbols.BlockType::FunctionType(_, _, _, _, _, _) =>
            self.check_function_argument(e, t)
          _ =>
            self.abort(
              e.span,
              "Block literal has a function type, but expected type is: \{t}",
            )
        }
      } else {
        self.infer_function_argument(e)
      }
    _ => self.abort(e.span, "Expected block, but got an expression.")
  }
}

///|
/// The source range of a parameter, including its type annotation: upstream
/// reports a declared type that does not match at `Context.at(param)`, which
/// spans the whole parameter.
fn value_param_span(p : @source.ValueParam) -> Span {
  if p.tpe is Some(t) {
    p.id.span.to_span(t.span)
  } else {
    p.id.span
  }
}

///|
fn block_param_span(p : @source.BlockParam) -> Span {
  if p.tpe is Some(t) {
    p.id.span.to_span(t.span)
  } else {
    p.id.span
  }
}

///|
fn Typer::match_declared(
  self : Typer,
  got : BlockType,
  declared : BlockType,
  span : Span,
) -> Unit raise EffektError {
  self.at(span, () => {
    self.unify_block_types(
      self.st.u.prune_block(got),
      self.st.u.prune_block(declared),
      DeclarationBlock(
        self.st.u.prune_block(declared),
        self.st.u.prune_block(got),
      ),
    )
  })
}

///|
fn Typer::match_declared_value(
  self : Typer,
  got : ValueType,
  declared : ValueType,
  span : Span,
) -> Unit raise EffektError {
  // Upstream wraps the comparison in `Context.at(param)`: a declared type that
  // does not match is reported at the declaration, not at the enclosing tree.
  self.at(span, () => {
    self.unify_value_types(
      self.st.u.prune_value(got),
      self.st.u.prune_value(declared),
      Declaration(self.st.u.prune_value(declared), self.st.u.prune_value(got)),
    )
  })
}

///|
/// Hints for the two ways of confusing a tuple with separate lambda
/// parameters (upstream `Typer.assertArgsParamsAlign`):
///
///   - `foo { case (x, y) => ... }` where `foo` expects two arguments,
///   - `foo { (x, y) => ... }` where `foo` expects a single tuple argument.
///
/// They are attached to the arity error that follows them.
fn Typer::lambda_case_hints(
  self : Typer,
  vps : ArrayView[ValueType],
  vparams : ArrayView[@source.ValueParam],
) -> Array[String] {
  let hints : Array[String] = []
  if vparams.length() == 1 && vps.length() > 1 {
    // A lambda case binds a single synthetic parameter (`__arg0`), while the
    // expected function type has one parameter per tuple component.
    if vparams[0].id.name.has_prefix("__arg") {
      hints.push(
        "Did you mean to use `(x, y) => ...` instead of `case (x, y) => ...`?",
      )
    }
  } else if vps.length() == 1 && vparams.length() > 1 {
    let tpe = self.st.u.prune_value(vps[0])
    if tpe is @symbols.ValueType::ValueTypeApp(ctor, args) &&
      is_tuple_name(ctor.name().name) &&
      args.length() == vparams.length() {
      hints.push(
        "Did you mean to use `case (x, y) => ...` to pattern match on the tuple \{tpe}?",
      )
    }
  }
  hints
}

///|
/// Checks a block literal against an expected function type.
fn Typer::check_function_argument(
  self : Typer,
  node : Term,
  expected : BlockType,
) -> TyRes[BlockType] raise EffektError {
  let arg = node
  match arg.kind {
    @source.TermKind::BlockLiteral(tparams, vparams, bparams, body) => {
      // (1) what we already know
      let (tps, cps, vps, bps, ret, effs) = match expected {
        @symbols.BlockType::FunctionType(tps, capts, vps, bps, ret, effs) =>
          (tps, capture_params_of(capts), vps, bps, ret, effs)
        _ => self.abort(arg.span, "Expected a function type.")
      }
      // (2) the declared type parameters are instantiated by the ones the
      // literal declares (upstream `Substitutions.types(tps, typeParams)`):
      // `higherRankBlockArg { [A](a: A) => … }` has to compare the declared `A`
      // against the literal's own `A`, which is a different symbol.
      let type_params : Array[Sym] = tparams.map(p => self.symbol_of_def(p))
      let type_subst = Substitutions::types(
        tps,
        type_params.map(t => @symbols.ValueType::ValueTypeRef(t)),
      )
      if vparams.length() != vps.length() {
        let mut msg = Message::error(
          arg.span,
          "Wrong number of arguments to function: expected \{describe_args(0, vps.length(), 0)}, but got \{describe_args(0, vparams.length(), 0)}",
        )
        for hint in self.lambda_case_hints(vps, vparams) {
          msg = msg.help(hint)
        }
        self.abort_message(msg)
      }
      if bparams.length() != bps.length() {
        // The block arguments are what does not line up here, so both sides
        // name that kind even when it is empty ("0 block arguments", upstream
        // `formatArgs` with only the misaligned kinds).
        self.abort(
          arg.span,
          "Wrong number of arguments to function: expected \{pluralized(bps.length(), "block argument")}, but got \{pluralized(bparams.length(), "block argument")}",
        )
      }

      // (2) check the type annotations of the parameters and bind them
      let value_types : Array[ValueType] = []
      for i in 0..<vparams.length() {
        let p = vparams[i]
        let sym = self.symbol_of_def(p.id)
        let adjusted = type_subst.substitute_value(vps[i])
        let tpe = if symbol_value_type(sym) is Some(got) {
          self.match_declared_value(got, adjusted, value_param_span(p))
          got
        } else {
          adjusted
        }
        self.bind_value(sym, tpe)
        value_types.push(tpe)
      }
      let block_types : Array[BlockType] = []
      for i in 0..<bparams.length() {
        let p = bparams[i]
        let sym = self.symbol_of_def(p.id)
        let capture = self.capture_of_block_param(p)
        let adjusted = type_subst.substitute_block(bps[i])
        let tpe = if symbol_block_type(sym) is Some(got) {
          self.match_declared(got, adjusted, block_param_span(p))
          got
        } else {
          adjusted
        }
        self.bind_block(sym, tpe)
        self.bind_capture(sym, @symbols.Captures::CaptureSetOf([capture]))
        block_types.push(tpe)
      }

      // (3) the effects are handled by this function
      //
      // The expected type was instantiated with fresh unification variables,
      // and the call's type arguments may have solved some of them by now
      // (`for[Int] { … }` instantiates `emit[A]` as `emit[?A]`, then solves
      // `?A := Int`). Capacity types have to be concrete: prune before
      // allocating the capabilities, otherwise the capability is keyed by
      // `emit[?A]` while the body looks it up as `emit[Int]` and a *second*
      // capability is created in an outer scope.
      let distinct_effs = self.st.u
        .prune_effects(type_subst.substitute_effects(effs))
        .distinct()
      let capabilities = canonical_order(distinct_effs.effects).map(e => {
        self.fresh_capability_for(e, Sym::capture_param(effect_name(e)))
      })
      let capt_param_syms = bparams.map(p => self.capture_of_block_param(p)) +
        capabilities.map(capture_of_capability)

      let capt_subst = Substitutions::captures(
        cps,
        captures_of_params(capt_param_syms),
      )
      let expected_return = capt_subst.substitute_value(
        type_subst.substitute_value(ret),
      )

      // (4) check the body
      let body_region = @symbols.Captures::CaptVar(
        self.fresh_capt_var("anonymous"),
      )
      let res = self.binding_capabilities(
        node.uid,
        capabilities,
        { places: [], note: None, span: arg.span, },
        () => {
          self.flowing_into(body_region, () => {
            // The literal's result is expected to have the function type's
            // result, which is an expectation of its own: a handler clause's
            // explanation does not apply to it (upstream derives a fresh
            // `Expected` here).
            let saved = self.handler_result
            self.handler_result = None
            defer {
              self.handler_result = saved
            }
            self.check_stmt(body, Some(expected_return))
          })
        },
      )
      self.using_capture_without(body_region, capt_param_syms)

      let tpe = @symbols.BlockType::FunctionType(
        type_params,
        captures_of_params(capt_param_syms),
        value_types,
        block_types,
        res.tpe,
        distinct_effs,
      )
      self.annotate_block(arg.uid, tpe)
      // The handled effects are compared after substitution: a handler for a
      // polymorphic operation (`with source[A]`, where `source`'s parameter is
      // declared `() => Unit / next[A]`) is only instantiated *while* the body
      // is checked, so the effect recorded in `distinct_effs` may still mention
      // an unsolved unification variable. Prune before subtracting, exactly as
      // `check_try_handle` does, or the handled operation is left over as
      // unhandled.
      TyRes(
        tpe,
        eff_diff(
          self.st.u.prune_effects(res.effs),
          self.st.u.prune_effects(distinct_effs),
        ),
      )
    }
    _ => self.abort(arg.span, "Expected a block literal.")
  }
}

///|
/// Infers the type of a block literal that is not checked against an expected
/// function type. All parameters have to be annotated.
fn Typer::infer_function_argument(
  self : Typer,
  node : Term,
) -> TyRes[BlockType] raise EffektError {
  let arg = node
  match arg.kind {
    @source.TermKind::BlockLiteral(tparams, vparams, bparams, body) => {
      let type_params : Array[Sym] = tparams.map(p => self.symbol_of_def(p))
      let value_types : Array[ValueType] = []
      for p in vparams {
        let sym = self.symbol_of_def(p.id)
        let tpe = if symbol_value_type(sym) is Some(t) {
          t
        } else {
          self.abort(
            p.id.span,
            "Value parameter \{p.id.name} of a block literal is ambiguous, please provide a type annotation.",
          )
        }
        self.bind_value(sym, tpe)
        value_types.push(tpe)
      }
      let block_types : Array[BlockType] = []
      for p in bparams {
        let sym = self.symbol_of_def(p.id)
        let tpe = if symbol_block_type(sym) is Some(t) {
          t
        } else {
          self.abort(
            p.id.span,
            "Block parameter \{p.id.name} of a block literal is ambiguous, please provide a type annotation.",
          )
        }
        self.bind_block(sym, tpe)
        block_types.push(tpe)
      }
      let inferred = @symbols.Captures::CaptVar(
        self.fresh_capt_var("anonymous"),
      )
      let (res, caps) = self.binding_all_capabilities(node.uid, () => {
        self.flowing_into(inferred, () => self.check_stmt(body, None))
      })
      let distinct_effs = res.effs.distinct()
      let capabilities = canonical_order(distinct_effs.effects).map(e => {
        if self.capability_bound_for(caps, e) is Some(cap) {
          cap
        } else {
          self.fresh_capability_for(e, Sym::capture_param(effect_name(e)))
        }
      })
      self.bind_capabilities(node.uid, capabilities)
      let capt_param_syms = bparams.map(p => self.capture_of_block_param(p)) +
        capabilities.map(capture_of_capability)
      let fun_type = @symbols.BlockType::FunctionType(
        type_params,
        captures_of_params(capt_param_syms),
        value_types,
        block_types,
        res.tpe,
        distinct_effs,
      )
      self.using_capture_without(inferred, capt_param_syms)
      self.annotate_block(arg.uid, fun_type)
      TyRes(fun_type, Effects::empty())
    }
    _ => self.abort(arg.span, "Expected a block literal.")
  }
}

///|
/// Checks an object or handler implementation. `continuation` is only provided
/// when a continuation is captured (i.e. for effect handlers).
fn Typer::check_implementation(
  self : Typer,
  implementation : Implementation,
  continuation : (ValueType, Sym)?,
  /// The statement this handler handles, for the explanation of a clause whose
  /// result does not fit (upstream passes the TryHandle body down).
  handled : Span?,
) -> TyRes[BlockType] raise EffektError {
  self.focus = implementation.span
  let tpe = self.resolve_block_ref(implementation.interface)
  let (interface, targs) = match tpe {
    @symbols.BlockType::InterfaceType(ctor, args) => (ctor, args)
    _ => self.abort(implementation.span, "Expected an interface type.")
  }
  let operations = match interface {
    @symbols.Sym::Interface(i) => i.operations
    _ => []
  }

  // (3) check that all operations are covered
  let covered : Array[Sym] = implementation.clauses.map(c => {
    self.symbol_of_id(c.id)
  })
  let not_covered = operations.filter(o => !covered.contains(o))
  if !not_covered.is_empty() {
    let names : Array[String] = not_covered.map(o => o.name().name)
    self.error(
      implementation.span,
      "Missing definitions for operations: \{names.join(", ")}",
    )
  }
  let seen : Array[Sym] = []
  for c in covered {
    if seen.contains(c) {
      self.error(implementation.span, "Duplicate definitions of operations")
    }
    seen.push(c)
  }

  let mut handler_effects = Effects::empty()
  for clause in implementation.clauses {
    let effs = self.check_op_clause(
      implementation, interface, targs, clause, continuation, handled,
    )
    handler_effects = eff_union(handler_effects, effs)
  }
  self.annotate_block(implementation.uid, tpe)
  TyRes(tpe, handler_effects)
}

///|
fn Typer::check_op_clause(
  self : Typer,
  _implementation : Implementation,
  interface : Sym,
  targs : Array[ValueType],
  clause : OpClause,
  continuation : (ValueType, Sym)?,
  handled : Span?,
) -> Effects raise EffektError {
  let operations = match interface {
    @symbols.Sym::Interface(i) => i.operations
    _ => []
  }
  // The declared operation this clause implements.
  let mut found_op : Sym? = None
  for o in operations {
    if o.name().name == clause.id.name {
      found_op = Some(o)
    }
  }
  let declared_op = if found_op is Some(o) {
    o
  } else {
    self.abort(
      clause.span,
      "Operation \{clause.id.name} not defined in \{interface.name().name}.",
    )
  }
  let declared = self.lookup_function_type(declared_op)
  let view = if declared_op.as_callable() is Some(v) {
    v
  } else {
    self.abort(clause.span, "Expected an operation symbol.")
  }

  if clause.ret is Some(t) && t.kind is @source.TypeKind::Effectful(_, _) {
    self.abort(
      clause.span,
      "Unexpected type annotation on operation \{clause.id.name}.",
    )
  }

  // arity checks
  let declared_tparams = view.tparams
  let declared_vparams = view.vparams
  let declared_bparams = view.bparams
  if !clause.tparams.is_empty() {
    self.assert_arity(
      clause.span,
      "type parameters",
      clause.tparams.length(),
      declared_tparams.length() - targs.length(),
      clause.id.name,
    )
  }
  self.assert_arity(
    clause.span,
    "value parameters",
    clause.vparams.length(),
    declared_vparams.length(),
    clause.id.name,
  )

  // The parameters C, D, ... are existentials
  let existential_params : Array[Sym] = if clause.tparams.length() ==
    declared_tparams.length() - targs.length() {
    clause.tparams.map(p => self.symbol_of_def(p))
  } else {
    let missing = declared_tparams[targs.length():]
      .to_owned()
      .map(t => t.name().name)
    self.abort(
      clause.span,
      "Operation \{clause.id.name} requires additional parameters: [\{missing.join(", ")}]",
    )
  }
  let existentials = existential_params.map(t => {
    @symbols.ValueType::ValueTypeRef(t)
  })
  let canonical = canonical_order(
    view.annotated_effects.unwrap_or(Effects::empty()).distinct().effects,
  )

  // Distinguish a handler operation, which captures a continuation, from an
  // object operation, which does not. Both checks have to run before the
  // instantiation below: it asserts that the capture parameters line up with the
  // declaration, which is exactly what the arity check is about.
  if continuation is Some(_) {
    if !clause.bparams.is_empty() {
      self.error(
        clause.span,
        "Block parameters are bound by resume and not the effect operation itself",
      )
    }
  } else {
    self.assert_arity(
      clause.span,
      "block parameters",
      clause.bparams.length(),
      declared_bparams.length(),
      clause.id.name,
    )
    // a handler implementation: `resume` binds the block parameters
  }

  // The capture parameters of the instantiation: one per declared block
  // parameter, then one per handled effect (these become the capabilities that
  // a later phase introduces as parameters). A handler implementation binds its
  // block parameters through `resume`, so they come from the *declaration* and
  // keep its names; an object implementation binds them itself, so they are the
  // captures the namer gave the clause's own parameters.
  let cparams_for_blocks : Array[Sym] = if continuation is Some(_) {
    declared_bparams.map(p => Sym::capture_param(p.name()))
  } else {
    clause.bparams.map(p => self.capture_of_block_param(p))
  }
  let cparams_for_effects = canonical.map(t => {
    Sym::capture_param(effect_name(t))
  })
  let cparams = cparams_for_blocks + cparams_for_effects
  // substitute the actual type and capture parameters for the declared ones
  let (vps, bps, tpe, effs) = self.instantiate(
    declared,
    declared_tparams,
    targs + existentials,
    cparams.map(c => @symbols.Captures::CaptureSetOf([c])),
  )
  for i in 0..<clause.vparams.length().min(vps.length()) {
    let p = clause.vparams[i]
    let sym = self.symbol_of_def(p.id)
    let annotated = symbol_value_type(sym)
    if annotated is Some(got) {
      self.match_declared_value(got, vps[i], value_param_span(p))
    }
    self.bind_value(sym, annotated.unwrap_or(vps[i]))
  }

  match continuation {
    // an object implementation: there is no continuation
    None => {
      for i in 0..<clause.bparams.length().min(bps.length()) {
        let p = clause.bparams[i]
        let sym = self.symbol_of_def(p.id)
        let capture = self.capture_of_block_param(p)
        let annotated = symbol_block_type(sym)
        if annotated is Some(got) {
          self.match_declared(got, bps[i], block_param_span(p))
        }
        self.bind_block(sym, annotated.unwrap_or(bps[i]))
        self.bind_capture(sym, @symbols.Captures::CaptureSetOf([capture]))
      }
      let capabilities = canonical_order(effs.distinct().effects)
        .zip(cparams_for_effects)
        .map(pair => {
          let (t, c) = pair
          // An enclosing handler may already provide a capability for this
          // effect (`new Bi { … }` inside `with s: simple`, where `Bi`'s
          // operation is declared `/ { simple }`). The object then *uses* that
          // capability — and therefore captures it — instead of inventing a
          // private one, which is what makes its type `Bi at {s}` (upstream
          // `TryLexicalCapabilityFor`, see `neg/issue603`).
          if self.st.cap_scope.bound_capability_for(t) is Some(cap) {
            self.using_capture(
              @symbols.Captures::CaptureSetOf([capture_of_capability(cap)]),
            )
            cap
          } else {
            self.fresh_capability_for(t, c)
          }
        })
      let body_region = @symbols.Captures::CaptVar(
        self.fresh_capt_var("opclause"),
      )
      let res = self.binding_capabilities(
        clause.uid,
        capabilities,
        { places: [], note: None, span: clause.span, },
        () => {
          self.flowing_into(body_region, () => {
            self.check_stmt(clause.body, Some(tpe))
          })
        },
      )
      self.using_capture_without(body_region, cparams)
      self.annotate_value(clause.uid, res.tpe)
      eff_diff(res.effs, effs)
    }

    // a handler implementation: we have a continuation
    Some((ret, continuation_capt)) => {
      let is_bidirectional = !canonical.is_empty() ||
        !declared_bparams.is_empty()
      // (4) synthesize the type of the continuation
      let resume_type = if is_bidirectional {
        let inner = @symbols.BlockType::FunctionType(
          [],
          captures_of_params(cparams),
          [],
          bps,
          tpe,
          effs.distinct(),
        )
        let resume_capt = Sym::capture_param(Name::local("resumeBlock"))
        @symbols.BlockType::FunctionType(
          [],
          captures_of_params([resume_capt]),
          [],
          [inner],
          ret,
          Effects::empty(),
        )
      } else {
        @symbols.BlockType::FunctionType(
          [],
          [],
          [tpe],
          [],
          ret,
          Effects::empty(),
        )
      }
      let resume_sym = self.symbol_of_def(clause.resume)
      self.bind_block(resume_sym, resume_type)
      // `resume` captures the continuation capture *variable*, not a concrete
      // set containing it: upstream binds `continuationCapt` directly
      // (`Context.bind(..., continuationCapt)`), so a `box resume` in a pure
      // position solves the variable to `{}` instead of reporting that the
      // capture is not allowed. Handlers that never resume this way then get an
      // empty continuation capture, exactly like upstream.
      self.bind_capture(
        resume_sym,
        @symbols.Captures::CaptVar(continuation_capt),
      )
      let res = self.check_handler_clause_body(
        clause.body,
        ret,
        ret,
        resume_type,
        handled,
      )
      self.annotate_value(clause.uid, res.tpe)
      res.effs
    }
  }
}

///|
/// Checks the body of a handler clause against the type of the handled statement
/// (upstream `Context.at(...)` with `Because.HandlerClauseResult`). A result that
/// does not fit is explained with `resume`: either the result could be resumed
/// with, or the clause is told what `resume` and the handled statement are.
fn Typer::check_handler_clause_body(
  self : Typer,
  body : Stmt,
  handled_tpe : ValueType,
  expected : ValueType,
  resume_type : BlockType,
  handled : Span?,
) -> TyRes[ValueType] raise EffektError {
  let saved = self.handler_result
  // The handled statement's own span: upstream reports "`T` is the type of the
  // handled statement" at it.
  self.handler_result = Some({
    tpe: handled_tpe,
    resume: resume_type,
    handled: handled.unwrap_or(body.span),
    result: result_span(body),
  })
  defer {
    self.handler_result = saved
  }
  self.check_stmt(body, Some(expected))
}

///|
/// The capture parameter of a block parameter (upstream `p.symbol.capture`).
/// The namer creates every block parameter as a `BlockParam`, which is where
/// the capture comes from; the fallback covers a symbol that it did not bind.
fn Typer::capture_of_block_param(
  self : Typer,
  p : @source.BlockParam,
) -> Sym raise EffektError {
  match self.symbol_of_def(p.id) {
    @symbols.Sym::BlockParam(bp) => bp.capture
    _ => Sym::capture_param(Name::local("anon"))
  }
}

///|
fn Typer::assert_arity(
  self : Typer,
  span : Span,
  kind : String,
  got : Int32,
  expected : Int32,
  name : String,
) -> Unit raise EffektError {
  if got != expected {
    self.abort(
      span,
      "Number of \{kind} (\{got}) does not match declaration of '\{name}', which expects \{expected}.",
    )
  }
}

///|
/// Checks `try { prog } with ...`: mirrors the `TryHandle` case.
fn Typer::check_try_handle(
  self : Typer,
  node : Term,
  prog : Stmt,
  handlers : ArrayView[Handler],
  expected : ValueType?,
) -> TyRes[ValueType] raise EffektError {
  // (1) extract all handled effects and capabilities
  let provided_capabilities : Array[Sym] = []
  for h in handlers {
    let effect = self.resolve_block_ref(h.implementation.interface)
    let capability = if h.capability is Some(bp) {
      self.symbol_of_def(bp.id)
    } else {
      self.fresh_capability_for(effect, Sym::capture_param(effect_name(effect)))
    }
    let tpe = self.lookup_block(capability)
    self.bind_block(capability, tpe)
    self.bind_capture(
      capability,
      @symbols.Captures::CaptureSetOf([capture_of_capability(capability)]),
    )
    provided_capabilities.push(capability)
  }

  // fresh capture variable for the continuations
  let continuation_capt_sym = self.fresh_capt_var("handler")
  let continuation_capt = @symbols.Captures::CaptVar(continuation_capt_sym)
  let handled_captures = provided_capabilities.map(capture_of_capability)
  let continuation_handled = self.without(continuation_capt, handled_captures)

  // (2) check the handled program
  // Upstream `BindSome.candidate` for a `try`: the name a handler's capability
  // was bound to, or the interface it handles when the name is implicit.
  let places : Array[Span] = handlers.map(h => {
    if h.capability is Some(bp) {
      bp.id.span
    } else {
      h.implementation.interface.span
    }
  })
  let frame : CapabilityFrame = { places, note: None, span: node.span, }
  let prog_res = self.binding_capabilities(
    node.uid,
    provided_capabilities,
    frame,
    () => {
      self.flowing_into(continuation_handled, () => {
        self.check_stmt(prog, expected)
      })
    },
  )

  // (3) check the handlers
  let mut handler_effs = Effects::empty()
  for h in handlers {
    let res = self.flowing_into(continuation_handled, () => {
      self.check_implementation(
        h.implementation,
        Some((prog_res.tpe, continuation_capt_sym)),
        Some(prog.span),
      )
    })
    handler_effs = eff_union(handler_effs, res.effs)
  }

  // (4) wellformedness checks
  // the handled effects are compared after substitution: a capability may
  // have been created while a type argument was still an unsolved variable
  let handled_effects = provided_capabilities.filter_map(cap => {
    self.st.bt.get(cap.uid()).map(t => self.st.u.prune_block(t))
  })
  self.warn_about_handlers(
    node.span,
    handlers,
    provided_capabilities,
    handled_effects,
    // The effects of the handled program can still mention unification
    // variables (calling a generic function like `raise[A, E]` instantiates
    // `Exception[?E]`); prune before comparing, otherwise a handler for the
    // instantiated effect is not recognised as used.
    self.st.u.prune_effects(prog_res.effs),
  )

  // the escape checks live in wellformedness.mbt (the pass after this one)
  // the captures of the handler continue flowing into the outer scope
  self.using_capture(continuation_capt)
  TyRes(
    prog_res.tpe,
    eff_union(
      eff_diff(self.st.u.prune_effects(prog_res.effs), Effects(handled_effects)),
      handler_effs,
    ),
  )
}

///|
/// Warns about multiple handlers for the same effect and about handlers for
/// effects that are not used. (Upstream reports these as warnings, too.)
///
/// Both are reported at the whole `try` term, like upstream's
/// `C.at(tree) { ... }` around the handler check.
fn Typer::warn_about_handlers(
  self : Typer,
  span : Span,
  handlers : ArrayView[Handler],
  capabilities : ArrayView[Sym],
  effects : ArrayView[BlockType],
  used : Effects,
) -> Unit {
  let explicit = handlers.filter_map(h => {
    h.capability.bind(bp => self.ctx.symbol_of(bp.id.uid))
  })
  for i in 0..<effects.length() {
    // the same effect can be provided by several handlers; warn only once
    guard !effects[:i].any(e => same_type(effects[i], e)) else { continue }
    let mut count = 0
    let mut all_explicit = true
    let mut all_implicit = true
    for j in 0..<effects.length() {
      if same_type(effects[i], effects[j]) {
        count += 1
        if explicit.contains(capabilities[j]) {
          all_implicit = false
        } else {
          all_explicit = false
        }
      }
    }
    if count > 1 && !all_explicit {
      // The suggestion is a help item of the warning, as upstream renders it.
      let msg = Message::warning(
        span,
        "There are multiple handlers for effect \{effects[i]}; this might not be intended.",
      ).help(
        "Maybe bind capabilities explicitly (e.g. `try { ... } with c: MyEffect { ... }`)?",
      )
      self.warning_message(msg)
    }
    if all_implicit && !eff_contains(used, effects[i]) {
      // The effect, not just its interface: `Fail[Int]`, not `Fail`.
      self.warning(
        span,
        "Handling effect \{effects[i]}, which seems not to be used by the program.",
      )
    }
  }
}
