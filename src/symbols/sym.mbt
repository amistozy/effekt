// Symbols.
//
// Mirrors `effekt/symbols/symbols.scala`. Where the Scala implementation uses
// a trait hierarchy (`TermSymbol`, `ValueSymbol`, `BlockSymbol`, `TypeSymbol`),
// we use a single `Sym` enum whose variants carry plain structs. All symbol
// identity is by `uid`, exactly like the upstream `Symbol.id`.

///|
/// The base of every symbol: an id and a name.
///
/// The fields are abstract because `uid` is the identity the whole type checker
/// keys its tables by, and only two constructors may choose it: [[SymBase::make]]
/// takes a fresh one from the counter, and [[SymBase::for_node]] reuses the `uid`
/// of the tree node the symbol stands for. Every other base is built from one of
/// them (`base` adds the missing `def_id`, `anon_base` a local name), so that no
/// symbol can be handed an id that never came from the counter.
struct SymBase {
  uid : Int32
  name : Name
  /// The span of the declaration, used for diagnostics (`Context.at(sym.decl)`
  /// upstream): the whole `def`, not just its name.
  decl : Span
  /// The span of the defining identifier, i.e. the name in the `def`
  /// (upstream's `DefinitionTree` annotation). A diagnostic that draws the
  /// declaration of a symbol underlines this, and it is where a term that is out
  /// of scope is said to be bound.
  def_id : Span
}

///|
/// A base with a fresh `uid`. `def_id` is the span of the defining identifier
/// when it is known separately from the declaration, `Span::missing()` otherwise.
pub fn SymBase::make(name : Name, decl : Span, def_id : Span) -> SymBase {
  { uid: fresh_uid(), name, decl, def_id, }
}

///|
/// A base that takes the `uid` of the tree node it stands for.
///
/// A transformation that synthesizes a symbol for a node it was handed gives it
/// that node's identity, so that the annotations recorded by uid are the ones the
/// node already carries. Nodes and symbols draw from the same `fresh_uid`
/// counter, so a reused uid is still unique.
pub fn SymBase::for_node(
  uid : Int32,
  name : Name,
  decl : Span,
  def_id : Span,
) -> SymBase {
  { uid, name, decl, def_id, }
}

///|
/// The name the symbol was created with; a symbol's own `name()` reads the same
/// field, for payloads that are inspected before they are wrapped in a `Sym`.
pub fn SymBase::name(self : SymBase) -> Name {
  self.name
}

///|
fn base(name : Name, decl : Span) -> SymBase {
  SymBase::make(name, decl, Span::missing())
}

///|
fn anon_base(name : String) -> SymBase {
  base(Name::local(name), Span::missing())
}

// ---------------------------------------------------------------------------
// Value symbols
// ---------------------------------------------------------------------------

///|
pub(all) struct ValueParamSym {
  base : SymBase
  mut tpe : ValueType?
  is_implicit : Bool
}

///|
pub(all) struct ValBinderSym {
  base : SymBase
  mut tpe : ValueType?
}

///|
/// A symbol that is "just a name", like core's `Id(name)`: it is neither a value
/// nor a block symbol and carries no annotation, only an identity. Core
/// transformations use it for the fresh copies of binders they generate (the
/// renamer, and the join points the normalizer introduces); its printed form is
/// the name it was created with.
pub(all) struct IdSym {
  base : SymBase
}

///|
pub(all) struct HoleSym {
  base : SymBase
  mut expected_type : ValueType?
  mut arg_types : Array[ValueType?]
}

///|
pub(all) struct WildcardSym {
  base : SymBase
}

///|
pub(all) struct TmpValueSym {
  base : SymBase
}

// ---------------------------------------------------------------------------
// Block symbols
// ---------------------------------------------------------------------------

///|
/// Every tracked block parameter gives rise to a capture parameter.
pub(all) struct BlockParamSym {
  base : SymBase
  mut tpe : BlockType?
  capture : Sym
  is_implicit : Bool
}

///|
pub(all) struct ExternResourceSym {
  base : SymBase
  tpe : BlockType
  capture : Sym
}

///|
pub(all) struct ResumeParamSym {
  base : SymBase
}

///|
pub(all) struct UserFunctionSym {
  base : SymBase
  tparams : Array[Sym]
  vparams : Array[Sym]
  bparams : Array[Sym]
  annotated_captures : Array[Sym]?
  annotated_result : ValueType?
  annotated_effects : Effects?
}

///|
pub(all) struct LambdaSym {
  base : SymBase
  vparams : Array[Sym]
  bparams : Array[Sym]
}

///|
pub(all) struct RegBinderSym {
  base : SymBase
  mut tpe : ValueType?
  region : Sym
}

///|
pub(all) struct VarBinderSym {
  base : SymBase
  mut tpe : ValueType?
  capture : Sym
}

///|
pub(all) struct DefBinderSym {
  base : SymBase
  caps : Array[Sym]?
  mut tpe : BlockType?
}

///|
/// A synthetic symbol representing potentially multiple call targets
/// (overloaded functions / methods). Refined by the typer.
pub(all) struct CallTargetSym {
  base : SymBase
  symbols : Array[Array[Sym]]
  /// The scope the callee was resolved in, for a "Did you mean ...?" hint when
  /// no candidate fits (upstream `CallTarget.scope`).
  scope : Scope?
}

///|
pub(all) struct OperationSym {
  base : SymBase
  tparams : Array[Sym]
  vparams : Array[Sym]
  bparams : Array[Sym]
  result_type : ValueType
  effects : Effects
  mut interface : Sym
}

///|
pub(all) struct ConstructorSym {
  base : SymBase
  tparams : Array[Sym]
  mut fields : Array[Sym]
  mut tpe : Sym
}

///|
pub(all) struct FieldSym {
  base : SymBase
  param : Sym
  constructor : Sym
}

///|
pub(all) struct ExternFunctionSym {
  base : SymBase
  tparams : Array[Sym]
  vparams : Array[Sym]
  bparams : Array[Sym]
  result : ValueType
  effects : Effects
  capture : Array[Sym]
}

///|
pub(all) struct TmpBlockSym {
  base : SymBase
}

// ---------------------------------------------------------------------------
// Type symbols
// ---------------------------------------------------------------------------

///|
pub(all) struct TypeParamSym {
  base : SymBase
}

///|
pub(all) struct UnificationVarSym {
  base : SymBase
  underlying : Sym
}

///|
pub(all) struct TypeAliasSym {
  base : SymBase
  tparams : Array[Sym]
  tpe : ValueType
}

///|
pub(all) struct DataTypeSym {
  base : SymBase
  tparams : Array[Sym]
  mut constructors : Array[Sym]
}

///|
pub(all) struct RecordSym {
  base : SymBase
  tparams : Array[Sym]
  mut constructor : Sym
}

///|
pub(all) struct ExternTypeSym {
  base : SymBase
  tparams : Array[Sym]
}

///|
pub(all) struct ErrorValueTypeSym {
  base : SymBase
  tparams : Array[Sym]
}

///|
pub(all) struct InterfaceSym {
  base : SymBase
  tparams : Array[Sym]
  mut operations : Array[Sym]
}

///|
pub(all) struct ExternInterfaceSym {
  base : SymBase
  tparams : Array[Sym]
}

///|
pub(all) struct ErrorBlockTypeSym {
  base : SymBase
  tparams : Array[Sym]
}

///|
/// Effect aliases are *not* block types: the namer dealiases them before use.
pub(all) struct EffectAliasSym {
  base : SymBase
  tparams : Array[Sym]
  effs : Effects
}

// ---------------------------------------------------------------------------
// Captures
// ---------------------------------------------------------------------------

///|
pub(all) enum CaptUnificationRole {
  VariableInstantiation(Sym)
  HandlerRegion
  RegionRegion
  VarRegion
  FunctionRegion
  ExternDefRegion
  BlockRegion
  AnonymousFunctionRegion
  InferredBox
  InferredUnbox
  OpClause
  /// `handled` is a list of captures being subtracted.
  Subtraction(Array[Sym], Sym)
  Substitution
}

///|
pub(all) struct CaptUnificationVarSym {
  base : SymBase
  role : CaptUnificationRole
}

///|
pub(all) struct CaptureParamSym {
  base : SymBase
}

///|
pub(all) struct LexicalRegionSym {
  base : SymBase
}

///|
pub(all) struct ResourceSym {
  base : SymBase
}

///|
/// The single symbol type of the compiler.
pub(all) enum Sym {
  // values
  ValueParam(ValueParamSym)
  ValBinder(ValBinderSym)
  Hole(HoleSym)
  Wildcard(WildcardSym)
  TmpValue(TmpValueSym)
  /// An opaque name, as core uses for every symbol (see `Sym::id`).
  Id(IdSym)
  // blocks
  BlockParam(BlockParamSym)
  ExternResource(ExternResourceSym)
  ResumeParam(ResumeParamSym)
  UserFunction(UserFunctionSym)
  Lambda(LambdaSym)
  RegBinder(RegBinderSym)
  VarBinder(VarBinderSym)
  DefBinder(DefBinderSym)
  CallTarget(CallTargetSym)
  Operation(OperationSym)
  Constructor(ConstructorSym)
  Field(FieldSym)
  ExternFunction(ExternFunctionSym)
  TmpBlock(TmpBlockSym)
  // types
  TypeParam(TypeParamSym)
  UnificationVar(UnificationVarSym)
  TypeAlias(TypeAliasSym)
  DataType(DataTypeSym)
  Record(RecordSym)
  ExternType(ExternTypeSym)
  ErrorValueType(ErrorValueTypeSym)
  Interface(InterfaceSym)
  ExternInterface(ExternInterfaceSym)
  ErrorBlockType(ErrorBlockTypeSym)
  EffectAlias(EffectAliasSym)
  // captures
  CaptUnificationVar(CaptUnificationVarSym)
  CaptureParam(CaptureParamSym)
  LexicalRegion(LexicalRegionSym)
  Resource(ResourceSym)
}

///|
pub fn Sym::base(self : Sym) -> SymBase {
  match self {
    ValueParam(s) => s.base
    ValBinder(s) => s.base
    Id(s) => s.base
    Hole(s) => s.base
    Wildcard(s) => s.base
    TmpValue(s) => s.base
    BlockParam(s) => s.base
    ExternResource(s) => s.base
    ResumeParam(s) => s.base
    UserFunction(s) => s.base
    Lambda(s) => s.base
    RegBinder(s) => s.base
    VarBinder(s) => s.base
    DefBinder(s) => s.base
    CallTarget(s) => s.base
    Operation(s) => s.base
    Constructor(s) => s.base
    Field(s) => s.base
    ExternFunction(s) => s.base
    TmpBlock(s) => s.base
    TypeParam(s) => s.base
    UnificationVar(s) => s.base
    TypeAlias(s) => s.base
    DataType(s) => s.base
    Record(s) => s.base
    ExternType(s) => s.base
    ErrorValueType(s) => s.base
    Interface(s) => s.base
    ExternInterface(s) => s.base
    ErrorBlockType(s) => s.base
    EffectAlias(s) => s.base
    CaptUnificationVar(s) => s.base
    CaptureParam(s) => s.base
    LexicalRegion(s) => s.base
    Resource(s) => s.base
  }
}

///|
pub fn Sym::uid(self : Sym) -> Int32 {
  self.base().uid
}

///|
pub fn Sym::name(self : Sym) -> Name {
  self.base().name
}

///|
pub fn Sym::decl(self : Sym) -> Span {
  self.base().decl
}

///|
/// The span of the defining identifier (upstream's `DefinitionTree`); falls back
/// to the declaration for symbols that were built without one.
pub fn Sym::def_id(self : Sym) -> Span {
  let base = self.base()
  if base.def_id.is_missing() {
    base.decl
  } else {
    base.def_id
  }
}

///|
/// Symbols are compared by identity (`uid`), not by name.
///
/// The physical-equality fast path matters: capture sets are compared and
/// deduplicated element by element, and most comparisons in those loops see
/// the very same symbol object, which is much cheaper to check than two
/// `base()` dispatches.
pub impl Eq for Sym with fn equal(self, other) {
  physical_equal(self, other) || self.uid() == other.uid()
}

///|
/// Symbols print their local name: upstream's `TypePrinter` renders a symbol as
/// `sym.name.name`, and only a bare `Name` carries the qualifier (see
/// `Show for Name`, which "Possible overload: effekt::infixPlus" relies on).
pub impl Show for Sym with fn output(self, logger) {
  logger.write_string(self.name().name)
}

// Kind predicates, standing in for the trait hierarchy.

///|
pub fn Sym::is_value_symbol(self : Sym) -> Bool {
  self is (ValueParam(_) | ValBinder(_) | Hole(_) | Wildcard(_) | TmpValue(_))
}

///|
/// Is this parameter declared with `?`, i.e. filled in by name at call sites?
pub fn Sym::is_implicit(self : Sym) -> Bool {
  match self {
    ValueParam(p) => p.is_implicit
    BlockParam(p) => p.is_implicit
    _ => false
  }
}

///|
pub fn Sym::is_block_symbol(self : Sym) -> Bool {
  match self {
    BlockParam(_)
    | ExternResource(_)
    | ResumeParam(_)
    | UserFunction(_)
    | Lambda(_)
    | RegBinder(_)
    | VarBinder(_)
    | DefBinder(_)
    | CallTarget(_)
    | Operation(_)
    | Constructor(_)
    | Field(_)
    | ExternFunction(_)
    | TmpBlock(_) => true
    _ => false
  }
}

///|
fn Sym::is_term_symbol(self : Sym) -> Bool {
  self.is_value_symbol() || self.is_block_symbol()
}

///|
pub fn Sym::is_type_symbol(self : Sym) -> Bool {
  !self.is_term_symbol()
}

///|
pub fn Sym::is_ref_binder(self : Sym) -> Bool {
  self is (RegBinder(_) | VarBinder(_))
}

///|
pub fn Sym::is_block_type_constructor(self : Sym) -> Bool {
  self is (Interface(_) | ExternInterface(_) | ErrorBlockType(_))
}

///|
pub fn Sym::is_value_type_constructor(self : Sym) -> Bool {
  self is (DataType(_) | Record(_) | ExternType(_) | ErrorValueType(_))
}

///|
pub fn Sym::is_type_var(self : Sym) -> Bool {
  self is (TypeParam(_) | UnificationVar(_))
}

///|
/// Is this a callable that can be applied to arguments?
pub fn Sym::is_callable(self : Sym) -> Bool {
  match self {
    UserFunction(_)
    | Operation(_)
    | Constructor(_)
    | Field(_)
    | ExternFunction(_)
    | Lambda(_) => true
    _ => false
  }
}

///|
pub fn Sym::is_operation(self : Sym) -> Bool {
  self is Operation(_)
}

///|
/// The interface an operation belongs to, if `sym` is one. A caller that knows
/// it has an operation supplies its own fallback (`core` keeps the symbol and
/// the namer a wildcard), which is why this answers `None` instead of choosing.
pub fn Sym::operation_interface(self : Sym) -> Sym? {
  match self {
    Operation(o) => Some(o.interface)
    _ => None
  }
}

// ---------------------------------------------------------------------------
// What the declaration a symbol stands for holds
//
// `core` and the namer both walk declarations through their symbols, so these
// answer empty (or do nothing) for a symbol that stands for something else,
// instead of the caller matching on every variant at every use site.
// ---------------------------------------------------------------------------

///|
/// The type parameters of the interface `sym` stands for. An `extern interface`
/// is an interface too.
pub fn Sym::interface_tparams(self : Sym) -> Array[Sym] {
  match self {
    Interface(i) => i.tparams
    ExternInterface(i) => i.tparams
    _ => []
  }
}

///|
/// The operations of the interface `sym` stands for.
pub fn Sym::interface_operations(self : Sym) -> Array[Sym] {
  match self {
    Interface(i) => i.operations
    _ => []
  }
}

///|
/// Sets the operations of the interface `sym` stands for.
pub fn Sym::set_interface_operations(self : Sym, ops : Array[Sym]) -> Unit {
  if self is Interface(i) {
    i.operations = ops
  }
}

///|
/// The fields of the constructor `sym` stands for.
pub fn Sym::constructor_fields(self : Sym) -> Array[Sym] {
  match self {
    Constructor(c) => c.fields
    _ => []
  }
}

// ---------------------------------------------------------------------------
// Constructors
// ---------------------------------------------------------------------------

///|
pub fn Sym::value_param(name : Name, tpe : ValueType?, decl : Span) -> Sym {
  ValueParam({ base: base(name, decl), tpe, is_implicit: false, })
}

///|
pub fn Sym::block_param(
  name : Name,
  tpe : BlockType?,
  capture : Sym,
  is_implicit : Bool,
  decl : Span,
) -> Sym {
  BlockParam({ base: base(name, decl), tpe, capture, is_implicit, })
}

///|
pub fn Sym::resume_param() -> Sym {
  ResumeParam({ base: anon_base("resume"), })
}

///|
pub fn Sym::wildcard() -> Sym {
  Wildcard({ base: anon_base("_"), })
}

///|
/// A fresh value symbol with the given name.
///
/// Upstream `core.Id(name)` mints an `Id` that is compared by name; here symbols
/// are compared by `uid`, so every call mints a genuinely fresh symbol — the
/// compiler's phases rely on that when they mint continuations (`ks`, `k`).
pub fn Sym::fresh_value(name : String) -> Sym {
  Sym::value_param(Name::local(name), None, Span::missing())
}

///|
pub fn Sym::tmp_value(hint : String) -> Sym {
  TmpValue({ base: anon_base("v_\{hint}"), })
}

///|
pub fn Sym::tmp_block(hint : String) -> Sym {
  TmpBlock({ base: anon_base("b_\{hint}"), })
}

///|
/// A fresh symbol that only carries the given name, i.e. core's `Id(name)`.
pub fn Sym::id(name : Name) -> Sym {
  Id({ base: base(name, Span::missing()), })
}

///|
pub fn Sym::type_param(name : Name, decl : Span) -> Sym {
  TypeParam({ base: base(name, decl), })
}

///|
pub fn Sym::capture_param(name : Name) -> Sym {
  CaptureParam({ base: anon_base(name.name), })
}

///|
pub fn Sym::lexical_region(name : Name, decl : Span) -> Sym {
  LexicalRegion({ base: base(name, decl), })
}

///|
pub fn Sym::resource(name : Name) -> Sym {
  Resource({ base: anon_base(name.name), })
}

///|
pub fn Sym::error_value_type(decl : Span) -> Sym {
  ErrorValueType({ base: base(Name::anon(), decl), tparams: [], })
}

///|
pub fn Sym::error_block_type(decl : Span) -> Sym {
  ErrorBlockType({ base: base(Name::anon(), decl), tparams: [], })
}

///|
/// The call target the namer leaves on a callee: the candidates of every scope,
/// and the scope they were found in (upstream `symbols.CallTarget`, whose
/// `scope` the type checker uses to suggest a close name when nothing fits).
pub fn Sym::call_target(symbols : Array[Array[Sym]], scope : Scope?) -> Sym {
  CallTarget({ base: anon_base("__calltarget"), symbols, scope, })
}

// ---------------------------------------------------------------------------
// Callable views
// ---------------------------------------------------------------------------

///|
/// The parameter lists / annotations of a callable symbol.
pub(all) struct CallableView {
  tparams : Array[Sym]
  vparams : Array[Sym]
  bparams : Array[Sym]
  annotated_captures : Array[Sym]?
  annotated_result : ValueType?
  annotated_effects : Effects?
}

///|
pub fn Sym::as_callable(self : Sym) -> CallableView? {
  match self {
    UserFunction(f) =>
      Some({
        tparams: f.tparams,
        vparams: f.vparams,
        bparams: f.bparams,
        annotated_captures: f.annotated_captures,
        annotated_result: f.annotated_result,
        annotated_effects: f.annotated_effects,
      })
    Operation(o) =>
      Some({
        tparams: o.tparams,
        vparams: o.vparams,
        bparams: o.bparams,
        annotated_captures: None,
        annotated_result: Some(o.result_type),
        annotated_effects: Some(o.effects),
      })
    Constructor(c) =>
      Some({
        tparams: c.tparams,
        vparams: c.fields.map(field_param),
        bparams: [],
        annotated_captures: None,
        annotated_result: Some(constructor_applied_datatype(self)),
        annotated_effects: Some(Effects::empty()),
      })
    Field(f) =>
      Some({
        tparams: constructor_tparams(f.constructor),
        vparams: [
          Sym::value_param(
            f.constructor.name(),
            Some(constructor_applied_datatype(f.constructor)),
            Span::missing(),
          ),
        ],
        bparams: [],
        annotated_captures: None,
        annotated_result: Some(field_return_type(self)),
        annotated_effects: Some(Effects::empty()),
      })
    ExternFunction(f) =>
      Some({
        tparams: f.tparams,
        vparams: f.vparams,
        bparams: f.bparams,
        annotated_captures: Some(f.capture),
        annotated_result: Some(f.result),
        annotated_effects: Some(f.effects),
      })
    Lambda(l) =>
      Some({
        tparams: [],
        vparams: l.vparams,
        bparams: l.bparams,
        annotated_captures: None,
        annotated_result: None,
        annotated_effects: None,
      })
    _ => None
  }
}

///|
fn field_param(f : Sym) -> Sym {
  match f {
    Field(fd) => fd.param
    _ => Sym::wildcard()
  }
}

///|
pub fn constructor_tparams(c : Sym) -> Array[Sym] {
  match c {
    Constructor(cd) => cd.tparams
    _ => []
  }
}

///|
/// The data type a constructor constructs, applied to the data type's own type
/// parameters.
///
/// A constructor may declare *additional* type parameters (`type Exists { Op[Z]
/// (...) }`, `type TypeTag[A] { List[E](...) }`). Upstream keeps those as
/// existentials: the constructed type is `T[<data tparams>]`, and the
/// constructor's own type arguments are inferred from the fields and dropped
/// from the result (`universals = targs.take(r.tpe.tparams.length)` in
/// `core.Transformer`). Applying *all* of the constructor's type parameters
/// here made `Op(1, ...)` construct `Exists[Int]` instead of `Exists`.
pub fn constructor_applied_datatype(c : Sym) -> ValueType {
  match c {
    Constructor(cd) =>
      match cd.tpe {
        DataType(d) => ValueTypeApp(cd.tpe, d.tparams.map(t => ValueTypeRef(t)))
        Record(r) => ValueTypeApp(cd.tpe, r.tparams.map(t => ValueTypeRef(t)))
        _ => ValueTypeApp(cd.tpe, [])
      }
    _ => ValueTypeApp(Sym::error_value_type(Span::missing()), [])
  }
}

///|
pub fn field_return_type(f : Sym) -> ValueType {
  match f {
    Field(fd) =>
      match fd.param {
        ValueParam(p) =>
          if p.tpe is Some(t) {
            t
          } else {
            ValueTypeApp(Sym::error_value_type(Span::missing()), [])
          }
        _ => ValueTypeApp(Sym::error_value_type(Span::missing()), [])
      }
    _ => ValueTypeApp(Sym::error_value_type(Span::missing()), [])
  }
}

///|
/// The type of a callable: `annotatedType` upstream. Only defined when the
/// callable has both a result type and an effect annotation.
pub fn Sym::annotated_type(self : Sym) -> BlockType? {
  guard self.as_callable() is Some(c) else { return None }
  guard (c.annotated_result, c.annotated_effects) is (Some(ret), Some(effs)) else {
    return None
  }
  let vps : Array[ValueType] = []
  for v in c.vparams {
    if v is ValueParam(p) && p.tpe is Some(t) {
      vps.push(t)
    }
  }
  let bcapt : Array[Captures] = []
  let bps : Array[BlockType] = []
  for b in c.bparams {
    if b is BlockParam(bp) {
      bcapt.push(CaptureSetOf([bp.capture]))
      if bp.tpe is Some(t) {
        bps.push(t)
      }
    }
  }
  let distinct = effs.distinct()
  let capt : Array[Captures] = canonical_order(distinct.effects).map(e => {
    CaptureSetOf([
      Sym::capture_param(e.interface_name().unwrap_or(Name::anon())),
    ])
  })
  Some(FunctionType(c.tparams, bcapt + capt, vps, bps, ret, distinct))
}

///|
/// The type a *value* symbol was declared with: a parameter's or a binder's
/// annotation, which the namer resolved and attached to the symbol itself. `None`
/// when the symbol carries none — the type may still be known, but only to the
/// module that inferred it (see the type checker's `lookup_first_value`).
pub fn Sym::annotated_value_type(self : Sym) -> ValueType? {
  match self {
    ValueParam(p) => p.tpe
    ValBinder(v) => v.tpe
    RegBinder(r) => r.tpe
    VarBinder(v) => v.tpe
    _ => None
  }
}

// ---------------------------------------------------------------------------
// Captures
// ---------------------------------------------------------------------------

///|
/// Something that can be substituted by a capture set.
pub(all) enum Captures {
  /// A concrete set of captures.
  CaptureSetOf(Array[Sym])
  /// A capture unification variable (only during type checking).
  CaptVar(Sym)
}

///|
pub fn Captures::empty() -> Captures {
  CaptureSetOf([])
}

///|
pub fn Captures::is_pure(self : Captures) -> Bool {
  self is CaptureSetOf(cs) && cs.is_empty()
}

///|
pub fn Captures::to_array(self : Captures) -> Array[Sym] {
  match self {
    CaptureSetOf(cs) => cs
    CaptVar(c) => [c]
  }
}

///|
pub fn Captures::union(self : Captures, other : Captures) -> Captures {
  match (self, other) {
    (CaptureSetOf(a), CaptureSetOf(b)) => CaptureSetOf(@util.dedup(a + b))
    (CaptVar(c), _other) => CaptVar(c)
    (_self, CaptVar(c)) => CaptVar(c)
  }
}

///|
/// Structural equality on capture sets. A capture set is unordered, so this
/// is set equality; a capture variable only ever equals itself.
pub impl Eq for Captures with fn equal(self, other) {
  match (self, other) {
    (CaptureSetOf(xs), CaptureSetOf(ys)) =>
      xs.all(x => ys.contains(x)) && ys.all(y => xs.contains(y))
    (CaptVar(x), CaptVar(y)) => x == y
    _ => false
  }
}

///|
/// Capture sets print as `{a, b}` with the captures' local names (upstream's
/// `TypePrinter.toDoc(CaptureSet)`); an unsolved capture variable prints as
/// `?name` — type variables, in contrast, print without the marker.
pub impl Show for Captures with fn output(self, logger) {
  match self {
    CaptureSetOf(cs) => {
      let rendered = cs.map(s => s.name().name).join(", ")
      logger.write_string("{\{rendered}}")
    }
    // A capture unification variable is named `?C` already (upstream
    // `CaptUnificationVar.name`), so no `?` is added here.
    CaptVar(x) => logger.write_string(x.name().name)
  }
}

///|
/// The union of the captures that `solution` maps the captures of `cs` to; a
/// capture without an entry is kept itself. The order is preserved and
/// duplicates are dropped, so this is the substitution's view of a capture set:
/// `Substitution::substitute_captures_with`, the core transformer's
/// `transform_captures` and the typer's two capture resolvers are its callers.
///
/// The result is deduplicated while it is built (a set is small, and the
/// alternative rebuilds it once more afterwards).
pub fn captures_union(
  cs : ArrayView[Sym],
  solution : (Sym) -> Captures?,
) -> Captures {
  let out : Array[Sym] = []
  for c in cs {
    match solution(c) {
      Some(CaptureSetOf(xs)) => @util.push_all_unique(out, xs)
      Some(CaptVar(x)) => @util.push_unique(out, x)
      None => @util.push_unique(out, c)
    }
  }
  CaptureSetOf(out)
}

///|
pub fn Captures::diff(self : Captures, other : Captures) -> Captures {
  match (self, other) {
    (CaptureSetOf(a), CaptureSetOf(b)) =>
      CaptureSetOf(a.filter(x => !b.contains(x)))
    (CaptVar(c), _) => CaptVar(c)
    (self, _) => self
  }
}
