// Benchmarks for the symbol helpers.
//
// `Sym` is the value the compiler passes around most and `uid()` is the key of
// every table, so these measure the two accessors the profile attributes the most
// samples to. Each run keeps a value that depends on the whole result: keeping
// something derivable from the loop bounds would let the backend drop the loop
// under test.

///|
/// One symbol of each of the shapes that occur most: binders, temporaries, type
/// and capture parameters.
fn sym_bench_sample() -> Array[@symbols.Sym] {
  [
    @symbols.Sym::id(@symbols.Name::local("x")),
    @symbols.Sym::type_param(@symbols.Name::local("T"), @util.Span::missing()),
    @symbols.Sym::capture_param(@symbols.Name::local("C")),
    @symbols.Sym::value_param(
      @symbols.Name::local("v"),
      None,
      @util.Span::missing(),
    ),
    @symbols.Sym::lexical_region(
      @symbols.Name::local("region"),
      @util.Span::missing(),
    ),
    @symbols.Sym::tmp_value("t"),
    @symbols.Sym::tmp_block("k"),
    @symbols.Sym::resource(@symbols.Name::local("io")),
  ]
}

///|
test "bench Sym::uid x8" (it : @bench.T) {
  let syms = sym_bench_sample()
  it.bench(() => {
    let mut acc = 0
    for s in syms {
      acc += s.uid()
    }
    it.keep(acc)
  })
}

///|
test "bench Sym::base x8" (it : @bench.T) {
  let syms = sym_bench_sample()
  it.bench(() => {
    let mut acc = 0
    for s in syms {
      acc += s.base().uid
    }
    it.keep(acc)
  })
}

///|
test "bench Sym::name x8" (it : @bench.T) {
  let syms = sym_bench_sample()
  it.bench(() => {
    let mut acc = 0
    for s in syms {
      acc += s.name().name.length()
    }
    it.keep(acc)
  })
}

///|
test "bench dedup_syms 16 with duplicates" (it : @bench.T) {
  let syms = sym_bench_sample()
  let doubled = syms + syms
  it.bench(() => it.keep(@symbols.dedup_syms(doubled).length()))
}

///|
test "bench Captures::union" (it : @bench.T) {
  let syms = sym_bench_sample()
  let left = @symbols.CaptureSetOf(syms[0:4].to_owned())
  let right = @symbols.CaptureSetOf(syms[4:8].to_owned())
  it.bench(() => {
    let joined = left.union(right)
    it.keep(joined.to_array().length())
  })
}

///|
test "bench captures_union 16, empty solution" (it : @bench.T) {
  let syms = sym_bench_sample()
  let doubled = syms + syms
  it.bench(() => {
    let joined = @symbols.captures_union(doubled, _ => None)
    it.keep(joined.to_array().length())
  })
}

///|
test "bench ValueType::equal nested" (it : @bench.T) {
  let tpe = @symbols.ValueTypeApp(
    @symbols.Sym::id(@symbols.Name::local("Array")),
    [
      @symbols.ValueTypeApp(@symbols.Sym::id(@symbols.Name::local("Option")), [
        @symbols.ValueTypeRef(@symbols.Sym::id(@symbols.Name::local("Int"))),
      ]),
    ],
  )
  it.bench(() => it.keep(tpe == tpe))
}
