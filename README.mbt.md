# Effekt in MoonBit

An implementation of the [Effekt](https://effekt-lang.org) language in
[MoonBit](https://www.moonbitlang.com), compiling to JavaScript.

Effekt is a research language built around **effect handlers**: algebraic effects
with multi-shot resumptions and capability-passing effect polymorphism (`{io}`,
`{fail}`). This is a port of the reference Scala compiler, not an implementation from
the papers: it follows upstream's phases and intermediate representations from lexing
to JavaScript, and `libraries/` and the test corpus are upstream's own files. The
whole language compiles, not a subset.

## Status

| Gate | Result |
|---|---|
| `moon check --target js -d` | type checks, warnings as errors |
| `moon test --target js` | 293 unit tests |
| `scripts/e2e.ps1` | 29 end-to-end checks |
| `scripts/stdlib.ps1` | 49 of 49 standard library modules compile |
| `scripts/upstream.ps1 -Strict` | 467 of 469 programs, 91 of 91 benchmarks, 10 of 10 case studies, 7 of 7 also without the optimizer, 261 of 261 rejections |

Every gate is green on every commit, against the baselines `upstream.ps1` keeps, and
they may only grow. The corpus is upstream's, copied verbatim at commit `04c0b368a`
(838 programs): a positive program is compiled, run and compared with its `.check`
file, and a rejection has to fail with the expected severity, on the expected line,
with upstream's message. The 214 rejections upstream recorded a whole diagnostic for
are compared verbatim, character for character; the other 47 carry only `// ERROR`
comments. The one difference left is a platform one: `stdlib/network/contract`
reports node's `ECONNREFUSED`. Seven of the 845 programs need POSIX paths, tools or
errnos, overflow the stack, or import a module upstream does not ship: they are
listed, and left out of the counts. `pos/issue733` is a *known failure*: the typer
binds a cyclic value type there, and the compiler runs out of stack. It used to count
as a pass — a crashed compile writes nothing, and its recorded `.check` file is empty
— which is what brought the positive baseline down, once, from 468 to 467: the harness
now requires a positive test to have produced a program, and reports this one as a
known failure instead of counting it.

## Quick start

[moon](https://www.moonbitlang.com/download) (`0.1.20261117`) and
[Node.js](https://nodejs.org) (v24) are needed; `moon` fetches the one dependency,
[`moonbitlang/x`](https://mooncakes.io/docs/moonbitlang/x), on the first build.

```sh
moon build --target js
node _build/js/debug/build/cmd/main/main.js --run examples/hello.effekt
```

```
Hello, world!
```

For larger inputs build the compiler with `--release` and give node a 2 MB stack —
`node --stack-size=2000 _build/js/release/build/cmd/main/main.js …`: the optimized
bundle compiles 3–6 % faster, and needs the stack because it recurses once per nested
statement (notes below).

The compiler writes the module next to the input (or where `-o` points), plus a
one-line `<name>__main.js` that requires it and calls `main()`, which `--run`
executes. `--show-js` prints the module instead, `--show-core` dumps the core IR,
`-I <dir>` and `--lib <dir>` choose the module search path and the standard library
(`examples/minilib` is a stripped-down prelude), and `--no-optimize` turns the
optimizer off. Diagnostics go to stderr, the program's output to stdout; the command
line is declared with `moonbitlang/core/argparse` (`src/compiler/cli.mbt`), which is
where `--help` comes from.

## A program

```effekt
// Multi-shot continuations: `flip` is resumed twice, so all four
// combinations of the two `amb` calls are explored and summed.
interface Amb {
  def flip(): Bool
}

def amb(x: Int, y: Int): Int / Amb =
  if (do flip()) x else y

def main() = {
  val result = try {
    amb(1, 2) + amb(10, 20)
  } with Amb {
    def flip() = resume(true) + resume(false)
  }
  println(result)
}
```

```
$ node _build/js/debug/build/cmd/main/main.js --run examples/amb.effekt
66
```

`flip` is resumed twice, once with `true` and once with `false`, so the two `amb`
calls explore all four combinations — 11, 21, 12, 22 — summed to 66. The `/ Amb`
annotation makes `amb` effect-polymorphic: the caller passes the capability, and
`main` discharges it with `try … with`. Everything else the language offers — data
types and pattern matching, `var` and regions, `loop`/`each`/`stop`, `ref`, streams,
namespaces, `import`, `extern` definitions bound to JavaScript — works in such
programs, and the corpus exercises it.

## How it works

```
Source ─► Lexer ─► Parser ─► Namer ─► UnboxInference ─► Typer ─► ResolveExternDefs
       ─► ExplicitCapabilities ─► core.Transformer (ANF) ─► Aggregate ─► Deadcode
       ─► core.Mono ─► core.Show ─► ArityRaising ─► Optimizer ─► DropBindings
       ─► cps.Transformer ─► cps.Contify ─► js.TransformerCps ─► JavaScript
```

The frontend produces a typed source tree: effects and capture sets are inferred with
types, exhaustivity is checked, the escape checks of `Wellformedness` run, and
`ExplicitCapabilities` rewrites capability annotations into explicit passing. The
middle-end lowers the tree to the ANF core IR that `--show-core` prints,
monomorphizes it, generates the structural `show` instances the prelude needs, unboxes
the records that are only ever scrutinized (`ArityRaising`), and runs upstream's
optimizer: `Deadcode`, `StaticArguments`, three rounds of `BindSubexpressions` →
`Normalizer` → `Deadcode` → `StaticResumptions` → `DirectStyle` →
`ReferencesToParameters`, then a final `Deadcode` + `ReferencesToParameters`.
`--no-optimize` stops after the first `Deadcode`, where upstream's
`Optimizer.optimize` returns early, and skips `ArityRaising` as upstream does;
`DropBindings` (inline the bindings used exactly once) always runs. The backend goes
through CPS and contification to the JavaScript IR, where handlers become the
`RESET`/`SHIFT`/`RESUME` primitives of `effekt.effekt`, the runtime every module
includes through `extern include`.

Core's type language (`src/core/types.mbt`, upstream `core/Type.scala`) has result
lists and resumption types but no effect sets, since capabilities are explicit block
parameters by then; types there are annotations, and `Type.inferType`/`inferCapt`
(`src/core/type.mbt`) recover what the passes read.

## Repository layout

Source paths are relative to upstream's `effekt/shared/src/main/scala/effekt/`;
`Driver`, `Main` and `Runner` live in `effekt/jvm/`.

| Package | Upstream counterpart | Contents |
|---|---|---|
| `src/util` | `util/*` | `Source`, `Span`, diagnostics, pretty printer, extern string templates, unique ids |
| `src/symbols` | `symbols/*` | The one `Sym` enum, the source type language, bindings and scopes, builtins |
| `src/source` | `source/*`, `context/*`, `Lexer.scala`, `Parser.scala` | Syntax tree, lexer, parser, `Context`, `ResolveExternDefs`, `ExplicitCapabilities` |
| `src/namer` | `Namer.scala` | Name resolution and scope handling |
| `src/typer` | `Typer.scala`, `typer/*` | Type and effect inference, unification, exhaustivity, unboxing, escape checks |
| `src/core` | `core/*` | The ANF IR, source→core translation, pattern compiler, `show` generator, optimizer passes |
| `src/cps` | `cps/*` | The CPS IR, core→CPS translation, contification |
| `src/js` | `generator/js/*` | The JavaScript IR, CPS→JS translation, pretty printer |
| `src/backend` | `generator/js/JavaScript.scala` | Pipeline wiring and module aggregation |
| `src/compiler` | `Compiler.scala`, `Driver.scala`, `Runner.scala` | Module loading, the pipeline, the command line, the host layer |
| `cmd/main` | `Main.scala` | The `effekt` executable |
| `libraries/` | `libraries/` | The standard library and the backend runtimes, verbatim |
| `testdata/upstream/` | `examples/{pos,stdlib,neg}` | The upstream corpus, verbatim, with the recorded `.check` outputs |
| `examples/`, `scripts/` | | Smoke tests and `minilib`; the three PowerShell gates |

## Differences from upstream

Deliberate, and documented at the point of use:

- **Unique integer ids replace object identity.** Every tree node carries a `uid` and
  the `Context` keys its side tables by it, which removes the annotation maps of
  `effekt/context/Annotations.scala`.
- **One `Sym` enum instead of the trait hierarchy**, with `is_value_symbol()` /
  `is_block_symbol()` / … in place of the `TermSymbol`/`TypeSymbol` traits; identity
  is `uid` equality, as upstream.
- **Capture-set and region inference is reduced**: effects and value types are
  inferred properly, but a simplified solver yields coarser capture sets. Both escapes
  are still reported — a capture the binder drops, and a type parameter that would
  leave its scope.
- **The optimizer runs** (above), minus `Deadcode.isPureCall` (with approximate
  capture sets a pure-looking call can capture a region), `LambdaSets` (upstream does
  not run it either), the common-subexpression elimination of pure expressions through
  `Context.facts` (it needs structural equality on `Expr`, which this port has not) and
  `covers`/`selecting` (they need the scrutinee's data type); a few annotations stay
  `unknown_*` sentinels, which `Type.inferType` propagates.
- **The Chez Scheme, LLVM and VM backends are not ported**, nor the LSP server, the
  REPL or the documentation generator.
- **A leading byte-order mark is ignored.** A file is read without one, because an
  editor on Windows writes it by default; upstream's lexer reports
  `Unknown character` (U+FEFF) and rejects the file. A mark anywhere else is still
  an unknown character.

## Notes

- The parser wraps every annotated result type in `Effectful(t, {})`, exactly like
  upstream's `Parser.effectful`, so `: T` and `: T / {}` both declare no effect.
- The implicit prelude mirrors upstream's `Runner.prelude`: a module gets those
  includes, the prelude modules themselves do not.
- A `reset` returns to a continuation of its own arity: the backend emits one
  `RETURN_n` per arity the program needs.
- Building the compiler with `--release` is 3–6 % faster (median of alternating runs:
  hello with the standard library 870 → 845 ms, `effect_handlers_bench/nqueens` 1209 →
  1135 ms, `io/filesystem.effekt` 1127 → 1093 ms; the bundle is 6.2 MB instead of
  6.8 MB), which is why the gate scripts do it.
- That optimized build needs `--stack-size=2000`: the parser, the normalizer and the
  substitution recurse once per nested statement — and the normalizer once per statement
  of a block — and at 2 MB the ceiling is a few hundred. 300 statements in one block
  compile and 400 overflow; for nested `if`s the parser goes first, and 350 compile while
  450 overflow. `filesystem.effekt`, the deepest file in the corpus, reaches 245 levels
  in `rewrite_stmt`; the debug build's ceiling is lower, and it is what the quick start
  above uses. Running out is reported as an error ("Ran out of stack space while
  compiling"), not as a `RangeError` and a JavaScript stack trace; that diagnostic is
  what surfaced the known failure in the status above.

## License

Apache-2.0 (see [LICENSE](LICENSE)). Upstream Effekt is MIT-licensed; `libraries/`
and `testdata/upstream/` are copied from it verbatim.
