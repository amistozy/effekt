# Upstream test corpus

`examples/` is a verbatim copy of the Effekt repository's test corpus
(`effekt/examples/pos`, `examples/stdlib`, `examples/benchmarks`,
`examples/casestudies` and `examples/neg` at the revision this port follows,
`04c0b368a`), so that the port can be measured against the language's own tests
instead of only against hand-written examples.

| Directory | Files | Expectation |
|---|---|---|
| `examples/pos` | 341 | compiles, runs, stdout equals the sibling `.check` file |
| `examples/stdlib` | 133 | same, for programs that exercise the standard library |
| `examples/benchmarks` | 93 | same; every benchmark runs in *test mode* (`benchmarks/runner.effekt`) |
| `examples/casestudies` | 10 | same, for the literate `.effekt.md` case studies |
| `examples/neg` | 261 | compilation fails; the diagnostics have to cover the expected severities and lines |

The case studies are *literate* programs: each `.effekt.md` file is a markdown
document whose code fences hold the program. The compiler extracts the fences
the way upstream's `MarkdownSource` does — a fence is code when it is written as
```` ```effekt ```` or without a language, dropped when it names another
language, `:ignore`d or wrapped in a `def replN()` whose result a synthesized
`main` prints for `:repl` — and replaces everything else by blank lines, so a
diagnostic keeps pointing at the markdown line it came from. They import each
other by module path (`import examples/casestudies/lexer`), which is why the
loader has to find `lexer.effekt.md` for `lexer` as well.

The benchmarks are upstream's `examples/benchmarks`; the `config_*.txt` files in
it select the *problem sizes* used when benchmarking (`runner.effekt` reads the
size from the command line), so a test run passes no argument and the program
prints the small result the `.check` file records. Two of them cannot pass on
Windows and are listed as skipped by `scripts/upstream.ps1`:
`folklore_to_fact/cps_tak` (upstream ignores it for the JS backend, the
continuation stack overflows) and `input_output/small_files` (it accepts only
`-17`, the POSIX `EEXIST`, from `mkdir`, while node reports libuv's `-4075` on
Windows).

The expected diagnostics of a negative test come either from its `.check` file
(`[error] <path>:<line>:<col>: <message>` lines) or, when there is none, from
the `// ERROR <text>` / `// WARN <text>` comments in the source — exactly the
two sources upstream's `EffektTests.scala` uses. The port matches severity, line
and wording, and `scripts/upstream.ps1 -Strict` compares the whole rendered
diagnostics of every negative test with its `.check` file: 233 of the 241
compared are identical. The eight that differ only in rendering:

| Test | Difference |
|---|---|
| `neg/lexical_capability_selection_ambiguous`, `neg/toplevel_effects`, `neg/capabilities/other_types_declared`, `neg/unhandled_under_handler` | the candidates of a capability error are drawn as `name::Interface of type …` instead of upstream's `} with Greet[Int] {` excerpt |
| `neg/defaults/ambiguous` | a candidate in another module shows the absolute path it was loaded from, not the path it was included by |
| `neg/defaults/namespace` | the error is reported at the name (`1:11`) instead of the definition (`1:1`) |
| `neg/typer/handler_clause_result` | a `help` where upstream has a `note` |
| `neg/overloading/implicit_value_shadows_function` | "Cannot typecheck call to fmt. Does a function/method with that name exist?" where upstream explains that `fmt` is a value of type `Int` |

Run them with `powershell -File scripts/upstream.ps1` (add `-Filter <substring>`
to run a subset). The script keeps a baseline that can only grow, apart from a
re-sync, which re-bases it.

## Tests upstream passes that this port does not

At the synced revision the corpus is 454 of 469 positive tests, 91 of 91
benchmarks, 10 of 10 case studies, 7 of 7 without optimizations and 249 of 261
negative tests. The ones that do not pass belong to two language features the
port has not ported yet, plus one soundness gap the new library exposes:

- **Effects over block types** (upstream `#1616`, `#1618`, `#1614`). An effect
  whose type argument is a block type, and the captures of that block, are not
  modelled: `pos/capabilities/binders`, `pos/capabilities/merge_unknown`,
  `pos/capabilities/layered_types` (it compiles, and prints nothing),
  `pos/issue727a`–`pos/issue727e`, `pos/issue1211a`–`pos/issue1211c`,
  `pos/issue1129_order_a`, `pos/issue1622`, `stdlib/bytestream` (its `assert`
  overloads take a `?sourcePosition` of the new `Formatted` effect) and
  `neg/namer/capture_ambiguous_block_parameters`,
  `neg/namer/capture_ambiguous_effects`. These were written against a typer that
  compares effects up to binder renaming and keeps existential type parameters
  in the backtracked state.
- **The diagnostics of a capability search** (upstream `#1615`, `#1620`).
  Upstream finds a capability by trying the ones in scope, innermost first, and
  committing the unification of the one that fits; the port now does the same,
  but it does not reproduce the *diagnostics* of that search (upstream's
  `CapabilityResolution`, one candidate paragraph per handler with the failure
  that ruled it out). This is `neg/capabilities/other_types` and
  `neg/capabilities/twice_explicit_*` — two handlers of one interface in one
  `try`: the port's capability frame keeps one capability per interface type, so
  it resolves instead of reporting the ambiguity — and the wording of
  `neg/lexical_capability_selection_all_bad`.
- **One soundness gap**: `neg/subtract_capture` and
  `neg/subtract_capture_region` expect `Not allowed {io}` for an `{io}` effect
  that escapes a pure `box`. The `io` of `println` reaches the call site only
  through the inferred effects of the *definition* that performs it, and a
  definition with block parameters (`default::println[A] { ?show: … }`, which
  the synced library uses for every non-`String` `println`) loses them. The
  same holds for a hand-written `def f[A](x: A) { ?show: A => String }: Unit =
  println(show(x))`, so this is not about `default::`.
- **Diagnostics that nest**: `neg/namer/out_of_scope_region`,
  `neg/typer/infer-effectful-while`, `neg/overloading/implicit_cutoff_too_deep`.

`stdlib/network/contract` compiles but prints a different message: node's
`ECONNREFUSED` wording differs on this platform.

Beyond the directories, `scripts/upstream.ps1` also runs upstream's
`withoutOptimizations` list (`JavaScriptTests.scala`, seven programs:
`pos/issue842`, `pos/issue861`, `pos/contify_block_used_as_value`, `pos/parser`,
`pos/probabilistic`, `benchmarks/folklore_to_fact/motzkin` and
`pos/loop_block_parameter`) with `--no-optimize` and compares them against the
same `.check` files: all seven have to print the same thing with and without the
optimizer.

Files imported by the corpus (`import examples/pos/lists`, `import mutable/map`,
…) are resolved with `-I testdata/upstream` and the library's `common` and `js`
directories, so the directory layout has to stay as it is.

The corpus has to sit on disk with **LF** line endings, which `.gitattributes`
(`* text=auto eol=lf`) already gives a fresh clone: `wordcount` counts the
characters of `examples/stdlib/io/filesystem/demo_file1.txt`, so a CRLF working
tree reports 15 characters where the recorded output has 14, and a multiline raw
string (`#|…`) is only terminated by a bare `\n` in the parser. A tree that was
copied from a Windows checkout instead of being cloned can be normalised by
deleting `testdata/upstream` and running `git checkout -- testdata/upstream`.
