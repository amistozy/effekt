# End-to-end test: compile each example with the MoonBit compiler and run the
# generated JavaScript with node, comparing against the expected output.
#
# Most cases run twice: once against the bundled Effekt standard library
# (`libraries/common/effekt.effekt`, the default) and once against
# `examples/minilib`, a stripped-down prelude that exercises a different path
# through the frontend. Cases that need a module minilib does not provide (for
# instance `import exception`) list the libraries they apply to explicitly.
#
# Usage: powershell -File scripts/e2e.ps1

$ErrorActionPreference = "Continue"
$root = Split-Path -Parent $PSScriptRoot
Push-Location $root

Write-Host "building the compiler..." -ForegroundColor Cyan
moon build --release --target js 2>&1 | Out-Null
if ($LASTEXITCODE -ne 0) { Pop-Location; exit 1 }

$cli = Join-Path $root "_build/js/release/build/cmd/main/main.js"
# The same build and stack as the other gates, so that a case that outgrows the
# examples here keeps working. See the notes in the README.
$stackKB = 2000
$all = @("libraries", "examples/minilib")
$stdlib_only = @("libraries")

# example name -> @{ out = expected stdout; libs = libraries to run it against }
$cases = [ordered]@{
  "hello"                   = @{ out = "Hello, world!";          libs = $all }
  "fib"                     = @{ out = "6765";                   libs = $all }
  "match"                   = @{ out = "6";                      libs = $all }
  "higher_order"            = @{ out = "1`n2`n3`n4";             libs = $all }
  "mutable"                 = @{ out = "2";                      libs = $all }
  "while"                   = @{ out = "10";                     libs = $all }
  "amb"                     = @{ out = "66";                     libs = $all }
  "exception"               = @{ out = "division by zero`n-1";   libs = $all }
  "toplevel_val"            = @{ out = "1";                      libs = $all }
  "char"                    = @{ out = "A`nok";                  libs = $all }
  "field_call"              = @{ out = "3";                     libs = $all }
  # The implicit prelude (Option, List, …) needs the real standard library.
  "prelude_access"          = @{ out = "Some(1)`nSome(4)";         libs = $stdlib_only }
  # `import exception` needs the real standard library.
  "import_handler"          = @{ out = "boom`n0";                libs = $stdlib_only }
  "import_handler_qualified" = @{ out = "boom`n0";               libs = $stdlib_only }
}

$failed = 0
$passed = 0
foreach ($lib in @("libraries", "examples/minilib")) {
  Write-Host "standard library: $lib" -ForegroundColor Cyan
  foreach ($name in $cases.Keys) {
    $case = $cases[$name]
    if ($case.libs -notcontains $lib) { continue }
    $expected = $case.out
    $actual = (& node "--stack-size=$stackKB" $cli --lib $lib --run "examples/$name.effekt" 2>$null | Out-String) -replace "`r`n", "`n"
    $actual = $actual.Trim()
    if ($actual -eq $expected.Trim()) {
      Write-Host "  ok    $name" -ForegroundColor Green
      $passed++
    } else {
      Write-Host "  FAIL  $name" -ForegroundColor Red
      Write-Host "    expected: $($expected.Trim() -replace "`n", ' | ')"
      Write-Host "    actual:   $($actual -replace "`n", ' | ')"
      $failed++
    }
  }
}

# --show-core dumps the middle-end (the core program) instead of compiling.
Write-Host "compiler dumps" -ForegroundColor Cyan
$core = (& node "--stack-size=$stackKB" $cli --show-core "examples/hello.effekt" 2>$null | Out-String)
if ($core -match 'def main\(\)' -and $core -match 'println' -and $core -notmatch 'const \$effekt') {
  Write-Host "  ok    show-core" -ForegroundColor Green
  $passed++
} else {
  Write-Host "  FAIL  show-core" -ForegroundColor Red
  $failed++
}

# --no-optimize turns off the core optimizer (upstream's `Optimizer.optimize`
# returns right after dead code elimination). The core dump has to change — the
# flag really skips work — while the program still prints the same thing.
Write-Host "optimizer toggle" -ForegroundColor Cyan
$coreOpt = (& node "--stack-size=$stackKB" $cli --lib libraries --show-core "examples/fib.effekt" 2>$null | Out-String)
$coreNoOpt = (& node "--stack-size=$stackKB" $cli --lib libraries --show-core --no-optimize "examples/fib.effekt" 2>$null | Out-String)
$runNoOpt = ((& node "--stack-size=$stackKB" $cli --lib libraries --no-optimize --run "examples/amb.effekt" 2>$null | Out-String) -replace "`r`n", "`n").Trim()
if ($coreNoOpt -ne $coreOpt -and $runNoOpt -eq "66") {
  Write-Host "  ok    no-optimize" -ForegroundColor Green
  $passed++
} else {
  Write-Host "  FAIL  no-optimize" -ForegroundColor Red
  Write-Host "    core dump differs: $($coreNoOpt -ne $coreOpt); amb prints: $runNoOpt"
  $failed++
}

# The two ends of the input range: a file an editor on Windows may have written,
# and one the compiler cannot fit into the stack. Upstream reports the leading
# byte-order mark as an unknown character and dies on the stack; this port
# accepts the mark and reports the stack as a diagnostic.
Write-Host "input handling" -ForegroundColor Cyan
$scratch = Join-Path $root "_build/tmp/e2e"
New-Item -ItemType Directory -Force -Path $scratch | Out-Null

$hello = [IO.File]::ReadAllText((Join-Path $root "examples/hello.effekt"))
$bomFile = Join-Path $scratch "bom.effekt"
# `[char]0xFEFF`, written by `WriteAllText` as the three UTF-8 bytes an editor
# writes; the `\u{...}` escape is PowerShell 7 only, and the gates run 5.1.
[IO.File]::WriteAllText($bomFile, ([string][char]0xFEFF) + $hello, [System.Text.UTF8Encoding]::new($false))
$bomOut = ((& node "--stack-size=$stackKB" $cli --lib libraries --run $bomFile 2>$null | Out-String) -replace "`r`n", "`n").Trim()
if ($bomOut -eq "Hello, world!") {
  Write-Host "  ok    byte-order mark" -ForegroundColor Green
  $passed++
} else {
  Write-Host "  FAIL  byte-order mark" -ForegroundColor Red
  Write-Host "    actual: $($bomOut -replace "`n", ' | ')"
  $failed++
}

# 600 nested `if`s overflow the 2 MB stack the gates give the compiler.
$deep = New-Object System.Text.StringBuilder
[void]$deep.Append("def main() = {`n")
for ($i = 0; $i -lt 600; $i++) { [void]$deep.Append(("  " * ($i + 1)) + "if (true) {`n") }
[void]$deep.Append(("  " * 601) + "println(42)`n")
for ($i = 599; $i -ge 0; $i--) { [void]$deep.Append(("  " * ($i + 1)) + "}`n") }
[void]$deep.Append("}`n")
$deepFile = Join-Path $scratch "deep.effekt"
[IO.File]::WriteAllText($deepFile, $deep.ToString(), [System.Text.UTF8Encoding]::new($false))
$deepOut = ((& node "--stack-size=$stackKB" $cli $deepFile 2>&1 | Out-String) -replace "`r`n", "`n")
$deepCode = $LASTEXITCODE
if ($deepCode -eq 1 -and $deepOut -match "Ran out of stack space while compiling" -and $deepOut -notmatch "RangeError") {
  Write-Host "  ok    stack exhaustion" -ForegroundColor Green
  $passed++
} else {
  Write-Host "  FAIL  stack exhaustion" -ForegroundColor Red
  Write-Host "    exit code: $deepCode"
  Write-Host "    actual: $(($deepOut.Trim() -split "`n")[0])"
  $failed++
}

Pop-Location
if ($failed -gt 0) {
  Write-Host "$failed of $($failed + $passed) end-to-end test(s) failed" -ForegroundColor Red
  exit 1
}
Write-Host "all $passed end-to-end tests passed" -ForegroundColor Green
