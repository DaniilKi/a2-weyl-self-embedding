# Compile the 201 modules of the cubic chain from source, in dependency order (ORDER.txt).
# Writes only into .\build (oleans) and .\logs. Third-party libraries (Mathlib, algebraicAnalysis, ...) are used as compiled.
# Usage:  powershell -File build.ps1 [-ProjectDir <dir of a built Mathlib+algebraicAnalysis project>] [-From <module>]
param(
  [string]$ProjectDir = "",
  [string]$LeanBin = 'lean',
  [string]$From = ""
)
$ErrorActionPreference = 'Continue'
$here = $PSScriptRoot
if (-not $ProjectDir) {   # default: the lean/ folder of the repository (this folder is notes/cubic-position-covers/lean/cubic-chain)
  $cand = Join-Path $here '..\..\..\..\lean'
  if (Test-Path $cand) { $ProjectDir = (Resolve-Path $cand).Path }
  else { throw "Pass -ProjectDir <a built Mathlib+algebraicAnalysis project, e.g. the repository's lean/ folder>" }
}
$build = Join-Path $here 'build'; $logs = Join-Path $here 'logs'
[void][IO.Directory]::CreateDirectory($build); [void][IO.Directory]::CreateDirectory($logs)
$pk = Get-ChildItem (Join-Path $ProjectDir '.lake/packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } | Where-Object { Test-Path $_ }
$env:LEAN_PATH = (@($build) + @($pk)) -join ';'
$mods = Get-Content (Join-Path $here 'ORDER.txt') | Where-Object { $_.Trim() }
$started = ($From -eq "")
foreach ($m in $mods) {
  if (-not $started) { if ($m -eq $From) { $started = $true } else { continue } }
  $src = Join-Path $here "src/$m.lean"; $obj = Join-Path $build "$m.olean"
  if ((Test-Path $obj) -and ((Get-Item $obj).LastWriteTimeUtc -gt (Get-Item $src).LastWriteTimeUtc)) { continue }
  $t = Get-Date
  for ($try = 1; $try -le 3; $try++) {
    $out = & $LeanBin -j 1 -R (Join-Path $here 'src') -o $obj $src 2>&1 | Out-String
    $code = $LASTEXITCODE
    if ($code -eq 0 -or ($out -notmatch 'bad_alloc|failed to read file')) { break }
    Start-Sleep -Seconds 30   # transient memory exhaustion on a shared machine: retry the same module
  }
  Set-Content -Path (Join-Path $logs "$m.txt") -Value $out -Encoding utf8
  "{0} exit={1} {2:N0}s" -f $m, $code, ((Get-Date) - $t).TotalSeconds
  if ($code -ne 0) { throw "Lean failed on $m" }
}
"BUILD_OK"
