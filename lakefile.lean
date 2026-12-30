import Lake
open Lake DSL System

/-!
Core dependencies and the bundled Vampire build. See `vendor/README.md`.
Use `lake -R -Kkey=value build` after changing configuration.
Optional tests and benchmarks use `mathlib=true`.
-/

package vampire_hammer where
  preferReleaseBuild := true
  releaseRepo := "https://github.com/vprover/vampire-hammer"
  version := v!"4.37.1"
  extraDepTargets := #[`vampire]

require tptp_parser from "vendor/tptp_parser"

meta if get_config? mathlib == some "true" then
  require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.37.1"

@[default_target]
lean_lib VampireHammer where
  -- Load native tactic code in the editor and with `lake lean FILE`.
  precompileModules := true

/-- Pinned Vampire commit with the replay and higher-order certificates
this package consumes, TPTP `datatype` units and the datatype replay
certificates, from the `tptp-replay-annotations` branch. -/
def vampireRevision : String := "487a35e295a2965e1b579260686b56f344deae24"

def vampireRepository : String :=
  (get_config? vampireRepository).getD "https://github.com/vprover/vampire"

def buildVampire : Bool := (get_config? buildVampire) != some "false"

def vampireStatic : Bool := (get_config? vampireStatic) == some "true"

/-- Parallel compile jobs: one per core, but at most one per 2 GB of available
memory, since Vampire's translation units are memory-hungry. -/
def vampireJobs : LogIO Nat := do
  if let some jobs := (get_config? vampireJobs).bind String.toNat? then
    return max jobs 1
  let cores := (Platform.Internal.getHardwareConcurrency ()).toNat
  let memoryGiB ← do
    if ← FilePath.pathExists "/proc/meminfo" then
      let available := (← IO.FS.lines "/proc/meminfo").findSome? fun line =>
        if line.startsWith "MemAvailable:" then
          ((line.drop "MemAvailable:".length).trimAscii.toString.takeWhile Char.isDigit).toNat?
        else none
      pure <| available.map (· / (1024 * 1024))
    else if Platform.isOSX then
      -- macOS reports total memory only; assume half of it is available.
      try
        let output ← IO.Process.output { cmd := "sysctl", args := #["-n", "hw.memsize"] }
        if output.exitCode == 0 then
          pure <| output.stdout.trimAscii.toString.toNat?.map (· / (2 * 1024 * 1024 * 1024))
        else
          pure none
      catch _ => pure none
    else
      pure none
  let byMemory := memoryGiB.map (· / 2) |>.getD cores
  return max 1 (min cores byMemory)

private def gitOutput (repository : FilePath) (args : Array String) : LogIO String := do
  let output ← captureProc { cmd := "git", args := #["-C", repository.toString] ++ args }
  return output.trimAscii.toString

/-- Probe incomplete checkouts without logging an expected nonzero exit as a
Lake build failure. -/
private def gitHead? (repository : FilePath) : LogIO (Option String) := do
  let output ← IO.Process.output {
    cmd := "git"
    args := #["-C", repository.toString, "rev-parse", "--verify", "HEAD"]
  }
  return if output.exitCode == 0 then some output.stdout.trimAscii.toString else none

/-- Initialize Vampire's build dependencies, including recovery from a submodule
clone interrupted before its first checkout. Do not force checkouts: local
changes should cause Git to report a conflict rather than be overwritten. -/
private def prepareVampireSubmodules (source : FilePath) : LogIO Unit := do
  for name in #["cadical", "viras"] do
    let submodule := source / name
    if ← (submodule / ".git").pathExists then
      let hasHead := (← gitHead? submodule).isSome
      unless hasHead do
        let revision ← gitOutput source #["rev-parse", s!"HEAD:{name}"]
        logInfo s!"recovering incomplete Vampire submodule `{name}`"
        proc { cmd := "git", args := #["-C", submodule.toString, "fetch", "origin", revision] }
        proc { cmd := "git", args := #["-C", submodule.toString, "checkout", "--detach", revision] }
  proc { cmd := "git", args := #["-C", source.toString, "submodule", "update", "--init",
    "--checkout", "--", "cadical", "viras"] }

private def compileVampire (source build : FilePath) : LogIO Unit := do
  let jobs ← vampireJobs
  logInfo s!"building Vampire in {build} with {jobs} parallel jobs"
  -- Vampire uses POSIX process APIs. Scope Cygwin to the prover build
  -- so Lean and the parser still use the native Windows toolchain.
  let cygwin? ← if Platform.isWindows then do
      let root := (← IO.getEnv "VAMPIRE_CYGWIN_ROOT").getD "C:/cygwin64"
      let bin := FilePath.mk root / "bin"
      unless ← (bin / "cmake.exe").pathExists do
        error "Install Cygwin with cmake, make and gcc-g++ and set VAMPIRE_CYGWIN_ROOT to its root directory."
      pure (some bin)
    else pure none
  let cmake := cygwin?.map (· / "cmake.exe") |>.getD (FilePath.mk "cmake")
  let env ← if let some bin := cygwin? then do
      let path := (← IO.getEnv "PATH").getD ""
      pure #[("PATH", some s!"{bin};{path}")]
    else pure #[]
  let cmakePath (path : FilePath) : LogIO String := do
    let some bin := cygwin? | return path.toString
    let posix ← captureProc { cmd := (bin / "cygpath.exe").toString, args := #["-au", path.toString] }
    return posix.trimAscii.toString
  let sourceDir ← cmakePath source
  let buildDir ← cmakePath build
  -- CMake prefers gmake even when it comes from a native Windows
  -- toolchain that cannot resolve Cygwin's /cygdrive paths.
  let generatorArgs := if cygwin?.isSome then
      #["-G", "Unix Makefiles", "-DCMAKE_MAKE_PROGRAM=/usr/bin/make.exe", "-DCCACHE_PROGRAM=OFF"]
    else #[]
  proc { cmd := cmake.toString, env, args := generatorArgs ++ #["-S", sourceDir, "-B", buildDir,
    "-DCMAKE_BUILD_TYPE=Release",
    s!"-DCMAKE_RUNTIME_OUTPUT_DIRECTORY_RELEASE={buildDir}",
    if vampireStatic then "-DBUILD_SHARED_LIBS=OFF" else "-DBUILD_SHARED_LIBS=ON",
    "-DTHREADS_PREFER_PTHREAD_FLAG=ON"] }
  proc { cmd := cmake.toString, env, args := #["--build", buildDir, "--config", "Release", "--target", "vampire",
    "--parallel", toString jobs] }
  if let some bin := cygwin? then
    -- Follow the executable's actual DLL imports, including dependencies
    -- of the Cygwin runtime. Never copy Windows system DLLs.
    let mut pending := #["vampire.exe"]
    let mut seen := #[]
    while !pending.isEmpty do
      let file := pending.back!
      pending := pending.pop
      let imports ← captureProc { cmd := (bin / "objdump.exe").toString, env, args := #["-p", s!"{buildDir}/{file}"] }
      for line in imports.splitOn "
" do
        let line := line.trimAscii.toString
        unless line.startsWith "DLL Name: " do continue
        let name := (line.dropPrefix "DLL Name: ").toString.toLower
        unless name.startsWith "cyg" && name.endsWith ".dll" &&
            (FilePath.mk name).fileName == some name && !seen.contains name do continue
        logInfo s!"bundling Vampire dependency {name}"
        IO.FS.writeBinFile (build / name) (← IO.FS.readBinFile (bin / name))
        pending := pending.push name
        seen := seen.push name

/-- Fetch the pinned Vampire commit (shallow), initialize its required
submodules, and build a Release binary. The build is
redone when the pinned commit or linking mode changes. -/
private def buildFromSource (pkg : Package) : JobM FilePath := do
  let root := pkg.lakeDir / "vampire"
  let source := root / "source"
  let build := root / "build"
  let executable := build / "vampire" |>.addExtension System.FilePath.exeExtension
  unless buildVampire do return executable
  if vampireStatic && Platform.isOSX then
    error "macOS does not support a fully static Vampire executable. Set -KvampireStatic=false."
  let stamp := root / "built-from"
  unless ← (source / ".git").pathExists do
    IO.FS.createDirAll source
    proc { cmd := "git", args := #["init", source.toString] }
  let checkedOut := (← gitHead? source).getD ""
  unless checkedOut == vampireRevision do
    logInfo s!"fetching Vampire commit `{vampireRevision}` from {vampireRepository}"
    proc { cmd := "git", args := #["-C", source.toString, "fetch", "--depth", "1",
      vampireRepository, vampireRevision] }
    proc { cmd := "git", args := #["-C", source.toString, "checkout", "--detach", vampireRevision] }
  let commit ← gitOutput source #["rev-parse", "HEAD"]
  unless commit == vampireRevision do
    error s!"Vampire checkout is at {commit}, expected {vampireRevision}"
  let linking := if vampireStatic then "static" else "dynamic"
  let wanted := s!"{commit} {linking}"
  if (← executable.pathExists) && (← stamp.pathExists) then
    if (← IO.FS.readFile stamp).trimAscii.toString == wanted then
      return executable
  prepareVampireSubmodules source
  compileVampire source build
  IO.FS.writeFile stamp (wanted ++ "\n")
  return executable

/-- The extra dependency runs concurrently with Lake's download. Wait for
the same job before deciding whether to build the pinned prover. -/
target vampire pkg : FilePath := do
  let cache ← if !pkg.isRoot && (← getTryCache) && !(← pkg.buildDir.pathExists) then
      pkg.optGitHubRelease.fetch
    else pure (Job.pure true)
  cache.mapM fun _ => do
    let exe := pkg.binDir / "vampire" |>.addExtension FilePath.exeExtension
    let stamp := pkg.binDir / "built-from"
    if buildVampire && !vampireStatic && (← exe.pathExists) && (← stamp.pathExists) then
      if (← IO.FS.readFile stamp).trimAscii.toString == s!"{vampireRevision} dynamic" then
        return exe
    buildFromSource pkg

/-- Clone only the pinned objects, so the experimental hooks never touch the
ordinary Vampire checkout, its submodules or its binary. -/
private def localCheckout (base dest : FilePath) (rev : String) : LogIO Unit := do
  unless ← (dest / ".git").pathExists do
    proc { cmd := "git", args := #["clone", "--quiet", "--no-checkout", base.toString, dest.toString] }
  unless (← gitHead? dest) == some rev && (← (dest / ".git" / "index").pathExists) do
    proc { cmd := "git", args := #["-C", dest.toString, "checkout", "--detach", rev] }

/-- Optional failed-search experiment. Reuse the stock build's local source
and dependency cache. CMake tracks changes to the feedback implementation. -/
target vampireFeedback pkg : FilePath := do
  let base ← Job.async (buildFromSource pkg)
  base.mapM fun _ => do
    let root := pkg.lakeDir / "vampire"
    let stock := root / "source"
    let source := root / "feedback-source"
    let build := root / "feedback-build"
    let executable := build / "vampire" |>.addExtension System.FilePath.exeExtension
    unless buildVampire do return executable
    let files ← IO.FS.realPath (pkg.dir / "vendor" / "vampire-feedback")
    localCheckout stock source vampireRevision
    for sub in #["cadical", "viras"] do
      localCheckout (stock / sub) (source / sub) (← gitOutput stock #["rev-parse", s!"HEAD:{sub}"])
    let args := #["-C", source.toString, "apply"]
    -- Apply the frontier callbacks separately so existing instrumented
    -- checkouts can upgrade without resetting any local work.
    for file in #["hooks.patch", "frontier.patch"] do
      let patch := (files / file).toString
      let applied ← IO.Process.output { cmd := "git", args := args ++ #["--check", "--reverse", patch] }
      if applied.exitCode != 0 then
        proc { cmd := "git", args := args.push patch }
    for file in #["ClauseFeedback.cpp", "ClauseFeedback.hpp"] do
      proc { cmd := "cmake", args := #["-E", "copy_if_different", (files / file).toString,
        (source / "Saturation" / file).toString] }
    compileVampire source build
    return executable
