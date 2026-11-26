# Dependencies

| Dependency | Source |
| --- | --- |
| TPTP parser | Bundled in [tptp_parser/](tptp_parser/README.md) |
| Vampire | Certificate-emitting commit `487a35e295a2965e1b579260686b56f344deae24` from `https://github.com/vprover/vampire` (`tptp-replay-annotations` branch) |

Lean and dependency revisions are recorded in [lean-toolchain](../lean-toolchain),
[lakefile.lean](../lakefile.lean) and [lake-manifest.json](../lake-manifest.json).
The parser retains its upstream license. VampLean's preprocessing tactics are
part of the package ([VampLean.lean](../VampireHammer/VampLean.lean), from
`https://github.com/vprover/vamplean` under the Apache License 2.0).

Lake builds Vampire automatically. For an existing prover, use
`lake -R -KbuildVampire=false build` and set `vampire.executable` if the
binary is not on `PATH`. Build settings include `vampireJobs`,
`vampireRepository` and `vampireStatic`. Use the default dynamic linking mode on
macOS. The `vampireRevision` constant in `lakefile.lean` pins the prover commit.

mathlib is an optional test and benchmark dependency, enabled with `-Kmathlib=true`.
