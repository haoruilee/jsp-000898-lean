# Pre-Submission `lean-verify` Report — JSP-000898 (Erdős Problem #1081 / Odoni 1981)

## Verdict

**Verification passed.**

At immutable proof commit **`f092611c57d130719d4a413f026fa940ae7f6f64`** (`https://github.com/haoruilee/jsp-000898-lean`, branch `main`, release tag `v1.0.0-proof`), the Lean 4 (`v4.34.1`) formalization completely and unconditionally proves **Erdős Problem #1081** (`JSP-000898`, posed by Erdős in `[Er76e]` and disproved by R. W. K. Odoni in `[Od81]`):

1. **Exact `FormalConjectures` main theorem (`FormalConjectures/ErdosProblems/1081.lean`)**:
   - `Erdos1081.erdos_1081` & `JSP000898.erdos_1081`:
     `¬ ∃ c > (0 : ℝ), (fun x : ℝ ↦ (Erdos1081.A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x)`.
2. **Exact `FormalConjectures` base sanity theorem**:
   - `Erdos1081.isSumOfTwoSquarefull_two`: `IsSumOfTwoSquarefull 2`.
3. **Pure-Mathlib Semantic Bridge (`verification/SemanticBridge.lean`)**:
   - `JSP000898Audit.ambient_erdos_1081_pure_mathlib` & `JSP000898Audit.ambient_isSumOfTwoSquarefull_two`: restate and prove both results directly using only Mathlib constants (zero `JSP000898`, `Erdos1081`, `Nat.Full`, `Nat.Powerful`, or `OAI` identifiers in their signatures).

All modules build cleanly without modification (`lake build`, 9,029 jobs; `lake build verification`, 9,030 jobs; 0 errors, 0 warnings), pass `--trust=0 -DwarningAsError=true` kernel checking across all 8 authored `.lean` files (`JSP000898.lean`, `JSP000898/*.lean`, and `verification/SemanticBridge.lean`), pass independent external kernel replay (`lake env leanchecker JSP000898` and `lake env leanchecker verification.SemanticBridge`, exit code 0), pass the official `skills/lean-verify/scripts/audit.py` target-scoped audit (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true` across all 5 target and bridge declarations), and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `f092611c57d130719d4a413f026fa940ae7f6f64` add only metadata and CI files — `formalization.yaml`, `verification/lean-verify-report.md`, and `.github/workflows/verify-commit-a.yml`; every proof, library, bridge, toolchain, and manifest file remains bit-for-bit identical to proof commit `f092611c57d130719d4a413f026fa940ae7f6f64`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000898` (`problems/catalog-0801-0900.md`) records Erdős Problem #1081 (*"What is the precise asymptotic count of integers representable as sums of two powerful numbers?"*, proposed no later than 1976, solved in 1981 by Odoni `[Od81]`).
   - `JSP000898/Defs.lean` and `JSP000898/Main.lean` reproduce `Nat.Full`, `Nat.Powerful`, `Erdos1081.IsSumOfTwoSquarefull`, `Erdos1081.A`, `Erdos1081.isSumOfTwoSquarefull_two`, and `Erdos1081.erdos_1081` verbatim from `FormalConjectures/ErdosProblems/1081.lean` and `FormalConjecturesForMathlib/Data/Nat/Full.lean`.
   - `verification/SemanticBridge.lean` (`#guard_msgs in #print axioms`, included directly in proof commit `f092611c57d130719d4a413f026fa940ae7f6f64`) machine-checks the pure-Mathlib statement with zero custom identifiers in its type.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `f092611c57d130719d4a413f026fa940ae7f6f64` (`2026-12-20` UTC).
   - `lake build` (9,029 jobs) and `lake build verification` (9,030 jobs) succeeded with 0 errors and 0 warnings.
   - `lake env lean --trust=0 -DwarningAsError=true` exited with code 0 on all 8 authored `.lean` files.
   - `lake env leanchecker JSP000898` and `lake env leanchecker verification.SemanticBridge` exited with code 0.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`, `manifest_sha256: c5b784c1941c188042e7813bff53c05ee05b563e2339b789e5ff95d4fca7ebd0`) verified all 5 declarations with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully prove the target theorem?** **Yes.**
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in `JSP000898/`, `verification/`, or the 99 vendored `OAI/` files.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Provenance

- **Static & statement review**: Completed against `JSP-000898` (`problems/catalog-0801-0900.md`), `[Od81]`, `erdosproblems.com/1081`, `FormalConjectures/ErdosProblems/1081.lean`, and `FormalConjecturesForMathlib/Data/Nat/Full.lean`.
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.34.1`, `lake build`, `#guard_msgs in #print axioms` inside `verification/SemanticBridge.lean`, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external kernel replay**: `lake env lean --trust=0 -DwarningAsError=true` passed (exit code 0) on all 8 authored `.lean` files, and `lake env leanchecker` passed (exit code 0) on both `JSP000898` and `verification.SemanticBridge`.
- **Cache provenance**: Upstream `.olean` caches for `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`) were hydrated from official Mathlib cache artifacts, while all 99 unmodified Apache-2.0 `OAI.*` modules (from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2`) and all `JSP000898.*` and `verification.*` modules were compiled from clean source.

## Target & File Hashes (Commit `f092611c57d130719d4a413f026fa940ae7f6f64`)

- `lean-toolchain` (`leanprover/lean4:v4.34.1`): `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b`
- `lakefile.toml`: `f3a4849fe4aa377719c3a5432597ddfe7e6ce0f9c7f682cd4849f1215ed46f99`
- `lake-manifest.json`: `89480d2842d826fda2f2645f6d9a41e6cbdb34f1bc235f1de21774ac3e599d06`
- `JSP000898.lean`: `091a3630c08c7322347ec1d8e4949d01d14e28dc0b01569431c41654b4b1bd84`
- `JSP000898/Defs.lean`: `721c0fb601612e70460fc4a521b46a968a1ebefba129976d436c1dac15fea105`
- `JSP000898/SignSum.lean`: `de8bcff5203c478c3f6c6d82c80f2d780b48fc38f9195884a7791a1d746333ac`
- `JSP000898/RingClassGroup.lean`: `adbc53526b9a320bc62e6e650000c836c4667fb4d352b10f555d8f5879218e67`
- `JSP000898/HeckeDivergence.lean`: `1a7e7d39d656eaffb90594b64d49936c2320536af30f20033445daf75951d5fe`
- `JSP000898/SmoothCount.lean`: `5987ca9a3403afc6b9ba9c8800dab101a74711a76d26457f536a450e0186cb79`
- `JSP000898/Main.lean`: `f7bbdd7415ee761ffbc3528034d3ab842a9f827b0ad076a6c9f7f65b7a194aab`
- `verification/SemanticBridge.lean`: `9b8162ecac4fe20b93efd7ca0dbd86cd442803d4c7720fb2a4d16a10df611aff`

| Target Declaration | Role | Status | Transitive Axioms |
| --- | --- | --- | --- |
| `Erdos1081.erdos_1081` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000898.erdos_1081` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos1081.isSumOfTwoSquarefull_two` | `theorem` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000898Audit.ambient_erdos_1081_pure_mathlib` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000898Audit.ambient_isSumOfTwoSquarefull_two` | `bridge` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
