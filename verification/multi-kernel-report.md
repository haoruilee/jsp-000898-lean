# Independent 3-Kernel Verification Report — JSP-000898 (Exact Commit `f092611c57d1`)

This report records independent multi-kernel verification of **exact, unmodified Proof Commit A** (`f092611c57d130719d4a413f026fa940ae7f6f64`, release `v1.0.0-proof`, Lean `v4.34.1`, `JSP-000898` / Erdős Problem #1081).

- **Proof Commit A**: `f092611c57d130719d4a413f026fa940ae7f6f64`
- **Exporter**: `leanprover/lean4export` `v4.34.0` (`076e8e57707e813375e8f9da8bf989799ace9680`) built on `leanprover/lean4:v4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`)
- **Export format**: `3.1.0` NDJSON (`verification.SemanticBridge`, **5/5** target and bridge declarations present)
- **Export artifact**: `753,395,669` bytes (`13,929,961` lines), SHA-256 `edd26ecd01c9f24b841cca6741740b9be44193227885dffa590c7afd8abfa87f`, exported in `28s`
- **All axioms in export**: `['Classical.choice', 'Quot.sound', 'propext']`
- **Kernel 1 (`Lean v4.34.1` + `leanchecker`)**: **PASS** — `--trust=0 -DwarningAsError=true` exit `0` (`0` warnings) on all **8/8** authored `.lean` files; `leanchecker` exit `0` on all **7/7** leaf modules (`JSP000898.Defs`, `SignSum`, `RingClassGroup`, `HeckeDivergence`, `SmoothCount`, `Main`, `verification.SemanticBridge`).
- **Kernel 2 (`con-ron --verified --jobs=8`)**: **PASS** — exit `0`, `29.55s`, peak RSS `2.29 GB`, **`con-ron: accepted 87426 declarations (--verified)`**.
- **Kernel 3 (`nanoda_bin 0.4.19`)**: **PASS** — exit `0`, `62.27s`, peak RSS `783 MB`, **`Checked 90229 declarations with no typechecker errors`** (`unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`).

## Verified Declarations (5/5 Present in Export)

1. `Erdos1081.erdos_1081`
2. `Erdos1081.isSumOfTwoSquarefull_two`
3. `JSP000898.erdos_1081`
4. `JSP000898Audit.ambient_erdos_1081_pure_mathlib`
5. `JSP000898Audit.ambient_isSumOfTwoSquarefull_two`

## Raw External Kernel Outputs

```text
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 87426 declarations (--verified)
time=29.55s rss=2289348KB exit=0
```

```text
Checked 90229 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
time=62.27s rss=782804KB exit=0
```
