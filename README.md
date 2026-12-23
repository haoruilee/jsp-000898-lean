# JSP-000898 — Formal Proof of Erdős Problem #1081 (Odoni 1981)

A complete, zero-`sorry` Lean 4 formalization of **Erdős Problem #1081** (`JSP-000898`):

> Let $A(x)$ count the number of positive integers $n \le x$ that can be written as a sum of two positive squarefull (powerful) numbers. Then there is **no** constant $c > 0$ such that
> $$A(x) \sim c \frac{x}{\sqrt{\log x}} \qquad (x \to \infty).$$

This question was posed by Erdős ([Er76e]) and disproved by R. W. K. Odoni ([Od81]), who showed that $A(x) / (x / \sqrt{\log x}) \to \infty$.

## Main Theorem

In [`JSP000898/Main.lean`](JSP000898/Main.lean) (re-exported by [`JSP000898.lean`](JSP000898.lean)), using the exact definitions from `FormalConjectures/ErdosProblems/1081.lean` and `FormalConjecturesForMathlib/Data/Nat/Full.lean`:

```lean
namespace Erdos1081

def IsSumOfTwoSquarefull (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Powerful ∧ b.Powerful ∧ n = a + b

noncomputable def A (x : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ IsSumOfTwoSquarefull n}.ncard

theorem erdos_1081 :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦ (A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x)

end Erdos1081
```

## Proof Architecture

The proof is organized into six clean, self-contained modules under `JSP000898/`:

| Module | Role |
|---|---|
| `JSP000898/Defs.lean` | Exact definitions (`Nat.Full`, `Nat.Powerful`, `Erdos1081.IsSumOfTwoSquarefull`, `Erdos1081.A`, `isSumOfTwoSquarefull_two`) and `n = x^2 + p^3 y^2` bridge for squarefree `n > 1` with `p ∤ n`. |
| `JSP000898/SignSum.lean` | Discrete Fourier Sign-Sum Lemma (`exists_sign_prod_eq_one`) in any finite abelian group of odd order: if every non-trivial character is non-trivial on at least $M$ terms, some $\pm 1$ signed product equals $1$. |
| `JSP000898/RingClassGroup.lean` | For each prime $p \equiv 3 \pmod 8$ ($p \ge 11$), constructs $K = \mathbb{Q}(\sqrt{-p})$, the open adelic subgroup $U_p \le \operatorname{Idele} K$ for $\mathbb{Z}[p\sqrt{-p}]$, proves the finite ring class group $G_p$ has **odd** order (including a direct Hilbert-90 proof that $2 \nmid h(-p)$), builds the Hecke character lift `toHecke`, and proves norm extraction `n = x^2 + p^3 y^2`. |
| `JSP000898/HeckeDivergence.lean` | Applies Tate's Thesis analytic continuation and nonvanishing (`OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.L_order_proof`) to show $\sum_{v \text{ deg } 1,\, \psi(v) \ne 1} N(v)^{-1} = \infty$ for every non-trivial Hecke character $\psi$, and proves both the general Chebyshev upper bound `card_sqf_smooth_le` and the elementary exclusion bound `excluded_sqf_smooth_little_o` ($o(X/\sqrt{\log X})$). |
| `JSP000898/SmoothCount.lean` | Combines Siegel–Walfisz (`OAI.LargePrimeGaps.siegelWalfisz`), Siegel's lower bound on $L(1, \chi_p)$ (`OAI.LargePrimeGaps.quadratic_siegel`), and Rankin's trick to prove $N_p(X) \ge c(p)\, X / \sqrt{\log X}$ with $\sum_{p \equiv 3 \pmod 8} c(p) = \infty$, alongside harmonic upper bounds for $S_p$ and $S_{p_1} \cap S_{p_2}$. |
| `JSP000898/Main.lean` | Glues all four pillars by Bonferroni inclusion-exclusion over finitely many primes $p \equiv 3 \pmod 8$ to prove `Erdos1081.erdos_1081`. |

## Build & Verification

This `palomar-v4.36.0` branch ports immutable Proof Commit A (`f092611c57d130719d4a413f026fa940ae7f6f64` on `main`, release `v1.0.0-proof`, Lean `v4.34.1` / Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`) to the Lean `v4.36.0` `module` system with a pure-Mathlib `Challenge.lean`/`Solution.lean` comparator surface (`comparator.json`).

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Dependencies**: Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lake-manifest.json` with `rev = "v4.36.0"` in `lakefile.toml`) and a minimal 99-file Apache-2.0 library slice of `openai/math` (`OAI/`, sourced from commit `25d68c071b4859f800ddbe07a3d51f37830104d2` and updated for Lean `v4.36.0` `module` compatibility). See [`THIRD_PARTY.md`](THIRD_PARTY.md) for full attribution.
- **Pre-submission audit note**: [`verification/lean-verify-report.md`](verification/lean-verify-report.md) records the archived pre-submission audit of `main` Proof Commit A (`f092611c57d130719d4a413f026fa940ae7f6f64`, `v4.34.1`), whereas this branch targets `JSP000898Palomar.ambient_erdos_1081_pure_mathlib` and `JSP000898Palomar.ambient_isSumOfTwoSquarefull_two` on Lean `v4.36.0`.

```bash
lake build JSP000898 Challenge Solution verification.SemanticBridge
lake env lean --trust=0 -DwarningAsError=true JSP000898.lean Solution.lean verification/SemanticBridge.lean
```

`#print axioms Erdos1081.erdos_1081` (and both `JSP000898Palomar.*` theorems) report strictly standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

## Attribution

- **Mathematical proof**: R. W. K. Odoni, *A problem of Erdős on sums of two squarefull numbers*, Acta Arith. 39 (1981), 145–162.
- **Lean 4 formalization**: `@haoruilee`, building on Mathlib4 and upstream Apache-2.0 analytic number theory infrastructure from `openai/math`.
- **License**: Apache-2.0 (see [`LICENSE`](LICENSE) and [`THIRD_PARTY.md`](THIRD_PARTY.md)).
