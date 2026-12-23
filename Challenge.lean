module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Advertised Statements for JSP-000898 (Erdős Problem #1081 / Odoni 1981)

Pure-Mathlib statement surface for Palomar / Comparator verification:
1. `JSP000898Palomar.ambient_erdos_1081_pure_mathlib` — Odoni's theorem refuting
   `A(x) ~ c * x / sqrt(log x)` for any `c > 0`, where `A(x)` counts positive integers `n ≤ x`
   expressible as a sum of two positive squarefull (powerful) integers.
2. `JSP000898Palomar.ambient_isSumOfTwoSquarefull_two` — non-vacuity check `2 = 1 + 1`.
-/

@[expose] public section

open Filter Asymptotics

namespace JSP000898Palomar

theorem ambient_erdos_1081_pure_mathlib :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
            (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
            (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
            n = a + b}.ncard : ℝ))
      ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) := by
  sorry

theorem ambient_isSumOfTwoSquarefull_two :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
      (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
      2 = a + b := by
  sorry

end JSP000898Palomar
