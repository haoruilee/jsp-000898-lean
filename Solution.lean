module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import verification.SemanticBridge

/-!
# Proved Solution for JSP-000898 (Erdős Problem #1081 / Odoni 1981)

Delegates directly to the verified pure-Mathlib semantic bridge in `verification/SemanticBridge.lean`.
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
      ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  JSP000898Audit.ambient_erdos_1081_pure_mathlib

theorem ambient_isSumOfTwoSquarefull_two :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
      (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
      2 = a + b :=
  JSP000898Audit.ambient_isSumOfTwoSquarefull_two

end JSP000898Palomar
