module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Definitions for Erdős Problem #1081 (`JSP-000898`)

Exact statement definitions matching `FormalConjectures/ErdosProblems/1081.lean`
and `FormalConjecturesForMathlib/Data/Nat/Full.lean`.
-/

@[expose] public section

namespace Nat

/-- A natural number `n` is `k`-full (`k`-powerful) if for every prime factor `p` of `n`,
`p ^ k ∣ n`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

theorem Full.one_right (k : ℕ) : k.Full 1 := by
  simp [Nat.Full]

/-- A powerful (squarefull) number is a `2`-full natural number. -/
abbrev Powerful : ℕ → Prop := (2).Full

instance Powerful.decide : ∀ n, Decidable (Powerful n) := by
  intro n
  dsimp [Powerful, Full]
  apply Finset.decidableDforallFinset

end Nat

namespace Erdos1081

open Filter Asymptotics

/-- `IsSumOfTwoSquarefull n`: `n = a + b` for positive squarefull numbers `a, b`. -/
def IsSumOfTwoSquarefull (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Powerful ∧ b.Powerful ∧ n = a + b

/-- `A(x)`: the number of integers `1 ≤ n ≤ x` which are the sum of two squarefull numbers. -/
noncomputable def A (x : ℝ) : ℕ :=
  {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ IsSumOfTwoSquarefull n}.ncard

/-- `2 = 1 + 1` is a sum of two squarefull numbers. -/
theorem isSumOfTwoSquarefull_two : IsSumOfTwoSquarefull 2 :=
  ⟨1, 1, one_pos, one_pos, Nat.Full.one_right 2, Nat.Full.one_right 2, rfl⟩

/-- Any perfect square is powerful. -/
lemma powerful_sq (x : ℕ) : (x ^ 2).Powerful := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  have hqd : q ∣ x := hq.1.dvd_of_dvd_pow hq.2.1
  exact pow_dvd_pow_of_dvd hqd 2

/-- For any `p` and `y`, `p ^ 3 * y ^ 2` is powerful. -/
lemma powerful_cube_mul_sq (p y : ℕ) : (p ^ 3 * y ^ 2).Powerful := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqy
  · have hqdiv : q ∣ p := hq.1.dvd_of_dvd_pow hqp
    have hq2 : q ^ 2 ∣ p ^ 2 := pow_dvd_pow_of_dvd hqdiv 2
    have hp23 : p ^ 2 ∣ p ^ 3 := ⟨p, by ring⟩
    exact dvd_mul_of_dvd_left (hq2.trans hp23) _
  · have hqdiv : q ∣ y := hq.1.dvd_of_dvd_pow hqy
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqdiv 2) _

/-- If `n = x^2 + p^3 * y^2` with `p ≥ 1`, `n` squarefree, `n > 1`, and `¬ p ∣ n`,
then `n` is a sum of two positive powerful numbers. -/
lemma isSumOfTwoSquarefull_of_sq_add_cube_sq {p n : ℕ} {x y : ℤ}
    (hp : 0 < p) (hn1 : 1 < n) (hsqf : Squarefree n) (hpnd : ¬ p ∣ n)
    (heq : (n : ℤ) = x ^ 2 + (p : ℤ) ^ 3 * y ^ 2) :
    IsSumOfTwoSquarefull n := by
  have hnat : n = x.natAbs ^ 2 + p ^ 3 * y.natAbs ^ 2 := by
    have h1 : (n : ℤ) = (x.natAbs ^ 2 + p ^ 3 * y.natAbs ^ 2 : ℕ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact heq
    exact_mod_cast h1
  have hy0 : y.natAbs ≠ 0 := by
    intro hy
    rw [hy] at hnat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hnat
    have hunit : IsUnit x.natAbs := hsqf x.natAbs ⟨1, by simpa [sq] using hnat⟩
    rw [Nat.isUnit_iff] at hunit
    rw [hunit] at hnat
    omega
  have hx0 : x.natAbs ≠ 0 := by
    intro hx
    rw [hx] at hnat
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hnat
    apply hpnd
    rw [hnat]
    exact dvd_mul_of_dvd_left ⟨p ^ 2, by ring⟩ _
  refine ⟨x.natAbs ^ 2, p ^ 3 * y.natAbs ^ 2, ?_, ?_, powerful_sq _, powerful_cube_mul_sq _ _, hnat⟩
  · positivity
  · positivity

end Erdos1081
