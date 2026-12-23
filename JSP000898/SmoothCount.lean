module

public import OAI.NumberTheory.PrimeGaps.Main
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries


/-!
# Smooth Integer Counts and Harmonic Prime Sums for `JSP-000898`

This module proves:
1. `harmonic_SpSet_upper`: `∑_{q ∈ SpSet p, q ≤ X} 1/q ≤ (1/2) log(log X) + C_p`.
2. `harmonic_SpSet_inter_upper`: `∑_{q ∈ SpSet p₁ ∩ SpSet p₂, q ≤ X} 1/q ≤ (1/4) log(log X) + C_{p₁, p₂}`
   for `p₁ ≠ p₂`.
3. `exists_smooth_lower_bound_divergent`: a lower bound `c(p) * (X / √(log X))` on squarefree
   `SpSet p`-smooth integers in `(1, X]` with `∑_{p ≡ 3 (mod 8), p ≥ 11} c(p) = +∞`.
-/

@[expose] public section

namespace JSP000898

open Filter Topology Set MeasureTheory Finset Real
open OAI.LargePrimeGaps
open scoped Classical

/-- The set of odd primes `q ≠ p` for which `-p` is a quadratic residue modulo `q`. -/
abbrev SpSet (p : ℕ) : Set ℕ :=
  {q | ∃ hq : q.Prime, q ≠ 2 ∧ q ≠ p ∧ @legendreSym q ⟨hq⟩ (-(p : ℤ)) = 1}

/-! ### Section 1: Quadratic Dirichlet character `χ_p` and characterization of `SpSet p` -/

section QuadChar

/-- The quadratic Dirichlet character modulo a prime `p` lifted from `legendreSym p`. -/
private noncomputable def quadChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma quadChar_apply_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    quadChar p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simp [quadChar, legendreSym]

private lemma quadChar_apply_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    quadChar p (n : ZMod p) = (legendreSym p (n : ℤ) : ℂ) := by
  simpa using quadChar_apply_int p (n : ℤ)

private lemma quadChar_sq_eq_one (p : ℕ) [Fact p.Prime] :
    (quadChar p) ^ 2 = 1 := by
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  simp only [quadChar, MulChar.ringHomComp_apply, Int.coe_castRingHom]
  have hx0 : (x : ZMod p) ≠ 0 := x.isUnit.ne_zero
  have hsq : quadraticChar (ZMod p) (x : ZMod p) * quadraticChar (ZMod p) (x : ZMod p) = 1 := by
    rcases quadraticChar_dichotomy hx0 with h | h <;> simp [h]
  exact_mod_cast hsq

private lemma legendreSym_two_of_mod_eight_eq_three {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    legendreSym p 2 = -1 := by
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2]
  have hmod : (p : ZMod 8) = 3 := by
    have : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
    rw [this, hp8]
    rfl
  rw [hmod]
  decide

private lemma quadChar_ne_one {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    quadChar p ≠ 1 := by
  intro h
  have hp2 : p ≠ 2 := by omega
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
    intro hd
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega)
  have hu : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hcop
  have h1 : quadChar p (2 : ZMod p) = 1 := by
    rw [h, MulChar.one_apply hu]
  have h2 : quadChar p (2 : ZMod p) = (-1 : ℂ) := by
    simpa [legendreSym_two_of_mod_eight_eq_three hp8] using quadChar_apply_nat p 2
  rw [h2] at h1
  norm_num at h1

private lemma quadChar_isPrimitive {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    (quadChar p).IsPrimitive := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd _ (quadChar p).conductor_dvd_level with h1 | hp'
  · exfalso
    exact quadChar_ne_one hp8 ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := quadChar p)).mpr h1)
  · exact hp'

private lemma legendreSym_neg_prime_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 3) (hq2 : q ≠ 2) :
    legendreSym q (-(p : ℤ)) = legendreSym p (q : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hq_odd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq2
  rw [show (-(p : ℤ)) = (-1 : ℤ) * (p : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hq2,
    legendreSym.quadratic_reciprocity' hp2 hq2]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with hq1 | hq3
  · have hχ : ZMod.χ₄ (q : ZMod 4) = 1 := by
      have : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
      rw [this, hq1]; decide
    have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
      rw [mul_comm, pow_mul, ZMod.neg_one_pow_div_two_of_one_mod_four hq1, one_pow]
    rw [hχ, hpow, one_mul, one_mul]
  · have hχ : ZMod.χ₄ (q : ZMod 4) = -1 := by
      have : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
      rw [this, hq3]; decide
    have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = -1 := by
      rw [pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four hp4,
        ZMod.neg_one_pow_div_two_of_three_mod_four hq3]
    rw [hχ, hpow]
    ring

private lemma quadChar_re_prime {p q : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3)
    (hq : q.Prime) (hqp : q ≠ p) :
    (if q ∈ SpSet p then (1 : ℝ) else 0) = (1 + (quadChar p (q : ZMod p)).re) / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hval : (quadChar p (q : ZMod p)).re = (legendreSym p (q : ℤ) : ℝ) := by
    rw [quadChar_apply_nat]
    simp
  rw [hval]
  by_cases hq2 : q = 2
  · subst hq2
    have hnot : (2 : ℕ) ∉ SpSet p := by
      rintro ⟨_, h2, _, _⟩
      exact h2 rfl
    rw [ite_eq_right hnot]
    have h2 : legendreSym p ((2 : ℕ) : ℤ) = -1 := by
      simpa using legendreSym_two_of_mod_eight_eq_three hp8
    rw [h2]
    norm_num
  · have hleg : legendreSym q (-(p : ℤ)) = legendreSym p (q : ℤ) :=
      legendreSym_neg_prime_eq (by omega) hq2
    have hqne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd : p ∣ q := by
        have h' : (q : ZMod p) = 0 := by simpa using hz
        exact (ZMod.natCast_eq_zero_iff q p).mp h'
      rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | hpeq
      · exact (Fact.out : p.Prime).ne_one h1
      · exact hqp hpeq.symm
    have hdich : legendreSym p (q : ℤ) = 1 ∨ legendreSym p (q : ℤ) = -1 := by
      rcases legendreSym.eq_one_or_neg_one p hqne0 with h | h
      · left; exact h
      · right; exact h
    rcases hdich with h1 | hm1
    · have hmem : q ∈ SpSet p := ⟨hq, hq2, hqp, by rw [hleg, h1]⟩
      rw [ite_eq_left hmem, h1]
      norm_num
    · have hnot : q ∉ SpSet p := by
        rintro ⟨_, _, _, h⟩
        rw [hleg, hm1] at h
        norm_num at h
      rw [ite_eq_right hnot, hm1]
      norm_num

private lemma indicator_SpSet_le {p q : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) (hq : q.Prime) :
    (if q ∈ SpSet p then (1 : ℝ) else 0) ≤ (1 + (quadChar p (q : ZMod p)).re) / 2 := by
  by_cases hqp : q = p
  · subst hqp
    have hnot : q ∉ SpSet q := by rintro ⟨_, _, hne, _⟩; exact hne rfl
    rw [ite_eq_right hnot, quadChar_apply_nat]
    have h0 : legendreSym q (q : ℤ) = 0 := (legendreSym.eq_zero_iff q (q : ℤ)).mpr (by simp)
    rw [h0]
    norm_num
  · exact le_of_eq (quadChar_re_prime hp8 hq hqp)

private lemma indicator_SpSet_inter_le {p₁ p₂ q : ℕ} [Fact p₁.Prime] [Fact p₂.Prime]
    (hp₁8 : p₁ % 8 = 3) (hp₂8 : p₂ % 8 = 3) (hq : q.Prime) :
    (if q ∈ SpSet p₁ ∩ SpSet p₂ then (1 : ℝ) else 0) ≤
      (1 + (quadChar p₁ (q : ZMod p₁)).re + (quadChar p₂ (q : ZMod p₂)).re +
        (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re) / 4 := by
  have him₁ : (quadChar p₁ (q : ZMod p₁)).im = 0 :=
    quadratic_character_im (quadChar_sq_eq_one p₁) _
  have him₂ : (quadChar p₂ (q : ZMod p₂)).im = 0 :=
    quadratic_character_im (quadChar_sq_eq_one p₂) _
  have hprod : (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re =
      (quadChar p₁ (q : ZMod p₁)).re * (quadChar p₂ (q : ZMod p₂)).re := by
    rw [productCharacter_apply, Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
  rw [hprod]
  have h1 : 0 ≤ (1 + (quadChar p₁ (q : ZMod p₁)).re) / 2 := by
    have hb : |(quadChar p₁ (q : ZMod p₁)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((quadChar p₁).norm_le_one _)
    have := abs_le.mp hb
    linarith
  have h2 : 0 ≤ (1 + (quadChar p₂ (q : ZMod p₂)).re) / 2 := by
    have hb : |(quadChar p₂ (q : ZMod p₂)).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((quadChar p₂).norm_le_one _)
    have := abs_le.mp hb
    linarith
  have hmul :
      ((1 + (quadChar p₁ (q : ZMod p₁)).re) / 2) * ((1 + (quadChar p₂ (q : ZMod p₂)).re) / 2) =
      (1 + (quadChar p₁ (q : ZMod p₁)).re + (quadChar p₂ (q : ZMod p₂)).re +
        (quadChar p₁ (q : ZMod p₁)).re * (quadChar p₂ (q : ZMod p₂)).re) / 4 := by ring
  rw [← hmul]
  by_cases hmem : q ∈ SpSet p₁ ∩ SpSet p₂
  · rw [ite_eq_left hmem]
    have hle1 : (1 : ℝ) ≤ (1 + (quadChar p₁ (q : ZMod p₁)).re) / 2 := by
      have := indicator_SpSet_le hp₁8 hq
      rwa [ite_eq_left hmem.1] at this
    have hle2 : (1 : ℝ) ≤ (1 + (quadChar p₂ (q : ZMod p₂)).re) / 2 := by
      have := indicator_SpSet_le hp₂8 hq
      rwa [ite_eq_left hmem.2] at this
    nlinarith
  · rw [ite_eq_right hmem]
    exact mul_nonneg h1 h2

end QuadChar

/-! ### Section 2: Prime sum estimates from `siegelWalfisz` -/

section PrimeSumBounds

/-- Real-valued prime Chebyshev sum weighted by a Dirichlet character. -/
private noncomputable def thetaChar {d : ℕ} (χ : DirichletCharacter ℂ d) (x : ℝ) : ℝ :=
  ∑ q ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (χ (q : ZMod d)).re * Real.log q

private lemma primeCharacterError_eventually_bound {d : ℕ} (hd : 0 < d)
    (χ : DirichletCharacter ℂ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ‖primeCharacterError x χ‖ ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨M + 1, by linarith, ?_⟩
  have hcond_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hd
  have hcond_le : χ.conductor ≤ d := Nat.le_of_dvd hd χ.conductor_dvd_level
  have hev_log : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ (4 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using eventually_log_rpow_le_rpow (4 : ℝ) (by norm_num : (0 : ℝ) < 1)
  have hev_d : ∀ᶠ x : ℝ in atTop, (d : ℝ) ≤ Real.log x := by
    filter_upwards [eventually_ge_atTop (Real.exp d)] with x hx
    rw [← Real.log_exp (d : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hev_c : ∀ᶠ x : ℝ in atTop,
      (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log d ≤ x / (Real.log x) ^ 2 := by
    filter_upwards [eventually_ge_atTop (max 2 (Real.exp (Real.log d / Real.log 2 + 1))),
      hev_log] with x hx hlog4
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hxpos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnatlog : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := by
      by_cases hfl : ⌊x⌋₊ = 0
      · simp [hfl]; positivity
      · have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
          calc (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊)
              = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by norm_cast
            _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl
            _ ≤ x := Nat.floor_le hxpos.le
        have h1 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow
        exact (le_div_iff₀ hlog2_pos).mpr h1
    have hd_nonneg : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    have hbig : Real.log d / Real.log 2 ≤ Real.log x := by
      have h1 : Real.log d / Real.log 2 + 1 ≤ Real.log x := by
        rw [← Real.log_exp (Real.log d / Real.log 2 + 1)]
        exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
      linarith
    have hpow4 : (Real.log x) ^ 4 ≤ x := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hlog4
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log d * (Real.log x) ^ 2
        ≤ (Real.log x / Real.log 2) * Real.log d * (Real.log x) ^ 2 := by gcongr
      _ = (Real.log d / Real.log 2) * (Real.log x) ^ 3 := by ring
      _ ≤ Real.log x * (Real.log x) ^ 3 := by gcongr
      _ = (Real.log x) ^ 4 := by ring
      _ ≤ x := hpow4
  filter_upwards [eventually_ge_atTop (max x₀ 2), hev_d, hev_c] with x hx hd_le hc
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcond_log : (χ.conductor : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (Nat.cast_le.mpr hcond_le).trans hd_le
  have hprim := hSW x hx0 χ.conductor hcond_pos hcond_log χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive
  have hrpow : (Real.log x) ^ (-(2 : ℝ)) = ((Real.log x) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow, ← div_eq_mul_inv] at hprim
  have hle := primeCharacterError_le_primitive x hd χ
  calc ‖primeCharacterError x χ‖
      ≤ ‖primeCharacterError x χ.primitiveCharacter‖ + (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log d := hle
    _ ≤ M * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add hprim hc
    _ = (M + 1) * x / (Real.log x) ^ 2 := by ring

private lemma eventually_two_sqrt_mul_log_le :
    ∀ᶠ x : ℝ in atTop, 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := by
  have hev := eventually_log_rpow_le_rpow (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [eventually_ge_atTop (16 : ℝ), hev] with x hx hlog
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have h2le : (2 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have : (2 : ℝ) ^ (4 : ℝ) ≤ x := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hpow3 : (Real.log x) ^ 3 ≤ x ^ (1 / 4 : ℝ) := by
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hlog
  rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc 2 * Real.sqrt x * Real.log x * (Real.log x) ^ 2
      = 2 * Real.sqrt x * (Real.log x) ^ 3 := by ring
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : 2 * x ^ (1 / 2 : ℝ) ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
        exact mul_le_mul h1 hpow3 (by positivity) (by positivity)
    _ = x := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num

private lemma theta_sub_self_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hE⟩ := primeCharacterError_eventually_bound (d := 1) one_pos (1 : DirichletCharacter ℂ 1)
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hE, eventually_two_sqrt_mul_log_le] with x hx hEx hsq
  have hpsi : primeCharacterPrefix x (1 : DirichletCharacter ℂ 1) = (Chebyshev.psi x : ℂ) := by
    unfold primeCharacterPrefix Chebyshev.psi
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  have herr : |Chebyshev.psi x - x| ≤ C * x / (Real.log x) ^ 2 := by
    have : ‖primeCharacterError x (1 : DirichletCharacter ℂ 1)‖ = |Chebyshev.psi x - x| := by
      rw [primeCharacterError, ite_eq_left rfl, hpsi, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    linarith
  have hdiff := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)
  calc |Chebyshev.theta x - x|
      = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by ring_nf
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
    _ ≤ C * x / (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x := add_le_add herr hdiff
    _ ≤ C * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add le_rfl hsq
    _ = (C + 1) * x / (Real.log x) ^ 2 := by ring

private lemma abs_re_prefix_sub_thetaChar_le {d : ℕ} (χ : DirichletCharacter ℂ d)
    {x : ℝ} (hx : 1 ≤ x) :
    |(primeCharacterPrefix x χ).re - thetaChar χ x| ≤ 2 * Real.sqrt x * Real.log x := by
  have hre : (primeCharacterPrefix x χ).re =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n := by
    unfold primeCharacterPrefix
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp
  have htheta : thetaChar χ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
        (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n := by
    unfold thetaChar
    apply Finset.sum_congr rfl
    intro q hq
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
  have hsplit : (primeCharacterPrefix x χ).re - thetaChar χ x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n := by
    rw [hre, htheta, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
    ring
  have hpsi_sub : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    have h1 : Chebyshev.theta x =
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
      unfold Chebyshev.theta
      apply Finset.sum_congr rfl
      intro q hq
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
    unfold Chebyshev.psi
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
    ring
  rw [hsplit]
  calc |∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
          (χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n|
      ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
          |(χ (n : ZMod d)).re * ArithmeticFunction.vonMangoldt n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
          ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n _
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))
    _ = Chebyshev.psi x - Chebyshev.theta x := hpsi_sub.symm
    _ ≤ |Chebyshev.psi x - Chebyshev.theta x| := le_abs_self _
    _ ≤ 2 * Real.sqrt x * Real.log x := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx

private lemma thetaChar_bound {d : ℕ} (hd : 0 < d) {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |thetaChar χ x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hE⟩ := primeCharacterError_eventually_bound hd χ
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hE, eventually_two_sqrt_mul_log_le] with x hx hEx hsq
  have h1 : |(primeCharacterPrefix x χ).re| ≤ C * x / (Real.log x) ^ 2 := by
    have : primeCharacterError x χ = primeCharacterPrefix x χ := by
      simp [primeCharacterError, hχ]
    rw [this] at hEx
    exact (Complex.abs_re_le_norm _).trans hEx
  have h2 := abs_re_prefix_sub_thetaChar_le χ (by linarith : 1 ≤ x)
  calc |thetaChar χ x|
      = |(primeCharacterPrefix x χ).re - ((primeCharacterPrefix x χ).re - thetaChar χ x)| := by
          ring_nf
    _ ≤ |(primeCharacterPrefix x χ).re| + |(primeCharacterPrefix x χ).re - thetaChar χ x| :=
          abs_sub _ _
    _ ≤ C * x / (Real.log x) ^ 2 + 2 * Real.sqrt x * Real.log x := add_le_add h1 h2
    _ ≤ C * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := add_le_add le_rfl hsq
    _ = (C + 1) * x / (Real.log x) ^ 2 := by ring

end PrimeSumBounds

/-! ### Section 3: Abel summation for prime harmonic sums and character-twisted harmonic sums -/

section AbelHarmonic

/-- The Abel weight function `t ↦ (t * log t)⁻¹`. -/
private noncomputable def invMulLog (t : ℝ) : ℝ :=
  (t * Real.log t)⁻¹

private lemma hasDerivAt_invMulLog {t : ℝ} (ht : 1 < t) :
    HasDerivAt invMulLog (-(Real.log t + 1) / (t * Real.log t) ^ 2) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht
  have hprod_ne : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog_pos.ne'
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
    have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)
    convert h using 1
    field_simp
  exact h1.inv hprod_ne

private lemma deriv_invMulLog {t : ℝ} (ht : 1 < t) :
    deriv invMulLog t = -(Real.log t + 1) / (t * Real.log t) ^ 2 :=
  (hasDerivAt_invMulLog ht).deriv

private lemma continuousOn_deriv_invMulLog {a : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv invMulLog) (Set.Ici a) := by
  have hcont : ContinuousOn (fun t : ℝ => -(Real.log t + 1) / (t * Real.log t) ^ 2) (Set.Ici a) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((Real.continuousOn_log.mono fun t ht => by
        have : a ≤ t := ht; exact ne_of_gt (by linarith)).add continuousOn_const).neg
    · exact (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => by
        have : a ≤ t := ht; exact ne_of_gt (by linarith))).pow 2
    · intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le ha ht
      exact pow_ne_zero 2 (mul_ne_zero (by linarith) (Real.log_pos ht1).ne')
  exact hcont.congr fun t ht => deriv_invMulLog (lt_of_lt_of_le ha ht)

private lemma abs_deriv_invMulLog_le {t : ℝ} (ht : 3 ≤ t) :
    |deriv invMulLog t| ≤ 2 / (t ^ 2 * Real.log t) := by
  have ht1 : 1 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    have he : Real.exp 1 ≤ t := (Real.exp_one_lt_d9.le).trans (by linarith)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hlog0 : 0 < Real.log t := by linarith
  have ht0 : 0 < t := by linarith
  rw [deriv_invMulLog ht1, abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.log t + 1),
    abs_of_pos (sq_pos_of_pos (mul_pos ht0 hlog0))]
  rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos ht0 hlog0)) (mul_pos (sq_pos_of_pos ht0) hlog0)]
  nlinarith [sq_pos_of_pos ht0]

private lemma integral_inv_mul_log_cube {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (t * (Real.log t) ^ 3)⁻¹ =
      (2 * (Real.log a) ^ 2)⁻¹ - (2 * (Real.log b) ^ 2)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -(2 * (Real.log x) ^ 2)⁻¹) ((t * (Real.log t) ^ 3)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun x : ℝ => 2 * (Real.log x) ^ 2) (4 * Real.log t * t⁻¹) t := by
      have hsq := (Real.hasDerivAt_log ht0).pow 2
      convert hsq.const_mul 2 using 1
      ring
    have h2 := (h1.inv (by positivity : 2 * (Real.log t) ^ 2 ≠ 0)).neg
    convert h2 using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 3)⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.inv₀ ?_ ?_
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
        ne_of_gt (by linarith [ht.1])).pow 3)
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      exact mul_ne_zero (by linarith) (pow_ne_zero 3 (Real.log_pos ht1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

private lemma integrableOn_inv_mul_log_cube {a : ℝ} (ha : 2 ≤ a) :
    IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 3)⁻¹) (Set.Ioi a) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((2 * (Real.log a) ^ 2)⁻¹) a ?_
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop) ?_
  · intro b
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 3)⁻¹) (Set.Icc a b) := by
        refine ContinuousOn.inv₀ ?_ ?_
        · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
            ne_of_gt (by linarith [ht.1])).pow 3)
        · intro t ht
          have ht1 : 1 < t := by linarith [ht.1]
          exact mul_ne_zero (by linarith) (pow_ne_zero 3 (Real.log_pos ht1).ne')
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · simp only [id_eq]
      rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hab)]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop a] with b hab
    simp only [id_eq]
    have hnn : ∀ t ∈ Set.Ioc a b, 0 ≤ (t * (Real.log t) ^ 3)⁻¹ := by
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hlog0 : 0 < Real.log t := Real.log_pos ht1
      positivity
    rw [intervalIntegral.integral_of_le hab]
    calc ∫ t in Set.Ioc a b, ‖(t * (Real.log t) ^ 3)⁻¹‖
        = ∫ t in Set.Ioc a b, (t * (Real.log t) ^ 3)⁻¹ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [Real.norm_of_nonneg (hnn t ht)]
      _ = ∫ t in a..b, (t * (Real.log t) ^ 3)⁻¹ := (intervalIntegral.integral_of_le hab).symm
      _ = (2 * (Real.log a) ^ 2)⁻¹ - (2 * (Real.log b) ^ 2)⁻¹ :=
          integral_inv_mul_log_cube ha hab
      _ ≤ (2 * (Real.log a) ^ 2)⁻¹ := by
          have hb1 : 1 < b := by linarith
          have hlogb : 0 < Real.log b := Real.log_pos hb1
          have : 0 ≤ (2 * (Real.log b) ^ 2)⁻¹ := by positivity
          linarith

private lemma integral_deriv_invMulLog_mul_self {b : ℝ} (hb : 2 ≤ b) :
    -(∫ t in Set.Ioc (2 : ℝ) b, deriv invMulLog t * t) =
      Real.log (Real.log b) - Real.log (Real.log 2) - (Real.log b)⁻¹ + (Real.log 2)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b,
      HasDerivAt (fun x : ℝ => Real.log (Real.log x) - (Real.log x)⁻¹) (-(deriv invMulLog t * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have h1 := (Real.hasDerivAt_log ht0).log hlog_pos.ne'
    have h2 := (Real.hasDerivAt_log ht0).inv hlog_pos.ne'
    convert h1.sub h2 using 1
    rw [deriv_invMulLog ht1]
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => -(deriv invMulLog t * t)) (Set.uIcc (2 : ℝ) b) := by
    rw [Set.uIcc_of_le hb]
    exact (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
      (Set.Icc_subset_Ici_self)).mul continuousOn_id).neg
  rw [← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- Harmonic sum of primes up to `X` satisfies `∑_{q ≤ X} 1/q = log(log X) + O(1)`. -/
private lemma harmonic_primes_asymp :
    ∃ C : ℝ, ∀ᶠ X : ℝ in atTop,
      |(∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) - Real.log (Real.log X)| ≤ C := by
  obtain ⟨K, hK, htheta⟩ := theta_sub_self_bound
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp htheta
  let T : ℝ := max T₀ 3
  have hT2 : 2 ≤ T := le_trans (by norm_num) (le_max_right T₀ 3)
  have hT3 : 3 ≤ T := le_max_right T₀ 3
  have hTT₀ : T₀ ≤ T := le_max_left T₀ 3
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hsum_fc : ∀ X : ℝ,
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, invMulLog k * c k =
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ := by
    intro X
    rw [Finset.sum_filter]
    have h0 : (0 : ℕ) ∈ Finset.Icc 0 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : invMulLog (0 : ℕ) * c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := rfl
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [c, ite_eq_left hk, invMulLog]
      have hklog : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
      field_simp
    · simp [c, ite_eq_right hk]
  let I₀ : ℝ := ∫ t in Set.Ioc (2 : ℝ) T, |deriv invMulLog t * (Chebyshev.theta t - t)|
  let C : ℝ := |Real.log (Real.log 2)| + (Real.log 2)⁻¹ + 1 + 2 + I₀ +
    2 * K * (2 * (Real.log T) ^ 2)⁻¹
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max T (Real.exp (K + 1)))] with X hX
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX2 : 2 ≤ X := hT2.trans hXT
  have hXpos : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    have : K + 1 ≤ Real.log X := by
      rw [← Real.log_exp (K + 1)]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hAbel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) X
    (fun t ht => (hasDerivAt_invMulLog (by linarith [ht.1])).differentiableAt)
    (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
      Set.Icc_subset_Ici_self).integrableOn_Icc)
  rw [hsum_fc X, hsum_c X] at hAbel
  simp_rw [hsum_c] at hAbel
  have hint_t : IntegrableOn (fun t : ℝ => deriv invMulLog t * t) (Set.Ioc 2 X) := by
    have hc : ContinuousOn (fun t : ℝ => deriv invMulLog t * t) (Set.Icc 2 X) :=
      ((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
        Set.Icc_subset_Ici_self).mul continuousOn_id
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_theta : IntegrableOn (fun t : ℝ => deriv invMulLog t * Chebyshev.theta t) (Set.Ioc 2 X) := by
    have h := integrableOn_mul_sum_Icc c (b := X) (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
        Set.Icc_subset_Ici_self).integrableOn_Icc)
    simpa only [hsum_c] using h.mono_set Set.Ioc_subset_Icc_self
  have hint_err : IntegrableOn (fun t : ℝ => deriv invMulLog t * (Chebyshev.theta t - t)) (Set.Ioc 2 X) := by
    convert hint_theta.sub hint_t using 1
    ext t
    simp only [Pi.sub_apply]
    ring
  have hsplit_int :
      ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * Chebyshev.theta t =
        (∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * t) +
        (∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)) := by
    rw [← integral_add hint_t hint_err]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  rw [hsplit_int] at hAbel
  have hmain := integral_deriv_invMulLog_mul_self hX2
  have hrewrite :
      (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) - Real.log (Real.log X) =
        invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹ + (Real.log 2)⁻¹ -
          ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t) := by
    linarith
  rw [hrewrite]
  -- Bound the boundary term `invMulLog X * theta X`
  have hbdry : |invMulLog X * Chebyshev.theta X| ≤ 2 := by
    have hnn : 0 ≤ invMulLog X * Chebyshev.theta X := by
      unfold invMulLog
      exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hXpos.le hlogX_pos.le)) (Chebyshev.theta_nonneg X)
    rw [abs_of_nonneg hnn]
    unfold invMulLog
    have hth : Chebyshev.theta X ≤ Real.log 4 * X := Chebyshev.theta_le_log4_mul_x hXpos.le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
        rw [← Real.exp_nat_mul] at this
        norm_num at this
        exact this
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    calc (X * Real.log X)⁻¹ * Chebyshev.theta X
        ≤ (X * Real.log X)⁻¹ * (Real.log 4 * X) := by gcongr
      _ = Real.log 4 / Real.log X := by field_simp
      _ ≤ 2 / 1 := div_le_div₀ (by norm_num) hlog4 zero_lt_one hlogX
      _ = 2 := by norm_num
  -- Bound the error integral on (2, X] = (2, T] ∪ (T, X]
  have hint_err_1 : IntegrableOn (fun t : ℝ => deriv invMulLog t * (Chebyshev.theta t - t)) (Set.Ioc 2 T) :=
    hint_err.mono_set (Set.Ioc_subset_Ioc_right hXT)
  have hint_err_2 : IntegrableOn (fun t : ℝ => deriv invMulLog t * (Chebyshev.theta t - t)) (Set.Ioc T X) :=
    hint_err.mono_set (Set.Ioc_subset_Ioc_left hT2)
  have hunion : Set.Ioc (2 : ℝ) X = Set.Ioc 2 T ∪ Set.Ioc T X := (Set.Ioc_union_Ioc_eq_Ioc hT2 hXT).symm
  have hdisj : Disjoint (Set.Ioc (2 : ℝ) T) (Set.Ioc T X) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have herr_split :
      ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t) =
        (∫ t in Set.Ioc (2 : ℝ) T, deriv invMulLog t * (Chebyshev.theta t - t)) +
        (∫ t in Set.Ioc T X, deriv invMulLog t * (Chebyshev.theta t - t)) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_err_1 hint_err_2]
  have herr_1_le : |∫ t in Set.Ioc (2 : ℝ) T, deriv invMulLog t * (Chebyshev.theta t - t)| ≤ I₀ := by
    simpa only [I₀, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (f := fun t => deriv invMulLog t * (Chebyshev.theta t - t))
  have herr_2_le :
      |∫ t in Set.Ioc T X, deriv invMulLog t * (Chebyshev.theta t - t)| ≤
        2 * K * (2 * (Real.log T) ^ 2)⁻¹ := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * K * (t * (Real.log t) ^ 3)⁻¹) (Set.Ioc T X) :=
      ((integrableOn_inv_mul_log_cube hT2).mono_set Set.Ioc_subset_Ioi_self).const_mul (2 * K)
    calc |∫ t in Set.Ioc T X, deriv invMulLog t * (Chebyshev.theta t - t)|
        ≤ ∫ t in Set.Ioc T X, |deriv invMulLog t * (Chebyshev.theta t - t)| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun t => deriv invMulLog t * (Chebyshev.theta t - t))
      _ ≤ ∫ t in Set.Ioc T X, 2 * K * (t * (Real.log t) ^ 3)⁻¹ := by
          refine setIntegral_mono_on hint_err_2.norm hdom measurableSet_Ioc fun t ht => ?_
          have htT : T ≤ t := ht.1.le
          have ht3 : 3 ≤ t := hT3.trans htT
          have ht0 : 0 < t := by linarith
          have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
          rw [abs_mul]
          calc |deriv invMulLog t| * |Chebyshev.theta t - t|
              ≤ (2 / (t ^ 2 * Real.log t)) * (K * t / (Real.log t) ^ 2) :=
                mul_le_mul (abs_deriv_invMulLog_le ht3) (hT₀ t (hTT₀.trans htT))
                  (abs_nonneg _) (by positivity)
            _ = 2 * K * (t * (Real.log t) ^ 3)⁻¹ := by field_simp
      _ = 2 * K * ∫ t in T..X, (t * (Real.log t) ^ 3)⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hXT]
      _ = 2 * K * ((2 * (Real.log T) ^ 2)⁻¹ - (2 * (Real.log X) ^ 2)⁻¹) := by
          rw [integral_inv_mul_log_cube hT2 hXT]
      _ ≤ 2 * K * (2 * (Real.log T) ^ 2)⁻¹ := by
          have : 0 ≤ (2 * (Real.log X) ^ 2)⁻¹ := by positivity
          nlinarith
  have hinvX : |(Real.log X)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hlogX_pos)]
    exact inv_le_one_of_one_le₀ hlogX
  have hinv2 : |(Real.log 2)⁻¹| = (Real.log 2)⁻¹ :=
    abs_of_pos (inv_pos.mpr (Real.log_pos (by norm_num)))
  have herr_tot :
      |∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)| ≤
        I₀ + 2 * K * (2 * (Real.log T) ^ 2)⁻¹ := by
    rw [herr_split]
    exact (abs_add_le _ _).trans (add_le_add herr_1_le herr_2_le)
  have htri :
      |invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹ + (Real.log 2)⁻¹ -
          ∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)| ≤
        |invMulLog X * Chebyshev.theta X| + |Real.log (Real.log 2)| + |(Real.log X)⁻¹| +
          |(Real.log 2)⁻¹| +
          |∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t)| := by
    have h1 := abs_sub (invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹ + (Real.log 2)⁻¹)
      (∫ t in Set.Ioc (2 : ℝ) X, deriv invMulLog t * (Chebyshev.theta t - t))
    have h2 := abs_add_le (invMulLog X * Chebyshev.theta X - Real.log (Real.log 2) - (Real.log X)⁻¹) (Real.log 2)⁻¹
    have h3 := abs_sub (invMulLog X * Chebyshev.theta X - Real.log (Real.log 2)) (Real.log X)⁻¹
    have h4 := abs_sub (invMulLog X * Chebyshev.theta X) (Real.log (Real.log 2))
    linarith
  dsimp only [C]
  linarith

/-- For any non-trivial Dirichlet character `χ` mod `d > 0`, the twisted prime harmonic sum
`∑_{q ≤ X} (χ q).re / q` converges to a finite real limit as `X → ∞`. -/
private lemma harmonic_char_tendsto {d : ℕ} (hd : 0 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ ≠ 1) :
    ∃ L : ℝ, Tendsto
      (fun X : ℝ => ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (χ (q : ZMod d)).re * (q : ℝ)⁻¹)
      atTop (𝓝 L) := by
  obtain ⟨K, hK, htheta⟩ := thetaChar_bound hd hχ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp htheta
  let T : ℝ := max T₀ 3
  have hT2 : 2 ≤ T := le_trans (by norm_num) (le_max_right T₀ 3)
  have hT3 : 3 ≤ T := le_max_right T₀ 3
  have hTT₀ : T₀ ≤ T := le_max_left T₀ 3
  let c : ℕ → ℝ := fun k => if k.Prime then (χ (k : ZMod d)).re * Real.log k else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = thetaChar χ t := by
    intro t
    unfold thetaChar
    rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
  have hsum_fc : ∀ X : ℝ,
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, invMulLog k * c k =
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (χ (q : ZMod d)).re * (q : ℝ)⁻¹ := by
    intro X
    rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : invMulLog (0 : ℕ) * c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊X⌋₊ = Finset.Icc 1 ⌊X⌋₊ := rfl
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [c, ite_eq_left hk, invMulLog]
      have hklog : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne_zero
      field_simp
    · simp [c, ite_eq_right hk]
  -- Integrability of `deriv invMulLog t * thetaChar χ t` on `Ioi 2`
  have hint_loc : ∀ b : ℝ, 2 ≤ b →
      IntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ioc 2 b) := by
    intro b _
    have h := integrableOn_mul_sum_Icc c (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
        Set.Icc_subset_Ici_self).integrableOn_Icc (b := b))
    simpa only [hsum_c] using h.mono_set Set.Ioc_subset_Icc_self
  have hint_tail : IntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ioi T) := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * K * (t * (Real.log t) ^ 3)⁻¹) (Set.Ioi T) :=
      (integrableOn_inv_mul_log_cube hT2).const_mul (2 * K)
    have hmeas : AEStronglyMeasurable (fun t : ℝ => deriv invMulLog t * thetaChar χ t)
        (volume.restrict (Set.Ioi T)) := by
      have hloc := locallyIntegrableOn_mul_sum_Icc c (m := 0) (by linarith : (0 : ℝ) ≤ T)
        ((continuousOn_deriv_invMulLog (by linarith : (1 : ℝ) < T)).locallyIntegrableOn
          measurableSet_Ici)
      have hloc' : LocallyIntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ici T) := by
        simpa only [hsum_c] using hloc
      exact (hloc'.aestronglyMeasurable).mono_set Set.Ioi_subset_Ici_self
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htT : T ≤ t := le_of_lt ht
    have ht3 : 3 ≤ t := hT3.trans htT
    have ht0 : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    calc |deriv invMulLog t| * |thetaChar χ t|
        ≤ (2 / (t ^ 2 * Real.log t)) * (K * t / (Real.log t) ^ 2) :=
          mul_le_mul (abs_deriv_invMulLog_le ht3) (hT₀ t (hTT₀.trans htT))
            (abs_nonneg _) (by positivity)
      _ = 2 * K * (t * (Real.log t) ^ 3)⁻¹ := by field_simp
  have hint_all : IntegrableOn (fun t : ℝ => deriv invMulLog t * thetaChar χ t) (Set.Ioi 2) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT2]
    exact (hint_loc T hT2).union hint_tail
  refine ⟨-(∫ t in Set.Ioi (2 : ℝ), deriv invMulLog t * thetaChar χ t), ?_⟩
  have hbdry_tendsto : Tendsto (fun X : ℝ => invMulLog X * thetaChar χ X) atTop (𝓝 0) := by
    have hlim : Tendsto (fun X : ℝ => K / (Real.log X) ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (show 3 ≠ 0 by norm_num)).comp Real.tendsto_log_atTop)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop T] with X hXT
    have hX3 : 3 ≤ X := hT3.trans hXT
    have hX0 : 0 < X := by linarith
    have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, abs_mul]
    unfold invMulLog
    rw [abs_of_pos (inv_pos.mpr (mul_pos hX0 hlogX))]
    calc (X * Real.log X)⁻¹ * |thetaChar χ X|
        ≤ (X * Real.log X)⁻¹ * (K * X / (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_left (hT₀ X (hTT₀.trans hXT)) (by positivity)
      _ = K / (Real.log X) ^ 3 := by field_simp
  have hint_tendsto :
      Tendsto (fun X : ℝ => ∫ t in (2 : ℝ)..X, deriv invMulLog t * thetaChar χ t)
        atTop (𝓝 (∫ t in Set.Ioi (2 : ℝ), deriv invMulLog t * thetaChar χ t)) :=
    intervalIntegral_tendsto_integral_Ioi 2 hint_all tendsto_id
  have hsub := hbdry_tendsto.sub hint_tendsto
  rw [zero_sub] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX2
  have hAbel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) X
    (fun t ht => (hasDerivAt_invMulLog (by linarith [ht.1])).differentiableAt)
    (((continuousOn_deriv_invMulLog (by norm_num : (1 : ℝ) < 2)).mono
      Set.Icc_subset_Ici_self).integrableOn_Icc)
  rw [hsum_fc X, hsum_c X] at hAbel
  simp_rw [hsum_c] at hAbel
  rw [intervalIntegral.integral_of_le hX2, hAbel]

end AbelHarmonic

/-! ### Exported Theorems 1 & 2: Harmonic Sum Upper Bounds -/

/-- Upper bound `(1/2) log(log X) + C` on the harmonic sum of `SpSet p`. -/
theorem harmonic_SpSet_upper {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (_hp11 : 11 ≤ p) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log X) + C := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C₀, hC₀⟩ := harmonic_primes_asymp
  obtain ⟨L, hL⟩ := harmonic_char_tendsto hp.pos (quadChar_ne_one hp8)
  have hL_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹ ≤
        L + 1 := by
    filter_upwards [hL.eventually (gt_mem_nhds (by linarith : L < L + 1))] with X hX
    exact hX.le
  refine ⟨(C₀ + L + 1) / 2, ?_⟩
  filter_upwards [hC₀, hL_bdd] with X hX0 hXL
  have h1 : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
      (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) := by
    have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p) =
        ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter (· ∈ SpSet p) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
    rw [hsub, Finset.sum_filter, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqpos : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    calc (if q ∈ SpSet p then (q : ℝ)⁻¹ else 0)
        = (if q ∈ SpSet p then (1 : ℝ) else 0) * (q : ℝ)⁻¹ := by split_ifs <;> simp
      _ ≤ ((1 + (quadChar p (q : ZMod p)).re) / 2) * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (indicator_SpSet_le hp8 hqp) hqpos
      _ = (1 / 2 : ℝ) * ((q : ℝ)⁻¹ + (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) := by ring
  have h0' : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      Real.log (Real.log X) + C₀ := by
    linarith [(abs_le.mp hX0).2]
  exact h1.trans (by linarith)

/-- Upper bound `(1/4) log(log X) + C` on the harmonic sum of `SpSet p₁ ∩ SpSet p₂` for `p₁ ≠ p₂`. -/
theorem harmonic_SpSet_inter_upper {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₁8 : p₁ % 8 = 3) (_hp₁11 : 11 ≤ p₁)
    (hp₂ : p₂.Prime) (hp₂8 : p₂ % 8 = 3) (_hp₂11 : 11 ≤ p₂)
    (hne : p₁ ≠ p₂) :
    ∃ C : ℝ, ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p₁ ∩ SpSet p₂), (q : ℝ)⁻¹ ≤
        (1 / 4 : ℝ) * Real.log (Real.log X) + C := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  obtain ⟨C₀, hC₀⟩ := harmonic_primes_asymp
  obtain ⟨L₁, hL₁⟩ := harmonic_char_tendsto hp₁.pos (quadChar_ne_one hp₁8)
  obtain ⟨L₂, hL₂⟩ := harmonic_char_tendsto hp₂.pos (quadChar_ne_one hp₂8)
  have hprod_ne : productCharacter (quadChar p₁) (quadChar p₂) ≠ 1 :=
    productCharacter_ne_one_of_levels_ne (quadChar_isPrimitive hp₁8) (quadChar_isPrimitive hp₂8)
      (quadChar_sq_eq_one p₂) hne
  obtain ⟨L₁₂, hL₁₂⟩ := harmonic_char_tendsto (Nat.mul_pos hp₁.pos hp₂.pos) hprod_ne
  have hL₁_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (quadChar p₁ (q : ZMod p₁)).re * (q : ℝ)⁻¹ ≤ L₁ + 1 :=
    hL₁.eventually (gt_mem_nhds (by linarith : L₁ < L₁ + 1)) |>.mono fun _ h => h.le
  have hL₂_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (quadChar p₂ (q : ZMod p₂)).re * (q : ℝ)⁻¹ ≤ L₂ + 1 :=
    hL₂.eventually (gt_mem_nhds (by linarith : L₂ < L₂ + 1)) |>.mono fun _ h => h.le
  have hL₁₂_bdd : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re * (q : ℝ)⁻¹ ≤
        L₁₂ + 1 :=
    hL₁₂.eventually (gt_mem_nhds (by linarith : L₁₂ < L₁₂ + 1)) |>.mono fun _ h => h.le
  refine ⟨(C₀ + L₁ + L₂ + L₁₂ + 3) / 4, ?_⟩
  filter_upwards [hC₀, hL₁_bdd, hL₂_bdd, hL₁₂_bdd] with X hX0 hX1 hX2 hX12
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p₁ ∩ SpSet p₂) =
      ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter (· ∈ SpSet p₁ ∩ SpSet p₂) := by
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
  have hle :
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet p₁ ∩ SpSet p₂), (q : ℝ)⁻¹ ≤
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₁ (q : ZMod p₁)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₂ (q : ZMod p₂)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re * (q : ℝ)⁻¹) := by
    rw [hsub, Finset.sum_filter]
    have hrhs :
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₁ (q : ZMod p₁)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (quadChar p₂ (q : ZMod p₂)).re * (q : ℝ)⁻¹) +
        (1 / 4 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re * (q : ℝ)⁻¹) =
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          ((1 + (quadChar p₁ (q : ZMod p₁)).re + (quadChar p₂ (q : ZMod p₂)).re +
            (productCharacter (quadChar p₁) (quadChar p₂) (q : ZMod (p₁ * p₂))).re) / 4) *
            (q : ℝ)⁻¹ := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hrhs]
    apply Finset.sum_le_sum
    intro q hq
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hqpos : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    calc (if q ∈ SpSet p₁ ∩ SpSet p₂ then (q : ℝ)⁻¹ else 0)
        = (if q ∈ SpSet p₁ ∩ SpSet p₂ then (1 : ℝ) else 0) * (q : ℝ)⁻¹ := by split_ifs <;> simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (indicator_SpSet_inter_le hp₁8 hp₂8 hqp) hqpos
  have h0' : ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      Real.log (Real.log X) + C₀ := by
    linarith [(abs_le.mp hX0).2]
  exact hle.trans (by linarith)

/-! ### Section 4: Lower bound on `∑_{q ∈ SpSet p, q ≤ Y} 1/q` via Euler product, Abel limit, and Siegel -/

section HarmonicLower

private lemma neg_log_one_sub_le {t : ℝ} (ht : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ t + 2 * t ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have hlog : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hdiff : (1 - t)⁻¹ - 1 - (t + 2 * t ^ 2) = t ^ 2 * (2 * t - 1) / (1 - t) := by
    field_simp
    ring
  have hnonpos : t ^ 2 * (2 * t - 1) / (1 - t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)) h1.le
  linarith

private lemma abs_neg_log_one_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |-Real.log (1 - t)| ≤ 2 * |t| := by
  have ht_le : t ≤ 1 / 2 := (abs_le.mp ht).2
  have ht_ge : -(1 / 2) ≤ t := (abs_le.mp ht).1
  have h1 : 0 < 1 - t := by linarith
  have hupper : -Real.log (1 - t) ≤ 2 * |t| := by
    calc -Real.log (1 - t) ≤ t + 2 * t ^ 2 := neg_log_one_sub_le ht_le
      _ ≤ |t| + 2 * (|t| * (1 / 2)) := by
          have hsq : t ^ 2 ≤ |t| * (1 / 2) := by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_left ht (abs_nonneg t)
          linarith [le_abs_self t]
      _ = 2 * |t| := by ring
  have hlower : -(2 * |t|) ≤ -Real.log (1 - t) := by
    have hlog : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos h1
    linarith [neg_abs_le t]
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma summable_primes_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun q : Nat.Primes => (q : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  have hsub : Summable (fun q : Nat.Primes => (((q : ℕ) : ℝ) ^ σ)⁻¹) :=
    hnat.comp_injective Subtype.val_injective
  refine hsub.congr fun q => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]

private lemma summable_tsum_primes_inv_sq_le :
    Summable (fun q : Nat.Primes => ((q : ℕ) : ℝ)⁻¹ ^ 2) ∧
      (∑' q : Nat.Primes, ((q : ℕ) : ℝ)⁻¹ ^ 2) ≤ 1 := by
  have h := summable_tsum_le_of_reciprocal_sq (fun q : Nat.Primes => (q : ℕ))
    Subtype.val_injective one_pos (fun q => q.2.one_lt)
    (fun q => ((q : ℕ) : ℝ)⁻¹ ^ 2) (K := 1) zero_le_one
    (fun _ => sq_nonneg _)
    (fun q => by rw [one_div, inv_pow])
  simpa using h

private lemma log_LFunction_re_le_tsum_primes {p : ℕ} [Fact p.Prime]
    {σ : ℝ} (hσ : 1 < σ) :
    Real.log ((quadChar p).LFunction (σ : ℂ)).re ≤
      (∑' q : Nat.Primes, (quadChar p ((q : ℕ) : ZMod p)).re * ((q : ℕ) : ℝ) ^ (-σ)) + 2 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hE : Complex.exp (∑' q : Nat.Primes,
      -Complex.log (1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(σ : ℂ)))) =
      (quadChar p).LFunction (σ : ℂ) := by
    rw [DirichletCharacter.LFunction_eq_LSeries (quadChar p) hs]
    exact DirichletCharacter.LSeries_eulerProduct_exp_log (quadChar p) hs
  let t : Nat.Primes → ℝ := fun q => (quadChar p ((q : ℕ) : ZMod p)).re * ((q : ℕ) : ℝ) ^ (-σ)
  have ht_abs : ∀ q : Nat.Primes, |t q| ≤ ((q : ℕ) : ℝ) ^ (-σ) := by
    intro q
    dsimp only [t]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by exact_mod_cast q.2.pos) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      ((Complex.abs_re_le_norm _).trans ((quadChar p).norm_le_one _))
  have ht_half : ∀ q : Nat.Primes, |t q| ≤ 1 / 2 := by
    intro q
    apply (ht_abs q).trans
    have hq2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.two_le
    calc ((q : ℕ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hterm_eq : ∀ q : Nat.Primes,
      -Complex.log (1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(σ : ℂ))) =
        ((-Real.log (1 - t q) : ℝ) : ℂ) := by
    intro q
    have him : (quadChar p ((q : ℕ) : ZMod p)).im = 0 :=
      quadratic_character_im (quadChar_sq_eq_one p) _
    have hχeq : quadChar p ((q : ℕ) : ZMod p) = ((quadChar p ((q : ℕ) : ZMod p)).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hcpow : ((q : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((((q : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, show -(σ : ℂ) = ((-σ : ℝ) : ℂ) by simp,
        Complex.ofReal_cpow (Nat.cast_nonneg _)]
    have hsub : 1 - quadChar p (q : ℕ) * ((q : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((1 - t q : ℝ) : ℂ) := by
      rw [hχeq, hcpow]
      dsimp only [t]
      push_cast
      rfl
    have hpos : 0 ≤ 1 - t q := by linarith [(abs_le.mp (ht_half q)).2]
    rw [hsub, ← Complex.ofReal_log hpos]
    simp
  have hlog_eq : Real.log ((quadChar p).LFunction (σ : ℂ)).re =
      ∑' q : Nat.Primes, -Real.log (1 - t q) := by
    have hre : ((quadChar p).LFunction (σ : ℂ)).re =
        Real.exp (∑' q : Nat.Primes, -Real.log (1 - t q)) := by
      rw [← hE]
      simp_rw [hterm_eq]
      rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hre, Real.log_exp]
  rw [hlog_eq]
  have hsum_rpow : Summable (fun q : Nat.Primes => ((q : ℕ) : ℝ) ^ (-σ)) :=
    summable_primes_rpow_neg hσ
  have hsum_t : Summable t :=
    hsum_rpow.of_norm_bounded (fun q => by simpa [Real.norm_eq_abs] using ht_abs q)
  have hsum_log : Summable (fun q : Nat.Primes => -Real.log (1 - t q)) := by
    refine (hsum_rpow.mul_left 2).of_norm_bounded fun q => ?_
    rw [Real.norm_eq_abs]
    exact (abs_neg_log_one_sub_le (ht_half q)).trans
      (mul_le_mul_of_nonneg_left (ht_abs q) (by norm_num))
  have hsq_le : ∀ q : Nat.Primes, (t q) ^ 2 ≤ ((q : ℕ) : ℝ)⁻¹ ^ 2 := by
    intro q
    have h1 : |t q| ≤ ((q : ℕ) : ℝ)⁻¹ := by
      apply (ht_abs q).trans
      have hq1 : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_le
      calc ((q : ℕ) : ℝ) ^ (-σ) ≤ ((q : ℕ) : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
        _ = ((q : ℕ) : ℝ)⁻¹ := Real.rpow_neg_one _
    rw [← sq_abs (t q)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsum_sq : Summable (fun q : Nat.Primes => 2 * (t q) ^ 2) :=
    (summable_tsum_primes_inv_sq_le.1.mul_left 2).of_nonneg_of_le
      (fun q => by positivity) (fun q => mul_le_mul_of_nonneg_left (hsq_le q) (by norm_num))
  have htsum_sq_le : (∑' q : Nat.Primes, 2 * (t q) ^ 2) ≤ 2 := by
    calc ∑' q : Nat.Primes, 2 * (t q) ^ 2
        ≤ ∑' q : Nat.Primes, 2 * ((q : ℕ) : ℝ)⁻¹ ^ 2 :=
          hsum_sq.tsum_le_tsum (fun q => mul_le_mul_of_nonneg_left (hsq_le q) (by norm_num))
            (summable_tsum_primes_inv_sq_le.1.mul_left 2)
      _ = 2 * ∑' q : Nat.Primes, ((q : ℕ) : ℝ)⁻¹ ^ 2 := tsum_mul_left
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left summable_tsum_primes_inv_sq_le.2 (by norm_num)
      _ = 2 := by ring
  calc ∑' q : Nat.Primes, -Real.log (1 - t q)
      ≤ ∑' q : Nat.Primes, (t q + 2 * (t q) ^ 2) :=
        hsum_log.tsum_le_tsum (fun q => neg_log_one_sub_le (abs_le.mp (ht_half q)).2)
          (hsum_t.add hsum_sq)
    _ = (∑' q : Nat.Primes, t q) + (∑' q : Nat.Primes, 2 * (t q) ^ 2) :=
        hsum_t.tsum_add hsum_sq
    _ ≤ (∑' q : Nat.Primes, t q) + 2 := add_le_add le_rfl htsum_sq_le

private lemma telescoping_diff_sum (c b : ℕ → ℝ) (M : ℕ) :
    ∀ N : ℕ, M ≤ N →
      ∑ k ∈ Finset.Icc M N, (c k - c (k - 1)) * b k =
        c N * b N - c (M - 1) * b M + ∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1)) := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base =>
    simp
    ring
  | succ N hMN ih =>
    have hIcc : Finset.Icc M (N + 1) = insert (N + 1) (Finset.Icc M N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc M N := by simp
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnot' : N ∉ Finset.Ico M N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, hIco, Finset.sum_insert hnot']
    simp only [Nat.add_sub_cancel]
    ring

private lemma telescoping_sub_Ico (b : ℕ → ℝ) (M : ℕ) :
    ∀ N : ℕ, M ≤ N →
      ∑ k ∈ Finset.Ico M N, (b k - b (k + 1)) = b M - b N := by
  intro N hMN
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    have hIco : Finset.Ico M (N + 1) = insert N (Finset.Ico M N) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    ring

/-- Abel's limit theorem for a Dirichlet series `∑ a_k k^{-(σ-1)}` with `|a_k| ≤ 1/k` and
convergent partial sums `∑_{k < N} a_k → L`. -/
private lemma abel_dirichlet_limit {a : ℕ → ℝ} {L : ℝ} (ha0 : a 0 = 0)
    (hbdd : ∀ k : ℕ, |a k| ≤ (k : ℝ)⁻¹)
    (htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop (𝓝 L)) :
    Tendsto (fun σ : ℝ => ∑' k : ℕ, a k * (k : ℝ) ^ (-(σ - 1))) (𝓝[>] 1) (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε5 : 0 < ε / 5 := by linarith
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 5) hε5
  let M : ℕ := max M₀ 2
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_right M₀ 2)
  have hMM₀ : M₀ ≤ M := le_max_left M₀ 2
  let c : ℕ → ℝ := fun n => (∑ k ∈ Finset.range (n + 1), a k) - L
  have hc_bound : ∀ n : ℕ, M - 1 ≤ n → |c n| ≤ ε / 5 := by
    intro n hn
    have hn1 : M₀ ≤ n + 1 := by omega
    have h := hM₀ (n + 1) hn1
    rw [Real.dist_eq] at h
    exact h.le
  have hhead_tend :
      Tendsto (fun σ : ℝ => ∑ k ∈ Finset.range M, a k * (k : ℝ) ^ (-(σ - 1)))
        (𝓝[>] 1) (𝓝 (∑ k ∈ Finset.range M, a k)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [ha0]
    · have h1 : ContinuousAt (fun σ : ℝ => -(σ - 1)) 1 :=
        (continuousAt_id.sub continuousAt_const).neg
      have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have h2 : ContinuousAt (fun σ : ℝ => a k * (k : ℝ) ^ (-(σ - 1))) 1 :=
        continuousAt_const.mul (ContinuousAt.rpow continuousAt_const h1 (Or.inl hkpos.ne'))
      simpa using h2.tendsto.mono_left nhdsWithin_le_nhds
  have hhead_ev := (Metric.tendsto_nhds.mp hhead_tend) (ε / 5) hε5
  filter_upwards [self_mem_nhdsWithin, hhead_ev] with σ hσ hhead
  have hσ1 : 1 < σ := hσ
  have hδ : 0 < σ - 1 := sub_pos.mpr hσ1
  let b : ℕ → ℝ := fun k => (k : ℝ) ^ (-(σ - 1))
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hb_le_one : ∀ k : ℕ, 1 ≤ k → b k ≤ 1 := by
    intro k hk
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (by linarith)
  have hb_anti : ∀ k : ℕ, 1 ≤ k → b (k + 1) ≤ b k := by
    intro k hk
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
      (by exact_mod_cast Nat.le_succ k) (by linarith)
  -- Summability of `a k * b k`
  have hsum_ab : Summable (fun k : ℕ => a k * b k) := by
    have hnat : Summable (fun k : ℕ => ((k : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ1
    refine hnat.of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg k)]
    by_cases hk : k = 0
    · subst hk; simp [ha0]; positivity
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      calc |a k| * b k ≤ (k : ℝ)⁻¹ * (k : ℝ) ^ (-(σ - 1)) :=
            mul_le_mul_of_nonneg_right (hbdd k) (hb_nonneg k)
        _ = (k : ℝ) ^ (-1 : ℝ) * (k : ℝ) ^ (-(σ - 1)) := by rw [Real.rpow_neg_one]
        _ = (k : ℝ) ^ (-σ) := by rw [← Real.rpow_add hkpos]; congr 1; ring
        _ = ((k : ℝ) ^ σ)⁻¹ := Real.rpow_neg hkpos.le σ
  -- Tail bound via partial summation
  have htail_N : ∀ N : ℕ, M ≤ N →
      |∑ k ∈ Finset.Icc M N, a k * b k| ≤ 3 * (ε / 5) := by
    intro N hMN
    have hrew : ∑ k ∈ Finset.Icc M N, a k * b k =
        ∑ k ∈ Finset.Icc M N, (c k - c (k - 1)) * b k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : 1 ≤ k := le_trans hM1 (Finset.mem_Icc.mp hk).1
      have hdiff : c k - c (k - 1) = a k := by
        dsimp only [c]
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk1
        rw [this, Finset.sum_range_succ]
        ring
      rw [hdiff]
    rw [hrew, telescoping_diff_sum c b M N hMN]
    have hN1 : 1 ≤ N := hM1.trans hMN
    have h1 : |c N * b N| ≤ ε / 5 := by
      rw [abs_mul, abs_of_nonneg (hb_nonneg N)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb_le_one N hN1)).trans
        (hc_bound N (by omega))
    have h2 : |c (M - 1) * b M| ≤ ε / 5 := by
      rw [abs_mul, abs_of_nonneg (hb_nonneg M)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb_le_one M hM1)).trans
        (hc_bound (M - 1) le_rfl)
    have h3 : |∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1))| ≤ ε / 5 := by
      calc |∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1))|
          ≤ ∑ k ∈ Finset.Ico M N, |c k * (b k - b (k + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico M N, (ε / 5) * (b k - b (k + 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
            have hsub_nn : 0 ≤ b k - b (k + 1) := sub_nonneg.mpr (hb_anti k (hM1.trans hkM))
            rw [abs_mul, abs_of_nonneg hsub_nn]
            exact mul_le_mul_of_nonneg_right (hc_bound k (by omega)) hsub_nn
        _ = (ε / 5) * ∑ k ∈ Finset.Ico M N, (b k - b (k + 1)) := (Finset.mul_sum _ _ _).symm
        _ = (ε / 5) * (b M - b N) := by rw [telescoping_sub_Ico b M N hMN]
        _ ≤ (ε / 5) * 1 := by
            have : b M - b N ≤ 1 := by linarith [hb_le_one M hM1, hb_nonneg N]
            exact mul_le_mul_of_nonneg_left this hε5.le
        _ = ε / 5 := mul_one _
    have htri := abs_add_le (c N * b N - c (M - 1) * b M)
      (∑ k ∈ Finset.Ico M N, c k * (b k - b (k + 1)))
    have htri' := abs_sub (c N * b N) (c (M - 1) * b M)
    linarith
  have htail_tsum :
      |(∑' k : ℕ, a k * b k) - ∑ k ∈ Finset.range M, a k * b k| ≤ 3 * (ε / 5) := by
    have ht : Tendsto (fun N : ℕ => |(∑ k ∈ Finset.range (N + 1), a k * b k) -
        ∑ k ∈ Finset.range M, a k * b k|) atTop
        (𝓝 |(∑' k : ℕ, a k * b k) - ∑ k ∈ Finset.range M, a k * b k|) :=
      (((hsum_ab.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _).abs)
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    have hsplit : (∑ k ∈ Finset.range (N + 1), a k * b k) - ∑ k ∈ Finset.range M, a k * b k =
        ∑ k ∈ Finset.Icc M N, a k * b k := by
      have hunion : Finset.range (N + 1) = Finset.range M ∪ Finset.Icc M N := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range M) (Finset.Icc M N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
        omega
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hsplit]
    exact htail_N N hMN
  rw [Real.dist_eq] at hhead ⊢
  have hM_err : |(∑ k ∈ Finset.range M, a k) - L| ≤ ε / 5 := by
    have : M = (M - 1) + 1 := (Nat.sub_add_cancel hM1).symm
    have h := hc_bound (M - 1) le_rfl
    simpa only [c, ← this] using h
  have h1 := abs_sub_le (∑' k : ℕ, a k * b k) (∑ k ∈ Finset.range M, a k * b k) L
  have h2 := abs_sub_le (∑ k ∈ Finset.range M, a k * b k) (∑ k ∈ Finset.range M, a k) L
  dsimp only [b] at htail_tsum h1 h2
  linarith

private lemma harmonic_char_limit_ge_log_LFunction {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 3) :
    ∀ᶠ Y : ℝ in atTop,
      Real.log ‖(quadChar p).LFunction 1‖ - 3 ≤
        ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨L, hL⟩ := harmonic_char_tendsto hp.pos (quadChar_ne_one hp8)
  -- Connect `L` to `Real.log ‖(quadChar p).LFunction 1‖` via `σ → 1⁺`
  let a : ℕ → ℝ := fun k => if k.Prime then (quadChar p (k : ZMod p)).re * (k : ℝ)⁻¹ else 0
  have ha_tend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
    have hsub : Tendsto (fun N : ℕ =>
        ∑ q ∈ (Finset.Icc 1 ⌊((N - 1 : ℕ) : ℝ)⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) atTop (𝓝 L) := by
      refine hL.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Nat.floor_natCast, Finset.sum_filter]
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), show a 0 = 0 by simp [a], zero_add]
  have habel := abel_dirichlet_limit (a := a) (by simp [a])
    (fun k => by
      by_cases hk : k.Prime
      · simp only [a, ite_eq_left hk, abs_mul]
        have hinv : |(k : ℝ)⁻¹| = (k : ℝ)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
        rw [hinv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg k))
          ((Complex.abs_re_le_norm _).trans ((quadChar p).norm_le_one _))
      · simp [a, ite_eq_right hk])
    ha_tend
  have htsum_eq : ∀ σ : ℝ, 1 < σ →
      (∑' k : ℕ, a k * (k : ℝ) ^ (-(σ - 1))) =
        ∑' q : Nat.Primes, (quadChar p ((q : ℕ) : ZMod p)).re * ((q : ℕ) : ℝ) ^ (-σ) := by
    intro σ hσ
    have hsupp : Function.support (fun k : ℕ => a k * (k : ℝ) ^ (-(σ - 1))) ⊆ {k : ℕ | k.Prime} := by
      intro k hk
      change k.Prime
      by_contra hnp
      exact hk (by simp [a, hnp])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun q => ?_
    have hqp : (q : ℕ).Prime := q.2
    have hqpos : (0 : ℝ) < (q : ℕ) := by exact_mod_cast hqp.pos
    simp only [a, ite_eq_left hqp]
    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hqpos]
    congr 2
    ring
  have hlog_tend :
      Tendsto (fun σ : ℝ => Real.log ((quadChar p).LFunction (σ : ℂ)).re)
        (𝓝[>] 1) (𝓝 (Real.log ((quadChar p).LFunction 1).re)) := by
    have hcont_L : Continuous (fun σ : ℝ => ((quadChar p).LFunction (σ : ℂ)).re) :=
      Complex.continuous_re.comp
        ((DirichletCharacter.differentiable_LFunction (quadChar_ne_one hp8)).continuous.comp
          Complex.continuous_ofReal)
    have hpos1 : 0 < ((quadChar p).LFunction 1).re :=
      quadratic_LFunction_re_pos_one (quadChar_ne_one hp8) (quadChar_sq_eq_one p)
    have hcont_log : ContinuousAt (fun σ : ℝ => Real.log ((quadChar p).LFunction (σ : ℂ)).re) 1 := by
      have h := Real.continuousAt_log (show ((quadChar p).LFunction ((1 : ℝ) : ℂ)).re ≠ 0 by
        simpa using hpos1.ne')
      exact ContinuousAt.comp (g := Real.log) (f := fun σ : ℝ => ((quadChar p).LFunction (σ : ℂ)).re)
        h hcont_L.continuousAt
    simpa using hcont_log.tendsto.mono_left nhdsWithin_le_nhds
  have hL_ge : Real.log ((quadChar p).LFunction 1).re ≤ L + 2 := by
    refine le_of_tendsto_of_tendsto hlog_tend (habel.add_const 2) ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [htsum_eq σ hσ]
    exact log_LFunction_re_le_tsum_primes hσ
  have hnorm_eq : ‖(quadChar p).LFunction 1‖ = ((quadChar p).LFunction 1).re := by
    have him : ((quadChar p).LFunction 1).im = 0 := by
      simpa using quadratic_LFunction_im (quadChar_ne_one hp8) (quadChar_sq_eq_one p) (x := 1) zero_lt_one
    have hpos : 0 < ((quadChar p).LFunction 1).re :=
      quadratic_LFunction_re_pos_one (quadChar_ne_one hp8) (quadChar_sq_eq_one p)
    have hcz : (quadChar p).LFunction 1 = ((((quadChar p).LFunction 1).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    nth_rw 1 [hcz]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hnorm_eq]
  filter_upwards [hL.eventually (lt_mem_nhds (by linarith : L - 1 < L))] with Y hY
  linarith

/-- Uniform lower bound on `∑_{q ∈ SpSet p, q ≤ Y} 1/q` with an absolute constant `C_abs`
independent of `p`. -/
private lemma harmonic_SpSet_lower_uniform :
    ∃ C_abs : ℝ, ∀ p : ℕ, p.Prime → p % 8 = 3 → 11 ≤ p →
      ∀ᶠ Y : ℝ in atTop,
        (1 / 2 : ℝ) * Real.log (Real.log Y) - (1 / 4 : ℝ) * Real.log ((p : ℝ) + 1) - C_abs ≤
          ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀⟩ := harmonic_primes_asymp
  obtain ⟨c_S, hc_S, hSiegel⟩ := quadratic_siegel (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨C₀ / 2 - Real.log c_S / 2 + 2, ?_⟩
  intro p hp hp8 hp11
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsiegel_p := hSiegel p (quadChar p) (quadChar_isPrimitive hp8) (quadChar_ne_one hp8)
    (quadChar_sq_eq_one p)
  have hlog_siegel :
      Real.log c_S - (1 / 2 : ℝ) * Real.log ((p : ℝ) + 1) ≤ Real.log ‖(quadChar p).LFunction 1‖ := by
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hpos_lhs : 0 < c_S * ((p : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
      mul_pos hc_S (Real.rpow_pos_of_pos hp1 _)
    calc Real.log c_S - (1 / 2 : ℝ) * Real.log ((p : ℝ) + 1)
        = Real.log (c_S * ((p : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_mul hc_S.ne' (Real.rpow_pos_of_pos hp1 _).ne', Real.log_rpow hp1]
          ring
      _ ≤ Real.log ‖(quadChar p).LFunction 1‖ := Real.log_le_log hpos_lhs hsiegel_p
  filter_upwards [hC₀, harmonic_char_limit_ge_log_LFunction hp8,
    eventually_ge_atTop (p : ℝ)] with Y hY0 hYχ hYp
  have hp_mem : p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_le, Nat.le_floor hYp⟩, hp⟩
  have hsum_eq :
      ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p), (q : ℝ)⁻¹ =
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) -
        (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
    have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p) =
        ((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).filter (· ∈ SpSet p) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
    rw [hsub, Finset.sum_filter]
    have hcomb :
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (q : ℝ)⁻¹) +
        (1 / 2 : ℝ) * (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          (quadChar p (q : ZMod p)).re * (q : ℝ)⁻¹) =
        ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * (q : ℝ)⁻¹ := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hcomb]
    have hdiff_sum :
        (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * (q : ℝ)⁻¹) -
        (∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
          if q ∈ SpSet p then (q : ℝ)⁻¹ else 0) = (1 / 2 : ℝ) * (p : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · have hnot : p ∉ SpSet p := by rintro ⟨_, _, hne, _⟩; exact hne rfl
        rw [ite_eq_right hnot, sub_zero, quadChar_apply_nat]
        have h0 : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
        rw [h0]
        simp
      · intro q hq hqp
        have hqp' : q.Prime := (Finset.mem_filter.mp hq).2
        have hqeq := quadChar_re_prime hp8 hqp' hqp
        have : (if q ∈ SpSet p then (q : ℝ)⁻¹ else 0) =
            (if q ∈ SpSet p then (1 : ℝ) else 0) * (q : ℝ)⁻¹ := by split_ifs <;> simp
        rw [this, hqeq, sub_self]
      · intro hnot; exact (hnot hp_mem).elim
    linarith
  have h0_ge : Real.log (Real.log Y) - C₀ ≤
      ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ := by
    linarith [(abs_le.mp hY0).1]
  have hp_inv_le : (1 / 2 : ℝ) * (p : ℝ)⁻¹ ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith
  exact le_trans (by linarith) hsum_eq.ge

end HarmonicLower

/-! ### Section 5: Rankin-trick lower bound on squarefree `SpSet p`-smooth integers -/

section RankinSmooth

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    exact this
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

private lemma sum_prime_log_div_le {Y : ℝ} (hY : 2 ≤ Y) :
    ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, Real.log q / q ≤ 2 * (1 + Real.log Y) := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hsum_fc :
      ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, (k : ℝ)⁻¹ * c k =
        ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, Real.log q / q := by
    rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]
    have hc0 : ((0 : ℕ) : ℝ)⁻¹ * c 0 = 0 := by simp [c]
    rw [hc0, zero_add]
    have hIoc : Finset.Ioc 0 ⌊Y⌋₊ = Finset.Icc 1 ⌊Y⌋₊ := rfl
    rw [hIoc]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [c, ite_eq_left hk]; ring
    · simp [c, ite_eq_right hk]
  have hderiv_inv : ∀ t ∈ Set.Icc (2 : ℝ) Y,
      HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := fun t ht =>
    hasDerivAt_inv (by linarith [ht.1])
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) Y, deriv (fun x : ℝ => x⁻¹) t = -(t ^ 2)⁻¹ :=
    fun t ht => (hderiv_inv t ht).deriv
  have hcont_deriv : ContinuousOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc 2 Y) := by
    have hc : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (Set.Icc 2 Y) :=
      (ContinuousOn.inv₀ (continuousOn_pow 2) fun t ht =>
        pow_ne_zero 2 (ne_of_gt (by linarith [ht.1]))).neg
    exact hc.congr hderiv_eq
  have hAbel := sum_mul_eq_sub_integral_mul₁ (f := fun x : ℝ => x⁻¹) c
    (by simp [c]) (by simp [c]) Y (fun t ht => (hderiv_inv t ht).differentiableAt)
    hcont_deriv.integrableOn_Icc
  rw [hsum_fc, hsum_c Y] at hAbel
  simp_rw [hsum_c] at hAbel
  have hYpos : 0 < Y := by linarith
  have hbdry : Y⁻¹ * Chebyshev.theta Y ≤ 2 := by
    calc Y⁻¹ * Chebyshev.theta Y ≤ Y⁻¹ * (Real.log 4 * Y) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hYpos.le) (by positivity)
      _ = Real.log 4 := by field_simp
      _ ≤ 2 := log_four_le_two
  have hint_lhs : IntegrableOn (fun t : ℝ => -(deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t))
      (Set.Ioc 2 Y) := by
    have h := integrableOn_mul_sum_Icc c (b := Y) (m := 0) (by norm_num : (0 : ℝ) ≤ 2)
      hcont_deriv.integrableOn_Icc
    have h' : IntegrableOn (fun t : ℝ => deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t) (Set.Ioc 2 Y) := by
      simpa only [hsum_c] using h.mono_set Set.Ioc_subset_Icc_self
    convert h'.neg using 1
  have hint_rhs : IntegrableOn (fun t : ℝ => 2 * t⁻¹) (Set.Ioc 2 Y) := by
    have hc : ContinuousOn (fun t : ℝ => 2 * t⁻¹) (Set.Icc 2 Y) :=
      continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun t ht => by linarith [ht.1])
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_bound : -(∫ t in Set.Ioc (2 : ℝ) Y, deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t) ≤
      2 * Real.log Y := by
    rw [← integral_neg]
    calc ∫ t in Set.Ioc (2 : ℝ) Y, -(deriv (fun x : ℝ => x⁻¹) t * Chebyshev.theta t)
        ≤ ∫ t in Set.Ioc (2 : ℝ) Y, 2 * t⁻¹ := by
          refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun t ht => ?_
          have ht2 : 2 ≤ t := ht.1.le
          have ht0 : 0 < t := by linarith
          rw [hderiv_eq t ⟨ht2, ht.2⟩]
          have hth : Chebyshev.theta t ≤ 2 * t :=
            (Chebyshev.theta_le_log4_mul_x ht0.le).trans
              (mul_le_mul_of_nonneg_right log_four_le_two ht0.le)
          calc -(-(t ^ 2)⁻¹ * Chebyshev.theta t)
              = (t ^ 2)⁻¹ * Chebyshev.theta t := by ring
            _ ≤ (t ^ 2)⁻¹ * (2 * t) := mul_le_mul_of_nonneg_left hth (by positivity)
            _ = 2 * t⁻¹ := by field_simp
      _ = 2 * ∫ t in (2 : ℝ)..Y, t⁻¹ := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hY]
      _ = 2 * (Real.log Y - Real.log 2) := by
          rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) hYpos, Real.log_div hYpos.ne' (by norm_num)]
      _ ≤ 2 * Real.log Y := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith
  linarith

private lemma card_SpSet_lower {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ∀ᶠ Z : ℝ in atTop,
      (1 / 3 : ℝ) * Z / Real.log Z ≤ (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨C₁, hC₁, hth1⟩ := theta_sub_self_bound
  obtain ⟨C₂, hC₂, hth2⟩ := thetaChar_bound hp.pos (quadChar_ne_one hp8)
  have hev_log : ∀ᶠ Z : ℝ in atTop, 6 * (C₁ + C₂) ≤ (Real.log Z) ^ 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.sqrt (6 * (C₁ + C₂)) + 1))] with Z hZ
    have h1 : Real.sqrt (6 * (C₁ + C₂)) + 1 ≤ Real.log Z := by
      rw [← Real.log_exp (Real.sqrt (6 * (C₁ + C₂)) + 1)]
      exact Real.log_le_log (Real.exp_pos _) hZ
    have hsq : Real.sqrt (6 * (C₁ + C₂)) ^ 2 ≤ (Real.log Z) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  filter_upwards [eventually_ge_atTop (max (p : ℝ) (max 3 (12 * Real.log p))),
    hth1, hth2, hev_log] with Z hZ h1 h2 hlogsq
  have hZp : (p : ℝ) ≤ Z := (le_max_left _ _).trans hZ
  have hZ3 : 3 ≤ Z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ)
  have hZ12 : 12 * Real.log p ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hZ)
  have hZpos : 0 < Z := by linarith
  have hlogZ : 0 < Real.log Z := Real.log_pos (by linarith)
  -- Express `∑_{q ∈ SpSet p, q ≤ Z} log q` in terms of `theta Z` and `thetaChar χ_p Z`
  have hp_mem : p ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hp.pos, Nat.le_floor hZp⟩, hp⟩
  have hthetaSp :
      ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q =
        (1 / 2 : ℝ) * Chebyshev.theta Z + (1 / 2 : ℝ) * thetaChar (quadChar p) Z -
          (1 / 2 : ℝ) * Real.log p := by
    have hsub : (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p) =
        ((Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime).filter (· ∈ SpSet p) := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hS⟩ => ⟨⟨hI, hS.1⟩, hS⟩, fun ⟨⟨hI, _⟩, hS⟩ => ⟨hI, hS⟩⟩
    rw [hsub, Finset.sum_filter]
    have hcomb :
        (1 / 2 : ℝ) * Chebyshev.theta Z + (1 / 2 : ℝ) * thetaChar (quadChar p) Z =
        ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * Real.log q := by
      unfold Chebyshev.theta thetaChar
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hcomb]
    have hdiff :
        (∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime,
          ((1 + (quadChar p (q : ZMod p)).re) / 2) * Real.log q) -
        (∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime,
          if q ∈ SpSet p then Real.log q else 0) = (1 / 2 : ℝ) * Real.log p := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · have hnot : p ∉ SpSet p := by rintro ⟨_, _, hne, _⟩; exact hne rfl
        rw [ite_eq_right hnot, sub_zero, quadChar_apply_nat]
        have h0 : legendreSym p (p : ℤ) = 0 := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
        rw [h0]
        simp
      · intro q hq hqp
        have hqp' : q.Prime := (Finset.mem_filter.mp hq).2
        have hqeq := quadChar_re_prime hp8 hqp' hqp
        have : (if q ∈ SpSet p then Real.log q else 0) =
            (if q ∈ SpSet p then (1 : ℝ) else 0) * Real.log q := by split_ifs <;> simp
        rw [this, hqeq, sub_self]
      · intro hnot; exact (hnot hp_mem).elim
    linarith
  have herr_small : (C₁ + C₂) * Z / (Real.log Z) ^ 2 ≤ Z / 6 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogZ) (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  have hth_ge : (1 / 3 : ℝ) * Z ≤ ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q := by
    have h1' : Z - C₁ * Z / (Real.log Z) ^ 2 ≤ Chebyshev.theta Z := by linarith [(abs_le.mp h1).1]
    have h2' : -(C₂ * Z / (Real.log Z) ^ 2) ≤ thetaChar (quadChar p) Z := by
      linarith [(abs_le.mp h2).1]
    rw [hthetaSp]
    have hsum_err : (1 / 2 : ℝ) * (C₁ * Z / (Real.log Z) ^ 2) +
        (1 / 2 : ℝ) * (C₂ * Z / (Real.log Z) ^ 2) =
        (1 / 2 : ℝ) * ((C₁ + C₂) * Z / (Real.log Z) ^ 2) := by ring
    linarith
  have hth_le : ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q ≤
      (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) * Real.log Z := by
    calc ∑ q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log q
        ≤ ∑ _q ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p), Real.log Z := by
          apply Finset.sum_le_sum
          intro q hq
          have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          exact Real.log_le_log (by exact_mod_cast hqI.1) ((Nat.le_floor_iff hZpos.le).mp hqI.2)
      _ = _ := by simp
  have hdiv := (div_le_iff₀ hlogZ).mpr (hth_ge.trans hth_le)
  exact hdiv

private lemma prod_primes_props {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) :
    (∏ q ∈ s, q).primeFactors = s ∧ Squarefree (∏ q ∈ s, q) ∧ 0 < ∏ q ∈ s, q := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := hs q (Finset.mem_insert_self q s)
    obtain ⟨hpf, hsqf, hpos⟩ := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hndvd : ¬ q ∣ ∏ r ∈ s, r := by
      intro hdvd
      have hmem : q ∈ (∏ r ∈ s, r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hdvd, hpos.ne'⟩
      rw [hpf] at hmem
      exact hqs hmem
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := hq.coprime_iff_not_dvd.mpr hndvd
    rw [Finset.prod_insert hqs]
    refine ⟨?_, ?_, Nat.mul_pos hq.pos hpos⟩
    · rw [Nat.primeFactors_mul hq.ne_zero hpos.ne', hq.primeFactors, hpf]
      ext r
      simp [Finset.mem_insert]
    · exact Nat.squarefree_mul_iff.mpr ⟨hcop, hq.squarefree, hsqf⟩

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hexp : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hdiff : (1 - u)⁻¹ - (1 + 2 * u) = u * (2 * u - 1) / (1 - u) := by
    field_simp
    ring
  have hnonpos : u * (2 * u - 1) / (1 - u) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)) hpos.le
  linarith

private lemma exp_sub_sq_le_one_add {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (u - u ^ 2) ≤ 1 + u := by
  have hpos : 0 < 1 + u := by linarith
  have hlog : Real.log (1 + u)⁻¹ ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have h1 : u - u ^ 2 ≤ Real.log (1 + u) := by
    have hdiff : (1 - (1 + u)⁻¹) - (u - u ^ 2) = u ^ 3 / (1 + u) := by
      field_simp
      ring
    have hnn : 0 ≤ u ^ 3 / (1 + u) := div_nonneg (pow_nonneg hu0 3) hpos.le
    linarith
  calc Real.exp (u - u ^ 2) ≤ Real.exp (Real.log (1 + u)) := Real.exp_le_exp.mpr h1
    _ = 1 + u := Real.exp_log hpos

private lemma rankin_sum_lower_aux {p : ℕ} {X : ℝ} (hX : Real.exp 160 ≤ X) :
    let Y := X ^ (1 / 40 : ℝ)
    let T := (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p)
    (1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) ≤
      ∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
        ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := by
  intro Y T
  have hlogX : 160 ≤ Real.log X := by
    rw [← Real.log_exp 160]
    exact Real.log_le_log (Real.exp_pos 160) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX1 : 1 < X := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (160 : ℝ)]) hX
  have hXpos : 0 < X := by linarith
  have hY2 : 2 ≤ Y := by
    have hlogY : Real.log 2 ≤ Real.log Y := by
      have : Real.log Y = (1 / 40 : ℝ) * Real.log X := by
        dsimp only [Y]; rw [Real.log_rpow hXpos]
      have hlog2 : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          _ = 1 := by norm_num
      linarith
    have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
    exact (Real.log_le_log_iff (by norm_num) hYpos).mp hlogY
  have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hT_le_Y : ∀ q ∈ T, (q : ℝ) ≤ Y := fun q hq =>
    (Nat.le_floor_iff (by linarith : 0 ≤ Y)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  -- Full product identity: `∏ q ∈ T, (1 + q⁻¹) = ∑ s ∈ T.powerset, (∏ q ∈ s, q)⁻¹`
  have hfull : ∏ q ∈ T, (1 + (q : ℝ)⁻¹) =
      ∑ s ∈ T.powerset, ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  -- Rankin trick with `δ := 4 / Real.log X`
  let δ : ℝ := 4 / Real.log X
  have hδ_pos : 0 < δ := div_pos (by norm_num) hlogX_pos
  have htail_le :
      ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
        ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ ≤
        Real.exp (-2) * ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) := by
    have hprod_δ : ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) =
        ∑ s ∈ T.powerset, ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro s _
      rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun q _ => Nat.cast_nonneg q)]
    rw [hprod_δ, Finset.mul_sum]
    calc ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
            ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹
        ≤ ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
            Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) := by
          apply Finset.sum_le_sum
          intro s hs
          have hgt : X ^ (1 / 2 : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) :=
            lt_of_not_ge (Finset.mem_filter.mp hs).2
          have hmpos : 0 < ((∏ q ∈ s, q : ℕ) : ℝ) := by
            have := Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ)
            linarith
          have hexp2 : Real.exp 2 = (X ^ (1 / 2 : ℝ)) ^ δ := by
            rw [← Real.rpow_mul hXpos.le, Real.rpow_def_of_pos hXpos]
            congr 1
            dsimp only [δ]
            field_simp
            ring
          have hpow : Real.exp 2 ≤ ((∏ q ∈ s, q : ℕ) : ℝ) ^ δ := by
            rw [hexp2]
            exact Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hgt.le hδ_pos.le
          have h1 : 1 ≤ Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ δ := by
            rw [Real.exp_neg, ← div_eq_inv_mul, one_le_div (Real.exp_pos 2)]
            exact hpow
          calc ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹
              = 1 * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := (one_mul _).symm
            _ ≤ (Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ δ) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) := by
                rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hmpos, sub_eq_add_neg]
      _ ≤ ∑ s ∈ T.powerset, Real.exp (-2) * ((∏ q ∈ s, q : ℕ) : ℝ) ^ (δ - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  -- Compare `∏ (1 + q^(δ-1))` with `∏ (1 + q⁻¹)`
  have hratio_prod :
      ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) ≤
        Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro q _
      positivity
    · intro q hq
      have hqp : q.Prime := hT_prime q hq
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hqlog_nn : 0 ≤ Real.log q := Real.log_natCast_nonneg q
      have hqY : (q : ℝ) ≤ Y := hT_le_Y q hq
      have hu_le : δ * Real.log q ≤ 1 / 2 := by
        have hlogq : Real.log q ≤ (1 / 40 : ℝ) * Real.log X := by
          calc Real.log q ≤ Real.log Y := Real.log_le_log hqpos hqY
            _ = (1 / 40 : ℝ) * Real.log X := by dsimp only [Y]; rw [Real.log_rpow hXpos]
        dsimp only [δ]
        have : (4 / Real.log X) * Real.log q ≤ (4 / Real.log X) * ((1 / 40 : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_left hlogq (by positivity)
        have hcalc : (4 / Real.log X) * ((1 / 40 : ℝ) * Real.log X) = 1 / 10 := by
          field_simp; ring
        linarith
      have hqδ : (q : ℝ) ^ δ ≤ 1 + 2 * (δ * Real.log q) := by
        rw [Real.rpow_def_of_pos hqpos, mul_comm (Real.log q) δ]
        exact exp_le_one_add_two_mul (mul_nonneg hδ_pos.le hqlog_nn) hu_le
      have hqδ1 : (q : ℝ) ^ (δ - 1) = (q : ℝ) ^ δ * (q : ℝ)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hqpos, Real.rpow_neg_one]
      have hstep1 : 1 + (q : ℝ) ^ (δ - 1) ≤ (1 + (8 / Real.log X) * (Real.log q / q)) * (1 + (q : ℝ)⁻¹) := by
        rw [hqδ1]
        have h1 : (q : ℝ) ^ δ * (q : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ + (8 / Real.log X) * (Real.log q / q) := by
          calc (q : ℝ) ^ δ * (q : ℝ)⁻¹
              ≤ (1 + 2 * (δ * Real.log q)) * (q : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right hqδ (by positivity)
            _ = (q : ℝ)⁻¹ + (8 / Real.log X) * (Real.log q / q) := by
                dsimp only [δ]; field_simp; ring
        have h2 : 0 ≤ (8 / Real.log X) * (Real.log q / q) * (q : ℝ)⁻¹ := by positivity
        nlinarith
      have hstep2 : 1 + (8 / Real.log X) * (Real.log q / q) ≤
          Real.exp ((8 / Real.log X) * (Real.log q / q)) := by
        linarith [Real.add_one_le_exp ((8 / Real.log X) * (Real.log q / q))]
      exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (by positivity))
  -- Bound the exponent `(8 / log X) * ∑_{q ∈ T} log q / q ≤ 1 / 2`
  have hexp_bound : (8 / Real.log X) * ∑ q ∈ T, Real.log q / q ≤ 1 / 2 := by
    have hsub : T ⊆ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime := by
      intro q hq
      have h := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
    have hsum_le : ∑ q ∈ T, Real.log q / q ≤ 2 * (1 + Real.log Y) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ =>
        div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q))).trans
        (sum_prime_log_div_le hY2)
    have hlogY : Real.log Y = (1 / 40 : ℝ) * Real.log X := by
      dsimp only [Y]; rw [Real.log_rpow hXpos]
    rw [hlogY] at hsum_le
    calc (8 / Real.log X) * ∑ q ∈ T, Real.log q / q
        ≤ (8 / Real.log X) * (2 * (1 + (1 / 40 : ℝ) * Real.log X)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 16 / Real.log X + 2 / 5 := by field_simp; ring
      _ ≤ 16 / 160 + 2 / 5 := by
          gcongr
      _ = 1 / 2 := by norm_num
  have hexp_half : Real.exp (-2) * Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (-2 + (8 / Real.log X) * ∑ q ∈ T, Real.log q / q) ≤ Real.exp (-(3 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (3 / 2 : ℝ)])
    exact h1.trans h2
  have htail_half :
      ∑ s ∈ T.powerset.filter (fun s => ¬ ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
        ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
    have hprod_nn : 0 ≤ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc _ ≤ Real.exp (-2) * ∏ q ∈ T, (1 + (q : ℝ) ^ (δ - 1)) := htail_le
      _ ≤ Real.exp (-2) * (Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q) *
            ∏ q ∈ T, (1 + (q : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hratio_prod (Real.exp_pos _).le
      _ = (Real.exp (-2) * Real.exp ((8 / Real.log X) * ∑ q ∈ T, Real.log q / q)) *
            ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by ring
      _ ≤ (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hexp_half hprod_nn
  -- Subtract from full sum
  have hsplit := Finset.sum_filter_add_sum_filter_not T.powerset
    (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ))
    (fun s => ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹)
  have hmain_ge :
      (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) ≤
        ∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
          ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := by
    linarith
  -- Lower bound `∏ q ∈ T, (1 + q⁻¹) ≥ exp(-1) * exp(∑ q ∈ T, q⁻¹)`
  have hprod_lower : Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) ≤
      ∏ q ∈ T, (1 + (q : ℝ)⁻¹) := by
    have hsq_sum : ∑ q ∈ T, (q : ℝ)⁻¹ ^ 2 ≤ 1 := by
      have h := sum_reciprocal_sq_injective_le T (fun q : ℕ => q) Function.injective_id one_pos
        (fun q hq => (hT_prime q hq).one_lt)
      simpa [one_div, inv_pow] using h
    calc Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)
        = Real.exp ((∑ q ∈ T, (q : ℝ)⁻¹) - 1) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((∑ q ∈ T, (q : ℝ)⁻¹) - ∑ q ∈ T, (q : ℝ)⁻¹ ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (∑ q ∈ T, ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2)) := by rw [Finset.sum_sub_distrib]
      _ = ∏ q ∈ T, Real.exp ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2) := Real.exp_sum _ _
      _ ≤ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
            (fun q _ => exp_sub_sq_le_one_add (inv_nonneg.mpr (Nat.cast_nonneg q)))
  calc (1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)
      = (1 / 2 : ℝ) * (Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := by ring
    _ ≤ (1 / 2 : ℝ) * ∏ q ∈ T, (1 + (q : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hprod_lower (by norm_num)
    _ ≤ _ := hmain_ge

private lemma smooth_card_ge_rankin {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (1 / 40 : ℝ)
      let T := (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p)
      (X / (4 * Real.log X)) *
        (∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
          ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹) ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p).card : ℝ) := by
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp (card_SpSet_lower hp hp8)
  have hev_small : ∀ᶠ X : ℝ in atTop,
      X ^ (1 / 40 : ℝ) ≤ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ) / Real.log X := by
    have hlog := eventually_log_rpow_le_rpow (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    filter_upwards [eventually_ge_atTop ((12 : ℝ) ^ (10 : ℝ)), hlog] with X hX hlogX
    have hX1 : 1 < X := by
      have : (1 : ℝ) < (12 : ℝ) ^ (10 : ℝ) := by norm_num
      linarith
    have hXpos : 0 < X := by linarith
    have hlogpos : 0 < Real.log X := Real.log_pos hX1
    have h12 : (12 : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
      calc (12 : ℝ) = ((12 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ X ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
    have hlog1 : Real.log X ≤ X ^ (1 / 4 : ℝ) := by simpa only [Real.rpow_one] using hlogX
    rw [le_div_iff₀ hlogpos]
    calc X ^ (1 / 40 : ℝ) * Real.log X
        ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog1 (by positivity)
      _ = (1 / 12 : ℝ) * (12 * X ^ (11 / 40 : ℝ)) := by
          rw [← Real.rpow_add hXpos]; norm_num; ring
      _ ≤ (1 / 12 : ℝ) * (X ^ (1 / 10 : ℝ) * X ^ (11 / 40 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hXpos.le (11 / 40 : ℝ))
          linarith
      _ = (1 / 12 : ℝ) * X ^ (15 / 40 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : (15 / 40 : ℝ) ≤ 1 / 2)
          linarith
  filter_upwards [eventually_ge_atTop (max (max Z₀ 2 ^ 2) 4), hev_small] with X hX hsmall
  intro Y T
  have hX4 : 4 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrtX_ge : max Z₀ 2 ≤ X ^ (1 / 2 : ℝ) := by
    have h1 : (max Z₀ 2) ^ 2 ≤ X := (le_max_left _ _).trans hX
    have hnn : 0 ≤ max Z₀ 2 := le_trans (by norm_num) (le_max_right Z₀ 2)
    calc max Z₀ 2 = ((max Z₀ 2) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
      _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
  let S_low := T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ))
  let F : Finset ℕ → Finset ℕ := fun s =>
    (Finset.Ioc ⌊Y⌋₊ ⌊X / ((∏ q ∈ s, q : ℕ) : ℝ)⌋₊).filter (· ∈ SpSet p)
  let Pairs := S_low.sigma F
  let Smooth := (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p
  let Φ : (s : Finset ℕ) × ℕ → ℕ := fun sr => (∏ q ∈ sr.1, q) * sr.2
  have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hT_Sp : ∀ q ∈ T, q ∈ SpSet p := fun q hq => (Finset.mem_filter.mp hq).2
  have hT_le : ∀ q ∈ T, q ≤ ⌊Y⌋₊ := fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hΦ_mem : ∀ sr ∈ Pairs, Φ sr ∈ Smooth := by
    rintro ⟨s, r⟩ hsr
    obtain ⟨hs, hr⟩ := Finset.mem_sigma.mp hsr
    have hsT : s ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    obtain ⟨hpf_s, hsqf_s, hpos_s⟩ := prod_primes_props fun q hq => hT_prime q (hsT hq)
    obtain ⟨hrI, hrSp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrgt, hrle⟩ := Finset.mem_Ioc.mp hrI
    have hr_prime : r.Prime := hrSp.1
    have hr_not_s : r ∉ s := fun h => not_lt_of_ge (hT_le r (hsT h)) hrgt
    have hndvd : ¬ r ∣ ∏ q ∈ s, q := by
      intro hdvd
      have hmem : r ∈ (∏ q ∈ s, q).primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hdvd, hpos_s.ne'⟩
      rw [hpf_s] at hmem
      exact hr_not_s hmem
    have hcop : Nat.Coprime (∏ q ∈ s, q) r := (hr_prime.coprime_iff_not_dvd.mpr hndvd).symm
    have hprod_le_X : (((∏ q ∈ s, q) * r : ℕ) : ℝ) ≤ X := by
      have hmpos : (0 : ℝ) < (∏ q ∈ s, q : ℕ) := by exact_mod_cast hpos_s
      have hrle' : (r : ℝ) ≤ X / (∏ q ∈ s, q : ℕ) :=
        (Nat.le_floor_iff (div_nonneg hXpos.le hmpos.le)).mp hrle
      rw [Nat.cast_mul]
      exact (le_div_iff₀' hmpos).mp hrle'
    have h1lt : 1 < (∏ q ∈ s, q) * r := by
      have : 1 * 2 ≤ (∏ q ∈ s, q) * r := Nat.mul_le_mul hpos_s hr_prime.two_le
      omega
    have hsqf : Squarefree ((∏ q ∈ s, q) * r) :=
      Nat.squarefree_mul_iff.mpr ⟨hcop, hsqf_s, hr_prime.squarefree⟩
    have hpf : ((∏ q ∈ s, q) * r).primeFactors = insert r s := by
      rw [Nat.primeFactors_mul hpos_s.ne' hr_prime.ne_zero, hpf_s, hr_prime.primeFactors]
      ext q
      simp [Finset.mem_insert]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.le_of_lt h1lt, Nat.le_floor hprod_le_X⟩, h1lt, hsqf, ?_⟩
    intro q hq
    rw [hpf, Finset.mem_insert] at hq
    rcases hq with rfl | hqs
    · exact hrSp
    · exact hT_Sp q (hsT hqs)
  have hΦ_inj : Set.InjOn Φ (Pairs : Set ((s : Finset ℕ) × ℕ)) := by
    rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
    obtain ⟨hs₁, hr₁⟩ := Finset.mem_sigma.mp h₁
    obtain ⟨hs₂, hr₂⟩ := Finset.mem_sigma.mp h₂
    have hs₁T : s₁ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1
    have hs₂T : s₂ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1
    obtain ⟨hpf₁, _, hpos₁⟩ := prod_primes_props fun q hq => hT_prime q (hs₁T hq)
    obtain ⟨hpf₂, _, hpos₂⟩ := prod_primes_props fun q hq => hT_prime q (hs₂T hq)
    have hr₁_gt : ⌊Y⌋₊ < r₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1
    have hr₂_gt : ⌊Y⌋₊ < r₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂).1).1
    have hr₁_p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂_p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hpf_eq : insert r₁ s₁ = insert r₂ s₂ := by
      have h1 : ((∏ q ∈ s₁, q) * r₁).primeFactors = insert r₁ s₁ := by
        rw [Nat.primeFactors_mul hpos₁.ne' hr₁_p.ne_zero, hpf₁, hr₁_p.primeFactors]
        ext q; simp [Finset.mem_insert]
      have h2 : ((∏ q ∈ s₂, q) * r₂).primeFactors = insert r₂ s₂ := by
        rw [Nat.primeFactors_mul hpos₂.ne' hr₂_p.ne_zero, hpf₂, hr₂_p.primeFactors]
        ext q; simp [Finset.mem_insert]
      rw [← h1, ← h2]
      exact congrArg Nat.primeFactors heq
    have hr₁_eq : r₁ = r₂ := by
      have h1mem : r₁ ∈ insert r₂ s₂ := hpf_eq ▸ Finset.mem_insert_self r₁ s₁
      have h2mem : r₂ ∈ insert r₁ s₁ := hpf_eq.symm ▸ Finset.mem_insert_self r₂ s₂
      rcases Finset.mem_insert.mp h1mem with h | h
      · exact h
      · exfalso; exact not_lt_of_ge (hT_le r₁ (hs₂T h)) hr₁_gt
    subst hr₁_eq
    have hr_not₁ : r₁ ∉ s₁ := fun h => not_lt_of_ge (hT_le r₁ (hs₁T h)) hr₁_gt
    have hr_not₂ : r₁ ∉ s₂ := fun h => not_lt_of_ge (hT_le r₁ (hs₂T h)) hr₂_gt
    have hs_eq : s₁ = s₂ := by
      have h := congrArg (fun u => Finset.erase u r₁) hpf_eq
      rwa [Finset.erase_insert hr_not₁, Finset.erase_insert hr_not₂] at h
    subst hs_eq
    rfl
  have hcard_le : Pairs.card ≤ Smooth.card :=
    Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
  have hcard_eq : (Pairs.card : ℝ) = ∑ s ∈ S_low, ((F s).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
  have hterm_ge : ∀ s ∈ S_low,
      (X / (4 * Real.log X)) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ ≤ ((F s).card : ℝ) := by
    intro s hs
    have hsT : s ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hm_le : ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := (Finset.mem_filter.mp hs).2
    obtain ⟨_, _, hpos_s⟩ := prod_primes_props fun q hq => hT_prime q (hsT hq)
    have hm_pos : (0 : ℝ) < (∏ q ∈ s, q : ℕ) := by exact_mod_cast hpos_s
    have hm_one : (1 : ℝ) ≤ (∏ q ∈ s, q : ℕ) := by exact_mod_cast hpos_s
    let Z : ℝ := X / ((∏ q ∈ s, q : ℕ) : ℝ)
    have hZ_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ Z := by
      dsimp only [Z]
      rw [le_div_iff₀ hm_pos]
      calc X ^ (1 / 2 : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)
          ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = X := by rw [← Real.rpow_add hXpos]; norm_num
    have hZ_ge_Z₀ : Z₀ ≤ Z := ((le_max_left Z₀ 2).trans hsqrtX_ge).trans hZ_ge_sqrt
    have hZ_ge_2 : 2 ≤ Z := ((le_max_right Z₀ 2).trans hsqrtX_ge).trans hZ_ge_sqrt
    have hZ_le_X : Z ≤ X := div_le_self hXpos.le hm_one
    have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
    have hlogZ_le : Real.log Z ≤ Real.log X := Real.log_le_log (by linarith) hZ_le_X
    have hcard_Z : (1 / 3 : ℝ) * Z / Real.log X ≤
        (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) := by
      calc (1 / 3 : ℝ) * Z / Real.log X
          ≤ (1 / 3 : ℝ) * Z / Real.log Z :=
            div_le_div_of_nonneg_left (by positivity) hlogZ_pos hlogZ_le
        _ ≤ (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) := hZ₀ Z hZ_ge_Z₀
    have hsub_card : (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) - (⌊Y⌋₊ : ℝ) ≤
        ((F s).card : ℝ) := by
      have hY_le_Z : ⌊Y⌋₊ ≤ ⌊Z⌋₊ := by
        apply Nat.floor_le_floor
        have hY_le_sqrt : Y ≤ X ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact hY_le_sqrt.trans hZ_ge_sqrt
      have hunion : (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p) ⊆
          (Finset.Ioc 0 ⌊Y⌋₊) ∪ F s := by
        intro q hq
        obtain ⟨hqI, hqSp⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq0, hqZ⟩ := Finset.mem_Ioc.mp hqI
        rw [Finset.mem_union]
        by_cases hqY : q ≤ ⌊Y⌋₊
        · left; exact Finset.mem_Ioc.mpr ⟨hq0, hqY⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge hqY, hqZ⟩, hqSp⟩
      have hcle : ((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card ≤
          (Finset.Ioc 0 ⌊Y⌋₊).card + (F s).card :=
        (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
      have hcard_Ioc : (Finset.Ioc 0 ⌊Y⌋₊).card = ⌊Y⌋₊ := by simp
      rw [hcard_Ioc] at hcle
      have hcleR : (((Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ SpSet p)).card : ℝ) ≤
          (⌊Y⌋₊ : ℝ) + ((F s).card : ℝ) := by exact_mod_cast hcle
      linarith
    have hflY : (⌊Y⌋₊ : ℝ) ≤ (1 / 12 : ℝ) * Z / Real.log X := by
      calc (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
        _ ≤ (1 / 12 : ℝ) * X ^ (1 / 2 : ℝ) / Real.log X := hsmall
        _ ≤ (1 / 12 : ℝ) * Z / Real.log X := by gcongr
    have hfinal : (X / (4 * Real.log X)) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) * Z / Real.log X := by
      dsimp only [Z]; field_simp
    have hdiff_eq : (1 / 3 : ℝ) * Z / Real.log X - (1 / 12 : ℝ) * Z / Real.log X =
        (1 / 4 : ℝ) * Z / Real.log X := by ring
    rw [hfinal]
    linarith
  calc (X / (4 * Real.log X)) * ∑ s ∈ S_low, ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹
      = ∑ s ∈ S_low, (X / (4 * Real.log X)) * ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹ := Finset.mul_sum _ _ _
    _ ≤ ∑ s ∈ S_low, ((F s).card : ℝ) := Finset.sum_le_sum hterm_ge
    _ = (Pairs.card : ℝ) := hcard_eq.symm
    _ ≤ (Smooth.card : ℝ) := by exact_mod_cast hcard_le

end RankinSmooth

/-! ### Section 6: Divergence over primes `p ≡ 3 (mod 8)` and Exported Theorem 3 -/

section Divergence

private lemma card_primes_three_mod_eight_lower :
    ∀ᶠ x : ℝ in atTop,
      (1 / 7 : ℝ) * x / Real.log x ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p).card : ℝ) := by
  have hchars : ∀ χ : DirichletCharacter ℂ 8,
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
        ‖primeCharacterError x χ‖ ≤ C * x / (Real.log x) ^ 2 :=
    fun χ => primeCharacterError_eventually_bound (by norm_num : 0 < 8) χ
  choose C_fun _hC_pos hC_ev using hchars
  let C_tot : ℝ := ∑ χ : DirichletCharacter ℂ 8, C_fun χ
  have hsum_ev : ∀ᶠ x : ℝ in atTop,
      ∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖ ≤
        C_tot * x / (Real.log x) ^ 2 := by
    have hall : ∀ᶠ x : ℝ in atTop,
        ∀ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖ ≤ C_fun χ * x / (Real.log x) ^ 2 :=
      eventually_all.mpr hC_ev
    filter_upwards [hall] with x hx
    calc ∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖
        ≤ ∑ χ : DirichletCharacter ℂ 8, C_fun χ * x / (Real.log x) ^ 2 :=
          Finset.sum_le_sum fun χ _ => hx χ
      _ = C_tot * x / (Real.log x) ^ 2 := by
          dsimp only [C_tot]
          rw [Finset.sum_mul, Finset.sum_div]
  have hev_log : ∀ᶠ x : ℝ in atTop, 20 * C_tot ≤ (Real.log x) ^ 2 := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.sqrt (max (20 * C_tot) 0) + 1))] with x hx
    have h1 : Real.sqrt (max (20 * C_tot) 0) + 1 ≤ Real.log x := by
      rw [← Real.log_exp (Real.sqrt (max (20 * C_tot) 0) + 1)]
      exact Real.log_le_log (Real.exp_pos _) hx
    have hsq : Real.sqrt (max (20 * C_tot) 0) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rw [Real.sq_sqrt (le_max_right _ _)] at hsq
    exact (le_max_left _ _).trans hsq
  filter_upwards [eventually_ge_atTop (max (Real.exp 7) (440 * Real.log 11)),
    hsum_ev, hev_log, eventually_two_sqrt_mul_log_le] with x hx hsum hlogsq hsq
  have hxexp7 : Real.exp 7 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 7).trans_le hxexp7
  have hlogx_ge7 : 7 ≤ Real.log x := by
    rw [← Real.log_exp 7]
    exact Real.log_le_log (Real.exp_pos 7) hxexp7
  have hlogx_pos : 0 < Real.log x := by linarith
  have htot8 : Nat.totient 8 = 4 := by decide
  have horth := endpointClassError_le_character_sum x (q := 8) (c := 3)
    (by norm_num) (by norm_num) (by decide)
  rw [htot8] at horth
  have hres_ge : (1 / 5 : ℝ) * x ≤ residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ 8 3 := by
    have herr : (∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖) / (4 : ℝ) ≤ x / 20 := by
      have h1 : C_tot * x / (Real.log x) ^ 2 ≤ x / 5 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogx_pos) (by norm_num : (0 : ℝ) < 5)]
        nlinarith
      have h2 : ∑ χ : DirichletCharacter ℂ 8, ‖primeCharacterError x χ‖ ≤ x / 5 := hsum.trans h1
      linarith
    have hlow := (abs_le.mp horth).1
    norm_num at hlow
    linarith
  -- Strip non-primes and primes < 11
  have hnonprime :
      residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ 8 3 -
        ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p ≤
        2 * Real.sqrt x * Real.log x := by
    unfold residuePrefix residueSlice
    have hsplit :
        (∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p) =
        ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3),
          ArithmeticFunction.vonMangoldt n := by
      have h1 : ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p =
          ∑ n ∈ ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt n := by
        have hset : (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3) =
            ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)).filter Nat.Prime := by
          ext n; simp only [Finset.mem_filter]; tauto
        rw [hset]
        apply Finset.sum_congr rfl
        intro p hp
        exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
      have h2 : (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3) =
          ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)).filter (fun n => ¬n.Prime) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not
        ((Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % 8 = 3)) Nat.Prime]
      ring
    rw [hsplit]
    have hsub : (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3) ⊆
        (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime) := by
      intro n hn
      obtain ⟨hI, hnp, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hI, hnp⟩
    have hpsi_sub : ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n = Chebyshev.psi x - Chebyshev.theta x := by
      have hth : Chebyshev.theta x = ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt n := by
        unfold Chebyshev.theta
        apply Finset.sum_congr rfl
        intro q hq
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hq).2]
      unfold Chebyshev.psi
      rw [hth, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 ⌊x⌋₊) Nat.Prime]
      ring
    calc ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime ∧ n % 8 = 3),
            ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬n.Prime),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = Chebyshev.psi x - Chebyshev.theta x := hpsi_sub
      _ ≤ |Chebyshev.psi x - Chebyshev.theta x| := le_abs_self _
      _ ≤ 2 * Real.sqrt x * Real.log x :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith [Real.add_one_le_exp (7 : ℝ)])
  have hsmall_primes :
      (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p) -
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p) ≤
        11 * Real.log 11 := by
    have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := rfl
    rw [hIoc]
    have hsplit :
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3), Real.log p) -
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p) =
        ∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)).filter (fun p => ¬11 ≤ p),
          Real.log p := by
      have hset : (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p) =
          ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)).filter (fun p => 11 ≤ p) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [hset, ← Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)) (fun p => 11 ≤ p)]
      ring
    rw [hsplit]
    have hsub : ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3)).filter (fun p => ¬11 ≤ p) ⊆
        Finset.Icc 1 11 := by
      intro p hp
      have h := Finset.mem_filter.mp hp
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp h.1).1
      exact Finset.mem_Icc.mpr ⟨hI.1, by omega⟩
    calc _ ≤ ∑ p ∈ Finset.Icc (1 : ℕ) 11, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
      _ ≤ ∑ _p ∈ Finset.Icc (1 : ℕ) 11, Real.log 11 :=
          Finset.sum_le_sum fun p hp =>
            Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hp).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hp).2)
      _ = 11 * Real.log 11 := by simp
  have h2sqrt : 2 * Real.sqrt x * Real.log x ≤ x / 40 := by
    have h40 : (40 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith
    calc 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := hsq
      _ ≤ x / 40 := div_le_div_of_nonneg_left hxpos.le (by norm_num) h40
  have h11 : 11 * Real.log 11 ≤ x / 40 := by
    have : 440 * Real.log 11 ≤ x := (le_max_right _ _).trans hx
    linarith
  have hsum_ge : (1 / 7 : ℝ) * x ≤
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p := by
    linarith
  have hsum_le :
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log p ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p).card : ℝ) *
          Real.log x := by
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), Real.log x := by
          apply Finset.sum_le_sum
          intro p hp
          have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Real.log_le_log (by exact_mod_cast hI.1) ((Nat.le_floor_iff hxpos.le).mp hI.2)
      _ = _ := by simp
  exact (div_le_iff₀ hlogx_pos).mpr (hsum_ge.trans hsum_le)

end Divergence

/-! ### Exported Theorem 3: Divergent Smooth Lower Bound -/

/-- Lower bound on `SpSet p`-smooth squarefree integers `n ∈ (1, X]` with divergent sum of constants
over primes `p ≡ 3 (mod 8)`, `p ≥ 11`. -/
theorem exists_smooth_lower_bound_divergent :
    ∃ c : ℕ → ℝ,
      (∀ p, p.Prime → p % 8 = 3 → 11 ≤ p → 0 < c p) ∧
      (∀ B : ℝ, ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p) ∧
        B < ∑ p ∈ P, c p) ∧
      (∀ p, p.Prime → p % 8 = 3 → 11 ≤ p → ∀ᶠ X : ℝ in Filter.atTop,
        c p * (X / Real.sqrt (Real.log X)) ≤
          (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
            1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p).card : ℝ)) := by
  obtain ⟨C_abs, hharm⟩ := harmonic_SpSet_lower_uniform
  let c₀ : ℝ := (1 / 8 : ℝ) * Real.exp (-1 - C_abs) / Real.sqrt 40
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let c : ℕ → ℝ := fun p => c₀ * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  refine ⟨c, ?_, ?_, ?_⟩
  · -- Positivity
    intro p _ _ _
    dsimp only [c]
    exact mul_pos hc₀ (Real.rpow_pos_of_pos (by positivity) _)
  · -- Divergence over primes `p ≡ 3 (mod 8)`, `p ≥ 11`
    intro B
    have hlog := eventually_log_rpow_le_rpow (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
    have hev : ∀ᶠ x : ℝ in atTop,
        B < ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), c p := by
      filter_upwards [card_primes_three_mod_eight_lower, hlog,
        eventually_ge_atTop (max 2 ((14 * (max B 0 + 1) / c₀) ^ 2))] with x hcard hlogx hx
      have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
      have hxpos : 0 < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
      let P := (Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p)
      have hterm : ∀ p ∈ P, c₀ * (x + 1) ^ (-(1 / 4 : ℝ)) ≤ c p := by
        intro p hp
        dsimp only [c]
        have hpx : (p : ℝ) ≤ x :=
          (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        refine mul_le_mul_of_nonneg_left ?_ hc₀.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hsum_ge : (P.card : ℝ) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ))) ≤ ∑ p ∈ P, c p := by
        calc (P.card : ℝ) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ)))
            = ∑ _p ∈ P, c₀ * (x + 1) ^ (-(1 / 4 : ℝ)) := by simp
          _ ≤ ∑ p ∈ P, c p := Finset.sum_le_sum hterm
      have hlog1 : Real.log x ≤ x ^ (1 / 4 : ℝ) := by simpa only [Real.rpow_one] using hlogx
      have hx1_le : (x + 1) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 4 : ℝ) := by
        have h1 : x + 1 ≤ 2 * x := by linarith
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc (x + 1) ^ (1 / 4 : ℝ) ≤ (2 * x) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hxpos.le
          _ ≤ 2 * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      have hprod_le : Real.log x * (x + 1) ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
        calc Real.log x * (x + 1) ^ (1 / 4 : ℝ)
            ≤ x ^ (1 / 4 : ℝ) * (2 * x ^ (1 / 4 : ℝ)) :=
              mul_le_mul hlog1 hx1_le (by positivity) (by positivity)
          _ = 2 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
          _ = 2 * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      have hsqrt_ge : 14 * (max B 0 + 1) / c₀ ≤ x ^ (1 / 2 : ℝ) := by
        have h1 : (14 * (max B 0 + 1) / c₀) ^ 2 ≤ x := (le_max_right _ _).trans hx
        have hnn : 0 ≤ 14 * (max B 0 + 1) / c₀ := by positivity
        calc 14 * (max B 0 + 1) / c₀ = ((14 * (max B 0 + 1) / c₀) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
          _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num)
      have hdiv_ge : (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) ≤
          x / Real.log x * (x + 1) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
        rw [le_div_iff₀ (mul_pos hlogpos (Real.rpow_pos_of_pos (by positivity) _))]
        calc (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * (Real.log x * (x + 1) ^ (1 / 4 : ℝ))
            ≤ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) * (2 * x ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
          _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      have hfinal : max B 0 + 1 ≤ ∑ p ∈ P, c p := by
        calc max B 0 + 1
            = (c₀ / 14) * (14 * (max B 0 + 1) / c₀) := by field_simp
          _ ≤ (c₀ / 14) * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
          _ = (c₀ / 7) * ((1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
          _ ≤ (c₀ / 7) * (x / Real.log x * (x + 1) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
          _ = ((1 / 7 : ℝ) * x / Real.log x) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ))) := by ring
          _ ≤ (P.card : ℝ) * (c₀ * (x + 1) ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ ≤ ∑ p ∈ P, c p := hsum_ge
      have : B < max B 0 + 1 := by linarith [le_max_left B 0]
      exact this.trans_le hfinal
    obtain ⟨x, hx⟩ := hev.exists
    refine ⟨(Finset.Icc 1 ⌊x⌋₊).filter (fun p => p.Prime ∧ p % 8 = 3 ∧ 11 ≤ p), ?_, hx⟩
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  · -- Smooth count lower bound for each prime `p ≡ 3 (mod 8)`, `p ≥ 11`
    intro p hp hp8 hp11
    have hY_tend : Tendsto (fun X : ℝ => X ^ (1 / 40 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)
    have hharm_X := hY_tend.eventually (hharm p hp hp8 hp11)
    filter_upwards [smooth_card_ge_rankin hp hp8, hharm_X,
      eventually_ge_atTop (Real.exp 160)] with X hrank hsum hX
    have hlogX : 160 ≤ Real.log X := by
      rw [← Real.log_exp 160]
      exact Real.log_le_log (Real.exp_pos 160) hX
    have hXpos : 0 < X := (Real.exp_pos 160).trans_le hX
    have hlogX_pos : 0 < Real.log X := by linarith
    let Y := X ^ (1 / 40 : ℝ)
    let T := (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ SpSet p)
    have hrank_aux := rankin_sum_lower_aux (p := p) hX
    have hlogY : Real.log Y = (1 / 40 : ℝ) * Real.log X := by
      dsimp only [Y]; rw [Real.log_rpow hXpos]
    have hlogY_pos : 0 < Real.log Y := by rw [hlogY]; linarith
    have hexp_ge :
        Real.exp (-C_abs) * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * (Real.sqrt (Real.log X) / Real.sqrt 40) ≤
          Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) := by
      have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      calc Real.exp (-C_abs) * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
              (Real.sqrt (Real.log X) / Real.sqrt 40)
          = Real.exp (-C_abs) * Real.exp (-(1 / 4 : ℝ) * Real.log ((p : ℝ) + 1)) *
              Real.exp ((1 / 2 : ℝ) * Real.log (Real.log Y)) := by
            have h1 : ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) =
                Real.exp (-(1 / 4 : ℝ) * Real.log ((p : ℝ) + 1)) := by
              rw [Real.rpow_def_of_pos hp1]; congr 1; ring
            have h2 : Real.sqrt (Real.log X) / Real.sqrt 40 =
                Real.exp ((1 / 2 : ℝ) * Real.log (Real.log Y)) := by
              rw [← Real.sqrt_div hlogX_pos.le, Real.sqrt_eq_rpow,
                Real.rpow_def_of_pos (div_pos hlogX_pos (by norm_num : (0 : ℝ) < 40))]
              congr 1
              rw [hlogY, show Real.log X / 40 = 1 / 40 * Real.log X by ring]
              ring
            rw [h1, h2]
        _ = Real.exp ((1 / 2 : ℝ) * Real.log (Real.log Y) -
              (1 / 4 : ℝ) * Real.log ((p : ℝ) + 1) - C_abs) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (∑ q ∈ T, (q : ℝ)⁻¹) := Real.exp_le_exp.mpr hsum
    have hmain :
        c p * (X / Real.sqrt (Real.log X)) ≤
          (X / (4 * Real.log X)) *
            ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := by
      calc c p * (X / Real.sqrt (Real.log X))
          = (X / (4 * Real.log X)) * ((1 / 2 : ℝ) * Real.exp (-1) *
              (Real.exp (-C_abs) * ((p : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
                (Real.sqrt (Real.log X) / Real.sqrt 40))) := by
            dsimp only [c, c₀]
            have hs0 : Real.sqrt (Real.log X) ≠ 0 := (Real.sqrt_pos.mpr hlogX_pos).ne'
            have hexp_split : Real.exp (-1 - C_abs) = Real.exp (-1) * Real.exp (-C_abs) := by
              rw [← Real.exp_add]; congr 1
            have hdiv : Real.sqrt (Real.log X) / Real.log X = (Real.sqrt (Real.log X))⁻¹ := by
              rw [div_eq_iff hlogX_pos.ne', eq_inv_mul_iff_mul_eq₀ hs0,
                Real.mul_self_sqrt hlogX_pos.le]
            rw [hexp_split, div_eq_mul_inv X (Real.sqrt (Real.log X)), ← hdiv]
            ring
        _ ≤ (X / (4 * Real.log X)) *
              ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    calc c p * (X / Real.sqrt (Real.log X))
        ≤ (X / (4 * Real.log X)) *
            ((1 / 2 : ℝ) * Real.exp (-1) * Real.exp (∑ q ∈ T, (q : ℝ)⁻¹)) := hmain
      _ ≤ (X / (4 * Real.log X)) *
            (∑ s ∈ T.powerset.filter (fun s => ((∏ q ∈ s, q : ℕ) : ℝ) ≤ X ^ (1 / 2 : ℝ)),
              ((∏ q ∈ s, q : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hrank_aux (by positivity)
      _ ≤ _ := hrank

end JSP000898
