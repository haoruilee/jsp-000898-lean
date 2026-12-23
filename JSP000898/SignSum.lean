module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.Complex


/-!
# Discrete Fourier Sign-Sum Lemma in an Odd-Order Finite Abelian Group

This module proves `JSP000898.exists_sign_prod_eq_one`: for any finite abelian group `G` of odd
order, there exists `M : ℕ` (depending only on `G`) such that any finite family `g : ι → G` for
which every non-trivial character `χ : G →* ℂˣ` satisfies `χ (g i) ≠ 1` at least `M` times
admits signs `ε : ι → ℤ` (`ε i = 1 ∨ ε i = -1`) with `∏ i, (g i) ^ (ε i) = 1`.
-/

@[expose] public section

namespace JSP000898

open scoped Classical

private def signInt (b : Bool) : ℤ :=
  if b then 1 else -1

private lemma signInt_eq_one_or_neg_one (b : Bool) : signInt b = 1 ∨ signInt b = -1 := by
  cases b <;> simp [signInt]

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  HasEnoughRootsOfUnity.of_card_le (le_of_eq (Complex.card_rootsOfUnity n).symm)

private lemma norm_avg_add_inv_eq_abs_re {n : ℕ} [NeZero n] {z : ℂˣ}
    (hz : z ∈ rootsOfUnity n ℂ) :
    ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ = |(z : ℂ).re| := by
  have hconj : starRingEnd ℂ (z : ℂ) = ((z⁻¹ : ℂˣ) : ℂ) := Complex.conj_rootsOfUnity hz
  have havg : (((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2 = (((z : ℂ).re : ℝ) : ℂ) := by
    rw [← hconj]
    apply Complex.ext
    · simp
    · simp
  rw [havg, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_avg_add_inv_le_one {n : ℕ} [NeZero n] {z : ℂˣ}
    (hz : z ∈ rootsOfUnity n ℂ) :
    ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ ≤ 1 := by
  rw [norm_avg_add_inv_eq_abs_re hz]
  have hnorm : ‖(z : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity hz
  exact (Complex.abs_re_le_norm (z : ℂ)).trans hnorm.le

private lemma norm_avg_add_inv_lt_one_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    {z : ℂˣ} (hz : z ∈ rootsOfUnity n ℂ) (hne : z ≠ 1) :
    ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ < 1 := by
  have hle : ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ ≤ 1 := norm_avg_add_inv_le_one hz
  refine lt_of_le_of_ne hle ?_
  rw [norm_avg_add_inv_eq_abs_re hz]
  intro habs
  have hnorm : ‖(z : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity hz
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h1 : Complex.normSq (z : ℂ) = ‖(z : ℂ)‖ ^ 2 := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [hnorm, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have hre_sq : (z : ℂ).re ^ 2 = 1 := by
    have := congrArg (fun x : ℝ => x ^ 2) habs
    simpa [sq_abs] using this
  have him : (z : ℂ).im = 0 := by nlinarith
  rcases eq_or_eq_neg_of_abs_eq habs with hre1 | hre_neg1
  · apply hne
    apply Units.ext
    apply Complex.ext
    · simp [hre1]
    · simp [him]
  · have hval : (z : ℂ) = -1 := by
      apply Complex.ext
      · simp [hre_neg1]
      · simp [him]
    rw [_root_.mem_rootsOfUnity] at hz
    have hpow : ((z : ℂ)) ^ n = 1 := by
      have := congrArg (fun u : ℂˣ => (u : ℂ)) hz
      simpa [Units.val_pow_eq_pow_val] using this
    rw [hval, hodd.neg_one_pow] at hpow
    norm_num at hpow

private lemma exists_uniform_root_bound {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z : ℂˣ, z ∈ rootsOfUnity n ℂ → z ≠ 1 →
        ‖(((z : ℂˣ) : ℂ) + (((z⁻¹ : ℂˣ) : ℂ))) / 2‖ ≤ r := by
  have : HasEnoughRootsOfUnity ℂ n := hasEnoughRootsOfUnity_complex n
  have : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite (rootsOfUnity n ℂ)
  let S : Finset (rootsOfUnity n ℂ) := Finset.univ.filter fun u => (u : ℂˣ) ≠ 1
  by_cases hS : S.Nonempty
  · let f : rootsOfUnity n ℂ → ℝ :=
      fun u => ‖((((u : ℂˣ) : ℂ) + ((((u : ℂˣ)⁻¹ : ℂˣ) : ℂ)))) / 2‖
    refine ⟨S.sup' hS f, ?_, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hS
      exact (norm_nonneg _).trans (Finset.le_sup' f hu)
    · rw [Finset.sup'_lt_iff]
      intro u hu
      have hne : (u : ℂˣ) ≠ 1 := (Finset.mem_filter.mp hu).2
      exact norm_avg_add_inv_lt_one_of_odd hodd u.2 hne
    · intro z hz hne
      have hmem : (⟨z, hz⟩ : rootsOfUnity n ℂ) ∈ S := by
        simp [S, hne]
      exact Finset.le_sup' f hmem
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro z hz hne
    exfalso
    exact hS ⟨⟨z, hz⟩, by simp [S, hne]⟩

private lemma sum_char_apply
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [HasEnoughRootsOfUnity ℂ (Monoid.exponent G)] [Fintype (G →* ℂˣ)]
    (x : G) :
    ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) =
      if x = 1 then (Fintype.card (G →* ℂˣ) : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    simp
  · obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    have hne : ((χ₀ x : ℂˣ) : ℂ) ≠ 1 := by
      intro h
      exact hχ₀ (Units.ext h)
    have hmul :
        ((χ₀ x : ℂˣ) : ℂ) * (∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ)) =
          ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]
      calc
        ∑ χ : G →* ℂˣ, ((χ₀ x : ℂˣ) : ℂ) * ((χ x : ℂˣ) : ℂ)
            = ∑ χ : G →* ℂˣ, ((((χ₀ * χ) x : ℂˣ) : ℂ)) := by
              refine Finset.sum_congr rfl fun χ _ => ?_
              simp [MonoidHom.mul_apply, Units.val_mul]
        _ = ∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ) :=
              Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ (fun _ => rfl)
    have hsub :
        (((χ₀ x : ℂˣ) : ℂ) - 1) * (∑ χ : G →* ℂˣ, ((χ x : ℂˣ) : ℂ)) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

/-- Discrete Fourier Sign-Sum Lemma in an odd-order finite abelian group:
There exists `M : ℕ` (depending only on `G`) such that for any finite family `g : ι → G`,
if every non-trivial character `χ : G →* ℂˣ` satisfies `χ (g i) ≠ 1` for at least `M` indices `i`,
then there exist signs `ε : ι → ℤ` (`ε i = 1 ∨ ε i = -1`) such that `∏ i, (g i) ^ (ε i) = 1`. -/
theorem exists_sign_prod_eq_one
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) :
    ∃ M : ℕ, ∀ {ι : Type*} [Fintype ι] (g : ι → G),
      (∀ χ : G →* ℂˣ, χ ≠ 1 → M ≤ (Finset.univ.filter fun i => χ (g i) ≠ 1).card) →
      ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∏ i : ι, (g i) ^ (ε i) = 1 := by
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent G)
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite (G →* ℂˣ)
  obtain ⟨r, hr0, hr1, hr_bound⟩ := exists_uniform_root_bound hodd
  have hcard_pos : (0 : ℝ) < (Fintype.card (G →* ℂˣ) : ℝ) := by
    have : Nonempty (G →* ℂˣ) := ⟨1⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨M, hM_lt⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (Fintype.card (G →* ℂˣ) : ℝ) by
    positivity) hr1
  have hM_bound : (Fintype.card (G →* ℂˣ) : ℝ) * r ^ M < 1 := by
    have hmul := mul_lt_mul_of_pos_left hM_lt hcard_pos
    rwa [mul_one_div_cancel hcard_pos.ne'] at hmul
  refine ⟨M, fun {ι} _ g hcount => ?_⟩
  by_contra hno
  have hno_bool : ∀ ε : ι → Bool, ∏ i : ι, (g i) ^ signInt (ε i) ≠ 1 := by
    intro ε hprod
    exact hno ⟨fun i => signInt (ε i), fun i => signInt_eq_one_or_neg_one (ε i), hprod⟩
  let term : (G →* ℂˣ) → ℂ :=
    fun χ => ∏ i : ι, (((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2
  have hsum_zero : ∑ χ : G →* ℂˣ, term χ = 0 := by
    have hexpand :
        ∀ χ : G →* ℂˣ,
          term χ =
            ∑ ε : ι → Bool,
              ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι := by
      intro χ
      have hfactor :
          ∀ i : ι,
            (((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2 =
              ∑ b : Bool, ((χ ((g i) ^ signInt b) : ℂˣ) : ℂ) / 2 := by
        intro i
        rw [Fintype.sum_bool, ← add_div]
        simp [signInt]
      calc
        term χ = ∏ i : ι, ∑ b : Bool, ((χ ((g i) ^ signInt b) : ℂˣ) : ℂ) / 2 := by
          refine Finset.prod_congr rfl fun i _ => hfactor i
        _ = ∑ ε : ι → Bool, ∏ i : ι, ((χ ((g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / 2 :=
          Fintype.prod_sum _
        _ = ∑ ε : ι → Bool,
              ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι := by
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
          congr 1
          exact (map_prod ((Units.coeHom ℂ).comp χ) _ _).symm
    calc
      ∑ χ : G →* ℂˣ, term χ
          = ∑ χ : G →* ℂˣ,
              ∑ ε : ι → Bool,
                ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι :=
            Finset.sum_congr rfl fun χ _ => hexpand χ
      _ = ∑ ε : ι → Bool,
            ∑ χ : G →* ℂˣ,
              ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ) / (2 : ℂ) ^ Fintype.card ι :=
            Finset.sum_comm
      _ = ∑ ε : ι → Bool,
            (∑ χ : G →* ℂˣ, ((χ (∏ i : ι, (g i) ^ signInt (ε i)) : ℂˣ) : ℂ)) /
              (2 : ℂ) ^ Fintype.card ι := by
            refine Finset.sum_congr rfl fun ε _ => ?_
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun ε _ => ?_
            rw [sum_char_apply, ite_eq_right_iff.mpr (fun h => absurd h (hno_bool ε)), zero_div]
  have hterm_one : term 1 = 1 := by
    simp only [term, MonoidHom.one_apply, inv_one, Units.val_one]
    norm_num
  have hmem_root : ∀ (χ : G →* ℂˣ) (x : G), χ x ∈ rootsOfUnity (Fintype.card G) ℂ := by
    intro χ x
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]
  have hterm_bound : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖term χ‖ ≤ r ^ M := by
    intro χ hχ
    let T : Finset ι := Finset.univ.filter fun i => χ (g i) ≠ 1
    have hTM : M ≤ T.card := hcount χ hχ
    have hnorm_prod :
        ‖term χ‖ =
          (∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖) *
            (∏ i ∈ Tᶜ, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖) := by
      simp only [term, norm_prod]
      exact (Finset.prod_mul_prod_compl T _).symm
    have hT_le :
        ∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖ ≤ r ^ T.card := by
      calc
        ∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖
            ≤ ∏ _i ∈ T, r := by
              refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => ?_
              exact hr_bound (χ (g i)) (hmem_root χ (g i)) (Finset.mem_filter.mp hi).2
        _ = r ^ T.card := by rw [Finset.prod_const]
    have hTc_le :
        ∏ i ∈ Tᶜ, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖ ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_
      exact norm_avg_add_inv_le_one (hmem_root χ (g i))
    have hpow_le : r ^ T.card ≤ r ^ M := pow_le_pow_of_le_one hr0 hr1.le hTM
    rw [hnorm_prod]
    calc
      (∏ i ∈ T, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖) *
          (∏ i ∈ Tᶜ, ‖(((χ (g i) : ℂˣ) : ℂ) + (((χ (g i))⁻¹ : ℂˣ) : ℂ)) / 2‖)
          ≤ r ^ T.card * 1 :=
        mul_le_mul hT_le hTc_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hr0 _)
      _ = r ^ T.card := mul_one _
      _ ≤ r ^ M := hpow_le
  have hsum_split :
      term 1 + ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    exact hsum_zero
  have hrest_eq : ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ = -1 := by
    rw [hterm_one] at hsum_split
    exact eq_neg_of_add_eq_zero_right hsum_split
  have hrest_norm : ‖∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ‖ < 1 := by
    calc
      ‖∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, term χ‖
          ≤ ∑ χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, ‖term χ‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, r ^ M := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            exact hterm_bound χ (Finset.ne_of_mem_erase hχ)
      _ = (((Finset.univ : Finset (G →* ℂˣ)).erase 1).card : ℝ) * r ^ M := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (G →* ℂˣ) : ℝ) * r ^ M := by
            gcongr
            exact_mod_cast (Finset.card_erase_le : ((Finset.univ : Finset (G →* ℂˣ)).erase 1).card ≤
              (Finset.univ : Finset (G →* ℂˣ)).card)
      _ < 1 := hM_bound
  rw [hrest_eq, norm_neg, norm_one] at hrest_norm
  exact lt_irrefl 1 hrest_norm

end JSP000898
