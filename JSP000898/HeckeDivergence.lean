module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Nonvanishing
public import OAI.NumberTheory.Transcendence.Arith.Place.Below
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries


/-!
# Hecke Divergence and Elementary Chebyshev Exclusion Bounds

This module proves:
1. `not_summable_degOne_euler_ne_one`: For any number field `K` and any non-trivial finite-order
   Hecke character `ψ : CFT.Hecke K`, the harmonic sum of `N(v)⁻¹` over unramified degree-1
   finite places `v` with `ψ.euler v ≠ 1` diverges.
2. `card_sqf_smooth_le`: A Chebyshev upper bound on squarefree `P`-smooth integers up to `X`.
3. `excluded_sqf_smooth_little_o`: For a prime set `P` with harmonic sum
   `≤ (1/2) log(log X) + C`, any divergent subset `E ⊆ P`, and any `M : ℕ`, the count of
   squarefree `P`-smooth integers `n ≤ X` with fewer than `M` prime factors in `E` is
   `o(X / √(log X))`.
-/

@[expose] public section

namespace JSP000898

open Filter Set NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical Topology

/-! ### Part 1: Divergence of degree-1 places where `ψ.euler v ≠ 1` -/

section HeckeDivergence

variable {K : Type*} [Field K] [NumberField K]

/-- Higher-degree finite places (those whose ideal norm is not prime) have summable `N(v)⁻¹`. -/
private lemma summable_nonPrime_absNorm_inv (K : Type*) [Field K] [NumberField K] :
    Summable (fun v : FinPlace K =>
      if ¬ (v.asIdeal.absNorm).Prime then (v.asIdeal.absNorm : ℝ)⁻¹ else 0) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).mul_left
    (Module.finrank ℚ K : ℝ)
  let p (v : FinPlace K) := v.resPrime.val
  refine summable_of_sum_le (c := ∑' n : ℕ, (Module.finrank ℚ K : ℝ) * (n : ℝ) ^ (-2 : ℝ))
    (fun v => by split_ifs <;> positivity) fun S => ?_
  let S' := S.filter (fun v => ¬ (v.asIdeal.absNorm).Prime)
  have hsum_eq :
      ∑ v ∈ S, (if ¬ (v.asIdeal.absNorm).Prime then (v.asIdeal.absNorm : ℝ)⁻¹ else 0) =
        ∑ v ∈ S', (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  refine le_trans ?_ (h.sum_le_tsum (S'.image p) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (t := S'.image p) (g := p)
    (fun _ hv => Finset.mem_image_of_mem _ hv)]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hq
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((p w : ℝ) ^ (-2 : ℝ)) ?_) ?_
  · intro v hv
    have hvS' : v ∈ S' := (Finset.mem_filter.mp hv).1
    have hvp : p v = p w := (Finset.mem_filter.mp hv).2
    have hnotp : ¬ (v.asIdeal.absNorm).Prime := (Finset.mem_filter.mp hvS').2
    have hf_ge2 : 2 ≤ v.f := by
      have hfpos := v.f_pos
      by_contra hlt
      push Not at hlt
      have hf1 : v.f = 1 := by omega
      apply hnotp
      rw [v.absNorm_eq, hf1, pow_one]
      exact v.resPrime.property
    have hpow : (p w) ^ 2 ≤ v.asIdeal.absNorm := by
      rw [← hvp, v.absNorm_eq]
      exact Nat.pow_le_pow_right v.resPrime.property.pos hf_ge2
    have hpw_pos : (0 : ℝ) < (p w : ℝ) := Nat.cast_pos.mpr w.resPrime.property.pos
    have hcast : ((p w : ℝ) ^ (2 : ℕ)) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hpow
    have hinv : (v.asIdeal.absNorm : ℝ)⁻¹ ≤ ((p w : ℝ) ^ (2 : ℕ))⁻¹ :=
      inv_anti₀ (pow_pos hpw_pos 2) hcast
    simpa [Real.rpow_neg hpw_pos.le, Real.rpow_two] using hinv
  · rw [nsmul_eq_mul]
    have : Fact (p w).Prime := ⟨w.resPrime.property⟩
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    exact (Finset.card_le_card (fun _ hv => mem_pPlaces.mpr (Finset.mem_filter.mp hv).2)).trans
      (card_pPlaces_le K (p w))

/-- Elementary factor inequality: for `0 ≤ u ≤ 1/2`, `(1 + u) / (1 - u) ≤ exp (4 * u)`. -/
private lemma one_add_div_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 + u) / (1 - u) ≤ Real.exp (4 * u) := by
  have h1u : 0 < 1 - u := by linarith
  have hstep : (1 + u) / (1 - u) ≤ 1 + 4 * u := by
    rw [div_le_iff₀ h1u]
    nlinarith
  exact hstep.trans (by linarith [Real.add_one_le_exp (4 * u)])

/-- Local Euler-quotient norm bound at a finite place `v` for real `σ > 1`. -/
private lemma norm_euler_quot_le (ψ : CFT.Hecke K) (v : FinPlace K) {σ : ℝ} (hσ : 1 < σ) :
    ‖((1 : CFT.Hecke K).eulerDen v (σ : ℂ))⁻¹ / (ψ.eulerDen v (σ : ℂ))⁻¹‖ ≤
      Real.exp (4 * (v.asIdeal.absNorm : ℝ)⁻¹) := by
  rw [inv_div_inv]
  have hq_nat : 2 ≤ v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
  have hq : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hq_nat
  have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
  have hq_inv_le : (v.asIdeal.absNorm : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hq_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hrpow_le : (v.asIdeal.absNorm : ℝ) ^ (-σ) ≤ (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  have hnum : ‖ψ.eulerDen v (σ : ℂ)‖ ≤ 1 + (v.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [CFT.Hecke.eulerDen]
    have hle := ψ.norm_euler_term_le v (σ : ℂ)
    simp only [Complex.ofReal_re] at hle
    calc
      ‖(1 : ℂ) - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖(ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ))‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (v.asIdeal.absNorm : ℝ) ^ (-σ) := by rw [norm_one]; linarith
      _ ≤ 1 + (v.asIdeal.absNorm : ℝ)⁻¹ := by linarith
  have hden : 1 - (v.asIdeal.absNorm : ℝ)⁻¹ ≤ ‖(1 : CFT.Hecke K).eulerDen v (σ : ℂ)‖ := by
    rw [CFT.Hecke.eulerDen]
    have hle := (1 : CFT.Hecke K).norm_euler_term_le v (σ : ℂ)
    simp only [Complex.ofReal_re] at hle
    have hrev := norm_sub_norm_le (1 : ℂ)
      (((1 : CFT.Hecke K).euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-(σ : ℂ)))
    rw [norm_one] at hrev
    linarith
  have hden_pos : 0 < 1 - (v.asIdeal.absNorm : ℝ)⁻¹ := by linarith
  rw [norm_div]
  calc
    ‖ψ.eulerDen v (σ : ℂ)‖ / ‖(1 : CFT.Hecke K).eulerDen v (σ : ℂ)‖
        ≤ (1 + (v.asIdeal.absNorm : ℝ)⁻¹) / (1 - (v.asIdeal.absNorm : ℝ)⁻¹) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    _ ≤ Real.exp (4 * (v.asIdeal.absNorm : ℝ)⁻¹) :=
      one_add_div_one_sub_le_exp (by positivity) hq_inv_le

/-- The quotient `‖L(σ, 1; S) / L(σ, ψ; S)‖` blows up to `+∞` as `σ → 1⁺` when `ψ ≠ 1`. -/
private lemma tendsto_norm_L_one_div_L_atTop
    (ψ : CFT.Hecke K) (hψ : ψ ≠ 1) (S : Finset (FinPlace K)) :
    Tendsto (fun σ : ℝ => ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) atTop := by
  have h1_mero : MeromorphicAt ((1 : CFT.Hecke K).L S) 1 :=
    (((1 : CFT.Hecke K).isL_proof S).nf (mem_univ 1)).meromorphicAt
  have h1_ord : meromorphicOrderAt ((1 : CFT.Hecke K).L S) 1 = (-1 : ℤ) := by
    simpa using CFT.Hecke.L_order_proof (1 : CFT.Hecke K) S
  obtain ⟨g, hg_ana, hg1_ne, h1_eq⟩ := (meromorphicOrderAt_eq_int_iff h1_mero).mp h1_ord
  have hofReal_nhdsNE : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      exact Complex.ofReal_ne_one.mpr (ne_of_gt hσ)
  have hofReal_nhds : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hψ_ana : AnalyticAt ℂ (ψ.L S) 1 :=
    CFT.Hecke.L_analytic_proof ψ S 1 (fun h => (hψ h).elim)
  have hψ_ord : meromorphicOrderAt (ψ.L S) 1 = 0 := by
    simpa [hψ] using CFT.Hecke.L_order_proof ψ S
  have hψ1_ne : ψ.L S 1 ≠ 0 :=
    hψ_ana.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hψ_ord
  have hnorm_g : Tendsto (fun σ : ℝ => ‖g (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖g 1‖) :=
    (continuous_norm.tendsto _).comp (hg_ana.continuousAt.tendsto.comp hofReal_nhds)
  have hnorm_ψ : Tendsto (fun σ : ℝ => ‖ψ.L S (σ : ℂ)‖) (𝓝[>] (1 : ℝ)) (𝓝 ‖ψ.L S 1‖) :=
    (continuous_norm.tendsto _).comp (hψ_ana.continuousAt.tendsto.comp hofReal_nhds)
  have hratio : Tendsto (fun σ : ℝ => ‖g (σ : ℂ)‖ / ‖ψ.L S (σ : ℂ)‖)
      (𝓝[>] (1 : ℝ)) (𝓝 (‖g 1‖ / ‖ψ.L S 1‖)) :=
    hnorm_g.div hnorm_ψ (norm_ne_zero_iff.mpr hψ1_ne)
  have hinv_top : Tendsto (fun σ : ℝ => (σ - 1)⁻¹) (𝓝[>] (1 : ℝ)) atTop := by
    have hsub : Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Tendsto (fun σ : ℝ => σ - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 : ℝ)) :=
          (continuous_sub_right (1 : ℝ)).tendsto 1
        simpa using hcont.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact sub_pos.mpr (Set.mem_Ioi.mp hσ)
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have hprod_top :
      Tendsto (fun σ : ℝ => (σ - 1)⁻¹ * (‖g (σ : ℂ)‖ / ‖ψ.L S (σ : ℂ)‖))
        (𝓝[>] (1 : ℝ)) atTop :=
    Filter.Tendsto.atTop_mul_pos
      (div_pos (norm_pos_iff.mpr hg1_ne) (norm_pos_iff.mpr hψ1_ne)) hinv_top hratio
  refine hprod_top.congr' ?_
  filter_upwards [hofReal_nhdsNE.eventually h1_eq, self_mem_nhdsWithin] with σ hσeq hσgt
  have h1val : (1 : CFT.Hecke K).L S (σ : ℂ) = ((σ : ℂ) - 1)⁻¹ * g (σ : ℂ) := by
    simpa [zpow_neg_one, smul_eq_mul] using hσeq
  rw [h1val, norm_div, norm_mul, norm_inv]
  have hsub_norm : ‖(σ : ℂ) - 1‖ = σ - 1 := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hσgt)]
  rw [hsub_norm, mul_div_assoc]

/-- Pillar 2a (from Tate's Thesis): For any number field `K` and any non-trivial finite-order
Hecke character `ψ : CFT.Hecke K`, the sum of `N(v)⁻¹` over unramified degree-1 finite places `v`
(meaning `v.asIdeal.absNorm` is prime) with `ψ.euler v ≠ 1` diverges. -/
theorem not_summable_degOne_euler_ne_one
    {K : Type*} [Field K] [NumberField K]
    (ψ : CFT.Hecke K) (hψ : ψ ≠ 1) :
    ¬ Summable (fun v : {v : FinPlace K //
      ψ.Unramified v ∧ ψ.euler v ≠ 1 ∧ (v.asIdeal.absNorm).Prime} =>
        (v.1.asIdeal.absNorm : ℝ)⁻¹) := by
  intro hsum
  have hfin_ram : {v : FinPlace K | ¬ ψ.Unramified v}.Finite :=
    Filter.eventually_cofinite.mp ψ.eventually_unramified
  let S : Finset (FinPlace K) := hfin_ram.toFinset
  have hS : ∀ v ∉ S, ψ.Unramified v := by
    intro v hv
    by_contra hnr
    exact hv (hfin_ram.mem_toFinset.mpr hnr)
  let D : Set (FinPlace K) :=
    {v : FinPlace K | ψ.Unramified v ∧ ψ.euler v ≠ 1 ∧ (v.asIdeal.absNorm).Prime}
  have hD_ind : Summable (fun v : FinPlace K =>
      if v ∈ D then (v.asIdeal.absNorm : ℝ)⁻¹ else 0) := by
    have h1 := (summable_subtype_iff_indicator (s := D)
      (f := fun v : FinPlace K => (v.asIdeal.absNorm : ℝ)⁻¹)).mp hsum
    convert h1 using 1
    funext v
    simp [Set.indicator_apply]
  have hhigh := summable_nonPrime_absNorm_inv K
  let a : FinPlace K → ℝ := fun v =>
    if v ∉ S ∧ ψ.euler v ≠ 1 then (v.asIdeal.absNorm : ℝ)⁻¹ else 0
  have ha_nonneg : ∀ v, 0 ≤ a v := fun v => by dsimp [a]; split_ifs <;> positivity
  have ha_sum : Summable a := by
    refine (hD_ind.add hhigh).of_nonneg_of_le ha_nonneg fun v => ?_
    dsimp [a]
    by_cases hbad : v ∉ S ∧ ψ.euler v ≠ 1
    · rw [ite_eq_left hbad]
      have hunram : ψ.Unramified v := hS v hbad.1
      by_cases hp : (v.asIdeal.absNorm).Prime
      · have hvD : v ∈ D := ⟨hunram, hbad.2, hp⟩
        simp [hvD, hp]
      · have hnotD : v ∉ D := fun h => hp h.2.2
        simp [hnotD, hp]
    · rw [ite_eq_right hbad]
      positivity
  let B : ℝ := ∑' v : FinPlace K, a v
  have hbound : ∀ σ : ℝ, 1 < σ →
      ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖ ≤ Real.exp (4 * B) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    let F1 : FinPlace K → ℂ := fun v =>
      if v ∈ S then 1 else ((1 : CFT.Hecke K).eulerDen v (σ : ℂ))⁻¹
    let Fψ : FinPlace K → ℂ := fun v =>
      if v ∈ S then 1 else (ψ.eulerDen v (σ : ℂ))⁻¹
    have hL1 : Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, F1 v)
        atTop (𝓝 ((1 : CFT.Hecke K).L S (σ : ℂ))) :=
      ((1 : CFT.Hecke K).isL_proof S).euler (σ : ℂ) hre
    have hLψ : Tendsto (fun T : Finset (FinPlace K) => ∏ v ∈ T, Fψ v)
        atTop (𝓝 (ψ.L S (σ : ℂ))) :=
      (ψ.isL_proof S).euler (σ : ℂ) hre
    have hLψ_ne : ψ.L S (σ : ℂ) ≠ 0 := ψ.L_ne_proof S (σ : ℂ) hre
    have hdiv : Tendsto
        (fun T : Finset (FinPlace K) => ∏ v ∈ T, (F1 v / Fψ v))
        atTop (𝓝 ((1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ))) :=
      (Tendsto.div hL1 hLψ hLψ_ne).congr fun T => by
        change (∏ v ∈ T, F1 v) / (∏ v ∈ T, Fψ v) = ∏ v ∈ T, (F1 v / Fψ v)
        exact (Finset.prod_div_distrib F1 Fψ).symm
    have hnorm : Tendsto
        (fun T : Finset (FinPlace K) => ∏ v ∈ T, ‖F1 v / Fψ v‖)
        atTop (𝓝 ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖) := by
      have h := (continuous_norm.tendsto _).comp hdiv
      simpa only [Function.comp_def, norm_prod] using h
    refine le_of_tendsto hnorm (Eventually.of_forall fun T => ?_)
    calc
      ∏ v ∈ T, ‖F1 v / Fψ v‖
          ≤ ∏ v ∈ T, Real.exp (4 * a v) := by
        refine Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => ?_
        by_cases hvS : v ∈ S
        · simp [F1, Fψ, hvS, a]
        · dsimp only [F1, Fψ]
          rw [ite_eq_right hvS, ite_eq_right hvS]
          by_cases he : ψ.euler v = 1
          · have hden_eq : ψ.eulerDen v (σ : ℂ) = (1 : CFT.Hecke K).eulerDen v (σ : ℂ) := by
              simp [CFT.Hecke.eulerDen, he, CFT.Hecke.euler_one]
            have hne : ((1 : CFT.Hecke K).eulerDen v (σ : ℂ))⁻¹ ≠ 0 :=
              inv_ne_zero ((1 : CFT.Hecke K).den_ne v (by simpa using (zero_lt_one.trans hσ).ne'))
            rw [hden_eq, div_self hne, norm_one]
            exact Real.one_le_exp (mul_nonneg (by norm_num) (ha_nonneg v))
          · have hbad : v ∉ S ∧ ψ.euler v ≠ 1 := ⟨hvS, he⟩
            simpa [a, hbad] using norm_euler_quot_le ψ v hσ
      _ = Real.exp (4 * ∑ v ∈ T, a v) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (4 * B) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact ha_sum.sum_le_tsum T (fun v _ => ha_nonneg v)
  have htop := tendsto_norm_L_one_div_L_atTop ψ hψ S
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      Real.exp (4 * B) < ‖(1 : CFT.Hecke K).L S (σ : ℂ) / ψ.L S (σ : ℂ)‖ :=
    htop.eventually (eventually_gt_atTop (Real.exp (4 * B)))
  have hcomb : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ), False := by
    filter_upwards [hev, self_mem_nhdsWithin] with σ hlt hσ
    exact not_le_of_gt hlt (hbound σ hσ)
  exact (Filter.eventually_false_iff_eq_bot.mp hcomb) |> fun hbot =>
    (nhdsWithin_Ioi_neBot (a := (1 : ℝ)) le_rfl).ne hbot

end HeckeDivergence

/-! ### Part 2: Elementary Chebyshev Bounds on Squarefree Smooth Integers -/

section ChebyshevExclusion

/-- Master Chebyshev upper bound for any hereditary family `ℱ` of squarefree integers in `[1, X]`. -/
private lemma card_hereditary_sqf_le
    {X : ℝ} (hX : 4 ≤ X) (ℱ : Finset ℕ)
    (hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n)
    (hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ) :
    (ℱ.card : ℝ) ≤
      Real.sqrt X + 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let ℱ_le := ℱ.filter (fun n : ℕ => (n : ℝ) ≤ Real.sqrt X)
  let ℱ_gt := ℱ.filter (fun n : ℕ => ¬ (n : ℝ) ≤ Real.sqrt X)
  have hcard_split : (ℱ.card : ℝ) = (ℱ_le.card : ℝ) + (ℱ_gt.card : ℝ) := by
    have hcard_nat : ℱ_le.card + ℱ_gt.card = ℱ.card := by
      have hunion : ℱ_le ∪ ℱ_gt = ℱ := by
        ext n
        by_cases h : (n : ℝ) ≤ Real.sqrt X
        · simp [ℱ_le, ℱ_gt, h]
        · simp [ℱ_le, ℱ_gt, h, not_le.mp h]
      have hdisj : Disjoint ℱ_le ℱ_gt := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hcard_nat.symm
  have hle_bound : (ℱ_le.card : ℝ) ≤ Real.sqrt X := by
    have hsub : ℱ_le ⊆ Finset.Icc 1 ⌊Real.sqrt X⌋₊ := by
      intro n hn
      have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
      have hnsq : (n : ℝ) ≤ Real.sqrt X := (Finset.mem_filter.mp hn).2
      refine Finset.mem_Icc.mpr ⟨(hℱ_sub n hnℱ).1, ?_⟩
      exact (Nat.le_floor_iff (Real.sqrt_nonneg X)).mpr hnsq
    calc
      (ℱ_le.card : ℝ) ≤ ((Finset.Icc 1 ⌊Real.sqrt X⌋₊).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (⌊Real.sqrt X⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hgt_weighted :
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X) ≤
        ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
    calc
      (ℱ_gt.card : ℝ) * ((1 / 2 : ℝ) * Real.log X)
          = ∑ _n ∈ ℱ_gt, ((1 / 2 : ℝ) * Real.log X) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ ℱ_gt, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnℱ : n ∈ ℱ := (Finset.mem_filter.mp hn).1
        have hngt : Real.sqrt X < (n : ℝ) := not_le.mp (Finset.mem_filter.mp hn).2
        have hsqf : Squarefree n := (hℱ_sub n hnℱ).2.2
        have hprod_real : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqf]
        have hlog_eq : Real.log (n : ℝ) = ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
          rw [hprod_real, Real.log_prod]
          intro q hq
          exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
        have hhalf_log : (1 / 2 : ℝ) * Real.log X = Real.log (Real.sqrt X) := by
          rw [Real.log_sqrt hX_pos.le]; ring
        rw [← hlog_eq, hhalf_log]
        exact Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hngt.le
      _ ≤ ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => ?_
        refine Finset.sum_nonneg fun q hq => ?_
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le
        exact Real.log_nonneg hq1
  have hreindex :
      ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) ≤
        Real.log 4 * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    let S₁ : Finset (Σ _ : ℕ, ℕ) := ℱ.sigma (fun n => n.primeFactors)
    let S₂ : Finset (Σ _ : ℕ, ℕ) :=
      ℱ.sigma (fun m => (Finset.Ioc 0 ⌊X / (m : ℝ)⌋₊).filter Nat.Prime)
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 / p.2, p.2⟩
    have hf_maps : ∀ p ∈ S₁, f p ∈ S₂ := by
      intro p hp
      rcases p with ⟨n, q⟩
      rw [Finset.mem_sigma] at hp
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hp.2
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hp.2
      have hmℱ : n / q ∈ ℱ := hℱ_hered n hp.1 q hp.2
      have hm_pos : (0 : ℝ) < ((n / q : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n / q by have := (hℱ_sub (n / q) hmℱ).1; omega)
      have hmul_eq : (n / q) * q = n := Nat.div_mul_cancel hq_dvd
      have hn_le_X : (n : ℝ) ≤ X :=
        (Nat.cast_le.mpr (hℱ_sub n hp.1).2.1).trans (Nat.floor_le hX_pos.le)
      have hq_le : (q : ℝ) ≤ X / ((n / q : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hcast : ((n / q : ℕ) : ℝ) * (q : ℝ) = (n : ℝ) := by exact_mod_cast hmul_eq
        linarith
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨hmℱ, ⟨hq_prime.pos, (Nat.le_floor_iff (by positivity)).mpr hq_le⟩, hq_prime⟩
    have hf_inj : Set.InjOn f (S₁ : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨n₁, q₁⟩
      rcases p₂ with ⟨n₂, q₂⟩
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have hq_eq : q₁ = q₂ := by
        have := congrArg Sigma.snd heq
        simpa [f] using this
      have hdiv_eq : n₁ / q₁ = n₂ / q₂ := by
        have := congrArg Sigma.fst heq
        simpa [f] using this
      subst hq_eq
      have h1 : n₁ / q₁ * q₁ = n₁ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₁.2)
      have h2 : n₂ / q₁ * q₁ = n₂ := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp₂.2)
      have hn_eq : n₁ = n₂ := by rw [← h1, ← h2, hdiv_eq]
      subst hn_eq
      rfl
    have hsum1 :
        ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ) =
          ∑ p ∈ S₁, Real.log (p.2 : ℝ) :=
      (Finset.sum_sigma ℱ (fun n => n.primeFactors) (fun p => Real.log (p.2 : ℝ))).symm
    have hsum2 :
        ∑ p ∈ S₂, Real.log (p.2 : ℝ) =
          ∑ m ∈ ℱ, Chebyshev.theta (X / (m : ℝ)) := by
      rw [Finset.sum_sigma]
      rfl
    have hstep_img : ∑ p ∈ S₁, Real.log (p.2 : ℝ) ≤ ∑ p ∈ S₂, Real.log (p.2 : ℝ) := by
      have himg_sub : S₁.image f ⊆ S₂ := Finset.image_subset_iff.mpr hf_maps
      calc
        ∑ p ∈ S₁, Real.log (p.2 : ℝ)
            = ∑ p ∈ S₁, Real.log ((f p).2 : ℝ) := rfl
        _ = ∑ y ∈ S₁.image f, Real.log (y.2 : ℝ) :=
          (Finset.sum_image (f := fun y : (Σ _ : ℕ, ℕ) => Real.log (y.2 : ℝ)) hf_inj).symm
        _ ≤ ∑ y ∈ S₂, Real.log (y.2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun y hy _ => ?_
          rw [Finset.mem_sigma, Finset.mem_filter] at hy
          exact Real.log_nonneg (by exact_mod_cast hy.2.2.one_lt.le)
    calc
      ∑ n ∈ ℱ, ∑ q ∈ n.primeFactors, Real.log (q : ℝ)
          ≤ ∑ m ∈ ℱ, Chebyshev.theta (X / (m : ℝ)) := by
        rw [hsum1, ← hsum2]; exact hstep_img
      _ ≤ ∑ m ∈ ℱ, Real.log 4 * (X / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m _ =>
          Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = Real.log 4 * X * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
  have hgt_bound :
      (ℱ_gt.card : ℝ) ≤ 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by
    have hcomb := hgt_weighted.trans hreindex
    have hhalf_pos : 0 < (1 / 2 : ℝ) * Real.log X := by positivity
    rw [← le_div_iff₀ hhalf_pos] at hcomb
    calc
      (ℱ_gt.card : ℝ) ≤ Real.log 4 * X * (∑ m ∈ ℱ, (m : ℝ)⁻¹) / ((1 / 2 : ℝ) * Real.log X) :=
        hcomb
      _ = 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := by ring
  linarith

/-- Elementary bound on the `k`-th elementary symmetric sum:
`∑_{A ∈ S.powersetCard k} ∏_{x ∈ A} f x ≤ (∑_{x ∈ S} f x) ^ k` for nonnegative `f`. -/
private lemma sum_powersetCard_prod_le_pow {f : ℕ → ℝ} (S : Finset ℕ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, ∏ x ∈ A, f x ≤ (∑ x ∈ S, f x) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let T : Finset (ℕ × Finset ℕ) := S ×ˢ S.powersetCard k
    let g : Finset ℕ → ℕ × Finset ℕ := fun A =>
      if h : A.Nonempty then (A.min' h, A.erase (A.min' h)) else (0, ∅)
    have hg_maps : ∀ A ∈ S.powersetCard (k + 1), g A ∈ T := by
      intro A hA
      obtain ⟨hAS, hcard⟩ := Finset.mem_powersetCard.mp hA
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hmin_mem : A.min' hne ∈ A := Finset.min'_mem A hne
      simp only [g, dite_eq_left hne, T, Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨hAS hmin_mem, (Finset.erase_subset _ _).trans hAS, ?_⟩
      rw [Finset.card_erase_of_mem hmin_mem, hcard]
      omega
    have hg_inj : Set.InjOn g (S.powersetCard (k + 1) : Set (Finset ℕ)) := by
      intro A hA B hB heq
      have hneA : A.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hA).2]; omega)
      have hneB : B.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hB).2]; omega)
      simp only [g, dite_eq_left hneA, dite_eq_left hneB, Prod.mk.injEq] at heq
      rw [← Finset.insert_erase (Finset.min'_mem A hneA),
        ← Finset.insert_erase (Finset.min'_mem B hneB), heq.2, heq.1]
    have hterm : ∀ A ∈ S.powersetCard (k + 1),
        ∏ x ∈ A, f x = f (g A).1 * ∏ x ∈ (g A).2, f x := by
      intro A hA
      have hneA : A.Nonempty := Finset.card_pos.mp (by
        rw [(Finset.mem_powersetCard.mp hA).2]; omega)
      simp only [g, dite_eq_left hneA]
      exact (Finset.mul_prod_erase A f (Finset.min'_mem A hneA)).symm
    calc
      ∑ A ∈ S.powersetCard (k + 1), ∏ x ∈ A, f x
          = ∑ A ∈ S.powersetCard (k + 1), (f (g A).1 * ∏ x ∈ (g A).2, f x) :=
        Finset.sum_congr rfl hterm
      _ = ∑ p ∈ (S.powersetCard (k + 1)).image g, (f p.1 * ∏ x ∈ p.2, f x) :=
        (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ x ∈ p.2, f x) hg_inj).symm
      _ ≤ ∑ p ∈ T, (f p.1 * ∏ x ∈ p.2, f x) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hg_maps)
          fun p hp _ => ?_
        rw [Finset.mem_product, Finset.mem_powersetCard] at hp
        exact mul_nonneg (hf p.1 hp.1) (Finset.prod_nonneg fun x hx => hf x (hp.2.1 hx))
      _ = (∑ x ∈ S, f x) * (∑ B ∈ S.powersetCard k, ∏ x ∈ B, f x) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ k :=
        mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)
      _ = (∑ x ∈ S, f x) ^ (k + 1) := by rw [pow_succ']

/-- General Chebyshev upper bound on squarefree `P`-smooth integers up to `X`. -/
theorem card_sqf_smooth_le
    (P : Set ℕ) (hP : ∀ q ∈ P, q.Prime) (X : ℝ) (hX : 4 ≤ X) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
      Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ P).card : ℝ) ≤
      Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
        Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P), (q : ℝ)⁻¹) := by
  let ℱ := (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ P
  let P_X := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P)
  have hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1⟩
  have hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ := by
    intro n hn q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hdiv_dvd : n / q ∣ n := Nat.div_dvd_of_dvd hq_dvd
    have hn_pos : 0 < n := by omega
    have hdiv_pos : 0 < n / q :=
      Nat.div_pos (Nat.le_of_dvd hn_pos hq_dvd) (Nat.prime_of_mem_primeFactors hq).pos
    refine ⟨⟨hdiv_pos, (Nat.div_le_self n q).trans hn.1.2⟩,
      hn.2.1.squarefree_of_dvd hdiv_dvd, fun r hr => ?_⟩
    exact hn.2.2 r (Nat.primeFactors_mono hdiv_dvd hn_pos.ne' hr)
  have hmaster := card_hereditary_sqf_le hX ℱ hℱ_sub hℱ_hered
  have hrecip : ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤ Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
    have hmaps : ∀ m ∈ ℱ, m.primeFactors ∈ P_X.powerset := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_powerset]
      intro q hq
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hqP : q ∈ P := hm.2.2 q hq
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact ⟨⟨(hP q hqP).pos, hq_le.trans hm.1.2⟩, hqP⟩
    have hinj : Set.InjOn Nat.primeFactors (ℱ : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      rw [← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₁ hm₁).2.2,
        ← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₂ hm₂).2.2, heq]
    have hterm : ∀ m ∈ ℱ, (m : ℝ)⁻¹ = ∏ q ∈ m.primeFactors, (q : ℝ)⁻¹ := by
      intro m hm
      have hprod : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hℱ_sub m hm).2.2]
      rw [hprod, ← Finset.prod_inv_distrib]
    calc
      ∑ m ∈ ℱ, (m : ℝ)⁻¹
          = ∑ m ∈ ℱ, ∏ q ∈ m.primeFactors, (q : ℝ)⁻¹ := Finset.sum_congr rfl hterm
      _ = ∑ S ∈ ℱ.image Nat.primeFactors, ∏ q ∈ S, (q : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun S : Finset ℕ => ∏ q ∈ S, (q : ℝ)⁻¹) hinj).symm
      _ ≤ ∑ S ∈ P_X.powerset, ∏ q ∈ S, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ q ∈ P_X, (1 + (q : ℝ)⁻¹) := (Finset.prod_one_add P_X).symm
      _ ≤ Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) :=
        Real.prod_one_add_le_exp_sum P_X (fun _ => by positivity)
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hcoeff :
      2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        4 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
    have h1 : 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        2 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    have h2 : 2 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) ≤
        4 * Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
      have hfac : 0 ≤ Real.log 4 * (X / Real.log X) * Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹) := by
        positivity
      linarith
    exact h1.trans h2
  exact hmaster.trans (add_le_add le_rfl hcoeff)

/-- Divergent harmonic sum over a set of primes `E` implies the partial sums tend to `+∞`. -/
private lemma tendsto_harmonic_partial_atTop
    (E : Set ℕ) (hE : ∀ q ∈ E, q.Prime)
    (hE_div : ¬ Summable (fun q : E => (q.1 : ℝ)⁻¹)) :
    Tendsto (fun X : ℝ => ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E), (q : ℝ)⁻¹) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hex : ∃ T : Finset E, B < ∑ q ∈ T, (q.1 : ℝ)⁻¹ := by
    by_contra hall
    push Not at hall
    exact hE_div (summable_of_sum_le (fun q => by positivity) hall)
  obtain ⟨T, hT⟩ := hex
  let supN : ℕ := (T.image Subtype.val).sup id
  refine ⟨(supN : ℝ) + 1, fun X hX => ?_⟩
  have hsub : T.image Subtype.val ⊆ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E) := by
    intro q hq
    obtain ⟨⟨q', hq'E⟩, hmem, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hle_sup : q' ≤ supN :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hmem)
    have hX_nonneg : 0 ≤ X := by
      have : (0 : ℝ) ≤ (supN : ℝ) := Nat.cast_nonneg _
      linarith
    have hq_le_X : (q' : ℝ) ≤ X := by
      have hle_real : (q' : ℝ) ≤ (supN : ℝ) := by exact_mod_cast hle_sup
      linarith
    exact ⟨⟨(hE q' hq'E).pos, (Nat.le_floor_iff hX_nonneg).mpr hq_le_X⟩, hq'E⟩
  have hsum_img : ∑ q ∈ T.image Subtype.val, (q : ℝ)⁻¹ = ∑ q ∈ T, (q.1 : ℝ)⁻¹ :=
    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
  have hle : ∑ q ∈ T.image Subtype.val, (q : ℝ)⁻¹ ≤
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E), (q : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  linarith

/-- Pillar 2b (Elementary Chebyshev exclusion bound):
For any prime set `P` whose partial harmonic sum is `≤ (1/2) log(log X) + C`,
any subset `E ⊆ P` with `∑_{q ∈ E} 1/q = +∞`, and any threshold `M : ℕ`,
the number of squarefree `P`-smooth integers `n ≤ X` with fewer than `M` prime factors in `E`
is `o(X / √(log X))`. -/
theorem excluded_sqf_smooth_little_o
    (P E : Set ℕ) (hP : ∀ q ∈ P, q.Prime) (hEP : E ⊆ P)
    (hE_div : ¬ Summable (fun q : E => (q.1 : ℝ)⁻¹))
    (C : ℝ) (hP_upper : ∀ᶠ X : ℝ in Filter.atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P), (q : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log X) + C)
    (M : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in Filter.atTop,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ P) ∧
        ((n.primeFactors.filter (· ∈ E)).card < M)).card : ℝ) ≤
      ε * (X / Real.sqrt (Real.log X)) := by
  intro ε hε
  let H_E : ℝ → ℝ := fun X => ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E), (q : ℝ)⁻¹
  have hH_top : Tendsto H_E atTop atTop :=
    tendsto_harmonic_partial_atTop E (fun q hq => hP q (hEP hq)) hE_div
  have hpoly_exp :
      Tendsto (fun t : ℝ => ∑ k ∈ Finset.range M, t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range M) fun k _ =>
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hmain_zero :
      Tendsto (fun X : ℝ =>
        2 * Real.log 4 * Real.exp C * ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X))
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (hpoly_exp.comp hH_top))
  have hev_main :
      ∀ᶠ X : ℝ in atTop,
        2 * Real.log 4 * Real.exp C * ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X) ≤
          ε / 2 :=
    hmain_zero.eventually (eventually_le_nhds (by linarith))
  have hlog_div_zero : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := by
    have ho := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa [id] using ho
  have hev_sqrt :
      ∀ᶠ X : ℝ in atTop, Real.sqrt (Real.log X / X) ≤ ε / 2 := by
    have hcont : Tendsto (fun X : ℝ => Real.sqrt (Real.log X / X)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hlog_div_zero
    rw [Real.sqrt_zero] at hcont
    exact hcont.eventually (eventually_le_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (4 : ℝ), hP_upper, hev_main, hev_sqrt]
    with X hX hPX hmain hsq
  have hX_pos : (0 : ℝ) < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hsqrt_logX_pos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX_pos
  let ℱ := (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ P) ∧
    (n.primeFactors.filter (· ∈ E)).card < M
  let P_X := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ P)
  let E_X := (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ E)
  let R_X := P_X \ E_X
  have hEX_sub : E_X ⊆ P_X := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hEP hq.2⟩
  have hℱ_sub : ∀ n ∈ ℱ, 1 ≤ n ∧ n ≤ ⌊X⌋₊ ∧ Squarefree n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact ⟨hn.1.1, hn.1.2, hn.2.1⟩
  have hℱ_hered : ∀ n ∈ ℱ, ∀ q ∈ n.primeFactors, n / q ∈ ℱ := by
    intro n hn q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hdiv_dvd : n / q ∣ n := Nat.div_dvd_of_dvd hq_dvd
    have hn_pos : 0 < n := by omega
    have hdiv_pos : 0 < n / q :=
      Nat.div_pos (Nat.le_of_dvd hn_pos hq_dvd) (Nat.prime_of_mem_primeFactors hq).pos
    have hpf_sub : (n / q).primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hdiv_dvd hn_pos.ne'
    refine ⟨⟨hdiv_pos, (Nat.div_le_self n q).trans hn.1.2⟩,
      hn.2.1.squarefree_of_dvd hdiv_dvd,
      fun r hr => hn.2.2.1 r (hpf_sub hr), ?_⟩
    exact lt_of_le_of_lt
      (Finset.card_le_card (Finset.filter_subset_filter _ hpf_sub)) hn.2.2.2
  have hmaster := card_hereditary_sqf_le hX ℱ hℱ_sub hℱ_hered
  -- Bound the reciprocal sum over `ℱ` by factoring each `m ∈ ℱ` into its `E`-part and `(P \ E)`-part
  let A_set : Finset (Finset ℕ) := E_X.powerset.filter (fun s => s.card < M)
  let phi : ℕ → Finset ℕ × Finset ℕ := fun m =>
    (m.primeFactors.filter (· ∈ E), m.primeFactors.filter (· ∉ E))
  have hphi_maps : ∀ m ∈ ℱ, phi m ∈ A_set ×ˢ R_X.powerset := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨?_, hm.2.2.2⟩, ?_⟩
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      rw [Finset.mem_Icc]
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq.1)
      exact ⟨⟨(hP q (hEP hq.2)).pos, hq_le.trans hm.1.2⟩, hq.2⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      have hqP : q ∈ P := hm.2.2.1 q hq.1
      have hq_le : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq.1)
      exact ⟨⟨⟨(hP q hqP).pos, hq_le.trans hm.1.2⟩, hqP⟩, fun h => hq.2 h.2⟩
  have hphi_inj : Set.InjOn phi (ℱ : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hu1 : (phi m₁).1 ∪ (phi m₁).2 = m₁.primeFactors := by
      ext q; simp [phi]; tauto
    have hu2 : (phi m₂).1 ∪ (phi m₂).2 = m₂.primeFactors := by
      ext q; simp [phi]; tauto
    have hpf_eq : m₁.primeFactors = m₂.primeFactors := by
      rw [← hu1, ← hu2, heq]
    rw [← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₁ hm₁).2.2,
      ← Nat.prod_primeFactors_of_squarefree (hℱ_sub m₂ hm₂).2.2, hpf_eq]
  have hterm_eq : ∀ m ∈ ℱ,
      (m : ℝ)⁻¹ = (∏ q ∈ (phi m).1, (q : ℝ)⁻¹) * (∏ q ∈ (phi m).2, (q : ℝ)⁻¹) := by
    intro m hm
    have hprod : (m : ℝ) = ∏ q ∈ m.primeFactors, (q : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hℱ_sub m hm).2.2]
    rw [hprod, ← Finset.prod_inv_distrib]
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ∈ E) (fun q => (q : ℝ)⁻¹)).symm
  have hA_bound :
      ∑ A ∈ A_set, ∏ q ∈ A, (q : ℝ)⁻¹ ≤ ∑ k ∈ Finset.range M, (H_E X) ^ k := by
    have hA_eq : A_set = (Finset.range M).biUnion (fun k => E_X.powersetCard k) := by
      ext A
      simp [A_set, Finset.mem_powersetCard, Finset.mem_range, and_comm]
    have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) (fun k => E_X.powersetCard k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (E_X.powersetCard k₁) (E_X.powersetCard k₂)
      rw [Finset.disjoint_left]
      intro A h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hA_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun k _ => ?_
    exact sum_powersetCard_prod_le_pow E_X (fun _ _ => by positivity) k
  have hR_bound :
      ∑ B ∈ R_X.powerset, ∏ q ∈ B, (q : ℝ)⁻¹ ≤
        Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X) := by
    have hsum_sdiff : ∑ q ∈ R_X, (q : ℝ)⁻¹ = ∑ q ∈ P_X, (q : ℝ)⁻¹ - H_E X :=
      Finset.sum_sdiff_eq_sub hEX_sub
    calc
      ∑ B ∈ R_X.powerset, ∏ q ∈ B, (q : ℝ)⁻¹
          = ∏ q ∈ R_X, (1 + (q : ℝ)⁻¹) := (Finset.prod_one_add R_X).symm
      _ ≤ Real.exp (∑ q ∈ R_X, (q : ℝ)⁻¹) :=
        Real.prod_one_add_le_exp_sum R_X (fun _ => by positivity)
      _ = Real.exp (∑ q ∈ P_X, (q : ℝ)⁻¹ - H_E X) := by rw [hsum_sdiff]
      _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (Real.log X) + C - H_E X) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((1 / 2 : ℝ) * Real.log (Real.log X)) * Real.exp C * Real.exp (-H_E X) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
      _ = Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X) := by
        congr 2
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlogX_pos, mul_comm]
  have hrecip_ℱ :
      ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        (∑ k ∈ Finset.range M, (H_E X) ^ k) *
          (Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X)) := by
    calc
      ∑ m ∈ ℱ, (m : ℝ)⁻¹
          = ∑ m ∈ ℱ, ((∏ q ∈ (phi m).1, (q : ℝ)⁻¹) * (∏ q ∈ (phi m).2, (q : ℝ)⁻¹)) :=
        Finset.sum_congr rfl hterm_eq
      _ = ∑ p ∈ ℱ.image phi, ((∏ q ∈ p.1, (q : ℝ)⁻¹) * (∏ q ∈ p.2, (q : ℝ)⁻¹)) :=
        (Finset.sum_image
          (f := fun p : Finset ℕ × Finset ℕ =>
            (∏ q ∈ p.1, (q : ℝ)⁻¹) * (∏ q ∈ p.2, (q : ℝ)⁻¹)) hphi_inj).symm
      _ ≤ ∑ p ∈ A_set ×ˢ R_X.powerset, ((∏ q ∈ p.1, (q : ℝ)⁻¹) * (∏ q ∈ p.2, (q : ℝ)⁻¹)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hphi_maps)
          fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
            (Finset.prod_nonneg fun _ _ => by positivity)
      _ = (∑ A ∈ A_set, ∏ q ∈ A, (q : ℝ)⁻¹) * (∑ B ∈ R_X.powerset, ∏ q ∈ B, (q : ℝ)⁻¹) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]
      _ ≤ (∑ k ∈ Finset.range M, (H_E X) ^ k) *
          (Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X)) :=
        mul_le_mul hA_bound hR_bound
          (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.sum_nonneg fun _ _ => pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
  -- Combine with the master Chebyshev bound
  have hsqrt_term : Real.sqrt X ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) := by
    have hmul : Real.sqrt (Real.log X / X) = Real.sqrt (Real.log X) / Real.sqrt X :=
      Real.sqrt_div hlogX_pos.le X
    rw [hmul, div_le_iff₀ (Real.sqrt_pos.mpr hX_pos)] at hsq
    have hX_eq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
    rw [mul_div_assoc', le_div_iff₀ hsqrt_logX_pos]
    calc
      Real.sqrt X * Real.sqrt (Real.log X)
          ≤ Real.sqrt X * (ε / 2 * Real.sqrt X) :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg X)
      _ = ε / 2 * (Real.sqrt X * Real.sqrt X) := by ring
      _ = ε / 2 * X := by rw [hX_eq]
  have hmain_term :
      2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ ≤
        (ε / 2) * (X / Real.sqrt (Real.log X)) := by
    have hlog_sq : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
      Real.mul_self_sqrt hlogX_pos.le
    have hdiv_eq : (X / Real.log X) * Real.sqrt (Real.log X) = X / Real.sqrt (Real.log X) := by
      field_simp [hlogX_pos.ne', hsqrt_logX_pos.ne']
      linarith [hlog_sq]
    have hsum_exp :
        (∑ k ∈ Finset.range M, (H_E X) ^ k) * Real.exp (-H_E X) =
          ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X) := by
      rw [Finset.sum_mul]
    calc
      2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹
          ≤ 2 * Real.log 4 * (X / Real.log X) *
            ((∑ k ∈ Finset.range M, (H_E X) ^ k) *
              (Real.sqrt (Real.log X) * Real.exp C * Real.exp (-H_E X))) :=
        mul_le_mul_of_nonneg_left hrecip_ℱ (by
          have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          positivity)
      _ = (2 * Real.log 4 * Real.exp C *
            ((∑ k ∈ Finset.range M, (H_E X) ^ k) * Real.exp (-H_E X))) *
            ((X / Real.log X) * Real.sqrt (Real.log X)) := by ring
      _ = (2 * Real.log 4 * Real.exp C *
            ∑ k ∈ Finset.range M, (H_E X) ^ k * Real.exp (-H_E X)) *
            (X / Real.sqrt (Real.log X)) := by rw [hsum_exp, hdiv_eq]
      _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
  calc
    (ℱ.card : ℝ)
        ≤ Real.sqrt X + 2 * Real.log 4 * (X / Real.log X) * ∑ m ∈ ℱ, (m : ℝ)⁻¹ := hmaster
    _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) + (ε / 2) * (X / Real.sqrt (Real.log X)) :=
      add_le_add hsqrt_term hmain_term
    _ = ε * (X / Real.sqrt (Real.log X)) := by ring

end ChebyshevExclusion

end JSP000898
