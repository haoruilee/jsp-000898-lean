module

public import JSP000898.Defs
public import JSP000898.SignSum
public import JSP000898.RingClassGroup
public import JSP000898.HeckeDivergence
public import JSP000898.SmoothCount
public import OAI.NumberTheory.Transcendence.Arith.Prime.Summable


/-!
# Proof of Erdős Problem #1081 (`JSP-000898`, Odoni 1981)

Combines the four modular pillars:
1. `SignSum` + `RingClassGroup`: odd-order ring class group `G_p` for `K = ℚ(√(-p))` (`p ≡ 3 (mod 8)`,
   `p ≥ 11`), discrete Fourier sign-sum lemma, and norm extraction `n = x² + p³ y²`.
2. `HeckeDivergence`: Tate's Thesis nonvanishing at `s = 1` (`L_order_proof`) implying divergence of
   `∑_{q ∈ S_p, χ(c(q)) ≠ 1} 1/q`, plus elementary Chebyshev exclusion bound `o(X / √(log X))`.
3. `SmoothCount`: Siegel–Walfisz + Siegel's lower bound on `L(1, χ_p)` + Rankin's trick giving
   `N_p(X) ≥ c(p) * X / √(log X)` with `∑ c(p) = ∞`.
4. Pairwise intersection bound `|N_{p₁}(X) ∩ N_{p₂}(X)| = o(X / √(log X))` via Chebyshev +
   inclusion-exclusion over finitely many primes `p ≡ 3 (mod 8)`.
-/

@[expose] public section

open Filter Asymptotics
open scoped Classical Topology

namespace JSP000898

open OAI.NumberTheory.Transcendence.Arith

private lemma Sp_eq_SpSet (p : ℕ) : Sp p = SpSet p := rfl

/-- The set of primes `q ∈ Sp P.p` where a character `χ : RingClassGroup P →* ℂˣ`
is non-trivial on `splitPlace₁ P hq`. -/
private def badPrimes (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ) : Set ℕ :=
  {q : ℕ | ∃ hq : q ∈ Sp P.p, χ (classOfPlace P (splitPlace₁ P hq)) ≠ 1}

private lemma badPrimes_subset_Sp (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ) :
    badPrimes P χ ⊆ Sp P.p := fun _ ⟨hq, _⟩ => hq

private lemma splitPlace₁_eq_of_eq (P : GoodPrime) {q₁ q₂ : ℕ}
    (h₁ : q₁ ∈ Sp P.p) (h₂ : q₂ ∈ Sp P.p) (heq : q₁ = q₂) :
    splitPlace₁ P h₁ = splitPlace₁ P h₂ := by
  subst heq
  rfl

private lemma splitPlace₂_eq_of_eq (P : GoodPrime) {q₁ q₂ : ℕ}
    (h₁ : q₁ ∈ Sp P.p) (h₂ : q₂ ∈ Sp P.p) (heq : q₁ = q₂) :
    splitPlace₂ P h₁ = splitPlace₂ P h₂ := by
  subst heq
  rfl

/-- Only finitely many finite places of a number field have a given absolute norm. -/
private lemma finite_finPlace_absNorm_eq {K : Type*} [Field K] [NumberField K] (N : ℕ) :
    {v : FinPlace K | v.asIdeal.absNorm = N}.Finite := by
  by_cases hN : N = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    intro v hv
    change v.asIdeal.absNorm = N at hv
    have hpos : v.asIdeal.absNorm ≠ 0 := by
      rw [ne_eq, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    omega
  · have hsum : Summable (fun v : FinPlace K => (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ))) :=
      FinPlace.summable_absNorm K (show (1 : ℝ) < 2 by norm_num)
    have hpos : (0 : ℝ) < (N : ℝ) ^ (-(2 : ℝ)) := by positivity
    have hfin := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
    rw [Filter.eventually_cofinite] at hfin
    refine hfin.subset ?_
    intro v hv
    change v.asIdeal.absNorm = N at hv
    change ¬ (v.asIdeal.absNorm : ℝ) ^ (-(2 : ℝ)) < (N : ℝ) ^ (-(2 : ℝ))
    rw [hv]
    exact not_lt.mpr le_rfl

/-- For any non-trivial character `χ : RingClassGroup P →* ℂˣ`, the harmonic sum over
`badPrimes P χ` diverges (via Tate's Thesis `not_summable_degOne_euler_ne_one`). -/
private lemma not_summable_badPrimes (P : GoodPrime)
    {χ : RingClassGroup P →* ℂˣ} (hχ : χ ≠ 1) :
    ¬ Summable (fun q : badPrimes P χ => (q.1 : ℝ)⁻¹) := by
  intro hsum
  let ψ := toHecke P χ
  have hψ : ψ ≠ 1 := toHecke_ne_one P hχ
  apply not_summable_degOne_euler_ne_one ψ hψ
  -- Partition `D_ψ` into: finite set (`absNorm ∈ {2, P.p}`), `splitPlace₁`, and `splitPlace₂`.
  let D := {v : FinPlace (QuadField P) //
    ψ.Unramified v ∧ ψ.euler v ≠ 1 ∧ (v.asIdeal.absNorm).Prime}
  let f : D → ℝ := fun v => (v.1.asIdeal.absNorm : ℝ)⁻¹
  let S₀ : Set D := {v | v.1.asIdeal.absNorm = 2 ∨ v.1.asIdeal.absNorm = P.p}
  let S₁ : Set D := {v | ∃ hq : v.1.asIdeal.absNorm ∈ Sp P.p, v.1 = splitPlace₁ P hq}
  let S₂ : Set D := {v | ∃ hq : v.1.asIdeal.absNorm ∈ Sp P.p, v.1 = splitPlace₂ P hq}
  have hS₀_fin : S₀.Finite := by
    have h2 : {v : D | v.1.asIdeal.absNorm = 2}.Finite :=
      (finite_finPlace_absNorm_eq (K := QuadField P) 2).preimage
        (f := (Subtype.val : D → FinPlace (QuadField P))) (Subtype.val_injective.injOn)
    have hp : {v : D | v.1.asIdeal.absNorm = P.p}.Finite :=
      (finite_finPlace_absNorm_eq (K := QuadField P) P.p).preimage
        (f := (Subtype.val : D → FinPlace (QuadField P))) (Subtype.val_injective.injOn)
    exact h2.union hp
  have hS₀_sum : Summable (fun v : S₀ => f v.1) := by
    have : Finite S₀ := hS₀_fin.to_subtype
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  have hS₁_sum : Summable (fun v : S₁ => f v.1) := by
    let g : S₁ → badPrimes P χ := fun v =>
      ⟨v.1.1.asIdeal.absNorm, by
        rcases v.2 with ⟨hq, hv1⟩
        refine ⟨hq, ?_⟩
        intro htriv
        apply v.1.2.2.1
        rw [hv1]
        exact (toHecke_euler_eq_one_iff P χ hq).1.mpr htriv⟩
    have hginj : Function.Injective g := by
      intro a b hab
      have hnorm : a.1.1.asIdeal.absNorm = b.1.1.asIdeal.absNorm := congrArg Subtype.val hab
      rcases a.2 with ⟨hqa, hva⟩
      rcases b.2 with ⟨hqb, hvb⟩
      have hsp : splitPlace₁ P hqa = splitPlace₁ P hqb :=
        splitPlace₁_eq_of_eq P hqa hqb hnorm
      exact Subtype.ext (Subtype.ext (hva.trans (hsp.trans hvb.symm)))
    exact (hsum.comp_injective hginj).congr (fun _ => rfl)
  have hS₂_sum : Summable (fun v : S₂ => f v.1) := by
    let g : S₂ → badPrimes P χ := fun v =>
      ⟨v.1.1.asIdeal.absNorm, by
        rcases v.2 with ⟨hq, hv2⟩
        refine ⟨hq, ?_⟩
        intro htriv
        apply v.1.2.2.1
        rw [hv2]
        exact (toHecke_euler_eq_one_iff P χ hq).2.mpr htriv⟩
    have hginj : Function.Injective g := by
      intro a b hab
      have hnorm : a.1.1.asIdeal.absNorm = b.1.1.asIdeal.absNorm := congrArg Subtype.val hab
      rcases a.2 with ⟨hqa, hva⟩
      rcases b.2 with ⟨hqb, hvb⟩
      have hsp : splitPlace₂ P hqa = splitPlace₂ P hqb :=
        splitPlace₂_eq_of_eq P hqa hqb hnorm
      exact Subtype.ext (Subtype.ext (hva.trans (hsp.trans hvb.symm)))
    exact (hsum.comp_injective hginj).congr (fun _ => rfl)
  have hcover : (Set.univ : Set D) ⊆ S₀ ∪ (S₁ ∪ S₂) := by
    intro v _
    by_cases h2 : v.1.asIdeal.absNorm = 2
    · exact Or.inl (Or.inl h2)
    · by_cases hp : v.1.asIdeal.absNorm = P.p
      · exact Or.inl (Or.inr hp)
      · obtain ⟨hq, hv1 | hv2⟩ := degOne_place_classify P v.1 v.2.2.2 h2 hp
        · exact Or.inr (Or.inl ⟨hq, hv1⟩)
        · exact Or.inr (Or.inr ⟨hq, hv2⟩)
  have hi₀ : Summable (S₀.indicator f) := summable_subtype_iff_indicator.mp hS₀_sum
  have hi₁ : Summable (S₁.indicator f) := summable_subtype_iff_indicator.mp hS₁_sum
  have hi₂ : Summable (S₂.indicator f) := summable_subtype_iff_indicator.mp hS₂_sum
  refine (hi₀.add (hi₁.add hi₂)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro v
  have hnn0 : 0 ≤ S₀.indicator f v := Set.indicator_nonneg (fun _ _ => by positivity) v
  have hnn1 : 0 ≤ S₁.indicator f v := Set.indicator_nonneg (fun _ _ => by positivity) v
  have hnn2 : 0 ≤ S₂.indicator f v := Set.indicator_nonneg (fun _ _ => by positivity) v
  rcases hcover (Set.mem_univ v) with hv0 | (hv1 | hv2)
  · rw [Set.indicator_of_mem hv0]; linarith
  · rw [Set.indicator_of_mem hv1]; linarith
  · rw [Set.indicator_of_mem hv2]; linarith

/-- Squarefree `SpSet p`-smooth integers in `(1, X]`. -/
private noncomputable def smoothFinset (p : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
    1 < n ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet p

/-- Subset of `smoothFinset P.p X` whose elements are provably sums of two positive
powerful numbers. -/
private noncomputable def goodFinset (P : GoodPrime) (X : ℝ) : Finset ℕ :=
  (smoothFinset P.p X).filter Erdos1081.IsSumOfTwoSquarefull

/-- Almost all squarefree `Sp P.p`-smooth integers up to `X` are sums of two powerful numbers:
the complement inside `smoothFinset P.p X` has size `o(X / √(log X))`. -/
private lemma smooth_sdiff_good_little_o (P : GoodPrime) :
    ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      (((smoothFinset P.p X \ goodFinset P X).card : ℝ)) ≤
        ε * (X / Real.sqrt (Real.log X)) := by
  obtain ⟨M, hM⟩ := exists_sign_prod_eq_one (odd_card_ringClassGroup P)
  obtain ⟨C, hC⟩ := harmonic_SpSet_upper P.prime P.mod8 P.ge11
  have hSp_prime : ∀ q ∈ Sp P.p, q.Prime := fun _ ⟨hq, _⟩ => hq
  -- Finite set of all non-trivial characters of `RingClassGroup P`.
  have : Finite (RingClassGroup P →* ℂˣ) := by
    have : NeZero (Fintype.card (RingClassGroup P)) := ⟨Fintype.card_ne_zero⟩
    exact Finite.of_injective (fun χ : RingClassGroup P →* ℂˣ => fun g =>
      (⟨χ g, by
        rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]⟩ :
        rootsOfUnity (Fintype.card (RingClassGroup P)) ℂ))
      (fun χ₁ χ₂ h => by
        ext g
        exact congrArg Units.val (congrArg Subtype.val (congrFun h g)))
  let _ : Fintype (RingClassGroup P →* ℂˣ) := Fintype.ofFinite _
  let nontrivialChars : Finset (RingClassGroup P →* ℂˣ) :=
    Finset.univ.filter (· ≠ 1)
  intro ε hε
  let K : ℝ := (nontrivialChars.card : ℝ) + 1
  have hKpos : 0 < K := by positivity
  have hC' : ∀ᶠ X : ℝ in atTop,
      ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ Sp P.p), (q : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log X) + C := by
    filter_upwards [hC] with X hX
    convert hX using 2
    ext q
    simp [Sp_eq_SpSet]
  have h_each : ∀ χ ∈ nontrivialChars, ∀ᶠ X : ℝ in atTop,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
        ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M)).card : ℝ) ≤
      (ε / K) * (X / Real.sqrt (Real.log X)) := by
    intro χ hχmem
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχmem).2
    exact excluded_sqf_smooth_little_o (Sp P.p) (badPrimes P χ) hSp_prime
      (badPrimes_subset_Sp P χ) (not_summable_badPrimes P hχ) C hC' M (ε / K)
      (div_pos hε hKpos)
  have hall : ∀ᶠ X : ℝ in atTop, ∀ χ ∈ nontrivialChars,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
        ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M)).card : ℝ) ≤
      (ε / K) * (X / Real.sqrt (Real.log X)) :=
    Filter.eventually_all_finset nontrivialChars |>.mpr h_each
  filter_upwards [hall, eventually_ge_atTop (4 : ℝ)] with X hX hX4
  -- Every `n ∈ smoothFinset P.p X \ goodFinset P X` must fail the sign-sum condition
  -- for some non-trivial `χ ∈ nontrivialChars`.
  have hsub : smoothFinset P.p X \ goodFinset P X ⊆
      nontrivialChars.biUnion fun χ =>
        (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
          ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M) := by
    intro n hn
    rw [Finset.mem_sdiff, goodFinset, Finset.mem_filter, not_and] at hn
    obtain ⟨hnsm, hnotgood⟩ := hn
    have hnotpow : ¬ Erdos1081.IsSumOfTwoSquarefull n := hnotgood hnsm
    rw [smoothFinset, Finset.mem_filter] at hnsm
    obtain ⟨hnIcc, hn1, hsqf, hpf⟩ := hnsm
    have hpf' : ∀ q ∈ n.primeFactors, q ∈ Sp P.p := hpf
    by_contra hnotmem
    apply hnotpow
    -- All non-trivial characters have ≥ M primes in `n.primeFactors` where they are ≠ 1.
    have hgeM : ∀ χ : RingClassGroup P →* ℂˣ, χ ≠ 1 →
        M ≤ (Finset.univ.filter fun q : n.primeFactors =>
          χ (classOfPlace P (splitPlace₁ P (hpf' q.1 q.2))) ≠ 1).card := by
      intro χ hχ
      have hnotχ : n ∉ (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
          ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M) := by
        intro hmem
        apply hnotmem
        exact Finset.mem_biUnion.mpr ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩, hmem⟩
      rw [Finset.mem_filter] at hnotχ
      have hge : M ≤ (n.primeFactors.filter (· ∈ badPrimes P χ)).card := by
        by_contra hlt
        push Not at hlt
        exact hnotχ ⟨hnIcc, hsqf, hpf', hlt⟩
      -- Show the two filter cardinalities are equal via `Subtype.val`.
      have heq : (Finset.univ.filter fun q : n.primeFactors =>
            χ (classOfPlace P (splitPlace₁ P (hpf' q.1 q.2))) ≠ 1).card =
          (n.primeFactors.filter (· ∈ badPrimes P χ)).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨q.2, hpf' q.1 q.2, hq.2⟩
        · intro a _ b _ hab
          exact Subtype.ext hab
        · intro q hq
          rw [Finset.mem_filter] at hq
          refine ⟨⟨q, hq.1⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hq.2 with ⟨hqSp, hne⟩
          exact hne
      omega
    obtain ⟨εs, hεs, hprod⟩ :=
      hM (fun q : n.primeFactors => classOfPlace P (splitPlace₁ P (hpf' q.1 q.2))) hgeM
    have hTne : n.primeFactors.Nonempty := by
      obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqdvd, by omega⟩⟩
    have hpow := isSumOfTwoSquarefull_of_sign_prod_eq_one P n.primeFactors hTne hpf' εs hεs hprod
    have hprod_eq : ∏ q ∈ n.primeFactors, q = n :=
      Nat.prod_primeFactors_of_squarefree hsqf
    rwa [hprod_eq] at hpow
  have hcard_le : ((smoothFinset P.p X \ goodFinset P X).card : ℝ) ≤
      ∑ χ ∈ nontrivialChars,
        (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
          Squarefree n ∧ (∀ q ∈ n.primeFactors, q ∈ Sp P.p) ∧
          ((n.primeFactors.filter (· ∈ badPrimes P χ)).card < M)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hXpos : 0 ≤ X / Real.sqrt (Real.log X) := by
    have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
    positivity
  calc
    ((smoothFinset P.p X \ goodFinset P X).card : ℝ)
        ≤ ∑ χ ∈ nontrivialChars, (ε / K) * (X / Real.sqrt (Real.log X)) :=
          hcard_le.trans (Finset.sum_le_sum fun χ hχ => hX χ hχ)
    _ = (nontrivialChars.card : ℝ) * (ε / K) * (X / Real.sqrt (Real.log X)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε * (X / Real.sqrt (Real.log X)) := by
          have hrat : (nontrivialChars.card : ℝ) * (ε / K) ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hKpos]
            have : (nontrivialChars.card : ℝ) ≤ K := by dsimp [K]; linarith
            nlinarith
          exact mul_le_mul_of_nonneg_right hrat hXpos

/-- Pairwise intersection of `goodFinset P₁ X` and `goodFinset P₂ X` has size
`o(X / √(log X))` for distinct good primes `P₁.p ≠ P₂.p`. -/
private lemma inter_good_little_o (P₁ P₂ : GoodPrime) (hne : P₁.p ≠ P₂.p) :
    ∀ ε > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      (((goodFinset P₁ X ∩ goodFinset P₂ X).card : ℝ)) ≤
        ε * (X / Real.sqrt (Real.log X)) := by
  obtain ⟨C, hC⟩ :=
    harmonic_SpSet_inter_upper P₁.prime P₁.mod8 P₁.ge11 P₂.prime P₂.mod8 P₂.ge11 hne
  intro ε hε
  -- `√X / (X / √(log X)) = √(log X) / √X → 0` and `(log X)^(-1/4) → 0`.
  have h1 : Tendsto (fun X : ℝ => Real.sqrt X / (X / Real.sqrt (Real.log X))) atTop (𝓝 0) := by
    have hlog : (fun X : ℝ => Real.log X) =o[atTop] (fun X : ℝ => X) :=
      Real.isLittleO_log_id_atTop
    have hlim : Tendsto (fun X : ℝ => Real.log X / X) atTop (𝓝 0) := hlog.tendsto_div_nhds_zero
    have hsqrt : Tendsto (fun X : ℝ => Real.sqrt (Real.log X / X)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hlim
      rw [Real.sqrt_zero] at h
      exact h
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    have hlognn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    rw [Real.sqrt_div hlognn, div_div_eq_mul_div,
      show Real.sqrt X * Real.sqrt (Real.log X) / X = Real.sqrt (Real.log X) / Real.sqrt X by
        have hspos : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
        field_simp [hspos]
        rw [Real.sq_sqrt hXpos.le]
        ring]
  have h2 : Tendsto (fun X : ℝ => (Real.log X) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp Real.tendsto_log_atTop
  have hK : 0 < 4 * Real.log 4 * Real.exp C := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hev1 : ∀ᶠ X : ℝ in atTop,
      Real.sqrt X / (X / Real.sqrt (Real.log X)) < ε / 2 :=
    h1.eventually (gt_mem_nhds (half_pos hε))
  have hev2 : ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ (-(1 / 4 : ℝ)) < ε / (2 * (4 * Real.log 4 * Real.exp C)) :=
    h2.eventually (gt_mem_nhds (div_pos hε (by positivity)))
  filter_upwards [hC, hev1, hev2, eventually_ge_atTop (Real.exp 1), eventually_ge_atTop (4 : ℝ)]
    with X hCX h1X h2X hXe hX4
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hXe
  have hlogpos : 0 < Real.log X := by linarith
  have hQpos : 0 < X / Real.sqrt (Real.log X) := by positivity
  have hsub : goodFinset P₁ X ∩ goodFinset P₂ X ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet P₁.p ∩ SpSet P₂.p := by
    intro n hn
    rw [Finset.mem_inter, goodFinset, goodFinset, Finset.mem_filter, Finset.mem_filter,
      smoothFinset, smoothFinset, Finset.mem_filter, Finset.mem_filter] at hn
    rw [Finset.mem_filter]
    exact ⟨hn.1.1.1, hn.1.1.2.2.1, fun q hq => ⟨hn.1.1.2.2.2 q hq, hn.2.1.2.2.2 q hq⟩⟩
  have hcheb := card_sqf_smooth_le (SpSet P₁.p ∩ SpSet P₂.p)
    (fun _ ⟨⟨hq, _⟩, _⟩ => hq) X hX4
  have hexp : Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p), (q : ℝ)⁻¹) ≤
      (Real.log X) ^ (1 / 4 : ℝ) * Real.exp C := by
    calc
      Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p), (q : ℝ)⁻¹)
          ≤ Real.exp ((1 / 4 : ℝ) * Real.log (Real.log X) + C) := Real.exp_le_exp.mpr hCX
      _ = Real.exp ((1 / 4 : ℝ) * Real.log (Real.log X)) * Real.exp C := Real.exp_add _ _
      _ = (Real.log X) ^ (1 / 4 : ℝ) * Real.exp C := by
            rw [mul_comm (1 / 4 : ℝ), ← Real.rpow_def_of_pos hlogpos]
  have hterm1 : Real.sqrt X ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) :=
    (div_lt_iff₀ hQpos).mp h1X |>.le
  have hpow_id : (X / Real.log X) * (Real.log X) ^ (1 / 4 : ℝ) =
      (Real.log X) ^ (-(1 / 4 : ℝ)) * (X / Real.sqrt (Real.log X)) := by
    rw [Real.sqrt_eq_rpow]
    have h1r : (Real.log X) ^ (1 / 4 : ℝ) / Real.log X =
        (Real.log X) ^ (-(1 / 4 : ℝ)) / (Real.log X) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub_one hlogpos.ne', ← Real.rpow_sub hlogpos]
      congr 1
      norm_num
    calc
      (X / Real.log X) * (Real.log X) ^ (1 / 4 : ℝ)
          = X * ((Real.log X) ^ (1 / 4 : ℝ) / Real.log X) := by ring
      _ = X * ((Real.log X) ^ (-(1 / 4 : ℝ)) / (Real.log X) ^ (1 / 2 : ℝ)) := by rw [h1r]
      _ = (Real.log X) ^ (-(1 / 4 : ℝ)) * (X / (Real.log X) ^ (1 / 2 : ℝ)) := by ring
  have hterm2 : 4 * Real.log 4 * (X / Real.log X) * ((Real.log X) ^ (1 / 4 : ℝ) * Real.exp C) ≤
      (ε / 2) * (X / Real.sqrt (Real.log X)) := by
    calc
      4 * Real.log 4 * (X / Real.log X) * ((Real.log X) ^ (1 / 4 : ℝ) * Real.exp C)
          = (4 * Real.log 4 * Real.exp C) * ((X / Real.log X) * (Real.log X) ^ (1 / 4 : ℝ)) := by
            ring
      _ = (4 * Real.log 4 * Real.exp C) *
            ((Real.log X) ^ (-(1 / 4 : ℝ)) * (X / Real.sqrt (Real.log X))) := by rw [hpow_id]
      _ = ((4 * Real.log 4 * Real.exp C) * (Real.log X) ^ (-(1 / 4 : ℝ))) *
            (X / Real.sqrt (Real.log X)) := by ring
      _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) := by
            apply mul_le_mul_of_nonneg_right _ hQpos.le
            have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (4 * Real.log 4 * Real.exp C) by positivity)).mp h2X
            linarith
  have hcard : ((goodFinset P₁ X ∩ goodFinset P₂ X).card : ℝ) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet P₁.p ∩ SpSet P₂.p).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcoeff_nn : 0 ≤ 4 * Real.log 4 * (X / Real.log X) := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  have hcheb' :
      (((Finset.Icc 1 ⌊X⌋₊).filter fun n =>
        Squarefree n ∧ ∀ q ∈ n.primeFactors, q ∈ SpSet P₁.p ∩ SpSet P₂.p).card : ℝ) ≤
      Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
        Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p), (q : ℝ)⁻¹) := by
    convert hcheb using 1
    · congr 2
      ext n
      simp
    · congr 4
      ext q
      simp
  calc
    ((goodFinset P₁ X ∩ goodFinset P₂ X).card : ℝ)
        ≤ Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
            Real.exp (∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (· ∈ SpSet P₁.p ∩ SpSet P₂.p),
              (q : ℝ)⁻¹) := hcard.trans hcheb'
    _ ≤ Real.sqrt X + 4 * Real.log 4 * (X / Real.log X) *
            ((Real.log X) ^ (1 / 4 : ℝ) * Real.exp C) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp hcoeff_nn)
    _ ≤ (ε / 2) * (X / Real.sqrt (Real.log X)) + (ε / 2) * (X / Real.sqrt (Real.log X)) :=
          add_le_add hterm1 hterm2
    _ = ε * (X / Real.sqrt (Real.log X)) := by ring

/-- Bonferroni inclusion-exclusion lower bound for finite unions of finsets. -/
private lemma card_biUnion_ge_sum_sub_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → Finset β) :
    (∑ a ∈ S, (f a).card : ℤ) - ∑ a ∈ S, ∑ b ∈ S.erase a, (f a ∩ f b).card ≤
      ((S.biUnion f).card : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hcard_union : ((f a ∪ S.biUnion f).card : ℤ) =
        ((f a).card : ℤ) + ((S.biUnion f).card : ℤ) - ((f a ∩ S.biUnion f).card : ℤ) := by
      have h := Finset.card_union_add_card_inter (f a) (S.biUnion f)
      omega
    have hinter_le : ((f a ∩ S.biUnion f).card : ℤ) ≤ ∑ b ∈ S, ((f a ∩ f b).card : ℤ) := by
      rw [Finset.inter_biUnion]
      exact_mod_cast Finset.card_biUnion_le
    have hsum_inter :
        (∑ x ∈ insert a S, ∑ y ∈ (insert a S).erase x, ((f x ∩ f y).card : ℤ)) =
          (∑ y ∈ S, ((f a ∩ f y).card : ℤ)) +
          ∑ x ∈ S, (((f x ∩ f a).card : ℤ) + ∑ y ∈ S.erase x, ((f x ∩ f y).card : ℤ)) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have h_er : (insert a S).erase x = insert a (S.erase x) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyx, rfl | hyS⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, hyS⟩
        · rintro (rfl | ⟨hyx, hyS⟩)
          · exact ⟨fun h => ha (h ▸ hx), Or.inl rfl⟩
          · exact ⟨hyx, Or.inr hyS⟩
      rw [h_er, Finset.sum_insert (by simp [ha])]
    push_cast at ih ⊢
    rw [hcard_union, hsum_inter, Finset.sum_add_distrib]
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ S, ((f x ∩ f a).card : ℤ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith

/-- Main theorem (Odoni 1981): `A(x)` is NOT asymptotic to `c * x / √(log x)` for any `c > 0`.
Indeed, `A(x) / (x / √(log x)) → +∞` as `x → +∞`. -/
theorem erdos_1081 :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦ (Erdos1081.A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) := by
  rintro ⟨c₀, hc₀, hasymp⟩
  obtain ⟨c, hc_pos, hc_div, hc_lower⟩ := exists_smooth_lower_bound_divergent
  obtain ⟨S, hS_good, hS_sum⟩ := hc_div (4 * c₀ + 2)
  -- Package each `p ∈ S` as a `GoodPrime`.
  let mkGP (p : ℕ) (hp : p ∈ S) : GoodPrime :=
    ⟨p, (hS_good p hp).1, (hS_good p hp).2.1, (hS_good p hp).2.2⟩
  -- For each `p ∈ S`, eventually `(goodFinset (mkGP p hp) X).card ≥ (c p / 2) * (X / √(log X))`.
  have hgood_lower : ∀ᶠ X : ℝ in atTop, ∀ p (hp : p ∈ S),
      (c p / 2) * (X / Real.sqrt (Real.log X)) ≤ ((goodFinset (mkGP p hp) X).card : ℝ) := by
    have h_each : ∀ p ∈ S, ∀ᶠ X : ℝ in atTop,
        ∀ hp : p ∈ S, (c p / 2) * (X / Real.sqrt (Real.log X)) ≤
          ((goodFinset (mkGP p hp) X).card : ℝ) := by
      intro p hp
      have hcp : 0 < c p := hc_pos p (hS_good p hp).1 (hS_good p hp).2.1 (hS_good p hp).2.2
      have hsm := hc_lower p (hS_good p hp).1 (hS_good p hp).2.1 (hS_good p hp).2.2
      have hdiff := smooth_sdiff_good_little_o (mkGP p hp) (c p / 2) (half_pos hcp)
      filter_upwards [hsm, hdiff] with X hsmX hdiffX hp'
      have hsub : goodFinset (mkGP p hp') X ⊆ smoothFinset p X := Finset.filter_subset _ _
      have hcard_eq : ((smoothFinset p X).card : ℝ) =
          ((goodFinset (mkGP p hp') X).card : ℝ) +
          ((smoothFinset p X \ goodFinset (mkGP p hp') X).card : ℝ) := by
        have h := Finset.card_sdiff_add_card_eq_card hsub
        have : (smoothFinset p X).card =
            (goodFinset (mkGP p hp') X).card + (smoothFinset p X \ goodFinset (mkGP p hp') X).card := by
          omega
        exact_mod_cast this
      have hsmX' : c p * (X / Real.sqrt (Real.log X)) ≤ ((smoothFinset p X).card : ℝ) := hsmX
      -- `mkGP p hp` and `mkGP p hp'` are definitionally equal by proof irrelevance.
      change (c p / 2) * (X / Real.sqrt (Real.log X)) ≤ ((goodFinset (mkGP p hp) X).card : ℝ)
      linarith
    have hall := (Filter.eventually_all_finset S).mpr h_each
    filter_upwards [hall] with X hX p hp using hX p hp hp
  -- Pairwise intersections are collectively `≤ (1/2) * (X / √(log X))`.
  let pairCount : ℝ := (S.card * S.card : ℕ) + 1
  have hpairPos : 0 < pairCount := by positivity
  have hinter_upper : ∀ᶠ X : ℝ in atTop,
      ∀ p (hp : p ∈ S), ∀ q (hq : q ∈ S.erase p),
        ((goodFinset (mkGP p hp) X ∩ goodFinset (mkGP q (Finset.mem_of_mem_erase hq)) X).card : ℝ) ≤
          (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
    have h_each : ∀ p ∈ S, ∀ᶠ X : ℝ in atTop,
        ∀ hp : p ∈ S, ∀ q (hq : q ∈ S.erase p),
          ((goodFinset (mkGP p hp) X ∩
            goodFinset (mkGP q (Finset.mem_of_mem_erase hq)) X).card : ℝ) ≤
          (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
      intro p hp
      have h_inner : ∀ q ∈ S.erase p, ∀ᶠ X : ℝ in atTop,
          ∀ hq : q ∈ S.erase p,
            ((goodFinset (mkGP p hp) X ∩
              goodFinset (mkGP q (Finset.mem_of_mem_erase hq)) X).card : ℝ) ≤
            (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
        intro q hq
        have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        have hlo := inter_good_little_o (mkGP p hp) (mkGP q (Finset.mem_of_mem_erase hq)) hne
          (1 / (2 * pairCount)) (by positivity)
        filter_upwards [hlo] with X hX hq' using hX
      have hall_q := (Filter.eventually_all_finset (S.erase p)).mpr h_inner
      filter_upwards [hall_q] with X hX hp' q hq using hX q hq hq
    have hall_p := (Filter.eventually_all_finset S).mpr h_each
    filter_upwards [hall_p] with X hX p hp q hq using hX p hp hp q hq
  -- From `hasymp`, eventually `(A X : ℝ) ≤ (3 / 2) * (c₀ * X / √(log X))`.
  have hA_upper : ∀ᶠ X : ℝ in atTop,
      (Erdos1081.A X : ℝ) ≤ (3 / 2 : ℝ) * (c₀ * X / Real.sqrt (Real.log X)) := by
    have hlo : (fun x : ℝ => (Erdos1081.A x : ℝ) - c₀ * x / Real.sqrt (Real.log x)) =o[atTop]
        (fun x : ℝ => c₀ * x / Real.sqrt (Real.log x)) := hasymp
    have hhalf := hlo.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hhalf, eventually_ge_atTop (4 : ℝ)] with X hX hX4
    have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
    have hrhs_pos : 0 < c₀ * X / Real.sqrt (Real.log X) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrhs_pos] at hX
    have := (abs_le.mp hX).2
    linarith
  -- Combine all three eventual bounds at a single large `X ≥ 4`.
  obtain ⟨X, hX4, hgl, hiu, hAu⟩ :=
    (eventually_ge_atTop (4 : ℝ) |>.and (hgood_lower.and (hinter_upper.and hA_upper))).exists
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hQpos : 0 < X / Real.sqrt (Real.log X) := by positivity
  -- Define the family `F : ℕ → Finset ℕ` on `S`.
  let F : ℕ → Finset ℕ := fun p =>
    if hp : p ∈ S then goodFinset (mkGP p hp) X else ∅
  -- Every element of `S.biUnion F` lies in `{n | 0 < n ∧ (n : ℝ) ≤ X ∧ IsSumOfTwoSquarefull n}`.
  have hU_sub : ((S.biUnion F : Finset ℕ) : Set ℕ) ⊆
      {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Erdos1081.IsSumOfTwoSquarefull n} := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_biUnion] at hn
    obtain ⟨p, hpS, hnp⟩ := hn
    simp only [F, dite_eq_left hpS, goodFinset, smoothFinset, Finset.mem_filter, Finset.mem_Icc] at hnp
    refine ⟨by omega, ?_, hnp.2⟩
    exact (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp hnp.1.1.2
  have hset_fin : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ X ∧ Erdos1081.IsSumOfTwoSquarefull n}.Finite := by
    refine (Finset.Icc 1 ⌊X⌋₊).finite_toSet.subset ?_
    intro n ⟨hn0, hnX, _⟩
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hn0, Nat.le_floor hnX⟩
  have hU_le_A : ((S.biUnion F).card : ℝ) ≤ (Erdos1081.A X : ℝ) := by
    unfold Erdos1081.A
    have h := Set.ncard_le_ncard hU_sub hset_fin
    rw [Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hbonf : (∑ p ∈ S, ((F p).card : ℝ)) -
      ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ) ≤ ((S.biUnion F).card : ℝ) := by
    have h := card_biUnion_ge_sum_sub_inter S F
    exact_mod_cast h
  have hsum_F : (∑ p ∈ S, c p / 2) * (X / Real.sqrt (Real.log X)) ≤
      ∑ p ∈ S, ((F p).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [F, dite_eq_left hp]
    exact hgl p hp
  have hsum_inter : ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ) ≤
      (1 / 2 : ℝ) * (X / Real.sqrt (Real.log X)) := by
    have h1 : ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ) ≤
        ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) := by
      refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
      have hqS : q ∈ S := Finset.mem_of_mem_erase hq
      simp only [F, dite_eq_left hp, dite_eq_left hqS]
      exact hiu p hp q hq
    have h2 : ∑ p ∈ S, ∑ _q ∈ S.erase p, (1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X)) ≤
        ((S.card * S.card : ℕ) : ℝ) * ((1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X))) := by
      have hcard_sum : (∑ p ∈ S, (S.erase p).card) ≤ S.card * S.card := by
        calc
          ∑ p ∈ S, (S.erase p).card ≤ ∑ _p ∈ S, S.card :=
            Finset.sum_le_sum fun p _ => Finset.card_erase_le
          _ = S.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      have hcs : (∑ p ∈ S, ((S.erase p).card : ℝ)) ≤ ((S.card * S.card : ℕ) : ℝ) := by
        exact_mod_cast hcard_sum
      exact mul_le_mul_of_nonneg_right hcs (by positivity)
    have h3 : ((S.card * S.card : ℕ) : ℝ) * (1 / (2 * pairCount)) ≤ 1 / 2 := by
      have hle : ((S.card * S.card : ℕ) : ℝ) ≤ pairCount := by dsimp [pairCount]; linarith
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * pairCount)]
      linarith
    calc
      ∑ p ∈ S, ∑ q ∈ S.erase p, ((F p ∩ F q).card : ℝ)
          ≤ ((S.card * S.card : ℕ) : ℝ) *
              ((1 / (2 * pairCount)) * (X / Real.sqrt (Real.log X))) := h1.trans h2
      _ = (((S.card * S.card : ℕ) : ℝ) * (1 / (2 * pairCount))) *
              (X / Real.sqrt (Real.log X)) := by ring
      _ ≤ (1 / 2 : ℝ) * (X / Real.sqrt (Real.log X)) :=
            mul_le_mul_of_nonneg_right h3 hQpos.le
  have hsum_half : 2 * c₀ + 1 < ∑ p ∈ S, c p / 2 := by
    rw [← Finset.sum_div]
    linarith
  have hA_lower : (2 * c₀ + 1 / 2) * (X / Real.sqrt (Real.log X)) < (Erdos1081.A X : ℝ) := by
    have hstrict : (2 * c₀ + 1) * (X / Real.sqrt (Real.log X)) <
        (∑ p ∈ S, c p / 2) * (X / Real.sqrt (Real.log X)) :=
      mul_lt_mul_of_pos_right hsum_half hQpos
    linarith
  have hA_upper' : (Erdos1081.A X : ℝ) ≤ (3 / 2 * c₀) * (X / Real.sqrt (Real.log X)) := by
    have : (3 / 2 : ℝ) * (c₀ * X / Real.sqrt (Real.log X)) =
        (3 / 2 * c₀) * (X / Real.sqrt (Real.log X)) := by ring
    linarith
  have hcontra : (2 * c₀ + 1 / 2) * (X / Real.sqrt (Real.log X)) <
      (3 / 2 * c₀) * (X / Real.sqrt (Real.log X)) := lt_of_lt_of_le hA_lower hA_upper'
  have hcoeff : 2 * c₀ + 1 / 2 < 3 / 2 * c₀ := lt_of_mul_lt_mul_right hcontra hQpos.le
  linarith

end JSP000898

namespace Erdos1081

/--
**Erdős Problem #1081 (`JSP-000898`, Odoni 1981)**:
Let `A(x)` count the number of integers `1 ≤ n ≤ x` that are the sum of two positive
squarefull (powerful) numbers. Then there is no constant `c > 0` such that
`A(x) ~ c * x / √(log x)` as `x → ∞`.
-/
theorem erdos_1081 :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦ (A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  JSP000898.erdos_1081

end Erdos1081
