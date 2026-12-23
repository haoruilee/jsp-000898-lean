module

public import JSP000898.Defs
public import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import all OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
import all Mathlib.RingTheory.ClassGroup.Basic


/-!
# Ring class group of `ℤ[p√(-p)]` for primes `p ≡ 3 (mod 8)`, `p ≥ 11`

For every prime `p` with `p % 8 = 3` and `11 ≤ p`, this module constructs:
* the imaginary quadratic field `K = ℚ(√(-p))`,
* the open subgroup `ringOpenSubgroup P ≤ Idele K` corresponding to the order `ℤ[p√(-p)]`,
* the finite abelian ring class group `RingClassGroup P` of odd cardinality,
* the split places `splitPlace₁`, `splitPlace₂` above `q ∈ Sp p`,
* the Hecke character lift `toHecke`,
* the norm-extraction theorem `isSumOfTwoSquarefull_of_sign_prod_eq_one`.
-/

@[expose] public section

noncomputable section

namespace JSP000898

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

/-! ### Good primes and the split-prime set `Sp` -/

/-- A prime `p` with `p % 8 = 3` and `11 ≤ p`. -/
structure GoodPrime where
  p : ℕ
  prime : p.Prime
  mod8 : p % 8 = 3
  ge11 : 11 ≤ p

/-- The set of odd primes `q ≠ p` that split in `ℚ(√(-p))`. -/
def Sp (p : ℕ) : Set ℕ :=
  {q | ∃ hq : q.Prime, q ≠ 2 ∧ q ≠ p ∧
    letI : Fact q.Prime := ⟨hq⟩
    legendreSym q (-(p : ℤ)) = 1}

lemma mem_Sp_iff {p q : ℕ} [Fact q.Prime] :
    q ∈ Sp p ↔ q ≠ 2 ∧ q ≠ p ∧ legendreSym q (-(p : ℤ)) = 1 := by
  constructor
  · rintro ⟨_, h2, hp, hleg⟩
    exact ⟨h2, hp, by convert hleg⟩
  · rintro ⟨h2, hp, hleg⟩
    exact ⟨Fact.out, h2, hp, by convert hleg⟩

namespace GoodPrime

lemma pos (P : GoodPrime) : 0 < P.p := P.prime.pos
lemma ne_zero (P : GoodPrime) : P.p ≠ 0 := P.prime.ne_zero
lemma odd (P : GoodPrime) : Odd P.p := ⟨P.p / 2, by have := P.mod8; omega⟩
lemma ne_two (P : GoodPrime) : P.p ≠ 2 := by have := P.ge11; omega
lemma mod4 (P : GoodPrime) : P.p % 4 = 3 := by have := P.mod8; omega

/-- `(p + 1) / 4`, which is an odd natural number when `p ≡ 3 (mod 8)`. -/
def kVal (P : GoodPrime) : ℕ := (P.p + 1) / 4

lemma four_mul_kVal (P : GoodPrime) : 4 * P.kVal = P.p + 1 := by
  have := P.mod8
  unfold kVal
  omega

lemma kVal_odd (P : GoodPrime) : Odd P.kVal := by
  have := P.mod8
  refine ⟨P.kVal / 2, ?_⟩
  unfold kVal
  omega

end GoodPrime

/-! ### The imaginary quadratic field `K = ℚ(√(-p))` -/

/-- The defining polynomial `X^2 + p` over `ℚ`. -/
def quadPoly (P : GoodPrime) : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C (P.p : ℚ)

lemma quadPoly_monic (P : GoodPrime) : (quadPoly P).Monic := by
  unfold quadPoly
  have h1 : (Polynomial.X ^ 2 : Polynomial ℚ).Monic := Polynomial.monic_X_pow 2
  refine h1.add_of_left ?_
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_C_le.trans_lt (by decide)

lemma quadPoly_natDegree (P : GoodPrime) : (quadPoly P).natDegree = 2 := by
  unfold quadPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

lemma quadPoly_ne_zero (P : GoodPrime) : quadPoly P ≠ 0 :=
  (quadPoly_monic P).ne_zero

lemma quadPoly_irreducible (P : GoodPrime) : Irreducible (quadPoly P) := by
  have hdeg2 : (quadPoly P).natDegree = 2 := quadPoly_natDegree P
  have hne0 : quadPoly P ≠ 0 := quadPoly_ne_zero P
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne0)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg2]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff]
      refine ⟨a.coeff 0, isUnit_iff_ne_zero.mpr (fun hc => ha0 ?_),
        (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff]
        refine ⟨b.coeff 0, isUnit_iff_ne_zero.mpr (fun hc => hb0 ?_),
          (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        set r : ℚ := -(a.coeff 0) / a.coeff 1
        have har : a.eval r = 0 := by
          have haeq := Polynomial.eq_X_add_C_of_degree_le_one (p := a)
            (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; decide)
          rw [haeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
          field_simp [hlc]
          ring
        have hqr : (quadPoly P).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, har, zero_mul]
        simp only [quadPoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hqr
        have hp : (0 : ℚ) < (P.p : ℚ) := Nat.cast_pos.mpr P.pos
        have hsq : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
        linarith

instance (P : GoodPrime) : Fact (Irreducible (quadPoly P)) :=
  ⟨quadPoly_irreducible P⟩

/-- The imaginary quadratic field `ℚ(√(-p))`. -/
abbrev QuadField (P : GoodPrime) : Type := AdjoinRoot (quadPoly P)

instance (P : GoodPrime) : Field (QuadField P) :=
  inferInstanceAs (Field (AdjoinRoot (quadPoly P)))

instance (P : GoodPrime) : CharZero (QuadField P) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (QuadField P)).injective

/-- The power basis `{1, √(-p)}` of `QuadField P` over `ℚ`. -/
def quadPowerBasis (P : GoodPrime) : PowerBasis ℚ (QuadField P) :=
  AdjoinRoot.powerBasis (quadPoly_ne_zero P)

lemma quadPowerBasis_dim (P : GoodPrime) : (quadPowerBasis P).dim = 2 := by
  simp [quadPowerBasis, AdjoinRoot.powerBasis_dim, quadPoly_natDegree]

instance (P : GoodPrime) : Module.Finite ℚ (QuadField P) :=
  (quadPowerBasis P).finite

instance (P : GoodPrime) : NumberField (QuadField P) :=
  NumberField.of_module_finite ℚ (QuadField P)

lemma finrank_quadField (P : GoodPrime) : Module.finrank ℚ (QuadField P) = 2 := by
  rw [(quadPowerBasis P).finrank, quadPowerBasis_dim]

/-- The distinguished square root `√(-p) ∈ QuadField P`. -/
def sqP (P : GoodPrime) : QuadField P := AdjoinRoot.root (quadPoly P)

@[simp] lemma sqP_sq (P : GoodPrime) : sqP P ^ 2 = -(P.p : QuadField P) := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (quadPoly P)) (sqP P)
      (Polynomial.X ^ 2 + Polynomial.C (P.p : ℚ)) = 0 :=
    AdjoinRoot.eval₂_root (quadPoly P)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [map_natCast] at h
  exact eq_neg_of_add_eq_zero_left h

lemma sqP_ne_zero (P : GoodPrime) : sqP P ≠ 0 := by
  intro h
  have hsq := sqP_sq P
  rw [h, zero_pow two_ne_zero] at hsq
  have hp : (P.p : QuadField P) ≠ 0 := Nat.cast_ne_zero.mpr P.ne_zero
  exact hp (neg_eq_zero.mp hsq.symm)

/-! ### Rational coordinates and Galois conjugation -/

def fin2Equiv (P : GoodPrime) : Fin (quadPowerBasis P).dim ≃ Fin 2 :=
  finCongr (quadPowerBasis_dim P)

/-- The `ℚ`-basis `{1, √(-p)}` of `QuadField P`. -/
def quadBasis (P : GoodPrime) : Module.Basis (Fin 2) ℚ (QuadField P) :=
  (quadPowerBasis P).basis.reindex (fin2Equiv P)

@[simp] lemma quadBasis_zero (P : GoodPrime) : quadBasis P 0 = 1 := by
  rw [quadBasis, Module.Basis.reindex_apply, (quadPowerBasis P).basis_eq_pow]
  have h0 : ((fin2Equiv P).symm 0 : ℕ) = 0 := rfl
  rw [h0, pow_zero]

@[simp] lemma quadBasis_one (P : GoodPrime) : quadBasis P 1 = sqP P := by
  rw [quadBasis, Module.Basis.reindex_apply, (quadPowerBasis P).basis_eq_pow]
  have h1 : ((fin2Equiv P).symm 1 : ℕ) = 1 := rfl
  rw [h1, pow_one]
  simp [quadPowerBasis, sqP]

/-- Real (rational) coordinate of `z = a + b √(-p)`. -/
def reQ {P : GoodPrime} : QuadField P →ₗ[ℚ] ℚ :=
  (quadBasis P).coord 0

/-- Imaginary (`√(-p)`) coordinate of `z = a + b √(-p)`. -/
def imQ {P : GoodPrime} : QuadField P →ₗ[ℚ] ℚ :=
  (quadBasis P).coord 1

lemma eq_reQ_add_imQ {P : GoodPrime} (z : QuadField P) :
    z = (reQ z : QuadField P) + (imQ z : QuadField P) * sqP P := by
  have h := ((quadBasis P).sum_repr z).symm
  rw [Fin.sum_univ_two] at h
  simp only [quadBasis_zero, quadBasis_one, Algebra.smul_def, mul_one] at h
  exact h

@[simp] lemma reQ_ratCast {P : GoodPrime} (a : ℚ) : reQ (a : QuadField P) = a := by
  have h : (a : QuadField P) = a • quadBasis P 0 := by simp [Algebra.smul_def]
  rw [h, map_smul, reQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp] lemma imQ_ratCast {P : GoodPrime} (a : ℚ) : imQ (a : QuadField P) = 0 := by
  have h : (a : QuadField P) = a • quadBasis P 0 := by simp [Algebra.smul_def]
  rw [h, map_smul, imQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp] lemma reQ_one {P : GoodPrime} : reQ (1 : QuadField P) = 1 := by
  simpa using reQ_ratCast (P := P) 1

@[simp] lemma imQ_one {P : GoodPrime} : imQ (1 : QuadField P) = 0 := by
  simpa using imQ_ratCast (P := P) 1

@[simp] lemma reQ_sqP (P : GoodPrime) : reQ (sqP P) = 0 := by
  rw [← quadBasis_one P, reQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp] lemma imQ_sqP (P : GoodPrime) : imQ (sqP P) = 1 := by
  rw [← quadBasis_one P, imQ, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

lemma reQ_add_mul_sqP {P : GoodPrime} (a b : ℚ) :
    reQ ((a : QuadField P) + (b : QuadField P) * sqP P) = a := by
  have h : (b : QuadField P) * sqP P = b • sqP P := by simp [Algebra.smul_def]
  rw [map_add, reQ_ratCast, h, map_smul, reQ_sqP, smul_zero, add_zero]

lemma imQ_add_mul_sqP {P : GoodPrime} (a b : ℚ) :
    imQ ((a : QuadField P) + (b : QuadField P) * sqP P) = b := by
  have h : (b : QuadField P) * sqP P = b • sqP P := by simp [Algebra.smul_def]
  rw [map_add, imQ_ratCast, h, map_smul, imQ_sqP, smul_eq_mul, mul_one, zero_add]

lemma quadField_ext {P : GoodPrime} {x y : QuadField P}
    (hr : reQ x = reQ y) (hi : imQ x = imQ y) : x = y := by
  rw [eq_reQ_add_imQ x, eq_reQ_add_imQ y, hr, hi]

lemma reQ_mul {P : GoodPrime} (x y : QuadField P) :
    reQ (x * y) = reQ x * reQ y - (P.p : ℚ) * imQ x * imQ y := by
  conv_lhs => rw [eq_reQ_add_imQ x, eq_reQ_add_imQ y]
  have hmul :
      ((reQ x : QuadField P) + (imQ x : QuadField P) * sqP P) *
      ((reQ y : QuadField P) + (imQ y : QuadField P) * sqP P) =
      (((reQ x * reQ y - (P.p : ℚ) * imQ x * imQ y : ℚ) : QuadField P) +
        ((reQ x * imQ y + imQ x * reQ y : ℚ) : QuadField P) * sqP P) := by
    push_cast
    linear_combination (imQ x : QuadField P) * (imQ y : QuadField P) * sqP_sq P
  rw [hmul, reQ_add_mul_sqP]

lemma imQ_mul {P : GoodPrime} (x y : QuadField P) :
    imQ (x * y) = reQ x * imQ y + imQ x * reQ y := by
  conv_lhs => rw [eq_reQ_add_imQ x, eq_reQ_add_imQ y]
  have hmul :
      ((reQ x : QuadField P) + (imQ x : QuadField P) * sqP P) *
      ((reQ y : QuadField P) + (imQ y : QuadField P) * sqP P) =
      (((reQ x * reQ y - (P.p : ℚ) * imQ x * imQ y : ℚ) : QuadField P) +
        ((reQ x * imQ y + imQ x * reQ y : ℚ) : QuadField P) * sqP P) := by
    push_cast
    linear_combination (imQ x : QuadField P) * (imQ y : QuadField P) * sqP_sq P
  rw [hmul, imQ_add_mul_sqP]

/-- Galois conjugation `√(-p) ↦ -√(-p)` on `QuadField P`. -/
def conjHom (P : GoodPrime) : QuadField P →ₐ[ℚ] QuadField P :=
  AdjoinRoot.liftAlgHom (quadPoly P) (Algebra.ofId ℚ (QuadField P)) (-sqP P) (by
    simp [quadPoly, sqP_sq])

@[simp] lemma conjHom_sqP (P : GoodPrime) : conjHom P (sqP P) = -sqP P :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma conjHom_invol (P : GoodPrime) (z : QuadField P) : conjHom P (conjHom P z) = z := by
  rw [eq_reQ_add_imQ z]
  simp [map_add, map_mul, conjHom_sqP]

/-- Galois conjugation as a `ℚ`-algebra automorphism of `QuadField P`. -/
def conj (P : GoodPrime) : QuadField P ≃ₐ[ℚ] QuadField P :=
  AlgEquiv.ofAlgHom (conjHom P) (conjHom P)
    (AlgHom.ext (conjHom_invol P)) (AlgHom.ext (conjHom_invol P))

@[simp] lemma conj_sqP (P : GoodPrime) : conj P (sqP P) = -sqP P := conjHom_sqP P
@[simp] lemma conj_symm (P : GoodPrime) : (conj P).symm = conj P := rfl
@[simp] lemma conj_conj (P : GoodPrime) (z : QuadField P) : conj P (conj P z) = z :=
  conjHom_invol P z

@[simp] lemma reQ_conj {P : GoodPrime} (z : QuadField P) : reQ (conj P z) = reQ z := by
  conv_lhs => rw [eq_reQ_add_imQ z]
  have : conj P ((reQ z : QuadField P) + (imQ z : QuadField P) * sqP P) =
      (reQ z : QuadField P) + ((-imQ z : ℚ) : QuadField P) * sqP P := by
    simp [map_add, map_mul, conj_sqP]
  rw [this, reQ_add_mul_sqP]

@[simp] lemma imQ_conj {P : GoodPrime} (z : QuadField P) : imQ (conj P z) = -imQ z := by
  conv_lhs => rw [eq_reQ_add_imQ z]
  have : conj P ((reQ z : QuadField P) + (imQ z : QuadField P) * sqP P) =
      (reQ z : QuadField P) + ((-imQ z : ℚ) : QuadField P) * sqP P := by
    simp [map_add, map_mul, conj_sqP]
  rw [this, imQ_add_mul_sqP]

lemma add_conj {P : GoodPrime} (z : QuadField P) :
    z + conj P z = ((2 * reQ z : ℚ) : QuadField P) := by
  apply quadField_ext <;> simp [two_mul]

lemma mul_conj {P : GoodPrime} (z : QuadField P) :
    z * conj P z = ((reQ z ^ 2 + (P.p : ℚ) * imQ z ^ 2 : ℚ) : QuadField P) := by
  apply quadField_ext
  · rw [reQ_mul, reQ_conj, imQ_conj, reQ_ratCast]; ring
  · rw [imQ_mul, reQ_conj, imQ_conj, imQ_ratCast]; ring

lemma algebraNorm_quadField {P : GoodPrime} (z : QuadField P) :
    Algebra.norm ℚ z = reQ z ^ 2 + (P.p : ℚ) * imQ z ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (quadBasis P)]
  rw [Matrix.det_fin_two]
  have h00 : Algebra.leftMulMatrix (quadBasis P) z 0 0 = reQ z := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, reQ]
  have h10 : Algebra.leftMulMatrix (quadBasis P) z 1 0 = imQ z := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, imQ]
  have h01 : Algebra.leftMulMatrix (quadBasis P) z 0 1 = -(P.p : ℚ) * imQ z := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, quadBasis_one]
    change reQ (z * sqP P) = _
    rw [reQ_mul, reQ_sqP, imQ_sqP]
    ring
  have h11 : Algebra.leftMulMatrix (quadBasis P) z 1 1 = reQ z := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, quadBasis_one]
    change imQ (z * sqP P) = _
    rw [imQ_mul, reQ_sqP, imQ_sqP]
    ring
  rw [h00, h10, h01, h11]
  ring

/-! ### Ring of integers `𝓞 (QuadField P) = ℤ[(1 + √(-p)) / 2]` -/

/-- The generator `ω = (1 + √(-p)) / 2` of `𝓞 (QuadField P)`. -/
def omegaK (P : GoodPrime) : QuadField P :=
  ((1 / 2 : ℚ) : QuadField P) + ((1 / 2 : ℚ) : QuadField P) * sqP P

lemma omegaK_sq (P : GoodPrime) :
    omegaK P ^ 2 - omegaK P + (P.kVal : QuadField P) = 0 := by
  have hkK : (4 : QuadField P) * (P.kVal : QuadField P) = (P.p : QuadField P) + 1 := by
    exact_mod_cast P.four_mul_kVal
  unfold omegaK
  push_cast
  linear_combination (1 / 4 : QuadField P) * sqP_sq P + (1 / 4 : QuadField P) * hkK

lemma isIntegral_omegaK (P : GoodPrime) : IsIntegral ℤ (omegaK P) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (P.kVal : ℤ), ?_, ?_⟩
  · have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic := by
      have hm : (Polynomial.X ^ 2 : Polynomial ℤ).Monic := Polynomial.monic_X_pow 2
      exact hm.sub_of_left (by simp)
    exact h1.add_of_left (by
      have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> simp
      rw [hdeg]
      exact Polynomial.degree_C_le.trans_lt (by decide))
  · simp [omegaK_sq]

/-- `ω = (1 + √(-p)) / 2` as an element of `𝓞 (QuadField P)`. -/
def omegaO (P : GoodPrime) : 𝓞 (QuadField P) := ⟨omegaK P, isIntegral_omegaK P⟩

@[simp] lemma coe_omegaO (P : GoodPrime) : (omegaO P : QuadField P) = omegaK P := rfl

lemma isIntegral_sqP (P : GoodPrime) : IsIntegral ℤ (sqP P) := by
  have h : sqP P = 2 * omegaK P - 1 := by
    unfold omegaK
    push_cast
    ring
  rw [h]
  exact ((isIntegral_intCast (R := ℤ) 2).mul (isIntegral_omegaK P)).sub isIntegral_one

/-- `√(-p)` as an element of `𝓞 (QuadField P)`. -/
def sqPO (P : GoodPrime) : 𝓞 (QuadField P) := ⟨sqP P, isIntegral_sqP P⟩

@[simp] lemma coe_sqPO (P : GoodPrime) : (sqPO P : QuadField P) = sqP P := rfl

lemma sqPO_sq (P : GoodPrime) : sqPO P ^ 2 = -(P.p : 𝓞 (QuadField P)) := by
  ext
  simp

lemma two_mul_omegaO (P : GoodPrime) : 2 * omegaO P = 1 + sqPO P := by
  ext
  change (2 : QuadField P) * omegaK P = 1 + sqP P
  unfold omegaK
  push_cast
  ring

private lemma isIntegral_ratCast_iff {P : GoodPrime} (q : ℚ) :
    IsIntegral ℤ (q : QuadField P) ↔ ∃ k : ℤ, (k : ℚ) = q := by
  constructor
  · intro h
    have hq : IsIntegral ℤ q := by
      rwa [show (q : QuadField P) = algebraMap ℚ (QuadField P) q from rfl,
        isIntegral_algebraMap_iff] at h
    exact IsIntegrallyClosed.isIntegral_iff.mp hq
  · rintro ⟨k, rfl⟩
    simpa using isIntegral_intCast (R := ℤ) (B := QuadField P) k

lemma isIntegral_quadField_iff {P : GoodPrime} (z : QuadField P) :
    IsIntegral ℤ z ↔ ∃ m n : ℤ, z = (m : QuadField P) + (n : QuadField P) * omegaK P := by
  constructor
  · intro hz
    have hzc : IsIntegral ℤ (conj P z) := hz.map ((conj P).toAlgHom.restrictScalars ℤ)
    have htr : IsIntegral ℤ ((2 * reQ z : ℚ) : QuadField P) := by
      rw [← add_conj]; exact hz.add hzc
    have hnm : IsIntegral ℤ ((reQ z ^ 2 + (P.p : ℚ) * imQ z ^ 2 : ℚ) : QuadField P) := by
      rw [← mul_conj]; exact hz.mul hzc
    obtain ⟨u, hu⟩ := (isIntegral_ratCast_iff _).mp htr
    obtain ⟨N, hN⟩ := (isIntegral_ratCast_iff _).mp hnm
    set q : ℚ := 2 * imQ z
    have hqeq : (P.p : ℚ) * q ^ 2 = (4 * N - u ^ 2 : ℤ) := by
      push_cast
      rw [hu, hN]
      dsimp [q]
      ring
    have hden1 : q.den = 1 := by
      have hmul : (P.p : ℤ) * q.num ^ 2 = (4 * N - u ^ 2) * (q.den : ℤ) ^ 2 := by
        have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have h1 : (P.p : ℚ) * (q.num : ℚ) ^ 2 =
            ((4 * N - u ^ 2 : ℤ) : ℚ) * (q.den : ℚ) ^ 2 := by
          have hqeq' : (P.p : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = ((4 * N - u ^ 2 : ℤ) : ℚ) := by
            rw [hq']; exact hqeq
          rw [div_pow] at hqeq'
          field_simp [hden0] at hqeq'
          linarith
        exact_mod_cast h1
      have hdvd : (q.den ^ 2 : ℕ) ∣ P.p * q.num.natAbs ^ 2 := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rw [sq_abs, hmul]
        exact ⟨4 * N - u ^ 2, by ring⟩
      have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) :=
        (q.reduced.symm).pow 2 2
      have hdvd_p : q.den ^ 2 ∣ P.p := hcop.dvd_of_dvd_mul_right hdvd
      rcases (Nat.dvd_prime P.prime).mp hdvd_p with h1 | hp
      · exact Nat.pow_eq_one.mp h1 |>.resolve_right two_ne_zero
      · exfalso
        have hle : q.den ∣ P.p := dvd_trans (dvd_pow_self q.den two_ne_zero) hdvd_p
        rcases (Nat.dvd_prime P.prime).mp hle with h1 | h2
        · rw [h1] at hp; norm_num at hp; exact P.prime.ne_one hp.symm
        · rw [h2] at hp
          have : P.p * P.p = P.p * 1 := by simpa [sq] using hp
          have := mul_left_cancel₀ P.ne_zero this
          exact P.prime.ne_one this
    obtain ⟨v, hv⟩ : ∃ v : ℤ, (v : ℚ) = q := ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp⟩
    have heq4 : u ^ 2 + (P.p : ℤ) * v ^ 2 = 4 * N := by
      have : ((u ^ 2 + (P.p : ℤ) * v ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
        push_cast
        rw [hv, hqeq]
        push_cast
        ring
      exact_mod_cast this
    have hpar : u % 2 = v % 2 := by
      have hp4 : (P.p : ℤ) % 4 = 3 := by exact_mod_cast P.mod4
      have hmod : (u ^ 2 + (P.p : ℤ) * v ^ 2) % 4 = 0 := by omega
      have hu2 : (u % 4) ^ 2 % 4 = u ^ 2 % 4 := by
        rw [sq, sq, ← Int.mul_emod]
      have hv2 : (v % 4) ^ 2 % 4 = v ^ 2 % 4 := by
        rw [sq, sq, ← Int.mul_emod]
      have h1 : ((u % 4) ^ 2 + 3 * (v % 4) ^ 2) % 4 = 0 := by
        have hstep : (u ^ 2 + (P.p : ℤ) * v ^ 2) % 4 =
            ((u % 4) ^ 2 + 3 * (v % 4) ^ 2) % 4 := by
          conv_lhs => rw [Int.add_emod, Int.mul_emod, hp4, ← hu2, ← hv2]
          simp [Int.add_emod, Int.mul_emod]
        omega
      set r := u % 4
      set s := v % 4
      have hr0 : 0 ≤ r := Int.emod_nonneg u (by norm_num)
      have hr4 : r < 4 := Int.emod_lt_of_pos u (by norm_num)
      have hs0 : 0 ≤ s := Int.emod_nonneg v (by norm_num)
      have hs4 : s < 4 := Int.emod_lt_of_pos v (by norm_num)
      have hur : u % 2 = r % 2 := by dsimp [r]; omega
      have hvs : v % 2 = s % 2 := by dsimp [s]; omega
      rw [hur, hvs]
      have hrs : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      have hss : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hrs with hr | hr | hr | hr <;>
        rcases hss with hs | hs | hs | hs <;>
        (rw [hr, hs] at h1 ⊢; try omega)
    refine ⟨(u - v) / 2, v, ?_⟩
    apply quadField_ext
    · have h2m : (2 : ℤ) * ((u - v) / 2) = u - v := by omega
      have h2mq : (2 : ℚ) * (((u - v) / 2 : ℤ) : ℚ) = (u : ℚ) - (v : ℚ) := by exact_mod_cast h2m
      unfold omegaK
      rw [mul_add, ← add_assoc, ← mul_assoc]
      have h1 : ((u - v) / 2 : ℤ) + (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) =
          ((((u - v) / 2 : ℤ) + (v : ℚ) * (1 / 2) : ℚ) : QuadField P) := by push_cast; ring
      have h2 : (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) * sqP P =
          (((v : ℚ) * (1 / 2) : ℚ) : QuadField P) * sqP P := by push_cast; ring
      rw [h1, h2, reQ_add_mul_sqP]
      linarith [hu, hv, h2mq]
    · unfold omegaK
      rw [mul_add, ← add_assoc, ← mul_assoc]
      have h1 : ((u - v) / 2 : ℤ) + (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) =
          ((((u - v) / 2 : ℤ) + (v : ℚ) * (1 / 2) : ℚ) : QuadField P) := by push_cast; ring
      have h2 : (v : QuadField P) * ((1 / 2 : ℚ) : QuadField P) * sqP P =
          (((v : ℚ) * (1 / 2) : ℚ) : QuadField P) * sqP P := by push_cast; ring
      rw [h1, h2, imQ_add_mul_sqP]
      dsimp [q] at hv
      linarith [hv]
  · rintro ⟨m, n, rfl⟩
    exact (isIntegral_intCast m).add ((isIntegral_intCast n).mul (isIntegral_omegaK P))

lemma mem_ringOfIntegers_iff {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    ∃ m n : ℤ, x = (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P := by
  obtain ⟨m, n, h⟩ := (isIntegral_quadField_iff (x : QuadField P)).mp x.property
  exact ⟨m, n, by ext; simpa using h⟩

lemma algebraNorm_int {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    (Algebra.norm ℤ x : ℚ) = reQ (x : QuadField P) ^ 2 + (P.p : ℚ) * imQ (x : QuadField P) ^ 2 := by
  have h := Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := QuadField P) x
  rw [← algebraNorm_quadField (x : QuadField P)]
  simpa using h.symm

lemma algebraNorm_int_coords {P : GoodPrime} (m n : ℤ) :
    Algebra.norm ℤ ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2 := by
  have hk : (4 : ℚ) * (P.kVal : ℚ) = (P.p : ℚ) + 1 := by exact_mod_cast P.four_mul_kVal
  have hq : (Algebra.norm ℤ ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) : ℚ) =
      ((m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2 : ℤ) : ℚ) := by
    rw [algebraNorm_int]
    have hre : reQ (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
        QuadField P) = (m : ℚ) + (n : ℚ) / 2 := by
      have h1 : (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
          QuadField P) = (((m : ℚ) + (n : ℚ) / 2 : ℚ) : QuadField P) +
            (((n : ℚ) / 2 : ℚ) : QuadField P) * sqP P := by
        simp [omegaK]; ring
      rw [h1, reQ_add_mul_sqP]
    have him : imQ (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
        QuadField P) = (n : ℚ) / 2 := by
      have h1 : (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P : 𝓞 (QuadField P)) :
          QuadField P) = (((m : ℚ) + (n : ℚ) / 2 : ℚ) : QuadField P) +
            (((n : ℚ) / 2 : ℚ) : QuadField P) * sqP P := by
        simp [omegaK]; ring
      rw [h1, imQ_add_mul_sqP]
    rw [hre, him]
    push_cast
    linear_combination -((n : ℚ) ^ 2 / 4) * hk
  exact_mod_cast hq

lemma ringOfIntegers_unit_eq_one_or_neg_one {P : GoodPrime} (u : (𝓞 (QuadField P))ˣ) :
    (u : 𝓞 (QuadField P)) = 1 ∨ (u : 𝓞 (QuadField P)) = -1 := by
  have hunit : IsUnit (Algebra.norm ℤ (u : 𝓞 (QuadField P))) :=
    u.isUnit.map (Algebra.norm ℤ)
  have hnonneg : (0 : ℚ) ≤ (Algebra.norm ℤ (u : 𝓞 (QuadField P)) : ℚ) := by
    rw [algebraNorm_int]
    have hp : (0 : ℚ) ≤ (P.p : ℚ) := Nat.cast_nonneg _
    positivity
  have hnorm1 : Algebra.norm ℤ (u : 𝓞 (QuadField P)) = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | h1
    · exact h1
    · exfalso; rw [h1] at hnonneg; norm_num at hnonneg
  obtain ⟨m, n, hmn⟩ := mem_ringOfIntegers_iff (u : 𝓞 (QuadField P))
  rw [hmn, algebraNorm_int_coords] at hnorm1
  have h4 : (2 * m + n) ^ 2 + (P.p : ℤ) * n ^ 2 = 4 := by
    have hk : (4 : ℤ) * (P.kVal : ℤ) = (P.p : ℤ) + 1 := by exact_mod_cast P.four_mul_kVal
    nlinarith
  have hn0 : n = 0 := by
    by_contra hn
    have hn2 : 1 ≤ n ^ 2 := by
      have h1 : (1 : ℤ) ≤ (n.natAbs : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
      have h2 : (1 : ℤ) ≤ (n.natAbs : ℤ) ^ 2 := by nlinarith
      rwa [Int.natAbs_sq] at h2
    have hp11 : (11 : ℤ) ≤ (P.p : ℤ) := by exact_mod_cast P.ge11
    nlinarith [sq_nonneg (2 * m + n)]
  subst hn0
  have hm : m = 1 ∨ m = -1 := by
    have : m ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp this with h | h <;> [left; right] <;> exact h
  rcases hm with rfl | rfl
  · left; simpa using hmn
  · right; simpa using hmn

lemma int_coords_inj {P : GoodPrime} {m₁ n₁ m₂ n₂ : ℤ}
    (h : (m₁ : 𝓞 (QuadField P)) + (n₁ : 𝓞 (QuadField P)) * omegaO P =
         (m₂ : 𝓞 (QuadField P)) + (n₂ : 𝓞 (QuadField P)) * omegaO P) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  have hK : ((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) + ((n₁ : ℚ) / 2 : QuadField P) * sqP P =
      ((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) + ((n₂ : ℚ) / 2 : QuadField P) * sqP P := by
    have hc := congrArg (algebraMap (𝓞 (QuadField P)) (QuadField P)) h
    simp only [map_add, map_mul, map_intCast, coe_omegaO, omegaK] at hc
    push_cast at hc ⊢
    linear_combination hc
  have hre := congrArg reQ hK
  have him := congrArg imQ hK
  have hre1 : reQ (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) +
      ((n₁ : ℚ) / 2 : QuadField P) * sqP P) = (m₁ : ℚ) + (n₁ : ℚ) / 2 := by
    have : (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) + ((n₁ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₁ : ℚ) + (n₁ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₁ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, reQ_add_mul_sqP]
  have hre2 : reQ (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) +
      ((n₂ : ℚ) / 2 : QuadField P) * sqP P) = (m₂ : ℚ) + (n₂ : ℚ) / 2 := by
    have : (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) + ((n₂ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₂ : ℚ) + (n₂ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₂ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, reQ_add_mul_sqP]
  have him1 : imQ (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) +
      ((n₁ : ℚ) / 2 : QuadField P) * sqP P) = (n₁ : ℚ) / 2 := by
    have : (((m₁ : ℚ) + (n₁ : ℚ) / 2 : QuadField P) + ((n₁ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₁ : ℚ) + (n₁ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₁ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, imQ_add_mul_sqP]
  have him2 : imQ (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) +
      ((n₂ : ℚ) / 2 : QuadField P) * sqP P) = (n₂ : ℚ) / 2 := by
    have : (((m₂ : ℚ) + (n₂ : ℚ) / 2 : QuadField P) + ((n₂ : ℚ) / 2 : QuadField P) * sqP P) =
        ((((m₂ : ℚ) + (n₂ : ℚ) / 2 : ℚ) : QuadField P) +
          (((n₂ : ℚ) / 2 : ℚ) : QuadField P) * sqP P) := by push_cast; rfl
    rw [this, imQ_add_mul_sqP]
  rw [hre1, hre2] at hre
  rw [him1, him2] at him
  have hn : n₁ = n₂ := by
    have : (n₁ : ℚ) = (n₂ : ℚ) := by linarith
    exact_mod_cast this
  have hm : m₁ = m₂ := by
    have : (m₁ : ℚ) = (m₂ : ℚ) := by linarith
    exact_mod_cast this
  exact ⟨hm, hn⟩

lemma ideal_eq_of_le_of_absNorm_eq {P : GoodPrime} {I J : Ideal (𝓞 (QuadField P))}
    (hle : I ≤ J) (hI : I ≠ ⊥) (hnorm : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  have hJ : J ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hle))
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hnormJ_pos : 0 < Ideal.absNorm J := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hJ (Ideal.absNorm_eq_zero_iff.mp h0)
  have hmul : Ideal.absNorm J * Ideal.absNorm K = Ideal.absNorm J * 1 := by
    rw [← map_mul, ← hK, hnorm, mul_one]
  have hK1 : Ideal.absNorm K = 1 := Nat.eq_of_mul_eq_mul_left hnormJ_pos hmul
  have hKtop : K = ⊤ := Ideal.absNorm_eq_one_iff.mp hK1
  rw [hK, hKtop, Ideal.mul_top]

lemma absNorm_span_natCast {P : GoodPrime} (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (QuadField P))}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hnorm : Algebra.norm ℤ (n : 𝓞 (QuadField P)) = (n : ℤ) ^ 2 := by
    have hq : (Algebra.norm ℤ (n : 𝓞 (QuadField P)) : ℚ) = ((n : ℤ) ^ 2 : ℤ) := by
      rw [algebraNorm_int]
      have hc : ((n : 𝓞 (QuadField P)) : QuadField P) = ((n : ℚ) : QuadField P) := by simp
      rw [hc, reQ_ratCast, imQ_ratCast]
      push_cast
      ring
    exact_mod_cast hq
  rw [hnorm]
  exact_mod_cast Int.natAbs_pow (n : ℤ) 2

/-! ### The unique finite places above `2` and `p` -/

lemma mem_span_two_iff {P : GoodPrime} (m n : ℤ) :
    (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P ∈
      Ideal.span {(2 : 𝓞 (QuadField P))} ↔ (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, rfl⟩ := mem_ringOfIntegers_iff y
    have heq : (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P =
        ((2 * a : ℤ) : 𝓞 (QuadField P)) + ((2 * b : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
      rw [hy]; push_cast; ring
    obtain ⟨hm, hn⟩ := int_coords_inj heq
    exact ⟨⟨a, hm⟩, ⟨b, hn⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨(a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * omegaO P, by push_cast; ring⟩

lemma two_dvd_norm_iff {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    (2 : ℤ) ∣ Algebra.norm ℤ x ↔ x ∈ Ideal.span {(2 : 𝓞 (QuadField P))} := by
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff x
  rw [algebraNorm_int_coords, mem_span_two_iff]
  obtain ⟨t, ht⟩ := P.kVal_odd
  have hk : (P.kVal : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  constructor
  · intro hd
    have hmod : (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    have hm2 : (m % 2) ^ 2 % 2 = m ^ 2 % 2 := by rw [sq, sq, ← Int.mul_emod]
    have hn2 : (n % 2) ^ 2 % 2 = n ^ 2 % 2 := by rw [sq, sq, ← Int.mul_emod]
    have hmn : (m % 2) * (n % 2) % 2 = (m * n) % 2 := (Int.mul_emod m n 2).symm
    have hk2 : (P.kVal : ℤ) % 2 = 1 := by omega
    have h1 : ((m % 2) ^ 2 + (m % 2) * (n % 2) + (n % 2) ^ 2) % 2 = 0 := by
      have hstep : (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) % 2 =
          ((m % 2) ^ 2 + (m % 2) * (n % 2) + (n % 2) ^ 2) % 2 := by
        rw [Int.add_emod (m ^ 2 + m * n), Int.add_emod (m ^ 2), Int.mul_emod (P.kVal : ℤ), hk2,
          ← hm2, ← hmn, ← hn2]
        simp [Int.add_emod, Int.mul_emod]
      omega
    set r := m % 2
    set s := n % 2
    have hr : r = 0 ∨ r = 1 := by have := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 2); omega
    have hs : s = 0 ∨ s = 1 := by have := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 2); omega
    have hrs : r = 0 ∧ s = 0 := by
      rcases hr with hr | hr <;> rcases hs with hs | hs
      · exact ⟨hr, hs⟩
      · rw [hr, hs] at h1; omega
      · rw [hr, hs] at h1; omega
      · rw [hr, hs] at h1; omega
    exact ⟨Int.dvd_of_emod_eq_zero hrs.1, Int.dvd_of_emod_eq_zero hrs.2⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨2 * a ^ 2 + 2 * a * b + 2 * (P.kVal : ℤ) * b ^ 2, by ring⟩

lemma span_two_isPrime (P : GoodPrime) : (Ideal.span {(2 : 𝓞 (QuadField P))}).IsPrime := by
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 (QuadField P)) ∈ Ideal.span {(2 : 𝓞 (QuadField P))} := by
      rw [htop]; trivial
    have h1' : ((1 : ℤ) : 𝓞 (QuadField P)) + ((0 : ℤ) : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {(2 : 𝓞 (QuadField P))} := by simpa using h1
    have := ((mem_span_two_iff (P := P) 1 0).mp h1').1
    omega
  · rw [← two_dvd_norm_iff, map_mul] at hxy
    rw [← two_dvd_norm_iff, ← two_dvd_norm_iff]
    exact (Int.prime_two.dvd_mul).mp hxy

/-- The unique finite place of `QuadField P` lying above `2` (inert). -/
def placeTwo (P : GoodPrime) : FinPlace (QuadField P) where
  asIdeal := Ideal.span {(2 : 𝓞 (QuadField P))}
  isPrime := span_two_isPrime P
  ne_bot := by
    intro h
    have h2 : (2 : 𝓞 (QuadField P)) ∈ Ideal.span {(2 : 𝓞 (QuadField P))} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at h2
    exact (by norm_num : (2 : 𝓞 (QuadField P)) ≠ 0) h2

@[simp] lemma placeTwo_asIdeal (P : GoodPrime) :
    (placeTwo P).asIdeal = Ideal.span {(2 : 𝓞 (QuadField P))} := rfl

lemma placeTwo_resPrime (P : GoodPrime) : (placeTwo P).resPrime.val = 2 := by
  rw [← (placeTwo P).prime_mem_iff 2 Nat.prime_two]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma eq_placeTwo_of_resPrime_eq_two {P : GoodPrime} {v : FinPlace (QuadField P)}
    (h : v.resPrime.val = 2) : v = placeTwo P := by
  have hmem : (2 : 𝓞 (QuadField P)) ∈ v.asIdeal := by
    have := (v.prime_mem_iff 2 Nat.prime_two).mpr h
    simpa using this
  have hle : (placeTwo P).asIdeal ≤ v.asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  exact HeightOneSpectrum.ext ((placeTwo P).isMaximal.eq_of_le v.isPrime.ne_top hle).symm

lemma placeTwo_absNorm (P : GoodPrime) : (placeTwo P).asIdeal.absNorm = 4 := by
  simpa using absNorm_span_natCast (P := P) 2

lemma placeTwo_e (P : GoodPrime) : (placeTwo P).e = 1 := by
  have hdeg : (placeTwo P).e * (placeTwo P).f ≤ 2 := by
    simpa [FinPlace.deg, finrank_quadField] using Place.deg_le_finrank (Place.fin (placeTwo P))
  have hf : (placeTwo P).f = 2 := by
    have h1 : 2 ^ (placeTwo P).f = 2 ^ 2 := by
      have h2 := FinPlace.absNorm_eq (placeTwo P)
      rw [placeTwo_absNorm, placeTwo_resPrime] at h2
      simpa using h2.symm
    exact Nat.pow_right_injective (by norm_num : 1 < 2) h1
  rw [hf] at hdeg
  have hepos := (placeTwo P).e_pos
  omega

lemma mem_span_sqPO_iff {P : GoodPrime} (m n : ℤ) :
    (m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P ∈
      Ideal.span {sqPO P} ↔ (P.p : ℤ) ∣ (2 * m + n) := by
  rw [Ideal.mem_span_singleton]
  have hk : (4 : ℤ) * (P.kVal : ℤ) = (P.p : ℤ) + 1 := by exact_mod_cast P.four_mul_kVal
  have hprod_eq : ∀ a b : ℤ,
      sqPO P * ((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * omegaO P) =
        ((-a - 2 * (P.kVal : ℤ) * b : ℤ) : 𝓞 (QuadField P)) +
          ((2 * a + b : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
    intro a b
    ext
    have hsq : sqP P = 2 * omegaK P - 1 := by unfold omegaK; push_cast; ring
    have hom : omegaK P ^ 2 = omegaK P - (P.kVal : QuadField P) :=
      eq_sub_of_add_eq (by linear_combination omegaK_sq P)
    simp only [map_mul, map_add, map_intCast, coe_sqPO, coe_omegaO]
    push_cast
    rw [hsq]
    linear_combination (2 * (b : QuadField P)) * hom
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, b, rfl⟩ := mem_ringOfIntegers_iff y
    rw [hprod_eq] at hy
    obtain ⟨hm, hn⟩ := int_coords_inj hy
    refine ⟨-b, ?_⟩
    linear_combination 2 * hm + hn - b * hk
  · rintro ⟨t, ht⟩
    have hpar : (n - t) % 2 = 0 := by
      have hp2 : (P.p : ℤ) % 2 = 1 := by obtain ⟨r, hr⟩ := P.odd; omega
      have h1 : ((P.p : ℤ) * t) % 2 = t % 2 := by rw [Int.mul_emod, hp2]; simp
      omega
    set a : ℤ := (n + t) / 2
    set b : ℤ := -t
    have ha : 2 * a = n + t := by dsimp [a]; omega
    refine ⟨(a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * omegaO P, ?_⟩
    rw [hprod_eq]
    congr 1
    · congr 1
      have : 2 * (-a - 2 * (P.kVal : ℤ) * b) = 2 * m := by
        dsimp [b]
        linear_combination -ha - ht + t * hk
      linarith
    · congr 2
      dsimp [b]; omega

lemma p_dvd_norm_iff {P : GoodPrime} (x : 𝓞 (QuadField P)) :
    (P.p : ℤ) ∣ Algebra.norm ℤ x ↔ x ∈ Ideal.span {sqPO P} := by
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff x
  rw [algebraNorm_int_coords, mem_span_sqPO_iff]
  have hk : (4 : ℤ) * (P.kVal : ℤ) = (P.p : ℤ) + 1 := by exact_mod_cast P.four_mul_kVal
  have h4 : 4 * (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) = (2 * m + n) ^ 2 + (P.p : ℤ) * n ^ 2 := by
    nlinarith
  have hp : Prime (P.p : ℤ) := Nat.prime_iff_prime_int.mp P.prime
  constructor
  · intro hd
    have h1 : (P.p : ℤ) ∣ (2 * m + n) ^ 2 := by
      have h2 : (P.p : ℤ) ∣ (2 * m + n) ^ 2 + (P.p : ℤ) * n ^ 2 := by
        rw [← h4]; exact dvd_mul_of_dvd_right hd 4
      exact (dvd_add_left ⟨n ^ 2, rfl⟩).mp h2
    exact hp.dvd_of_dvd_pow h1
  · intro hd
    have h1 : (P.p : ℤ) ∣ 4 * (m ^ 2 + m * n + (P.kVal : ℤ) * n ^ 2) := by
      rw [h4]
      exact dvd_add (dvd_pow hd two_ne_zero) ⟨n ^ 2, rfl⟩
    rcases hp.dvd_or_dvd h1 with h4d | hres
    · exfalso
      have hnat : P.p ∣ 4 := by exact_mod_cast h4d
      have hle := Nat.le_of_dvd (by norm_num) hnat
      have := P.ge11; omega
    · exact hres

lemma span_sqPO_isPrime (P : GoodPrime) : (Ideal.span {sqPO P}).IsPrime := by
  have hp : Prime (P.p : ℤ) := Nat.prime_iff_prime_int.mp P.prime
  refine ⟨?_, fun {x y} hxy => ?_⟩
  · intro htop
    have h1 : (1 : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by rw [htop]; trivial
    have h1' : ((1 : ℤ) : 𝓞 (QuadField P)) + ((0 : ℤ) : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {sqPO P} := by simpa using h1
    have hd := (mem_span_sqPO_iff (P := P) 1 0).mp h1'
    have hnat : P.p ∣ 2 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by norm_num) hnat
    have := P.ge11; omega
  · rw [← p_dvd_norm_iff, map_mul] at hxy
    rw [← p_dvd_norm_iff, ← p_dvd_norm_iff]
    exact hp.dvd_or_dvd hxy

/-- The unique finite place of `QuadField P` lying above `p` (ramified). -/
def placeP (P : GoodPrime) : FinPlace (QuadField P) where
  asIdeal := Ideal.span {sqPO P}
  isPrime := span_sqPO_isPrime P
  ne_bot := by
    intro h
    have hmem : sqPO P ∈ Ideal.span {sqPO P} := Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hmem
    exact sqP_ne_zero P (congrArg Subtype.val hmem)

@[simp] lemma placeP_asIdeal (P : GoodPrime) :
    (placeP P).asIdeal = Ideal.span {sqPO P} := rfl

lemma placeP_asIdeal_sq (P : GoodPrime) :
    (placeP P).asIdeal ^ 2 = Ideal.span {(P.p : 𝓞 (QuadField P))} := by
  rw [placeP_asIdeal, Ideal.span_singleton_pow, sqPO_sq, Ideal.span_singleton_neg]

lemma placeP_resPrime (P : GoodPrime) : (placeP P).resPrime.val = P.p := by
  rw [← (placeP P).prime_mem_iff P.p P.prime]
  have h : (P.p : 𝓞 (QuadField P)) ∈ (placeP P).asIdeal ^ 2 := by
    rw [placeP_asIdeal_sq]; exact Ideal.subset_span (Set.mem_singleton _)
  exact Ideal.pow_le_self two_ne_zero h

lemma eq_placeP_of_resPrime_eq_p {P : GoodPrime} {v : FinPlace (QuadField P)}
    (h : v.resPrime.val = P.p) : v = placeP P := by
  have hmem : (P.p : 𝓞 (QuadField P)) ∈ v.asIdeal := by
    rw [v.prime_mem_iff P.p P.prime]; exact h
  have hle : (placeP P).asIdeal ^ 2 ≤ v.asIdeal := by
    rw [placeP_asIdeal_sq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hle1 : (placeP P).asIdeal ≤ v.asIdeal := v.isPrime.le_of_pow_le hle
  exact HeightOneSpectrum.ext ((placeP P).isMaximal.eq_of_le v.isPrime.ne_top hle1).symm

lemma placeP_absNorm (P : GoodPrime) : (placeP P).asIdeal.absNorm = P.p := by
  have hsq : (placeP P).asIdeal.absNorm ^ 2 = P.p ^ 2 := by
    rw [← map_pow, placeP_asIdeal_sq, absNorm_span_natCast]
  exact Nat.pow_left_injective two_ne_zero hsq

lemma placeP_e (P : GoodPrime) : (placeP P).e = 2 := by
  have h1 : (placeP P).e = multiplicity (placeP P).asIdeal (Ideal.span {(P.p : 𝓞 (QuadField P))}) := by
    rw [FinPlace.e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      ((placeP P).asIdeal.under ℤ), FinPlace.under_int, placeP_resPrime, Ideal.map_span,
      Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [FinPlace.under_int, placeP_resPrime]
    simp [P.ne_zero]
  rw [h1, ← placeP_asIdeal_sq]
  exact multiplicity_pow_self (placeP P).ne_bot
    (by rw [Ideal.isUnit_iff]; exact (placeP P).isPrime.ne_top) 2

lemma placeP_ne_placeTwo (P : GoodPrime) : placeP P ≠ placeTwo P := by
  intro h
  have h1 := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
  rw [placeP_resPrime, placeTwo_resPrime] at h1
  exact P.ne_two h1

/-! ### Split places above `q ∈ Sp P.p` and classification of degree-1 places -/

lemma exists_sqrt_neg_p {P : GoodPrime} {q : ℕ} (hq : q ∈ Sp P.p) :
    ∃ r : ℤ, (q : ℤ) ∣ r ^ 2 + (P.p : ℤ) := by
  rcases hq with ⟨hq_prime, _, _, hleg⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have hsq : IsSquare (-(P.p : ZMod q)) := by
    have hne : ((-(P.p : ℤ) : ZMod q)) ≠ 0 := by
      intro h0
      have h0' : legendreSym q (-(P.p : ℤ)) = 0 :=
        (legendreSym.eq_zero_iff q (-(P.p : ℤ))).mpr (by simpa using h0)
      rw [h0'] at hleg
      norm_num at hleg
    have h1 := (legendreSym.eq_one_iff q (a := -(P.p : ℤ)) (by simpa using hne)).mp (by convert hleg)
    simpa using h1
  obtain ⟨t, ht⟩ := hsq
  refine ⟨(t.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have htval : ((t.val : ℕ) : ZMod q) = t := ZMod.natCast_zmod_val t
  rw [htval]
  have ht' : t ^ 2 = -(P.p : ZMod q) := by rw [sq, ← ht]
  rw [ht', neg_add_cancel]

def splitRoot (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) : ℤ :=
  (exists_sqrt_neg_p hq).choose

lemma splitRoot_spec (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (q : ℤ) ∣ (splitRoot P hq) ^ 2 + (P.p : ℤ) :=
  (exists_sqrt_neg_p hq).choose_spec

lemma splitRoot_zmod_sq (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    ((splitRoot P hq : ZMod q)) ^ 2 = -(P.p : ZMod q) := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (splitRoot_spec P hq)
  push_cast at hd
  exact eq_neg_of_add_eq_zero_left hd

/-- Construct a ring homomorphism `𝓞 (QuadField P) →+* ZMod q` sending `√(-p) ↦ s`
when `s^2 = -p` in `ZMod q` and `q` is an odd prime. -/
def mkSplitHom (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    𝓞 (QuadField P) →+* ZMod q := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq_prime.ne_one h1
    · exact hq2 h2
  let w : ZMod q := (1 + s) * (2 : ZMod q)⁻¹
  have hw : w ^ 2 - w + (P.kVal : ZMod q) = 0 := by
    have h4ne : (4 : ZMod q) ≠ 0 := by
      rw [show (4 : ZMod q) = 2 * 2 by norm_num]
      exact mul_ne_zero h2ne h2ne
    have hk : (4 : ZMod q) * (P.kVal : ZMod q) = (P.p : ZMod q) + 1 := by
      have h := congrArg (Nat.cast (R := ZMod q)) P.four_mul_kVal
      simpa using h
    have h2w : (2 : ZMod q) * w = 1 + s := by
      dsimp [w]
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    apply mul_left_cancel₀ h4ne
    rw [mul_zero]
    have hcalc : (4 : ZMod q) * (w ^ 2 - w + (P.kVal : ZMod q)) =
        ((2 : ZMod q) * w) ^ 2 - 2 * ((2 : ZMod q) * w) + (4 : ZMod q) * (P.kVal : ZMod q) := by
      ring
    rw [hcalc, h2w, hk]
    linear_combination hs
  let f : 𝓞 (QuadField P) → ZMod q := fun x =>
    let mn := mem_ringOfIntegers_iff x
    (mn.choose : ZMod q) + (mn.choose_spec.choose : ZMod q) * w
  have hf_eval : ∀ m n : ℤ,
      f ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
        (m : ZMod q) + (n : ZMod q) * w := by
    intro m n
    dsimp [f]
    set mn := mem_ringOfIntegers_iff ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)
    obtain ⟨hm, hn⟩ := int_coords_inj mn.choose_spec.choose_spec
    exact congrArg₂ (fun a b : ℤ => (a : ZMod q) + (b : ZMod q) * w) hm.symm hn.symm
  refine
    { toFun := f
      map_one' := by
        simpa using hf_eval 1 0
      map_zero' := by
        simpa using hf_eval 0 0
      map_add' := fun x y => by
        obtain ⟨m₁, n₁, rfl⟩ := mem_ringOfIntegers_iff x
        obtain ⟨m₂, n₂, rfl⟩ := mem_ringOfIntegers_iff y
        have hadd : ((m₁ : 𝓞 (QuadField P)) + (n₁ : 𝓞 (QuadField P)) * omegaO P) +
            ((m₂ : 𝓞 (QuadField P)) + (n₂ : 𝓞 (QuadField P)) * omegaO P) =
            ((m₁ + m₂ : ℤ) : 𝓞 (QuadField P)) + ((n₁ + n₂ : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
          push_cast; ring
        rw [hadd, hf_eval, hf_eval, hf_eval]
        push_cast; ring
      map_mul' := fun x y => by
        obtain ⟨m₁, n₁, rfl⟩ := mem_ringOfIntegers_iff x
        obtain ⟨m₂, n₂, rfl⟩ := mem_ringOfIntegers_iff y
        have hom : omegaO P ^ 2 = omegaO P - (P.kVal : 𝓞 (QuadField P)) := by
          ext
          change omegaK P ^ 2 = omegaK P - (P.kVal : QuadField P)
          linear_combination omegaK_sq P
        have hmul : ((m₁ : 𝓞 (QuadField P)) + (n₁ : 𝓞 (QuadField P)) * omegaO P) *
            ((m₂ : 𝓞 (QuadField P)) + (n₂ : 𝓞 (QuadField P)) * omegaO P) =
            ((m₁ * m₂ - (P.kVal : ℤ) * n₁ * n₂ : ℤ) : 𝓞 (QuadField P)) +
              ((m₁ * n₂ + n₁ * m₂ + n₁ * n₂ : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
          push_cast
          linear_combination (n₁ : 𝓞 (QuadField P)) * (n₂ : 𝓞 (QuadField P)) * hom
        rw [hmul, hf_eval, hf_eval, hf_eval]
        push_cast
        linear_combination -(n₁ : ZMod q) * (n₂ : ZMod q) * hw }

lemma mkSplitHom_eval (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) (m n : ℤ) :
    mkSplitHom P hq_prime hq2 s hs
      ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      (m : ZMod q) + (n : ZMod q) * ((1 + s) * (2 : ZMod q)⁻¹) := by
  have : Fact q.Prime := ⟨hq_prime⟩
  dsimp [mkSplitHom]
  set mn := mem_ringOfIntegers_iff ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)
  obtain ⟨hm, hn⟩ := int_coords_inj mn.choose_spec.choose_spec
  exact congrArg₂ (fun a b : ℤ => (a : ZMod q) + (b : ZMod q) * ((1 + s) * (2 : ZMod q)⁻¹))
    hm.symm hn.symm

lemma mkSplitHom_sqPO (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    mkSplitHom P hq_prime hq2 s hs (sqPO P) = s := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq_prime.ne_one h1
    · exact hq2 h2
  have hsq : sqPO P = ((-1 : ℤ) : 𝓞 (QuadField P)) + ((2 : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
    have := two_mul_omegaO P
    push_cast
    linear_combination -this
  rw [hsq, mkSplitHom_eval]
  push_cast
  have h22 : (2 : ZMod q) * ((1 + s) * (2 : ZMod q)⁻¹) = 1 + s := by
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
  rw [h22]
  ring

lemma mkSplitHom_surjective (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    Function.Surjective (mkSplitHom P hq_prime hq2 s hs) := by
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  intro z
  refine ⟨(z.val : 𝓞 (QuadField P)), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

def mkSplitPlace (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) : FinPlace (QuadField P) := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  let φ := mkSplitHom P hq_prime hq2 s hs
  have hsurj := mkSplitHom_surjective P hq_prime hq2 s hs
  have hmax : (RingHom.ker φ).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField (ZMod q))
  refine ⟨RingHom.ker φ, hmax.isPrime, ?_⟩
  intro hbot
  have hqmem : (q : 𝓞 (QuadField P)) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  rw [hbot, Ideal.mem_bot] at hqmem
  exact (Nat.cast_ne_zero.mpr hq_prime.ne_zero) hqmem

lemma mkSplitPlace_absNorm (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    (mkSplitPlace P hq_prime hq2 s hs).asIdeal.absNorm = q := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have hsurj := mkSplitHom_surjective P hq_prime hq2 s hs
  have heq : 𝓞 (QuadField P) ⧸ (mkSplitPlace P hq_prime hq2 s hs).asIdeal ≃+* ZMod q :=
    RingHom.quotientKerEquivOfSurjective hsurj
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  change Nat.card (𝓞 (QuadField P) ⧸ (mkSplitPlace P hq_prime hq2 s hs).asIdeal) = q
  rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]

lemma mkSplitPlace_resPrime (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2)
    (s : ZMod q) (hs : s ^ 2 = -(P.p : ZMod q)) :
    (mkSplitPlace P hq_prime hq2 s hs).resPrime.val = q := by
  rw [← (mkSplitPlace P hq_prime hq2 s hs).prime_mem_iff q hq_prime]
  change mkSplitHom P hq_prime hq2 s hs (q : 𝓞 (QuadField P)) = 0
  rw [map_natCast, ZMod.natCast_self]

/-- First split finite place of `QuadField P` above `q ∈ Sp P.p`. -/
def splitPlace₁ (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) : FinPlace (QuadField P) :=
  mkSplitPlace P hq.1 hq.2.1 (splitRoot P hq : ZMod q) (splitRoot_zmod_sq P hq)

/-- Second split finite place of `QuadField P` above `q ∈ Sp P.p`. -/
def splitPlace₂ (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) : FinPlace (QuadField P) :=
  mkSplitPlace P hq.1 hq.2.1 (-(splitRoot P hq : ZMod q)) (by
    rw [neg_sq]; exact splitRoot_zmod_sq P hq)

theorem splitPlace₁_absNorm (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).asIdeal.absNorm = q :=
  mkSplitPlace_absNorm P hq.1 hq.2.1 _ _

theorem splitPlace₂_absNorm (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₂ P hq).asIdeal.absNorm = q :=
  mkSplitPlace_absNorm P hq.1 hq.2.1 _ _

lemma splitPlace₁_resPrime (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).resPrime.val = q :=
  mkSplitPlace_resPrime P hq.1 hq.2.1 _ _

lemma splitPlace₂_resPrime (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₂ P hq).resPrime.val = q :=
  mkSplitPlace_resPrime P hq.1 hq.2.1 _ _

lemma splitPlace₁_ne_splitPlace₂ (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    splitPlace₁ P hq ≠ splitPlace₂ P hq := by
  have : Fact q.Prime := ⟨hq.1⟩
  intro heq
  set r := splitRoot P hq
  have hmem₁ : (r : 𝓞 (QuadField P)) - sqPO P ∈ (splitPlace₁ P hq).asIdeal := by
    change mkSplitHom P hq.1 hq.2.1 (r : ZMod q) _ ((r : 𝓞 (QuadField P)) - sqPO P) = 0
    rw [map_sub, map_intCast, mkSplitHom_sqPO, sub_self]
  rw [heq] at hmem₁
  change mkSplitHom P hq.1 hq.2.1 (-(r : ZMod q)) _ ((r : 𝓞 (QuadField P)) - sqPO P) = 0 at hmem₁
  rw [map_sub, map_intCast, mkSplitHom_sqPO, sub_neg_eq_add, ← two_mul] at hmem₁
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq.1.ne_one h1
    · exact hq.2.1 h2
  have hr0 : (r : ZMod q) = 0 := (mul_eq_zero.mp hmem₁).resolve_left h2ne
  have hsq := splitRoot_zmod_sq P hq
  rw [hr0, zero_pow two_ne_zero] at hsq
  have hp0 : (P.p : ZMod q) = 0 := neg_eq_zero.mp hsq.symm
  have hd : q ∣ P.p := (ZMod.natCast_eq_zero_iff P.p q).mp hp0
  rcases (Nat.dvd_prime P.prime).mp hd with h1 | hqp
  · exact hq.1.ne_one h1
  · exact hq.2.2.1 hqp

lemma splitPlace_mul_asIdeal (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal =
      Ideal.span {(q : 𝓞 (QuadField P))} := by
  have hcop : IsCoprime (splitPlace₁ P hq).asIdeal (splitPlace₂ P hq).asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr
      ((splitPlace₁ P hq).isMaximal.coprime_of_ne (splitPlace₂ P hq).isMaximal
        (fun h => splitPlace₁_ne_splitPlace₂ P hq (HeightOneSpectrum.ext h)))
  have hle₁ : Ideal.span {(q : 𝓞 (QuadField P))} ≤ (splitPlace₁ P hq).asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (((splitPlace₁ P hq).prime_mem_iff q hq.1).mpr (splitPlace₁_resPrime P hq)))
  have hle₂ : Ideal.span {(q : 𝓞 (QuadField P))} ≤ (splitPlace₂ P hq).asIdeal :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (((splitPlace₂ P hq).prime_mem_iff q hq.1).mpr (splitPlace₂_resPrime P hq)))
  have hle : Ideal.span {(q : 𝓞 (QuadField P))} ≤
      (splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact le_inf hle₁ hle₂
  have hne : Ideal.span {(q : 𝓞 (QuadField P))} ≠ ⊥ := by
    intro h
    have hqmem : (q : 𝓞 (QuadField P)) ∈ Ideal.span {(q : 𝓞 (QuadField P))} :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [h, Ideal.mem_bot] at hqmem
    exact Nat.cast_ne_zero.mpr hq.1.ne_zero hqmem
  have hnorm : Ideal.absNorm (Ideal.span {(q : 𝓞 (QuadField P))}) =
      Ideal.absNorm ((splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal) := by
    rw [absNorm_span_natCast, map_mul, splitPlace₁_absNorm, splitPlace₂_absNorm, sq]
  exact (ideal_eq_of_le_of_absNorm_eq hle hne hnorm).symm

lemma conj_omegaO (P : GoodPrime) :
    RingOfIntegers.mapRingHom (conj P).toRingHom (omegaO P) = 1 - omegaO P := by
  ext
  change conj P (omegaK P) = 1 - omegaK P
  unfold omegaK
  simp only [map_add, map_mul, map_ratCast, conj_sqP]
  push_cast
  ring

lemma splitPlace₁_comap_conj (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₁ P hq).comap (conj P).toRingHom = splitPlace₂ P hq := by
  have : Fact q.Prime := ⟨hq.1⟩
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hq.1.ne_one h1
    · exact hq.2.1 h2
  apply HeightOneSpectrum.ext
  ext x
  rw [FinPlace.mem_comap_asIdeal]
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff x
  have hmap : RingOfIntegers.mapRingHom (conj P).toRingHom
      ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      ((m + n : ℤ) : 𝓞 (QuadField P)) + ((-n : ℤ) : 𝓞 (QuadField P)) * omegaO P := by
    rw [map_add, map_mul, map_intCast, map_intCast, conj_omegaO]
    push_cast; ring
  rw [hmap]
  change mkSplitHom P hq.1 hq.2.1 (splitRoot P hq : ZMod q) _ _ = 0 ↔
    mkSplitHom P hq.1 hq.2.1 (-(splitRoot P hq : ZMod q)) _ _ = 0
  rw [mkSplitHom_eval, mkSplitHom_eval]
  have heq : ((m + n : ℤ) : ZMod q) + ((-n : ℤ) : ZMod q) *
      ((1 + (splitRoot P hq : ZMod q)) * (2 : ZMod q)⁻¹) =
      (m : ZMod q) + (n : ZMod q) * ((1 + -(splitRoot P hq : ZMod q)) * (2 : ZMod q)⁻¹) := by
    push_cast
    have hinv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    linear_combination -(n : ZMod q) * hinv
  rw [heq]

lemma splitPlace₂_comap_conj (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    (splitPlace₂ P hq).comap (conj P).toRingHom = splitPlace₁ P hq := by
  rw [← splitPlace₁_comap_conj P hq, ← FinPlace.comap_comp]
  have hcomp : (conj P).toRingHom.comp (conj P).toRingHom = RingHom.id (QuadField P) :=
    RingHom.ext (conj_conj P)
  rw [hcomp, FinPlace.comap_id]

theorem degOne_place_classify (P : GoodPrime) (v : FinPlace (QuadField P))
    (hprime : (v.asIdeal.absNorm).Prime) (h2 : v.asIdeal.absNorm ≠ 2)
    (hp : v.asIdeal.absNorm ≠ P.p) :
    ∃ hq : v.asIdeal.absNorm ∈ Sp P.p, v = splitPlace₁ P hq ∨ v = splitPlace₂ P hq := by
  set q := v.asIdeal.absNorm with hq_def
  have : Fact q.Prime := ⟨hprime⟩
  have hres : v.resPrime.val = q := by
    have habs : q = v.resPrime.val ^ v.f := FinPlace.absNorm_eq v
    have hf1 : v.f = 1 := by
      have hfpos := v.f_pos
      have hdeg : v.e * v.f ≤ 2 := by
        simpa [FinPlace.deg, finrank_quadField] using Place.deg_le_finrank (Place.fin v)
      have hfle : v.f ≤ 2 := le_trans (Nat.le_mul_of_pos_left v.f v.e_pos) hdeg
      rcases (by omega : v.f = 1 ∨ v.f = 2) with h1 | h2'
      · exact h1
      · exfalso
        rw [h2'] at habs
        have hsq : v.resPrime.val ∣ q := by rw [habs]; exact ⟨v.resPrime.val, by ring⟩
        rcases (Nat.dvd_prime hprime).mp hsq with h1 | hEq
        · exact v.resPrime.property.ne_one h1
        · rw [hEq] at habs
          have : q * 1 = q * q := by simpa [sq] using habs
          have := mul_left_cancel₀ hprime.ne_zero this
          exact hprime.ne_one this.symm
    rw [hf1, pow_one] at habs
    exact habs.symm
  have hqmem : (q : 𝓞 (QuadField P)) ∈ v.asIdeal := by
    rw [v.prime_mem_iff q hprime]; exact hres
  have hleg : legendreSym q (-(P.p : ℤ)) = 1 := by
    let F := 𝓞 (QuadField P) ⧸ v.asIdeal
    have : Field F := Ideal.Quotient.field v.asIdeal
    have hcardF : Nat.card F = q := by
      change (v.asIdeal.toAddSubgroup).index = q
      rw [← Submodule.cardQuot, ← Ideal.absNorm_apply, ← hq_def]
    have : Finite F := Nat.finite_of_card_ne_zero (by rw [hcardF]; exact hprime.ne_zero)
    have : Fintype F := Fintype.ofFinite F
    have : CharP F q := by
      rw [CharP.charP_iff_prime_eq_zero hprime]
      change (Ideal.Quotient.mk v.asIdeal (q : 𝓞 (QuadField P))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hqmem
    let ι : ZMod q →+* F := ZMod.castHom (dvd_refl q) F
    have hinj : Function.Injective ι := ι.injective
    have hbij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨hinj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcardF]⟩
    let e : ZMod q ≃+* F := RingEquiv.ofBijective ι hbij
    let s : ZMod q := e.symm (Ideal.Quotient.mk v.asIdeal (sqPO P))
    have hs2 : s ^ 2 = -(P.p : ZMod q) := by
      apply e.injective
      rw [map_pow, RingEquiv.apply_symm_apply, ← map_pow, sqPO_sq, map_neg, map_natCast,
        map_neg, map_natCast]
    have hne0 : ((-(P.p : ℤ) : ZMod q) ≠ 0) := by
      intro h0
      have hp0 : (P.p : ZMod q) = 0 := by simpa using h0
      have hd : q ∣ P.p := (ZMod.natCast_eq_zero_iff P.p q).mp hp0
      rcases (Nat.dvd_prime P.prime).mp hd with h1 | hqp
      · exact hprime.ne_one h1
      · exact hp hqp
    rw [legendreSym.eq_one_iff q (by simpa using hne0)]
    refine ⟨s, ?_⟩
    simpa [sq] using hs2.symm
  have hq : q ∈ Sp P.p := ⟨hprime, h2, hp, by convert hleg⟩
  refine ⟨hq, ?_⟩
  have hprod : (splitPlace₁ P hq).asIdeal * (splitPlace₂ P hq).asIdeal ≤ v.asIdeal := by
    rw [splitPlace_mul_asIdeal P hq, Ideal.span_le, Set.singleton_subset_iff]
    exact hqmem
  rcases v.isPrime.mul_le.mp hprod with h1 | h2'
  · left
    exact HeightOneSpectrum.ext ((splitPlace₁ P hq).isMaximal.eq_of_le v.isPrime.ne_top h1).symm
  · right
    exact HeightOneSpectrum.ext ((splitPlace₂ P hq).isMaximal.eq_of_le v.isPrime.ne_top h2').symm

lemma finPlace_conj_principal (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom = v → v.asIdeal.IsPrincipal) ∧
    (v.asIdeal * (v.comap (conj P).toRingHom).asIdeal).IsPrincipal := by
  by_cases h2 : v.resPrime.val = 2
  · have hv : v = placeTwo P := eq_placeTwo_of_resPrime_eq_two h2
    subst hv
    have hfix : (placeTwo P).comap (conj P).toRingHom = placeTwo P :=
      eq_placeTwo_of_resPrime_eq_two (by rw [FinPlace.resPrime_comap, placeTwo_resPrime])
    rw [hfix]
    refine ⟨fun _ => ⟨⟨2, rfl⟩⟩, ?_⟩
    rw [placeTwo_asIdeal, Ideal.span_singleton_mul_span_singleton]
    exact ⟨⟨2 * 2, rfl⟩⟩
  · by_cases hp : v.resPrime.val = P.p
    · have hv : v = placeP P := eq_placeP_of_resPrime_eq_p hp
      subst hv
      have hfix : (placeP P).comap (conj P).toRingHom = placeP P :=
        eq_placeP_of_resPrime_eq_p (by rw [FinPlace.resPrime_comap, placeP_resPrime])
      rw [hfix]
      refine ⟨fun _ => ⟨⟨sqPO P, rfl⟩⟩, ?_⟩
      rw [← sq, placeP_asIdeal_sq]
      exact ⟨⟨(P.p : 𝓞 (QuadField P)), rfl⟩⟩
    · have hdeg : v.e * v.f ≤ 2 := by
        simpa [FinPlace.deg, finrank_quadField] using Place.deg_le_finrank (Place.fin v)
      have hfle : v.f ≤ 2 := le_trans (Nat.le_mul_of_pos_left v.f v.e_pos) hdeg
      have hfpos := v.f_pos
      rcases (by omega : v.f = 1 ∨ v.f = 2) with hf1 | hf2
      · have habs : v.asIdeal.absNorm = v.resPrime.val := by
          rw [FinPlace.absNorm_eq, hf1, pow_one]
        obtain ⟨hq, hv⟩ := degOne_place_classify P v
          (habs ▸ v.resPrime.property) (habs ▸ h2) (habs ▸ hp)
        rcases hv with hv1 | hv2
        · rw [hv1, splitPlace₁_comap_conj P hq]
          refine ⟨fun h => (splitPlace₁_ne_splitPlace₂ P hq h.symm).elim, ?_⟩
          rw [splitPlace_mul_asIdeal P hq]
          exact ⟨⟨_, rfl⟩⟩
        · rw [hv2, splitPlace₂_comap_conj P hq]
          refine ⟨fun h => (splitPlace₁_ne_splitPlace₂ P hq h).elim, ?_⟩
          rw [mul_comm, splitPlace_mul_asIdeal P hq]
          exact ⟨⟨_, rfl⟩⟩
      · have hv_eq : v.asIdeal = Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} := by
          have hle : Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} ≤ v.asIdeal :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v.resPrime_mem)
          have hne : Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} ≠ ⊥ := by
            intro h
            have hm : (v.resPrime.val : 𝓞 (QuadField P)) ∈
                Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} :=
              Ideal.subset_span (Set.mem_singleton _)
            rw [h, Ideal.mem_bot] at hm
            exact Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero hm
          have hnorm : Ideal.absNorm (Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))}) =
              Ideal.absNorm v.asIdeal := by
            rw [absNorm_span_natCast, FinPlace.absNorm_eq, hf2]
          exact (ideal_eq_of_le_of_absNorm_eq hle hne hnorm).symm
        have hfix : v.comap (conj P).toRingHom = v := by
          apply HeightOneSpectrum.ext
          have hle : Ideal.span {(v.resPrime.val : 𝓞 (QuadField P))} ≤
              (v.comap (conj P).toRingHom).asIdeal := by
            refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
            rw [SetLike.mem_coe, FinPlace.mem_comap_asIdeal, map_natCast]
            exact v.resPrime_mem
          rw [← hv_eq] at hle
          exact (v.isMaximal.eq_of_le (v.comap (conj P).toRingHom).isPrime.ne_top hle).symm
        rw [hfix, hv_eq]
        refine ⟨fun _ => ⟨⟨_, rfl⟩⟩, ?_⟩
        rw [Ideal.span_singleton_mul_span_singleton]
        exact ⟨⟨_, rfl⟩⟩

/-! ### Open local unit subgroups and the ring class group -/

private lemma ultrametric_norm_sum_le {F : Type*} [NormedField F] [IsUltrametricDist F]
    {ι : Type*} (s : Finset ι) (f : ι → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma ultrametric_norm_sub_pow_lt_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have hfac : x ^ (m + 1) - y ^ (m + 1) =
        (x - y) * ∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i) := by
      rw [mul_comm]
      simpa using (geom_sum₂_mul x y (m + 1)).symm
    rw [hfac, norm_mul]
    have hsum : ‖∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)‖ ≤ 1 := by
      refine ultrametric_norm_sum_le _ _ zero_le_one fun i _ => ?_
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖x‖ ^ i * ‖y‖ ^ (m - i)
          ≤ 1 * 1 := by
            gcongr
            · exact pow_le_one₀ (norm_nonneg _) hx
            · exact pow_le_one₀ (norm_nonneg _) hy
        _ = 1 := one_mul 1
    calc ‖x - y‖ * ‖∑ i ∈ Finset.range (m + 1), x ^ i * y ^ (m - i)‖
        ≤ ‖x - y‖ * 1 := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = ‖x - y‖ := mul_one _
      _ < 1 := hxy

private lemma ultrametric_norm_eq_one_of_sub_lt_one {F : Type*} [NormedField F] [IsUltrametricDist F]
    {x y : F} (hx : ‖x‖ = 1) (hxy : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y‖ ≤ 1 := by
    have : y = (y - x) + x := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hxy.le hx.le)
  have h2 : 1 ≤ ‖y‖ := by
    by_contra hlt
    push Not at hlt
    have : x = y + -(y - x) := by ring
    have hxlt : ‖x‖ < 1 := by
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt ?_)
      rwa [norm_neg]
    linarith
  exact le_antisymm h1 h2

/-- Open unit subgroup at `placeTwo P`: `{x ∈ 𝓞_{v₂}ˣ | ‖x - 1‖ < 1}`. -/
def localUnitTwo (P : GoodPrime) : Subgroup (Place.fin (placeTwo P)).Completionˣ where
  carrier := {x | x ∈ (Place.fin (placeTwo P)).subgroup ∧
    ‖(x : (Place.fin (placeTwo P)).Completion) - 1‖ < 1}
  one_mem' := ⟨(Place.fin (placeTwo P)).subgroup.one_mem, by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨(Place.fin (placeTwo P)).subgroup.mul_mem hx.1 hy.1, ?_⟩
    have hy1 : ‖(y : (Place.fin (placeTwo P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hy.1
    have heq : ((x * y : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) - 1 =
        ((x : (Place.fin (placeTwo P)).Completion) - 1) * (y : (Place.fin (placeTwo P)).Completion) +
          ((y : (Place.fin (placeTwo P)).Completion) - 1) := by
      push_cast; ring
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hy.2)
    rw [norm_mul, hy1, mul_one]
    exact hx.2
  inv_mem' {x} hx := by
    refine ⟨(Place.fin (placeTwo P)).subgroup.inv_mem hx.1, ?_⟩
    have hx1 : ‖(x : (Place.fin (placeTwo P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hx.1
    have heq : ((x⁻¹ : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) - 1 =
        -((x : (Place.fin (placeTwo P)).Completion)⁻¹ * ((x : (Place.fin (placeTwo P)).Completion) - 1)) := by
      rw [Units.val_inv_eq_inv_val]
      field_simp [x.ne_zero]
      ring
    rw [heq, norm_neg, norm_mul, norm_inv, hx1, inv_one, one_mul]
    exact hx.2

lemma isOpen_localUnitTwo (P : GoodPrime) :
    IsOpen (localUnitTwo P : Set (Place.fin (placeTwo P)).Completionˣ) := by
  have heq : (localUnitTwo P : Set (Place.fin (placeTwo P)).Completionˣ) =
      ((Place.fin (placeTwo P)).subgroup : Set _) ∩
        (Units.val ⁻¹' Metric.ball (1 : (Place.fin (placeTwo P)).Completion) 1) := by
    ext x
    simp [localUnitTwo, Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact (Place.fin (placeTwo P)).isOpen_subgroup.inter
    (Metric.isOpen_ball.preimage Units.continuous_val)

private lemma cube_sub_one_mem_placeTwo {P : GoodPrime} (c : 𝓞 (QuadField P))
    (hc : c ∉ (placeTwo P).asIdeal) : c ^ 3 - 1 ∈ (placeTwo P).asIdeal := by
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff c
  rw [placeTwo_asIdeal] at hc ⊢
  rw [mem_span_two_iff] at hc
  have hom : omegaO P ^ 2 = omegaO P - (P.kVal : 𝓞 (QuadField P)) := by
    ext
    change omegaK P ^ 2 = omegaK P - (P.kVal : QuadField P)
    linear_combination omegaK_sq P
  have hom3 : omegaO P ^ 3 =
      -(P.kVal : 𝓞 (QuadField P)) + (1 - (P.kVal : 𝓞 (QuadField P))) * omegaO P := by
    have h : omegaO P ^ 3 = omegaO P * omegaO P ^ 2 := by ring
    rw [h, hom]
    linear_combination hom
  have hexp : ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) ^ 3 - 1 =
      ((m ^ 3 - 3 * m * n ^ 2 * (P.kVal : ℤ) - n ^ 3 * (P.kVal : ℤ) - 1 : ℤ) : 𝓞 (QuadField P)) +
        ((3 * m ^ 2 * n + 3 * m * n ^ 2 + n ^ 3 * (1 - (P.kVal : ℤ)) : ℤ) : 𝓞 (QuadField P)) *
          omegaO P := by
    push_cast
    linear_combination (3 * (m : 𝓞 (QuadField P)) * (n : 𝓞 (QuadField P)) ^ 2) * hom +
      ((n : 𝓞 (QuadField P)) ^ 3) * hom3
  rw [hexp, mem_span_two_iff]
  change ((2 : ℕ) : ℤ) ∣ _ ∧ ((2 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hnot0 : ¬ ((m : ZMod 2) = 0 ∧ (n : ZMod 2) = 0) := by
    rintro ⟨hm0, hn0⟩
    exact hc ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp hm0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hn0⟩
  obtain ⟨t, ht⟩ := P.kVal_odd
  have hk2 : ((P.kVal : ℤ) : ZMod 2) = 1 := by
    have : (P.kVal : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    rw [this]; push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, zero_add]
  push_cast
  have hk2' : (P.kVal : ZMod 2) = 1 := by simpa using hk2
  rw [hk2']
  generalize (m : ZMod 2) = a at hnot0 ⊢
  generalize (n : ZMod 2) = b at hnot0 ⊢
  fin_cases a <;> fin_cases b
  · exact (hnot0 ⟨rfl, rfl⟩).elim
  · decide
  · decide
  · decide

lemma pow_three_mem_localUnitTwo (P : GoodPrime)
    {x : (Place.fin (placeTwo P)).Completionˣ}
    (hx : x ∈ (Place.fin (placeTwo P)).subgroup) :
    x ^ 3 ∈ localUnitTwo P := by
  refine ⟨(Place.fin (placeTwo P)).subgroup.pow_mem hx 3, ?_⟩
  have hx1 : ‖(x : (Place.fin (placeTwo P)).Completion)‖ = 1 :=
    (Place.mem_subgroup_fin _ _).mp hx
  obtain ⟨z, hz⟩ := (Place.denseRange_algebraMap (Place.fin (placeTwo P))).exists_mem_open
    Metric.isOpen_ball ⟨(x : (Place.fin (placeTwo P)).Completion), Metric.mem_ball_self zero_lt_one⟩
  have hxz : ‖algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z -
      (x : (Place.fin (placeTwo P)).Completion)‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz1 : ‖algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z‖ = 1 :=
    ultrametric_norm_eq_one_of_sub_lt_one hx1 hxz
  have hz_abv : (placeTwo P).abv z = 1 := by
    simpa [Place.norm_algebraMap] using hz1
  obtain ⟨a, b, hab⟩ := (placeTwo P).exists_primeCompl_mul_eq_of_integer z
    (((placeTwo P).abv_le_one_iff z).mp hz_abv.le)
  have hb_not : b.val ∉ (placeTwo P).asIdeal := b.property
  have hb_abv : (placeTwo P).abv (b.val : QuadField P) = 1 :=
    ((placeTwo P).abv_eq_one_iff b.val).mpr hb_not
  have ha_abv : (placeTwo P).abv (a : QuadField P) = 1 := by
    have hmul : (placeTwo P).abv (z * (b.val : QuadField P)) = (placeTwo P).abv (a : QuadField P) :=
      congrArg (placeTwo P).abv hab
    rw [map_mul, hz_abv, hb_abv, mul_one] at hmul
    exact hmul.symm
  have ha_not : a ∉ (placeTwo P).asIdeal := ((placeTwo P).abv_eq_one_iff a).mp ha_abv
  have ha3 : a ^ 3 - 1 ∈ (placeTwo P).asIdeal := cube_sub_one_mem_placeTwo a ha_not
  have hb3 : b.val ^ 3 - 1 ∈ (placeTwo P).asIdeal := cube_sub_one_mem_placeTwo b.val hb_not
  have hab3 : a ^ 3 - b.val ^ 3 ∈ (placeTwo P).asIdeal := by
    have : a ^ 3 - b.val ^ 3 = (a ^ 3 - 1) - (b.val ^ 3 - 1) := by ring
    rw [this]
    exact (placeTwo P).asIdeal.sub_mem ha3 hb3
  have hz3_abv : (placeTwo P).abv (z ^ 3 - 1) < 1 := by
    have hb0 : (b.val : QuadField P) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hb_abv
      norm_num at hb_abv
    have heq : (z ^ 3 - 1) * (b.val : QuadField P) ^ 3 = ((a ^ 3 - b.val ^ 3 : 𝓞 (QuadField P)) : QuadField P) := by
      push_cast
      have h3 : z ^ 3 * (b.val : QuadField P) ^ 3 = (a : QuadField P) ^ 3 := by
        rw [← mul_pow, hab]
      linear_combination h3
    have hlt := ((placeTwo P).abv_lt_one_iff (a ^ 3 - b.val ^ 3)).mpr hab3
    rw [← heq, map_mul, map_pow, hb_abv, one_pow, mul_one] at hlt
    exact hlt
  have hz3_norm : ‖(algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3 - 1‖ < 1 := by
    rw [← map_pow, ← map_one (algebraMap (QuadField P) _), ← map_sub, Place.norm_algebraMap]
    exact hz3_abv
  have hdiff : ‖((x ^ 3 : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) -
      (algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3‖ < 1 := by
    rw [Units.val_pow_eq_pow_val]
    refine ultrametric_norm_sub_pow_lt_one hx1.le hz1.le ?_ 3
    rwa [norm_sub_rev]
  have hdecomp : ((x ^ 3 : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) - 1 =
      (((x ^ 3 : (Place.fin (placeTwo P)).Completionˣ) : (Place.fin (placeTwo P)).Completion) -
        (algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3) +
      ((algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion z) ^ 3 - 1) := by ring
  rw [hdecomp]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdiff hz3_norm)

/-- Open unit subgroup at `placeP P`: `{x ∈ 𝓞_{v_p}ˣ | ‖x^(p-1) - 1‖ ≤ ‖p‖}`. -/
def localUnitP (P : GoodPrime) : Subgroup (Place.fin (placeP P)).Completionˣ where
  carrier := {x | x ∈ (Place.fin (placeP P)).subgroup ∧
    ‖(x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1‖ ≤
      ‖(P.p : (Place.fin (placeP P)).Completion)‖}
  one_mem' := ⟨(Place.fin (placeP P)).subgroup.one_mem, by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨(Place.fin (placeP P)).subgroup.mul_mem hx.1 hy.1, ?_⟩
    have hy1 : ‖(y : (Place.fin (placeP P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hy.1
    have heq : ((x * y : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1 =
        ((x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1) *
          (y : (Place.fin (placeP P)).Completion) ^ (P.p - 1) +
        ((y : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1) := by
      push_cast; rw [mul_pow]; ring
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy.2)
    rw [norm_mul, norm_pow, hy1, one_pow, mul_one]
    exact hx.2
  inv_mem' {x} hx := by
    refine ⟨(Place.fin (placeP P)).subgroup.inv_mem hx.1, ?_⟩
    have hx1 : ‖(x : (Place.fin (placeP P)).Completion)‖ = 1 :=
      (Place.mem_subgroup_fin _ _).mp hx.1
    have heq : ((x⁻¹ : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1 =
        -(((x : (Place.fin (placeP P)).Completion)⁻¹) ^ (P.p - 1) *
          ((x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1)) := by
      rw [Units.val_inv_eq_inv_val]
      have hne : (x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) ≠ 0 := pow_ne_zero _ x.ne_zero
      rw [inv_pow]
      field_simp [hne]
      ring
    rw [heq, norm_neg, norm_mul, norm_pow, norm_inv, hx1, inv_one, one_pow, one_mul]
    exact hx.2

lemma norm_p_placeP (P : GoodPrime) :
    ‖(P.p : (Place.fin (placeP P)).Completion)‖ = (P.p : ℝ)⁻¹ := by
  have hcast : (P.p : (Place.fin (placeP P)).Completion) =
      algebraMap (QuadField P) (Place.fin (placeP P)).Completion (P.p : QuadField P) := by
    simp
  rw [hcast, Place.norm_algebraMap]
  simpa [placeP_resPrime] using (placeP P).abv_resPrime

lemma isOpen_localUnitP (P : GoodPrime) :
    IsOpen (localUnitP P : Set (Place.fin (placeP P)).Completionˣ) := by
  have heq : (localUnitP P : Set (Place.fin (placeP P)).Completionˣ) =
      ((Place.fin (placeP P)).subgroup : Set _) ∩
        ((fun x : (Place.fin (placeP P)).Completionˣ =>
          (x : (Place.fin (placeP P)).Completion) ^ (P.p - 1)) ⁻¹'
          Metric.closedBall (1 : (Place.fin (placeP P)).Completion)
            ‖(P.p : (Place.fin (placeP P)).Completion)‖) := by
    ext x
    simp [localUnitP, Metric.mem_closedBall, dist_eq_norm]
  rw [heq]
  have hne : ‖(P.p : (Place.fin (placeP P)).Completion)‖ ≠ 0 := by
    rw [norm_p_placeP]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr P.ne_zero)
  exact (Place.fin (placeP P)).isOpen_subgroup.inter
    ((IsUltrametricDist.isOpen_closedBall _ hne).preimage
      ((continuous_pow (P.p - 1)).comp Units.continuous_val))

private lemma pow_sub_one_mem_placeP {P : GoodPrime} (c : 𝓞 (QuadField P))
    (hc : c ∉ (placeP P).asIdeal) : c ^ (P.p - 1) - 1 ∈ (placeP P).asIdeal := by
  have : Fact P.p.Prime := ⟨P.prime⟩
  obtain ⟨m, n, rfl⟩ := mem_ringOfIntegers_iff c
  rw [placeP_asIdeal] at hc ⊢
  rw [mem_span_sqPO_iff] at hc
  have h2c : (2 : 𝓞 (QuadField P)) * ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) =
      ((2 * m + n : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * sqPO P := by
    have h2om := two_mul_omegaO P
    push_cast
    linear_combination (n : 𝓞 (QuadField P)) * h2om
  have hcong : ((2 : 𝓞 (QuadField P)) * ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)) ^ (P.p - 1) -
      ((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1) ∈ Ideal.span {sqPO P} := by
    rw [h2c]
    have hdiv : ((n : 𝓞 (QuadField P)) * sqPO P) ∣
        (((2 * m + n : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) -
          ((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1) := by
      have hsub := sub_dvd_pow_sub_pow
        (((2 * m + n : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * sqPO P)
        ((2 * m + n : ℤ) : 𝓞 (QuadField P)) (P.p - 1)
      simpa using hsub
    obtain ⟨w, hw⟩ := hdiv
    rw [hw]
    exact Ideal.mem_span_singleton.mpr ⟨(n : 𝓞 (QuadField P)) * w, by ring⟩
  have hflt : ∀ a : ℤ, ¬ (P.p : ℤ) ∣ a →
      ((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) ∈ Ideal.span {sqPO P} := by
    intro a ha
    have ha0 : (a : ZMod P.p) ≠ 0 := by
      intro h0
      exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a P.p).mp h0)
    have hpow : (a : ZMod P.p) ^ (P.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
    have hdvd : (P.p : ℤ) ∣ a ^ (P.p - 1) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hpow, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have heq : (a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1 =
        (P.p : 𝓞 (QuadField P)) * (t : 𝓞 (QuadField P)) := by
      have : ((a ^ (P.p - 1) - 1 : ℤ) : 𝓞 (QuadField P)) =
          (((P.p : ℤ) * t : ℤ) : 𝓞 (QuadField P)) := congrArg Int.cast ht
      simpa using this
    rw [heq]
    have hp_mem : (P.p : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by
      have hsq : -(P.p : 𝓞 (QuadField P)) = sqPO P * sqPO P := by rw [← sq, sqPO_sq]
      exact Ideal.mem_span_singleton.mpr ⟨-sqPO P, by linear_combination -hsq⟩
    exact (Ideal.span {sqPO P}).mul_mem_right _ hp_mem
  have hflt1 := hflt (2 * m + n) hc
  have hflt2 : (2 : 𝓞 (QuadField P)) ^ (P.p - 1) - 1 ∈ Ideal.span {sqPO P} := by
    have h2nd : ¬ (P.p : ℤ) ∣ 2 := by
      intro hd
      have hnat : P.p ∣ 2 := by exact_mod_cast hd
      have hle := Nat.le_of_dvd (by norm_num) hnat
      have := P.ge11; omega
    simpa using hflt 2 h2nd
  have hmul_mem : (2 : 𝓞 (QuadField P)) ^ (P.p - 1) *
      (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) ^ (P.p - 1) - 1) ∈
      Ideal.span {sqPO P} := by
    have heq : (2 : 𝓞 (QuadField P)) ^ (P.p - 1) *
        (((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P) ^ (P.p - 1) - 1) =
        (((2 : 𝓞 (QuadField P)) * ((m : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P)) ^ (P.p - 1) -
          ((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1)) +
        (((2 * m + n : ℤ) : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) -
        ((2 : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) := by
      rw [mul_pow]; ring
    rw [heq]
    exact (Ideal.span {sqPO P}).sub_mem ((Ideal.span {sqPO P}).add_mem hcong hflt1) hflt2
  rcases (span_sqPO_isPrime P).mem_or_mem hmul_mem with h2pow | hres
  · exfalso
    have h2in : (2 : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} :=
      (span_sqPO_isPrime P).mem_of_pow_mem _ h2pow
    have h2in' : ((2 : ℤ) : 𝓞 (QuadField P)) + ((0 : ℤ) : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {sqPO P} := by simpa using h2in
    have hd := (mem_span_sqPO_iff (P := P) 2 0).mp h2in'
    have hnat : P.p ∣ 4 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by norm_num) hnat
    have := P.ge11; omega
  · exact hres

lemma pow_p_mem_localUnitP (P : GoodPrime)
    {x : (Place.fin (placeP P)).Completionˣ}
    (hx : x ∈ (Place.fin (placeP P)).subgroup) :
    x ^ P.p ∈ localUnitP P := by
  refine ⟨(Place.fin (placeP P)).subgroup.pow_mem hx P.p, ?_⟩
  have hx1 : ‖(x : (Place.fin (placeP P)).Completion)‖ = 1 :=
    (Place.mem_subgroup_fin _ _).mp hx
  -- Step 1: show ‖x^(p-1) - 1‖ < 1 by density of K in K_{v_p}
  set y : (Place.fin (placeP P)).Completion :=
    (x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1
  have hy_lt : ‖y‖ < 1 := by
    obtain ⟨z, hz⟩ := (Place.denseRange_algebraMap (Place.fin (placeP P))).exists_mem_open
      Metric.isOpen_ball ⟨(x : (Place.fin (placeP P)).Completion), Metric.mem_ball_self zero_lt_one⟩
    have hxz : ‖algebraMap (QuadField P) (Place.fin (placeP P)).Completion z -
        (x : (Place.fin (placeP P)).Completion)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz1 : ‖algebraMap (QuadField P) (Place.fin (placeP P)).Completion z‖ = 1 :=
      ultrametric_norm_eq_one_of_sub_lt_one hx1 hxz
    have hz_abv : (placeP P).abv z = 1 := by
      simpa [Place.norm_algebraMap] using hz1
    obtain ⟨a, b, hab⟩ := (placeP P).exists_primeCompl_mul_eq_of_integer z
      (((placeP P).abv_le_one_iff z).mp hz_abv.le)
    have hb_not : b.val ∉ (placeP P).asIdeal := b.property
    have hb_abv : (placeP P).abv (b.val : QuadField P) = 1 :=
      ((placeP P).abv_eq_one_iff b.val).mpr hb_not
    have ha_abv : (placeP P).abv (a : QuadField P) = 1 := by
      have hmul := congrArg (placeP P).abv hab
      rw [map_mul, hz_abv, hb_abv, mul_one] at hmul
      exact hmul.symm
    have ha_not : a ∉ (placeP P).asIdeal := ((placeP P).abv_eq_one_iff a).mp ha_abv
    have ha_mem := pow_sub_one_mem_placeP a ha_not
    have hb_mem := pow_sub_one_mem_placeP b.val hb_not
    have hab_mem : a ^ (P.p - 1) - b.val ^ (P.p - 1) ∈ (placeP P).asIdeal := by
      have : a ^ (P.p - 1) - b.val ^ (P.p - 1) = (a ^ (P.p - 1) - 1) - (b.val ^ (P.p - 1) - 1) := by
        ring
      rw [this]
      exact (placeP P).asIdeal.sub_mem ha_mem hb_mem
    have hz_pow_abv : (placeP P).abv (z ^ (P.p - 1) - 1) < 1 := by
      have heq : (z ^ (P.p - 1) - 1) * (b.val : QuadField P) ^ (P.p - 1) =
          ((a ^ (P.p - 1) - b.val ^ (P.p - 1) : 𝓞 (QuadField P)) : QuadField P) := by
        push_cast
        have hpow : z ^ (P.p - 1) * (b.val : QuadField P) ^ (P.p - 1) = (a : QuadField P) ^ (P.p - 1) := by
          rw [← mul_pow, hab]
        linear_combination hpow
      have hlt := ((placeP P).abv_lt_one_iff (a ^ (P.p - 1) - b.val ^ (P.p - 1))).mpr hab_mem
      rw [← heq, map_mul, map_pow, hb_abv, one_pow, mul_one] at hlt
      exact hlt
    have hz_pow_norm : ‖(algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1) - 1‖ < 1 := by
      have hcast :
          (algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1) - 1 =
          algebraMap (QuadField P) (Place.fin (placeP P)).Completion (z ^ (P.p - 1) - 1) := by
        simp
      rw [hcast, Place.norm_algebraMap]
      exact hz_pow_abv
    have hdiff : ‖(x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) -
        (algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1)‖ < 1 := by
      refine ultrametric_norm_sub_pow_lt_one hx1.le hz1.le ?_ (P.p - 1)
      rwa [norm_sub_rev]
    have hdecomp : y =
        ((x : (Place.fin (placeP P)).Completion) ^ (P.p - 1) -
          (algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1)) +
        ((algebraMap (QuadField P) (Place.fin (placeP P)).Completion z) ^ (P.p - 1) - 1) := by
      dsimp [y]; ring
    rw [hdecomp]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdiff hz_pow_norm)
  -- Step 2: since e(v_p) = 2 and ‖y‖ < 1, we have ‖y‖^2 ≤ ‖p‖
  have hy2 : ‖y‖ ^ 2 ≤ ‖(P.p : (Place.fin (placeP P)).Completion)‖ := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · set yu : (Place.fin (placeP P)).Completionˣ := Units.mk0 y hy0
      set n : ℤ := (placeP P).ord yu
      have hnorm : ‖y‖ = (placeP P).step ^ (-n) := (placeP P).norm_eq yu
      have hstep : 1 < (placeP P).step := (placeP P).one_lt_step
      have hn_pos : 1 ≤ n := by
        have hlt : (placeP P).step ^ (-n) < (placeP P).step ^ (0 : ℤ) := by
          simpa [hnorm] using hy_lt
        have hneg : -n < 0 := (zpow_lt_zpow_iff_right₀ hstep).mp hlt
        omega
      have hle : (placeP P).step ^ (-n) ≤ (placeP P).step ^ (-1 : ℤ) :=
        (zpow_le_zpow_iff_right₀ hstep).mpr (by omega)
      rw [norm_p_placeP]
      calc ‖y‖ ^ 2
          = ((placeP P).step ^ (-n)) ^ 2 := by rw [hnorm]
        _ ≤ ((placeP P).step ^ (-1 : ℤ)) ^ 2 := by
            gcongr
        _ = ((placeP P).step ^ (placeP P).e)⁻¹ := by
            rw [placeP_e, zpow_neg_one, inv_pow]
        _ = (P.p : ℝ)⁻¹ := by
            rw [(placeP P).step_pow_e, placeP_resPrime]
  -- Step 3: expand ((x^p)^(p-1) - 1) = (1 + y)^p - 1 via binomial theorem
  have hbin : ((x ^ P.p : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) - 1 =
      (∑ k ∈ Finset.Ico 1 P.p, y ^ k * (P.p.choose k : (Place.fin (placeP P)).Completion)) + y ^ P.p := by
    have hpow : ((x ^ P.p : (Place.fin (placeP P)).Completionˣ) : (Place.fin (placeP P)).Completion) ^ (P.p - 1) =
        (y + 1) ^ P.p := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul]
      dsimp [y]; ring
    rw [hpow, add_pow]
    have hsplit : Finset.range (P.p + 1) = insert P.p (insert 0 (Finset.Ico 1 P.p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := P.pos
      omega
    rw [hsplit, Finset.sum_insert (by simp; have := P.pos; omega),
      Finset.sum_insert (by simp)]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, pow_zero, Nat.choose_zero_right]
    ring
  rw [hbin]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine ultrametric_norm_sum_le _ _ (norm_nonneg _) fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hnd_fac : ∀ m < P.p, ¬ P.p ∣ m.factorial := by
      intro m hm
      induction m with
      | zero =>
        intro hd
        have := Nat.le_of_dvd one_pos hd
        have := P.ge11; omega
      | succ m ih =>
        rw [Nat.factorial_succ]
        intro hd
        rcases P.prime.dvd_mul.mp hd with h1 | h2
        · have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
        · exact ih (by omega) h2
    have hdvd_choose : P.p ∣ P.p.choose k := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (le_of_lt hk.2)
      have hp_dvd : P.p ∣ P.p.factorial := Nat.dvd_factorial P.pos le_rfl
      rw [← hfac] at hp_dvd
      have hnd1 : ¬ P.p ∣ k.factorial := hnd_fac k hk.2
      have hnd2 : ¬ P.p ∣ (P.p - k).factorial := hnd_fac (P.p - k) (by omega)
      rcases P.prime.dvd_mul.mp hp_dvd with h1 | h2
      · exact (P.prime.dvd_mul.mp h1).resolve_right hnd1
      · exact (hnd2 h2).elim
    obtain ⟨c, hc⟩ := hdvd_choose
    have hc_norm : ‖(c : (Place.fin (placeP P)).Completion)‖ ≤ 1 := by
      have hcast : (c : (Place.fin (placeP P)).Completion) =
          algebraMap (QuadField P) _ ((c : 𝓞 (QuadField P)) : QuadField P) := by simp
      rw [hcast, Place.norm_algebraMap]
      exact (placeP P).abv_le_one (c : 𝓞 (QuadField P))
    rw [hc, Nat.cast_mul, norm_mul, norm_mul, norm_pow]
    calc ‖y‖ ^ k * (‖(P.p : (Place.fin (placeP P)).Completion)‖ * ‖(c : (Place.fin (placeP P)).Completion)‖)
        ≤ 1 * (‖(P.p : (Place.fin (placeP P)).Completion)‖ * 1) := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hy_lt.le
      _ = ‖(P.p : (Place.fin (placeP P)).Completion)‖ := by ring
  · rw [norm_pow]
    calc ‖y‖ ^ P.p
        = ‖y‖ ^ 2 * ‖y‖ ^ (P.p - 2) := by
          rw [← pow_add, show 2 + (P.p - 2) = P.p by have := P.ge11; omega]
      _ ≤ ‖(P.p : (Place.fin (placeP P)).Completion)‖ * 1 := by
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hy_lt.le
      _ = ‖(P.p : (Place.fin (placeP P)).Completion)‖ := mul_one _

/-- The open local unit box `U_p ≤ Idele (QuadField P)` corresponding to the order `ℤ[p√(-p)]`. -/
def ringLocalBox (P : GoodPrime) : Subgroup (Idele (QuadField P)) where
  carrier := {x | x ∈ Idele.level ∅ ∧
    x (.fin (placeTwo P)) ∈ localUnitTwo P ∧
    x (.fin (placeP P)) ∈ localUnitP P}
  one_mem' := ⟨(Idele.level ∅).one_mem, (localUnitTwo P).one_mem, (localUnitP P).one_mem⟩
  mul_mem' hx hy := ⟨(Idele.level ∅).mul_mem hx.1 hy.1,
    (localUnitTwo P).mul_mem hx.2.1 hy.2.1,
    (localUnitP P).mul_mem hx.2.2 hy.2.2⟩
  inv_mem' hx := ⟨(Idele.level ∅).inv_mem hx.1,
    (localUnitTwo P).inv_mem hx.2.1,
    (localUnitP P).inv_mem hx.2.2⟩

lemma isOpen_ringLocalBox (P : GoodPrime) :
    IsOpen (ringLocalBox P : Set (Idele (QuadField P))) := by
  have heq : (ringLocalBox P : Set (Idele (QuadField P))) =
      ((Idele.level (K := QuadField P) ∅ : Set _) ∩
        (Idele.eval (.fin (placeTwo P)) ⁻¹' (localUnitTwo P : Set _))) ∩
        (Idele.eval (.fin (placeP P)) ⁻¹' (localUnitP P : Set _)) := by
    ext x
    simp [ringLocalBox, Set.mem_inter_iff, and_assoc]
  rw [heq]
  exact ((Idele.isOpen_level ∅).inter
    ((isOpen_localUnitTwo P).preimage (Idele.continuous_eval _))).inter
    ((isOpen_localUnitP P).preimage (Idele.continuous_eval _))

lemma ringLocalBox_le_level_empty (P : GoodPrime) :
    ringLocalBox P ≤ Idele.level ∅ :=
  fun _ hx => hx.1

lemma pow_three_mul_p_mem_ringLocalBox (P : GoodPrime) {y : Idele (QuadField P)}
    (hy : y ∈ Idele.level ∅) :
    y ^ (3 * P.p) ∈ ringLocalBox P := by
  refine ⟨(Idele.level ∅).pow_mem hy _, ?_, ?_⟩
  · rw [Idele.pow_apply, pow_mul]
    exact (localUnitTwo P).pow_mem
      (pow_three_mem_localUnitTwo P (Idele.mem_level.mp hy (.fin (placeTwo P)) (by simp))) _
  · rw [Idele.pow_apply, mul_comm, pow_mul]
    exact (localUnitP P).pow_mem
      (pow_p_mem_localUnitP P (Idele.mem_level.mp hy (.fin (placeP P)) (by simp))) _

/-- The open subgroup `diag(Kˣ) ⊔ U_p ≤ Idele (QuadField P)` defining the ring class group
of `ℤ[p√(-p)]`. -/
def ringOpenSubgroup (P : GoodPrime) : Subgroup (Idele (QuadField P)) :=
  Idele.diag.range ⊔ ringLocalBox P

lemma diag_range_le_ringOpenSubgroup (P : GoodPrime) :
    Idele.diag.range ≤ ringOpenSubgroup P :=
  le_sup_left

lemma ringLocalBox_le_ringOpenSubgroup (P : GoodPrime) :
    ringLocalBox P ≤ ringOpenSubgroup P :=
  le_sup_right

lemma isOpen_ringOpenSubgroup (P : GoodPrime) :
    IsOpen (ringOpenSubgroup P : Set (Idele (QuadField P))) :=
  (ringOpenSubgroup P).isOpen_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_ringLocalBox P).mem_nhds (ringLocalBox P).one_mem)
      (ringLocalBox_le_ringOpenSubgroup P))

/-- The finite abelian ring class group of the order `ℤ[p√(-p)]`. -/
abbrev RingClassGroup (P : GoodPrime) :=
  Idele (QuadField P) ⧸ ringOpenSubgroup P

instance (P : GoodPrime) : (ringOpenSubgroup P).FiniteIndex :=
  Idele.finiteIndex (isOpen_ringOpenSubgroup P) (diag_range_le_ringOpenSubgroup P)

instance (P : GoodPrime) : Fintype (RingClassGroup P) :=
  Fintype.ofFinite (RingClassGroup P)

/-- The class in `RingClassGroup P` of a finite place `v` (via its uniformizer). -/
def classOfPlace (P : GoodPrime) (v : FinPlace (QuadField P)) : RingClassGroup P :=
  QuotientGroup.mk (Idele.single (.fin v) v.uniformizer)

private lemma nat_diag_mem_localUnitTwo (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hq2 : q ≠ 2) :
    Idele.diag (Units.mk0 (q : QuadField P) (Nat.cast_ne_zero.mpr hq_prime.ne_zero))
      (.fin (placeTwo P)) ∈ localUnitTwo P := by
  have hodd : Odd q := hq_prime.odd_of_ne_two hq2
  obtain ⟨k, hk⟩ := hodd
  have hq_not : (q : 𝓞 (QuadField P)) ∉ (placeTwo P).asIdeal := by
    rw [(placeTwo P).prime_mem_iff q hq_prime, placeTwo_resPrime]
    exact hq2.symm
  have hsub : ((q : 𝓞 (QuadField P)) - 1) ∈ (placeTwo P).asIdeal := by
    rw [placeTwo_asIdeal, Ideal.mem_span_singleton]
    refine ⟨(k : 𝓞 (QuadField P)), ?_⟩
    have : (q : 𝓞 (QuadField P)) = 2 * (k : 𝓞 (QuadField P)) + 1 := by exact_mod_cast hk
    rw [this]; ring
  refine ⟨(Place.mem_subgroup_fin _ _).mpr ?_, ?_⟩
  · rw [Idele.diag_apply_val, Units.val_mk0, Place.norm_algebraMap]
    exact ((placeTwo P).abv_eq_one_iff (q : 𝓞 (QuadField P))).mpr hq_not
  · rw [Idele.diag_apply_val, Units.val_mk0, ← map_one (algebraMap (QuadField P) _), ← map_sub,
      Place.norm_algebraMap]
    exact ((placeTwo P).abv_lt_one_iff ((q : 𝓞 (QuadField P)) - 1)).mpr hsub

private lemma nat_diag_mem_localUnitP (P : GoodPrime) {q : ℕ} (hq_prime : q.Prime) (hqp : q ≠ P.p) :
    Idele.diag (Units.mk0 (q : QuadField P) (Nat.cast_ne_zero.mpr hq_prime.ne_zero))
      (.fin (placeP P)) ∈ localUnitP P := by
  have : Fact P.p.Prime := ⟨P.prime⟩
  have hq_not : (q : 𝓞 (QuadField P)) ∉ (placeP P).asIdeal := by
    rw [(placeP P).prime_mem_iff q hq_prime, placeP_resPrime]
    exact hqp.symm
  have hq0 : (q : ZMod P.p) ≠ 0 := by
    intro h0
    have hd : P.p ∣ q := (ZMod.natCast_eq_zero_iff q P.p).mp h0
    rcases (Nat.dvd_prime hq_prime).mp hd with h1 | hEq
    · exact P.prime.ne_one h1
    · exact hqp hEq.symm
  have hflt : (q : ZMod P.p) ^ (P.p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hdvd : (P.p : ℤ) ∣ (q : ℤ) ^ (P.p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hflt, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  have hsub_mem : ((q : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) ∈ (placeP P).asIdeal ^ 2 := by
    rw [placeP_asIdeal_sq, Ideal.mem_span_singleton]
    refine ⟨(t : 𝓞 (QuadField P)), ?_⟩
    have : (((q : ℤ) ^ (P.p - 1) - 1 : ℤ) : 𝓞 (QuadField P)) =
        (((P.p : ℤ) * t : ℤ) : 𝓞 (QuadField P)) := congrArg Int.cast ht
    simpa using this
  refine ⟨(Place.mem_subgroup_fin _ _).mpr ?_, ?_⟩
  · rw [Idele.diag_apply_val, Units.val_mk0, Place.norm_algebraMap]
    exact ((placeP P).abv_eq_one_iff (q : 𝓞 (QuadField P))).mpr hq_not
  · rw [Idele.diag_apply_val, Units.val_mk0]
    have hcast :
        (algebraMap (QuadField P) (Place.fin (placeP P)).Completion (q : QuadField P)) ^ (P.p - 1) - 1 =
        algebraMap (QuadField P) (Place.fin (placeP P)).Completion ((q : QuadField P) ^ (P.p - 1) - 1) := by
      simp
    rw [hcast, Place.norm_algebraMap, norm_p_placeP]
    have hle := ((placeP P).mem_pow_iff ((q : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) 2).mp hsub_mem
    have hstep : (placeP P).step ^ (-(2 : ℤ)) = (P.p : ℝ)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((placeP P).e : ℤ) from by rw [placeP_e]; rfl,
        zpow_natCast, (placeP P).step_pow_e, placeP_resPrime]
    simpa [hstep] using hle

theorem splitPlace_mul_eq_one (P : GoodPrime) {q : ℕ} (hq : q ∈ Sp P.p) :
    classOfPlace P (splitPlace₁ P hq) * classOfPlace P (splitPlace₂ P hq) = 1 := by
  set w₁ := splitPlace₁ P hq
  set w₂ := splitPlace₂ P hq
  set x : Idele (QuadField P) :=
    Idele.single (.fin w₁) w₁.uniformizer * Idele.single (.fin w₂) w₂.uniformizer
  set qU : (QuadField P)ˣ := Units.mk0 (q : QuadField P) (Nat.cast_ne_zero.mpr hq.1.ne_zero)
  set d : Idele (QuadField P) := Idele.diag qU
  change QuotientGroup.mk x = (1 : RingClassGroup P)
  rw [QuotientGroup.eq_one_iff]
  have hu_ideal : Idele.ideal (x / d) = 1 := by
    rw [map_div, div_eq_one]
    apply Idele.ideal_ext
    intro (v : FinPlace (QuadField P))
    rw [Idele.count_ideal, Idele.count_ideal]
    have hdiag_eq : FractionalIdeal.spanSingleton (𝓞 (QuadField P))⁰ (qU : QuadField P) =
        ((w₁.asIdeal * w₂.asIdeal : Ideal (𝓞 (QuadField P))) :
          FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) := by
      rw [splitPlace_mul_asIdeal P hq]
      change FractionalIdeal.spanSingleton (𝓞 (QuadField P))⁰ ((q : 𝓞 (QuadField P)) : QuadField P) = _
      rw [FractionalIdeal.coeIdeal_span_singleton]
    have hcount_d : FractionalIdeal.count (QuadField P) v
        (FractionalIdeal.spanSingleton (𝓞 (QuadField P))⁰ (qU : QuadField P)) =
        (if v = w₁ then 1 else 0) + (if v = w₂ then 1 else 0) := by
      rw [hdiag_eq, FractionalIdeal.coeIdeal_mul,
        FractionalIdeal.count_mul _ _ (FractionalIdeal.coeIdeal_ne_zero.mpr w₁.ne_bot)
          (FractionalIdeal.coeIdeal_ne_zero.mpr w₂.ne_bot),
        FractionalIdeal.count_maximal, FractionalIdeal.count_maximal]
      simp only [eq_comm]
    have hord_d : v.ord (d (.fin v)) = (if v = w₁ then 1 else 0) + (if v = w₂ then 1 else 0) := by
      rw [← Idele.count_ideal, Idele.ideal_diag]
      simpa [toPrincipalIdeal] using hcount_d
    have hord_x : v.ord (x (.fin v)) = (if v = w₁ then 1 else 0) + (if v = w₂ then 1 else 0) := by
      dsimp [x]
      rw [FinPlace.ord_mul]
      congr 1
      · by_cases h1 : v = w₁
        · subst h1; simp
        · simp [Idele.single_ne (mt Place.fin.inj h1), h1]
      · by_cases h2 : v = w₂
        · subst h2; simp
        · simp [Idele.single_ne (mt Place.fin.inj h2), h2]
    rw [hord_x, hord_d]
  have hu_level : x / d ∈ Idele.level ∅ := (Idele.ideal_eq_one _).mp hu_ideal
  have hw₁_ne2 : placeTwo P ≠ w₁ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeTwo_resPrime, splitPlace₁_resPrime] at this
    exact hq.2.1 this.symm
  have hw₂_ne2 : placeTwo P ≠ w₂ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeTwo_resPrime, splitPlace₂_resPrime] at this
    exact hq.2.1 this.symm
  have hw₁_nep : placeP P ≠ w₁ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeP_resPrime, splitPlace₁_resPrime] at this
    exact hq.2.2.1 this.symm
  have hw₂_nep : placeP P ≠ w₂ := by
    intro h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [placeP_resPrime, splitPlace₂_resPrime] at this
    exact hq.2.2.1 this.symm
  have hu_box : x / d ∈ ringLocalBox P := by
    refine ⟨hu_level, ?_, ?_⟩
    · have hx2 : x (.fin (placeTwo P)) = 1 := by
        dsimp [x]
        rw [Idele.single_ne (mt Place.fin.inj hw₁_ne2),
          Idele.single_ne (mt Place.fin.inj hw₂_ne2), mul_one]
      change (x / d) (.fin (placeTwo P)) ∈ localUnitTwo P
      rw [show (x / d) (.fin (placeTwo P)) = x (.fin (placeTwo P)) / d (.fin (placeTwo P)) from rfl,
        hx2, one_div]
      exact (localUnitTwo P).inv_mem (nat_diag_mem_localUnitTwo P hq.1 hq.2.1)
    · have hxp : x (.fin (placeP P)) = 1 := by
        dsimp [x]
        rw [Idele.single_ne (mt Place.fin.inj hw₁_nep),
          Idele.single_ne (mt Place.fin.inj hw₂_nep), mul_one]
      change (x / d) (.fin (placeP P)) ∈ localUnitP P
      rw [show (x / d) (.fin (placeP P)) = x (.fin (placeP P)) / d (.fin (placeP P)) from rfl,
        hxp, one_div]
      exact (localUnitP P).inv_mem (nat_diag_mem_localUnitP P hq.1 hq.2.2.1)
  have hmul : x = d * (x / d) := (mul_div_cancel d x).symm
  rw [hmul]
  exact (ringOpenSubgroup P).mul_mem (diag_range_le_ringOpenSubgroup P ⟨qU, rfl⟩)
    (ringLocalBox_le_ringOpenSubgroup P hu_box)

/-! ### Odd cardinality of `RingClassGroup P` -/

private lemma comap_conj_invol (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom).comap (conj P).toRingHom = v := by
  rw [← FinPlace.comap_comp]
  have hcomp : (conj P).toRingHom.comp (conj P).toRingHom = RingHom.id (QuadField P) :=
    RingHom.ext (conj_conj P)
  rw [hcomp, FinPlace.comap_id]

private lemma e_comap_conj (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom).e = v.e := by
  have h1 : (v.comap (conj P).toRingHom).e ∣ v.e :=
    ⟨v.relE (conj P).toRingHom, FinPlace.e_eq rfl⟩
  have h2 : v.e ∣ (v.comap (conj P).toRingHom).e := by
    have h := FinPlace.e_eq (i := (conj P).toRingHom) (w := v.comap (conj P).toRingHom)
      (v := v) (comap_conj_invol P v)
    exact ⟨_, h⟩
  exact Nat.dvd_antisymm h1 h2

private lemma step_comap_conj (P : GoodPrime) (v : FinPlace (QuadField P)) :
    (v.comap (conj P).toRingHom).step = v.step := by
  simp only [FinPlace.step, FinPlace.resPrime_comap, e_comap_conj]

private lemma ord_map_conj (P : GoodPrime) (x : Idele (QuadField P))
    (v : FinPlace (QuadField P)) :
    v.ord (Idele.map (conj P).toRingHom x (.fin v)) =
      (v.comap (conj P).toRingHom).ord (x (.fin (v.comap (conj P).toRingHom))) := by
  rw [FinPlace.ord_eq_iff, Idele.map_apply_of (FinPlace.over rfl), Place.norm_mapUnits,
    FinPlace.norm_eq, step_comap_conj]

private lemma classGroup_mk0_eq_one_of_isPrincipal {P : GoodPrime}
    {I : (Ideal (𝓞 (QuadField P)))⁰} (h : (I : Ideal (𝓞 (QuadField P))).IsPrincipal) :
    ClassGroup.mk0 I = 1 := by
  rw [← ClassGroup.mk_mk0 (K := QuadField P), ClassGroup.mk_eq_one_iff,
    FractionalIdeal.isPrincipal_iff]
  obtain ⟨a, ha⟩ := h
  have ha0 : a ≠ 0 := by
    intro h0
    simp only [h0, Submodule.span_zero_singleton] at ha
    exact (nonZeroDivisors.ne_zero I.2) ha
  refine ⟨Units.mk0 (a : QuadField P) (fun h0 => ha0 (Subtype.ext h0)), ?_⟩
  rw [FractionalIdeal.coe_mk0, Units.val_mk0, ha, FractionalIdeal.coeIdeal_span_singleton]

private lemma classGroup_prod_conj_invariant (P : GoodPrime) :
    ∀ n : ℕ, ∀ (S : Finset (FinPlace (QuadField P))) (f : FinPlace (QuadField P) → ℤ),
      S.card ≤ n →
      (∀ v ∈ S, v.comap (conj P).toRingHom ∈ S) →
      (∀ v ∈ S, f (v.comap (conj P).toRingHom) = f v) →
      ∏ v ∈ S, ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ f v = 1 := by
  intro n
  induction n with
  | zero =>
    intro S f hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [hS]
  | succ n ih =>
    intro S f hcard hclosed hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · set w := v.comap (conj P).toRingHom
      have hw : w ∈ S := hclosed v hv
      have hwv : w.comap (conj P).toRingHom = v := comap_conj_invol P v
      by_cases hvw : w = v
      · have hprin : v.asIdeal.IsPrincipal := (finPlace_conj_principal P v).1 hvw
        have hmk1 : ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ = 1 :=
          classGroup_mk0_eq_one_of_isPrincipal hprin
        rw [← Finset.mul_prod_erase S _ hv, hmk1, one_zpow, one_mul]
        refine ih (S.erase v) f ?_ ?_ ?_
        · have hlt : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
          omega
        · intro u hu
          rw [Finset.mem_erase] at hu ⊢
          refine ⟨?_, hclosed u hu.2⟩
          intro heq
          apply hu.1
          have := congrArg (fun z => z.comap (conj P).toRingHom) heq
          rw [comap_conj_invol] at this
          exact this.trans hvw
        · intro u hu
          exact hinv u (Finset.mem_of_mem_erase hu)
      · have hprin : (v.asIdeal * w.asIdeal).IsPrincipal := (finPlace_conj_principal P v).2
        have hmk1 : ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ *
            ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ = 1 := by
          rw [← map_mul]
          exact classGroup_mk0_eq_one_of_isPrincipal hprin
        have hw_er : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw, hw⟩
        rw [← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase (S.erase v) _ hw_er]
        have hfvw : f w = f v := hinv v hv
        rw [hfvw, ← mul_assoc, ← mul_zpow, hmk1, one_zpow, one_mul]
        refine ih ((S.erase v).erase w) f ?_ ?_ ?_
        · have h1 : ((S.erase v).erase w).card < (S.erase v).card :=
            Finset.card_erase_lt_of_mem hw_er
          have h2 : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
          omega
        · intro u hu
          rw [Finset.mem_erase, Finset.mem_erase] at hu ⊢
          refine ⟨?_, ?_, hclosed u hu.2.2⟩
          · intro heq
            apply hu.2.1
            have := congrArg (fun z => z.comap (conj P).toRingHom) heq
            rw [comap_conj_invol, hwv] at this
            exact this
          · intro heq
            apply hu.1
            have := congrArg (fun z => z.comap (conj P).toRingHom) heq
            rw [comap_conj_invol] at this
            exact this
        · intro u hu
          exact hinv u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))

private lemma classMap_eq_one_of_conj_invariant (P : GoodPrime) (x : Idele (QuadField P))
    (h : ∀ v : FinPlace (QuadField P),
      v.ord (x (.fin v)) = (v.comap (conj P).toRingHom).ord (x (.fin (v.comap (conj P).toRingHom)))) :
    Idele.classMap x = 1 := by
  have hfin : {v : FinPlace (QuadField P) | v.ord (x (.fin v)) ≠ 0}.Finite := by
    have hev := Place.eventually_iff_fin.mp x.2
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun v hv => by
      intro hmem
      exact hv (Idele.mem_subgroup_ord.mpr hmem)
  set S : Finset (FinPlace (QuadField P)) := hfin.toFinset
  have hideal : Idele.ideal x =
      ∏ v ∈ S, FractionalIdeal.mk0 (QuadField P)
        ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord (x (.fin v)) := by
    apply Idele.ideal_ext
    intro (w : FinPlace (QuadField P))
    rw [Idele.count_ideal]
    have hprod_count : ∀ T : Finset (FinPlace (QuadField P)),
        FractionalIdeal.count (QuadField P) w
          ((∏ v ∈ T, FractionalIdeal.mk0 (QuadField P)
            ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ v.ord (x (.fin v)) :
            (FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P))ˣ) :
            FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
          if w ∈ T then w.ord (x (.fin w)) else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        simp [FractionalIdeal.count_one]
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha, Units.val_mul,
          FractionalIdeal.count_mul _ _ (Units.ne_zero _) (Units.ne_zero _), ih,
          Units.val_zpow_eq_zpow_val, FractionalIdeal.coe_mk0, FractionalIdeal.count_zpow,
          FractionalIdeal.count_maximal]
        by_cases hwa : w = a
        · subst hwa
          simp [ha]
        · have haw : a ≠ w := Ne.symm hwa
          simp [hwa, haw]
    rw [hprod_count S]
    by_cases hw : w ∈ S
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      have hnot : ¬ w.ord (x (.fin w)) ≠ 0 := by
        intro hne
        exact hw (hfin.mem_toFinset.mpr hne)
      exact not_not.mp hnot
  rw [Idele.classMap, MonoidHom.comp_apply, hideal, map_prod]
  simp_rw [map_zpow, ClassGroup.mk_mk0]
  refine classGroup_prod_conj_invariant P S.card S (fun v => v.ord (x (.fin v))) le_rfl ?_ ?_
  · intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v.comap (conj P).toRingHom).ord (x (.fin (v.comap (conj P).toRingHom))) ≠ 0
    rw [← h v]
    exact hv
  · intro v _
    exact (h v).symm

private lemma classGroup_sq_eq_one_imp (P : GoodPrime)
    (c : ClassGroup (𝓞 (QuadField P))) (hc : c ^ 2 = 1) : c = 1 := by
  obtain ⟨x, rfl⟩ := Idele.classMap_surjective c
  set y : Idele (QuadField P) := Idele.map (conj P).toRingHom x
  have hxy : Idele.classMap (x * y) = 1 := by
    apply classMap_eq_one_of_conj_invariant P (x * y)
    intro v
    change v.ord (x (.fin v) * y (.fin v)) =
      (v.comap (conj P).toRingHom).ord
        (x (.fin (v.comap (conj P).toRingHom)) * y (.fin (v.comap (conj P).toRingHom)))
    rw [FinPlace.ord_mul, FinPlace.ord_mul, ord_map_conj, ord_map_conj, comap_conj_invol, add_comm]
  have hyc : Idele.classMap y = Idele.classMap x := by
    have hmul : Idele.classMap x * Idele.classMap y = 1 := by rwa [← map_mul]
    have hinv : Idele.classMap y = (Idele.classMap x)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hself : (Idele.classMap x)⁻¹ = Idele.classMap x := by
      have h2 : Idele.classMap x * Idele.classMap x = 1 := by simpa [sq] using hc
      exact (eq_inv_of_mul_eq_one_left h2).symm
    rw [hinv, hself]
  have hdiv_ker : y / x ∈ (Idele.classMap (K := QuadField P)).ker := by
    change Idele.classMap (y / x) = 1
    rw [map_div, hyc, div_self']
  rw [Idele.ker_classMap] at hdiv_ker
  obtain ⟨u, hu, _, ⟨γ, rfl⟩, hγeq⟩ := Subgroup.mem_sup.mp hdiv_ker
  -- u * Idele.diag γ = y / x
  have hmap_invol : ∀ z : Idele (QuadField P),
      Idele.map (conj P).toRingHom (Idele.map (conj P).toRingHom z) = z := by
    intro z
    rw [← MonoidHom.comp_apply, ← Idele.map_comp]
    have hcomp : (conj P).toRingHom.comp (conj P).toRingHom = RingHom.id (QuadField P) :=
      RingHom.ext (conj_conj P)
    rw [hcomp, Idele.map_id]; rfl
  have hmap_yx : Idele.map (conj P).toRingHom (y / x) = x / y := by
    rw [map_div, hmap_invol]
  have hconj_eq : Idele.map (conj P).toRingHom u * Idele.diag (Units.map (conj P).toMonoidHom γ) =
      x / y := by
    have := congrArg (Idele.map (conj P).toRingHom) hγeq
    rw [map_mul, Idele.map_diag, hmap_yx] at this
    exact this
  have hprod_one : (u * Idele.map (conj P).toRingHom u) *
      Idele.diag (γ * Units.map (conj P).toMonoidHom γ) = 1 := by
    calc (u * Idele.map (conj P).toRingHom u) *
          Idele.diag (γ * Units.map (conj P).toMonoidHom γ)
        = (u * Idele.diag γ) *
            (Idele.map (conj P).toRingHom u * Idele.diag (Units.map (conj P).toMonoidHom γ)) := by
          rw [map_mul, mul_mul_mul_comm]
      _ = (y / x) * (x / y) := by rw [hγeq, hconj_eq]
      _ = 1 := by rw [div_mul_div_cancel', div_self']
  have hu_conj : Idele.map (conj P).toRingHom u ∈ Idele.level ∅ := by
    have := (Idele.map_mem_level (conj P).toRingHom ∅ u).mpr hu
    simpa using this
  have hdiag_level : Idele.diag (γ * Units.map (conj P).toMonoidHom γ) ∈ Idele.level ∅ := by
    have hinv : Idele.diag (γ * Units.map (conj P).toMonoidHom γ) =
        (u * Idele.map (conj P).toRingHom u)⁻¹ := eq_inv_of_mul_eq_one_right hprod_one
    rw [hinv]
    exact (Idele.level ∅).inv_mem ((Idele.level ∅).mul_mem hu hu_conj)
  set Nγ : (QuadField P)ˣ := γ * Units.map (conj P).toMonoidHom γ
  have hNγ_int : IsIntegral ℤ (Nγ : QuadField P) := by
    have h := (FinPlace.isIntegral_iff (K := QuadField P) (Nγ : QuadField P)).mpr fun v => by
      have hv := Idele.mem_level.mp hdiag_level (.fin v) (by simp)
      rw [Place.mem_subgroup_fin, Idele.diag_apply_val, Place.norm_algebraMap] at hv
      exact hv.le
    convert h
    exact Algebra.algebra_ext _ _ fun n => by simp
  have hNγ_inv_int : IsIntegral ℤ ((Nγ⁻¹ : (QuadField P)ˣ) : QuadField P) := by
    have h := (FinPlace.isIntegral_iff (K := QuadField P)
      ((Nγ⁻¹ : (QuadField P)ˣ) : QuadField P)).mpr fun v => by
      have hv := Idele.mem_level.mp ((Idele.level ∅).inv_mem hdiag_level) (.fin v) (by simp)
      rw [← map_inv, Place.mem_subgroup_fin, Idele.diag_apply_val, Place.norm_algebraMap] at hv
      exact hv.le
    convert h
    exact Algebra.algebra_ext _ _ fun n => by simp
  have hNγ_unit : IsUnit (⟨(Nγ : QuadField P), hNγ_int⟩ : 𝓞 (QuadField P)) := by
    refine ⟨⟨⟨(Nγ : QuadField P), hNγ_int⟩, ⟨((Nγ⁻¹ : (QuadField P)ˣ) : QuadField P), hNγ_inv_int⟩,
      ?_, ?_⟩, rfl⟩
    · ext; exact Nγ.mul_inv
    · ext; exact Nγ.inv_mul
  have hNγ_val : (Nγ : QuadField P) =
      ((reQ (γ : QuadField P) ^ 2 + (P.p : ℚ) * imQ (γ : QuadField P) ^ 2 : ℚ) : QuadField P) := by
    change (γ : QuadField P) * conj P (γ : QuadField P) = _
    exact mul_conj (γ : QuadField P)
  have hNγ_one : Nγ = 1 := by
    obtain ⟨uO, huO⟩ := hNγ_unit
    rcases ringOfIntegers_unit_eq_one_or_neg_one uO with h1 | hm1
    · apply Units.ext
      exact congrArg (fun z : 𝓞 (QuadField P) => (z : QuadField P)) (huO.symm.trans h1)
    · exfalso
      have hneg : (Nγ : QuadField P) = -1 :=
        congrArg (fun z : 𝓞 (QuadField P) => (z : QuadField P)) (huO.symm.trans hm1)
      rw [hNγ_val] at hneg
      have hre := congrArg reQ hneg
      rw [reQ_ratCast, map_neg, reQ_one] at hre
      have hp : (0 : ℚ) ≤ (P.p : ℚ) := Nat.cast_nonneg _
      have hpos : (0 : ℚ) ≤ reQ (γ : QuadField P) ^ 2 + (P.p : ℚ) * imQ (γ : QuadField P) ^ 2 := by
        positivity
      linarith
  -- Hilbert 90: find β : (QuadField P)ˣ with γ = β / conj(β)
  have h90 : ∃ β : (QuadField P)ˣ, γ = β / Units.map (conj P).toMonoidHom β := by
    by_cases hgm1 : (γ : QuadField P) = -1
    · refine ⟨Units.mk0 (sqP P) (sqP_ne_zero P), ?_⟩
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.coe_map, Units.val_mk0, hgm1]
      change -1 = sqP P / conj P (sqP P)
      rw [conj_sqP, div_neg, div_self (sqP_ne_zero P)]
    · have hne0 : (1 : QuadField P) + (γ : QuadField P) ≠ 0 := by
        intro h0
        exact hgm1 (eq_neg_of_add_eq_zero_right h0)
      refine ⟨Units.mk0 (1 + (γ : QuadField P)) hne0, ?_⟩
      apply Units.ext
      rw [Units.val_div_eq_div_val, Units.coe_map, Units.val_mk0]
      change (γ : QuadField P) = (1 + (γ : QuadField P)) / conj P (1 + (γ : QuadField P))
      have hgc : (γ : QuadField P) * conj P (γ : QuadField P) = 1 := by
        exact congrArg Units.val hNγ_one
      have hconj_ne : conj P (1 + (γ : QuadField P)) ≠ 0 :=
        (conj P).injective.ne hne0 |> fun h => by simpa using h
      rw [eq_div_iff hconj_ne, map_add, map_one, mul_add, mul_one, hgc, add_comm]
  obtain ⟨β, hβ⟩ := h90
  set x' : Idele (QuadField P) := Idele.diag β * x
  have hcx' : Idele.classMap x' = Idele.classMap x := by
    simp [x']
  rw [← hcx']
  apply classMap_eq_one_of_conj_invariant P x'
  intro v
  rw [← ord_map_conj P x' v]
  have hmap_x' : Idele.map (conj P).toRingHom x' = x' * u := by
    dsimp [x']
    rw [map_mul, Idele.map_diag]
    have hy_eq : y = u * Idele.diag γ * x := by
      rw [hγeq, div_mul_cancel]
    change Idele.diag (Units.map (conj P).toMonoidHom β) * y = Idele.diag β * x * u
    rw [hy_eq, hβ, map_div]
    calc Idele.diag (Units.map (conj P).toMonoidHom β) *
          (u * (Idele.diag β / Idele.diag (Units.map (conj P).toMonoidHom β)) * x)
        = (Idele.diag (Units.map (conj P).toMonoidHom β) *
            (Idele.diag β / Idele.diag (Units.map (conj P).toMonoidHom β))) * x * u := by
          ac_rfl
      _ = Idele.diag β * x * u := by rw [mul_div_cancel]
  rw [hmap_x', show (x' * u) (.fin v) = x' (.fin v) * u (.fin v) from rfl, FinPlace.ord_mul,
    Idele.mem_subgroup_ord.mpr (Idele.mem_level.mp hu (.fin v) (by simp)), add_zero]

private lemma ringClassGroup_sq_eq_one_imp (P : GoodPrime)
    (g : RingClassGroup P) (hg : g ^ 2 = 1) : g = 1 := by
  have hle : ringOpenSubgroup P ≤ (Idele.classMap (K := QuadField P)).ker := by
    rw [ringOpenSubgroup, Idele.ker_classMap]
    exact sup_le le_sup_right ((ringLocalBox_le_level_empty P).trans le_sup_left)
  let φ : RingClassGroup P →* ClassGroup (𝓞 (QuadField P)) :=
    QuotientGroup.lift (ringOpenSubgroup P) Idele.classMap hle
  have hφg : φ g = 1 :=
    classGroup_sq_eq_one_imp P (φ g) (by rw [← map_pow, hg, map_one])
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (ringOpenSubgroup P) g
  have hx_ker : x ∈ (Idele.classMap (K := QuadField P)).ker := hφg
  rw [Idele.ker_classMap] at hx_ker
  obtain ⟨y, hy, d, hd, rfl⟩ := Subgroup.mem_sup.mp hx_ker
  have hpow : (y * d) ^ (3 * P.p) ∈ ringOpenSubgroup P := by
    rw [mul_pow]
    exact (ringOpenSubgroup P).mul_mem
      (ringLocalBox_le_ringOpenSubgroup P (pow_three_mul_p_mem_ringLocalBox P hy))
      (diag_range_le_ringOpenSubgroup P (Idele.diag.range.pow_mem hd _))
  have hg_odd : (QuotientGroup.mk' (ringOpenSubgroup P) (y * d)) ^ (3 * P.p) = 1 := by
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hpow
  obtain ⟨k, hk⟩ : Odd (3 * P.p) := Odd.mul (by decide) P.odd
  rw [hk, pow_add, pow_mul, hg, one_pow, one_mul, pow_one] at hg_odd
  exact hg_odd

theorem odd_card_ringClassGroup (P : GoodPrime) : Odd (Fintype.card (RingClassGroup P)) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hg2 : g ^ 2 = 1 := by
    rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g = 1 := ringClassGroup_sq_eq_one_imp P g hg2
  rw [hg1, orderOf_one] at hg
  norm_num at hg

/-! ### Hecke character lift -/

lemma mem_qbar_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) :
    z ∈ qbar := by
  have hint : IsIntegral ℚ z := by
    refine ⟨Polynomial.X ^ n - 1, ?_, ?_⟩
    · refine (Polynomial.monic_X_pow n).sub_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_one_le.trans_lt (by exact_mod_cast hn)
    · simp [hz]
  exact mem_algebraicClosure_iff'.mpr hint

/-- Lift a complex character `χ : RingClassGroup P →* ℂˣ` to a finite-order Hecke character
in `CFT.Hecke (QuadField P)`. -/
def toHecke (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ) : CFT.Hecke (QuadField P) :=
  let H := Fintype.card (RingClassGroup P)
  have hH : 0 < H := Fintype.card_pos
  let χq : RingClassGroup P →* qbar :=
    { toFun := fun g =>
        ⟨(χ g : ℂ), mem_qbar_of_pow_eq_one hH (by
          have h1 : (χ g) ^ H = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
          rw [← Units.val_pow_eq_pow_val, h1, Units.val_one])⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  let f : Idele (QuadField P) →* qbar := χq.comp (QuotientGroup.mk' (ringOpenSubgroup P))
  { toMonoidHom := f
    isOpen_ker := by
      have hle : ringOpenSubgroup P ≤ f.ker := by
        intro x hx
        change χq (QuotientGroup.mk x) = 1
        rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]
      exact f.ker.isOpen_of_mem_nhds
        (Filter.mem_of_superset ((isOpen_ringOpenSubgroup P).mem_nhds (ringOpenSubgroup P).one_mem)
          hle)
    principal := fun a => by
      change χq (QuotientGroup.mk (Idele.diag a)) = 1
      rw [(QuotientGroup.eq_one_iff (Idele.diag a)).mpr (diag_range_le_ringOpenSubgroup P ⟨a, rfl⟩),
        map_one] }

@[simp] lemma toHecke_coe_apply (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    (x : Idele (QuadField P)) :
    (toHecke P χ x : ℂ) = (χ (QuotientGroup.mk x) : ℂ) := rfl

theorem toHecke_ne_one (P : GoodPrime) {χ : RingClassGroup P →* ℂˣ} (hχ : χ ≠ 1) :
    toHecke P χ ≠ 1 := by
  intro heq
  apply hχ
  apply MonoidHom.ext
  intro g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (ringOpenSubgroup P) g
  apply Units.ext
  have h1 := congrArg (fun ψ : CFT.Hecke (QuadField P) => (ψ x : ℂ)) heq
  simpa [toHecke_coe_apply] using h1

private lemma toHecke_unramified_of_ne (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    {v : FinPlace (QuadField P)} (hv2 : v ≠ placeTwo P) (hvp : v ≠ placeP P) :
    (toHecke P χ).Unramified v := by
  intro u hu
  have hbox : Idele.single (.fin v) u ∈ ringLocalBox P := by
    refine ⟨(Idele.single_mem_level u).mpr (fun _ => hu), ?_, ?_⟩
    · rw [Idele.single_ne (mt Place.fin.inj hv2.symm)]; exact (localUnitTwo P).one_mem
    · rw [Idele.single_ne (mt Place.fin.inj hvp.symm)]; exact (localUnitP P).one_mem
  have hmem : Idele.single (.fin v) u ∈ ringOpenSubgroup P :=
    ringLocalBox_le_ringOpenSubgroup P hbox
  apply Subtype.ext
  change (toHecke P χ (Idele.single (.fin v) u) : ℂ) = 1
  rw [toHecke_coe_apply, (QuotientGroup.eq_one_iff _).mpr hmem, map_one, Units.val_one]

theorem toHecke_unramified_of_mem_Sp (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    {q : ℕ} (hq : q ∈ Sp P.p) :
    (toHecke P χ).Unramified (splitPlace₁ P hq) ∧ (toHecke P χ).Unramified (splitPlace₂ P hq) := by
  constructor
  · refine toHecke_unramified_of_ne P χ ?_ ?_
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₁_resPrime, placeTwo_resPrime] at this
      exact hq.2.1 this
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₁_resPrime, placeP_resPrime] at this
      exact hq.2.2.1 this
  · refine toHecke_unramified_of_ne P χ ?_ ?_
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₂_resPrime, placeTwo_resPrime] at this
      exact hq.2.1 this
    · intro h
      have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
      rw [splitPlace₂_resPrime, placeP_resPrime] at this
      exact hq.2.2.1 this

theorem toHecke_euler_eq_one_iff (P : GoodPrime) (χ : RingClassGroup P →* ℂˣ)
    {q : ℕ} (hq : q ∈ Sp P.p) :
    ((toHecke P χ).euler (splitPlace₁ P hq) = 1 ↔ χ (classOfPlace P (splitPlace₁ P hq)) = 1) ∧
    ((toHecke P χ).euler (splitPlace₂ P hq) = 1 ↔ χ (classOfPlace P (splitPlace₁ P hq)) = 1) := by
  obtain ⟨hu₁, hu₂⟩ := toHecke_unramified_of_mem_Sp P χ hq
  have h1 : (toHecke P χ).euler (splitPlace₁ P hq) = 1 ↔
      χ (classOfPlace P (splitPlace₁ P hq)) = 1 := by
    rw [hu₁.euler_eq, CFT.Hecke.component_apply, ← Subtype.coe_inj, toHecke_coe_apply]
    change (χ (classOfPlace P (splitPlace₁ P hq)) : ℂ) = 1 ↔ _
    rw [← Units.val_one, Units.ext_iff]
  have h2 : (toHecke P χ).euler (splitPlace₂ P hq) = 1 ↔
      χ (classOfPlace P (splitPlace₂ P hq)) = 1 := by
    rw [hu₂.euler_eq, CFT.Hecke.component_apply, ← Subtype.coe_inj, toHecke_coe_apply]
    change (χ (classOfPlace P (splitPlace₂ P hq)) : ℂ) = 1 ↔ _
    rw [← Units.val_one, Units.ext_iff]
  have hinv : classOfPlace P (splitPlace₂ P hq) = (classOfPlace P (splitPlace₁ P hq))⁻¹ :=
    eq_inv_of_mul_eq_one_right (splitPlace_mul_eq_one P hq)
  refine ⟨h1, ?_⟩
  rw [h2, hinv, map_inv, inv_eq_one]

/-! ### Norm extraction to `Erdos1081.IsSumOfTwoSquarefull` -/

private lemma p_dvd_im_of_pow_sub_one_mem_span_p {P : GoodPrime} {a b : ℤ}
    (ha : ¬ (P.p : ℤ) ∣ a)
    (hmem : ((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) - 1 ∈
      Ideal.span {(P.p : 𝓞 (QuadField P))}) :
    (P.p : ℤ) ∣ b := by
  have hp2 : 2 ≤ P.p - 1 := by have := P.ge11; omega
  have hbin : ((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) =
      (a : 𝓞 (QuadField P)) ^ (P.p - 1) +
        ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
          (b : 𝓞 (QuadField P)) * sqPO P +
        ∑ k ∈ Finset.Ico 2 P.p,
          ((b : 𝓞 (QuadField P)) * sqPO P) ^ k * (a : 𝓞 (QuadField P)) ^ (P.p - 1 - k) *
            ((P.p - 1).choose k : 𝓞 (QuadField P)) := by
    rw [add_comm, add_pow]
    have hsplit : Finset.range (P.p - 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 P.p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      have := P.ge11; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right, show P.p - 1 - 1 = P.p - 2 by omega]
    ring
  have htail_mem : ∑ k ∈ Finset.Ico 2 P.p,
      ((b : 𝓞 (QuadField P)) * sqPO P) ^ k * (a : 𝓞 (QuadField P)) ^ (P.p - 1 - k) *
        ((P.p - 1).choose k : 𝓞 (QuadField P)) ∈ Ideal.span {(P.p : 𝓞 (QuadField P))} := by
    refine (Ideal.span {(P.p : 𝓞 (QuadField P))}).sum_mem fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk2 : k = 2 + (k - 2) := by omega
    rw [mul_pow, hk2, pow_add (sqPO P) 2 (k - 2), sqPO_sq]
    rw [Ideal.mem_span_singleton]
    refine ⟨-((b : 𝓞 (QuadField P)) ^ (2 + (k - 2)) * sqPO P ^ (k - 2) *
      (a : 𝓞 (QuadField P)) ^ (P.p - 1 - (2 + (k - 2))) *
      ((P.p - 1).choose (2 + (k - 2)) : 𝓞 (QuadField P))), ?_⟩
    ring
  have hlead_mem : ((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
      ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
        (b : 𝓞 (QuadField P)) * sqPO P ∈ Ideal.span {(P.p : 𝓞 (QuadField P))} := by
    have hsub := (Ideal.span {(P.p : 𝓞 (QuadField P))}).sub_mem hmem htail_mem
    have heq : (((a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P) ^ (P.p - 1) - 1) -
        ∑ k ∈ Finset.Ico 2 P.p,
          ((b : 𝓞 (QuadField P)) * sqPO P) ^ k * (a : 𝓞 (QuadField P)) ^ (P.p - 1 - k) *
            ((P.p - 1).choose k : 𝓞 (QuadField P)) =
        ((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
        ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
          (b : 𝓞 (QuadField P)) * sqPO P := by
      rw [hbin]; ring
    rwa [heq] at hsub
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hlead_mem
  obtain ⟨m', n', rfl⟩ := mem_ringOfIntegers_iff w
  have hwK := congrArg (algebraMap (𝓞 (QuadField P)) (QuadField P)) hw
  have him_lhs : imQ (algebraMap (𝓞 (QuadField P)) (QuadField P)
      (((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
        ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
          (b : 𝓞 (QuadField P)) * sqPO P)) =
      ((P.p - 1 : ℕ) : ℚ) * (a : ℚ) ^ (P.p - 2) * (b : ℚ) := by
    have hcast : algebraMap (𝓞 (QuadField P)) (QuadField P)
        (((a : 𝓞 (QuadField P)) ^ (P.p - 1) - 1) +
          ((P.p - 1 : ℕ) : 𝓞 (QuadField P)) * (a : 𝓞 (QuadField P)) ^ (P.p - 2) *
            (b : 𝓞 (QuadField P)) * sqPO P) =
        (((a : ℚ) ^ (P.p - 1) - 1 : ℚ) : QuadField P) +
          ((((P.p - 1 : ℕ) : ℚ) * (a : ℚ) ^ (P.p - 2) * (b : ℚ) : ℚ) : QuadField P) * sqP P := by
      simp [coe_sqPO]
    rw [hcast, imQ_add_mul_sqP]
  have him_rhs : imQ (algebraMap (𝓞 (QuadField P)) (QuadField P)
      ((P.p : 𝓞 (QuadField P)) * ((m' : 𝓞 (QuadField P)) + (n' : 𝓞 (QuadField P)) * omegaO P))) =
      (P.p : ℚ) * ((n' : ℚ) / 2) := by
    have hcast : algebraMap (𝓞 (QuadField P)) (QuadField P)
        ((P.p : 𝓞 (QuadField P)) * ((m' : 𝓞 (QuadField P)) + (n' : 𝓞 (QuadField P)) * omegaO P)) =
        (((P.p : ℚ) * ((m' : ℚ) + (n' : ℚ) / 2) : ℚ) : QuadField P) +
          (((P.p : ℚ) * ((n' : ℚ) / 2) : ℚ) : QuadField P) * sqP P := by
      simp [coe_omegaO, omegaK]; ring
    rw [hcast, imQ_add_mul_sqP]
  have him_eq : ((P.p - 1 : ℕ) : ℚ) * (a : ℚ) ^ (P.p - 2) * (b : ℚ) =
      (P.p : ℚ) * ((n' : ℚ) / 2) := by
    rw [← him_lhs, ← him_rhs, hwK]
  have hint_eq : (2 : ℤ) * ((P.p - 1 : ℕ) : ℤ) * a ^ (P.p - 2) * b = (P.p : ℤ) * n' := by
    have hq : (((2 : ℤ) * ((P.p - 1 : ℕ) : ℤ) * a ^ (P.p - 2) * b : ℤ) : ℚ) =
        (((P.p : ℤ) * n' : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  have hdvd : (P.p : ℤ) ∣ (2 : ℤ) * ((P.p - 1 : ℕ) : ℤ) * a ^ (P.p - 2) * b :=
    ⟨n', hint_eq⟩
  have hp_int : Prime (P.p : ℤ) := Nat.prime_iff_prime_int.mp P.prime
  have hnd2 : ¬ (P.p : ℤ) ∣ 2 := by
    intro h
    have : P.p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) this
    have := P.ge11; omega
  have hndpm1 : ¬ (P.p : ℤ) ∣ ((P.p - 1 : ℕ) : ℤ) := by
    intro h
    have hnat : P.p ∣ P.p - 1 := by exact_mod_cast h
    have := Nat.le_of_dvd (by have := P.ge11; omega) hnat
    omega
  have hnda : ¬ (P.p : ℤ) ∣ a ^ (P.p - 2) := fun h => ha (hp_int.dvd_of_dvd_pow h)
  rcases hp_int.dvd_or_dvd hdvd with h1 | hb
  · exfalso
    rcases hp_int.dvd_or_dvd h1 with h2 | h3
    · rcases hp_int.dvd_or_dvd h2 with h4 | h5
      · exact hnd2 h4
      · exact hndpm1 h5
    · exact hnda h3
  · exact hb

private lemma squarefree_prod_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    Squarefree (∏ q ∈ T, q) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq : q.Prime := hT q (Finset.mem_insert_self q s)
    have hs : Squarefree (∏ r ∈ s, r) := ih fun r hr => hT r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp : r.Prime := hT r (Finset.mem_insert_of_mem hr)
      have hne : q ≠ r := fun h => hqs (h ▸ hr)
      exact (hq.coprime_iff_not_dvd).mpr fun hd =>
        hne (((Nat.dvd_prime hrp).mp hd).resolve_left hq.ne_one)
    exact (Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, hs⟩

theorem isSumOfTwoSquarefull_of_sign_prod_eq_one (P : GoodPrime)
    (T : Finset ℕ) (hTne : T.Nonempty) (hT : ∀ q ∈ T, q ∈ Sp P.p)
    (ε : T → ℤ) (hε : ∀ q, ε q = 1 ∨ ε q = -1)
    (hprod : ∏ q : T, (classOfPlace P (splitPlace₁ P (hT q.1 q.2))) ^ (ε q) = 1) :
    Erdos1081.IsSumOfTwoSquarefull (∏ q ∈ T, q) := by
  let w : T → FinPlace (QuadField P) := fun q =>
    if ε q = 1 then splitPlace₁ P (hT q.1 q.2) else splitPlace₂ P (hT q.1 q.2)
  have hw_absNorm : ∀ q : T, (w q).asIdeal.absNorm = q.1 := by
    intro q
    dsimp [w]
    split
    · exact splitPlace₁_absNorm P (hT q.1 q.2)
    · exact splitPlace₂_absNorm P (hT q.1 q.2)
  have hw_resPrime : ∀ q : T, (w q).resPrime.val = q.1 := by
    intro q
    dsimp [w]
    split
    · exact splitPlace₁_resPrime P (hT q.1 q.2)
    · exact splitPlace₂_resPrime P (hT q.1 q.2)
  have hw_inj : Function.Injective w := by
    intro q₁ q₂ h
    apply Subtype.ext
    have h1 := congrArg (fun v : FinPlace (QuadField P) => v.asIdeal.absNorm) h
    rwa [hw_absNorm, hw_absNorm] at h1
  have hw_class : ∀ q : T,
      classOfPlace P (w q) = (classOfPlace P (splitPlace₁ P (hT q.1 q.2))) ^ (ε q) := by
    intro q
    rcases hε q with h1 | hm1
    · simp [w, h1]
    · have hne : ε q ≠ 1 := by omega
      have h1 : w q = splitPlace₂ P (hT q.1 q.2) := by simp [w, hne]
      rw [h1, hm1, zpow_neg_one]
      have hinv : classOfPlace P (splitPlace₂ P (hT q.1 q.2)) =
          (classOfPlace P (splitPlace₁ P (hT q.1 q.2)))⁻¹ :=
        eq_inv_of_mul_eq_one_right (splitPlace_mul_eq_one P (hT q.1 q.2))
      exact hinv
  set x : Idele (QuadField P) := ∏ q : T, Idele.single (.fin (w q)) (w q).uniformizer
  have hx_mem : x ∈ ringOpenSubgroup P := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (ringOpenSubgroup P) x = 1
    rw [map_prod]
    have hcongr : (∏ q : T, QuotientGroup.mk' (ringOpenSubgroup P)
        (Idele.single (.fin (w q)) (w q).uniformizer)) =
        ∏ q : T, (classOfPlace P (splitPlace₁ P (hT q.1 q.2))) ^ (ε q) :=
      Finset.prod_congr rfl fun q _ => hw_class q
    rw [hcongr, hprod]
  rw [ringOpenSubgroup] at hx_mem
  obtain ⟨_, ⟨α, rfl⟩, u, hu, hαu⟩ := Subgroup.mem_sup.mp hx_mem
  -- Idele.diag α * u = x, so Idele.diag α = x * u⁻¹
  have hdiag_eq : Idele.diag α = x * u⁻¹ := eq_mul_inv_of_mul_eq hαu
  have hx_ord : ∀ v : FinPlace (QuadField P),
      v.ord (x (.fin v)) = if ∃ q : T, w q = v then 1 else 0 := by
    intro v
    have hx_eval : x (.fin v) = ∏ q : T, Idele.single (.fin (w q)) (w q).uniformizer (.fin v) :=
      Idele.prod_apply Finset.univ _ (.fin v)
    rw [hx_eval]
    by_cases hv : ∃ q : T, w q = v
    · obtain ⟨q₀, hq₀⟩ := hv
      rw [ite_eq_left ⟨q₀, hq₀⟩]
      rw [Finset.prod_eq_single q₀]
      · subst hq₀; simp
      · intro q _ hne
        exact Idele.single_ne (fun h => hne (hw_inj (hq₀.trans (Place.fin.inj h)).symm)) _
      · intro h; exact (h (Finset.mem_univ q₀)).elim
    · rw [ite_eq_right hv]
      rw [Finset.prod_eq_one]
      · simp
      · intro q _
        exact Idele.single_ne (fun h => hv ⟨q, (Place.fin.inj h).symm⟩) _
  have hα_ord : ∀ v : FinPlace (QuadField P),
      v.ord (Idele.diag α (.fin v)) = if ∃ q : T, w q = v then 1 else 0 := by
    intro v
    rw [hdiag_eq, show (x * u⁻¹) (.fin v) = x (.fin v) * (u (.fin v))⁻¹ from rfl,
      FinPlace.ord_mul, FinPlace.ord_inv,
      Idele.mem_subgroup_ord.mpr (Idele.mem_level.mp hu.1 (.fin v) (by simp)),
      neg_zero, add_zero, hx_ord]
  -- α is integral
  have hα_int : IsIntegral ℤ (α : QuadField P) := by
    have h := (FinPlace.isIntegral_iff (K := QuadField P) (α : QuadField P)).mpr fun v => by
      have hnn : 0 ≤ v.ord (Idele.diag α (.fin v)) := by
        rw [hα_ord]; split <;> omega
      have hv := (v.ord_nonneg_iff (Idele.diag α (.fin v))).mp hnn
      simpa [Idele.diag_apply_val, Place.norm_algebraMap] using hv
    convert h
    exact Algebra.algebra_ext _ _ fun n => by simp
  set αO : 𝓞 (QuadField P) := ⟨(α : QuadField P), hα_int⟩
  -- Ideal.span {αO} = ∏ q : T, (w q).asIdeal
  have hspan_eq : Ideal.span {αO} = ∏ q : T, (w q).asIdeal := by
    have hprod_ne_bot : ∀ S : Finset T, (∏ q ∈ S, (w q).asIdeal) ≠ ⊥ := by
      intro S
      change (∏ q ∈ S, (w q).asIdeal) ≠ 0
      rw [Finset.prod_ne_zero_iff]
      exact fun q _ => (w q).ne_bot
    have hfrac : (Ideal.span {αO} : FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
        ((∏ q : T, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
          FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) := by
      have hU : Units.mk0 (Ideal.span {αO} : FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P))
          (FractionalIdeal.coeIdeal_ne_zero.mpr (by
            intro h
            have hmem : αO ∈ Ideal.span {αO} := Ideal.subset_span (Set.mem_singleton _)
            rw [h, Ideal.mem_bot] at hmem
            exact α.ne_zero (congrArg Subtype.val hmem))) =
          Units.mk0 ((∏ q : T, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
            FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P))
          (FractionalIdeal.coeIdeal_ne_zero.mpr (hprod_ne_bot Finset.univ)) := by
        apply Idele.ideal_ext
        intro (v : FinPlace (QuadField P))
        have hlhs : FractionalIdeal.count (QuadField P) v
            (Ideal.span {αO} : FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
            v.ord (Idele.diag α (.fin v)) := by
          rw [← Idele.count_ideal, Idele.ideal_diag, coe_toPrincipalIdeal,
            FractionalIdeal.coeIdeal_span_singleton]
          rfl
        have hrhs : FractionalIdeal.count (QuadField P) v
            ((∏ q : T, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
              FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
            if ∃ q : T, w q = v then 1 else 0 := by
          have hgen : ∀ S : Finset T,
              FractionalIdeal.count (QuadField P) v
                ((∏ q ∈ S, (w q).asIdeal : Ideal (𝓞 (QuadField P))) :
                  FractionalIdeal (𝓞 (QuadField P))⁰ (QuadField P)) =
                if ∃ q ∈ S, w q = v then 1 else 0 := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              simp [FractionalIdeal.count_one]
            | @insert q S hqS ih =>
              rw [Finset.prod_insert hqS, FractionalIdeal.coeIdeal_mul,
                FractionalIdeal.count_mul _ _ (FractionalIdeal.coeIdeal_ne_zero.mpr (w q).ne_bot)
                  (FractionalIdeal.coeIdeal_ne_zero.mpr (hprod_ne_bot S)),
                FractionalIdeal.count_maximal, ih]
              by_cases hqv : w q = v
              · have hnot : ¬ ∃ r ∈ S, w r = v := by
                  rintro ⟨r, hrS, hrv⟩
                  exact hqS (hw_inj (hqv.trans hrv.symm) ▸ hrS)
                simp [hqv, hnot]
              · simp [hqv]
          simpa using hgen Finset.univ
        simp only [Units.val_mk0, hlhs, hrhs, hα_ord]
      exact congrArg Units.val hU
    exact FractionalIdeal.coeIdeal_injective hfrac
  have habsNorm_eq : (Algebra.norm ℤ αO).natAbs = ∏ q ∈ T, q := by
    rw [← Ideal.absNorm_span_singleton, hspan_eq, map_prod]
    simp_rw [hw_absNorm]
    exact Finset.prod_coe_sort T (fun q => q)
  have hnorm_nonneg : 0 ≤ Algebra.norm ℤ αO := by
    have hq : (0 : ℚ) ≤ (Algebra.norm ℤ αO : ℚ) := by
      rw [algebraNorm_int]
      have hp : (0 : ℚ) ≤ (P.p : ℚ) := Nat.cast_nonneg _
      positivity
    exact_mod_cast hq
  have hnorm_eq : Algebra.norm ℤ αO = ((∏ q ∈ T, q : ℕ) : ℤ) := by
    rw [← habsNorm_eq, Int.natAbs_of_nonneg hnorm_nonneg]
  -- Check α at placeTwo P: α ∈ ℤ[√(-p)]
  have hw_ne2 : ∀ q : T, w q ≠ placeTwo P := by
    intro q h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [hw_resPrime, placeTwo_resPrime] at this
    exact (hT q.1 q.2).2.1 this
  have hw_nep : ∀ q : T, w q ≠ placeP P := by
    intro q h
    have := congrArg (fun v : FinPlace (QuadField P) => v.resPrime.val) h
    rw [hw_resPrime, placeP_resPrime] at this
    exact (hT q.1 q.2).2.2.1 this
  have hx2 : x (.fin (placeTwo P)) = 1 := by
    rw [Idele.prod_apply]
    exact Finset.prod_eq_one fun q _ => Idele.single_ne (mt Place.fin.inj (hw_ne2 q).symm) _
  have hxp : x (.fin (placeP P)) = 1 := by
    rw [Idele.prod_apply]
    exact Finset.prod_eq_one fun q _ => Idele.single_ne (mt Place.fin.inj (hw_nep q).symm) _
  have hα_u2 : Idele.diag α (.fin (placeTwo P)) ∈ localUnitTwo P := by
    rw [hdiag_eq, show (x * u⁻¹) (.fin (placeTwo P)) = x (.fin (placeTwo P)) * (u (.fin (placeTwo P)))⁻¹ from rfl,
      hx2, one_mul]
    exact (localUnitTwo P).inv_mem hu.2.1
  have hα_up : Idele.diag α (.fin (placeP P)) ∈ localUnitP P := by
    rw [hdiag_eq, show (x * u⁻¹) (.fin (placeP P)) = x (.fin (placeP P)) * (u (.fin (placeP P)))⁻¹ from rfl,
      hxp, one_mul]
    exact (localUnitP P).inv_mem hu.2.2
  -- Extract a, b : ℤ with αO = a + b * sqPO P
  obtain ⟨m, n, hα_mn⟩ := mem_ringOfIntegers_iff αO
  have hα_sub2 : αO - 1 ∈ (placeTwo P).asIdeal := by
    rw [← (placeTwo P).abv_lt_one_iff]
    have h2 := hα_u2.2
    rw [Idele.diag_apply_val] at h2
    have hcast : algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion (α : QuadField P) - 1 =
        algebraMap (QuadField P) (Place.fin (placeTwo P)).Completion ((αO - 1 : 𝓞 (QuadField P)) : QuadField P) := by
      have hsub : ((αO - 1 : 𝓞 (QuadField P)) : QuadField P) = (α : QuadField P) - 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one]; rfl
      rw [hsub, map_sub, map_one]
    rw [hcast, Place.norm_algebraMap] at h2
    exact h2
  have hn_even : (2 : ℤ) ∣ n := by
    have h1 : ((m - 1 : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P ∈
        Ideal.span {(2 : 𝓞 (QuadField P))} := by
      have heq : ((m - 1 : ℤ) : 𝓞 (QuadField P)) + (n : 𝓞 (QuadField P)) * omegaO P = αO - 1 := by
        rw [hα_mn]; push_cast; ring
      rw [heq]; exact hα_sub2
    exact ((mem_span_two_iff (P := P) (m - 1) n).mp h1).2
  obtain ⟨b, hb⟩ := hn_even
  set a : ℤ := m + b
  have hα_ab : αO = (a : 𝓞 (QuadField P)) + (b : 𝓞 (QuadField P)) * sqPO P := by
    rw [hα_mn, hb]
    have h2om := two_mul_omegaO P
    dsimp [a]
    push_cast
    linear_combination (b : 𝓞 (QuadField P)) * h2om
  -- Check ¬ p ∣ a and p ∣ b from hα_up
  have ha_nd : ¬ (P.p : ℤ) ∣ a := by
    intro hpa
    have hmem_p : αO ∈ (placeP P).asIdeal := by
      rw [hα_ab, placeP_asIdeal]
      obtain ⟨t, ht⟩ := hpa
      rw [ht]
      have hp_mem : (P.p : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by
        have hsq : -(P.p : 𝓞 (QuadField P)) = sqPO P * sqPO P := by rw [← sq, sqPO_sq]
        exact Ideal.mem_span_singleton.mpr ⟨-sqPO P, by linear_combination -hsq⟩
      have h1 : (((P.p : ℤ) * t : ℤ) : 𝓞 (QuadField P)) ∈ Ideal.span {sqPO P} := by
        push_cast; exact (Ideal.span {sqPO P}).mul_mem_right _ hp_mem
      have h2 : (b : 𝓞 (QuadField P)) * sqPO P ∈ Ideal.span {sqPO P} :=
        (Ideal.span {sqPO P}).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
      exact (Ideal.span {sqPO P}).add_mem h1 h2
    have h1 := (Place.mem_subgroup_fin _ _).mp hα_up.1
    rw [Idele.diag_apply_val, Place.norm_algebraMap] at h1
    exact ((placeP P).abv_eq_one_iff αO).mp h1 hmem_p
  have hpow_mem_p : αO ^ (P.p - 1) - 1 ∈ Ideal.span {(P.p : 𝓞 (QuadField P))} := by
    rw [← placeP_asIdeal_sq, (placeP P).mem_pow_iff]
    have hp_le := hα_up.2
    rw [Idele.diag_apply_val, norm_p_placeP] at hp_le
    have hcast : (algebraMap (QuadField P) (Place.fin (placeP P)).Completion (α : QuadField P)) ^ (P.p - 1) - 1 =
        algebraMap (QuadField P) (Place.fin (placeP P)).Completion
          ((αO ^ (P.p - 1) - 1 : 𝓞 (QuadField P)) : QuadField P) := by
      have hsub : ((αO ^ (P.p - 1) - 1 : 𝓞 (QuadField P)) : QuadField P) =
          (α : QuadField P) ^ (P.p - 1) - 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow, map_one]; rfl
      rw [hsub, map_sub, map_pow, map_one]
    rw [hcast, Place.norm_algebraMap] at hp_le
    have hstep : (placeP P).step ^ (-(2 : ℤ)) = (P.p : ℝ)⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((placeP P).e : ℤ) from by rw [placeP_e]; rfl,
        zpow_natCast, (placeP P).step_pow_e, placeP_resPrime]
    simpa [hstep] using hp_le
  have hb_dvd : (P.p : ℤ) ∣ b :=
    p_dvd_im_of_pow_sub_one_mem_span_p ha_nd (hα_ab ▸ hpow_mem_p)
  obtain ⟨y, hy⟩ := hb_dvd
  -- Compute norm: ∏ q ∈ T, q = a^2 + p^3 * y^2
  have hnorm_ab : Algebra.norm ℤ αO = a ^ 2 + (P.p : ℤ) ^ 3 * y ^ 2 := by
    have hq : (Algebra.norm ℤ αO : ℚ) = ((a ^ 2 + (P.p : ℤ) ^ 3 * y ^ 2 : ℤ) : ℚ) := by
      rw [algebraNorm_int]
      have hαK : (αO : QuadField P) = ((a : ℚ) : QuadField P) + ((b : ℚ) : QuadField P) * sqP P := by
        have := congrArg (algebraMap (𝓞 (QuadField P)) (QuadField P)) hα_ab
        simpa [coe_sqPO] using this
      rw [hαK, reQ_add_mul_sqP, imQ_add_mul_sqP, hy]
      push_cast; ring
    exact_mod_cast hq
  have heq_n : ((∏ q ∈ T, q : ℕ) : ℤ) = a ^ 2 + (P.p : ℤ) ^ 3 * y ^ 2 :=
    hnorm_eq.symm.trans hnorm_ab
  -- Verify Erdos1081.isSumOfTwoSquarefull_of_sq_add_cube_sq hypotheses
  have hn1 : 1 < ∏ q ∈ T, q := by
    obtain ⟨q₀, hq₀⟩ := hTne
    rw [← Finset.mul_prod_erase T _ hq₀]
    have hq0_gt : 1 < q₀ := (hT q₀ hq₀).1.one_lt
    have hrest_pos : 1 ≤ ∏ q ∈ T.erase q₀, q :=
      Finset.one_le_prod fun q hq => (hT q (Finset.mem_of_mem_erase hq)).1.one_le
    nlinarith
  have hsqf : Squarefree (∏ q ∈ T, q) :=
    squarefree_prod_primes T fun q hq => (hT q hq).1
  have hpnd : ¬ P.p ∣ ∏ q ∈ T, q := by
    intro hd
    rw [Prime.dvd_finsetProd_iff (Nat.prime_iff.mp P.prime)] at hd
    obtain ⟨q, hqT, hqp⟩ := hd
    have hqp_eq : P.p = q := ((Nat.dvd_prime (hT q hqT).1).mp hqp).resolve_left P.prime.ne_one
    exact (hT q hqT).2.2.1 hqp_eq.symm
  exact Erdos1081.isSumOfTwoSquarefull_of_sq_add_cube_sq P.pos hn1 hsqf hpnd heq_n

end JSP000898
