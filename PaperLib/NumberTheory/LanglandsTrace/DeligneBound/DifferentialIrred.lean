module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.FrobeniusDescent

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal

/-!
# Residue Reduction, Cramer Pivoting, and Eisenstein Differential Irreducibility

This module completes the differential irreducibility proof for Dwork's overconvergent
connection `D + G` on `(OverconvergentField p)^n`:

1. **Residue field and valuation reduction**:
   Constructs the polynomial reduction homomorphism `Dwork.redPoly` on the Tate unit ball
   `Dwork.tateUnitBall p r_b` with values in
   `Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))`, and its multiplicative extension
   `Dwork.redFrac` from the valuation subring `Dwork.tateFracValSubring p r_b` of
   `FractionRing (TateDisk p r_b)` to
   `FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))`.
2. **Eisenstein irreducibility and companion matrix**:
   Proves `Dwork.irreducible_X_pow_sub_C_X` (`Y^n - X` irreducible over `Frac(k[X])` for `n ≥ 2`)
   and `Dwork.not_exists_proper_invariant_companion` (`G_0 + ū E_{0, n-1}` has no proper nontrivial
   invariant subspace).
3. **Cramer reduction and main theorems**:
   Reduces any proper nontrivial invariant subspace over `FractionRing (TateDisk p r_b)` via a
   maximal-norm `d × d` minor and Cramer's rule to a proper `companionMat`-invariant subspace,
   yielding `Dwork.isDiffIrreducible_of_dwork_data` and `Dwork.isDiffSemisimple_of_dwork_data`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators Matrix Polynomial

/-! ### Part 1: Residue Field `k`, `redPoly`, and Valuation Reduction `redFrac` -/

section ResidueReduction

/-- Unit ball subring `{ f : TateDisk p r | ‖f‖ ≤ 1 }`. -/
def tateUnitBall (p : ℕ) [Fact p.Prime] (r : PosReal) : Subring (TateDisk p r) where
  carrier := { f : TateDisk p r | ‖f‖ ≤ 1 }
  mul_mem' ha hb := by
    change ‖_ * _‖ ≤ 1; rw [TateDisk.norm_mul_eq]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (by simpa using ha)
  one_mem' := by change ‖(1 : TateDisk p r)‖ ≤ 1; rw [norm_one]
  add_mem' ha hb := by
    change ‖_ + _‖ ≤ 1; exact (TateDisk.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by change ‖(0 : TateDisk p r)‖ ≤ 1; simp
  neg_mem' ha := by change ‖-_‖ ≤ 1; rwa [norm_neg]

@[simp]
lemma mem_tateUnitBall {p : ℕ} [Fact p.Prime] {r : PosReal} {f : TateDisk p r} :
    f ∈ tateUnitBall p r ↔ ‖f‖ ≤ 1 := Iff.rfl

/-- Reduction ring homomorphism
`{ f : TateDisk p r_b | ‖f‖ ≤ 1 } →+* Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))`
sending `α • T ↦ X` when `‖α‖ * r_b = 1`. -/
def redPoly {p : ℕ} [Fact p.Prime] {r_b : PosReal} (α : ℂ_[p]) (hα : ‖α‖ * r_b.val = 1) :
    tateUnitBall p r_b →+* Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)) :=
  have hαinv : ‖α⁻¹‖ = r_b.val := by
    rw [norm_inv]; exact inv_eq_of_mul_eq_one_right hα
  have hcoeff_le : ∀ (f : tateUnitBall p r_b) (k : ℕ),
      f.val.coeff k * α⁻¹ ^ k ∈ PadicComplexInt p := fun f k => by
    rw [PadicComplexInt.mem_iff_norm_le_one, norm_mul, norm_pow, hαinv]
    exact (TateDisk.term_le_norm f.val k).trans f.property
  let coeffFn : tateUnitBall p r_b → ℕ → IsLocalRing.ResidueField (PadicComplexInt p) :=
    fun f k => IsLocalRing.residue (PadicComplexInt p) ⟨f.val.coeff k * α⁻¹ ^ k, hcoeff_le f k⟩
  have hsupp : ∀ f : tateUnitBall p r_b, (Function.support (coeffFn f)).Finite := fun f => by
    have hsub : Function.support (coeffFn f) ⊆ { k : ℕ | 1 ≤ ‖f.val.coeff k‖ * r_b.val ^ k } := by
      intro k hk
      rw [Function.mem_support] at hk
      have hge : ¬ ‖f.val.coeff k * α⁻¹ ^ k‖ < 1 := fun hlt =>
        hk ((IsLocalRing.residue_eq_zero_iff _).mpr
          (TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one.mpr hlt))
      rw [norm_mul, norm_pow, hαinv] at hge
      exact not_lt.mp hge
    exact (WeightedC0.finite_ge_of_tendsto_zero f.val.toWeighted zero_lt_one).subset hsub
  { toFun := fun f =>
      AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (coeffFn f) (hsupp f))
    map_one' := by
      ext k
      change coeffFn 1 k =
        (1 : Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))).coeff k
      simp only [coeffFn, Polynomial.coeff_one, OneMemClass.coe_one, TateDisk.coeff_one]
      split_ifs with h
      · subst h; simp only [pow_zero, mul_one]
        exact map_one (IsLocalRing.residue (PadicComplexInt p))
      · simp only [zero_mul]
        exact map_zero (IsLocalRing.residue (PadicComplexInt p))
    map_mul' := fun f g => by
      ext n
      rw [Polynomial.coeff_mul]
      change coeffFn (f * g) n = ∑ kl ∈ Finset.antidiagonal n, coeffFn f kl.1 * coeffFn g kl.2
      simp only [coeffFn, ← map_mul, ← map_sum]
      congr 1; apply Subtype.ext
      change (f.val * g.val).coeff n * α⁻¹ ^ n =
        (PadicComplexInt p).subtype (∑ kl ∈ Finset.antidiagonal n, _)
      rw [map_sum, TateDisk.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl => ?_
      change f.val.coeff kl.1 * g.val.coeff kl.2 * α⁻¹ ^ n =
        f.val.coeff kl.1 * α⁻¹ ^ kl.1 * (g.val.coeff kl.2 * α⁻¹ ^ kl.2)
      rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    map_zero' := by
      ext k
      change coeffFn 0 k = 0
      simp only [coeffFn, ZeroMemClass.coe_zero, TateDisk.coeff_zero, zero_mul]
      exact map_zero (IsLocalRing.residue (PadicComplexInt p))
    map_add' := fun f g => by
      ext k
      rw [Polynomial.coeff_add]
      change coeffFn (f + g) k = coeffFn f k + coeffFn g k
      simp only [coeffFn, ← map_add]
      congr 1; apply Subtype.ext
      simp [add_mul] }

@[simp]
lemma coeff_redPoly {p : ℕ} [Fact p.Prime] {r_b : PosReal} (α : ℂ_[p]) (hα : ‖α‖ * r_b.val = 1)
    (f : tateUnitBall p r_b) (k : ℕ) :
    (redPoly α hα f).coeff k =
      IsLocalRing.residue (PadicComplexInt p) ⟨f.val.coeff k * α⁻¹ ^ k, by
        have hαinv : ‖α⁻¹‖ = r_b.val := by rw [norm_inv]; exact inv_eq_of_mul_eq_one_right hα
        rw [PadicComplexInt.mem_iff_norm_le_one, norm_mul, norm_pow, hαinv]
        exact (TateDisk.term_le_norm f.val k).trans f.property⟩ := rfl

lemma redPoly_eq_zero_iff {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) (f : tateUnitBall p r_b) :
    redPoly α hα f = 0 ↔ ‖f.val‖ < 1 := by
  have hαinv : ‖α⁻¹‖ = r_b.val := by rw [norm_inv]; exact inv_eq_of_mul_eq_one_right hα
  constructor
  · intro h0
    by_cases hf0 : f.val = 0
    · rw [hf0, norm_zero]; exact zero_lt_one
    · obtain ⟨k, hk⟩ := TateDisk.exists_eq_norm hf0
      have hck : (redPoly α hα f).coeff k = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [coeff_redPoly, IsLocalRing.residue_eq_zero_iff,
        TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one] at hck
      rw [norm_mul, norm_pow, hαinv, hk] at hck
      exact hck
  · intro hlt
    ext k
    rw [coeff_redPoly, Polynomial.coeff_zero, IsLocalRing.residue_eq_zero_iff,
      TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one, norm_mul, norm_pow, hαinv]
    exact (TateDisk.term_le_norm f.val k).trans_lt hlt

lemma redPoly_alpha_T {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) :
    redPoly α hα ⟨α • TateDisk.T, by rw [mem_tateUnitBall, norm_smul, TateDisk.norm_T, hα]⟩ =
      Polynomial.X := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_mul] at hα; norm_num at hα
  ext k
  rw [coeff_redPoly, Polynomial.coeff_X]
  simp only [TateDisk.coeff_smul, TateDisk.coeff_T]
  by_cases h : k = 1
  · subst h
    have h1 : (⟨α * 1 * α⁻¹ ^ 1, by
        rw [PadicComplexInt.mem_iff_norm_le_one]; simp [hα0]⟩ : PadicComplexInt p) = 1 :=
      Subtype.ext (by simp [mul_inv_cancel₀ hα0])
    simp only [↓reduceIte, h1, map_one]
  · have h0 : (⟨α * 0 * α⁻¹ ^ k, by
        rw [PadicComplexInt.mem_iff_norm_le_one]; simp⟩ : PadicComplexInt p) = 0 :=
      Subtype.ext (by simp)
    simp only [h, ↓reduceIte, h0, map_zero]

lemma exists_scalar_norm_eq_one {p : ℕ} [Fact p.Prime] {r_b : PosReal}
    {α : ℂ_[p]} (hα : ‖α‖ * r_b.val = 1) {b : TateDisk p r_b} (hb : b ≠ 0) :
    ∃ c : ℂ_[p], c ≠ 0 ∧ ‖c • b‖ = 1 := by
  have hα0 : α ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_mul] at hα; norm_num at hα
  obtain ⟨k, hk⟩ := TateDisk.exists_eq_norm hb
  have hbk : b.coeff k ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_mul] at hk; exact (norm_pos_iff.mpr hb).ne' hk.symm
  let c : ℂ_[p] := (b.coeff k)⁻¹ * α ^ k
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero hbk) (pow_ne_zero k hα0)
  have hc_norm : ‖c‖ * ‖b‖ = 1 := by
    rw [← hk, norm_mul, norm_inv, norm_pow]
    have hmul : (‖b.coeff k‖⁻¹ * ‖α‖ ^ k) * (‖b.coeff k‖ * r_b.val ^ k) =
        (‖b.coeff k‖⁻¹ * ‖b.coeff k‖) * (‖α‖ * r_b.val) ^ k := by rw [mul_pow]; ring
    rw [hmul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hbk), hα, one_pow, mul_one]
  exact ⟨c, hc0, by rw [norm_smul, hc_norm]⟩

/-- Multiplicative valuation subring `{ a / b ∈ Frac(TateDisk p r) | ‖a‖ ≤ ‖b‖ }`. -/
def tateFracValSubring (p : ℕ) [Fact p.Prime] (r : PosReal) :
    Subring (FractionRing (TateDisk p r)) where
  carrier := { x | ∃ a b : TateDisk p r, b ≠ 0 ∧
    x = algebraMap (TateDisk p r) _ a / algebraMap (TateDisk p r) _ b ∧ ‖a‖ ≤ ‖b‖ }
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl, h₁⟩ ⟨a₂, b₂, hb₂, rfl, h₂⟩
    refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
    · simp only [map_mul]; ring
    · rw [TateDisk.norm_mul_eq, TateDisk.norm_mul_eq]
      exact mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)
  one_mem' := ⟨1, 1, one_ne_zero, by simp, le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, hb₁, rfl, h₁⟩ ⟨a₂, b₂, hb₂, rfl, h₂⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
    · have hb₁F : algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) b₁ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₁
      have hb₂F : algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) b₂ ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₂
      simp only [map_add, map_mul]; field_simp
    · refine (TateDisk.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [TateDisk.norm_mul_eq, TateDisk.norm_mul_eq]
        exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
      · rw [TateDisk.norm_mul_eq, TateDisk.norm_mul_eq, mul_comm ‖b₁‖ ‖b₂‖]
        exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
  zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl, hle⟩
    exact ⟨-a, b, hb, by simp [neg_div], by simpa using hle⟩

lemma mem_tateFracValSubring_div_iff {p : ℕ} [Fact p.Prime] {r : PosReal}
    {a b : TateDisk p r} (hb : b ≠ 0) :
    algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) a /
        algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) b ∈ tateFracValSubring p r ↔
      ‖a‖ ≤ ‖b‖ := by
  refine ⟨?_, fun h => ⟨a, b, hb, rfl, h⟩⟩
  rintro ⟨a', b', hb', heq, hle⟩
  have hbF : algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
  have hb'F : algebraMap (TateDisk p r) (FractionRing (TateDisk p r)) b' ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb'
  have hmul : a * b' = a' * b := by
    apply IsFractionRing.injective (TateDisk p r) (FractionRing (TateDisk p r))
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hbF hb'F).mp heq
  have hn : ‖a‖ * ‖b'‖ = ‖a'‖ * ‖b‖ := by
    rw [← TateDisk.norm_mul_eq, ← TateDisk.norm_mul_eq, hmul]
  have hle' : ‖a‖ * ‖b'‖ ≤ ‖b‖ * ‖b'‖ := by
    rw [hn, mul_comm ‖b‖ ‖b'‖]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  exact le_of_mul_le_mul_right hle' (norm_pos_iff.mpr hb')

private lemma redFrac_wellDef {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) {a₁ b₁ a₂ b₂ : TateDisk p r_b} {c₁ c₂ : ℂ_[p]}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) a₁ /
        algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b₁ =
      algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) a₂ /
        algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b₂)
    (ha₁ : ‖c₁ • a₁‖ ≤ 1) (hb₁n : ‖c₁ • b₁‖ = 1)
    (ha₂ : ‖c₂ • a₂‖ ≤ 1) (hb₂n : ‖c₂ • b₂‖ = 1) :
    algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c₁ • a₁, ha₁⟩) /
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c₁ • b₁, hb₁n.le⟩) =
    algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c₂ • a₂, ha₂⟩) /
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c₂ • b₂, hb₂n.le⟩) := by
  have hb₁F : algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₁
  have hb₂F : algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₂
  have hcross : a₁ * b₂ = a₂ * b₁ := by
    apply IsFractionRing.injective (TateDisk p r_b) (FractionRing (TateDisk p r_b))
    rw [map_mul, map_mul]; exact (div_eq_div_iff hb₁F hb₂F).mp heq
  have hunit_eq : (⟨c₁ • a₁, ha₁⟩ : tateUnitBall p r_b) * ⟨c₂ • b₂, hb₂n.le⟩ =
      ⟨c₂ • a₂, ha₂⟩ * ⟨c₁ • b₁, hb₁n.le⟩ := by
    apply Subtype.ext
    change (c₁ • a₁) * (c₂ • b₂) = (c₂ • a₂) * (c₁ • b₁)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hcross, mul_comm c₁ c₂]
  have hpoly := congr_arg (redPoly α hα) hunit_eq
  rw [map_mul, map_mul] at hpoly
  have hd₁ : algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
      (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
      (redPoly α hα ⟨c₁ • b₁, hb₁n.le⟩) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
    rw [ne_eq, redPoly_eq_zero_iff]; linarith
  have hd₂ : algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
      (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
      (redPoly α hα ⟨c₂ • b₂, hb₂n.le⟩) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ?_
    rw [ne_eq, redPoly_eq_zero_iff]; linarith
  rw [div_eq_div_iff hd₁ hd₂,
    ← (algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
      (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))).map_mul,
    ← (algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
      (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))).map_mul, hpoly]

/-- Underlying function of `redFrac` on `tateFracValSubring p r_b`. -/
def redFracFun {p : ℕ} [Fact p.Prime] {r_b : PosReal} (α : ℂ_[p]) (hα : ‖α‖ * r_b.val = 1)
    (x : tateFracValSubring p r_b) :
    FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))) :=
  let a : TateDisk p r_b := x.property.choose
  let b : TateDisk p r_b := x.property.choose_spec.choose
  have hb : b ≠ 0 := x.property.choose_spec.choose_spec.1
  have hle : ‖a‖ ≤ ‖b‖ := x.property.choose_spec.choose_spec.2.2
  have hsc : ∃ c : ℂ_[p], c ≠ 0 ∧ ‖c • b‖ = 1 := exists_scalar_norm_eq_one hα hb
  let c : ℂ_[p] := hsc.choose
  have hcb : ‖c • b‖ = 1 := hsc.choose_spec.2
  have hca : ‖c • a‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg c)).trans (by rw [← norm_smul, hcb])
  algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
      (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
      (redPoly α hα ⟨c • a, hca⟩) /
    algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
      (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
      (redPoly α hα ⟨c • b, hcb.le⟩)

private lemma redFracFun_eq {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) (x : tateFracValSubring p r_b)
    {a b : TateDisk p r_b} (hb : b ≠ 0)
    (hx : x.val = algebraMap (TateDisk p r_b) _ a / algebraMap (TateDisk p r_b) _ b)
    {c : ℂ_[p]} (hca : ‖c • a‖ ≤ 1) (hcb : ‖c • b‖ = 1) :
    redFracFun α hα x =
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c • a, hca⟩) /
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c • b, hcb.le⟩) := by
  unfold redFracFun
  dsimp only
  have hsc := exists_scalar_norm_eq_one hα x.property.choose_spec.choose_spec.1
  have hcb₀ : ‖hsc.choose • x.property.choose_spec.choose‖ = 1 := hsc.choose_spec.2
  have hca₀ : ‖hsc.choose • x.property.choose‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left x.property.choose_spec.choose_spec.2.2 (norm_nonneg _)).trans
      (by rw [← norm_smul, hcb₀])
  exact redFrac_wellDef hα x.property.choose_spec.choose_spec.1 hb
    (x.property.choose_spec.choose_spec.2.1.symm.trans hx) hca₀ hcb₀ hca hcb

/-- Reduction ring homomorphism from the valuation subring `tateFracValSubring p r_b` to
`FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))`. -/
def redFrac {p : ℕ} [Fact p.Prime] {r_b : PosReal} (α : ℂ_[p]) (hα : ‖α‖ * r_b.val = 1) :
    tateFracValSubring p r_b →+*
      FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))) where
  toFun := redFracFun α hα
  map_one' := by
    rw [redFracFun_eq hα 1 (a := 1) (b := 1) one_ne_zero (by simp) (c := 1) (by simp) (by simp)]
    have h1 : (⟨(1 : ℂ_[p]) • (1 : TateDisk p r_b), by simp⟩ : tateUnitBall p r_b) = 1 :=
      Subtype.ext (one_smul _ _)
    rw [h1, map_one, map_one, div_one]
  map_zero' := by
    rw [redFracFun_eq hα 0 (a := 0) (b := 1) one_ne_zero (by simp) (c := 1) (by simp) (by simp)]
    have h0 : (⟨(1 : ℂ_[p]) • (0 : TateDisk p r_b), by simp⟩ : tateUnitBall p r_b) = 0 :=
      Subtype.ext (smul_zero _)
    rw [h0, map_zero, map_zero, zero_div]
  map_mul' := fun x y => by
    obtain ⟨a₁, b₁, hb₁, hx₁, hle₁⟩ := x.property
    obtain ⟨a₂, b₂, hb₂, hx₂, hle₂⟩ := y.property
    obtain ⟨c₁, _, hcb₁⟩ := exists_scalar_norm_eq_one hα hb₁
    obtain ⟨c₂, _, hcb₂⟩ := exists_scalar_norm_eq_one hα hb₂
    have hca₁ : ‖c₁ • a₁‖ ≤ 1 := by
      rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hle₁ (norm_nonneg _)).trans
        (by rw [← norm_smul, hcb₁])
    have hca₂ : ‖c₂ • a₂‖ ≤ 1 := by
      rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hle₂ (norm_nonneg _)).trans
        (by rw [← norm_smul, hcb₂])
    have hcb12 : ‖(c₁ * c₂) • (b₁ * b₂)‖ = 1 := by
      rw [← smul_mul_smul_comm, TateDisk.norm_mul_eq, hcb₁, hcb₂, mul_one]
    have hca12 : ‖(c₁ * c₂) • (a₁ * a₂)‖ ≤ 1 := by
      rw [← smul_mul_smul_comm, TateDisk.norm_mul_eq]
      exact (mul_le_mul_of_nonneg_left hca₂ (norm_nonneg _)).trans (by simpa using hca₁)
    rw [redFracFun_eq hα x hb₁ hx₁ hca₁ hcb₁, redFracFun_eq hα y hb₂ hx₂ hca₂ hcb₂,
      redFracFun_eq hα (x * y) (mul_ne_zero hb₁ hb₂)
        (by change x.val * y.val = _; rw [hx₁, hx₂, map_mul, map_mul]; ring) hca12 hcb12]
    have ha_eq : (⟨(c₁ * c₂) • (a₁ * a₂), hca12⟩ : tateUnitBall p r_b) =
        ⟨c₁ • a₁, hca₁⟩ * ⟨c₂ • a₂, hca₂⟩ := Subtype.ext (smul_mul_smul_comm _ _ _ _).symm
    have hb_eq : (⟨(c₁ * c₂) • (b₁ * b₂), hcb12.le⟩ : tateUnitBall p r_b) =
        ⟨c₁ • b₁, hcb₁.le⟩ * ⟨c₂ • b₂, hcb₂.le⟩ := Subtype.ext (smul_mul_smul_comm _ _ _ _).symm
    rw [ha_eq, hb_eq, map_mul, map_mul, map_mul, map_mul]; ring
  map_add' := fun x y => by
    obtain ⟨a₁, b₁, hb₁, hx₁, hle₁⟩ := x.property
    obtain ⟨a₂, b₂, hb₂, hx₂, hle₂⟩ := y.property
    obtain ⟨c₁, _, hcb₁⟩ := exists_scalar_norm_eq_one hα hb₁
    obtain ⟨c₂, _, hcb₂⟩ := exists_scalar_norm_eq_one hα hb₂
    have hca₁ : ‖c₁ • a₁‖ ≤ 1 := by
      rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hle₁ (norm_nonneg _)).trans
        (by rw [← norm_smul, hcb₁])
    have hca₂ : ‖c₂ • a₂‖ ≤ 1 := by
      rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hle₂ (norm_nonneg _)).trans
        (by rw [← norm_smul, hcb₂])
    have hcb12 : ‖(c₁ * c₂) • (b₁ * b₂)‖ = 1 := by
      rw [← smul_mul_smul_comm, TateDisk.norm_mul_eq, hcb₁, hcb₂, mul_one]
    have hca12 : ‖(c₁ * c₂) • (a₁ * b₂ + a₂ * b₁)‖ ≤ 1 := by
      rw [smul_add, ← smul_mul_smul_comm, mul_comm c₁ c₂, ← smul_mul_smul_comm]
      refine (TateDisk.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [TateDisk.norm_mul_eq, hcb₂, mul_one]; exact hca₁
      · rw [TateDisk.norm_mul_eq, hcb₁, mul_one]; exact hca₂
    have hb₁F : algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₁
    have hb₂F : algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₂
    rw [redFracFun_eq hα x hb₁ hx₁ hca₁ hcb₁, redFracFun_eq hα y hb₂ hx₂ hca₂ hcb₂,
      redFracFun_eq hα (x + y) (mul_ne_zero hb₁ hb₂)
        (by change x.val + y.val = _; rw [hx₁, hx₂, map_add, map_mul, map_mul, map_mul]; field_simp)
        hca12 hcb12]
    have ha_eq : (⟨(c₁ * c₂) • (a₁ * b₂ + a₂ * b₁), hca12⟩ : tateUnitBall p r_b) =
        ⟨c₁ • a₁, hca₁⟩ * ⟨c₂ • b₂, hcb₂.le⟩ + ⟨c₂ • a₂, hca₂⟩ * ⟨c₁ • b₁, hcb₁.le⟩ :=
      Subtype.ext (by
        change (c₁ * c₂) • (a₁ * b₂ + a₂ * b₁) = (c₁ • a₁) * (c₂ • b₂) + (c₂ • a₂) * (c₁ • b₁)
        rw [smul_add, ← smul_mul_smul_comm, mul_comm c₁ c₂, ← smul_mul_smul_comm])
    have hb_eq : (⟨(c₁ * c₂) • (b₁ * b₂), hcb12.le⟩ : tateUnitBall p r_b) =
        ⟨c₁ • b₁, hcb₁.le⟩ * ⟨c₂ • b₂, hcb₂.le⟩ := Subtype.ext (smul_mul_smul_comm _ _ _ _).symm
    have hd₁ : algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c₁ • b₁, hcb₁.le⟩) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (by rw [ne_eq, redPoly_eq_zero_iff]; linarith)
    have hd₂ : algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c₂ • b₂, hcb₂.le⟩) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (by rw [ne_eq, redPoly_eq_zero_iff]; linarith)
    rw [ha_eq, hb_eq, map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul]
    field_simp

lemma redFrac_apply {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) (x : tateFracValSubring p r_b)
    {a b : TateDisk p r_b} (hb : b ≠ 0)
    (hx : x.val = algebraMap (TateDisk p r_b) _ a / algebraMap (TateDisk p r_b) _ b)
    {c : ℂ_[p]} (hca : ‖c • a‖ ≤ 1) (hcb : ‖c • b‖ = 1) :
    redFrac α hα x =
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c • a, hca⟩) /
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα ⟨c • b, hcb.le⟩) :=
  redFracFun_eq hα x hb hx hca hcb

lemma redFrac_of_tateUnitBall {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) (f : tateUnitBall p r_b) :
    redFrac α hα ⟨algebraMap (TateDisk p r_b) _ f.val, ⟨f.val, 1, one_ne_zero, by simp, by
      rw [norm_one]; exact f.property⟩⟩ =
      algebraMap (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))
        (FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p))))
        (redPoly α hα f) := by
  have h1f : ‖(1 : ℂ_[p]) • f.val‖ ≤ 1 := by rw [one_smul]; exact f.property
  have h11 : ‖(1 : ℂ_[p]) • (1 : TateDisk p r_b)‖ = 1 := by simp
  rw [redFrac_apply hα _ one_ne_zero (by simp) h1f h11]
  have hf : (⟨(1 : ℂ_[p]) • f.val, h1f⟩ : tateUnitBall p r_b) = f := Subtype.ext (one_smul _ _)
  have h1 : (⟨(1 : ℂ_[p]) • (1 : TateDisk p r_b), h11.le⟩ : tateUnitBall p r_b) = 1 :=
    Subtype.ext (one_smul _ _)
  rw [hf, h1, map_one, map_one, div_one]

lemma redFrac_eq_zero_of_norm_lt {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) (x : tateFracValSubring p r_b)
    {a b : TateDisk p r_b} (hb : b ≠ 0)
    (hx : x.val = algebraMap (TateDisk p r_b) _ a / algebraMap (TateDisk p r_b) _ b)
    (hlt : ‖a‖ < ‖b‖) : redFrac α hα x = 0 := by
  obtain ⟨c, hc0, hcb⟩ := exists_scalar_norm_eq_one hα hb
  have hca_lt : ‖c • a‖ < 1 := by
    rw [norm_smul]
    exact (mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr hc0)).trans_eq (by rw [← norm_smul, hcb])
  rw [redFrac_apply hα x hb hx hca_lt.le hcb]
  have h0 : redPoly α hα ⟨c • a, hca_lt.le⟩ = 0 := (redPoly_eq_zero_iff hα _).mpr hca_lt
  rw [h0, map_zero, zero_div]

/-- The Euler derivation `D = T d/dT` on `TateDisk p r` packaged as a `ℂ_[p]`-derivation. -/
def tateDiskDeriv (p : ℕ) [Fact p.Prime] (r : PosReal) :
    Derivation ℂ_[p] (TateDisk p r) (TateDisk p r) :=
  Derivation.mk' (TateDisk.D (p := p) (r := r)).toLinearMap fun f g => by
    change TateDisk.D (f * g) = f • TateDisk.D g + g • TateDisk.D f
    rw [TateDisk.D_mul, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]

@[simp]
lemma tateDiskDeriv_apply (p : ℕ) [Fact p.Prime] (r : PosReal) (f : TateDisk p r) :
    tateDiskDeriv p r f = TateDisk.D f := rfl

lemma fractionRingDeriv_tateFracValSubring_mem {p : ℕ} [Fact p.Prime] {r_b : PosReal}
    (x : tateFracValSubring p r_b) :
    fractionRingDeriv (tateDiskDeriv p r_b) x.val ∈ tateFracValSubring p r_b := by
  obtain ⟨a, b, hb, hx, hle⟩ := x.property
  have hbF : algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b)) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
  have hD : fractionRingDeriv (tateDiskDeriv p r_b) x.val =
      algebraMap (TateDisk p r_b) _ (TateDisk.D a * b - a * TateDisk.D b) /
        algebraMap (TateDisk p r_b) _ (b ^ 2) := by
    have hmul : x.val * algebraMap (TateDisk p r_b) _ b = algebraMap (TateDisk p r_b) _ a := by
      rw [hx, div_mul_cancel₀ _ hbF]
    have hDm := congr_arg (fractionRingDeriv (tateDiskDeriv p r_b)) hmul
    rw [Derivation.leibniz, fractionRingDeriv_algebraMap, fractionRingDeriv_algebraMap,
      smul_eq_mul, smul_eq_mul] at hDm
    have hDm' := congr_arg (· * algebraMap (TateDisk p r_b) _ b) hDm
    simp only [add_mul] at hDm'
    have hsub : x.val * algebraMap (TateDisk p r_b) _ (tateDiskDeriv p r_b b) *
        algebraMap (TateDisk p r_b) _ b =
        algebraMap (TateDisk p r_b) _ a *
          algebraMap (TateDisk p r_b) _ (tateDiskDeriv p r_b b) := by
      rw [mul_right_comm, hmul]
    rw [hsub] at hDm'
    rw [eq_div_iff (by rw [map_pow]; exact pow_ne_zero 2 hbF), map_sub, map_mul, map_mul, map_pow]
    simp only [tateDiskDeriv_apply] at hDm' ⊢
    linear_combination hDm'
  refine ⟨TateDisk.D a * b - a * TateDisk.D b, b ^ 2, pow_ne_zero 2 hb, hD, ?_⟩
  rw [sub_eq_add_neg]
  refine (TateDisk.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [TateDisk.norm_mul_eq, sq, TateDisk.norm_mul_eq]
    exact mul_le_mul_of_nonneg_right ((TateDisk.norm_D_le a).trans hle) (norm_nonneg _)
  · rw [norm_neg, TateDisk.norm_mul_eq, sq, TateDisk.norm_mul_eq]
    exact mul_le_mul hle (TateDisk.norm_D_le b) (norm_nonneg _) (norm_nonneg _)

lemma redFrac_smul_deriv_eq_zero {p : ℕ} [Fact p.Prime] {r_b : PosReal} {α c₀ : ℂ_[p]}
    (hα : ‖α‖ * r_b.val = 1) (hc₀ : 1 < ‖c₀‖) (x : tateFracValSubring p r_b) :
    ∃ hx : (algebraMap ℂ_[p] (FractionRing (TateDisk p r_b)) c₀⁻¹) *
        fractionRingDeriv (tateDiskDeriv p r_b) x.val ∈ tateFracValSubring p r_b,
      redFrac α hα ⟨_, hx⟩ = 0 := by
  obtain ⟨a, b, hb, hD, hle⟩ := fractionRingDeriv_tateFracValSubring_mem x
  have hlt : ‖c₀⁻¹ • a‖ < ‖b‖ := by
    rw [norm_smul, norm_inv]
    have hinv : ‖c₀‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc₀
    have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    calc ‖c₀‖⁻¹ * ‖a‖
        ≤ ‖c₀‖⁻¹ * ‖b‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
      _ < 1 * ‖b‖ := mul_lt_mul_of_pos_right hinv hbpos
      _ = ‖b‖ := one_mul _
  have heq : algebraMap ℂ_[p] (FractionRing (TateDisk p r_b)) c₀⁻¹ *
      fractionRingDeriv (tateDiskDeriv p r_b) x.val =
      algebraMap (TateDisk p r_b) _ (c₀⁻¹ • a) / algebraMap (TateDisk p r_b) _ b := by
    rw [hD, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply ℂ_[p] (TateDisk p r_b) (FractionRing (TateDisk p r_b)),
      mul_div_assoc]
  have hmem : algebraMap ℂ_[p] (FractionRing (TateDisk p r_b)) c₀⁻¹ *
      fractionRingDeriv (tateDiskDeriv p r_b) x.val ∈ tateFracValSubring p r_b :=
    ⟨c₀⁻¹ • a, b, hb, heq, hlt.le⟩
  exact ⟨hmem, redFrac_eq_zero_of_norm_lt hα ⟨_, hmem⟩ hb heq hlt⟩

end ResidueReduction

/-! ### Part 2: Eisenstein Irreducibility, Cramer Reduction, and Main Theorems -/

section EisensteinIrred

/-- Eisenstein irreducibility of `Y^n - X` over `FractionRing (Polynomial k)` for `n ≥ 2`. -/
theorem irreducible_X_pow_sub_C_X {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    Irreducible (Polynomial.X ^ n -
      Polynomial.C (algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X) :
        Polynomial (FractionRing (Polynomial k))) := by
  let f : Polynomial (Polynomial k) := Polynomial.X ^ n - Polynomial.C Polynomial.X
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C Polynomial.X (by omega)
  have hf_natDeg : f.natDegree = n := by simp [f]
  let P : Ideal (Polynomial k) := Ideal.span {Polynomial.X}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  have hlead : f.leadingCoeff ∉ P := by
    rw [hf_monic.leadingCoeff, Ideal.mem_span_singleton]
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    simp at hdeg
  have hcoeff : ∀ m : ℕ, (m : WithBot ℕ) < f.degree → f.coeff m ∈ P := by
    intro m hm
    have hmlt : m < n := by
      rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_natDeg] at hm
      exact_mod_cast hm
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      show m ≠ n by omega, ↓reduceIte, zero_sub]
    by_cases hm0 : m = 0
    · subst hm0; simp [P]
    · simp [hm0]
  have hdeg0 : 0 < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_natDeg]
    exact_mod_cast (show 0 < n by omega)
  have h0_not_sq : f.coeff 0 ∉ P ^ 2 := by
    have hc0 : f.coeff 0 = -Polynomial.X := by
      simp [f, show (0 : ℕ) ≠ n by omega]
    rw [hc0, Ideal.neg_mem_iff, show P ^ 2 = Ideal.span {Polynomial.X ^ 2} by
      simp [P, Ideal.span_singleton_pow], Ideal.mem_span_singleton]
    intro hdvd
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    simp at hdeg
  have hf_irred : Irreducible f :=
    Polynomial.irreducible_of_eisenstein_criterion hP_prime hlead hcoeff hdeg0 h0_not_sq
      hf_monic.isPrimitive
  have hmap_irred :=
    (hf_monic.isPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial k))).mp hf_irred
  simpa [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    using hmap_irred

/-- Companion matrix `G_0 + ū E_{0, n-1}` over `FractionRing (Polynomial k)`. -/
def companionMat (k : Type*) [Field k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (FractionRing (Polynomial k)) :=
  let u := algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X
  fun i j => jordanShiftMatrix (FractionRing (Polynomial k)) n i j +
    if i.val = 0 ∧ j.val = n - 1 then u else 0

@[simp]
lemma companionMat_apply (k : Type*) [Field k] (n : ℕ) (i j : Fin n) :
    companionMat k n i j = jordanShiftMatrix (FractionRing (Polynomial k)) n i j +
      if i.val = 0 ∧ j.val = n - 1 then
        algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X
      else 0 := rfl

private lemma companionMat_pow_mulVec_single {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m : ℕ) (_ : m ≤ n) (j : Fin n),
      (companionMat k n ^ m) *ᵥ Pi.single j (1 : FractionRing (Polynomial k)) =
        if h : j.val + m < n then Pi.single ⟨j.val + m, h⟩ 1
        else (algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X) •
          Pi.single ⟨j.val + m - n, by have := j.isLt; omega⟩ 1 := by
  let K := FractionRing (Polynomial k)
  let u : K := algebraMap (Polynomial k) K Polynomial.X
  have hstep : ∀ j : Fin n,
      companionMat k n *ᵥ Pi.single j (1 : K) =
        if h : j.val + 1 < n then Pi.single ⟨j.val + 1, h⟩ 1
        else u • Pi.single ⟨0, by omega⟩ 1 := by
    intro j; ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, companionMat_apply, jordanShiftMatrix_apply]
    by_cases h : j.val + 1 < n
    · simp only [h, ↓reduceDIte, show ¬ (i.val = 0 ∧ j.val = n - 1) by omega, ↓reduceIte, add_zero,
        Pi.single_apply]
      by_cases hij : i = ⟨j.val + 1, h⟩
      · subst hij; simp
      · have hne : i.val ≠ j.val + 1 := fun heq => hij (Fin.ext heq)
        simp [hij, hne]
    · have hjlast : j.val = n - 1 := by have := j.isLt; omega
      simp only [h, ↓reduceDIte]
      simp only [hjlast, and_true, show i.val ≠ n - 1 + 1 by have := i.isLt; omega, ↓reduceIte,
        zero_add, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp [u, K]
      · have hne : i.val ≠ 0 := fun heq => hi0 (Fin.ext heq)
        simp [hi0, hne]
  intro m
  induction m with
  | zero =>
    intro _ j
    simp only [pow_zero, Matrix.one_mulVec, Nat.add_zero, j.isLt, ↓reduceDIte]
  | succ m ih =>
    intro hm j
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega) j]
    by_cases h1 : j.val + m < n
    · simp only [h1, ↓reduceDIte, hstep]
      by_cases h2 : j.val + (m + 1) < n
      · have h2' : (⟨j.val + m, h1⟩ : Fin n).val + 1 < n := by dsimp; omega
        simp only [h2, h2', ↓reduceDIte]
        congr 1
      · have h2' : ¬ (⟨j.val + m, h1⟩ : Fin n).val + 1 < n := by dsimp; omega
        simp only [h2, h2', ↓reduceDIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [h1, ↓reduceDIte, Matrix.mulVec_smul, hstep]
      have h2 : ¬ j.val + (m + 1) < n := by omega
      have h3 : (⟨j.val + m - n, by have := j.isLt; omega⟩ : Fin n).val + 1 < n := by
        dsimp; have := j.isLt; omega
      simp only [h2, h3, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)

private lemma companionMat_pow_n {k : Type*} [Field k] {n : ℕ} (hn : 2 ≤ n) :
    companionMat k n ^ n =
      (algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X) •
        (1 : Matrix (Fin n) (Fin n) (FractionRing (Polynomial k))) := by
  ext i j
  have h := congr_fun (companionMat_pow_mulVec_single (k := k) hn n le_rfl j) i
  have hmul : ((companionMat k n ^ n) *ᵥ Pi.single j (1 : FractionRing (Polynomial k))) i =
      (companionMat k n ^ n) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul] at h
  have hnot : ¬ j.val + n < n := by omega
  simp only [hnot, ↓reduceDIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Matrix.smul_apply,
    Matrix.one_apply] at h ⊢
  have hj : (⟨j.val + n - n, by have := j.isLt; omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rw [hj] at h
  rw [h]

/-- `companionMat k n` has no nontrivial proper invariant subspace over `Frac(k[X])`. -/
theorem not_exists_proper_invariant_companion {k : Type*} [Field k] {n d : ℕ}
    (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    (W : Submodule (FractionRing (Polynomial k)) (Fin n → FractionRing (Polynomial k)))
    (hdim : Module.finrank (FractionRing (Polynomial k)) W = d)
    (hinv : ∀ v ∈ W, companionMat k n *ᵥ v ∈ W) : False := by
  let K := FractionRing (Polynomial k)
  let u : K := algebraMap (Polynomial k) K Polynomial.X
  let T : Module.End K W :=
    { toFun := fun v => ⟨companionMat k n *ᵥ v.val, hinv v.val v.property⟩
      map_add' := fun x y =>
        Subtype.ext (by simpa using Matrix.mulVec_add (companionMat k n) x.val y.val)
      map_smul' := fun c x =>
        Subtype.ext (by simpa using Matrix.mulVec_smul (companionMat k n) c x.val) }
  have hT_pow : ∀ m (v : W), ((T ^ m) v).val = (companionMat k n ^ m) *ᵥ v.val := fun m => by
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ']
      change companionMat k n *ᵥ ((T ^ m) v).val = _
      rw [ih v, Matrix.mulVec_mulVec, ← pow_succ']
  have hTn : T ^ n = u • (1 : Module.End K W) := by
    ext v i
    have hv := congr_fun (hT_pow n v) i
    rw [companionMat_pow_n hn, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    exact hv
  let f : Polynomial K := Polynomial.X ^ n - Polynomial.C u
  have hf_irred : Irreducible f := irreducible_X_pow_sub_C_X hn
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C u (by omega)
  have hf_natDeg : f.natDegree = n := by simp [f]
  have haeval : Polynomial.aeval T f = 0 := by
    simp only [f, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hTn]
    rw [Algebra.algebraMap_eq_smul_one, sub_self]
  have hdvd_f : minpoly K T ∣ f := minpoly.dvd K T haeval
  have hint : IsIntegral K T := ⟨f, hf_monic, haeval⟩
  have hntW : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by rw [hdim]; omega)
  have h10 : (1 : Module.End K W) ≠ 0 := by
    obtain ⟨v, hv⟩ := @exists_ne W hntW 0
    exact fun h => hv (by simpa using LinearMap.congr_fun h v)
  have hmp_not_unit : ¬ IsUnit (minpoly K T) := fun hu => by
    have hmon : (minpoly K T).Monic := minpoly.monic hint
    have h1 : minpoly K T = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hmon (Polynomial.natDegree_eq_zero_of_isUnit hu)
    have h0 : (1 : Module.End K W) = 0 := by
      simpa [h1] using minpoly.aeval K T
    exact h10 h0
  have hmp_assoc : Associated (minpoly K T) f := by
    obtain ⟨q, hq⟩ := hdvd_f
    rcases hf_irred.isUnit_or_isUnit hq with h1 | h2
    · exact absurd h1 hmp_not_unit
    · exact ⟨h2.unit, hq.symm⟩
  have hmp_natDeg : (minpoly K T).natDegree = n := by
    have h1 : f ∣ minpoly K T := hmp_assoc.symm.dvd
    have hle1 : (minpoly K T).natDegree ≤ n :=
      (Polynomial.natDegree_le_of_dvd hdvd_f hf_monic.ne_zero).trans_eq hf_natDeg
    have hle2 : n ≤ (minpoly K T).natDegree :=
      hf_natDeg.symm.le.trans (Polynomial.natDegree_le_of_dvd h1 (minpoly.ne_zero hint))
    exact le_antisymm hle1 hle2
  have hdvd_cp : minpoly K T ∣ T.charpoly := LinearMap.minpoly_dvd_charpoly T
  have hcp_le : (minpoly K T).natDegree ≤ T.charpoly.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_cp T.charpoly_monic.ne_zero
  have hcp_deg : T.charpoly.natDegree = d := by
    rw [T.charpoly_natDegree, hdim]
  omega

private lemma exists_valSubring_pivot_basis {p n d : ℕ} [Fact p.Prime] {r_b : PosReal}
    (W : Submodule (FractionRing (TateDisk p r_b)) (Fin n → FractionRing (TateDisk p r_b)))
    (hdim : Module.finrank (FractionRing (TateDisk p r_b)) W = d) :
    ∃ (I : Fin d → Fin n) (Wmat : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p r_b))),
      (∀ c : Fin d, (fun i => Wmat i c) ∈ W) ∧
      Wmat.submatrix I id = 1 ∧
      (∀ v ∈ W, v = Wmat *ᵥ (v ∘ I)) ∧
      (∀ i c, Wmat i c ∈ tateFracValSubring p r_b) := by
  classical
  let Fb := FractionRing (TateDisk p r_b)
  let ιb := algebraMap (TateDisk p r_b) Fb
  obtain ⟨I₀, M₀, hM₀cols, hM₀sub, _⟩ := exists_pivot_basis_matrix W hdim
  have hclear : ∀ c : Fin d, ∃ (den : TateDisk p r_b) (num : Fin n → TateDisk p r_b),
      den ≠ 0 ∧ ∀ i : Fin n, M₀ i c = ιb (num i) / ιb den := by
    intro c
    have hent : ∀ i : Fin n, ∃ a b : TateDisk p r_b, b ≠ 0 ∧ M₀ i c = ιb a / ιb b := fun i => by
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := TateDisk p r_b) (M₀ i c)
      exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, hab.symm⟩
    let den : TateDisk p r_b := ∏ i : Fin n, (hent i).choose_spec.choose
    have hden0 : den ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      (hent i).choose_spec.choose_spec.1
    let num : Fin n → TateDisk p r_b := fun i =>
      (hent i).choose * ∏ j ∈ Finset.univ.erase i, (hent j).choose_spec.choose
    refine ⟨den, num, hden0, fun i => ?_⟩
    have hi := (hent i).choose_spec.choose_spec.2
    have hden_split : den = (hent i).choose_spec.choose *
        ∏ j ∈ Finset.univ.erase i, (hent j).choose_spec.choose :=
      (Finset.mul_prod_erase Finset.univ (fun j => (hent j).choose_spec.choose)
        (Finset.mem_univ i)).symm
    have hprod0 : ιb (∏ j ∈ Finset.univ.erase i, (hent j).choose_spec.choose) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (Finset.prod_ne_zero_iff.mpr fun j _ => (hent j).choose_spec.choose_spec.1)
    rw [hi, hden_split, map_mul, map_mul, mul_div_mul_right _ _ hprod0]
  let V : Matrix (Fin n) (Fin d) (TateDisk p r_b) := fun i c => (hclear c).choose_spec.choose i
  let Vf : Matrix (Fin n) (Fin d) Fb := V.map ιb
  have hV_cols : ∀ c : Fin d, (fun i => Vf i c) ∈ W := fun c => by
    have hden := (hclear c).choose_spec.choose_spec.1
    have hdenF : ιb (hclear c).choose ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hden
    have heq : (fun i => Vf i c) = ιb (hclear c).choose • (fun i => M₀ i c) := by
      ext i; simp only [Vf, Pi.smul_apply, smul_eq_mul,
        (hclear c).choose_spec.choose_spec.2 i, V]
      exact (mul_div_cancel₀ _ hdenF).symm
    rw [heq]; exact W.smul_mem _ (hM₀cols c)
  have hVI₀_ne : (V.submatrix I₀ id).det ≠ 0 := by
    have hrel : Vf.submatrix I₀ id = Matrix.diagonal (fun c => ιb (hclear c).choose) := by
      ext a c
      have hdenF : ιb (hclear c).choose ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hclear c).choose_spec.choose_spec.1
      have hsub := congr_fun (congr_fun hM₀sub a) c
      simp only [Matrix.submatrix_apply, id_eq, Vf, Matrix.map_apply, Matrix.diagonal_apply,
        Matrix.one_apply] at hsub ⊢
      have h1 : ιb (V (I₀ a) c) = ιb (hclear c).choose * M₀ (I₀ a) c := by
        rw [(hclear c).choose_spec.choose_spec.2 (I₀ a), mul_div_cancel₀ _ hdenF]
      rw [h1, hsub]; split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    have hdetF : ιb (V.submatrix I₀ id).det = ∏ c : Fin d, ιb (hclear c).choose := by
      rw [RingHom.map_det ιb (V.submatrix I₀ id)]
      change ((V.submatrix I₀ id).map ιb).det = _
      have hm : (V.submatrix I₀ id).map ιb = Vf.submatrix I₀ id := by ext a c; rfl
      rw [hm, hrel, Matrix.det_diagonal]
    intro h0; rw [h0, map_zero] at hdetF
    have hprod_ne : ∏ c : Fin d, ιb (hclear c).choose ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ =>
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hclear c).choose_spec.choose_spec.1
    exact hprod_ne hdetF.symm
  obtain ⟨I, _, hI_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d → Fin n))
    (fun J => ‖(V.submatrix J id).det‖) ⟨I₀, Finset.mem_univ _⟩
  let B : Matrix (Fin d) (Fin d) (TateDisk p r_b) := V.submatrix I id
  have hBdet_ne : B.det ≠ 0 := by
    have hpos : 0 < ‖(V.submatrix I₀ id).det‖ := norm_pos_iff.mpr hVI₀_ne
    exact norm_pos_iff.mp (hpos.trans_le (hI_max I₀ (Finset.mem_univ _)))
  let Bf : Matrix (Fin d) (Fin d) Fb := B.map ιb
  have hBf_unit : IsUnit Bf.det := by
    rw [isUnit_iff_ne_zero, show Bf.det = ιb B.det from (RingHom.map_det ιb B).symm]
    exact (map_ne_zero_iff ιb (IsFractionRing.injective _ _)).mpr hBdet_ne
  let Wmat : Matrix (Fin n) (Fin d) Fb := Vf * Bf⁻¹
  have hWmat_cols : ∀ c : Fin d, (fun i => Wmat i c) ∈ W := fun c => by
    have heq : (fun i => Wmat i c) = ∑ k : Fin d, Bf⁻¹ k c • (fun i => Vf i k) := by
      ext i
      change ∑ k : Fin d, Vf i k * Bf⁻¹ k c = (∑ k : Fin d, Bf⁻¹ k c • (fun i => Vf i k)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [heq]; exact W.sum_mem fun k _ => W.smul_mem _ (hV_cols k)
  have hWmat_sub : Wmat.submatrix I id = 1 := by
    have h1 : (Vf * Bf⁻¹).submatrix I id = Bf * Bf⁻¹ := by
      ext a c; simp [Bf, B, Vf, Matrix.mul_apply]
    rw [h1, Matrix.mul_nonsing_inv Bf hBf_unit]
  have hWmat_rep : ∀ v ∈ W, v = Wmat *ᵥ (v ∘ I) := by
    intro v hv
    have hWmat_li : LinearIndependent Fb (fun c : Fin d => fun i => Wmat i c) := by
      rw [Fintype.linearIndependent_iff]
      intro x hx c
      have h := congr_fun hx (I c)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      have hsub_c : ∀ k : Fin d, Wmat (I c) k = if c = k then 1 else 0 := fun k => by
        simpa [Matrix.one_apply] using congr_fun (congr_fun hWmat_sub c) k
      simp_rw [hsub_c, mul_ite, mul_one, mul_zero] at h
      simpa using h
    have hspan_eq : Submodule.span Fb (Set.range fun c : Fin d => fun i => Wmat i c) = W := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by rintro _ ⟨c, rfl⟩; exact hWmat_cols c)) ?_
      rw [finrank_span_eq_card hWmat_li, Fintype.card_fin, hdim]
    rw [← hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨y, hy⟩ := hv
    have hv_eq : v = Wmat *ᵥ y := by
      ext i
      have hi := congr_fun hy.symm i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hy_eq : y = v ∘ I := by
      ext a
      have ha := congr_fun hv_eq (I a)
      have hsub_a : (Wmat *ᵥ y) (I a) = ((Wmat.submatrix I id) *ᵥ y) a := by
        simp [Matrix.mulVec, dotProduct]
      rw [hsub_a, hWmat_sub, Matrix.one_mulVec] at ha
      exact ha.symm
    rw [← hy_eq]; exact hv_eq
  have hWmat_mem : ∀ i c, Wmat i c ∈ tateFracValSubring p r_b := by
    intro i c
    have hBf_inv : Bf⁻¹ = (ιb B.det)⁻¹ • (B.adjugate.map ιb) := by
      have h1 : Bf * ((ιb B.det)⁻¹ • (B.adjugate.map ιb)) = 1 := by
        rw [Matrix.mul_smul, ← Matrix.map_mul, Matrix.mul_adjugate]
        have hdetF : ιb B.det ≠ 0 :=
          (map_ne_zero_iff ιb (IsFractionRing.injective _ _)).mpr hBdet_ne
        ext a b
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
        split_ifs
        · rw [mul_one]; exact inv_mul_cancel₀ hdetF
        · rw [mul_zero, map_zero, mul_zero]
      calc Bf⁻¹ = Bf⁻¹ * (Bf * ((ιb B.det)⁻¹ • (B.adjugate.map ιb))) := by rw [h1, Matrix.mul_one]
        _ = (ιb B.det)⁻¹ • (B.adjugate.map ιb) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Bf hBf_unit, Matrix.one_mul]
    have hent : Wmat i c = ιb ((V * B.adjugate) i c) / ιb B.det := by
      change (Vf * Bf⁻¹) i c = _
      rw [hBf_inv, Matrix.mul_smul, show Vf * B.adjugate.map ιb = (V * B.adjugate).map ιb from
        Matrix.map_mul.symm]
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_inv_mul]
    have hcramer : (V * B.adjugate) i c = (V.submatrix (Function.update I c i) id).det := by
      have h1 : (V * B.adjugate) i c = (Bᵀ.adjugate *ᵥ V i) c := by
        change ∑ k : Fin d, V i k * B.adjugate k c = ∑ k : Fin d, Bᵀ.adjugate c k * V i k
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Matrix.adjugate_transpose, Matrix.transpose_apply, mul_comm]
      rw [h1, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_transpose_apply]
      congr 1; ext a b
      by_cases hac : a = c
      · subst hac; simp [B]
      · simp [B, hac]
    rw [hent, mem_tateFracValSubring_div_iff hBdet_ne, hcramer]
    exact hI_max (Function.update I c i) (Finset.mem_univ _)
  exact ⟨I, Wmat, hWmat_cols, hWmat_sub, hWmat_rep, hWmat_mem⟩

/-- Cramer reduction: any proper nontrivial `(c₀⁻¹ D + H)`-invariant subspace over
`FractionRing (TateDisk p r_b)` reduces via a maximal-norm `d × d` minor to a proper
`companionMat`-invariant subspace over
`FractionRing (Polynomial (IsLocalRing.ResidueField (PadicComplexInt p)))`,
yielding a contradiction. -/
private theorem not_exists_invariant_subspace_tateFrac {p n d : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n)
    {r_b : PosReal} {c₀ α : ℂ_[p]} (hc₀ : 1 < ‖c₀‖) (hα : ‖α‖ * r_b.val = 1)
    (H : Matrix (Fin n) (Fin n) (TateDisk p r_b))
    (hApprox : ∀ i j,
      ‖H i j - (jordanShiftMatrix ℂ_[p] n i j • (1 : TateDisk p r_b) +
        if i.val = 0 ∧ j.val = n - 1 then α • TateDisk.T else 0)‖ < 1)
    (W : Submodule (FractionRing (TateDisk p r_b)) (Fin n → FractionRing (TateDisk p r_b)))
    (hdim : Module.finrank (FractionRing (TateDisk p r_b)) W = d)
    (hinv : ∀ v ∈ W,
      (fun i => algebraMap ℂ_[p] (FractionRing (TateDisk p r_b)) c₀⁻¹ *
          fractionRingDeriv (tateDiskDeriv p r_b) (v i) +
        (H.map (algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b))) *ᵥ v) i) ∈ W) :
    False := by
  let Fb := FractionRing (TateDisk p r_b)
  let ιb := algebraMap (TateDisk p r_b) Fb
  let k := IsLocalRing.ResidueField (PadicComplexInt p)
  let Kres := FractionRing (Polynomial k)
  obtain ⟨I, Wmat, hWmat_cols, hWmat_sub, hWmat_rep, hWmat_mem⟩ :=
    exists_valSubring_pivot_basis W hdim
  have hH_unit : ∀ i j, H i j ∈ tateUnitBall p r_b := fun i j => by
    let M0 : TateDisk p r_b :=
      jordanShiftMatrix ℂ_[p] n i j • (1 : TateDisk p r_b) +
        if i.val = 0 ∧ j.val = n - 1 then α • TateDisk.T else 0
    have hM0_le : ‖M0‖ ≤ 1 := by
      refine (TateDisk.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_smul, norm_one, mul_one, jordanShiftMatrix_apply]
        split_ifs <;> simp
      · split_ifs
        · rw [norm_smul, TateDisk.norm_T, hα]
        · simp
    rw [mem_tateUnitBall, show H i j = (H i j - M0) + M0 by abel]
    exact (TateDisk.norm_add_le_max _ _).trans (max_le (hApprox i j).le hM0_le)
  have hH_mem : ∀ i j, ιb (H i j) ∈ tateFracValSubring p r_b := fun i j =>
    ⟨H i j, 1, one_ne_zero, by rw [map_one, div_one], by rw [norm_one]; exact hH_unit i j⟩
  have hH_red : ∀ i j,
      redFrac α hα ⟨ιb (H i j), hH_mem i j⟩ = companionMat k n i j := fun i j => by
    let M0 : TateDisk p r_b :=
      jordanShiftMatrix ℂ_[p] n i j • (1 : TateDisk p r_b) +
        if i.val = 0 ∧ j.val = n - 1 then α • TateDisk.T else 0
    have hM0_le : ‖M0‖ ≤ 1 := by
      refine (TateDisk.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_smul, norm_one, mul_one, jordanShiftMatrix_apply]
        split_ifs <;> simp
      · split_ifs
        · rw [norm_smul, TateDisk.norm_T, hα]
        · simp
    rw [redFrac_of_tateUnitBall hα ⟨H i j, hH_unit i j⟩]
    have hdiff0 : redPoly α hα ⟨H i j - M0, (hApprox i j).le⟩ = 0 :=
      (redPoly_eq_zero_iff hα _).mpr (hApprox i j)
    have hH_eq : (⟨H i j, hH_unit i j⟩ : tateUnitBall p r_b) =
        ⟨H i j - M0, (hApprox i j).le⟩ + ⟨M0, hM0_le⟩ := Subtype.ext (by simp)
    rw [hH_eq, map_add, hdiff0, zero_add]
    let t1 : tateUnitBall p r_b := ⟨jordanShiftMatrix ℂ_[p] n i j • (1 : TateDisk p r_b), by
      rw [mem_tateUnitBall, norm_smul, norm_one, mul_one, jordanShiftMatrix_apply]
      split_ifs <;> simp⟩
    let t2 : tateUnitBall p r_b := ⟨if i.val = 0 ∧ j.val = n - 1 then α • TateDisk.T else 0, by
      rw [mem_tateUnitBall]; split_ifs
      · rw [norm_smul, TateDisk.norm_T, hα]
      · simp⟩
    have hM0_split : (⟨M0, hM0_le⟩ : tateUnitBall p r_b) = t1 + t2 := Subtype.ext rfl
    rw [hM0_split, map_add, map_add]
    have ht1 : algebraMap (Polynomial k) Kres (redPoly α hα t1) =
        jordanShiftMatrix Kres n i j := by
      simp only [t1, jordanShiftMatrix_apply]
      split_ifs
      · have h1 : (⟨(1 : ℂ_[p]) • (1 : TateDisk p r_b), by simp⟩ : tateUnitBall p r_b) = 1 :=
          Subtype.ext (one_smul _ _)
        rw [h1, map_one, map_one]
      · have h0 : (⟨(0 : ℂ_[p]) • (1 : TateDisk p r_b), by simp⟩ : tateUnitBall p r_b) = 0 :=
          Subtype.ext (zero_smul _ _)
        rw [h0, map_zero, map_zero]
    have ht2 : algebraMap (Polynomial k) Kres (redPoly α hα t2) =
        if i.val = 0 ∧ j.val = n - 1 then
          algebraMap (Polynomial k) Kres Polynomial.X
        else 0 := by
      simp only [t2]
      split_ifs
      · rw [redPoly_alpha_T hα]
      · have h0 : (⟨(0 : TateDisk p r_b), by simp⟩ : tateUnitBall p r_b) = 0 := Subtype.ext rfl
        rw [h0, map_zero, map_zero]
    rw [ht1, ht2]; rfl
  let Wbar : Matrix (Fin n) (Fin d) Kres :=
    fun i c => redFrac α hα ⟨Wmat i c, hWmat_mem i c⟩
  have hWbar_sub : Wbar.submatrix I id = 1 := by
    ext a b
    have h := congr_fun (congr_fun hWmat_sub a) b
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h
    change redFrac α hα ⟨Wmat (I a) b, hWmat_mem (I a) b⟩ = if a = b then 1 else 0
    split_ifs with hab
    · have h1 : (⟨Wmat (I a) b, hWmat_mem (I a) b⟩ : tateFracValSubring p r_b) = 1 :=
        Subtype.ext (show Wmat (I a) b = 1 by rw [h]; simp [hab])
      rw [h1, map_one]
    · have h0 : (⟨Wmat (I a) b, hWmat_mem (I a) b⟩ : tateFracValSubring p r_b) = 0 :=
        Subtype.ext (show Wmat (I a) b = 0 by rw [h]; simp [hab])
      rw [h0, map_zero]
  let Wres : Submodule Kres (Fin n → Kres) :=
    Submodule.span Kres (Set.range fun c : Fin d => fun i => Wbar i c)
  have hWbar_li : LinearIndependent Kres (fun c : Fin d => fun i => Wbar i c) := by
    rw [Fintype.linearIndependent_iff]
    intro x hx c
    have h := congr_fun hx (I c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have hsub_c : ∀ k : Fin d, Wbar (I c) k = if c = k then 1 else 0 := fun k => by
      simpa [Matrix.one_apply] using congr_fun (congr_fun hWbar_sub c) k
    simp_rw [hsub_c, mul_ite, mul_one, mul_zero] at h
    simpa using h
  have hWres_dim : Module.finrank Kres Wres = d := by
    rw [finrank_span_eq_card hWbar_li, Fintype.card_fin]
  have hWres_inv : ∀ v ∈ Wres, companionMat k n *ᵥ v ∈ Wres := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => companionMat k n *ᵥ v ∈ Wres)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨c, rfl⟩
      let w : Fin n → Fb := fun i => Wmat i c
      let y : Fin n → Fb := fun i =>
        algebraMap ℂ_[p] Fb c₀⁻¹ * fractionRingDeriv (tateDiskDeriv p r_b) (w i) +
          (H.map ιb *ᵥ w) i
      have hy_rep : y = Wmat *ᵥ (y ∘ I) := hWmat_rep y (hinv w (hWmat_cols c))
      have hsum_mem_fn : ∀ i : Fin n, (H.map ιb *ᵥ w) i ∈ tateFracValSubring p r_b := fun i => by
        change ∑ j : Fin n, ιb (H i j) * Wmat j c ∈ tateFracValSubring p r_b
        exact (tateFracValSubring p r_b).sum_mem fun j _ =>
          (tateFracValSubring p r_b).mul_mem (hH_mem i j) (hWmat_mem j c)
      have hy_mem : ∀ i : Fin n, y i ∈ tateFracValSubring p r_b := fun i =>
        (tateFracValSubring p r_b).add_mem
          (redFrac_smul_deriv_eq_zero hα hc₀ ⟨w i, hWmat_mem i c⟩).1 (hsum_mem_fn i)
      have hy_red : ∀ i : Fin n,
          redFrac α hα ⟨y i, hy_mem i⟩ = (companionMat k n *ᵥ
            (fun j => Wbar j c)) i := fun i => by
        obtain ⟨hd_mem, hd_zero⟩ := redFrac_smul_deriv_eq_zero hα hc₀ ⟨w i, hWmat_mem i c⟩
        have hsplit : (⟨y i, hy_mem i⟩ : tateFracValSubring p r_b) =
            ⟨_, hd_mem⟩ + ⟨(H.map ιb *ᵥ w) i, hsum_mem_fn i⟩ := Subtype.ext rfl
        rw [hsplit, map_add, hd_zero, zero_add]
        have hsum_sub : (⟨(H.map ιb *ᵥ w) i, hsum_mem_fn i⟩ : tateFracValSubring p r_b) =
            ∑ j : Fin n, (⟨ιb (H i j), hH_mem i j⟩ : tateFracValSubring p r_b) *
              ⟨Wmat j c, hWmat_mem j c⟩ := Subtype.ext (by
          change (H.map ιb *ᵥ w) i = (tateFracValSubring p r_b).subtype (∑ j : Fin n, _)
          rw [map_sum]; rfl)
        rw [hsum_sub, map_sum]
        simp only [map_mul, hH_red, Matrix.mulVec, dotProduct, Wbar]
      have hcol : companionMat k n *ᵥ (fun j => Wbar j c) =
          ∑ r : Fin d, redFrac α hα ⟨y (I r), hy_mem (I r)⟩ • (fun i => Wbar i r) := by
        ext i
        rw [← hy_red i]
        have hrep_i : (⟨y i, hy_mem i⟩ : tateFracValSubring p r_b) =
            ∑ r : Fin d, (⟨Wmat i r, hWmat_mem i r⟩ : tateFracValSubring p r_b) *
              ⟨y (I r), hy_mem (I r)⟩ := Subtype.ext (by
          change y i = (tateFracValSubring p r_b).subtype (∑ r : Fin d, _)
          rw [map_sum]
          simpa [Matrix.mulVec, dotProduct] using congr_fun hy_rep i)
        rw [hrep_i, map_sum]
        simp only [map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Wbar]
        exact Finset.sum_congr rfl fun r _ => mul_comm _ _
      rw [hcol]
      exact Wres.sum_mem fun r _ => Wres.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    · simp [Matrix.mulVec_zero]
    · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Wres.add_mem hx hy
    · intro a x _ hx; rw [Matrix.mulVec_smul]; exact Wres.smul_mem a hx
  exact not_exists_proper_invariant_companion hn hd1 hdn Wres hWres_dim hWres_inv

private lemma shear_tateFrac_invariant {p n d : ℕ} [Fact p.Prime]
    {r_b : PosReal} {c₀ : ℂ_[p]} (hc₀ : 1 < ‖c₀‖)
    (Gb : Matrix (Fin n) (Fin n) (TateDisk p r_b))
    (Wraw : Submodule (FractionRing (TateDisk p r_b)) (Fin n → FractionRing (TateDisk p r_b)))
    (hWraw_dim : Module.finrank (FractionRing (TateDisk p r_b)) Wraw = d)
    (hWraw_inv : ∀ v ∈ Wraw,
      (fun i => fractionRingDeriv (tateDiskDeriv p r_b) (v i) +
        (Gb.map (algebraMap (TateDisk p r_b) (FractionRing (TateDisk p r_b))) *ᵥ v) i) ∈ Wraw) :
    let Fb := FractionRing (TateDisk p r_b)
    let H : Matrix (Fin n) (Fin n) (TateDisk p r_b) :=
      fun i j => (c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) • Gb i j
    ∃ Wb : Submodule Fb (Fin n → Fb),
      Module.finrank Fb Wb = d ∧
      ∀ w ∈ Wb, (fun i => algebraMap ℂ_[p] Fb c₀⁻¹ *
          fractionRingDeriv (tateDiskDeriv p r_b) (w i) +
        (H.map (algebraMap (TateDisk p r_b) Fb) *ᵥ w) i) ∈ Wb := by
  let Fb := FractionRing (TateDisk p r_b)
  let ιb := algebraMap (TateDisk p r_b) Fb
  have hc₀0 : c₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hc₀; linarith
  let S : (Fin n → Fb) ≃ₗ[Fb] (Fin n → Fb) :=
    { toFun := fun w i => algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) * w i
      invFun := fun v i => algebraMap ℂ_[p] Fb (c₀ ^ (i.val : ℤ)) * v i
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _
      map_smul' := fun c x => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun w => funext fun i => by
        dsimp only; rw [← mul_assoc, ← map_mul, ← zpow_add₀ hc₀0, add_neg_cancel, zpow_zero,
          map_one, one_mul]
      right_inv := fun v => funext fun i => by
        dsimp only; rw [← mul_assoc, ← map_mul, ← zpow_add₀ hc₀0, neg_add_cancel, zpow_zero,
          map_one, one_mul] }
  let Wb : Submodule Fb (Fin n → Fb) := Wraw.comap S.toLinearMap
  have hWb_dim : Module.finrank Fb Wb = d := by
    have hmap : Wb.map S.toLinearMap = Wraw :=
      Submodule.map_comap_eq_self (by simp [LinearEquiv.range])
    calc Module.finrank Fb Wb
        = Module.finrank Fb (Wb.map S.toLinearMap) :=
          (Submodule.equivMapOfInjective S.toLinearMap S.injective _).finrank_eq
      _ = Module.finrank Fb Wraw := by rw [hmap]
      _ = d := hWraw_dim
  let H : Matrix (Fin n) (Fin n) (TateDisk p r_b) :=
    fun i j => (c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) • Gb i j
  refine ⟨Wb, hWb_dim, fun w hw => ?_⟩
  have h1 : (fun i => fractionRingDeriv (tateDiskDeriv p r_b) ((S w) i) +
      (Gb.map ιb *ᵥ (S w)) i) ∈ Wraw := hWraw_inv (S w) hw
  have h2 : algebraMap ℂ_[p] Fb c₀⁻¹ •
      (fun i => fractionRingDeriv (tateDiskDeriv p r_b) ((S w) i) +
        (Gb.map ιb *ᵥ (S w)) i) ∈ Wraw := Wraw.smul_mem _ h1
  have heq : S (fun i => algebraMap ℂ_[p] Fb c₀⁻¹ *
      fractionRingDeriv (tateDiskDeriv p r_b) (w i) + (H.map ιb *ᵥ w) i) =
      algebraMap ℂ_[p] Fb c₀⁻¹ •
        (fun i => fractionRingDeriv (tateDiskDeriv p r_b) ((S w) i) +
          (Gb.map ιb *ᵥ (S w)) i) := by
    ext i
    change algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) *
        (algebraMap ℂ_[p] Fb c₀⁻¹ * fractionRingDeriv (tateDiskDeriv p r_b) (w i) +
          (H.map ιb *ᵥ w) i) =
      algebraMap ℂ_[p] Fb c₀⁻¹ *
        (fractionRingDeriv (tateDiskDeriv p r_b)
          (algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) * w i) +
        (Gb.map ιb *ᵥ (fun j => algebraMap ℂ_[p] Fb (c₀ ^ (-(j.val : ℤ))) * w j)) i)
    have hDc : fractionRingDeriv (tateDiskDeriv p r_b)
        (algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) * w i) =
        algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) *
          fractionRingDeriv (tateDiskDeriv p r_b) (w i) := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero]
    rw [hDc, mul_add, mul_add]
    congr 1
    · ring
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum, H]
      refine Finset.sum_congr rfl fun j _ => ?_
      change algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) *
          (ιb ((c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) • Gb i j) * w j) = _
      rw [Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply ℂ_[p] (TateDisk p r_b) Fb]
      have hexp : c₀ ^ (-(i.val : ℤ)) * c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1) =
          c₀⁻¹ * c₀ ^ (-(j.val : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hc₀0, ← zpow_add₀ hc₀0]
        congr 1; omega
      have hmap_exp := congr_arg (algebraMap ℂ_[p] Fb) hexp
      rw [map_mul, map_mul] at hmap_exp
      calc algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) *
            (algebraMap ℂ_[p] Fb (c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) *
              ιb (Gb i j) * w j)
          = (algebraMap ℂ_[p] Fb (c₀ ^ (-(i.val : ℤ))) *
              algebraMap ℂ_[p] Fb (c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1))) *
              (ιb (Gb i j) * w j) := by ring
        _ = (algebraMap ℂ_[p] Fb c₀⁻¹ * algebraMap ℂ_[p] Fb (c₀ ^ (-(j.val : ℤ)))) *
              (ιb (Gb i j) * w j) := by rw [hmap_exp]
        _ = algebraMap ℂ_[p] Fb c₀⁻¹ *
              (ιb (Gb i j) * (algebraMap ℂ_[p] Fb (c₀ ^ (-(j.val : ℤ))) * w j)) := by ring
  change S _ ∈ Wraw
  rw [heq]; exact h2

private lemma restrict_tateFrac_invariant {p n d : ℕ} [Fact p.Prime]
    {r₁ r_b : PosReal} (hr_bc : r_b.val ≤ r₁.val)
    (G : Matrix (Fin n) (Fin n) (TateDisk p r₁))
    (I : Fin d → Fin n) (Mr₁ : Matrix (Fin n) (Fin d) (FractionRing (TateDisk p r₁)))
    (hMr₁_sub : Mr₁.submatrix I id = 1)
    (hMr₁_inv : ∀ c : Fin d,
      (fun i => formalFieldDeriv p (tateFracToFormal p r₁ (Mr₁ i c)) +
        (G.map (fun g => algebraMap (PowerSeries ℂ_[p]) (FormalField p)
          (TateDisk.toPowerSeries g)) *ᵥ (fun j => tateFracToFormal p r₁ (Mr₁ j c))) i) ∈
      Submodule.span (FormalField p)
        (Set.range fun k : Fin d => fun i => tateFracToFormal p r₁ (Mr₁ i k))) :
    let Fb := FractionRing (TateDisk p r_b)
    let Gb : Matrix (Fin n) (Fin n) (TateDisk p r_b) := G.map (TateDisk.restrict hr_bc)
    ∃ Wraw : Submodule Fb (Fin n → Fb),
      Module.finrank Fb Wraw = d ∧
      ∀ v ∈ Wraw, (fun i => fractionRingDeriv (tateDiskDeriv p r_b) (v i) +
        (Gb.map (algebraMap (TateDisk p r_b) Fb) *ᵥ v) i) ∈ Wraw := by
  let Fb := FractionRing (TateDisk p r_b)
  let ιb := algebraMap (TateDisk p r_b) Fb
  let resF : FractionRing (TateDisk p r₁) →ₐ[ℂ_[p]] Fb :=
    liftFractionAlgHom (TateDisk.restrict hr_bc) (TateDisk.restrict_injective hr_bc)
  let Mb : Matrix (Fin n) (Fin d) Fb := Mr₁.map resF
  have hMb_sub : Mb.submatrix I id = 1 := by
    ext a b
    have h := congr_fun (congr_fun hMr₁_sub a) b
    simp only [Mb, Matrix.submatrix_apply, Matrix.map_apply, id_eq, Matrix.one_apply] at h ⊢
    rw [h]; split_ifs <;> simp
  let Wraw : Submodule Fb (Fin n → Fb) :=
    Submodule.span Fb (Set.range fun c : Fin d => fun i => Mb i c)
  have hMb_li : LinearIndependent Fb (fun c : Fin d => fun i => Mb i c) := by
    rw [Fintype.linearIndependent_iff]
    intro x hx c
    have h := congr_fun hx (I c)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have hsub_c : ∀ k : Fin d, Mb (I c) k = if c = k then 1 else 0 := fun k => by
      simpa [Matrix.one_apply] using congr_fun (congr_fun hMb_sub c) k
    simp_rw [hsub_c, mul_ite, mul_one, mul_zero] at h
    simpa using h
  have hWraw_dim : Module.finrank Fb Wraw = d := by
    rw [finrank_span_eq_card hMb_li, Fintype.card_fin]
  let Gb : Matrix (Fin n) (Fin n) (TateDisk p r_b) := G.map (TateDisk.restrict hr_bc)
  have hcomp_formal : ∀ z : FractionRing (TateDisk p r₁),
      tateFracToFormal p r_b (resF z) = tateFracToFormal p r₁ z := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := TateDisk p r₁) z
    have hps : ∀ f : TateDisk p r₁,
        TateDisk.toPowerSeries (TateDisk.restrict hr_bc f) = TateDisk.toPowerSeries f :=
      fun f => by ext k; rfl
    change tateFracToFormal p r_b (resF (algebraMap (TateDisk p r₁) _ a /
        algebraMap (TateDisk p r₁) _ b)) =
      tateFracToFormal p r₁ (algebraMap (TateDisk p r₁) _ a / algebraMap (TateDisk p r₁) _ b)
    rw [map_div₀, map_div₀, map_div₀]
    dsimp only [resF]
    rw [liftFractionAlgHom_algebraMap, liftFractionAlgHom_algebraMap,
      tateFracToFormal_algebraMap, tateFracToFormal_algebraMap,
      tateFracToFormal_algebraMap, tateFracToFormal_algebraMap, hps a, hps b]
  have hD_formal : ∀ z : Fb,
      formalFieldDeriv p (tateFracToFormal p r_b z) =
        tateFracToFormal p r_b (fractionRingDeriv (tateDiskDeriv p r_b) z) :=
    fun z => fractionRingDeriv_liftFractionAlgHom TateDisk.toPowerSeries
      TateDisk.toPowerSeries_injective (fun f => eulerDerivPS_toPowerSeries f) z
  refine ⟨Wraw, hWraw_dim, fun v hv => ?_⟩
  refine Submodule.span_induction (p := fun v _ =>
    (fun i => fractionRingDeriv (tateDiskDeriv p r_b) (v i) + (Gb.map ιb *ᵥ v) i) ∈
      Wraw) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨c, rfl⟩
    have hinv_c := hMr₁_inv c
    rw [Submodule.mem_span_range_iff_exists_fun] at hinv_c
    obtain ⟨u, hu⟩ := hinv_c
    let lhs_b : Fin n → Fb := fun i =>
      fractionRingDeriv (tateDiskDeriv p r_b) (Mb i c) + (Gb.map ιb *ᵥ (fun j => Mb j c)) i
    have hlhs_f : ∀ i : Fin n, tateFracToFormal p r_b (lhs_b i) =
        ∑ k : Fin d, u k * tateFracToFormal p r_b (Mb i k) := fun i => by
      have hi := congr_fun hu.symm i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hi' : formalFieldDeriv p (tateFracToFormal p r_b (Mb i c)) +
          ∑ j : Fin n, algebraMap (PowerSeries ℂ_[p]) (FormalField p)
            (TateDisk.toPowerSeries (G i j)) * tateFracToFormal p r_b (Mb j c) =
          ∑ k : Fin d, u k * tateFracToFormal p r_b (Mb i k) := by
        simpa only [Mb, Matrix.map_apply, hcomp_formal, Matrix.mulVec, dotProduct] using hi
      rw [← hi']
      change tateFracToFormal p r_b (fractionRingDeriv (tateDiskDeriv p r_b) (Mb i c) +
          ∑ j : Fin n, ιb (TateDisk.restrict hr_bc (G i j)) * Mb j c) = _
      rw [map_add, ← hD_formal, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, show tateFracToFormal p r_b (ιb (TateDisk.restrict hr_bc (G i j))) =
        algebraMap (PowerSeries ℂ_[p]) (FormalField p) (TateDisk.toPowerSeries (G i j)) by
        rw [tateFracToFormal_algebraMap]; rfl]
    have hu_eq : ∀ k : Fin d, u k = tateFracToFormal p r_b (lhs_b (I k)) := fun k => by
      rw [hlhs_f (I k)]
      have hsub_k : ∀ l : Fin d, tateFracToFormal p r_b (Mb (I k) l) =
          if k = l then 1 else 0 := fun l => by
        have h := congr_fun (congr_fun hMb_sub k) l
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h
        rw [h]; split_ifs <;> simp
      simp_rw [hsub_k, mul_ite, mul_one, mul_zero]; simp
    have hlhs_eq : lhs_b = Mb *ᵥ (lhs_b ∘ I) := by
      ext i
      apply (tateFracToFormal p r_b).toRingHom.injective
      change tateFracToFormal p r_b (lhs_b i) = tateFracToFormal p r_b ((Mb *ᵥ (lhs_b ∘ I)) i)
      rw [hlhs_f i]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [hu_eq k, mul_comm]
    have hcol : lhs_b = ∑ k : Fin d, lhs_b (I k) • (fun i => Mb i k) := by
      ext i
      have hi := congr_fun hlhs_eq i
      rw [hi]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    change lhs_b ∈ Wraw
    rw [hcol]
    exact Wraw.sum_mem fun k _ => Wraw.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  · simp only [map_zero, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
    exact Wraw.zero_mem
  · intro x y _ _ hx hy
    have hadd : (fun i => fractionRingDeriv (tateDiskDeriv p r_b) ((x + y) i) +
        (Gb.map ιb *ᵥ (x + y)) i) =
        (fun i => fractionRingDeriv (tateDiskDeriv p r_b) (x i) + (Gb.map ιb *ᵥ x) i) +
          (fun i => fractionRingDeriv (tateDiskDeriv p r_b) (y i) + (Gb.map ιb *ᵥ y) i) := by
      ext i; simp only [Pi.add_apply, map_add, Matrix.mulVec_add]; ring
    rw [hadd]; exact Wraw.add_mem hx hy
  · intro a x hxW hx
    have hsmul : (fun i => fractionRingDeriv (tateDiskDeriv p r_b) ((a • x) i) +
        (Gb.map ιb *ᵥ (a • x)) i) =
        fractionRingDeriv (tateDiskDeriv p r_b) a • x +
          a • (fun i => fractionRingDeriv (tateDiskDeriv p r_b) (x i) + (Gb.map ιb *ᵥ x) i) := by
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Derivation.leibniz, Matrix.mulVec_smul, smul_eq_mul]
      ring
    rw [hsmul]; exact Wraw.add_mem (Wraw.smul_mem _ hxW) (Wraw.smul_mem _ hx)

/-- **Main Differential Irreducibility Theorem**: For any rank `n ≥ 2` and Dwork connection matrix
`G` over `TateDisk p (r_c ^ p)` satisfying (1) lower-shift Jordan residue `G(0) = G_0`,
(2) invertible Frobenius intertwining `A_p` on `r_c`, and (3) Eisenstein approximation after
diagonal shear `S = diag(c₀^{-i})` at radius `r_b ≤ r_c ^ p`, the differential module
`DiffMod.ofMatrix (overconvergentFieldDeriv p) (-G)` over `OverconvergentField p` is
**irreducible**. -/
theorem isDiffIrreducible_of_dwork_data
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    {r_c r_b : PosReal} (hr_c : 1 < r_c.val) (hr_b : 1 < r_b.val)
    (hr_bc : r_b.val ≤ (PosReal.pow r_c p).val)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_c p)))
    (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (hG0 : ∀ i j, (G i j).evalZero = jordanShiftMatrix ℂ_[p] n i j)
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le (Fact.out : p.Prime).one_le)
        (G k j))
    (c₀ α : ℂ_[p]) (hc₀ : 1 < ‖c₀‖) (hα : ‖α‖ * r_b.val = 1)
    (hApprox : ∀ i j,
      ‖(c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) • TateDisk.restrict hr_bc (G i j) -
        (jordanShiftMatrix ℂ_[p] n i j • (1 : TateDisk p r_b) +
          if i.val = 0 ∧ j.val = n - 1 then α • TateDisk.T else 0)‖ < 1) :
    IsDiffIrreducible (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow hr_c (Fact.out : p.Prime).pos))))) := by
  have hp : p.Prime := Fact.out
  let hr₁ : 1 < (PosReal.pow r_c p).val := PosReal.one_lt_pow hr_c hp.pos
  let _ := hr_b
  refine ⟨⟨fun _ => 0, fun _ => 1, fun h => zero_ne_one (congr_fun h ⟨0, by omega⟩)⟩, fun N => ?_⟩
  set d := Module.finrank (OverconvergentField p) N.toSubmodule
  have hd_le : d ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le N.toSubmodule
  by_cases hd0 : d = 0
  · left; apply DiffSubmodule.ext; exact Submodule.finrank_eq_zero.mp hd0
  · by_cases hdn : d = n
    · right; apply DiffSubmodule.ext
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdn)
    · exfalso
      have hd1 : 1 ≤ d := by omega
      have hd_lt : d < n := by omega
      have hNinv : ∀ v ∈ N.toSubmodule,
          (fun i => overconvergentFieldDeriv p (v i) +
            (G.map (ofTateDiskField (p := p) hr₁) *ᵥ v) i) ∈ N.toSubmodule := by
        intro v hv
        have hnab := N.nabla_mem hv
        have heq : (DiffMod.ofMatrix (overconvergentFieldDeriv p)
            (-(G.map (ofTateDiskField (p := p) hr₁)))).nabla v =
            fun i => overconvergentFieldDeriv p (v i) +
              (G.map (ofTateDiskField (p := p) hr₁) *ᵥ v) i := by
          ext i
          simp only [DiffMod.ofMatrix_nabla, Matrix.neg_apply, neg_mul,
            Finset.sum_neg_distrib, sub_neg_eq_add, Matrix.mulVec, dotProduct]
        rw [← heq]; exact hnab
      obtain ⟨I, Mr₁, hMr₁_sub, hMr₁_inv⟩ :=
        exists_tateDisk_basis_of_invariant hd1 hd_lt hr_c G A_p hG0 hAp0 hFrob
          N.toSubmodule rfl hNinv
      obtain ⟨Wraw, hWraw_dim, hWraw_inv⟩ :=
        restrict_tateFrac_invariant hr_bc G I Mr₁ hMr₁_sub hMr₁_inv
      obtain ⟨Wb, hWb_dim, hWb_inv⟩ :=
        shear_tateFrac_invariant hc₀ (G.map (TateDisk.restrict hr_bc)) Wraw hWraw_dim hWraw_inv
      exact not_exists_invariant_subspace_tateFrac hn hd1 hd_lt hc₀ hα
        (fun i j => (c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) • TateDisk.restrict hr_bc (G i j))
        hApprox Wb hWb_dim hWb_inv

/-- Semisimplicity corollary of `isDiffIrreducible_of_dwork_data`: every irreducible differential
module is semisimple. -/
theorem isDiffSemisimple_of_dwork_data
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    {r_c r_b : PosReal} (hr_c : 1 < r_c.val) (hr_b : 1 < r_b.val)
    (hr_bc : r_b.val ≤ (PosReal.pow r_c p).val)
    (G : Matrix (Fin n) (Fin n) (TateDisk p (PosReal.pow r_c p)))
    (A_p : Matrix (Fin n) (Fin n) (TateDisk p r_c))
    (hG0 : ∀ i j, (G i j).evalZero = jordanShiftMatrix ℂ_[p] n i j)
    (hAp0 : (A_p.map TateDisk.evalZero).det ≠ 0)
    (hFrob : ∀ i j, TateDisk.D (A_p i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G i k) * A_p k j =
      ∑ k, A_p i k * TateDisk.restrict (PosReal.le_pow hr_c.le (Fact.out : p.Prime).one_le)
        (G k j))
    (c₀ α : ℂ_[p]) (hc₀ : 1 < ‖c₀‖) (hα : ‖α‖ * r_b.val = 1)
    (hApprox : ∀ i j,
      ‖(c₀ ^ ((i.val : ℤ) - (j.val : ℤ) - 1)) • TateDisk.restrict hr_bc (G i j) -
        (jordanShiftMatrix ℂ_[p] n i j • (1 : TateDisk p r_b) +
          if i.val = 0 ∧ j.val = n - 1 then α • TateDisk.T else 0)‖ < 1) :
    IsDiffSemisimple (DiffMod.ofMatrix (overconvergentFieldDeriv p)
      (-(G.map (ofTateDiskField (p := p)
        (PosReal.one_lt_pow hr_c (Fact.out : p.Prime).pos))))) := by
  have hirr := isDiffIrreducible_of_dwork_data hn hr_c hr_b hr_bc G A_p hG0 hAp0 hFrob c₀ α hc₀
    hα hApprox
  intro N
  rcases hirr.2 N with rfl | rfl
  · exact ⟨⊤, by simp, by simp⟩
  · exact ⟨⊥, by simp, by simp⟩

end EisensteinIrred

end Dwork

end
