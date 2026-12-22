/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Weighted Hilbert Sequence Spaces $\ell^2_w(\iota, X)$

This module equips `SequenceSpace.ScaledNorm r hr E` and `SequenceSpace.WeightedLp 2 w hw E`
with their canonical `InnerProductSpace 𝕜` structures whenever `E` is a `𝕜`-inner product space
(`𝕜 ∈ {ℝ, ℂ}`), yielding a Hilbert space whenever `E` is complete.

For scalar-valued weighted $\ell^2$ spaces `WeightedLp 2 w hw 𝕜`, the rescaled coordinate vectors
$u^{(i)} = w(i)^{-1} e^{(i)}(1)$ form a canonical `HilbertBasis ι 𝕜 (WeightedLp 2 w hw 𝕜)`,
and when `ι = ℕ` and `w i = 1` for `i < n`, zero-extension gives a linear isometry from
`EuclideanSpace 𝕜 (Fin n)` onto the closed support submodule
`WeightedLp.supportSubmodule 𝕜 {i : ℕ | i < n}`.

## Main declarations

* `SequenceSpace.ScaledNorm.instInner`, `SequenceSpace.ScaledNorm.instInnerProductSpace`,
  `SequenceSpace.ScaledNorm.inner_def`: scaled inner product `r ^ 2 * ⟪x.val, y.val⟫_𝕜`.
* `SequenceSpace.WeightedLp.instInner`, `SequenceSpace.WeightedLp.instInnerProductSpace`,
  `SequenceSpace.WeightedLp.inner_def`, `SequenceSpace.WeightedLp.hasSum_inner`,
  `SequenceSpace.WeightedLp.summable_inner`, `SequenceSpace.WeightedLp.inner_eq_tsum`,
  `SequenceSpace.WeightedLp.inner_single_left`, `SequenceSpace.WeightedLp.inner_single_right`,
  `SequenceSpace.WeightedLp.norm_sq_eq_tsum`: weighted $\ell^2$ inner product API.
* `SequenceSpace.WeightedLp.weightedUnitVec`,
  `SequenceSpace.WeightedLp.orthonormal_weightedUnitVec`,
  `SequenceSpace.WeightedLp.hilbertBasis`, `SequenceSpace.WeightedLp.coe_hilbertBasis`,
  `SequenceSpace.WeightedLp.hilbertBasis_repr_apply`,
  `SequenceSpace.WeightedLp.hasSum_weightedUnitVec`: canonical orthonormal Hilbert basis of
  `WeightedLp 2 w hw 𝕜`.
* `SequenceSpace.WeightedLp.finSupportLinearIsometry`,
  `SequenceSpace.WeightedLp.finSupportLinearIsometry_apply`,
  `SequenceSpace.WeightedLp.range_finSupportLinearIsometry`,
  `SequenceSpace.WeightedLp.finSupportEquiv`: isometric embedding of `EuclideanSpace 𝕜 (Fin n)`
  into `WeightedLp 2 w hw 𝕜` when `∀ i < n, w i = 1`.
* `SequenceSpace.WeightedLp.ofUnitIntervalSeq`,
  `SequenceSpace.WeightedLp.norm_sq_ofUnitIntervalSeq_le`,
  `SequenceSpace.WeightedLp.geomHalfWeight`,
  `SequenceSpace.WeightedLp.summable_geomHalfWeight_sq`,
  `SequenceSpace.WeightedLp.not_memℓp_constOneWeight_two`: Hilbert-cube inclusion and
  summability-weight sharpness witnesses.

## References

* Soon-Mo Jung, *Extension of isometries in real Hilbert spaces*, arXiv:2112.13563 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter Set
open scoped ENNReal BigOperators InnerProductSpace

namespace SequenceSpace

/-! ### Section 1: Scaled inner product wrapper -/

namespace ScaledNorm

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} {hr : 0 < r}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Canonical inner product `r ^ 2 * ⟪x.val, y.val⟫_𝕜` on `ScaledNorm r hr E`. -/
instance instInner : Inner 𝕜 (ScaledNorm r hr E) where
  inner x y := (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val, y.val⟫_𝕜

/-- Unfolding lemma for the inner product on `ScaledNorm r hr E`. -/
@[simp]
theorem inner_def (x y : ScaledNorm r hr E) :
    ⟪x, y⟫_𝕜 = (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val, y.val⟫_𝕜 :=
  rfl

/-- Diamond-free `InnerProductSpace 𝕜` instance on `ScaledNorm r hr E`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (ScaledNorm r hr E) where
  toNormedSpace := ScaledNorm.instNormedSpace
  toInner := ScaledNorm.instInner
  norm_sq_eq_re_inner x := by
    change (r * ‖x.val‖) ^ 2 = RCLike.re ((algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val, x.val⟫_𝕜)
    rw [mul_pow, norm_sq_eq_re_inner (𝕜 := 𝕜), ← RCLike.smul_re, Algebra.smul_def]
  conj_inner_symm x y := by
    change starRingEnd 𝕜 ((algebraMap ℝ 𝕜 (r ^ 2)) * ⟪y.val, x.val⟫_𝕜) =
      (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val, y.val⟫_𝕜
    rw [map_mul, RCLike.conj_ofReal, inner_conj_symm]
  add_left x y z := by
    change (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val + y.val, z.val⟫_𝕜 =
      (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val, z.val⟫_𝕜 +
        (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪y.val, z.val⟫_𝕜
    rw [inner_add_left, mul_add]
  smul_left x y c := by
    change (algebraMap ℝ 𝕜 (r ^ 2)) * ⟪c • x.val, y.val⟫_𝕜 =
      starRingEnd 𝕜 c * ((algebraMap ℝ 𝕜 (r ^ 2)) * ⟪x.val, y.val⟫_𝕜)
    rw [inner_smul_left, mul_left_comm]

end ScaledNorm

/-! ### Section 2: Weighted $\ell^2$ inner product space structure -/

namespace WeightedLp

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Weighted $\ell^2$ inner product on `WeightedLp 2 w hw E`, defined via `lp`. -/
instance instInner : Inner 𝕜 (WeightedLp 2 w hw E) where
  inner f g := ⟪f.toLp, g.toLp⟫_𝕜

/-- Unfolding lemma for the inner product on `WeightedLp 2 w hw E`. -/
theorem inner_def (f g : WeightedLp 2 w hw E) : ⟪f, g⟫_𝕜 = ⟪f.toLp, g.toLp⟫_𝕜 :=
  rfl

/-- Diamond-free `InnerProductSpace 𝕜` instance on `WeightedLp 2 w hw E`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (WeightedLp 2 w hw E) where
  toNormedSpace := WeightedLp.instNormedSpace
  toInner := WeightedLp.instInner
  norm_sq_eq_re_inner f := norm_sq_eq_re_inner (𝕜 := 𝕜) f.toLp
  conj_inner_symm f g := inner_conj_symm (𝕜 := 𝕜) f.toLp g.toLp
  add_left f₁ f₂ g := inner_add_left (𝕜 := 𝕜) f₁.toLp f₂.toLp g.toLp
  smul_left f g c := inner_smul_left (𝕜 := 𝕜) f.toLp g.toLp c

/-- The coordinatewise weighted inner products `(w i ^ 2) * ⟪f i, g i⟫_𝕜` sum to `⟪f, g⟫_𝕜`. -/
theorem hasSum_inner (f g : WeightedLp 2 w hw E) :
    HasSum (fun i ↦ (algebraMap ℝ 𝕜 (w i ^ 2)) * ⟪f i, g i⟫_𝕜) ⟪f, g⟫_𝕜 := by
  refine (lp.hasSum_inner (𝕜 := 𝕜) f.toLp g.toLp).congr_fun fun i ↦ ?_
  exact ScaledNorm.inner_def (f.toLp i) (g.toLp i)

/-- Summability of the coordinatewise weighted inner products `(w i ^ 2) * ⟪f i, g i⟫_𝕜`. -/
theorem summable_inner (f g : WeightedLp 2 w hw E) :
    Summable fun i ↦ (algebraMap ℝ 𝕜 (w i ^ 2)) * ⟪f i, g i⟫_𝕜 :=
  (hasSum_inner f g).summable

/-- Coordinate series formula for the inner product on `WeightedLp 2 w hw E`. -/
theorem inner_eq_tsum (f g : WeightedLp 2 w hw E) :
    ⟪f, g⟫_𝕜 = ∑' i, (algebraMap ℝ 𝕜 (w i ^ 2)) * ⟪f i, g i⟫_𝕜 :=
  (hasSum_inner f g).tsum_eq.symm

/-- Inner product of a single-coordinate vector `single 2 i x` on the left with `f`. -/
@[simp]
theorem inner_single_left [DecidableEq ι] (i : ι) (x : E) (f : WeightedLp 2 w hw E) :
    ⟪(single 2 i x : WeightedLp 2 w hw E), f⟫_𝕜 = (algebraMap ℝ 𝕜 (w i ^ 2)) * ⟪x, f i⟫_𝕜 := by
  change ⟪lp.single (E := fun j ↦ ScaledNorm (w j) (hw j) E) 2 i ⟨x⟩, f.toLp⟫_𝕜 =
    (algebraMap ℝ 𝕜 (w i ^ 2)) * ⟪x, f i⟫_𝕜
  rw [lp.inner_single_left, ScaledNorm.inner_def]
  rfl

/-- Inner product of `f` with a single-coordinate vector `single 2 i x` on the right. -/
@[simp]
theorem inner_single_right [DecidableEq ι] (f : WeightedLp 2 w hw E) (i : ι) (x : E) :
    ⟪f, (single 2 i x : WeightedLp 2 w hw E)⟫_𝕜 = (algebraMap ℝ 𝕜 (w i ^ 2)) * ⟪f i, x⟫_𝕜 := by
  have h := congrArg (starRingEnd 𝕜) (inner_single_left (𝕜 := 𝕜) (hw := hw) i x f)
  rw [inner_conj_symm, map_mul, RCLike.conj_ofReal, inner_conj_symm] at h
  exact h

/-- Squared norm formula `‖f‖ ^ 2 = ∑' i, w i ^ 2 * ‖f i‖ ^ 2` for `f : WeightedLp 2 w hw E`. -/
theorem norm_sq_eq_tsum (f : WeightedLp 2 w hw E) :
    ‖f‖ ^ 2 = ∑' i, w i ^ 2 * ‖f i‖ ^ 2 := by
  have h : HasSum (fun i ↦ (w i * ‖f i‖) ^ (2 : ℝ)) (‖f‖ ^ (2 : ℝ)) := by
    simpa using hasSum_mul_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num) f
  have h' : HasSum (fun i ↦ w i ^ 2 * ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
    rw [← Real.rpow_two ‖f‖]
    refine h.congr_fun fun i ↦ ?_
    rw [Real.rpow_two, mul_pow]
  exact h'.tsum_eq.symm

end InnerProduct

/-! ### Section 3: Canonical Hilbert basis of scalar-valued `WeightedLp 2 w hw 𝕜` -/

section Basis

variable (𝕜 : Type*) [RCLike 𝕜] {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i)

/-- The `i`-th normalized coordinate basis vector `w i⁻¹ • single 2 i 1` in `WeightedLp 2 w hw 𝕜`.
-/
def weightedUnitVec [DecidableEq ι] (i : ι) : WeightedLp 2 w hw 𝕜 :=
  (algebraMap ℝ 𝕜 (w i)⁻¹) • single 2 i (1 : 𝕜)

/-- Pointwise evaluation of `weightedUnitVec`. -/
@[simp, grind =]
theorem weightedUnitVec_apply [DecidableEq ι] (i j : ι) :
    weightedUnitVec 𝕜 w hw i j = if j = i then (algebraMap ℝ 𝕜 (w i)⁻¹) else 0 := by
  by_cases hji : j = i
  · subst hji
    simp [weightedUnitVec]
  · simp [weightedUnitVec, single_apply_ne i (1 : 𝕜) hji, hji]

/-- The family `weightedUnitVec 𝕜 w hw` is orthonormal in `WeightedLp 2 w hw 𝕜`. -/
theorem orthonormal_weightedUnitVec [DecidableEq ι] :
    Orthonormal 𝕜 (weightedUnitVec 𝕜 w hw) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [weightedUnitVec, inner_smul_left, RCLike.conj_ofReal]
  by_cases hij : i = j
  · subst hij
    rw [weightedUnitVec, inner_smul_right, inner_single_left, single_apply_self,
      RCLike.inner_apply, map_one, one_mul, mul_one]
    simp only [RCLike.algebraMap_eq_ofReal]
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    have hne : w i ≠ 0 := (hw i).ne'
    have hval : (w i)⁻¹ * ((w i)⁻¹ * w i ^ 2) = 1 := by field_simp [hne]
    rw [hval, RCLike.ofReal_one]
    simp
  · rw [weightedUnitVec, inner_smul_right, inner_single_left, single_apply_ne j (1 : 𝕜) hij,
      inner_zero_right, mul_zero, mul_zero, mul_zero]
    simp [hij]

/-- The span of `weightedUnitVec 𝕜 w hw` has trivial orthogonal complement in
`WeightedLp 2 w hw 𝕜`. -/
theorem orthogonal_span_weightedUnitVec_eq_bot [DecidableEq ι] :
    (Submodule.span 𝕜 (Set.range (weightedUnitVec 𝕜 w hw)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  ext i
  have hmem : weightedUnitVec 𝕜 w hw i ∈
      Submodule.span 𝕜 (Set.range (weightedUnitVec 𝕜 w hw)) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hzero : ⟪weightedUnitVec 𝕜 w hw i, f⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal _ f).mp hf _ hmem
  rw [weightedUnitVec, inner_smul_left, RCLike.conj_ofReal, inner_single_left,
    RCLike.inner_apply, map_one, mul_one, ← mul_assoc] at hzero
  simp only [RCLike.algebraMap_eq_ofReal] at hzero
  rw [← RCLike.ofReal_mul] at hzero
  have hwi : (w i)⁻¹ * w i ^ 2 = w i := by
    have hne : w i ≠ 0 := (hw i).ne'
    field_simp [hne]
  rw [hwi] at hzero
  have hwne : ((w i : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hw i).ne'
  exact (mul_eq_zero.mp hzero).resolve_left hwne

/-- The canonical Hilbert basis of `WeightedLp 2 w hw 𝕜` formed by the normalized coordinate
vectors `w i⁻¹ • single 2 i 1`. -/
def hilbertBasis [DecidableEq ι] : HilbertBasis ι 𝕜 (WeightedLp 2 w hw 𝕜) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_weightedUnitVec 𝕜 w hw)
    (orthogonal_span_weightedUnitVec_eq_bot 𝕜 w hw)

/-- The `i`-th vector of `WeightedLp.hilbertBasis 𝕜 w hw` is `weightedUnitVec 𝕜 w hw i`. -/
@[simp]
theorem coe_hilbertBasis [DecidableEq ι] (i : ι) :
    hilbertBasis 𝕜 w hw i = weightedUnitVec 𝕜 w hw i := by
  have h := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_weightedUnitVec 𝕜 w hw) (orthogonal_span_weightedUnitVec_eq_bot 𝕜 w hw)) i
  exact h

/-- The `i`-th Hilbert-basis coordinate of `f : WeightedLp 2 w hw 𝕜` is `w i * f i`. -/
@[simp]
theorem hilbertBasis_repr_apply [DecidableEq ι] (f : WeightedLp 2 w hw 𝕜) (i : ι) :
    (hilbertBasis 𝕜 w hw).repr f i = (algebraMap ℝ 𝕜 (w i)) * f i := by
  rw [HilbertBasis.repr_apply_apply, coe_hilbertBasis, weightedUnitVec, inner_smul_left,
    RCLike.conj_ofReal, inner_single_left, RCLike.inner_apply, map_one, mul_one, ← mul_assoc]
  simp only [RCLike.algebraMap_eq_ofReal]
  rw [← RCLike.ofReal_mul]
  have hne : w i ≠ 0 := (hw i).ne'
  have hwi : (w i)⁻¹ * w i ^ 2 = w i := by field_simp [hne]
  rw [hwi]

/-- Every `f : WeightedLp 2 w hw 𝕜` is the unconditional sum of `(w i * f i) • weightedUnitVec i`.
-/
theorem hasSum_weightedUnitVec [DecidableEq ι] (f : WeightedLp 2 w hw 𝕜) :
    HasSum (fun i ↦ ((algebraMap ℝ 𝕜 (w i)) * f i) • weightedUnitVec 𝕜 w hw i) f := by
  simpa only [coe_hilbertBasis, hilbertBasis_repr_apply] using (hilbertBasis 𝕜 w hw).hasSum_repr f

/-- Every `f : WeightedLp 2 w hw 𝕜` is the unconditional sum of `f i • single 2 i 1`. -/
theorem hasSum_single_smul [DecidableEq ι] (f : WeightedLp 2 w hw 𝕜) :
    HasSum (fun i ↦ f i • (single 2 i (1 : 𝕜) : WeightedLp 2 w hw 𝕜)) f := by
  refine (hasSum_weightedUnitVec 𝕜 w hw f).congr_fun fun i ↦ ?_
  rw [weightedUnitVec, smul_smul, mul_assoc, mul_comm (f i), ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (hw i).ne', map_one, one_mul]

end Basis

/-! ### Section 4: Euclidean subspaces on unit-weight initial segments -/

section Euclidean

variable (𝕜 : Type*) [RCLike 𝕜] {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)

/-- Zero-extension linear map from `EuclideanSpace 𝕜 (Fin n)` into `WeightedLp 2 w hw 𝕜`. -/
def finSupportLM (n : ℕ) : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] WeightedLp 2 w hw 𝕜 where
  toFun y := ofMemℓp (fun i ↦ if h : i < n then y ⟨i, h⟩ else 0) (by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range n) fun i hi ↦ ?_
    have hge : ¬ i < n := by simpa [Finset.mem_range] using hi
    simp [hge])
  map_add' x y := by
    ext i
    by_cases hi : i < n <;> simp [hi]
  map_smul' c x := by
    ext i
    by_cases hi : i < n <;> simp [hi]

/-- Pointwise evaluation of `finSupportLM`. -/
@[simp, grind =]
theorem finSupportLM_apply {n : ℕ} (y : EuclideanSpace 𝕜 (Fin n)) (i : ℕ) :
    finSupportLM 𝕜 hw n y i = if h : i < n then y ⟨i, h⟩ else 0 :=
  rfl

/-- When `w i = 1` for all `i < n`, `finSupportLM` is a linear isometry
`EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] WeightedLp 2 w hw 𝕜`. -/
def finSupportLinearIsometry {n : ℕ} (hw1 : ∀ i < n, w i = 1) :
    EuclideanSpace 𝕜 (Fin n) →ₗᵢ[𝕜] WeightedLp 2 w hw 𝕜 where
  toLinearMap := finSupportLM 𝕜 hw n
  norm_map' y := by
    have hsq : ‖finSupportLM 𝕜 hw n y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_eq_tsum, EuclideanSpace.norm_sq_eq]
      have htsum : ∑' i : ℕ, w i ^ 2 * ‖finSupportLM 𝕜 hw n y i‖ ^ 2 =
          ∑ i ∈ Finset.range n, w i ^ 2 * ‖finSupportLM 𝕜 hw n y i‖ ^ 2 := by
        refine tsum_eq_sum fun i hi ↦ ?_
        have hge : ¬ i < n := by simpa [Finset.mem_range] using hi
        simp [finSupportLM_apply, hge]
      rw [htsum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt, hw1 i.val i.isLt]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Pointwise evaluation of `finSupportLinearIsometry`. -/
@[simp, grind =]
theorem finSupportLinearIsometry_apply {n : ℕ} (hw1 : ∀ i < n, w i = 1)
    (y : EuclideanSpace 𝕜 (Fin n)) (i : ℕ) :
    finSupportLinearIsometry 𝕜 hw hw1 y i = if h : i < n then y ⟨i, h⟩ else 0 :=
  rfl

/-- The range of `finSupportLinearIsometry` is `supportSubmodule 𝕜 {i : ℕ | i < n}`. -/
@[simp]
theorem range_finSupportLinearIsometry {n : ℕ} (hw1 : ∀ i < n, w i = 1) :
    LinearMap.range (finSupportLinearIsometry 𝕜 hw hw1).toLinearMap =
      supportSubmodule (p := 2) (w := w) (hw := hw) (X := 𝕜) 𝕜 {i : ℕ | i < n} := by
  ext f
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, mem_supportSubmodule_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl⟩ i hi
    simp [hi]
  · intro hf
    refine ⟨(WithLp.equiv 2 (Fin n → 𝕜)).symm (fun i ↦ f i.val), ?_⟩
    ext i
    by_cases hi : i < n
    · simp [hi]
    · simpa [hi] using (hf i hi).symm

/-- Linear isometric equivalence between `EuclideanSpace 𝕜 (Fin n)` and the initial-segment
support submodule `supportSubmodule 𝕜 {i : ℕ | i < n}` when `∀ i < n, w i = 1`. -/
def finSupportEquiv {n : ℕ} (hw1 : ∀ i < n, w i = 1) :
    EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜]
      supportSubmodule (p := 2) (w := w) (hw := hw) (X := 𝕜) 𝕜 {i : ℕ | i < n} :=
  (finSupportLinearIsometry 𝕜 hw hw1).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (range_finSupportLinearIsometry 𝕜 hw hw1))

/-- Value of `finSupportEquiv` inside `WeightedLp 2 w hw 𝕜`. -/
@[simp]
theorem coe_finSupportEquiv {n : ℕ} (hw1 : ∀ i < n, w i = 1)
    (y : EuclideanSpace 𝕜 (Fin n)) :
    ((finSupportEquiv 𝕜 hw hw1 y :
      supportSubmodule (p := 2) (w := w) (hw := hw) (X := 𝕜) 𝕜 {i : ℕ | i < n}) :
      WeightedLp 2 w hw 𝕜) = finSupportLinearIsometry 𝕜 hw hw1 y :=
  rfl

end Euclidean

/-! ### Section 5: Hilbert-cube embedding and summability-weight witnesses -/

section Witnesses

/-- Embed any sequence `x : ℕ → ℝ` taking values in `[0, 1]` into `WeightedLp 2 w hw ℝ` whenever
`∑ i, w i ^ 2 < ∞`. -/
def ofUnitIntervalSeq {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (hsum : Summable fun i ↦ w i ^ 2)
    (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : WeightedLp 2 w hw ℝ :=
  ofSummableRpow x (by norm_num) <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) hsum
    have hxi : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩
    have hsq : ‖x i‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs]
      calc |x i| ^ 2 ≤ 1 ^ 2 := by gcongr
        _ = 1 := one_pow 2
    simpa using mul_le_mul_of_nonneg_left hsq (sq_nonneg (w i))

/-- Coordinate evaluation of `ofUnitIntervalSeq`. -/
@[simp, grind =]
theorem ofUnitIntervalSeq_apply {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : Summable fun i ↦ w i ^ 2) (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) : ofUnitIntervalSeq hw hsum x hx i = x i :=
  rfl

/-- Uniform squared-norm bound `‖ofUnitIntervalSeq hw hsum x hx‖ ^ 2 ≤ ∑' i, w i ^ 2`. -/
theorem norm_sq_ofUnitIntervalSeq_le {w : ℕ → ℝ} (hw : ∀ i, 0 < w i)
    (hsum : Summable fun i ↦ w i ^ 2) (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ‖ofUnitIntervalSeq hw hsum x hx‖ ^ 2 ≤ ∑' i, w i ^ 2 := by
  rw [norm_sq_eq_tsum]
  have hsum_f : Summable fun i ↦ w i ^ 2 * ‖ofUnitIntervalSeq hw hsum x hx i‖ ^ 2 := by
    refine (summable_mul_norm_rpow (p := (2 : ℝ≥0∞)) (by norm_num)
      (ofUnitIntervalSeq hw hsum x hx)).congr fun i ↦ ?_
    simp [mul_pow]
  refine hsum_f.tsum_le_tsum (fun i ↦ ?_) hsum
  have hxi : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩
  have hsq : ‖ofUnitIntervalSeq hw hsum x hx i‖ ^ 2 ≤ 1 := by
    rw [ofUnitIntervalSeq_apply, Real.norm_eq_abs]
    calc |x i| ^ 2 ≤ 1 ^ 2 := by gcongr
      _ = 1 := one_pow 2
  simpa using mul_le_mul_of_nonneg_left hsq (sq_nonneg (w i))

/-- Geometric weight `n ↦ (1 / 2 : ℝ) ^ (n + 1)` with square sum `1 / 3`. -/
def geomHalfWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

/-- Strict positivity of `geomHalfWeight`. -/
theorem geomHalfWeight_pos (n : ℕ) : 0 < geomHalfWeight n := by
  rw [geomHalfWeight]
  positivity

/-- Square-summability of `geomHalfWeight` with exact sum `1 / 3`. -/
theorem hasSum_geomHalfWeight_sq : HasSum (fun n ↦ geomHalfWeight n ^ 2) (1 / 3 : ℝ) := by
  have hterm : (fun n : ℕ ↦ geomHalfWeight n ^ 2) = fun n ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
    ext n
    rw [geomHalfWeight, pow_add, pow_one, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num [mul_comm]
  rw [hterm]
  have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hmul := hgeo.mul_left (1 / 4 : ℝ)
  norm_num at hmul
  exact hmul

/-- Summability of `geomHalfWeight ^ 2`. -/
theorem summable_geomHalfWeight_sq : Summable fun n ↦ geomHalfWeight n ^ 2 :=
  hasSum_geomHalfWeight_sq.summable

/-- Sharpness witness: under the non-square-summable unit weight `constOneWeight`, the constant
unit-interval sequence `fun _ ↦ 1` does not belong to `ℓ²_w`. -/
theorem not_memℓp_constOneWeight_two :
    ¬ Memℓp (fun n : ℕ ↦ constOneWeight n * ‖(1 : ℝ)‖) 2 := by
  intro hmem
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hmem
  have htend := hmem.tendsto_atTop_zero
  have hw1 : ∀ n : ℕ, constOneWeight n = 1 := fun _ ↦ rfl
  have hconst : (fun n : ℕ ↦ ‖constOneWeight n * ‖(1 : ℝ)‖‖ ^ (2 : ℝ≥0∞).toReal) =
      fun _ ↦ (1 : ℝ) := by
    ext n
    simp [hw1 n]
  rw [hconst] at htend
  have hzero : (0 : ℝ) = 1 := tendsto_nhds_unique htend tendsto_const_nhds
  norm_num at hzero

end Witnesses

end WeightedLp

end SequenceSpace
