module

public import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
public import TauCeti.Analysis.Holder.Product
public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate.Basic

/-!
# Variable-Coefficient Parabolic Schauder Estimates on Time Slabs

This module develops the `IsUniformlyParabolic` predicate API for scalar Euclidean principal
coefficients on closed space-time slabs, trace-cutoff calculus for
`TauCeti.ParabolicC2HolderSpace`, sharp Euclidean coefficient operator-norm bounds, and the
bounded-horizon variable-coefficient parabolic Schauder estimates obtained by delegating to
`PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic`,
  `TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic.slabTimeShiftLIE`,
  `TauCeti.ParabolicC2HolderSpace.IsUniformlyParabolic.compLipschitz_slab`: uniform parabolicity
  of scalar Euclidean principal coefficients `a : ι → ι → HolderSpace α (slab t₀ t₁) ℝ` with
  bounds `0 < lam` and `Lam`, and its invariance under time translation and slab restriction.
* `TauCeti.ParabolicSpaceTime.timeShift`, `TauCeti.ParabolicSpaceTime.slabTimeShift`,
  `TauCeti.ParabolicC2HolderSpace.timeShiftLIE`
  (re-exported from `PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift`): isometric
  translations in the time variable on parabolic space-time and between closed time slabs.
* `TauCeti.ParabolicC2HolderSpace.spatialTrace_compParabolicC2Holder₂`,
  `TauCeti.ParabolicC2HolderSpace.spatialTrace_compParabolicC2Holder₂_lsmul`,
  `TauCeti.ParabolicC2HolderSpace.spatialTrace_compParabolicC2Holder₂_mul`,
  `TauCeti.ParabolicC2HolderSpace.norm_spatialTrace_compParabolicC2Holder₂_lsmul_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_spatialTrace_compParabolicC2Holder₂_mul_le`,
  `TauCeti.ParabolicC2HolderSpace.norm_valueL_compParabolicC2Holder₂_mul_le_of_mem_Icc`:
  commutation of spatial traces with pointwise bilinear operations, the sharp
  `36 * ‖χ‖ * ‖u(·, t)‖` trace-cutoff bounds, and value-norm contraction under `[0, 1]`-valued
  cutoffs.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL`,
`TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_of_isUniformlyParabolic`,
  `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_of_lower`: uniform
  unabsorbed, uniform coercive, and fixed-coefficient coercive variable-coefficient parabolic
  Schauder estimates on bounded horizons, delegated to
  `PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicEstimate`.
-/

public section
noncomputable section

open Set
open scoped NNReal

/-! ### Uniform parabolicity of Euclidean principal coefficients -/

namespace TauCeti.ParabolicC2HolderSpace

open ParabolicSpaceTime

section UniformParabolicity

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ}

/-- Scalar principal coefficients `a : ι → ι → HolderSpace α (slab t₀ t₁) ℝ` are uniformly
parabolic with positive lower constant `lam` and upper constant `Lam` if `0 < lam` and, at every
slab point `p` and direction `ξ`, the quadratic form of `Matrix.of (fun i j ↦ a i j p)` lies in
`[lam * ‖ξ‖ ^ 2, Lam * ‖ξ‖ ^ 2]`. -/
def IsUniformlyParabolic
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (lam Lam : ℝ) : Prop :=
  0 < lam ∧ ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ∧
      (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2

/-- Characterization of `IsUniformlyParabolic a lam Lam` by positivity `0 < lam` and pointwise
lower and upper quadratic-form bounds `lam * ‖ξ‖ ^ 2 ≤ Q_a(p, ξ) ≤ Lam * ‖ξ‖ ^ 2` on the slab. -/
@[grind =]
theorem isUniformlyParabolic_iff
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ} :
    IsUniformlyParabolic a lam Lam ↔
      0 < lam ∧ ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ∧
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 :=
  Iff.rfl

/-- Extract the strict positivity `0 < lam` from `IsUniformlyParabolic a lam Lam`. -/
theorem IsUniformlyParabolic.lam_pos
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) : 0 < lam := ha.1

/-- Extract the pointwise quadratic-form lower bound from `IsUniformlyParabolic a lam Lam`. -/
theorem IsUniformlyParabolic.lower_bound
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (ξ : EuclideanSpace ℝ ι) :
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ := (ha.2 p ξ).1

/-- Extract the pointwise quadratic-form upper bound from `IsUniformlyParabolic a lam Lam`. -/
theorem IsUniformlyParabolic.upper_bound
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (ξ : EuclideanSpace ℝ ι) :
    (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := (ha.2 p ξ).2

/-- Every uniformly parabolic coefficient matrix is pointwise degenerate elliptic. -/
theorem IsUniformlyParabolic.nonneg_quadraticForm
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁)
    (ξ : EuclideanSpace ℝ ι) : 0 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ :=
  (mul_nonneg ha.lam_pos.le (sq_nonneg ‖ξ‖)).trans (ha.lower_bound p ξ)

/-- Relaxing `(lam, Lam)` to `(lam', Lam')` with `0 < lam' ≤ lam` and `Lam ≤ Lam'` preserves
uniform parabolicity. -/
theorem IsUniformlyParabolic.mono
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam lam' Lam' : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (hlam' : 0 < lam') (h₁ : lam' ≤ lam) (h₂ : Lam ≤ Lam') :
    IsUniformlyParabolic a lam' Lam' :=
  ⟨hlam', fun p ξ ↦
    ⟨(mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖ξ‖)).trans (ha.lower_bound p ξ),
      (ha.upper_bound p ξ).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖ξ‖))⟩⟩

/-- Positive scalar multiples of uniformly parabolic coefficient matrices remain uniformly
parabolic with scaled constants. -/
theorem IsUniformlyParabolic.smul
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam s : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (hs : 0 < s) :
    IsUniformlyParabolic (fun i j ↦ s • a i j) (s * lam) (s * Lam) := by
  refine ⟨mul_pos hs ha.lam_pos, fun p ξ ↦ ?_⟩
  have hM : (Matrix.of fun i j ↦ (s • a i j) p) = s • Matrix.of fun i j ↦ a i j p := by
    ext i j; simp [HolderSpace.smul_apply]
  have hQ : (Matrix.of fun i j ↦ (s • a i j) p).toQuadraticForm' ξ =
      s * (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ := by
    rw [hM, Matrix.toQuadraticForm'_smul]; simp
  rw [hQ]
  exact ⟨by nlinarith [ha.lower_bound p ξ], by nlinarith [ha.upper_bound p ξ]⟩

/-- Convex combinations of uniformly parabolic coefficient matrices with common bounds `(lam, Lam)`
remain uniformly parabolic with the same bounds, as used along `(1 - θ) I + θ a`. -/
theorem IsUniformlyParabolic.convex_combination
    {a a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam θ : ℝ}
    (ha : IsUniformlyParabolic a lam Lam) (ha' : IsUniformlyParabolic a' lam Lam)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    IsUniformlyParabolic (fun i j ↦ (1 - θ) • a i j + θ • a' i j) lam Lam := by
  refine ⟨ha.lam_pos, fun p ξ ↦ ?_⟩
  have hM : (Matrix.of fun i j ↦ ((1 - θ) • a i j + θ • a' i j) p) =
      (1 - θ) • (Matrix.of fun i j ↦ a i j p) + θ • Matrix.of fun i j ↦ a' i j p := by
    ext i j; simp [HolderSpace.add_apply, HolderSpace.smul_apply]
  have hQ : (Matrix.of fun i j ↦ ((1 - θ) • a i j + θ • a' i j) p).toQuadraticForm' ξ =
      (1 - θ) * (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ +
        θ * (Matrix.of fun i j ↦ a' i j p).toQuadraticForm' ξ := by
    rw [hM, Matrix.toQuadraticForm'_add, Matrix.toQuadraticForm'_smul,
      Matrix.toQuadraticForm'_smul]; simp
  rw [hQ]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ₁
  constructor <;> nlinarith [ha.lower_bound p ξ, ha'.lower_bound p ξ,
    ha.upper_bound p ξ, ha'.upper_bound p ξ]

/-- Every bounded Hölder coefficient matrix satisfies an automatic quadratic-form upper bound
controlled by the sum of its entry Hölder norms. -/
theorem toQuadraticForm'_le_sum_norm_mul_sq
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι) :
    (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ (∑ i, ∑ j, ‖a i j‖) * ‖ξ‖ ^ 2 := by
  refine (PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq _ ξ).trans ?_
  refine mul_le_mul_of_nonneg_right ((PDE.norm_matrixBilinearForm_le_sum_abs _).trans ?_)
    (sq_nonneg ‖ξ‖)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simpa [Matrix.of_apply, Real.norm_eq_abs] using HolderSpace.norm_apply_le (a i j) p

/-- A positive lower ellipticity bound on bounded Hölder coefficients automatically implies
`IsUniformlyParabolic` with upper constant `∑ i, ∑ j, ‖a i j‖`. -/
theorem isUniformlyParabolic_of_lower_bound
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hlower : ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    IsUniformlyParabolic a lam (∑ i, ∑ j, ‖a i j‖) :=
  ⟨hlam, fun p ξ ↦ ⟨hlower p ξ, toQuadraticForm'_le_sum_norm_mul_sq a p ξ⟩⟩

/-- Existence form of automatic upper parabolicity from a positive lower quadratic-form bound. -/
theorem exists_isUniformlyParabolic_of_lower_bound
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hlower : ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ Lam : ℝ, IsUniformlyParabolic a lam Lam :=
  ⟨∑ i, ∑ j, ‖a i j‖, isUniformlyParabolic_of_lower_bound hlam hlower⟩

/-- The constant identity matrix defines a uniformly parabolic coefficient family with constants
`(1, 1)`. -/
theorem isUniformlyParabolic_one :
    IsUniformlyParabolic
      (fun i j ↦ HolderSpace.const (α := α)
        (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁) ((1 : Matrix ι ι ℝ) i j)) 1 1 := by
  refine ⟨one_pos, fun p ξ ↦ ?_⟩
  have hM : (Matrix.of fun i j ↦
      HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ ι) t₀ t₁)
        ((1 : Matrix ι ι ℝ) i j) p) = (1 : Matrix ι ι ℝ) := by ext i j; simp
  rw [hM, PDE.toQuadraticForm'_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Non-vacuity witness: on any finite index type, the identity coefficient family is
uniformly parabolic. -/
theorem exists_isUniformlyParabolic :
    ∃ a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ,
      IsUniformlyParabolic a 1 1 := ⟨_, isUniformlyParabolic_one⟩

/-- Non-tautology witness: on a nonempty slab over a nontrivial Euclidean space, the zero
coefficient family fails uniform parabolicity for all constants `(lam, Lam)`. -/
theorem exists_not_isUniformlyParabolic [Nontrivial ι] (ht : t₀ ≤ t₁) :
    ∃ a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ,
      ∀ lam Lam : ℝ, ¬ IsUniformlyParabolic a lam Lam := by
  refine ⟨0, fun lam Lam h ↦ ?_⟩
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  let p₀ : slab (E := EuclideanSpace ℝ ι) t₀ t₁ := slabMk 0 ⟨t₀, left_mem_Icc.2 ht⟩
  let ξ₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hξ : ‖ξ₀‖ = 1 := by simp [ξ₀]
  have hlow := h.lower_bound p₀ ξ₀
  have hzero : (Matrix.of fun i j ↦
      (0 : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) i j p₀) =
      (0 : ℝ) • (1 : Matrix ι ι ℝ) := by ext j k; simp
  rw [hzero, PDE.toQuadraticForm'_smul_one, zero_mul, hξ, one_pow, mul_one] at hlow
  linarith [h.lam_pos]

/-- Uniform parabolicity is preserved under restriction to a sub-slab `[a', b'] ⊆ [t₀, t₁]`
via `HolderSpace.compLipschitzL`. -/
theorem IsUniformlyParabolic.compLipschitz_slab
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ}
    {a' b' : ℝ} (hpar : IsUniformlyParabolic a lam Lam) (ha : t₀ ≤ a') (hb : b' ≤ t₁) :
    IsUniformlyParabolic
      (fun i j ↦ HolderSpace.compLipschitzL _
        (LipschitzWith.inclusion (slab_subset_slab ha hb)) (a i j))
      lam Lam :=
  ⟨hpar.lam_pos, fun q ξ ↦ by
    simpa using hpar.2 (inclusion (slab_subset_slab ha hb) q) ξ⟩

/-- Uniform parabolicity is preserved under isometric time translation of the slab. -/
theorem IsUniformlyParabolic.slabTimeShiftLIE {a' b' : ℝ} (s : ℝ)
    (ha : a' = t₀ - s) (hb : b' = t₁ - s)
    {aCoeff : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ} {lam Lam : ℝ}
    (hpar : IsUniformlyParabolic aCoeff lam Lam) :
    IsUniformlyParabolic
      (fun i j ↦ HolderSpace.slabTimeShiftLIE s ha hb (aCoeff i j))
      lam Lam :=
  ⟨hpar.lam_pos, fun p ξ ↦ by simpa using hpar.2 (slabTimeShift s ha hb p) ξ⟩

end UniformParabolicity

/-! ### Initial and fixed-time trace of cutoff products -/

section TraceCutoff

variable {α : ℝ≥0} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {a b : ℝ} {hab : a < b}

/-- Spatial trace commutes with any continuous bilinear operation lifted to
`ParabolicC2HolderSpace` and `CkHolderSpace 2`. -/
@[simp]
theorem spatialTrace_compParabolicC2Holder₂ (B : F →L[ℝ] G →L[ℝ] H) (hα : α ≤ 1)
    (u : ParabolicC2HolderSpace α E F hab) (v : ParabolicC2HolderSpace α E G hab)
    (t : Icc a b) :
    spatialTraceL t (B.compParabolicC2Holder₂ hα u v) =
      B.compCkHolder₂ hα (spatialTraceL t u) (spatialTraceL t v) := by ext x; simp

/-- Spatial trace commutes with pointwise scalar multiplication `χ • u` on
`ParabolicC2HolderSpace`. -/
theorem spatialTrace_compParabolicC2Holder₂_lsmul (hα : α ≤ 1)
    (χ : ParabolicC2HolderSpace α E ℝ hab) (u : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) :
    spatialTraceL t ((ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] F →L[ℝ] F).compParabolicC2Holder₂ hα χ u) =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).compCkHolder₂ hα
        (spatialTraceL t χ) (spatialTraceL t u) :=
  spatialTrace_compParabolicC2Holder₂ _ hα χ u t

/-- Spatial trace commutes with pointwise real multiplication `χ * u` on scalar
`ParabolicC2HolderSpace`. -/
theorem spatialTrace_compParabolicC2Holder₂_mul (hα : α ≤ 1)
    (χ u : ParabolicC2HolderSpace α E ℝ hab) (t : Icc a b) :
    spatialTraceL t ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u) =
      (ContinuousLinearMap.mul ℝ ℝ).compCkHolder₂ hα (spatialTraceL t χ) (spatialTraceL t u) :=
  spatialTrace_compParabolicC2Holder₂ _ hα χ u t

/-- Explicit spatial `C_b^{2,α}` norm bound for the trace of a cutoff product `χ • u`: since
`(2 + 7) * 2 ^ 2 = 36` and `‖spatialTraceL t χ‖ ≤ ‖χ‖`, the trace norm is at most
`36 * ‖χ‖ * ‖spatialTraceL t u‖`. -/
theorem norm_spatialTrace_compParabolicC2Holder₂_lsmul_le (hα : α ≤ 1)
    (χ : ParabolicC2HolderSpace α E ℝ hab) (u : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) :
    ‖spatialTraceL t ((ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] F →L[ℝ] F).compParabolicC2Holder₂ hα χ u)‖ ≤
      36 * ‖χ‖ * ‖spatialTraceL t u‖ := by
  rw [spatialTrace_compParabolicC2Holder₂_lsmul]
  have hprod := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).norm_compCkHolder₂_apply_le
    hα (spatialTraceL t χ) (spatialTraceL t u)
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have hχ : ‖spatialTraceL t χ‖ ≤ ‖χ‖ := χ.norm_spatialTraceL_le t
  calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).compCkHolder₂ hα
          (spatialTraceL t χ) (spatialTraceL t u)‖
      ≤ ((2 : ℕ) + 7) * 2 ^ (2 : ℕ) *
          ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ *
          ‖spatialTraceL t χ‖ * ‖spatialTraceL t u‖ := hprod
    _ ≤ ((2 : ℕ) + 7) * 2 ^ (2 : ℕ) * 1 * ‖χ‖ * ‖spatialTraceL t u‖ := by gcongr
    _ = 36 * ‖χ‖ * ‖spatialTraceL t u‖ := by ring

/-- Scalar specialization of the trace cutoff product bound for `ContinuousLinearMap.mul ℝ ℝ`:
`‖spatialTraceL t (χ * u)‖ ≤ 36 * ‖χ‖ * ‖spatialTraceL t u‖`. -/
theorem norm_spatialTrace_compParabolicC2Holder₂_mul_le (hα : α ≤ 1)
    (χ u : ParabolicC2HolderSpace α E ℝ hab) (t : Icc a b) :
    ‖spatialTraceL t ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u)‖ ≤
      36 * ‖χ‖ * ‖spatialTraceL t u‖ := by
  have h := norm_spatialTrace_compParabolicC2Holder₂_lsmul_le (F := ℝ) hα χ u t
  have heq : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = ContinuousLinearMap.mul ℝ ℝ := by
    ext; simp
  rwa [heq] at h

/-- Multiplying by a `[0, 1]`-valued cutoff does not increase the uniform value norm. -/
theorem norm_valueL_compParabolicC2Holder₂_mul_le_of_mem_Icc (hα : α ≤ 1)
    {χ : ParabolicC2HolderSpace α E ℝ hab} (hχ : ∀ q, χ q ∈ Icc 0 1)
    (u : ParabolicC2HolderSpace α E ℝ hab) :
    ‖valueL ((ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα χ u)‖ ≤ ‖valueL u‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun q ↦ ?_
  rw [valueL_apply, ContinuousLinearMap.compParabolicC2Holder₂_apply,
    ContinuousLinearMap.mul_apply', norm_mul, Real.norm_eq_abs (χ q), abs_of_nonneg (hχ q).1]
  exact (mul_le_of_le_one_left (norm_nonneg (u q)) (hχ q).2).trans
    ((valueL u).norm_coe_le_norm q)

end TraceCutoff

/-! ### Variable-coefficient parabolic Schauder estimates -/

section SchauderEstimates

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniform unabsorbed variable-coefficient parabolic Schauder estimate.** For `0 < α < 1`,
`0 < lam`, `Lam`, `K ≥ 0`, and `T_max ≥ 0`, there exists `C > 0` depending only on
`(ι, α, lam, Lam, K, T_max)` such that on every nondegenerate slab `[t₀, t₁]` with
`t₁ - t₀ ≤ T_max`, for all uniformly parabolic principal coefficients `a` with bounds `(lam, Lam)`,
all coefficient Hölder bounds `‖a i j‖ ≤ K`, `‖b i‖ ≤ K`, `‖c‖ ≤ K`, and every
`u ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht`,
`‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ + ‖u(·, t₀)‖ + ‖valueL u‖)`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_add_norm_valueL
    (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam K T_max : ℝ}
    (hlam : 0 < lam) (hK : 0 ≤ K) (hT_max : 0 ≤ T_max) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        IsUniformlyParabolic a lam Lam →
        (∀ i j, ‖a i j‖ ≤ K) →
        (∀ i, ‖b i‖ ≤ K) →
        ‖c‖ ≤ K →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add_valueL (ι := ι) hα₀ hα₁ hlam Lam hK hT_max
  exact ⟨C, hC, fun ht hT a b c ha ↦ hest ht hT a b c ha.lower_bound ha.upper_bound⟩

/-- **Uniform coercive variable-coefficient parabolic Schauder estimate.** Combining the unabsorbed
Schauder inequality with the whole-space parabolic maximum principle eliminates `‖valueL u‖`: for
`0 < α < 1`, `0 < lam`, `Lam`, `K ≥ 0`, and `T_max ≥ 0`, there exists `C > 0` depending only on
`(ι, α, lam, Lam, K, T_max)` such that whenever `t₁ - t₀ ≤ T_max`, `IsUniformlyParabolic a lam Lam`,
`‖a i j‖ ≤ K`, `‖b i‖ ≤ K`, `‖c‖ ≤ K`, and
`u ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht`,
`‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
  ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖)`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_of_isUniformlyParabolic
    (hα₀ : 0 < α) (hα₁ : α < 1) {lam Lam K T_max : ℝ}
    (hlam : 0 < lam) (hK : 0 ≤ K) (hT_max : 0 ≤ T_max) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        IsUniformlyParabolic a lam Lam →
        (∀ i j, ‖a i j‖ ≤ K) →
        (∀ i, ‖b i‖ ≤ K) →
        ‖c‖ ≤ K →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖) := by
  obtain ⟨C, hC, hest⟩ := exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate (ι := ι)
    hα₀ hα₁ hlam Lam hK hT_max
  exact ⟨C, hC, fun ht hT a b c ha ↦ hest ht hT a b c ha.lower_bound ha.upper_bound⟩

/-- **Fixed-coefficient coercive variable-coefficient parabolic Schauder estimate.** For fixed
bounded `α`-Hölder coefficients `a, b, c` (`0 < α < 1`) on `ℝⁿ × [t₀, t₁]` satisfying only a
positive lower quadratic-form bound
`lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ` (`0 < lam`), there exists
`C > 0` such that every `u ∈ ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht` satisfies
`‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
  ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖)`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_of_lower
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα₀ : 0 < α) (hα₁ : α < 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (p : slab (E := EuclideanSpace ℝ ι) t₀ t₁) (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
      ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα₁.le a b c u‖ +
        ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖) :=
  exists_norm_le_of_euclideanParabolicOperatorL ht hα₀ hα₁ hlam ha

end SchauderEstimates

end TauCeti.ParabolicC2HolderSpace
