module

public import PaperLib.Geometry.Finsler.LorentzFinsler.EulerHomogeneity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# Basic Finsler Geometry, Fundamental Tensors, Pullbacks, and Coordinate Jets

Foundational Finsler geometry on real normed spaces and Euclidean coordinate spaces modeled
directly via canonical functions `F : E → ℝ` and `F : E → E → ℝ` and pure-`Prop` predicates.

## Main declarations

- **Fundamental tensor & matrix**: `halfSq`, `fundamentalTensor`, `fundamentalTensor_symm`,
  `fundamentalTensor_comp_continuousLinearMap`, `fundamentalMatrix`,
  `dotProduct_mulVec_fundamentalMatrix`, `fundamentalMatrix_posDef_iff`.
- **Minkowski norms & Finsler metrics**: `IsMinkowskiNorm`,
  `IsMinkowskiNorm.fundamentalTensor_apply_self_self`, `IsMinkowskiNorm.comp_continuousLinearMap`,
  `IsFinslerMetricAt`, `IsFinslerMetricOn`, `IsFinslerMetric`, `IsSmoothFinslerMetricOn`,
  `IsSmoothFinslerMetric`, `isSmoothFinslerMetric_const`.
- **Immersions & pullback**: `IsImmersionAt`, `IsImmersionOn`, `pullback`,
  `IsMinkowskiNorm.pullback_at`, `IsFinslerMetricOn.pullback`, `IsSmoothFinslerMetricOn.pullback`.
- **Coordinate jets, Gram matrix & normal**: `jacobianMatrix`, `partialDeriv`, `partialDeriv2`,
  `jetGramMatrix`, `jetAreaElement`, `surfaceNormalCross`, `exists_surfaceNormalCross_decomp`.
- **Witnesses**: `isMinkowskiNorm_norm`, `isSmoothFinslerMetric_euclidean`,
  `not_isMinkowskiNorm_zero`, `not_isMinkowskiNorm_abs_coord`.

## References

* Alexandru Oana, *Ricci identities of the Liouville d-vector fields z^(1)alpha and z^(2)alpha*,
  arXiv:1207.6510 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Set Matrix PaperLib
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. Fundamental Tensor and Coordinate Matrix -/

section HalfSq

variable {E : Type*}

/-- The squared-energy functional `(1 / 2) * F y ^ 2` associated to `F : E → ℝ`. -/
noncomputable def halfSq (F : E → ℝ) (y : E) : ℝ := (1 / 2 : ℝ) * F y ^ 2

/-- Definitional formula for `FinslerGeometry.halfSq`. -/
theorem halfSq_def (F : E → ℝ) : halfSq F = fun y ↦ (1 / 2 : ℝ) * F y ^ 2 := rfl

/-- Pointwise evaluation of `FinslerGeometry.halfSq`. -/
@[simp, grind =]
theorem halfSq_apply (F : E → ℝ) (y : E) : halfSq F y = 2⁻¹ * F y ^ 2 := by simp [halfSq]

/-- The squared-energy functional `halfSq F` is everywhere nonnegative. -/
theorem halfSq_nonneg (F : E → ℝ) (y : E) : 0 ≤ halfSq F y := by rw [halfSq_apply]; positivity

/-- Doubling `halfSq F y` recovers `F y ^ 2`. -/
@[grind =]
theorem two_mul_halfSq (F : E → ℝ) (y : E) : 2 * halfSq F y = F y ^ 2 := by rw [halfSq_apply]; ring

end HalfSq

section FundamentalTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness of `F` at `y` implies smoothness of `halfSq F` at `y` of the same order. -/
theorem contDiffAt_halfSq {F : E → ℝ} {y : E} {k : WithTop ℕ∞} (hF : ContDiffAt ℝ k F y) :
    ContDiffAt ℝ k (halfSq F) y := contDiffAt_const.mul (hF.pow 2)

/-- Smoothness of `F` on `s` implies smoothness of `halfSq F` on `s` of the same order. -/
theorem contDiffOn_halfSq {F : E → ℝ} {s : Set E} {k : WithTop ℕ∞} (hF : ContDiffOn ℝ k F s) :
    ContDiffOn ℝ k (halfSq F) s := contDiffOn_const.mul (hF.pow 2)

/-- Positive `1`-homogeneity of `F` on `C` implies positive `2`-homogeneity of `halfSq F` on `C`. -/
theorem isPosHomogeneousOn_halfSq {C : Set E} {F : E → ℝ}
    (hF : LorentzFinsler.IsPosHomogeneousOn 1 C F) :
    LorentzFinsler.IsPosHomogeneousOn 2 C (halfSq F) := by
  simpa only [halfSq_def, smul_eq_mul, mul_one] using hF.sq.const_smul (1 / 2 : ℝ)

/-- Coordinate-free *fundamental tensor* `LorentzFinsler.fundamentalTensor (halfSq F) y`. -/
noncomputable def fundamentalTensor (F : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LorentzFinsler.fundamentalTensor (halfSq F) y

/-- Definitional formula for `FinslerGeometry.fundamentalTensor`. -/
theorem fundamentalTensor_def (F : E → ℝ) (y : E) :
    fundamentalTensor F y = LorentzFinsler.fundamentalTensor (halfSq F) y := rfl

/-- Evaluation of `FinslerGeometry.fundamentalTensor` on a pair of vectors `u, v : E`. -/
@[grind =]
theorem fundamentalTensor_apply (F : E → ℝ) (y u v : E) :
    fundamentalTensor F y u v = fderiv ℝ (fderiv ℝ (halfSq F)) y u v := rfl

/-- **Schwarz Symmetry.** `fundamentalTensor F y` is symmetric when `halfSq F` is `C^2` at `y`. -/
theorem fundamentalTensor_symm {F : E → ℝ} {y : E} (hF : ContDiffAt ℝ 2 (halfSq F) y)
    (u v : E) : fundamentalTensor F y u v = fundamentalTensor F y v u :=
  LorentzFinsler.fundamentalTensor_symm hF u v

/-- **Linear Precomposition Chain Rule.** Precomposing `F : E → ℝ` with a continuous linear map
`L : V →L[ℝ] E` pulls back the fundamental tensor bilinearly when `halfSq F` is `C^2` at `L y`. -/
theorem fundamentalTensor_comp_continuousLinearMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : E → ℝ} (L : V →L[ℝ] E) {y : V}
    (hF : ContDiffAt ℝ 2 (halfSq F) (L y)) (u v : V) :
    fundamentalTensor (F ∘ L) y u v = fundamentalTensor F (L y) (L u) (L v) := by
  let g : E → ℝ := halfSq F
  obtain ⟨s, hs, hcs⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  have heq : fderiv ℝ (g ∘ L) =ᶠ[𝓝 y] fun w ↦ (fderiv ℝ g (L w)).comp L := by
    filter_upwards [L.continuous.continuousAt.eventually
      ((hcs.differentiableOn two_ne_zero).eventually_differentiableAt hs)] with w hw
    exact (hw.hasFDerivAt.comp w L.hasFDerivAt).fderiv
  let T : (E →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ V E ℝ).flip L
  have hdfg : DifferentiableAt ℝ (fderiv ℝ g) (L y) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hf2 : fderiv ℝ (fderiv ℝ (g ∘ L)) y = T.comp ((fderiv ℝ (fderiv ℝ g) (L y)).comp L) := by
    rw [heq.fderiv_eq]; exact (T.hasFDerivAt.comp y (hdfg.hasFDerivAt.comp y L.hasFDerivAt)).fderiv
  change fderiv ℝ (fderiv ℝ (g ∘ L)) y u v = fderiv ℝ (fderiv ℝ g) (L y) (L u) (L v)
  rw [hf2]; rfl

end FundamentalTensor

section FundamentalMatrix

variable {n : ℕ}

private theorem euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

section Explicit

variable (F : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))

/-- Coordinate matrix of `fundamentalTensor F y` in the standard basis of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fundamentalMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    fundamentalTensor F y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional formula for `FinslerGeometry.fundamentalMatrix`. -/
theorem fundamentalMatrix_def : fundamentalMatrix F y = Matrix.of fun i j ↦
    fundamentalTensor F y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Coordinate entry formula for `FinslerGeometry.fundamentalMatrix`. -/
@[simp, grind =]
theorem fundamentalMatrix_apply (i j : Fin n) : fundamentalMatrix F y i j =
    fundamentalTensor F y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl

/-- Bilinear evaluation of `fundamentalMatrix F y` matches `fundamentalTensor F y`. -/
theorem dotProduct_mulVec_fundamentalMatrix_bilinear (u v : Fin n → ℝ) :
    u ⬝ᵥ (fundamentalMatrix F y *ᵥ v) =
      fundamentalTensor F y (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  conv_rhs =>
    rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 u),
      euclideanSpace_eq_sum_single (WithLp.toLp 2 v)]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, dotProduct, mulVec,
    fundamentalMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic-form evaluation of `fundamentalMatrix F y` matches `fundamentalTensor F y`. -/
theorem dotProduct_mulVec_fundamentalMatrix (v : Fin n → ℝ) :
    v ⬝ᵥ (fundamentalMatrix F y *ᵥ v) =
      fundamentalTensor F y (WithLp.toLp 2 v) (WithLp.toLp 2 v) :=
  dotProduct_mulVec_fundamentalMatrix_bilinear F y v v

end Explicit

/-- Symmetry of the coordinate fundamental matrix when `halfSq F` is `C^2` at `y`. -/
theorem fundamentalMatrix_isSymm {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 (halfSq F) y) :
    (fundamentalMatrix F y).IsSymm := by
  ext i j; simp only [transpose_apply, fundamentalMatrix_apply]
  exact fundamentalTensor_symm hF _ _

/-- Positive definiteness of `fundamentalMatrix F y` is equivalent to strict positivity of
`w ↦ fundamentalTensor F y w w` off `0` whenever `halfSq F` is `C^2` at `y`. -/
theorem fundamentalMatrix_posDef_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 (halfSq F) y) :
    (fundamentalMatrix F y).PosDef ↔ ∀ w ≠ 0, 0 < fundamentalTensor F y w w := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h w hw
    have hof : w.ofLp ≠ 0 := fun h0 ↦ hw (WithLp.ofLp_injective 2 h0)
    simpa only [star_trivial, dotProduct_mulVec_fundamentalMatrix, WithLp.toLp_ofLp] using h.2 hof
  · intro h
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact (fundamentalMatrix_isSymm hF).eq
    · have hto : WithLp.toLp 2 v ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
      simpa only [star_trivial, dotProduct_mulVec_fundamentalMatrix] using h _ hto

end FundamentalMatrix

/-! ### 2. Minkowski Norms and Finsler Metrics -/

section MinkowskiNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A functional `F : E → ℝ` is a *Minkowski norm* if it is nonnegative, vanishes at `0`, is
strictly positive off `0`, positively `1`-homogeneous on `{0}ᶜ`, `C^∞` on `{0}ᶜ`, and has strictly
positive-definite fundamental tensor off `0`. -/
def IsMinkowskiNorm (F : E → ℝ) : Prop :=
  (∀ y, 0 ≤ F y) ∧ F 0 = 0 ∧ (∀ y ≠ 0, 0 < F y) ∧
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F ∧
    ContDiffOn ℝ ∞ F ({(0 : E)}ᶜ : Set E) ∧
    ∀ y ≠ 0, ∀ w ≠ 0, 0 < fundamentalTensor F y w w

/-- Definitional formula for `FinslerGeometry.IsMinkowskiNorm`. -/
theorem isMinkowskiNorm_def (F : E → ℝ) : IsMinkowskiNorm F =
    ((∀ y, 0 ≤ F y) ∧ F 0 = 0 ∧ (∀ y ≠ 0, 0 < F y) ∧
      LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F ∧
      ContDiffOn ℝ ∞ F ({(0 : E)}ᶜ : Set E) ∧
      ∀ y ≠ 0, ∀ w ≠ 0, 0 < fundamentalTensor F y w w) := rfl

section MinkowskiNormLemmas

variable {F : E → ℝ}

/-- Characterization of `FinslerGeometry.IsMinkowskiNorm`. -/
@[grind =]
theorem isMinkowskiNorm_iff : IsMinkowskiNorm F ↔
    (∀ y, 0 ≤ F y) ∧ F 0 = 0 ∧ (∀ y ≠ 0, 0 < F y) ∧
      LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F ∧
      ContDiffOn ℝ ∞ F ({(0 : E)}ᶜ : Set E) ∧
      ∀ y ≠ 0, ∀ w ≠ 0, 0 < fundamentalTensor F y w w := Iff.rfl

/-- A Minkowski norm is everywhere nonnegative. -/
theorem IsMinkowskiNorm.nonneg (hF : IsMinkowskiNorm F) (y : E) : 0 ≤ F y := hF.1 y

/-- A Minkowski norm vanishes at `0`. -/
theorem IsMinkowskiNorm.map_zero (hF : IsMinkowskiNorm F) : F 0 = 0 := hF.2.1

/-- A Minkowski norm is strictly positive at every nonzero vector. -/
theorem IsMinkowskiNorm.pos_of_ne_zero (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0) :
    0 < F y := hF.2.2.1 y hy

/-- A Minkowski norm vanishes at `y` if and only if `y = 0`. -/
theorem IsMinkowskiNorm.eq_zero_iff (hF : IsMinkowskiNorm F) {y : E} : F y = 0 ↔ y = 0 :=
  ⟨fun hy ↦ by_contra fun hne ↦ (hF.pos_of_ne_zero hne).ne' hy, fun h ↦ h ▸ hF.map_zero⟩

/-- Positive `1`-homogeneity of a Minkowski norm on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.isPosHomogeneousOn (hF : IsMinkowskiNorm F) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : E)}ᶜ : Set E) F := hF.2.2.2.1

/-- A Minkowski norm scales linearly under strictly positive scalar multiplication. -/
theorem IsMinkowskiNorm.smul_pos (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 < t) (y : E) :
    F (t • y) = t * F y := by
  by_cases hy : y = 0
  · subst hy; rw [smul_zero, hF.map_zero, mul_zero]
  · simpa only [Real.rpow_one, smul_eq_mul] using hF.isPosHomogeneousOn hy ht

/-- A Minkowski norm scales linearly under nonnegative scalar multiplication. -/
theorem IsMinkowskiNorm.smul_nonneg (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    F (t • y) = t * F y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, zero_mul, hF.map_zero]
  · exact hF.smul_pos ht_pos y

/-- A Minkowski norm is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ F ({(0 : E)}ᶜ : Set E) := hF.2.2.2.2.1

/-- The squared-energy functional `halfSq F` of a Minkowski norm is `C^∞` on `{0}ᶜ`. -/
theorem IsMinkowskiNorm.contDiffOn_halfSq (hF : IsMinkowskiNorm F) :
    ContDiffOn ℝ ∞ (halfSq F) ({(0 : E)}ᶜ : Set E) :=
  FinslerGeometry.contDiffOn_halfSq hF.contDiffOn

/-- The squared-energy functional `halfSq F` of a Minkowski norm is `C^∞` at every nonzero `y`. -/
theorem IsMinkowskiNorm.contDiffAt_halfSq (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (halfSq F) y :=
  hF.contDiffOn_halfSq.contDiffAt (isOpen_compl_singleton.mem_nhds hy)

/-- The fundamental tensor of a Minkowski norm is strictly positive on nonzero directions. -/
theorem IsMinkowskiNorm.fundamentalTensor_pos (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    {w : E} (hw : w ≠ 0) : 0 < fundamentalTensor F y w w := hF.2.2.2.2.2 y hy w hw

/-- The fundamental tensor of a Minkowski norm is symmetric at every nonzero base velocity. -/
theorem IsMinkowskiNorm.fundamentalTensor_symm (hF : IsMinkowskiNorm F) {y : E} (hy : y ≠ 0)
    (u v : E) : fundamentalTensor F y u v = fundamentalTensor F y v u :=
  FinslerGeometry.fundamentalTensor_symm ((hF.contDiffAt_halfSq hy).of_le (by simp)) u v

/-- **Euler's Quadratic Identity.** For a Minkowski norm `F` and nonzero `y`,
`fundamentalTensor F y y y = F y ^ 2`. -/
theorem IsMinkowskiNorm.fundamentalTensor_apply_self_self (hF : IsMinkowskiNorm F) {y : E}
    (hy : y ≠ 0) : fundamentalTensor F y y y = F y ^ 2 := by
  have h := LorentzFinsler.fundamentalTensor_apply_self_self isOpen_compl_singleton
    LorentzFinsler.isPosCone_compl_singleton_zero (hF.contDiffOn_halfSq.of_le (by simp))
    (isPosHomogeneousOn_halfSq hF.isPosHomogeneousOn) hy
  rw [fundamentalTensor_def]; simpa only [two_mul_halfSq] using h

/-- **Linear Pullback Stability.** Precomposing a Minkowski norm `F : E → ℝ` with an injective
continuous linear map `L : V →L[ℝ] E` produces a Minkowski norm on `V`. -/
theorem IsMinkowskiNorm.comp_continuousLinearMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hF : IsMinkowskiNorm F) {L : V →L[ℝ] E} (hL : Function.Injective L) :
    IsMinkowskiNorm (F ∘ L) := by
  have hL_ne : ∀ {v : V}, v ≠ 0 → L v ≠ 0 := fun hv h0 ↦ hv (hL (by simpa using h0))
  have hmaps : MapsTo L ({(0 : V)}ᶜ : Set V) ({(0 : E)}ᶜ : Set E) := fun _ hv ↦ hL_ne hv
  refine ⟨fun y ↦ hF.nonneg (L y), (congrArg F L.map_zero).trans hF.map_zero,
    fun y hy ↦ hF.pos_of_ne_zero (hL_ne hy),
    hF.isPosHomogeneousOn.comp_linearMap_of_mapsTo L.toLinearMap hmaps,
    hF.contDiffOn.comp L.contDiff.contDiffOn hmaps, fun y hy w hw ↦ ?_⟩
  rw [fundamentalTensor_comp_continuousLinearMap L
    ((hF.contDiffAt_halfSq (hL_ne hy)).of_le (by simp))]
  exact hF.fundamentalTensor_pos (hL_ne hy) (hL_ne hw)

end MinkowskiNormLemmas

/-- The coordinate fundamental matrix of a Minkowski norm is positive definite off `0`. -/
theorem IsMinkowskiNorm.fundamentalMatrix_posDef {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    (fundamentalMatrix F y).PosDef :=
  (fundamentalMatrix_posDef_iff ((hF.contDiffAt_halfSq hy).of_le (by simp))).mpr
    fun _ hw ↦ hF.fundamentalTensor_pos hy hw

/-- A family `F : E → E → ℝ` is a *Finsler metric at `x`* if `F x` is a Minkowski norm. -/
def IsFinslerMetricAt (F : E → E → ℝ) (x : E) : Prop := IsMinkowskiNorm (F x)

/-- Definitional formula for `FinslerGeometry.IsFinslerMetricAt`. -/
theorem isFinslerMetricAt_def (F : E → E → ℝ) (x : E) :
    IsFinslerMetricAt F x = IsMinkowskiNorm (F x) := rfl

/-- Characterization of `FinslerGeometry.IsFinslerMetricAt`. -/
@[simp, grind =]
theorem isFinslerMetricAt_iff {F : E → E → ℝ} {x : E} :
    IsFinslerMetricAt F x ↔ IsMinkowskiNorm (F x) := Iff.rfl

/-- A family `F : E → E → ℝ` is a *Finsler metric on `U`* if `F x` is a Minkowski norm on `U`. -/
def IsFinslerMetricOn (F : E → E → ℝ) (U : Set E) : Prop := ∀ x ∈ U, IsMinkowskiNorm (F x)

/-- Definitional formula for `FinslerGeometry.IsFinslerMetricOn`. -/
theorem isFinslerMetricOn_def (F : E → E → ℝ) (U : Set E) :
    IsFinslerMetricOn F U = (∀ x ∈ U, IsMinkowskiNorm (F x)) := rfl

/-- Characterization of `FinslerGeometry.IsFinslerMetricOn`. -/
@[simp, grind =]
theorem isFinslerMetricOn_iff {F : E → E → ℝ} {U : Set E} :
    IsFinslerMetricOn F U ↔ ∀ x ∈ U, IsMinkowskiNorm (F x) := Iff.rfl

/-- A family `F : E → E → ℝ` is a global *Finsler metric* if it is a Finsler metric on `univ`. -/
def IsFinslerMetric (F : E → E → ℝ) : Prop := IsFinslerMetricOn F Set.univ

/-- Definitional formula for `FinslerGeometry.IsFinslerMetric`. -/
theorem isFinslerMetric_def (F : E → E → ℝ) : IsFinslerMetric F = IsFinslerMetricOn F Set.univ :=
  rfl

/-- Characterization of `FinslerGeometry.IsFinslerMetric`. -/
@[simp, grind =]
theorem isFinslerMetric_iff {F : E → E → ℝ} : IsFinslerMetric F ↔ ∀ x, IsMinkowskiNorm (F x) := by
  simp [IsFinslerMetric]

/-- A family `F : E → E → ℝ` is a *smooth Finsler metric on `U`* if `Function.uncurry F` is `C^∞`
on `U ×ˢ {0}ᶜ` and `F` is a Finsler metric on `U`. -/
def IsSmoothFinslerMetricOn (F : E → E → ℝ) (U : Set E) : Prop :=
  ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ ({(0 : E)}ᶜ : Set E)) ∧ IsFinslerMetricOn F U

/-- Definitional formula for `FinslerGeometry.IsSmoothFinslerMetricOn`. -/
theorem isSmoothFinslerMetricOn_def (F : E → E → ℝ) (U : Set E) : IsSmoothFinslerMetricOn F U =
    (ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ ({(0 : E)}ᶜ : Set E)) ∧
      IsFinslerMetricOn F U) := rfl

/-- Characterization of `FinslerGeometry.IsSmoothFinslerMetricOn`. -/
@[simp, grind =]
theorem isSmoothFinslerMetricOn_iff {F : E → E → ℝ} {U : Set E} : IsSmoothFinslerMetricOn F U ↔
    ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ ({(0 : E)}ᶜ : Set E)) ∧
      ∀ x ∈ U, IsMinkowskiNorm (F x) := Iff.rfl

/-- A family `F : E → E → ℝ` is a global *smooth Finsler metric* if it is smooth on `Set.univ`. -/
def IsSmoothFinslerMetric (F : E → E → ℝ) : Prop := IsSmoothFinslerMetricOn F Set.univ

/-- Definitional formula for `FinslerGeometry.IsSmoothFinslerMetric`. -/
theorem isSmoothFinslerMetric_def (F : E → E → ℝ) :
    IsSmoothFinslerMetric F = IsSmoothFinslerMetricOn F Set.univ := rfl

/-- Characterization of `FinslerGeometry.IsSmoothFinslerMetric`. -/
@[simp, grind =]
theorem isSmoothFinslerMetric_iff {F : E → E → ℝ} : IsSmoothFinslerMetric F ↔
    ContDiffOn ℝ ∞ (Function.uncurry F) (Set.univ ×ˢ ({(0 : E)}ᶜ : Set E)) ∧
      ∀ x, IsMinkowskiNorm (F x) := by simp [IsSmoothFinslerMetric]

/-- A constant metric `fun _ y ↦ F₀ y` is a smooth Finsler metric iff `F₀` is a Minkowski norm. -/
theorem isSmoothFinslerMetric_const {F₀ : E → ℝ} :
    IsSmoothFinslerMetric (fun _ y ↦ F₀ y) ↔ IsMinkowskiNorm F₀ :=
  ⟨fun h ↦ h.2 0 (mem_univ 0),
    fun hF₀ ↦ ⟨hF₀.contDiffOn.comp contDiffOn_snd fun _ hp ↦ hp.2, fun _ _ ↦ hF₀⟩⟩

end MinkowskiNorm

/-! ### 3. Immersions and Pullback Finsler Metrics -/

section Pullback

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A map `φ : E → E'` is an *immersion at `x`* if it is Fréchet differentiable at `x` with
injective derivative `fderiv ℝ φ x`. -/
def IsImmersionAt (φ : E → E') (x : E) : Prop :=
  DifferentiableAt ℝ φ x ∧ Function.Injective (fderiv ℝ φ x)

/-- Definitional formula for `FinslerGeometry.IsImmersionAt`. -/
theorem isImmersionAt_def (φ : E → E') (x : E) :
    IsImmersionAt φ x = (DifferentiableAt ℝ φ x ∧ Function.Injective (fderiv ℝ φ x)) := rfl

/-- Characterization of `FinslerGeometry.IsImmersionAt`. -/
@[simp, grind =]
theorem isImmersionAt_iff {φ : E → E'} {x : E} :
    IsImmersionAt φ x ↔ DifferentiableAt ℝ φ x ∧ Function.Injective (fderiv ℝ φ x) := Iff.rfl

/-- A map `φ : E → E'` is an *immersion on `U`* if it is an immersion at every `x ∈ U`. -/
def IsImmersionOn (φ : E → E') (U : Set E) : Prop := ∀ x ∈ U, IsImmersionAt φ x

/-- Definitional formula for `FinslerGeometry.IsImmersionOn`. -/
theorem isImmersionOn_def (φ : E → E') (U : Set E) :
    IsImmersionOn φ U = (∀ x ∈ U, IsImmersionAt φ x) := rfl

/-- Characterization of `FinslerGeometry.IsImmersionOn`. -/
@[simp, grind =]
theorem isImmersionOn_iff {φ : E → E'} {U : Set E} : IsImmersionOn φ U ↔
    ∀ x ∈ U, DifferentiableAt ℝ φ x ∧ Function.Injective (fderiv ℝ φ x) := Iff.rfl

/-- The *pullback* of `F : E' → E' → ℝ` along `φ : E → E'`, given by `F (φ x) (fderiv ℝ φ x y)`. -/
noncomputable def pullback (φ : E → E') (F : E' → E' → ℝ) (x y : E) : ℝ :=
  F (φ x) (fderiv ℝ φ x y)

/-- Definitional formula for `FinslerGeometry.pullback`. -/
theorem pullback_def (φ : E → E') (F : E' → E' → ℝ) (x : E) :
    pullback φ F x = fun y ↦ F (φ x) (fderiv ℝ φ x y) := rfl

/-- Pointwise evaluation of `FinslerGeometry.pullback`. -/
@[simp, grind =]
theorem pullback_apply (φ : E → E') (F : E' → E' → ℝ) (x y : E) :
    pullback φ F x y = F (φ x) (fderiv ℝ φ x y) := rfl

/-- Pulling back a Minkowski norm along an immersion at `x` yields a Minkowski norm at `x`. -/
theorem IsMinkowskiNorm.pullback_at {φ : E → E'} {F : E' → E' → ℝ} {x : E}
    (hF : IsMinkowskiNorm (F (φ x))) (hφ : IsImmersionAt φ x) :
    IsMinkowskiNorm (pullback φ F x) := hF.comp_continuousLinearMap hφ.2

/-- Pulling back a Finsler metric on `V` along an immersion `φ : U → V` yields one on `U`. -/
theorem IsFinslerMetricOn.pullback {φ : E → E'} {F : E' → E' → ℝ} {U : Set E} {V : Set E'}
    (hF : IsFinslerMetricOn F V) (hUV : MapsTo φ U V) (hφ : IsImmersionOn φ U) :
    IsFinslerMetricOn (pullback φ F) U := fun x hx ↦ (hF (φ x) (hUV hx)).pullback_at (hφ x hx)

/-- **Smooth Pullback Stability.** Pulling back a smooth Finsler metric on `V` along a `C^∞`
immersion `φ : U → V` on an open set `U` yields a smooth Finsler metric on `U`. -/
theorem IsSmoothFinslerMetricOn.pullback {φ : E → E'} {F : E' → E' → ℝ} {U : Set E} {V : Set E'}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F V) (hUV : MapsTo φ U V)
    (hφ_smooth : ContDiffOn ℝ ∞ φ U) (hφ_imm : IsImmersionOn φ U) :
    IsSmoothFinslerMetricOn (pullback φ F) U := by
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have h1 : ContDiffOn ℝ ∞ (fun p : E × E ↦ φ p.1) S :=
    hφ_smooth.comp contDiffOn_fst fun _ hp ↦ hp.1
  have h2 : ContDiffOn ℝ ∞ (fun p : E × E ↦ fderiv ℝ φ p.1) S :=
    (hφ_smooth.fderiv_of_isOpen hU (m := ∞) (by simp)).comp contDiffOn_fst fun _ hp ↦ hp.1
  refine ⟨hF.1.comp (h1.prodMk (h2.clm_apply contDiffOn_snd)) ?_, hF.2.pullback hUV hφ_imm⟩
  exact fun p hp ↦ ⟨hUV hp.1, fun hzero ↦ hp.2 ((hφ_imm p.1 hp.1).2 (by simpa using hzero))⟩

end Pullback

/-! ### 4. Coordinate Jacobian, Second Partials, Gram Matrix, Area Element, and Normal -/

section CoordinateCalculus

variable {n m : ℕ}

section JacobianExplicit

variable (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- Coordinate `m × n` Jacobian matrix of `φ : ℝⁿ → ℝᵐ` at `x`. -/
noncomputable def jacobianMatrix : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i ε ↦ fderiv ℝ φ x (EuclideanSpace.single ε 1) i

/-- Definitional formula for `FinslerGeometry.jacobianMatrix`. -/
theorem jacobianMatrix_def :
    jacobianMatrix φ x = Matrix.of fun i ε ↦ fderiv ℝ φ x (EuclideanSpace.single ε 1) i := rfl

/-- Entrywise formula for `FinslerGeometry.jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_apply (i : Fin m) (ε : Fin n) :
    jacobianMatrix φ x i ε = fderiv ℝ φ x (EuclideanSpace.single ε 1) i := rfl

/-- Multiplying `jacobianMatrix φ x` by `y.ofLp` computes the coordinates of `fderiv ℝ φ x y`. -/
theorem mulVec_jacobianMatrix_eq_fderiv (y : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (jacobianMatrix φ x).mulVec y.ofLp i = fderiv ℝ φ x y i := by
  conv_rhs => rw [euclideanSpace_eq_sum_single y]
  simp only [map_sum, map_smul, mulVec, dotProduct, jacobianMatrix_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Vector form of `mulVec_jacobianMatrix_eq_fderiv`. -/
theorem toLp_mulVec_jacobianMatrix_eq_fderiv (y : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 ((jacobianMatrix φ x).mulVec y.ofLp) = fderiv ℝ φ x y := by
  ext i; exact mulVec_jacobianMatrix_eq_fderiv φ x y i

/-- Injectivity of `fderiv ℝ φ x` is equivalent to injectivity of `(jacobianMatrix φ x).mulVec`. -/
theorem injective_fderiv_iff_injective_mulVec_jacobianMatrix :
    Function.Injective (fderiv ℝ φ x) ↔ Function.Injective (jacobianMatrix φ x).mulVec := by
  constructor
  · intro hinj u v huv
    have h1 : fderiv ℝ φ x (WithLp.toLp 2 u) = fderiv ℝ φ x (WithLp.toLp 2 v) := by
      rw [← toLp_mulVec_jacobianMatrix_eq_fderiv, ← toLp_mulVec_jacobianMatrix_eq_fderiv]
      exact congrArg (WithLp.toLp 2) huv
    exact congrArg WithLp.ofLp (hinj h1)
  · intro hinj u v huv
    have h1 : (jacobianMatrix φ x).mulVec u.ofLp = (jacobianMatrix φ x).mulVec v.ofLp := by
      ext i; rw [mulVec_jacobianMatrix_eq_fderiv, mulVec_jacobianMatrix_eq_fderiv, huv]
    exact WithLp.ofLp_injective 2 (hinj h1)

/-- Expressing the pullback Finsler metric in terms of the coordinate Jacobian matrix. -/
theorem pullback_apply_eq_jacobian (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    pullback φ F x y = F (φ x) (WithLp.toLp 2 ((jacobianMatrix φ x).mulVec y.ofLp)) := by
  rw [pullback_apply, toLp_mulVec_jacobianMatrix_eq_fderiv]

/-- The second coordinate partial derivative `(∂_ε ∂_η φ^j)(x)`. -/
noncomputable def partialDeriv2 (j : Fin m) (ε η : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun y ↦ φ y j)) x (EuclideanSpace.single ε 1) (EuclideanSpace.single η 1)

/-- Definitional formula for `FinslerGeometry.partialDeriv2`. -/
theorem partialDeriv2_def (j : Fin m) (ε : Fin n) : partialDeriv2 φ x j ε = fun η ↦
    fderiv ℝ (fderiv ℝ (fun y ↦ φ y j)) x (EuclideanSpace.single ε 1)
      (EuclideanSpace.single η 1) := rfl

/-- Evaluation of `FinslerGeometry.partialDeriv2`. -/
@[simp, grind =]
theorem partialDeriv2_apply (j : Fin m) (ε η : Fin n) : partialDeriv2 φ x j ε η =
    fderiv ℝ (fderiv ℝ (fun y ↦ φ y j)) x (EuclideanSpace.single ε 1)
      (EuclideanSpace.single η 1) := rfl

end JacobianExplicit

/-- The `ε`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `x`. -/
noncomputable def partialDeriv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ε : Fin n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single ε 1)

/-- Definitional formula for `FinslerGeometry.partialDeriv`. -/
theorem partialDeriv_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv f x = fun ε ↦ fderiv ℝ f x (EuclideanSpace.single ε 1) := rfl

/-- Evaluation of `FinslerGeometry.partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ε : Fin n) : partialDeriv f x ε = fderiv ℝ f x (EuclideanSpace.single ε 1) := rfl

section CoordinateImplicit

variable {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}

/-- At a differentiable point `x`, `(jacobianMatrix φ x) i ε` equals the `ε`-th partial derivative
of the `i`-th coordinate function `z ↦ φ z i`. -/
theorem jacobianMatrix_eq_partialDeriv (hφ : DifferentiableAt ℝ φ x) (i : Fin m) (ε : Fin n) :
    jacobianMatrix φ x i ε = partialDeriv (fun z ↦ φ z i) x ε := by
  let p : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : fderiv ℝ (p ∘ φ) x = p.comp (fderiv ℝ φ x) :=
    (p.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change fderiv ℝ φ x (EuclideanSpace.single ε 1) i =
    fderiv ℝ (p ∘ φ) x (EuclideanSpace.single ε 1)
  rw [hcomp]; rfl

/-- **Schwarz Symmetry of Second Partials.** If `φ` is `C^2` at `x`, then
`partialDeriv2 φ x j ε η = partialDeriv2 φ x j η ε`. -/
theorem partialDeriv2_comm (hφ : ContDiffAt ℝ 2 φ x) (j : Fin m) (ε η : Fin n) :
    partialDeriv2 φ x j ε η = partialDeriv2 φ x j η ε := by
  let p : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ((p.contDiff.contDiffAt.comp x hφ).isSymmSndFDerivAt (by simp)).eq _ _

/-- Fréchet derivative of `y ↦ partialDeriv (fun z ↦ φ z j) y ε` in direction `v`. -/
theorem fderiv_partialDeriv_apply {j : Fin m}
    (hd : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ φ z j)) x) (ε : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ partialDeriv (fun z ↦ φ z j) y ε) x v =
      fderiv ℝ (fderiv ℝ (fun z ↦ φ z j)) x v (EuclideanSpace.single ε 1) := by
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single ε 1)
  have hcomp : (fun y ↦ partialDeriv (fun z ↦ φ z j) y ε) = ev ∘ fderiv ℝ (fun z ↦ φ z j) := rfl
  rw [hcomp, (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; rfl

/-- For a `C^2` map `φ`, differentiating `y ↦ partialDeriv (fun z ↦ φ z j) y ε` along `η` yields
`partialDeriv2 φ x j ε η`. -/
theorem partialDeriv_partialDeriv_eq_partialDeriv2 (hφ : ContDiffAt ℝ 2 φ x) (j : Fin m)
    (ε η : Fin n) :
    partialDeriv (fun y ↦ partialDeriv (fun z ↦ φ z j) y ε) x η =
      partialDeriv2 φ x j ε η := by
  let p : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcoord : ContDiffAt ℝ 2 (fun z ↦ φ z j) x := p.contDiff.contDiffAt.comp x hφ
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ φ z j)) x :=
    (hcoord.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (fderiv_partialDeriv_apply hd ε (EuclideanSpace.single η 1)).trans
    (partialDeriv2_comm hφ j η ε)

end CoordinateImplicit

end CoordinateCalculus

section JetGramAndArea

variable {m n : ℕ} (z : Matrix (Fin m) (Fin n) ℝ)

/-- The Gram matrix `zᵀ * z` associated to a Jacobian jet `z : Matrix (Fin m) (Fin n) ℝ`. -/
def jetGramMatrix : Matrix (Fin n) (Fin n) ℝ := zᵀ * z

/-- Definitional formula for `FinslerGeometry.jetGramMatrix`. -/
theorem jetGramMatrix_def : jetGramMatrix z = zᵀ * z := rfl

/-- Entrywise formula for `FinslerGeometry.jetGramMatrix`. -/
@[simp, grind =]
theorem jetGramMatrix_apply (ε η : Fin n) :
    jetGramMatrix z ε η = ∑ i : Fin m, z i ε * z i η := rfl

/-- The Gram matrix `zᵀ * z` is symmetric. -/
theorem jetGramMatrix_isSymm : (jetGramMatrix z).IsSymm := by
  ext ε η; simp only [transpose_apply, jetGramMatrix_apply, mul_comm]

/-- The Gram matrix `zᵀ * z` is positive semidefinite. -/
theorem jetGramMatrix_posSemidef : (jetGramMatrix z).PosSemidef := by
  rw [jetGramMatrix_def, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self z

/-- Quadratic form of `jetGramMatrix z`: `v ⬝ᵥ (jetGramMatrix z *ᵥ v) = (z *ᵥ v) ⬝ᵥ (z *ᵥ v)`. -/
theorem dotProduct_mulVec_jetGramMatrix (v : Fin n → ℝ) :
    v ⬝ᵥ (jetGramMatrix z *ᵥ v) = (z *ᵥ v) ⬝ᵥ (z *ᵥ v) := by
  rw [jetGramMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Positive definiteness of `jetGramMatrix z` is equivalent to injectivity of `z.mulVec`. -/
theorem jetGramMatrix_posDef_iff : (jetGramMatrix z).PosDef ↔ Function.Injective z.mulVec := by
  rw [(jetGramMatrix_posSemidef z).posDef_iff_mulVec_injective]
  constructor
  · intro hinj u v huv
    exact hinj (by rw [jetGramMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, huv])
  · intro hinj u v huv
    have hdiff : (jetGramMatrix z) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    have hsq : ∑ i : Fin m, (z *ᵥ (u - v)) i ^ 2 = 0 := by
      have h0 : (u - v) ⬝ᵥ (jetGramMatrix z *ᵥ (u - v)) = 0 := by rw [hdiff, dotProduct_zero]
      rw [dotProduct_mulVec_jetGramMatrix] at h0
      simpa only [dotProduct, sq] using h0
    have hzv : z *ᵥ (u - v) = 0 := by
      ext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i
        (Finset.mem_univ i))
    exact sub_eq_zero.mp (hinj (by rw [hzv, mulVec_zero]))

/-- The determinant of `jetGramMatrix z` is always nonnegative. -/
theorem det_jetGramMatrix_nonneg : 0 ≤ (jetGramMatrix z).det :=
  (jetGramMatrix_posSemidef z).det_nonneg

/-- Strict positivity of `(jetGramMatrix z).det` is equivalent to injectivity of `z.mulVec`. -/
theorem det_jetGramMatrix_pos_iff :
    0 < (jetGramMatrix z).det ↔ Function.Injective z.mulVec := by
  rw [← jetGramMatrix_posDef_iff, (jetGramMatrix_posSemidef z).posDef_iff_det_ne_zero]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (det_jetGramMatrix_nonneg z) h.symm⟩

/-- The induced Euclidean area element `√det(zᵀ z)` associated to a Jacobian jet `z`. -/
noncomputable def jetAreaElement : ℝ := Real.sqrt (jetGramMatrix z).det

/-- Definitional formula for `FinslerGeometry.jetAreaElement`. -/
theorem jetAreaElement_def : jetAreaElement z = Real.sqrt (jetGramMatrix z).det := rfl

/-- The area element `jetAreaElement z` is always nonnegative. -/
theorem jetAreaElement_nonneg : 0 ≤ jetAreaElement z := Real.sqrt_nonneg _

/-- Squaring `jetAreaElement z` recovers `(jetGramMatrix z).det`. -/
@[simp, grind =]
theorem sq_jetAreaElement : jetAreaElement z ^ 2 = (jetGramMatrix z).det :=
  Real.sq_sqrt (det_jetGramMatrix_nonneg z)

end JetGramAndArea

section JetGramPos

variable {m n : ℕ} {z : Matrix (Fin m) (Fin n) ℝ}

/-- If `z.mulVec` is injective, the determinant of `jetGramMatrix z` is strictly positive. -/
theorem det_jetGramMatrix_pos (hz : Function.Injective z.mulVec) : 0 < (jetGramMatrix z).det :=
  ((jetGramMatrix_posDef_iff z).mpr hz).det_pos

/-- If `z.mulVec` is injective, then `jetAreaElement z` is strictly positive. -/
theorem jetAreaElement_pos (hz : Function.Injective z.mulVec) : 0 < jetAreaElement z :=
  Real.sqrt_pos.mpr (det_jetGramMatrix_pos hz)

end JetGramPos

section SurfaceNormal

variable (z : Matrix (Fin 3) (Fin 2) ℝ)

/-- The unnormalized cross-product normal vector in `ℝ³` for a `3 × 2` Jacobian jet `z`. -/
def surfaceNormalCross : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (fun i ↦ z i 0) (fun i ↦ z i 1))

/-- Definitional formula for `FinslerGeometry.surfaceNormalCross`. -/
theorem surfaceNormalCross_def :
    surfaceNormalCross z = WithLp.toLp 2 (crossProduct (fun i ↦ z i 0) (fun i ↦ z i 1)) := rfl

/-- Zeroth coordinate of `surfaceNormalCross z`. -/
@[simp, grind =]
theorem surfaceNormalCross_zero : surfaceNormalCross z 0 = z 1 0 * z 2 1 - z 2 0 * z 1 1 := by
  simp [surfaceNormalCross, cross_apply]

/-- First coordinate of `surfaceNormalCross z`. -/
@[simp, grind =]
theorem surfaceNormalCross_one : surfaceNormalCross z 1 = z 2 0 * z 0 1 - z 0 0 * z 2 1 := by
  simp [surfaceNormalCross, cross_apply]

/-- Second coordinate of `surfaceNormalCross z`. -/
@[simp, grind =]
theorem surfaceNormalCross_two : surfaceNormalCross z 2 = z 0 0 * z 1 1 - z 1 0 * z 0 1 := by
  simp [surfaceNormalCross, cross_apply]

/-- `surfaceNormalCross z` is orthogonal to the zeroth column of `z`. -/
theorem inner_surfaceNormalCross_col_zero : ∑ i : Fin 3, z i 0 * surfaceNormalCross z i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [surfaceNormalCross_zero, surfaceNormalCross_one, surfaceNormalCross_two]; ring

/-- `surfaceNormalCross z` is orthogonal to the first column of `z`. -/
theorem inner_surfaceNormalCross_col_one : ∑ i : Fin 3, z i 1 * surfaceNormalCross z i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [surfaceNormalCross_zero, surfaceNormalCross_one, surfaceNormalCross_two]; ring

/-- **Lagrange's Identity.** `‖surfaceNormalCross z‖ ^ 2 = (jetGramMatrix z).det`. -/
theorem norm_sq_surfaceNormalCross_eq_det_jetGramMatrix :
    ‖surfaceNormalCross z‖ ^ 2 = (jetGramMatrix z).det := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Matrix.det_fin_two]
  simp only [surfaceNormalCross_zero, surfaceNormalCross_one, surfaceNormalCross_two,
    jetGramMatrix_apply, Fin.sum_univ_three]; ring

/-- The Euclidean norm of `surfaceNormalCross z` equals `jetAreaElement z`. -/
theorem norm_surfaceNormalCross_eq_jetAreaElement : ‖surfaceNormalCross z‖ = jetAreaElement z := by
  rw [jetAreaElement_def, ← norm_sq_surfaceNormalCross_eq_det_jetGramMatrix,
    Real.sqrt_sq (norm_nonneg _)]

/-- `surfaceNormalCross z` is nonzero if and only if `z.mulVec` is injective. -/
theorem surfaceNormalCross_ne_zero_iff :
    surfaceNormalCross z ≠ 0 ↔ Function.Injective z.mulVec := by
  rw [← det_jetGramMatrix_pos_iff, ← norm_sq_surfaceNormalCross_eq_det_jetGramMatrix]
  exact ⟨fun hne ↦ sq_pos_of_pos (norm_pos_iff.mpr hne), fun hpos h0 ↦ by simp [h0] at hpos⟩

/-- **Tangent-Normal Spanning Decomposition.** Whenever `z : Matrix (Fin 3) (Fin 2) ℝ` has full
column rank, every vector `v : EuclideanSpace ℝ (Fin 3)` is a linear combination of the two
columns of `z` and `surfaceNormalCross z`. -/
theorem exists_surfaceNormalCross_decomp {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ c₀ c₁ c₂ : ℝ, v = c₀ • WithLp.toLp 2 (fun i ↦ z i 0) +
      c₁ • WithLp.toLp 2 (fun i ↦ z i 1) + c₂ • surfaceNormalCross z := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ match j with
    | ⟨0, _⟩ => z i 0 | ⟨1, _⟩ => z i 1 | ⟨2, _⟩ => surfaceNormalCross z i
  have hdet : M.det = (jetGramMatrix z).det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp only [M, of_apply, surfaceNormalCross_zero, surfaceNormalCross_one,
      surfaceNormalCross_two, jetGramMatrix_apply, Fin.sum_univ_three]; ring
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hdet ▸ det_jetGramMatrix_pos hz).ne'
  let c : Fin 3 → ℝ := M⁻¹ *ᵥ v.ofLp
  refine ⟨c 0, c 1, c 2, ?_⟩
  have hMc : M *ᵥ c = v.ofLp := by
    simp only [c, mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, one_mulVec]
  ext i; have hi := congrFun hMc i
  rw [mulVec, dotProduct, Fin.sum_univ_three] at hi; simp only [M, of_apply] at hi
  change v i = c 0 * z i 0 + c 1 * z i 1 + c 2 * surfaceNormalCross z i; linarith

end SurfaceNormal

/-! ### 5. Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- On any real inner-product space, the fundamental tensor of the norm is `innerSL ℝ`. -/
theorem fundamentalTensor_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) : fundamentalTensor (fun z : E ↦ ‖z‖) y = innerSL ℝ := by
  have hhalf : halfSq (fun z : E ↦ ‖z‖) = (1 / 2 : ℝ) • fun z : E ↦ ‖z‖ ^ 2 := by
    ext z; simp [halfSq]
  have hf1 : fderiv ℝ (halfSq (fun z : E ↦ ‖z‖)) = innerSL ℝ := by
    rw [hhalf, fderiv_const_smul_field, fderiv_norm_sq]; ext u v; simp [smul_eq_mul]
  rw [fundamentalTensor_def, LorentzFinsler.fundamentalTensor_def, hf1]
  exact (innerSL ℝ (E := E)).fderiv

/-- Pointwise evaluation of the fundamental tensor of an inner-product norm. -/
@[simp, grind =]
theorem fundamentalTensor_norm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y u v : E) : fundamentalTensor (fun z : E ↦ ‖z‖) y u v = ⟪u, v⟫ := by
  rw [fundamentalTensor_norm]; rfl

/-- Every real inner-product space norm is a Minkowski norm. -/
theorem isMinkowskiNorm_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsMinkowskiNorm (fun y : E ↦ ‖y‖) := by
  refine ⟨norm_nonneg, norm_zero, fun _ hy ↦ norm_pos_iff.mpr hy, ?_,
    fun _ hy ↦ (contDiffAt_norm ℝ hy).contDiffWithinAt, fun _ _ w hw ↦ ?_⟩
  · intro v _ t ht; dsimp only
    rw [norm_smul, Real.norm_of_nonneg ht.le, Real.rpow_one, smul_eq_mul]
  · rw [fundamentalTensor_norm_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw)

/-- The Euclidean/inner-product metric `(x, y) ↦ ‖y‖` is a global smooth Finsler metric. -/
theorem isSmoothFinslerMetric_euclidean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsSmoothFinslerMetric (fun (_ : E) (y : E) ↦ ‖y‖) :=
  isSmoothFinslerMetric_const.mpr isMinkowskiNorm_norm

/-- On any nontrivial real normed space, the constant zero functional is not a Minkowski norm. -/
theorem not_isMinkowskiNorm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ¬ IsMinkowskiNorm (fun _ : E ↦ (0 : ℝ)) := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : E); exact lt_irrefl (0 : ℝ) (h.pos_of_ne_zero hv)

/-- On `EuclideanSpace ℝ (Fin 2)`, the degenerate seminorm `y ↦ |y 0|` is not a Minkowski norm. -/
theorem not_isMinkowskiNorm_abs_coord :
    ¬ IsMinkowskiNorm (fun y : EuclideanSpace ℝ (Fin 2) ↦ |y 0|) := by
  intro h
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrArg WithLp.ofLp h0) 1; simp [y, EuclideanSpace.single] at h1
  exact (h.pos_of_ne_zero hy_ne).ne' (by simp [y, EuclideanSpace.single])

end Witnesses

end FinslerGeometry
