module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceLp.WeightedBernstein
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Model Nondegenerate Quadratic Hypersurfaces and Parabolic Rescaling

Under standard Lean axioms, geometric and Fourier-analytic infrastructure for the model
nondegenerate quadratic
hypersurfaces $\Phi_{m, s}(x) = \frac{1}{2} \sum_{i < s} x_i^2 - \frac{1}{2} \sum_{i \ge s} x_i^2$
on $\mathbb{R}^m$:

* Diagonal involution $J_{m, s}$, exact quadratic Taylor identity, unit normal $n_{m, s}(c)$, and
  plate/ball containment inside $N_{A \delta}^{\Phi_{m, s}}(Q(c_0, C_1 \rho))$.
* Exact parabolic rescaling equivalence `hpParabolicRescCLE1` and aperture-preserving decoupling
  invariance via `decoupling_schwartzFreqAffine_iff`.
* Cube packings `IsQuadPacking`, model-quadratic support predicate `IsQuadSupported`, and exact
  hierarchical integer-grid cap decompositions (`gridCenter`, `gridIdx`, `gridParent`) with zero
  boundary mismatch and uniform bounded thickened-support overlap.

## Main declarations

* Model quadratic algebra and normal: `MeasureTheory.modelQuadSign`,
  `MeasureTheory.modelQuadPhase`, `MeasureTheory.modelQuadInvolution`, `MeasureTheory.liftHoriz`,
  `MeasureTheory.modelQuadNormal`, `MeasureTheory.inner_sub_modelQuadNormal`.
* Parabolic rescaling, packings, and witnesses: `MeasureTheory.hpParabolicRescCLE1`,
  `MeasureTheory.parabolicRescaleShift`, `MeasureTheory.IsQuadPacking`,
  `MeasureTheory.IsQuadPacking.card_le`, `MeasureTheory.IsQuadPacking.overlap_card_le`,
  `MeasureTheory.exists_isQuadPacking_fin2`, `MeasureTheory.exists_not_isQuadPacking_fin2`,
  `MeasureTheory.IsQuadSupported`, `MeasureTheory.exists_isQuadSupported_fin2`,
  `MeasureTheory.exists_not_isQuadSupported_fin2`, `MeasureTheory.parabolic_rescaling_decoupling`.
* Plate containment and hierarchical grids: `MeasureTheory.modelQuadPlateConst`,
  `MeasureTheory.plate_containment_modelQuad`, `MeasureTheory.ball_containment_modelQuad`,
  `MeasureTheory.gridCenter`, `MeasureTheory.gridIdx`, `MeasureTheory.gridParent`,
  `MeasureTheory.gridChildren`, `MeasureTheory.cubeAnchor`, `MeasureTheory.gridBucket`,
  `MeasureTheory.gridPiece`, `MeasureTheory.tsupport_fourier_gridPiece_subset`,
  `MeasureTheory.gridPiece_thickened_overlap`, `MeasureTheory.gridPiece_eLpNorm_le_of_decoupling`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Pointwise

section ModelQuadraticAlgebra

/-- Diagonal signature entries $\sigma_i \in \{+1, -1\}$ with $s$ positive and $m - s$ negative
eigenvalues. -/
def modelQuadSign (m s : ℕ) (i : Fin m) : ℝ :=
  if i.val < s then 1 else -1

/-- Definitional unfolding lemma for `modelQuadSign`. -/
lemma modelQuadSign_def (m s : ℕ) (i : Fin m) :
    modelQuadSign m s i = if i.val < s then 1 else -1 := rfl

/-- Every signature entry satisfies $\sigma_i^2 = 1$. -/
lemma modelQuadSign_sq (m s : ℕ) (i : Fin m) : modelQuadSign m s i ^ 2 = 1 := by
  dsimp only [modelQuadSign]
  split_ifs <;> norm_num

/-- Every signature entry has absolute value $|\sigma_i| = 1$. -/
lemma abs_modelQuadSign (m s : ℕ) (i : Fin m) : |modelQuadSign m s i| = 1 := by
  dsimp only [modelQuadSign]
  split_ifs <;> norm_num

/-- Model nondegenerate quadratic phase
$\Phi_{m, s}(x) = \frac{1}{2} \sum_{i : \mathrm{Fin}\,m} \sigma_i x_i^2$. -/
noncomputable def modelQuadPhase (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, modelQuadSign m s i * (x i) ^ 2

/-- Definitional unfolding lemma for `modelQuadPhase`. -/
lemma modelQuadPhase_def (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    modelQuadPhase m s x = (1 / 2 : ℝ) * ∑ i : Fin m, modelQuadSign m s i * (x i) ^ 2 := rfl

/-- Orthogonal involution $J_{m, s}(x)_i = \sigma_i x_i$ representing the constant Hessian
$D^2 \Phi_{m, s}$. -/
noncomputable def modelQuadInvolution (m s : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ modelQuadSign m s i * x i
      invFun := fun x ↦ WithLp.toLp 2 fun i : Fin m ↦ modelQuadSign m s i * x i
      map_add' := fun x y ↦ by ext i; simp [mul_add]
      map_smul' := fun r x ↦ by ext i; simp; ring
      left_inv := fun x ↦ by
        ext i
        have hsq : modelQuadSign m s i * modelQuadSign m s i = 1 := by
          simpa [sq] using modelQuadSign_sq m s i
        simp [← mul_assoc, hsq]
      right_inv := fun x ↦ by
        ext i
        have hsq : modelQuadSign m s i * modelQuadSign m s i = 1 := by
          simpa [sq] using modelQuadSign_sq m s i
        simp [← mul_assoc, hsq] }
    (fun x ↦ le_of_eq (by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [abs_modelQuadSign]))
    (fun x ↦ le_of_eq (by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [abs_modelQuadSign]))

/-- Coordinate evaluation of `modelQuadInvolution m s`. -/
@[simp]
lemma modelQuadInvolution_apply (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    modelQuadInvolution m s x i = modelQuadSign m s i * x i := rfl

/-- Coordinate evaluation of the inverse `(modelQuadInvolution m s).symm`. -/
@[simp]
lemma modelQuadInvolution_symm_apply (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (modelQuadInvolution m s).symm x i = modelQuadSign m s i * x i := rfl

/-- `modelQuadInvolution m s` is an involution ($J_{m, s}^2 = \mathrm{id}$). -/
lemma modelQuadInvolution_involutive (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    modelQuadInvolution m s (modelQuadInvolution m s x) = x :=
  (modelQuadInvolution m s).symm_apply_apply x

/-- `modelQuadInvolution m s` is self-adjoint with respect to the Euclidean inner product. -/
lemma modelQuadInvolution_selfAdj (m s : ℕ) (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪modelQuadInvolution m s x, y⟫ = ⟪x, modelQuadInvolution m s y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, modelQuadInvolution_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic form identity $\Phi_{m, s}(x) = \frac{1}{2} \langle J_{m, s} x, x \rangle$. -/
lemma modelQuadPhase_eq_half_inner (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    modelQuadPhase m s x = (1 / 2 : ℝ) * ⟪modelQuadInvolution m s x, x⟫ := by
  simp only [modelQuadPhase, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    modelQuadInvolution_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Additive expansion of the quadratic phase $\Phi_{m, s}(x + y)$. -/
lemma modelQuadPhase_add (m s : ℕ) (x y : EuclideanSpace ℝ (Fin m)) :
    modelQuadPhase m s (x + y) =
      modelQuadPhase m s x + ⟪modelQuadInvolution m s x, y⟫ + modelQuadPhase m s y := by
  rw [modelQuadPhase_eq_half_inner, modelQuadPhase_eq_half_inner, modelQuadPhase_eq_half_inner,
    map_add, inner_add_left, inner_add_right, inner_add_right,
    modelQuadInvolution_selfAdj m s y x, real_inner_comm y (modelQuadInvolution m s x)]
  ring

/-- Exact second-order Taylor expansion of $\Phi_{m, s}(x)$ around $c$. -/
lemma modelQuadPhase_taylor (m s : ℕ) (c x : EuclideanSpace ℝ (Fin m)) :
    modelQuadPhase m s x =
      modelQuadPhase m s c + ⟪modelQuadInvolution m s c, x - c⟫ +
        modelQuadPhase m s (x - c) := by
  have hx : x = c + (x - c) := by abel
  conv_lhs => rw [hx]
  exact modelQuadPhase_add m s c (x - c)

/-- Degree-2 homogeneity $\Phi_{m, s}(r x) = r^2 \Phi_{m, s}(x)$. -/
lemma modelQuadPhase_smul (m s : ℕ) (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    modelQuadPhase m s (r • x) = r ^ 2 * modelQuadPhase m s x := by
  rw [modelQuadPhase_eq_half_inner, modelQuadPhase_eq_half_inner, map_smul, inner_smul_left,
    inner_smul_right, conj_trivial]
  ring

/-- Quadratic growth upper bound $|\Phi_{m, s}(x)| \le \frac{1}{2} \|x\|^2$. -/
lemma abs_modelQuadPhase_le (m s : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    |modelQuadPhase m s x| ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [modelQuadPhase_eq_half_inner, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |⟪modelQuadInvolution m s x, x⟫|
      ≤ ‖modelQuadInvolution m s x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ = ‖x‖ ^ 2 := by rw [(modelQuadInvolution m s).norm_map, sq]

/-- Embed `(x, t) ∈ ℝ^m × ℝ` into `ℝ^(m + 1)` via `Fin.snoc`. -/
noncomputable def liftHoriz {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ x i) t)

/-- Definitional unfolding lemma for `liftHoriz`. -/
lemma liftHoriz_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    liftHoriz x t = WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ x i) t) := rfl

/-- First $m$ coordinates of `liftHoriz x t` recover `x`. -/
@[simp]
lemma liftHoriz_castSucc {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) (i : Fin m) :
    liftHoriz x t i.castSucc = x i := by
  simp [liftHoriz]

/-- Last coordinate of `liftHoriz x t` equals `t`. -/
@[simp]
lemma liftHoriz_last {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    liftHoriz x t (Fin.last m) = t := by
  simp [liftHoriz]

/-- Horizontal projection of `liftHoriz x t` recovers `x`. -/
@[simp]
lemma hypersurfaceHorizProj_liftHoriz {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    hypersurfaceHorizProj (liftHoriz x t) = x := by
  ext i; simp

/-- Reconstructing a vector in `ℝ^(m + 1)` from its horizontal projection and last coordinate. -/
@[simp]
lemma liftHoriz_proj {m : ℕ} (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    liftHoriz (hypersurfaceHorizProj ξ) (ξ (Fin.last m)) = ξ := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp

/-- `liftHoriz` preserves vector addition. -/
lemma liftHoriz_add {m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (t₁ t₂ : ℝ) :
    liftHoriz x₁ t₁ + liftHoriz x₂ t₂ = liftHoriz (x₁ + x₂) (t₁ + t₂) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- `liftHoriz` preserves vector subtraction. -/
lemma liftHoriz_sub {m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (t₁ t₂ : ℝ) :
    liftHoriz x₁ t₁ - liftHoriz x₂ t₂ = liftHoriz (x₁ - x₂) (t₁ - t₂) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- `liftHoriz` preserves real scalar multiplication. -/
lemma liftHoriz_smul {m : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    r • liftHoriz x t = liftHoriz (r • x) (r * t) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

/-- Inner product of two lifted vectors splits into horizontal and vertical parts. -/
lemma liftHoriz_inner {m : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (t₁ t₂ : ℝ) :
    ⟪liftHoriz x₁ t₁, liftHoriz x₂ t₂⟫ = ⟪x₁, x₂⟫ + t₁ * t₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    liftHoriz_castSucc, liftHoriz_last]
  ring

/-- Pythagorean identity $\|{\mathrm{liftHoriz}(x, t)}\|^2 = \|x\|^2 + t^2$. -/
lemma norm_sq_liftHoriz {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖liftHoriz x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, liftHoriz_inner, sq]

/-- Triangle upper bound $\|{\mathrm{liftHoriz}(x, t)}\| \le \|x\| + |t|$. -/
lemma norm_liftHoriz_le {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖liftHoriz x t‖ ≤ ‖x‖ + |t| := by
  have hsq : ‖liftHoriz x t‖ ^ 2 ≤ (‖x‖ + |t|) ^ 2 := by
    rw [norm_sq_liftHoriz]
    nlinarith [norm_nonneg x, abs_nonneg t, sq_abs t]
  nlinarith [norm_nonneg (liftHoriz x t), norm_nonneg x, abs_nonneg t]

/-- Unit upward normal $n_{m, s}(c) = (1 + \|c\|^2)^{-1/2} (-J_{m, s} c, 1)$ to the graph of
$\Phi_{m, s}$ at $c \in \mathbb{R}^m$. -/
noncomputable def modelQuadNormal (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ • liftHoriz (-modelQuadInvolution m s c) 1

/-- Definitional unfolding lemma for `modelQuadNormal`. -/
lemma modelQuadNormal_def (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    modelQuadNormal m s c =
      (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ • liftHoriz (-modelQuadInvolution m s c) 1 := rfl

/-- The normal vector `modelQuadNormal m s c` has Euclidean norm $1$. -/
lemma norm_modelQuadNormal (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    ‖modelQuadNormal m s c‖ = 1 := by
  have hpos : 0 < 1 + ‖c‖ ^ 2 := by positivity
  have hsq : ‖modelQuadNormal m s c‖ ^ 2 = 1 := by
    rw [modelQuadNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow,
      inv_pow, Real.sq_sqrt hpos.le, norm_sq_liftHoriz, norm_neg,
      (modelQuadInvolution m s).norm_map, one_pow, add_comm (‖c‖ ^ 2) 1]
    exact inv_mul_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (modelQuadNormal m s c)]

/-- Exact normal-component identity for $\xi - (c, \Phi_{m, s}(c))$ along
`modelQuadNormal m s c`. -/
lemma inner_sub_modelQuadNormal (m s : ℕ) (c : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪ξ - liftHoriz c (modelQuadPhase m s c), modelQuadNormal m s c⟫ =
      (Real.sqrt (1 + ‖c‖ ^ 2))⁻¹ *
        ((ξ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ξ)) +
          modelQuadPhase m s (hypersurfaceHorizProj ξ - c)) := by
  rw [modelQuadNormal, inner_smul_right]
  congr 1
  have hsub : ξ - liftHoriz c (modelQuadPhase m s c) =
      liftHoriz (hypersurfaceHorizProj ξ - c) (ξ (Fin.last m) - modelQuadPhase m s c) := by
    rw [← liftHoriz_sub, liftHoriz_proj]
  rw [hsub, liftHoriz_inner, inner_neg_right,
    real_inner_comm (modelQuadInvolution m s c) (hypersurfaceHorizProj ξ - c),
    modelQuadPhase_taylor m s c (hypersurfaceHorizProj ξ)]
  ring

end ModelQuadraticAlgebra

section ParabolicRescaling

/-- Linear part of parabolic rescaling on $\mathbb{R}^{m + 1}$ around $(c, \Phi_{m, s}(c))$ at
horizontal scale $r > 0$:
$A_{c, r}(u, t) = (r u,\; r \langle J_{m, s} c, u \rangle + r^2 t)$. -/
noncomputable def hpParabolicRescCLE1 (m s : ℕ) (c : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        liftHoriz (r • hypersurfaceHorizProj ξ)
          (r * ⟪modelQuadInvolution m s c, hypersurfaceHorizProj ξ⟫ + r ^ 2 * ξ (Fin.last m))
      invFun := fun η ↦
        liftHoriz (r⁻¹ • hypersurfaceHorizProj η)
          ((r ^ 2)⁻¹ * (η (Fin.last m) - ⟪modelQuadInvolution m s c, hypersurfaceHorizProj η⟫))
      map_add' := fun ξ₁ ξ₂ ↦ by
        rw [liftHoriz_add]; congr 1
        · rw [map_add, smul_add]
        · simp only [map_add, inner_add_right, PiLp.add_apply]; ring
      map_smul' := fun a ξ ↦ by
        rw [RingHom.id_apply, liftHoriz_smul]; congr 1
        · rw [map_smul, smul_comm]
        · simp only [map_smul, inner_smul_right, PiLp.smul_apply, smul_eq_mul]; ring
      left_inv := fun ξ ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [liftHoriz_last, hypersurfaceHorizProj_liftHoriz, inner_smul_right]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          field_simp [hr.ne', hr2]
          ring
        · simp only [liftHoriz_castSucc, hypersurfaceHorizProj_liftHoriz, PiLp.smul_apply,
            smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul,
            hypersurfaceHorizProj_apply]
      right_inv := fun η ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [liftHoriz_last, hypersurfaceHorizProj_liftHoriz, inner_smul_right]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          field_simp [hr.ne', hr2]
          ring
        · simp only [liftHoriz_castSucc, hypersurfaceHorizProj_liftHoriz, PiLp.smul_apply,
            smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
            hypersurfaceHorizProj_apply] }

/-- Forward evaluation formula for the parabolic rescaling equivalence `hpParabolicRescCLE1`. -/
lemma parabolicRescaleCLE_apply (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    hpParabolicRescCLE1 m s c hr ξ =
      liftHoriz (r • hypersurfaceHorizProj ξ)
        (r * ⟪modelQuadInvolution m s c, hypersurfaceHorizProj ξ⟫ + r ^ 2 * ξ (Fin.last m)) := rfl

/-- Inverse evaluation formula for the parabolic rescaling equivalence `hpParabolicRescCLE1`. -/
lemma parabolicRescaleCLE_symm_apply (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (η : EuclideanSpace ℝ (Fin (m + 1))) :
    (hpParabolicRescCLE1 m s c hr).symm η =
      liftHoriz (r⁻¹ • hypersurfaceHorizProj η)
        ((r ^ 2)⁻¹ * (η (Fin.last m) - ⟪modelQuadInvolution m s c, hypersurfaceHorizProj η⟫)) :=
  rfl

/-- Translation shift $b_c = (c, \Phi_{m, s}(c))$ for parabolic rescaling around $c$. -/
noncomputable def parabolicRescaleShift (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  liftHoriz c (modelQuadPhase m s c)

/-- Parabolic rescaling scales the vertical distance to the graph of $\Phi_{m, s}$ by $r^{-2}$. -/
lemma parabolicRescale_vertical_eq (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (η : EuclideanSpace ℝ (Fin (m + 1))) :
    let ζ := (hpParabolicRescCLE1 m s c hr).symm (η - parabolicRescaleShift m s c)
    ζ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ζ) =
      (r ^ 2)⁻¹ * (η (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj η)) := by
  dsimp only
  rw [parabolicRescaleCLE_symm_apply, liftHoriz_last, hypersurfaceHorizProj_liftHoriz,
    modelQuadPhase_smul]
  have hsub_h : hypersurfaceHorizProj (η - parabolicRescaleShift m s c) =
      hypersurfaceHorizProj η - c := by
    rw [map_sub, parabolicRescaleShift, hypersurfaceHorizProj_liftHoriz]
  have hsub_v : (η - parabolicRescaleShift m s c) (Fin.last m) =
      η (Fin.last m) - modelQuadPhase m s c := by
    simp [parabolicRescaleShift]
  rw [hsub_h, hsub_v, modelQuadPhase_taylor m s c (hypersurfaceHorizProj η), inv_pow]
  ring

/-- Parabolic rescaling acts horizontally by $x \mapsto r^{-1}(x - c)$. -/
lemma parabolicRescale_horiz_eq (m s : ℕ) (c : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (η : EuclideanSpace ℝ (Fin (m + 1))) :
    hypersurfaceHorizProj
        ((hpParabolicRescCLE1 m s c hr).symm (η - parabolicRescaleShift m s c)) =
      r⁻¹ • (hypersurfaceHorizProj η - c) := by
  rw [parabolicRescaleCLE_symm_apply, hypersurfaceHorizProj_liftHoriz, map_sub,
    parabolicRescaleShift, hypersurfaceHorizProj_liftHoriz]

/-- Cube packing in $[-2, 2]^m$ at side length $r > 0$: every center lies in $[-2, 2]^m$ and the
open cube interiors are pairwise disjoint. -/
def IsQuadPacking (m : ℕ) (r : ℝ) (𝓢 : Finset (EuclideanSpace ℝ (Fin m))) : Prop :=
  0 < r ∧ (∀ c ∈ 𝓢, c ∈ hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4) ∧
    ∀ c₁ ∈ 𝓢, ∀ c₂ ∈ 𝓢, c₁ ≠ c₂ →
      Disjoint (interior (hypersurfaceCube c₁ r)) (interior (hypersurfaceCube c₂ r))

/-- Every hypersurface cube tiling of $[-1, 1]^m$ is in particular a cube packing in $[-2, 2]^m$. -/
lemma IsQuadPacking.of_tiling {m : ℕ} {r : ℝ} {𝓣 : Finset (EuclideanSpace ℝ (Fin m))}
    (h𝓣 : IsHypersurfaceCubeTiling m r 𝓣) : IsQuadPacking m r 𝓣 := by
  refine ⟨h𝓣.1, fun c hc i ↦ ?_, h𝓣.2.2.2⟩
  have hself : c ∈ hypersurfaceCube c r := fun j ↦ by simp; linarith [h𝓣.1]
  have hle := h𝓣.2.2.1 c hc hself i
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using hle

/-- Any subcollection of a cube packing is again a cube packing at the same scale. -/
lemma IsQuadPacking.subset {m : ℕ} {r : ℝ} {𝓢₁ 𝓢₂ : Finset (EuclideanSpace ℝ (Fin m))}
    (h : IsQuadPacking m r 𝓢₂) (hsub : 𝓢₁ ⊆ 𝓢₂) : IsQuadPacking m r 𝓢₁ :=
  ⟨h.1, fun c hc ↦ h.2.1 c (hsub hc), fun c₁ h₁ c₂ h₂ hne ↦ h.2.2 c₁ (hsub h₁) c₂ (hsub h₂) hne⟩

/-- Volume upper bound `#𝓢 ≤ (6 / r)^m` for any cube packing at scale `0 < r ≤ 2`. -/
lemma IsQuadPacking.card_le {m : ℕ} {r : ℝ} {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    (h𝓢 : IsQuadPacking m r 𝓢) (hr2 : r ≤ 2) :
    (𝓢.card : ℝ) ≤ (6 / r) ^ m := by
  have hr : 0 < r := h𝓢.1
  have hrm : 0 < r ^ m := pow_pos hr m
  have hsub : (⋃ c ∈ 𝓢, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 6 := by
    refine Set.iUnion₂_subset fun c hc x hx i ↦ ?_
    have hc4 := h𝓢.2.1 c hc i
    have hx' := interior_subset hx i
    simp only [PiLp.zero_apply, sub_zero] at hc4 ⊢
    have htri : |x i| ≤ |x i - c i| + |c i| := by
      simpa [sub_add_cancel] using abs_add_le (x i - c i) (c i)
    linarith
  have hvol : (𝓢.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤ ENNReal.ofReal ((6 : ℝ) ^ m) := by
    calc (𝓢.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
        = ∑ c ∈ 𝓢, volume (interior (hypersurfaceCube c r)) := by
            simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ 𝓢, interior (hypersurfaceCube c r)) :=
            (measure_biUnion_finset h𝓢.2.2 fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 6) := measure_mono hsub
      _ = ENNReal.ofReal ((6 : ℝ) ^ m) := volume_hypersurfaceCube 0 (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol
  rw [div_pow, le_div_iff₀ hrm]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

/-- Pointwise overlap bound for dilated cubes `{Q(c, B * r) : c ∈ 𝓢}` of a cube packing:
any subset `t ⊆ 𝓢` whose dilated cubes all contain `x ∈ ℝ^m` has cardinality at most
`⌈B + 1⌉₊ ^ m`. -/
lemma IsQuadPacking.overlap_card_le {m : ℕ} {r B : ℝ} {𝓢 t : Finset (EuclideanSpace ℝ (Fin m))}
    (h𝓢 : IsQuadPacking m r 𝓢) (hB : 0 ≤ B) (x : EuclideanSpace ℝ (Fin m))
    (ht : t ⊆ 𝓢) (hx : ∀ c ∈ t, x ∈ hypersurfaceCube c (B * r)) :
    t.card ≤ ⌈B + 1⌉₊ ^ m := by
  have hr : 0 < r := h𝓢.1
  have hsub : (⋃ c ∈ t, interior (hypersurfaceCube c r)) ⊆
      hypersurfaceCube x ((B + 1) * r) := by
    refine Set.iUnion₂_subset fun c hc y hy i ↦ ?_
    have hxc := hx c hc i
    have hyc := (interior_subset hy) i
    have htri : |y i - x i| ≤ |y i - c i| + |x i - c i| := by
      have heq : y i - x i = (y i - c i) + (-(x i - c i)) := by ring
      rw [heq]
      have h1 := abs_add_le (y i - c i) (-(x i - c i))
      rw [abs_neg] at h1
      exact h1
    linarith
  have hdisj : Set.PairwiseDisjoint (t : Set (EuclideanSpace ℝ (Fin m)))
      (fun c ↦ interior (hypersurfaceCube c r)) :=
    fun c₁ h₁ c₂ h₂ hne ↦ h𝓢.2.2 c₁ (ht h₁) c₂ (ht h₂) hne
  have hvol : (t.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m) ≤
      ENNReal.ofReal (((B + 1) * r) ^ m) := by
    calc (t.card : ℝ≥0∞) * ENNReal.ofReal (r ^ m)
        = ∑ c ∈ t, volume (interior (hypersurfaceCube c r)) := by
            simp [volume_interior_hypersurfaceCube _ hr.le]
      _ = volume (⋃ c ∈ t, interior (hypersurfaceCube c r)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
      _ ≤ volume (hypersurfaceCube x ((B + 1) * r)) := measure_mono hsub
      _ = ENNReal.ofReal (((B + 1) * r) ^ m) := volume_hypersurfaceCube x (by positivity)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_pow, mul_comm ((B + 1) ^ m) (r ^ m)] at hvol
  have hrm : 0 < r ^ m := pow_pos hr m
  have hreal : (t.card : ℝ) * r ^ m ≤ r ^ m * (B + 1) ^ m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  have hcard : (t.card : ℝ) ≤ (B + 1) ^ m := by nlinarith
  have hceil : (B + 1) ^ m ≤ (⌈B + 1⌉₊ : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) m
  exact_mod_cast hcard.trans hceil

/-- Positive non-vacuity witness for `IsQuadPacking` on $\mathbb{R}^2$ with at least two cubes,
exercising pairwise interior disjointness non-vacuously via `hypersurfaceGridTiling 2 1`. -/
theorem exists_isQuadPacking_fin2 :
    ∃ 𝓢 : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ 𝓢.card ∧ IsQuadPacking 2 1 𝓢 := by
  have hT := isHypersurfaceCubeTiling_hypersurfaceGridTiling 2 zero_lt_one le_rfl
  have h4 := hT.two_div_pow_le_card; norm_num at h4
  exact ⟨hypersurfaceGridTiling 2 1, by omega, IsQuadPacking.of_tiling hT⟩

/-- Negative witness refuting `IsQuadPacking` on $\mathbb{R}^2$ via a center outside $[-2, 2]^2$. -/
theorem exists_not_isQuadPacking_fin2 :
    ∃ 𝓢 : Finset (EuclideanSpace ℝ (Fin 2)), ¬ IsQuadPacking 2 1 𝓢 := by
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
  refine ⟨{p}, fun h ↦ ?_⟩
  have hp := h.2.1 p (Finset.mem_singleton_self p) 0
  simp [p] at hp
  norm_num at hp

/-- Aperture-$A$ Fourier support predicate for the model quadratic phase $\Phi_{m, s}$ over a
finite set of cube centers `𝓢`. -/
def IsQuadSupported (m s : ℕ) (δ A : ℝ) (𝓢 : Finset (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) : Prop :=
  ∀ c ∈ 𝓢, tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
    hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
      (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ))

/-- Equivalence between `IsQuadSupported` and `IsHypersurfaceDecouplingSupported` for
`modelQuadPhase m s`. -/
lemma isQuadSupported_iff_hypersurface {m s : ℕ} {δ A : ℝ}
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)} :
    IsQuadSupported m s δ A 𝓢 f ↔
      IsHypersurfaceDecouplingSupported (modelQuadPhase m s) δ A 𝓢 f := Iff.rfl

/-- Smooth Schwartz wave packet on $\mathbb{R}^3$ whose Fourier transform equals $1$ at `ζ` and
has support contained in `Metric.ball ζ (1 / 8)`. -/
private lemma exists_quadWitnessWavePacket (ζ : EuclideanSpace ℝ (Fin 3)) :
    ∃ W : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ)) ζ = 1 ∧
      tsupport (𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆ Metric.ball ζ (1 / 8) := by
  let χ := bourgainDemeterRadialBump 3 (by positivity : (0 : ℝ) < 1 / 8)
  let Φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun w ↦ (χ w : ℂ)
  have hΦ_supp : HasCompactSupport Φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ_sm : ContDiff ℝ ∞ Φ :=
    Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞)))
  let W := bourgainDemeterWavePacket hΦ_supp hΦ_sm zero_lt_one ζ
  refine ⟨W, ?_, ?_⟩
  · rw [← SchwartzMap.fourier_coe]
    change ((𝓕 W : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) ζ) = 1
    rw [bourgainDemeterWavePacket_fourier_apply hΦ_supp hΦ_sm zero_lt_one ζ ζ]
    simp [Φ, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
  · have hΦ_ts : tsupport Φ ⊆ Metric.ball 0 (1 / 8) :=
      (closure_minimal (fun w hw ↦ subset_tsupport _ (Complex.ofReal_ne_zero.mp hw))
        (isClosed_tsupport _)).trans (χ.tsupport_eq ▸ Metric.closedBall_subset_ball (by simp [χ]))
    simpa [SchwartzMap.fourier_coe] using
      bourgainDemeterWavePacket_tsupport_fourier_subset hΦ_supp hΦ_sm hΦ_ts zero_lt_one ζ

/-- Positive non-vacuity witness for `IsQuadSupported` on $\mathbb{R}^2$ using `{0}` and a
nonzero Fourier-localized Schwartz wave packet centered at the origin. -/
theorem exists_isQuadSupported_fin2 :
    ∃ (𝓢 : Finset (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ 𝓢 ∧ f 0 ≠ 0 ∧ IsQuadSupported 2 1 1 1 𝓢 f := by
  obtain ⟨W, hW0, hWts⟩ := exists_quadWitnessWavePacket 0
  have hW_ne : W ≠ 0 := fun h0 ↦ one_ne_zero (hW0.symm.trans (by simp [h0, Real.fourier_eq]))
  refine ⟨{0}, fun _ ↦ W, Finset.mem_singleton_self 0, hW_ne, fun c hc ξ hξ ↦ ?_⟩
  rcases Finset.mem_singleton.mp hc with rfl
  have hcoord : ∀ j : Fin 3, |ξ j| ≤ 1 / 8 := fun j ↦
    (by simpa using PiLp.norm_apply_le ξ j : |ξ j| ≤ ‖ξ‖).trans
      (le_of_lt (by simpa [Metric.mem_ball] using hWts hξ))
  refine ⟨⟨mem_unitFreqCube_iff_abs_le.mpr fun i ↦ (hcoord i.castSucc).trans (by norm_num),
    fun i ↦ by rw [one_mul, Real.sqrt_one]; simpa using (hcoord i.castSucc).trans (by norm_num)⟩,
    ?_⟩
  have hquad : |modelQuadPhase 2 1 (hypersurfaceHorizProj ξ)| ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [modelQuadPhase_def, Fin.sum_univ_two]
    simp only [hypersurfaceHorizProj_apply, modelQuadSign_def, Fin.val_zero, Fin.val_one,
      Nat.zero_lt_one, lt_self_iff_false, ↓reduceIte, one_mul, neg_one_mul, abs_le]
    constructor <;> nlinarith [abs_le.mp (hcoord (Fin.castSucc 0)),
      abs_le.mp (hcoord (Fin.castSucc 1)), sq_nonneg (ξ (Fin.castSucc 0)),
      sq_nonneg (ξ (Fin.castSucc 1))]
  rw [one_mul, abs_le]
  constructor <;> linarith [abs_le.mp (hcoord (Fin.last 2)), abs_le.mp hquad]

/-- Negative witness refuting `IsQuadSupported` on $\mathbb{R}^2$ via an off-shell wave packet. -/
theorem exists_not_isQuadSupported_fin2 :
    ∃ (𝓢 : Finset (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
      ¬ IsQuadSupported 2 1 1 1 𝓢 f := by
  let ζ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (Fin.last 2) 10
  obtain ⟨W, hWζ, _⟩ := exists_quadWitnessWavePacket ζ
  refine ⟨{0}, fun _ ↦ W, fun h ↦ ?_⟩
  have hmem : ζ ∈ tsupport (𝓕 (W : EuclideanSpace ℝ (Fin 3) → ℂ)) :=
    subset_tsupport _ (Function.mem_support.mpr (by rw [hWζ]; exact one_ne_zero))
  have hnbhd := (h 0 (Finset.mem_singleton_self 0) hmem).2
  have hproj : hypersurfaceHorizProj ζ = 0 := by
    ext i; fin_cases i <;> simp [hypersurfaceHorizProj_apply, ζ]
  rw [hproj] at hnbhd
  simp [modelQuadPhase, ζ] at hnbhd

/-- **Parabolic rescaling for decoupling on `modelQuadPhase m s`**: if a subcollection `𝓢₀` of a
`√δ`-packing has every cube meeting `Q(c₀, r₀)` with `2 * A * √δ ≤ r₀`, then rescaling by
`hpParabolicRescCLE1 m s c₀ hr₀` transfers any `ℓ^p(L^p)` decoupling bound at scale `δ / r₀^2`
(with the exact same aperture `A`) directly to `∑ c ∈ 𝓢₀, f c`. -/
theorem parabolic_rescaling_decoupling {m s : ℕ} {δ r₀ A p D : ℝ}
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hp : 0 < p)
    (hscale : 2 * A * Real.sqrt δ ≤ r₀)
    (c₀ : EuclideanSpace ℝ (Fin m))
    (𝓢₀ : Finset (EuclideanSpace ℝ (Fin m)))
    (hpack : IsQuadPacking m (Real.sqrt δ) 𝓢₀)
    (hnear : ∀ c ∈ 𝓢₀, ∃ x, x ∈ hypersurfaceCube c₀ r₀ ∧
      x ∈ hypersurfaceCube c (A * Real.sqrt δ))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hf : IsQuadSupported m s δ A 𝓢₀ f)
    (hdec : ∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))),
      IsQuadPacking m (Real.sqrt (δ / r₀ ^ 2)) 𝓢' →
      ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        IsQuadSupported m s (δ / r₀ ^ 2) A 𝓢' g →
        (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal D *
            (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :
    (∫⁻ x, ‖∑ c ∈ 𝓢₀, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal D *
        (∑ c ∈ 𝓢₀, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun c ↦ r₀⁻¹ • (c - c₀)
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have h1 := congrArg (fun u ↦ r₀ • u) hab
    simp only [φ, smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul] at h1
    exact sub_left_inj.mp h1
  let 𝓢' : Finset (EuclideanSpace ℝ (Fin m)) := 𝓢₀.image φ
  have hδ' : 0 < δ / r₀ ^ 2 := div_pos hδ (sq_pos_of_pos hr₀)
  have hsqrt' : Real.sqrt (δ / r₀ ^ 2) = Real.sqrt δ / r₀ := by
    rw [Real.sqrt_div hδ.le, Real.sqrt_sq hr₀.le]
  have hpack' : IsQuadPacking m (Real.sqrt (δ / r₀ ^ 2)) 𝓢' := by
    refine ⟨Real.sqrt_pos.mpr hδ', ?_, ?_⟩
    · intro c' hc' i
      rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
      rcases hnear c hc with ⟨x, hx0, hxc⟩
      have h1 := hx0 i; have h2 := hxc i
      have hdist : |c i - c₀ i| ≤ (r₀ + A * Real.sqrt δ) / 2 := by
        have heq : c i - c₀ i = (x i - c₀ i) + (-(x i - c i)) := by ring
        rw [heq]
        have htri := abs_add_le (x i - c₀ i) (-(x i - c i))
        rw [abs_neg] at htri
        linarith
      simp only [φ, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero, smul_eq_mul,
        abs_mul, abs_of_pos (inv_pos.mpr hr₀)]
      have hnum : (r₀ + A * Real.sqrt δ) / 2 ≤ 2 * r₀ := by linarith
      calc r₀⁻¹ * |c i - c₀ i| ≤ r₀⁻¹ * (2 * r₀) :=
            mul_le_mul_of_nonneg_left (hdist.trans hnum) (by positivity)
        _ = 4 / 2 := by field_simp [hr₀.ne']; norm_num
    · intro c₁' hc₁' c₂' hc₂' hne
      rcases Finset.mem_image.mp hc₁' with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp hc₂' with ⟨c₂, hc₂, rfl⟩
      have hne0 : c₁ ≠ c₂ := fun h ↦ hne (congrArg φ h)
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      rw [interior_hypersurfaceCube_eq] at hu₁ hu₂
      have hdisj := Set.disjoint_left.mp (hpack.2.2 c₁ hc₁ c₂ hc₂ hne0)
      refine hdisj (a := c₀ + r₀ • u) ?_ ?_
      · rw [interior_hypersurfaceCube_eq]; intro i
        have hi := hu₁ i
        rw [hsqrt'] at hi
        simp only [φ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
        have hlin : c₀ i + r₀ * u i - c₁ i = r₀ * (u i - r₀⁻¹ * (c₁ i - c₀ i)) := by
          field_simp [hr₀.ne']; ring
        calc |c₀ i + r₀ * u i - c₁ i|
            = |r₀ * (u i - r₀⁻¹ * (c₁ i - c₀ i))| := by rw [hlin]
          _ = r₀ * |u i - r₀⁻¹ * (c₁ i - c₀ i)| := by rw [abs_mul, abs_of_pos hr₀]
          _ < r₀ * (Real.sqrt δ / r₀ / 2) := mul_lt_mul_of_pos_left hi hr₀
          _ = Real.sqrt δ / 2 := by field_simp [hr₀.ne']
      · rw [interior_hypersurfaceCube_eq]; intro i
        have hi := hu₂ i
        rw [hsqrt'] at hi
        simp only [φ, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
        have hlin : c₀ i + r₀ * u i - c₂ i = r₀ * (u i - r₀⁻¹ * (c₂ i - c₀ i)) := by
          field_simp [hr₀.ne']; ring
        calc |c₀ i + r₀ * u i - c₂ i|
            = |r₀ * (u i - r₀⁻¹ * (c₂ i - c₀ i))| := by rw [hlin]
          _ = r₀ * |u i - r₀⁻¹ * (c₂ i - c₀ i)| := by rw [abs_mul, abs_of_pos hr₀]
          _ < r₀ * (Real.sqrt δ / r₀ / 2) := mul_lt_mul_of_pos_left hi hr₀
          _ = Real.sqrt δ / 2 := by field_simp [hr₀.ne']
  -- Define rescaled Schwartz pieces `g c'` such that `f c = schwartzFreqAffine A b (g (φ c))`.
  let A_cle := hpParabolicRescCLE1 m s c₀ hr₀
  let b := parabolicRescaleShift m s c₀
  let g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) := fun c' ↦
    schwartzFreqAffine A_cle.symm (-(A_cle.symm b)) (f (c₀ + r₀ • c'))
  have hg_inv : ∀ c : EuclideanSpace ℝ (Fin m),
      schwartzFreqAffine A_cle b (g (φ c)) = f c := fun c ↦ by
    have hc_eq : c₀ + r₀ • φ c = c := by
      simp [φ, smul_smul, mul_inv_cancel₀ hr₀.ne']
    ext x
    rw [schwartzFreqAffine_apply, show g (φ c) = schwartzFreqAffine A_cle.symm (-(A_cle.symm b))
      (f c) by simp [g, hc_eq], schwartzFreqAffine_apply]
    have hadj : cleAdjoint A_cle.symm (cleAdjoint A_cle x) = x := by
      rw [← cleAdjoint_symm]; exact (cleAdjoint A_cle).symm_apply_apply x
    rw [hadj, smul_smul]
    have hphase : ⟪x, b⟫ + ⟪cleAdjoint A_cle x, -(A_cle.symm b)⟫ = 0 := by
      rw [inner_neg_right, cleAdjoint_inner_left, A_cle.apply_symm_apply]; ring
    have he1 : 𝐞 ⟪x, b⟫ * 𝐞 ⟪cleAdjoint A_cle x, -(A_cle.symm b)⟫ = 1 := by
      rw [← AddChar.map_add_eq_mul, hphase, AddChar.map_zero_eq_one]
    rw [he1, one_smul]
  have hg_supp : IsQuadSupported m s (δ / r₀ ^ 2) A 𝓢' g := by
    intro c' hc' ζ hζ
    rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    have hc_eq : c₀ + r₀ • φ c = c := by simp [φ, smul_smul, mul_inv_cancel₀ hr₀.ne']
    have hg_eq : g (φ c) = schwartzFreqAffine A_cle.symm (-(A_cle.symm b)) (f c) := by
      simp [g, hc_eq]
    rw [hg_eq, tsupport_fourier_schwartzFreqAffine] at hζ
    rcases hζ with ⟨η, hη, rfl⟩
    have hη_in := hf c hc hη
    have hζ_eq : A_cle.symm η + -(A_cle.symm b) = A_cle.symm (η - b) := by
      rw [map_sub]; abel
    dsimp only
    rw [hζ_eq]
    refine ⟨?_, ?_⟩
    · -- Horizontal support inside `[-1, 1]^m ∩ Q(φ c, A √(δ / r₀^2))`.
      rw [parabolicRescale_horiz_eq]
      refine ⟨?_, ?_⟩
      · rw [mem_unitFreqCube_iff_abs_le]; intro i
        rcases hnear c hc with ⟨x, hx0, hxc⟩
        have h1 := hx0 i; have h2 := hxc i; have h3 := hη_in.1.2 i
        have hdist : |hypersurfaceHorizProj η i - c₀ i| ≤ r₀ := by
          have heq : hypersurfaceHorizProj η i - c₀ i =
              (hypersurfaceHorizProj η i - c i) + (-(x i - c i)) + (x i - c₀ i) := by ring
          rw [heq]
          have htri1 := abs_add_le ((hypersurfaceHorizProj η i - c i) + (-(x i - c i))) (x i - c₀ i)
          have htri2 := abs_add_le (hypersurfaceHorizProj η i - c i) (-(x i - c i))
          rw [abs_neg] at htri2
          linarith
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hr₀)]
        calc r₀⁻¹ * |hypersurfaceHorizProj η i - c₀ i| ≤ r₀⁻¹ * r₀ :=
              mul_le_mul_of_nonneg_left hdist (by positivity)
          _ = 1 := inv_mul_cancel₀ hr₀.ne'
      · intro i
        rw [hsqrt']
        simp only [φ, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hr₀)]
        have heq : hypersurfaceHorizProj η i - c₀ i - (c i - c₀ i) =
            hypersurfaceHorizProj η i - c i := by ring
        rw [heq]
        have h3 := hη_in.1.2 i
        calc r₀⁻¹ * |hypersurfaceHorizProj η i - c i|
            ≤ r₀⁻¹ * (A * Real.sqrt δ / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = A * (Real.sqrt δ / r₀) / 2 := by ring
    · -- Vertical support inside `A * (δ / r₀^2)`.
      rw [parabolicRescale_vertical_eq, abs_mul, abs_of_pos (by positivity : 0 < (r₀ ^ 2)⁻¹)]
      calc (r₀ ^ 2)⁻¹ * |η (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj η)|
          ≤ (r₀ ^ 2)⁻¹ * (A * δ) := mul_le_mul_of_nonneg_left hη_in.2 (by positivity)
        _ = A * (δ / r₀ ^ 2) := by ring
  -- Apply `hdec` to `g` on `𝓢'` and transfer via `decoupling_schwartzFreqAffine_iff`.
  have hdec_g := hdec 𝓢' hpack' g hg_supp
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqtop : q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have h_iff := decoupling_schwartzFreqAffine_iff A_cle b q hp (ENNReal.ofReal D) 𝓢' g
  have h_eLp_g : eLpNorm (∑ c' ∈ 𝓢', (g c' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) q volume ≤
      ENNReal.ofReal D *
        (∑ c' ∈ 𝓢', eLpNorm (g c' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) q volume ^ p) ^
          (1 / p) := by
    have hcont : Continuous (∑ c' ∈ 𝓢', (g c' : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
      have heq : (∑ c' ∈ 𝓢', (g c' : _ → ℂ)) = fun x ↦ ∑ c' ∈ 𝓢', (g c' : _ → ℂ) x := by
        ext x; simp
      rw [heq]; exact continuous_finsetSum 𝓢' fun c' _ ↦ (g c').continuous
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hcont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    have hlhs : (∫⁻ x, ‖(∑ c' ∈ 𝓢', (g c' : _ → ℂ)) x‖ₑ ^ p) ^ (1 / p) =
        (∫⁻ x, ‖∑ c' ∈ 𝓢', (g c' : _ → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
      congr 1; refine lintegral_congr fun x ↦ ?_; simp
    have hrhs : ∑ c' ∈ 𝓢', eLpNorm (g c' : _ → ℂ) q volume ^ p =
        ∑ c' ∈ 𝓢', ∫⁻ x, ‖(g c' : _ → ℂ) x‖ₑ ^ p := by
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (g c').continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        ENNReal.rpow_one]
    rw [hlhs, hrhs]; exact hdec_g
  have h_eLp_aff := h_iff.mpr h_eLp_g
  have hsum_eq : (∑ c' ∈ 𝓢', (schwartzFreqAffine A_cle b (g c') : _ → ℂ)) =
      fun x ↦ ∑ c ∈ 𝓢₀, (f c : _ → ℂ) x := by
    ext x
    simp only [Finset.sum_apply, 𝓢', Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hg_inv c]
  have hrhs_eq : ∑ c' ∈ 𝓢', eLpNorm (schwartzFreqAffine A_cle b (g c') : _ → ℂ) q volume ^ p =
      ∑ c ∈ 𝓢₀, ∫⁻ x, ‖(f c : _ → ℂ) x‖ₑ ^ p := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hg_inv c, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
        (f c).continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hcont_f : Continuous (fun x ↦ ∑ c ∈ 𝓢₀, (f c : _ → ℂ) x) :=
    continuous_finsetSum 𝓢₀ fun c _ ↦ (f c).continuous
  rw [hsum_eq, hrhs_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
      hcont_f.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at h_eLp_aff
  exact h_eLp_aff

end ParabolicRescaling

section PlateContainment

/-- Explicit plate-width constant for `modelQuadPhase m s` over a `C₁ * ρ`-cube centered in
`[-2, 2]^m`. -/
noncomputable def modelQuadPlateConst (m : ℕ) (A C₁ : ℝ) : ℝ :=
  A + (m : ℝ) * C₁ ^ 2 + (m : ℝ) * C₁ + Real.sqrt (m : ℝ) * C₁ + 1

/-- Positivity of the plate-width constant `modelQuadPlateConst m A C₁` for `A, C₁ ≥ 0`. -/
lemma modelQuadPlateConst_pos (m : ℕ) {A C₁ : ℝ} (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) :
    0 < modelQuadPlateConst m A C₁ := by
  dsimp only [modelQuadPlateConst]; positivity

/-- **Anisotropic plate containment** for `modelQuadPhase m s`: if `c₀ ∈ [-2, 2]^m`, `δ ≤ ρ²`,
`ρ ≤ 1`, and `ξ ∈ N_{A δ}^{Φ_{m, s}}(Q(c₀, C₁ ρ))`, then `ξ` lies in the tangent
`(C ρ) × ... × (C ρ) × (C ρ²)` plate around `(c₀, Φ_{m, s}(c₀))` with unit normal
`modelQuadNormal m s c₀`. -/
theorem plate_containment_modelQuad {m s : ℕ} {δ ρ A C₁ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδρ : δ ≤ ρ ^ 2) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁)
    {c₀ : EuclideanSpace ℝ (Fin m)} (hc₀ : c₀ ∈ hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4)
    {ξ : EuclideanSpace ℝ (Fin (m + 1))}
    (hξ : ξ ∈ hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
      (hypersurfaceCube c₀ (C₁ * ρ))) :
    let ξ₀ := liftHoriz c₀ (modelQuadPhase m s c₀)
    let n := modelQuadNormal m s c₀
    let C₀ := modelQuadPlateConst m A C₁
    ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ C₀ * ρ ∧ |⟪ξ - ξ₀, n⟫| ≤ C₀ * ρ ^ 2 := by
  dsimp only
  set ξ₀ := liftHoriz c₀ (modelQuadPhase m s c₀)
  set n := modelQuadNormal m s c₀
  set C₀ := modelQuadPlateConst m A C₁
  set x := hypersurfaceHorizProj ξ
  have hx_diff : ‖x - c₀‖ ≤ Real.sqrt (m : ℝ) * (C₁ * ρ / 2) := by
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin m, ‖x i - c₀ i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin m, (C₁ * ρ / 2) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hξ.1 i) 2
      _ = Real.sqrt ((m : ℝ) * (C₁ * ρ / 2) ^ 2) := by simp
      _ = Real.sqrt (m : ℝ) * (C₁ * ρ / 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by positivity)]
  have hc₀_norm : ‖c₀‖ ≤ 2 * Real.sqrt (m : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ i : Fin m, ‖c₀ i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Fin m, (2 : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
          have hi := hc₀ i
          simp only [PiLp.zero_apply, sub_zero, show (4 : ℝ) / 2 = 2 by norm_num] at hi
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = Real.sqrt ((m : ℝ) * (2 : ℝ) ^ 2) := by simp
      _ = 2 * Real.sqrt (m : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (by norm_num)]; ring
  have hquad_le : |modelQuadPhase m s (x - c₀)| ≤ (m : ℝ) * C₁ ^ 2 * ρ ^ 2 / 8 := by
    have hsq : ‖x - c₀‖ ^ 2 ≤ (m : ℝ) * (C₁ * ρ / 2) ^ 2 := by
      calc ‖x - c₀‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * (C₁ * ρ / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hx_diff 2
        _ = (m : ℝ) * (C₁ * ρ / 2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc |modelQuadPhase m s (x - c₀)| ≤ (1 / 2 : ℝ) * ‖x - c₀‖ ^ 2 :=
          abs_modelQuadPhase_le m s (x - c₀)
      _ ≤ (1 / 2 : ℝ) * ((m : ℝ) * (C₁ * ρ / 2) ^ 2) := by linarith
      _ = (m : ℝ) * C₁ ^ 2 * ρ ^ 2 / 8 := by ring
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + ‖c₀‖ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖c₀‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖c₀‖])
  have hinv_le1 : (Real.sqrt (1 + ‖c₀‖ ^ 2))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hsqrt_ge1
  have hpar : |⟪ξ - ξ₀, n⟫| ≤ C₀ * ρ ^ 2 := by
    rw [inner_sub_modelQuadNormal, abs_mul, abs_of_pos (by positivity)]
    have hsum : |(ξ (Fin.last m) - modelQuadPhase m s x) + modelQuadPhase m s (x - c₀)| ≤
        (A + (m : ℝ) * C₁ ^ 2 / 8) * ρ ^ 2 := by
      have htri := abs_add_le (ξ (Fin.last m) - modelQuadPhase m s x) (modelQuadPhase m s (x - c₀))
      have hAd : A * δ ≤ A * ρ ^ 2 := mul_le_mul_of_nonneg_left hδρ hA
      nlinarith [hξ.2, hquad_le]
    have h1 : (Real.sqrt (1 + ‖c₀‖ ^ 2))⁻¹ *
        |(ξ (Fin.last m) - modelQuadPhase m s x) + modelQuadPhase m s (x - c₀)| ≤
        1 * ((A + (m : ℝ) * C₁ ^ 2 / 8) * ρ ^ 2) :=
      mul_le_mul hinv_le1 hsum (abs_nonneg _) zero_le_one
    have hC_ge : A + (m : ℝ) * C₁ ^ 2 / 8 ≤ C₀ := by
      dsimp [C₀, modelQuadPlateConst]
      nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg C₁),
        mul_nonneg (Nat.cast_nonneg m) hC₁,
        mul_nonneg (Real.sqrt_nonneg (m : ℝ)) hC₁]
    nlinarith [sq_nonneg ρ]
  have hperp : ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ C₀ * ρ := by
    have horth : ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ ‖ξ - ξ₀‖ := by
      have hsq : ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ^ 2 = ‖ξ - ξ₀‖ ^ 2 - ⟪ξ - ξ₀, n⟫ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_modelQuadNormal, mul_one, Real.norm_eq_abs,
          sq_abs, inner_smul_right]
        ring
      have hle : ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ^ 2 ≤ ‖ξ - ξ₀‖ ^ 2 := by
        nlinarith [sq_nonneg ⟪ξ - ξ₀, n⟫]
      nlinarith [norm_nonneg ((ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n), norm_nonneg (ξ - ξ₀)]
    have hsub_eq : ξ - ξ₀ = liftHoriz (x - c₀) (ξ (Fin.last m) - modelQuadPhase m s c₀) := by
      rw [← liftHoriz_sub, liftHoriz_proj]
    have hnorm_le : ‖ξ - ξ₀‖ ≤ ‖x - c₀‖ + |ξ (Fin.last m) - modelQuadPhase m s c₀| := by
      rw [hsub_eq]; exact norm_liftHoriz_le _ _
    have hv_le : |ξ (Fin.last m) - modelQuadPhase m s c₀| ≤
        A * ρ ^ 2 + ‖c₀‖ * ‖x - c₀‖ + (m : ℝ) * C₁ ^ 2 * ρ ^ 2 / 8 := by
      have heq : ξ (Fin.last m) - modelQuadPhase m s c₀ =
          (ξ (Fin.last m) - modelQuadPhase m s x) + ⟪modelQuadInvolution m s c₀, x - c₀⟫ +
            modelQuadPhase m s (x - c₀) := by
        rw [modelQuadPhase_taylor m s c₀ x]; ring
      rw [heq]
      have htri1 := abs_add_le
        ((ξ (Fin.last m) - modelQuadPhase m s x) + ⟪modelQuadInvolution m s c₀, x - c₀⟫)
        (modelQuadPhase m s (x - c₀))
      have htri2 := abs_add_le
        (ξ (Fin.last m) - modelQuadPhase m s x) ⟪modelQuadInvolution m s c₀, x - c₀⟫
      have hlin : |⟪modelQuadInvolution m s c₀, x - c₀⟫| ≤ ‖c₀‖ * ‖x - c₀‖ := by
        calc |⟪modelQuadInvolution m s c₀, x - c₀⟫|
            ≤ ‖modelQuadInvolution m s c₀‖ * ‖x - c₀‖ := abs_real_inner_le_norm _ _
          _ = ‖c₀‖ * ‖x - c₀‖ := by rw [(modelQuadInvolution m s).norm_map]
      have hAd : A * δ ≤ A * ρ ^ 2 := mul_le_mul_of_nonneg_left hδρ hA
      linarith [hξ.2, hquad_le]
    have hprod_le : ‖c₀‖ * ‖x - c₀‖ ≤ (m : ℝ) * C₁ * ρ := by
      have h1 := mul_le_mul hc₀_norm hx_diff (norm_nonneg _) (by positivity)
      calc ‖c₀‖ * ‖x - c₀‖ ≤ 2 * Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * (C₁ * ρ / 2)) := h1
        _ = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (C₁ * ρ) := by ring
        _ = (m : ℝ) * C₁ * ρ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]; ring
    have hρ2_le : ρ ^ 2 ≤ ρ := by nlinarith
    have hAρ2 : A * ρ ^ 2 ≤ A * ρ := mul_le_mul_of_nonneg_left hρ2_le hA
    have hmρ2 : (m : ℝ) * C₁ ^ 2 * ρ ^ 2 / 8 ≤ (m : ℝ) * C₁ ^ 2 * ρ := by
      have h1 : (m : ℝ) * C₁ ^ 2 * ρ ^ 2 ≤ (m : ℝ) * C₁ ^ 2 * ρ :=
        mul_le_mul_of_nonneg_left hρ2_le (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg C₁)]
    have hsqrt_half : Real.sqrt (m : ℝ) * (C₁ * ρ / 2) ≤ Real.sqrt (m : ℝ) * C₁ * ρ := by
      have hnn : 0 ≤ Real.sqrt (m : ℝ) * C₁ * ρ := by positivity
      linarith
    have htot : ‖ξ - ξ₀‖ ≤ C₀ * ρ := by
      dsimp [C₀, modelQuadPlateConst]
      nlinarith
    exact horth.trans htot
  exact ⟨hperp, hpar⟩

/-- Ball containment corollary of `plate_containment_modelQuad` for `weighted_lp_le_weighted_l2`. -/
theorem ball_containment_modelQuad {m s : ℕ} {δ ρ A C₁ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδρ : δ ≤ ρ ^ 2) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁)
    {c₀ : EuclideanSpace ℝ (Fin m)} (hc₀ : c₀ ∈ hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4)
    {ξ : EuclideanSpace ℝ (Fin (m + 1))}
    (hξ : ξ ∈ hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
      (hypersurfaceCube c₀ (C₁ * ρ))) :
    ξ ∈ Metric.closedBall (liftHoriz c₀ (modelQuadPhase m s c₀))
      (2 * modelQuadPlateConst m A C₁ * ρ) := by
  have ⟨hperp, hpar⟩ := plate_containment_modelQuad (s := s) hρ hρ1 hδρ hA hC₁ hc₀ hξ
  set ξ₀ := liftHoriz c₀ (modelQuadPhase m s c₀)
  set n := modelQuadNormal m s c₀
  have hdecomp : ξ - ξ₀ = ((ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n) + ⟪ξ - ξ₀, n⟫ • n := by abel
  rw [Metric.mem_closedBall, dist_eq_norm, hdecomp]
  calc ‖((ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n) + ⟪ξ - ξ₀, n⟫ • n‖
      ≤ ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ + ‖⟪ξ - ξ₀, n⟫ • n‖ := norm_add_le _ _
    _ = ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ + |⟪ξ - ξ₀, n⟫| := by
        rw [norm_smul, norm_modelQuadNormal, mul_one, Real.norm_eq_abs]
    _ ≤ modelQuadPlateConst m A C₁ * ρ + modelQuadPlateConst m A C₁ * ρ ^ 2 :=
        add_le_add hperp hpar
    _ ≤ 2 * modelQuadPlateConst m A C₁ * ρ := by
        have hC := modelQuadPlateConst_pos m hA hC₁
        have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
        nlinarith

end PlateContainment

section HierarchicalGrid

/-- Center of the `a`-th level-`M` grid cube of side `M⁻¹` inside `[-1, 1]^m`. -/
noncomputable def gridCenter (m M : ℕ) (a : Fin m → Fin (2 * M)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ -1 + ((a i : ℝ) + 1 / 2) / (M : ℝ)

/-- Coordinate evaluation of the level-$M$ grid center `gridCenter m M a`. -/
@[simp]
lemma gridCenter_apply (m M : ℕ) (a : Fin m → Fin (2 * M)) (i : Fin m) :
    gridCenter m M a i = -1 + ((a i : ℝ) + 1 / 2) / (M : ℝ) := rfl

/-- Every level-$M$ grid center lies inside the unit frequency cube $[-1, 1]^m$. -/
lemma gridCenter_mem_unitFreqCube {m M : ℕ} (hM : 0 < M) (a : Fin m → Fin (2 * M)) :
    gridCenter m M a ∈ unitFreqCube m := by
  rw [mem_unitFreqCube_iff_abs_le]
  intro i
  rw [gridCenter_apply, abs_le]
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ha_ge : (0 : ℝ) ≤ (a i : ℝ) := Nat.cast_nonneg _
  have ha_lt : (a i : ℝ) + 1 ≤ (2 * M : ℕ) := by exact_mod_cast (a i).isLt
  have ha_le : ((a i : ℝ) + 1 / 2) / (M : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hMr]; push_cast at ha_lt; linarith
  have ha_nn : 0 ≤ ((a i : ℝ) + 1 / 2) / (M : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Every level-$M$ grid center lies inside the expanded cube $[-2, 2]^m$. -/
lemma gridCenter_mem_cube4 {m M : ℕ} (hM : 0 < M) (a : Fin m → Fin (2 * M)) :
    gridCenter m M a ∈ hypersurfaceCube (0 : EuclideanSpace ℝ (Fin m)) 4 := by
  intro i
  have h1 := mem_unitFreqCube_iff_abs_le.mp (gridCenter_mem_unitFreqCube hM a) i
  simp only [PiLp.zero_apply, sub_zero]
  linarith

/-- Deterministic level-`M` grid index of a point `x ∈ [-1, 1]^m`. -/
noncomputable def gridIdx (m M : ℕ) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin m)) :
    Fin m → Fin (2 * M) :=
  fun i ↦ ⟨min (2 * M - 1) ⌊(M : ℝ) * (x i + 1)⌋₊, by omega⟩

/-- Every point $x \in [-1, 1]^m$ lies in the level-$M$ grid cube indexed by `gridIdx m M hM x`. -/
lemma mem_gridCube_gridIdx {m M : ℕ} (hM : 0 < M) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ unitFreqCube m) :
    x ∈ hypersurfaceCube (gridCenter m M (gridIdx m M hM x)) (M : ℝ)⁻¹ := by
  intro i
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hxi := abs_le.mp (mem_unitFreqCube_iff_abs_le.mp hx i)
  set y : ℝ := (M : ℝ) * (x i + 1)
  have hy_nn : 0 ≤ y := mul_nonneg hMr.le (by linarith)
  have hy_le : y ≤ (2 * M : ℕ) := by push_cast; nlinarith
  simp only [gridCenter_apply, gridIdx]
  have hkey : |y - ((min (2 * M - 1) ⌊y⌋₊ : ℕ) : ℝ) - 1 / 2| ≤ 1 / 2 := by
    rcases lt_or_ge ⌊y⌋₊ (2 * M) with hlt | hge
    · rw [min_eq_right (by omega)]
      have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_nn
      have hfl1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have hfl_eq : ⌊y⌋₊ = 2 * M := le_antisymm (Nat.floor_le_of_le hy_le) hge
      have hy_eq : y = (2 * M : ℕ) := le_antisymm hy_le (hfl_eq ▸ Nat.floor_le hy_nn)
      rw [min_eq_left (by omega), hy_eq, Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_one]
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hdiff : x i - (-1 + ((min (2 * M - 1) ⌊y⌋₊ : ℕ) + 1 / 2) / (M : ℝ)) =
      (y - ((min (2 * M - 1) ⌊y⌋₊ : ℕ) : ℝ) - 1 / 2) / (M : ℝ) := by
    dsimp [y]; field_simp [hMr.ne']; ring
  rw [hdiff, abs_div, abs_of_pos hMr, div_le_iff₀ hMr]
  calc |y - ((min (2 * M - 1) ⌊y⌋₊ : ℕ) : ℝ) - 1 / 2| ≤ 1 / 2 := hkey
    _ = (M : ℝ)⁻¹ / 2 * (M : ℝ) := by field_simp [hMr.ne']

/-- Unique level-`M₁` parent of a level-`q * M₁` grid index via exact integer division. -/
def gridParent (m M₁ q : ℕ) (b : Fin m → Fin (2 * (q * M₁))) :
    Fin m → Fin (2 * M₁) :=
  fun i ↦ ⟨(b i).val / q, Nat.div_lt_of_lt_mul (by
    have h := (b i).isLt
    have hmul : 2 * (q * M₁) = q * (2 * M₁) := by ring
    omega)⟩

/-- Hierarchy compatibility: the parent of a point's level-$(q M_1)$ index is its level-$M_1$
index. -/
lemma gridParent_gridIdx {m M₁ q : ℕ} (hM₁ : 0 < M₁) (hq : 0 < q)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ unitFreqCube m) :
    gridParent m M₁ q (gridIdx m (q * M₁) (mul_pos hq hM₁) x) =
      gridIdx m M₁ hM₁ x := by
  ext i
  simp only [gridParent, gridIdx]
  have hMr : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hxi := abs_le.mp (mem_unitFreqCube_iff_abs_le.mp hx i)
  set y : ℝ := (M₁ : ℝ) * (x i + 1)
  have hy_nn : 0 ≤ y := mul_nonneg hMr.le (by linarith)
  have hy_le : y ≤ (2 * M₁ : ℕ) := by push_cast; nlinarith
  have hqy : ((q * M₁ : ℕ) : ℝ) * (x i + 1) = (q : ℝ) * y := by
    push_cast; dsimp [y]; ring
  rw [hqy]
  rcases lt_or_ge y (2 * M₁ : ℕ) with hlt | hge
  · have hfl_lt : ⌊y⌋₊ < 2 * M₁ := (Nat.floor_lt hy_nn).mpr hlt
    have hqfl_lt : ⌊(q : ℝ) * y⌋₊ < 2 * (q * M₁) := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      have h1 : (q : ℝ) * y < (q : ℝ) * (2 * M₁ : ℕ) := mul_lt_mul_of_pos_left hlt hqr
      have h2 : (q : ℝ) * (2 * M₁ : ℕ) = ((2 * (q * M₁) : ℕ) : ℝ) := by push_cast; ring
      linarith
    rw [min_eq_right (by omega), min_eq_right (by omega)]
    have hlo : ⌊y⌋₊ * q ≤ ⌊(q : ℝ) * y⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hy_nn) hqr.le
    have hhi : ⌊(q : ℝ) * y⌋₊ < (⌊y⌋₊ + 1) * q := by
      refine (Nat.floor_lt (by positivity)).mpr ?_
      push_cast
      rw [mul_comm (_ + 1)]
      exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) hqr
    exact Nat.div_eq_of_lt_le hlo hhi
  · have hy_eq : y = (2 * M₁ : ℕ) := le_antisymm hy_le hge
    have hfl1 : ⌊y⌋₊ = 2 * M₁ := by rw [hy_eq]; exact Nat.floor_natCast _
    have hfl2 : ⌊(q : ℝ) * y⌋₊ = 2 * (q * M₁) := by
      rw [hy_eq]
      have heq : (q : ℝ) * (2 * M₁ : ℕ) = ((2 * (q * M₁) : ℕ) : ℝ) := by push_cast; ring
      rw [heq]; exact Nat.floor_natCast _
    rw [hfl1, hfl2, min_eq_left (by omega), min_eq_left (by omega)]
    have hpos : 1 ≤ 2 * (q * M₁) := by nlinarith
    have hlo : (2 * M₁ - 1) * q ≤ 2 * (q * M₁) - 1 := by
      have h1 : (2 * M₁ - 1) * q + q = 2 * (q * M₁) := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by
          have : 1 ≤ 2 * M₁ := by omega
          exact Nat.le_mul_of_pos_left q this)]
        ring
      omega
    have hhi : 2 * (q * M₁) - 1 < (2 * M₁ - 1 + 1) * q := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * M₁)]
      have h1 : 2 * M₁ * q = 2 * (q * M₁) := by ring
      omega
    exact Nat.div_eq_of_lt_le hlo hhi

/-- Set of level-`(q * M₁)` children of a level-`M₁` grid index `a`. -/
def gridChildren (m M₁ q : ℕ) (a : Fin m → Fin (2 * M₁)) :
    Finset (Fin m → Fin (2 * (q * M₁))) :=
  Finset.univ.filter (fun b ↦ gridParent m M₁ q b = a)

/-- Membership characterization for `gridChildren m M₁ q a`. -/
lemma mem_gridChildren_iff {m M₁ q : ℕ} {a : Fin m → Fin (2 * M₁)}
    {b : Fin m → Fin (2 * (q * M₁))} :
    b ∈ gridChildren m M₁ q a ↔ gridParent m M₁ q b = a := by
  simp [gridChildren]

/-- Every level-$M_1$ grid cell has exactly $q^m$ level-$(q M_1)$ children. -/
lemma card_gridChildren {m M₁ q : ℕ} (hq : 0 < q) (a : Fin m → Fin (2 * M₁)) :
    (gridChildren m M₁ q a).card = q ^ m := by
  let emb : (Fin m → Fin q) ↪ (Fin m → Fin (2 * (q * M₁))) :=
    { toFun := fun r i ↦ ⟨q * (a i).val + (r i).val, by
        have hr := (r i).isLt
        have h1 : q * (a i).val + q ≤ q * (2 * M₁) := by
          simpa [mul_add, mul_one] using Nat.mul_le_mul_left q (a i).isLt
        have h2 : q * (2 * M₁) = 2 * (q * M₁) := by ring
        omega⟩
      inj' := by
        intro r₁ r₂ h
        ext i
        have hi : q * (a i).val + (r₁ i).val = q * (a i).val + (r₂ i).val :=
          congrArg (fun f : Fin m → Fin (2 * (q * M₁)) ↦ (f i).val) h
        omega }
  have himg : gridChildren m M₁ q a = Finset.univ.map emb := by
    ext b
    simp only [mem_gridChildren_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hb
      refine ⟨fun i ↦ ⟨(b i).val % q, Nat.mod_lt _ hq⟩, ?_⟩
      ext i
      have hdiv : (b i).val / q = (a i).val :=
          congrArg (fun f : Fin m → Fin (2 * M₁) ↦ (f i).val) hb
      change q * (a i).val + (b i).val % q = (b i).val
      rw [← hdiv, Nat.div_add_mod]
    · rintro ⟨r, rfl⟩
      ext i
      change (q * (a i).val + (r i).val) / q = (a i).val
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (r i).isLt, add_zero]
  rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Each child grid center lies within coordinate distance $M_1^{-1} / 2$ of its parent center. -/
lemma gridCenter_child_dist_le {m M₁ q : ℕ} (hM₁ : 0 < M₁) (hq : 0 < q)
    {a : Fin m → Fin (2 * M₁)} {b : Fin m → Fin (2 * (q * M₁))}
    (hb : b ∈ gridChildren m M₁ q a) (i : Fin m) :
    |gridCenter m (q * M₁) b i - gridCenter m M₁ a i| ≤ (M₁ : ℝ)⁻¹ / 2 := by
  have hdiv : (b i).val / q = (a i).val :=
    congrArg (fun f : Fin m → Fin (2 * M₁) ↦ (f i).val) (mem_gridChildren_iff.mp hb)
  set rem : ℕ := (b i).val % q
  have hrem_lt : rem < q := Nat.mod_lt _ hq
  have hb_eq : (b i).val = q * (a i).val + rem := by
    dsimp [rem]; rw [← hdiv, Nat.div_add_mod]
  have hMr : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiff : gridCenter m (q * M₁) b i - gridCenter m M₁ a i =
      ((rem : ℝ) + 1 / 2 - (q : ℝ) / 2) / ((q : ℝ) * (M₁ : ℝ)) := by
    rw [gridCenter_apply, gridCenter_apply, hb_eq]
    push_cast
    field_simp [hMr.ne', hqr.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hqr hMr), div_le_iff₀ (mul_pos hqr hMr)]
  have hlo : (0 : ℝ) ≤ (rem : ℝ) := Nat.cast_nonneg _
  have hhi : (rem : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hrem_lt
  have habs : |(rem : ℝ) + 1 / 2 - (q : ℝ) / 2| ≤ (q : ℝ) / 2 := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  calc |(rem : ℝ) + 1 / 2 - (q : ℝ) / 2| ≤ (q : ℝ) / 2 := habs
    _ = (M₁ : ℝ)⁻¹ / 2 * ((q : ℝ) * (M₁ : ℝ)) := by field_simp [hMr.ne']

/-- Canonical anchor point in `[-1, 1]^m` for a cube `Q(c, r)`, chosen inside
`[-1, 1]^m ∩ Q(c, r)` whenever this intersection is nonempty. -/
noncomputable def cubeAnchor (m : ℕ) (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : (unitFreqCube m ∩ hypersurfaceCube c r).Nonempty then h.choose else 0

/-- The anchor point `cubeAnchor m r c` always lies in the unit frequency cube $[-1, 1]^m$. -/
lemma cubeAnchor_mem_unitFreqCube (m : ℕ) (r : ℝ) (c : EuclideanSpace ℝ (Fin m)) :
    cubeAnchor m r c ∈ unitFreqCube m := by
  classical
  dsimp only [cubeAnchor]
  split_ifs with h
  · exact h.choose_spec.1
  · exact interior_subset (zero_mem_interior_unitFreqCube m)

/-- Whenever `[-1, 1]^m ∩ Q(c, r)` is nonempty, `cubeAnchor m r c` belongs to `Q(c, r)`. -/
lemma cubeAnchor_mem_cube {m : ℕ} {r : ℝ} {c : EuclideanSpace ℝ (Fin m)}
    (hne : (unitFreqCube m ∩ hypersurfaceCube c r).Nonempty) :
    cubeAnchor m r c ∈ hypersurfaceCube c r := by
  classical
  dsimp only [cubeAnchor]
  split_ifs
  exact hne.choose_spec.2

/-- Subset of cube centers `c ∈ 𝓢` assigned to level-`M` grid cell `a`. -/
noncomputable def gridBucket (m M : ℕ) (hM : 0 < M) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m))) (a : Fin m → Fin (2 * M)) :
    Finset (EuclideanSpace ℝ (Fin m)) := by
  classical
  exact 𝓢.filter (fun c ↦ gridIdx m M hM (cubeAnchor m r c) = a)

/-- Level-`M` grouped Schwartz piece `∑_{c ∈ gridBucket} f c`. -/
noncomputable def gridPiece (m M : ℕ) (hM : 0 < M) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (a : Fin m → Fin (2 * M)) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
  ∑ c ∈ gridBucket m M hM r 𝓢 a, f c

/-- Summing a function over `𝓢` partitions exactly across the level-$M$ buckets `gridBucket`. -/
lemma sum_gridBucket_add {α : Type*} [AddCommMonoid α] {m M : ℕ} (hM : 0 < M) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m))) (F : EuclideanSpace ℝ (Fin m) → α) :
    ∑ a : Fin m → Fin (2 * M), ∑ c ∈ gridBucket m M hM r 𝓢 a, F c = ∑ c ∈ 𝓢, F c := by
  classical
  have h1 := (Finset.sum_fiberwise_of_maps_to (s := 𝓢) (t := Finset.univ)
    (g := fun c ↦ gridIdx m M hM (cubeAnchor m r c))
    (fun _ _ ↦ Finset.mem_univ _) F)
  simpa [gridBucket] using h1

/-- Summing all level-$M$ grid pieces `gridPiece` recovers `∑ c ∈ 𝓢, f c`. -/
lemma sum_gridPiece {m M : ℕ} (hM : 0 < M) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∑ a : Fin m → Fin (2 * M), gridPiece m M hM r 𝓢 f a = ∑ c ∈ 𝓢, f c :=
  sum_gridBucket_add hM r 𝓢 f

/-- Partitioning a level-$M_1$ bucket across its level-$(q M_1)$ children preserves sums. -/
lemma sum_gridChildren_bucket {α : Type*} [AddCommMonoid α] {m M₁ q : ℕ}
    (hM₁ : 0 < M₁) (hq : 0 < q) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m))) (a : Fin m → Fin (2 * M₁))
    (F : EuclideanSpace ℝ (Fin m) → α) :
    ∑ b ∈ gridChildren m M₁ q a,
        ∑ c ∈ gridBucket m (q * M₁) (mul_pos hq hM₁) r 𝓢 b, F c =
      ∑ c ∈ gridBucket m M₁ hM₁ r 𝓢 a, F c := by
  classical
  have hmap : ∀ c ∈ gridBucket m M₁ hM₁ r 𝓢 a,
      gridIdx m (q * M₁) (mul_pos hq hM₁) (cubeAnchor m r c) ∈ gridChildren m M₁ q a := by
    intro c hc
    rw [mem_gridChildren_iff, gridParent_gridIdx hM₁ hq (cubeAnchor_mem_unitFreqCube m r c)]
    exact (Finset.mem_filter.mp hc).2
  have hfib := Finset.sum_fiberwise_of_maps_to (s := gridBucket m M₁ hM₁ r 𝓢 a)
    (t := gridChildren m M₁ q a)
    (g := fun c ↦ gridIdx m (q * M₁) (mul_pos hq hM₁) (cubeAnchor m r c)) hmap F
  rw [← hfib]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext c
  simp only [gridBucket, Finset.mem_filter]
  constructor
  · rintro ⟨hc, hcb⟩
    refine ⟨⟨hc, ?_⟩, hcb⟩
    have hp := congrArg (gridParent m M₁ q) hcb
    rw [gridParent_gridIdx hM₁ hq (cubeAnchor_mem_unitFreqCube m r c),
      mem_gridChildren_iff.mp hb] at hp
    exact hp
  · rintro ⟨⟨hc, _⟩, hcb⟩
    exact ⟨hc, hcb⟩

/-- Each level-$M_1$ grid piece decomposes as the sum of its level-$(q M_1)$ child pieces. -/
lemma gridPiece_eq_sum_children {m M₁ q : ℕ} (hM₁ : 0 < M₁) (hq : 0 < q) (r : ℝ)
    (𝓢 : Finset (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (a : Fin m → Fin (2 * M₁)) :
    gridPiece m M₁ hM₁ r 𝓢 f a =
      ∑ b ∈ gridChildren m M₁ q a, gridPiece m (q * M₁) (mul_pos hq hM₁) r 𝓢 f b :=
  (sum_gridChildren_bucket hM₁ hq r 𝓢 a f).symm

/-- Fourier support localization of each level-`M` grid piece `gridPiece` inside the
`3 * M⁻¹`-cube centered at `gridCenter m M a` whenever `2 * A * √δ ≤ M⁻¹`. -/
lemma tsupport_fourier_gridPiece_subset {m s M : ℕ} (hM : 0 < M) {δ A : ℝ}
    (hscale : 2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f) (a : Fin m → Fin (2 * M)) :
    tsupport (𝓕 (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
        (unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (3 * (M : ℝ)⁻¹)) := by
  classical
  have hF_sum : 𝓕 (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
      fun ξ ↦ ∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 a,
        𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ξ := by
    ext ξ
    have hterm_int : ∀ c, Integrable
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ 𝐞 (-⟪x, ξ⟫) • (f c : _ → ℂ) x) volume :=
      fun c ↦ (f c).integrable.norm.mono'
        (((Real.continuous_fourierChar.comp (continuous_inner.comp
          (continuous_id.prodMk continuous_const)).neg).smul
          (f c).continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ by simp [Circle.norm_smul])
    have hcoe : (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a : _ → ℂ) =
        fun x ↦ ∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 a, (f c : _ → ℂ) x := by
      ext x; simp [gridPiece]
    rw [hcoe]
    simp only [Real.fourier_eq, Finset.smul_sum]
    have hsum_int : ∀ t : Finset (EuclideanSpace ℝ (Fin m)),
        Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∑ c ∈ t, 𝐞 (-⟪x, ξ⟫) • (f c : _ → ℂ) x) volume := fun t ↦
      Finset.cons_induction (by simp)
        (fun c t' hc ih ↦ by simp only [Finset.sum_cons]; exact (hterm_int c).add ih) t
    have hlin : ∀ t : Finset (EuclideanSpace ℝ (Fin m)),
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            (∑ c ∈ t, 𝐞 (-⟪x, ξ⟫) • (f c : _ → ℂ) x) =
          ∑ c ∈ t, ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            𝐞 (-⟪x, ξ⟫) • (f c : _ → ℂ) x := fun t ↦
      Finset.cons_induction (by simp)
        (fun c t' hc ih ↦ by
          simp only [Finset.sum_cons]
          rw [integral_add (hterm_int c) (hsum_int t'), ih]) t
    exact hlin _
  have hclosed : IsClosed (hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
      (unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (3 * (M : ℝ)⁻¹))) := by
    have hcont_φ : Continuous (modelQuadPhase m s) := by
      change Continuous fun x : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * ∑ i : Fin m, modelQuadSign m s i * (x i) ^ 2
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
      exact continuous_const.mul ((PiLp.continuous_apply 2 _ i).pow 2)
    have hset : hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
          (unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (3 * (M : ℝ)⁻¹)) =
        (hypersurfaceHorizProj ⁻¹'
          (unitFreqCube m ∩ hypersurfaceCube (gridCenter m M a) (3 * (M : ℝ)⁻¹))) ∩
        ((fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          |ξ (Fin.last m) - modelQuadPhase m s (hypersurfaceHorizProj ξ)|) ⁻¹'
            Set.Iic (A * δ)) := by
      rfl
    rw [hset]
    refine IsClosed.inter
      (((isClosed_unitFreqCube m).inter (isClosed_hypersurfaceCube _ _)).preimage
        hypersurfaceHorizProj.continuous)
      (isClosed_Iic.preimage (continuous_abs.comp
        ((PiLp.continuous_apply 2 _ (Fin.last m)).sub
          (hcont_φ.comp hypersurfaceHorizProj.continuous))))
  rw [hF_sum]
  refine closure_minimal ?_ hclosed
  intro ξ hξ
  rw [Function.mem_support] at hξ
  have hex : ∃ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 a,
      𝓕 (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ξ ≠ 0 := by
    by_contra hall
    refine hξ (Finset.sum_eq_zero fun c hc ↦ ?_)
    by_contra hne
    exact hall ⟨c, hc, hne⟩
  rcases hex with ⟨c, hc_b, hFc_ne⟩
  have hcS : c ∈ 𝓢 := (Finset.mem_filter.mp hc_b).1
  have hca : gridIdx m M hM (cubeAnchor m (A * Real.sqrt δ) c) = a := (Finset.mem_filter.mp hc_b).2
  have hξ_in : ξ ∈ hypersurfaceVerticalNbhd (modelQuadPhase m s) (A * δ)
      (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)) :=
    hf c hcS (subset_closure hFc_ne)
  refine ⟨⟨hξ_in.1.1, fun i ↦ ?_⟩, hξ_in.2⟩
  have hne : (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty :=
    ⟨hypersurfaceHorizProj ξ, hξ_in.1⟩
  have hanc_c := cubeAnchor_mem_cube hne i
  have hanc_a := mem_gridCube_gridIdx hM (cubeAnchor_mem_unitFreqCube m (A * Real.sqrt δ) c) i
  rw [hca] at hanc_a
  have hξ_c := hξ_in.1.2 i
  set x := hypersurfaceHorizProj ξ
  set y := cubeAnchor m (A * Real.sqrt δ) c
  have hsplit : x i - gridCenter m M a i =
      (x i - c i) + (-(y i - c i)) + (y i - gridCenter m M a i) := by ring
  rw [hsplit]
  have h1 := abs_add_le ((x i - c i) + (-(y i - c i))) (y i - gridCenter m M a i)
  have h2 := abs_add_le (x i - c i) (-(y i - c i))
  rw [abs_neg] at h2
  have hMinv : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  linarith

/-- Uniform thickened-support overlap bound `≤ 7^m` for level-`M` grid pieces thickened by `M⁻¹`
(for direct input into `weighted_l2_orthogonality` at radius `R = M`). -/
lemma gridPiece_thickened_overlap {m s M : ℕ} (hM : 0 < M) {δ A : ℝ}
    (hscale : 2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f)
    (sub : Finset (Fin m → Fin (2 * M))) (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ t : Finset (Fin m → Fin (2 * M)), t ⊆ sub ∧ t.card ≤ 7 ^ m ∧
      ∀ a ∈ sub,
        ξ ∈ tsupport (𝓕 (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) +
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ((M : ℝ)⁻¹) → a ∈ t := by
  classical
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let center : Fin m → ℤ := fun i ↦ ⌊(M : ℝ) * (ξ i.castSucc + 1) - 1 / 2⌋
  let t : Finset (Fin m → Fin (2 * M)) :=
    sub.filter (fun a ↦ ∀ i : Fin m, (a i : ℤ) ∈ Finset.Icc (center i - 3) (center i + 3))
  refine ⟨t, Finset.filter_subset _ _, ?_, ?_⟩
  · -- Inject `t` into `Fin m → Fin 7` via `a ↦ fun i ↦ (a i : ℤ)`.
    have hcard : t.card ≤ (Fintype.piFinset fun i : Fin m ↦
        Finset.Icc (center i - 3) (center i + 3)).card := by
      refine Finset.card_le_card_of_injOn (fun a i ↦ ((a i).val : ℤ))
        (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
      · rw [Finset.mem_coe, Fintype.mem_piFinset]
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      · ext i
        have hi : ((a₁ i).val : ℤ) = ((a₂ i).val : ℤ) := congrFun h i
        exact_mod_cast hi
    refine hcard.trans (le_of_eq ?_)
    rw [Fintype.card_piFinset]
    calc ∏ i : Fin m, (Finset.Icc (center i - 3) (center i + 3)).card
        = ∏ _i : Fin m, 7 := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Int.card_Icc]; omega
      _ = 7 ^ m := by simp
  · intro a ha hξ_mem
    refine Finset.mem_filter.mpr ⟨ha, fun i ↦ ?_⟩
    rcases hξ_mem with ⟨η, hη, w, hw, hadd⟩
    have hη_in := tsupport_fourier_gridPiece_subset hM hscale hf a hη
    have hη_i := hη_in.1.2 i
    have hw_norm : ‖w‖ ≤ (M : ℝ)⁻¹ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw_i : |w i.castSucc| ≤ (M : ℝ)⁻¹ :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w i.castSucc).trans hw_norm
    have hξ_i : |ξ i.castSucc - gridCenter m M a i| ≤ 5 / 2 * (M : ℝ)⁻¹ := by
      have hcoord : ξ i.castSucc = η i.castSucc + w i.castSucc := by
        rw [← hadd]; simp
      have hsplit : ξ i.castSucc - gridCenter m M a i =
          (η i.castSucc - gridCenter m M a i) + w i.castSucc := by rw [hcoord]; ring
      rw [hsplit]
      have htri := abs_add_le (η i.castSucc - gridCenter m M a i) (w i.castSucc)
      have hη_i' : |η i.castSucc - gridCenter m M a i| ≤ 3 * (M : ℝ)⁻¹ / 2 := hη_i
      linarith
    have hmul : |(M : ℝ) * (ξ i.castSucc + 1) - 1 / 2 - (a i : ℝ)| ≤ 5 / 2 := by
      have heq : (M : ℝ) * (ξ i.castSucc + 1) - 1 / 2 - (a i : ℝ) =
          (M : ℝ) * (ξ i.castSucc - gridCenter m M a i) := by
        rw [gridCenter_apply]; field_simp [hMr.ne']; ring
      rw [heq, abs_mul, abs_of_pos hMr]
      calc (M : ℝ) * |ξ i.castSucc - gridCenter m M a i|
          ≤ (M : ℝ) * (5 / 2 * (M : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hξ_i hMr.le
        _ = 5 / 2 := by field_simp [hMr.ne']
    have hfl_le : (center i : ℝ) ≤ (M : ℝ) * (ξ i.castSucc + 1) - 1 / 2 := Int.floor_le _
    have hfl_lt : (M : ℝ) * (ξ i.castSucc + 1) - 1 / 2 < (center i : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have habs := abs_le.mp hmul
    rw [Finset.mem_Icc]
    have hlo_r : ((center i - 3 : ℤ) : ℝ) < ((a i : ℤ) : ℝ) + 1 := by
      push_cast; linarith
    have hhi_r : ((a i : ℤ) : ℝ) < ((center i + 3 : ℤ) : ℝ) + 1 := by
      push_cast; linarith
    have hlo_z : center i - 3 < (a i : ℤ) + 1 := by exact_mod_cast hlo_r
    have hhi_z : (a i : ℤ) < center i + 3 + 1 := by exact_mod_cast hhi_r
    omega

/-- Parabolic rescaling applied directly to a single level-`M` grid piece `gridPiece`:
if `2 * A * √δ ≤ M⁻¹` and a decoupling constant `D` holds at scale `δ * M^2`, then
`‖gridPiece a‖_p ≤ D * (∑_{c ∈ gridBucket a} ‖f c‖_p^p)^(1/p)`. -/
theorem gridPiece_eLpNorm_le_of_decoupling {m s M : ℕ} (hM : 0 < M) {δ A p D : ℝ}
    (hδ : 0 < δ) (hp : 0 < p)
    (hscale : 2 * A * Real.sqrt δ ≤ (M : ℝ)⁻¹)
    {𝓢 : Finset (EuclideanSpace ℝ (Fin m))} (hpack : IsQuadPacking m (Real.sqrt δ) 𝓢)
    {f : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)}
    (hf : IsQuadSupported m s δ A 𝓢 f) (a : Fin m → Fin (2 * M))
    (hdec : ∀ (𝓢' : Finset (EuclideanSpace ℝ (Fin m))),
      IsQuadPacking m (Real.sqrt (δ * (M : ℝ) ^ 2)) 𝓢' →
      ∀ g : EuclideanSpace ℝ (Fin m) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        IsQuadSupported m s (δ * (M : ℝ) ^ 2) A 𝓢' g →
        (∫⁻ x, ‖∑ c ∈ 𝓢', (g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal D *
            (∑ c ∈ 𝓢', ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p)) :
    (∫⁻ x, ‖(gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal D *
        (∑ c ∈ gridBucket m M hM (A * Real.sqrt δ) 𝓢 a,
          ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
  classical
  let r₀ : ℝ := (M : ℝ)⁻¹
  have hr₀ : 0 < r₀ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hδ_eq : δ / r₀ ^ 2 = δ * (M : ℝ) ^ 2 := by
    dsimp [r₀]; rw [inv_pow, div_inv_eq_mul]
  let B := gridBucket m M hM (A * Real.sqrt δ) 𝓢 a
  let B₀ := B.filter (fun c ↦ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty)
  -- Cubes outside `B₀` have empty Fourier support, hence `f c = 0`.
  have hzero : ∀ c ∈ B, c ∉ B₀ → f c = 0 := fun c hc hnot ↦ by
    have hempty : ¬ (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty := by
      intro hne; exact hnot (Finset.mem_filter.mpr ⟨hc, hne⟩)
    have hFc0 : 𝓕 (f c) = 0 := by
      ext ξ
      rw [SchwartzMap.fourier_coe]
      refine image_eq_zero_of_notMem_tsupport fun hξ ↦ ?_
      have hξ_in := hf c (Finset.mem_filter.mp hc).1 hξ
      exact hempty ⟨hypersurfaceHorizProj ξ, hξ_in.1⟩
    have hinv := congrArg 𝓕⁻ hFc0
    simpa [FourierTransform.fourierInv_fourier_eq] using hinv
  have hpiece_eq : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x =
        ∑ c ∈ B₀, (f c : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x := fun x ↦ by
    have hcoe : (gridPiece m M hM (A * Real.sqrt δ) 𝓢 f a : _ → ℂ) x =
        ∑ c ∈ B, (f c : _ → ℂ) x := by
      simp [gridPiece, B]
    rw [hcoe]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_).symm
    simp [hzero c hc hnot]
  simp_rw [hpiece_eq]
  have hB₀_sub : B₀ ⊆ 𝓢 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hnear : ∀ c ∈ B₀, ∃ x, x ∈ hypersurfaceCube (gridCenter m M a) r₀ ∧
      x ∈ hypersurfaceCube c (A * Real.sqrt δ) := fun c hc ↦ by
    have hcB : c ∈ B := (Finset.mem_filter.mp hc).1
    have hne : (unitFreqCube m ∩ hypersurfaceCube c (A * Real.sqrt δ)).Nonempty :=
      (Finset.mem_filter.mp hc).2
    refine ⟨cubeAnchor m (A * Real.sqrt δ) c, ?_, cubeAnchor_mem_cube hne⟩
    have hca : gridIdx m M hM (cubeAnchor m (A * Real.sqrt δ) c) = a := (Finset.mem_filter.mp hcB).2
    simpa [hca, r₀] using
      mem_gridCube_gridIdx hM (cubeAnchor_mem_unitFreqCube m (A * Real.sqrt δ) c)
  have hpar := parabolic_rescaling_decoupling (s := s) hδ hr₀ hp hscale
    (gridCenter m M a) B₀ (hpack.subset hB₀_sub) hnear f (fun c hc ↦ hf c (hB₀_sub hc))
    (by simpa only [hδ_eq] using hdec)
  refine hpar.trans (mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by positivity)) _)
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end HierarchicalGrid

end MeasureTheory
