module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import PaperLib.Geometry.WaveFront.Defs

/-!
# Oriented Surface Curvatures, Parallel Fronts, and Focal Sets (`WaveFront.FocalSurface`)

Extrinsic curvature calculus of oriented regular frontals $(r, n)$ in $\mathbb{R}^3$, tangential
projections and ambient normal curvature, pointwise principal orthonormal frames and Euler's
formula, real eigenvalue splitting for positive-definite symmetric $2 \times 2$ pencils, parallel
wave fronts and pointwise focal sets, and the eikonal normal-congruence reduction of caustics.

## Main declarations

* `WaveFront.IsRegularFrontalAt`, `WaveFront.IsFrontalOn.isRegularFrontalAt`,
  `WaveFront.contDiffAt_unitNormal`, `WaveFront.isRegularFrontalAt_unitNormal`,
  `WaveFront.isRegularFrontalAt_neg_unitNormal`, `WaveFront.orientedSecondFundForm`,
  `WaveFront.orientedSecondFundForm_eq_neg_inner_paramTangent`, `WaveFront.orientedShapeMatrix`,
  `WaveFront.IsRegularFrontalAt.orientedShapeMatrix_eq_toMatrix_shapeOperator`,
  `WaveFront.IsRegularFrontalAt.paramTangent_normal_eq`,
  `WaveFront.IsRegularFrontalAt.fderiv_normal_eq`, `WaveFront.orientedMeanCurvature`,
  `WaveFront.orientedGaussCurvature`, `WaveFront.orientedGaussCurvature_neg`,
  `WaveFront.orientedGaussCurvature_unitNormal`,
  `WaveFront.IsRegularFrontalAt.orientedGaussCurvature_eq_gaussCurvature`,
  `WaveFront.IsRegularFrontalAt.orientedGaussCurvature_eq_det_div`.
* `WaveFront.tangentialProj`, `WaveFront.inner_tangentialProj_normal`,
  `WaveFront.norm_tangentialProj_sq`, `WaveFront.tangentCoordVec`,
  `WaveFront.ambientSecondFundForm`, `WaveFront.ambientNormalCurvature`,
  `WaveFront.IsRegularFrontalAt.sum_tangentCoordVec_smul_paramTangent`,
  `WaveFront.tangentCoordVec_fderiv`, `WaveFront.ambientSecondFundForm_fderiv`,
  `WaveFront.dotProduct_firstFundForm_mulVec_pos`, `WaveFront.ambientNormalCurvature_fderiv`,
  `WaveFront.ambientNormalCurvature_mul_norm_sq`,
  `WaveFront.IsRegularFrontalAt.exists_orthonormal_principalFrame`,
  `WaveFront.orientedShapeMatrix_of_orthogonal`, `WaveFront.orientedMeanCurvature_of_orthogonal`,
  `WaveFront.orientedGaussCurvature_of_orthogonal`,
  `WaveFront.ambientSecondFundForm_of_orthogonal`, `WaveFront.det_inv_mul_sub_smul_eq_zero_iff`,
  `WaveFront.discriminant_inv_mul_nonneg`, `WaveFront.exists_real_eigenvalues_inv_mul`.
* `WaveFront.parallelFront`, `WaveFront.frontalFocalSet`, `WaveFront.frontalFocalSet_parallelFront`,
  `WaveFront.IsRegularFrontalAt.mem_frontalFocalSet_iff_orientedShapeMatrix`,
  `WaveFront.IsRegularFrontalAt.mem_frontalFocalSet_iff_orientedSecondFundForm`,
  `WaveFront.IsRegularFrontalAt.mem_frontalFocalSet_iff_hessian_norm_sq`,
  `WaveFront.tripleProduct3_fderiv_offset`, `WaveFront.inner_fderiv_eikonal_offset`,
  `WaveFront.frontalFocalSet_eikonal_offset`, `WaveFront.frontalFocalSet_unitHemisphere`,
  `WaveFront.frontalFocalSet_horizontalPlane`.

## References

* Alexander Yampolsky, Oleksandr Fursenko, *Caustics of wave fronts reflected by a surface*,
  arXiv:2501.15015 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section
open Filter Function InnerProductGeometry Matrix ParametricSurface Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace
namespace WaveFront
noncomputable section
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Oriented regular frontals and fundamental forms -/
section OrientedRegularFrontal
/-- A pair `(r, n)` of maps `ℝ² → ℝ³` is an **oriented regular frontal** at `p : ℝ²` if `r` is
$C^2$ at `p`, `n` is $C^1$ at `p`, `fderiv ℝ r p` is injective, and `n q` is a unit vector
orthogonal to `partialU r q` and `partialV r q` for all `q` in a neighborhood of `p`. -/
def IsRegularFrontalAt (r n : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ContDiffAt ℝ 2 r p ∧ ContDiffAt ℝ 1 n p ∧ Injective (fderiv ℝ r p) ∧
    ∀ᶠ q in 𝓝 p, ‖n q‖ = 1 ∧ inner ℝ (partialU r q) (n q) = 0 ∧ inner ℝ (partialV r q) (n q) = 0

theorem isRegularFrontalAt_def (r n : ℝ² → ℝ³) (p : ℝ²) :
    IsRegularFrontalAt r n p ↔ ContDiffAt ℝ 2 r p ∧ ContDiffAt ℝ 1 n p ∧
      Injective (fderiv ℝ r p) ∧ ∀ᶠ q in 𝓝 p, ‖n q‖ = 1 ∧
        inner ℝ (partialU r q) (n q) = 0 ∧ inner ℝ (partialV r q) (n q) = 0 := Iff.rfl

section BasicAPI
variable {r n : ℝ² → ℝ³} {p : ℝ²}
/-- The parametrization `r` of an oriented regular frontal `(r, n)` at `p` is $C^2$ at `p`. -/
theorem IsRegularFrontalAt.contDiffAt_surface (h : IsRegularFrontalAt r n p) :
    ContDiffAt ℝ 2 r p := h.1

/-- The unit normal field `n` of an oriented regular frontal `(r, n)` at `p` is $C^1$ at `p`. -/
theorem IsRegularFrontalAt.contDiffAt_normal (h : IsRegularFrontalAt r n p) :
    ContDiffAt ℝ 1 n p := h.2.1

/-- If `(r, n)` is an oriented regular frontal at `p`, then `fderiv ℝ r p` is injective. -/
theorem IsRegularFrontalAt.injective_fderiv (h : IsRegularFrontalAt r n p) :
    Injective (fderiv ℝ r p) := h.2.2.1

/-- Near an oriented regular frontal point `p`, `n` has unit norm and is orthogonal to
`partialU r` and `partialV r`. -/
theorem IsRegularFrontalAt.eventually_ortho (h : IsRegularFrontalAt r n p) :
    ∀ᶠ q in 𝓝 p, ‖n q‖ = 1 ∧ inner ℝ (partialU r q) (n q) = 0 ∧ inner ℝ (partialV r q) (n q) = 0 :=
  h.2.2.2

/-- At an oriented regular frontal point `p`, the normal `n p` satisfies `‖n p‖ = 1`. -/
theorem IsRegularFrontalAt.norm_normal (h : IsRegularFrontalAt r n p) : ‖n p‖ = 1 :=
  h.eventually_ortho.self_of_nhds.1

/-- At an oriented regular frontal point `p`, each coordinate tangent `paramTangent r p i` is
orthogonal to `n p`. -/
theorem IsRegularFrontalAt.inner_paramTangent_normal (h : IsRegularFrontalAt r n p) (i : Fin 2) :
    inner ℝ (paramTangent r p i) (n p) = 0 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [← partialU_eq_paramTangent]; exact h.eventually_ortho.self_of_nhds.2.1
  · rw [← partialV_eq_paramTangent]; exact h.eventually_ortho.self_of_nhds.2.2

/-- At an oriented regular frontal point `p`, `n p` lies in the orthogonal complement
`(fderiv ℝ r p).rangeᗮ` of the tangent plane. -/
theorem IsRegularFrontalAt.normal_mem_orthogonal_range_fderiv (h : IsRegularFrontalAt r n p) :
    n p ∈ (fderiv ℝ r p).rangeᗮ := by rw [Submodule.mem_orthogonal']; rintro _ ⟨v, rfl⟩; rw [
  ContinuousLinearMap.coe_coe, fderiv_apply_fin_two, inner_add_right, real_inner_smul_right,
  real_inner_smul_right, real_inner_comm (paramTangent r p 0) (n p), h.inner_paramTangent_normal 0,
  real_inner_comm (paramTangent r p 1) (n p), h.inner_paramTangent_normal 1]; simp

/-- At an oriented regular frontal point `p`, `normalCross r p` is nonzero. -/
theorem IsRegularFrontalAt.normalCross_ne_zero (h : IsRegularFrontalAt r n p) :
    normalCross r p ≠ 0 := (injective_fderiv_iff_normalCross_ne_zero r p).mp h.injective_fderiv

/-- At an oriented regular frontal point `p`, `firstFundForm r p` is symmetric positive
definite. -/
theorem IsRegularFrontalAt.firstFundForm_posDef (h : IsRegularFrontalAt r n p) :
    (firstFundForm r p).PosDef := (firstFundForm_posDef_iff r p).mpr h.injective_fderiv

/-- Reversing the normal field `n ↦ -n` preserves `IsRegularFrontalAt` at `p`. -/
theorem IsRegularFrontalAt.neg (h : IsRegularFrontalAt r n p) :
    IsRegularFrontalAt r (fun q ↦ -n q) p :=
  ⟨h.contDiffAt_surface, h.contDiffAt_normal.neg, h.injective_fderiv,
    h.eventually_ortho.mono fun _ ⟨hn1, hu, hv⟩ ↦ ⟨by rwa [norm_neg],
      by rw [inner_neg_right, hu, neg_zero], by rw [inner_neg_right, hv, neg_zero]⟩⟩

/-- If `(r, n)` is a smooth frontal on an open set `U` containing `p` and `fderiv ℝ r p` is
injective, then `(r, n)` is an oriented regular frontal at `p`. -/
theorem IsFrontalOn.isRegularFrontalAt {U : Set ℝ²} (hf : IsFrontalOn r n U) (hp : p ∈ U)
    (hinj : Injective (fderiv ℝ r p)) : IsRegularFrontalAt r n p :=
  have hmem : U ∈ 𝓝 p := hf.isOpen.mem_nhds hp
  ⟨(hf.contDiffOn_front.contDiffAt hmem).of_le (by simp),
    (hf.contDiffOn_normal.contDiffAt hmem).of_le (by simp), hinj, eventually_of_mem hmem fun _ hq ↦
      ⟨hf.norm_normal_eq_one hq, hf.inner_partialU_normal hq, hf.inner_partialV_normal hq⟩⟩

private lemma contDiffAt_normalCross (hr : ContDiffAt ℝ 2 r p) :
    ContDiffAt ℝ 1 (normalCross r) p := by
  rw [show normalCross r = fun q ↦ cross3 (partialU r q) (partialV r q) from funext fun q ↦ by
    rw [normalCross_def, cross3_def, partialU_eq_paramTangent, partialV_eq_paramTangent]]
  exact (contDiff_cross3_prod.contDiffAt.of_le (by simp)).comp p
    ((hr.partialU (m := 1) (by norm_num)).prodMk (hr.partialV (m := 1) (by norm_num)))

/-- If `r : ℝ² → ℝ³` is $C^2$ at `p` and `normalCross r p ≠ 0`, then `unitNormal r` is $C^1$ at
`p`. -/
theorem contDiffAt_unitNormal (hr : ContDiffAt ℝ 2 r p) (hnc : normalCross r p ≠ 0) :
    ContDiffAt ℝ 1 (unitNormal r) p := by
  have hcross := contDiffAt_normalCross hr
  rw [show unitNormal r = fun q ↦ ‖normalCross r q‖⁻¹ • normalCross r q from
    funext fun q ↦ unitNormal_def r q]
  exact ((hcross.norm ℝ hnc).inv (norm_ne_zero_iff.mpr hnc)).smul hcross

/-- If `r : ℝ² → ℝ³` is $C^2$ at `p` and `normalCross r p ≠ 0`, then `(r, unitNormal r)` is an
oriented regular frontal at `p`. -/
theorem isRegularFrontalAt_unitNormal (hr : ContDiffAt ℝ 2 r p) (hnc : normalCross r p ≠ 0) :
    IsRegularFrontalAt r (unitNormal r) p :=
  ⟨hr, contDiffAt_unitNormal hr hnc, (injective_fderiv_iff_normalCross_ne_zero r p).mpr hnc,
    ((contDiffAt_normalCross hr).continuousAt.eventually_ne hnc).mono fun q hq ↦ by
      rw [partialU_eq_paramTangent, partialV_eq_paramTangent]
      exact ⟨norm_unitNormal_of_ne_zero hq, inner_paramTangent_unitNormal r q 0,
        inner_paramTangent_unitNormal r q 1⟩⟩

/-- If `r : ℝ² → ℝ³` is $C^2$ at `p` and `normalCross r p ≠ 0`, then `(r, -unitNormal r)` is an
oriented regular frontal at `p`. -/
theorem isRegularFrontalAt_neg_unitNormal (hr : ContDiffAt ℝ 2 r p) (hnc : normalCross r p ≠ 0) :
    IsRegularFrontalAt r (fun q ↦ -unitNormal r q) p := (isRegularFrontalAt_unitNormal hr hnc).neg
end BasicAPI

/-- The **oriented second fundamental form matrix** `B(p)` of `(r, n)` at `p : ℝ²`, with entries
`B_{ij}(p) = ⟪paramSecondDeriv r p i j, n p⟫`. -/
def orientedSecondFundForm (r n : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ inner ℝ (paramSecondDeriv r p i j) (n p)

theorem orientedSecondFundForm_def (r n : ℝ² → ℝ³) (p : ℝ²) : orientedSecondFundForm r n p =
    Matrix.of fun i j ↦ inner ℝ (paramSecondDeriv r p i j) (n p) := rfl

@[simp, grind =] theorem orientedSecondFundForm_apply (r n : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    orientedSecondFundForm r n p i j = inner ℝ (paramSecondDeriv r p i j) (n p) := rfl

/-- If `r : ℝ² → ℝ³` is $C^2$ at `p`, then `orientedSecondFundForm r n p` is symmetric for any
normal field `n : ℝ² → ℝ³`. -/
theorem orientedSecondFundForm_isSymm {r : ℝ² → ℝ³} {p : ℝ²} (hr : ContDiffAt ℝ 2 r p)
    (n : ℝ² → ℝ³) : (orientedSecondFundForm r n p).IsSymm := by
  ext i j; simp [paramSecondDeriv_comm hr]

/-- Reversing the normal field `n ↦ -n` negates `orientedSecondFundForm r n p`. -/
theorem orientedSecondFundForm_neg (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedSecondFundForm r (fun q ↦ -n q) p = -orientedSecondFundForm r n p := by ext i j; simp

/-- With respect to the cross-product unit normal `unitNormal r`, `orientedSecondFundForm`
coincides with `ParametricSurface.secondFundFormMat`. -/
theorem orientedSecondFundForm_unitNormal (r : ℝ² → ℝ³) (p : ℝ²) :
    orientedSecondFundForm r (unitNormal r) p = secondFundFormMat r p := by
  ext i j; rw [orientedSecondFundForm_apply, secondFundFormMat_apply]

/-- **Weingarten bilinear identity**: if `r` is $C^2$ at `p`, `n` is differentiable at `p`, and
`partialU r` and `partialV r` are orthogonal to `n` near `p`, then
`orientedSecondFundForm r n p i j = -⟪paramTangent r p i, paramTangent n p j⟫`. -/
theorem orientedSecondFundForm_eq_neg_inner_paramTangent {r n : ℝ² → ℝ³} {p : ℝ²}
    (hr : ContDiffAt ℝ 2 r p) (hn : DifferentiableAt ℝ n p)
    (horth : ∀ᶠ q in 𝓝 p, inner ℝ (partialU r q) (n q) = 0 ∧ inner ℝ (partialV r q) (n q) = 0)
    (i j : Fin 2) :
    orientedSecondFundForm r n p i j = -inner ℝ (paramTangent r p i) (paramTangent n p j) := by
  have hri : DifferentiableAt ℝ (fun q ↦ paramTangent r q i) p := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [show (fun q ↦ paramTangent r q 0) = partialU r from
        funext fun q ↦ (partialU_eq_paramTangent r q).symm]
      exact (hr.partialU (m := 1) (by norm_num)).differentiableAt one_ne_zero
    · rw [show (fun q ↦ paramTangent r q 1) = partialV r from
        funext fun q ↦ (partialV_eq_paramTangent r q).symm]
      exact (hr.partialV (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun q ↦ inner ℝ (paramTangent r q i) (n q)) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    horth.mono fun q ⟨hu, hv⟩ ↦ by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [rwa [← partialU_eq_paramTangent]; rwa [← partialV_eq_paramTangent]]
  rw [orientedSecondFundForm_apply, paramSecondDeriv_comm hr i j]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : partialU (fun q ↦ inner ℝ (paramTangent r q i) (n q)) p = 0 := by
      rw [partialU_def, hev.fderiv_eq]; simp
    rw [partialU_inner hri hn, partialU_def, partialU_def, ← paramSecondDeriv_def,
      ← paramTangent_def] at h0; linarith
  · have h0 : partialV (fun q ↦ inner ℝ (paramTangent r q i) (n q)) p = 0 := by
      rw [partialV_def, hev.fderiv_eq]; simp
    rw [partialV_inner hri hn, partialV_def, partialV_def, ← paramSecondDeriv_def,
      ← paramTangent_def] at h0; linarith

/-- At an oriented regular frontal point `p`, the `(i, j)` entry of `orientedSecondFundForm r n p`
equals `-⟪paramTangent r p i, paramTangent n p j⟫`. -/
theorem IsRegularFrontalAt.orientedSecondFundForm_apply_eq_neg_inner {r n : ℝ² → ℝ³} {p : ℝ²}
    (h : IsRegularFrontalAt r n p) (i j : Fin 2) :
    orientedSecondFundForm r n p i j = -inner ℝ (paramTangent r p i) (paramTangent n p j) :=
  orientedSecondFundForm_eq_neg_inner_paramTangent h.contDiffAt_surface
    (h.contDiffAt_normal.differentiableAt one_ne_zero) (h.eventually_ortho.mono fun _ hq ↦ hq.2) i j

/-- The **oriented shape matrix** `S(p) = (firstFundForm r p)⁻¹ * orientedSecondFundForm r n p` of
`(r, n)` at `p : ℝ²` (vanishing when `firstFundForm r p` is singular). -/
def orientedShapeMatrix (r n : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  (firstFundForm r p)⁻¹ * orientedSecondFundForm r n p

theorem orientedShapeMatrix_def (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedShapeMatrix r n p = (firstFundForm r p)⁻¹ * orientedSecondFundForm r n p := rfl

/-- Reversing the normal field `n ↦ -n` negates `orientedShapeMatrix r n p`. -/
theorem orientedShapeMatrix_neg (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedShapeMatrix r (fun q ↦ -n q) p = -orientedShapeMatrix r n p := by
  rw [orientedShapeMatrix_def, orientedShapeMatrix_def, orientedSecondFundForm_neg, Matrix.mul_neg]

/-- With respect to `unitNormal r`, `orientedShapeMatrix` equals `-weingartenMatrix r p`. -/
theorem orientedShapeMatrix_unitNormal (r : ℝ² → ℝ³) (p : ℝ²) :
    orientedShapeMatrix r (unitNormal r) p = -weingartenMatrix r p := by
  rw [orientedShapeMatrix_def, orientedSecondFundForm_unitNormal, weingartenMatrix_def,
    Matrix.neg_mul, neg_neg]

private lemma eq_zero_of_inner_proj_basis {τ : Fin 2 → ℝ³} {b₀ : ℝ³}
    (hli : LinearIndependent ℝ τ) (hb_norm : ‖b₀‖ = 1) (hτb : ∀ i : Fin 2, inner ℝ (τ i) b₀ = 0)
    {w : ℝ³} (hw_τ : ∀ i : Fin 2, inner ℝ (τ i) w = 0) (hw_b : inner ℝ w b₀ = 0) : w = 0 := by
  have hbb : inner ℝ b₀ b₀ = 1 := by rw [real_inner_self_eq_norm_sq, hb_norm, one_pow]
  have hli3 : LinearIndependent ℝ ![τ 0, τ 1, b₀] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hc_eq : c 0 • τ 0 + c 1 • τ 1 + c 2 • b₀ = 0 := by simpa [Fin.sum_univ_three] using hc
    have hc2 : c 2 = 0 := by have hcb := congrArg (fun z ↦ inner ℝ z b₀) hc_eq; rw [
      inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hτb 0, hτb 1, hbb] at hcb; linarith
    have hc01 := Fintype.linearIndependent_iff.mp hli ![c 0, c 1]
      (by simpa [Fin.sum_univ_two, hc2] using hc_eq)
    intro i; fin_cases i <;> [exact hc01 0; exact hc01 1; exact hc2]
  have hspan := hli3.span_eq_top_of_card_eq_finrank (by simp)
  refine ext_inner_left ℝ fun z ↦ ?_; rw [inner_zero_right]
  induction (by rw [hspan]; trivial : z ∈ Submodule.span ℝ (Set.range ![τ 0, τ 1, b₀]))
      using Submodule.span_induction with
  | mem _ hm => rcases hm with ⟨i, rfl⟩; fin_cases i <;>
      [exact hw_τ 0; exact hw_τ 1; (rw [real_inner_comm]; exact hw_b)]
  | zero => simp
  | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
  | smul _ _ _ hx => simp [real_inner_smul_left, hx]

section ShapeOperatorBridge
variable {r n : ℝ² → ℝ³} {p : ℝ²}
private lemma normal_eq_smul_unitNormal (h : IsRegularFrontalAt r n p) :
    n p = inner ℝ (unitNormal r p) (n p) • unitNormal r p ∧
      inner ℝ (unitNormal r p) (n p) ^ 2 = 1 := by
  have heq := eq_smul_unitNormal_of_mem_orthogonal
    h.normalCross_ne_zero h.normal_mem_orthogonal_range_fderiv
  have hnorm : ‖n p‖ = |inner ℝ (unitNormal r p) (n p)| * ‖unitNormal r p‖ := by
    conv_lhs => rw [heq]; rw [norm_smul, Real.norm_eq_abs]
  rw [h.norm_normal, norm_unitNormal_of_ne_zero h.normalCross_ne_zero, mul_one] at hnorm
  exact ⟨heq, by rw [← sq_abs, ← hnorm, one_pow]⟩

private lemma eq_zero_of_inner_paramTangent_normal (h : IsRegularFrontalAt r n p) {w : ℝ³}
    (htang : ∀ k : Fin 2, inner ℝ (paramTangent r p k) w = 0) (hnorm : inner ℝ w (n p) = 0) :
    w = 0 := eq_zero_of_inner_proj_basis
  ((injective_fderiv_iff_linearIndependent_paramTangent r p).mp h.injective_fderiv)
  h.norm_normal h.inner_paramTangent_normal htang hnorm

/-- At an oriented regular frontal point `p`, `orientedShapeMatrix r n p` is the matrix of the
extrinsic shape operator `TauCeti.shapeOperator r p (n p)` in the standard basis of `ℝ²`. -/
theorem IsRegularFrontalAt.orientedShapeMatrix_eq_toMatrix_shapeOperator
    (h : IsRegularFrontalAt r n p) : orientedShapeMatrix r n p =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (TauCeti.shapeOperator r p (n p)) := by
  obtain ⟨hn_eq, _⟩ := normal_eq_smul_unitNormal h; set c := inner ℝ (unitNormal r p) (n p)
  have hB : orientedSecondFundForm r n p = c • secondFundFormMat r p := by
    ext i j; rw [orientedSecondFundForm_apply, hn_eq, real_inner_smul_right, Matrix.smul_apply,
      secondFundFormMat_apply, smul_eq_mul]
  have hW := weingartenMatrix_eq_neg_toMatrix_shapeOperator h.contDiffAt_surface; dsimp only at hW
  rw [orientedShapeMatrix_def, hB, Matrix.mul_smul, ← neg_neg (_ * _), ← Matrix.neg_mul,
    ← weingartenMatrix_def, hW, neg_neg, ← map_smul, ← TauCeti.shapeOperator_smul, ← hn_eq]

/-- **Weingarten coordinate derivative equation**: if `(r, n)` is an oriented regular frontal at
`p`, then `paramTangent n p j = -∑ i, orientedShapeMatrix r n p i j • paramTangent r p i`. -/
theorem IsRegularFrontalAt.paramTangent_normal_eq (h : IsRegularFrontalAt r n p) (j : Fin 2) :
    paramTangent n p j = -∑ i : Fin 2, orientedShapeMatrix r n p i j • paramTangent r p i := by
  have hn : DifferentiableAt ℝ n p := h.contDiffAt_normal.differentiableAt one_ne_zero
  have hnorm_ev : (fun q ↦ inner ℝ (n q) (n q)) =ᶠ[𝓝 p] fun _ ↦ (1 : ℝ) :=
    h.eventually_ortho.mono fun q ⟨hn1, _, _⟩ ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq, hn1, one_pow]
  have hdn_orth : inner ℝ (paramTangent n p j) (n p) = 0 := by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h0 : partialU (fun q ↦ inner ℝ (n q) (n q)) p = 0 := by
        rw [partialU_def, hnorm_ev.fderiv_eq]; simp
      rw [partialU_inner hn hn, real_inner_comm (partialU n p) (n p), partialU_eq_paramTangent]
        at h0; linarith
    · have h0 : partialV (fun q ↦ inner ℝ (n q) (n q)) p = 0 := by
        rw [partialV_def, hnorm_ev.fderiv_eq]; simp
      rw [partialV_inner hn hn, real_inner_comm (partialV n p) (n p), partialV_eq_paramTangent]
        at h0; linarith
  have hdet := (isUnit_firstFundForm_det_iff r p).mpr h.normalCross_ne_zero
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_inner_paramTangent_normal h (fun k ↦ ?_) ?_)
  · rw [inner_add_right, show inner ℝ (paramTangent r p k)
        (∑ i : Fin 2, orientedShapeMatrix r n p i j • paramTangent r p i) =
        (firstFundForm r p * orientedShapeMatrix r n p) k j by
      simp [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, Matrix.mul_apply, mul_comm],
      orientedShapeMatrix_def, Matrix.mul_nonsing_inv_cancel_left _ _ hdet,
      h.orientedSecondFundForm_apply_eq_neg_inner]; ring
  · rw [inner_add_left, hdn_orth, zero_add, Fin.sum_univ_two, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, h.inner_paramTangent_normal 0,
      h.inner_paramTangent_normal 1]; simp

private lemma shapeOperator_apply_eq_mulVec (h : IsRegularFrontalAt r n p) (u : ℝ²) :
    ofLp (TauCeti.shapeOperator r p (n p) u) = orientedShapeMatrix r n p *ᵥ ofLp u := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis; ext i
  have hv := congrFun (LinearMap.toMatrix_mulVec_repr b b (TauCeti.shapeOperator r p (n p)) u) i
  rw [show b.repr u = ofLp u by
    ext j; simp [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr],
    ← h.orientedShapeMatrix_eq_toMatrix_shapeOperator] at hv
  simpa [b, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using hv.symm

/-- **Weingarten Fréchet derivative equation**: if `(r, n)` is an oriented regular frontal at `p`,
then `fderiv ℝ n p v = -fderiv ℝ r p (TauCeti.shapeOperator r p (n p) v)` for every `v : ℝ²`. -/
theorem IsRegularFrontalAt.fderiv_normal_eq (h : IsRegularFrontalAt r n p) (v : ℝ²) :
    fderiv ℝ n p v = -fderiv ℝ r p (TauCeti.shapeOperator r p (n p) v) := by
  have hSv : ∀ i : Fin 2, (TauCeti.shapeOperator r p (n p) v) i =
      ∑ j : Fin 2, orientedShapeMatrix r n p i j * v j :=
    fun i ↦ congrFun (shapeOperator_apply_eq_mulVec h v) i
  rw [fderiv_eq_sum_paramTangent n p v, fderiv_eq_sum_paramTangent r p]
  simp only [Fin.sum_univ_two, h.paramTangent_normal_eq, hSv]; module

/-- The **oriented scalar mean curvature** `H(p) = (1 / 2) * (orientedShapeMatrix r n p).trace` of
`(r, n)` at `p : ℝ²`. -/
def orientedMeanCurvature (r n : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (1 / 2 : ℝ) * (orientedShapeMatrix r n p).trace

theorem orientedMeanCurvature_def (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedMeanCurvature r n p = (1 / 2 : ℝ) * (orientedShapeMatrix r n p).trace := rfl

/-- The **oriented Gaussian curvature** `K(p) = (orientedShapeMatrix r n p).det` of `(r, n)` at
`p : ℝ²`. -/
def orientedGaussCurvature (r n : ℝ² → ℝ³) (p : ℝ²) : ℝ := (orientedShapeMatrix r n p).det

theorem orientedGaussCurvature_def (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedGaussCurvature r n p = (orientedShapeMatrix r n p).det := rfl

/-- Reversing the normal field `n ↦ -n` negates `orientedMeanCurvature r n p`. -/
theorem orientedMeanCurvature_neg (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedMeanCurvature r (fun q ↦ -n q) p = -orientedMeanCurvature r n p := by
  rw [orientedMeanCurvature_def, orientedMeanCurvature_def, orientedShapeMatrix_neg,
    Matrix.trace_neg]; ring

/-- With respect to `unitNormal r`, `orientedMeanCurvature` coincides with
`ParametricSurface.meanCurvature`. -/
theorem orientedMeanCurvature_unitNormal (r : ℝ² → ℝ³) (p : ℝ²) :
    orientedMeanCurvature r (unitNormal r) p = meanCurvature r p := by
  rw [orientedMeanCurvature_def, orientedShapeMatrix_unitNormal, Matrix.trace_neg,
    meanCurvature_def]; ring

/-- Reversing the normal field `n ↦ -n` leaves `orientedGaussCurvature r n p` invariant. -/
theorem orientedGaussCurvature_neg (r n : ℝ² → ℝ³) (p : ℝ²) :
    orientedGaussCurvature r (fun q ↦ -n q) p = orientedGaussCurvature r n p := by
  rw [orientedGaussCurvature_def, orientedGaussCurvature_def, orientedShapeMatrix_neg,
    Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul]

/-- With respect to `unitNormal r`, `orientedGaussCurvature` coincides with
`ParametricSurface.gaussCurvature`. -/
theorem orientedGaussCurvature_unitNormal (r : ℝ² → ℝ³) (p : ℝ²) :
    orientedGaussCurvature r (unitNormal r) p = gaussCurvature r p := by
  rw [orientedGaussCurvature_def, orientedShapeMatrix_unitNormal, Matrix.det_neg,
    Fintype.card_fin, neg_one_pow_two, one_mul, gaussCurvature_def]

/-- If `(r, n)` is an oriented regular frontal at `p`, then `orientedGaussCurvature r n p` equals
the classical Gaussian curvature `gaussCurvature r p`. -/
theorem IsRegularFrontalAt.orientedGaussCurvature_eq_gaussCurvature (h : IsRegularFrontalAt r n p) :
    orientedGaussCurvature r n p = gaussCurvature r p := by
  obtain ⟨hn_eq, hc2⟩ := normal_eq_smul_unitNormal h; set c := inner ℝ (unitNormal r p) (n p)
  have hS : orientedShapeMatrix r n p = c • (-weingartenMatrix r p) := by
    rw [orientedShapeMatrix_def, weingartenMatrix_def, Matrix.neg_mul, neg_neg, ← Matrix.mul_smul]
    congr 1; ext i j; rw [orientedSecondFundForm_apply, hn_eq, real_inner_smul_right,
      Matrix.smul_apply, secondFundFormMat_apply, smul_eq_mul]
  rw [orientedGaussCurvature_def, hS, Matrix.det_smul, Matrix.det_neg, Fintype.card_fin,
    hc2, neg_one_pow_two, one_mul, one_mul, gaussCurvature_def]

/-- If `(r, n)` is an oriented regular frontal at `p`, then `orientedGaussCurvature r n p` equals
`(orientedSecondFundForm r n p).det / (firstFundForm r p).det`. -/
theorem IsRegularFrontalAt.orientedGaussCurvature_eq_det_div (h : IsRegularFrontalAt r n p) :
    orientedGaussCurvature r n p =
      (orientedSecondFundForm r n p).det / (firstFundForm r p).det := by
  have hdet := (isUnit_firstFundForm_det_iff r p).mpr h.normalCross_ne_zero
  rw [orientedGaussCurvature_def, orientedShapeMatrix_def, Matrix.det_mul,
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det _ hdet), div_eq_inv_mul]
end ShapeOperatorBridge
end OrientedRegularFrontal

/-! ### 2. Tangential projection, ambient normal curvature, and principal orthonormal frame -/
section AmbientCurvatureAndPrincipalFrame
/-- The tangential component `a - ⟪a, n⟫ • n` of `a : ℝ³` relative to `n : ℝ³` (equal to the
orthogonal projection of `a` onto `nᗮ` when `‖n‖ = 1`). -/
def tangentialProj (n a : ℝ³) : ℝ³ := a - inner ℝ a n • n

theorem tangentialProj_def (n a : ℝ³) : tangentialProj n a = a - inner ℝ a n • n := rfl

/-- For any unit vector `n : ℝ³` (`‖n‖ = 1`) and `a : ℝ³`, `tangentialProj n a` is orthogonal to
`n`. -/
theorem inner_tangentialProj_normal {n : ℝ³} (hn : ‖n‖ = 1) (a : ℝ³) :
    inner ℝ (tangentialProj n a) n = 0 := by
  rw [tangentialProj_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

/-- For any unit vector `n : ℝ³` (`‖n‖ = 1`) and `a : ℝ³`, the squared norm of `tangentialProj n a`
satisfies `‖tangentialProj n a‖ ^ 2 = ‖a‖ ^ 2 - ⟪a, n⟫ ^ 2`. -/
theorem norm_tangentialProj_sq {n : ℝ³} (hn : ‖n‖ = 1) (a : ℝ³) :
    ‖tangentialProj n a‖ ^ 2 = ‖a‖ ^ 2 - inner ℝ a n ^ 2 := by
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a, tangentialProj_def,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm n a, hnn]
  ring

/-- The tangent coordinate vector `(firstFundForm r p)⁻¹ *ᵥ (fun i ↦ ⟪paramTangent r p i, w⟫)` of
an ambient vector `w : ℝ³` relative to `r` at `p : ℝ²`. -/
def tangentCoordVec (r : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) : Fin 2 → ℝ :=
  (firstFundForm r p)⁻¹ *ᵥ fun i ↦ inner ℝ (paramTangent r p i) w

theorem tangentCoordVec_def (r : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) :
    tangentCoordVec r p w = (firstFundForm r p)⁻¹ *ᵥ fun i ↦ inner ℝ (paramTangent r p i) w := rfl

/-- The **ambient second fundamental quadratic form** `c ⬝ᵥ (orientedSecondFundForm r n p *ᵥ c)`
of `(r, n)` at `p : ℝ²` evaluated on `w : ℝ³` via `c = tangentCoordVec r p w`. -/
def ambientSecondFundForm (r n : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) : ℝ :=
  tangentCoordVec r p w ⬝ᵥ (orientedSecondFundForm r n p *ᵥ tangentCoordVec r p w)

theorem ambientSecondFundForm_def (r n : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) :
    ambientSecondFundForm r n p w =
      tangentCoordVec r p w ⬝ᵥ (orientedSecondFundForm r n p *ᵥ tangentCoordVec r p w) := rfl

/-- The **ambient normal curvature** `ambientSecondFundForm r n p w / ‖w‖ ^ 2` of `(r, n)` at
`p : ℝ²` in the ambient direction `w : ℝ³` (equal to `0` when `w = 0`). -/
def ambientNormalCurvature (r n : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) : ℝ :=
  ambientSecondFundForm r n p w / ‖w‖ ^ 2

theorem ambientNormalCurvature_def (r n : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) :
    ambientNormalCurvature r n p w = ambientSecondFundForm r n p w / ‖w‖ ^ 2 := rfl

section CoordAndPrincipal
variable {r n : ℝ² → ℝ³} {p : ℝ²}
/-- If `(r, n)` is an oriented regular frontal at `p` and `w : ℝ³` is orthogonal to `n p`, then
`∑ i, tangentCoordVec r p w i • paramTangent r p i = w`. -/
theorem IsRegularFrontalAt.sum_tangentCoordVec_smul_paramTangent
    (h : IsRegularFrontalAt r n p) {w : ℝ³} (hw : inner ℝ w (n p) = 0) :
    ∑ i : Fin 2, tangentCoordVec r p w i • paramTangent r p i = w := by
  have hdet := (isUnit_firstFundForm_det_iff r p).mpr h.normalCross_ne_zero
  have hIc : firstFundForm r p *ᵥ tangentCoordVec r p w =
      fun i ↦ inner ℝ (paramTangent r p i) w := by
    rw [tangentCoordVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine sub_eq_zero.mp (eq_zero_of_inner_paramTangent_normal h (fun k ↦ ?_) ?_)
  · rw [inner_sub_right, show inner ℝ (paramTangent r p k)
        (∑ i : Fin 2, tangentCoordVec r p w i • paramTangent r p i) =
        (firstFundForm r p *ᵥ tangentCoordVec r p w) k by
      simp [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, Matrix.mulVec, dotProduct,
        mul_comm], congrFun hIc k, sub_self]
  · rw [inner_sub_left, hw, sub_zero, Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, h.inner_paramTangent_normal 0, h.inner_paramTangent_normal 1]; simp

/-- If `fderiv ℝ r p` is injective, then `tangentCoordVec r p (fderiv ℝ r p u)` recovers the
parameter vector `ofLp u` for every `u : ℝ²`. -/
theorem tangentCoordVec_fderiv (hinj : Injective (fderiv ℝ r p)) (u : ℝ²) :
    tangentCoordVec r p (fderiv ℝ r p u) = ofLp u := by
  have hdet := (isUnit_firstFundForm_det_iff r p).mpr
    ((injective_fderiv_iff_normalCross_ne_zero r p).mp hinj)
  rw [tangentCoordVec_def, show (fun i ↦ inner ℝ (paramTangent r p i) (fderiv ℝ r p u)) =
      firstFundForm r p *ᵥ ofLp u by ext i; rw [fderiv_eq_sum_paramTangent]; simp [
    Fin.sum_univ_two, inner_add_right, real_inner_smul_right, Matrix.mulVec, dotProduct, mul_comm],
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- If `fderiv ℝ r p` is injective, evaluating `ambientSecondFundForm r n p` on `fderiv ℝ r p u`
gives the coordinate quadratic form `ofLp u ⬝ᵥ (orientedSecondFundForm r n p *ᵥ ofLp u)`. -/
theorem ambientSecondFundForm_fderiv (hinj : Injective (fderiv ℝ r p)) (n : ℝ² → ℝ³) (u : ℝ²) :
    ambientSecondFundForm r n p (fderiv ℝ r p u) =
      ofLp u ⬝ᵥ (orientedSecondFundForm r n p *ᵥ ofLp u) := by
  rw [ambientSecondFundForm_def, tangentCoordVec_fderiv hinj]

/-- If `fderiv ℝ r p` is injective, the first fundamental quadratic form
`ofLp u ⬝ᵥ (firstFundForm r p *ᵥ ofLp u)` is strictly positive for every nonzero `u : ℝ²`. -/
theorem dotProduct_firstFundForm_mulVec_pos (hinj : Injective (fderiv ℝ r p)) {u : ℝ²}
    (hu : u ≠ 0) : 0 < ofLp u ⬝ᵥ (firstFundForm r p *ᵥ ofLp u) := by
  rw [← inner_fderiv_eq_dotProduct_firstFundForm_mulVec, real_inner_self_eq_norm_sq]
  have hdu : fderiv ℝ r p u ≠ 0 := fun h0 ↦ hu (hinj (by rw [h0, map_zero])); positivity

/-- If `fderiv ℝ r p` is injective, `ambientNormalCurvature r n p (fderiv ℝ r p u)` equals the
quotient `(ofLp u ⬝ᵥ (orientedSecondFundForm r n p *ᵥ ofLp u)) /
(ofLp u ⬝ᵥ (firstFundForm r p *ᵥ ofLp u))` for every `u : ℝ²`. -/
theorem ambientNormalCurvature_fderiv (hinj : Injective (fderiv ℝ r p)) (n : ℝ² → ℝ³) (u : ℝ²) :
    ambientNormalCurvature r n p (fderiv ℝ r p u) =
      (ofLp u ⬝ᵥ (orientedSecondFundForm r n p *ᵥ ofLp u)) /
        (ofLp u ⬝ᵥ (firstFundForm r p *ᵥ ofLp u)) := by
  rw [ambientNormalCurvature_def, ambientSecondFundForm_fderiv hinj,
    ← real_inner_self_eq_norm_sq, inner_fderiv_eq_dotProduct_firstFundForm_mulVec]

/-- For any `r n : ℝ² → ℝ³`, `p : ℝ²`, and `w : ℝ³` (including `w = 0`), multiplying
`ambientNormalCurvature r n p w` by `‖w‖ ^ 2` recovers `ambientSecondFundForm r n p w`. -/
theorem ambientNormalCurvature_mul_norm_sq (r n : ℝ² → ℝ³) (p : ℝ²) (w : ℝ³) :
    ambientNormalCurvature r n p w * ‖w‖ ^ 2 = ambientSecondFundForm r n p w := by
  by_cases hw : w = 0
  · subst hw; have hc0 : tangentCoordVec r p 0 = 0 := by
      rw [tangentCoordVec_def]; simp only [inner_zero_right]; exact Matrix.mulVec_zero _
    simp [ambientNormalCurvature_def, ambientSecondFundForm_def, hc0]
  · rw [ambientNormalCurvature_def, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))]

private lemma dotProduct_orientedSecondFundForm_eq_inner_shapeOperator
    (h : IsRegularFrontalAt r n p) (u : ℝ²) : ofLp u ⬝ᵥ (orientedSecondFundForm r n p *ᵥ ofLp u) =
      inner ℝ (fderiv ℝ r p u) (fderiv ℝ r p (TauCeti.shapeOperator r p (n p) u)) := by
  have hdet := (isUnit_firstFundForm_det_iff r p).mpr h.normalCross_ne_zero
  rw [inner_fderiv_eq_dotProduct_firstFundForm_mulVec, shapeOperator_apply_eq_mulVec h u,
    Matrix.mulVec_mulVec, orientedShapeMatrix_def, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]

/-- If `(r, n)` is an oriented regular frontal at `p`, there exist orthonormal tangent vectors
`e₁, e₂ ∈ (n p)ᗮ`, preimages `u₁, u₂ : ℝ²` under `fderiv ℝ r p`, and principal curvatures
`k₁, k₂ : ℝ` that are eigenvalues of `TauCeti.shapeOperator r p (n p)` satisfying
`k₁ + k₂ = 2 * orientedMeanCurvature r n p`, `k₁ * k₂ = orientedGaussCurvature r n p`, and, for
every `w ∈ (n p)ᗮ`, the orthonormal expansion `w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂` and Euler's
formula `ambientSecondFundForm r n p w = ⟪w, e₁⟫ ^ 2 * k₁ + ⟪w, e₂⟫ ^ 2 * k₂`. -/
theorem IsRegularFrontalAt.exists_orthonormal_principalFrame (h : IsRegularFrontalAt r n p) :
    ∃ (e₁ e₂ : ℝ³) (u₁ u₂ : ℝ²) (k₁ k₂ : ℝ), ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 ∧
      inner ℝ e₁ (n p) = 0 ∧ inner ℝ e₂ (n p) = 0 ∧ fderiv ℝ r p u₁ = e₁ ∧ fderiv ℝ r p u₂ = e₂ ∧
      TauCeti.shapeOperator r p (n p) u₁ = k₁ • u₁ ∧ TauCeti.shapeOperator r p (n p) u₂ = k₂ • u₂ ∧
      k₁ + k₂ = 2 * orientedMeanCurvature r n p ∧ k₁ * k₂ = orientedGaussCurvature r n p ∧
      ∀ w : ℝ³, inner ℝ w (n p) = 0 → w = inner ℝ w e₁ • e₁ + inner ℝ w e₂ • e₂ ∧
        ambientSecondFundForm r n p w = inner ℝ w e₁ ^ 2 * k₁ + inner ℝ w e₂ ^ 2 * k₂ := by
  let L : ℝ² →ₗ[ℝ] ℝ³ := (fderiv ℝ r p : ℝ² →ₗ[ℝ] ℝ³); let W := LinearMap.range L
  let eW : ℝ² ≃ₗ[ℝ] W := LinearEquiv.ofInjective L h.injective_fderiv
  have heW_coe : ∀ u : ℝ², (eW u : ℝ³) = fderiv ℝ r p u := fun _ ↦ rfl
  let S : Module.End ℝ ℝ² := TauCeti.shapeOperator r p (n p)
  let T : Module.End ℝ W := eW.toLinearMap ∘ₗ S ∘ₗ eW.symm.toLinearMap
  have hT_symm : T.IsSymmetric := fun x y ↦ by
    change inner ℝ (fderiv ℝ r p (S (eW.symm x))) (y : ℝ³) =
      inner ℝ (x : ℝ³) (fderiv ℝ r p (S (eW.symm y)))
    rw [show (x : ℝ³) = fderiv ℝ r p (eW.symm x) by rw [← heW_coe, eW.apply_symm_apply],
      show (y : ℝ³) = fderiv ℝ r p (eW.symm y) by rw [← heW_coe, eW.apply_symm_apply]]
    exact h.contDiffAt_surface.inner_fderiv_shapeOperator_apply_comm (n p) (eW.symm x) (eW.symm y)
  have hnW : Module.finrank ℝ W = 2 := eW.symm.finrank_eq.trans finrank_euclideanSpace
  let eb := hT_symm.eigenvectorBasis hnW
  let k₁ : ℝ := hT_symm.eigenvalues hnW 0; let k₂ : ℝ := hT_symm.eigenvalues hnW 1
  let u₁ : ℝ² := eW.symm (eb 0); let u₂ : ℝ² := eW.symm (eb 1)
  let e₁ : ℝ³ := (eb 0 : ℝ³); let e₂ : ℝ³ := (eb 1 : ℝ³)
  have hu₁_eq : fderiv ℝ r p u₁ = e₁ := by rw [← heW_coe, eW.apply_symm_apply]
  have hu₂_eq : fderiv ℝ r p u₂ = e₂ := by rw [← heW_coe, eW.apply_symm_apply]
  let bS : Module.Basis (Fin 2) ℝ ℝ² := eb.toBasis.map eW.symm
  have hS_mat : LinearMap.toMatrix bS bS S = Matrix.diagonal ![k₁, k₂] := by
    ext i j; have hij := congrFun (congrFun (hT_symm.toMatrix_eigenvectorBasis hnW) i) j
    rw [show LinearMap.toMatrix bS bS S i j = LinearMap.toMatrix eb.toBasis eb.toBasis T i j by
      simp [bS, T, LinearMap.toMatrix_apply], hij]; fin_cases i <;> fin_cases j <;> simp [k₁, k₂]
  let bstd := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine ⟨e₁, e₂, u₁, u₂, k₁, k₂, by rw [Submodule.norm_coe]; exact eb.orthonormal.1 0,
    by rw [Submodule.norm_coe]; exact eb.orthonormal.1 1,
    by rw [← Submodule.coe_inner]; exact eb.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
    by rw [← hu₁_eq, real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
        h.normal_mem_orthogonal_range_fderiv _ ⟨u₁, rfl⟩,
    by rw [← hu₂_eq, real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp
        h.normal_mem_orthogonal_range_fderiv _ ⟨u₂, rfl⟩, hu₁_eq, hu₂_eq,
    by simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eW.symm_apply_apply,
        map_smul, RCLike.ofReal_real_eq_id, id_eq] using
        congrArg eW.symm (hT_symm.apply_eigenvectorBasis hnW 0),
    by simpa only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eW.symm_apply_apply,
        map_smul, RCLike.ofReal_real_eq_id, id_eq] using
        congrArg eW.symm (hT_symm.apply_eigenvectorBasis hnW 1),
    by rw [← show LinearMap.trace ℝ ℝ² S = k₁ + k₂ by
        rw [LinearMap.trace_eq_matrix_trace ℝ bS S, hS_mat, Matrix.trace_fin_two]; simp,
        LinearMap.trace_eq_matrix_trace ℝ bstd S,
        ← h.orientedShapeMatrix_eq_toMatrix_shapeOperator, orientedMeanCurvature_def]; ring,
    by rw [← show LinearMap.det S = k₁ * k₂ by
        rw [← LinearMap.det_toMatrix bS S, hS_mat, Matrix.det_fin_two]; simp,
        ← LinearMap.det_toMatrix bstd S,
        ← h.orientedShapeMatrix_eq_toMatrix_shapeOperator, orientedGaussCurvature_def],
    fun w hw ↦ ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℝ², fderiv ℝ r p u = w :=
    (mem_range_fderiv_iff r p w).mpr ⟨tangentCoordVec r p w 0, tangentCoordVec r p w 1,
      by simpa [Fin.sum_univ_two] using (h.sum_tangentCoordVec_smul_paramTangent hw).symm⟩
  have hr0 : eb.repr (eW u) 0 = inner ℝ (fderiv ℝ r p u) e₁ := by
    rw [OrthonormalBasis.repr_apply_apply]; exact real_inner_comm (fderiv ℝ r p u) e₁
  have hr1 : eb.repr (eW u) 1 = inner ℝ (fderiv ℝ r p u) e₂ := by
    rw [OrthonormalBasis.repr_apply_apply]; exact real_inner_comm (fderiv ℝ r p u) e₂
  refine ⟨?_, ?_⟩
  · have hsum := eb.sum_repr (eW u); rw [Fin.sum_univ_two, hr0, hr1] at hsum
    simpa only [heW_coe, Submodule.coe_add, Submodule.coe_smul] using
      congrArg (Subtype.val : W → ℝ³) hsum.symm
  · rw [ambientSecondFundForm_fderiv h.injective_fderiv,
      dotProduct_orientedSecondFundForm_eq_inner_shapeOperator h]
    have hTeW : inner ℝ (fderiv ℝ r p u) (fderiv ℝ r p (S u)) = inner ℝ (eW u) (T (eW u)) := by
      change _ = inner ℝ (eW u : ℝ³) (T (eW u) : ℝ³); simp [T, heW_coe]
    rw [hTeW, ← eb.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    rw [show (eb.repr (T (eW u))).ofLp 0 = k₁ * (eb.repr (eW u)).ofLp 0 from
        hT_symm.eigenvectorBasis_apply_self_apply hnW (eW u) 0,
      show (eb.repr (T (eW u))).ofLp 1 = k₂ * (eb.repr (eW u)).ofLp 1 from
        hT_symm.eigenvectorBasis_apply_self_apply hnW (eW u) 1]
    change k₁ * eb.repr (eW u) 0 * eb.repr (eW u) 0 + k₂ * eb.repr (eW u) 1 * eb.repr (eW u) 1 = _
    rw [hr0, hr1]; ring

private lemma firstFundForm_inv_of_orthogonal (hinj : Injective (fderiv ℝ r p))
    (hI01 : firstFundForm r p 0 1 = 0) : (firstFundForm r p)⁻¹ =
      Matrix.diagonal ![(firstFundForm r p 0 0)⁻¹, (firstFundForm r p 1 1)⁻¹] := by
  have hpd := (firstFundForm_posDef_iff r p).mpr hinj
  have hI00 : firstFundForm r p 0 0 ≠ 0 := (hpd.diag_pos (i := 0)).ne'
  have hI11 : firstFundForm r p 1 1 ≠ 0 := (hpd.diag_pos (i := 1)).ne'
  have hI10 : firstFundForm r p 1 0 = 0 := by rw [(firstFundForm_isSymm r p).apply 0 1, hI01]
  refine Matrix.inv_eq_left_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply,
    Fin.sum_univ_two]
  · simp [-ParametricSurface.firstFundForm_apply, inv_mul_cancel₀ hI00]
  · simp [-ParametricSurface.firstFundForm_apply, hI01]
  · simp [-ParametricSurface.firstFundForm_apply, hI10]
  · simp [-ParametricSurface.firstFundForm_apply, inv_mul_cancel₀ hI11]

/-- If `r` is $C^2$ at `p`, `fderiv ℝ r p` is injective, and the off-diagonal entries
`firstFundForm r p 0 1` and `orientedSecondFundForm r n p 0 1` vanish, then
`orientedShapeMatrix r n p` is the diagonal matrix with diagonal entries
`orientedSecondFundForm r n p 0 0 / firstFundForm r p 0 0` and
`orientedSecondFundForm r n p 1 1 / firstFundForm r p 1 1`. -/
theorem orientedShapeMatrix_of_orthogonal (hr : ContDiffAt ℝ 2 r p)
    (hinj : Injective (fderiv ℝ r p)) (hI01 : firstFundForm r p 0 1 = 0)
    (hB01 : orientedSecondFundForm r n p 0 1 = 0) : orientedShapeMatrix r n p = Matrix.diagonal
      ![orientedSecondFundForm r n p 0 0 / firstFundForm r p 0 0,
        orientedSecondFundForm r n p 1 1 / firstFundForm r p 1 1] := by
  have hB10 : orientedSecondFundForm r n p 1 0 = 0 := by
    rw [(orientedSecondFundForm_isSymm hr n).apply 0 1, hB01]
  rw [orientedShapeMatrix_def, firstFundForm_inv_of_orthogonal hinj hI01]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply,
    Fin.sum_univ_two]
  · simp [-ParametricSurface.firstFundForm_apply, -orientedSecondFundForm_apply, div_eq_inv_mul]
  · simp [-ParametricSurface.firstFundForm_apply, -orientedSecondFundForm_apply, hB01]
  · simp [-ParametricSurface.firstFundForm_apply, -orientedSecondFundForm_apply, hB10]
  · simp [-ParametricSurface.firstFundForm_apply, -orientedSecondFundForm_apply, div_eq_inv_mul]

/-- If `r` is $C^2$ at `p`, `fderiv ℝ r p` is injective, and the off-diagonal entries
`firstFundForm r p 0 1` and `orientedSecondFundForm r n p 0 1` vanish, then
`orientedMeanCurvature r n p` equals half the sum of the diagonal curvature ratios
`orientedSecondFundForm r n p i i / firstFundForm r p i i`. -/
theorem orientedMeanCurvature_of_orthogonal (hr : ContDiffAt ℝ 2 r p)
    (hinj : Injective (fderiv ℝ r p)) (hI01 : firstFundForm r p 0 1 = 0)
    (hB01 : orientedSecondFundForm r n p 0 1 = 0) : orientedMeanCurvature r n p = (1 / 2 : ℝ) *
      (orientedSecondFundForm r n p 0 0 / firstFundForm r p 0 0 +
        orientedSecondFundForm r n p 1 1 / firstFundForm r p 1 1) := by
  rw [orientedMeanCurvature_def, orientedShapeMatrix_of_orthogonal hr hinj hI01 hB01,
    Matrix.trace_fin_two]; simp

/-- If `r` is $C^2$ at `p`, `fderiv ℝ r p` is injective, and the off-diagonal entries
`firstFundForm r p 0 1` and `orientedSecondFundForm r n p 0 1` vanish, then
`orientedGaussCurvature r n p` equals the product of the diagonal curvature ratios
`orientedSecondFundForm r n p i i / firstFundForm r p i i`. -/
theorem orientedGaussCurvature_of_orthogonal (hr : ContDiffAt ℝ 2 r p)
    (hinj : Injective (fderiv ℝ r p)) (hI01 : firstFundForm r p 0 1 = 0)
    (hB01 : orientedSecondFundForm r n p 0 1 = 0) : orientedGaussCurvature r n p =
      (orientedSecondFundForm r n p 0 0 / firstFundForm r p 0 0) *
        (orientedSecondFundForm r n p 1 1 / firstFundForm r p 1 1) := by
  rw [orientedGaussCurvature_def, orientedShapeMatrix_of_orthogonal hr hinj hI01 hB01,
    Matrix.det_fin_two]; simp

/-- If `r` is $C^2$ at `p`, `fderiv ℝ r p` is injective, and the off-diagonal entries
`firstFundForm r p 0 1` and `orientedSecondFundForm r n p 0 1` vanish, then for every `w : ℝ³`,
`ambientSecondFundForm r n p w` decomposes diagonally as
`∑ i, (⟪paramTangent r p i, w⟫ ^ 2 / firstFundForm r p i i) * (Bᵢᵢ / Iᵢᵢ)`. -/
theorem ambientSecondFundForm_of_orthogonal (hr : ContDiffAt ℝ 2 r p)
    (hinj : Injective (fderiv ℝ r p)) (hI01 : firstFundForm r p 0 1 = 0)
    (hB01 : orientedSecondFundForm r n p 0 1 = 0) (w : ℝ³) : ambientSecondFundForm r n p w =
      (inner ℝ (paramTangent r p 0) w ^ 2 / firstFundForm r p 0 0) *
        (orientedSecondFundForm r n p 0 0 / firstFundForm r p 0 0) +
      (inner ℝ (paramTangent r p 1) w ^ 2 / firstFundForm r p 1 1) *
        (orientedSecondFundForm r n p 1 1 / firstFundForm r p 1 1) := by
  have hB10 : orientedSecondFundForm r n p 1 0 = 0 := by
    rw [(orientedSecondFundForm_isSymm hr n).apply 0 1, hB01]
  rw [ambientSecondFundForm_def, tangentCoordVec_def, firstFundForm_inv_of_orthogonal hinj hI01]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), hB01, hB10, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
end CoordAndPrincipal
end AmbientCurvatureAndPrincipalFrame

/-! ### 3. Real eigenvalue splitting for positive-definite $2 \times 2$ pencils -/
section EigenvalueSplitting
/-- For `2 × 2` real matrices `G, B` with `G` positive definite and any `k : ℝ`,
`(G⁻¹ * B - k • 1).det = 0` holds if and only if `(B - k • G).det = 0`. -/
theorem det_inv_mul_sub_smul_eq_zero_iff {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) :
    (G⁻¹ * B - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔ (B - k • G).det = 0 := by
  rw [← show G * (G⁻¹ * B - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = B - k • G by
    rw [Matrix.mul_sub, Matrix.mul_nonsing_inv_cancel_left _ _ hG.det_pos.ne'.isUnit,
      Matrix.mul_smul, Matrix.mul_one], Matrix.det_mul, mul_eq_zero, or_iff_right hG.det_pos.ne']

/-- For `2 × 2` real matrices `G, B` with `G` positive definite and `B` symmetric, the
characteristic discriminant `(G⁻¹ * B).trace ^ 2 - 4 * (G⁻¹ * B).det` of `G⁻¹ * B` is
nonnegative. -/
theorem discriminant_inv_mul_nonneg {G B : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hB : B.IsSymm) : 0 ≤ (G⁻¹ * B).trace ^ 2 - 4 * (G⁻¹ * B).det := by
  have hG10 : G 1 0 = G 0 1 := (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian).apply 0 1
  have hB10 : B 1 0 = B 0 1 := hB.apply 0 1
  have ha : 0 < G 0 0 := hG.diag_pos (i := 0); have hD : 0 < G.det := hG.det_pos
  have htr : (G⁻¹ * B).trace = G.det⁻¹ * (G 1 1 * B 0 0 - 2 * G 0 1 * B 0 1 + G 0 0 * B 1 1) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_fin_two, Matrix.adjugate_fin_two]; congr 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hG10, hB10]; ring
  have hsos : G 0 0 ^ 2 * G.det ^ 2 * ((G⁻¹ * B).trace ^ 2 - 4 * (G⁻¹ * B).det) =
      ((G 0 0 * G 1 1 - 2 * G 0 1 ^ 2) * B 0 0 + 2 * G 0 0 * G 0 1 * B 0 1 -
          G 0 0 ^ 2 * B 1 1) ^ 2 + 4 * G.det * (G 0 0 * B 0 1 - G 0 1 * B 0 0) ^ 2 := by
    rw [htr, Matrix.det_mul,
      eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det G hD.ne'.isUnit),
      show B.det = B 0 0 * B 1 1 - B 0 1 ^ 2 by rw [Matrix.det_fin_two, hB10]; ring]
    field_simp [hD.ne']
    rw [show G.det = G 0 0 * G 1 1 - G 0 1 ^ 2 by rw [Matrix.det_fin_two, hG10]; ring]; ring
  exact nonneg_of_mul_nonneg_right (by rw [hsos]; positivity) (by positivity)

/-- For `2 × 2` real matrices `G, B` with `G` positive definite and `B` symmetric, the
characteristic polynomial `(G⁻¹ * B - k • 1).det` splits over `ℝ` as `(k - k₁) * (k - k₂)` for some
real eigenvalues `k₁, k₂ : ℝ`. -/
theorem exists_real_eigenvalues_inv_mul {G B : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G.PosDef) (hB : B.IsSymm) : ∃ k₁ k₂ : ℝ, ∀ k : ℝ,
      (G⁻¹ * B - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (k - k₁) * (k - k₂) := by
  let M := G⁻¹ * B; let Δ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  refine ⟨(M.trace + Δ) / 2, (M.trace - Δ) / 2, fun k ↦ ?_⟩
  have hΔ_sq : Δ ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt (discriminant_inv_mul_nonneg hG hB)
  rw [show (M - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = k ^ 2 - M.trace * k + M.det by
    rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]; simp; ring]
  linear_combination (1 / 4 : ℝ) * hΔ_sq
end EigenvalueSplitting

/-! ### 4. Parallel fronts, focal sets, and eikonal normal congruences -/
section ParallelFrontsAndFocalSets
/-- The **parallel front** `parallelFront f ν t` of `(f, ν)` at signed offset `t : ℝ`, sending
`q : ℝ²` to `f q + t • ν q`. -/
def parallelFront (f ν : ℝ² → ℝ³) (t : ℝ) (q : ℝ²) : ℝ³ := f q + t • ν q

theorem parallelFront_def (f ν : ℝ² → ℝ³) (t : ℝ) :
    parallelFront f ν t = fun q ↦ f q + t • ν q := rfl

@[simp, grind =] theorem parallelFront_apply (f ν : ℝ² → ℝ³) (t : ℝ) (q : ℝ²) :
    parallelFront f ν t q = f q + t • ν q := rfl

/-- Iterating `parallelFront` by signed offsets `c` and `t` equals `parallelFront f ν (c + t)`. -/
@[simp] theorem parallelFront_parallelFront (f ν : ℝ² → ℝ³) (c t : ℝ) :
    parallelFront (parallelFront f ν c) ν t = parallelFront f ν (c + t) := by
  funext q; simp [add_assoc, add_smul]

/-- If `f` and `ν` are differentiable at `p : ℝ²`, then the Fréchet derivative of
`parallelFront f ν t` at `p` equals `fderiv ℝ f p + t • fderiv ℝ ν p`. -/
theorem fderiv_parallelFront {f ν : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hν : DifferentiableAt ℝ ν p) (t : ℝ) :
    fderiv ℝ (parallelFront f ν t) p = fderiv ℝ f p + t • fderiv ℝ ν p := by
  rw [parallelFront_def]; exact (hf.hasFDerivAt.add (hν.hasFDerivAt.const_smul t)).fderiv

/-- The **pointwise focal set** of `(f, ν)` at `p : ℝ²`: the set of ambient points
`ξ = f p + t • ν p` (`t : ℝ`) at which `fderiv ℝ (parallelFront f ν t) p` is not injective. -/
def frontalFocalSet (f ν : ℝ² → ℝ³) (p : ℝ²) : Set ℝ³ :=
  {ξ : ℝ³ | ∃ t : ℝ, ξ = f p + t • ν p ∧ ¬ Injective (fderiv ℝ (parallelFront f ν t) p)}

theorem frontalFocalSet_def (f ν : ℝ² → ℝ³) (p : ℝ²) : frontalFocalSet f ν p =
    {ξ : ℝ³ | ∃ t : ℝ, ξ = f p + t • ν p ∧ ¬ Injective (fderiv ℝ (parallelFront f ν t) p)} := rfl

@[simp, grind =] theorem mem_frontalFocalSet_iff (f ν : ℝ² → ℝ³) (p : ℝ²) (ξ : ℝ³) :
    ξ ∈ frontalFocalSet f ν p ↔
      ∃ t : ℝ, ξ = f p + t • ν p ∧ ¬ Injective (fderiv ℝ (parallelFront f ν t) p) := Iff.rfl

/-- Replacing `f` by any parallel front `parallelFront f ν c` (`c : ℝ`) leaves the pointwise focal
set `frontalFocalSet _ ν p` unchanged. -/
@[simp] theorem frontalFocalSet_parallelFront (f ν : ℝ² → ℝ³) (c : ℝ) (p : ℝ²) :
    frontalFocalSet (parallelFront f ν c) ν p = frontalFocalSet f ν p := by
  ext ξ; simp only [mem_frontalFocalSet_iff, parallelFront_apply, parallelFront_parallelFront]
  exact ⟨fun ⟨t, hξ, hni⟩ ↦ ⟨c + t, by rw [hξ, add_assoc, ← add_smul], hni⟩,
    fun ⟨s, hξ, hni⟩ ↦ ⟨s - c, by rw [hξ, add_assoc, ← add_smul, add_sub_cancel],
      by rwa [add_sub_cancel]⟩⟩

section RegularFocal
variable {f ν : ℝ² → ℝ³} {p : ℝ²}
private lemma not_injective_fderiv_parallelFront_iff (h : IsRegularFrontalAt f ν p) (t : ℝ) :
    ¬ Injective (fderiv ℝ (parallelFront f ν t) p) ↔
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - t • orientedShapeMatrix f ν p).det = 0 := by
  have hf := h.contDiffAt_surface.differentiableAt (by norm_num)
  have hν := h.contDiffAt_normal.differentiableAt one_ne_zero
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let L : Module.End ℝ ℝ² := LinearMap.id - t • TauCeti.shapeOperator f p (ν p)
  have hfd : ∀ v : ℝ², fderiv ℝ (parallelFront f ν t) p v = fderiv ℝ f p (L v) := fun v ↦ by
    rw [fderiv_parallelFront hf hν t, add_apply, smul_apply, h.fderiv_normal_eq v, smul_neg,
      ← sub_eq_add_neg, ← map_smul, ← map_sub]; rfl
  rw [show Injective (fderiv ℝ (parallelFront f ν t) p) ↔ Injective L from
    ⟨fun hi _ _ hv ↦ hi (by rw [hfd, hfd, hv]),
      fun hi _ _ hv ↦ hi (h.injective_fderiv (by rwa [← hfd, ← hfd]))⟩,
    ← LinearMap.ker_eq_bot, ← ne_eq, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
    ← LinearMap.det_toMatrix b L, map_sub (LinearMap.toMatrix b b), LinearMap.toMatrix_id,
    map_smul (LinearMap.toMatrix b b), ← h.orientedShapeMatrix_eq_toMatrix_shapeOperator]

/-- If `(f, ν)` is an oriented regular frontal at `p`, an ambient point `ξ : ℝ³` belongs to
`frontalFocalSet f ν p` if and only if `ξ = f p + k⁻¹ • ν p` for some nonzero eigenvalue `k : ℝ`
of `orientedShapeMatrix f ν p` (`(orientedShapeMatrix f ν p - k • 1).det = 0`). -/
theorem IsRegularFrontalAt.mem_frontalFocalSet_iff_orientedShapeMatrix
    (h : IsRegularFrontalAt f ν p) (ξ : ℝ³) : ξ ∈ frontalFocalSet f ν p ↔ ∃ k : ℝ, k ≠ 0 ∧
      (orientedShapeMatrix f ν p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      ξ = f p + k⁻¹ • ν p := by
  rw [mem_frontalFocalSet_iff]; refine ⟨fun ⟨t, hξ, hni⟩ ↦ ?_, fun ⟨k, hk, hdet, hξ⟩ ↦ ?_⟩
  · rw [not_injective_fderiv_parallelFront_iff h] at hni
    have ht : t ≠ 0 := fun ht0 ↦
      one_ne_zero (by rwa [ht0, zero_smul, sub_zero, Matrix.det_one] at hni)
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - t • orientedShapeMatrix f ν p =
        (-t) • (orientedShapeMatrix f ν p - t⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [ht]; ring,
      Matrix.det_smul, Fintype.card_fin] at hni
    exact ⟨t⁻¹, inv_ne_zero ht,
      (mul_eq_zero.mp hni).resolve_left (pow_ne_zero 2 (neg_ne_zero.mpr ht)),
      by simpa [inv_inv] using hξ⟩
  · refine ⟨k⁻¹, hξ, (not_injective_fderiv_parallelFront_iff h k⁻¹).mpr ?_⟩
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - k⁻¹ • orientedShapeMatrix f ν p =
        (-k⁻¹) • (orientedShapeMatrix f ν p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hk]; ring,
      Matrix.det_smul, hdet, mul_zero]

/-- If `(f, ν)` is an oriented regular frontal at `p`, an ambient point `ξ : ℝ³` belongs to
`frontalFocalSet f ν p` if and only if `ξ = f p + k⁻¹ • ν p` for some nonzero `k : ℝ` satisfying
`(orientedSecondFundForm f ν p - k • firstFundForm f p).det = 0`. -/
theorem IsRegularFrontalAt.mem_frontalFocalSet_iff_orientedSecondFundForm
    (h : IsRegularFrontalAt f ν p) (ξ : ℝ³) : ξ ∈ frontalFocalSet f ν p ↔ ∃ k : ℝ, k ≠ 0 ∧
      (orientedSecondFundForm f ν p - k • firstFundForm f p).det = 0 ∧ ξ = f p + k⁻¹ • ν p := by
  rw [h.mem_frontalFocalSet_iff_orientedShapeMatrix]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [orientedShapeMatrix_def]; exact det_inv_mul_sub_smul_eq_zero_iff h.firstFundForm_posDef _ k

/-- If `(f, ν)` is an oriented regular frontal at `p`, an ambient point `ξ : ℝ³` belongs to
`frontalFocalSet f ν p` if and only if `ξ = f p + t • ν p` for some nonzero `t : ℝ` such that the
second Fréchet derivative of `y ↦ ‖f y - ξ‖ ^ 2` at `p` has nontrivial kernel. -/
theorem IsRegularFrontalAt.mem_frontalFocalSet_iff_hessian_norm_sq
    (h : IsRegularFrontalAt f ν p) (ξ : ℝ³) : ξ ∈ frontalFocalSet f ν p ↔ ∃ t : ℝ, t ≠ 0 ∧
      ξ = f p + t • ν p ∧
      LinearMap.ker (fderiv ℝ (fderiv ℝ fun y ↦ ‖f y - ξ‖ ^ 2) p : ℝ² →ₗ[ℝ] ℝ² →L[ℝ] ℝ) ≠ ⊥ := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have heig_iff : ∀ k : ℝ, Module.End.eigenspace (TauCeti.shapeOperator f p (ν p)) k ≠ ⊥ ↔
      (orientedShapeMatrix f ν p - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := fun k ↦ by
    rw [Module.End.eigenspace_def, ← LinearMap.det_eq_zero_iff_ker_ne_bot,
      ← LinearMap.det_toMatrix b, map_sub (LinearMap.toMatrix b b),
      map_smul (LinearMap.toMatrix b b), Module.End.one_eq_id, LinearMap.toMatrix_id,
      ← h.orientedShapeMatrix_eq_toMatrix_shapeOperator]
  rw [h.mem_frontalFocalSet_iff_orientedShapeMatrix]
  refine ⟨fun ⟨k, hk, hdet, hξ⟩ ↦ ⟨k⁻¹, inv_ne_zero hk, hξ, ?_⟩,
    fun ⟨t, ht, hξ, hker⟩ ↦ ⟨t⁻¹, inv_ne_zero ht, ?_, by simpa [inv_inv] using hξ⟩⟩
  · rw [hξ, TauCeti.ker_fderiv_fderiv_norm_sq_sub_add_smul_comp h.contDiffAt_surface
      h.injective_fderiv h.normal_mem_orthogonal_range_fderiv (inv_ne_zero hk), inv_inv]
    exact (heig_iff k).mpr hdet
  · rw [hξ, TauCeti.ker_fderiv_fderiv_norm_sq_sub_add_smul_comp h.contDiffAt_surface
      h.injective_fderiv h.normal_mem_orthogonal_range_fderiv ht] at hker
    exact (heig_iff t⁻¹).mp hker
end RegularFocal

section EikonalOffset
variable {r b : ℝ² → ℝ³} {lam : ℝ² → ℝ} {p : ℝ²}
private lemma fderiv_add_smul_apply (hr : DifferentiableAt ℝ r p) (hb : DifferentiableAt ℝ b p)
    (hlam : DifferentiableAt ℝ lam p) (v : ℝ²) : fderiv ℝ (fun q ↦ r q + lam q • b q) p v =
      fderiv ℝ r p v + fderiv ℝ lam p v • b p + lam p • fderiv ℝ b p v := by
  have hd : HasFDerivAt (fun q ↦ r q + lam q • b q)
      (fderiv ℝ r p + (lam p • fderiv ℝ b p + (fderiv ℝ lam p).smulRight (b p))) p :=
    hr.hasFDerivAt.add (hlam.hasFDerivAt.smul hb.hasFDerivAt)
  rw [hd.fderiv]; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; module

/-- If `r, b : ℝ² → ℝ³` and `lam : ℝ² → ℝ` are differentiable at `p`, then shifting `r` to the
offset map `q ↦ r q + lam q • b q` preserves the scalar triple product
`tripleProduct3 (fderiv ℝ _ p v) (fderiv ℝ b p v) (b p)` for every `v : ℝ²`. -/
theorem tripleProduct3_fderiv_offset (hr : DifferentiableAt ℝ r p) (hb : DifferentiableAt ℝ b p)
    (hlam : DifferentiableAt ℝ lam p) (v : ℝ²) :
    tripleProduct3 (fderiv ℝ (fun q ↦ r q + lam q • b q) p v) (fderiv ℝ b p v) (b p) =
      tripleProduct3 (fderiv ℝ r p v) (fderiv ℝ b p v) (b p) := by
  rw [fderiv_add_smul_apply hr hb hlam v, tripleProduct3_add_left, tripleProduct3_add_left,
    tripleProduct3_smul_left, tripleProduct3_smul_left, tripleProduct3_self_outer,
    tripleProduct3_self_left]; ring

/-- If `r, b : ℝ² → ℝ³` and `lam : ℝ² → ℝ` are differentiable at `p`, `‖b p‖ = 1`, `fderiv ℝ b p v`
is orthogonal to `b p` for all `v`, and `lam` satisfies the eikonal differential condition
`fderiv ℝ lam p v = -⟪fderiv ℝ r p v, b p⟫` for all `v`, then the differential of the offset map
`q ↦ r q + lam q • b q` at `p` is orthogonal to `b p` in every direction `v : ℝ²`. -/
theorem inner_fderiv_eikonal_offset (hr : DifferentiableAt ℝ r p) (hb : DifferentiableAt ℝ b p)
    (hlam : DifferentiableAt ℝ lam p) (hb_norm : ‖b p‖ = 1)
    (hb_orth : ∀ v : ℝ², inner ℝ (fderiv ℝ b p v) (b p) = 0)
    (heik : ∀ v : ℝ², fderiv ℝ lam p v = -inner ℝ (fderiv ℝ r p v) (b p)) (v : ℝ²) :
    inner ℝ (fderiv ℝ (fun q ↦ r q + lam q • b q) p v) (b p) = 0 := by
  rw [fderiv_add_smul_apply hr hb hlam v, heik v, neg_smul, ← sub_eq_add_neg,
    ← tangentialProj_def, inner_add_left, inner_tangentialProj_normal hb_norm,
    real_inner_smul_left, hb_orth v, mul_zero, add_zero]

/-- If `r, b : ℝ² → ℝ³` and `lam : ℝ² → ℝ` are differentiable at `p`, `‖b p‖ = 1`, `fderiv ℝ b p`
takes values orthogonal to `b p`, and `fderiv ℝ lam p v = -⟪fderiv ℝ r p v, b p⟫` for all `v`, then
the eikonal offset `ρ q = r q + lam q • b q` has differential orthogonal to `b p` at `p`, preserves
the striction triple product `tripleProduct3 (fderiv ℝ _ p v) (fderiv ℝ b p v) (b p)`, and—whenever
the projected Gram matrix `G_{ij} = ⟪∂ᵢr(p), ∂ⱼr(p)⟫ - ⟪∂ᵢr(p), b(p)⟫ ⟪∂ⱼr(p), b(p)⟫` is positive
definite—has focal set `frontalFocalSet ρ b p` determined directly from `(r, b)` (independent of
`lam`) as `{r p + k⁻¹ • b p | k ≠ 0, (B - k • G).det = 0}` (equivalently
`(G⁻¹ * B - k • 1).det = 0`), where `B_{ij} = -⟪∂ᵢr(p), ∂ⱼb(p)⟫`. -/
theorem frontalFocalSet_eikonal_offset (hr : DifferentiableAt ℝ r p) (hb : DifferentiableAt ℝ b p)
    (hlam : DifferentiableAt ℝ lam p) (hb_norm : ‖b p‖ = 1)
    (hb_orth : ∀ v : ℝ², inner ℝ (fderiv ℝ b p v) (b p) = 0)
    (heik : ∀ v : ℝ², fderiv ℝ lam p v = -inner ℝ (fderiv ℝ r p v) (b p)) :
    let ρ : ℝ² → ℝ³ := fun q ↦ r q + lam q • b q
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      inner ℝ (paramTangent r p i) (paramTangent r p j) -
        inner ℝ (paramTangent r p i) (b p) * inner ℝ (paramTangent r p j) (b p)
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ -inner ℝ (paramTangent r p i) (paramTangent b p j)
    (∀ v : ℝ², inner ℝ (fderiv ℝ ρ p v) (b p) = 0) ∧
    (∀ v : ℝ², tripleProduct3 (fderiv ℝ ρ p v) (fderiv ℝ b p v) (b p) =
      tripleProduct3 (fderiv ℝ r p v) (fderiv ℝ b p v) (b p)) ∧ (G.PosDef →
      frontalFocalSet ρ b p =
        {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧ (B - k • G).det = 0 ∧ ξ = r p + k⁻¹ • b p} ∧
      frontalFocalSet ρ b p = {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧
        (G⁻¹ * B - k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧ ξ = r p + k⁻¹ • b p}) := by
  intro ρ G B
  refine ⟨inner_fderiv_eikonal_offset hr hb hlam hb_norm hb_orth heik,
    tripleProduct3_fderiv_offset hr hb hlam, fun hG ↦ ?_⟩
  let τ : Fin 2 → ℝ³ := fun i ↦ tangentialProj (b p) (paramTangent r p i)
  have hτ_orth : ∀ i : Fin 2, inner ℝ (τ i) (b p) = 0 :=
    fun i ↦ inner_tangentialProj_normal hb_norm _
  have hG_entry : ∀ i j : Fin 2, inner ℝ (τ i) (τ j) = G i j := fun i j ↦ by
    have h0j : inner ℝ (b p) (τ j) = 0 := by rw [real_inner_comm]; exact hτ_orth j
    dsimp only [τ, G]; rw [Matrix.of_apply, tangentialProj_def (b p) (paramTangent r p i),
      inner_sub_left, real_inner_smul_left, h0j, mul_zero, sub_zero, tangentialProj_def,
      inner_sub_right, real_inner_smul_right]; ring
  have hli_τ : LinearIndependent ℝ τ := (Matrix.posDef_gram_iff_linearIndependent (v := τ)).mp
    ((show G = Matrix.gram ℝ τ by ext i j; exact (hG_entry i j).symm) ▸ hG)
  have hτ_db : ∀ i j : Fin 2, inner ℝ (τ i) (paramTangent b p j) = -B i j := fun i j ↦ by
    have hbj : inner ℝ (b p) (paramTangent b p j) = 0 := by
      rw [real_inner_comm, paramTangent_def]; exact hb_orth (EuclideanSpace.single j 1)
    dsimp only [τ, B]; rw [Matrix.of_apply, tangentialProj_def, inner_sub_left,
      real_inner_smul_left, hbj, mul_zero, sub_zero, neg_neg]
  have hni_iff : ∀ t : ℝ,
      ¬ Injective (fderiv ℝ (parallelFront ρ b t) p) ↔ (G - (lam p + t) • B).det = 0 := fun t ↦ by
    set s := lam p + t
    have hfd : ∀ v : ℝ², fderiv ℝ (parallelFront ρ b t) p v =
        ∑ j : Fin 2, v j • (τ j + s • paramTangent b p j) := fun v ↦ by
      rw [show parallelFront ρ b t = fun q ↦ r q + (lam q + t) • b q by
        funext q; simp [ρ, add_assoc, add_smul],
        fderiv_add_smul_apply hr hb (hlam.add_const t) v, fderiv_add_const t, heik v,
        fderiv_eq_sum_paramTangent r p v, fderiv_eq_sum_paramTangent b p v]
      simp only [Fin.sum_univ_two, τ, tangentialProj_def, inner_add_left, real_inner_smul_left]
      module
    have hker_iff : ∀ v : ℝ²,
        fderiv ℝ (parallelFront ρ b t) p v = 0 ↔ (G - s • B) *ᵥ ofLp v = 0 := fun v ↦ by
      refine ⟨fun hv ↦ ?_, fun hv ↦ eq_zero_of_inner_proj_basis hli_τ hb_norm hτ_orth (fun i ↦ ?_)
        ?_⟩
      · ext i; have hi := congrArg (inner ℝ (τ i)) hv; rw [inner_zero_right, hfd v] at hi
        simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, hτ_db, hG_entry] at hi
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Pi.zero_apply]; linarith
      · have hi := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        rw [hfd v]; simp only [Fin.sum_univ_two, inner_add_right, real_inner_smul_right, hτ_db,
          hG_entry]; linarith
      · rw [hfd v]; simp only [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, hτ_orth,
          show inner ℝ (paramTangent b p 0) (b p) = 0 from hb_orth (EuclideanSpace.single 0 1),
          show inner ℝ (paramTangent b p 1) (b p) = 0 from hb_orth (EuclideanSpace.single 1 1)]
        ring
    have hinj : Injective (fderiv ℝ (parallelFront ρ b t) p) ↔ Injective (G - s • B).mulVec := by
      rw [injective_iff_map_eq_zero]
      change (∀ v : ℝ², fderiv ℝ (parallelFront ρ b t) p v = 0 → v = 0) ↔
        Injective (Matrix.mulVecLin (G - s • B))
      rw [injective_iff_map_eq_zero]
      exact ⟨fun h x hx ↦ congrArg ofLp (h (toLp 2 x) ((hker_iff (toLp 2 x)).mpr hx)),
        fun h v hv ↦ (ofLp_eq_zero 2).mp (h (ofLp v) ((hker_iff v).mp hv))⟩
    rw [hinj, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  have heq₁ : frontalFocalSet ρ b p =
      {ξ : ℝ³ | ∃ k : ℝ, k ≠ 0 ∧ (B - k • G).det = 0 ∧ ξ = r p + k⁻¹ • b p} := by
    ext ξ; simp only [mem_frontalFocalSet_iff, hni_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨t, hξ, hdet⟩ ↦ ?_, fun ⟨k, hk, hdet, hξ⟩ ↦ ?_⟩
    · set s := lam p + t
      have hs : s ≠ 0 := fun hs0 ↦ hG.det_pos.ne' (by rwa [hs0, zero_smul, sub_zero] at hdet)
      rw [show G - s • B = (-s) • (B - s⁻¹ • G) by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hs]
        ring, Matrix.det_smul, Fintype.card_fin] at hdet
      exact ⟨s⁻¹, inv_ne_zero hs,
        (mul_eq_zero.mp hdet).resolve_left (pow_ne_zero 2 (neg_ne_zero.mpr hs)),
        by rw [inv_inv, hξ]; dsimp only [ρ]; rw [add_assoc, ← add_smul]⟩
    · refine ⟨k⁻¹ - lam p, by dsimp only [ρ]; rw [add_assoc, ← add_smul, add_sub_cancel]; exact hξ,
        ?_⟩
      rw [add_sub_cancel, show G - k⁻¹ • B = (-k⁻¹) • (B - k • G) by
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hk]
        ring, Matrix.det_smul, hdet, mul_zero]
  refine ⟨heq₁, heq₁.trans ?_⟩; ext ξ; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    (det_inv_mul_sub_smul_eq_zero_iff hG B k).symm
end EikonalOffset
end ParallelFrontsAndFocalSets

/-! ### 5. Non-vacuity witnesses: unit hemisphere and Euclidean plane -/
section Witnesses
private def sphereSurf (q : ℝ²) : ℝ³ :=
  toLp 2 ![Real.cos (q 0) * Real.cos (q 1), Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)]

private lemma contDiff_sphereSurf : ContDiff ℝ ∞ sphereSurf := by
  let P0 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  rw [show sphereSurf = fun q : ℝ² ↦
      (Real.cos (P0 q) * Real.cos (P1 q)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (Real.cos (P0 q) * Real.sin (P1 q)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        Real.sin (P0 q) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
    funext q; ext k; fin_cases k <;> simp [sphereSurf, P0, P1]]
  exact ((((Real.contDiff_cos.comp P0.contDiff).mul
      (Real.contDiff_cos.comp P1.contDiff)).smul contDiff_const).add
    (((Real.contDiff_cos.comp P0.contDiff).mul
      (Real.contDiff_sin.comp P1.contDiff)).smul contDiff_const)).add
    ((Real.contDiff_sin.comp P0.contDiff).smul contDiff_const)

private lemma injective_fderiv_sphereSurf :
    Injective (fderiv ℝ sphereSurf (toLp 2 ![Real.pi / 4, 0])) := by
  let p₀ : ℝ² := toLp 2 ![Real.pi / 4, 0]
  have hU : partialU sphereSurf p₀ =
      toLp 2 ![-Real.sin (Real.pi / 4), 0, Real.cos (Real.pi / 4)] := by
    rw [partialU_eq_deriv (contDiff_sphereSurf.differentiable (by simp) p₀)]
    have hd : HasDerivAt (fun u : ℝ ↦ sphereSurf (toLp 2 ![u, p₀ 1]))
        ((-Real.sin (Real.pi / 4)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          Real.cos (Real.pi / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (p₀ 0) := by
      rw [show (fun u : ℝ ↦ sphereSurf (toLp 2 ![u, p₀ 1])) = fun u ↦
          Real.cos u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            Real.sin u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
        funext u; ext k; fin_cases k <;> simp [sphereSurf, p₀]]
      exact ((Real.hasDerivAt_cos _).smul_const _).add ((Real.hasDerivAt_sin _).smul_const _)
    rw [hd.deriv]; ext k; fin_cases k <;> simp
  have hV : partialV sphereSurf p₀ = toLp 2 ![0, Real.cos (Real.pi / 4), 0] := by
    rw [partialV_eq_deriv (contDiff_sphereSurf.differentiable (by simp) p₀)]
    have hd : HasDerivAt (fun v : ℝ ↦ sphereSurf (toLp 2 ![p₀ 0, v]))
        (((Real.cos (Real.pi / 4) * (-Real.sin 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (Real.cos (Real.pi / 4) * Real.cos 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) + 0)
        (p₀ 1) := by
      rw [show (fun v : ℝ ↦ sphereSurf (toLp 2 ![p₀ 0, v])) = fun v ↦
          (Real.cos (Real.pi / 4) * Real.cos v) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            (Real.cos (Real.pi / 4) * Real.sin v) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
            Real.sin (Real.pi / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) by
        funext v; ext k; fin_cases k <;> simp [sphereSurf, p₀]]
      exact ((((Real.hasDerivAt_cos 0).const_mul _).smul_const _).add
        (((Real.hasDerivAt_sin 0).const_mul _).smul_const _)).add (hasDerivAt_const _ _)
    rw [hd.deriv]; ext k; fin_cases k <;> simp
  rw [injective_iff_map_eq_zero]; intro v hv; change fderiv ℝ sphereSurf p₀ v = 0 at hv
  rw [fderiv_eq_partialU_add_partialV, hU, hV] at hv
  have hc : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hv2 := congrArg (fun z : ℝ³ ↦ z 2) hv; have hv1 := congrArg (fun z : ℝ³ ↦ z 1) hv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_one]
    at hv1 hv2; dsimp at hv1 hv2
  ext i; fin_cases i <;> dsimp
  · exact (mul_eq_zero.mp (by linarith : v 0 * Real.cos (Real.pi / 4) = 0)).resolve_right hc
  · exact (mul_eq_zero.mp (by linarith : v 1 * Real.cos (Real.pi / 4) = 0)).resolve_right hc

/-- For the unit sphere parametrization `q ↦ (cos q₀ cos q₁, cos q₀ sin q₁, sin q₀)` with inward
unit normal `ν = -r`, the pointwise focal set `frontalFocalSet r ν` at `(π / 4, 0)` is the
singleton `{(0 : ℝ³)}`. -/
theorem frontalFocalSet_unitHemisphere :
    frontalFocalSet
      (fun q : ℝ² ↦ toLp 2 ![Real.cos (q 0) * Real.cos (q 1),
        Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)])
      (fun q : ℝ² ↦ -toLp 2 ![Real.cos (q 0) * Real.cos (q 1),
        Real.cos (q 0) * Real.sin (q 1), Real.sin (q 0)])
      (toLp 2 ![Real.pi / 4, 0]) = {(0 : ℝ³)} := by
  change frontalFocalSet sphereSurf (fun q ↦ -sphereSurf q) (toLp 2 ![Real.pi / 4, 0]) = {(0 : ℝ³)}
  let p₀ : ℝ² := toLp 2 ![Real.pi / 4, 0]
  have hr_diff := contDiff_sphereSurf.differentiable (by simp) p₀
  have hpar : ∀ t : ℝ, parallelFront sphereSurf (fun q ↦ -sphereSurf q) t =
      fun q ↦ (1 - t) • sphereSurf q := fun t ↦ by funext q; rw [parallelFront_apply]; module
  ext ξ; simp only [mem_frontalFocalSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨t, hξ, hni⟩ ↦ ?_, fun hξ ↦ ?_⟩
  · have ht : t = 1 := by
      by_contra hne; have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hfd_smul : fderiv ℝ (fun q ↦ (1 - t) • sphereSurf q) p₀ =
          (1 - t) • fderiv ℝ sphereSurf p₀ := (hr_diff.hasFDerivAt.const_smul (1 - t)).fderiv
      rw [hpar t, hfd_smul] at hni
      exact hni fun _ _ huv ↦ injective_fderiv_sphereSurf ((smul_right_inj h1t).mp huv)
    rw [hξ, ht, one_smul, add_neg_cancel]
  · refine ⟨1, by rw [hξ, one_smul, add_neg_cancel], ?_⟩
    rw [hpar 1, sub_self]; simp only [zero_smul]; intro hinj
    have h10 := congrArg (fun v : ℝ² ↦ v 0) (@hinj (EuclideanSpace.single 0 1) 0 (by simp))
    simp at h10

/-- For the horizontal coordinate plane `q ↦ (q₀, q₁, 0)` with constant vertical unit normal
`(0, 0, 1)`, the pointwise focal set `frontalFocalSet` at `0 : ℝ²` is empty. -/
theorem frontalFocalSet_horizontalPlane :
    frontalFocalSet (fun q : ℝ² ↦ toLp 2 ![q 0, q 1, 0]) (fun _ : ℝ² ↦ toLp 2 ![0, 0, 1]) 0 =
      ∅ := by
  let L : ℝ² →L[ℝ] ℝ³ := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (EuclideanSpace.single (0 : Fin 3) 1) +
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (EuclideanSpace.single (1 : Fin 3) 1)
  rw [show (fun q : ℝ² ↦ (toLp 2 ![q 0, q 1, 0] : ℝ³)) = fun q ↦ L q by
    funext q; ext k; fin_cases k <;> simp [L]]; ext ξ
  simp only [mem_frontalFocalSet_iff, mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
  intro t _; change Injective (fderiv ℝ (fun q ↦ L q + t • toLp 2 ![0, 0, 1]) 0)
  rw [fderiv_add_const, L.fderiv]; intro u v huv; ext i; fin_cases i
  · simpa [L] using congrArg (fun z : ℝ³ ↦ z 0) huv
  · simpa [L] using congrArg (fun z : ℝ³ ↦ z 1) huv
end Witnesses
end
end WaveFront
