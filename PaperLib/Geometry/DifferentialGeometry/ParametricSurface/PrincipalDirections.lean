module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.ODE.Straightening

/-!
# Principal Curvatures, Umbilicity, and Local Principal Coordinates

This module develops principal curvatures, the discriminant characterization of umbilical points,
and the local existence of principal-direction coordinates around any non-umbilical point of a
smooth immersed parametric surface $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$.

## Main declarations

- `ParametricSurface.principalCurvMin`, `ParametricSurface.principalCurvMax`: principal curvatures
  $\kappa_1 = H - \sqrt{H^2 - K}$ and $\kappa_2 = H + \sqrt{H^2 - K}$ relative to `unitNormal σ p`.
- `ParametricSurface.sq_meanCurvature_sub_gaussCurvature_nonneg`: nonnegativity $H^2 - K \ge 0$ at
  every $C^2$ regular point via the coordinate sum-of-squares identity.
- `ParametricSurface.isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature`,
  `ParametricSurface.not_isUmbilicalAt_iff_discriminant_pos`: characterization of
  `TauCeti.IsUmbilicalAt` in terms of $H^2 - K$.
- `ParametricSurface.exists_principalDirections_chart`: near any non-umbilical regular point of a
  smooth map $\sigma : \mathbb{R}^2 \to \mathbb{R}^3$, there exists an orientation-preserving smooth
  local diffeomorphism $h$ such that `firstFundForm (σ ∘ h)` and `secondFundFormMat (σ ∘ h)` are
  diagonal everywhere on `h.source`.
- Separating witnesses on the hyperbolic saddle and elliptic paraboloid.

## References

* Tito Alexandro Medina Tejeda, *Extendibility and boundedness of invariants on singularities of
  wavefronts*, arXiv:2011.09511 (2020) (source licensed under CC BY 4.0).
-/

public section

open Function Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace ParametricSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Principal curvatures and umbilicity discriminant -/

section PrincipalCurvatures

/-- Smaller principal curvature $\kappa_1 = H - \sqrt{H^2 - K}$ of `σ : ℝ² → ℝ³` at `p`,
relative to `unitNormal σ p`. -/
@[expose] def principalCurvMin (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p - √(meanCurvature σ p ^ 2 - gaussCurvature σ p)

/-- Larger principal curvature $\kappa_2 = H + \sqrt{H^2 - K}$ of `σ : ℝ² → ℝ³` at `p`,
relative to `unitNormal σ p`. -/
@[expose] def principalCurvMax (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  meanCurvature σ p + √(meanCurvature σ p ^ 2 - gaussCurvature σ p)

/-- Defining formula for `ParametricSurface.principalCurvMin`. -/
theorem principalCurvMin_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvMin σ p =
      meanCurvature σ p - √(meanCurvature σ p ^ 2 - gaussCurvature σ p) := rfl

/-- Defining formula for `ParametricSurface.principalCurvMax`. -/
theorem principalCurvMax_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvMax σ p =
      meanCurvature σ p + √(meanCurvature σ p ^ 2 - gaussCurvature σ p) := rfl

@[simp]
theorem principalCurvMin_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) : principalCurvMin σ p = 0 := by
  simp [principalCurvMin_def, meanCurvature_of_normalCross_eq_zero h,
    gaussCurvature_of_normalCross_eq_zero h]

@[simp]
theorem principalCurvMax_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : normalCross σ p = 0) : principalCurvMax σ p = 0 := by
  simp [principalCurvMax_def, meanCurvature_of_normalCross_eq_zero h,
    gaussCurvature_of_normalCross_eq_zero h]

/-- Sum of principal curvatures equals `2 * meanCurvature σ p`. -/
theorem principalCurvMin_add_principalCurvMax (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvMin σ p + principalCurvMax σ p = 2 * meanCurvature σ p := by
  simp only [principalCurvMin_def, principalCurvMax_def]; ring

/-- Order relation `principalCurvMin σ p ≤ principalCurvMax σ p`. -/
theorem principalCurvMin_le_principalCurvMax (σ : ℝ² → ℝ³) (p : ℝ²) :
    principalCurvMin σ p ≤ principalCurvMax σ p := by
  simp only [principalCurvMin_def, principalCurvMax_def]
  have hsq : 0 ≤ √(meanCurvature σ p ^ 2 - gaussCurvature σ p) := Real.sqrt_nonneg _
  linarith

/-- Product of principal curvatures equals `gaussCurvature σ p` whenever `H² - K ≥ 0`. -/
theorem principalCurvMin_mul_principalCurvMax {σ : ℝ² → ℝ³} {p : ℝ²}
    (hdisc : 0 ≤ meanCurvature σ p ^ 2 - gaussCurvature σ p) :
    principalCurvMin σ p * principalCurvMax σ p = gaussCurvature σ p := by
  simp only [principalCurvMin_def, principalCurvMax_def]
  have hsq : √(meanCurvature σ p ^ 2 - gaussCurvature σ p) ^ 2 =
      meanCurvature σ p ^ 2 - gaussCurvature σ p := Real.sq_sqrt hdisc
  linarith

private lemma discriminant_sum_sq_identity (E F G e f g : ℝ) :
    E ^ 2 * ((e * G - 2 * f * F + g * E) ^ 2 - 4 * (E * G - F ^ 2) * (e * g - f ^ 2)) =
      ((g * E - e * G) * E - 2 * (f * E - e * F) * F) ^ 2 +
        4 * (E * G - F ^ 2) * (f * E - e * F) ^ 2 := by
  ring

private lemma firstFundForm_zero_zero_pos {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) : 0 < firstFundForm σ p 0 0 := by
  have hdet := (firstFundForm_det_pos_iff σ p).mpr hnc
  rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1] at hdet
  have h00_nonneg : 0 ≤ firstFundForm σ p 0 0 := by
    rw [firstFundForm_apply, real_inner_self_eq_norm_sq]
    positivity
  rcases eq_or_lt_of_le h00_nonneg with h0 | hpos
  · exfalso
    rw [← h0, zero_mul, zero_sub] at hdet
    nlinarith [sq_nonneg (firstFundForm σ p 0 1)]
  · exact hpos

private lemma firstFundForm_det_pos_entries {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : normalCross σ p ≠ 0) :
    0 < firstFundForm σ p 0 0 * firstFundForm σ p 1 1 - firstFundForm σ p 0 1 ^ 2 := by
  have hdet := (firstFundForm_det_pos_iff σ p).mpr hnc
  rw [Matrix.det_fin_two, (firstFundForm_isSymm σ p).apply 0 1, ← sq] at hdet
  exact hdet

/-- At any `C²` regular point of `σ : ℝ² → ℝ³`, `H(p)² - K(p)` is nonnegative, expressed explicitly
as a nonnegative weighted sum of squares. -/
theorem sq_meanCurvature_sub_gaussCurvature_eq {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    let I := firstFundForm σ p
    let II := secondFundFormMat σ p
    let E := I 0 0
    let F := I 0 1
    let G := I 1 1
    let e := II 0 0
    let f := II 0 1
    let g := II 1 1
    meanCurvature σ p ^ 2 - gaussCurvature σ p =
      (((g * E - e * G) * E - 2 * (f * E - e * F) * F) ^ 2 +
        4 * (E * G - F ^ 2) * (f * E - e * F) ^ 2) /
      (4 * E ^ 2 * (E * G - F ^ 2) ^ 2) := by
  intro I II E F G e f g
  have hIsym' : firstFundForm σ p 1 0 = F := (firstFundForm_isSymm σ p).apply 0 1
  have hIIsym' : secondFundFormMat σ p 1 0 = f := (secondFundFormMat_isSymm hσ).apply 0 1
  have hEpos : 0 < E := firstFundForm_zero_zero_pos hnc
  have hDpos : 0 < E * G - F ^ 2 := firstFundForm_det_pos_entries hnc
  have hH : meanCurvature σ p = (e * G - 2 * f * F + g * E) / (2 * (E * G - F ^ 2)) :=
    meanCurvature_eq_div_symm hσ hnc
  have hK : gaussCurvature σ p = (e * g - f ^ 2) / (E * G - F ^ 2) := by
    rw [gaussCurvature_eq_det_div hnc, Matrix.det_fin_two, Matrix.det_fin_two, hIsym', hIIsym']
    change (e * g - f * f) / (E * G - F * F) = (e * g - f ^ 2) / (E * G - F ^ 2)
    ring
  rw [hH, hK, div_pow, div_sub_div _ _ (by positivity) hDpos.ne',
    div_eq_div_iff (by positivity) (by positivity)]
  have hid := discriminant_sum_sq_identity E F G e f g
  linear_combination 4 * (E * G - F ^ 2) ^ 2 * hid

/-- At any `C²` point of `σ : ℝ² → ℝ³`, `H(p)² - K(p) ≥ 0`. -/
theorem sq_meanCurvature_sub_gaussCurvature_nonneg {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    0 ≤ meanCurvature σ p ^ 2 - gaussCurvature σ p := by
  by_cases hnc : normalCross σ p = 0
  · simp [meanCurvature_of_normalCross_eq_zero hnc, gaussCurvature_of_normalCross_eq_zero hnc]
  · have hDpos : 0 < firstFundForm σ p 0 0 * firstFundForm σ p 1 1 -
        firstFundForm σ p 0 1 ^ 2 := firstFundForm_det_pos_entries hnc
    rw [sq_meanCurvature_sub_gaussCurvature_eq hσ hnc]
    positivity

private lemma isUmbilicalAt_iff_secondFundFormMat_smul {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) :
    TauCeti.IsUmbilicalAt σ p ↔
      normalCross σ p ≠ 0 ∧ ∃ κ : ℝ, secondFundFormMat σ p = κ • firstFundForm σ p := by
  rw [TauCeti.isUmbilicalAt_iff_shapeOperator, injective_fderiv_iff_normalCross_ne_zero]
  refine and_congr_right fun hnc ↦ ⟨fun hS ↦ ?_, fun ⟨κ, hκ⟩ ν ↦ ?_⟩
  · obtain ⟨κ, hκ⟩ := hS (unitNormal σ p)
    refine ⟨κ, ?_⟩
    have hmul := firstFundForm_mul_toMatrix_shapeOperator hσ
      ((injective_fderiv_iff_normalCross_ne_zero σ p).mpr hnc)
    dsimp only at hmul
    rw [hκ, map_smul, LinearMap.toMatrix_id, Matrix.mul_smul, Matrix.mul_one] at hmul
    exact hmul.symm
  · have hmul : firstFundForm σ p * LinearMap.toMatrix
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (TauCeti.shapeOperator σ p (unitNormal σ p)) =
        firstFundForm σ p * (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [firstFundForm_mul_toMatrix_shapeOperator hσ
        ((injective_fderiv_iff_normalCross_ne_zero σ p).mpr hnc), hκ, Matrix.mul_smul,
        Matrix.mul_one]
    have hdet : IsUnit (firstFundForm σ p).det := (isUnit_firstFundForm_det_iff σ p).mpr hnc
    have hm_eq : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (TauCeti.shapeOperator σ p (unitNormal σ p)) = κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hmul' := congrArg ((firstFundForm σ p)⁻¹ * ·) hmul
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet] using hmul'
    have hS0 : TauCeti.shapeOperator σ p (unitNormal σ p) = κ • LinearMap.id := by
      apply (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).injective
      rw [hm_eq, map_smul, LinearMap.toMatrix_id]
    let R := (fderiv ℝ σ p).range
    have hsplit : ν = R.starProjection ν + Rᗮ.starProjection ν :=
      (R.starProjection_add_starProjection_orthogonal ν).symm
    have hRmem : R.starProjection ν ∈ R := by
      rw [Submodule.starProjection_apply]; exact (R.orthogonalProjectionOnto ν).property
    have hRorth : Rᗮ.starProjection ν ∈ Rᗮ := by
      rw [Submodule.starProjection_apply]; exact (Rᗮ.orthogonalProjectionOnto ν).property
    have hN := eq_smul_unitNormal_of_mem_orthogonal hnc hRorth
    refine ⟨inner ℝ (unitNormal σ p) (Rᗮ.starProjection ν) * κ, ?_⟩
    conv_lhs => rw [hsplit]
    rw [TauCeti.shapeOperator_add, TauCeti.shapeOperator_of_mem_range hRmem, zero_add]
    conv_lhs => rw [hN]
    rw [TauCeti.shapeOperator_smul, hS0, smul_smul]

/-- **Umbilicity characterization.** At a `C²` regular point `p`, `σ` is umbilical at `p` if and
only if `meanCurvature σ p ^ 2 = gaussCurvature σ p`. -/
theorem isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    TauCeti.IsUmbilicalAt σ p ↔ meanCurvature σ p ^ 2 = gaussCurvature σ p := by
  rw [isUmbilicalAt_iff_secondFundFormMat_smul hσ, and_iff_right hnc, ← sub_eq_zero,
    sq_meanCurvature_sub_gaussCurvature_eq hσ hnc]
  set I := firstFundForm σ p
  set II := secondFundFormMat σ p
  set E := I 0 0
  set F := I 0 1
  set G := I 1 1
  set e := II 0 0
  set f := II 0 1
  set g := II 1 1
  have hEpos : 0 < E := firstFundForm_zero_zero_pos hnc
  have hIsym : I 1 0 = F := (firstFundForm_isSymm σ p).apply 0 1
  have hIIsym : II 1 0 = f := (secondFundFormMat_isSymm hσ).apply 0 1
  have hDpos : 0 < E * G - F ^ 2 := firstFundForm_det_pos_entries hnc
  have hden0 : 4 * E ^ 2 * (E * G - F ^ 2) ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden0]
  have hsum : ((g * E - e * G) * E - 2 * (f * E - e * F) * F) ^ 2 +
      4 * (E * G - F ^ 2) * (f * E - e * F) ^ 2 = 0 ↔
      f * E - e * F = 0 ∧ g * E - e * G = 0 := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
    have h1sq : 0 ≤ ((g * E - e * G) * E - 2 * (f * E - e * F) * F) ^ 2 := sq_nonneg _
    have h2sq : 0 ≤ 4 * (E * G - F ^ 2) * (f * E - e * F) ^ 2 := by positivity
    have ha : ((g * E - e * G) * E - 2 * (f * E - e * F) * F) ^ 2 = 0 := by linarith
    have hb : 4 * (E * G - F ^ 2) * (f * E - e * F) ^ 2 = 0 := by linarith
    have hfe : f * E - e * F = 0 := by
      rcases mul_eq_zero.mp hb with h4D | hf2
      · linarith
      · exact sq_eq_zero_iff.mp hf2
    have hge_E : (g * E - e * G) * E = 0 := by
      have h0 := sq_eq_zero_iff.mp ha
      rw [hfe, mul_zero, zero_mul, sub_zero] at h0
      exact h0
    exact ⟨hfe, (mul_eq_zero.mp hge_E).resolve_right hEpos.ne'⟩
  rw [hsum]
  refine ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun ⟨hfe, hge⟩ ↦ ⟨e / E, ?_⟩⟩
  · have he : e = κ * E := by simpa [e, E] using congrFun (congrFun hκ 0) 0
    have hf : f = κ * F := by simpa [f, F] using congrFun (congrFun hκ 0) 1
    have hg : g = κ * G := by simpa [g, G] using congrFun (congrFun hκ 1) 1
    constructor <;> [rw [he, hf]; rw [he, hg]] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j
    · change e = (e / E) * E; field_simp [hEpos.ne']
    · change f = (e / E) * F; field_simp [hEpos.ne']; linarith
    · change II 1 0 = (e / E) * I 1 0; rw [hIIsym, hIsym]
      field_simp [hEpos.ne']; linarith
    · change g = (e / E) * G; field_simp [hEpos.ne']; linarith

/-- At a `C²` regular point `p`, `¬ TauCeti.IsUmbilicalAt σ p ↔ 0 < H(p)² - K(p)`. -/
theorem not_isUmbilicalAt_iff_discriminant_pos {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0) :
    ¬ TauCeti.IsUmbilicalAt σ p ↔ 0 < meanCurvature σ p ^ 2 - gaussCurvature σ p := by
  rw [isUmbilicalAt_iff_sq_meanCurvature_eq_gaussCurvature hσ hnc, ← sub_eq_zero]
  exact ⟨fun h ↦ lt_of_le_of_ne (sq_meanCurvature_sub_gaussCurvature_nonneg hσ) (Ne.symm h),
    fun h ↦ h.ne'⟩

end PrincipalCurvatures

/-! ### Smoothness of geometric invariants and principal-direction coordinate charts -/

section PrincipalDirectionCharts

private lemma contDiffAt_paramTangent {σ : ℝ² → ℝ³} {p : ℝ²} {m n : WithTop ℕ∞}
    (hσ : ContDiffAt ℝ n σ p) (hm : m + 1 ≤ n) (i : Fin 2) :
    ContDiffAt ℝ m (fun q ↦ paramTangent σ q i) p :=
  (hσ.fderiv_right hm).clm_apply contDiffAt_const

private lemma contDiffAt_paramSecondDeriv {σ : ℝ² → ℝ³} {p : ℝ²} {m n : WithTop ℕ∞}
    (hσ : ContDiffAt ℝ n σ p) (hm : m + 2 ≤ n) (i j : Fin 2) :
    ContDiffAt ℝ m (fun q ↦ paramSecondDeriv σ q i j) p :=
  ((contDiffAt_paramTangent hσ (m := m + 1)
    (by simpa [add_assoc, one_add_one_eq_two] using hm) j).fderiv_right le_rfl).clm_apply
    contDiffAt_const

private lemma contDiffAt_cross3_comp {f g : ℝ² → ℝ³} {p : ℝ²} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p) :
    ContDiffAt ℝ n (fun q ↦ toLp 2 (ofLp (f q) ⨯₃ ofLp (g q))) p := by
  have hcomp : (fun q ↦ toLp 2 (ofLp (f q) ⨯₃ ofLp (g q))) =
      fun q ↦ (f q 1 * g q 2 - f q 2 * g q 1) • EuclideanSpace.single 0 (1 : ℝ) +
        (f q 2 * g q 0 - f q 0 * g q 2) • EuclideanSpace.single 1 (1 : ℝ) +
        (f q 0 * g q 1 - f q 1 * g q 0) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext q; ext k; fin_cases k <;> simp [cross_apply]
  have hc1 (k : Fin 3) : ContDiffAt ℝ n (fun q ↦ f q k) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff.contDiffAt.comp p hf
  have hc2 (k : Fin 3) : ContDiffAt ℝ n (fun q ↦ g q k) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k).contDiff.contDiffAt.comp p hg
  rw [hcomp]
  exact ((((hc1 1).mul (hc2 2)).sub ((hc1 2).mul (hc2 1))).smul contDiffAt_const).add
    ((((hc1 2).mul (hc2 0)).sub ((hc1 0).mul (hc2 2))).smul contDiffAt_const) |>.add
    ((((hc1 0).mul (hc2 1)).sub ((hc1 1).mul (hc2 0))).smul contDiffAt_const)

private lemma contDiffAt_normalCross {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) : ContDiffAt ℝ ∞ (normalCross σ) p :=
  contDiffAt_cross3_comp (contDiffAt_paramTangent hσ (by simp) 0)
    (contDiffAt_paramTangent hσ (by simp) 1)

private lemma contDiffAt_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0) :
    ContDiffAt ℝ ∞ (unitNormal σ) p := by
  have hnc_c := contDiffAt_normalCross hσ
  have hnorm_sq : ContDiffAt ℝ ∞ (fun q ↦ ‖normalCross σ q‖ ^ 2) p := by
    have heq : (fun q ↦ ‖normalCross σ q‖ ^ 2) =
        fun q ↦ inner ℝ (normalCross σ q) (normalCross σ q) :=
      funext fun q ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]; exact hnc_c.inner ℝ hnc_c
  have hinv : ContDiffAt ℝ ∞ (fun q ↦ (√(‖normalCross σ q‖ ^ 2))⁻¹) p :=
    (hnorm_sq.sqrt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnc)).ne').inv
      (by simp [Real.sqrt_sq (norm_nonneg _), norm_ne_zero_iff.mpr hnc])
  have heq : unitNormal σ = fun q ↦ (√(‖normalCross σ q‖ ^ 2))⁻¹ • normalCross σ q := by
    funext q; simp [unitNormal_def, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]; exact hinv.smul hnc_c

private lemma contDiffAt_firstFundForm_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun q ↦ firstFundForm σ q i j) p :=
  (contDiffAt_paramTangent hσ (by simp) i).inner ℝ (contDiffAt_paramTangent hσ (by simp) j)

private lemma contDiffAt_secondFundFormMat_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun q ↦ secondFundFormMat σ q i j) p :=
  (contDiffAt_paramSecondDeriv hσ (by simp) i j).inner ℝ (contDiffAt_unitNormal hσ hnc)

private lemma contDiffAt_weingartenMatrix_entry {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun q ↦ weingartenMatrix σ q i j) p := by
  have hI (a b : Fin 2) := contDiffAt_firstFundForm_entry hσ a b
  have hII (a b : Fin 2) := contDiffAt_secondFundFormMat_entry hσ hnc a b
  have hD : ContDiffAt ℝ ∞ (fun q ↦ (firstFundForm σ q).det) p := by
    simp_rw [Matrix.det_fin_two]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hD0 : (firstFundForm σ p).det ≠ 0 := ((isUnit_firstFundForm_det_iff σ p).mpr hnc).ne_zero
  have heq : (fun q ↦ weingartenMatrix σ q i j) =
      fun q ↦ -((firstFundForm σ q).det)⁻¹ *
        ((firstFundForm σ q).adjugate * secondFundFormMat σ q) i j := by
    funext q
    change (-(firstFundForm σ q)⁻¹ * secondFundFormMat σ q) i j = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, neg_mul]
  rw [heq]
  have hadj (a b : Fin 2) : ContDiffAt ℝ ∞ (fun q ↦ (firstFundForm σ q).adjugate a b) p := by
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
    · exact hI 1 1
    · exact (hI 0 1).neg
    · exact (hI 1 0).neg
    · exact hI 0 0
  have hmul : ContDiffAt ℝ ∞
      (fun q ↦ ((firstFundForm σ q).adjugate * secondFundFormMat σ q) i j) p := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hadj i 0).mul (hII 0 j)).add ((hadj i 1).mul (hII 1 j))
  exact (hD.inv hD0).neg.mul hmul

private lemma contDiffAt_meanCurvature {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0) :
    ContDiffAt ℝ ∞ (meanCurvature σ) p := by
  have heq : meanCurvature σ =
      fun q ↦ -(1 / 2 : ℝ) * (weingartenMatrix σ q 0 0 + weingartenMatrix σ q 1 1) := by
    funext q; simp [meanCurvature_def, Matrix.trace_fin_two]
  rw [heq]
  exact contDiffAt_const.mul
    ((contDiffAt_weingartenMatrix_entry hσ hnc 0 0).add
      (contDiffAt_weingartenMatrix_entry hσ hnc 1 1))

private lemma contDiffAt_gaussCurvature {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0) :
    ContDiffAt ℝ ∞ (gaussCurvature σ) p := by
  have heq : gaussCurvature σ =
      fun q ↦ weingartenMatrix σ q 0 0 * weingartenMatrix σ q 1 1 -
        weingartenMatrix σ q 0 1 * weingartenMatrix σ q 1 0 := by
    funext q; simp [gaussCurvature_def, Matrix.det_fin_two]
  rw [heq]
  exact ((contDiffAt_weingartenMatrix_entry hσ hnc 0 0).mul
    (contDiffAt_weingartenMatrix_entry hσ hnc 1 1)).sub
    ((contDiffAt_weingartenMatrix_entry hσ hnc 0 1).mul
      (contDiffAt_weingartenMatrix_entry hσ hnc 1 0))

/-- At a `C^∞` non-umbilical regular point `p`, `principalCurvMin σ` is `C^∞` at `p`. -/
theorem _root_.ContDiffAt.principalCurvMin {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0)
    (hnon : ¬ TauCeti.IsUmbilicalAt σ p) :
    ContDiffAt ℝ ∞ (principalCurvMin σ) p := by
  have hpos : (meanCurvature σ p ^ 2 - gaussCurvature σ p) ≠ 0 :=
    ((not_isUmbilicalAt_iff_discriminant_pos (hσ.of_le (by simp)) hnc).mp hnon).ne'
  have hH := contDiffAt_meanCurvature hσ hnc
  have hK := contDiffAt_gaussCurvature hσ hnc
  exact hH.sub (((hH.pow 2).sub hK).sqrt hpos)

/-- At a `C^∞` non-umbilical regular point `p`, `principalCurvMax σ` is `C^∞` at `p`. -/
theorem _root_.ContDiffAt.principalCurvMax {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0)
    (hnon : ¬ TauCeti.IsUmbilicalAt σ p) :
    ContDiffAt ℝ ∞ (principalCurvMax σ) p := by
  have hpos : (meanCurvature σ p ^ 2 - gaussCurvature σ p) ≠ 0 :=
    ((not_isUmbilicalAt_iff_discriminant_pos (hσ.of_le (by simp)) hnc).mp hnon).ne'
  have hH := contDiffAt_meanCurvature hσ hnc
  have hK := contDiffAt_gaussCurvature hσ hnc
  exact hH.add (((hH.pow 2).sub hK).sqrt hpos)

private lemma weingarten_charpoly_det (W : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ) :
    (W + k • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      k ^ 2 + W.trace * k + W.det := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [Matrix.add_apply, Matrix.smul_apply]
  ring

private lemma weingarten_mulVec_adjugate_col {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p)
    (k : ℝ) (hk : k = principalCurvMin σ p ∨ k = principalCurvMax σ p) (i : Fin 2) :
    let W := weingartenMatrix σ p
    let M := W + k • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let v : ℝ² := toLp 2 (M.adjugate.col i)
    W *ᵥ ofLp v = (-k) • ofLp v := by
  intro W M v
  have hdet0 : M.det = 0 := by
    rw [weingarten_charpoly_det]
    have hH : W.trace = -2 * meanCurvature σ p := by
      rw [meanCurvature_def]; ring
    have hK : W.det = gaussCurvature σ p := rfl
    rw [hH, hK]
    have hsq : √(meanCurvature σ p ^ 2 - gaussCurvature σ p) ^ 2 =
        meanCurvature σ p ^ 2 - gaussCurvature σ p :=
      Real.sq_sqrt (sq_meanCurvature_sub_gaussCurvature_nonneg hσ)
    rcases hk with rfl | rfl <;> simp only [principalCurvMin_def, principalCurvMax_def] <;>
      linarith
  have hMmul : M *ᵥ ofLp v = 0 := by
    have hcol : M *ᵥ (M.adjugate.col i) = (M * M.adjugate).col i := by
      ext r; simp [Matrix.mulVec, Matrix.mul_apply, Matrix.col_apply, dotProduct]
    change M *ᵥ (M.adjugate.col i) = 0
    rw [hcol, Matrix.mul_adjugate, hdet0, zero_smul]
    rfl
  have hsum : W *ᵥ ofLp v + k • ofLp v = 0 := by
    rw [← hMmul]
    ext r
    simp [M, Matrix.add_mulVec, Matrix.smul_mulVec]
  exact (eq_neg_of_add_eq_zero_left hsum).trans (neg_smul k _).symm

private lemma adjugate_ne_zero_of_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ≠ 0) :
    ∃ i : Fin 2, toLp 2 (M.adjugate.col i) ≠ (0 : ℝ²) := by
  by_contra h
  push Not at h
  apply hM
  ext r c
  have h0 : (toLp 2 (M.adjugate.col 0) : ℝ²) = 0 := h 0
  have h1 : (toLp 2 (M.adjugate.col 1) : ℝ²) = 0 := h 1
  have ha := congrArg (fun x : ℝ² ↦ x 0) h0
  have hb := congrArg (fun x : ℝ² ↦ x 1) h0
  have hc := congrArg (fun x : ℝ² ↦ x 0) h1
  have hd := congrArg (fun x : ℝ² ↦ x 1) h1
  simp only [PiLp.zero_apply, Matrix.col_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    neg_eq_zero] at ha hb hc hd
  fin_cases r <;> fin_cases c <;> simp [ha, hb, hc, hd]

private lemma symm_dotProduct_mulVec {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (x y : Fin 2 → ℝ) : x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  have h10 : M 1 0 = M 0 1 := hM.apply 0 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
  ring

private lemma weingarten_eigenvector_orthogonal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hσ : ContDiffAt ℝ 2 σ p) (hnc : normalCross σ p ≠ 0)
    {v₁ v₂ : ℝ²} {k₁ k₂ : ℝ} (hne : k₁ ≠ k₂)
    (hv₁ : weingartenMatrix σ p *ᵥ ofLp v₁ = (-k₁) • ofLp v₁)
    (hv₂ : weingartenMatrix σ p *ᵥ ofLp v₂ = (-k₂) • ofLp v₂) :
    ofLp v₁ ⬝ᵥ (firstFundForm σ p *ᵥ ofLp v₂) = 0 ∧
      ofLp v₁ ⬝ᵥ (secondFundFormMat σ p *ᵥ ofLp v₂) = 0 := by
  have hI_symm : (firstFundForm σ p).IsSymm := firstFundForm_isSymm σ p
  have hII_symm : (secondFundFormMat σ p).IsSymm := secondFundFormMat_isSymm hσ
  have hdet : IsUnit (firstFundForm σ p).det := (isUnit_firstFundForm_det_iff σ p).mpr hnc
  have hIW : firstFundForm σ p * weingartenMatrix σ p = -secondFundFormMat σ p := by
    rw [weingartenMatrix_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hII₁ : secondFundFormMat σ p *ᵥ ofLp v₁ = k₁ • (firstFundForm σ p *ᵥ ofLp v₁) := by
    have hmul := congrArg (firstFundForm σ p *ᵥ ·) hv₁
    rw [Matrix.mulVec_mulVec, hIW, Matrix.neg_mulVec, Matrix.mulVec_smul, neg_smul] at hmul
    exact neg_inj.mp hmul
  have hII₂ : secondFundFormMat σ p *ᵥ ofLp v₂ = k₂ • (firstFundForm σ p *ᵥ ofLp v₂) := by
    have hmul := congrArg (firstFundForm σ p *ᵥ ·) hv₂
    rw [Matrix.mulVec_mulVec, hIW, Matrix.neg_mulVec, Matrix.mulVec_smul, neg_smul] at hmul
    exact neg_inj.mp hmul
  have hpair : k₁ * (ofLp v₁ ⬝ᵥ (firstFundForm σ p *ᵥ ofLp v₂)) =
      k₂ * (ofLp v₁ ⬝ᵥ (firstFundForm σ p *ᵥ ofLp v₂)) := by
    have h1 : ofLp v₁ ⬝ᵥ (secondFundFormMat σ p *ᵥ ofLp v₂) =
        (secondFundFormMat σ p *ᵥ ofLp v₁) ⬝ᵥ ofLp v₂ :=
      symm_dotProduct_mulVec hII_symm (ofLp v₁) (ofLp v₂)
    rw [hII₁, hII₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have hcomm : (firstFundForm σ p *ᵥ ofLp v₁) ⬝ᵥ ofLp v₂ =
        ofLp v₁ ⬝ᵥ (firstFundForm σ p *ᵥ ofLp v₂) :=
      (symm_dotProduct_mulVec hI_symm (ofLp v₁) (ofLp v₂)).symm
    rw [hcomm] at h1
    exact h1.symm
  have hI0 : ofLp v₁ ⬝ᵥ (firstFundForm σ p *ᵥ ofLp v₂) = 0 := by
    by_contra h0
    exact hne ((mul_right_cancel₀ h0) hpair)
  refine ⟨hI0, ?_⟩
  rw [hII₂, dotProduct_smul, hI0, smul_zero]

private lemma rotateBasisEquiv (u₀ : ℝ²) (hu₀ : u₀ ≠ 0) :
    ∃ L : ℝ² ≃L[ℝ] ℝ², L u₀ = EuclideanSpace.single 0 1 := by
  let a := u₀ 0
  let b := u₀ 1
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    apply hu₀
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    ext i
    fin_cases i
    · exact ha
    · exact hb
  let r := a ^ 2 + b ^ 2
  let fwd : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun v ↦ toLp 2 ![r⁻¹ * (a * v 0 + b * v 1), r⁻¹ * (-b * v 0 + a * v 1)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let inv : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun v ↦ toLp 2 ![a * v 0 - b * v 1, b * v 0 + a * v 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let e : ℝ² ≃ₗ[ℝ] ℝ² := LinearEquiv.ofLinearMap fwd inv
    (by
      ext v i
      fin_cases i <;> change _ = v.ofLp _ <;> dsimp [fwd, inv, r] <;> field_simp [hab] <;> ring)
    (by
      ext v i
      fin_cases i <;> change _ = v.ofLp _ <;> dsimp [fwd, inv, r] <;> field_simp [hab] <;> ring)
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext i
  fin_cases i
  · change r⁻¹ * (a * a + b * b) = 1
    dsimp [r]; field_simp [hab]
  · change r⁻¹ * (-b * a + a * b) = 0
    ring

private lemma contDiffAt_eigenVecCol {σ : ℝ² → ℝ³} {p : ℝ²} {k : ℝ² → ℝ}
    (hσ : ContDiffAt ℝ ∞ σ p) (hnc : normalCross σ p ≠ 0) (hkc : ContDiffAt ℝ ∞ k p)
    (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun q ↦ toLp 2
      (((weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col i)) p := by
  have hW (a b : Fin 2) := contDiffAt_weingartenMatrix_entry hσ hnc a b
  have hM (a b : Fin 2) : ContDiffAt ℝ ∞
      (fun q ↦ (weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b) p := by
    by_cases hab : a = b
    · subst hab; simpa using (hW a a).add hkc
    · simpa [hab] using hW a b
  have hc0 : ContDiffAt ℝ ∞ (fun q ↦
      ((weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col i 0) p := by
    fin_cases i
    · simpa [Matrix.adjugate_fin_two] using hM 1 1
    · simpa [Matrix.adjugate_fin_two] using (hM 0 1).neg
  have hc1 : ContDiffAt ℝ ∞ (fun q ↦
      ((weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col i 1) p := by
    fin_cases i
    · simpa [Matrix.adjugate_fin_two] using (hM 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hM 0 0
  have heq : (fun q ↦
      toLp 2 (((weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col i)) =
      fun q ↦
        ((weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col i 0 •
          EuclideanSpace.single 0 (1 : ℝ) +
        ((weingartenMatrix σ q + k q • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col i 1 •
          EuclideanSpace.single 1 (1 : ℝ) := by
    funext q; ext r; fin_cases r <;> simp
  rw [heq]
  exact (hc0.smul contDiffAt_const).add (hc1.smul contDiffAt_const)

private lemma coord_eq_of_deriv_eq_one {γ : ℝ → ℝ} {r c : ℝ}
    (hγ0 : γ 0 = c) (hr : 0 < r) (hderiv : ∀ t, |t| < r → HasDerivAt γ 1 t) :
    ∀ t, |t| < r → γ t = c + t := by
  intro t ht
  have hd : ∀ s ∈ Metric.ball (0 : ℝ) r, HasDerivAt (fun x ↦ γ x - (c + x)) 0 s := fun s hs ↦ by
    have hs' : |s| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    simpa using (hderiv s hs').fun_sub ((hasDerivAt_id s).const_add c)
  have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball (0 : ℝ) r)
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hs, (hd s hs).hasFDerivAt.fderiv]
      simp)
    (Metric.mem_ball_self hr) (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
  linarith [hγ0, hconst]

private lemma linearIndependent_fin2_iff {v₁ v₂ : ℝ²} :
    LinearIndependent ℝ ![v₁, v₂] ↔ v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h hdet ↦ ?_, fun hdet c hc ↦ ?_⟩
  · have hv₁ : v₁ ≠ 0 := fun hz ↦ by
      have h10 := h ![1, 0] (by simp [Fin.sum_univ_two, hz]) 0
      norm_num at h10
    by_cases hv10 : v₁ 0 ≠ 0
    · have hcomb : v₂ 0 • v₁ - v₁ 0 • v₂ = 0 := by
        ext k
        fin_cases k
        · change v₂.ofLp 0 * v₁.ofLp 0 - v₁.ofLp 0 * v₂.ofLp 0 = 0; ring
        · change v₂.ofLp 0 * v₁.ofLp 1 - v₁.ofLp 0 * v₂.ofLp 1 = 0
          linear_combination -hdet
      have hc := h ![v₂ 0, -v₁ 0] (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hcomb) 1
      exact hv10 (by linarith [show (-v₁ 0 : ℝ) = 0 from hc])
    · have hv11 : v₁ 1 ≠ 0 := fun h1 ↦ hv₁ (by
        ext k; fin_cases k <;> [exact not_ne_iff.mp hv10; exact h1])
      have hcomb : v₂ 1 • v₁ - v₁ 1 • v₂ = 0 := by
        ext k
        fin_cases k
        · change v₂.ofLp 1 * v₁.ofLp 0 - v₁.ofLp 1 * v₂.ofLp 0 = 0
          linear_combination hdet
        · change v₂.ofLp 1 * v₁.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 1 = 0; ring
      have hc := h ![v₂ 1, -v₁ 1] (by simpa [Fin.sum_univ_two, sub_eq_add_neg] using hcomb) 1
      exact hv11 (by linarith [show (-v₁ 1 : ℝ) = 0 from hc])
  · have hc' : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
    have h0 := congrArg (fun v : ℝ² ↦ v 0) hc'
    have h1 := congrArg (fun v : ℝ² ↦ v 1) hc'
    change c 0 * v₁ 0 + c 1 * v₂ 0 = 0 at h0
    change c 0 * v₁ 1 + c 1 * v₂ 1 = 0 at h1
    have hc0 : c 0 = 0 := by
      have : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * c 0 = 0 := by linear_combination v₂ 1 * h0 - v₂ 0 * h1
      exact (mul_eq_zero.mp this).resolve_left hdet
    have hc1 : c 1 = 0 := by
      have : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) * c 1 = 0 := by linear_combination -v₁ 1 * h0 + v₁ 0 * h1
      exact (mul_eq_zero.mp this).resolve_left hdet
    intro i; fin_cases i <;> assumption

private lemma continuousLinearEquiv_of_det_ne_zero (A : ℝ² →L[ℝ] ℝ²)
    (hdet : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (A : ℝ² →ₗ[ℝ] ℝ²)).det ≠ 0) :
    ∃ e : ℝ² ≃L[ℝ] ℝ², (e : ℝ² →L[ℝ] ℝ²) = A := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hker : LinearMap.ker (A : ℝ² →ₗ[ℝ] ℝ²) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hmv : (LinearMap.toMatrix b b (A : ℝ² →ₗ[ℝ] ℝ²)).mulVec (b.repr v) = 0 := by
      have hAv : A v = 0 := hv
      rw [LinearMap.toMatrix_mulVec_repr]; change ⇑(b.repr (A v)) = 0; simp [hAv]
    have hrepr : ⇑(b.repr v) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
    have hrepr' : b.repr v = 0 := Finsupp.ext fun i ↦ congrFun hrepr i
    exact b.repr.injective (by simpa using hrepr')
  have hrange : LinearMap.range (A : ℝ² →ₗ[ℝ] ℝ²) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  exact ⟨ContinuousLinearEquiv.ofBijective A hker hrange, rfl⟩

private lemma linearIndependent_of_firstFundForm_orth {σ : ℝ² → ℝ³} {r : ℝ²}
    (hnc : normalCross σ r ≠ 0) {v₁ v₂ : ℝ²} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (horth : ofLp v₁ ⬝ᵥ (firstFundForm σ r *ᵥ ofLp v₂) = 0) :
    LinearIndependent ℝ ![v₁, v₂] := by
  have hinj : Injective (fderiv ℝ σ r) := (injective_fderiv_iff_normalCross_ne_zero σ r).mpr hnc
  have hpos (w : ℝ²) (hw : w ≠ 0) : 0 < ofLp w ⬝ᵥ (firstFundForm σ r *ᵥ ofLp w) := by
    rw [← inner_fderiv_eq_dotProduct_firstFundForm_mulVec, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hw (hinj (h0.trans (map_zero _).symm)))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c 0 • v₁ + c 1 • v₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hof : ofLp (c 0 • v₁ + c 1 • v₂) = c 0 • ofLp v₁ + c 1 • ofLp v₂ := rfl
  have hz : ofLp (0 : ℝ²) = 0 := rfl
  have h1 : ofLp v₁ ⬝ᵥ (firstFundForm σ r *ᵥ ofLp (c 0 • v₁ + c 1 • v₂)) = 0 := by
    rw [hc', hz, Matrix.mulVec_zero, dotProduct_zero]
  rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, horth, smul_zero, add_zero, smul_eq_mul] at h1
  have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_right (hpos v₁ hv₁).ne'
  have h2 : ofLp v₂ ⬝ᵥ (firstFundForm σ r *ᵥ ofLp (c 0 • v₁ + c 1 • v₂)) = 0 := by
    rw [hc', hz, Matrix.mulVec_zero, dotProduct_zero]
  have horth' : ofLp v₂ ⬝ᵥ (firstFundForm σ r *ᵥ ofLp v₁) = 0 := by
    rw [symm_dotProduct_mulVec (firstFundForm_isSymm σ r), dotProduct_comm]
    exact horth
  rw [hof, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, horth', smul_zero, zero_add, smul_eq_mul] at h2
  have hc1 : c 1 = 0 := (mul_eq_zero.mp h2).resolve_right (hpos v₂ hv₂).ne'
  intro i; fin_cases i <;> assumption

private lemma principal_eigenvectors_on_open {σ : ℝ² → ℝ³} {V : Set ℝ²} {q : ℝ²}
    (hV : IsOpen V) (hqV : q ∈ V) (hσ : ContDiffOn ℝ ∞ σ V)
    (hncq : normalCross σ q ≠ 0) (hnon : ¬ TauCeti.IsUmbilicalAt σ q) :
    ∃ U₀ : Set ℝ², IsOpen U₀ ∧ q ∈ U₀ ∧ U₀ ⊆ V ∧
      ∃ X₁ X₂ : ℝ² → ℝ², ContDiffOn ℝ ∞ X₁ U₀ ∧ ContDiffOn ℝ ∞ X₂ U₀ ∧
        ∀ r ∈ U₀, normalCross σ r ≠ 0 ∧ X₁ r ≠ 0 ∧ X₂ r ≠ 0 ∧
          ofLp (X₁ r) ⬝ᵥ (firstFundForm σ r *ᵥ ofLp (X₂ r)) = 0 ∧
          ofLp (X₁ r) ⬝ᵥ (secondFundFormMat σ r *ᵥ ofLp (X₂ r)) = 0 ∧
          LinearIndependent ℝ ![X₁ r, X₂ r] := by
  have hσq : ContDiffAt ℝ ∞ σ q := hσ.contDiffAt (hV.mem_nhds hqV)
  have hdisc_q : 0 < meanCurvature σ q ^ 2 - gaussCurvature σ q :=
    (not_isUmbilicalAt_iff_discriminant_pos (hσq.of_le (by simp)) hncq).mp hnon
  have hne_eig_1 :
      weingartenMatrix σ q + principalCurvMin σ q • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have htr := congrArg Matrix.trace h0
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_zero, smul_eq_mul, Nat.cast_ofNat] at htr
    have hH : (weingartenMatrix σ q).trace = -2 * meanCurvature σ q := by
      rw [meanCurvature_def]; ring
    rw [hH, principalCurvMin_def] at htr
    have hsq : 0 < √(meanCurvature σ q ^ 2 - gaussCurvature σ q) := Real.sqrt_pos.mpr hdisc_q
    linarith
  have hne_eig_2 :
      weingartenMatrix σ q + principalCurvMax σ q • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have htr := congrArg Matrix.trace h0
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_zero, smul_eq_mul, Nat.cast_ofNat] at htr
    have hH : (weingartenMatrix σ q).trace = -2 * meanCurvature σ q := by
      rw [meanCurvature_def]; ring
    rw [hH, principalCurvMax_def] at htr
    have hsq : 0 < √(meanCurvature σ q ^ 2 - gaussCurvature σ q) := Real.sqrt_pos.mpr hdisc_q
    linarith
  obtain ⟨i₁, hi₁⟩ := adjugate_ne_zero_of_ne_zero hne_eig_1
  obtain ⟨i₂, hi₂⟩ := adjugate_ne_zero_of_ne_zero hne_eig_2
  let X₁ : ℝ² → ℝ² := fun r ↦ toLp 2
    (((weingartenMatrix σ r + principalCurvMin σ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col
      i₁)
  let X₂ : ℝ² → ℝ² := fun r ↦ toLp 2
    (((weingartenMatrix σ r + principalCurvMax σ r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).adjugate).col
      i₂)
  have hX₁c_q : ContDiffAt ℝ ∞ X₁ q :=
    contDiffAt_eigenVecCol hσq hncq (hσq.principalCurvMin hncq hnon) i₁
  have hX₂c_q : ContDiffAt ℝ ∞ X₂ q :=
    contDiffAt_eigenVecCol hσq hncq (hσq.principalCurvMax hncq hnon) i₂
  have hnc_ev : ∀ᶠ r in 𝓝 q, normalCross σ r ≠ 0 :=
    (contDiffAt_normalCross hσq).continuousAt.eventually_ne hncq
  have hdisc_ev : ∀ᶠ r in 𝓝 q, 0 < meanCurvature σ r ^ 2 - gaussCurvature σ r :=
    (((contDiffAt_meanCurvature hσq hncq).pow 2).sub
      (contDiffAt_gaussCurvature hσq hncq)).continuousAt.eventually (lt_mem_nhds hdisc_q)
  have hX₁_ev : ∀ᶠ r in 𝓝 q, X₁ r ≠ 0 := hX₁c_q.continuousAt.eventually_ne hi₁
  have hX₂_ev : ∀ᶠ r in 𝓝 q, X₂ r ≠ 0 := hX₂c_q.continuousAt.eventually_ne hi₂
  have hall_ev : ∀ᶠ r in 𝓝 q, r ∈ V ∧ normalCross σ r ≠ 0 ∧
      0 < meanCurvature σ r ^ 2 - gaussCurvature σ r ∧ X₁ r ≠ 0 ∧ X₂ r ≠ 0 :=
    (Filter.eventually_mem_set.mpr (hV.mem_nhds hqV)).and
      (hnc_ev.and (hdisc_ev.and (hX₁_ev.and hX₂_ev)))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hqU₀⟩ := mem_nhds_iff.mp hall_ev
  refine ⟨U₀, hU₀_open, hqU₀, fun r hr ↦ (hU₀_sub hr).1, X₁, X₂, ?_, ?_, fun r hr ↦ ?_⟩
  · intro r hr
    obtain ⟨hrV, hrnc, hrdisc, _, _⟩ := hU₀_sub hr
    have hσr : ContDiffAt ℝ ∞ σ r := hσ.contDiffAt (hV.mem_nhds hrV)
    have hrnon : ¬ TauCeti.IsUmbilicalAt σ r :=
      (not_isUmbilicalAt_iff_discriminant_pos (hσr.of_le (by simp)) hrnc).mpr hrdisc
    exact (contDiffAt_eigenVecCol hσr hrnc (hσr.principalCurvMin hrnc hrnon) i₁).contDiffWithinAt
  · intro r hr
    obtain ⟨hrV, hrnc, hrdisc, _, _⟩ := hU₀_sub hr
    have hσr : ContDiffAt ℝ ∞ σ r := hσ.contDiffAt (hV.mem_nhds hrV)
    have hrnon : ¬ TauCeti.IsUmbilicalAt σ r :=
      (not_isUmbilicalAt_iff_discriminant_pos (hσr.of_le (by simp)) hrnc).mpr hrdisc
    exact (contDiffAt_eigenVecCol hσr hrnc (hσr.principalCurvMax hrnc hrnon) i₂).contDiffWithinAt
  · obtain ⟨hrV, hrnc, hrdisc, hrX₁, hrX₂⟩ := hU₀_sub hr
    have hσr2 : ContDiffAt ℝ 2 σ r := (hσ.contDiffAt (hV.mem_nhds hrV)).of_le (by simp)
    have hne12 : principalCurvMin σ r ≠ principalCurvMax σ r := by
      simp only [principalCurvMin_def, principalCurvMax_def]
      have hsq : 0 < √(meanCurvature σ r ^ 2 - gaussCurvature σ r) := Real.sqrt_pos.mpr hrdisc
      linarith
    have hv₁ := weingarten_mulVec_adjugate_col hσr2 (principalCurvMin σ r) (Or.inl rfl) i₁
    have hv₂ := weingarten_mulVec_adjugate_col hσr2 (principalCurvMax σ r) (Or.inr rfl) i₂
    obtain ⟨hI0, hII0⟩ := weingarten_eigenvector_orthogonal hσr2 hrnc hne12 hv₁ hv₂
    exact ⟨hrnc, hrX₁, hrX₂, hI0, hII0,
      linearIndependent_of_firstFundForm_orth hrnc hrX₁ hrX₂ hI0⟩

private lemma straighten_first_principal {X₁ : ℝ² → ℝ²} {U₀ : Set ℝ²} {q : ℝ²}
    (hU₀ : IsOpen U₀) (hq : q ∈ U₀) (hX₁c : ContDiffOn ℝ ∞ X₁ U₀) (hX₁q : X₁ q ≠ 0) :
    ∃ θ : OpenPartialHomeomorph ℝ² ℝ²,
      q ∈ θ.source ∧ θ.source ⊆ U₀ ∧
      ContDiffOn ℝ ∞ θ θ.source ∧ ContDiffOn ℝ ∞ θ.symm θ.target ∧
      (∀ y ∈ θ.source, fderiv ℝ θ y (X₁ y) = EuclideanSpace.single 0 1) := by
  obtain ⟨φ, hqφ, hφ_cd, hφs_cd, hφ_eq⟩ :=
    TauCeti.exists_openPartialHomeomorph_fderiv_eq_const (n := (⊤ : ℕ∞)) le_top
      (by exact_mod_cast hX₁c) (hU₀.mem_nhds hq) hX₁q
  obtain ⟨L, hL⟩ := rotateBasisEquiv (X₁ q) hX₁q
  let φ₁ := φ.restrOpen U₀ hU₀
  let θ := φ₁.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hθ_src : θ.source = φ₁.source := by
    ext y; simp [θ]
  have hqθ : q ∈ θ.source := by
    rw [hθ_src]
    exact ⟨hqφ, hq⟩
  have hθ_sub : θ.source ⊆ U₀ := fun y hy ↦ by
    rw [hθ_src] at hy
    exact hy.2
  have hθ_cd : ContDiffOn ℝ ∞ θ θ.source := by
    intro y hy
    have hyφ : y ∈ φ.source := (by rw [hθ_src] at hy; exact hy.1)
    have hφ_at : ContDiffAt ℝ ∞ φ y := by exact_mod_cast hφ_cd y hyφ
    have heq : (θ : ℝ² → ℝ²) = L ∘ φ := by funext z; rfl
    rw [heq]
    exact ((L.contDiff (n := (∞ : WithTop ℕ∞))).contDiffAt.comp y hφ_at).contDiffWithinAt
  have hθs_cd : ContDiffOn ℝ ∞ θ.symm θ.target := by
    intro z hz
    have hz' : L.symm z ∈ φ₁.target := by simpa [θ] using hz
    have hzφ : L.symm z ∈ φ.target :=
      (φ.toPartialEquiv.restr_target U₀ ▸ hz').1
    have hφs_at : ContDiffAt ℝ ∞ φ.symm (L.symm z) := by exact_mod_cast hφs_cd (L.symm z) hzφ
    have heq : (θ.symm : ℝ² → ℝ²) = φ.symm ∘ L.symm := by funext w; rfl
    rw [heq]
    exact (hφs_at.comp z L.symm.contDiff.contDiffAt).contDiffWithinAt
  have hθ_deriv : ∀ y ∈ θ.source, fderiv ℝ θ y (X₁ y) = EuclideanSpace.single 0 1 := by
    intro y hy
    have hyφ : y ∈ φ.source := (by rw [hθ_src] at hy; exact hy.1)
    have hφ_at : ContDiffAt ℝ ∞ φ y := by exact_mod_cast hφ_cd y hyφ
    have hφd : DifferentiableAt ℝ φ y := hφ_at.differentiableAt (by simp)
    have heq : (θ : ℝ² → ℝ²) = L ∘ φ := by funext z; rfl
    rw [heq, fderiv_comp y L.differentiableAt hφd, ContinuousLinearMap.comp_apply,
      L.fderiv, ContinuousLinearEquiv.coe_coe, hφ_eq y hyφ, hL]
  exact ⟨θ, hqθ, hθ_sub, hθ_cd, hθs_cd, hθ_deriv⟩

private lemma second_principal_flow_chart {θ : OpenPartialHomeomorph ℝ² ℝ²}
    {X₁ X₂ : ℝ² → ℝ²} {q : ℝ²} (hqθ : q ∈ θ.source)
    (hθ_cd : ContDiffOn ℝ ∞ θ θ.source) (hθs_cd : ContDiffOn ℝ ∞ θ.symm θ.target)
    (hX₂_cd : ContDiffOn ℝ ∞ X₂ θ.source)
    (hX₁_deriv : ∀ y ∈ θ.source, fderiv ℝ θ y (X₁ y) = EuclideanSpace.single 0 1)
    (hli : ∀ y ∈ θ.source, LinearIndependent ℝ ![X₁ y, X₂ y]) :
    ∃ (Ψ₀ : OpenPartialHomeomorph ℝ² ℝ²) (Z₂ : ℝ² → ℝ²),
      0 ∈ Ψ₀.source ∧ Ψ₀ 0 = θ q ∧ Ψ₀.target ⊆ θ.target ∧
      ContDiffOn ℝ ∞ Ψ₀ Ψ₀.source ∧ ContDiffOn ℝ ∞ Ψ₀.symm Ψ₀.target ∧
      (∀ x ∈ θ.target, Z₂ x 1 = 1 ∧
        ∃ c : ℝ, c ≠ 0 ∧ fderiv ℝ θ.symm x (Z₂ x) = c • X₂ (θ.symm x)) ∧
      (∀ r ∈ Ψ₀.source, fderiv ℝ Ψ₀ r (EuclideanSpace.single 0 1) 1 = 0 ∧
        fderiv ℝ Ψ₀ r (EuclideanSpace.single 1 1) = Z₂ (Ψ₀ r)) := by
  let e₀ : ℝ² := EuclideanSpace.single 0 1
  let e₁ : ℝ² := EuclideanSpace.single 1 1
  let x₀ := θ q
  have hx₀ : x₀ ∈ θ.target := θ.map_source hqθ
  let Y₂ : ℝ² → ℝ² := fun x ↦ fderiv ℝ θ (θ.symm x) (X₂ (θ.symm x))
  have hY₂_cd : ContDiffOn ℝ ∞ Y₂ θ.target := by
    intro x hx
    have hxs : θ.symm x ∈ θ.source := θ.map_target hx
    have hθs_at : ContDiffAt ℝ ∞ θ.symm x := hθs_cd.contDiffAt (θ.open_target.mem_nhds hx)
    have hθ_at : ContDiffAt ℝ ∞ θ (θ.symm x) := hθ_cd.contDiffAt (θ.open_source.mem_nhds hxs)
    have hX₂_at : ContDiffAt ℝ ∞ X₂ (θ.symm x) := hX₂_cd.contDiffAt (θ.open_source.mem_nhds hxs)
    have hdf : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ θ (θ.symm w)) x :=
      (hθ_at.fderiv_right (m := ∞) (by simp)).comp x hθs_at
    exact (hdf.clm_apply (hX₂_at.comp x hθs_at)).contDiffWithinAt
  have hY₂_1_ne : ∀ x ∈ θ.target, Y₂ x 1 ≠ 0 := by
    intro x hx
    have hxs : θ.symm x ∈ θ.source := θ.map_target hx
    have hθd : DifferentiableAt ℝ θ (θ.symm x) :=
      (hθ_cd.contDiffAt (θ.open_source.mem_nhds hxs)).differentiableAt (by simp)
    have hθsd : DifferentiableAt ℝ θ.symm x :=
      (hθs_cd.contDiffAt (θ.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hlinj : Injective (fderiv ℝ θ (θ.symm x)) := by
      have hev : θ.symm ∘ θ =ᶠ[𝓝 (θ.symm x)] id :=
        Filter.eventually_of_mem (θ.open_source.mem_nhds hxs) fun y hy ↦ θ.left_inv hy
      have hθsd' : HasFDerivAt θ.symm (fderiv ℝ θ.symm x) (θ (θ.symm x)) := by
        rw [θ.right_inv hx]; exact hθsd.hasFDerivAt
      have hcomp := (hθsd'.comp (θ.symm x) hθd.hasFDerivAt).congr_of_eventuallyEq hev.symm
      have hid := hcomp.unique (hasFDerivAt_id (θ.symm x))
      exact Function.LeftInverse.injective fun v ↦ by
        have hv := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L v) hid
        simpa using hv
    have hli_img : LinearIndependent ℝ ![e₀, Y₂ x] := by
      have himg : ![e₀, Y₂ x] = (fderiv ℝ θ (θ.symm x) : ℝ² →ₗ[ℝ] ℝ²) ∘
          ![X₁ (θ.symm x), X₂ (θ.symm x)] := by
        ext i k; fin_cases i
        · simp [hX₁_deriv _ hxs, e₀]
        · rfl
      rw [himg]
      exact (hli _ hxs).map' _ (LinearMap.ker_eq_bot.mpr hlinj)
    rw [linearIndependent_fin2_iff] at hli_img
    simpa [e₀] using hli_img
  let Z₂ : ℝ² → ℝ² := fun x ↦ (Y₂ x 1)⁻¹ • Y₂ x
  have hZ₂_cd : ContDiffOn ℝ ∞ Z₂ θ.target := by
    intro x hx
    have hP1 : ContDiffAt ℝ ∞ (fun z : ℝ² ↦ Y₂ z 1) x :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.comp x
        (hY₂_cd.contDiffAt (θ.open_target.mem_nhds hx))
    exact ((hP1.inv (hY₂_1_ne x hx)).smul
      (hY₂_cd.contDiffAt (θ.open_target.mem_nhds hx))).contDiffWithinAt
  obtain ⟨g₂, K, hg₂_cd, hg₂K, hg₂_ev⟩ :=
    hZ₂_cd.exists_lipschitzWith_contDiff_eventuallyEq_of_finiteDimensional (n := (⊤ : ℕ∞))
      (θ.open_target.mem_nhds hx₀)
  obtain ⟨S, hS_sub, hS_open, hx₀S⟩ :=
    mem_nhds_iff.mp ((Filter.eventually_mem_set.mpr (θ.open_target.mem_nhds hx₀)).and hg₂_ev)
  let G : ℝ² → ℝ → ℝ² := ODE.globalSolution g₂ hg₂K
  have hG_cd : ContDiff ℝ ∞ (fun p : ℝ² × ℝ ↦ G p.1 p.2) := by
    exact_mod_cast ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) g₂ hg₂K (by exact_mod_cast hg₂_cd)
  let F : ℝ × ℝ → ℝ² := fun ut ↦ G (x₀ + ut.1 • e₀) ut.2
  have hF_cont : ContinuousAt F (0, 0) :=
    (hG_cd.continuous.comp ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
      continuous_snd)).continuousAt
  have hF0 : F (0, 0) = x₀ := by simp [F, G, ODE.globalSolution_zero]
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    Metric.mem_nhds_iff.mp (hF_cont.preimage_mem_nhds (hF0 ▸ hS_open.mem_nhds hx₀S))
  let δ := η / 2
  have hδ_pos : 0 < δ := half_pos hη_pos
  have hball_S : ∀ u t : ℝ, |u| < δ → |t| < δ → G (x₀ + u • e₀) t ∈ S := by
    intro u t hu ht
    exact hη_sub (show (u, t) ∈ Metric.ball (0, 0) η by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        max_lt_iff]
      exact ⟨hu.trans (half_lt_self hη_pos), ht.trans (half_lt_self hη_pos)⟩)
  let B : Set ℝ² := {r : ℝ² | |r 0| < δ ∧ |r 1| < δ}
  have hB_open : IsOpen B := by
    have hB_eq : B =
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) ⁻¹' Metric.ball (0 : ℝ) δ ∩
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) ⁻¹' Metric.ball (0 : ℝ) δ := by
      ext r; simp [B, Metric.mem_ball]
    rw [hB_eq]
    exact (Metric.isOpen_ball.preimage
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous).inter
      (Metric.isOpen_ball.preimage
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous)
  have h0B : (0 : ℝ²) ∈ B := by simp [B, hδ_pos]
  let T : ℝ² → ℝ² := fun r ↦ G (x₀ + r 0 • e₀) (r 1)
  have hT_cd : ContDiff ℝ ∞ T :=
    hG_cd.comp ((contDiff_const.add
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.smul
        contDiff_const)).prodMk
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff)
  have hT_S : ∀ r ∈ B, T r ∈ S := fun r hr ↦ hball_S (r 0) (r 1) hr.1 hr.2
  have hT_coord1 : ∀ r ∈ B, T r 1 = x₀ 1 + r 1 := by
    intro r hr
    refine coord_eq_of_deriv_eq_one (γ := fun t ↦ G (x₀ + r 0 • e₀) t 1)
      (r := δ) (c := x₀ 1) ?_ hδ_pos (fun t ht ↦ ?_) (r 1) hr.2
    · simp [G, ODE.globalSolution_zero, e₀]
    · have hGt := ODE.hasDerivAt_globalSolution g₂ hg₂K (x₀ + r 0 • e₀) t
      have hg_eq : g₂ (G (x₀ + r 0 • e₀) t) = Z₂ (G (x₀ + r 0 • e₀) t) :=
        (hS_sub (hball_S (r 0) t hr.1 ht)).2
      have hZ1 : Z₂ (G (x₀ + r 0 • e₀) t) 1 = 1 := by
        simp [Z₂, inv_mul_cancel₀ (hY₂_1_ne _ (hS_sub (hball_S (r 0) t hr.1 ht)).1)]
      have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt
        t hGt
      have hval : (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1)
          (g₂ (ODE.globalSolution g₂ hg₂K (x₀ + r 0 • e₀) t)) = 1 := by
        change g₂ (G (x₀ + r 0 • e₀) t) 1 = 1
        rw [hg_eq, hZ1]
      rwa [hval] at hproj
  have hT_e0_0 : fderiv ℝ T 0 e₀ = e₀ := by
    let φ₀ : ℝ → ℝ² := fun u ↦ u • e₀
    have hφ₀ : HasFDerivAt φ₀ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const e₀
    have hline1 : HasFDerivAt (T ∘ φ₀)
        ((fderiv ℝ T 0).comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀))
        0 := by
      have hT0 : HasFDerivAt T (fderiv ℝ T 0) (φ₀ 0) := by
        simpa [φ₀] using (hT_cd.differentiable (by simp) 0).hasFDerivAt
      exact hT0.comp 0 hφ₀
    have heq : (T ∘ φ₀) = fun u ↦ x₀ + u • e₀ := by
      funext u; simp [φ₀, T, G, ODE.globalSolution_zero, e₀]
    have hline2 : HasFDerivAt (fun u : ℝ ↦ x₀ + u • e₀)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀) 0 :=
      hφ₀.const_add x₀
    rw [heq] at hline1
    have hfd := hline1.unique hline2
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ² ↦ L 1) hfd
  have hT_e1 : ∀ r ∈ B, fderiv ℝ T r e₁ = Z₂ (T r) := by
    intro r hr
    let φ₁ : ℝ → ℝ² := fun t ↦ r + (t - r 1) • e₁
    have hφ₁ : HasFDerivAt φ₁
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₁) (r 1) := by
      simpa [φ₁] using
        (((hasFDerivAt_id (r 1)).sub_const (r 1)).smul_const e₁).const_add r
    have hline1 : HasFDerivAt (T ∘ φ₁)
        ((fderiv ℝ T r).comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₁))
        (r 1) := by
      have hTr : HasFDerivAt T (fderiv ℝ T r) (φ₁ (r 1)) := by
        simpa [φ₁, sub_self] using (hT_cd.differentiable (by simp) r).hasFDerivAt
      exact hTr.comp (r 1) hφ₁
    have heq : (T ∘ φ₁) = fun t ↦ G (x₀ + r 0 • e₀) t := by
      funext t; simp [φ₁, T, e₁]
    have hGt := (ODE.hasDerivAt_globalSolution g₂ hg₂K (x₀ + r 0 • e₀) (r 1)).hasFDerivAt
    have hg_eq : g₂ (G (x₀ + r 0 • e₀) (r 1)) = Z₂ (T r) :=
      (hS_sub (hT_S r hr)).2
    rw [heq] at hline1
    have hfd := hline1.unique hGt
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ² ↦ L 1) hfd
    simpa [G, hg_eq] using h1
  have hdet0 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ T 0 : ℝ² →ₗ[ℝ] ℝ²)).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have he0_eq : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = e₀ := rfl
    have he1_eq : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = e₁ := rfl
    have h00 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ T 0 : ℝ² →ₗ[ℝ] ℝ²)) 0 0 = 1 := by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, he0_eq, hT_e0_0, e₀]
    have h10 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ T 0 : ℝ² →ₗ[ℝ] ℝ²)) 1 0 = 0 := by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, he0_eq, hT_e0_0, e₀]
    have h11 : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ T 0 : ℝ² →ₗ[ℝ] ℝ²)) 1 1 = 1 := by
      have hT0 : T 0 = x₀ := by simp [T, G, ODE.globalSolution_zero]
      have hZ1 : Z₂ x₀ 1 = 1 := by
        simp [Z₂, inv_mul_cancel₀ (hY₂_1_ne x₀ hx₀)]
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, he1_eq, hT_e1 0 h0B, hT0,
        hZ1]
    rw [h00, h10, h11]; norm_num
  obtain ⟨eT, heT⟩ := continuousLinearEquiv_of_det_ne_zero (fderiv ℝ T 0) hdet0
  obtain ⟨Ψ₀, hΨ₀_coe, h0Ψ₀, hΨ₀_B, hΨ₀s_cd⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hT_cd.contDiffOn hB_open h0B (by simp) heT
  refine ⟨Ψ₀, Z₂, h0Ψ₀, ?_, ?_, by rw [hΨ₀_coe]; exact hT_cd.contDiffOn.mono (subset_univ _),
    hΨ₀s_cd, fun x hx ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hΨ₀_coe]; simp [T, G, ODE.globalSolution_zero, x₀]
  · intro x hx
    have hxs : Ψ₀.symm x ∈ Ψ₀.source := Ψ₀.map_target hx
    rw [← Ψ₀.right_inv hx, hΨ₀_coe]
    exact (hS_sub (hT_S _ (hΨ₀_B hxs))).1
  · refine ⟨by simp [Z₂, inv_mul_cancel₀ (hY₂_1_ne x hx)], (Y₂ x 1)⁻¹,
      inv_ne_zero (hY₂_1_ne x hx), ?_⟩
    have hxs : θ.symm x ∈ θ.source := θ.map_target hx
    have hθd : DifferentiableAt ℝ θ (θ.symm x) :=
      (hθ_cd.contDiffAt (θ.open_source.mem_nhds hxs)).differentiableAt (by simp)
    have hθsd : DifferentiableAt ℝ θ.symm x :=
      (hθs_cd.contDiffAt (θ.open_target.mem_nhds hx)).differentiableAt (by simp)
    have hev : θ.symm ∘ θ =ᶠ[𝓝 (θ.symm x)] id :=
      Filter.eventually_of_mem (θ.open_source.mem_nhds hxs) fun y hy ↦ θ.left_inv hy
    have hθsd' : HasFDerivAt θ.symm (fderiv ℝ θ.symm x) (θ (θ.symm x)) := by
      rw [θ.right_inv hx]; exact hθsd.hasFDerivAt
    have hcomp := (hθsd'.comp (θ.symm x) hθd.hasFDerivAt).congr_of_eventuallyEq hev.symm
    have hid := hcomp.unique (hasFDerivAt_id (θ.symm x))
    have hinv_Y₂ : fderiv ℝ θ.symm x (Y₂ x) = X₂ (θ.symm x) := by
      have hv := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L (X₂ (θ.symm x))) hid
      simpa [Y₂] using hv
    change fderiv ℝ θ.symm x ((Y₂ x 1)⁻¹ • Y₂ x) = _
    rw [map_smul, hinv_Y₂]
  · have hrB : r ∈ B := hΨ₀_B hr
    have hevΨ : (Ψ₀ : ℝ² → ℝ²) =ᶠ[𝓝 r] T :=
      Filter.eventually_of_mem (Ψ₀.open_source.mem_nhds hr) fun w _ ↦ congrFun hΨ₀_coe w
    rw [hevΨ.fderiv_eq]
    refine ⟨?_, ?_⟩
    · have hev : (fun z : ℝ² ↦ T z 1) =ᶠ[𝓝 r] fun z : ℝ² ↦ x₀ 1 + z 1 :=
        Filter.eventually_of_mem (hB_open.mem_nhds hrB) fun z hz ↦ hT_coord1 z hz
      have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp r
        (hT_cd.differentiable (by simp) r).hasFDerivAt
      have hlin : HasFDerivAt (fun z : ℝ² ↦ x₀ 1 + z 1)
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1) r :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.const_add (x₀ 1)
      have hfd := (hproj.congr_of_eventuallyEq hev.symm).unique hlin
      have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L e₀) hfd
      simpa [e₀] using hval
    · change fderiv ℝ T r e₁ = Z₂ (Ψ₀ r)
      rw [hΨ₀_coe]
      exact hT_e1 r hrB

private lemma negFstFun_continuous :
    Continuous (fun p : ℝ² ↦ (toLp 2 ![-p 0, p 1] : ℝ²)) := by
  have heq : (fun p : ℝ² ↦ (toLp 2 ![-p 0, p 1] : ℝ²)) =
      fun p ↦ (-p 0) • EuclideanSpace.single 0 (1 : ℝ) +
        p 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    funext p; ext i; fin_cases i <;> simp
  rw [heq]
  exact (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous.neg).smul
    continuous_const).add
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous.smul continuous_const)

private def negFstEquiv : ℝ² ≃L[ℝ] ℝ² where
  toFun p := toLp 2 ![-p 0, p 1]
  invFun p := toLp 2 ![-p 0, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  map_add' p q := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp
  continuous_toFun := negFstFun_continuous
  continuous_invFun := negFstFun_continuous

private lemma mul_transpose_mul_entry01 (J M : Matrix (Fin 2) (Fin 2) ℝ) :
    (Jᵀ * M * J) 0 1 = J.col 0 ⬝ᵥ (M *ᵥ J.col 1) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
    Fin.sum_univ_two]
  ring

private lemma weingartenMatrix_off_diag_zero_of_diag {σ : ℝ² → ℝ³} {z : ℝ²}
    (hI01 : firstFundForm σ z 0 1 = 0) (hI10 : firstFundForm σ z 1 0 = 0)
    (hII01 : secondFundFormMat σ z 0 1 = 0) (hII10 : secondFundFormMat σ z 1 0 = 0) :
    weingartenMatrix σ z 0 1 = 0 ∧ weingartenMatrix σ z 1 0 = 0 := by
  have hinv : ((firstFundForm σ z)⁻¹) 0 1 = 0 ∧ ((firstFundForm σ z)⁻¹) 1 0 = 0 := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hI01, hI10, neg_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  rw [weingartenMatrix_def, Matrix.neg_mul]
  constructor
  · simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, hinv.1, hII01, mul_zero,
      zero_mul, add_zero, neg_zero]
  · simp only [Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, hinv.2, hII10, mul_zero,
      zero_mul, add_zero, neg_zero]

/-- **Existence of principal-direction local coordinates.** Let `σ : ℝ² → ℝ³` be $C^\infty$ on an
open set `V`, regular at `q ∈ V`, and not umbilical at `q`. Then there exists an
orientation-preserving $C^\infty$ local diffeomorphism `h : OpenPartialHomeomorph ℝ² ℝ²` with
`q ∈ h.target`, `h.target ⊆ V`, and `normalCross (σ ∘ h) z ≠ 0`, such that the first and second
fundamental forms (and Weingarten matrix) of `σ ∘ h` are diagonal throughout `h.source`. -/
theorem exists_principalDirections_chart {σ : ℝ² → ℝ³} {V : Set ℝ²} {q : ℝ²}
    (hV : IsOpen V) (hqV : q ∈ V) (hσ : ContDiffOn ℝ ∞ σ V)
    (hinj : Injective (fderiv ℝ σ q)) (hnon : ¬ TauCeti.IsUmbilicalAt σ q) :
    ∃ h : OpenPartialHomeomorph ℝ² ℝ²,
      q ∈ h.target ∧ h.target ⊆ V ∧
      ContDiffOn ℝ ∞ h h.source ∧ ContDiffOn ℝ ∞ h.symm h.target ∧
      (∀ z ∈ h.source, 0 < (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ h z)).det) ∧
      (∀ z ∈ h.source, normalCross (σ ∘ h) z ≠ 0) ∧
      (∀ z ∈ h.source, firstFundForm (σ ∘ h) z 0 1 = 0 ∧
        secondFundFormMat (σ ∘ h) z 0 1 = 0 ∧
        weingartenMatrix (σ ∘ h) z 0 1 = 0 ∧
        weingartenMatrix (σ ∘ h) z 1 0 = 0) := by
  have hncq : normalCross σ q ≠ 0 := (injective_fderiv_iff_normalCross_ne_zero σ q).mp hinj
  obtain ⟨U₀, hU₀_open, hqU₀, hU₀_sub, X₁, X₂, hX₁_cd, hX₂_cd, hX_prop⟩ :=
    principal_eigenvectors_on_open hV hqV hσ hncq hnon
  obtain ⟨θ, hqθ, hθ_sub, hθ_cd, hθs_cd, hθ_deriv⟩ :=
    straighten_first_principal hU₀_open hqU₀ hX₁_cd (hX_prop q hqU₀).2.1
  have hX₂_cd_θ : ContDiffOn ℝ ∞ X₂ θ.source := hX₂_cd.mono hθ_sub
  have hli_θ : ∀ y ∈ θ.source, LinearIndependent ℝ ![X₁ y, X₂ y] :=
    fun y hy ↦ (hX_prop y (hθ_sub hy)).2.2.2.2.2
  obtain ⟨Ψ₀, Z₂, h0Ψ₀, hΨ₀0, hΨ₀_tgt, hΨ₀_cd, hΨ₀s_cd, hZ₂_prop, hΨ₀_deriv⟩ :=
    second_principal_flow_chart hqθ hθ_cd hθs_cd hX₂_cd_θ hθ_deriv hli_θ
  let h₀ := Ψ₀.trans θ.symm
  have h0h₀ : (0 : ℝ²) ∈ h₀.source := by
    simp [h₀, h0Ψ₀, hΨ₀0, θ.map_source hqθ]
  have hh₀0 : h₀ 0 = q := by simp [h₀, hΨ₀0, θ.left_inv hqθ]
  have hh₀_cd : ContDiffOn ℝ ∞ h₀ h₀.source := fun z hz ↦
    ((hθs_cd.contDiffAt (θ.open_target.mem_nhds (hΨ₀_tgt (Ψ₀.map_source hz.1)))).comp z
      (hΨ₀_cd.contDiffAt (Ψ₀.open_source.mem_nhds hz.1))).contDiffWithinAt
  have hh₀s_cd : ContDiffOn ℝ ∞ h₀.symm h₀.target := fun y hy ↦ by
    have hy' : y ∈ θ.source ∧ θ y ∈ Ψ₀.target := by simpa [h₀] using hy
    exact ((hΨ₀s_cd.contDiffAt (Ψ₀.open_target.mem_nhds hy'.2)).comp y
      (hθ_cd.contDiffAt (θ.open_source.mem_nhds hy'.1))).contDiffWithinAt
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet_h₀_0 : (LinearMap.toMatrix b b (fderiv ℝ h₀ 0)).det ≠ 0 := by
    have h0d : DifferentiableAt ℝ h₀ 0 :=
      (hh₀_cd.contDiffAt (h₀.open_source.mem_nhds h0h₀)).differentiableAt (by simp)
    have hqd : DifferentiableAt ℝ h₀.symm q :=
      (hh₀s_cd.contDiffAt (h₀.open_target.mem_nhds (hh₀0 ▸ h₀.map_source h0h₀))).differentiableAt
        (by simp)
    have hev : h₀.symm ∘ h₀ =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (h₀.open_source.mem_nhds h0h₀) fun z hz ↦ h₀.left_inv hz
    have hqd' : HasFDerivAt h₀.symm (fderiv ℝ h₀.symm q) (h₀ 0) := by
      rw [hh₀0]; exact hqd.hasFDerivAt
    have hcomp := (hqd'.comp 0 h0d.hasFDerivAt).congr_of_eventuallyEq hev.symm
    have hid := hcomp.unique (hasFDerivAt_id 0)
    have hmat := congrArg (LinearMap.det : (ℝ² →ₗ[ℝ] ℝ²) → ℝ)
      (congrArg ContinuousLinearMap.toLinearMap hid)
    rw [show ((fderiv ℝ h₀.symm q ∘L fderiv ℝ h₀ 0 : ℝ² →L[ℝ] ℝ²) : ℝ² →ₗ[ℝ] ℝ²) =
        (fderiv ℝ h₀.symm q : ℝ² →ₗ[ℝ] ℝ²).comp (fderiv ℝ h₀ 0 : ℝ² →ₗ[ℝ] ℝ²) from rfl,
      LinearMap.det_comp, show ((ContinuousLinearMap.id ℝ ℝ² : ℝ² →L[ℝ] ℝ²) : ℝ² →ₗ[ℝ] ℝ²) =
        LinearMap.id from rfl, LinearMap.det_id] at hmat
    intro hd0
    have hl0 : LinearMap.det (fderiv ℝ h₀ 0 : ℝ² →ₗ[ℝ] ℝ²) = 0 := by
      rwa [← LinearMap.det_toMatrix b]
    rw [hl0, mul_zero] at hmat; exact zero_ne_one hmat
  let χ : OpenPartialHomeomorph ℝ² ℝ² :=
    if 0 < (LinearMap.toMatrix b b (fderiv ℝ h₀ 0)).det then OpenPartialHomeomorph.refl ℝ²
    else negFstEquiv.toHomeomorph.toOpenPartialHomeomorph
  have hχ_0 : χ 0 = 0 := by dsimp [χ]; split_ifs <;> simp [negFstEquiv]
  have hχ_src : ∀ z : ℝ², z ∈ χ.source := fun z ↦ by dsimp [χ]; split_ifs <;> simp
  have hχ_det : ∀ z : ℝ², (LinearMap.toMatrix b b (fderiv ℝ χ z)).det =
      if 0 < (LinearMap.toMatrix b b (fderiv ℝ h₀ 0)).det then 1 else -1 := fun z ↦ by
    dsimp [χ]; split_ifs
    · simp
    · have hf : fderiv ℝ (fun p : ℝ² ↦ (negFstEquiv p : ℝ²)) z =
          (negFstEquiv : ℝ² →L[ℝ] ℝ²) := negFstEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
      change (LinearMap.toMatrix b b
        ((fderiv ℝ (negFstEquiv : ℝ² → ℝ²) z) : ℝ² →ₗ[ℝ] ℝ²)).det = -1
      rw [hf, Matrix.det_fin_two]
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, negFstEquiv]
  let h₁ := χ.trans h₀
  have h0h₁ : (0 : ℝ²) ∈ h₁.source := by simp [h₁, hχ_src 0, hχ_0, h0h₀]
  have hh₁0 : h₁ 0 = q := by simp [h₁, hχ_0, hh₀0]
  have hχ_cd : ContDiff ℝ ∞ χ := by
    dsimp [χ]; split_ifs
    · exact contDiff_id
    · exact negFstEquiv.toContinuousLinearMap.contDiff
  have hχs_cd : ContDiff ℝ ∞ χ.symm := by
    dsimp [χ]; split_ifs
    · exact contDiff_id
    · exact negFstEquiv.symm.toContinuousLinearMap.contDiff
  have hh₁_cd : ContDiffOn ℝ ∞ h₁ h₁.source := fun z hz ↦
    ((hh₀_cd.contDiffAt (h₀.open_source.mem_nhds hz.2)).comp z hχ_cd.contDiffAt).contDiffWithinAt
  have hh₁s_cd : ContDiffOn ℝ ∞ h₁.symm h₁.target := fun y hy ↦ by
    have hy' : y ∈ h₀.target ∧ h₀.symm y ∈ χ.target := by simpa [h₁] using hy
    exact (hχs_cd.contDiffAt.comp y
      (hh₀s_cd.contDiffAt (h₀.open_target.mem_nhds hy'.1))).contDiffWithinAt
  have hdet_h₁_pos0 : 0 < (LinearMap.toMatrix b b (fderiv ℝ h₁ 0)).det := by
    have heq : (h₁ : ℝ² → ℝ²) = h₀ ∘ χ := rfl
    have h0d : DifferentiableAt ℝ h₀ 0 :=
      (hh₀_cd.contDiffAt (h₀.open_source.mem_nhds h0h₀)).differentiableAt (by simp)
    rw [heq, fderiv_comp 0 (by rw [hχ_0]; exact h0d) (hχ_cd.differentiable (by simp) 0),
      show ((fderiv ℝ h₀ (χ 0) ∘L fderiv ℝ χ 0 : ℝ² →L[ℝ] ℝ²) : ℝ² →ₗ[ℝ] ℝ²) =
        (fderiv ℝ h₀ (χ 0) : ℝ² →ₗ[ℝ] ℝ²).comp (fderiv ℝ χ 0 : ℝ² →ₗ[ℝ] ℝ²) from rfl,
      LinearMap.toMatrix_comp b b b, Matrix.det_mul, hχ_det 0, hχ_0]
    split_ifs with hpos
    · simpa using hpos
    · have hneg : (LinearMap.toMatrix b b (fderiv ℝ h₀ 0)).det < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hdet_h₀_0
      linarith
  have hdet_cont : ContinuousAt (fun z ↦ (LinearMap.toMatrix b b (fderiv ℝ h₁ z)).det) 0 := by
    have hf1 : ContinuousAt (fderiv ℝ h₁) 0 :=
      ((hh₁_cd.contDiffAt (h₁.open_source.mem_nhds h0h₁)).fderiv_right (m := 1)
        (by simp)).continuousAt
    have hmat : ∀ i j : Fin 2, ContinuousAt
        (fun z ↦ LinearMap.toMatrix b b (fderiv ℝ h₁ z) i j) 0 := fun i j ↦ by
      have heq : (fun z ↦ LinearMap.toMatrix b b (fderiv ℝ h₁ z) i j) =
          fun z ↦ (fderiv ℝ h₁ z (EuclideanSpace.single j 1)) i := by
        funext z
        simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [heq]
      exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).continuous.continuousAt.comp
        (hf1.clm_apply continuousAt_const)
    simp_rw [Matrix.det_fin_two]
    exact ((hmat 0 0).mul (hmat 1 1)).sub ((hmat 0 1).mul (hmat 1 0))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (h₁.open_source.mem_nhds h0h₁) (hdet_cont.eventually (lt_mem_nhds hdet_h₁_pos0)))
  have hdet_pos_ball : ∀ z ∈ Metric.ball (0 : ℝ²) ε,
      0 < (LinearMap.toMatrix b b (fderiv ℝ h₁ z)).det := fun z hz ↦ (hε_sub hz).2
  let h := h₁.restrOpen (Metric.ball (0 : ℝ²) ε) Metric.isOpen_ball
  have h0h : (0 : ℝ²) ∈ h.source := ⟨h0h₁, Metric.mem_ball_self hε_pos⟩
  have hh0 : h 0 = q := hh₁0
  have hh_sub_tgt : h.target ⊆ U₀ := fun y hy ↦ by
    have hys : h.symm y ∈ h.source := h.map_target hy
    have heq : y = θ.symm (Ψ₀ (χ (h.symm y))) := by simpa [h, h₁, h₀] using (h.right_inv hy).symm
    rw [heq]
    have hχz : χ (h.symm y) ∈ h₀.source := hys.1.2
    have hxθ : Ψ₀ (χ (h.symm y)) ∈ θ.target := hΨ₀_tgt (Ψ₀.map_source hχz.1)
    exact hθ_sub (θ.map_target hxθ)
  refine ⟨h, hh0 ▸ h.map_source h0h, fun y hy ↦ hU₀_sub (hh_sub_tgt hy), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z hz ↦ (hh₁_cd.contDiffAt (h₁.open_source.mem_nhds hz.1)).contDiffWithinAt
  · exact fun y hy ↦ (hh₁s_cd.contDiffAt (h₁.open_target.mem_nhds hy.1)).contDiffWithinAt
  · intro z hz
    have heq : (h : ℝ² → ℝ²) =ᶠ[𝓝 z] h₁ := Filter.Eventually.of_forall fun _ ↦ rfl
    rw [heq.fderiv_eq]
    exact hdet_pos_ball z hz.2
  · intro z hz
    have hzd : DifferentiableAt ℝ h z :=
      (hh₁_cd.contDiffAt (h₁.open_source.mem_nhds hz.1)).differentiableAt (by simp)
    have hyt : h z ∈ h.target := h.map_source hz
    have hyU : h z ∈ U₀ := hh_sub_tgt hyt
    have hσd : DifferentiableAt ℝ σ (h z) :=
      (hσ.contDiffAt (hV.mem_nhds (hU₀_sub hyU))).differentiableAt (by simp)
    rw [normalCross_comp (σ := σ) (φ := h) hσd hzd]
    have hdetz : 0 < (LinearMap.toMatrix b b (fderiv ℝ h z)).det := by
      have heq : (h : ℝ² → ℝ²) =ᶠ[𝓝 z] h₁ := Filter.Eventually.of_forall fun _ ↦ rfl
      rw [heq.fderiv_eq]
      exact hdet_pos_ball z hz.2
    exact smul_ne_zero hdetz.ne' (hX_prop (h z) hyU).1
  · intro z hz
    let z₀ := χ z
    have hz₀ : z₀ ∈ h₀.source := hz.1.2
    have hΨ_src : z₀ ∈ Ψ₀.source := hz₀.1
    let x := Ψ₀ z₀
    have hx_tgt : x ∈ θ.target := hΨ₀_tgt (Ψ₀.map_source hΨ_src)
    let y := h z
    have hy_src : y ∈ θ.source := θ.map_target hx_tgt
    have hy_eq : y = θ.symm x := rfl
    have hσd : DifferentiableAt ℝ σ (h z) :=
      (hσ.contDiffAt (hV.mem_nhds (hU₀_sub (hθ_sub hy_src)))).differentiableAt (by simp)
    have hσ2 : ContDiffAt ℝ 2 σ (h z) :=
      (hσ.contDiffAt (hV.mem_nhds (hU₀_sub (hθ_sub hy_src)))).of_le (by simp)
    have hzd : DifferentiableAt ℝ h z :=
      (hh₁_cd.contDiffAt (h₁.open_source.mem_nhds hz.1)).differentiableAt (by simp)
    have hz2 : ContDiffAt ℝ 2 h z :=
      (hh₁_cd.contDiffAt (h₁.open_source.mem_nhds hz.1)).of_le (by simp)
    have hθsd : DifferentiableAt ℝ θ.symm x :=
      (hθs_cd.contDiffAt (θ.open_target.mem_nhds hx_tgt)).differentiableAt (by simp)
    have hθd : DifferentiableAt ℝ θ y :=
      (hθ_cd.contDiffAt (θ.open_source.mem_nhds hy_src)).differentiableAt (by simp)
    have hΨd : DifferentiableAt ℝ Ψ₀ z₀ :=
      (hΨ₀_cd.contDiffAt (Ψ₀.open_source.mem_nhds hΨ_src)).differentiableAt (by simp)
    have hθ_inv_e0 : fderiv ℝ θ.symm x (EuclideanSpace.single 0 1) = X₁ y := by
      have hev : θ.symm ∘ θ =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (θ.open_source.mem_nhds hy_src) fun w hw ↦ θ.left_inv hw
      have hθsd' : HasFDerivAt θ.symm (fderiv ℝ θ.symm x) (θ y) := by
        have hx' : θ y = x := by rw [hy_eq, θ.right_inv hx_tgt]
        rw [hx']; exact hθsd.hasFDerivAt
      have hcomp := (hθsd'.comp y hθd.hasFDerivAt).congr_of_eventuallyEq hev.symm
      have hid := hcomp.unique (hasFDerivAt_id y)
      have hv := congrArg (fun L : ℝ² →L[ℝ] ℝ² ↦ L (X₁ y)) hid
      simpa [hθ_deriv y hy_src] using hv
    have hh₀_fd : fderiv ℝ h₀ z₀ = (fderiv ℝ θ.symm x).comp (fderiv ℝ Ψ₀ z₀) := by
      change fderiv ℝ (θ.symm ∘ Ψ₀) z₀ = (fderiv ℝ θ.symm x).comp (fderiv ℝ Ψ₀ z₀)
      exact fderiv_comp z₀ hθsd hΨd
    have hχ_fd_e0 : ∃ s : ℝ, fderiv ℝ χ z (EuclideanSpace.single 0 1) =
        s • EuclideanSpace.single 0 1 := by
      dsimp [χ]; split_ifs
      · exact ⟨1, by simp⟩
      · refine ⟨-1, ?_⟩
        have hf : fderiv ℝ (fun p : ℝ² ↦ (negFstEquiv p : ℝ²)) z =
            (negFstEquiv : ℝ² →L[ℝ] ℝ²) := negFstEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
        change fderiv ℝ (negFstEquiv : ℝ² → ℝ²) z (EuclideanSpace.single 0 1) = _
        rw [hf]
        ext i; fin_cases i <;> simp [negFstEquiv]
    have hχ_fd_e1 : fderiv ℝ χ z (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
      dsimp [χ]; split_ifs
      · simp
      · have hf : fderiv ℝ (fun p : ℝ² ↦ (negFstEquiv p : ℝ²)) z =
            (negFstEquiv : ℝ² →L[ℝ] ℝ²) := negFstEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
        change fderiv ℝ (negFstEquiv : ℝ² → ℝ²) z (EuclideanSpace.single 1 1) = _
        rw [hf]
        ext i; fin_cases i <;> simp [negFstEquiv]
    have hh_fd : fderiv ℝ h z = (fderiv ℝ h₀ z₀).comp (fderiv ℝ χ z) := by
      change fderiv ℝ (h₀ ∘ χ) z = (fderiv ℝ h₀ z₀).comp (fderiv ℝ χ z)
      have hh₀d : DifferentiableAt ℝ h₀ z₀ :=
        (hh₀_cd.contDiffAt (h₀.open_source.mem_nhds hz₀)).differentiableAt (by simp)
      exact fderiv_comp z hh₀d (hχ_cd.differentiable (by simp) z)
    obtain ⟨s, hs⟩ := hχ_fd_e0
    have hΨ_e0_vec : fderiv ℝ Ψ₀ z₀ (EuclideanSpace.single 0 1) =
        (fderiv ℝ Ψ₀ z₀ (EuclideanSpace.single 0 1) 0) • EuclideanSpace.single 0 1 := by
      ext i; fin_cases i
      · simp
      · simp [(hΨ₀_deriv z₀ hΨ_src).1]
    have hcol0 : ∃ a₀ : ℝ, fderiv ℝ h z (EuclideanSpace.single 0 1) = a₀ • X₁ y := by
      refine ⟨s * fderiv ℝ Ψ₀ z₀ (EuclideanSpace.single 0 1) 0, ?_⟩
      rw [hh_fd, ContinuousLinearMap.comp_apply, hs, map_smul, hh₀_fd,
        ContinuousLinearMap.comp_apply, hΨ_e0_vec, map_smul, hθ_inv_e0, smul_smul]
      simp
    have hcol1 : ∃ a₁ : ℝ, fderiv ℝ h z (EuclideanSpace.single 1 1) = a₁ • X₂ y := by
      obtain ⟨_, c, _, hc⟩ := hZ₂_prop x hx_tgt
      refine ⟨c, ?_⟩
      rw [hh_fd, ContinuousLinearMap.comp_apply, hχ_fd_e1, hh₀_fd,
        ContinuousLinearMap.comp_apply, (hΨ₀_deriv z₀ hΨ_src).2]
      exact hc
    obtain ⟨a₀, ha₀⟩ := hcol0
    obtain ⟨a₁, ha₁⟩ := hcol1
    let J := LinearMap.toMatrix b b (fderiv ℝ h z)
    have hJc0 : J.col 0 = a₀ • ofLp (X₁ y) := by
      ext i
      simp [J, b, Matrix.col_apply, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, ha₀]
    have hJc1 : J.col 1 = a₁ • ofLp (X₂ y) := by
      ext i
      simp [J, b, Matrix.col_apply, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, ha₁]
    have hI_orth : ofLp (X₁ y) ⬝ᵥ (firstFundForm σ y *ᵥ ofLp (X₂ y)) = 0 :=
      (hX_prop y (hθ_sub hy_src)).2.2.2.1
    have hII_orth : ofLp (X₁ y) ⬝ᵥ (secondFundFormMat σ y *ᵥ ofLp (X₂ y)) = 0 :=
      (hX_prop y (hθ_sub hy_src)).2.2.2.2.1
    have hI01 : firstFundForm (σ ∘ h) z 0 1 = 0 := by
      have hcomp : firstFundForm (σ ∘ h) z = Jᵀ * firstFundForm σ y * J := by
        simpa [J, b, y] using firstFundForm_comp (σ := σ) (φ := h) hσd hzd
      rw [hcomp, mul_transpose_mul_entry01, hJc0, hJc1,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hI_orth, smul_zero, smul_zero]
    have hdetz : 0 < J.det := by
      have heq : (h : ℝ² → ℝ²) =ᶠ[𝓝 z] h₁ := Filter.Eventually.of_forall fun _ ↦ rfl
      rw [show J = LinearMap.toMatrix b b (fderiv ℝ h z) from rfl, heq.fderiv_eq]
      exact hdet_pos_ball z hz.2
    have hII01 : secondFundFormMat (σ ∘ h) z 0 1 = 0 := by
      have hcomp : secondFundFormMat (σ ∘ h) z = Jᵀ * secondFundFormMat σ y * J := by
        simpa [J, b, y] using secondFundFormMat_comp_of_det_pos (σ := σ) (φ := h) hσ2 hz2 hdetz
      rw [hcomp, mul_transpose_mul_entry01, hJc0, hJc1,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hII_orth, smul_zero, smul_zero]
    have hI10 : firstFundForm (σ ∘ h) z 1 0 = 0 := by
      rw [(firstFundForm_isSymm (σ ∘ h) z).apply 0 1, hI01]
    have hII10 : secondFundFormMat (σ ∘ h) z 1 0 = 0 := by
      have hcomp2 : ContDiffAt ℝ 2 (σ ∘ h) z := hσ2.comp z hz2
      rw [(secondFundFormMat_isSymm hcomp2).apply 0 1, hII01]
    exact ⟨hI01, hII01, weingartenMatrix_off_diag_zero_of_diag hI01 hI10 hII01 hII10⟩

end PrincipalDirectionCharts

/-! ### Separating witnesses on the hyperbolic saddle and elliptic paraboloid -/

section Witnesses

private def paraboloidMap : ℝ² → ℝ³ :=
  fun p ↦ toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]

private lemma paraboloid_fderiv_coords (q : ℝ²) :
    let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
    let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
    fderiv ℝ paraboloidMap q =
      P0.smulRight (EuclideanSpace.single 0 1) + P1.smulRight (EuclideanSpace.single 1 1) +
        ((q 0 • P0 + q 1 • P1).smulRight (EuclideanSpace.single 2 1)) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : paraboloidMap =
      fun p ↦ P0 p • e0 + P1 p • e1 + ((P0 p * P0 p + P1 p * P1 p) / 2) • e2 := by
    funext p; ext k; fin_cases k <;> simp [paraboloidMap, P0, P1, e0, e1, e2, sq]
  have hq0 : HasFDerivAt (fun p ↦ P0 p * P0 p) ((2 * q 0) • P0) q := by
    convert (P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q)) using 1; ext v; simp [P0]; ring
  have hq1 : HasFDerivAt (fun p ↦ P1 p * P1 p) ((2 * q 1) • P1) q := by
    convert (P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q)) using 1; ext v; simp [P1]; ring
  have hz : HasFDerivAt (fun p ↦ (P0 p * P0 p + P1 p * P1 p) / 2) (q 0 • P0 + q 1 • P1) q := by
    convert ((hq0.fun_add hq1).mul_const (1 / 2 : ℝ)) using 1
    · funext p; ring
    · ext v; simp; ring
  rw [hfun, (((P0.hasFDerivAt (x := q) |>.smul_const e0).fun_add
    (P1.hasFDerivAt (x := q) |>.smul_const e1)).fun_add (hz.smul_const e2)).fderiv]

private lemma paramTangent_paraboloidMap (q : ℝ²) (i : Fin 2) :
    paramTangent paraboloidMap q i =
      if i = 0 then EuclideanSpace.single 0 1 + q 0 • EuclideanSpace.single 2 1
      else EuclideanSpace.single 1 1 + q 1 • EuclideanSpace.single 2 1 := by
  rw [paramTangent_def, paraboloid_fderiv_coords]
  fin_cases i <;> ext k <;> simp

private lemma normalCross_paraboloidMap_zero :
    normalCross paraboloidMap 0 = EuclideanSpace.single 2 1 := by
  rw [normalCross_def, paramTangent_paraboloidMap, paramTangent_paraboloidMap]
  ext k; fin_cases k <;> simp [cross_apply]

private lemma firstFundForm_paraboloidMap_zero :
    firstFundForm paraboloidMap 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [firstFundForm_apply, paramTangent_paraboloidMap, EuclideanSpace.inner_single_left,
      EuclideanSpace.single]

private lemma secondFundFormMat_paraboloidMap_zero :
    secondFundFormMat paraboloidMap 0 = 1 := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hsd (i j : Fin 2) : paramSecondDeriv paraboloidMap 0 i j = if i = j then e2 else 0 := by
    rw [paramSecondDeriv_def]
    fin_cases j
    · have hfun : (fun q ↦ paramTangent paraboloidMap q 0) = fun q ↦ e0 + P0 q • e2 := by
        funext q; simp [paramTangent_paraboloidMap, e0, e2, P0]
      have hd : HasFDerivAt (fun q ↦ e0 + P0 q • e2) (P0.smulRight e2) 0 := by
        simpa using (hasFDerivAt_const e0 0).fun_add (P0.hasFDerivAt.smul_const e2)
      change (fderiv ℝ (fun q ↦ paramTangent paraboloidMap q 0) 0) (EuclideanSpace.single i 1) = _
      rw [hfun, hd.fderiv]; fin_cases i <;> simp [P0, e2]
    · have hfun : (fun q ↦ paramTangent paraboloidMap q 1) = fun q ↦ e1 + P1 q • e2 := by
        funext q; simp [paramTangent_paraboloidMap, e1, e2, P1]
      have hd : HasFDerivAt (fun q ↦ e1 + P1 q • e2) (P1.smulRight e2) 0 := by
        simpa using (hasFDerivAt_const e1 0).fun_add (P1.hasFDerivAt.smul_const e2)
      change (fderiv ℝ (fun q ↦ paramTangent paraboloidMap q 1) 0) (EuclideanSpace.single i 1) = _
      rw [hfun, hd.fderiv]; fin_cases i <;> simp [P1, e2]
  have hun : unitNormal paraboloidMap 0 = e2 := by
    rw [unitNormal_def, normalCross_paraboloidMap_zero]; simp [e2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [secondFundFormMat_apply, hsd, hun, e2]

/-- **Saddle principal curvatures witness.** At `0`, the hyperbolic paraboloid
`p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` has principal curvatures `-2` and `2`. -/
theorem principalCurvMin_saddle_zero :
    principalCurvMin (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = -2 := by
  rw [principalCurvMin_def, meanCurvature_saddle_zero, gaussCurvature_saddle_zero]
  rw [show √(0 ^ 2 - -4 : ℝ) = 2 by
    rw [show (0 ^ 2 - -4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- At `0`, the hyperbolic paraboloid `p ↦ (p 0, p 1, (p 0)^2 - (p 1)^2)` has larger principal
curvature `2`. -/
theorem principalCurvMax_saddle_zero :
    principalCurvMax (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, p 0 ^ 2 - p 1 ^ 2]) 0 = 2 := by
  rw [principalCurvMax_def, meanCurvature_saddle_zero, gaussCurvature_saddle_zero]
  rw [show √(0 ^ 2 - -4 : ℝ) = 2 by
    rw [show (0 ^ 2 - -4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- **Elliptic paraboloid umbilical witness.** At `0`, `p ↦ (p 0, p 1, ((p 0)^2 + (p 1)^2) / 2)`
has mean curvature `1`, Gaussian curvature `1`, and coinciding principal curvatures `κ₁ = κ₂ = 1`,
reflecting umbilicity. -/
theorem principalCurv_paraboloid_zero :
    meanCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]) 0 = 1 ∧
    gaussCurvature (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]) 0 = 1 ∧
    principalCurvMin (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]) 0 = 1 ∧
    principalCurvMax (fun p : ℝ² ↦ toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2) / 2]) 0 = 1 := by
  change meanCurvature paraboloidMap 0 = 1 ∧ gaussCurvature paraboloidMap 0 = 1 ∧
    principalCurvMin paraboloidMap 0 = 1 ∧ principalCurvMax paraboloidMap 0 = 1
  have hW : weingartenMatrix paraboloidMap 0 = -1 := by
    rw [weingartenMatrix_def, firstFundForm_paraboloidMap_zero,
      secondFundFormMat_paraboloidMap_zero,
      Matrix.inv_eq_left_inv (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      Matrix.neg_mul, Matrix.one_mul]
  have hH : meanCurvature paraboloidMap 0 = 1 := by
    rw [meanCurvature_def, hW, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hK : gaussCurvature paraboloidMap 0 = 1 := by
    rw [gaussCurvature_def, hW, Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num
  refine ⟨hH, hK, ?_, ?_⟩
  · rw [principalCurvMin_def, hH, hK]; norm_num
  · rw [principalCurvMax_def, hH, hK]; norm_num

end Witnesses

end ParametricSurface

end
