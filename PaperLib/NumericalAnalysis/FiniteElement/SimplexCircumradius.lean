module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexW2Inf
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Euclidean.Angle.Sphere
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simplicial Circumradius, Dihedral-Angle Geometry, and Sharp Anisotropic $W^{1,\infty}$ Bounds

Building on `PaperLib.NumericalAnalysis.FiniteElement.SimplexW2Inf`, this module establishes
sharp circumradius and dihedral-sine $W^{1,\infty}$ error estimates for nodal $P^1$ Lagrange
interpolation of $W^{2,\infty}$ functions on planar triangles and three-dimensional tetrahedra,
together with an explicit obtuse isosceles cap sharpness witness under standard Lean axioms:

1. **Planar triangle circumradius $W^{1,\infty}$ bound ($d = 2$)**: exact identity
   $2 R_K h_i(K) = \ell_j \ell_k$, domination $2 R_K \bar{h}_K \le h_K^2$, and the
   Kobayashi–Tsuchiya / Kučera circumradius estimates with constants $4$ and
   `planarCircumradiusConst = 2√2 + 2`, yielding the improved $2\,(h_K^2 / \bar{h}_K)$ bound.
2. **Tetrahedral face-circumradius / dihedral-sine $W^{1,\infty}$ bound ($d = 3$)**:
   `tetraMaxFaceCircumradius`, `tetraDihedralSin`, `tetraMaxDihedralSin`, exact face-altitude
   projection $\sin \varphi_{ic}\,h_{c'}(F_i) = h_c(T)$, geometric domination
   $R_T / \sin \varphi_T \le h_T^2 / (2 \bar{h}_T)$, and Baidakova's
   $8\,(R_T / \sin \varphi_T)$, $4\,(h_T^2 / \bar{h}_T)$, and $(5 / 2)\,(h_T^2 / \bar{h}_T)$
   gradient interpolation bounds.
3. **Isosceles cap sharpness witness**: explicit family `isoscelesCapTriangle2D` of base $h$ and
   height $\bar{h} \le h / 2$ (having exact diameter $h$ and minimal altitude $\bar{h}$) and
   quadratic test function `capQuadraticFun2D` realizing $W^{1,\infty}$ error at least
   $(1 / 8)\,(h^2 / \bar{h})\,\|D^2 u\|_{L^\infty}$, refuting any shape-independent $O(h)$
   $W^{1,\infty}$ gradient interpolation bound on planar triangles.

## Main declarations

* `FiniteElement.planarCircumradiusConst`, `FiniteElement.two_mul_circumradius_mul_height_eq`,
  `FiniteElement.circumradius_le_diam_sq_div_two_mul_simplexMinAltitude`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le_four_mul_circumradius`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le_two_mul_diam_sq_div`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le_planarCircumradiusConst`.
* `FiniteElement.tetraMaxFaceCircumradius`, `FiniteElement.tetraDihedralSin`,
  `FiniteElement.tetraMaxDihedralSin`,
  `FiniteElement.tetraDihedralSin_mul_faceOpposite_height_eq`,
  `FiniteElement.tetraMaxFaceCircumradius_div_tetraMaxDihedralSin_le`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le_tetraMaxFaceCircumradius_div`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le_four_mul_diam_sq_div_tetra`,
  `FiniteElement.norm_gradient_sub_simplexLinearInterp_le_five_halves_diam_sq_div`.
* `FiniteElement.isoscelesCapTriangle2D`, `FiniteElement.capQuadraticFun2D`,
  `FiniteElement.exists_capQuadratic_wkp_interp_lower_bound`,
  `FiniteElement.not_exists_uniform_diam_grad_interp_bound_fin_two`.

## References

* Antoine Quiriny, Václav Kučera, Jonathan Lambrechts, Nicolas Moës, Jean-François Remacle, *The
  Tempered Finite Element Method*, arXiv:2411.17564 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

open Bornology ContinuousLinearMap EuclideanGeometry Filter Function MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff ENNReal EuclideanGeometry NNReal RealInnerProductSpace Topology

private lemma faceOpposite_points_succ {d : ℕ} {P : Type*} [AddCommGroup P] [Module ℝ P]
    (s : Affine.Simplex ℝ P (d + 1)) (i : Fin (d + 2)) (j : Fin (d + 1)) :
    (s.faceOpposite i).points j = s.points (i.succAbove j) :=
  s.faceOpposite_point_eq_point_succAbove i j

private lemma exists_other_two_fin_three (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  revert i; decide

private lemma exists_third_fin_three {j k : Fin 3} (hjk : j ≠ k) :
    ∃ i : Fin 3, i ≠ j ∧ i ≠ k ∧ ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
  revert j k; decide

private lemma eq_zero_of_biorthogonal_fin_three
    {v₀ v₁ v₂ γ₁ γ₂ diff : EuclideanSpace ℝ (Fin 3)}
    (hν : ‖v₀‖ = 1) (hv₁_0 : ⟪v₁, v₀⟫ = 0) (hv₂_0 : ⟪v₂, v₀⟫ = 0)
    (hγ₁_1 : ⟪γ₁, v₁⟫ ≠ 0) (hγ₁_2 : ⟪γ₁, v₂⟫ = 0) (hγ₂_2 : ⟪γ₂, v₂⟫ ≠ 0)
    (hd₀ : ⟪diff, v₀⟫ = 0) (hd₁ : ⟪diff, v₁⟫ = 0) (hd₂ : ⟪diff, v₂⟫ = 0) :
    diff = 0 := by
  let v3 : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![v₀, v₁, v₂]
  have hli : LinearIndependent ℝ v3 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m
    have hc0 : c 0 = 0 := by
      have hin := congrArg (fun w ↦ ⟪w, v₀⟫) hc
      rw [Fin.sum_univ_three] at hin
      simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hv₁_0, hv₂_0, inner_zero_left] at hin
      linarith
    have hc1 : c 1 = 0 := by
      have hin := congrArg (fun w ↦ ⟪γ₁, w⟫) hc
      rw [Fin.sum_univ_three] at hin
      simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inner_add_right, real_inner_smul_right, hc0,
        zero_mul, mul_zero, hγ₁_2, inner_zero_right, zero_add, add_zero] at hin
      exact (mul_eq_zero.mp hin).resolve_right hγ₁_1
    have hc2 : c 2 = 0 := by
      have hin := congrArg (fun w ↦ ⟪γ₂, w⟫) hc
      rw [Fin.sum_univ_three] at hin
      simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inner_add_right, real_inner_smul_right, hc0, hc1,
        zero_mul, inner_zero_right, zero_add] at hin
      exact (mul_eq_zero.mp hin).resolve_right hγ₂_2
    fin_cases m <;> assumption
  have hspan_top : Submodule.span ℝ (Set.range v3) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))
  have hker : Submodule.span ℝ (Set.range v3) ≤
      LinearMap.ker (innerSL ℝ diff).toLinearMap := by
    rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    fin_cases m <;> assumption
  exact inner_self_eq_zero.mp (hker (hspan_top ▸ Submodule.mem_top))

/-- Single-summand bound along a longest-edge endpoint in circumradius interpolation proofs. -/
private lemma abs_rem_div_height_le_circumradius
    {R M d_anchor d_max height_j : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hd_anchor_pos : 0 < d_anchor) (hd_le : d_anchor ≤ d_max) (hheight_pos : 0 < height_j)
    (hrel : 2 * R * height_j = d_anchor * d_max) {r_j : ℝ}
    (hr_j : |r_j| ≤ (1 / 2) * M * d_anchor ^ 2) : |r_j| * height_j⁻¹ ≤ M * R := by
  have hd_max_pos : 0 < d_max := hd_anchor_pos.trans_le hd_le
  have hinv : height_j⁻¹ = 2 * R / (d_anchor * d_max) := by
    field_simp [hheight_pos.ne', hd_anchor_pos.ne', hd_max_pos.ne']; linarith
  calc |r_j| * height_j⁻¹
      ≤ ((1 / 2) * M * d_anchor ^ 2) * (2 * R / (d_anchor * d_max)) := by
        rw [hinv]; exact mul_le_mul_of_nonneg_right hr_j (by positivity)
    _ = M * R * (d_anchor / d_max) := by field_simp [hd_anchor_pos.ne', hd_max_pos.ne']
    _ ≤ M * R * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one hd_max_pos).mpr hd_le) (mul_nonneg hM hR)
    _ = M * R := mul_one _

/-! ### 1. Kobayashi–Tsuchiya / Kučera Planar Triangle Circumradius Estimate (`d = 2`) -/

section PlanarCircumradius

/-- Classical Kobayashi–Tsuchiya / Kučera planar circumradius constant `2√2 + 2`. -/
@[expose] def planarCircumradiusConst : ℝ := 2 * Real.sqrt 2 + 2

theorem planarCircumradiusConst_def : planarCircumradiusConst = 2 * Real.sqrt 2 + 2 := rfl

/-- `planarCircumradiusConst = 2√2 + 2` strictly exceeds `4`. -/
theorem four_lt_planarCircumradiusConst : 4 < planarCircumradiusConst := by
  rw [planarCircumradiusConst_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- `planarCircumradiusConst` is strictly positive. -/
theorem planarCircumradiusConst_pos : 0 < planarCircumradiusConst := by
  linarith [four_lt_planarCircumradiusConst]

/-- In any Euclidean space `P`, twice the circumradius of a triangle times the height from vertex
`i₁` equals the product `dist (t.points i₁) (t.points i₂) * dist (t.points i₁) (t.points i₃)`. -/
theorem two_mul_circumradius_mul_height_eq {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (t : Affine.Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    2 * t.circumradius * t.height i₁ =
      dist (t.points i₁) (t.points i₂) * dist (t.points i₁) (t.points i₃) := by
  have hh := t.height_eq_sin_mul_dist h₁₂ h₁₃ h₂₃
  have hpos : 0 < t.height i₁ := t.height_pos i₁
  have hsin_ne : Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) ≠ 0 := fun hs ↦ by
    rw [hs, zero_mul] at hh
    exact hpos.ne' hh
  have hR := t.dist_div_sin_angle_eq_two_mul_circumradius h₁₂ h₁₃ h₂₃
  have hdist : dist (t.points i₁) (t.points i₃) =
      2 * t.circumradius * Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) :=
    (div_eq_iff hsin_ne).mp hR
  rw [hh, hdist]
  ring

/-- Planar triangle circumradius–altitude relation `2 * R_K * h_i(K) = ℓ_j * ℓ_k`. -/
theorem two_mul_circumradius_mul_simplexAltitude_eq
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    2 * K.circumradius * simplexAltitude K i₁ =
      dist (K.points i₁) (K.points i₂) * dist (K.points i₁) (K.points i₃) := by
  rw [simplexAltitude_eq_height]
  exact two_mul_circumradius_mul_height_eq K h₁₂ h₁₃ h₂₃

/-- On any planar triangle `K`, `2 * K.circumradius * simplexMinAltitude K ≤ (diam K)^2`. -/
theorem two_mul_circumradius_mul_simplexMinAltitude_le_diam_sq
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    2 * K.circumradius * simplexMinAltitude K ≤ (Metric.diam K.closedInterior) ^ 2 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (simplexAltitude K)
  obtain ⟨j, k, hij, hik, hjk⟩ := exists_other_two_fin_three i
  rw [simplexMinAltitude_def, hi, two_mul_circumradius_mul_simplexAltitude_eq K hij hik hjk, sq]
  exact mul_le_mul
    (Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
      (K.point_mem_closedInterior i) (K.point_mem_closedInterior j))
    (Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
      (K.point_mem_closedInterior i) (K.point_mem_closedInterior k))
    dist_nonneg (diam_closedInterior_pos K).le

/-- Sharp planar bound `K.circumradius ≤ (diam K)^2 / (2 * simplexMinAltitude K)`. -/
theorem circumradius_le_diam_sq_div_two_mul_simplexMinAltitude
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    K.circumradius ≤ (Metric.diam K.closedInterior) ^ 2 / (2 * simplexMinAltitude K) := by
  have hpos : 0 < 2 * simplexMinAltitude K := mul_pos two_pos (simplexMinAltitude_pos K)
  rw [le_div_iff₀ hpos]
  linarith [two_mul_circumradius_mul_simplexMinAltitude_le_diam_sq K]

/-- Planar bound `K.circumradius ≤ (diam K)^2 / simplexMinAltitude K`. -/
theorem circumradius_le_diam_sq_div_simplexMinAltitude
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    K.circumradius ≤ (Metric.diam K.closedInterior) ^ 2 / simplexMinAltitude K := by
  have hmin : 0 < simplexMinAltitude K := simplexMinAltitude_pos K
  refine (circumradius_le_diam_sq_div_two_mul_simplexMinAltitude K).trans ?_
  rw [div_le_div_iff₀ (mul_pos two_pos hmin) hmin]
  nlinarith [sq_nonneg (Metric.diam K.closedInterior)]

/-- Pointwise Kobayashi–Tsuchiya / Kučera circumradius `W^{1,∞}` estimate on a planar triangle:
for all `x ∈ K.closedInterior`, `‖∇u(x) - ∇(I_K u)‖ ≤ 4 * K.circumradius * ‖D²u‖_{L^∞}`. -/
theorem norm_w2InfGradRep_sub_interp_le_four_mul_circumradius
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K.closedInterior) :
    ‖w2InfGradRep K u x -
        ∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i)‖ ≤
      4 * K.circumradius * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  set M := ‖TauCeti.Wkp.iteratedGradient 1 u‖
  set G_I := ∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hR0 : 0 ≤ K.circumradius := K.circumradius_nonneg
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Fin 3 × Fin 3 ↦ dist (K.points q.1) (K.points q.2))
  have hd_eq : dist (K.points p.1) (K.points p.2) = Metric.diam K.closedInterior := by
    rw [diam_closedInterior_eq_sup_dist, hp]
  have hp_ne : p.1 ≠ p.2 := by
    intro heq
    have h0 : dist (K.points p.1) (K.points p.2) = 0 := by rw [heq, dist_self]
    linarith [diam_closedInterior_pos K]
  obtain ⟨i₀, hi₀1, hi₀2, huniv⟩ := exists_third_fin_three hp_ne
  set g₀ := w2InfGradRep K u (K.points i₀)
  let rem (i : Fin 3) : ℝ :=
    w2InfRep K u (K.points i) - w2InfRep K u (K.points i₀) - ⟪g₀, K.points i - K.points i₀⟫
  have hrem_i₀ : rem i₀ = 0 := by simp [rem]
  have hterm_1 : ‖rem p.1 • affineGrad (barycentricCoord K p.1)‖ ≤ M * K.circumradius := by
    rw [norm_smul, Real.norm_eq_abs, ← inv_inv ‖affineGrad (barycentricCoord K p.1)‖,
      ← simplexAltitude_def, simplexAltitude_eq_height]
    have hd_le : dist (K.points p.1) (K.points i₀) ≤ dist (K.points p.1) (K.points p.2) :=
      hd_eq.symm ▸ Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
        (K.point_mem_closedInterior p.1) (K.point_mem_closedInterior i₀)
    have hrem1 : |rem p.1| ≤ (1 / 2) * M * dist (K.points p.1) (K.points i₀) ^ 2 := by
      simpa [M, rem, dist_eq_norm] using
        abs_w2InfRep_taylor_sub_le K u (K.point_mem_closedInterior i₀)
          (K.point_mem_closedInterior p.1)
    exact abs_rem_div_height_le_circumradius hM0 hR0
      (dist_pos.mpr (K.independent.injective.ne hi₀1.symm)) hd_le (K.height_pos p.1)
      (two_mul_circumradius_mul_height_eq K hi₀1.symm hp_ne hi₀2) hrem1
  have hterm_2 : ‖rem p.2 • affineGrad (barycentricCoord K p.2)‖ ≤ M * K.circumradius := by
    rw [norm_smul, Real.norm_eq_abs, ← inv_inv ‖affineGrad (barycentricCoord K p.2)‖,
      ← simplexAltitude_def, simplexAltitude_eq_height]
    have hd_le : dist (K.points p.2) (K.points i₀) ≤ dist (K.points p.2) (K.points p.1) := by
      rw [dist_comm (K.points p.2) (K.points p.1), hd_eq]
      exact Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
        (K.point_mem_closedInterior p.2) (K.point_mem_closedInterior i₀)
    have hrem2 : |rem p.2| ≤ (1 / 2) * M * dist (K.points p.2) (K.points i₀) ^ 2 := by
      simpa [M, rem, dist_eq_norm] using
        abs_w2InfRep_taylor_sub_le K u (K.point_mem_closedInterior i₀)
          (K.point_mem_closedInterior p.2)
    exact abs_rem_div_height_le_circumradius hM0 hR0
      (dist_pos.mpr (K.independent.injective.ne hi₀2.symm)) hd_le (K.height_pos p.2)
      (two_mul_circumradius_mul_height_eq K hi₀2.symm hp_ne.symm hi₀1) hrem2
  have hG_sub : ‖G_I - g₀‖ ≤ 2 * K.circumradius * M := by
    rw [sum_smul_affineGrad_barycentricCoord_sub_eq K (w2InfRep K u) g₀ i₀, ← huniv]
    have hnot1 : i₀ ∉ ({p.1, p.2} : Finset (Fin 3)) := by simp [hi₀1, hi₀2]
    have hnot2 : p.1 ∉ ({p.2} : Finset (Fin 3)) := by simp [hp_ne]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    change ‖rem i₀ • _ + (rem p.1 • _ + rem p.2 • _)‖ ≤ _
    rw [hrem_i₀, zero_smul, zero_add]
    calc ‖rem p.1 • affineGrad (barycentricCoord K p.1) +
            rem p.2 • affineGrad (barycentricCoord K p.2)‖
        ≤ ‖rem p.1 • affineGrad (barycentricCoord K p.1)‖ +
            ‖rem p.2 • affineGrad (barycentricCoord K p.2)‖ := norm_add_le _ _
      _ ≤ M * K.circumradius + M * K.circumradius := add_le_add hterm_1 hterm_2
      _ = 2 * K.circumradius * M := by ring
  have hosc : ‖w2InfGradRep K u x - g₀‖ ≤ 2 * K.circumradius * M := by
    have hlip := (lipschitzOnWith_w2InfGradRep K u).dist_le_mul x hx
      (K.points i₀) (K.point_mem_closedInterior i₀)
    rw [dist_eq_norm, coe_nnNorm] at hlip
    have hd_le : dist x (K.points i₀) ≤ 2 * K.circumradius :=
      (Metric.dist_le_diam_of_mem (isBounded_closedInterior K) hx
        (K.point_mem_closedInterior i₀)).trans (diam_closedInterior_le_two_mul_circumradius K)
    calc ‖w2InfGradRep K u x - g₀‖ ≤ M * dist x (K.points i₀) := hlip
      _ ≤ M * (2 * K.circumradius) := mul_le_mul_of_nonneg_left hd_le hM0
      _ = 2 * K.circumradius * M := by ring
  calc ‖w2InfGradRep K u x - G_I‖
      = ‖(w2InfGradRep K u x - g₀) - (G_I - g₀)‖ := by congr 1; abel
    _ ≤ ‖w2InfGradRep K u x - g₀‖ + ‖G_I - g₀‖ := norm_sub_le _ _
    _ ≤ 2 * K.circumradius * M + 2 * K.circumradius * M := add_le_add hosc hG_sub
    _ = 4 * K.circumradius * M := by ring

/-- `L^∞` planar triangle circumradius estimate with constant `4`. -/
theorem norm_gradient_sub_simplexLinearInterp_le_four_mul_circumradius
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))))
          (∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i))‖ ≤
      4 * K.circumradius * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hR : 0 ≤ K.circumradius := K.circumradius_nonneg
  refine norm_gradient_sub_const_le_of_w2InfGradRep_le K u _ (by positivity) fun x hx ↦
    norm_w2InfGradRep_sub_interp_le_four_mul_circumradius K u hx

/-- Sharp `2 * (h_K² / h̄_K)` planar `W^{1,∞}` bound deduced directly from `4 * R_K` and
`2 * R_K * h̄_K ≤ h_K²`. -/
theorem norm_gradient_sub_simplexLinearInterp_le_two_mul_diam_sq_div
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))))
          (∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i))‖ ≤
      2 * ((Metric.diam K.closedInterior) ^ 2 / simplexMinAltitude K) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  refine (norm_gradient_sub_simplexLinearInterp_le_four_mul_circumradius K u).trans ?_
  have hRK := circumradius_le_diam_sq_div_two_mul_simplexMinAltitude K
  have h4 : 4 * K.circumradius ≤
      2 * ((Metric.diam K.closedInterior) ^ 2 / simplexMinAltitude K) := by
    calc 4 * K.circumradius
        ≤ 4 * ((Metric.diam K.closedInterior) ^ 2 / (2 * simplexMinAltitude K)) :=
          mul_le_mul_of_nonneg_left hRK (by norm_num)
      _ = 2 * ((Metric.diam K.closedInterior) ^ 2 / simplexMinAltitude K) := by ring
  exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)

/-- Kobayashi–Tsuchiya / Kučera `W^{1,∞}` estimate on planar triangles with
`planarCircumradiusConst = 2√2 + 2`. -/
theorem norm_gradient_sub_simplexLinearInterp_le_planarCircumradiusConst
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))))
          (∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i))‖ ≤
      planarCircumradiusConst * K.circumradius * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  refine (norm_gradient_sub_simplexLinearInterp_le_four_mul_circumradius K u).trans ?_
  have hR : 0 ≤ K.circumradius := K.circumradius_nonneg
  have hM : 0 ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := norm_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right four_lt_planarCircumradiusConst.le hR) hM

/-- Upper comparison between circumradius and `h² / h̄` scaling on planar triangles. -/
theorem planarCircumradiusConst_mul_circumradius_le_diam_sq_div
    (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2) :
    planarCircumradiusConst * K.circumradius * ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≤
      planarCircumradiusConst * ((Metric.diam K.closedInterior) ^ 2 / simplexMinAltitude K) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (circumradius_le_diam_sq_div_simplexMinAltitude K)
      planarCircumradiusConst_pos.le)
    (norm_nonneg _)

end PlanarCircumradius

/-! ### 2. Baidakova 3D Tetrahedral `R / sin φ` and `h² / h̄` Estimates (`d = 3`) -/

section TetrahedralCircumradius

/-- Maximum circumradius `R_T = max_i R(F_i)` among the four triangular faces of a tetrahedron. -/
@[expose] def tetraMaxFaceCircumradius (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ (T.faceOpposite i).circumradius)

theorem tetraMaxFaceCircumradius_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetraMaxFaceCircumradius T =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 4 ↦ (T.faceOpposite i).circumradius) := rfl

/-- `tetraMaxFaceCircumradius T` bounds every face circumradius from above. -/
theorem le_tetraMaxFaceCircumradius (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (i : Fin 4) :
    (T.faceOpposite i).circumradius ≤ tetraMaxFaceCircumradius T :=
  Finset.le_sup' (fun k : Fin 4 ↦ (T.faceOpposite k).circumradius) (Finset.mem_univ i)

/-- Every tetrahedron has strictly positive `tetraMaxFaceCircumradius T`. -/
theorem tetraMaxFaceCircumradius_pos (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    0 < tetraMaxFaceCircumradius T :=
  ((T.faceOpposite 0).circumradius_pos).trans_le (le_tetraMaxFaceCircumradius T 0)

/-- Sine `√(max 0 (1 - ⟪ν_i, ν_j⟫²))` of the dihedral angle between faces `i` and `j` of `T`. -/
@[expose] def tetraDihedralSin
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) : ℝ :=
  Real.sqrt (max 0 (1 - ⟪simplexOutwardNormal T i, simplexOutwardNormal T j⟫ ^ 2))

theorem tetraDihedralSin_def
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i j : Fin 4) :
    tetraDihedralSin T i j =
      Real.sqrt (max 0 (1 - ⟪simplexOutwardNormal T i, simplexOutwardNormal T j⟫ ^ 2)) := rfl

/-- Maximum dihedral angle sine `sin φ_T = max_{i, j} sin φ_{ij}` of a tetrahedron `T`. -/
@[expose] def tetraMaxDihedralSin (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 ↦ tetraDihedralSin T p.1 p.2)

theorem tetraMaxDihedralSin_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetraMaxDihedralSin T =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin 4 × Fin 4 ↦
          Real.sqrt
            (max 0 (1 - ⟪simplexOutwardNormal T p.1, simplexOutwardNormal T p.2⟫ ^ 2))) :=
  rfl

private lemma exists_other_vertex_fin_four {i j : Fin 4} (hij : i ≠ j) :
    ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  revert i j; decide

private lemma inner_simplexOutwardNormal_sq_lt_one
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) {i j : Fin 4} (hij : i ≠ j) :
    ⟪simplexOutwardNormal T i, simplexOutwardNormal T j⟫ ^ 2 < 1 := by
  set νi := simplexOutwardNormal T i
  set νj := simplexOutwardNormal T j
  set c := ⟪νi, νj⟫
  have hnorm : ‖νi - c • νj‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_simplexOutwardNormal, real_inner_smul_right, norm_smul,
      norm_simplexOutwardNormal, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hne : νi - c • νj ≠ 0 := by
    obtain ⟨k, hki, hkj⟩ := exists_other_vertex_fin_four hij
    intro h0
    have hvi_j := inner_vertex_simplexOutwardNormal_of_ne T hij
    have hvk_j := inner_vertex_simplexOutwardNormal_of_ne T hkj
    have hvk_i := inner_vertex_simplexOutwardNormal_of_ne T hki
    have hdiff_j : ⟪T.points i - T.points k, νj⟫ = 0 := by
      rw [inner_sub_left, hvi_j, hvk_j, sub_self]
    have hdiff_i : ⟪T.points i - T.points k, νi⟫ = -simplexAltitude T i := by
      rw [inner_sub_left, hvk_i, simplexFacetThreshold_def]
      ring
    have hin := congrArg (fun w ↦ ⟪T.points i - T.points k, w⟫) h0
    simp only [inner_sub_right, real_inner_smul_right, hdiff_i, hdiff_j, mul_zero, sub_zero,
      inner_zero_right] at hin
    linarith [simplexAltitude_pos T i]
  have hpos : 0 < ‖νi - c • νj‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  linarith

/-- For distinct faces `i ≠ j` of a tetrahedron, `0 < tetraDihedralSin T i j`. -/
theorem tetraDihedralSin_pos_of_ne (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {i j : Fin 4} (hij : i ≠ j) :
    0 < tetraDihedralSin T i j := by
  rw [tetraDihedralSin_def]
  apply Real.sqrt_pos.mpr
  exact lt_max_of_lt_right (sub_pos.mpr (inner_simplexOutwardNormal_sq_lt_one T hij))

/-- `tetraMaxDihedralSin T` is strictly positive. -/
theorem tetraMaxDihedralSin_pos (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    0 < tetraMaxDihedralSin T := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  exact (tetraDihedralSin_pos_of_ne T h01).trans_le
    (Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ tetraDihedralSin T p.1 p.2)
      (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4)))

/-- `tetraMaxDihedralSin T` never exceeds `1`. -/
theorem tetraMaxDihedralSin_le_one (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetraMaxDihedralSin T ≤ 1 := by
  rw [tetraMaxDihedralSin]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  rw [tetraDihedralSin_def, Real.sqrt_le_one]
  exact max_le zero_le_one (sub_le_self 1 (sq_nonneg _))

/-- Every edge of a tetrahedron lies on a triangular face, so
`Metric.diam T.closedInterior ≤ 2 * tetraMaxFaceCircumradius T`. -/
theorem diam_closedInterior_le_two_mul_tetraMaxFaceCircumradius
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    Metric.diam T.closedInterior ≤ 2 * tetraMaxFaceCircumradius T := by
  rw [diam_closedInterior_eq_sup_dist]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  by_cases hp : p.1 = p.2
  · rw [hp, dist_self]; linarith [tetraMaxFaceCircumradius_pos T]
  · obtain ⟨k, hkp1, hkp2⟩ := exists_other_vertex_fin_four hp
    obtain ⟨m1, hm1⟩ : ∃ m1 : Fin 3, k.succAbove m1 = p.1 :=
      Fin.exists_succAbove_eq hkp1.symm
    obtain ⟨m2, hm2⟩ : ∃ m2 : Fin 3, k.succAbove m2 = p.2 :=
      Fin.exists_succAbove_eq hkp2.symm
    have hf1 : T.points p.1 = (T.faceOpposite k).points m1 := by
      rw [← hm1, faceOpposite_points_succ T]
    have hf2 : T.points p.2 = (T.faceOpposite k).points m2 := by
      rw [← hm2, faceOpposite_points_succ T]
    rw [hf1, hf2]
    calc dist ((T.faceOpposite k).points m1) ((T.faceOpposite k).points m2)
        ≤ dist ((T.faceOpposite k).points m1) (T.faceOpposite k).circumcenter +
            dist (T.faceOpposite k).circumcenter ((T.faceOpposite k).points m2) :=
          dist_triangle _ _ _
      _ = 2 * (T.faceOpposite k).circumradius := by
          rw [(T.faceOpposite k).dist_circumcenter_eq_circumradius m1,
            (T.faceOpposite k).dist_circumcenter_eq_circumradius' m2]
          ring
      _ ≤ 2 * tetraMaxFaceCircumradius T :=
          mul_le_mul_of_nonneg_left (le_tetraMaxFaceCircumradius T k) zero_le_two

/-- Exact 3D dihedral projection identity: for any face `i : Fin 4` and local vertex `c' : Fin 3`
of `T.faceOpposite i` (corresponding to `c = i.succAbove c'`),
`tetraDihedralSin T i c * (T.faceOpposite i).height c' = simplexAltitude T c`. -/
theorem tetraDihedralSin_mul_faceOpposite_height_eq
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (i : Fin 4) (c' : Fin 3) :
    tetraDihedralSin T i (i.succAbove c') * (T.faceOpposite i).height c' =
      simplexAltitude T (i.succAbove c') := by
  set F := T.faceOpposite i
  set c := i.succAbove c'
  obtain ⟨a', b', hc'a', hc'b', ha'b'⟩ := exists_other_two_fin_three c'
  set a := i.succAbove a'
  set b := i.succAbove b'
  have hci : c ≠ i := Fin.succAbove_ne i c'
  have hai : a ≠ i := Fin.succAbove_ne i a'
  have hbi : b ≠ i := Fin.succAbove_ne i b'
  have hac : a ≠ c := (Fin.succAbove_right_injective).ne hc'a'.symm
  have hbc : b ≠ c := (Fin.succAbove_right_injective).ne hc'b'.symm
  have hab : a ≠ b := (Fin.succAbove_right_injective).ne ha'b'
  have hfoot_mem := F.altitudeFoot_mem_affineSpan_faceOpposite c'
  have hfoot_zero : ∀ k : Fin 4, (∀ m' : Fin 3, m' ≠ c' → i.succAbove m' ≠ k) →
      barycentricCoord T k (F.altitudeFoot c') = 0 := fun k hk ↦ by
    obtain ⟨w, hw1, hcomb⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hfoot_mem
    rw [hcomb, Finset.univ.map_affineCombination _ _ hw1,
      Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    refine Finset.sum_eq_zero fun m'' _ ↦ ?_
    have hpts : (F.faceOpposite c').points m'' = T.points (i.succAbove (c'.succAbove m'')) := by
      rw [faceOpposite_points_succ F, faceOpposite_points_succ T]
    have hne : k ≠ i.succAbove (c'.succAbove m'') :=
      (hk (c'.succAbove m'') (Fin.succAbove_ne c' m'')).symm
    simp [hpts, barycentricCoord_apply_vertex, hne]
  have hfoot_i : barycentricCoord T i (F.altitudeFoot c') = 0 :=
    hfoot_zero i fun m' _ ↦ Fin.succAbove_ne i m'
  have hfoot_c : barycentricCoord T c (F.altitudeFoot c') = 0 :=
    hfoot_zero c fun m' hm' ↦ (Fin.succAbove_right_injective).ne hm'
  set uvec := F.points c' - F.altitudeFoot c'
  have huvec_norm : ‖uvec‖ = F.height c' := by rw [← dist_eq_norm]; rfl
  have hFh_pos : 0 < F.height c' := F.height_pos c'
  have hFc_sub : uvec = T.points c - F.altitudeFoot c' := by
    dsimp only [uvec]; rw [faceOpposite_points_succ T]
  have huvec_νi : ⟪uvec, simplexOutwardNormal T i⟫ = 0 := by
    have hin := inner_affineGrad_sub (barycentricCoord T i) (F.altitudeFoot c') (F.points c')
    have hFc : F.points c' = T.points c := faceOpposite_points_succ T i c'
    simp only [hFc, barycentricCoord_apply_vertex, hci.symm, ↓reduceIte, hfoot_i, sub_self] at hin
    rw [simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm _ uvec, hFc_sub,
      hin, mul_zero]
  have huvec_νc : ⟪uvec, simplexOutwardNormal T c⟫ = -simplexAltitude T c := by
    have hin := inner_affineGrad_sub (barycentricCoord T c) (F.altitudeFoot c') (F.points c')
    have hFc : F.points c' = T.points c := faceOpposite_points_succ T i c'
    simp only [hFc, barycentricCoord_apply_vertex, ↓reduceIte, hfoot_c, sub_zero] at hin
    rw [simplexOutwardNormal_def, real_inner_smul_right, real_inner_comm _ uvec, hFc_sub, hin]
    ring
  set evec := T.points a - T.points b
  have hevec_ne : evec ≠ 0 := sub_ne_zero.mpr (T.independent.injective.ne hab)
  have hevec_νi : ⟪evec, simplexOutwardNormal T i⟫ = 0 := by
    rw [inner_sub_left, inner_vertex_simplexOutwardNormal_of_ne T hai,
      inner_vertex_simplexOutwardNormal_of_ne T hbi, sub_self]
  have hevec_νc : ⟪evec, simplexOutwardNormal T c⟫ = 0 := by
    rw [inner_sub_left, inner_vertex_simplexOutwardNormal_of_ne T hac,
      inner_vertex_simplexOutwardNormal_of_ne T hbc, sub_self]
  have hevec_uvec : ⟪evec, uvec⟫ = 0 := by
    have hFa : T.points a = F.points a' := (faceOpposite_points_succ T i a').symm
    have hFb : T.points b = F.points b' := (faceOpposite_points_succ T i b').symm
    have h1 := F.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hc'a'
    have h2 := F.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hc'b'
    simp only [vsub_eq_sub] at h1 h2
    have hsplit : evec =
        (F.points a' - F.altitudeFoot c') - (F.points b' - F.altitudeFoot c') := by
      dsimp only [evec]; rw [hFa, hFb]; abel
    rw [hsplit, inner_sub_left, h1, h2, sub_self]
  set νi := simplexOutwardNormal T i
  set νc := simplexOutwardNormal T c
  set decomp := ⟪νi, νc⟫ • νi - (simplexAltitude T c / (F.height c') ^ 2) • uvec
  have hνc_eq : νc = decomp := by
    set diff := νc - decomp
    have hdiff_νi : ⟪diff, νi⟫ = 0 := by
      dsimp only [diff, decomp]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal, real_inner_smul_left, huvec_νi, real_inner_comm νi νc]; ring
    have hdiff_uvec : ⟪diff, uvec⟫ = 0 := by
      dsimp only [diff, decomp]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, huvec_norm, real_inner_comm uvec νc, huvec_νc,
        real_inner_comm uvec νi, huvec_νi, div_mul_cancel₀ _ (pow_ne_zero 2 hFh_pos.ne')]; ring
    have hdiff_evec : ⟪diff, evec⟫ = 0 := by
      dsimp only [diff, decomp]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm evec νc, hevec_νc, real_inner_comm evec νi, hevec_νi,
        real_inner_comm evec uvec, hevec_uvec]; ring
    have huvec_ne : uvec ≠ 0 := norm_ne_zero_iff.mp (huvec_norm.trans_ne hFh_pos.ne')
    exact sub_eq_zero.mp (eq_zero_of_biorthogonal_fin_three
      (norm_simplexOutwardNormal T i) huvec_νi hevec_νi
      (inner_self_ne_zero.mpr huvec_ne) (by rw [real_inner_comm, hevec_uvec])
      (inner_self_ne_zero.mpr hevec_ne) hdiff_νi hdiff_uvec hdiff_evec)
  have hnorm_sq : ‖νc‖ ^ 2 = ‖decomp‖ ^ 2 := by rw [hνc_eq]
  rw [norm_simplexOutwardNormal, one_pow] at hnorm_sq
  dsimp only [decomp] at hnorm_sq
  rw [norm_sub_sq_real, norm_smul, norm_simplexOutwardNormal, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm uvec νi, huvec_νi,
    norm_smul, huvec_norm, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm_sq
  have h1sub : 1 - ⟪νi, νc⟫ ^ 2 = (simplexAltitude T c / F.height c') ^ 2 := by
    have hsq : (simplexAltitude T c / F.height c' ^ 2) ^ 2 * F.height c' ^ 2 =
        (simplexAltitude T c / F.height c') ^ 2 := by field_simp [hFh_pos.ne']
    linarith
  have hratio_pos : 0 ≤ simplexAltitude T c / F.height c' :=
    div_nonneg (simplexAltitude_pos T c).le hFh_pos.le
  rw [tetraDihedralSin_def, h1sub, max_eq_right (sq_nonneg _), Real.sqrt_sq hratio_pos,
    div_mul_cancel₀ _ hFh_pos.ne']

/-- Geometric domination `R_T / sin φ_T ≤ h_T² / (2 * h̄_T)` on every tetrahedron `T`. -/
theorem tetraMaxFaceCircumradius_div_tetraMaxDihedralSin_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tetraMaxFaceCircumradius T / tetraMaxDihedralSin T ≤
      (Metric.diam T.closedInterior) ^ 2 / (2 * simplexMinAltitude T) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin 4 ↦ (T.faceOpposite k).circumradius)
  set F := T.faceOpposite i
  set c := i.succAbove (0 : Fin 3)
  have hci : i ≠ c := (Fin.succAbove_ne i 0).symm
  have hR_eq := two_mul_circumradius_mul_height_eq F (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have hd1 : dist (F.points 0) (F.points 1) ≤ Metric.diam T.closedInterior := by
    rw [faceOpposite_points_succ T, faceOpposite_points_succ T]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
      (T.point_mem_closedInterior _) (T.point_mem_closedInterior _)
  have hd2 : dist (F.points 0) (F.points 2) ≤ Metric.diam T.closedInterior := by
    rw [faceOpposite_points_succ T, faceOpposite_points_succ T]
    exact Metric.dist_le_diam_of_mem (isBounded_closedInterior T)
      (T.point_mem_closedInterior _) (T.point_mem_closedInterior _)
  have hprod_le : 2 * F.circumradius * F.height 0 ≤ (Metric.diam T.closedInterior) ^ 2 := by
    rw [hR_eq, sq]; exact mul_le_mul hd1 hd2 dist_nonneg (diam_closedInterior_pos T).le
  have hproj := tetraDihedralSin_mul_faceOpposite_height_eq T i 0
  have hsin_ic_pos : 0 < tetraDihedralSin T i c := tetraDihedralSin_pos_of_ne T hci
  have hsin_le : tetraDihedralSin T i c ≤ tetraMaxDihedralSin T :=
    Finset.le_sup' (fun p : Fin 4 × Fin 4 ↦ tetraDihedralSin T p.1 p.2) (Finset.mem_univ (i, c))
  have halt_le : simplexMinAltitude T ≤ simplexAltitude T c :=
    simplexMinAltitude_le_simplexAltitude T c
  have hhmin_pos : 0 < simplexMinAltitude T := simplexMinAltitude_pos T
  have hFh_eq : F.height 0 = simplexAltitude T c / tetraDihedralSin T i c := by
    rw [eq_div_iff hsin_ic_pos.ne', mul_comm, hproj]
  rw [hFh_eq] at hprod_le
  have hstep1 : F.circumradius / tetraDihedralSin T i c ≤
      (Metric.diam T.closedInterior) ^ 2 / (2 * simplexAltitude T c) := by
    rw [div_le_div_iff₀ hsin_ic_pos (mul_pos two_pos (simplexAltitude_pos T c))]
    have : 2 * F.circumradius * (simplexAltitude T c / tetraDihedralSin T i c) *
        tetraDihedralSin T i c = F.circumradius * (2 * simplexAltitude T c) := by
      field_simp [hsin_ic_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hprod_le hsin_ic_pos.le]
  rw [tetraMaxFaceCircumradius_def, hi]
  calc F.circumradius / tetraMaxDihedralSin T
      ≤ F.circumradius / tetraDihedralSin T i c :=
        div_le_div_of_nonneg_left F.circumradius_nonneg hsin_ic_pos hsin_le
    _ ≤ (Metric.diam T.closedInterior) ^ 2 / (2 * simplexAltitude T c) := hstep1
    _ ≤ (Metric.diam T.closedInterior) ^ 2 / (2 * simplexMinAltitude T) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos two_pos hhmin_pos)
          (mul_le_mul_of_nonneg_left halt_le zero_le_two)

/-- Abstract inner-product reconstruction bound from two non-collinear normal projections:
`√(1 - ⟪ν₁, ν₂⟫²) * ‖w‖ ≤ ‖w - ⟪w, ν₁⟫ • ν₁‖ + ‖w - ⟪w, ν₂⟫ • ν₂‖`. -/
private lemma sin_mul_norm_le_add_norm_proj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν₁ ν₂ : E} (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1)
    (hsq : ⟪ν₁, ν₂⟫ ^ 2 < 1) (w : E) :
    Real.sqrt (1 - ⟪ν₁, ν₂⟫ ^ 2) * ‖w‖ ≤ ‖w - ⟪w, ν₁⟫ • ν₁‖ + ‖w - ⟪w, ν₂⟫ • ν₂‖ := by
  set c := ⟪ν₁, ν₂⟫; set s := Real.sqrt (1 - c ^ 2)
  set p₁ := w - ⟪w, ν₁⟫ • ν₁; set p₂ := w - ⟪w, ν₂⟫ • ν₂
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq.le)
  have hc_abs : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq.le)
  have hp₁_orth : ⟪p₁, ν₁⟫ = 0 := by
    dsimp only [p₁]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₁]
    ring
  have hp₂_orth : ⟪p₂, ν₂⟫ = 0 := by
    dsimp only [p₂]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₂]
    ring
  have hpyth : ‖w‖ ^ 2 = ‖p₁‖ ^ 2 + ⟪w, ν₁⟫ ^ 2 := by
    have hw : w = p₁ + ⟪w, ν₁⟫ • ν₁ := by dsimp only [p₁]; abel
    conv_lhs => rw [hw]
    rw [norm_add_sq_real, real_inner_smul_right, hp₁_orth, mul_zero, norm_smul, hν₁, mul_one,
      Real.norm_eq_abs, sq_abs]; ring
  have hid : s ^ 2 * ⟪w, ν₁⟫ = ⟪p₂, ν₁ - c • ν₂⟫ + c * ⟪p₁, ν₂ - c • ν₁⟫ := by
    rw [inner_sub_right, real_inner_smul_right, hp₂_orth, mul_zero, sub_zero,
      inner_sub_right, real_inner_smul_right, hp₁_orth, mul_zero, sub_zero]
    dsimp only [p₁, p₂]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm ν₁ ν₂,
      inner_sub_left, real_inner_smul_left, hs_sq]; ring
  have hnorm1 : ‖ν₁ - c • ν₂‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp (by
    rw [norm_sub_sq_real, hν₁, real_inner_smul_right, norm_smul, hν₂, mul_one,
      Real.norm_eq_abs, sq_abs, hs_sq]; ring)
  have hnorm2 : ‖ν₂ - c • ν₁‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp (by
    rw [norm_sub_sq_real, hν₂, real_inner_smul_right, real_inner_comm ν₁ ν₂, norm_smul, hν₁,
      mul_one, Real.norm_eq_abs, sq_abs, hs_sq]; ring)
  have hs_wν₁ : s * |⟪w, ν₁⟫| ≤ ‖p₂‖ + |c| * ‖p₁‖ := by
    have habs := congrArg abs hid
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at habs
    have htri : s ^ 2 * |⟪w, ν₁⟫| ≤ ‖p₂‖ * s + |c| * (‖p₁‖ * s) := by
      rw [habs]
      refine (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm1])) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq (by rw [hnorm2]))
        (abs_nonneg c)
    exact le_of_mul_le_mul_left (by nlinarith) hs_pos
  have hsq_tot : (s * ‖w‖) ^ 2 ≤ (‖p₁‖ + ‖p₂‖) ^ 2 := by
    calc (s * ‖w‖) ^ 2 = s ^ 2 * ‖p₁‖ ^ 2 + (s * |⟪w, ν₁⟫|) ^ 2 := by
          rw [mul_pow, hpyth, mul_add, mul_pow, sq_abs]
      _ ≤ (1 - c ^ 2) * ‖p₁‖ ^ 2 + (‖p₂‖ + |c| * ‖p₁‖) ^ 2 := by
          rw [hs_sq]; linarith [pow_le_pow_left₀ (by positivity) hs_wν₁ 2]
      _ = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 + 2 * |c| * ‖p₁‖ * ‖p₂‖ := by
          have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
          ring_nf; rw [hc2]; ring
      _ ≤ ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 + 2 * 1 * ‖p₁‖ * ‖p₂‖ := by
          have : 0 ≤ ‖p₁‖ * ‖p₂‖ := by positivity
          nlinarith [hc_abs]
      _ = (‖p₁‖ + ‖p₂‖) ^ 2 := by ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_tot

/-- Tangential projection bound on any triangular face `k` of a tetrahedron `T`:
for all `x ∈ T.closedInterior`, the tangential component of `∇u(x) - ∇(I_T u)` along face `k`
has norm at most `4 * tetraMaxFaceCircumradius T * ‖D²u‖_{L^∞}`. -/
private lemma norm_tangential_proj_grad_error_le
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    (k : Fin 4) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ T.closedInterior) :
    let E_x := w2InfGradRep T u x -
      ∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i)
    ‖E_x - ⟪E_x, simplexOutwardNormal T k⟫ • simplexOutwardNormal T k‖ ≤
      4 * tetraMaxFaceCircumradius T * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  intro E_x
  set F := T.faceOpposite k; set ν := simplexOutwardNormal T k
  set M := ‖TauCeti.Wkp.iteratedGradient 1 u‖; set R := tetraMaxFaceCircumradius T
  set G_I := ∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i)
  have hM0 : 0 ≤ M := norm_nonneg _
  have hF_mem : ∀ m' : Fin 3, F.points m' ∈ T.closedInterior := fun m' ↦ by
    rw [faceOpposite_points_succ T]; exact T.point_mem_closedInterior _
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Fin 3 × Fin 3 ↦ dist (F.points q.1) (F.points q.2))
  have hp_max : ∀ m1 m2 : Fin 3,
      dist (F.points m1) (F.points m2) ≤ dist (F.points p.1) (F.points p.2) :=
    fun m1 m2 ↦ hp ▸ Finset.le_sup'
      (f := fun q : Fin 3 × Fin 3 ↦ dist (F.points q.1) (F.points q.2))
      (Finset.mem_univ (m1, m2))
  have hp_ne : p.1 ≠ p.2 := fun heq ↦ by
    have hd0 : dist (F.points p.1) (F.points p.2) = 0 := by rw [heq, dist_self]
    have hpos : 0 < dist (F.points 0) (F.points 1) :=
      dist_pos.mpr (F.independent.injective.ne (by decide))
    linarith [hp_max 0 1]
  obtain ⟨r', hr'1, hr'2, _⟩ := exists_third_fin_three hp_ne
  set g₀ := w2InfGradRep T u (F.points r')
  let P (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := w - ⟪w, ν⟫ • ν
  have hP_sub : ∀ a b, P (a - b) = P a - P b := fun a b ↦ by
    dsimp only [P]; rw [inner_sub_left, sub_smul]; abel
  have hP_norm : ∀ w, ‖P w‖ ≤ ‖w‖ := fun w ↦ by
    have hpyth : ‖w‖ ^ 2 = ‖P w‖ ^ 2 + ⟪w, ν⟫ ^ 2 := by
      have hw : w = P w + ⟪w, ν⟫ • ν := by dsimp only [P]; abel
      have horth : ⟪P w, ν⟫ = 0 := by
        dsimp only [P]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_simplexOutwardNormal]; ring
      conv_lhs => rw [hw]
      rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, norm_smul,
        norm_simplexOutwardNormal, mul_one, Real.norm_eq_abs, sq_abs]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ⟪w, ν⟫])
  set γ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun m' ↦
    ((F.height m') ^ 2)⁻¹ • (F.points m' - F.altitudeFoot m')
  have hγ_norm : ∀ m' : Fin 3, ‖γ m'‖ = (F.height m')⁻¹ := fun m' ↦ by
    have hh_pos : 0 < F.height m' := F.height_pos m'
    dsimp only [γ]; rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    change ((F.height m') ^ 2)⁻¹ * F.height m' = (F.height m')⁻¹; field_simp [hh_pos.ne']
  have hγ_orth_ν : ∀ m' : Fin 3, ⟪γ m', ν⟫ = 0 := fun m' ↦ by
    dsimp only [γ]; rw [real_inner_smul_left]
    obtain ⟨w, hw1, hcomb⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (F.altitudeFoot_mem_affineSpan_faceOpposite m')
    have hfoot_k : barycentricCoord T k (F.altitudeFoot m') = 0 := by
      rw [hcomb, Finset.univ.map_affineCombination _ _ hw1,
        Finset.affineCombination_eq_linear_combination _ _ _ hw1]
      refine Finset.sum_eq_zero fun m'' _ ↦ ?_
      have hpts : (F.faceOpposite m').points m'' =
          T.points (k.succAbove (m'.succAbove m'')) := by
        rw [faceOpposite_points_succ F, faceOpposite_points_succ T]
      simp [hpts, barycentricCoord_apply_vertex, (Fin.succAbove_ne k (m'.succAbove m'')).symm]
    have hin := inner_affineGrad_sub (barycentricCoord T k) (F.altitudeFoot m') (F.points m')
    have hFm : F.points m' = T.points (k.succAbove m') := faceOpposite_points_succ T k m'
    simp only [hFm, barycentricCoord_apply_vertex,
      (Fin.succAbove_ne k m').symm, ↓reduceIte, hfoot_k, sub_self] at hin
    rw [show ν = -(simplexAltitude T k) • affineGrad (barycentricCoord T k) from rfl,
      real_inner_smul_right, hFm,
      real_inner_comm _ (T.points (k.succAbove m') - F.altitudeFoot m'), hin]; ring
  have hγ_edge : ∀ m' n' : Fin 3, m' ≠ n' → ⟪γ m', F.points m' - F.points n'⟫ = 1 :=
    fun m' n' hmn ↦ by
      dsimp only [γ]
      rw [real_inner_smul_left, real_inner_comm _ (F.points m' - F.altitudeFoot m')]
      have hsq := F.inner_vsub_vsub_altitudeFoot_eq_height_sq hmn
      simp only [vsub_eq_sub] at hsq
      rw [hsq, inv_mul_cancel₀ (pow_ne_zero 2 (F.height_pos m').ne')]
  have hγ_other : ∀ m' n1 n2 : Fin 3, m' ≠ n1 → m' ≠ n2 →
      ⟪γ m', F.points n1 - F.points n2⟫ = 0 := fun m' n1 n2 hn1 hn2 ↦ by
    dsimp only [γ]; rw [real_inner_smul_left]
    have h1 := F.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hn1
    have h2 := F.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hn2
    simp only [vsub_eq_sub] at h1 h2
    have hsplit : F.points n1 - F.points n2 =
        (F.points n1 - F.altitudeFoot m') - (F.points n2 - F.altitudeFoot m') := by abel
    rw [hsplit, inner_sub_right, real_inner_comm _ (F.points m' - F.altitudeFoot m'), h1,
      real_inner_comm _ (F.points m' - F.altitudeFoot m'), h2, sub_self, mul_zero]
  let rem (m' : Fin 3) : ℝ :=
    w2InfRep T u (F.points m') - w2InfRep T u (F.points r') - ⟪g₀, F.points m' - F.points r'⟫
  have hnot : p.1 ∉ ({p.2} : Finset (Fin 3)) := by simp [hp_ne]
  have hPG_eq : P (G_I - g₀) = ∑ m' ∈ ({p.1, p.2} : Finset (Fin 3)), rem m' • γ m' := by
    set rhs := ∑ m' ∈ ({p.1, p.2} : Finset (Fin 3)), rem m' • γ m'
    set diff := P (G_I - g₀) - rhs
    have horth_face : ∀ m' : Fin 3, ⟪F.points m' - F.points r', ν⟫ = 0 := fun m' ↦ by
      rw [faceOpposite_points_succ T, faceOpposite_points_succ T, inner_sub_left,
        inner_vertex_simplexOutwardNormal_of_ne T (Fin.succAbove_ne k m'),
        inner_vertex_simplexOutwardNormal_of_ne T (Fin.succAbove_ne k r'), sub_self]
    have hdiff_ν : ⟪diff, ν⟫ = 0 := by
      dsimp only [diff, P, rhs]
      rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_simplexOutwardNormal, sum_inner]
      have hz : ∑ z ∈ ({p.1, p.2} : Finset (Fin 3)), ⟪rem z • γ z, ν⟫ = 0 :=
        Finset.sum_eq_zero fun m' _ ↦ by rw [real_inner_smul_left, hγ_orth_ν, mul_zero]
      rw [hz]; ring
    have hedge_G : ∀ m' : Fin 3, ⟪P (G_I - g₀), F.points m' - F.points r'⟫ = rem m' :=
      fun m' ↦ by
        have hFm : F.points m' = T.points (k.succAbove m') := faceOpposite_points_succ T k m'
        have hFr : F.points r' = T.points (k.succAbove r') := faceOpposite_points_succ T k r'
        have horth_e : ⟪ν, F.points m' - F.points r'⟫ = 0 := by
          rw [real_inner_comm, horth_face m']
        dsimp only [P]
        rw [inner_sub_left, real_inner_smul_left, horth_e, mul_zero, sub_zero, inner_sub_left]
        have hGI := simplexLinearInterp_sub_eq_inner T (w2InfRep T u)
          (T.points (k.succAbove r')) (T.points (k.succAbove m'))
        rw [simplexLinearInterp_apply_vertex, simplexLinearInterp_apply_vertex,
          ← hFm, ← hFr] at hGI
        change _ = ⟪G_I, F.points m' - F.points r'⟫ at hGI
        rw [← hGI]
    have hdiff_e1 : ⟪diff, F.points p.1 - F.points r'⟫ = 0 := by
      rw [inner_sub_left, hedge_G p.1]; dsimp only [rhs]
      rw [Finset.sum_insert hnot, Finset.sum_singleton, inner_add_left,
        real_inner_smul_left (x := γ p.1), real_inner_smul_left (x := γ p.2),
        hγ_edge p.1 r' hr'1.symm, hγ_other p.2 p.1 r' hp_ne.symm hr'2.symm]; ring
    have hdiff_e2 : ⟪diff, F.points p.2 - F.points r'⟫ = 0 := by
      rw [inner_sub_left, hedge_G p.2]; dsimp only [rhs]
      rw [Finset.sum_insert hnot, Finset.sum_singleton, inner_add_left,
        real_inner_smul_left (x := γ p.1), real_inner_smul_left (x := γ p.2),
        hγ_other p.1 p.2 r' hp_ne hr'1.symm, hγ_edge p.2 r' hr'2.symm]; ring
    exact sub_eq_zero.mp (eq_zero_of_biorthogonal_fin_three
      (norm_simplexOutwardNormal T k) (horth_face p.1) (horth_face p.2)
      (by rw [hγ_edge p.1 r' hr'1.symm]; exact one_ne_zero)
      (hγ_other p.1 p.2 r' hp_ne hr'1.symm)
      (by rw [hγ_edge p.2 r' hr'2.symm]; exact one_ne_zero)
      hdiff_ν hdiff_e1 hdiff_e2)
  have hterm_1 : ‖rem p.1 • γ p.1‖ ≤ M * R := by
    rw [norm_smul, Real.norm_eq_abs, hγ_norm p.1]
    have hrem1 : |rem p.1| ≤ (1 / 2) * M * dist (F.points p.1) (F.points r') ^ 2 := by
      simpa [M, rem, dist_eq_norm] using abs_w2InfRep_taylor_sub_le T u (hF_mem r') (hF_mem p.1)
    exact (abs_rem_div_height_le_circumradius hM0 F.circumradius_nonneg
      (dist_pos.mpr (F.independent.injective.ne hr'1.symm)) (hp_max p.1 r') (F.height_pos p.1)
      (two_mul_circumradius_mul_height_eq F hr'1.symm hp_ne hr'2) hrem1).trans
      (mul_le_mul_of_nonneg_left (le_tetraMaxFaceCircumradius T k) hM0)
  have hterm_2 : ‖rem p.2 • γ p.2‖ ≤ M * R := by
    rw [norm_smul, Real.norm_eq_abs, hγ_norm p.2]
    have hrem2 : |rem p.2| ≤ (1 / 2) * M * dist (F.points p.2) (F.points r') ^ 2 := by
      simpa [M, rem, dist_eq_norm] using abs_w2InfRep_taylor_sub_le T u (hF_mem r') (hF_mem p.2)
    have hrel2 : 2 * F.circumradius * F.height p.2 =
        dist (F.points p.2) (F.points r') * dist (F.points p.1) (F.points p.2) := by
      rw [dist_comm (F.points p.1) (F.points p.2)]
      exact two_mul_circumradius_mul_height_eq F hr'2.symm hp_ne.symm hr'1
    exact (abs_rem_div_height_le_circumradius hM0 F.circumradius_nonneg
      (dist_pos.mpr (F.independent.injective.ne hr'2.symm)) (hp_max p.2 r') (F.height_pos p.2)
      hrel2 hrem2).trans (mul_le_mul_of_nonneg_left (le_tetraMaxFaceCircumradius T k) hM0)
  have hPG_le : ‖P (G_I - g₀)‖ ≤ 2 * R * M := by
    rw [hPG_eq, Finset.sum_insert hnot, Finset.sum_singleton]
    calc ‖rem p.1 • γ p.1 + rem p.2 • γ p.2‖
        ≤ ‖rem p.1 • γ p.1‖ + ‖rem p.2 • γ p.2‖ := norm_add_le _ _
      _ ≤ M * R + M * R := add_le_add hterm_1 hterm_2
      _ = 2 * R * M := by ring
  have hPosc : ‖P (w2InfGradRep T u x - g₀)‖ ≤ 2 * R * M := by
    have hlip := (lipschitzOnWith_w2InfGradRep T u).dist_le_mul x hx (F.points r') (hF_mem r')
    rw [dist_eq_norm, coe_nnNorm] at hlip
    have hd_le : dist x (F.points r') ≤ 2 * R :=
      (Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx (hF_mem r')).trans
        (diam_closedInterior_le_two_mul_tetraMaxFaceCircumradius T)
    calc ‖P (w2InfGradRep T u x - g₀)‖ ≤ ‖w2InfGradRep T u x - g₀‖ := hP_norm _
      _ ≤ M * dist x (F.points r') := hlip
      _ ≤ M * (2 * R) := mul_le_mul_of_nonneg_left hd_le hM0
      _ = 2 * R * M := by ring
  have hE_split : E_x = (w2InfGradRep T u x - g₀) - (G_I - g₀) := by dsimp only [E_x]; abel
  change ‖P E_x‖ ≤ 4 * R * M
  rw [hE_split, hP_sub]
  calc ‖P (w2InfGradRep T u x - g₀) - P (G_I - g₀)‖
      ≤ ‖P (w2InfGradRep T u x - g₀)‖ + ‖P (G_I - g₀)‖ := norm_sub_le _ _
    _ ≤ 2 * R * M + 2 * R * M := add_le_add hPosc hPG_le
    _ = 4 * R * M := by ring

/-- Pointwise Baidakova tetrahedral `R_T / sin φ_T` `W^{1,∞}` gradient interpolation bound:
for every `x ∈ T.closedInterior`,
`‖∇u(x) - ∇(I_T u)‖ ≤ 8 * (tetraMaxFaceCircumradius T / tetraMaxDihedralSin T) * ‖D²u‖_{L^∞}`. -/
theorem norm_w2InfGradRep_sub_interp_le_tetraMaxFaceCircumradius_div
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ T.closedInterior) :
    ‖w2InfGradRep T u x -
        ∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i)‖ ≤
      8 * (tetraMaxFaceCircumradius T / tetraMaxDihedralSin T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  set E_x := w2InfGradRep T u x -
    ∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i)
  obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin 4 × Fin 4 ↦ tetraDihedralSin T p.1 p.2)
  have hsin_pos : 0 < tetraMaxDihedralSin T := tetraMaxDihedralSin_pos T
  have hsin_eq : tetraDihedralSin T q.1 q.2 = tetraMaxDihedralSin T := hq.symm
  have hq_ne : q.1 ≠ q.2 := by
    intro heq
    have hdiag : tetraDihedralSin T q.1 q.2 = 0 := by
      rw [heq, tetraDihedralSin_def, real_inner_self_eq_norm_sq, norm_simplexOutwardNormal]
      norm_num
    linarith
  have hsq := inner_simplexOutwardNormal_sq_lt_one T hq_ne
  have hsin_sqrt : tetraMaxDihedralSin T =
      Real.sqrt (1 - ⟪simplexOutwardNormal T q.1, simplexOutwardNormal T q.2⟫ ^ 2) := by
    rw [← hsin_eq, tetraDihedralSin_def, max_eq_right (sub_nonneg.mpr hsq.le)]
  have hrecon := sin_mul_norm_le_add_norm_proj
    (norm_simplexOutwardNormal T q.1) (norm_simplexOutwardNormal T q.2) hsq E_x
  rw [← hsin_sqrt] at hrecon
  have h1 := norm_tangential_proj_grad_error_le T u q.1 hx
  have h2 := norm_tangential_proj_grad_error_le T u q.2 hx
  have hprod : tetraMaxDihedralSin T * ‖E_x‖ ≤
      8 * tetraMaxFaceCircumradius T * ‖TauCeti.Wkp.iteratedGradient 1 u‖ :=
    hrecon.trans ((add_le_add h1 h2).trans_eq (by ring))
  have hrhs_eq :
      8 * (tetraMaxFaceCircumradius T / tetraMaxDihedralSin T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ =
      (8 * tetraMaxFaceCircumradius T * ‖TauCeti.Wkp.iteratedGradient 1 u‖) /
        tetraMaxDihedralSin T := by ring
  rw [hrhs_eq, le_div_iff₀ hsin_pos, mul_comm]
  exact hprod

/-- `L^∞` Baidakova tetrahedral `R_T / sin φ_T` gradient interpolation estimate. -/
theorem norm_gradient_sub_simplexLinearInterp_le_tetraMaxFaceCircumradius_div
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin 3))))
          (∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i))‖ ≤
      8 * (tetraMaxFaceCircumradius T / tetraMaxDihedralSin T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  have hR : 0 < tetraMaxFaceCircumradius T := tetraMaxFaceCircumradius_pos T
  have hsin : 0 < tetraMaxDihedralSin T := tetraMaxDihedralSin_pos T
  refine norm_gradient_sub_const_le_of_w2InfGradRep_le T u _ (by positivity) fun x hx ↦
    norm_w2InfGradRep_sub_interp_le_tetraMaxFaceCircumradius_div T u hx

/-- Tetrahedral `4 * (h_T² / h̄_T)` gradient interpolation bound deduced from Baidakova's
`8 * (R_T / sin φ_T)` estimate and `R_T / sin φ_T ≤ h_T² / (2 * h̄_T)`. -/
theorem norm_gradient_sub_simplexLinearInterp_le_four_mul_diam_sq_div_tetra
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin 3))))
          (∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i))‖ ≤
      4 * ((Metric.diam T.closedInterior) ^ 2 / simplexMinAltitude T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  refine (norm_gradient_sub_simplexLinearInterp_le_tetraMaxFaceCircumradius_div T u).trans ?_
  have hdom := tetraMaxFaceCircumradius_div_tetraMaxDihedralSin_le T
  have h8 : 8 * (tetraMaxFaceCircumradius T / tetraMaxDihedralSin T) ≤
      4 * ((Metric.diam T.closedInterior) ^ 2 / simplexMinAltitude T) := by
    calc 8 * (tetraMaxFaceCircumradius T / tetraMaxDihedralSin T)
        ≤ 8 * ((Metric.diam T.closedInterior) ^ 2 / (2 * simplexMinAltitude T)) :=
          mul_le_mul_of_nonneg_left hdom (by norm_num)
      _ = 4 * ((Metric.diam T.closedInterior) ^ 2 / simplexMinAltitude T) := by ring
  exact mul_le_mul_of_nonneg_right h8 (norm_nonneg _)

/-- Sharp `(5 / 2) * (h_T² / h̄_T)` tetrahedral `W^{1,∞}` gradient interpolation bound obtained by
specializing `norm_gradient_sub_simplexLinearInterp_le` to `d = 3`. -/
theorem norm_gradient_sub_simplexLinearInterp_le_five_halves_diam_sq_div
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u : TauCeti.Wkp volume (simplexOpenInterior T) ∞ 2) :
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
        MeasureTheory.Lp.const ∞
          (volume.restrict (simplexOpenInterior T : Set (EuclideanSpace ℝ (Fin 3))))
          (∑ i : Fin 4, w2InfRep T u (T.points i) • affineGrad (barycentricCoord T i))‖ ≤
      (5 / 2) * ((Metric.diam T.closedInterior) ^ 2 / simplexMinAltitude T) *
        ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  refine (norm_gradient_sub_simplexLinearInterp_le T u).trans_eq ?_
  norm_num

end TetrahedralCircumradius

/-! ### 3. Isosceles Cap Sharpness Witness (`d = 2`) -/

section CapSharpness

/-- Nondegenerate obtuse isosceles cap triangle in `ℝ²` with vertices `(-h/2, 0)`, `(h/2, 0)`,
and `(0, hbar)` (`h > 0`, `hbar > 0`). -/
@[expose] def isoscelesCapTriangle2D {h hbar : ℝ} (hh : 0 < h) (hhbar : 0 < hbar) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := ![WithLp.toLp 2 ![-h / 2, 0], WithLp.toLp 2 ![h / 2, 0], WithLp.toLp 2 ![0, hbar]]
  independent := by
    let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![-h / 2, 0], WithLp.toLp 2 ![h / 2, 0], WithLp.toLp 2 ![0, hbar]]
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      pts, i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero, mul_zero, zero_add] at h0 h1
    have hg2 : g i2 = 0 := (mul_eq_zero.mp h1).resolve_right hhbar.ne'
    have hg1 : g i1 = 0 := by
      rw [hg2, zero_mul, add_zero] at h0
      have hh' : h / 2 - -h / 2 = h := by ring
      rw [hh'] at h0
      exact (mul_eq_zero.mp h0).resolve_right hh.ne'
    rcases i with ⟨x, hx⟩
    fin_cases x
    · exact (hx rfl).elim
    · exact hg1
    · exact hg2

@[simp, grind =]
theorem isoscelesCapTriangle2D_points_zero {h hbar : ℝ} (hh : 0 < h) (hhbar : 0 < hbar) :
    (isoscelesCapTriangle2D hh hhbar).points 0 = WithLp.toLp 2 ![-h / 2, 0] := rfl

@[simp, grind =]
theorem isoscelesCapTriangle2D_points_one {h hbar : ℝ} (hh : 0 < h) (hhbar : 0 < hbar) :
    (isoscelesCapTriangle2D hh hhbar).points 1 = WithLp.toLp 2 ![h / 2, 0] := rfl

@[simp, grind =]
theorem isoscelesCapTriangle2D_points_two {h hbar : ℝ} (hh : 0 < h) (hhbar : 0 < hbar) :
    (isoscelesCapTriangle2D hh hhbar).points 2 = WithLp.toLp 2 ![0, hbar] := rfl

private lemma dist_points_zero_one_isoscelesCapTriangle2D {h hbar : ℝ} (hh : 0 < h)
    (hhbar : 0 < hbar) :
    dist ((isoscelesCapTriangle2D hh hhbar).points 0)
      ((isoscelesCapTriangle2D hh hhbar).points 1) = h := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hh.le, EuclideanSpace.norm_sq_eq]
  simp only [isoscelesCapTriangle2D_points_zero, isoscelesCapTriangle2D_points_one,
    Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- When `hbar ≤ h / 2`, `isoscelesCapTriangle2D hh hhbar` has exact diameter `h`. -/
theorem diam_closedInterior_isoscelesCapTriangle2D {h hbar : ℝ} (hh : 0 < h)
    (hhbar : 0 < hbar) (hhbar_le : hbar ≤ h / 2) :
    Metric.diam (isoscelesCapTriangle2D hh hhbar).closedInterior = h := by
  let K := isoscelesCapTriangle2D hh hhbar
  have hnorm_v : ∀ i : Fin 3, ‖K.points i‖ ≤ h / 2 := fun i ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    fin_cases i
    · simp only [K, Fin.zero_eta, Fin.isValue, isoscelesCapTriangle2D_points_zero,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · simp only [K, Fin.mk_one, Fin.isValue, isoscelesCapTriangle2D_points_one,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · simp only [K, Fin.reduceFinMk, Fin.isValue, isoscelesCapTriangle2D_points_two,
        Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  refine le_antisymm ?_ ?_
  · rw [diam_closedInterior_eq_sup_dist]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    calc dist (K.points p.1) (K.points p.2)
        ≤ dist (K.points p.1) 0 + dist 0 (K.points p.2) := dist_triangle _ _ _
      _ = ‖K.points p.1‖ + ‖K.points p.2‖ := by simp [dist_zero_right, dist_zero_left]
      _ ≤ h / 2 + h / 2 := add_le_add (hnorm_v p.1) (hnorm_v p.2)
      _ = h := by ring
  · exact (Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
      (K.point_mem_closedInterior 0) (K.point_mem_closedInterior 1)).trans_eq'
      (dist_points_zero_one_isoscelesCapTriangle2D hh hhbar)

/-- The altitude opposite the apex `(0, hbar)` of `isoscelesCapTriangle2D hh hhbar` equals
`hbar`. -/
theorem simplexAltitude_isoscelesCapTriangle2D_two {h hbar : ℝ} (hh : 0 < h)
    (hhbar : 0 < hbar) :
    simplexAltitude (isoscelesCapTriangle2D hh hhbar) 2 = hbar := by
  let K := isoscelesCapTriangle2D hh hhbar
  set g := affineGrad (barycentricCoord K 2)
  have he1 := inner_affineGrad_sub (barycentricCoord K 2) (K.points 0) (K.points 1)
  have he2 := inner_affineGrad_sub (barycentricCoord K 2) (K.points 0) (K.points 2)
  simp only [barycentricCoord_apply_vertex, show (2 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, sub_zero] at he1 he2
  simp only [K, isoscelesCapTriangle2D_points_zero, isoscelesCapTriangle2D_points_one,
    isoscelesCapTriangle2D_points_two, PiLp.inner_apply, Fin.sum_univ_two, WithLp.ofLp_sub,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial] at he1 he2
  have hg0 : g.ofLp 0 = 0 := by
    have : (h / 2 - -h / 2) * g.ofLp 0 = 0 := by linarith
    have hh' : h / 2 - -h / 2 = h := by ring
    rw [hh'] at this
    exact (mul_eq_zero.mp this).resolve_left hh.ne'
  have hg1 : g.ofLp 1 = hbar⁻¹ := by
    rw [hg0] at he2
    have : hbar * g.ofLp 1 = 1 := by linarith
    exact eq_inv_of_mul_eq_one_right this
  have hnorm : ‖g‖ = hbar⁻¹ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, hg0, hg1, Real.norm_eq_abs, sq_abs]
  rw [simplexAltitude_def]
  change ‖g‖⁻¹ = hbar
  rw [hnorm, inv_inv]

/-- When `hbar ≤ h / 2`, `isoscelesCapTriangle2D hh hhbar` has minimal altitude `hbar`. -/
theorem simplexMinAltitude_isoscelesCapTriangle2D {h hbar : ℝ} (hh : 0 < h)
    (hhbar : 0 < hbar) (hhbar_le : hbar ≤ h / 2) :
    simplexMinAltitude (isoscelesCapTriangle2D hh hhbar) = hbar := by
  let K := isoscelesCapTriangle2D hh hhbar
  refine le_antisymm ((simplexMinAltitude_le_simplexAltitude K 2).trans_eq
    (simplexAltitude_isoscelesCapTriangle2D_two hh hhbar)) ?_
  rw [le_simplexMinAltitude_iff]
  have hd_diam : Metric.diam K.closedInterior = h :=
    diam_closedInterior_isoscelesCapTriangle2D hh hhbar hhbar_le
  have hd01 : dist (K.points 0) (K.points 1) = h :=
    dist_points_zero_one_isoscelesCapTriangle2D hh hhbar
  have h2R_pos : 0 < 2 * K.circumradius := mul_pos two_pos K.circumradius_pos
  have hrel2 := two_mul_circumradius_mul_simplexAltitude_eq K (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  have hd20_le : dist (K.points 2) (K.points 0) ≤ h :=
    (Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
      (K.point_mem_closedInterior 2) (K.point_mem_closedInterior 0)).trans_eq hd_diam
  have hd21_le : dist (K.points 2) (K.points 1) ≤ h :=
    (Metric.dist_le_diam_of_mem (isBounded_closedInterior K)
      (K.point_mem_closedInterior 2) (K.point_mem_closedInterior 1)).trans_eq hd_diam
  intro i
  change hbar ≤ simplexAltitude K i
  refine (simplexAltitude_isoscelesCapTriangle2D_two hh hhbar).symm.trans_le ?_
  fin_cases i
  · have hrel0 := two_mul_circumradius_mul_simplexAltitude_eq K (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
    refine le_of_mul_le_mul_left ?_ h2R_pos
    change _ ≤ 2 * K.circumradius * simplexAltitude K 0
    rw [hrel2, hrel0, hd01, dist_comm (K.points 2) (K.points 0), mul_comm h]
    exact mul_le_mul_of_nonneg_left hd21_le dist_nonneg
  · have hrel1 := two_mul_circumradius_mul_simplexAltitude_eq K (i₁ := 1) (i₂ := 0) (i₃ := 2)
      (by decide) (by decide) (by decide)
    refine le_of_mul_le_mul_left ?_ h2R_pos
    change _ ≤ 2 * K.circumradius * simplexAltitude K 1
    rw [hrel2, hrel1, dist_comm (K.points 1) (K.points 0), hd01,
      dist_comm (K.points 2) (K.points 1)]
    exact mul_le_mul_of_nonneg_right hd20_le dist_nonneg
  · exact le_rfl

/-- Quadratic test function `ψ(x) = (1 / 2) * (x 0) ^ 2` on `ℝ²`. -/
@[expose] def capQuadraticFun2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2) * (x.ofLp 0) ^ 2

theorem capQuadraticFun2D_def :
    capQuadraticFun2D = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * (x.ofLp 0) ^ 2 := rfl

@[simp, grind =]
theorem capQuadraticFun2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    capQuadraticFun2D x = (1 / 2) * (x.ofLp 0) ^ 2 := rfl

private lemma norm_iteratedFDeriv_two_capQuadraticFun2D (x : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ 2 capQuadraticFun2D x‖ = 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd1 : fderiv ℝ capQuadraticFun2D = fun y ↦ p0.smulRight p0 y := by
    ext y v
    have hd := ((p0.hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ)
    rw [show capQuadraticFun2D = fun z ↦ (1 / 2 : ℝ) * (p0 z) ^ 2 from rfl, hd.fderiv]
    simp [p0]; ring
  rw [← LinearIsometryEquiv.norm_map
      (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin 2)) ℝ),
    TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two, hfd1, (p0.smulRight p0).fderiv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ContinuousLinearMap.smulRight_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
    simp only [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0)
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0) (abs_nonneg _) (norm_nonneg _)
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    calc (1 : ℝ) = ‖((p0.smulRight p0) e0) e0‖ := by simp [p0, e0]
      _ ≤ ‖(p0.smulRight p0) e0‖ * ‖e0‖ := le_opNorm _ _
      _ ≤ (‖p0.smulRight p0‖ * ‖e0‖) * ‖e0‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = ‖p0.smulRight p0‖ := by rw [he0, mul_one, mul_one]

/-- On `K = isoscelesCapTriangle2D hh hhbar` (`0 < hbar ≤ h / 2`), `capQuadraticFun2D` defines an
element `u ∈ W^{2,∞}(simplexOpenInterior K)` with `‖Wkp.iteratedGradient 1 u‖ = 1` whose nodal
`P¹` Lagrange gradient interpolation error is at least
`(1 / 8) * ((diam K)^2 / simplexMinAltitude K) * ‖Wkp.iteratedGradient 1 u‖`. -/
theorem exists_capQuadratic_wkp_interp_lower_bound {h hbar : ℝ} (hh : 0 < h)
    (hhbar : 0 < hbar) (hhbar_le : hbar ≤ h / 2) :
    let K := isoscelesCapTriangle2D hh hhbar
    ∃ u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2,
      Set.EqOn (w2InfRep K u) capQuadraticFun2D K.closedInterior ∧
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ = 1 ∧
      (1 / 8) * ((Metric.diam K.closedInterior) ^ 2 / simplexMinAltitude K) *
          ‖TauCeti.Wkp.iteratedGradient 1 u‖ ≤
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
          MeasureTheory.Lp.const ∞
            (volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))))
            (∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i))‖ := by
  intro K
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hψ_smooth : ContDiff ℝ 2 capQuadraticFun2D := contDiff_const.mul (p0.contDiff.pow 2)
  obtain ⟨u, hu_ae⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := simplexOpenInterior K) (p := ∞) 2
      isOpen_univ hψ_smooth.contDiffOn (isCompact_closedInterior K)
      interior_subset (subset_univ _)
  have hrep_eq : Set.EqOn (w2InfRep K u) capQuadraticFun2D K.closedInterior :=
    w2InfRep_eq_on_closedInterior_of_continuousOn K u hψ_smooth.continuous.continuousOn hu_ae
  have hgrad_ae :
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
        (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2)))] gradient capQuadraticFun2D := by
    rw [TauCeti.Wkp.gradient_firstOrder_one u]
    simpa only [TauCeti.iteratedGradientChain_zero] using
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
        (hψ_smooth.contDiffOn.of_le (by norm_num))
        (by simpa only [TauCeti.Wkp.value_succ] using hu_ae)
  have hgrad_cont : ContinuousOn (gradient capQuadraticFun2D) K.closedInterior :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      (hψ_smooth.continuous_fderiv (by norm_num)))).continuousOn
  have hgrad_rep : Set.EqOn (w2InfGradRep K u) (gradient capQuadraticFun2D) K.closedInterior :=
    w2InfGradRep_eq_on_closedInterior_of_continuousOn K u hgrad_cont hgrad_ae
  have hhess_norm : ‖TauCeti.Wkp.iteratedGradient 1 u‖ = 1 := by
    have hae_hess := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u
      hψ_smooth.contDiffOn hu_ae
    have hae_one :
        ∀ᵐ x ∂volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))),
          ‖TauCeti.Wkp.iteratedGradient 1 u x‖ = 1 := by
      filter_upwards [hae_hess] with x hx
      rw [hx, TauCeti.norm_iteratedGradientChain, norm_iteratedFDeriv_two_capQuadraticFun2D]
    refine le_antisymm (MeasureTheory.Lp.norm_le_of_ae_bound_top zero_le_one
      (hae_one.mono fun _ hx ↦ hx.le)) ?_
    have hμ_ne : volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
      fun h0 ↦ by
        have huniv := congrArg (fun m ↦ m Set.univ) h0
        simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at huniv
        exact (simplexOpenInterior K).isOpen.measure_ne_zero volume
          (simplexOpenInterior_nonempty K) huniv
    have hneBot : (ae (volume.restrict
        (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))))).NeBot := ae_neBot.mpr hμ_ne
    have hae_le :
        ∀ᵐ _x ∂volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))),
          (1 : ℝ) ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
      filter_upwards [hae_one,
        MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.Wkp.iteratedGradient 1 u)] with _ h1 hle
      linarith
    exact eventually_const.mp hae_le
  set G_I := ∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i)
  have hGI_snd : G_I.ofLp 1 = -(h ^ 2 / (8 * hbar)) := by
    have he1 := simplexLinearInterp_sub_eq_inner K (w2InfRep K u) (K.points 0) (K.points 1)
    have he2 := simplexLinearInterp_sub_eq_inner K (w2InfRep K u) (K.points 0) (K.points 2)
    rw [simplexLinearInterp_apply_vertex, simplexLinearInterp_apply_vertex,
      hrep_eq (K.point_mem_closedInterior 1), hrep_eq (K.point_mem_closedInterior 0)] at he1
    rw [simplexLinearInterp_apply_vertex, simplexLinearInterp_apply_vertex,
      hrep_eq (K.point_mem_closedInterior 2), hrep_eq (K.point_mem_closedInterior 0)] at he2
    change _ = ⟪G_I, K.points 1 - K.points 0⟫ at he1
    change _ = ⟪G_I, K.points 2 - K.points 0⟫ at he2
    simp only [K, isoscelesCapTriangle2D_points_zero, isoscelesCapTriangle2D_points_one,
      isoscelesCapTriangle2D_points_two, capQuadraticFun2D_apply, PiLp.inner_apply,
      Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at he1 he2
    have hg0 : G_I.ofLp 0 = 0 := by
      have : h * G_I.ofLp 0 = 0 := by ring_nf at he1; linarith
      exact (mul_eq_zero.mp this).resolve_left hh.ne'
    rw [hg0] at he2
    have : hbar * G_I.ofLp 1 = -(h ^ 2 / 8) := by ring_nf at he2 ⊢; linarith
    field_simp [hhbar.ne'] at this ⊢; linarith
  have hgrad_v2 : gradient capQuadraticFun2D (K.points 2) = 0 := by
    have hd := ((p0.hasFDerivAt (x := K.points 2)).pow 2).const_mul (1 / 2 : ℝ)
    have hp0_v2 : p0 (K.points 2) = 0 := by simp [p0, K]
    have hfd0 : fderiv ℝ capQuadraticFun2D (K.points 2) = 0 := by
      rw [show capQuadraticFun2D = fun z ↦ (1 / 2 : ℝ) * (p0 z) ^ 2 from rfl, hd.fderiv]
      ext w; simp [hp0_v2]
    rw [gradient, hfd0, map_zero]
  have hpt_lb : (1 / 8) * (h ^ 2 / hbar) ≤ ‖w2InfGradRep K u (K.points 2) - G_I‖ := by
    rw [hgrad_rep (K.point_mem_closedInterior 2), hgrad_v2, zero_sub, norm_neg]
    have hcomp := PiLp.norm_apply_le G_I 1
    rw [Real.norm_eq_abs, hGI_snd, abs_neg, abs_of_pos (by positivity)] at hcomp
    exact hcomp.trans_eq' (by ring)
  refine ⟨u, hrep_eq, hhess_norm, ?_⟩
  rw [diam_closedInterior_isoscelesCapTriangle2D hh hhbar hhbar_le,
    simplexMinAltitude_isoscelesCapTriangle2D hh hhbar hhbar_le, hhess_norm, mul_one]
  exact hpt_lb.trans (norm_w2InfGradRep_sub_le_norm_gradient_sub_const K u G_I
    (K.point_mem_closedInterior 2))

/-- **Sharpness of circumradius / minimal-altitude scaling (`W^{1,∞}` on planar triangles)**:
no shape-independent constant `C` can bound the `W^{1,∞}` nodal `P¹` Lagrange gradient
interpolation error by `C * diam(K) * ‖D²u‖_{L^∞(K)}` across all planar triangles `K`. -/
theorem not_exists_uniform_diam_grad_interp_bound_fin_two :
    ¬ ∃ C : ℝ, ∀ (K : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
      (u : TauCeti.Wkp volume (simplexOpenInterior K) ∞ 2),
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) -
          MeasureTheory.Lp.const ∞
            (volume.restrict (simplexOpenInterior K : Set (EuclideanSpace ℝ (Fin 2))))
            (∑ i : Fin 3, w2InfRep K u (K.points i) • affineGrad (barycentricCoord K i))‖ ≤
          C * Metric.diam K.closedInterior * ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rintro ⟨C, hC⟩
  let hbar : ℝ := min (1 / 2) (1 / (8 * (|C| + 1)))
  have hhbar : 0 < hbar := lt_min (by norm_num) (by positivity)
  have hhbar_le : hbar ≤ (1 : ℝ) / 2 := min_le_left _ _
  let K := isoscelesCapTriangle2D one_pos hhbar
  obtain ⟨u, _, hu_hess, hu_lb⟩ :=
    exists_capQuadratic_wkp_interp_lower_bound one_pos hhbar hhbar_le
  have hub := hC K u
  rw [diam_closedInterior_isoscelesCapTriangle2D one_pos hhbar hhbar_le, hu_hess] at hub
  rw [diam_closedInterior_isoscelesCapTriangle2D one_pos hhbar hhbar_le,
    simplexMinAltitude_isoscelesCapTriangle2D one_pos hhbar hhbar_le, hu_hess] at hu_lb
  have hle_abs : (1 / 8) * ((1 : ℝ) ^ 2 / hbar) * 1 ≤ |C| :=
    (hu_lb.trans hub).trans (by linarith [le_abs_self C])
  have hbar_ub : hbar ≤ 1 / (8 * (|C| + 1)) := min_le_right _ _
  have hmul : 1 ≤ 8 * hbar * |C| := by
    have : 1 / (8 * hbar) ≤ |C| := by
      calc 1 / (8 * hbar) = (1 / 8) * ((1 : ℝ) ^ 2 / hbar) * 1 := by ring
        _ ≤ |C| := hle_abs
    exact (div_le_iff₀ (by positivity)).mp this |>.trans_eq (by ring)
  have hlt : 8 * hbar * |C| < 1 := by
    calc 8 * hbar * |C| ≤ 8 * (1 / (8 * (|C| + 1))) * |C| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbar_ub (by norm_num))
            (abs_nonneg C)
      _ = |C| / (|C| + 1) := by field_simp
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

end CapSharpness

end FiniteElement
