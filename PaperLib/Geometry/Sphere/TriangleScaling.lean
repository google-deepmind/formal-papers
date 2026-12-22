module

public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spherical Triangle Realizability, Uniform Side Scaling, and Toponogov Angle Comparison

Spherical triangle side-length realizability on $S^2$, concavity of `Real.mulCot`
($x \mapsto x \cot x$), strict monotonicity of spherical angles under uniform side scaling
(strengthening Prosanov's weak monotonicity lemma), spherical Toponogov angle comparison,
spherical projection deficit positivity, and perimeter-threshold sharpness witnesses.

## Main declarations

- `InnerProductGeometry.IsSphericalTriangleSides`,
  `InnerProductGeometry.isSphericalTriangleSides_iff_exists_sphere_triangle`,
  `InnerProductGeometry.gram_det_cos_eq_four_mul_sin`: admissible side triples and realizability.
- `InnerProductGeometry.sphericalTriangleAngle`, `InnerProductGeometry.euclideanTriangleAngle`,
  `InnerProductGeometry.tan_sphericalTriangleAngle_div_two_sq`,
  `InnerProductGeometry.tan_euclideanTriangleAngle_div_two_sq`: intrinsic angles and half-angles.
- `Real.mulCot`, `Real.mulCot_eq_cos_div_sinc`, `Real.strictAntiOn_mulCot`,
  `Real.strictConcaveOn_mulCot`, `Real.mulCot_add_gt_mulCot_add_of_pos`: concavity of $x \cot x$.
- `InnerProductGeometry.hasDerivAt_log_tan_sphericalTriangleAngle_scale_sq`,
  `InnerProductGeometry.strictMonoOn_sphericalTriangleAngle_scale`,
  `InnerProductGeometry.sphericalTriangleAngle_lt_exp_scale`,
  `InnerProductGeometry.tendsto_sphericalTriangleAngle_scale_zero`,
  `InnerProductGeometry.euclideanTriangleAngle_lt_sphericalTriangleAngle`,
  `InnerProductGeometry.spherical_projection_deficit_pos`: scaling, Toponogov, projection deficit.
- `InnerProductGeometry.sphericalTriangleAngle_pi_div_three_lt_pi_div_two`,
  `InnerProductGeometry.not_isSphericalTriangleSides_three_pi_div_four`,
  `InnerProductGeometry.exists_exp_scale_lt_pi_not_isSphericalTriangleSides`: concrete witnesses.

## References

* Roman Prosanov, *Dual metrics on the boundary of strictly polyhedral hyperbolic 3-manifolds*,
  arXiv:2203.16971 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Real Set
open scoped Topology RealInnerProductSpace

/-! ### 1. Admissible spherical triangle side lengths, realizability, and half-angle formulas -/

namespace InnerProductGeometry

/-- Predicate characterizing triples `(a, b, c)` of real numbers that occur as the geodesic side
lengths of a nondegenerate spherical triangle on the unit sphere: all three sides are strictly
positive, satisfy all three strict triangle inequalities, and have perimeter `< 2 * π`. -/
def IsSphericalTriangleSides (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a < b + c ∧ b < c + a ∧ a + b + c < 2 * Real.pi

/-- Definitional unfolding of `InnerProductGeometry.IsSphericalTriangleSides`. -/
theorem isSphericalTriangleSides_def (a b c : ℝ) :
    IsSphericalTriangleSides a b c =
      (0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a < b + c ∧ b < c + a ∧ a + b + c < 2 * Real.pi) := rfl

@[simp, grind =]
theorem isSphericalTriangleSides_iff {a b c : ℝ} :
    IsSphericalTriangleSides a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a < b + c ∧ b < c + a ∧ a + b + c < 2 * Real.pi := Iff.rfl

/-- Swapping the first two side lengths preserves `IsSphericalTriangleSides`. -/
theorem IsSphericalTriangleSides.symm_ab {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    IsSphericalTriangleSides b a c := by
  obtain ⟨ha, hb, hc, hab, hbc, hca, hsum⟩ := h
  exact ⟨hb, ha, hc, by linarith, by linarith, by linarith, by linarith⟩

/-- Swapping the last two side lengths preserves `IsSphericalTriangleSides`. -/
theorem IsSphericalTriangleSides.symm_bc {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    IsSphericalTriangleSides a c b := by
  obtain ⟨ha, hb, hc, hab, hbc, hca, hsum⟩ := h
  exact ⟨ha, hc, hb, by linarith, by linarith, by linarith, by linarith⟩

/-- Cyclic permutation `(a, b, c) ↦ (b, c, a)` preserves `IsSphericalTriangleSides`. -/
theorem IsSphericalTriangleSides.cycle {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    IsSphericalTriangleSides b c a := by
  obtain ⟨ha, hb, hc, hab, hbc, hca, hsum⟩ := h
  exact ⟨hb, hc, ha, by linarith, by linarith, by linarith, by linarith⟩

/-- Every admissible spherical triangle side triple automatically has all three side lengths
strictly less than `π`. -/
theorem IsSphericalTriangleSides.lt_pi {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    a < π ∧ b < π ∧ c < π := by
  obtain ⟨_, _, _, hab, hbc, hca, hsum⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Uniform scaling `(a, b, c) ↦ (t * a, t * b, t * c)` preserves `IsSphericalTriangleSides`
whenever `0 < t` and `t * (a + b + c) < 2 * π`. -/
theorem IsSphericalTriangleSides.scale {a b c t : ℝ} (h : IsSphericalTriangleSides a b c)
    (ht₀ : 0 < t) (ht₁ : t * (a + b + c) < 2 * π) :
    IsSphericalTriangleSides (t * a) (t * b) (t * c) := by
  obtain ⟨ha, hb, hc, hab, hbc, hca, _⟩ := h
  exact ⟨mul_pos ht₀ ha, mul_pos ht₀ hb, mul_pos ht₀ hc,
    by nlinarith, by nlinarith, by nlinarith, by linarith⟩

private lemma cos_sub_cos_sum_semiperim (a b c : ℝ) :
    let s := (a + b + c) / 2
    cos c - cos (a + b) = 2 * sin s * sin (s - c) ∧
    cos (a - b) - cos c = 2 * sin (s - a) * sin (s - b) := by
  intro s; refine ⟨?_, ?_⟩
  · have hc : c = s - (s - c) := by dsimp [s]; ring
    have hab : a + b = s + (s - c) := by dsimp [s]; ring
    conv_lhs => rw [hc, hab, cos_sub, cos_add]
    ring
  · have hab : a - b = (s - b) - (s - a) := by dsimp [s]; ring
    have hc : c = (s - b) + (s - a) := by dsimp [s]; ring
    conv_lhs => rw [hab, hc, cos_sub, cos_add]
    ring

/-- **Heron factorization of the $3 \times 3$ unit-diagonal cosine Gram determinant** in terms of
the semiperimeter $s = (a + b + c) / 2$. -/
theorem gram_det_cos_eq_four_mul_sin (a b c : ℝ) :
    let s := (a + b + c) / 2
    1 + 2 * cos a * cos b * cos c - cos a ^ 2 - cos b ^ 2 - cos c ^ 2 =
      4 * sin s * sin (s - a) * sin (s - b) * sin (s - c) := by
  intro s; obtain ⟨h1, h2⟩ := cos_sub_cos_sum_semiperim a b c
  have hprod : (cos c - cos (a + b)) * (cos (a - b) - cos c) =
      1 + 2 * cos a * cos b * cos c - cos a ^ 2 - cos b ^ 2 - cos c ^ 2 := by
    rw [cos_add, cos_sub]
    linear_combination (1 - cos b ^ 2) * sin_sq_add_cos_sq a + sin a ^ 2 * sin_sq_add_cos_sq b
  rw [← hprod, h1, h2]; ring

private lemma semiperim_factors_mem_Ioo {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    let s := (a + b + c) / 2
    s ∈ Ioo 0 π ∧ s - a ∈ Ioo 0 π ∧ s - b ∈ Ioo 0 π ∧ s - c ∈ Ioo 0 π := by
  obtain ⟨ha, hb, hc, hab, hbc, hca, hsum⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma linearIndependent_neg_first {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v w : E} (h : LinearIndependent ℝ ![u, v, w]) : LinearIndependent ℝ ![-u, v, w] := by
  rw [Fintype.linearIndependent_iff] at h ⊢; intro g hg i
  have hg' : ∑ j : Fin 3, (![-g 0, g 1, g 2] j) • (![u, v, w] j) = 0 := by
    simpa [Fin.sum_univ_three, neg_smul, smul_neg] using hg
  fin_cases i
  · exact neg_eq_zero.mp (h _ hg' 0)
  · exact h _ hg' 1
  · exact h _ hg' 2

private lemma linearIndependent_cycle3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v w : E} (h : LinearIndependent ℝ ![u, v, w]) : LinearIndependent ℝ ![v, w, u] := by
  convert h.comp ![1, 2, 0] (by decide) using 1; ext i; fin_cases i <;> rfl

/-- Any three linearly independent vectors in a real inner product space determine an admissible
spherical triangle side triple `(angle v w, angle w u, angle u v)`. -/
theorem IsSphericalTriangleSides.of_linearIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v w : E} (h : LinearIndependent ℝ ![u, v, w]) :
    IsSphericalTriangleSides (angle v w) (angle w u) (angle u v) := by
  have hsum := spherical_triangle_perimeter_lt_two_pi u v w h
  have htri : ∀ x y z : E, LinearIndependent ℝ ![x, y, z] → angle y z < angle z x + angle x y := by
    intro x y z hxyz
    have hp := spherical_triangle_perimeter_lt_two_pi (-x) y z (linearIndependent_neg_first hxyz)
    rw [angle_neg_right z x, angle_neg_left x y] at hp; linarith
  have hbc := htri u v w h; have hca := htri v w u (linearIndependent_cycle3 h)
  have hab := htri w u v (linearIndependent_cycle3 (linearIndependent_cycle3 h))
  exact ⟨by linarith, by linarith, by linarith, hab, hbc, hca, hsum⟩

/-- **Realization of admissible spherical triangle side triples on $S^2$** by positively oriented
linearly independent unit vectors `A, B, C` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem IsSphericalTriangleSides.exists_sphere_triangle {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < EuclideanSpace.tripleProd A.val B.val C.val ∧ LinearIndependent ℝ ![A.val, B.val, C.val] ∧
      angle B.val C.val = a ∧ angle C.val A.val = b ∧ angle A.val B.val = c := by
  have ⟨ha₀, hb₀, hc₀, _, _, _, _⟩ := h; have ⟨ha₁, hb₁, hc₁⟩ := h.lt_pi
  have ⟨hs, hsa, hsb, hsc⟩ := semiperim_factors_mem_Ioo h
  have hcos_c : cos c ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by simpa using strictAntiOn_cos ⟨hc₀.le, hc₁.le⟩ ⟨pi_pos.le, le_rfl⟩ hc₁,
     by simpa using strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hc₀.le, hc₁.le⟩ hc₀⟩
  have hΔ : 0 < 1 + 2 * cos a * cos b * cos c - cos a ^ 2 - cos b ^ 2 - cos c ^ 2 := by
    rw [gram_det_cos_eq_four_mul_sin]
    have := sin_pos_of_mem_Ioo hs; have := sin_pos_of_mem_Ioo hsa
    have := sin_pos_of_mem_Ioo hsb; have := sin_pos_of_mem_Ioo hsc; positivity
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀, hBC, hCA, hAB, htp, hli⟩ :=
    exists_unit_vectors_inner_eq hcos_c hΔ
  have hang : ∀ (X Y : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖X‖ = 1 → ‖Y‖ = 1 → ⟪X, Y⟫ = cos θ → 0 ≤ θ → θ ≤ π → angle X Y = θ := by
    intro X Y θ hX hY hXY h0 h1
    rw [InnerProductGeometry.angle, hX, hY, mul_one, div_one, hXY, arccos_cos h0 h1]
  exact ⟨⟨A₀, mem_sphere_zero_iff_norm.mpr hA₀⟩, ⟨B₀, mem_sphere_zero_iff_norm.mpr hB₀⟩,
    ⟨C₀, mem_sphere_zero_iff_norm.mpr hC₀⟩, htp, hli,
    hang B₀ C₀ a hB₀ hC₀ hBC ha₀.le ha₁.le, hang C₀ A₀ b hC₀ hA₀ hCA hb₀.le hb₁.le,
    hang A₀ B₀ c hA₀ hB₀ hAB hc₀.le hc₁.le⟩

/-- **Necessary and sufficient side-length characterization of spherical triangles on $S^2$.** -/
theorem isSphericalTriangleSides_iff_exists_sphere_triangle {a b c : ℝ} :
    IsSphericalTriangleSides a b c ↔
      ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        LinearIndependent ℝ ![A.val, B.val, C.val] ∧
        angle B.val C.val = a ∧ angle C.val A.val = b ∧ angle A.val B.val = c := by
  refine ⟨fun h ↦ ?_, fun ⟨A, B, C, hli, ha, hb, hc⟩ ↦ ha ▸ hb ▸ hc ▸ .of_linearIndependent hli⟩
  obtain ⟨A, B, C, _, hli, ha, hb, hc⟩ := h.exists_sphere_triangle
  exact ⟨A, B, C, hli, ha, hb, hc⟩

/-- The intrinsic **spherical triangle angle** opposite side `c` in a spherical triangle with
geodesic side lengths `(a, b, c)` on the unit sphere, given by the spherical law of cosines. -/
noncomputable def sphericalTriangleAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((Real.cos c - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b))

/-- Definitional unfolding of `InnerProductGeometry.sphericalTriangleAngle`. -/
theorem sphericalTriangleAngle_def (a b c : ℝ) :
    sphericalTriangleAngle a b c =
      Real.arccos ((Real.cos c - Real.cos a * Real.cos b) / (Real.sin a * Real.sin b)) := rfl

/-- Symmetry of `sphericalTriangleAngle` in its two adjacent side lengths `(a, b)`. -/
theorem sphericalTriangleAngle_comm (a b c : ℝ) :
    sphericalTriangleAngle b a c = sphericalTriangleAngle a b c := by
  rw [sphericalTriangleAngle_def, sphericalTriangleAngle_def, mul_comm (cos b) (cos a),
    mul_comm (sin b) (sin a)]

private lemma spherical_cos_quotient_diffs {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    let s := (a + b + c) / 2
    let q := (cos c - cos a * cos b) / (sin a * sin b)
    0 < sin a * sin b ∧ 1 - q = 2 * (sin (s - a) * sin (s - b)) / (sin a * sin b) ∧
    1 + q = 2 * (sin s * sin (s - c)) / (sin a * sin b) ∧ -1 < q ∧ q < 1 := by
  intro s q; have ⟨ha₀, hb₀, _, _, _, _, _⟩ := h; have ⟨ha₁, hb₁, _⟩ := h.lt_pi
  have ⟨hs, hsa, hsb, hsc⟩ := semiperim_factors_mem_Ioo h
  obtain ⟨hc1, hc2⟩ := cos_sub_cos_sum_semiperim a b c
  have hsab : 0 < sin a * sin b :=
    mul_pos (sin_pos_of_pos_of_lt_pi ha₀ ha₁) (sin_pos_of_pos_of_lt_pi hb₀ hb₁)
  have h1sub : 1 - q = 2 * (sin (s - a) * sin (s - b)) / (sin a * sin b) := by
    dsimp [q, s]; rw [one_sub_div hsab.ne', show sin a * sin b - (cos c - cos a * cos b) =
      cos (a - b) - cos c by rw [cos_sub]; ring]
    congr 1; linarith [hc2]
  have h1add : 1 + q = 2 * (sin s * sin (s - c)) / (sin a * sin b) := by
    dsimp [q, s]; rw [one_add_div hsab.ne', show sin a * sin b + (cos c - cos a * cos b) =
      cos c - cos (a + b) by rw [cos_add]; ring]
    congr 1; linarith [hc1]
  have hpos_sub : 0 < 1 - q := by
    rw [h1sub]; have := sin_pos_of_mem_Ioo hsa; have := sin_pos_of_mem_Ioo hsb; positivity
  have hpos_add : 0 < 1 + q := by
    rw [h1add]; have := sin_pos_of_mem_Ioo hs; have := sin_pos_of_mem_Ioo hsc; positivity
  exact ⟨hsab, h1sub, h1add, by linarith, by linarith⟩

/-- Every interior angle of an admissible spherical triangle is strictly positive. -/
theorem sphericalTriangleAngle_pos {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    0 < sphericalTriangleAngle a b c :=
  arccos_pos.mpr (spherical_cos_quotient_diffs h).2.2.2.2

/-- Every interior angle of an admissible spherical triangle is strictly less than `π`. -/
theorem sphericalTriangleAngle_lt_pi {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    sphericalTriangleAngle a b c < π :=
  arccos_lt_pi.mpr (spherical_cos_quotient_diffs h).2.2.2.1

/-- Spherical law of cosines for `sphericalTriangleAngle`. -/
theorem cos_sphericalTriangleAngle {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    cos (sphericalTriangleAngle a b c) = (cos c - cos a * cos b) / (sin a * sin b) := by
  obtain ⟨_, _, _, h1, h2⟩ := spherical_cos_quotient_diffs h
  exact cos_arccos h1.le h2.le

/-- On `Metric.sphere (0 : E) 1`, the tangent-projection angle `sphericalAngle A C B` agrees with
`sphericalTriangleAngle (angle B.1 C.1) (angle C.1 A.1) (angle A.1 B.1)`. -/
theorem sphericalAngle_eq_sphericalTriangleAngle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B C : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![A.val, B.val, C.val]) :
    sphericalAngle A C B =
      sphericalTriangleAngle (angle B.val C.val) (angle C.val A.val) (angle A.val B.val) := by
  have hsides := IsSphericalTriangleSides.of_linearIndependent hli
  have ⟨ha₀, hb₀, _, _, _, _, _⟩ := hsides; have ⟨ha₁, hb₁, _⟩ := hsides.lt_pi
  have hsab : 0 < sin (angle B.val C.val) * sin (angle C.val A.val) :=
    mul_pos (sin_pos_of_pos_of_lt_pi ha₀ ha₁) (sin_pos_of_pos_of_lt_pi hb₀ hb₁)
  have hlaw := (spherical_law_of_cosines A.val B.val C.val (mem_sphere_zero_iff_norm.mp A.property)
    (mem_sphere_zero_iff_norm.mp B.property) (mem_sphere_zero_iff_norm.mp C.property) hli
    (angle B.val C.val) (angle C.val A.val) (angle A.val B.val)
    (sphericalAngle B A C) (sphericalAngle C B A) (sphericalAngle A C B)
    rfl (angle_comm C.val A.val) rfl (sphericalAngle_def B A C)
    (by rw [sphericalAngle_comm, sphericalAngle_def]) (sphericalAngle_def A C B)).2.2.1
  have hquot : (cos (angle A.val B.val) - cos (angle B.val C.val) * cos (angle C.val A.val)) /
      (sin (angle B.val C.val) * sin (angle C.val A.val)) = cos (sphericalAngle A C B) := by
    rw [div_eq_iff hsab.ne']; linarith
  rw [sphericalTriangleAngle_def, hquot,
    arccos_cos (sphericalAngle_def A C B ▸ angle_nonneg _ _)
      (sphericalAngle_def A C B ▸ angle_le_pi _ _)]

private lemma tan_half_sq_of_mem_Ioo {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    tan (θ / 2) ^ 2 = (1 - cos θ) / (1 + cos θ) := by
  have hc_pos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin2 : 2 * sin (θ / 2) ^ 2 = 1 - cos θ := by
    have h := cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [sin_sq_add_cos_sq (θ / 2)]
  have hcos2 : 2 * cos (θ / 2) ^ 2 = 1 + cos θ := by
    have h := cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith
  rw [tan_eq_sin_div_cos, div_pow, ← hsin2, ← hcos2]; field_simp [hc_pos.ne']

private lemma two_mul_div_div_two_mul_div (A B : ℝ) {D : ℝ} (hD : D ≠ 0) :
    (2 * A / D) / (2 * B / D) = A / B := by
  rw [div_div_div_cancel_right₀ hD, mul_div_mul_left _ _ two_ne_zero]

/-- **Spherical half-angle tangent formula** in terms of the semiperimeter `s = (a + b + c) / 2`. -/
theorem tan_sphericalTriangleAngle_div_two_sq {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    let s := (a + b + c) / 2
    tan (sphericalTriangleAngle a b c / 2) ^ 2 =
      (sin (s - a) * sin (s - b)) / (sin s * sin (s - c)) := by
  intro s; obtain ⟨hsab, h1sub, h1add, _, _⟩ := spherical_cos_quotient_diffs h
  rw [tan_half_sq_of_mem_Ioo (sphericalTriangleAngle_pos h) (sphericalTriangleAngle_lt_pi h),
    cos_sphericalTriangleAngle h, h1sub, h1add]
  exact two_mul_div_div_two_mul_div _ _ hsab.ne'

/-- The intrinsic **Euclidean triangle angle** opposite side `c` in a Euclidean triangle with side
lengths `(a, b, c)`, given by the Euclidean law of cosines. -/
noncomputable def euclideanTriangleAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

/-- Definitional unfolding of `InnerProductGeometry.euclideanTriangleAngle`. -/
theorem euclideanTriangleAngle_def (a b c : ℝ) :
    euclideanTriangleAngle a b c = Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) := rfl

/-- Symmetry of `euclideanTriangleAngle` in its two adjacent side lengths `(a, b)`. -/
theorem euclideanTriangleAngle_comm (a b c : ℝ) :
    euclideanTriangleAngle b a c = euclideanTriangleAngle a b c := by
  rw [euclideanTriangleAngle_def, euclideanTriangleAngle_def]; congr 1; ring

/-- Scale invariance of `euclideanTriangleAngle` under multiplication by any nonzero scalar. -/
theorem euclideanTriangleAngle_mul_left {t : ℝ} (ht : t ≠ 0) (a b c : ℝ) :
    euclideanTriangleAngle (t * a) (t * b) (t * c) = euclideanTriangleAngle a b c := by
  rw [euclideanTriangleAngle_def, euclideanTriangleAngle_def]; congr 1
  have hnum : (t * a) ^ 2 + (t * b) ^ 2 - (t * c) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2) := by ring
  have hden : 2 * (t * a) * (t * b) = t ^ 2 * (2 * a * b) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

private lemma euclidean_cos_quotient_diffs {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    let s := (a + b + c) / 2
    let q := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
    1 - q = 2 * ((s - a) * (s - b)) / (a * b) ∧ 1 + q = 2 * (s * (s - c)) / (a * b) ∧
    -1 < q ∧ q < 1 := by
  intro s q; have hab_pos : 0 < a * b := mul_pos ha hb
  have h2ab_ne : 2 * a * b ≠ 0 := by positivity
  have h1sub : 1 - q = 2 * ((s - a) * (s - b)) / (a * b) := by
    dsimp [q, s]; field_simp [hab_pos.ne', h2ab_ne]; ring
  have h1add : 1 + q = 2 * (s * (s - c)) / (a * b) := by
    dsimp [q, s]; field_simp [hab_pos.ne', h2ab_ne]; ring
  have ⟨hs, hsa, hsb, hsc⟩ : 0 < s ∧ 0 < s - a ∧ 0 < s - b ∧ 0 < s - c := by
    dsimp [s]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hpos_sub : 0 < 1 - q := by rw [h1sub]; positivity
  have hpos_add : 0 < 1 + q := by rw [h1add]; positivity
  exact ⟨h1sub, h1add, by linarith, by linarith⟩

/-- Every interior angle of a nondegenerate Euclidean triangle is strictly positive. -/
theorem euclideanTriangleAngle_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < euclideanTriangleAngle a b c :=
  arccos_pos.mpr (euclidean_cos_quotient_diffs ha hb hab hbc hca).2.2.2

/-- Every interior angle of a nondegenerate Euclidean triangle is strictly less than `π`. -/
theorem euclideanTriangleAngle_lt_pi {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    euclideanTriangleAngle a b c < π :=
  arccos_lt_pi.mpr (euclidean_cos_quotient_diffs ha hb hab hbc hca).2.2.1

/-- Euclidean law of cosines for `euclideanTriangleAngle`. -/
theorem cos_euclideanTriangleAngle {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    cos (euclideanTriangleAngle a b c) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
  obtain ⟨_, _, h1, h2⟩ := euclidean_cos_quotient_diffs ha hb hab hbc hca
  exact cos_arccos h1.le h2.le

/-- **Euclidean half-angle tangent formula** in terms of the semiperimeter `s = (a + b + c) / 2`. -/
theorem tan_euclideanTriangleAngle_div_two_sq {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    let s := (a + b + c) / 2
    tan (euclideanTriangleAngle a b c / 2) ^ 2 = ((s - a) * (s - b)) / (s * (s - c)) := by
  intro s; obtain ⟨h1sub, h1add, _, _⟩ := euclidean_cos_quotient_diffs ha hb hab hbc hca
  rw [tan_half_sq_of_mem_Ioo (euclideanTriangleAngle_pos ha hb hab hbc hca)
      (euclideanTriangleAngle_lt_pi ha hb hab hbc hca),
    cos_euclideanTriangleAngle ha hb hab hbc hca, h1sub, h1add]
  exact two_mul_div_div_two_mul_div _ _ (mul_pos ha hb).ne'

end InnerProductGeometry

/-! ### 2. Calculus and strict concavity of `x ↦ x * cot x` on `[0, π)` -/

namespace Real

/-- The regularized trigonometric cotangent symbol $\psi(x) = x \cot x = x \cos x / \sin x$ for
$x \ne 0$, extended continuously across the origin by $\psi(0) = 1$. -/
noncomputable def mulCot (x : ℝ) : ℝ :=
  if x = 0 then 1 else x * Real.cos x / Real.sin x

/-- Definitional unfolding of `Real.mulCot`. -/
theorem mulCot_def (x : ℝ) : mulCot x = if x = 0 then 1 else x * cos x / sin x := rfl

@[simp, grind =]
theorem mulCot_zero : mulCot 0 = 1 := by simp [mulCot_def]

/-- Quotient formula `Real.mulCot x = x * cos x / sin x` away from the origin. -/
theorem mulCot_of_ne_zero {x : ℝ} (hx : x ≠ 0) : mulCot x = x * cos x / sin x := by
  simp [mulCot_def, hx]

/-- Identification `Real.mulCot x = x * cot x` away from the origin. -/
theorem mulCot_eq_mul_cot {x : ℝ} (hx : x ≠ 0) : mulCot x = x * cot x := by
  rw [mulCot_of_ne_zero hx, cot_eq_cos_div_sin, mul_div_assoc]

@[simp, grind =]
theorem mulCot_neg (x : ℝ) : mulCot (-x) = mulCot x := by
  rcases eq_or_ne x 0 with rfl | hx <;> simp [mulCot_def, *]

@[simp, grind =]
theorem mulCot_pi_div_two : mulCot (π / 2) = 0 := by
  rw [mulCot_of_ne_zero pi_div_two_pos.ne', cos_pi_div_two, mul_zero, zero_div]

/-- Global factorization `Real.mulCot x = cos x / sinc x` valid for every real `x`. -/
theorem mulCot_eq_cos_div_sinc (x : ℝ) : mulCot x = cos x / sinc x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [mulCot_of_ne_zero hx, sinc_of_ne_zero hx, div_div_eq_mul_div, mul_comm]

/-- `Real.mulCot` is continuous at every point of `(-π, π)`. -/
theorem continuousAt_mulCot {x : ℝ} (hx : |x| < π) : ContinuousAt mulCot x := by
  rw [funext mulCot_eq_cos_div_sinc]
  exact continuous_cos.continuousAt.div continuous_sinc.continuousAt (sinc_pos hx).ne'

/-- `Real.mulCot` is continuous on `[0, π)`. -/
theorem continuousOn_mulCot : ContinuousOn mulCot (Ico 0 π) := fun x hx ↦
  (continuousAt_mulCot (by rw [abs_of_nonneg hx.1]; exact hx.2)).continuousWithinAt

/-- Explicit first derivative `HasDerivAt mulCot ((sin x * cos x - x) / sin x ^ 2) x`. -/
theorem hasDerivAt_mulCot {x : ℝ} (hx : x ≠ 0) (hsin : sin x ≠ 0) :
    HasDerivAt mulCot ((sin x * cos x - x) / sin x ^ 2) x := by
  have heq : mulCot =ᶠ[𝓝 x] fun y ↦ y * cos y / sin y :=
    (eventually_ne_nhds hx).mono fun y hy ↦ mulCot_of_ne_zero hy
  have hraw := ((hasDerivAt_id' x).mul (hasDerivAt_cos x)).div (hasDerivAt_sin x) hsin
  refine (hraw.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Pi.mul_apply]; field_simp [hsin]; linear_combination -x * sin_sq_add_cos_sq x

/-- Explicit first derivative `deriv mulCot x = (sin x * cos x - x) / sin x ^ 2`. -/
theorem deriv_mulCot {x : ℝ} (hx : x ≠ 0) (hsin : sin x ≠ 0) :
    deriv mulCot x = (sin x * cos x - x) / sin x ^ 2 :=
  (hasDerivAt_mulCot hx hsin).deriv

/-- On `(0, π)`, `deriv mulCot x < 0`. -/
theorem deriv_mulCot_neg {x : ℝ} (hx : x ∈ Ioo 0 π) : deriv mulCot x < 0 := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [deriv_mulCot hx.1.ne' hsin.ne']
  have h2x : sin (2 * x) < 2 * x := sin_lt (by linarith [hx.1])
  rw [sin_two_mul] at h2x
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hsin)

/-- **`Real.mulCot` is strictly decreasing on `[0, π)`.** -/
theorem strictAntiOn_mulCot : StrictAntiOn mulCot (Ico 0 π) :=
  strictAntiOn_of_deriv_neg (convex_Ico 0 π) continuousOn_mulCot fun _ hx ↦
    deriv_mulCot_neg (by rwa [interior_Ico] at hx)

/-- Explicit second derivative `HasDerivAt (deriv mulCot) (2 * (x * cos x - sin x) / sin x ^ 3) x`.
-/
theorem hasDerivAt_deriv_mulCot {x : ℝ} (hx : x ≠ 0) (hsin : sin x ≠ 0) :
    HasDerivAt (deriv mulCot) (2 * (x * cos x - sin x) / sin x ^ 3) x := by
  have hopen : IsOpen {y : ℝ | y ≠ 0 ∧ sin y ≠ 0} :=
    isOpen_ne.inter (isOpen_ne.preimage continuous_sin)
  have heq : deriv mulCot =ᶠ[𝓝 x] fun y ↦ (sin y * cos y - y) / sin y ^ 2 :=
    eventuallyEq_of_mem (hopen.mem_nhds ⟨hx, hsin⟩) fun y hy ↦ deriv_mulCot hy.1 hy.2
  have hnum := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).sub (hasDerivAt_id' x)
  have hraw := hnum.div ((hasDerivAt_sin x).pow 2) (pow_ne_zero 2 hsin)
  refine (hraw.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  field_simp [hsin]; linear_combination -sin x ^ 2 * sin_sq_add_cos_sq x

/-- Explicit second derivative `(deriv^[2] mulCot) x = 2 * (x * cos x - sin x) / sin x ^ 3`. -/
theorem deriv2_mulCot {x : ℝ} (hx : x ≠ 0) (hsin : sin x ≠ 0) :
    deriv^[2] mulCot x = 2 * (x * cos x - sin x) / sin x ^ 3 := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_mulCot hx hsin).deriv

private lemma mul_cos_sub_sin_neg {x : ℝ} (hx : x ∈ Ioo 0 π) : x * cos x - sin x < 0 := by
  let g : ℝ → ℝ := fun t ↦ t * cos t - sin t
  have hderiv : ∀ t ∈ interior (Icc 0 x), deriv g t < 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hg' : HasDerivAt g (-t * sin t) t :=
      (((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t)).congr_deriv (by ring)
    rw [hg'.deriv]; nlinarith [ht.1, sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hx.2)]
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 x) (by fun_prop) hderiv
  simpa [g] using hanti (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1

/-- On `(0, π)`, `deriv^[2] mulCot x < 0`. -/
theorem deriv2_mulCot_neg {x : ℝ} (hx : x ∈ Ioo 0 π) : deriv^[2] mulCot x < 0 := by
  have hsin : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [deriv2_mulCot hx.1.ne' hsin.ne']
  exact div_neg_of_neg_of_pos (by linarith [mul_cos_sub_sin_neg hx]) (pow_pos hsin 3)

/-- **`Real.mulCot` is strictly concave on `[0, π)`.** -/
theorem strictConcaveOn_mulCot : StrictConcaveOn ℝ (Ico 0 π) mulCot :=
  strictConcaveOn_of_deriv2_neg (convex_Ico 0 π) continuousOn_mulCot fun _ hx ↦
    deriv2_mulCot_neg (by rwa [interior_Ico] at hx)

/-- **Four-point strict inequality for `Real.mulCot`**: for `p, q, r > 0` with `p + q + r < π`,
`mulCot r + mulCot (p + q + r) < mulCot p + mulCot q`. -/
theorem mulCot_add_gt_mulCot_add_of_pos {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hsum : p + q + r < π) :
    mulCot r + mulCot (p + q + r) < mulCot p + mulCot q := by
  set u := p + q; have hu : 0 < u := add_pos hp hq
  have h0_mem : (0 : ℝ) ∈ Ico 0 π := ⟨le_rfl, pi_pos⟩
  have hu_mem : u ∈ Ico 0 π := ⟨hu.le, by linarith⟩
  have hp_conc := strictConcaveOn_mulCot.2 h0_mem hu_mem hu.ne
    (div_pos hq hu) (div_pos hp hu) (by field_simp [hu.ne']; ring)
  have hq_conc := strictConcaveOn_mulCot.2 h0_mem hu_mem hu.ne
    (div_pos hp hu) (div_pos hq hu) (by field_simp [hu.ne']; ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hu.ne'] at hp_conc hq_conc
  have hconc_sum : mulCot 0 + mulCot u < mulCot p + mulCot q := by
    have hadd := add_lt_add hp_conc hq_conc
    have hlhs : q / u * mulCot 0 + p / u * mulCot u + (p / u * mulCot 0 + q / u * mulCot u) =
        ((p + q) / u) * (mulCot 0 + mulCot u) := by ring
    rwa [hlhs, div_self hu.ne', one_mul] at hadd
  have hr_anti := strictAntiOn_mulCot h0_mem ⟨hr.le, by linarith⟩ hr
  have hpqr_anti := strictAntiOn_mulCot hu_mem ⟨by linarith, hsum⟩ (by dsimp [u]; linarith)
  linarith

end Real

/-! ### 3. Strict angle monotonicity under uniform scaling and Toponogov comparison -/

namespace InnerProductGeometry

private lemma scale_mem_iff_lt_two_pi {a b c t : ℝ} (hpos : 0 < a + b + c) :
    t ∈ Ioo 0 (2 * π / (a + b + c)) ↔ 0 < t ∧ t * (a + b + c) < 2 * π :=
  ⟨fun ⟨ht₀, ht₁⟩ ↦ ⟨ht₀, (lt_div_iff₀ hpos).mp ht₁⟩,
   fun ⟨ht₀, ht₁⟩ ↦ ⟨ht₀, (lt_div_iff₀ hpos).mpr ht₁⟩⟩

private lemma hasDerivAt_log_sin_mul {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (htu : t * u < π) :
    HasDerivAt (fun τ ↦ log (sin (τ * u))) (mulCot (t * u) / t) t := by
  have htu_pos : 0 < t * u := mul_pos ht hu
  have hsin_pos : 0 < sin (t * u) := sin_pos_of_pos_of_lt_pi htu_pos htu
  have hlin : HasDerivAt (fun τ ↦ τ * u) u t := by simpa using (hasDerivAt_id' t).mul_const u
  refine (hlin.sin.log hsin_pos.ne').congr_deriv ?_
  rw [mulCot_of_ne_zero htu_pos.ne']; field_simp [ht.ne', hsin_pos.ne']

/-- **Logarithmic derivative of the scaled half-angle tangent square** on
`Set.Ioo 0 (2 * π / (a + b + c))` in terms of `Real.mulCot` at `s = (a + b + c) / 2`. -/
theorem hasDerivAt_log_tan_sphericalTriangleAngle_scale_sq {a b c t : ℝ}
    (h : IsSphericalTriangleSides a b c) (ht : t ∈ Ioo 0 (2 * π / (a + b + c))) :
    let s := (a + b + c) / 2
    HasDerivAt (fun τ ↦ log (tan (sphericalTriangleAngle (τ * a) (τ * b) (τ * c) / 2) ^ 2))
      ((mulCot (t * (s - a)) + mulCot (t * (s - b)) -
        mulCot (t * (s - c)) - mulCot (t * s)) / t) t := by
  intro s; have ⟨ha₀, hb₀, hc₀, _, _, _, _⟩ := h
  have hperim_pos : 0 < a + b + c := by positivity
  have ⟨hs, hsa, hsb, hsc⟩ := semiperim_factors_mem_Ioo h
  have heq : (fun τ ↦ log (tan (sphericalTriangleAngle (τ * a) (τ * b) (τ * c) / 2) ^ 2)) =ᶠ[𝓝 t]
      fun τ ↦ log (sin (τ * (s - a))) + log (sin (τ * (s - b))) -
        log (sin (τ * (s - c))) - log (sin (τ * s)) := by
    refine eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦ ?_
    obtain ⟨hτ₀, hτ₁⟩ := (scale_mem_iff_lt_two_pi hperim_pos).mp hτ
    have htan := tan_sphericalTriangleAngle_div_two_sq (h.scale hτ₀ hτ₁)
    have hsτ : (τ * a + τ * b + τ * c) / 2 = τ * s := by dsimp [s]; ring
    have hsaτ : τ * s - τ * a = τ * (s - a) := by ring
    have hsbτ : τ * s - τ * b = τ * (s - b) := by ring
    have hscτ : τ * s - τ * c = τ * (s - c) := by ring
    dsimp only at htan; rw [hsτ, hsaτ, hsbτ, hscτ] at htan
    have hτs_lt : τ * s < π := by dsimp [s]; linarith
    have hp1 := sin_pos_of_pos_of_lt_pi (mul_pos hτ₀ hsa.1) (by nlinarith [hsa.1, ha₀, hτ₀, hτs_lt])
    have hp2 := sin_pos_of_pos_of_lt_pi (mul_pos hτ₀ hsb.1) (by nlinarith [hsb.1, hb₀, hτ₀, hτs_lt])
    have hp3 := sin_pos_of_pos_of_lt_pi (mul_pos hτ₀ hsc.1) (by nlinarith [hsc.1, hc₀, hτ₀, hτs_lt])
    have hp4 := sin_pos_of_pos_of_lt_pi (mul_pos hτ₀ hs.1) hτs_lt
    rw [htan, log_div (mul_pos hp1 hp2).ne' (mul_pos hp4 hp3).ne',
      log_mul hp1.ne' hp2.ne', log_mul hp4.ne' hp3.ne']; ring
  obtain ⟨ht₀, ht₁⟩ := (scale_mem_iff_lt_two_pi hperim_pos).mp ht
  have hts_lt : t * s < π := by dsimp [s]; linarith
  have hd1 := hasDerivAt_log_sin_mul hsa.1 ht₀ (by nlinarith [hsa.1, ha₀, ht₀, hts_lt])
  have hd2 := hasDerivAt_log_sin_mul hsb.1 ht₀ (by nlinarith [hsb.1, hb₀, ht₀, hts_lt])
  have hd3 := hasDerivAt_log_sin_mul hsc.1 ht₀ (by nlinarith [hsc.1, hc₀, ht₀, hts_lt])
  have hd4 := hasDerivAt_log_sin_mul hs.1 ht₀ hts_lt
  exact (((hd1.add hd2).sub hd3).sub hd4).congr_of_eventuallyEq heq |>.congr_deriv (by ring)

/-- The logarithmic derivative of the scaled half-angle tangent square is strictly positive across
`Set.Ioo 0 (2 * π / (a + b + c))`. -/
theorem deriv_log_tan_sphericalTriangleAngle_scale_sq_pos {a b c t : ℝ}
    (h : IsSphericalTriangleSides a b c) (ht : t ∈ Ioo 0 (2 * π / (a + b + c))) :
    0 < deriv (fun τ ↦ log (tan (sphericalTriangleAngle (τ * a) (τ * b) (τ * c) / 2) ^ 2)) t := by
  rw [(hasDerivAt_log_tan_sphericalTriangleAngle_scale_sq h ht).deriv]
  have ⟨ha₀, hb₀, hc₀, _, _, _, _⟩ := h
  have ⟨hs, hsa, hsb, hsc⟩ := semiperim_factors_mem_Ioo h
  obtain ⟨ht₀, ht₁⟩ := (scale_mem_iff_lt_two_pi (by positivity)).mp ht
  set s := (a + b + c) / 2
  have hpqr_eq : t * (s - a) + t * (s - b) + t * (s - c) = t * s := by dsimp [s]; ring
  have hts_lt : t * s < π := by dsimp [s]; linarith
  have hgt := mulCot_add_gt_mulCot_add_of_pos
    (mul_pos ht₀ hsa.1) (mul_pos ht₀ hsb.1) (mul_pos ht₀ hsc.1) (by linarith)
  rw [hpqr_eq] at hgt; exact div_pos (by linarith) ht₀

private lemma two_mul_arctan_sqrt_tan_half_sq {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < π) :
    2 * arctan (√(tan (θ / 2) ^ 2)) = θ := by
  have htan : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  rw [Real.sqrt_sq htan.le, arctan_tan (by linarith) (by linarith)]; ring

private noncomputable def scaledHalfTanSq (a b c t : ℝ) : ℝ :=
  let s := (a + b + c) / 2
  ((s - a) * sinc (t * (s - a)) * ((s - b) * sinc (t * (s - b)))) /
    (s * sinc (t * s) * ((s - c) * sinc (t * (s - c))))

private lemma mul_sinc_eq_sin (y : ℝ) : y * sinc y = sin y := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [sinc_of_ne_zero hy, mul_div_cancel₀ _ hy]

private lemma scaledHalfTanSq_zero (a b c : ℝ) :
    scaledHalfTanSq a b c 0 =
      (((a + b + c) / 2 - a) * ((a + b + c) / 2 - b)) /
        (((a + b + c) / 2) * ((a + b + c) / 2 - c)) := by simp [scaledHalfTanSq]

private lemma scaledHalfTanSq_eq_tan_sq {a b c t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a)
    (ht : t ∈ Ioo 0 (2 * π / (a + b + c))) :
    scaledHalfTanSq a b c t = tan (sphericalTriangleAngle (t * a) (t * b) (t * c) / 2) ^ 2 := by
  obtain ⟨ht₀, ht₁⟩ := (scale_mem_iff_lt_two_pi (by positivity)).mp ht
  have hscale : IsSphericalTriangleSides (t * a) (t * b) (t * c) :=
    ⟨mul_pos ht₀ ha, mul_pos ht₀ hb, mul_pos ht₀ hc,
      by nlinarith, by nlinarith, by nlinarith, by linarith⟩
  have htan := tan_sphericalTriangleAngle_div_two_sq hscale
  set s := (a + b + c) / 2
  have hsτ : (t * a + t * b + t * c) / 2 = t * s := by dsimp [s]; ring
  have hsaτ : t * s - t * a = t * (s - a) := by ring
  have hsbτ : t * s - t * b = t * (s - b) := by ring
  have hscτ : t * s - t * c = t * (s - c) := by ring
  dsimp only at htan
  rw [hsτ, hsaτ, hsbτ, hscτ, ← mul_sinc_eq_sin (t * (s - a)), ← mul_sinc_eq_sin (t * (s - b)),
    ← mul_sinc_eq_sin (t * s), ← mul_sinc_eq_sin (t * (s - c))] at htan
  rw [htan, scaledHalfTanSq]
  have hnum : t * (s - a) * sinc (t * (s - a)) * (t * (s - b) * sinc (t * (s - b))) =
      t ^ 2 * ((s - a) * sinc (t * (s - a)) * ((s - b) * sinc (t * (s - b)))) := by ring
  have hden : t * s * sinc (t * s) * (t * (s - c) * sinc (t * (s - c))) =
      t ^ 2 * (s * sinc (t * s) * ((s - c) * sinc (t * (s - c)))) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 ht₀.ne')]

private lemma scaledHalfTanSq_pos_and_continuousAt {a b c t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a)
    (ht : t ∈ Ico 0 (2 * π / (a + b + c))) :
    0 < scaledHalfTanSq a b c t ∧ ContinuousAt (scaledHalfTanSq a b c) t := by
  have ht_mul : t * (a + b + c) < 2 * π := (lt_div_iff₀ (by positivity)).mp ht.2
  set s := (a + b + c) / 2
  have ⟨hs, hsa, hsb, hsc⟩ : 0 < s ∧ 0 < s - a ∧ 0 < s - b ∧ 0 < s - c := by
    dsimp [s]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have habs : ∀ u : ℝ, 0 < u → u ≤ s → |t * u| < π := fun u hu hus ↦ by
    rw [abs_of_nonneg (mul_nonneg ht.1 hu.le)]
    have h1 : t * u ≤ t * s := mul_le_mul_of_nonneg_left hus ht.1
    dsimp [s] at *; linarith
  have := sinc_pos (habs s hs le_rfl); have := sinc_pos (habs (s - a) hsa (by linarith))
  have := sinc_pos (habs (s - b) hsb (by linarith))
  have := sinc_pos (habs (s - c) hsc (by linarith))
  have hden_pos : 0 < s * sinc (t * s) * ((s - c) * sinc (t * (s - c))) := by positivity
  refine ⟨div_pos (by positivity) hden_pos, ?_⟩
  unfold scaledHalfTanSq; exact ContinuousAt.div (by fun_prop) (by fun_prop) hden_pos.ne'

private lemma strictMonoOn_log_scaledHalfTanSq {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    StrictMonoOn (fun t ↦ log (scaledHalfTanSq a b c t)) (Ico 0 (2 * π / (a + b + c))) := by
  have ⟨ha, hb, hc, hab, hbc, hca, _⟩ := h
  have hcont : ContinuousOn (fun t ↦ log (scaledHalfTanSq a b c t))
      (Ico 0 (2 * π / (a + b + c))) := fun t ht ↦ by
    obtain ⟨hpos, hct⟩ := scaledHalfTanSq_pos_and_continuousAt ha hb hc hab hbc hca ht
    exact (hct.log hpos.ne').continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (2 * π / (a + b + c))) hcont fun t ht ↦ ?_
  rw [interior_Ico] at ht
  have heq : (fun τ ↦ log (scaledHalfTanSq a b c τ)) =ᶠ[𝓝 t]
      fun τ ↦ log (tan (sphericalTriangleAngle (τ * a) (τ * b) (τ * c) / 2) ^ 2) :=
    eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ ↦
      congrArg log (scaledHalfTanSq_eq_tan_sq ha hb hc hab hbc hca hτ)
  rw [heq.deriv_eq]; exact deriv_log_tan_sphericalTriangleAngle_scale_sq_pos h ht

/-- **Strict monotonicity of spherical triangle angles under uniform side-length scaling** on
`Set.Ioo 0 (2 * π / (a + b + c))`. -/
theorem strictMonoOn_sphericalTriangleAngle_scale {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    StrictMonoOn (fun t ↦ sphericalTriangleAngle (t * a) (t * b) (t * c))
      (Ioo 0 (2 * π / (a + b + c))) := by
  have ⟨ha, hb, hc, hab, hbc, hca, _⟩ := h
  have hperim_pos : 0 < a + b + c := by positivity
  intro t₁ ht₁ t₂ ht₂ hlt; dsimp only
  have hlog := strictMonoOn_log_scaledHalfTanSq h
    (Ioo_subset_Ico_self ht₁) (Ioo_subset_Ico_self ht₂) hlt
  obtain ⟨hp₁, _⟩ := scaledHalfTanSq_pos_and_continuousAt ha hb hc hab hbc hca
    (Ioo_subset_Ico_self ht₁)
  obtain ⟨hp₂, _⟩ := scaledHalfTanSq_pos_and_continuousAt ha hb hc hab hbc hca
    (Ioo_subset_Ico_self ht₂)
  have hg_lt := (log_lt_log_iff hp₁ hp₂).mp hlog
  obtain ⟨ht₁0, ht₁_lt⟩ := (scale_mem_iff_lt_two_pi hperim_pos).mp ht₁
  obtain ⟨ht₂0, ht₂_lt⟩ := (scale_mem_iff_lt_two_pi hperim_pos).mp ht₂
  have hs₁ := h.scale ht₁0 ht₁_lt; have hs₂ := h.scale ht₂0 ht₂_lt
  rw [← two_mul_arctan_sqrt_tan_half_sq (sphericalTriangleAngle_pos hs₁)
        (sphericalTriangleAngle_lt_pi hs₁),
      ← two_mul_arctan_sqrt_tan_half_sq (sphericalTriangleAngle_pos hs₂)
        (sphericalTriangleAngle_lt_pi hs₂),
      ← scaledHalfTanSq_eq_tan_sq ha hb hc hab hbc hca ht₁,
      ← scaledHalfTanSq_eq_tan_sq ha hb hc hab hbc hca ht₂]
  exact mul_lt_mul_of_pos_left (arctan_strictMono (Real.sqrt_lt_sqrt hp₁.le hg_lt)) two_pos

/-- Scaling all sides by `t > 1` with `t * (a + b + c) < 2 * π` strictly increases the angle. -/
theorem sphericalTriangleAngle_lt_scale {a b c t : ℝ} (h : IsSphericalTriangleSides a b c)
    (ht₁ : 1 < t) (ht₂ : t * (a + b + c) < 2 * π) :
    sphericalTriangleAngle a b c < sphericalTriangleAngle (t * a) (t * b) (t * c) := by
  have ⟨ha, hb, hc, _, _, _, hsum⟩ := h
  have hperim_pos : 0 < a + b + c := by positivity
  have h1_mem := (scale_mem_iff_lt_two_pi hperim_pos).mpr ⟨one_pos, by simpa using hsum⟩
  have ht_mem := (scale_mem_iff_lt_two_pi hperim_pos).mpr ⟨zero_lt_one.trans ht₁, ht₂⟩
  simpa using strictMonoOn_sphericalTriangleAngle_scale h h1_mem ht_mem ht₁

/-- Scaling all sides by `t ≥ 1` with `t * (a + b + c) < 2 * π` weakly increases the angle. -/
theorem sphericalTriangleAngle_le_scale {a b c t : ℝ} (h : IsSphericalTriangleSides a b c)
    (ht₁ : 1 ≤ t) (ht₂ : t * (a + b + c) < 2 * π) :
    sphericalTriangleAngle a b c ≤ sphericalTriangleAngle (t * a) (t * b) (t * c) := by
  rcases eq_or_lt_of_le ht₁ with rfl | hlt; · simp
  exact (sphericalTriangleAngle_lt_scale h hlt ht₂).le

/-- **Strict exponential side-scaling monotonicity for all three spherical angles**: for `0 < u`
with `exp u * (a + b + c) < 2 * π`, all three angles strictly increase. -/
theorem sphericalTriangleAngle_lt_exp_scale {a b c u : ℝ} (h : IsSphericalTriangleSides a b c)
    (hu : 0 < u) (hexp : exp u * (a + b + c) < 2 * π) :
    sphericalTriangleAngle a b c < sphericalTriangleAngle (exp u * a) (exp u * b) (exp u * c) ∧
    sphericalTriangleAngle b c a < sphericalTriangleAngle (exp u * b) (exp u * c) (exp u * a) ∧
    sphericalTriangleAngle c a b < sphericalTriangleAngle (exp u * c) (exp u * a) (exp u * b) := by
  have h1 : 1 < exp u := one_lt_exp_iff.mpr hu
  exact ⟨sphericalTriangleAngle_lt_scale h h1 hexp,
    sphericalTriangleAngle_lt_scale h.cycle h1 (by linarith),
    sphericalTriangleAngle_lt_scale h.cycle.cycle h1 (by linarith)⟩

/-- Weak exponential side-scaling monotonicity for all three spherical angles when `0 ≤ u` and
`exp u * (a + b + c) < 2 * π`. -/
theorem sphericalTriangleAngle_le_exp_scale {a b c u : ℝ} (h : IsSphericalTriangleSides a b c)
    (hu : 0 ≤ u) (hexp : exp u * (a + b + c) < 2 * π) :
    sphericalTriangleAngle a b c ≤ sphericalTriangleAngle (exp u * a) (exp u * b) (exp u * c) ∧
    sphericalTriangleAngle b c a ≤ sphericalTriangleAngle (exp u * b) (exp u * c) (exp u * a) ∧
    sphericalTriangleAngle c a b ≤ sphericalTriangleAngle (exp u * c) (exp u * a) (exp u * b) := by
  have h1 : 1 ≤ exp u := one_le_exp hu
  exact ⟨sphericalTriangleAngle_le_scale h h1 hexp,
    sphericalTriangleAngle_le_scale h.cycle h1 (by linarith),
    sphericalTriangleAngle_le_scale h.cycle.cycle h1 (by linarith)⟩

/-- **Euclidean blow-up limit ($t \to 0^+$)** of `sphericalTriangleAngle (t * a) (t * b) (t * c)` to
`euclideanTriangleAngle a b c`. -/
theorem tendsto_sphericalTriangleAngle_scale_zero {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    Tendsto (fun t ↦ sphericalTriangleAngle (t * a) (t * b) (t * c)) (𝓝[>] 0)
      (𝓝 (euclideanTriangleAngle a b c)) := by
  have hperim_pos : 0 < a + b + c := by positivity
  have hupper_pos : 0 < 2 * π / (a + b + c) := by positivity
  obtain ⟨_, hct0⟩ := scaledHalfTanSq_pos_and_continuousAt ha hb hc hab hbc hca ⟨le_rfl, hupper_pos⟩
  have hcont : ContinuousAt (fun t ↦ 2 * arctan (√(scaledHalfTanSq a b c t))) 0 :=
    continuousAt_const.mul
      (continuous_arctan.continuousAt.comp (continuous_sqrt.continuousAt.comp hct0))
  have hval0 : 2 * arctan (√(scaledHalfTanSq a b c 0)) = euclideanTriangleAngle a b c := by
    rw [scaledHalfTanSq_zero, ← tan_euclideanTriangleAngle_div_two_sq ha hb hab hbc hca]
    exact two_mul_arctan_sqrt_tan_half_sq (euclideanTriangleAngle_pos ha hb hab hbc hca)
      (euclideanTriangleAngle_lt_pi ha hb hab hbc hca)
  refine (hval0 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hupper_pos] with t ht
  obtain ⟨ht₀, ht₁⟩ := (scale_mem_iff_lt_two_pi hperim_pos).mp ht
  have hs_t : IsSphericalTriangleSides (t * a) (t * b) (t * c) :=
    ⟨mul_pos ht₀ ha, mul_pos ht₀ hb, mul_pos ht₀ hc,
      by nlinarith, by nlinarith, by nlinarith, by linarith⟩
  rw [scaledHalfTanSq_eq_tan_sq ha hb hc hab hbc hca ht,
    two_mul_arctan_sqrt_tan_half_sq (sphericalTriangleAngle_pos hs_t)
      (sphericalTriangleAngle_lt_pi hs_t)]

/-- **Spherical Toponogov angle comparison**: every interior angle of an admissible spherical
triangle strictly exceeds the corresponding Euclidean comparison angle. -/
theorem euclideanTriangleAngle_lt_sphericalTriangleAngle {a b c : ℝ}
    (h : IsSphericalTriangleSides a b c) :
    euclideanTriangleAngle a b c < sphericalTriangleAngle a b c := by
  have ⟨ha, hb, hc, hab, hbc, hca, hsum⟩ := h
  have hperim_pos : 0 < a + b + c := by positivity
  have hupper_pos : 0 < 2 * π / (a + b + c) := by positivity
  have h1_lt : 1 < 2 * π / (a + b + c) := (lt_div_iff₀ hperim_pos).mpr (by simpa using hsum)
  have hlog := strictMonoOn_log_scaledHalfTanSq h ⟨le_rfl, hupper_pos⟩ ⟨zero_le_one, h1_lt⟩ one_pos
  obtain ⟨hp₀, _⟩ := scaledHalfTanSq_pos_and_continuousAt ha hb hc hab hbc hca ⟨le_rfl, hupper_pos⟩
  obtain ⟨hp₁, _⟩ := scaledHalfTanSq_pos_and_continuousAt ha hb hc hab hbc hca ⟨zero_le_one, h1_lt⟩
  have hg_lt := (log_lt_log_iff hp₀ hp₁).mp hlog
  have hg0 : scaledHalfTanSq a b c 0 = tan (euclideanTriangleAngle a b c / 2) ^ 2 := by
    rw [scaledHalfTanSq_zero, ← tan_euclideanTriangleAngle_div_two_sq ha hb hab hbc hca]
  have hg1 : scaledHalfTanSq a b c 1 = tan (sphericalTriangleAngle a b c / 2) ^ 2 := by
    simpa using scaledHalfTanSq_eq_tan_sq ha hb hc hab hbc hca ⟨one_pos, h1_lt⟩
  rw [← two_mul_arctan_sqrt_tan_half_sq (euclideanTriangleAngle_pos ha hb hab hbc hca)
        (euclideanTriangleAngle_lt_pi ha hb hab hbc hca),
      ← two_mul_arctan_sqrt_tan_half_sq (sphericalTriangleAngle_pos h)
        (sphericalTriangleAngle_lt_pi h), ← hg0, ← hg1]
  exact mul_lt_mul_of_pos_left (arctan_strictMono (Real.sqrt_lt_sqrt hp₀.le hg_lt)) two_pos

/-- **Strict positivity of the spherical projection deficit**:
`0 < c - a * cos (sphericalTriangleAngle c a b) - b * cos (sphericalTriangleAngle b c a)`. -/
theorem spherical_projection_deficit_pos {a b c : ℝ} (h : IsSphericalTriangleSides a b c) :
    0 < c - a * cos (sphericalTriangleAngle c a b) - b * cos (sphericalTriangleAngle b c a) := by
  have ⟨ha, hb, hc, hab, hbc, hca, _⟩ := h
  have heuc_proj :
      a * cos (euclideanTriangleAngle c a b) + b * cos (euclideanTriangleAngle b c a) = c := by
    rw [cos_euclideanTriangleAngle hc ha (by linarith) (by linarith) (by linarith),
      cos_euclideanTriangleAngle hb hc (by linarith) (by linarith) (by linarith)]
    field_simp [ha.ne', hb.ne', hc.ne']; ring
  have hcab := h.cycle.cycle; have hbca := h.cycle
  have hcos_β := strictAntiOn_cos
    ⟨(euclideanTriangleAngle_pos hc ha (by linarith) (by linarith) (by linarith)).le,
      (euclideanTriangleAngle_lt_pi hc ha (by linarith) (by linarith) (by linarith)).le⟩
    ⟨(sphericalTriangleAngle_pos hcab).le, (sphericalTriangleAngle_lt_pi hcab).le⟩
    (euclideanTriangleAngle_lt_sphericalTriangleAngle hcab)
  have hcos_α := strictAntiOn_cos
    ⟨(euclideanTriangleAngle_pos hb hc (by linarith) (by linarith) (by linarith)).le,
      (euclideanTriangleAngle_lt_pi hb hc (by linarith) (by linarith) (by linarith)).le⟩
    ⟨(sphericalTriangleAngle_pos hbca).le, (sphericalTriangleAngle_lt_pi hbca).le⟩
    (euclideanTriangleAngle_lt_sphericalTriangleAngle hbca)
  nlinarith

/-! ### 4. Equilateral scaling witness and sharpness of the perimeter bound -/

/-- Positive equilateral witness: `(π / 3, π / 3, π / 3)` satisfies `IsSphericalTriangleSides`. -/
theorem isSphericalTriangleSides_pi_div_three :
    IsSphericalTriangleSides (π / 3) (π / 3) (π / 3) := by
  rw [isSphericalTriangleSides_iff]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩ <;> linarith [pi_pos]

/-- Positive octant witness: `(π / 2, π / 2, π / 2)` satisfies `IsSphericalTriangleSides`. -/
theorem isSphericalTriangleSides_pi_div_two :
    IsSphericalTriangleSides (π / 2) (π / 2) (π / 2) := by
  rw [isSphericalTriangleSides_iff]
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩ <;> linarith [pi_pos]

@[simp, grind =]
theorem sphericalTriangleAngle_pi_div_two :
    sphericalTriangleAngle (π / 2) (π / 2) (π / 2) = π / 2 := by
  rw [sphericalTriangleAngle_def, cos_pi_div_two, sin_pi_div_two]; norm_num

/-- Each interior angle of `(π / 3, π / 3, π / 3)` has cosine `1 / 3`. -/
theorem cos_sphericalTriangleAngle_pi_div_three :
    cos (sphericalTriangleAngle (π / 3) (π / 3) (π / 3)) = 1 / 3 := by
  rw [cos_sphericalTriangleAngle isSphericalTriangleSides_pi_div_three, cos_pi_div_three,
    sin_pi_div_three]
  have hden : √3 / 2 * (√3 / 2) = 3 / 4 := by
    linear_combination (1 / 4 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by positivity)
  rw [hden]; norm_num

/-- Scaling `(π / 3, π / 3, π / 3)` by `3 / 2` to `(π / 2, π / 2, π / 2)` strictly increases each
angle from strictly above `π / 3` to `π / 2`. -/
theorem sphericalTriangleAngle_pi_div_three_lt_pi_div_two :
    π / 3 < sphericalTriangleAngle (π / 3) (π / 3) (π / 3) ∧
    sphericalTriangleAngle (π / 3) (π / 3) (π / 3) < π / 2 := by
  have h111 : euclideanTriangleAngle 1 1 1 = π / 3 := by
    rw [euclideanTriangleAngle_def, show (1 ^ 2 + 1 ^ 2 - 1 ^ 2 : ℝ) / (2 * 1 * 1) = cos (π / 3)
      by rw [cos_pi_div_three]; norm_num, arccos_cos (by positivity) (by linarith [pi_pos])]
  have heuc : euclideanTriangleAngle (π / 3) (π / 3) (π / 3) = π / 3 := by
    simpa [h111] using euclideanTriangleAngle_mul_left (show π / 3 ≠ 0 by positivity) 1 1 1
  refine ⟨heuc.symm.trans_lt
    (euclideanTriangleAngle_lt_sphericalTriangleAngle isSphericalTriangleSides_pi_div_three), ?_⟩
  have hlt := sphericalTriangleAngle_lt_scale isSphericalTriangleSides_pi_div_three
    (t := 3 / 2) (by norm_num) (by linarith [pi_pos])
  rwa [show (3 / 2 : ℝ) * (π / 3) = π / 2 by ring, sphericalTriangleAngle_pi_div_two] at hlt

/-- **Boundary-obstruction witness**: `(3 * π / 4, 3 * π / 4, 3 * π / 4)` satisfies `0 < a < π` and
strict triangle inequalities, yet fails `IsSphericalTriangleSides` and $S^2$ realizability. -/
theorem not_isSphericalTriangleSides_three_pi_div_four :
    0 < 3 * π / 4 ∧ 3 * π / 4 < π ∧
    ¬ IsSphericalTriangleSides (3 * π / 4) (3 * π / 4) (3 * π / 4) ∧
    (¬ ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        LinearIndependent ℝ ![A.val, B.val, C.val] ∧
        angle B.val C.val = 3 * π / 4 ∧ angle C.val A.val = 3 * π / 4 ∧
            angle A.val B.val = 3 * π / 4) ∧
    (cos (3 * π / 4) - cos (3 * π / 4) * cos (3 * π / 4)) /
      (sin (3 * π / 4) * sin (3 * π / 4)) < -1 := by
  have hnot : ¬ IsSphericalTriangleSides (3 * π / 4) (3 * π / 4) (3 * π / 4) := by
    rw [isSphericalTriangleSides_iff]; intro ⟨_, _, _, _, _, _, hsum⟩; linarith [pi_pos]
  have heq : 3 * π / 4 = π - π / 4 := by ring
  have hcos : cos (3 * π / 4) = -√2 / 2 := by rw [heq, cos_pi_sub, cos_pi_div_four]; ring
  have hsin : sin (3 * π / 4) = √2 / 2 := by rw [heq, sin_pi_sub, sin_pi_div_four]
  have hquot : (cos (3 * π / 4) - cos (3 * π / 4) * cos (3 * π / 4)) /
      (sin (3 * π / 4) * sin (3 * π / 4)) < -1 := by
    rw [hcos, hsin]
    have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by positivity)
    have h1 : -√2 / 2 * (-√2 / 2) = 1 / 2 := by linear_combination (1 / 4 : ℝ) * hsq
    have h2 : √2 / 2 * (√2 / 2) = 1 / 2 := by linear_combination (1 / 4 : ℝ) * hsq
    rw [h1, h2]; linarith [Real.sqrt_pos.mpr two_pos]
  exact ⟨by positivity, by linarith [pi_pos], hnot,
    fun hex ↦ hnot (isSphericalTriangleSides_iff_exists_sphere_triangle.mpr hex), hquot⟩

/-- **Sharpness of the perimeter bound $e^\lambda (a + b + c) < 2\pi$**: scaling `(π / 2, π / 2,
π / 2)` by `exp (log (3 / 2)) = 3 / 2` keeps every side `< π` yet exits
`IsSphericalTriangleSides`. -/
theorem exists_exp_scale_lt_pi_not_isSphericalTriangleSides :
    ∃ a b c u : ℝ,
      IsSphericalTriangleSides a b c ∧ 0 < u ∧
      exp u * a < π ∧ exp u * b < π ∧ exp u * c < π ∧
      exp u * c < exp u * a + exp u * b ∧ exp u * a < exp u * b + exp u * c ∧
      exp u * b < exp u * c + exp u * a ∧
      ¬ IsSphericalTriangleSides (exp u * a) (exp u * b) (exp u * c) := by
  refine ⟨π / 2, π / 2, π / 2, log (3 / 2), isSphericalTriangleSides_pi_div_two,
    Real.log_pos (by norm_num), ?_⟩
  rw [Real.exp_log (by positivity), show (3 / 2 : ℝ) * (π / 2) = 3 * π / 4 by ring]
  obtain ⟨_, hlt_pi, hnot, _, _⟩ := not_isSphericalTriangleSides_three_pi_div_four
  exact ⟨hlt_pi, hlt_pi, hlt_pi, by linarith [pi_pos], by linarith [pi_pos],
    by linarith [pi_pos], hnot⟩

end InnerProductGeometry
