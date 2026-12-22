module

public import PaperLib.Geometry.Hyperbolic.Trigonometry.Basic
public import PaperLib.Geometry.Hyperbolic.Trigonometry.Lobachevsky
public import PaperLib.Geometry.Hyperbolic.Trigonometry.SecondLaw
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Right-Triangle Identities, Spherical Trigonometry, and Constant-Curvature Triangle Existence

This module complements `PaperLib.Geometry.Hyperbolic.Trigonometry` with three classical
theorems of constant-curvature plane geometry (following Ratcliffe, *Foundations of Hyperbolic
Manifolds*, Chapters 2–3, and Martelli, *An Introduction to Geometric Topology*, Chapter 2):

- **Hyperbolic right-triangle identities**: all ten Napier–Ratcliffe identities relating the acute
  angles $(\alpha, \beta)$ and side lengths $(a, b, c)$ of a hyperbolic right triangle, established
  both algebraically (`TauCeti.Hyperboloid.hyperbolic_right_triangle_identities`) and directly on
  the Lorentzian hyperboloid model `TauCeti.hyperboloid E`
  (`TauCeti.Hyperboloid.hyperboloid_right_triangle_identities`).
- **Spherical trigonometry on unit spheres**: intrinsic spherical vertex angles
  `InnerProductGeometry.sphericalAngle` on the unit sphere `Metric.sphere (0 : E) 1` of any real
  inner product space `E`, both the first and second spherical laws of cosines
  (`InnerProductGeometry.spherical_law_of_cosines`), and the strict perimeter bound
  $a + b + c < 2\pi$ (`InnerProductGeometry.spherical_triangle_perimeter_lt_two_pi`).
- **Existence of triangles with prescribed angles**: given $0 < \alpha, \beta, \gamma \le \pi / 2$,
  there exists a nondegenerate triangle with interior angles $(\alpha, \beta, \gamma)$ in
  $\mathbb{H}^2$, $\mathbb{R}^2$, or $S^2$ according as $\alpha + \beta + \gamma < \pi$,
  $= \pi$, or $> \pi$ (`UpperHalfPlane.exists_triangle_with_angles`), illustrated by concrete
  positive and negative witnesses.

## Main declarations

- `TauCeti.Hyperboloid.hyperbolic_right_triangle_identities`,
  `TauCeti.Hyperboloid.hyperboloid_right_triangle_identities`: the ten classical identities of a
  hyperbolic right triangle.
- `InnerProductGeometry.sphericalAngle`, `InnerProductGeometry.spherical_law_of_cosines`,
  `InnerProductGeometry.spherical_triangle_perimeter_lt_two_pi`: spherical vertex angles, first
  and second spherical laws of cosines, and the strict perimeter bound $a + b + c < 2\pi$.
- `UpperHalfPlane.hyperbolicAngle`, `UpperHalfPlane.ExistsHyperbolicTriangleWithAngles`,
  `UpperHalfPlane.ExistsEuclideanTriangleWithAngles`,
  `UpperHalfPlane.ExistsSphericalTriangleWithAngles`,
  `UpperHalfPlane.exists_triangle_with_angles`: angle-sum trichotomy for triangle existence across
  hyperbolic, Euclidean, and spherical planes.
- `UpperHalfPlane.existsHyperbolicTriangle_pi_div_four`,
  `UpperHalfPlane.not_existsHyperbolicTriangle_pi_div_two`: positive and negative witnesses.

## References

* Ryan O'Donnell, Ramgopal Venkateswaran, *The Quantum Union Bound made easy*, arXiv:2103.07827
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Real
open scoped InnerProductSpace UpperHalfPlane

/-! ### The ten hyperbolic right-triangle identities -/

namespace TauCeti.Hyperboloid

/-- **Hyperbolic right-triangle identities.**
If a hyperbolic right triangle has right angle $\pi / 2$ opposite side $c$ and angles $\alpha,
\beta \in (0, \pi)$ opposite positive sides $a, b$, then all ten classical Napier–Ratcliffe
identities hold. -/
theorem hyperbolic_right_triangle_identities
    (α β a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hα₁ : 0 < α) (hα₂ : α < π)
    (hβ₁ : 0 < β) (hβ₂ : β < π)
    (hcos_c : cosh c = cosh a * cosh b - sinh a * sinh b * cos (π / 2))
    (hcos_a : cosh a = cosh b * cosh c - sinh b * sinh c * cos α)
    (hcos_b : cosh b = cosh c * cosh a - sinh c * sinh a * cos β) :
    cosh c = cosh a * cosh b ∧
    cosh c = cot α * cot β ∧
    sinh a = sinh c * sin α ∧
    sinh b = sinh c * sin β ∧
    cos α = tanh b * (tanh c)⁻¹ ∧
    cos β = tanh a * (tanh c)⁻¹ ∧
    sinh a = tanh b * cot β ∧
    sinh b = tanh a * cot α ∧
    cos α = cosh a * sin β ∧
    cos β = cosh b * sin α := by
  have hsa : 0 < sinh a := sinh_pos_iff.mpr ha
  have hsb : 0 < sinh b := sinh_pos_iff.mpr hb
  have hsc : 0 < sinh c := sinh_pos_iff.mpr hc
  have hca : 0 < cosh a := cosh_pos a
  have hcb : 0 < cosh b := cosh_pos b
  have hcc : 0 < cosh c := cosh_pos c
  have hsinα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα₁ hα₂
  have hsinβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ₁ hβ₂
  have h1 : cosh c = cosh a * cosh b := by
    rw [cos_pi_div_two] at hcos_c
    linarith
  have eq_α : sinh c * cos α = cosh a * sinh b := by
    have hsq : cosh b ^ 2 - sinh b ^ 2 = 1 := cosh_sq_sub_sinh_sq b
    have h : sinh b * (sinh c * cos α - cosh a * sinh b) = 0 := by
      rw [h1] at hcos_a
      linear_combination hcos_a + cosh a * hsq
    nlinarith only [h, hsb]
  have eq_β : sinh c * cos β = cosh b * sinh a := by
    have hsq : cosh a ^ 2 - sinh a ^ 2 = 1 := cosh_sq_sub_sinh_sq a
    have h : sinh a * (sinh c * cos β - cosh b * sinh a) = 0 := by
      rw [h1] at hcos_b
      linear_combination hcos_b + cosh b * hsq
    nlinarith only [h, hsa]
  have h3 : sinh a = sinh c * sin α := by
    have hsq_a := cosh_sq_sub_sinh_sq a
    have hsq_b := cosh_sq_sub_sinh_sq b
    have hsq_c := cosh_sq_sub_sinh_sq c
    have htrig := sin_sq_add_cos_sq α
    have hsq : (sinh c * sin α) ^ 2 = sinh a ^ 2 := by
      linear_combination sinh c ^ 2 * htrig - (sinh c * cos α + cosh a * sinh b) * eq_α - hsq_c +
        (cosh c + cosh a * cosh b) * h1 + cosh a ^ 2 * hsq_b + hsq_a
    have hpos : 0 < sinh c * sin α := mul_pos hsc hsinα
    nlinarith only [hsq, hsa, hpos]
  have h4 : sinh b = sinh c * sin β := by
    have hsq_a := cosh_sq_sub_sinh_sq a
    have hsq_b := cosh_sq_sub_sinh_sq b
    have hsq_c := cosh_sq_sub_sinh_sq c
    have htrig := sin_sq_add_cos_sq β
    have hsq : (sinh c * sin β) ^ 2 = sinh b ^ 2 := by
      linear_combination sinh c ^ 2 * htrig - (sinh c * cos β + cosh b * sinh a) * eq_β - hsq_c +
        (cosh c + cosh a * cosh b) * h1 + cosh b ^ 2 * hsq_a + hsq_b
    have hpos : 0 < sinh c * sin β := mul_pos hsc hsinβ
    nlinarith only [hsq, hsb, hpos]
  have h9 : cos α = cosh a * sin β := by
    have h : sinh c * (cos α - cosh a * sin β) = 0 := by
      rw [h4] at eq_α
      linarith
    nlinarith only [h, hsc]
  have h10 : cos β = cosh b * sin α := by
    have h : sinh c * (cos β - cosh b * sin α) = 0 := by
      rw [h3] at eq_β
      linarith
    nlinarith only [h, hsc]
  have h2 : cosh c = cot α * cot β := by
    rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, h9, h10, h1]
    field_simp
  have h5 : cos α = tanh b * (tanh c)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, h9, h4, h1]
    field_simp
  have h6 : cos β = tanh a * (tanh c)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, h10, h3, h1]
    field_simp
  have h7 : sinh a = tanh b * cot β := by
    rw [tanh_eq_sinh_div_cosh, cot_eq_cos_div_sin, h3, h4, h10]
    field_simp
  have h8 : sinh b = tanh a * cot α := by
    rw [tanh_eq_sinh_div_cosh, cot_eq_cos_div_sin, h4, h3, h9]
    field_simp
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Hyperbolic right-triangle identities on `TauCeti.hyperboloid E`.**
For any noncollinear right triangle `(p, q, r)` on `hyperboloid E` with right angle at `r`, all
ten Napier–Ratcliffe identities hold for its intrinsic distances and vertex angles. -/
theorem hyperboloid_right_triangle_identities
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q r : hyperboloid E} (hnc : IsNoncollinearTriple p q r)
    (hright : hyperboloidAngle r p q = π / 2) :
    let a := hyperboloidDist q r
    let b := hyperboloidDist p r
    let c := hyperboloidDist p q
    let α := hyperboloidAngle p q r
    let β := hyperboloidAngle q p r
    cosh c = cosh a * cosh b ∧
    cosh c = cot α * cot β ∧
    sinh a = sinh c * sin α ∧
    sinh b = sinh c * sin β ∧
    cos α = tanh b * (tanh c)⁻¹ ∧
    cos β = tanh a * (tanh c)⁻¹ ∧
    sinh a = tanh b * cot β ∧
    sinh b = tanh a * cot α ∧
    cos α = cosh a * sin β ∧
    cos β = cosh b * sin α := by
  have ha : 0 < hyperboloidDist q r :=
    (hyperboloidDist_pos_iff q r).mpr (ne_of_isNoncollinearTriple_qr hnc)
  have hb : 0 < hyperboloidDist p r :=
    (hyperboloidDist_pos_iff p r).mpr (ne_of_isNoncollinearTriple_pr hnc)
  have hc : 0 < hyperboloidDist p q :=
    (hyperboloidDist_pos_iff p q).mpr (ne_of_isNoncollinearTriple_pq hnc)
  obtain ⟨_, _, hα₁, hα₂⟩ := (isNoncollinearTriple_iff_angle_mem_Ioo p q r).mp hnc
  obtain ⟨_, _, hβ₁, hβ₂⟩ := (isNoncollinearTriple_iff_angle_mem_Ioo q p r).mp hnc.swap_left
  have hcos_c : cosh (hyperboloidDist p q) =
      cosh (hyperboloidDist q r) * cosh (hyperboloidDist p r) -
        sinh (hyperboloidDist q r) * sinh (hyperboloidDist p r) * cos (π / 2) := by
    rw [← hright, hyperboloidAngle_comm r p q, hyperboloidDist_comm q r,
      hyperboloidDist_comm p r, hyperboloidDist_comm p q]
    exact cosh_hyperboloidDist_eq_first_law_of_cosines r q p
  have hcos_a : cosh (hyperboloidDist q r) =
      cosh (hyperboloidDist p r) * cosh (hyperboloidDist p q) -
        sinh (hyperboloidDist p r) * sinh (hyperboloidDist p q) *
          cos (hyperboloidAngle p q r) := by
    have h := cosh_hyperboloidDist_eq_first_law_of_cosines p q r
    linarith
  have hcos_b : cosh (hyperboloidDist p r) =
      cosh (hyperboloidDist p q) * cosh (hyperboloidDist q r) -
        sinh (hyperboloidDist p q) * sinh (hyperboloidDist q r) *
          cos (hyperboloidAngle q p r) := by
    have h := cosh_hyperboloidDist_eq_first_law_of_cosines q p r
    rw [hyperboloidDist_comm q p] at h
    exact h
  exact hyperbolic_right_triangle_identities
    (hyperboloidAngle p q r) (hyperboloidAngle q p r)
    (hyperboloidDist q r) (hyperboloidDist p r) (hyperboloidDist p q)
    ha hb hc hα₁ hα₂ hβ₁ hβ₂ hcos_c hcos_a hcos_b

end TauCeti.Hyperboloid

/-! ### Spherical trigonometry on unit spheres -/

namespace InnerProductGeometry

section Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The intrinsic **spherical angle** at vertex `A` between the great-circle arcs `AB` and `AC` on
the unit sphere `Metric.sphere (0 : E) 1`, defined as the Euclidean angle between the tangent
projections of `B` and `C` onto $T_A S = A^\perp$. -/
@[expose] noncomputable def sphericalAngle (B A C : Metric.sphere (0 : E) 1) : ℝ :=
  angle (B.val - inner ℝ A.val B.val • A.val) (C.val - inner ℝ A.val C.val • A.val)

/-- Definitional unfolding of `InnerProductGeometry.sphericalAngle`. -/
theorem sphericalAngle_def (B A C : Metric.sphere (0 : E) 1) :
    sphericalAngle B A C =
      angle (B.val - inner ℝ A.val B.val • A.val) (C.val - inner ℝ A.val C.val • A.val) := rfl

/-- Symmetry of `sphericalAngle` in its outer vertices. -/
theorem sphericalAngle_comm (B A C : Metric.sphere (0 : E) 1) :
    sphericalAngle B A C = sphericalAngle C A B :=
  angle_comm _ _

/-- Degenerate spherical angle when the first outer vertex coincides with the apex. -/
@[simp, grind =]
theorem sphericalAngle_self_left (A C : Metric.sphere (0 : E) 1) :
    sphericalAngle A A C = π / 2 := by
  have h1 : inner ℝ A.val A.val = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp A.property, one_pow]
  rw [sphericalAngle_def, h1, one_smul, sub_self, angle_zero_left]

/-- Degenerate spherical angle when the second outer vertex coincides with the apex. -/
@[simp, grind =]
theorem sphericalAngle_self_right (B A : Metric.sphere (0 : E) 1) :
    sphericalAngle B A A = π / 2 := by
  rw [sphericalAngle_comm, sphericalAngle_self_left]

/-- **First and second spherical laws of cosines.**
For any three linearly independent unit vectors $A, B, C$ in a real inner product space $E$ with
opposite geodesic side lengths $a, b, c$ and interior spherical angles $\alpha, \beta, \gamma$,
both the side and angle spherical laws of cosines hold. -/
theorem spherical_law_of_cosines
    (A B C : E) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1)
    (h_indep : LinearIndependent ℝ ![A, B, C])
    (a b c α β γ : ℝ)
    (ha : a = angle B C) (hb : b = angle A C) (hc : c = angle A B)
    (hα : α = angle (B - inner ℝ A B • A) (C - inner ℝ A C • A))
    (hβ : β = angle (A - inner ℝ B A • B) (C - inner ℝ B C • B))
    (hγ : γ = angle (A - inner ℝ C A • C) (B - inner ℝ C B • C)) :
    cos a = cos b * cos c + sin b * sin c * cos α ∧
    cos b = cos a * cos c + sin a * sin c * cos β ∧
    cos c = cos a * cos b + sin a * sin b * cos γ ∧
    cos α = -cos β * cos γ + sin β * sin γ * cos a ∧
    cos β = -cos α * cos γ + sin α * sin γ * cos b ∧
    cos γ = -cos α * cos β + sin α * sin β * cos c := by
  have h_inner_cos : ∀ X Y : E, inner ℝ X Y = ‖X‖ * ‖Y‖ * cos (angle X Y) := fun X Y ↦ by
    rw [← cos_angle_mul_norm_mul_norm]
    ring
  have norm_proj : ∀ X Y : E, ‖X‖ = 1 → ‖Y‖ = 1 →
      ‖Y - inner ℝ X Y • X‖ = sin (angle X Y) := fun X Y hX hY ↦ by
    have h1 : ‖Y - inner ℝ X Y • X‖ ^ 2 = 1 - (inner ℝ X Y) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, real_inner_comm Y X,
        hX, hY, mul_one, sq_abs]
      ring
    have h_inner : inner ℝ X Y = cos (angle X Y) := by
      rw [h_inner_cos, hX, hY, one_mul, one_mul]
    have h2 : ‖Y - inner ℝ X Y • X‖ ^ 2 = sin (angle X Y) ^ 2 := by
      rw [h1, h_inner]
      linarith [sin_sq_add_cos_sq (angle X Y)]
    nlinarith only [h2, norm_nonneg (Y - inner ℝ X Y • X), sin_angle_nonneg X Y]
  have law_side : ∀ X Y Z : E, ‖X‖ = 1 → ‖Y‖ = 1 → ‖Z‖ = 1 →
      cos (angle Y Z) = cos (angle X Z) * cos (angle X Y) +
        sin (angle X Z) * sin (angle X Y) *
          cos (angle (Y - inner ℝ X Y • X) (Z - inner ℝ X Z • X)) := fun X Y Z hX hY hZ ↦ by
    have h_expand : inner ℝ (Y - inner ℝ X Y • X) (Z - inner ℝ X Z • X) =
        inner ℝ Y Z - inner ℝ X Z * inner ℝ X Y := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hX, real_inner_comm Y X, conj_trivial]
      ring
    have h_lhs : inner ℝ (Y - inner ℝ X Y • X) (Z - inner ℝ X Z • X) =
        sin (angle X Y) * sin (angle X Z) *
          cos (angle (Y - inner ℝ X Y • X) (Z - inner ℝ X Z • X)) := by
      rw [h_inner_cos, norm_proj X Y hX hY, norm_proj X Z hX hZ]
    have hYZ : inner ℝ Y Z = cos (angle Y Z) := by rw [h_inner_cos, hY, hZ, one_mul, one_mul]
    have hXZ : inner ℝ X Z = cos (angle X Z) := by rw [h_inner_cos, hX, hZ, one_mul, one_mul]
    have hXY : inner ℝ X Y = cos (angle X Y) := by rw [h_inner_cos, hX, hY, one_mul, one_mul]
    have h_eq : sin (angle X Y) * sin (angle X Z) *
        cos (angle (Y - inner ℝ X Y • X) (Z - inner ℝ X Z • X)) =
        cos (angle Y Z) - cos (angle X Z) * cos (angle X Y) := by
      rw [← h_lhs, h_expand, hYZ, hXZ, hXY]
    linear_combination -h_eq
  have eq1 : cos a = cos b * cos c + sin b * sin c * cos α := by
    have h := law_side A B C hA hB hC
    rwa [← ha, ← hb, ← hc, ← hα] at h
  have eq2 : cos b = cos a * cos c + sin a * sin c * cos β := by
    have h := law_side B A C hB hA hC
    rwa [angle_comm B A, ← ha, ← hb, ← hc, ← hβ] at h
  have eq3 : cos c = cos a * cos b + sin a * sin b * cos γ := by
    have h := law_side C A B hC hA hB
    rwa [angle_comm C B, angle_comm C A, ← ha, ← hb, ← hc, ← hγ] at h
  have h_lin : ∀ r s t : ℝ, r • A + s • B + t • C = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
    intro r s t h
    have hg := Fintype.linearIndependent_iff.mp h_indep ![r, s, t]
    rw [Fin.sum_univ_three] at hg
    exact ⟨hg h 0, hg h 1, hg h 2⟩
  have hsa_pos : 0 < sin a := by
    rw [ha, ← norm_proj B C hB hC, norm_pos_iff]
    intro h0
    have hcomb : (0 : ℝ) • A + (-inner ℝ B C) • B + (1 : ℝ) • C = 0 := by
      rw [zero_smul, zero_add, neg_smul, one_smul, add_comm, ← sub_eq_add_neg]
      exact h0
    exact one_ne_zero (h_lin _ _ _ hcomb).2.2
  have hsb_pos : 0 < sin b := by
    rw [hb, ← norm_proj A C hA hC, norm_pos_iff]
    intro h0
    have hcomb : (-inner ℝ A C) • A + (0 : ℝ) • B + (1 : ℝ) • C = 0 := by
      rw [zero_smul, add_zero, neg_smul, one_smul, add_comm, ← sub_eq_add_neg]
      exact h0
    exact one_ne_zero (h_lin _ _ _ hcomb).2.2
  have hsc_pos : 0 < sin c := by
    rw [hc, ← norm_proj A B hA hB, norm_pos_iff]
    intro h0
    have hcomb : (-inner ℝ A B) • A + (1 : ℝ) • B + (0 : ℝ) • C = 0 := by
      rw [zero_smul, add_zero, neg_smul, one_smul, add_comm, ← sub_eq_add_neg]
      exact h0
    exact one_ne_zero (h_lin _ _ _ hcomb).2.1
  have hsα_nonneg : 0 ≤ sin α := hα ▸ sin_angle_nonneg _ _
  have hsβ_nonneg : 0 ≤ sin β := hβ ▸ sin_angle_nonneg _ _
  have hsγ_nonneg : 0 ≤ sin γ := hγ ▸ sin_angle_nonneg _ _
  have law_angle : ∀ x y z X Y Z sx sy sz sY sZ : ℝ,
      sx ^ 2 + x ^ 2 = 1 → sy ^ 2 + y ^ 2 = 1 → sz ^ 2 + z ^ 2 = 1 →
      sY ^ 2 + Y ^ 2 = 1 → sZ ^ 2 + Z ^ 2 = 1 →
      0 < sx → 0 < sy → 0 < sz → 0 ≤ sY → 0 ≤ sZ →
      x = y * z + sy * sz * X →
      y = x * z + sx * sz * Y →
      z = x * y + sx * sy * Z →
      X = -Y * Z + sY * sZ * x := by
    intro x y z X Y Z sx sy sz sY sZ hx hy hz hY hZ hsx hsy hsz hsY hsZ h1 h2 h3
    have hsq1 : (sx * sz * sY) ^ 2 = 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z := by
      linear_combination (1 - z ^ 2) * hx + sx ^ 2 * hz + sx ^ 2 * sz ^ 2 * hY +
        (y - x * z + sx * sz * Y) * h2
    have hsq2 : (sx * sy * sZ) ^ 2 = 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z := by
      linear_combination (1 - y ^ 2) * hx + sx ^ 2 * hy + sx ^ 2 * sy ^ 2 * hZ +
        (z - x * y + sx * sy * Z) * h3
    have heq : sx * sz * sY = sx * sy * sZ := by
      have hp1 : 0 ≤ sx * sz * sY := by positivity
      have hp2 : 0 ≤ sx * sy * sZ := by positivity
      nlinarith only [hsq1, hsq2, hp1, hp2]
    have hprod : (sx * sz * sY) * (sx * sy * sZ) = 1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z := by
      rw [← heq, ← sq, hsq1]
    have hmain : sx ^ 2 * sy * sz * (X - (-Y * Z + sY * sZ * x)) = 0 := by
      linear_combination -sx ^ 2 * h1 - (y - x * z) * h3 - sx * sy * Z * h2 +
        (x - y * z) * hx - x * hprod
    have hpos : 0 < sx ^ 2 * sy * sz := by positivity
    linarith only [(mul_eq_zero.mp hmain).resolve_left hpos.ne']
  have eq4 := law_angle (cos a) (cos b) (cos c) (cos α) (cos β) (cos γ)
    (sin a) (sin b) (sin c) (sin β) (sin γ)
    (sin_sq_add_cos_sq a) (sin_sq_add_cos_sq b) (sin_sq_add_cos_sq c)
    (sin_sq_add_cos_sq β) (sin_sq_add_cos_sq γ)
    hsa_pos hsb_pos hsc_pos hsβ_nonneg hsγ_nonneg eq1 eq2 eq3
  have eq5 := law_angle (cos b) (cos a) (cos c) (cos β) (cos α) (cos γ)
    (sin b) (sin a) (sin c) (sin α) (sin γ)
    (sin_sq_add_cos_sq b) (sin_sq_add_cos_sq a) (sin_sq_add_cos_sq c)
    (sin_sq_add_cos_sq α) (sin_sq_add_cos_sq γ)
    hsb_pos hsa_pos hsc_pos hsα_nonneg hsγ_nonneg eq2 eq1 (by linarith)
  have eq6 := law_angle (cos c) (cos a) (cos b) (cos γ) (cos α) (cos β)
    (sin c) (sin a) (sin b) (sin α) (sin β)
    (sin_sq_add_cos_sq c) (sin_sq_add_cos_sq a) (sin_sq_add_cos_sq b)
    (sin_sq_add_cos_sq α) (sin_sq_add_cos_sq β)
    hsc_pos hsa_pos hsb_pos hsα_nonneg hsβ_nonneg eq3 (by linarith) (by linarith)
  exact ⟨eq1, eq2, eq3, eq4, eq5, eq6⟩

/-- **Spherical triangle perimeter bound.**
The perimeter $a + b + c$ of any nondegenerate spherical triangle (given by three linearly
independent vectors $u, v, w$ in a real inner product space $E$) is strictly less than $2\pi$. -/
theorem spherical_triangle_perimeter_lt_two_pi
    (u v w : E) (h : LinearIndependent ℝ ![u, v, w]) :
    angle v w + angle w u + angle u v < 2 * π := by
  have h_li : ∀ r s t : ℝ, r • u + s • v + t • w = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
    intro r s t hrst
    have h' := Fintype.linearIndependent_iff.mp h ![r, s, t]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h'
    exact ⟨h' hrst 0, h' hrst 1, h' hrst 2⟩
  let A := -u
  let B := v
  let C := w
  have hABC : ∀ r s t : ℝ, r • A + s • B + t • C = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
    intro r s t hrst
    have h1 : (-r) • u + s • v + t • w = 0 := by
      simpa [A, B, C, neg_smul, smul_neg] using hrst
    obtain ⟨hr, hs, ht⟩ := h_li (-r) s t h1
    exact ⟨neg_eq_zero.mp hr, hs, ht⟩
  have hA0 : A ≠ 0 := fun h0 ↦
    one_ne_zero (hABC 1 0 0 (by simp [h0])).1
  have hB0 : B ≠ 0 := fun h0 ↦
    one_ne_zero (hABC 0 1 0 (by simp [h0])).2.1
  have hC0 : C ≠ 0 := fun h0 ↦
    one_ne_zero (hABC 0 0 1 (by simp [h0])).2.2
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  have hBnorm : 0 < ‖B‖ := norm_pos_iff.mpr hB0
  have hCnorm : 0 < ‖C‖ := norm_pos_iff.mpr hC0
  let A₁ := ‖A‖⁻¹ • A
  let B₁ := ‖B‖⁻¹ • B
  let C₁ := ‖C‖⁻¹ • C
  have hA₁ : ‖A₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAnorm), inv_mul_cancel₀ hAnorm.ne']
  have hB₁ : ‖B₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hBnorm), inv_mul_cancel₀ hBnorm.ne']
  have hC₁ : ‖C₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCnorm), inv_mul_cancel₀ hCnorm.ne']
  have hABC₁ : ∀ r s t : ℝ, r • A₁ + s • B₁ + t • C₁ = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
    intro r s t hrst
    have h1 : (r * ‖A‖⁻¹) • A + (s * ‖B‖⁻¹) • B + (t * ‖C‖⁻¹) • C = 0 := by
      simpa [A₁, B₁, C₁, smul_smul] using hrst
    obtain ⟨hr, hs, ht⟩ := hABC _ _ _ h1
    exact ⟨(mul_eq_zero.mp hr).resolve_right (inv_ne_zero hAnorm.ne'),
      (mul_eq_zero.mp hs).resolve_right (inv_ne_zero hBnorm.ne'),
      (mul_eq_zero.mp ht).resolve_right (inv_ne_zero hCnorm.ne')⟩
  have h_ang_BC : angle B₁ C₁ = angle B C := by
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr hBnorm),
      angle_smul_right_of_pos _ _ (inv_pos.mpr hCnorm)]
  have h_ang_CA : angle C₁ A₁ = angle C A := by
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr hCnorm),
      angle_smul_right_of_pos _ _ (inv_pos.mpr hAnorm)]
  have h_ang_AB : angle A₁ B₁ = angle A B := by
    rw [angle_smul_left_of_pos _ _ (inv_pos.mpr hAnorm),
      angle_smul_right_of_pos _ _ (inv_pos.mpr hBnorm)]
  let a := angle B₁ C₁
  let b := angle C₁ A₁
  let c := angle A₁ B₁
  have h_inner_BC : inner ℝ B₁ C₁ = cos a := by rw [cos_angle, hB₁, hC₁, one_mul, div_one]
  have h_inner_CA : inner ℝ C₁ A₁ = cos b := by rw [cos_angle, hC₁, hA₁, one_mul, div_one]
  have h_inner_AB : inner ℝ A₁ B₁ = cos c := by rw [cos_angle, hA₁, hB₁, one_mul, div_one]
  have h_inner_BA : inner ℝ B₁ A₁ = cos c := by rw [real_inner_comm, h_inner_AB]
  have h_inner_AC : inner ℝ A₁ C₁ = cos b := by rw [real_inner_comm, h_inner_CA]
  have h_inner_AA : inner ℝ A₁ A₁ = 1 := by rw [real_inner_self_eq_norm_sq, hA₁, one_pow]
  have h_inner_BB : inner ℝ B₁ B₁ = 1 := by rw [real_inner_self_eq_norm_sq, hB₁, one_pow]
  have h_inner_CC : inner ℝ C₁ C₁ = 1 := by rw [real_inner_self_eq_norm_sq, hC₁, one_pow]
  let B_perp := B₁ - cos c • A₁
  let C_perp := C₁ - cos b • A₁
  have h_norm_B_perp : ‖B_perp‖ = sin c := by
    have hsq : ‖B_perp‖ ^ 2 = sin c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [B_perp, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, h_inner_BB, h_inner_AB, h_inner_BA, h_inner_AA]
      linarith [sin_sq_add_cos_sq c]
    have h1 : 0 ≤ sin c := sin_nonneg_of_nonneg_of_le_pi (angle_nonneg A₁ B₁) (angle_le_pi A₁ B₁)
    nlinarith [norm_nonneg B_perp]
  have h_norm_C_perp : ‖C_perp‖ = sin b := by
    have hsq : ‖C_perp‖ ^ 2 = sin b ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [C_perp, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, h_inner_CC, h_inner_CA, h_inner_AC, h_inner_AA]
      linarith [sin_sq_add_cos_sq b]
    have h1 : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi (angle_nonneg C₁ A₁) (angle_le_pi C₁ A₁)
    nlinarith [norm_nonneg C_perp]
  have h_inner_perp : inner ℝ B_perp C_perp = cos a - cos b * cos c := by
    simp only [B_perp, C_perp, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h_inner_BC, h_inner_AC, h_inner_BA, h_inner_AA]
    ring
  have h_B_perp_pos : 0 < ‖B_perp‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hcomb : (-cos c) • A₁ + (1 : ℝ) • B₁ + (0 : ℝ) • C₁ = 0 := by
      rw [← h0]; simp only [B_perp]; module
    exact one_ne_zero (hABC₁ _ _ _ hcomb).2.1
  have h_C_perp_pos : 0 < ‖C_perp‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hcomb : (-cos b) • A₁ + (0 : ℝ) • B₁ + (1 : ℝ) • C₁ = 0 := by
      rw [← h0]; simp only [C_perp]; module
    exact one_ne_zero (hABC₁ _ _ _ hcomb).2.2
  have hW_ne : ‖C_perp‖ • B_perp + ‖B_perp‖ • C_perp ≠ 0 := fun h0 ↦ by
    have hcomb : (-(‖C_perp‖ * cos c + ‖B_perp‖ * cos b)) • A₁ +
        ‖C_perp‖ • B₁ + ‖B_perp‖ • C₁ = 0 := by
      rw [← h0]; simp only [B_perp, C_perp]; module
    exact h_B_perp_pos.ne' (hABC₁ _ _ _ hcomb).2.2
  have hW_pos : 0 < ‖‖C_perp‖ • B_perp + ‖B_perp‖ • C_perp‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hW_ne)
  have hW_expand : ‖‖C_perp‖ • B_perp + ‖B_perp‖ • C_perp‖ ^ 2 =
      2 * (‖B_perp‖ * ‖C_perp‖) * (‖B_perp‖ * ‖C_perp‖ + inner ℝ B_perp C_perp) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm C_perp B_perp]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h_cos_gt : cos (b + c) < cos a := by
    rw [cos_add]
    have hmul : 0 < ‖B_perp‖ * ‖C_perp‖ := mul_pos h_B_perp_pos h_C_perp_pos
    have hsum_pos : 0 < ‖B_perp‖ * ‖C_perp‖ + inner ℝ B_perp C_perp := by
      nlinarith only [hW_pos, hW_expand, hmul]
    rw [h_norm_B_perp, h_norm_C_perp, h_inner_perp] at hsum_pos
    linarith only [hsum_pos]
  have h_lt : a < b + c := by
    by_contra h_not_lt
    push Not at h_not_lt
    have h3 : cos a ≤ cos (b + c) :=
      cos_le_cos_of_nonneg_of_le_pi (add_nonneg (angle_nonneg C₁ A₁) (angle_nonneg A₁ B₁))
        (angle_le_pi B₁ C₁) h_not_lt
    linarith
  have h_neg_CA : angle C A = π - angle w u := by simpa [A, C] using angle_neg_right w u
  have h_neg_AB : angle A B = π - angle u v := by simpa [A, B] using angle_neg_left u v
  dsimp only [a, b, c, B, C] at h_lt h_ang_BC h_ang_CA h_ang_AB
  linarith

end Spherical

end InnerProductGeometry

/-! ### Existence of triangles with prescribed angles in $\mathbb{H}^2$, $\mathbb{R}^2$, $S^2$ -/

namespace UpperHalfPlane

open EuclideanGeometry InnerProductGeometry

/-- The intrinsic **hyperbolic vertex angle** at `A` between the geodesic segments `AB` and `AC`
in the upper half-plane model `ℍ`. -/
@[expose] noncomputable def hyperbolicAngle (B A C : ℍ) : ℝ :=
  arccos ((cosh (dist A B) * cosh (dist A C) - cosh (dist B C)) /
    (sinh (dist A B) * sinh (dist A C)))

/-- Definitional unfolding of `UpperHalfPlane.hyperbolicAngle`. -/
theorem hyperbolicAngle_def (B A C : ℍ) :
    hyperbolicAngle B A C =
      arccos ((cosh (dist A B) * cosh (dist A C) - cosh (dist B C)) /
        (sinh (dist A B) * sinh (dist A C))) := rfl

/-- Degenerate hyperbolic angle when the first outer vertex coincides with the apex. -/
@[simp, grind =]
theorem hyperbolicAngle_self_left (A C : ℍ) :
    hyperbolicAngle A A C = π / 2 := by
  simp [hyperbolicAngle_def]

/-- Degenerate hyperbolic angle when the second outer vertex coincides with the apex. -/
@[simp, grind =]
theorem hyperbolicAngle_self_right (B A : ℍ) :
    hyperbolicAngle B A A = π / 2 := by
  simp [hyperbolicAngle_def]

/-- Predicate stating that there exists a nondegenerate hyperbolic triangle in `ℍ` with interior
angles `α, β, γ`. -/
@[expose] def ExistsHyperbolicTriangleWithAngles (α β γ : ℝ) : Prop :=
  ∃ A B C : ℍ,
    dist B C < dist C A + dist A B ∧
    dist C A < dist A B + dist B C ∧
    dist A B < dist B C + dist C A ∧
    hyperbolicAngle B A C = α ∧ hyperbolicAngle C B A = β ∧ hyperbolicAngle A C B = γ

/-- Definitional unfolding of `ExistsHyperbolicTriangleWithAngles`. -/
theorem existsHyperbolicTriangleWithAngles_def (α β γ : ℝ) :
    ExistsHyperbolicTriangleWithAngles α β γ =
      (∃ A B C : ℍ,
        dist B C < dist C A + dist A B ∧
        dist C A < dist A B + dist B C ∧
        dist A B < dist B C + dist C A ∧
        hyperbolicAngle B A C = α ∧ hyperbolicAngle C B A = β ∧ hyperbolicAngle A C B = γ) := rfl

/-- Unfolding equivalence for `ExistsHyperbolicTriangleWithAngles`. -/
@[grind =]
theorem existsHyperbolicTriangleWithAngles_iff {α β γ : ℝ} :
    ExistsHyperbolicTriangleWithAngles α β γ ↔
      ∃ A B C : ℍ,
        dist B C < dist C A + dist A B ∧
        dist C A < dist A B + dist B C ∧
        dist A B < dist B C + dist C A ∧
        hyperbolicAngle B A C = α ∧ hyperbolicAngle C B A = β ∧ hyperbolicAngle A C B = γ :=
  Iff.rfl

/-- Predicate stating that there exists a nondegenerate Euclidean triangle in `ℝ²` with interior
angles `α, β, γ`. -/
@[expose] def ExistsEuclideanTriangleWithAngles (α β γ : ℝ) : Prop :=
  ∃ A B C : EuclideanSpace ℝ (Fin 2),
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∠ B A C = α ∧ ∠ C B A = β ∧ ∠ A C B = γ

/-- Definitional unfolding of `ExistsEuclideanTriangleWithAngles`. -/
theorem existsEuclideanTriangleWithAngles_def (α β γ : ℝ) :
    ExistsEuclideanTriangleWithAngles α β γ =
      (∃ A B C : EuclideanSpace ℝ (Fin 2),
        ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∠ B A C = α ∧ ∠ C B A = β ∧ ∠ A C B = γ) := rfl

/-- Unfolding equivalence for `ExistsEuclideanTriangleWithAngles`. -/
@[grind =]
theorem existsEuclideanTriangleWithAngles_iff {α β γ : ℝ} :
    ExistsEuclideanTriangleWithAngles α β γ ↔
      ∃ A B C : EuclideanSpace ℝ (Fin 2),
        ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∠ B A C = α ∧ ∠ C B A = β ∧ ∠ A C B = γ := Iff.rfl

/-- Predicate stating that there exists a nondegenerate spherical triangle on `S² ⊂ ℝ³` with
interior angles `α, β, γ`. -/
@[expose] def ExistsSphericalTriangleWithAngles (α β γ : ℝ) : Prop :=
  ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    LinearIndependent ℝ ![A.val, B.val, C.val] ∧
    sphericalAngle B A C = α ∧ sphericalAngle C B A = β ∧ sphericalAngle A C B = γ

/-- Definitional unfolding of `ExistsSphericalTriangleWithAngles`. -/
theorem existsSphericalTriangleWithAngles_def (α β γ : ℝ) :
    ExistsSphericalTriangleWithAngles α β γ =
      (∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        LinearIndependent ℝ ![A.val, B.val, C.val] ∧
        sphericalAngle B A C = α ∧ sphericalAngle C B A = β ∧ sphericalAngle A C B = γ) := rfl

/-- Unfolding equivalence for `ExistsSphericalTriangleWithAngles`. -/
@[grind =]
theorem existsSphericalTriangleWithAngles_iff {α β γ : ℝ} :
    ExistsSphericalTriangleWithAngles α β γ ↔
      ∃ A B C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        LinearIndependent ℝ ![A.val, B.val, C.val] ∧
        sphericalAngle B A C = α ∧ sphericalAngle C B A = β ∧ sphericalAngle A C B = γ := Iff.rfl

/-! #### Trigonometric discriminant and side-cosine helpers -/

private noncomputable def trigDisc (α β γ : ℝ) : ℝ :=
  cos α ^ 2 + cos β ^ 2 + cos γ ^ 2 + 2 * cos α * cos β * cos γ - 1

private lemma trigDisc_def (α β γ : ℝ) :
    trigDisc α β γ = cos α ^ 2 + cos β ^ 2 + cos γ ^ 2 + 2 * cos α * cos β * cos γ - 1 := rfl

private noncomputable def sideCos (α β γ : ℝ) : ℝ :=
  (cos α + cos β * cos γ) / (sin β * sin γ)

private lemma sideCos_def (α β γ : ℝ) :
    sideCos α β γ = (cos α + cos β * cos γ) / (sin β * sin γ) := rfl

private lemma trigDisc_perm1 (α β γ : ℝ) : trigDisc β γ α = trigDisc α β γ := by
  rw [trigDisc_def, trigDisc_def]; ring

private lemma trigDisc_perm2 (α β γ : ℝ) : trigDisc γ α β = trigDisc α β γ := by
  rw [trigDisc_def, trigDisc_def]; ring

private lemma trigDisc_eq (α β γ : ℝ) :
    trigDisc α β γ =
      (cos α + cos β * cos γ + sin β * sin γ) * (cos α - cos (π - (β + γ))) := by
  rw [cos_pi_sub, cos_add, trigDisc_def]
  linear_combination (1 - cos γ ^ 2) * sin_sq_add_cos_sq β + sin β ^ 2 * sin_sq_add_cos_sq γ

private lemma trigDisc_pos {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ π / 2)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ π / 2)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ π / 2)
    (hsum : α + β + γ < π) : 0 < trigDisc α β γ := by
  rw [trigDisc_eq]
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcβ : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcγ : 0 ≤ cos γ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ₀ (by linarith)
  have h1 : 0 < cos α + cos β * cos γ + sin β * sin γ := by positivity
  have h2 : cos (π - (β + γ)) < cos α :=
    strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact mul_pos h1 (sub_pos.mpr h2)

private lemma trigDisc_neg {α β γ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ π / 2)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ π / 2)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ π / 2)
    (hsum : α + β + γ > π) : trigDisc α β γ < 0 := by
  rw [trigDisc_eq]
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcβ : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcγ : 0 ≤ cos γ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ₀ (by linarith)
  have h1 : 0 < cos α + cos β * cos γ + sin β * sin γ := by positivity
  have h2 : cos α < cos (π - (β + γ)) :=
    strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr h2)

private lemma sideCos_sq_sub_one (α : ℝ) {β γ : ℝ} (hsβ : sin β ≠ 0) (hsγ : sin γ ≠ 0) :
    sideCos α β γ ^ 2 - 1 = trigDisc α β γ / (sin β * sin γ) ^ 2 := by
  rw [sideCos_def, trigDisc_def]
  field_simp
  linear_combination -(1 - cos γ ^ 2) * sin_sq_add_cos_sq β - sin β ^ 2 * sin_sq_add_cos_sq γ

private lemma sideCos_mul_sub {α β γ : ℝ}
    (hsα : sin α ≠ 0) (hsβ : sin β ≠ 0) (hsγ : sin γ ≠ 0) :
    sideCos β γ α * sideCos γ α β - sideCos α β γ =
      trigDisc α β γ * cos α / (sin α ^ 2 * sin β * sin γ) := by
  rw [sideCos_def, sideCos_def, sideCos_def, trigDisc_def]
  field_simp
  linear_combination -(cos α + cos β * cos γ) * sin_sq_add_cos_sq α

/-! #### Hyperbolic existence ($\alpha + \beta + \gamma < \pi$) -/

private lemma cosh_dist_uhp (z w : ℍ) :
    cosh (dist z w) = 1 + ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (2 * z.im * w.im) := by
  rw [UpperHalfPlane.cosh_dist]
  congr 2
  rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, UpperHalfPlane.coe_re, Complex.sub_im, UpperHalfPlane.coe_im, sq]

private def mkUHP (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

private lemma hyp_coords_cosh
    (α Ca Cb Cc Sb Sc : ℝ)
    (hCc : Cc ^ 2 - Sc ^ 2 = 1) (hCb : Cb ^ 2 - Sb ^ 2 = 1)
    (hCa : Ca = Cb * Cc - Sb * Sc * cos α)
    (hyB : 0 < Cc + Sc) (hd : 0 < Cb - Sb * cos α) :
    let A := mkUHP 0 1 one_pos
    let B := mkUHP 0 (Cc + Sc) hyB
    let C := mkUHP (Sb * sin α / (Cb - Sb * cos α))
      (1 / (Cb - Sb * cos α)) (div_pos one_pos hd)
    cosh (dist A B) = Cc ∧ cosh (dist C A) = Cb ∧ cosh (dist B C) = Ca := by
  intro A B C
  have htrig := sin_sq_add_cos_sq α
  have hyB_ne : Cc + Sc ≠ 0 := hyB.ne'
  have hd_ne : Cb - Sb * cos α ≠ 0 := hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [cosh_dist_uhp]
    change 1 + ((0 - 0) ^ 2 + (1 - (Cc + Sc)) ^ 2) / (2 * 1 * (Cc + Sc)) = Cc
    field_simp
    linear_combination -hCc
  · rw [cosh_dist_uhp]
    change 1 + ((Sb * sin α / (Cb - Sb * cos α) - 0) ^ 2 +
      (1 / (Cb - Sb * cos α) - 1) ^ 2) / (2 * (1 / (Cb - Sb * cos α)) * 1) = Cb
    field_simp
    linear_combination Sb ^ 2 * htrig - hCb
  · rw [cosh_dist_uhp]
    change 1 + ((0 - Sb * sin α / (Cb - Sb * cos α)) ^ 2 +
      (Cc + Sc - 1 / (Cb - Sb * cos α)) ^ 2) /
      (2 * (Cc + Sc) * (1 / (Cb - Sb * cos α))) = Ca
    subst hCa
    field_simp
    linear_combination (Sb ^ 2 * htrig - hCb) - (Cb ^ 2 - Sb ^ 2 * cos α ^ 2) * hCc

private lemma sinh_eq_of_cosh_eq {d C S : ℝ} (hd : 0 ≤ d) (hS : 0 < S)
    (hcosh : cosh d = C) (hCS : C ^ 2 - S ^ 2 = 1) : sinh d = S := by
  have h1 : sinh d ^ 2 = S ^ 2 := by
    linear_combination -cosh_sq_sub_sinh_sq d + hCS + (cosh d + C) * hcosh
  have h2 : 0 ≤ sinh d := sinh_nonneg_iff.mpr hd
  nlinarith [sq_nonneg (sinh d - S)]

private lemma hyperbolic_side_and_angle
    (u v w : ℍ) {θ C1 C2 C3 S2 S3 : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ π / 2)
    (hS2 : 0 < S2) (hS3 : 0 < S3)
    (hd1 : cosh (dist v w) = C1) (hd2 : cosh (dist w u) = C2) (hd3 : cosh (dist u v) = C3)
    (hCS2 : C2 ^ 2 - S2 ^ 2 = 1) (hCS3 : C3 ^ 2 - S3 ^ 2 = 1)
    (hlaw : C2 * C3 - C1 = S2 * S3 * cos θ) :
    dist v w < dist w u + dist u v ∧ hyperbolicAngle v u w = θ := by
  have hd2' : cosh (dist u w) = C2 := by rw [dist_comm, hd2]
  have hs2 : sinh (dist w u) = S2 := sinh_eq_of_cosh_eq dist_nonneg hS2 hd2 hCS2
  have hs2' : sinh (dist u w) = S2 := by rw [dist_comm, hs2]
  have hs3 : sinh (dist u v) = S3 := sinh_eq_of_cosh_eq dist_nonneg hS3 hd3 hCS3
  have hcθ : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hle_abs : |dist w u + dist u v| ≤ |dist v w| := by
      rwa [abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg), abs_of_nonneg dist_nonneg]
    have hmono : cosh (dist w u + dist u v) ≤ cosh (dist v w) := cosh_le_cosh.mpr hle_abs
    rw [cosh_add, hd1, hd2, hd3, hs2, hs3] at hmono
    have hpos : 0 < S2 * S3 * (1 + cos θ) := by positivity
    linarith
  · rw [hyperbolicAngle_def, hd3, hd2', hd1, hs3, hs2']
    have hquot : (C3 * C2 - C1) / (S3 * S2) = cos θ := by
      rw [div_eq_iff (by positivity)]
      linear_combination hlaw
    rw [hquot, arccos_cos (by linarith) (by linarith)]

private lemma hyperbolic_triangle_exists (α β γ : ℝ)
    (hα₀ : 0 < α) (hα₁ : α ≤ π / 2)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ π / 2)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ π / 2)
    (hsum : α + β + γ < π) :
    ExistsHyperbolicTriangleWithAngles α β γ := by
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα₀ (by linarith)
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ₀ (by linarith)
  have hcα : 0 ≤ cos α := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcβ : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcγ : 0 ≤ cos γ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hD : 0 < trigDisc α β γ := trigDisc_pos hα₀ hα₁ hβ₀ hβ₁ hγ₀ hγ₁ hsum
  let sD := √(trigDisc α β γ)
  have hsD : 0 < sD := sqrt_pos.mpr hD
  have hsD_sq : sD ^ 2 = trigDisc α β γ := sq_sqrt hD.le
  let Ca := sideCos α β γ
  let Cb := sideCos β γ α
  let Cc := sideCos γ α β
  let Sa := sD / (sin β * sin γ)
  let Sb := sD / (sin γ * sin α)
  let Sc := sD / (sin α * sin β)
  have hSa : 0 < Sa := by positivity
  have hSb : 0 < Sb := by positivity
  have hSc : 0 < Sc := by positivity
  have hCSa : Ca ^ 2 - Sa ^ 2 = 1 := by
    have h1 := sideCos_sq_sub_one α hsβ.ne' hsγ.ne'
    have h2 : Sa ^ 2 = trigDisc α β γ / (sin β * sin γ) ^ 2 := by
      dsimp [Sa]; rw [div_pow, hsD_sq]
    linarith
  have hCSb : Cb ^ 2 - Sb ^ 2 = 1 := by
    have h1 := sideCos_sq_sub_one β hsγ.ne' hsα.ne'
    have h2 : Sb ^ 2 = trigDisc β γ α / (sin γ * sin α) ^ 2 := by
      dsimp [Sb]; rw [div_pow, hsD_sq, ← trigDisc_perm1]
    linarith
  have hCSc : Cc ^ 2 - Sc ^ 2 = 1 := by
    have h1 := sideCos_sq_sub_one γ hsα.ne' hsβ.ne'
    have h2 : Sc ^ 2 = trigDisc γ α β / (sin α * sin β) ^ 2 := by
      dsimp [Sc]; rw [div_pow, hsD_sq, ← trigDisc_perm2]
    linarith
  have hlawA : Cb * Cc - Ca = Sb * Sc * cos α := by
    have h1 := sideCos_mul_sub hsα.ne' hsβ.ne' hsγ.ne'
    have h2 : Sb * Sc * cos α = trigDisc α β γ * cos α / (sin α ^ 2 * sin β * sin γ) := by
      dsimp [Sb, Sc]; rw [← hsD_sq]; field_simp
    linarith
  have hlawB : Cc * Ca - Cb = Sc * Sa * cos β := by
    have h1 := sideCos_mul_sub hsβ.ne' hsγ.ne' hsα.ne'
    have h2 : Sc * Sa * cos β = trigDisc β γ α * cos β / (sin β ^ 2 * sin γ * sin α) := by
      dsimp [Sc, Sa]; rw [trigDisc_perm1, ← hsD_sq]; field_simp
    linarith
  have hlawC : Ca * Cb - Cc = Sa * Sb * cos γ := by
    have h1 := sideCos_mul_sub hsγ.ne' hsα.ne' hsβ.ne'
    have h2 : Sa * Sb * cos γ = trigDisc γ α β * cos γ / (sin γ ^ 2 * sin α * sin β) := by
      dsimp [Sa, Sb]; rw [trigDisc_perm2, ← hsD_sq]; field_simp
    linarith
  have hCb_nonneg : 0 ≤ Cb := by dsimp [Cb, sideCos]; positivity
  have hCc_nonneg : 0 ≤ Cc := by dsimp [Cc, sideCos]; positivity
  have hyB : 0 < Cc + Sc := by linarith
  have hd : 0 < Cb - Sb * cos α := by
    have hprod : (Cb - Sb * cos α) * (Cb + Sb * cos α) = 1 + Sb ^ 2 * sin α ^ 2 := by
      linear_combination hCSb - Sb ^ 2 * sin_sq_add_cos_sq α
    have hsum_pos : 0 < Cb + Sb * cos α := by
      have : 0 < Cb := by nlinarith
      positivity
    have hprod_pos : 0 < (Cb - Sb * cos α) * (Cb + Sb * cos α) := by rw [hprod]; positivity
    nlinarith
  let A := mkUHP 0 1 one_pos
  let B := mkUHP 0 (Cc + Sc) hyB
  let C := mkUHP (Sb * sin α / (Cb - Sb * cos α))
    (1 / (Cb - Sb * cos α)) (div_pos one_pos hd)
  obtain ⟨hdAB, hdCA, hdBC⟩ := hyp_coords_cosh α Ca Cb Cc Sb Sc hCSc hCSb (by linarith) hyB hd
  obtain ⟨hdistBC, hangA⟩ :=
    hyperbolic_side_and_angle A B C hα₀ hα₁ hSb hSc hdBC hdCA hdAB hCSb hCSc hlawA
  obtain ⟨hdistCA, hangB⟩ :=
    hyperbolic_side_and_angle B C A hβ₀ hβ₁ hSc hSa hdCA hdAB hdBC hCSc hCSa hlawB
  obtain ⟨hdistAB, hangC⟩ :=
    hyperbolic_side_and_angle C A B hγ₀ hγ₁ hSa hSb hdAB hdBC hdCA hCSa hCSb hlawC
  exact ⟨A, B, C, hdistBC, hdistCA, hdistAB, hangA, hangB, hangC⟩

/-! #### Euclidean existence ($\alpha + \beta + \gamma = \pi$) -/

private def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ match i with | 0 => x | 1 => y

private lemma inner_vec2 (x1 y1 x2 y2 : ℝ) :
    inner ℝ (vec2 x1 y1) (vec2 x2 y2) = x1 * x2 + y1 * y2 := by
  simp only [vec2, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private lemma norm_vec2_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ‖vec2 x y‖ = 1 := by
  have h1 : ‖vec2 x y‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec2]
    linear_combination h
  nlinarith [norm_nonneg (vec2 x y), sq_nonneg (‖vec2 x y‖ - 1)]

private lemma angle_smul_vec2 {r1 r2 x1 y1 x2 y2 θ : ℝ}
    (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1) (h2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ π) (hcos : x1 * x2 + y1 * y2 = cos θ) :
    InnerProductGeometry.angle (r1 • vec2 x1 y1) (r2 • vec2 x2 y2) = θ := by
  rw [angle_smul_left_of_pos _ _ hr1, angle_smul_right_of_pos _ _ hr2]
  have hcos_eq : cos (InnerProductGeometry.angle (vec2 x1 y1) (vec2 x2 y2)) = cos θ := by
    rw [InnerProductGeometry.cos_angle, inner_vec2, norm_vec2_eq_one h1, norm_vec2_eq_one h2,
      mul_one, div_one, hcos]
  exact Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨hθ₀, hθ₁⟩ hcos_eq

private lemma euclidean_triangle_exists (α β γ : ℝ)
    (hα₀ : 0 < α) (hβ₀ : 0 < β) (hγ₀ : 0 < γ) (hsum : α + β + γ = π) :
    ExistsEuclideanTriangleWithAngles α β γ := by
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα₀ (by linarith)
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ₀ (by linarith)
  have hsinγ : sin γ = sin α * cos β + cos α * sin β := by
    have : γ = π - (α + β) := by linarith
    rw [this, sin_pi_sub, sin_add]
  have hcosγ : cos γ = sin α * sin β - cos α * cos β := by
    have : γ = π - (α + β) := by linarith
    rw [this, cos_pi_sub, cos_add]; ring
  let A := vec2 0 0
  let B := vec2 (sin γ) 0
  let C := vec2 (sin β * cos α) (sin β * sin α)
  have hBA : B -ᵥ A = sin γ • vec2 1 0 := by
    ext i; fin_cases i <;> simp [A, B, vec2, vsub_eq_sub]
  have hCA : C -ᵥ A = sin β • vec2 (cos α) (sin α) := by
    ext i; fin_cases i <;> simp [A, C, vec2, vsub_eq_sub]
  have hCB : C -ᵥ B = sin α • vec2 (-cos β) (sin β) := by
    ext i; fin_cases i <;> (simp [B, C, vec2, vsub_eq_sub, hsinγ]; ring)
  have hAB : A -ᵥ B = sin γ • vec2 (-1) 0 := by
    ext i; fin_cases i <;> simp [A, B, vec2, vsub_eq_sub]
  have hAC : A -ᵥ C = sin β • vec2 (-cos α) (-sin α) := by
    ext i; fin_cases i <;> simp [A, C, vec2, vsub_eq_sub]
  have hBC : B -ᵥ C = sin α • vec2 (cos β) (-sin β) := by
    ext i; fin_cases i <;> (simp [B, C, vec2, vsub_eq_sub, hsinγ]; ring)
  have hangA : ∠ B A C = α := by
    rw [EuclideanGeometry.angle, hBA, hCA]
    exact angle_smul_vec2 hsγ hsβ (by ring) (by linear_combination sin_sq_add_cos_sq α)
      (by linarith) (by linarith) (by ring)
  have hangB : ∠ C B A = β := by
    rw [EuclideanGeometry.angle, hCB, hAB]
    exact angle_smul_vec2 hsα hsγ (by linear_combination sin_sq_add_cos_sq β) (by ring)
      (by linarith) (by linarith) (by ring)
  have hangC : ∠ A C B = γ := by
    rw [EuclideanGeometry.angle, hAC, hBC]
    exact angle_smul_vec2 hsβ hsα
      (by linear_combination sin_sq_add_cos_sq α)
      (by linear_combination sin_sq_add_cos_sq β)
      (by linarith) (by linarith) (by linear_combination -hcosγ)
  have hnotcol : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {B, A, C} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_left_comm]
    rw [hset, collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
    push Not
    refine ⟨?_, ?_, by linarith, by linarith⟩
    · intro h
      have h0 : (B -ᵥ A) 0 = 0 := by rw [h, vsub_self]; rfl
      simp only [B, A, vec2, vsub_eq_sub, PiLp.sub_apply, sub_zero] at h0
      linarith
    · intro h
      have h1 : (C -ᵥ A) 1 = 0 := by rw [h, vsub_self]; rfl
      simp only [C, A, vec2, vsub_eq_sub, PiLp.sub_apply, sub_zero, mul_eq_zero] at h1
      rcases h1 with h1 | h2 <;> linarith
  exact ⟨A, B, C, hnotcol, hangA, hangB, hangC⟩

/-! #### Spherical existence ($\alpha + \beta + \gamma > \pi$) -/

private def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ match i with | 0 => x | 1 => y | 2 => z

private lemma inner_vec3 (x1 y1 z1 x2 y2 z2 : ℝ) :
    inner ℝ (vec3 x1 y1 z1) (vec3 x2 y2 z2) = x1 * x2 + y1 * y2 + z1 * z2 := by
  simp only [vec3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

private lemma norm_vec3_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ‖vec3 x y z‖ = 1 := by
  have h1 : ‖vec3 x y z‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec3]
    linear_combination h
  nlinarith [norm_nonneg (vec3 x y z), sq_nonneg (‖vec3 x y z‖ - 1)]

private lemma vec3_linearIndependent {sc cc sb cb α : ℝ}
    (hsc : 0 < sc) (hsb : 0 < sb) (hsα : 0 < sin α) :
    LinearIndependent ℝ ![vec3 0 0 1, vec3 sc 0 cc, vec3 (sb * cos α) (sb * sin α) cb] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : (∑ j : Fin 3,
      g j • ![vec3 0 0 1, vec3 sc 0 cc, vec3 (sb * cos α) (sb * sin α) cb] j) 0 = 0 := by
    rw [hg]; rfl
  have h1 : (∑ j : Fin 3,
      g j • ![vec3 0 0 1, vec3 sc 0 cc, vec3 (sb * cos α) (sb * sin α) cb] j) 1 = 0 := by
    rw [hg]; rfl
  have h2 : (∑ j : Fin 3,
      g j • ![vec3 0 0 1, vec3 sc 0 cc, vec3 (sb * cos α) (sb * sin α) cb] j) 2 = 0 := by
    rw [hg]; rfl
  simp only [vec3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero, zero_add, add_zero, mul_one] at h0 h1 h2
  have hg2 : g 2 = 0 := by nlinarith [mul_pos hsb hsα]
  have hg1 : g 1 = 0 := by rw [hg2] at h0; nlinarith
  have hg0 : g 0 = 0 := by rw [hg1, hg2] at h2; linarith
  fin_cases i <;> assumption

private lemma norm_sub_proj_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} {c s : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = c)
    (hs : 0 < s) (hcs : c ^ 2 + s ^ 2 = 1) : ‖v - c • u‖ = s := by
  have h1 : ‖v - c • u‖ ^ 2 = s ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u v, huv,
      norm_smul, Real.norm_eq_abs, hu, hv, mul_one, sq_abs]
    linear_combination -hcs
  nlinarith [norm_nonneg (v - c • u), sq_nonneg (‖v - c • u‖ - s)]

private lemma spherical_angle_of_inner
    (u v w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {θ c1 c2 c3 s2 s3 : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ π / 2)
    (hs2 : 0 < s2) (hs3 : 0 < s3)
    (hd1 : inner ℝ v.val w.val = c1) (hd2 : inner ℝ w.val u.val = c2) (hd3 : inner ℝ u.val v.val =
      c3)
    (hcs2 : c2 ^ 2 + s2 ^ 2 = 1) (hcs3 : c3 ^ 2 + s3 ^ 2 = 1)
    (hlaw : c1 - c2 * c3 = s2 * s3 * cos θ) :
    sphericalAngle v u w = θ := by
  have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖v.val‖ = 1 := norm_eq_of_mem_sphere v
  have hw : ‖w.val‖ = 1 := norm_eq_of_mem_sphere w
  have hd2' : inner ℝ u.val w.val = c2 := by rw [real_inner_comm, hd2]
  rw [sphericalAngle_def, InnerProductGeometry.angle, hd3, hd2',
    norm_sub_proj_eq hu hv hd3 hs3 hcs3, norm_sub_proj_eq hu hw hd2' hs2 hcs2]
  have hinner : inner ℝ (v.val - c3 • u.val) (w.val - c2 • u.val) = s2 * s3 * cos θ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u.val v.val, hd1, hd2', hd3, real_inner_self_eq_norm_mul_norm, hu]
    linear_combination hlaw
  rw [hinner]
  have hquot : s2 * s3 * cos θ / (s3 * s2) = cos θ := by
    rw [div_eq_iff (by positivity)]
    ring
  rw [hquot, arccos_cos (by linarith) (by linarith)]

private lemma spherical_triangle_exists (α β γ : ℝ)
    (hα₀ : 0 < α) (hα₁ : α ≤ π / 2)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ π / 2)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ π / 2)
    (hsum : α + β + γ > π) :
    ExistsSphericalTriangleWithAngles α β γ := by
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα₀ (by linarith)
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ₀ (by linarith)
  have hsγ : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ₀ (by linarith)
  have hD : 0 < -trigDisc α β γ := neg_pos.mpr (trigDisc_neg hα₀ hα₁ hβ₀ hβ₁ hγ₀ hγ₁ hsum)
  let sD := √(-trigDisc α β γ)
  have hsD : 0 < sD := sqrt_pos.mpr hD
  have hsD_sq : sD ^ 2 = -trigDisc α β γ := sq_sqrt hD.le
  let ca := sideCos α β γ
  let cb := sideCos β γ α
  let cc := sideCos γ α β
  let sa := sD / (sin β * sin γ)
  let sb := sD / (sin γ * sin α)
  let sc := sD / (sin α * sin β)
  have hsa : 0 < sa := by positivity
  have hsb : 0 < sb := by positivity
  have hsc : 0 < sc := by positivity
  have hcsa : ca ^ 2 + sa ^ 2 = 1 := by
    have h1 := sideCos_sq_sub_one α hsβ.ne' hsγ.ne'
    have h2 : sa ^ 2 = -trigDisc α β γ / (sin β * sin γ) ^ 2 := by
      dsimp [sa]; rw [div_pow, hsD_sq]
    linear_combination h1 + h2
  have hcsb : cb ^ 2 + sb ^ 2 = 1 := by
    have h1 := sideCos_sq_sub_one β hsγ.ne' hsα.ne'
    have h2 : sb ^ 2 = -trigDisc β γ α / (sin γ * sin α) ^ 2 := by
      dsimp [sb]; rw [div_pow, hsD_sq, ← trigDisc_perm1]
    linear_combination h1 + h2
  have hcsc : cc ^ 2 + sc ^ 2 = 1 := by
    have h1 := sideCos_sq_sub_one γ hsα.ne' hsβ.ne'
    have h2 : sc ^ 2 = -trigDisc γ α β / (sin α * sin β) ^ 2 := by
      dsimp [sc]; rw [div_pow, hsD_sq, ← trigDisc_perm2]
    linear_combination h1 + h2
  have hlawA : ca - cb * cc = sb * sc * cos α := by
    have h1 := sideCos_mul_sub hsα.ne' hsβ.ne' hsγ.ne'
    have h2 : sb * sc * cos α = -trigDisc α β γ * cos α / (sin α ^ 2 * sin β * sin γ) := by
      dsimp [sb, sc]; rw [← hsD_sq]; field_simp
    linear_combination -h1 - h2
  have hlawB : cb - cc * ca = sc * sa * cos β := by
    have h1 := sideCos_mul_sub hsβ.ne' hsγ.ne' hsα.ne'
    have h2 : sc * sa * cos β = -trigDisc β γ α * cos β / (sin β ^ 2 * sin γ * sin α) := by
      dsimp [sc, sa]; rw [trigDisc_perm1, ← hsD_sq]; field_simp
    linear_combination -h1 - h2
  have hlawC : cc - ca * cb = sa * sb * cos γ := by
    have h1 := sideCos_mul_sub hsγ.ne' hsα.ne' hsβ.ne'
    have h2 : sa * sb * cos γ = -trigDisc γ α β * cos γ / (sin γ ^ 2 * sin α * sin β) := by
      dsimp [sa, sb]; rw [trigDisc_perm2, ← hsD_sq]; field_simp
    linear_combination -h1 - h2
  have hA_mem : vec3 0 0 1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_vec3_eq_one (by ring)
  have hB_mem : vec3 sc 0 cc ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_vec3_eq_one (by linear_combination hcsc)
  have hC_mem : vec3 (sb * cos α) (sb * sin α) cb ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_vec3_eq_one (by linear_combination sb ^ 2 * sin_sq_add_cos_sq α + hcsb)
  let A : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨vec3 0 0 1, hA_mem⟩
  let B : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨vec3 sc 0 cc, hB_mem⟩
  let C : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨vec3 (sb * cos α) (sb * sin α) cb, hC_mem⟩
  have hdAB : inner ℝ A.val B.val = cc := by dsimp [A, B]; rw [inner_vec3]; ring
  have hdCA : inner ℝ C.val A.val = cb := by dsimp [C, A]; rw [inner_vec3]; ring
  have hdBC : inner ℝ B.val C.val = ca := by
    dsimp [B, C]; rw [inner_vec3]; linear_combination -hlawA
  exact ⟨A, B, C, vec3_linearIndependent hsc hsb hsα,
    spherical_angle_of_inner A B C hα₀ hα₁ hsb hsc hdBC hdCA hdAB hcsb hcsc hlawA,
    spherical_angle_of_inner B C A hβ₀ hβ₁ hsc hsa hdCA hdAB hdBC hcsc hcsa hlawB,
    spherical_angle_of_inner C A B hγ₀ hγ₁ hsa hsb hdAB hdBC hdCA hcsa hcsb hlawC⟩

/-- **Existence of triangles with prescribed acute or right angles across constant-curvature
planes.**
Given $0 < \alpha, \beta, \gamma \le \pi / 2$, there exists a nondegenerate triangle with interior
angles $(\alpha, \beta, \gamma)$ in the hyperbolic plane $\mathbb{H}^2$, the Euclidean plane
$\mathbb{R}^2$, or the unit sphere $S^2$, depending on whether $\alpha + \beta + \gamma$ is less
than, equal to, or greater than $\pi$. -/
theorem exists_triangle_with_angles (α β γ : ℝ)
    (hα₀ : 0 < α) (hα₁ : α ≤ π / 2)
    (hβ₀ : 0 < β) (hβ₁ : β ≤ π / 2)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ π / 2) :
    (α + β + γ < π → ExistsHyperbolicTriangleWithAngles α β γ) ∧
    (α + β + γ = π → ExistsEuclideanTriangleWithAngles α β γ) ∧
    (α + β + γ > π → ExistsSphericalTriangleWithAngles α β γ) :=
  ⟨hyperbolic_triangle_exists α β γ hα₀ hα₁ hβ₀ hβ₁ hγ₀ hγ₁,
   euclidean_triangle_exists α β γ hα₀ hβ₀ hγ₀,
   spherical_triangle_exists α β γ hα₀ hα₁ hβ₀ hβ₁ hγ₀ hγ₁⟩

/-! ### Positive and negative witnesses -/

/-- Positive witness: there exists a hyperbolic triangle in `ℍ` with all three angles equal to
$\pi / 4$ (angle sum $3\pi / 4 < \pi$). -/
theorem existsHyperbolicTriangle_pi_div_four :
    ExistsHyperbolicTriangleWithAngles (π / 4) (π / 4) (π / 4) :=
  (exists_triangle_with_angles (π / 4) (π / 4) (π / 4)
    (by positivity) (by linarith [pi_pos])
    (by positivity) (by linarith [pi_pos])
    (by positivity) (by linarith [pi_pos])).1 (by linarith [pi_pos])

/-- Negative witness: there is no nondegenerate hyperbolic triangle in `ℍ` with three right
angles $(\pi / 2, \pi / 2, \pi / 2)$. -/
theorem not_existsHyperbolicTriangle_pi_div_two :
    ¬ ExistsHyperbolicTriangleWithAngles (π / 2) (π / 2) (π / 2) := by
  rintro ⟨A, B, C, hBC, hCA, hAB, hα, hβ, hγ⟩
  have hAB_pos : 0 < dist A B := by
    have h1 : 0 ≤ dist B C := dist_nonneg
    have h2 : 0 ≤ dist C A := dist_nonneg
    linarith
  have hBC_pos : 0 < dist B C := by
    have h1 : 0 ≤ dist C A := dist_nonneg
    have h2 : 0 ≤ dist A B := dist_nonneg
    linarith
  have hCA_pos : 0 < dist C A := by
    have h1 : 0 ≤ dist A B := dist_nonneg
    have h2 : 0 ≤ dist B C := dist_nonneg
    linarith
  have hAC_pos : 0 < dist A C := by rwa [dist_comm]
  have hcosh_eq : ∀ u v w : ℍ, 0 < dist u v → 0 < dist u w →
      hyperbolicAngle v u w = π / 2 → cosh (dist v w) = cosh (dist u v) * cosh (dist u w) := by
    intro u v w huv huw hang
    have hcos := congrArg cos hang
    rw [hyperbolicAngle_def, cos_pi_div_two] at hcos
    have hnum_le : |(cosh (dist u v) * cosh (dist u w) - cosh (dist v w)) /
        (sinh (dist u v) * sinh (dist u w))| ≤ 1 := by
      have hs1 : 0 < sinh (dist u v) := sinh_pos_iff.mpr huv
      have hs2 : 0 < sinh (dist u w) := sinh_pos_iff.mpr huw
      rw [abs_div, abs_of_pos (mul_pos hs1 hs2), div_le_one (mul_pos hs1 hs2), abs_le]
      have htri1 : dist v w ≤ dist u v + dist u w := by
        rw [dist_comm u v]; exact dist_triangle v u w
      have htri2 : |dist u v - dist u w| ≤ dist v w := by
        rw [abs_le]
        constructor <;> linarith [dist_triangle u v w, dist_triangle u w v, dist_comm v w]
      have hc1 : cosh (dist v w) ≤ cosh (dist u v + dist u w) :=
        cosh_le_cosh.mpr (by rw [abs_of_nonneg dist_nonneg,
          abs_of_nonneg (add_nonneg huv.le huw.le)]; exact htri1)
      have hc2 : cosh (dist u v - dist u w) ≤ cosh (dist v w) :=
        cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg])
      rw [cosh_add] at hc1
      rw [cosh_sub] at hc2
      constructor <;> linarith
    rw [cos_arccos (neg_le_of_abs_le hnum_le) (le_of_abs_le hnum_le)] at hcos
    have hden : sinh (dist u v) * sinh (dist u w) ≠ 0 :=
      (mul_pos (sinh_pos_iff.mpr huv) (sinh_pos_iff.mpr huw)).ne'
    have hzero := (div_eq_zero_iff.mp hcos).resolve_right hden
    linarith
  have h1 := hcosh_eq A B C hAB_pos hAC_pos hα
  have h2 := hcosh_eq B C A hBC_pos (by rwa [dist_comm]) hβ
  rw [dist_comm B A] at h2
  rw [dist_comm A C] at h1
  have hgt1 : 1 < cosh (dist A B) := one_lt_cosh.mpr hAB_pos.ne'
  have hgt2 : 1 < cosh (dist B C) := one_lt_cosh.mpr hBC_pos.ne'
  have hgt3 : 1 < cosh (dist C A) := one_lt_cosh.mpr hCA_pos.ne'
  nlinarith

end UpperHalfPlane
