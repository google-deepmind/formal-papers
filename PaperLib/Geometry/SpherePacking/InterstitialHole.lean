module

public import PaperLib.Geometry.SpherePacking.ContactNumber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Interstitial Holes and Planar Arc Tangency in Sphere Packings

Theory of interstitial holes in equal-radius sphere packings: the planar interstitial hole radius
$r_{\mathrm{hole}}(R) = (2 / \sqrt{3} - 1) R$, dimension-independent three-sphere rigidity in real
inner product spaces, planar circles, closed circular arcs, and $90^\circ$ rotation in
`EuclideanSpace ℝ (Fin 2)`, an open-interval exclusion lemma on `ℝ`, and the planar arc
interstitial-hole theorem together with its sharpness counterexample.

## Main declarations

- **Interstitial hole radius**: `interstitialHoleRadius`, `interstitialHoleRadius_pos`,
  `interstitialHoleRadius_nonneg`, `add_interstitialHoleRadius`,
  `sqrt_three_mul_interstitialHoleRadius`, `interstitialHoleRadius_mul`.
- **Three-sphere interstitial rigidity**: `norm_add_three_sq_add_pairwise_sub_sq`,
  `not_dist_lt_interstitial_triple`, `IsSpherePacking.not_dist_lt_interstitial_of_triple`.
- **Planar circles, closed arcs, and rotation**: `planarCirclePoint`,
  `dist_planarCirclePoint_center`, `dist_planarCirclePoint_center_of_nonneg`,
  `planarCirclePoint_mem_sphere`, `planarCirclePoint_add_two_pi`, `planarCirclePoint_eq_add_smul`,
  `dist_planarCirclePoint_radial`, `dist_planarCirclePoint_sq`, `planarClosedArc`,
  `planarClosedArc_subset_sphere`, `planarRot90`, `planarRot90_inner_self`,
  `planarRot90_comp_planarRot90`, `planarRot90_planarCirclePoint_zero`,
  `exists_equilateral_interstitial_equality`.
- **Open-interval exclusion on `ℝ`**: `exists_mem_Icc_notMem_iUnion_Ioo_of_pairwiseDisjoint`,
  `exists_pairwiseDisjoint_Ioo_cover_Icc_of_lt`.
- **Planar arc interstitial-hole theorem and sharpness**:
  `IsSpherePacking.exists_interstitialHole_tangent_on_planarClosedArc`,
  `IsSpherePacking.exists_interstitialHole_tangent`,
  `isSpherePacking_twoUnitDisks`,
  `dist_planarCirclePoint_two_zero_lt_interstitial`,
  `not_exists_interstitialHole_twoUnitDisks_of_subset_Ioo`,
  `exists_isSpherePacking_no_interstitialHole_of_arc_lt`.
-/

@[expose] public section

namespace EuclideanGeometry

/-! ### Interstitial hole radius -/

section InterstitialHoleRadius

/-- The radius of the maximal disk fitting into the interstitial hole bounded by three mutually
tangent disks of radius `R`, namely `(2 / √3 - 1) * R`. -/
noncomputable def interstitialHoleRadius (R : ℝ) : ℝ := (2 / Real.sqrt 3 - 1) * R

theorem interstitialHoleRadius_def (R : ℝ) :
    interstitialHoleRadius R = (2 / Real.sqrt 3 - 1) * R := rfl

@[simp, grind =]
theorem interstitialHoleRadius_zero : interstitialHoleRadius 0 = 0 := by
  simp [interstitialHoleRadius]

@[simp, grind =]
theorem interstitialHoleRadius_one : interstitialHoleRadius 1 = 2 / Real.sqrt 3 - 1 := by
  simp [interstitialHoleRadius]

private theorem sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

/-- For every positive packing radius `R`, `interstitialHoleRadius R` is strictly positive. -/
theorem interstitialHoleRadius_pos {R : ℝ} (hR : 0 < R) : 0 < interstitialHoleRadius R := by
  rw [interstitialHoleRadius_def]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < 2 / Real.sqrt 3 := by
    rw [lt_div_iff₀ hsqrt]; linarith [sqrt_three_lt_two]
  exact mul_pos (sub_pos.mpr h1) hR

/-- For every nonnegative packing radius `R`, `interstitialHoleRadius R` is nonnegative. -/
theorem interstitialHoleRadius_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ interstitialHoleRadius R := by
  rcases hR.eq_or_lt with rfl | hpos
  · simp
  · exact (interstitialHoleRadius_pos hpos).le

/-- The center-to-center distance `R + interstitialHoleRadius R` equals `2 / √3 * R`. -/
theorem add_interstitialHoleRadius (R : ℝ) :
    R + interstitialHoleRadius R = 2 / Real.sqrt 3 * R := by
  rw [interstitialHoleRadius_def]; ring

/-- For every positive radius `R`, `R + interstitialHoleRadius R` is positive. -/
theorem add_interstitialHoleRadius_pos {R : ℝ} (hR : 0 < R) :
    0 < R + interstitialHoleRadius R :=
  add_pos hR (interstitialHoleRadius_pos hR)

/-- Squared center-to-center distance `(R + interstitialHoleRadius R) ^ 2 = 4 / 3 * R ^ 2`. -/
theorem add_interstitialHoleRadius_sq (R : ℝ) :
    (R + interstitialHoleRadius R) ^ 2 = 4 / 3 * R ^ 2 := by
  rw [add_interstitialHoleRadius, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Clearing the denominator: `√3 * interstitialHoleRadius R = (2 - √3) * R`. -/
theorem sqrt_three_mul_interstitialHoleRadius (R : ℝ) :
    Real.sqrt 3 * interstitialHoleRadius R = (2 - Real.sqrt 3) * R := by
  rw [interstitialHoleRadius_def]
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]

/-- Scaling homogeneity: `interstitialHoleRadius (c * R) = c * interstitialHoleRadius R`. -/
theorem interstitialHoleRadius_mul (c R : ℝ) :
    interstitialHoleRadius (c * R) = c * interstitialHoleRadius R := by
  rw [interstitialHoleRadius_def, interstitialHoleRadius_def]; ring

/-- Additivity of `interstitialHoleRadius`. -/
theorem interstitialHoleRadius_add (R₁ R₂ : ℝ) :
    interstitialHoleRadius (R₁ + R₂) = interstitialHoleRadius R₁ + interstitialHoleRadius R₂ := by
  rw [interstitialHoleRadius_def, interstitialHoleRadius_def, interstitialHoleRadius_def]; ring

/-- For every positive radius `R`, the interstitial hole radius is strictly smaller than `R`. -/
theorem interstitialHoleRadius_lt_self {R : ℝ} (hR : 0 < R) : interstitialHoleRadius R < R := by
  rw [interstitialHoleRadius_def]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < Real.sqrt 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have h2 : 2 / Real.sqrt 3 < 2 := by rw [div_lt_iff₀ hsqrt]; linarith
  nlinarith

end InterstitialHoleRadius

/-! ### Three-sphere interstitial rigidity in real inner product spaces -/

section ThreeSphereRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-vector polarization identity in any real inner product space:
`‖u₀ + u₁ + u₂‖^2 + ‖u₀ - u₁‖^2 + ‖u₁ - u₂‖^2 + ‖u₂ - u₀‖^2 = 3 * (‖u₀‖^2 + ‖u₁‖^2 + ‖u₂‖^2)`. -/
theorem norm_add_three_sq_add_pairwise_sub_sq (u₀ u₁ u₂ : E) :
    ‖u₀ + u₁ + u₂‖ ^ 2 + ‖u₀ - u₁‖ ^ 2 + ‖u₁ - u₂‖ ^ 2 + ‖u₂ - u₀‖ ^ 2 =
      3 * (‖u₀‖ ^ 2 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  rw [norm_add_sq_real (u₀ + u₁) u₂, norm_add_sq_real u₀ u₁,
    norm_sub_sq_real u₀ u₁, norm_sub_sq_real u₁ u₂, norm_sub_sq_real u₂ u₀,
    inner_add_left, real_inner_comm u₂ u₀]
  ring

/-- Three-sphere interstitial rigidity: if three centers `c₀, c₁, c₂` in a real inner product space
are pairwise at distance at least `2 * R` (`R > 0`), no point `h` can simultaneously satisfy
`dist h c₀ ≤ R + interstitialHoleRadius R`, `dist h c₁ < R + interstitialHoleRadius R`, and
`dist h c₂ < R + interstitialHoleRadius R`. -/
theorem not_dist_lt_interstitial_triple {R : ℝ} (hR : 0 < R) {c₀ c₁ c₂ h : E}
    (h01 : 2 * R ≤ dist c₀ c₁) (h12 : 2 * R ≤ dist c₁ c₂) (h20 : 2 * R ≤ dist c₂ c₀) :
    ¬ (dist h c₀ ≤ R + interstitialHoleRadius R ∧
      dist h c₁ < R + interstitialHoleRadius R ∧
      dist h c₂ < R + interstitialHoleRadius R) := by
  rintro ⟨hd₀, hd₁, hd₂⟩
  let D : ℝ := R + interstitialHoleRadius R
  have hD_pos : 0 < D := add_interstitialHoleRadius_pos hR
  have hD_sq : D ^ 2 = 4 / 3 * R ^ 2 := add_interstitialHoleRadius_sq R
  let u₀ : E := c₀ - h
  let u₁ : E := c₁ - h
  let u₂ : E := c₂ - h
  have hu₀ : ‖u₀‖ = dist h c₀ := by rw [dist_comm, dist_eq_norm]
  have hu₁ : ‖u₁‖ = dist h c₁ := by rw [dist_comm, dist_eq_norm]
  have hu₂ : ‖u₂‖ = dist h c₂ := by rw [dist_comm, dist_eq_norm]
  have hu01 : 2 * R ≤ ‖u₀ - u₁‖ := by
    simpa [u₀, u₁, dist_eq_norm, sub_sub_sub_cancel_right] using h01
  have hu12 : 2 * R ≤ ‖u₁ - u₂‖ := by
    simpa [u₁, u₂, dist_eq_norm, sub_sub_sub_cancel_right] using h12
  have hu20 : 2 * R ≤ ‖u₂ - u₀‖ := by
    simpa [u₂, u₀, dist_eq_norm, sub_sub_sub_cancel_right] using h20
  have h01_sq : (2 * R) ^ 2 ≤ ‖u₀ - u₁‖ ^ 2 := by nlinarith [norm_nonneg (u₀ - u₁)]
  have h12_sq : (2 * R) ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 := by nlinarith [norm_nonneg (u₁ - u₂)]
  have h20_sq : (2 * R) ^ 2 ≤ ‖u₂ - u₀‖ ^ 2 := by nlinarith [norm_nonneg (u₂ - u₀)]
  have hu₀_sq : ‖u₀‖ ^ 2 ≤ D ^ 2 := by rw [hu₀]; nlinarith [dist_nonneg (x := h) (y := c₀)]
  have hu₁_sq : ‖u₁‖ ^ 2 < D ^ 2 := by rw [hu₁]; nlinarith [dist_nonneg (x := h) (y := c₁)]
  have hu₂_sq : ‖u₂‖ ^ 2 < D ^ 2 := by rw [hu₂]; nlinarith [dist_nonneg (x := h) (y := c₂)]
  have hid := norm_add_three_sq_add_pairwise_sub_sq u₀ u₁ u₂
  have hsum_nonneg : 0 ≤ ‖u₀ + u₁ + u₂‖ ^ 2 := sq_nonneg _
  linarith

/-- In a sphere packing `C` of radius `R` in a real inner product space, if `h` lies within
`R + interstitialHoleRadius R` of `c₀ ∈ C` and strictly closer than `R + interstitialHoleRadius R`
to a distinct center `c₁ ∈ C`, then every third center `c₂ ∈ C` lies at distance at least
`R + interstitialHoleRadius R` from `h`. -/
theorem IsSpherePacking.not_dist_lt_interstitial_of_triple {C : Set E} {R : ℝ}
    (hC : IsSpherePacking R C) {c₀ c₁ c₂ h : E}
    (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (hd₀ : dist h c₀ ≤ R + interstitialHoleRadius R)
    (hd₁ : dist h c₁ < R + interstitialHoleRadius R) :
    R + interstitialHoleRadius R ≤ dist h c₂ := by
  by_contra hlt
  exact not_dist_lt_interstitial_triple hC.pos
    (hC.dist_le hc₀ hc₁ h01) (hC.dist_le hc₁ hc₂ h12) (hC.dist_le hc₂ hc₀ h02.symm)
    ⟨hd₀, hd₁, not_le.mp hlt⟩

end ThreeSphereRigidity

/-! ### Planar circles, closed arcs, and 90-degree rotation -/

section PlanarCirclesAndRotation

/-- The point at radius `R` and polar angle `θ` on the circle centered at `c` in `ℝ²`. -/
noncomputable def planarCirclePoint (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  c + WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ]

theorem planarCirclePoint_def (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ = c + WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] := rfl

@[simp, grind =]
theorem planarCirclePoint_apply_zero (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ 0 = c 0 + R * Real.cos θ := rfl

@[simp, grind =]
theorem planarCirclePoint_apply_one (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ 1 = c 1 + R * Real.sin θ := rfl

@[simp, grind =]
theorem planarCirclePoint_zero_radius (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    planarCirclePoint c 0 θ = c := by ext i; fin_cases i <;> simp

/-- Displacement from the center `c` to `planarCirclePoint c R θ`. -/
theorem planarCirclePoint_sub_center (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ - c = WithLp.toLp 2 ![R * Real.cos θ, R * Real.sin θ] := by
  rw [planarCirclePoint_def, add_sub_cancel_left]

/-- Scalar-multiple representation `planarCirclePoint c R θ = c + R • (cos θ, sin θ)`. -/
theorem planarCirclePoint_eq_add_smul (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R θ = c + R • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i; fin_cases i <;> simp

/-- Periodicity of `planarCirclePoint` under adding `2 * π` to the angle. -/
@[simp, grind =]
theorem planarCirclePoint_add_two_pi (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    planarCirclePoint c R (θ + 2 * Real.pi) = planarCirclePoint c R θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity of `planarCirclePoint` under integer multiples of `2 * π`. -/
theorem planarCirclePoint_add_int_mul_two_pi (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) (k : ℤ) :
    planarCirclePoint c R (θ + k * (2 * Real.pi)) = planarCirclePoint c R θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem norm_unit_circle_vec (θ : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])]

/-- The distance from `planarCirclePoint c R θ` to the center `c` equals `|R|`. -/
theorem dist_planarCirclePoint_center (c : EuclideanSpace ℝ (Fin 2)) (R θ : ℝ) :
    dist (planarCirclePoint c R θ) c = |R| := by
  rw [dist_eq_norm, planarCirclePoint_eq_add_smul, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, norm_unit_circle_vec, mul_one]

/-- For `0 ≤ R`, the distance from `planarCirclePoint c R θ` to `c` equals `R`. -/
theorem dist_planarCirclePoint_center_of_nonneg (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 ≤ R) (θ : ℝ) : dist (planarCirclePoint c R θ) c = R := by
  rw [dist_planarCirclePoint_center, abs_of_nonneg hR]

/-- For `0 ≤ R`, `planarCirclePoint c R θ` lies on `Metric.sphere c R`. -/
theorem planarCirclePoint_mem_sphere (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R)
    (θ : ℝ) : planarCirclePoint c R θ ∈ Metric.sphere c R := by
  rw [Metric.mem_sphere]; exact dist_planarCirclePoint_center_of_nonneg c hR θ

/-- Radial distance between two points on the same ray from `c`:
`dist (planarCirclePoint c R₁ θ) (planarCirclePoint c R₂ θ) = |R₁ - R₂|`. -/
theorem dist_planarCirclePoint_radial (c : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ θ : ℝ) :
    dist (planarCirclePoint c R₁ θ) (planarCirclePoint c R₂ θ) = |R₁ - R₂| := by
  rw [dist_eq_norm, planarCirclePoint_eq_add_smul, planarCirclePoint_eq_add_smul,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_unit_circle_vec,
    mul_one]

/-- Squared chord length between two points on the circle of radius `R` centered at `c`. -/
theorem dist_planarCirclePoint_sq (c : EuclideanSpace ℝ (Fin 2)) (R θ₁ θ₂ : ℝ) :
    dist (planarCirclePoint c R θ₁) (planarCirclePoint c R θ₂) ^ 2 =
      2 * R ^ 2 * (1 - Real.cos (θ₁ - θ₂)) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, planarCirclePoint_apply_zero, planarCirclePoint_apply_one,
    Real.norm_eq_abs, sq_abs]
  have hcs₁ := Real.cos_sq_add_sin_sq θ₁
  have hcs₂ := Real.cos_sq_add_sin_sq θ₂
  rw [Real.cos_sub]
  nlinarith

/-- The closed circular arc of radius `R` centered at `c` spanning angles `θ ∈ [α, β]`. -/
noncomputable def planarClosedArc (c : EuclideanSpace ℝ (Fin 2)) (R α β : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  planarCirclePoint c R '' Set.Icc α β

theorem planarClosedArc_def (c : EuclideanSpace ℝ (Fin 2)) (R α β : ℝ) :
    planarClosedArc c R α β = planarCirclePoint c R '' Set.Icc α β := rfl

@[simp, grind =]
theorem mem_planarClosedArc_iff {c x : EuclideanSpace ℝ (Fin 2)} {R α β : ℝ} :
    x ∈ planarClosedArc c R α β ↔ ∃ θ ∈ Set.Icc α β, planarCirclePoint c R θ = x := Iff.rfl

/-- Every angle `θ ∈ [α, β]` produces a point in `planarClosedArc c R α β`. -/
theorem planarCirclePoint_mem_planarClosedArc {c : EuclideanSpace ℝ (Fin 2)} {R α β θ : ℝ}
    (hθ : θ ∈ Set.Icc α β) : planarCirclePoint c R θ ∈ planarClosedArc c R α β :=
  ⟨θ, hθ, rfl⟩

/-- For `0 ≤ R`, the closed arc `planarClosedArc c R α β` is contained in `Metric.sphere c R`. -/
theorem planarClosedArc_subset_sphere (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ} (hR : 0 ≤ R)
    (α β : ℝ) : planarClosedArc c R α β ⊆ Metric.sphere c R := by
  rintro _ ⟨θ, _, rfl⟩; exact planarCirclePoint_mem_sphere c hR θ

/-- Monotonicity of `planarClosedArc` with respect to nested angular intervals. -/
theorem planarClosedArc_mono (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) {α₁ β₁ α₂ β₂ : ℝ}
    (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) :
    planarClosedArc c R α₁ β₁ ⊆ planarClosedArc c R α₂ β₂ :=
  Set.image_mono (Set.Icc_subset_Icc hα hβ)

/-- A closed arc with `α ≤ β` is nonempty. -/
theorem planarClosedArc_nonempty (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ) {α β : ℝ} (h : α ≤ β) :
    (planarClosedArc c R α β).Nonempty :=
  ⟨planarCirclePoint c R α, planarCirclePoint_mem_planarClosedArc ⟨le_rfl, h⟩⟩

/-- Counterclockwise rotation by `π / 2` (`90°`) in `ℝ²` as a linear isometric equivalence. -/
noncomputable def planarRot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![-v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, -v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v 1, v 0]
    change ‖w‖ = ‖v‖
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (-v 1) ^ 2 + (v 0) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
      ring
    nlinarith [norm_nonneg v, norm_nonneg w]

theorem planarRot90_def (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 v = WithLp.toLp 2 ![-v 1, v 0] := rfl

@[simp, grind =]
theorem planarRot90_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRot90 v i = ![-v 1, v 0] i := rfl

@[simp, grind =]
theorem planarRot90_symm_apply (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRot90.symm v i = ![v 1, -v 0] i := rfl

theorem planarRot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : planarRot90 v 0 = -v 1 := rfl

theorem planarRot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : planarRot90 v 1 = v 0 := rfl

theorem planarRot90_symm_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90.symm v 0 = v 1 := rfl

theorem planarRot90_symm_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90.symm v 1 = -v 0 := rfl

/-- `planarRot90 v` is orthogonal to `v`. -/
theorem planarRot90_inner_self (v : EuclideanSpace ℝ (Fin 2)) :
    @inner ℝ _ _ (planarRot90 v) v = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, planarRot90_apply]
  change v 0 * (-v 1) + v 1 * v 0 = 0
  ring

/-- Applying `planarRot90` twice negates every vector. -/
theorem planarRot90_comp_planarRot90 (v : EuclideanSpace ℝ (Fin 2)) :
    planarRot90 (planarRot90 v) = -v := by
  ext i; fin_cases i <;> simp

/-- `planarRot90` advances the polar angle on origin-centered circles by `π / 2`. -/
theorem planarRot90_planarCirclePoint_zero (R θ : ℝ) :
    planarRot90 (planarCirclePoint 0 R θ) = planarCirclePoint 0 R (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private theorem cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-- Sharpness witness for three-sphere interstitial rigidity: for any `R > 0`, the vertices of a
regular triangle of side `2 * R` centered at `0` in `ℝ²` all lie at distance exactly
`R + interstitialHoleRadius R` from `0`. -/
theorem exists_equilateral_interstitial_equality {R : ℝ} (hR : 0 < R) :
    ∃ c₀ c₁ c₂ : EuclideanSpace ℝ (Fin 2),
      dist c₀ c₁ = 2 * R ∧ dist c₁ c₂ = 2 * R ∧ dist c₂ c₀ = 2 * R ∧
      dist 0 c₀ = R + interstitialHoleRadius R ∧
      dist 0 c₁ = R + interstitialHoleRadius R ∧
      dist 0 c₂ = R + interstitialHoleRadius R := by
  let D : ℝ := R + interstitialHoleRadius R
  have hD_pos : 0 < D := add_interstitialHoleRadius_pos hR
  have hD_sq : D ^ 2 = 4 / 3 * R ^ 2 := add_interstitialHoleRadius_sq R
  have hchord : ∀ θ₁ θ₂ : ℝ, Real.cos (θ₁ - θ₂) = -(1 / 2) →
      dist (planarCirclePoint 0 D θ₁) (planarCirclePoint 0 D θ₂) = 2 * R := fun θ₁ θ₂ hcos ↦ by
    have hsq : dist (planarCirclePoint 0 D θ₁) (planarCirclePoint 0 D θ₂) ^ 2 = (2 * R) ^ 2 := by
      rw [dist_planarCirclePoint_sq, hcos, hD_sq]; ring
    nlinarith [dist_nonneg (x := planarCirclePoint 0 D θ₁) (y := planarCirclePoint 0 D θ₂)]
  refine ⟨planarCirclePoint 0 D 0, planarCirclePoint 0 D (2 * Real.pi / 3),
    planarCirclePoint 0 D (4 * Real.pi / 3),
    hchord _ _ (by rw [zero_sub, Real.cos_neg, cos_two_pi_div_three_eq]),
    hchord _ _ (by rw [show (2 * Real.pi / 3 - 4 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring,
      Real.cos_neg, cos_two_pi_div_three_eq]),
    hchord _ _ (by rw [sub_zero,
      show (4 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg, cos_two_pi_div_three_eq]),
    by rw [dist_comm, dist_planarCirclePoint_center_of_nonneg 0 hD_pos.le],
    by rw [dist_comm, dist_planarCirclePoint_center_of_nonneg 0 hD_pos.le],
    by rw [dist_comm, dist_planarCirclePoint_center_of_nonneg 0 hD_pos.le]⟩

end PlanarCirclesAndRotation

/-! ### Open-interval exclusion lemma on `ℝ` -/

section OpenIntervalExclusion

/-- If a family of pairwise disjoint open intervals `(a i, b i)` on `ℝ` each have length
`b i - a i ≤ L` and `L ≤ β - α` with `α ≤ β`, then `[α, β]` contains a point outside every
`(a i, b i)`. -/
theorem exists_mem_Icc_notMem_iUnion_Ioo_of_pairwiseDisjoint {ι : Type*} {a b : ι → ℝ}
    {L α β : ℝ}
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hlen : ∀ i, b i - a i ≤ L) (harc : L ≤ β - α) (hαβ : α ≤ β) :
    ∃ θ ∈ Set.Icc α β, ∀ i, θ ∉ Set.Ioo (a i) (b i) := by
  by_cases hα : ∀ i, α ∉ Set.Ioo (a i) (b i)
  · exact ⟨α, ⟨le_rfl, hαβ⟩, hα⟩
  · push Not at hα
    rcases hα with ⟨i₀, hi₀⟩
    refine ⟨b i₀, ⟨hi₀.2.le, by linarith [hi₀.1, hlen i₀]⟩, fun i hi ↦ ?_⟩
    have hne : i₀ ≠ i := fun h ↦ lt_irrefl (b i₀) (h ▸ hi.2)
    have hm : max (a i₀) (a i) < b i₀ := max_lt (hi₀.1.trans hi₀.2) hi.1
    have hx₀ : (max (a i₀) (a i) + b i₀) / 2 ∈ Set.Ioo (a i₀) (b i₀) :=
      ⟨by linarith [le_max_left (a i₀) (a i)], by linarith⟩
    have hx : (max (a i₀) (a i) + b i₀) / 2 ∈ Set.Ioo (a i) (b i) :=
      ⟨by linarith [le_max_right (a i₀) (a i)], by linarith [hi.2]⟩
    exact Set.disjoint_left.mp (hdisj hne) hx₀ hx

/-- Sharpness of `exists_mem_Icc_notMem_iUnion_Ioo_of_pairwiseDisjoint`: whenever `β - α < L`, a
single open interval of length `L` covers `[α, β]`. -/
theorem exists_pairwiseDisjoint_Ioo_cover_Icc_of_lt {L α β : ℝ} (h : β - α < L) :
    ∃ a b : Unit → ℝ,
      (Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) ∧
      (∀ i, b i - a i ≤ L) ∧
      ∀ θ ∈ Set.Icc α β, ∃ i, θ ∈ Set.Ioo (a i) (b i) := by
  have hε : 0 < (L - (β - α)) / 2 := by linarith
  refine ⟨fun _ ↦ α - (L - (β - α)) / 2, fun _ ↦ β + (L - (β - α)) / 2,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun _ ↦ by linarith,
    fun θ hθ ↦ ⟨(), by linarith [hθ.1], by linarith [hθ.2]⟩⟩

end OpenIntervalExclusion

/-! ### Planar arc interstitial-hole theorem and sharpness -/

section PlanarArcInterstitialHole

private theorem exists_polar_coords_planar {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ φ : ℝ, v 0 = ‖v‖ * Real.cos φ ∧ v 1 = ‖v‖ * Real.sin φ := by
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_sq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  let x : ℝ := v 0 / ‖v‖
  let y : ℝ := v 1 / ‖v‖
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    rw [div_pow, div_pow, ← add_div, hnorm_sq, div_self (sq_pos_of_pos hnorm_pos).ne']
  have hx_ge : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx_le : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsin_sq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_arccos hx_ge hx_le]; dsimp only [x]; field_simp [hnorm_pos.ne']
    · have hsin_nonneg : 0 ≤ Real.sin (Real.arccos x) := by
        rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
      have hsin_eq : Real.sin (Real.arccos x) = y := by nlinarith
      rw [hsin_eq]; dsimp only [y]; field_simp [hnorm_pos.ne']
  · push Not at hy
    refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx_ge hx_le]; dsimp only [x]; field_simp [hnorm_pos.ne']
    · have hsin_nonneg : 0 ≤ Real.sin (Real.arccos x) := by
        rw [Real.sin_arccos]; exact Real.sqrt_nonneg _
      have hsin_eq : Real.sin (Real.arccos x) = -y := by nlinarith
      rw [Real.sin_neg, hsin_eq, neg_neg]; dsimp only [y]; field_simp [hnorm_pos.ne']

private theorem cos_lt_cos_iff_exists_mem_Ioo {δ t : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ Real.pi) :
    Real.cos δ < Real.cos t ↔
      ∃ k : ℤ, t ∈ Set.Ioo (2 * Real.pi * k - δ) (2 * Real.pi * k + δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hlt
    let k : ℤ := ⌊(t + Real.pi) / (2 * Real.pi)⌋
    have hk_le : (k : ℝ) ≤ (t + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hk_lt : (t + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by linarith
    have hs_lo : -Real.pi ≤ t - 2 * Real.pi * k := by
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ t + Real.pi := (le_div_iff₀ h2pi).mp hk_le
      linarith
    have hs_hi : t - 2 * Real.pi * k < Real.pi := by
      have h2 : t + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk_lt
      linarith
    let s : ℝ := t - 2 * Real.pi * k
    have hs_abs : |s| ≤ Real.pi := abs_le.mpr ⟨hs_lo, hs_hi.le⟩
    have hcos_eq : Real.cos |s| = Real.cos t := by
      rw [Real.cos_abs, show s = t + (-k : ℤ) * (2 * Real.pi) by
        dsimp only [s]; push_cast; ring, Real.cos_add_int_mul_two_pi]
    have habs_lt : |s| < δ := by
      by_contra hge
      push Not at hge
      have hanti : Real.cos |s| ≤ Real.cos δ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hδ_pos.le, hδ_le⟩ ⟨abs_nonneg s, hs_abs⟩ hge
      linarith
    rcases abs_lt.mp habs_lt with ⟨h1, h2⟩
    exact ⟨k, by dsimp only [s] at h1; linarith, by dsimp only [s] at h2; linarith⟩
  · rintro ⟨k, h1, h2⟩
    let s : ℝ := t - 2 * Real.pi * k
    have habs_lt : |s| < δ := abs_lt.mpr ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have hcos_eq : Real.cos |s| = Real.cos t := by
      rw [Real.cos_abs, show s = t + (-k : ℤ) * (2 * Real.pi) by
        dsimp only [s]; push_cast; ring, Real.cos_add_int_mul_two_pi]
    rw [← hcos_eq]
    exact Real.strictAntiOn_cos ⟨abs_nonneg s, habs_lt.le.trans hδ_le⟩ ⟨hδ_pos.le, hδ_le⟩ habs_lt

private theorem dist_planarCirclePoint_lt_iff_cos_gt {c₀ c : EuclideanSpace ℝ (Fin 2)}
    {D φ θ : ℝ} (hD : 0 < D) (hc_ne : c ≠ c₀)
    (hφ₀ : (c - c₀) 0 = dist c c₀ * Real.cos φ)
    (hφ₁ : (c - c₀) 1 = dist c c₀ * Real.sin φ) :
    dist (planarCirclePoint c₀ D θ) c < D ↔
      dist c c₀ / (2 * D) < Real.cos (θ - φ) := by
  have hd_pos : 0 < dist c c₀ := dist_pos.mpr hc_ne
  have hsq_eq : dist (planarCirclePoint c₀ D θ) c ^ 2 =
      D ^ 2 - 2 * D * dist c c₀ * Real.cos (θ - φ) + dist c c₀ ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, planarCirclePoint_apply_zero, planarCirclePoint_apply_one,
      Real.norm_eq_abs, sq_abs]
    have h0 : c₀ 0 + D * Real.cos θ - c 0 = D * Real.cos θ - (c - c₀) 0 := by
      simp [PiLp.sub_apply]; ring
    have h1 : c₀ 1 + D * Real.sin θ - c 1 = D * Real.sin θ - (c - c₀) 1 := by
      simp [PiLp.sub_apply]; ring
    rw [h0, h1, hφ₀, hφ₁, Real.cos_sub]
    have hcsθ := Real.cos_sq_add_sin_sq θ
    have hcsφ := Real.cos_sq_add_sin_sq φ
    nlinarith
  have hlt_sq : dist (planarCirclePoint c₀ D θ) c < D ↔
      dist (planarCirclePoint c₀ D θ) c ^ 2 < D ^ 2 :=
    ⟨fun h ↦ by nlinarith [dist_nonneg (x := planarCirclePoint c₀ D θ) (y := c)],
     fun h ↦ by nlinarith [dist_nonneg (x := planarCirclePoint c₀ D θ) (y := c)]⟩
  rw [hlt_sq, hsq_eq, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

private theorem disjoint_two_pi_shifts_Ioo {φ δ : ℝ} (hδ : δ ≤ Real.pi / 6)
    {k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) :
    Disjoint (Set.Ioo (φ + 2 * Real.pi * k₁ - δ) (φ + 2 * Real.pi * k₁ + δ))
      (Set.Ioo (φ + 2 * Real.pi * k₂ - δ) (φ + 2 * Real.pi * k₂ + δ)) := by
  rw [Set.disjoint_left]
  intro θ hθ₁ hθ₂
  have h1 : |θ - (φ + 2 * Real.pi * k₁)| < Real.pi / 6 :=
    (abs_lt.mpr ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩).trans_le hδ
  have h2 : |θ - (φ + 2 * Real.pi * k₂)| < Real.pi / 6 :=
    (abs_lt.mpr ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩).trans_le hδ
  have hdiff : |(2 * Real.pi * (k₂ : ℝ) - 2 * Real.pi * (k₁ : ℝ))| < Real.pi / 3 := by
    have htri := abs_sub (θ - (φ + 2 * Real.pi * k₁)) (θ - (φ + 2 * Real.pi * k₂))
    have heq : (θ - (φ + 2 * Real.pi * k₁)) - (θ - (φ + 2 * Real.pi * k₂)) =
        2 * Real.pi * (k₂ : ℝ) - 2 * Real.pi * (k₁ : ℝ) := by ring
    rw [heq] at htri; linarith
  have hk_abs : (1 : ℝ) ≤ |(k₂ : ℝ) - (k₁ : ℝ)| := by
    have h1z : (1 : ℤ) ≤ |k₂ - k₁| := Int.one_le_abs (sub_ne_zero.mpr hk.symm)
    exact_mod_cast h1z
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith [Real.pi_pos])] at hdiff
  nlinarith [Real.pi_pos]

/-- **Planar arc interstitial-hole theorem**: in any radius-`R` planar sphere packing `C` and any
center `c₀ ∈ C`, every closed arc of central angle at least `π / 3` on the boundary circle of `c₀`
contains a point `p = planarCirclePoint c₀ R θ` whose outward tangent disk of radius
`interstitialHoleRadius R` (centered at `h = planarCirclePoint c₀ (R + interstitialHoleRadius R) θ`)
is disjoint from the interiors of all disks in `C`. -/
theorem IsSpherePacking.exists_interstitialHole_tangent_on_planarClosedArc
    {C : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ} (hC : IsSpherePacking R C)
    {c₀ : EuclideanSpace ℝ (Fin 2)} (hc₀ : c₀ ∈ C) {α β : ℝ} (harc : Real.pi / 3 ≤ β - α) :
    ∃ θ ∈ Set.Icc α β,
      let p := planarCirclePoint c₀ R θ
      let h := planarCirclePoint c₀ (R + interstitialHoleRadius R) θ
      p ∈ planarClosedArc c₀ R α β ∧
      dist h c₀ = R + interstitialHoleRadius R ∧
      dist h p = interstitialHoleRadius R ∧
      ∀ c ∈ C, R + interstitialHoleRadius R ≤ dist h c := by
  let D : ℝ := R + interstitialHoleRadius R
  have hR : 0 < R := hC.pos
  have hD_pos : 0 < D := add_interstitialHoleRadius_pos hR
  have hD_eq : D = 2 / Real.sqrt 3 * R := add_interstitialHoleRadius R
  let Near := { c : EuclideanSpace ℝ (Fin 2) // c ∈ C ∧ c ≠ c₀ ∧ dist c c₀ < 2 * D }
  have hpolar : ∀ u : Near, ∃ φ : ℝ,
      (u.val - c₀) 0 = dist u.val c₀ * Real.cos φ ∧
          (u.val - c₀) 1 = dist u.val c₀ * Real.sin φ := by
    intro u
    have hsub_ne : u.val - c₀ ≠ 0 := sub_ne_zero.mpr u.property.2.1
    simpa [dist_eq_norm] using exists_polar_coords_planar hsub_ne
  choose φ hφ₀ hφ₁ using hpolar
  let δ : Near → ℝ := fun u ↦ Real.arccos (dist u.val c₀ / (2 * D))
  have hratio_ge : ∀ u : Near, Real.sqrt 3 / 2 ≤ dist u.val c₀ / (2 * D) := by
    intro u
    have hd_ge : 2 * R ≤ dist u.val c₀ := hC.dist_le u.property.1 hc₀ u.property.2.1
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hprod : Real.sqrt 3 / 2 * (2 * D) = 2 * R := by
      rw [hD_eq]; field_simp [hsqrt.ne']
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hratio_lt : ∀ u : Near, dist u.val c₀ / (2 * D) < 1 := fun u ↦
    (div_lt_one (by linarith)).mpr u.property.2.2
  have hδ_pos : ∀ u : Near, 0 < δ u := fun u ↦ by
    dsimp only [δ]
    rw [← Real.arccos_one]
    exact Real.strictAntiOn_arccos
      ⟨by linarith [hratio_ge u, Real.sqrt_nonneg 3], (hratio_lt u).le⟩
      ⟨by norm_num, le_rfl⟩ (hratio_lt u)
  have hδ_le : ∀ u : Near, δ u ≤ Real.pi / 6 := fun u ↦ by
    dsimp only [δ]
    have hpi6 : Real.arccos (Real.sqrt 3 / 2) = Real.pi / 6 := by
      rw [← Real.cos_pi_div_six,
        Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [← hpi6]
    exact Real.strictAntiOn_arccos.antitoneOn
      ⟨by linarith [Real.sqrt_nonneg 3], by linarith [sqrt_three_lt_two]⟩
      ⟨by linarith [hratio_ge u, Real.sqrt_nonneg 3], (hratio_lt u).le⟩ (hratio_ge u)
  have hcos_δ : ∀ u : Near, Real.cos (δ u) = dist u.val c₀ / (2 * D) := fun u ↦
    Real.cos_arccos (by linarith [hratio_ge u, Real.sqrt_nonneg 3]) (hratio_lt u).le
  let a : Near × ℤ → ℝ := fun p ↦ φ p.1 + 2 * Real.pi * p.2 - δ p.1
  let b : Near × ℤ → ℝ := fun p ↦ φ p.1 + 2 * Real.pi * p.2 + δ p.1
  have hmem_imp_lt : ∀ (u : Near) (k : ℤ) (θ : ℝ),
      θ ∈ Set.Ioo (a (u, k)) (b (u, k)) → dist (planarCirclePoint c₀ D θ) u.val < D := by
    intro u k θ hθ
    rw [dist_planarCirclePoint_lt_iff_cos_gt hD_pos u.property.2.1 (hφ₀ u) (hφ₁ u), ← hcos_δ u,
      cos_lt_cos_iff_exists_mem_Ioo (hδ_pos u) ((hδ_le u).trans (by linarith [Real.pi_pos]))]
    exact ⟨k, by dsimp only [a] at hθ; linarith [hθ.1], by dsimp only [b] at hθ; linarith [hθ.2]⟩
  have hdisj : Pairwise fun p q : Near × ℤ ↦
      Disjoint (Set.Ioo (a p) (b p)) (Set.Ioo (a q) (b q)) := by
    rintro ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ hne
    by_cases hu : u₁ = u₂
    · subst hu
      exact disjoint_two_pi_shifts_Ioo (hδ_le u₁) fun hk ↦ hne (Prod.ext rfl hk)
    · rw [Set.disjoint_left]
      intro θ hθ₁ hθ₂
      have hu_val : u₁.val ≠ u₂.val := fun h ↦ hu (Subtype.ext h)
      have hd₀ : dist (planarCirclePoint c₀ D θ) c₀ ≤ D :=
        (dist_planarCirclePoint_center_of_nonneg c₀ hD_pos.le θ).le
      have hge := hC.not_dist_lt_interstitial_of_triple hc₀ u₁.property.1 u₂.property.1
        u₁.property.2.1.symm u₂.property.2.1.symm hu_val hd₀ (hmem_imp_lt u₁ k₁ θ hθ₁)
      linarith [hmem_imp_lt u₂ k₂ θ hθ₂]
  have hlen : ∀ p : Near × ℤ, b p - a p ≤ Real.pi / 3 := fun p ↦ by
    dsimp only [a, b]; linarith [hδ_le p.1]
  rcases exists_mem_Icc_notMem_iUnion_Ioo_of_pairwiseDisjoint hdisj hlen harc
    (by linarith [Real.pi_pos]) with ⟨θ, hθ_mem, hθ_out⟩
  refine ⟨θ, hθ_mem, planarCirclePoint_mem_planarClosedArc hθ_mem,
    dist_planarCirclePoint_center_of_nonneg c₀ hD_pos.le θ, ?_, fun c hc ↦ ?_⟩
  · rw [dist_planarCirclePoint_radial, add_sub_cancel_left,
      abs_of_pos (interstitialHoleRadius_pos hR)]
  · by_cases hcc₀ : c = c₀
    · rw [hcc₀, dist_planarCirclePoint_center_of_nonneg c₀ hD_pos.le θ]
    · by_cases hfar : 2 * D ≤ dist c c₀
      · have htri := dist_triangle c (planarCirclePoint c₀ D θ) c₀
        rw [dist_comm c (planarCirclePoint c₀ D θ),
          dist_planarCirclePoint_center_of_nonneg c₀ hD_pos.le θ] at htri
        linarith
      · push Not at hfar
        let u : Near := ⟨c, hc, hcc₀, hfar⟩
        by_contra hlt
        push Not at hlt
        have hcos : Real.cos (δ u) < Real.cos (θ - φ u) := by
          rw [hcos_δ u]
          exact (dist_planarCirclePoint_lt_iff_cos_gt hD_pos hcc₀ (hφ₀ u) (hφ₁ u)).mp hlt
        rcases (cos_lt_cos_iff_exists_mem_Ioo (hδ_pos u)
          ((hδ_le u).trans (by linarith [Real.pi_pos]))).mp hcos with ⟨k, hk1, hk2⟩
        exact hθ_out (u, k) ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩

/-- Unconstrained planar interstitial-hole tangency: around any center `c₀ ∈ C` of a planar sphere
packing `C` of radius `R`, there exists a tangent interstitial disk of radius
`interstitialHoleRadius R` disjoint from the interiors of all disks in `C`. -/
theorem IsSpherePacking.exists_interstitialHole_tangent
    {C : Set (EuclideanSpace ℝ (Fin 2))} {R : ℝ} (hC : IsSpherePacking R C)
    {c₀ : EuclideanSpace ℝ (Fin 2)} (hc₀ : c₀ ∈ C) :
    ∃ θ : ℝ,
      let p := planarCirclePoint c₀ R θ
      let h := planarCirclePoint c₀ (R + interstitialHoleRadius R) θ
      dist h c₀ = R + interstitialHoleRadius R ∧
      dist h p = interstitialHoleRadius R ∧
      ∀ c ∈ C, R + interstitialHoleRadius R ≤ dist h c := by
  rcases hC.exists_interstitialHole_tangent_on_planarClosedArc hc₀ (α := 0) (β := Real.pi / 3)
    (by linarith) with ⟨θ, _, _, h1, h2, h3⟩
  exact ⟨θ, h1, h2, h3⟩

private theorem dist_two_zero_eq :
    dist (WithLp.toLp 2 ![(2 : ℝ), 0]) (0 : EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [dist_zero_right]
  have hsq : ‖(WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]

/-- Sharpness calculation on the two-disk unit packing `{0, (2, 0)}`: for every angle
`θ ∈ (-π / 6, π / 6)`, the candidate interstitial hole center at angle `θ` around `0` lies strictly
inside radius `1 + interstitialHoleRadius 1` of `(2, 0)`. -/
theorem dist_planarCirclePoint_two_zero_lt_interstitial {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 6) (Real.pi / 6)) :
    dist (planarCirclePoint 0 (1 + interstitialHoleRadius 1) θ) (WithLp.toLp 2 ![(2 : ℝ), 0]) <
      1 + interstitialHoleRadius 1 := by
  let D : ℝ := 1 + interstitialHoleRadius 1
  have hD_pos : 0 < D := add_interstitialHoleRadius_pos zero_lt_one
  have hD_eq : D = 2 / Real.sqrt 3 := by
    dsimp only [D]; rw [add_interstitialHoleRadius, mul_one]
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
  have hc₁_ne : c₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [c₁] at h0
  have hd_eq : dist c₁ 0 = 2 := dist_two_zero_eq
  have hφ₀ : (c₁ - 0) 0 = dist c₁ 0 * Real.cos 0 := by simp [c₁, hd_eq]
  have hφ₁ : (c₁ - 0) 1 = dist c₁ 0 * Real.sin 0 := by simp [c₁, hd_eq]
  rw [dist_planarCirclePoint_lt_iff_cos_gt hD_pos hc₁_ne hφ₀ hφ₁, sub_zero, hd_eq, hD_eq]
  have hratio : (2 : ℝ) / (2 * (2 / Real.sqrt 3)) = Real.sqrt 3 / 2 := by
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
  rw [hratio, ← Real.cos_pi_div_six, ← Real.cos_abs θ]
  have habs_lt : |θ| < Real.pi / 6 := abs_lt.mpr ⟨by linarith [hθ.1], hθ.2⟩
  exact Real.strictAntiOn_cos ⟨abs_nonneg θ, habs_lt.le.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs_lt

/-- The two-disk configuration `{0, (2, 0)}` in `ℝ²` is a unit sphere packing. -/
theorem isSpherePacking_twoUnitDisks :
    IsSpherePacking 1 ({0, WithLp.toLp 2 ![(2 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨zero_lt_one, ?_⟩
  rintro x (rfl | rfl) y (rfl | rfl) hne
  · exact absurd rfl hne
  · rw [dist_comm, dist_two_zero_eq]; norm_num
  · rw [dist_two_zero_eq]; norm_num
  · exact absurd rfl hne

/-- Sharpness on the two-disk packing `{0, (2, 0)}`: no closed arc `[α, β] ⊆ (-π / 6, π / 6)`
admits a tangent unit-packing interstitial hole around `0`. -/
theorem not_exists_interstitialHole_twoUnitDisks_of_subset_Ioo {α β : ℝ}
    (hsub : Set.Icc α β ⊆ Set.Ioo (-Real.pi / 6) (Real.pi / 6)) :
    ¬ ∃ θ ∈ Set.Icc α β,
      ∀ c ∈ ({0, WithLp.toLp 2 ![(2 : ℝ), 0]} : Set (EuclideanSpace ℝ (Fin 2))),
        1 + interstitialHoleRadius 1 ≤
          dist (planarCirclePoint 0 (1 + interstitialHoleRadius 1) θ) c := by
  rintro ⟨θ, hθ, hpack⟩
  have hge := hpack (WithLp.toLp 2 ![(2 : ℝ), 0]) (by simp)
  have hlt := dist_planarCirclePoint_two_zero_lt_interstitial (hsub hθ)
  linarith

/-- Sharpness of the `π / 3` central-angle threshold: for every `δ < π / 3`, there exist a unit
planar sphere packing `C`, a center `c₀ ∈ C`, and a closed arc `[α, β]` of central angle
`β - α = δ` admitting no tangent interstitial hole around `c₀`. -/
theorem exists_isSpherePacking_no_interstitialHole_of_arc_lt {δ : ℝ} (hδ : δ < Real.pi / 3) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (c₀ : EuclideanSpace ℝ (Fin 2)) (α β : ℝ),
      IsSpherePacking 1 C ∧ c₀ ∈ C ∧ β - α = δ ∧
      ¬ ∃ θ ∈ Set.Icc α β,
        ∀ c ∈ C, 1 + interstitialHoleRadius 1 ≤
          dist (planarCirclePoint c₀ (1 + interstitialHoleRadius 1) θ) c := by
  refine ⟨{0, WithLp.toLp 2 ![(2 : ℝ), 0]}, 0, -(δ / 2), δ / 2,
    isSpherePacking_twoUnitDisks, by simp, by ring, ?_⟩
  exact not_exists_interstitialHole_twoUnitDisks_of_subset_Ioo fun θ hθ ↦
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

end PlanarArcInterstitialHole

end EuclideanGeometry
