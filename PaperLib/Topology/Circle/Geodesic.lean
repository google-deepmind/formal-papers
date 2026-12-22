module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.Circle.Arc
import TauCeti.Topology.Circle.Metric

/-!
# Intrinsic Geodesic Distance, Cyclic Order, and Pair Separation on the Circle

This module develops three foundational structures on the complex unit circle `Circle`:

1. **Intrinsic shortest-arc geodesic distance (`Circle.geodesicDist`)**: defined as the shorter of
   the two oriented arc lengths `min (Circle.angleDiff x y) (Circle.angleDiff y x)`, taking values
   in `[0, π]`. We establish its metric axioms (reflexivity, symmetry, positivity, triangle
   inequality), invariance under rotations, inversion, and antipodal negation, its principal-value
   argument formula `|Complex.arg ((y * x⁻¹ : Circle) : ℂ)|`, its characterization of antipodal
   pairs (`geodesicDist x y = π ↔ x = -y`), joint continuity, and identification of open geodesic
   balls with `Circle.centeredArc` and its translates.
2. **Exact chord–geodesic formulas and sharp bi-Lipschitz equivalence**: the ambient Euclidean
   chord metric `dist x y` and intrinsic geodesic distance satisfy
   `dist x y = 2 * Real.sin (geodesicDist x y / 2)` and
   `geodesicDist x y = 2 * Real.arcsin (dist x y / 2)`, yielding the global bi-Lipschitz bounds
   `2 / π * geodesicDist x y ≤ dist x y ≤ geodesicDist x y` (equivalently
   `geodesicDist x y ≤ π / 2 * dist x y`) with sharp equality characterizations (`x = y` for the
   upper chord bound and `x = y ∨ x = -y` for Jordan's lower chord bound).
3. **Counterclockwise strict cyclic order (`Circle.IsStrictCyclicTriple`) and pair separation
   (`Circle.Separates`)**: defined geometrically via membership in the open counterclockwise arc
   `Circle.path x z '' Set.Ioo 0 1`, characterized equivalently by strict inequalities and additive
   cocycle identities for `Circle.angleDiff` (`Circle.isStrictCyclicTriple_tfae`), shown to satisfy
   Huntington's strict cyclic order axioms (distinctness, cyclic rotation, asymmetry, transitivity,
   and totality on pairwise distinct triples) together with group symmetries, and bridged to
   point-set topology via `Separates a b c d ↔ ¬ JoinedIn ({a, b}ᶜ) c d` and
   `Separates a b c d ↔ connectedComponentIn ({a, b}ᶜ) c ≠ connectedComponentIn ({a, b}ᶜ) d`.

## Main declarations

* `Circle.geodesicDist`, `Circle.geodesicDist_def`, `Circle.geodesicDist_eq_abs_arg_div`,
  `Circle.geodesicDist_eq_pi_iff`, `Circle.geodesicDist_triangle`, `Circle.continuous_geodesicDist`,
  `Circle.setOf_geodesicDist_one_lt_eq_centeredArc`,
  `Circle.setOf_geodesicDist_lt_eq_mul_image_centeredArc`, `Circle.isOpen_setOf_geodesicDist_lt`:
  intrinsic shortest-arc geodesic metric and open geodesic balls on `Circle`.
* `Circle.dist_eq_two_mul_sin_geodesicDist_div_two`,
  `Circle.geodesicDist_eq_two_mul_arcsin_dist_div_two`, `Circle.dist_le_geodesicDist`,
  `Circle.geodesicDist_le_pi_div_two_mul_dist`, `Circle.two_div_pi_mul_geodesicDist_le_dist`,
  `Circle.dist_eq_geodesicDist_iff`, `Circle.geodesicDist_eq_pi_div_two_mul_dist_iff`: exact
  chord–geodesic conversion formulas and sharp bi-Lipschitz bounds.
* `Circle.IsStrictCyclicTriple`, `Circle.isStrictCyclicTriple_iff`,
  `Circle.isStrictCyclicTriple_iff_angleDiff_lt`, `Circle.isStrictCyclicTriple_iff_angleDiff_add`,
  `Circle.isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi`, `Circle.isStrictCyclicTriple_tfae`,
  `Circle.IsStrictCyclicTriple.rotate`, `Circle.IsStrictCyclicTriple.asymm`,
  `Circle.IsStrictCyclicTriple.trans`, `Circle.isStrictCyclicTriple_or_swap_of_ne`:
  counterclockwise strict cyclic order and Huntington's axioms.
* `Circle.Separates`, `Circle.separates_iff`, `Circle.separates_comm`,
  `Circle.connectedComponentIn_compl_pair_eq_of_mem_path_Ioo`,
  `Circle.separates_iff_not_joinedIn_compl_pair`,
  `Circle.separates_iff_connectedComponentIn_compl_pair_ne`: cyclic pair separation and its
  topological equivalences in `({a, b} : Set Circle)ᶜ`.
* `Circle.isStrictCyclicTriple_one_exp_pi_div_two_neg_one`,
  `Circle.not_isStrictCyclicTriple_one_neg_one_exp_pi_div_two`,
  `Circle.separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two`,
  `Circle.not_separates_one_exp_pi_div_two_neg_one_exp_neg_pi_div_two`: explicit positive and
  negative witnesses at `1`, `exp (π / 2)`, `-1`, `exp (-π / 2)`.

## References

* Chetan Gupta, Vimal Raj Sharma, Raghunath Tewari, *Efficient Isolation of Perfect Matching in
  $\boldsymbol{O}(\log \boldsymbol{n})$ Genus Bipartite Graphs*, doi:10.4230/LIPIcs.MFCS.2020.43
  (2020) (source licensed under CC BY 3.0).
-/

public section

namespace Circle

open Set

/-! ### Internal helpers on `Circle.angleDiff` and `Complex.arg` -/

private lemma angleDiff_self (x : Circle) : angleDiff x x = 0 := by
  simp [angleDiff]

private lemma angleDiff_eq_of_exp_mul {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : exp θ * x = y) : angleDiff x y = θ := by
  have heq : exp (angleDiff x y) = exp θ :=
    mul_right_cancel ((exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨angleDiff_nonneg x y, angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

private lemma angleDiff_mul_left (c x y : Circle) : angleDiff (c * x) (c * y) = angleDiff x y :=
  angleDiff_eq_of_exp_mul (angleDiff_nonneg x y) (angleDiff_lt_two_pi x y) <| by
    rw [← mul_assoc, mul_comm (exp (angleDiff x y)) c, mul_assoc, exp_angleDiff_mul]

private lemma angleDiff_mul_right (x y c : Circle) : angleDiff (x * c) (y * c) = angleDiff x y := by
  rw [mul_comm x c, mul_comm y c, angleDiff_mul_left]

private lemma angleDiff_inv (x y : Circle) : angleDiff x⁻¹ y⁻¹ = angleDiff y x :=
  angleDiff_eq_of_exp_mul (angleDiff_nonneg y x) (angleDiff_lt_two_pi y x) <| by
    apply mul_left_cancel (a := y)
    calc
      y * (exp (angleDiff y x) * x⁻¹) = (exp (angleDiff y x) * y) * x⁻¹ := by
        rw [← mul_assoc, mul_comm y (exp (angleDiff y x))]
      _ = x * x⁻¹ := by rw [exp_angleDiff_mul]
      _ = y * y⁻¹ := by simp

private lemma abs_arg_exp_le (θ : ℝ) : |Complex.arg (exp θ : ℂ)| ≤ |θ| := by
  rcases le_or_gt Real.pi |θ| with hπ | hπ
  · exact (Complex.abs_arg_le_pi (exp θ : ℂ)).trans hπ
  · rw [arg_exp (neg_lt_of_abs_lt hπ) (lt_of_abs_lt hπ).le]

private lemma abs_arg_eq_pi_iff {z : Circle} : |Complex.arg (z : ℂ)| = Real.pi ↔ z = -1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have harg : Complex.arg (z : ℂ) = Real.pi := by
      rcases le_or_gt 0 (Complex.arg (z : ℂ)) with h0 | h0
      · rwa [abs_of_nonneg h0] at h
      · exfalso
        rw [abs_of_neg h0] at h
        linarith [Complex.neg_pi_lt_arg (z : ℂ)]
    exact arg_eq_arg.mp (harg.trans Complex.arg_neg_one.symm)
  · rintro rfl
    simp [abs_of_pos Real.pi_pos]

private lemma path_image_Ioo_of_ne {x z : Circle} (hxz : x ≠ z) :
    path x z '' Ioo 0 1 =
      exp '' Ioo (Complex.arg (x : ℂ)) (angleDiff x z + Complex.arg (x : ℂ)) := by
  have hIoo_unit : (Ioo 0 1 : Set unitInterval) = Ico 0 1 ∩ Ioc 0 1 := by
    ext t
    simp only [mem_Ioo, mem_inter_iff, mem_Ico, mem_Ioc]
    grind
  have hIoo_real : Ioo (Complex.arg (x : ℂ)) (angleDiff x z + Complex.arg (x : ℂ)) =
      Ico (Complex.arg (x : ℂ)) (angleDiff x z + Complex.arg (x : ℂ)) ∩
        Ioc (Complex.arg (x : ℂ)) (angleDiff x z + Complex.arg (x : ℂ)) := by
    ext t
    simp only [mem_Ioo, mem_inter_iff, mem_Ico, mem_Ioc]
    grind
  have hinj : InjOn exp (Icc (Complex.arg (x : ℂ)) (angleDiff x z + Complex.arg (x : ℂ))) :=
    exp_injOn_Icc (by simpa using angleDiff_lt_two_pi x z)
  rw [hIoo_unit, image_inter (path_injective_of_ne hxz), path_image_Ico_of_ne hxz,
    path_image_Ioc_of_ne hxz, ← hinj.image_inter Ico_subset_Icc_self Ioc_subset_Icc_self,
    ← hIoo_real]

/-! ### 1. Intrinsic shortest-arc geodesic distance -/

/-- The intrinsic shortest-arc geodesic distance between two points `x` and `y` on `Circle`,
defined as the minimum of the counterclockwise and clockwise arc lengths `Circle.angleDiff x y`
and `Circle.angleDiff y x`. -/
noncomputable def geodesicDist (x y : Circle) : ℝ :=
  min (angleDiff x y) (angleDiff y x)

/-- Unfolding identity for `Circle.geodesicDist`. -/
theorem geodesicDist_def (x y : Circle) :
    geodesicDist x y = min (angleDiff x y) (angleDiff y x) := by
  rfl

/-- The intrinsic geodesic distance from any point of `Circle` to itself is `0`. -/
@[simp, grind =]
theorem geodesicDist_self (x : Circle) : geodesicDist x x = 0 := by
  rw [geodesicDist_def, angleDiff_self, min_self]

/-- The intrinsic geodesic distance on `Circle` is nonnegative. -/
theorem geodesicDist_nonneg (x y : Circle) : 0 ≤ geodesicDist x y :=
  le_min (angleDiff_nonneg x y) (angleDiff_nonneg y x)

/-- The intrinsic geodesic distance on `Circle` is symmetric. -/
theorem geodesicDist_comm (x y : Circle) : geodesicDist x y = geodesicDist y x :=
  min_comm (angleDiff x y) (angleDiff y x)

/-- The intrinsic geodesic distance between `x` and `y` vanishes if and only if `x = y`. -/
@[simp, grind =]
theorem geodesicDist_eq_zero_iff {x y : Circle} : geodesicDist x y = 0 ↔ x = y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · refine ⟨fun h ↦ (hne ?_).elim, fun h ↦ (hne h).elim⟩
    have hpos : 0 < geodesicDist x y := lt_min (angleDiff_pos hne) (angleDiff_pos hne.symm)
    exact (hpos.ne' h).elim

/-- The intrinsic geodesic distance between `x` and `y` is strictly positive if and only if
`x ≠ y`. -/
theorem geodesicDist_pos_iff {x y : Circle} : 0 < geodesicDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, geodesicDist_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨geodesicDist_nonneg x y, h⟩⟩

/-- Left multiplication by `c : Circle` is an isometry for `Circle.geodesicDist`. -/
theorem geodesicDist_mul_left (c x y : Circle) :
    geodesicDist (c * x) (c * y) = geodesicDist x y := by
  rw [geodesicDist_def, geodesicDist_def, angleDiff_mul_left, angleDiff_mul_left]

/-- Right multiplication by `c : Circle` is an isometry for `Circle.geodesicDist`. -/
theorem geodesicDist_mul_right (x y c : Circle) :
    geodesicDist (x * c) (y * c) = geodesicDist x y := by
  rw [geodesicDist_def, geodesicDist_def, angleDiff_mul_right, angleDiff_mul_right]

/-- Group inversion on `Circle` preserves `Circle.geodesicDist`. -/
@[simp]
theorem geodesicDist_inv (x y : Circle) : geodesicDist x⁻¹ y⁻¹ = geodesicDist x y := by
  rw [geodesicDist_def, geodesicDist_def, angleDiff_inv, angleDiff_inv, min_comm]

/-- Antipodal negation on `Circle` preserves `Circle.geodesicDist`. -/
@[simp]
theorem geodesicDist_neg (x y : Circle) : geodesicDist (-x) (-y) = geodesicDist x y := by
  simpa only [neg_one_mul] using geodesicDist_mul_left (-1) x y

/-- The intrinsic geodesic distance from `1 : Circle` to `z` equals `|Complex.arg (z : ℂ)|`. -/
theorem geodesicDist_one_left (z : Circle) : geodesicDist 1 z = |Complex.arg (z : ℂ)| := by
  rw [geodesicDist_def]
  have h1 : Complex.arg ((1 : Circle) : ℂ) = 0 := Complex.arg_one
  have hlo : -Real.pi < Complex.arg (z : ℂ) := Complex.neg_pi_lt_arg (z : ℂ)
  have hhi : Complex.arg (z : ℂ) ≤ Real.pi := Complex.arg_le_pi (z : ℂ)
  grind [angleDiff]

/-- The intrinsic geodesic distance from `z` to `1 : Circle` equals `|Complex.arg (z : ℂ)|`. -/
theorem geodesicDist_one_right (z : Circle) : geodesicDist z 1 = |Complex.arg (z : ℂ)| := by
  rw [geodesicDist_comm, geodesicDist_one_left]

/-- For all `x, y : Circle`, the intrinsic geodesic distance equals the absolute principal argument
of the quotient `y * x⁻¹`. -/
theorem geodesicDist_eq_abs_arg_div (x y : Circle) :
    geodesicDist x y = |Complex.arg ((y * x⁻¹ : Circle) : ℂ)| := by
  rw [← geodesicDist_one_left (y * x⁻¹), ← geodesicDist_mul_right 1 (y * x⁻¹) x, one_mul,
    inv_mul_cancel_right]

/-- The intrinsic geodesic distance between any two points of `Circle` is at most `π`. -/
theorem geodesicDist_le_pi (x y : Circle) : geodesicDist x y ≤ Real.pi := by
  rw [geodesicDist_eq_abs_arg_div]
  exact Complex.abs_arg_le_pi _

/-- Two points of `Circle` lie at maximal geodesic distance `π` if and only if they are antipodal
(`x = -y`). -/
@[simp, grind =]
theorem geodesicDist_eq_pi_iff {x y : Circle} : geodesicDist x y = Real.pi ↔ x = -y := by
  rw [geodesicDist_eq_abs_arg_div, abs_arg_eq_pi_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      x = 1 * x := (one_mul x).symm
      _ = -((-1 : Circle) * x) := by simp
      _ = -((y * x⁻¹) * x) := by rw [h]
      _ = -y := by rw [inv_mul_cancel_right]
  · rw [h]
    simp

/-- The intrinsic geodesic distance between `x` and `y` is strictly less than `π` if and only if
`x` and `y` are not antipodal (`x ≠ -y`). -/
theorem geodesicDist_lt_pi_iff {x y : Circle} : geodesicDist x y < Real.pi ↔ x ≠ -y := by
  rw [lt_iff_le_and_ne, Ne, geodesicDist_eq_pi_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨geodesicDist_le_pi x y, h⟩⟩

/-- Triangle inequality for the intrinsic geodesic distance on `Circle`. -/
theorem geodesicDist_triangle (x y z : Circle) :
    geodesicDist x z ≤ geodesicDist x y + geodesicDist y z := by
  set u : Circle := y * x⁻¹
  set v : Circle := z * y⁻¹
  have huv : z * x⁻¹ = exp (Complex.arg (u : ℂ) + Complex.arg (v : ℂ)) := by
    rw [exp_add, exp_arg, exp_arg]
    calc
      z * x⁻¹ = v * u := by
        dsimp only [u, v]
        rw [mul_assoc, inv_mul_cancel_left]
      _ = u * v := mul_comm v u
  rw [geodesicDist_eq_abs_arg_div x z, geodesicDist_eq_abs_arg_div x y,
    geodesicDist_eq_abs_arg_div y z, huv]
  exact (abs_arg_exp_le _).trans (abs_add_le _ _)

/-- The intrinsic geodesic distance `Circle.geodesicDist` is jointly continuous on
`Circle × Circle`. -/
@[continuity, fun_prop]
theorem continuous_geodesicDist : Continuous fun p : Circle × Circle ↦ geodesicDist p.1 p.2 := by
  have hcos : (fun p : Circle × Circle ↦ geodesicDist p.1 p.2) =
      fun p : Circle × Circle ↦ Real.arccos (((p.2 * p.1⁻¹ : Circle) : ℂ).re) := by
    ext ⟨x, y⟩
    set z : Circle := y * x⁻¹
    have hre : (z : ℂ).re = Real.cos |Complex.arg (z : ℂ)| := by
      rw [Real.cos_abs, Complex.cos_arg z.coe_ne_zero, z.norm_coe, div_one]
    rw [geodesicDist_eq_abs_arg_div, hre,
      Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  rw [hcos]
  fun_prop

/-- For `r ≤ π`, the open geodesic ball of radius `r` around `1 : Circle` coincides with
`Circle.centeredArc r`. -/
theorem setOf_geodesicDist_one_lt_eq_centeredArc {r : ℝ} (hr : r ≤ Real.pi) :
    {y : Circle | geodesicDist 1 y < r} = centeredArc r := by
  ext y
  rw [mem_ofPred_eq, geodesicDist_one_left, mem_centeredArc hr]

/-- For any centre `x : Circle` and radius `r ≤ π`, the open geodesic ball of radius `r` around `x`
is the left-translate `(x * ·) '' Circle.centeredArc r`. -/
theorem setOf_geodesicDist_lt_eq_mul_image_centeredArc (x : Circle) {r : ℝ} (hr : r ≤ Real.pi) :
    {y : Circle | geodesicDist x y < r} = (x * ·) '' centeredArc r := by
  rw [← setOf_geodesicDist_one_lt_eq_centeredArc hr]
  ext y
  simp only [mem_ofPred_eq, mem_image]
  refine ⟨fun hy ↦ ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩, ?_⟩
  · rwa [← geodesicDist_mul_left x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]
  · rintro ⟨z, hz, rfl⟩
    calc
      geodesicDist x (x * z) = geodesicDist (x * 1) (x * z) := by rw [mul_one]
      _ = geodesicDist 1 z := geodesicDist_mul_left x 1 z
      _ < r := hz

/-- For nonpositive radius `r ≤ 0`, the open geodesic ball around `x` is empty. -/
theorem setOf_geodesicDist_lt_eq_empty (x : Circle) {r : ℝ} (hr : r ≤ 0) :
    {y : Circle | geodesicDist x y < r} = ∅ := by
  ext y
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  exact hr.trans (geodesicDist_nonneg x y)

/-- For radius `r > π`, the open geodesic ball around `x` is the entire circle `Set.univ`. -/
theorem setOf_geodesicDist_lt_eq_univ (x : Circle) {r : ℝ} (hr : Real.pi < r) :
    {y : Circle | geodesicDist x y < r} = univ := by
  ext y
  simp only [mem_ofPred_eq, mem_univ, iff_true]
  exact (geodesicDist_le_pi x y).trans_lt hr

/-- Every open geodesic ball `{y : Circle | geodesicDist x y < r}` is an open subset of `Circle`
for all `r : ℝ`. -/
theorem isOpen_setOf_geodesicDist_lt (x : Circle) (r : ℝ) :
    IsOpen {y : Circle | geodesicDist x y < r} :=
  isOpen_lt (continuous_geodesicDist.comp (Continuous.prodMk_right x)) continuous_const

/-! ### 2. Exact chord–geodesic formulas and sharp bi-Lipschitz equivalence -/

/-- Exact chord formula in terms of the intrinsic geodesic distance: the Euclidean chord length
between `x` and `y` on `Circle` equals `2 * Real.sin (geodesicDist x y / 2)`. -/
theorem dist_eq_two_mul_sin_geodesicDist_div_two (x y : Circle) :
    dist x y = 2 * Real.sin (geodesicDist x y / 2) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hy : exp (angleDiff x y + Complex.arg (x : ℂ)) = y := by
    rw [exp_add, exp_arg, exp_angleDiff_mul]
  have hdist : dist x y = 2 * Real.sin (angleDiff x y / 2) := by
    have hrw : dist x y = dist (exp (Complex.arg (x : ℂ)))
        (exp (angleDiff x y + Complex.arg (x : ℂ))) := by
      rw [exp_arg, hy]
    have hangle : (Complex.arg (x : ℂ) - (angleDiff x y + Complex.arg (x : ℂ))) / 2 =
        -(angleDiff x y / 2) := by ring
    have hnn : 0 ≤ Real.sin (angleDiff x y / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [angleDiff_nonneg x y])
        (by linarith [angleDiff_lt_two_pi x y])
    rw [hrw, TauCeti.dist_circleExp_eq_two_mul_abs_sin, hangle, Real.sin_neg, abs_neg,
      abs_of_nonneg hnn]
  rw [hdist, geodesicDist_def]
  rcases le_total (angleDiff x y) (angleDiff y x) with hle | hle
  · rw [min_eq_left hle]
  · rw [min_eq_right hle]
    have hsum : angleDiff y x / 2 = Real.pi - angleDiff x y / 2 := by
      linarith [angleDiff_add_angleDiff hxy]
    rw [hsum, Real.sin_pi_sub]

/-- Exact inverse chord–geodesic formula: the intrinsic geodesic distance on `Circle` equals
`2 * Real.arcsin (dist x y / 2)`. -/
theorem geodesicDist_eq_two_mul_arcsin_dist_div_two (x y : Circle) :
    geodesicDist x y = 2 * Real.arcsin (dist x y / 2) := by
  rw [dist_eq_two_mul_sin_geodesicDist_div_two, mul_div_cancel_left₀ _ two_ne_zero,
    Real.arcsin_sin (by linarith [geodesicDist_nonneg x y, Real.pi_pos])
      (by linarith [geodesicDist_le_pi x y])]
  ring

/-- The Euclidean chord distance on `Circle` never exceeds the intrinsic geodesic distance. -/
theorem dist_le_geodesicDist (x y : Circle) : dist x y ≤ geodesicDist x y := by
  rw [dist_eq_two_mul_sin_geodesicDist_div_two]
  have hle : Real.sin (geodesicDist x y / 2) ≤ geodesicDist x y / 2 :=
    Real.sin_le (div_nonneg (geodesicDist_nonneg x y) zero_le_two)
  linarith

/-- Sharp Jordan upper bound on the intrinsic geodesic distance: `geodesicDist x y` is at most
`π / 2` times the Euclidean chord distance `dist x y`. -/
theorem geodesicDist_le_pi_div_two_mul_dist (x y : Circle) :
    geodesicDist x y ≤ Real.pi / 2 * dist x y :=
  TauCeti.min_angleDiff_le_pi_div_two_mul_dist x y

/-- Sharp Jordan lower bound on the Euclidean chord distance: `2 / π * geodesicDist x y ≤ dist x y`
for all `x, y : Circle`. -/
theorem two_div_pi_mul_geodesicDist_le_dist (x y : Circle) :
    2 / Real.pi * geodesicDist x y ≤ dist x y := by
  have h := geodesicDist_le_pi_div_two_mul_dist x y
  have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  calc
    2 / Real.pi * geodesicDist x y ≤ 2 / Real.pi * (Real.pi / 2 * dist x y) :=
      mul_le_mul_of_nonneg_left h hpos.le
    _ = dist x y := by
      field_simp

/-- Equality holds in `dist x y ≤ geodesicDist x y` if and only if `x = y`. -/
theorem dist_eq_geodesicDist_iff {x y : Circle} : dist x y = geodesicDist x y ↔ x = y := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have hpos : 0 < geodesicDist x y / 2 := half_pos (geodesicDist_pos_iff.mpr hne)
    have hlt : Real.sin (geodesicDist x y / 2) < geodesicDist x y / 2 := Real.sin_lt hpos
    have hdist := dist_eq_two_mul_sin_geodesicDist_div_two x y
    linarith
  · rintro rfl
    simp

/-- The Euclidean chord distance is strictly smaller than the intrinsic geodesic distance if and
only if `x ≠ y`. -/
theorem dist_lt_geodesicDist_iff {x y : Circle} : dist x y < geodesicDist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, Ne, dist_eq_geodesicDist_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨dist_le_geodesicDist x y, h⟩⟩

/-- Equality holds in Jordan's geodesic–chord inequality
`geodesicDist x y ≤ Real.pi / 2 * dist x y` if and only if `x = y` or `x = -y`. -/
theorem geodesicDist_eq_pi_div_two_mul_dist_iff {x y : Circle} :
    geodesicDist x y = Real.pi / 2 * dist x y ↔ x = y ∨ x = -y := by
  refine ⟨fun heq ↦ by_contra fun hnor ↦ ?_, ?_⟩
  · push Not at hnor
    obtain ⟨hxy, hxny⟩ := hnor
    have h0 : 0 < geodesicDist x y / 2 := half_pos (geodesicDist_pos_iff.mpr hxy)
    have hπ : geodesicDist x y / 2 < Real.pi / 2 := by
      linarith [geodesicDist_lt_pi_iff.mpr hxny]
    have hjordan : 2 / Real.pi * (geodesicDist x y / 2) < Real.sin (geodesicDist x y / 2) :=
      Real.mul_lt_sin h0 hπ
    have hmul : geodesicDist x y < Real.pi * Real.sin (geodesicDist x y / 2) := by
      calc
        geodesicDist x y = Real.pi * (2 / Real.pi * (geodesicDist x y / 2)) := by field_simp
        _ < Real.pi * Real.sin (geodesicDist x y / 2) :=
          mul_lt_mul_of_pos_left hjordan Real.pi_pos
    rw [dist_eq_two_mul_sin_geodesicDist_div_two] at heq
    linarith
  · rintro (rfl | rfl)
    · simp
    · have hgd : geodesicDist (-y) y = Real.pi := geodesicDist_eq_pi_iff.mpr rfl
      rw [dist_eq_two_mul_sin_geodesicDist_div_two, hgd, Real.sin_pi_div_two]
      ring

/-- Equality holds in Jordan's lower chord bound `2 / π * geodesicDist x y ≤ dist x y` if and only
if `x = y` or `x = -y`. -/
theorem two_div_pi_mul_geodesicDist_eq_dist_iff {x y : Circle} :
    2 / Real.pi * geodesicDist x y = dist x y ↔ x = y ∨ x = -y := by
  rw [← geodesicDist_eq_pi_div_two_mul_dist_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor <;> intro h
  · calc
      geodesicDist x y = Real.pi / 2 * (2 / Real.pi * geodesicDist x y) := by field_simp
      _ = Real.pi / 2 * dist x y := by rw [h]
  · calc
      2 / Real.pi * geodesicDist x y = 2 / Real.pi * (Real.pi / 2 * dist x y) := by rw [h]
      _ = dist x y := by field_simp

/-! ### 3. Counterclockwise strict cyclic order and pair separation -/

/-- Three points `x, y, z : Circle` form a strict counterclockwise cyclic triple if `x ≠ z` and `y`
lies on the open counterclockwise arc `Circle.path x z '' Set.Ioo 0 1` from `x` to `z`. -/
def IsStrictCyclicTriple (x y z : Circle) : Prop :=
  x ≠ z ∧ y ∈ path x z '' Ioo 0 1

/-- Unfolding characterization of `Circle.IsStrictCyclicTriple`. -/
@[simp, grind =]
theorem isStrictCyclicTriple_iff {x y z : Circle} :
    IsStrictCyclicTriple x y z ↔ x ≠ z ∧ y ∈ path x z '' Ioo 0 1 := by
  rfl

/-- Angular inequality characterization of `Circle.IsStrictCyclicTriple`: `y` lies strictly between
`x` and `z` in counterclockwise order if and only if `0 < angleDiff x y < angleDiff x z`. -/
theorem isStrictCyclicTriple_iff_angleDiff_lt {x y z : Circle} :
    IsStrictCyclicTriple x y z ↔ 0 < angleDiff x y ∧ angleDiff x y < angleDiff x z := by
  rw [isStrictCyclicTriple_iff]
  refine ⟨fun ⟨hxz, hy⟩ ↦ ?_, fun ⟨hxy_pos, hlt⟩ ↦ ?_⟩
  · rw [path_image_Ioo_of_ne hxz] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hθ₀ : 0 < t - Complex.arg (x : ℂ) := sub_pos.mpr ht.1
    have hθ_lt : t - Complex.arg (x : ℂ) < angleDiff x z := by linarith [ht.2]
    have hexp : exp (t - Complex.arg (x : ℂ)) * x = exp t := by
      calc
        exp (t - Complex.arg (x : ℂ)) * x
            = exp (t - Complex.arg (x : ℂ)) * exp (Complex.arg (x : ℂ)) := by rw [exp_arg]
        _ = exp ((t - Complex.arg (x : ℂ)) + Complex.arg (x : ℂ)) := (exp_add _ _).symm
        _ = exp t := by rw [sub_add_cancel]
    have hdiff : angleDiff x (exp t) = t - Complex.arg (x : ℂ) :=
      angleDiff_eq_of_exp_mul hθ₀.le (hθ_lt.trans (angleDiff_lt_two_pi x z)) hexp
    exact ⟨hdiff ▸ hθ₀, hdiff ▸ hθ_lt⟩
  · have hxz : x ≠ z := by
      intro h
      subst h
      linarith [angleDiff_self x]
    refine ⟨hxz, ?_⟩
    rw [path_image_Ioo_of_ne hxz]
    refine ⟨angleDiff x y + Complex.arg (x : ℂ), ⟨by linarith, by linarith⟩, ?_⟩
    rw [exp_add, exp_arg, exp_angleDiff_mul]

/-- Additive arc-length characterization of `Circle.IsStrictCyclicTriple`: `x, y, z` are pairwise
distinct and the counterclockwise arc from `x` to `z` splits additively at `y`. -/
theorem isStrictCyclicTriple_iff_angleDiff_add {x y z : Circle} :
    IsStrictCyclicTriple x y z ↔
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ angleDiff x y + angleDiff y z = angleDiff x z := by
  rw [isStrictCyclicTriple_iff_angleDiff_lt]
  refine ⟨fun ⟨hxy_pos, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hxy : x ≠ y := fun h ↦ by simp [h, angleDiff_self] at hxy_pos
    have hzx : z ≠ x := fun h ↦ by
      subst h
      linarith [angleDiff_self z]
    have hθ_pos : 0 < angleDiff x z - angleDiff x y := sub_pos.mpr hlt
    have hθ_lt : angleDiff x z - angleDiff x y < 2 * Real.pi := by
      linarith [angleDiff_lt_two_pi x z]
    have hexp : exp (angleDiff x z - angleDiff x y) * y = z := by
      calc
        exp (angleDiff x z - angleDiff x y) * y
            = exp (angleDiff x z - angleDiff x y) * (exp (angleDiff x y) * x) := by
                rw [exp_angleDiff_mul]
        _ = exp ((angleDiff x z - angleDiff x y) + angleDiff x y) * x := by
              rw [← mul_assoc, ← exp_add]
        _ = exp (angleDiff x z) * x := by ring_nf
        _ = z := exp_angleDiff_mul
    have hyz_eq : angleDiff y z = angleDiff x z - angleDiff x y :=
      angleDiff_eq_of_exp_mul hθ_pos.le hθ_lt hexp
    have hyz_pos : 0 < angleDiff y z := hyz_eq ▸ hθ_pos
    have hyz : y ≠ z := fun h ↦ by
      rw [h, angleDiff_self] at hyz_pos
      exact lt_irrefl 0 hyz_pos
    exact ⟨hxy, hyz, hzx, by linarith⟩
  · have hxy_pos : 0 < angleDiff x y := angleDiff_pos h.1
    have hyz_pos : 0 < angleDiff y z := angleDiff_pos h.2.1
    exact ⟨hxy_pos, by linarith [h.2.2.2]⟩

/-- Full-turn sum characterization of `Circle.IsStrictCyclicTriple`: `x, y, z` are pairwise distinct
and the three counterclockwise arc lengths around `(x, y, z)` sum to `2 * π`. -/
theorem isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi {x y z : Circle} :
    IsStrictCyclicTriple x y z ↔
      x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ angleDiff x y + angleDiff y z + angleDiff z x = 2 * Real.pi := by
  rw [isStrictCyclicTriple_iff_angleDiff_add]
  refine and_congr_right fun hxy ↦ and_congr_right fun hyz ↦ and_congr_right fun hzx ↦ ?_
  have hsum : angleDiff x z + angleDiff z x = 2 * Real.pi := angleDiff_add_angleDiff hzx.symm
  constructor <;> intro h <;> linarith

/-- Equivalence of `Circle.IsStrictCyclicTriple`, its geometric open-arc definition, and its three
angular characterizations. -/
theorem isStrictCyclicTriple_tfae (x y z : Circle) :
    List.TFAE
      [IsStrictCyclicTriple x y z,
        x ≠ z ∧ y ∈ path x z '' Ioo 0 1,
        0 < angleDiff x y ∧ angleDiff x y < angleDiff x z,
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ angleDiff x y + angleDiff y z = angleDiff x z,
        x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
          angleDiff x y + angleDiff y z + angleDiff z x = 2 * Real.pi] := by
  refine List.tfae_of_forall (b := IsStrictCyclicTriple x y z) ?_
  rintro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isStrictCyclicTriple_iff.symm
  · exact isStrictCyclicTriple_iff_angleDiff_lt.symm
  · exact isStrictCyclicTriple_iff_angleDiff_add.symm
  · exact isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi.symm

/-- First distinctness projection for `Circle.IsStrictCyclicTriple`. -/
theorem IsStrictCyclicTriple.ne_one_two {x y z : Circle} (h : IsStrictCyclicTriple x y z) :
    x ≠ y :=
  (isStrictCyclicTriple_iff_angleDiff_add.mp h).1

/-- Second distinctness projection for `Circle.IsStrictCyclicTriple`. -/
theorem IsStrictCyclicTriple.ne_two_three {x y z : Circle} (h : IsStrictCyclicTriple x y z) :
    y ≠ z :=
  (isStrictCyclicTriple_iff_angleDiff_add.mp h).2.1

/-- Third distinctness projection for `Circle.IsStrictCyclicTriple`. -/
theorem IsStrictCyclicTriple.ne_three_one {x y z : Circle} (h : IsStrictCyclicTriple x y z) :
    z ≠ x :=
  (isStrictCyclicTriple_iff_angleDiff_add.mp h).2.2.1

/-- Cyclic permutation axiom for `Circle.IsStrictCyclicTriple`. -/
theorem IsStrictCyclicTriple.rotate {x y z : Circle} (h : IsStrictCyclicTriple x y z) :
    IsStrictCyclicTriple y z x := by
  rw [isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi] at h ⊢
  obtain ⟨hxy, hyz, hzx, hsum⟩ := h
  exact ⟨hyz, hzx, hxy, by linarith⟩

/-- `Circle.IsStrictCyclicTriple` is invariant under cyclic rotation of its three arguments. -/
theorem isStrictCyclicTriple_iff_rotate {x y z : Circle} :
    IsStrictCyclicTriple x y z ↔ IsStrictCyclicTriple y z x :=
  ⟨IsStrictCyclicTriple.rotate, fun h ↦ h.rotate.rotate⟩

/-- Asymmetry axiom for `Circle.IsStrictCyclicTriple`: reversing the cyclic orientation of a strict
cyclic triple yields a non-cyclic triple. -/
theorem IsStrictCyclicTriple.asymm {x y z : Circle} (h : IsStrictCyclicTriple x y z) :
    ¬ IsStrictCyclicTriple z y x := by
  intro hrev
  obtain ⟨hxy, hyz, hzx, hsum₁⟩ := isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi.mp h
  have hsum₂ : angleDiff z y + angleDiff y x + angleDiff x z = 2 * Real.pi :=
    (isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi.mp hrev).2.2.2
  have h₁ : angleDiff x y + angleDiff y x = 2 * Real.pi := angleDiff_add_angleDiff hxy
  have h₂ : angleDiff y z + angleDiff z y = 2 * Real.pi := angleDiff_add_angleDiff hyz
  have h₃ : angleDiff z x + angleDiff x z = 2 * Real.pi := angleDiff_add_angleDiff hzx
  linarith [Real.pi_pos]

/-- Transitivity axiom for `Circle.IsStrictCyclicTriple`: if `(x, y, z)` and `(x, z, w)` are
strictly cyclically ordered, then `(x, y, w)` is strictly cyclically ordered. -/
theorem IsStrictCyclicTriple.trans {x y z w : Circle} (hxyz : IsStrictCyclicTriple x y z)
    (hxzw : IsStrictCyclicTriple x z w) : IsStrictCyclicTriple x y w := by
  rw [isStrictCyclicTriple_iff_angleDiff_lt] at hxyz hxzw ⊢
  exact ⟨hxyz.1, hxyz.2.trans hxzw.2⟩

/-- Totality of `Circle.IsStrictCyclicTriple` on pairwise distinct triples of points on `Circle`. -/
theorem isStrictCyclicTriple_or_swap_of_ne {x y z : Circle} (hxy : x ≠ y) (hyz : y ≠ z)
    (hzx : z ≠ x) : IsStrictCyclicTriple x y z ∨ IsStrictCyclicTriple x z y := by
  simp only [isStrictCyclicTriple_iff_angleDiff_lt]
  have hxy_pos : 0 < angleDiff x y := angleDiff_pos hxy
  have hxz_pos : 0 < angleDiff x z := angleDiff_pos hzx.symm
  have hne_diff : angleDiff x y ≠ angleDiff x z := fun heq ↦ hyz <| by
    rw [← exp_angleDiff_mul (x := x) (y := y), ← exp_angleDiff_mul (x := x) (y := z), heq]
  rcases lt_or_gt_of_ne hne_diff with hlt | hgt
  · exact Or.inl ⟨hxy_pos, hlt⟩
  · exact Or.inr ⟨hxz_pos, hgt⟩

/-- Left multiplication by `c : Circle` preserves `Circle.IsStrictCyclicTriple`. -/
theorem isStrictCyclicTriple_mul_left (c x y z : Circle) :
    IsStrictCyclicTriple (c * x) (c * y) (c * z) ↔ IsStrictCyclicTriple x y z := by
  simp only [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_mul_left]

/-- Right multiplication by `c : Circle` preserves `Circle.IsStrictCyclicTriple`. -/
theorem isStrictCyclicTriple_mul_right (x y z c : Circle) :
    IsStrictCyclicTriple (x * c) (y * c) (z * c) ↔ IsStrictCyclicTriple x y z := by
  simp only [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_mul_right]

/-- Antipodal negation on `Circle` preserves `Circle.IsStrictCyclicTriple`. -/
theorem isStrictCyclicTriple_neg (x y z : Circle) :
    IsStrictCyclicTriple (-x) (-y) (-z) ↔ IsStrictCyclicTriple x y z := by
  simpa only [neg_one_mul] using isStrictCyclicTriple_mul_left (-1) x y z

/-- Group inversion on `Circle` reverses the orientation of `Circle.IsStrictCyclicTriple`. -/
theorem isStrictCyclicTriple_inv (x y z : Circle) :
    IsStrictCyclicTriple x⁻¹ y⁻¹ z⁻¹ ↔ IsStrictCyclicTriple z y x := by
  rw [isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi,
    isStrictCyclicTriple_iff_angleDiff_sum_eq_two_pi, angleDiff_inv, angleDiff_inv, angleDiff_inv]
  simp only [ne_eq, inv_inj]
  refine ⟨fun ⟨hxy, hyz, hzx, hsum⟩ ↦ ⟨Ne.symm hyz, Ne.symm hxy, Ne.symm hzx, by linarith⟩,
    fun ⟨hzy, hyx, hxz, hsum⟩ ↦ ⟨Ne.symm hyx, Ne.symm hzy, Ne.symm hxz, by linarith⟩⟩

/-! ### Pair separation on `Circle` and topological equivalence -/

/-- The unordered pair `{a, b}` separates `{c, d}` on `Circle` when `c` and `d` lie in opposite
open arcs determined by `a` and `b`, i.e. either `(a, c, b)` and `(b, d, a)` are both strict
counterclockwise cyclic triples, or `(a, d, b)` and `(b, c, a)` are. -/
def Separates (a b c d : Circle) : Prop :=
  (IsStrictCyclicTriple a c b ∧ IsStrictCyclicTriple b d a) ∨
    (IsStrictCyclicTriple a d b ∧ IsStrictCyclicTriple b c a)

/-- Unfolding characterization of `Circle.Separates`. -/
@[simp, grind =]
theorem separates_iff {a b c d : Circle} :
    Separates a b c d ↔
      (IsStrictCyclicTriple a c b ∧ IsStrictCyclicTriple b d a) ∨
        (IsStrictCyclicTriple a d b ∧ IsStrictCyclicTriple b c a) := by
  rfl

/-- If `{a, b}` separates `{c, d}`, then `a ≠ b`. -/
theorem Separates.ne_left {a b c d : Circle} (h : Separates a b c d) : a ≠ b := by
  rcases h with ⟨hacb, -⟩ | ⟨hadb, -⟩
  · exact hacb.ne_three_one.symm
  · exact hadb.ne_three_one.symm

/-- If `{a, b}` separates `{c, d}`, then `c ≠ d`. -/
theorem Separates.ne_right {a b c d : Circle} (h : Separates a b c d) : c ≠ d := by
  rintro rfl
  rcases h with ⟨hacb, hbca⟩ | ⟨hacb, hbca⟩ <;>
    exact hacb.asymm hbca

/-- If `{a, b}` separates `{c, d}`, then `c ∉ ({a, b} : Set Circle)`. -/
theorem Separates.notMem_pair_left {a b c d : Circle} (h : Separates a b c d) :
    c ∉ ({a, b} : Set Circle) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  rcases h with ⟨hacb, -⟩ | ⟨-, hbca⟩
  · exact ⟨hacb.ne_one_two.symm, hacb.ne_two_three⟩
  · exact ⟨hbca.ne_two_three, hbca.ne_one_two.symm⟩

/-- If `{a, b}` separates `{c, d}`, then `d ∉ ({a, b} : Set Circle)`. -/
theorem Separates.notMem_pair_right {a b c d : Circle} (h : Separates a b c d) :
    d ∉ ({a, b} : Set Circle) := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or]
  rcases h with ⟨-, hbda⟩ | ⟨hadb, -⟩
  · exact ⟨hbda.ne_two_three, hbda.ne_one_two.symm⟩
  · exact ⟨hadb.ne_one_two.symm, hadb.ne_two_three⟩

/-- Swapping the first pair `{a, b}` preserves `Circle.Separates`. -/
theorem separates_swap_left (a b c d : Circle) : Separates b a c d ↔ Separates a b c d := by
  simp only [separates_iff]
  tauto

/-- Swapping the second pair `{c, d}` preserves `Circle.Separates`. -/
theorem separates_swap_right (a b c d : Circle) : Separates a b d c ↔ Separates a b c d := by
  simp only [separates_iff]
  tauto

private lemma separates_comm_imp {a b c d : Circle} (h : Separates a b c d) :
    Separates c d a b := by
  rcases h with ⟨hacb, hbda⟩ | ⟨hadb, hbca⟩
  · right
    have hcbd : IsStrictCyclicTriple c b d :=
      (hbda.trans hacb.rotate.rotate).rotate.rotate
    have hdac : IsStrictCyclicTriple d a c :=
      (hacb.trans hbda.rotate.rotate).rotate.rotate
    exact ⟨hcbd, hdac⟩
  · left
    have hcad : IsStrictCyclicTriple c a d :=
      (hadb.trans hbca.rotate.rotate).rotate.rotate
    have hdbc : IsStrictCyclicTriple d b c :=
      (hbca.trans hadb.rotate.rotate).rotate.rotate
    exact ⟨hcad, hdbc⟩

/-- Pair separation on `Circle` is symmetric between the two pairs `{a, b}` and `{c, d}`. -/
theorem separates_comm (a b c d : Circle) : Separates a b c d ↔ Separates c d a b :=
  ⟨separates_comm_imp, separates_comm_imp⟩

/-- Left multiplication by `g : Circle` preserves `Circle.Separates`. -/
theorem separates_mul_left (g a b c d : Circle) :
    Separates (g * a) (g * b) (g * c) (g * d) ↔ Separates a b c d := by
  simp only [separates_iff, isStrictCyclicTriple_mul_left]

/-- Right multiplication by `g : Circle` preserves `Circle.Separates`. -/
theorem separates_mul_right (a b c d g : Circle) :
    Separates (a * g) (b * g) (c * g) (d * g) ↔ Separates a b c d := by
  simp only [separates_iff, isStrictCyclicTriple_mul_right]

/-- Antipodal negation on `Circle` preserves `Circle.Separates`. -/
theorem separates_neg (a b c d : Circle) :
    Separates (-a) (-b) (-c) (-d) ↔ Separates a b c d := by
  simpa only [neg_one_mul] using separates_mul_left (-1) a b c d

/-- Group inversion on `Circle` preserves `Circle.Separates`. -/
theorem separates_inv (a b c d : Circle) :
    Separates a⁻¹ b⁻¹ c⁻¹ d⁻¹ ↔ Separates a b c d := by
  simp only [separates_iff, isStrictCyclicTriple_inv]
  tauto

/-- For distinct `a, b : Circle` and a point `x` in the open counterclockwise arc
`Circle.path a b '' Set.Ioo 0 1`, the connected component of `x` in `({a, b} : Set Circle)ᶜ` is
that exact open arc. -/
theorem connectedComponentIn_compl_pair_eq_of_mem_path_Ioo {a b x : Circle} (hab : a ≠ b)
    (hx : x ∈ path a b '' Ioo 0 1) :
    connectedComponentIn ({a, b}ᶜ) x = path a b '' Ioo 0 1 := by
  have hsub_compl : path a b '' Ioo 0 1 ⊆ ({a, b} : Set Circle)ᶜ := by
    rw [← path_image_Ioo_union hab]
    exact subset_union_left
  refine subset_antisymm ?_
    ((isPathConnected_path_image_Ioo a b).isConnected.isPreconnected.subset_connectedComponentIn
      hx hsub_compl)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_path_image_Ioo hab) (isOpen_path_image_Ioo hab.symm) (disjoint_path_image_Ioo hab)
    ?_ ⟨x, mem_connectedComponentIn (hsub_compl hx), hx⟩
  rw [path_image_Ioo_union hab]
  exact connectedComponentIn_subset _ _

/-- **Topological connected-component characterization of `Circle.Separates`**: for distinct
`a, b : Circle` and `c, d ∉ ({a, b} : Set Circle)`, the pair `{a, b}` cyclically separates
`{c, d}` if and only if `c` and `d` lie in distinct connected components of
`({a, b} : Set Circle)ᶜ`. -/
theorem separates_iff_connectedComponentIn_compl_pair_ne {a b c d : Circle} (hab : a ≠ b)
    (hc : c ∉ ({a, b} : Set Circle)) (hd : d ∉ ({a, b} : Set Circle)) :
    Separates a b c d ↔ connectedComponentIn ({a, b}ᶜ) c ≠ connectedComponentIn ({a, b}ᶜ) d := by
  have hc_mem : c ∈ path a b '' Ioo 0 1 ∪ path b a '' Ioo 0 1 := by
    rwa [path_image_Ioo_union hab]
  have hd_mem : d ∈ path a b '' Ioo 0 1 ∪ path b a '' Ioo 0 1 := by
    rwa [path_image_Ioo_union hab]
  have hdisj : Disjoint (path a b '' Ioo 0 1) (path b a '' Ioo 0 1) :=
    disjoint_path_image_Ioo hab
  have hsep : Separates a b c d ↔
      (c ∈ path a b '' Ioo 0 1 ∧ d ∈ path b a '' Ioo 0 1) ∨
        (d ∈ path a b '' Ioo 0 1 ∧ c ∈ path b a '' Ioo 0 1) := by
    simp only [separates_iff, isStrictCyclicTriple_iff, ne_eq, hab, hab.symm, not_false_eq_true,
      true_and]
  rw [hsep]
  rcases hc_mem with hc₁ | hc₂ <;> rcases hd_mem with hd₁ | hd₂
  · rw [connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab hc₁,
      connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab hd₁]
    refine ⟨?_, fun hne ↦ (hne rfl).elim⟩
    rintro (⟨-, hd₂⟩ | ⟨-, hc₂⟩)
    · exact (hdisj.notMem_of_mem_left hd₁ hd₂).elim
    · exact (hdisj.notMem_of_mem_left hc₁ hc₂).elim
  · rw [connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab hc₁,
      pair_comm a b, connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab.symm hd₂]
    exact ⟨fun _ heq ↦ hdisj.notMem_of_mem_left hc₁ (heq ▸ hc₁), fun _ ↦ Or.inl ⟨hc₁, hd₂⟩⟩
  · rw [pair_comm a b, connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab.symm hc₂,
      pair_comm b a, connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab hd₁]
    exact ⟨fun _ heq ↦ hdisj.notMem_of_mem_left hd₁ (heq.symm ▸ hd₁), fun _ ↦ Or.inr ⟨hd₁, hc₂⟩⟩
  · rw [pair_comm a b, connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab.symm hc₂,
      connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab.symm hd₂]
    refine ⟨?_, fun hne ↦ (hne rfl).elim⟩
    rintro (⟨hc₁, -⟩ | ⟨hd₁, -⟩)
    · exact (hdisj.notMem_of_mem_right hc₂ hc₁).elim
    · exact (hdisj.notMem_of_mem_right hd₂ hd₁).elim

/-- **Topological path-separation characterization of `Circle.Separates`**: for distinct
`a, b : Circle` and `c, d ∉ ({a, b} : Set Circle)`, the pair `{a, b}` cyclically separates
`{c, d}` if and only if `c` and `d` cannot be joined by a continuous path inside
`({a, b} : Set Circle)ᶜ`. -/
theorem separates_iff_not_joinedIn_compl_pair {a b c d : Circle} (hab : a ≠ b)
    (hc : c ∉ ({a, b} : Set Circle)) (hd : d ∉ ({a, b} : Set Circle)) :
    Separates a b c d ↔ ¬ JoinedIn ({a, b}ᶜ) c d := by
  rw [separates_iff_connectedComponentIn_compl_pair_ne hab hc hd]
  refine ⟨fun hne ⟨γ, hγ⟩ ↦ hne ?_, fun hnot ↦ ?_⟩
  · have hd_comp : d ∈ connectedComponentIn ({a, b}ᶜ) c :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
        (range_subset_iff.mpr hγ) ⟨1, γ.target⟩
    exact connectedComponentIn_eq hd_comp
  · intro heq
    apply hnot
    have hc_mem : c ∈ path a b '' Ioo 0 1 ∪ path b a '' Ioo 0 1 := by
      rwa [path_image_Ioo_union hab]
    rcases hc_mem with hc₁ | hc₂
    · have hd₁ : d ∈ path a b '' Ioo 0 1 := by
        rw [← connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab hc₁, heq]
        exact mem_connectedComponentIn hd
      obtain ⟨γ, hγ⟩ := (isPathConnected_path_image_Ioo a b).joinedIn c hc₁ d hd₁
      refine ⟨γ, fun t ↦ ?_⟩
      rw [← path_image_Ioo_union hab]
      exact Or.inl (hγ t)
    · have hd₂ : d ∈ path b a '' Ioo 0 1 := by
        have hc_comp : connectedComponentIn ({a, b}ᶜ) c = path b a '' Ioo 0 1 := by
          rw [pair_comm a b]
          exact connectedComponentIn_compl_pair_eq_of_mem_path_Ioo hab.symm hc₂
        rw [← hc_comp, heq]
        exact mem_connectedComponentIn hd
      obtain ⟨γ, hγ⟩ := (isPathConnected_path_image_Ioo b a).joinedIn c hc₂ d hd₂
      refine ⟨γ, fun t ↦ ?_⟩
      rw [← path_image_Ioo_union hab]
      exact Or.inr (hγ t)

/-! ### 4. Explicit cardinal-point witnesses on `Circle` -/

private lemma arg_exp_pi_div_two : Complex.arg (exp (Real.pi / 2) : ℂ) = Real.pi / 2 :=
  arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma arg_exp_neg_pi_div_two : Complex.arg (exp (-Real.pi / 2) : ℂ) = -Real.pi / 2 :=
  arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma angleDiff_one_exp_pi_div_two : angleDiff 1 (exp (Real.pi / 2)) = Real.pi / 2 := by
  have h1 : Complex.arg ((1 : Circle) : ℂ) = 0 := Complex.arg_one
  have hi : Complex.arg (exp (Real.pi / 2) : ℂ) = Real.pi / 2 := arg_exp_pi_div_two
  have hpos : 0 < Real.pi := Real.pi_pos
  grind [angleDiff]

private lemma angleDiff_one_neg_one : angleDiff 1 (-1) = Real.pi := by
  have h1 : Complex.arg ((1 : Circle) : ℂ) = 0 := Complex.arg_one
  have hm1 : Complex.arg ((-1 : Circle) : ℂ) = Real.pi := Complex.arg_neg_one
  have hpos : 0 < Real.pi := Real.pi_pos
  grind [angleDiff]

private lemma angleDiff_one_exp_neg_pi_div_two :
    angleDiff 1 (exp (-Real.pi / 2)) = 3 * Real.pi / 2 := by
  have h1 : Complex.arg ((1 : Circle) : ℂ) = 0 := Complex.arg_one
  have hmi : Complex.arg (exp (-Real.pi / 2) : ℂ) = -Real.pi / 2 := arg_exp_neg_pi_div_two
  have hpos : 0 < Real.pi := Real.pi_pos
  grind [angleDiff]

/-- The intrinsic geodesic distance from `1` to `Circle.exp (π / 2)` is `π / 2`. -/
theorem geodesicDist_one_exp_pi_div_two :
    geodesicDist 1 (exp (Real.pi / 2)) = Real.pi / 2 := by
  rw [geodesicDist_one_left, arg_exp_pi_div_two, abs_of_pos (half_pos Real.pi_pos)]

/-- The intrinsic geodesic distance from `1` to `Circle.exp (-π / 2)` is `π / 2`. -/
theorem geodesicDist_one_exp_neg_pi_div_two :
    geodesicDist 1 (exp (-Real.pi / 2)) = Real.pi / 2 := by
  rw [geodesicDist_one_left, arg_exp_neg_pi_div_two, neg_div, abs_neg,
    abs_of_pos (half_pos Real.pi_pos)]

/-- Explicit positive witness for `Circle.IsStrictCyclicTriple` at `(1, exp (π / 2), -1)`. -/
theorem isStrictCyclicTriple_one_exp_pi_div_two_neg_one :
    IsStrictCyclicTriple 1 (exp (Real.pi / 2)) (-1) := by
  rw [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_one_exp_pi_div_two, angleDiff_one_neg_one]
  exact ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- Explicit negative witness for `Circle.IsStrictCyclicTriple` on the pairwise distinct triple
`(1, -1, exp (π / 2))`. -/
theorem not_isStrictCyclicTriple_one_neg_one_exp_pi_div_two :
    ¬ IsStrictCyclicTriple 1 (-1) (exp (Real.pi / 2)) := by
  rw [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_one_neg_one, angleDiff_one_exp_pi_div_two]
  intro h
  linarith [h.2, Real.pi_pos]

/-- Non-vacuity witness: there exists a strict counterclockwise cyclic triple on `Circle`. -/
theorem exists_isStrictCyclicTriple : ∃ x y z : Circle, IsStrictCyclicTriple x y z :=
  ⟨1, exp (Real.pi / 2), -1, isStrictCyclicTriple_one_exp_pi_div_two_neg_one⟩

/-- Non-tautology witness: there exists a triple of points on `Circle` failing
`Circle.IsStrictCyclicTriple`. -/
theorem exists_not_isStrictCyclicTriple : ∃ x y z : Circle, ¬ IsStrictCyclicTriple x y z :=
  ⟨1, -1, exp (Real.pi / 2), not_isStrictCyclicTriple_one_neg_one_exp_pi_div_two⟩

/-- Strengthened non-tautology witness: there exists a pairwise distinct triple on `Circle` that is
not a strict counterclockwise cyclic triple. -/
theorem exists_ne_not_isStrictCyclicTriple :
    ∃ x y z : Circle, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ ¬ IsStrictCyclicTriple x y z := by
  refine ⟨1, -1, exp (Real.pi / 2), ?_, ?_, ?_, not_isStrictCyclicTriple_one_neg_one_exp_pi_div_two⟩
  · exact isStrictCyclicTriple_one_exp_pi_div_two_neg_one.ne_three_one.symm
  · exact isStrictCyclicTriple_one_exp_pi_div_two_neg_one.ne_two_three.symm
  · exact isStrictCyclicTriple_one_exp_pi_div_two_neg_one.ne_one_two.symm

/-- Explicit positive witness for `Circle.Separates`: the antipodal real pair `{1, -1}` separates
the imaginary pair `{exp (π / 2), exp (-π / 2)}`. -/
theorem separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two :
    Separates 1 (-1) (exp (Real.pi / 2)) (exp (-Real.pi / 2)) := by
  left
  refine ⟨isStrictCyclicTriple_one_exp_pi_div_two_neg_one, ?_⟩
  have h1 : IsStrictCyclicTriple 1 (-1) (exp (-Real.pi / 2)) := by
    rw [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_one_neg_one,
      angleDiff_one_exp_neg_pi_div_two]
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  exact h1.rotate

/-- Explicit negative witness for `Circle.Separates` on four pairwise distinct points: the adjacent
pair `{1, exp (π / 2)}` does not separate `{-1, exp (-π / 2)}`. -/
theorem not_separates_one_exp_pi_div_two_neg_one_exp_neg_pi_div_two :
    ¬ Separates 1 (exp (Real.pi / 2)) (-1) (exp (-Real.pi / 2)) := by
  rw [separates_iff]
  intro h
  rcases h with hleft | hright
  · exact not_isStrictCyclicTriple_one_neg_one_exp_pi_div_two hleft.1
  · have h2 := hright.1
    rw [isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_one_exp_neg_pi_div_two,
      angleDiff_one_exp_pi_div_two] at h2
    linarith [h2.2, Real.pi_pos]

/-- Non-vacuity witness: there exist four points on `Circle` satisfying `Circle.Separates`. -/
theorem exists_separates : ∃ a b c d : Circle, Separates a b c d :=
  ⟨1, -1, exp (Real.pi / 2), exp (-Real.pi / 2),
    separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two⟩

/-- Non-tautology witness: there exist four points on `Circle` failing `Circle.Separates`. -/
theorem exists_not_separates : ∃ a b c d : Circle, ¬ Separates a b c d :=
  ⟨1, exp (Real.pi / 2), -1, exp (-Real.pi / 2),
    not_separates_one_exp_pi_div_two_neg_one_exp_neg_pi_div_two⟩

/-- Strengthened non-tautology witness: there exist four pairwise distinct points on `Circle` for
which `Circle.Separates` fails. -/
theorem exists_pairwise_ne_not_separates :
    ∃ a b c d : Circle,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ ¬ Separates a b c d := by
  have hsep := separates_one_neg_one_exp_pi_div_two_exp_neg_pi_div_two
  have h1i : (1 : Circle) ≠ exp (Real.pi / 2) :=
    fun h ↦ hsep.notMem_pair_left (by simp [← h])
  have h1m1 : (1 : Circle) ≠ -1 := hsep.ne_left
  have h1mi : (1 : Circle) ≠ exp (-Real.pi / 2) :=
    fun h ↦ hsep.notMem_pair_right (by simp [← h])
  have him1 : exp (Real.pi / 2) ≠ -1 :=
    fun h ↦ hsep.notMem_pair_left (by simp [h])
  have himi : exp (Real.pi / 2) ≠ exp (-Real.pi / 2) := hsep.ne_right
  have hm1mi : (-1 : Circle) ≠ exp (-Real.pi / 2) :=
    fun h ↦ hsep.notMem_pair_right (by simp [← h])
  exact ⟨1, exp (Real.pi / 2), -1, exp (-Real.pi / 2),
    h1i, h1m1, h1mi, him1, himi, hm1mi,
    not_separates_one_exp_pi_div_two_neg_one_exp_neg_pi_div_two⟩

end Circle
