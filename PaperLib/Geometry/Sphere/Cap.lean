module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Hemisphere
public import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric
public import TauCeti.Geometry.Sphere.Equator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Sphere.Cap

/-!
# Spherical Caps, Hemispheres, Equators, and Parametrized Great Circles

In a real inner product space `V`, inner-product height thresholds cut out closed and open
spherical caps and hemispheres on the unit sphere `Metric.sphere (0 : V) 1`. By the polarization
identity on unit vectors, these caps coincide with chordal closed and open metric balls on
`Metric.sphere (0 : V) 1`, while opposite closed hemispheres cover the unit sphere and intersect in
the equator `TauCeti.sphereEquator`. Every linear isometric equivalence onto `(ℝ ∙ u)ᗮ` restricts
to an isometric equivalence and homeomorphism from the unit sphere onto `TauCeti.sphereEquator u`.
Finally, any orthonormal pair of unit vectors `p, q` parametrizes the great circle cut out on the
unit sphere by `Submodule.span ℝ {(p : V), (q : V)}`.

## Main declarations

* `Metric.closedSphericalCap`, `Metric.openSphericalCap`: closed and open spherical caps
  `{x : sphere (0 : V) 1 | t ≤ ⟪(x : V), a⟫}` and `{x : sphere (0 : V) 1 | t < ⟪(x : V), a⟫}`,
  with `Metric.closedSphericalCap_def`, `Metric.mem_closedSphericalCap`,
  `Metric.openSphericalCap_def`, and `Metric.mem_openSphericalCap`.
* `Metric.closedHemisphere`, `Metric.openHemisphere`: closed and open hemispheres on the unit
  sphere at threshold `0`, with `Metric.closedHemisphere_def`, `Metric.mem_closedHemisphere`,
  `Metric.openHemisphere_def`, `Metric.mem_openHemisphere`, `Metric.closedHemisphere_union_neg`,
  `Metric.closedHemisphere_inter_neg_eq_sphereEquator`, and
  `Metric.frontier_closedHemisphere_eq_sphereEquator`.
* `Metric.dist_sq_unitSphere_eq`, `Metric.inner_unitSphere_eq_of_dist`,
  `Metric.closedSphericalCap_eq_closedBall`, `Metric.openSphericalCap_eq_ball`,
  `Metric.closedBall_unitSphere_eq_closedSphericalCap`,
  `Metric.ball_unitSphere_eq_openSphericalCap`: chordal-distance identities and metric-ball
  characterizations of spherical caps.
* `Metric.disjoint_closedSphericalCap`, `Metric.closedSphericalCap_subset_openHemisphere`:
  set-level cap disjointness and open-hemisphere containment criteria.
* `LinearIsometryEquiv.sphereToEquatorIsometryEquiv`,
  `LinearIsometryEquiv.sphereToEquatorHomeomorph`, `TauCeti.equatorIsometryEquiv`: isometric
  equivalences and homeomorphisms from unit spheres onto `TauCeti.sphereEquator u`, commuting with
  antipodal negation.
* `TauCeti.greatCircle`: parametrized great circle `θ ↦ cos θ • p + sin θ • q` on the unit sphere
  for orthogonal unit vectors `p, q`, with `TauCeti.inner_greatCircle`, `TauCeti.dist_greatCircle`,
  `TauCeti.greatCircle_eq_iff`, `TauCeti.range_greatCircle`, `TauCeti.hasDerivAt_coe_greatCircle`,
  and `TauCeti.inner_deriv_coe_greatCircle_self`.

## References

* M. Mateljević, N. Mutavdžić, *The Boundary Schwarz lemma for harmonic and pluriharmonic
  mappings and some generalisations*, arXiv:2111.02384 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

/-! ### Spherical Caps and Hemispheres -/

namespace Metric

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The closed spherical cap on the unit sphere `sphere (0 : V) 1` in direction `a` at height
threshold `t`, consisting of all unit vectors `x` with `t ≤ ⟪(x : V), a⟫`. -/
def closedSphericalCap (a : V) (t : ℝ) : Set (sphere (0 : V) 1) :=
  {x | t ≤ ⟪(x : V), a⟫}

/-- Definitional characterization of `Metric.closedSphericalCap` as the inner-product superlevel
set on the unit sphere. -/
theorem closedSphericalCap_def (a : V) (t : ℝ) :
    closedSphericalCap a t = {x : sphere (0 : V) 1 | t ≤ ⟪(x : V), a⟫} :=
  (rfl)

/-- Membership in `Metric.closedSphericalCap a t` is `t ≤ ⟪(x : V), a⟫`. -/
@[simp, grind =]
theorem mem_closedSphericalCap {a : V} {t : ℝ} {x : sphere (0 : V) 1} :
    x ∈ closedSphericalCap a t ↔ t ≤ ⟪(x : V), a⟫ :=
  Iff.rfl

/-- The open spherical cap on the unit sphere `sphere (0 : V) 1` in direction `a` at height
threshold `t`, consisting of all unit vectors `x` with `t < ⟪(x : V), a⟫`. -/
def openSphericalCap (a : V) (t : ℝ) : Set (sphere (0 : V) 1) :=
  {x | t < ⟪(x : V), a⟫}

/-- Definitional characterization of `Metric.openSphericalCap` as the strict inner-product
superlevel set on the unit sphere. -/
theorem openSphericalCap_def (a : V) (t : ℝ) :
    openSphericalCap a t = {x : sphere (0 : V) 1 | t < ⟪(x : V), a⟫} :=
  (rfl)

/-- Membership in `Metric.openSphericalCap a t` is `t < ⟪(x : V), a⟫`. -/
@[simp, grind =]
theorem mem_openSphericalCap {a : V} {t : ℝ} {x : sphere (0 : V) 1} :
    x ∈ openSphericalCap a t ↔ t < ⟪(x : V), a⟫ :=
  Iff.rfl

/-- The closed hemisphere on `sphere (0 : V) 1` in direction `a`, defined as the closed spherical
cap at threshold `0`. -/
def closedHemisphere (a : V) : Set (sphere (0 : V) 1) :=
  closedSphericalCap a 0

/-- Definitional unfolding of `Metric.closedHemisphere` as `Metric.closedSphericalCap a 0`. -/
theorem closedHemisphere_def (a : V) :
    closedHemisphere a = closedSphericalCap a 0 :=
  (rfl)

/-- Membership in `Metric.closedHemisphere a` is `0 ≤ ⟪(x : V), a⟫`. -/
@[simp, grind =]
theorem mem_closedHemisphere {a : V} {x : sphere (0 : V) 1} :
    x ∈ closedHemisphere a ↔ 0 ≤ ⟪(x : V), a⟫ :=
  Iff.rfl

/-- The open hemisphere on `sphere (0 : V) 1` in direction `a`, defined as the open spherical cap
at threshold `0`. -/
def openHemisphere (a : V) : Set (sphere (0 : V) 1) :=
  openSphericalCap a 0

/-- Definitional unfolding of `Metric.openHemisphere` as `Metric.openSphericalCap a 0`. -/
theorem openHemisphere_def (a : V) :
    openHemisphere a = openSphericalCap a 0 :=
  (rfl)

/-- Membership in `Metric.openHemisphere a` is `0 < ⟪(x : V), a⟫`. -/
@[simp, grind =]
theorem mem_openHemisphere {a : V} {x : sphere (0 : V) 1} :
    x ∈ openHemisphere a ↔ 0 < ⟪(x : V), a⟫ :=
  Iff.rfl

/-- Every closed spherical cap is closed in the subspace topology on `sphere (0 : V) 1`. -/
theorem isClosed_closedSphericalCap (a : V) (t : ℝ) :
    IsClosed (closedSphericalCap a t) :=
  isClosed_le continuous_const (by fun_prop)

/-- In a finite-dimensional real inner product space, every closed spherical cap on the unit sphere
is compact. -/
theorem isCompact_closedSphericalCap [FiniteDimensional ℝ V] (a : V) (t : ℝ) :
    IsCompact (closedSphericalCap a t) :=
  have : CompactSpace (sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : V) 1)
  (isClosed_closedSphericalCap a t).isCompact

/-- Every open spherical cap is open in the subspace topology on `sphere (0 : V) 1`. -/
theorem isOpen_openSphericalCap (a : V) (t : ℝ) :
    IsOpen (openSphericalCap a t) :=
  isOpen_lt continuous_const (by fun_prop)

/-- Every closed hemisphere is closed in `sphere (0 : V) 1`. -/
theorem isClosed_closedHemisphere (a : V) :
    IsClosed (closedHemisphere a) :=
  isClosed_closedSphericalCap a 0

/-- Every open hemisphere is open in `sphere (0 : V) 1`. -/
theorem isOpen_openHemisphere (a : V) :
    IsOpen (openHemisphere a) :=
  isOpen_openSphericalCap a 0

/-- The open spherical cap at threshold `t` is contained in the closed spherical cap at `t`. -/
theorem openSphericalCap_subset_closedSphericalCap (a : V) (t : ℝ) :
    openSphericalCap a t ⊆ closedSphericalCap a t :=
  fun _ hx ↦ mem_closedSphericalCap.2 (le_of_lt (mem_openSphericalCap.1 hx))

/-- Closed spherical caps in a fixed direction are antitone in the threshold parameter. -/
theorem closedSphericalCap_anti (a : V) :
    Antitone (closedSphericalCap a) :=
  fun _ _ hst _ hx ↦ mem_closedSphericalCap.2 (le_trans hst (mem_closedSphericalCap.1 hx))

/-- Open spherical caps in a fixed direction are antitone in the threshold parameter. -/
theorem openSphericalCap_anti (a : V) :
    Antitone (openSphericalCap a) :=
  fun _ _ hst _ hx ↦ mem_openSphericalCap.2 (lt_of_le_of_lt hst (mem_openSphericalCap.1 hx))

/-- If `s < t`, the closed spherical cap at `t` lies inside the open spherical cap at `s`. -/
theorem closedSphericalCap_subset_openSphericalCap_of_lt (a : V) {s t : ℝ} (hst : s < t) :
    closedSphericalCap a t ⊆ openSphericalCap a s :=
  fun _ hx ↦ mem_openSphericalCap.2 (lt_of_lt_of_le hst (mem_closedSphericalCap.1 hx))

/-- Antipodal reflection on `sphere (0 : V) 1` exchanges `closedSphericalCap a t` with
`closedSphericalCap (-a) t`. -/
theorem neg_mem_closedSphericalCap {a : V} {t : ℝ} {x : sphere (0 : V) 1} :
    -x ∈ closedSphericalCap a t ↔ x ∈ closedSphericalCap (-a) t := by
  simp only [mem_closedSphericalCap, coe_neg_sphere, inner_neg_left, inner_neg_right]

/-- Antipodal reflection on `sphere (0 : V) 1` exchanges `openSphericalCap a t` with
`openSphericalCap (-a) t`. -/
theorem neg_mem_openSphericalCap {a : V} {t : ℝ} {x : sphere (0 : V) 1} :
    -x ∈ openSphericalCap a t ↔ x ∈ openSphericalCap (-a) t := by
  simp only [mem_openSphericalCap, coe_neg_sphere, inner_neg_left, inner_neg_right]

/-- The complement of the open spherical cap `openSphericalCap a t` in `sphere (0 : V) 1` is the
opposite closed cap `closedSphericalCap (-a) (-t)`. -/
theorem compl_openSphericalCap (a : V) (t : ℝ) :
    (openSphericalCap a t)ᶜ = closedSphericalCap (-a) (-t) := by
  ext x
  simp only [Set.mem_compl_iff, mem_openSphericalCap, mem_closedSphericalCap, inner_neg_right,
    not_lt, neg_le_neg_iff]

/-- The complement of the closed spherical cap `closedSphericalCap a t` in `sphere (0 : V) 1` is
the opposite open cap `openSphericalCap (-a) (-t)`. -/
theorem compl_closedSphericalCap (a : V) (t : ℝ) :
    (closedSphericalCap a t)ᶜ = openSphericalCap (-a) (-t) := by
  ext x
  simp only [Set.mem_compl_iff, mem_closedSphericalCap, mem_openSphericalCap, inner_neg_right,
    not_le, neg_lt_neg_iff]

/-- Opposite closed hemispheres `closedHemisphere a` and `closedHemisphere (-a)` cover the entire
unit sphere. -/
theorem closedHemisphere_union_neg (a : V) :
    closedHemisphere a ∪ closedHemisphere (-a) = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_closedHemisphere, inner_neg_right, Left.nonneg_neg_iff,
    Set.mem_univ, iff_true]
  exact le_total 0 ⟪(x : V), a⟫

/-- Opposite closed hemispheres intersect precisely in the equator `TauCeti.sphereEquator a`. -/
theorem closedHemisphere_inter_neg_eq_sphereEquator (a : V) :
    closedHemisphere a ∩ closedHemisphere (-a) = TauCeti.sphereEquator a := by
  ext x
  simp only [Set.mem_inter_iff, mem_closedHemisphere, inner_neg_right, Left.nonneg_neg_iff,
    TauCeti.mem_sphereEquator, ← le_antisymm_iff, eq_comm (a := (0 : ℝ))]

/-- Removing the equator `TauCeti.sphereEquator a` from `closedHemisphere a` yields
`openHemisphere a`. -/
theorem closedHemisphere_diff_sphereEquator_eq_openHemisphere (a : V) :
    closedHemisphere a \ TauCeti.sphereEquator a = openHemisphere a := by
  ext x
  simp only [Set.mem_sdiff, mem_closedHemisphere, TauCeti.mem_sphereEquator, mem_openHemisphere,
    lt_iff_le_and_ne, ne_comm]

/-- The open hemisphere `openHemisphere a` is disjoint from the opposite closed hemisphere
`closedHemisphere (-a)`. -/
theorem disjoint_openHemisphere_closedHemisphere_neg (a : V) :
    Disjoint (openHemisphere a) (closedHemisphere (-a)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_openHemisphere] at hx₁
  rw [mem_closedHemisphere, inner_neg_right] at hx₂
  linarith

/-- For a unit vector `a`, the frontier of `closedHemisphere (a : V)` in `sphere (0 : V) 1` is the
equator `TauCeti.sphereEquator (a : V)`. -/
theorem frontier_closedHemisphere_eq_sphereEquator (a : sphere (0 : V) 1) :
    frontier (closedHemisphere (a : V)) = TauCeti.sphereEquator (a : V) := by
  rw [closedHemisphere_def, closedSphericalCap_def, TauCeti.frontier_setOf_inner_nonneg a,
    TauCeti.range_equatorInclusion, ← closedSphericalCap_def, ← closedSphericalCap_def,
    ← closedHemisphere_def, ← closedHemisphere_def, closedHemisphere_inter_neg_eq_sphereEquator]

private lemma inner_unitSphere_mem_Icc (x a : sphere (0 : V) 1) :
    ⟪(x : V), (a : V)⟫ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (x : V) (a : V)

/-- For a unit vector `a` and `t ≤ -1`, the closed cap `closedSphericalCap (a : V) t` is the whole
unit sphere. -/
theorem closedSphericalCap_eq_univ_of_le_neg_one (a : sphere (0 : V) 1) {t : ℝ} (ht : t ≤ -1) :
    closedSphericalCap (a : V) t = Set.univ :=
  Set.eq_univ_iff_forall.2 fun x ↦
    mem_closedSphericalCap.2 (le_trans ht (inner_unitSphere_mem_Icc x a).1)

/-- For a unit vector `a` and `t < -1`, the open cap `openSphericalCap (a : V) t` is the whole unit
sphere. -/
theorem openSphericalCap_eq_univ_of_lt_neg_one (a : sphere (0 : V) 1) {t : ℝ} (ht : t < -1) :
    openSphericalCap (a : V) t = Set.univ :=
  Set.eq_univ_iff_forall.2 fun x ↦
    mem_openSphericalCap.2 (lt_of_lt_of_le ht (inner_unitSphere_mem_Icc x a).1)

/-- For a unit vector `a` and `1 ≤ t`, the open cap `openSphericalCap (a : V) t` is empty. -/
theorem openSphericalCap_eq_empty_of_one_le (a : sphere (0 : V) 1) {t : ℝ} (ht : 1 ≤ t) :
    openSphericalCap (a : V) t = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx ↦
    not_lt_of_ge (le_trans (inner_unitSphere_mem_Icc x a).2 ht) (mem_openSphericalCap.1 hx)

/-- For a unit vector `a` and `1 < t`, the closed cap `closedSphericalCap (a : V) t` is empty. -/
theorem closedSphericalCap_eq_empty_of_one_lt (a : sphere (0 : V) 1) {t : ℝ} (ht : 1 < t) :
    closedSphericalCap (a : V) t = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx ↦
    not_le_of_gt (lt_of_le_of_lt (inner_unitSphere_mem_Icc x a).2 ht)
      (mem_closedSphericalCap.1 hx)

/-- At threshold `1`, the closed spherical cap around a unit vector `a` collapses to `{a}`. -/
@[simp]
theorem closedSphericalCap_one (a : sphere (0 : V) 1) :
    closedSphericalCap (a : V) 1 = {a} := by
  ext x
  simp only [mem_closedSphericalCap, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ Subtype.ext <| (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
    (norm_eq_of_mem_sphere a)).1 (le_antisymm (inner_unitSphere_mem_Icc x a).2 hx), ?_⟩
  rintro rfl
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

/-- At threshold `1` in the antipodal direction `-(a : V)`, the closed spherical cap around a unit
vector `a` collapses to `{-a}`. -/
theorem closedSphericalCap_neg_one (a : sphere (0 : V) 1) :
    closedSphericalCap (-(a : V)) 1 = {-a} := by
  rw [← coe_neg_sphere, closedSphericalCap_one]

/-! ### Chordal Distance and Metric-Ball Characterization -/

/-- For two points `x, a` on the unit sphere, the squared chordal distance equals
`2 * (1 - ⟪(x : V), (a : V)⟫)`. -/
theorem dist_sq_unitSphere_eq (x a : sphere (0 : V) 1) :
    dist x a ^ 2 = 2 * (1 - ⟪(x : V), (a : V)⟫) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, norm_eq_of_mem_sphere x,
    norm_eq_of_mem_sphere a]
  ring

/-- The inner product of two unit vectors `x, a` is `1 - dist x a ^ 2 / 2`. -/
theorem inner_unitSphere_eq_of_dist (x a : sphere (0 : V) 1) :
    ⟪(x : V), (a : V)⟫ = 1 - dist x a ^ 2 / 2 := by
  have h := dist_sq_unitSphere_eq x a
  linarith

/-- For a unit vector `a` and a threshold `t ≤ 1`, the closed spherical cap at height `t` coincides
with the closed metric ball on `sphere (0 : V) 1` of chordal radius `√(2 * (1 - t))`. -/
theorem closedSphericalCap_eq_closedBall (a : sphere (0 : V) 1) {t : ℝ} (ht : t ≤ 1) :
    closedSphericalCap (a : V) t = closedBall a √(2 * (1 - t)) := by
  ext x
  simp only [mem_closedSphericalCap, mem_closedBall]
  rw [← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [ht]),
    dist_sq_unitSphere_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For a unit vector `a` and a threshold `t ≤ 1`, the open spherical cap at height `t` coincides
with the open metric ball on `sphere (0 : V) 1` of chordal radius `√(2 * (1 - t))`. -/
theorem openSphericalCap_eq_ball (a : sphere (0 : V) 1) {t : ℝ} (ht : t ≤ 1) :
    openSphericalCap (a : V) t = ball a √(2 * (1 - t)) := by
  ext x
  simp only [mem_openSphericalCap, mem_ball]
  rw [← sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [ht]),
    dist_sq_unitSphere_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Conversely, every closed metric ball of nonnegative chordal radius `r` around `a` on
`sphere (0 : V) 1` is the closed spherical cap at threshold `1 - r ^ 2 / 2`. -/
theorem closedBall_unitSphere_eq_closedSphericalCap (a : sphere (0 : V) 1) {r : ℝ} (hr : 0 ≤ r) :
    closedBall a r = closedSphericalCap (a : V) (1 - r ^ 2 / 2) := by
  ext x
  simp only [mem_closedBall, mem_closedSphericalCap]
  rw [← sq_le_sq₀ dist_nonneg hr, dist_sq_unitSphere_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every open metric ball of positive chordal radius `r` around `a` on `sphere (0 : V) 1` is the
open spherical cap at threshold `1 - r ^ 2 / 2`. -/
theorem ball_unitSphere_eq_openSphericalCap (a : sphere (0 : V) 1) {r : ℝ} (hr : 0 < r) :
    ball a r = openSphericalCap (a : V) (1 - r ^ 2 / 2) := by
  ext x
  simp only [mem_ball, mem_openSphericalCap]
  rw [← sq_lt_sq₀ dist_nonneg hr.le, dist_sq_unitSphere_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Disjointness and Hemisphere Containment of Caps -/

/-- For `r > 0`, two closed spherical caps at height `r` around unit vectors `a` and `b` are
disjoint whenever `⟪(a : V), (b : V)⟫ < 2 * r ^ 2 - 1`. -/
theorem disjoint_closedSphericalCap {a b : sphere (0 : V) 1} {r : ℝ} (hr : 0 < r)
    (hab : ⟪(a : V), (b : V)⟫ < 2 * r ^ 2 - 1) :
    Disjoint (closedSphericalCap (a : V) r) (closedSphericalCap (b : V) r) :=
  Set.disjoint_left.2 fun x hxa hxb ↦
    not_le_of_gt (TauCeti.inner_lt_of_le_inner (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere a)
      (norm_eq_of_mem_sphere b) hr hab (mem_closedSphericalCap.1 hxa))
      (mem_closedSphericalCap.1 hxb)

/-- For `r > 0`, the closed spherical cap at height `r` around a unit vector `a` is contained in
the open hemisphere around a unit vector `u` whenever `0 ≤ ⟪(a : V), (u : V)⟫` and
`1 - ⟪(a : V), (u : V)⟫ ^ 2 < r ^ 2`. -/
theorem closedSphericalCap_subset_openHemisphere {a u : sphere (0 : V) 1} {r : ℝ} (hr : 0 < r)
    (hau : 0 ≤ ⟪(a : V), (u : V)⟫) (hau' : 1 - ⟪(a : V), (u : V)⟫ ^ 2 < r ^ 2) :
    closedSphericalCap (a : V) r ⊆ openHemisphere (u : V) :=
  fun x hxa ↦ mem_openHemisphere.2 (TauCeti.inner_pos_of_le_inner (norm_eq_of_mem_sphere x)
    (norm_eq_of_mem_sphere a) (norm_eq_of_mem_sphere u) hr hau hau'
    (mem_closedSphericalCap.1 hxa))

end InnerProductSpace

/-! ### Concrete Nontrivial Cap Witnesses on `ℝ²` -/

/-- In `EuclideanSpace ℝ (Fin 2)`, the north pole `(0, 1)` belongs to the closed spherical cap in
direction `(0, 1)` at threshold `1 / 2`. -/
theorem euclideanFinTwo_north_mem_closedSphericalCap_half :
    (⟨EuclideanSpace.single 1 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
      closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (1 / 2) := by
  simp only [mem_closedSphericalCap]
  norm_num [EuclideanSpace.inner_single_right]

/-- In `EuclideanSpace ℝ (Fin 2)`, the east pole `(1, 0)` does not belong to the closed spherical
cap in direction `(0, 1)` at threshold `1 / 2`. -/
theorem euclideanFinTwo_east_notMem_closedSphericalCap_half :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∉
      closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (1 / 2) := by
  simp only [mem_closedSphericalCap]
  norm_num [EuclideanSpace.inner_single_right]

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: the closed spherical cap
in direction `(0, 1)` at threshold `1 / 2` is neither empty nor the full unit circle. -/
theorem exists_mem_and_notMem_closedSphericalCap_euclideanFinTwo :
    ∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      x ∈ closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (1 / 2) ∧
        y ∉ closedSphericalCap (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (1 / 2) :=
  ⟨⟨EuclideanSpace.single 1 1, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩,
    euclideanFinTwo_north_mem_closedSphericalCap_half,
    euclideanFinTwo_east_notMem_closedSphericalCap_half⟩

end Metric

/-! ### Equator Topology, Scaling Invariance, and Isometric Equivalences -/

namespace TauCeti

section EquatorProperties

open Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The equator `TauCeti.sphereEquator u` is closed in `sphere (0 : V) 1`. -/
theorem isClosed_sphereEquator (u : V) :
    IsClosed (sphereEquator u) := by
  rw [← closedHemisphere_inter_neg_eq_sphereEquator]
  exact (isClosed_closedHemisphere u).inter (isClosed_closedHemisphere (-u))

/-- The equator `TauCeti.sphereEquator u` is invariant under the antipodal map on
`sphere (0 : V) 1`. -/
theorem neg_mem_sphereEquator {u : V} {x : sphere (0 : V) 1} :
    -x ∈ sphereEquator u ↔ x ∈ sphereEquator u := by
  simp only [mem_sphereEquator, coe_neg_sphere, inner_neg_left, neg_eq_zero]

/-- Involutive antipodal negation on the equator subtype `TauCeti.sphereEquator u`. -/
instance instInvolutiveNegSphereEquator (u : V) : InvolutiveNeg (sphereEquator u) where
  neg q := ⟨-(q : sphere (0 : V) 1), neg_mem_sphereEquator.2 q.property⟩
  neg_neg q := Subtype.ext (neg_neg (q : sphere (0 : V) 1))

/-- Coercing `-q` from `TauCeti.sphereEquator u` to `sphere (0 : V) 1` commutes with negation. -/
@[simp, grind =]
theorem coe_neg_sphereEquator (u : V) (q : sphereEquator u) :
    ((-q : sphereEquator u) : sphere (0 : V) 1) = -(q : sphere (0 : V) 1) :=
  (rfl)

/-- The range of `TauCeti.equatorInclusion u` on the unit sphere of `(ℝ ∙ u)ᗮ` is precisely
`TauCeti.sphereEquator u`. -/
theorem range_equatorInclusion_eq_sphereEquator (u : V) :
    Set.range (equatorInclusion u) = sphereEquator u := by
  rw [range_equatorInclusion, ← closedSphericalCap_def, ← closedSphericalCap_def,
    ← closedHemisphere_def, ← closedHemisphere_def, closedHemisphere_inter_neg_eq_sphereEquator]

/-- Negating the normal vector `u` leaves the equator `TauCeti.sphereEquator u` unchanged. -/
@[simp]
theorem sphereEquator_neg (u : V) :
    sphereEquator (-u) = sphereEquator u := by
  ext x
  simp only [mem_sphereEquator, inner_neg_right, neg_eq_zero]

/-- Scaling `u` by any nonzero real scalar leaves `TauCeti.sphereEquator u` unchanged. -/
theorem sphereEquator_smul_of_ne_zero (u : V) {c : ℝ} (hc : c ≠ 0) :
    sphereEquator (c • u) = sphereEquator u := by
  ext x
  simp only [mem_sphereEquator, real_inner_smul_right, mul_eq_zero, hc, false_or]

/-- Orthogonal to the zero vector, the equator is the entire unit sphere. -/
@[simp]
theorem sphereEquator_zero :
    sphereEquator (0 : V) = Set.univ := by
  ext x
  simp only [mem_sphereEquator, inner_zero_right, Set.mem_univ]

end EquatorProperties

end TauCeti

namespace LinearIsometryEquiv

noncomputable section

open Metric TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {u : V}

/-- For a linear isometric equivalence `e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ`, the map `e.sphereToEquator` is a
metric isometry onto `TauCeti.sphereEquator u`. -/
theorem isometry_sphereToEquator (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) :
    Isometry e.sphereToEquator :=
  Isometry.of_dist_eq fun s₁ s₂ ↦ by
    change dist (((e.sphereToEquator s₁ : sphere (0 : V) 1) : V))
      (((e.sphereToEquator s₂ : sphere (0 : V) 1) : V)) = dist (s₁ : W) (s₂ : W)
    rw [coe_sphereToEquator, coe_sphereToEquator]
    exact ((Submodule.subtypeₗᵢ (ℝ ∙ u)ᗮ).isometry.comp e.isometry).dist_eq (s₁ : W) (s₂ : W)

/-- `LinearIsometryEquiv.sphereToEquator` commutes with antipodal negation. -/
@[simp]
theorem sphereToEquator_neg (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    e.sphereToEquator (-s) = -e.sphereToEquator s := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [coe_sphereToEquator, coe_neg_sphereEquator, coe_neg_sphere, map_neg,
    Submodule.coe_neg]

/-- Every linear isometric equivalence `e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ` restricts to an isometric
equivalence from the unit sphere `sphere (0 : W) 1` onto the equator `TauCeti.sphereEquator u`,
with explicit inverse induced by `e.symm`. -/
def sphereToEquatorIsometryEquiv (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) :
    sphere (0 : W) 1 ≃ᵢ sphereEquator u where
  toEquiv :=
    { toFun := e.sphereToEquator
      invFun q := ⟨e.symm ⟨((q : sphere (0 : V) 1) : V),
          Submodule.mem_orthogonal_singleton_iff_inner_left.2 (mem_sphereEquator.1 q.property)⟩,
        by rw [mem_sphere_zero_iff_norm, norm_map, ← Submodule.norm_coe,
          norm_eq_of_mem_sphere]⟩
      left_inv s := Subtype.ext <| by
        have hs : (⟨((e.sphereToEquator s : sphere (0 : V) 1) : V),
            Submodule.mem_orthogonal_singleton_iff_inner_left.2
              (mem_sphereEquator.1 (e.sphereToEquator s).property)⟩ : (ℝ ∙ u)ᗮ) = e s :=
          Subtype.ext (coe_sphereToEquator e s)
        exact (congrArg e.symm hs).trans (e.symm_apply_apply s)
      right_inv q := Subtype.ext <| Subtype.ext <| by
        rw [coe_sphereToEquator, apply_symm_apply] }
  isometry_toFun := e.isometry_sphereToEquator

/-- Evaluation of `LinearIsometryEquiv.sphereToEquatorIsometryEquiv` agrees with
`LinearIsometryEquiv.sphereToEquator`. -/
theorem sphereToEquatorIsometryEquiv_def (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    e.sphereToEquatorIsometryEquiv s = e.sphereToEquator s :=
  (rfl)

/-- Ambient coercion of `e.sphereToEquatorIsometryEquiv s` equals `e s`. -/
@[simp, grind =]
theorem coe_sphereToEquatorIsometryEquiv_apply (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    ((e.sphereToEquatorIsometryEquiv s : sphere (0 : V) 1) : V) = e s :=
  coe_sphereToEquator e s

/-- Ambient coercion of `e.sphereToEquatorIsometryEquiv.symm q` applies `e.symm` to `q` viewed in
`(ℝ ∙ u)ᗮ`. -/
@[simp, grind =]
theorem coe_sphereToEquatorIsometryEquiv_symm_apply (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ)
    (q : sphereEquator u) :
    (e.sphereToEquatorIsometryEquiv.symm q : W) =
      e.symm ⟨((q : sphere (0 : V) 1) : V),
        Submodule.mem_orthogonal_singleton_iff_inner_left.2 (mem_sphereEquator.1 q.property)⟩ :=
  (rfl)

/-- `LinearIsometryEquiv.sphereToEquatorIsometryEquiv` commutes with antipodal negation. -/
@[simp]
theorem sphereToEquatorIsometryEquiv_neg (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    e.sphereToEquatorIsometryEquiv (-s) = -e.sphereToEquatorIsometryEquiv s :=
  sphereToEquator_neg e s

/-- The inverse of `LinearIsometryEquiv.sphereToEquatorIsometryEquiv` commutes with antipodal
negation. -/
@[simp]
theorem sphereToEquatorIsometryEquiv_symm_neg (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (q : sphereEquator u) :
    e.sphereToEquatorIsometryEquiv.symm (-q) = -e.sphereToEquatorIsometryEquiv.symm q := by
  apply e.sphereToEquatorIsometryEquiv.injective
  rw [IsometryEquiv.apply_symm_apply, sphereToEquatorIsometryEquiv_neg,
    IsometryEquiv.apply_symm_apply]

/-- The homeomorphism from `sphere (0 : W) 1` onto `TauCeti.sphereEquator u` induced by a linear
isometric equivalence `e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ`. -/
def sphereToEquatorHomeomorph (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) :
    sphere (0 : W) 1 ≃ₜ sphereEquator u :=
  e.sphereToEquatorIsometryEquiv.toHomeomorph

/-- Definitional unfolding of `LinearIsometryEquiv.sphereToEquatorHomeomorph` as the underlying
homeomorphism of `LinearIsometryEquiv.sphereToEquatorIsometryEquiv`. -/
theorem sphereToEquatorHomeomorph_def (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) :
    e.sphereToEquatorHomeomorph = e.sphereToEquatorIsometryEquiv.toHomeomorph :=
  (rfl)

/-- Ambient coercion of `e.sphereToEquatorHomeomorph s` equals `e s`. -/
@[simp, grind =]
theorem coe_sphereToEquatorHomeomorph_apply (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    ((e.sphereToEquatorHomeomorph s : sphere (0 : V) 1) : V) = e s :=
  coe_sphereToEquator e s

/-- Ambient coercion of `e.sphereToEquatorHomeomorph.symm q` applies `e.symm` to `q` viewed in
`(ℝ ∙ u)ᗮ`. -/
@[simp, grind =]
theorem coe_sphereToEquatorHomeomorph_symm_apply (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (q : sphereEquator u) :
    (e.sphereToEquatorHomeomorph.symm q : W) =
      e.symm ⟨((q : sphere (0 : V) 1) : V),
        Submodule.mem_orthogonal_singleton_iff_inner_left.2 (mem_sphereEquator.1 q.property)⟩ :=
  (rfl)

/-- `LinearIsometryEquiv.sphereToEquatorHomeomorph` commutes with antipodal negation. -/
@[simp]
theorem sphereToEquatorHomeomorph_neg (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    e.sphereToEquatorHomeomorph (-s) = -e.sphereToEquatorHomeomorph s :=
  sphereToEquatorIsometryEquiv_neg e s

/-- The inverse of `LinearIsometryEquiv.sphereToEquatorHomeomorph` commutes with antipodal
negation. -/
@[simp]
theorem sphereToEquatorHomeomorph_symm_neg (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (q : sphereEquator u) :
    e.sphereToEquatorHomeomorph.symm (-q) = -e.sphereToEquatorHomeomorph.symm q :=
  sphereToEquatorIsometryEquiv_symm_neg e q

end

end LinearIsometryEquiv

namespace TauCeti

noncomputable section

open Metric

section CanonicalEquatorIsometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The canonical isometric equivalence from the unit sphere of `(ℝ ∙ u)ᗮ` onto the equator
`TauCeti.sphereEquator u`. -/
def equatorIsometryEquiv (u : V) :
    sphere (0 : (ℝ ∙ u)ᗮ) 1 ≃ᵢ sphereEquator u :=
  (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ).sphereToEquatorIsometryEquiv

/-- Definitional unfolding of `TauCeti.equatorIsometryEquiv` as the specialization of
`LinearIsometryEquiv.sphereToEquatorIsometryEquiv` to `LinearIsometryEquiv.refl`. -/
theorem equatorIsometryEquiv_def (u : V) :
    equatorIsometryEquiv u = (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ).sphereToEquatorIsometryEquiv :=
  (rfl)

/-- Ambient coercion of `TauCeti.equatorIsometryEquiv u s` to `V` is the submodule inclusion. -/
@[simp, grind =]
theorem coe_equatorIsometryEquiv_apply (u : V) (s : sphere (0 : (ℝ ∙ u)ᗮ) 1) :
    ((equatorIsometryEquiv u s : sphere (0 : V) 1) : V) = ((s : (ℝ ∙ u)ᗮ) : V) := by
  rw [equatorIsometryEquiv_def, LinearIsometryEquiv.coe_sphereToEquatorIsometryEquiv_apply]
  rfl

/-- Coercing `TauCeti.equatorIsometryEquiv u s` to `sphere (0 : V) 1` agrees with
`TauCeti.equatorInclusion u s`. -/
theorem coe_equatorIsometryEquiv_eq_equatorInclusion (u : V) (s : sphere (0 : (ℝ ∙ u)ᗮ) 1) :
    (equatorIsometryEquiv u s : sphere (0 : V) 1) = equatorInclusion u s :=
  Subtype.ext ((coe_equatorIsometryEquiv_apply u s).trans (coe_equatorInclusion_apply u s).symm)

/-- Ambient coercion of `(TauCeti.equatorIsometryEquiv u).symm q` to `V` is the underlying unit
vector of `q`. -/
@[simp, grind =]
theorem coe_equatorIsometryEquiv_symm_apply (u : V) (q : sphereEquator u) :
    (((equatorIsometryEquiv u).symm q : (ℝ ∙ u)ᗮ) : V) = ((q : sphere (0 : V) 1) : V) :=
  (rfl)

/-- `TauCeti.equatorIsometryEquiv u` commutes with antipodal negation. -/
@[simp]
theorem equatorIsometryEquiv_neg (u : V) (s : sphere (0 : (ℝ ∙ u)ᗮ) 1) :
    equatorIsometryEquiv u (-s) = -equatorIsometryEquiv u s :=
  (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ).sphereToEquatorIsometryEquiv_neg s

/-- The inverse of `TauCeti.equatorIsometryEquiv u` commutes with antipodal negation. -/
@[simp]
theorem equatorIsometryEquiv_symm_neg (u : V) (q : sphereEquator u) :
    (equatorIsometryEquiv u).symm (-q) = -(equatorIsometryEquiv u).symm q :=
  (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ).sphereToEquatorIsometryEquiv_symm_neg q

end CanonicalEquatorIsometry

/-! ### Concrete Nontrivial Equator Witnesses on `ℝ²` -/

/-- In `EuclideanSpace ℝ (Fin 2)`, the east pole `(1, 0)` lies on the equator orthogonal to
`u = (0, 1)`. -/
theorem euclideanFinTwo_east_mem_sphereEquator_north :
    (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈
      sphereEquator (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  simp only [mem_sphereEquator]
  norm_num [EuclideanSpace.inner_single_right]

/-- In `EuclideanSpace ℝ (Fin 2)`, the north pole `(0, 1)` does not lie on the equator orthogonal
to `u = (0, 1)`. -/
theorem euclideanFinTwo_north_notMem_sphereEquator_north :
    (⟨EuclideanSpace.single 1 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∉
      sphereEquator (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  simp only [mem_sphereEquator]
  norm_num [EuclideanSpace.inner_single_right]

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℝ (Fin 2)` for
`TauCeti.sphereEquator`. -/
theorem exists_mem_and_notMem_sphereEquator_euclideanFinTwo :
    ∃ x y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      x ∈ sphereEquator (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧
        y ∉ sphereEquator (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 1 1, by simp⟩,
    euclideanFinTwo_east_mem_sphereEquator_north,
    euclideanFinTwo_north_notMem_sphereEquator_north⟩

/-! ### Parametrized Great Circles on the Unit Sphere -/

section GreatCircle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The great circle `θ ↦ (cos θ) • p + (sin θ) • q` on `sphere (0 : V) 1` determined by an
orthonormal pair of unit vectors `p, q`. -/
def greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    sphere (0 : V) 1 :=
  ⟨Real.cos θ • (p : V) + Real.sin θ • (q : V),
    mem_sphere_zero_iff_norm.2 (norm_cos_smul_add_sin_smul p q hpq θ)⟩

/-- Definitional unfolding of `TauCeti.greatCircle`. -/
theorem greatCircle_def (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    greatCircle p q hpq θ =
      ⟨Real.cos θ • (p : V) + Real.sin θ • (q : V),
        mem_sphere_zero_iff_norm.2 (norm_cos_smul_add_sin_smul p q hpq θ)⟩ :=
  (rfl)

/-- Coercing `TauCeti.greatCircle p q hpq θ` to `V` gives `(cos θ) • p + (sin θ) • q`. -/
@[simp, grind =]
theorem coe_greatCircle_apply (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    (greatCircle p q hpq θ : V) = Real.cos θ • (p : V) + Real.sin θ • (q : V) :=
  (rfl)

/-- At angle `0`, `TauCeti.greatCircle p q hpq` evaluates to `p`. -/
@[simp]
theorem greatCircle_zero (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) :
    greatCircle p q hpq 0 = p :=
  Subtype.ext (by simp)

/-- At angle `π / 2`, `TauCeti.greatCircle p q hpq` evaluates to `q`. -/
@[simp]
theorem greatCircle_pi_div_two (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) :
    greatCircle p q hpq (Real.pi / 2) = q :=
  Subtype.ext (by simp)

/-- Advancing the angle by `π` sends `TauCeti.greatCircle p q hpq θ` to its antipode. -/
theorem greatCircle_add_pi (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    greatCircle p q hpq (θ + Real.pi) = -greatCircle p q hpq θ := by
  ext1
  simp only [coe_greatCircle_apply, Real.cos_add_pi, Real.sin_add_pi, neg_smul, coe_neg_sphere,
    neg_add_rev]
  abel

/-- Inner product of `TauCeti.greatCircle p q hpq θ` with the first basis vector `p` equals
`cos θ`. -/
theorem inner_greatCircle_left (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    ⟪(greatCircle p q hpq θ : V), (p : V)⟫ = Real.cos θ := by
  have hqp : ⟪(q : V), (p : V)⟫ = 0 := by rwa [real_inner_comm]
  rw [coe_greatCircle_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, hqp]
  ring

/-- Inner product of `TauCeti.greatCircle p q hpq θ` with the second basis vector `q` equals
`sin θ`. -/
theorem inner_greatCircle_right (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    ⟪(greatCircle p q hpq θ : V), (q : V)⟫ = Real.sin θ := by
  rw [coe_greatCircle_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, hpq]
  ring

/-- The inner product of two points at angles `θ` and `φ` along `TauCeti.greatCircle p q hpq` is
`cos (θ - φ)`. -/
theorem inner_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ φ : ℝ) :
    ⟪(greatCircle p q hpq θ : V), (greatCircle p q hpq φ : V)⟫ = Real.cos (θ - φ) := by
  rw [coe_greatCircle_apply p q hpq φ, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_greatCircle_left, inner_greatCircle_right, Real.cos_sub]
  ring

/-- The chordal distance between `TauCeti.greatCircle p q hpq θ` and
`TauCeti.greatCircle p q hpq φ` on the unit sphere is `2 * |sin ((θ - φ) / 2)|`. -/
theorem dist_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ φ : ℝ) :
    dist (greatCircle p q hpq θ) (greatCircle p q hpq φ) = 2 * |Real.sin ((θ - φ) / 2)| := by
  have hnonneg : 0 ≤ 2 * |Real.sin ((θ - φ) / 2)| := by positivity
  rw [← sq_eq_sq₀ dist_nonneg hnonneg, dist_sq_unitSphere_eq, inner_greatCircle]
  set α := (θ - φ) / 2
  have hθφ : θ - φ = 2 * α := by ring
  rw [hθφ, Real.cos_two_mul', Real.cos_sq', mul_pow, sq_abs]
  ring

/-- The ambient norm difference `‖γ(θ) - γ(φ)‖` along `TauCeti.greatCircle p q hpq` equals
`2 * |sin ((θ - φ) / 2)|`. -/
theorem norm_sub_coe_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0)
    (θ φ : ℝ) :
    ‖(greatCircle p q hpq θ : V) - (greatCircle p q hpq φ : V)‖ =
      2 * |Real.sin ((θ - φ) / 2)| := by
  rw [← dist_eq_norm, ← Subtype.dist_eq, dist_greatCircle]

/-- Two angles yield the same point on `TauCeti.greatCircle p q hpq` if and only if they have the
same cosine and the same sine. -/
theorem greatCircle_eq_iff (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ φ : ℝ) :
    greatCircle p q hpq θ = greatCircle p q hpq φ ↔
      Real.cos θ = Real.cos φ ∧ Real.sin θ = Real.sin φ := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hs⟩ ↦ Subtype.ext <| by simp only [coe_greatCircle_apply, hc, hs]⟩
  have hcos : ⟪(greatCircle p q hpq θ : V), (p : V)⟫ =
      ⟪(greatCircle p q hpq φ : V), (p : V)⟫ := by rw [h]
  have hsin : ⟪(greatCircle p q hpq θ : V), (q : V)⟫ =
      ⟪(greatCircle p q hpq φ : V), (q : V)⟫ := by rw [h]
  rw [inner_greatCircle_left, inner_greatCircle_left] at hcos
  rw [inner_greatCircle_right, inner_greatCircle_right] at hsin
  exact ⟨hcos, hsin⟩

/-- The range of `TauCeti.greatCircle p q hpq` in `sphere (0 : V) 1` consists of all unit vectors
lying in the real two-plane `Submodule.span ℝ {(p : V), (q : V)}`. -/
theorem range_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) :
    Set.range (greatCircle p q hpq) =
      {x : sphere (0 : V) 1 | (x : V) ∈ Submodule.span ℝ {(p : V), (q : V)}} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨θ, rfl⟩
    rw [coe_greatCircle_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    have hqp : ⟪(q : V), (p : V)⟫ = 0 := by rwa [real_inner_comm]
    have hsq : a ^ 2 + b ^ 2 = 1 := by
      have hx1 : ⟪(x : V), (x : V)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
      rw [← hab, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, hpq, hqp] at hx1
      linarith
    have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
    have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
    have hsin : Real.sin (Real.arccos a) = |b| := by
      rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 b with hb | hb
    · refine ⟨Real.arccos a, Subtype.ext ?_⟩
      rw [coe_greatCircle_apply, Real.cos_arccos ha1 ha2, hsin, abs_of_nonneg hb, hab]
    · refine ⟨-Real.arccos a, Subtype.ext ?_⟩
      rw [coe_greatCircle_apply, Real.cos_neg, Real.cos_arccos ha1 ha2, Real.sin_neg, hsin,
        abs_of_neg hb, neg_neg, hab]

/-- Viewed in the ambient space `V`, the image of `TauCeti.greatCircle p q hpq` equals the
intersection `sphere (0 : V) 1 ∩ Submodule.span ℝ {(p : V), (q : V)}`. -/
theorem image_coe_range_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) :
    Subtype.val '' Set.range (greatCircle p q hpq) =
      sphere (0 : V) 1 ∩ (Submodule.span ℝ {(p : V), (q : V)} : Set V) := by
  ext v
  simp only [Set.mem_image, range_greatCircle, Set.mem_ofPred_eq, Subtype.exists, exists_prop,
    Set.mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨_, ha, hspan, h⟩ ↦ h ▸ ⟨ha, hspan⟩, fun ⟨hv, hspan⟩ ↦ ⟨v, hv, hspan, rfl⟩⟩

/-- Shifting the parameter by `π / 2` yields `-(sin θ) • p + (cos θ) • q`. -/
theorem coe_greatCircle_add_pi_div_two (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0)
    (θ : ℝ) :
    (greatCircle p q hpq (θ + Real.pi / 2) : V) =
      (-Real.sin θ) • (p : V) + Real.cos θ • (q : V) := by
  rw [coe_greatCircle_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- The ambient curve `θ ↦ (TauCeti.greatCircle p q hpq θ : V)` has derivative
`(TauCeti.greatCircle p q hpq (θ + π / 2) : V)` at every `θ : ℝ`. -/
theorem hasDerivAt_coe_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0)
    (θ : ℝ) :
    HasDerivAt (fun φ ↦ (greatCircle p q hpq φ : V))
      ((greatCircle p q hpq (θ + Real.pi / 2) : sphere (0 : V) 1) : V) θ := by
  rw [coe_greatCircle_add_pi_div_two]
  exact ((Real.hasDerivAt_cos θ).smul_const (p : V)).add
    ((Real.hasDerivAt_sin θ).smul_const (q : V))

/-- The `deriv` of `θ ↦ (TauCeti.greatCircle p q hpq θ : V)` at `θ` is
`(TauCeti.greatCircle p q hpq (θ + π / 2) : V)`. -/
theorem deriv_coe_greatCircle (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0) (θ : ℝ) :
    deriv (fun φ ↦ (greatCircle p q hpq φ : V)) θ =
      (greatCircle p q hpq (θ + Real.pi / 2) : V) :=
  (hasDerivAt_coe_greatCircle p q hpq θ).deriv

/-- At every angle `θ`, the velocity vector of `TauCeti.greatCircle p q hpq` is orthogonal to the
position vector on the unit sphere. -/
theorem inner_deriv_coe_greatCircle_self (p q : sphere (0 : V) 1) (hpq : ⟪(p : V), (q : V)⟫ = 0)
    (θ : ℝ) :
    ⟪deriv (fun φ ↦ (greatCircle p q hpq φ : V)) θ, (greatCircle p q hpq θ : V)⟫ = 0 := by
  rw [deriv_coe_greatCircle, inner_greatCircle, add_sub_cancel_left, Real.cos_pi_div_two]

end GreatCircle

end

end TauCeti

end
