module

public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Thin-Triangle Geodesic Geometry, Approximate Centers, and Ball Intersections

This module develops reusable thin-triangle metric geometry on geodesic pseudometric and metric
spaces over `Metric.IsThinHyperbolic`, `Metric.IsDeltaHyperbolic`, and `TauCeti.IsGeodesicSpace`:

- **Covering radius (`Metric.minBallRadius`) and approximate centers (`Metric.IsApproxCenter`)**:
  the infimum radius of closed balls containing a subset $Y \subseteq X$, basic order/invariance
  properties, universal half-diameter lower bound, existence of $\varepsilon$-centers for bounded
  sets and $\varepsilon > 0$, and the triangle-inequality Gromov-product lower bound for
  $\varepsilon$-centers relative to an arbitrary basepoint.
- **Tripod thin-triangle projections and converse triangle inequality**:
  given a geodesic segment $\gamma$ from $a$ to $b$ and a point $x \in X$ in a tripod
  $\delta$-thin geodesic space, the initial subsegment up to distance $(b \mid x)_a$ from $a$
  satisfies $d(x, \gamma(t)) + d(\gamma(t), a) \le d(x, a) + \delta$, and the terminal subsegment
  satisfies $d(x, \gamma(t)) + d(\gamma(t), b) \le d(x, b) + \delta$; unconditionally, every point
  $\gamma(t)$ satisfies the uniform distance bound
  $d(x, \gamma(t)) \le \max(d(a, x) - d(a, \gamma(t)),\, d(b, x) - d(\gamma(t), b)) + \delta$.
- **Thin quadrilaterals, diameter vs. radius, and stability of approximate centers**:
  the $2\delta$-slimness of geodesic quadrilaterals, the sharp radius-diameter sandwich
  $\mathrm{diam}(Y) / 2 \le r(Y) \le \mathrm{diam}(Y) / 2 + \delta$ for nonempty bounded sets
  (realized within $\delta$ by the midpoint of any diameter-attaining segment), stability
  $d(c, m) \le \varepsilon + 2\delta$ between an $\varepsilon$-center and a diameter midpoint,
  $(4\delta + 2\varepsilon)$-closeness of any two $\varepsilon$-centers, $3\delta$-closeness of
  diameter midpoints, and the two-sided basepoint-to-center distance estimate
  $R - r(Y) - \varepsilon \le d(o, c) \le R - r(Y) + 4\delta + \varepsilon$.
- **Equivariant center selection**:
  an isometric group action with minimal displacement strictly greater than $3\delta$ on a tripod
  $\delta$-thin geodesic space acts freely on nonempty finite subsets and therefore admits a
  $G$-equivariant $\varepsilon$-center selector for every $\varepsilon > 0$.
- **Diameter of intersections of two closed balls**:
  in a tripod $\delta$-thin geodesic space, any two points $a, b \in \overline{B}(c_1, r_1) \cap
  \overline{B}(c_2, r_2)$ satisfy $d(a, b) \le r_1 + r_2 - d(c_1, c_2) + 2\delta$, yielding the
  sharp diameter bound on the intersection of two closed balls.
- **Iterated Gromov product chain inequality**:
  in any Gromov $\delta$-hyperbolic pseudometric space, any chain $x_0, \dots, x_m$ with
  $m \le 2^k$ satisfies
  $(x_0 \mid x_m)_o \ge \min_{i < m} (x_i \mid x_{i+1})_o - k\delta$.
- **Non-vacuity and separation witnesses on $\mathbb{R}$**:
  explicit values of `Metric.minBallRadius`, positive and negative `Metric.IsApproxCenter`
  witnesses on $[0, 2]$, and sharp saturation of the ball-intersection bound.

## Main declarations

- `Metric.minBallRadius`, `Metric.minBallRadius_def`, `Metric.minBallRadius_nonneg`,
  `Metric.minBallRadius_le_of_subset_closedBall`, `Metric.minBallRadius_mono`,
  `Metric.minBallRadius_empty`, `Metric.minBallRadius_singleton`,
  `Metric.half_diam_le_minBallRadius`, `Metric.minBallRadius_isometryEquiv_image`,
  `Metric.minBallRadius_smul`:
  covering radius of a subset in a pseudometric space.
- `Metric.IsApproxCenter`, `Metric.isApproxCenter_def`, `Metric.isApproxCenter_iff`,
  `Metric.IsApproxCenter.nonneg`, `Metric.IsApproxCenter.mono`,
  `Metric.IsApproxCenter.dist_le`, `Metric.exists_isApproxCenter`,
  `Metric.IsApproxCenter.map_isometryEquiv`, `Metric.IsApproxCenter.smul`,
  `Metric.IsApproxCenter.le_dist_basepoint`, `Metric.IsApproxCenter.le_gromovProduct`:
  $\varepsilon$-centers of subsets and their triangle-inequality Gromov product estimate.
- `Metric.IsThinHyperbolic.dist_add_dist_source_le`,
  `Metric.IsThinHyperbolic.dist_add_dist_target_le`,
  `Metric.IsThinHyperbolic.dist_le_max_sub_of_geodesicSegment`,
  `Metric.IsThinHyperbolic.dist_midpoint_le`,
  `Metric.IsThinHyperbolic.thin_quadrilateral`:
  tripod $\delta$-thin converse triangle inequalities, geodesic segment distance bound, and
  $2\delta$-slim quadrilaterals.
- `Metric.IsThinHyperbolic.subset_closedBall_midpoint`,
  `Metric.IsThinHyperbolic.minBallRadius_le_half_diam_add`,
  `Metric.IsThinHyperbolic.dist_approxCenter_midpoint_le`,
  `Metric.IsThinHyperbolic.dist_approxCenter_le`,
  `Metric.IsThinHyperbolic.dist_midpoints_le`,
  `Metric.IsThinHyperbolic.dist_basepoint_approxCenter_le`:
  diameter-vs-radius sandwich, stability of approximate centers and diameter midpoints, and
  basepoint-to-center distance upper bound.
- `Metric.IsThinHyperbolic.eq_one_of_smul_eq`,
  `Metric.IsThinHyperbolic.exists_equivariant_isApproxCenter`:
  freeness of large-displacement isometric actions on nonempty finite subsets and equivariant
  $\varepsilon$-center selection.
- `Metric.IsThinHyperbolic.dist_le_of_mem_closedBall_inter`,
  `Metric.IsThinHyperbolic.diam_closedBall_inter_le`:
  sharp upper bound on the diameter of the intersection of two closed balls.
- `Metric.IsDeltaHyperbolic.gromovProduct_chain_pow_two`,
  `Metric.IsDeltaHyperbolic.gromovProduct_chain_le`:
  iterated Gromov product chain inequalities for $2^k + 1$ points and for arbitrary chains of
  length at most $2^k$.
- `Metric.minBallRadius_Icc_zero_two`, `Metric.isApproxCenter_one_Icc_zero_two`,
  `Metric.not_isApproxCenter_zero_Icc_zero_two`,
  `Metric.diam_closedBall_inter_real_witness`:
  concrete non-vacuity and separation witnesses on $\mathbb{R}$.

## References

* Shih-Yu Chang, *Geometric Approach For Majorizing Measures*, arXiv:2208.03398 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

open TauCeti Set
open scoped Pointwise

/-! ### Covering Radius and Approximate Centers -/

section MinBallRadius

variable {X : Type*} [PseudoMetricSpace X]

/-- The covering radius (infimum ball radius) of a subset $Y \subseteq X$:
$r(Y) = \inf \{ r \ge 0 \mid \exists c \in X,\; Y \subseteq \overline{B}(c, r) \}$. -/
noncomputable def minBallRadius (Y : Set X) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c : X, Y ⊆ closedBall c r}

/-- Explicit equational unfolding of `Metric.minBallRadius`. -/
lemma minBallRadius_def (Y : Set X) :
    minBallRadius Y = sInf {r : ℝ | 0 ≤ r ∧ ∃ c : X, Y ⊆ closedBall c r} :=
  rfl

/-- The covering radius `Metric.minBallRadius Y` is always nonnegative. -/
theorem minBallRadius_nonneg (Y : Set X) : 0 ≤ minBallRadius Y :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- If $Y \subseteq \overline{B}(c, r)$ with $r \ge 0$, then `minBallRadius Y ≤ r`. -/
theorem minBallRadius_le_of_subset_closedBall {Y : Set X} {c : X} {r : ℝ}
    (hr : 0 ≤ r) (hY : Y ⊆ closedBall c r) :
    minBallRadius Y ≤ r := by
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr, c, hY⟩

/-- Monotonicity of `Metric.minBallRadius` for bounded supersets. -/
theorem minBallRadius_mono {Y₁ Y₂ : Set X} (hsub : Y₁ ⊆ Y₂)
    (hY₂ : Bornology.IsBounded Y₂) [Nonempty X] :
    minBallRadius Y₁ ≤ minBallRadius Y₂ := by
  obtain ⟨c₀⟩ := ‹Nonempty X›
  obtain ⟨R, hR⟩ := hY₂.subset_closedBall c₀
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ c : X, Y₂ ⊆ closedBall c r}.Nonempty :=
    ⟨max R 0, le_max_right R 0, c₀, hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩
  refine le_csInf hne fun r ⟨hr, c, hc⟩ ↦
    minBallRadius_le_of_subset_closedBall hr (hsub.trans hc)

/-- The empty subset of a nonempty pseudometric space has covering radius $0$. -/
@[simp, grind =]
theorem minBallRadius_empty [Nonempty X] : minBallRadius (∅ : Set X) = 0 := by
  obtain ⟨c⟩ := ‹Nonempty X›
  exact le_antisymm (minBallRadius_le_of_subset_closedBall (c := c) le_rfl (empty_subset _))
    (minBallRadius_nonneg _)

/-- Every singleton $\{x\}$ has covering radius $0$. -/
@[simp, grind =]
theorem minBallRadius_singleton (x : X) : minBallRadius ({x} : Set X) = 0 := by
  refine le_antisymm ?_ (minBallRadius_nonneg _)
  exact minBallRadius_le_of_subset_closedBall le_rfl
    (singleton_subset_iff.mpr (mem_closedBall_self le_rfl))

/-- Universal lower bound: for any nonempty bounded subset $Y \subseteq X$,
$\mathrm{diam}(Y) / 2 \le \mathrm{minBallRadius}(Y)$. -/
theorem half_diam_le_minBallRadius {Y : Set X} (hYne : Y.Nonempty)
    (hYbdd : Bornology.IsBounded Y) :
    diam Y / 2 ≤ minBallRadius Y := by
  obtain ⟨x₀, _⟩ := hYne
  obtain ⟨R, hR⟩ := hYbdd.subset_closedBall x₀
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ c : X, Y ⊆ closedBall c r}.Nonempty :=
    ⟨max R 0, le_max_right R 0, x₀, hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩
  refine le_csInf hne fun r ⟨hr, c, hc⟩ ↦ ?_
  have hdiam : diam Y ≤ 2 * r := diam_le_of_subset_closedBall hr hc
  linarith

/-- Covering radius is invariant under surjective isometries (`IsometryEquiv`). -/
theorem minBallRadius_isometryEquiv_image {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (s : Set X) :
    minBallRadius (e '' s) = minBallRadius s := by
  rw [minBallRadius_def, minBallRadius_def]
  congr 1
  ext r
  constructor
  · rintro ⟨hr, c, hc⟩
    refine ⟨hr, e.symm c, fun x hx ↦ ?_⟩
    have hmem : e x ∈ closedBall c r := hc ⟨x, hx, rfl⟩
    rw [mem_closedBall] at hmem ⊢
    rw [← e.isometry.dist_eq x (e.symm c), e.apply_symm_apply]
    exact hmem
  · rintro ⟨hr, c, hc⟩
    refine ⟨hr, e c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hmem : x ∈ closedBall c r := hc hx
    rw [mem_closedBall] at hmem ⊢
    simpa only [e.isometry.dist_eq] using hmem

/-- Covering radius is invariant under isometric group actions. -/
theorem minBallRadius_smul {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (g : G) (s : Set X) :
    minBallRadius (g • s) = minBallRadius s := by
  change minBallRadius ((fun a ↦ g • a) '' s) = minBallRadius s
  simpa only [IsometryEquiv.constSMul_apply] using
    minBallRadius_isometryEquiv_image (IsometryEquiv.constSMul (X := X) g) s

/-- A point $c \in X$ is an *$\varepsilon$-center* of $Y \subseteq X$ if $\varepsilon \ge 0$ and
$Y \subseteq \overline{B}(c, \mathrm{minBallRadius}(Y) + \varepsilon)$. -/
def IsApproxCenter (Y : Set X) (c : X) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ Y ⊆ closedBall c (minBallRadius Y + ε)

/-- Explicit equational unfolding of `Metric.IsApproxCenter`. -/
lemma isApproxCenter_def (Y : Set X) (c : X) (ε : ℝ) :
    IsApproxCenter Y c ε = (0 ≤ ε ∧ Y ⊆ closedBall c (minBallRadius Y + ε)) :=
  rfl

/-- Logical characterization of `Metric.IsApproxCenter`. -/
@[simp, grind =]
lemma isApproxCenter_iff {Y : Set X} {c : X} {ε : ℝ} :
    IsApproxCenter Y c ε ↔ 0 ≤ ε ∧ Y ⊆ closedBall c (minBallRadius Y + ε) :=
  Iff.rfl

/-- The tolerance $\varepsilon$ of an $\varepsilon$-center is nonnegative. -/
lemma IsApproxCenter.nonneg {Y : Set X} {c : X} {ε : ℝ} (h : IsApproxCenter Y c ε) : 0 ≤ ε :=
  h.1

/-- Monotonicity of `Metric.IsApproxCenter` in the tolerance $\varepsilon$. -/
lemma IsApproxCenter.mono {Y : Set X} {c : X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : IsApproxCenter Y c ε₁) : IsApproxCenter Y c ε₂ :=
  ⟨h.1.trans hε, h.2.trans (closedBall_subset_closedBall (by linarith))⟩

/-- Every point $p \in Y$ lies within distance $\mathrm{minBallRadius}(Y) + \varepsilon$ of an
$\varepsilon$-center $c$ of $Y$. -/
lemma IsApproxCenter.dist_le {Y : Set X} {c : X} {ε : ℝ} (h : IsApproxCenter Y c ε)
    {p : X} (hp : p ∈ Y) :
    dist p c ≤ minBallRadius Y + ε :=
  mem_closedBall.mp (h.2 hp)

/-- Existence of $\varepsilon$-centers: for every bounded subset $Y \subseteq X$ of a nonempty
pseudometric space and every $\varepsilon > 0$, there exists an $\varepsilon$-center of $Y$. -/
theorem exists_isApproxCenter [Nonempty X] {Y : Set X} (hYbdd : Bornology.IsBounded Y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : X, IsApproxCenter Y c ε := by
  obtain ⟨c₀⟩ := ‹Nonempty X›
  obtain ⟨R, hR⟩ := hYbdd.subset_closedBall c₀
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ c : X, Y ⊆ closedBall c r}.Nonempty :=
    ⟨max R 0, le_max_right R 0, c₀, hR.trans (closedBall_subset_closedBall (le_max_left R 0))⟩
  have hlt : minBallRadius Y < minBallRadius Y + ε := by linarith
  obtain ⟨r, ⟨_, c, hc⟩, hrlt⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨c, hε.le, hc.trans (closedBall_subset_closedBall hrlt.le)⟩

/-- Surjective isometries preserve $\varepsilon$-centers. -/
theorem IsApproxCenter.map_isometryEquiv {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) {s : Set X} {c : X} {ε : ℝ} (h : IsApproxCenter s c ε) :
    IsApproxCenter (e '' s) (e c) ε := by
  refine ⟨h.1, ?_⟩
  rw [minBallRadius_isometryEquiv_image]
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, e.isometry.dist_eq]
  exact h.dist_le hx

/-- Isometric group actions preserve $\varepsilon$-centers. -/
theorem IsApproxCenter.smul {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (g : G) {s : Set X} {c : X} {ε : ℝ} (h : IsApproxCenter s c ε) :
    IsApproxCenter (g • s) (g • c) ε := by
  change IsApproxCenter ((fun a ↦ g • a) '' s) (g • c) ε
  simpa only [IsometryEquiv.constSMul_apply] using
    h.map_isometryEquiv (IsometryEquiv.constSMul (X := X) g)

/-- Triangle-inequality lower bound on the distance from a basepoint $o$ to an $\varepsilon$-center
$c$ of $Y$, given any upper bound $R \ge \sup_{q \in Y} d(o, q)$ attained up to a point $q \in Y$:
$d(o, q) - \mathrm{minBallRadius}(Y) - \varepsilon \le d(o, c)$. -/
theorem IsApproxCenter.le_dist_basepoint {Y : Set X} {c : X} {ε : ℝ}
    (hc : IsApproxCenter Y c ε) (o : X) {q : X} (hq : q ∈ Y) :
    dist o q - minBallRadius Y - ε ≤ dist o c := by
  have htri : dist o q ≤ dist o c + dist c q := dist_triangle o c q
  have hqc : dist c q ≤ minBallRadius Y + ε := by
    rw [dist_comm]
    exact hc.dist_le hq
  linarith

/-- Triangle-inequality Gromov product estimate for an $\varepsilon$-center $c$ of $Y$: if
$p, q \in Y$, then
$(d(o, q) + d(o, p)) / 2 - \mathrm{minBallRadius}(Y) - \varepsilon \le (p \mid c)_o \le d(o, c)$.
-/
theorem IsApproxCenter.le_gromovProduct {Y : Set X} {c : X} {ε : ℝ}
    (hc : IsApproxCenter Y c ε) (o : X) {p q : X} (hp : p ∈ Y) (hq : q ∈ Y) :
    (dist o q + dist o p) / 2 - minBallRadius Y - ε ≤ gromovProduct o p c ∧
      gromovProduct o p c ≤ dist o c := by
  refine ⟨?_, gromovProduct_le_dist_right o p c⟩
  have hoc : dist o q - minBallRadius Y - ε ≤ dist o c := hc.le_dist_basepoint o hq
  have hpc : dist p c ≤ minBallRadius Y + ε := hc.dist_le hp
  rw [gromovProduct_eq]
  linarith

end MinBallRadius

/-! ### Tripod Thin-Triangle Projections, Segment Distance Bounds, and Thin Quadrilaterals -/

section ThinProjections

variable {X : Type*} [PseudoMetricSpace X]

/-- Converse triangle inequality on the initial subsegment of a geodesic segment $\gamma$ from $a$
to $b$ in a tripod $\delta$-thin geodesic space: for every $x \in X$ and $t \in [0, 1]$ with
$d(a, \gamma(t)) \le (b \mid x)_a$, we have
$d(x, \gamma(t)) + d(\gamma(t), a) \le d(x, a) + \delta$. -/
theorem IsThinHyperbolic.dist_add_dist_source_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {a b x : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hle : dist a (γ t) ≤ gromovProduct a b x) :
    dist x (γ t) + dist (γ t) a ≤ dist x a + δ := by
  obtain ⟨γbx, hbx⟩ := IsGeodesicSpace.exists_isGeodesicSegment b x
  obtain ⟨γax, hax⟩ := IsGeodesicSpace.exists_isGeodesicSegment a x
  have hu : dist a (γ t) ∈ Icc 0 (dist a x) :=
    ⟨dist_nonneg, hle.trans (gromovProduct_le_dist_right a b x)⟩
  obtain ⟨s, hs, has, hsx⟩ := exists_mem_Icc_dist_source_eq hax hu
  have hthin := (hX.2 a b x γ γbx γax hγ hbx hax).2.1 t ht s hs has.symm hle
  have htri : dist x (γ t) ≤ dist x (γax s) + dist (γax s) (γ t) := dist_triangle x (γax s) (γ t)
  rw [dist_comm x (γax s), hsx, dist_comm (γax s) (γ t)] at htri
  rw [dist_comm x a, dist_comm (γ t) a]
  linarith

/-- Converse triangle inequality on the terminal subsegment of a geodesic segment $\gamma$ from $a$
to $b$ in a tripod $\delta$-thin geodesic space: for every $x \in X$ and $t \in [0, 1]$ with
$d(b, \gamma(t)) \le (a \mid x)_b$, we have
$d(x, \gamma(t)) + d(\gamma(t), b) \le d(x, b) + \delta$. -/
theorem IsThinHyperbolic.dist_add_dist_target_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {a b x : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hle : dist b (γ t) ≤ gromovProduct b a x) :
    dist x (γ t) + dist (γ t) b ≤ dist x b + δ := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  simpa only [sub_sub_cancel] using
    hX.dist_add_dist_source_le hγ.reverse ht' (by simpa only [sub_sub_cancel] using hle)

/-- Sharp uniform distance bound along any geodesic segment in a tripod $\delta$-thin geodesic
space: for every $t \in [0, 1]$ and $x \in X$,
$d(x, \gamma(t)) \le \max\bigl(d(x, a) - d(a, \gamma(t)),\, d(x, b) - d(\gamma(t), b)\bigr) +
\delta$. -/
theorem IsThinHyperbolic.dist_le_max_sub_of_geodesicSegment [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {a b x : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ a b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) ≤ max (dist x a - dist a (γ t)) (dist x b - dist (γ t) b) + δ := by
  have hsum : dist a (γ t) + dist (γ t) b = dist a b := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  have hgp : gromovProduct a b x + gromovProduct b a x = dist a b :=
    gromovProduct_add_gromovProduct₁₂ a b x
  rcases le_or_gt (dist a (γ t)) (gromovProduct a b x) with hle | hgt
  · have h1 := hX.dist_add_dist_source_le hγ ht hle
    rw [dist_comm (γ t) a] at h1
    linarith [le_max_left (dist x a - dist a (γ t)) (dist x b - dist (γ t) b)]
  · have hle2 : dist b (γ t) ≤ gromovProduct b a x := by
      rw [dist_comm b (γ t)]
      linarith
    have h2 := hX.dist_add_dist_target_le hγ ht hle2
    linarith [le_max_right (dist x a - dist a (γ t)) (dist x b - dist (γ t) b)]

/-- Sharp midpoint distance bound in a tripod $\delta$-thin geodesic space: for the midpoint
$m = \gamma(1 / 2)$ of a geodesic segment $\gamma$ from $a$ to $b$ and any $x \in X$,
$d(x, m) \le \max(d(x, a), d(x, b)) - d(a, b) / 2 + \delta$. -/
theorem IsThinHyperbolic.dist_midpoint_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {a b x : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ a b) :
    dist x (γ (1 / 2)) ≤ max (dist x a) (dist x b) - dist a b / 2 + δ := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbound := hX.dist_le_max_sub_of_geodesicSegment (x := x) hγ hhalf
  have h1 : dist a (γ (1 / 2)) = dist a b / 2 := by
    rw [hγ.dist_source_apply hhalf]
    ring
  have h2 : dist (γ (1 / 2)) b = dist a b / 2 := by
    rw [hγ.dist_apply_target hhalf]
    ring
  rw [h1, h2] at hbound
  have hmax : max (dist x a - dist a b / 2) (dist x b - dist a b / 2) =
      max (dist x a) (dist x b) - dist a b / 2 := by
    rcases le_total (dist x a) (dist x b) with hle | hle
    · rw [max_eq_right hle, max_eq_right (by linarith)]
    · rw [max_eq_left hle, max_eq_left (by linarith)]
  linarith

/-- Geodesic quadrilaterals in a tripod $\delta$-thin geodesic space are $2\delta$-slim: every point
on a side $\gamma_{ab}$ lies within distance $2\delta$ of the union of the remaining three sides
$\gamma_{bc} \cup \gamma_{cd} \cup \gamma_{da}$. -/
theorem IsThinHyperbolic.thin_quadrilateral [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {a b c d : X}
    {γab γbc γcd γda : ℝ → X}
    (hab : IsGeodesicSegment γab a b) (hbc : IsGeodesicSegment γbc b c)
    (hcd : IsGeodesicSegment γcd c d) (hda : IsGeodesicSegment γda d a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q ∈ γbc '' Icc 0 1 ∪ γcd '' Icc 0 1 ∪ γda '' Icc 0 1, dist (γab t) q ≤ 2 * δ := by
  obtain ⟨γac, hac⟩ := IsGeodesicSpace.exists_isGeodesicSegment a c
  have hslim1 := hX.isRipsHyperbolic.2 a b c γab γbc γac hab hbc hac
  obtain ⟨p, hp | hp, hdist1⟩ := hslim1.2.1 t ht
  · rcases hp with ⟨s, hs, rfl⟩
    have hslim2 :=
      hX.isRipsHyperbolic.2 a c d γac γcd (fun r ↦ γda (1 - r)) hac hcd hda.reverse
    obtain ⟨q, hq | hq, hdist2⟩ := hslim2.2.1 s hs
    · rcases hq with ⟨r, hr, rfl⟩
      have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩
      refine ⟨γda (1 - r), Or.inr ⟨1 - r, hr', rfl⟩, ?_⟩
      linarith [dist_triangle (γab t) (γac s) (γda (1 - r))]
    · refine ⟨q, Or.inl (Or.inr hq), ?_⟩
      linarith [dist_triangle (γab t) (γac s) q]
  · refine ⟨p, Or.inl (Or.inl hp), ?_⟩
    linarith [hX.nonneg]

end ThinProjections

/-! ### Diameter vs. Radius, Center Stability, and Equivariant Center Selection -/

section CentersAndStability

variable {X : Type*} [PseudoMetricSpace X]

/-- Every nonempty subset $Y \subseteq X$ contains a pair of points whose distance comes within any
prescribed positive margin $\eta > 0$ of $\mathrm{diam}(Y)$. -/
private lemma exists_pair_diam_sub_le {Y : Set X} (hYne : Y.Nonempty)
    {η : ℝ} (hη : 0 < η) :
    ∃ a ∈ Y, ∃ b ∈ Y, diam Y - η ≤ dist a b := by
  by_contra hnot
  push Not at hnot
  have hle : diam Y ≤ diam Y - η :=
    diam_le_of_forall_dist_le_of_nonempty hYne fun a ha b hb ↦ (hnot a ha b hb).le
  linarith

/-- If $a, b \in Y$ realize the diameter of a bounded subset $Y \subseteq X$ (i.e.
$d(a, b) = \mathrm{diam}(Y)$) and $\gamma$ is a geodesic segment from $a$ to $b$ in a tripod
$\delta$-thin geodesic space, then $Y \subseteq \overline{B}(\gamma(1/2), d(a, b) / 2 + \delta)$.
In particular, $\gamma(1/2)$ is a $\delta$-center of $Y$. -/
theorem IsThinHyperbolic.subset_closedBall_midpoint [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {Y : Set X} (hYbdd : Bornology.IsBounded Y)
    {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) (hdiam : dist a b = diam Y)
    {γ : ℝ → X} (hγ : IsGeodesicSegment γ a b) :
    Y ⊆ closedBall (γ (1 / 2)) (dist a b / 2 + δ) ∧
      IsApproxCenter Y (γ (1 / 2)) δ := by
  have hsub : Y ⊆ closedBall (γ (1 / 2)) (dist a b / 2 + δ) := by
    intro p hp
    rw [mem_closedBall]
    have hmid := hX.dist_midpoint_le hγ (x := p)
    have hpa : dist p a ≤ dist a b := hdiam ▸ dist_le_diam_of_mem hYbdd hp ha
    have hpb : dist p b ≤ dist a b := hdiam ▸ dist_le_diam_of_mem hYbdd hp hb
    have hmax : max (dist p a) (dist p b) ≤ dist a b := max_le hpa hpb
    linarith
  refine ⟨hsub, hX.nonneg, ?_⟩
  have hhalf : dist a b / 2 ≤ minBallRadius Y := by
    rw [hdiam]
    exact half_diam_le_minBallRadius ⟨a, ha⟩ hYbdd
  exact hsub.trans (closedBall_subset_closedBall (by linarith))

/-- Sharp radius-vs-diameter upper bound in any tripod $\delta$-thin geodesic space: for every
nonempty bounded subset $Y \subseteq X$,
$\mathrm{minBallRadius}(Y) \le \mathrm{diam}(Y) / 2 + \delta$. -/
theorem IsThinHyperbolic.minBallRadius_le_half_diam_add [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {Y : Set X} (hYne : Y.Nonempty)
    (hYbdd : Bornology.IsBounded Y) :
    minBallRadius Y ≤ diam Y / 2 + δ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := exists_pair_diam_sub_le hYne (by linarith : 0 < 2 * ε)
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  have hr_nonneg : 0 ≤ diam Y / 2 + δ + ε := by linarith [diam_nonneg (s := Y), hX.nonneg]
  refine minBallRadius_le_of_subset_closedBall (c := γ (1 / 2)) hr_nonneg fun p hp ↦ ?_
  rw [mem_closedBall]
  have hmid := hX.dist_midpoint_le hγ (x := p)
  have hpa : dist p a ≤ diam Y := dist_le_diam_of_mem hYbdd hp ha
  have hpb : dist p b ≤ diam Y := dist_le_diam_of_mem hYbdd hp hb
  have hmax : max (dist p a) (dist p b) ≤ diam Y := max_le hpa hpb
  linarith

/-- Center vs. midpoint stability: if $a, b \in Y$ realize the diameter of a bounded subset
$Y \subseteq X$, $\gamma$ is a geodesic segment from $a$ to $b$, and $c$ is an $\varepsilon$-center
of $Y$ in a tripod $\delta$-thin geodesic space, then
$d(c, \gamma(1 / 2)) \le \varepsilon + 2\delta$. -/
theorem IsThinHyperbolic.dist_approxCenter_midpoint_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {Y : Set X} (hYbdd : Bornology.IsBounded Y)
    {a b : X} (ha : a ∈ Y) (hb : b ∈ Y) (hdiam : dist a b = diam Y)
    {γ : ℝ → X} (hγ : IsGeodesicSegment γ a b)
    {c : X} {ε : ℝ} (hc : IsApproxCenter Y c ε) :
    dist c (γ (1 / 2)) ≤ ε + 2 * δ := by
  have hmid := hX.dist_midpoint_le hγ (x := c)
  have hca : dist c a ≤ minBallRadius Y + ε := by
    rw [dist_comm]
    exact hc.dist_le ha
  have hcb : dist c b ≤ minBallRadius Y + ε := by
    rw [dist_comm]
    exact hc.dist_le hb
  have hmax : max (dist c a) (dist c b) ≤ minBallRadius Y + ε := max_le hca hcb
  have hrad : minBallRadius Y ≤ diam Y / 2 + δ :=
    hX.minBallRadius_le_half_diam_add ⟨a, ha⟩ hYbdd
  linarith

/-- Stability of two approximate centers: in a tripod $\delta$-thin geodesic space, if $c_1$ is an
$\varepsilon_1$-center and $c_2$ is an $\varepsilon_2$-center of a nonempty bounded subset
$Y \subseteq X$, then $d(c_1, c_2) \le \varepsilon_1 + \varepsilon_2 + 4\delta$. -/
theorem IsThinHyperbolic.dist_approxCenter_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {Y : Set X} (hYne : Y.Nonempty)
    (hYbdd : Bornology.IsBounded Y) {c₁ c₂ : X} {ε₁ ε₂ : ℝ}
    (hc₁ : IsApproxCenter Y c₁ ε₁) (hc₂ : IsApproxCenter Y c₂ ε₂) :
    dist c₁ c₂ ≤ ε₁ + ε₂ + 4 * δ := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := exists_pair_diam_sub_le hYne hη
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  have hrad : minBallRadius Y ≤ diam Y / 2 + δ := hX.minBallRadius_le_half_diam_add hYne hYbdd
  have hm₁ : dist c₁ (γ (1 / 2)) ≤ ε₁ + 2 * δ + η / 2 := by
    have hmid := hX.dist_midpoint_le hγ (x := c₁)
    have hmax : max (dist c₁ a) (dist c₁ b) ≤ minBallRadius Y + ε₁ :=
      max_le (by rw [dist_comm]; exact hc₁.dist_le ha) (by rw [dist_comm]; exact hc₁.dist_le hb)
    linarith
  have hm₂ : dist c₂ (γ (1 / 2)) ≤ ε₂ + 2 * δ + η / 2 := by
    have hmid := hX.dist_midpoint_le hγ (x := c₂)
    have hmax : max (dist c₂ a) (dist c₂ b) ≤ minBallRadius Y + ε₂ :=
      max_le (by rw [dist_comm]; exact hc₂.dist_le ha) (by rw [dist_comm]; exact hc₂.dist_le hb)
    linarith
  linarith [dist_triangle_right c₁ c₂ (γ (1 / 2))]

/-- Midpoints of any two diameter-realizing geodesic segments of a bounded subset $Y \subseteq X$
in a tripod $\delta$-thin geodesic space lie within distance $3\delta$ of each other. -/
theorem IsThinHyperbolic.dist_midpoints_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {Y : Set X} (hYbdd : Bornology.IsBounded Y)
    {a₁ b₁ a₂ b₂ : X} (ha₁ : a₁ ∈ Y) (hb₁ : b₁ ∈ Y) (ha₂ : a₂ ∈ Y) (hb₂ : b₂ ∈ Y)
    (hd₁ : dist a₁ b₁ = diam Y) (hd₂ : dist a₂ b₂ = diam Y)
    {γ₁ γ₂ : ℝ → X} (hγ₁ : IsGeodesicSegment γ₁ a₁ b₁) (hγ₂ : IsGeodesicSegment γ₂ a₂ b₂) :
    dist (γ₁ (1 / 2)) (γ₂ (1 / 2)) ≤ 3 * δ := by
  have hc₁ : IsApproxCenter Y (γ₁ (1 / 2)) δ :=
    (hX.subset_closedBall_midpoint hYbdd ha₁ hb₁ hd₁ hγ₁).2
  have hdist := hX.dist_approxCenter_midpoint_le hYbdd ha₂ hb₂ hd₂ hγ₂ hc₁
  linarith

/-- Upper bound on the distance from a basepoint $o$ to an $\varepsilon$-center $c$ of a nonempty
bounded subset $Y \subseteq X$ in a tripod $\delta$-thin geodesic space: if $d(o, p) \le R$ for
all $p \in Y$, then
$d(o, c) \le R - \mathrm{minBallRadius}(Y) + 4\delta + \varepsilon$. -/
theorem IsThinHyperbolic.dist_basepoint_approxCenter_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {Y : Set X} (hYne : Y.Nonempty)
    (hYbdd : Bornology.IsBounded Y) {c : X} {ε : ℝ} (hc : IsApproxCenter Y c ε)
    (o : X) {R : ℝ} (hR : ∀ p ∈ Y, dist o p ≤ R) :
    dist o c ≤ R - minBallRadius Y + 4 * δ + ε := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := exists_pair_diam_sub_le hYne hη
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  have hrad : minBallRadius Y ≤ diam Y / 2 + δ := hX.minBallRadius_le_half_diam_add hYne hYbdd
  have hom : dist o (γ (1 / 2)) ≤ R - dist a b / 2 + δ := by
    have hmid := hX.dist_midpoint_le hγ (x := o)
    have hmax : max (dist o a) (dist o b) ≤ R := max_le (hR a ha) (hR b hb)
    linarith
  have hcm : dist c (γ (1 / 2)) ≤ ε + 2 * δ + η / 2 := by
    have hmid := hX.dist_midpoint_le hγ (x := c)
    have hmax : max (dist c a) (dist c b) ≤ minBallRadius Y + ε :=
      max_le (by rw [dist_comm]; exact hc.dist_le ha) (by rw [dist_comm]; exact hc.dist_le hb)
    linarith
  have htri : dist o c ≤ dist o (γ (1 / 2)) + dist c (γ (1 / 2)) :=
    dist_triangle_right o c (γ (1 / 2))
  linarith

/-- Any nonempty finite subset of a pseudometric space attains its diameter at some pair of points.
-/
private lemma exists_dist_eq_diam_of_finite {Y : Set X} (hYne : Y.Nonempty) (hYfin : Y.Finite) :
    ∃ a ∈ Y, ∃ b ∈ Y, dist a b = diam Y := by
  classical
  let s : Finset X := hYfin.toFinset
  have hs_ne : (s ×ˢ s).Nonempty := by
    obtain ⟨x, hx⟩ := hYne
    exact ⟨(x, x), Finset.mem_product.mpr ⟨hYfin.mem_toFinset.mpr hx, hYfin.mem_toFinset.mpr hx⟩⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image (s ×ˢ s) (fun p ↦ dist p.1 p.2) hs_ne
  have ha : a ∈ Y := hYfin.mem_toFinset.mp (Finset.mem_product.mp hab).1
  have hb : b ∈ Y := hYfin.mem_toFinset.mp (Finset.mem_product.mp hab).2
  refine ⟨a, ha, b, hb, le_antisymm (dist_le_diam_of_mem hYfin.isBounded ha hb) ?_⟩
  refine diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
  exact hmax (x, y) (Finset.mem_product.mpr ⟨hYfin.mem_toFinset.mpr hx, hYfin.mem_toFinset.mpr hy⟩)

/-- Freeness of large-displacement isometric group actions on nonempty finite subsets: if a group
$G$ acts isometrically on a tripod $\delta$-thin geodesic space $X$ with displacement strictly
greater than $3\delta$ (i.e. $3\delta < d(g \cdot x, x)$ for all $g \ne 1$ and $x \in X$), then
every nonempty finite subset $Y \subseteq X$ has trivial stabilizer in $G$. -/
theorem IsThinHyperbolic.eq_one_of_smul_eq [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (hdisp : ∀ g : G, g ≠ 1 → ∀ x : X, 3 * δ < dist (g • x) x)
    {Y : Set X} (hYne : Y.Nonempty) (hYfin : Y.Finite) {g : G} (hg : g • Y = Y) :
    g = 1 := by
  by_contra hne
  obtain ⟨a, ha, b, hb, hdiam⟩ := exists_dist_eq_diam_of_finite hYne hYfin
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment a b
  have hga : g • a ∈ Y := hg ▸ Set.smul_mem_smul_set ha
  have hgb : g • b ∈ Y := hg ▸ Set.smul_mem_smul_set hb
  have hgdiam : dist (g • a) (g • b) = diam Y := by rw [dist_smul, hdiam]
  have hgγ : IsGeodesicSegment (fun t ↦ g • γ t) (g • a) (g • b) :=
    hγ.comp_isometry (isometry_smul X g)
  have hclose : dist (g • γ (1 / 2)) (γ (1 / 2)) ≤ 3 * δ :=
    hX.dist_midpoints_le hYfin.isBounded hga hgb ha hb hgdiam hdiam hgγ hγ
  linarith [hdisp g hne (γ (1 / 2))]

/-- Equivariant selection of $\varepsilon$-centers for nonempty finite subsets: if a group $G$ acts
isometrically on a tripod $\delta$-thin geodesic space $X$ with displacement strictly greater than
$3\delta$, then for every $\varepsilon > 0$ there exists a map $c$ assigning an
$\varepsilon$-center $c(Y) \in X$ to each nonempty finite subset $Y \subseteq X$ equivariantly
($c(g \cdot Y) = g \cdot c(Y)$ for all $g \in G$). -/
theorem IsThinHyperbolic.exists_equivariant_isApproxCenter [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (hdisp : ∀ g : G, g ≠ 1 → ∀ x : X, 3 * δ < dist (g • x) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : {Y : Set X // Y.Nonempty ∧ Y.Finite} → X,
      (∀ Y, IsApproxCenter Y.val (c Y) ε) ∧
      (∀ (g : G) (Y : {Y : Set X // Y.Nonempty ∧ Y.Finite}),
        c ⟨g • Y.val, Y.property.1.image _, Y.property.2.image _⟩ = g • c Y) := by
  classical
  let T := {Y : Set X // Y.Nonempty ∧ Y.Finite}
  let _ : MulAction G T :=
    { smul := fun g Y ↦ ⟨g • Y.val, Y.property.1.image _, Y.property.2.image _⟩
      one_smul := fun Y ↦ Subtype.ext (one_smul G Y.val)
      mul_smul := fun g h Y ↦ Subtype.ext (mul_smul g h Y.val) }
  let orbSetoid : Setoid T := MulAction.orbitRel G T
  have hrep : ∀ Y : T, ∃ g : G, g • Quotient.out (⟦Y⟧ : Quotient orbSetoid) = Y := fun Y ↦ by
    have hrel : orbSetoid.r Y (Quotient.out (⟦Y⟧ : Quotient orbSetoid)) :=
      Quotient.exact (Quotient.out_eq (⟦Y⟧ : Quotient orbSetoid)).symm
    obtain ⟨g, hg⟩ := hrel
    exact ⟨g, hg⟩
  have huniq : ∀ {Y : T} {g₁ g₂ : G}, g₁ • Y = g₂ • Y → g₁ = g₂ := fun {Y g₁ g₂} h ↦ by
    have hinv : (g₁⁻¹ * g₂) • Y.val = Y.val := by
      have hval : g₂ • Y.val = g₁ • Y.val := (congrArg Subtype.val h).symm
      rw [mul_smul, hval, inv_smul_smul]
    exact eq_of_inv_mul_eq_one (hX.eq_one_of_smul_eq hdisp Y.property.1 Y.property.2 hinv)
  let repCenter : Quotient orbSetoid → X := fun q ↦
    let Y₀ := Quotient.out q
    have : Nonempty X := ⟨Y₀.property.1.some⟩
    (exists_isApproxCenter Y₀.property.2.isBounded hε).choose
  have hrepCenter : ∀ q : Quotient orbSetoid,
      IsApproxCenter (Quotient.out q).val (repCenter q) ε := fun q ↦ by
    dsimp only [repCenter]
    have : Nonempty X := ⟨(Quotient.out q).property.1.some⟩
    exact (exists_isApproxCenter (Quotient.out q).property.2.isBounded hε).choose_spec
  let c : T → X := fun Y ↦
    (hrep Y).choose • repCenter (⟦Y⟧ : Quotient orbSetoid)
  refine ⟨c, fun Y ↦ ?_, fun g Y ↦ ?_⟩
  · have hgY : (hrep Y).choose • (Quotient.out (⟦Y⟧ : Quotient orbSetoid)).val = Y.val :=
      congrArg Subtype.val (hrep Y).choose_spec
    have hc0 := (hrepCenter (⟦Y⟧ : Quotient orbSetoid)).smul (hrep Y).choose
    rwa [hgY] at hc0
  · let gY : T := g • Y
    have hq : (⟦gY⟧ : Quotient orbSetoid) = ⟦Y⟧ :=
      Quotient.sound ⟨g, rfl⟩
    have hg1 : (hrep gY).choose • Quotient.out (⟦Y⟧ : Quotient orbSetoid) = gY := by
      simpa only [hq] using (hrep gY).choose_spec
    have hg2 : (g * (hrep Y).choose) • Quotient.out (⟦Y⟧ : Quotient orbSetoid) = gY := by
      rw [mul_smul, (hrep Y).choose_spec]
    have hgeq : (hrep gY).choose = g * (hrep Y).choose := huniq (hg1.trans hg2.symm)
    have hrc : repCenter (⟦gY⟧ : Quotient orbSetoid) = repCenter (⟦Y⟧ : Quotient orbSetoid) :=
      congrArg repCenter hq
    change (hrep gY).choose • repCenter (⟦gY⟧ : Quotient orbSetoid) =
      g • ((hrep Y).choose • repCenter (⟦Y⟧ : Quotient orbSetoid))
    rw [hrc, hgeq, mul_smul]

end CentersAndStability

/-! ### Diameter of Intersection of Two Closed Balls -/

section TwoBalls

variable {X : Type*} [PseudoMetricSpace X]

/-- Sharp pairwise distance bound for two points in the intersection of two closed balls in a
tripod $\delta$-thin geodesic space: if $a, b \in \overline{B}(c_1, r_1) \cap
\overline{B}(c_2, r_2)$, then $d(a, b) \le r_1 + r_2 - d(c_1, c_2) + 2\delta$. -/
theorem IsThinHyperbolic.dist_le_of_mem_closedBall_inter [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {c₁ c₂ : X} {r₁ r₂ : ℝ}
    {a b : X} (ha₁ : a ∈ closedBall c₁ r₁) (ha₂ : a ∈ closedBall c₂ r₂)
    (hb₁ : b ∈ closedBall c₁ r₁) (hb₂ : b ∈ closedBall c₂ r₂) :
    dist a b ≤ r₁ + r₂ - dist c₁ c₂ + 2 * δ := by
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment c₁ c₂
  have hua : gromovProduct c₁ c₂ a ∈ Icc 0 (dist c₁ c₂) :=
    ⟨gromovProduct_nonneg c₁ c₂ a, gromovProduct_le_dist_left c₁ c₂ a⟩
  have hub : gromovProduct c₁ c₂ b ∈ Icc 0 (dist c₁ c₂) :=
    ⟨gromovProduct_nonneg c₁ c₂ b, gromovProduct_le_dist_left c₁ c₂ b⟩
  obtain ⟨ta, hta, hda_src, hda_tgt⟩ := exists_mem_Icc_dist_source_eq hγ hua
  obtain ⟨tb, htb, hdb_src, hdb_tgt⟩ := exists_mem_Icc_dist_source_eq hγ hub
  have hstep : ∀ {p q : X} {tp tq : ℝ},
      tp ∈ Icc (0 : ℝ) 1 → tq ∈ Icc (0 : ℝ) 1 →
      dist c₁ (γ tp) = gromovProduct c₁ c₂ p →
      dist c₁ (γ tq) = gromovProduct c₁ c₂ q →
      dist (γ tp) c₂ = dist c₁ c₂ - gromovProduct c₁ c₂ p →
      dist (γ tq) c₂ = dist c₁ c₂ - gromovProduct c₁ c₂ q →
      dist c₁ (γ tp) ≤ dist c₁ (γ tq) →
      p ∈ closedBall c₂ r₂ → q ∈ closedBall c₁ r₁ →
      dist p q ≤ r₁ + r₂ - dist c₁ c₂ + 2 * δ := by
    intro p q tp tq htp htq hp_src hq_src hp_tgt hq_tgt hle hp₂ hq₁
    have hp_gp₂ : dist c₂ (γ tp) = gromovProduct c₂ c₁ p := by
      have hsum := gromovProduct_add_gromovProduct₁₂ c₁ c₂ p
      rw [dist_comm c₂ (γ tp), hp_tgt]
      linarith
    have hq_in : dist q (γ tq) + dist (γ tq) c₁ ≤ dist q c₁ + δ :=
      hX.dist_add_dist_source_le hγ htq (hq_src ▸ le_rfl)
    have hp_in : dist p (γ tp) + dist (γ tp) c₂ ≤ dist p c₂ + δ :=
      hX.dist_add_dist_target_le hγ htp (hp_gp₂ ▸ le_rfl)
    have hseg : dist (γ tp) (γ tq) = dist c₁ (γ tq) - dist c₁ (γ tp) := by
      rw [dist_geodesicSegment_eq_abs_sub_source hγ htp htq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hle)]
    have htri : dist p q ≤ dist p (γ tp) + dist (γ tp) (γ tq) + dist (γ tq) q :=
      dist_triangle4 p (γ tp) (γ tq) q
    have hp_ball : dist p c₂ ≤ r₂ := mem_closedBall.mp hp₂
    have hq_ball : dist q c₁ ≤ r₁ := mem_closedBall.mp hq₁
    rw [dist_comm (γ tq) q] at htri
    rw [dist_comm (γ tq) c₁] at hq_in
    linarith
  rcases le_total (dist c₁ (γ ta)) (dist c₁ (γ tb)) with hle | hle
  · exact hstep hta htb hda_src hdb_src hda_tgt hdb_tgt hle ha₂ hb₁
  · rw [dist_comm a b]
    exact hstep htb hta hdb_src hda_src hdb_tgt hda_tgt hle hb₂ ha₁

/-- Sharp diameter upper bound for the intersection of two closed balls in a tripod $\delta$-thin
geodesic space: whenever $\overline{B}(c_1, r_1) \cap \overline{B}(c_2, r_2)$ is nonempty,
$\mathrm{diam}(\overline{B}(c_1, r_1) \cap \overline{B}(c_2, r_2)) \le
r_1 + r_2 - d(c_1, c_2) + 2\delta$. -/
theorem IsThinHyperbolic.diam_closedBall_inter_le [IsGeodesicSpace X] {δ : ℝ}
    (hX : IsThinHyperbolic X δ) {c₁ c₂ : X} {r₁ r₂ : ℝ}
    (hne : (closedBall c₁ r₁ ∩ closedBall c₂ r₂).Nonempty) :
    diam (closedBall c₁ r₁ ∩ closedBall c₂ r₂) ≤ r₁ + r₂ - dist c₁ c₂ + 2 * δ :=
  diam_le_of_forall_dist_le_of_nonempty hne fun _ ha _ hb ↦
    hX.dist_le_of_mem_closedBall_inter ha.1 ha.2 hb.1 hb.2

end TwoBalls

/-! ### Iterated Gromov Product Chain Inequalities -/

section GromovProductChain

variable {X : Type*} [PseudoMetricSpace X]

/-- Dyadic Gromov product chain inequality in a Gromov $\delta$-hyperbolic pseudometric space:
for any $k \in \mathbb{N}$ and any sequence $x : \mathbb{N} \to X$, if
$m \le (x_i \mid x_{i+1})_o$ for all $i < 2^k$, then
$m - k\delta \le (x_0 \mid x_{2^k})_o$. -/
theorem IsDeltaHyperbolic.gromovProduct_chain_pow_two {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) (o : X) :
    ∀ (k : ℕ) (x : ℕ → X) (m : ℝ),
      (∀ i < 2 ^ k, m ≤ gromovProduct o (x i) (x (i + 1))) →
      m - (k : ℝ) * δ ≤ gromovProduct o (x 0) (x (2 ^ k))
  | 0, x, m, hm => by
      simpa only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, zero_add] using hm 0 Nat.zero_lt_one
  | k + 1, x, m, hm => by
      have hleft : m - (k : ℝ) * δ ≤ gromovProduct o (x 0) (x (2 ^ k)) :=
        hX.gromovProduct_chain_pow_two o k x m fun i hi ↦
          hm i (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
      have hright : m - (k : ℝ) * δ ≤ gromovProduct o (x (2 ^ k)) (x (2 ^ k + 2 ^ k)) := by
        have hr := hX.gromovProduct_chain_pow_two o k (fun i ↦ x (2 ^ k + i)) m fun i hi ↦ by
          have hlt : 2 ^ k + i < 2 ^ (k + 1) := by rw [pow_succ, mul_two]; omega
          simpa only [Nat.add_assoc] using hm (2 ^ k + i) hlt
        simpa only [Nat.add_zero] using hr
      have hcomb := hX.gromovProduct_ge o (x 0) (x (2 ^ k)) (x (2 ^ (k + 1)))
      have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
      rw [← h2k] at hright
      have hmin : m - (k : ℝ) * δ ≤
          min (gromovProduct o (x 0) (x (2 ^ k)))
            (gromovProduct o (x (2 ^ k)) (x (2 ^ (k + 1)))) :=
        le_min hleft hright
      push_cast
      linarith

/-- General Gromov product chain inequality for any length $n$ with $1 \le n \le 2^k$: if
$m \le (x_i \mid x_{i+1})_o$ for all $i < n$, then
$m - k\delta \le (x_0 \mid x_n)_o$. -/
theorem IsDeltaHyperbolic.gromovProduct_chain_le {δ : ℝ}
    (hX : IsDeltaHyperbolic X δ) (o : X) {n k : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ 2 ^ k)
    (x : ℕ → X) {m : ℝ} (hm : ∀ i < n, m ≤ gromovProduct o (x i) (x (i + 1))) :
    m - (k : ℝ) * δ ≤ gromovProduct o (x 0) (x n) := by
  let y : ℕ → X := fun i ↦ if i ≤ n then x i else x n
  have hy0 : y 0 = x 0 := by simp [y]
  have hy2k : y (2 ^ k) = x n := by
    simp only [y]
    split_ifs with h
    · have : 2 ^ k = n := le_antisymm h hnk
      rw [this]
    · rfl
  have hlast : m ≤ dist o (x n) := by
    have hstep := hm (n - 1) (by omega)
    have hidx : n - 1 + 1 = n := by omega
    rw [hidx] at hstep
    exact hstep.trans (gromovProduct_le_dist_right o (x (n - 1)) (x n))
  have hy : ∀ i < 2 ^ k, m ≤ gromovProduct o (y i) (y (i + 1)) := by
    intro i _
    by_cases hlt : i < n
    · have h1 : y i = x i := ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      have h2 : y (i + 1) = x (i + 1) := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [h1, h2]
      exact hm i hlt
    · have hge : n ≤ i := Nat.le_of_not_lt hlt
      have h1 : y i = x n := by
        simp only [y]
        split_ifs with h
        · rw [le_antisymm h hge]
        · rfl
      have h2 : y (i + 1) = x n := ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h1, h2, gromovProduct_self]
      exact hlast
  simpa only [hy0, hy2k] using hX.gromovProduct_chain_pow_two o k y m hy

end GromovProductChain

/-! ### Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section Witnesses

/-- The covering radius of the interval $[0, 2] \subseteq \mathbb{R}$ equals $1$. -/
theorem minBallRadius_Icc_zero_two : minBallRadius (Icc (0 : ℝ) 2) = 1 := by
  refine le_antisymm ?_ ?_
  · refine minBallRadius_le_of_subset_closedBall (c := (1 : ℝ)) zero_le_one fun x hx ↦ ?_
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hdiam : (2 : ℝ) ≤ diam (Icc (0 : ℝ) 2) := by
      have h02 := dist_le_diam_of_mem (isBounded_Icc (0 : ℝ) 2)
        (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2))
        (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2))
      have hd02 : dist (0 : ℝ) 2 = 2 := by rw [Real.dist_eq]; norm_num
      linarith
    have hhalf := half_diam_le_minBallRadius
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) (isBounded_Icc (0 : ℝ) 2)
    linarith

/-- Non-vacuity witness: $1 \in \mathbb{R}$ is a $0$-center of $[0, 2] \subseteq \mathbb{R}$. -/
theorem isApproxCenter_one_Icc_zero_two : IsApproxCenter (Icc (0 : ℝ) 2) (1 : ℝ) 0 := by
  refine ⟨le_rfl, fun x hx ↦ ?_⟩
  rw [minBallRadius_Icc_zero_two, add_zero, mem_closedBall, Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Separation witness: $0 \in \mathbb{R}$ is not a $(1 / 2)$-center of
$[0, 2] \subseteq \mathbb{R}$. -/
theorem not_isApproxCenter_zero_Icc_zero_two :
    ¬ IsApproxCenter (Icc (0 : ℝ) 2) (0 : ℝ) (1 / 2) := by
  intro h
  have h2 := h.dist_le (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2))
  rw [minBallRadius_Icc_zero_two, Real.dist_eq] at h2
  norm_num at h2

/-- Sharpness witness for the intersection of two closed balls on the $0$-thin geodesic line
$\mathbb{R}$: $\mathrm{diam}(\overline{B}(0, 2) \cap \overline{B}(3, 2)) = 1 = 2 + 2 - |0 - 3| +
2 \cdot 0$. -/
theorem diam_closedBall_inter_real_witness :
    diam (closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2) = 1 := by
  have hne : (closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2).Nonempty := by
    refine ⟨1, ?_, ?_⟩ <;> (rw [mem_closedBall, Real.dist_eq]; norm_num)
  have hle : diam (closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2) ≤ 1 := by
    have h := isThinHyperbolic_real_zero.diam_closedBall_inter_le hne
    rw [Real.dist_eq] at h
    norm_num at h
    exact h
  have hge : 1 ≤ diam (closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2) := by
    have hbdd : Bornology.IsBounded (closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2) :=
      isBounded_closedBall.subset inter_subset_left
    have h1 : (1 : ℝ) ∈ closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2 := by
      refine ⟨?_, ?_⟩ <;> (rw [mem_closedBall, Real.dist_eq]; norm_num)
    have h2 : (2 : ℝ) ∈ closedBall (0 : ℝ) 2 ∩ closedBall (3 : ℝ) 2 := by
      refine ⟨?_, ?_⟩ <;> (rw [mem_closedBall, Real.dist_eq]; norm_num)
    have hd := dist_le_diam_of_mem hbdd h1 h2
    rw [Real.dist_eq] at hd
    norm_num at hd
    exact hd
  exact le_antisymm hle hge

end Witnesses

end Metric
