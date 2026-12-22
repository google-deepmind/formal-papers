module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Frontier

/-!
# Interior Measure Density, Frontier Distance, and Boundary Collar Volume

This module establishes the interior measure-theoretic geometry complementary to exterior measure
density for Euclidean Lipschitz domains:

1. **Frontier distance equality**: in any real normed space,
   every set $\Omega$ with nonempty complement satisfies `Metric.infDist x Ωᶜ =
   Metric.infDist x (frontier Ω)` for all $x \in \Omega$, while any nonempty proper subset of a
   preconnected space has nonempty frontier.
2. **Interior corkscrew balls and two-sided ball volume bounds
**: every Euclidean domain $\Omega \subseteq \mathbb{R}^n$
   with `HasLipschitzBoundary r₀ M Ω` contains an interior corkscrew ball of radius
   $\min(\tau, r_0) / (4(M + 2))$ inside $B_\tau(x) \cap \Omega$ for every $x \in \Omega$ and
   $\tau > 0$, yielding the uniform interior measure density bound $c \tau^n \le
   \mathcal{L}^n(B_\tau(x) \cap \Omega) \le C \tau^n$ on bounded Lipschitz domains.
3. **Linear boundary collar volume estimate**: every
   bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^n$ satisfies the linear collar measure
   bound $\mathcal{L}^n(\{x \in \Omega: \mathrm{dist}(x, \partial\Omega) < \tau\}) \le C \tau$
   for all $\tau \ge 0$, proved via a finite boundary chart cover and $K$-grid box decomposition.
4. **Witnesses and sharpness counterexamples**: a positive non-vacuous witness on the
   three-dimensional unit ball $B_1(0) \subseteq \mathbb{R}^3$ and negative sharpness witnesses on
   both unbounded and bounded unions of shrinking disjoint open balls in $\mathbb{R}^1$ showing
   that the uniform interior ball volume lower bound fails without uniform Lipschitz boundary
   regularity.

## Main declarations

* `MeasureTheory.frontier_nonempty_of_nonempty_compl`, `MeasureTheory.infDist_frontier_eq_compl`:
  nonemptiness of the topological frontier and equality of distances to $\Omega^{\mathrm{c}}$ and
  to $\partial\Omega$ from interior points.
* `MeasureTheory.exists_interiorCorkscrewBall_of_hasLipschitzBoundary`,
  `MeasureTheory.volumeReal_ball_inter_le`,
  `MeasureTheory.interiorBall_volumeReal_lower_of_hasLipschitzBoundary`,
  `MeasureTheory.exists_interiorBall_volumeReal_lower_of_hasLipschitzBoundary`,
  `MeasureTheory.IsBoundedLipschitzDomain.exists_interiorBall_volumeReal_bounds`:
  interior corkscrew balls and two-sided Ahlfors-type ball volume bounds.
* `MeasureTheory.IsBoundedLipschitzDomain.exists_collar_volumeReal_le`:
  linear $\tau$-collar volume bound for bounded Lipschitz domains.
* `MeasureTheory.exists_interiorBall_volumeReal_bounds_and_collar_unitBall3`,
  `MeasureTheory.shrinkingBallsUnion`,
  `MeasureTheory.not_exists_interiorBall_volumeReal_lower_shrinkingBallsUnion`,
  `MeasureTheory.not_hasLipschitzBoundary_shrinkingBallsUnion`,
  `MeasureTheory.boundedShrinkingBallsUnion`,
  `MeasureTheory.not_exists_interiorBall_volumeReal_lower_boundedShrinkingBallsUnion`,
  `MeasureTheory.not_hasLipschitzBoundary_boundedShrinkingBallsUnion`:
  positive 3D unit-ball witness and negative shrinking-ball counterexamples.

## References

* Matthew Thorpe, Bao Wang, *Robust Certification for Laplace Learning on Geometric Graphs*,
  arXiv:2104.10837 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Frontier Nonemptiness and Distance to the Complement -/

section FrontierDistance

/-- In a preconnected topological space, every nonempty set with nonempty complement has a nonempty
topological frontier. -/
theorem frontier_nonempty_of_nonempty_compl {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {Ω : Set E} (hΩ : Ω.Nonempty) (hcompl : Ωᶜ.Nonempty) : (frontier Ω).Nonempty := by
  refine nonempty_frontier_iff.2 ⟨hΩ, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := hcompl
  exact hy (h ▸ mem_univ y)

/-- For any subset $\Omega$ of a real normed space with nonempty complement and any point
$x \in \Omega$, the metric distance from $x$ to $\Omega^{\mathrm{c}}$ equals the metric
distance from $x$ to $\partial\Omega$. -/
theorem infDist_frontier_eq_compl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {x : E} (hx : x ∈ Ω) (hcompl : Ωᶜ.Nonempty) :
    Metric.infDist x Ωᶜ = Metric.infDist x (frontier Ω) := by
  have hfr : (frontier Ω).Nonempty := frontier_nonempty_of_nonempty_compl ⟨x, hx⟩ hcompl
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hfr).mpr fun y hy ↦ ?_
    have hyc : y ∈ closure Ωᶜ := by
      rw [frontier_eq_closure_inter_closure] at hy
      exact hy.2
    rw [← Metric.infDist_closure (x := x) (s := Ωᶜ)]
    exact Metric.infDist_le_dist_of_mem hyc
  · refine (Metric.le_infDist hcompl).mpr fun y hy ↦ ?_
    obtain ⟨z, hzs, hzf⟩ := (convex_segment x y).isPreconnected.inter_frontier_nonempty
      ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy⟩
    exact (Metric.infDist_le_dist_of_mem hzf).trans
      (Metric.mem_closedBall'.1 (segment_subset_closedBall_left x y hzs))

end FrontierDistance

/-! ### 2. Interior Corkscrew Balls and Ball Volume Bounds -/

section InteriorCorkscrew

private lemma abs_verticalCoord_le_norm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    |verticalCoord y| ≤ ‖y‖ := by
  by_cases hn : 0 < n
  · simpa [verticalCoord_apply_of_pos hn] using
      PiLp.norm_apply_le y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  · simp [verticalCoord_def, hn]

/-- Every Euclidean domain $\Omega \subseteq \mathbb{R}^n$ with uniform Lipschitz boundary
`HasLipschitzBoundary r₀ M Ω` admits an interior corkscrew ball of radius
$\min(\tau, r_0) / (4(M + 2))$ inside $B_\tau(x) \cap \Omega$ for every $x \in \Omega$ and
$\tau > 0$. -/
theorem exists_interiorCorkscrewBall_of_hasLipschitzBoundary {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hL : HasLipschitzBoundary r₀ M Ω)
    {τ : ℝ} (hτ : 0 < τ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ∃ w₀ : EuclideanSpace ℝ (Fin n),
      Metric.ball w₀ (min τ r₀ / (4 * (M + 2))) ⊆ Metric.ball x τ ∩ Ω := by
  obtain ⟨hn, hr₀, hM, _, hcharts⟩ := hasLipschitzBoundary_iff.mp hL
  let δ : ℝ := min τ r₀ / 2
  let r_in : ℝ := min τ r₀ / (4 * (M + 2))
  have hδ_pos : 0 < δ := half_pos (lt_min hτ hr₀)
  have hr_pos : 0 < r_in := div_pos (lt_min hτ hr₀) (by positivity)
  have hr_eq : r_in = δ / (2 * (M + 2)) := by dsimp only [r_in, δ]; field_simp; ring
  have hr_le_qtr : r_in ≤ δ / 4 := by
    rw [hr_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hδ_le_τ : δ ≤ τ := (half_le_self (lt_min hτ hr₀).le).trans (min_le_left _ _)
  have htwoδ_le_r₀ : 2 * δ ≤ r₀ := by dsimp only [δ]; linarith [min_le_right τ r₀]
  by_cases hball : Metric.ball x δ ⊆ Ω
  · refine ⟨x, fun w hw ↦ ⟨?_, hball ?_⟩⟩
    · exact Metric.ball_subset_ball (hr_le_qtr.trans (by linarith)) hw
    · exact Metric.ball_subset_ball (hr_le_qtr.trans (by linarith)) hw
  · obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.mp hball
    obtain ⟨z, hzs, hz_fr⟩ := (convex_segment x y).isPreconnected.inter_frontier_nonempty
      ⟨x, left_mem_segment ℝ x y, hx⟩ ⟨y, right_mem_segment ℝ x y, hy_not⟩
    have hxz : dist x z < δ :=
      (Metric.mem_closedBall'.1 (segment_subset_closedBall_left x y hzs)).trans_lt
        (Metric.mem_ball'.1 hy_ball)
    obtain ⟨C, hcent, _, hlip, hmatch⟩ := hcharts z hz_fr
    let y_c : EuclideanSpace ℝ (Fin n) := C.toCoord x
    let q : EuclideanSpace ℝ (Fin n) :=
      @euclideanSplitJoin n (tangentialCoord y_c) (verticalCoord y_c + δ / 2)
    let w₀ : EuclideanSpace ℝ (Fin n) := C.fromCoord q
    have hq_sub : q - y_c = @euclideanSplitJoin n 0 (δ / 2) := by
      have h1 : y_c = @euclideanSplitJoin n (tangentialCoord y_c) (verticalCoord y_c) :=
        (euclideanSplitJoin_tangentialCoord_verticalCoord y_c).symm
      ext i
      rw [PiLp.sub_apply]
      conv_lhs => rhs; rw [h1]
      simp only [q, euclideanSplitJoin_apply, PiLp.zero_apply]
      split_ifs <;> ring
    have hq_dist : ‖q - y_c‖ = δ / 2 := by
      have hsq : ‖q - y_c‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [hq_sub, norm_sq_euclideanSplitJoin hn]
        simp
      nlinarith [norm_nonneg (q - y_c), hδ_pos]
    have hx_cyl : y_c ∈ boundaryCylinder n r₀ M := by
      refine C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le ?_
      simpa [hcent, Metric.mem_ball'] using hxz.trans_le (by linarith)
    have hx_prof : C.profile (tangentialCoord y_c) < verticalCoord y_c := by
      have hym : y_c ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M := ⟨⟨x, hx, rfl⟩, hx_cyl⟩
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1] at hym
      exact hym.2
    refine ⟨w₀, fun w hw ↦ ?_⟩
    let y_w : EuclideanSpace ℝ (Fin n) := C.toCoord w
    have hywq : y_w - q = C.rotation (w - w₀) := by
      have hcw : C.toCoord w₀ = q := C.toCoord_fromCoord q
      dsimp only [y_w]
      rw [← hcw, C.toCoord_apply, C.toCoord_apply, ← map_sub]
      congr 1; abel
    have hywq_lt : ‖y_w - q‖ < r_in := by
      rw [hywq, C.rotation.norm_map, ← dist_eq_norm]
      exact Metric.mem_ball.mp hw
    have hw₀x : dist w₀ x = δ / 2 := by
      have hsub : C.rotation (w₀ - x) = q - y_c := by
        have h1 : q - y_c = C.toCoord w₀ - C.toCoord x := by simp [y_c, w₀]
        rw [h1, C.toCoord_apply, C.toCoord_apply, ← map_sub]
        congr 1; abel
      rw [dist_eq_norm, ← C.rotation.norm_map, hsub, hq_dist]
    have hwx : dist w x < δ := by
      calc dist w x ≤ dist w w₀ + dist w₀ x := dist_triangle w w₀ x
        _ < r_in + δ / 2 := by linarith [Metric.mem_ball.mp hw, hw₀x]
        _ < δ := by linarith
    have hw_ball : w ∈ Metric.ball x τ := Metric.mem_ball.mpr (hwx.trans_le hδ_le_τ)
    have hwz : dist w z < r₀ := by
      calc dist w z ≤ dist w x + dist x z := dist_triangle w x z
        _ < δ + δ := add_lt_add hwx hxz
        _ ≤ r₀ := by linarith
    have hyw_cyl : y_w ∈ boundaryCylinder n r₀ M :=
      C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le (by simpa [hcent] using hwz)
    have ht_diff : ‖tangentialCoord y_w - tangentialCoord y_c‖ < r_in := by
      have hsub : tangentialCoord y_w - tangentialCoord y_c = tangentialCoord (y_w - q) := by
        ext i; simp [q]
      rw [hsub]
      exact (norm_tangentialCoord_le _).trans_lt hywq_lt
    have hv_diff : |verticalCoord y_w - (verticalCoord y_c + δ / 2)| < r_in := by
      have hsub : verticalCoord y_w - (verticalCoord y_c + δ / 2) = verticalCoord (y_w - q) := by
        have hadd := verticalCoord_add (y_w - q) q
        rw [sub_add_cancel, verticalCoord_euclideanSplitJoin hn] at hadd
        linarith
      rw [hsub]
      exact (abs_verticalCoord_le_norm (y_w - q)).trans_lt hywq_lt
    have hp_diff : |C.profile (tangentialCoord y_w) - C.profile (tangentialCoord y_c)| ≤ M * r_in :=
      (hlip _ _).trans (mul_le_mul_of_nonneg_left ht_diff.le hM.le)
    have hid : (M + 1) * r_in < δ / 2 := by
      have h1 : (M + 1) * r_in = δ / 2 - r_in := by rw [hr_eq]; field_simp; ring
      linarith
    have hprof_lt : C.profile (tangentialCoord y_w) < verticalCoord y_w := by
      have h1 := (abs_lt.mp hv_diff).1
      have h2 := (abs_le.mp hp_diff).2
      linarith
    have hyw_om : y_w ∈ C.toCoord '' Ω ∩ boundaryCylinder n r₀ M := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
      exact ⟨hyw_cyl, hprof_lt⟩
    exact ⟨hw_ball, by simpa [y_w] using C.mem_image_toCoord.mp hyw_om.1⟩

/-- Upper ball-intersection Lebesgue volume bound
$\mathcal{L}^n(B_\tau(x) \cap s) \le \tau^n \mathcal{L}^n(B_1(0))$ for all $\tau \ge 0$. -/
theorem volumeReal_ball_inter_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {τ : ℝ} (hτ : 0 ≤ τ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (Metric.ball x τ ∩ s) ≤
      τ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp only [Metric.ball_zero, empty_inter, measureReal_empty]
    positivity
  · have hmono : volume.real (Metric.ball x τ ∩ s) ≤ volume.real (Metric.ball x τ) :=
      measureReal_mono Set.inter_subset_left measure_ball_lt_top.ne
    have hball : volume.real (Metric.ball x τ) =
        τ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.addHaar_real_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) x hτ_pos
    exact hmono.trans_eq hball

/-- Explicit scale-invariant interior ball measure lower bound under `HasLipschitzBoundary r₀ M Ω`
for all $0 < \tau \le 1$ and $x \in \Omega$. -/
theorem interiorBall_volumeReal_lower_of_hasLipschitzBoundary {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hL : HasLipschitzBoundary r₀ M Ω)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ((min 1 r₀ / (4 * (M + 2))) ^ n *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * τ ^ n ≤
      volume.real (Metric.ball x τ ∩ Ω) := by
  obtain ⟨_, hr₀, hM, _, _⟩ := hasLipschitzBoundary_iff.mp hL
  obtain ⟨w₀, hw₀⟩ := exists_interiorCorkscrewBall_of_hasLipschitzBoundary hL hτ0 hx
  let r₁ : ℝ := (min 1 r₀ / (4 * (M + 2))) * τ
  have hr₁_pos : 0 < r₁ := mul_pos (div_pos (lt_min one_pos hr₀) (by positivity)) hτ0
  have hmin_le : min 1 r₀ * τ ≤ min τ r₀ :=
    le_min (mul_le_of_le_one_left hτ0.le (min_le_left _ _))
      ((mul_le_of_le_one_right (lt_min one_pos hr₀).le hτ1).trans (min_le_right _ _))
  have hr₁_le : r₁ ≤ min τ r₀ / (4 * (M + 2)) := by
    dsimp only [r₁]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmin_le (by positivity)
  have hsub : Metric.ball w₀ r₁ ⊆ Metric.ball x τ ∩ Ω :=
    (Metric.ball_subset_ball hr₁_le).trans hw₀
  have hfin : volume (Metric.ball x τ ∩ Ω) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left measure_ball_lt_top.ne
  have hmono : volume.real (Metric.ball w₀ r₁) ≤ volume.real (Metric.ball x τ ∩ Ω) :=
    measureReal_mono hsub hfin
  have hball : volume.real (Metric.ball w₀ r₁) =
      r₁ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.addHaar_real_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) w₀ hr₁_pos
  rw [hball] at hmono
  have hpow : r₁ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ((min 1 r₀ / (4 * (M + 2))) ^ n *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) * τ ^ n := by
    dsimp only [r₁]; rw [mul_pow]; ring
  exact hpow ▸ hmono

/-- Under `HasLipschitzBoundary r₀ M Ω`, there exists $c > 0$ such that
$c \tau^n \le \mathcal{L}^n(B_\tau(x) \cap \Omega)$ for all $\tau \in (0, 1]$ and $x \in \Omega$. -/
theorem exists_interiorBall_volumeReal_lower_of_hasLipschitzBoundary {n : ℕ} {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hL : HasLipschitzBoundary r₀ M Ω) :
    ∃ c > 0, ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Ω,
      c * τ ^ n ≤ volume.real (Metric.ball x τ ∩ Ω) := by
  obtain ⟨_, hr₀, hM, _, _⟩ := hasLipschitzBoundary_iff.mp hL
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  refine ⟨(min 1 r₀ / (4 * (M + 2))) ^ n *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1), by positivity, ?_⟩
  intro τ ⟨hτ0, hτ1⟩ x hx
  exact interiorBall_volumeReal_lower_of_hasLipschitzBoundary hL hτ0 hτ1 hx

/-- Every `IsBoundedLipschitzDomain Ω` in $\mathbb{R}^n$ satisfies two-sided uniform ball volume
bounds $c \tau^n \le \mathcal{L}^n(B_\tau(x) \cap \Omega)$ for $\tau \in (0, 1]$, $x \in \Omega$
and $\mathcal{L}^n(B_\tau(x) \cap \Omega) \le C \tau^n$ for all $\tau \ge 0$, $x \in \mathbb{R}^n$.
-/
theorem IsBoundedLipschitzDomain.exists_interiorBall_volumeReal_bounds {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Ω, c * τ ^ n ≤ volume.real (Metric.ball x τ ∩ Ω)) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ x : EuclideanSpace ℝ (Fin n),
        volume.real (Metric.ball x τ ∩ Ω) ≤ C * τ ^ n) := by
  obtain ⟨_, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨c, hc_pos, hlow⟩ := exists_interiorBall_volumeReal_lower_of_hasLipschitzBoundary hL
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measureReal_ball_pos volume 0 one_pos
  exact ⟨c, volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1), hc_pos, hω, hlow,
    fun τ hτ x ↦ (volumeReal_ball_inter_le x hτ Ω).trans_eq (mul_comm _ _)⟩

end InteriorCorkscrew

/-! ### 3. Boundary Collar Volume Estimate -/

section CollarVolume

private lemma measurePreserving_toCoord {n : ℕ} (C : BoundaryGraphChart n) :
    MeasurePreserving C.toCoord (volume : Measure (EuclideanSpace ℝ (Fin n))) volume := by
  have hcomp : C.toCoord = C.rotation ∘ (· - C.center) := by
    ext x; simp [BoundaryGraphChart.toCoord_apply]
  rw [hcomp]
  exact (C.rotation.measurePreserving).comp (measurePreserving_sub_right volume C.center)

private lemma chart_collar_patch_volume_le {m : ℕ} {r₀ M τ : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hτ0 : 0 < τ) (C : BoundaryGraphChart (m + 1))
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin m), |C.profile a - C.profile b| ≤ M * ‖a - b‖) :
    ∃ U : Set (EuclideanSpace ℝ (Fin (m + 1))), MeasurableSet U ∧
      {x : EuclideanSpace ℝ (Fin (m + 1)) |
        x ∈ Metric.ball C.center r₀ ∧
        |verticalCoord (C.toCoord x) - C.profile (tangentialCoord (C.toCoord x))| ≤
          (1 + M) * τ} ⊆ U ∧
      volume U ≤ ENNReal.ofReal ((2 * r₀) ^ m * (2 * (1 + M + M * Real.sqrt (m + 1))) * τ) := by
  let K : ℕ := ⌈r₀ / τ⌉₊
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos hr₀ hτ0)
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let s : ℝ := r₀ / K
  have hs_pos : 0 < s := div_pos hr₀ hK_real_pos
  have hs_le : s ≤ τ := by
    dsimp only [s]
    rw [div_le_iff₀ hK_real_pos]
    calc r₀ = (r₀ / τ) * τ := (div_mul_cancel₀ r₀ hτ0.ne').symm
      _ ≤ (K : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hτ0.le
      _ = τ * (K : ℝ) := mul_comm _ _
  let H : ℝ := (1 + M + M * Real.sqrt (m + 1)) * τ
  have hH_nn : 0 ≤ H := by positivity
  let p : (Fin m → Fin (2 * K)) → EuclideanSpace ℝ (Fin m) :=
    fun α ↦ WithLp.toLp 2 fun j : Fin m ↦ -r₀ + (α j : ℝ) * s
  let lo : (Fin m → Fin (2 * K)) → Fin (m + 1) → ℝ := fun α i ↦
    if hi_lt : i.val < m then -r₀ + (α ⟨i.val, hi_lt⟩ : ℝ) * s else C.profile (p α) - H
  let hi : (Fin m → Fin (2 * K)) → Fin (m + 1) → ℝ := fun α i ↦
    if hi_lt : i.val < m then -r₀ + ((α ⟨i.val, hi_lt⟩ : ℝ) + 1) * s else C.profile (p α) + H
  let box : (Fin m → Fin (2 * K)) → Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    fun α ↦ @WithLp.ofLp 2 (Fin (m + 1) → ℝ) ⁻¹' Set.Icc (lo α) (hi α)
  let B : Set (EuclideanSpace ℝ (Fin (m + 1))) := ⋃ α, box α
  have hbox_meas : ∀ α, MeasurableSet (box α) := fun α ↦
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin (m + 1))).measurable
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hbox_meas
  refine ⟨C.toCoord ⁻¹' B, hB_meas.preimage (measurePreserving_toCoord C).measurable, ?_, ?_⟩
  · intro x ⟨hx_ball, hx_band⟩
    let y : EuclideanSpace ℝ (Fin (m + 1)) := C.toCoord x
    let ty : EuclideanSpace ℝ (Fin m) := tangentialCoord y
    have hy_norm : ‖y‖ < r₀ := by
      simpa [y, BoundaryGraphChart.toCoord_apply, C.rotation.norm_map, ← dist_eq_norm] using
        Metric.mem_ball.mp hx_ball
    have hyj_bd : ∀ j : Fin m, -r₀ ≤ ty j ∧ ty j < r₀ := fun j ↦ by
      have hle : |ty j| ≤ ‖y‖ := by
        simpa [ty, tangentialCoord_apply] using
          PiLp.norm_apply_le y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (m + 1) 1)⟩
      exact abs_lt.mp (hle.trans_lt hy_norm) |>.imp (fun h ↦ h.le) id
    have hnonneg : ∀ j : Fin m, 0 ≤ (ty j + r₀) / s := fun j ↦
      div_nonneg (by linarith [(hyj_bd j).1]) hs_pos.le
    have hk_lt : ∀ j : Fin m, ⌊(ty j + r₀) / s⌋₊ < 2 * K := fun j ↦ by
      rw [Nat.floor_lt (hnonneg j)]
      have hnum : ty j + r₀ < 2 * r₀ := by linarith [(hyj_bd j).2]
      have hdiv : (ty j + r₀) / s < (2 * r₀) / s := div_lt_div_of_pos_right hnum hs_pos
      have heq : (2 * r₀) / s = ((2 * K : ℕ) : ℝ) := by
        dsimp only [s]; push_cast; field_simp
      linarith
    let α : Fin m → Fin (2 * K) := fun j ↦ ⟨⌊(ty j + r₀) / s⌋₊, hk_lt j⟩
    have hdiff_coord : ∀ j : Fin m, |ty j - p α j| ≤ s := fun j ↦ by
      have hfl := Nat.floor_le (hnonneg j)
      have hlt := Nat.lt_floor_add_one ((ty j + r₀) / s)
      have hlo : (α j : ℝ) * s ≤ ty j + r₀ := (le_div_iff₀ hs_pos).mp hfl
      have hhi : ty j + r₀ < ((α j : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp hlt
      have hpj : p α j = -r₀ + (α j : ℝ) * s := rfl
      rw [hpj, abs_le]
      constructor <;> linarith
    have hnorm_diff : ‖ty - p α‖ ≤ Real.sqrt (m + 1) * τ := by
      have hsq : ‖ty - p α‖ ^ 2 ≤ (Real.sqrt (m + 1) * τ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : (∑ j : Fin m, ‖(ty - p α) j‖ ^ 2) ≤ ∑ _ : Fin m, s ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          exact (sq_le_sq₀ (abs_nonneg _) hs_pos.le).mpr (hdiff_coord j)
        have hs_sq : s ^ 2 ≤ τ ^ 2 := (sq_le_sq₀ hs_pos.le hτ0.le).mpr hs_le
        have hconst : (∑ _ : Fin m, s ^ 2) = (m : ℝ) * s ^ 2 := by simp
        have hrt : (Real.sqrt (m + 1) * τ) ^ 2 = ((m : ℝ) + 1) * τ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hm_le : (m : ℝ) * s ^ 2 ≤ ((m : ℝ) + 1) * τ ^ 2 := by
          calc (m : ℝ) * s ^ 2 ≤ (m : ℝ) * τ ^ 2 :=
                mul_le_mul_of_nonneg_left hs_sq (Nat.cast_nonneg m)
            _ ≤ ((m : ℝ) + 1) * τ ^ 2 := by nlinarith [sq_nonneg τ]
        linarith
      nlinarith [norm_nonneg (ty - p α), mul_nonneg (Real.sqrt_nonneg (m + 1)) hτ0.le]
    have hp_lip : |C.profile ty - C.profile (p α)| ≤ M * (Real.sqrt (m + 1) * τ) :=
      (hlip _ _).trans (mul_le_mul_of_nonneg_left hnorm_diff hM)
    have hband : |verticalCoord y - C.profile (p α)| ≤ H := by
      calc |verticalCoord y - C.profile (p α)|
          ≤ |verticalCoord y - C.profile ty| + |C.profile ty - C.profile (p α)| := abs_sub_le _ _ _
        _ ≤ (1 + M) * τ + M * (Real.sqrt (m + 1) * τ) := add_le_add hx_band hp_lip
        _ = H := by dsimp only [H]; ring
    refine mem_preimage.2 (mem_iUnion.2 ⟨α, mem_preimage.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩)
    · by_cases hi_lt : i.val < m
      · simp only [lo, hi_lt, ↓reduceDIte]
        let j : Fin m := ⟨i.val, hi_lt⟩
        have hlo : (α j : ℝ) * s ≤ ty j + r₀ := (le_div_iff₀ hs_pos).mp (Nat.floor_le (hnonneg j))
        have hyi : y i = ty j := by simp [ty, tangentialCoord_apply, j]
        rw [hyi]; linarith
      · simp only [lo, hi_lt, ↓reduceDIte]
        have hik : i = ⟨m, Nat.lt_succ_self m⟩ := by ext; simp; omega
        have hyi : y i = verticalCoord y := by
          rw [hik]; symm; exact verticalCoord_apply_of_pos (Nat.succ_pos m) y
        rw [hyi]; linarith [(abs_le.mp hband).1]
    · by_cases hi_lt : i.val < m
      · simp only [hi, hi_lt, ↓reduceDIte]
        let j : Fin m := ⟨i.val, hi_lt⟩
        have hlt := Nat.lt_floor_add_one ((ty j + r₀) / s)
        have hhi : ty j + r₀ < ((α j : ℝ) + 1) * s := (div_lt_iff₀ hs_pos).mp hlt
        have hyi : y i = ty j := by simp [ty, tangentialCoord_apply, j]
        rw [hyi]; linarith
      · simp only [hi, hi_lt, ↓reduceDIte]
        have hik : i = ⟨m, Nat.lt_succ_self m⟩ := by ext; simp; omega
        have hyi : y i = verticalCoord y := by
          rw [hik]; symm; exact verticalCoord_apply_of_pos (Nat.succ_pos m) y
        rw [hyi]; linarith [(abs_le.mp hband).2]
  · have hpre : volume (C.toCoord ⁻¹' B) = volume B :=
      (measurePreserving_toCoord C).measure_preimage hB_meas.nullMeasurableSet
    rw [hpre]
    have hbox_vol : ∀ α : Fin m → Fin (2 * K),
        volume (box α) = ENNReal.ofReal (s ^ m * (2 * H)) := fun α ↦ by
      have hmp := (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
        measurableSet_Icc.nullMeasurableSet (s := Set.Icc (lo α) (hi α))
      rw [show box α = (@WithLp.ofLp 2 (Fin (m + 1) → ℝ) ⁻¹' Set.Icc (lo α) (hi α)) from rfl, hmp,
        Real.volume_Icc_pi]
      have hprod : (∏ i : Fin (m + 1), ENNReal.ofReal (hi α i - lo α i)) =
          ENNReal.ofReal (s ^ m * (2 * H)) := by
        rw [Fin.prod_univ_castSucc]
        have hfront : ∀ j : Fin m, ENNReal.ofReal (hi α j.castSucc - lo α j.castSucc) =
            ENNReal.ofReal s := fun j ↦ by
          have hj : (j.castSucc : Fin (m + 1)).val < m := j.isLt
          simp only [hi, lo, hj, ↓reduceDIte]
          congr 1; ring
        have hlast : ENNReal.ofReal (hi α (Fin.last m) - lo α (Fin.last m)) =
            ENNReal.ofReal (2 * H) := by
          have hl : ¬ (Fin.last m : Fin (m + 1)).val < m := by simp
          simp only [hi, lo, hl, ↓reduceDIte]
          congr 1; ring
        simp only [hfront, hlast, Finset.prod_const, Finset.card_fin]
        rw [← ENNReal.ofReal_pow hs_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le m)]
      exact hprod
    have hsum_le : volume B ≤
        ∑ α : Fin m → Fin (2 * K), ENNReal.ofReal (s ^ m * (2 * H)) := by
      refine (measure_iUnion_fintype_le volume box).trans_eq ?_
      refine Finset.sum_congr rfl fun α _ ↦ hbox_vol α
    have hsum_eq : (∑ _ : Fin m → Fin (2 * K), ENNReal.ofReal (s ^ m * (2 * H))) =
        ENNReal.ofReal ((2 * r₀) ^ m * (2 * (1 + M + M * Real.sqrt (m + 1))) * τ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have hcard : (((2 * K) ^ m : ℕ) : ℝ) = (2 * (K : ℝ)) ^ m := by push_cast; ring
      have hKs : (2 * (K : ℝ)) ^ m * s ^ m = (2 * r₀) ^ m := by
        rw [← mul_pow]
        congr 1
        dsimp only [s]
        field_simp
      rw [hcard]
      calc (2 * (K : ℝ)) ^ m * (s ^ m * (2 * H))
          = ((2 * (K : ℝ)) ^ m * s ^ m) * (2 * H) := by ring
        _ = (2 * r₀) ^ m * (2 * H) := by rw [hKs]
        _ = (2 * r₀) ^ m * (2 * (1 + M + M * Real.sqrt (m + 1))) * τ := by
            dsimp only [H]; ring
    exact hsum_le.trans_eq hsum_eq

/-- Every `IsBoundedLipschitzDomain Ω` in $\mathbb{R}^n$ satisfies a linear boundary collar volume
bound $\mathcal{L}^n(\{x \in \Omega : \mathrm{dist}(x, \partial\Omega) < \tau\}) \le C \tau$ for
all $\tau \ge 0$. -/
theorem IsBoundedLipschitzDomain.exists_collar_volumeReal_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C > 0, ∀ τ : ℝ, 0 ≤ τ →
      volume.real {x ∈ Ω | Metric.infDist x (frontier Ω) < τ} ≤ C * τ := by
  obtain ⟨hbdd, r₀, M, hL⟩ := isBoundedLipschitzDomain_iff.mp hΩ
  obtain ⟨hn, hr₀, hM, _, hcharts⟩ := hasLipschitzBoundary_iff.mp hL
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  have hK : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : frontier Ω ↦ Metric.ball z.val (r₀ / 2))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos hr₀)⟩)
  choose C hC_cent _ hC_lip hC_match using fun z : frontier Ω ↦ hcharts z.val z.property
  let C_small : ℝ := (t.card : ℝ) * ((2 * r₀) ^ m * (2 * (1 + M + M * Real.sqrt (m + 1))))
  let C_large : ℝ := volume.real Ω / (r₀ / 4) + 1
  have hC_large_pos : 0 < C_large := by
    have hnn : 0 ≤ volume.real Ω := measureReal_nonneg
    dsimp only [C_large]; positivity
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_large_pos (le_max_right _ _), fun τ hτ ↦ ?_⟩
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hempty : {x ∈ Ω | Metric.infDist x (frontier Ω) < 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _
      exact not_lt_of_ge Metric.infDist_nonneg
    rw [hempty, measureReal_empty, mul_zero]
  by_cases hτ_large : r₀ / 4 ≤ τ
  · have hsub : {x ∈ Ω | Metric.infDist x (frontier Ω) < τ} ⊆ Ω := fun _ hx ↦ hx.1
    have hmono : volume.real {x ∈ Ω | Metric.infDist x (frontier Ω) < τ} ≤ volume.real Ω :=
      measureReal_mono hsub hbdd.measure_lt_top.ne
    have hvol_le : volume.real Ω ≤ C_large * τ := by
      have hr4 : 0 < r₀ / 4 := by positivity
      calc volume.real Ω = (volume.real Ω / (r₀ / 4)) * (r₀ / 4) := (div_mul_cancel₀ _ hr4.ne').symm
        _ ≤ (volume.real Ω / (r₀ / 4) + 1) * (r₀ / 4) := by nlinarith
        _ ≤ C_large * τ := mul_le_mul_of_nonneg_left hτ_large hC_large_pos.le
    exact hmono.trans (hvol_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ))
  push Not at hτ_large
  rcases eq_empty_or_nonempty Ω with rfl | ⟨x₀, hx₀⟩
  · have hempty : {x ∈ (∅ : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
        Metric.infDist x (frontier ∅) < τ} = ∅ := by ext x; simp
    rw [hempty, measureReal_empty]
    positivity
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hcompl : Ωᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin (m + 1))) (h ▸ hbdd)
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_nonempty_compl ⟨x₀, hx₀⟩ hcompl
  choose U _ hU_sub hU_vol using fun z : frontier Ω ↦
    chart_collar_patch_volume_le hr₀ hM.le hτ_pos (C z) (hC_lip z)
  have hcov : {x ∈ Ω | Metric.infDist x (frontier Ω) < τ} ⊆ ⋃ z ∈ t, U z := by
    intro x ⟨hx_om, hx_dist⟩
    obtain ⟨w, hw_fr, hxw⟩ := (Metric.infDist_lt_iff hfr_ne).mp hx_dist
    obtain ⟨z, hzt, hw_ball⟩ := mem_iUnion₂.mp (ht hw_fr)
    have hxz : dist x (C z).center < r₀ := by
      rw [hC_cent z]
      calc dist x z.val ≤ dist x w + dist w z.val := dist_triangle x w z.val
        _ < τ + r₀ / 2 := add_lt_add hxw (Metric.mem_ball.mp hw_ball)
        _ < r₀ := by linarith
    have hwz : dist w (C z).center < r₀ := by
      rw [hC_cent z]
      exact (Metric.mem_ball.mp hw_ball).trans (by linarith)
    have hwy : verticalCoord ((C z).toCoord w) =
        (C z).profile (tangentialCoord ((C z).toCoord w)) := by
      have hw_mem : w ∈ Metric.ball (C z).center r₀ ∩ frontier Ω := ⟨hwz, hw_fr⟩
      rw [(C z).inter_ball_frontier_eq (hC_match z) hr₀ hM.le] at hw_mem
      exact hw_mem.2
    have hxy_norm : ‖(C z).toCoord x - (C z).toCoord w‖ < τ := by
      have hrot : (C z).toCoord x - (C z).toCoord w = (C z).rotation (x - w) := by
        simp only [BoundaryGraphChart.toCoord_apply, ← map_sub, sub_sub_sub_cancel_right]
      rw [hrot, (C z).rotation.norm_map, ← dist_eq_norm]
      exact hxw
    have hv_diff : |verticalCoord ((C z).toCoord x) - verticalCoord ((C z).toCoord w)| < τ := by
      have hadd := verticalCoord_add ((C z).toCoord x - (C z).toCoord w) ((C z).toCoord w)
      rw [sub_add_cancel] at hadd
      have hsub : verticalCoord ((C z).toCoord x) - verticalCoord ((C z).toCoord w) =
          verticalCoord ((C z).toCoord x - (C z).toCoord w) := by linarith
      rw [hsub]
      exact (abs_verticalCoord_le_norm _).trans_lt hxy_norm
    have ht_diff : ‖tangentialCoord ((C z).toCoord x) - tangentialCoord ((C z).toCoord w)‖ < τ := by
      have hadd := tangentialCoord_add ((C z).toCoord x - (C z).toCoord w) ((C z).toCoord w)
      rw [sub_add_cancel] at hadd
      have hsub : tangentialCoord ((C z).toCoord x) - tangentialCoord ((C z).toCoord w) =
          tangentialCoord ((C z).toCoord x - (C z).toCoord w) := by
        rw [hadd]; abel
      rw [hsub]
      exact (norm_tangentialCoord_le _).trans_lt hxy_norm
    have hp_diff : |(C z).profile (tangentialCoord ((C z).toCoord x)) -
        (C z).profile (tangentialCoord ((C z).toCoord w))| ≤ M * τ :=
      (hC_lip z _ _).trans (mul_le_mul_of_nonneg_left ht_diff.le hM.le)
    have hband : |verticalCoord ((C z).toCoord x) -
        (C z).profile (tangentialCoord ((C z).toCoord x))| ≤ (1 + M) * τ := by
      calc |verticalCoord ((C z).toCoord x) -
            (C z).profile (tangentialCoord ((C z).toCoord x))|
          ≤ |verticalCoord ((C z).toCoord x) - verticalCoord ((C z).toCoord w)| +
              |verticalCoord ((C z).toCoord w) -
                (C z).profile (tangentialCoord ((C z).toCoord x))| := abs_sub_le _ _ _
        _ = |verticalCoord ((C z).toCoord x) - verticalCoord ((C z).toCoord w)| +
              |(C z).profile (tangentialCoord ((C z).toCoord w)) -
                (C z).profile (tangentialCoord ((C z).toCoord x))| := by rw [hwy]
        _ ≤ τ + M * τ := add_le_add hv_diff.le (by simpa [abs_sub_comm] using hp_diff)
        _ = (1 + M) * τ := by ring
    exact mem_iUnion₂.mpr ⟨z, hzt, hU_sub z ⟨hxz, hband⟩⟩
  have henn :
      volume {x ∈ Ω | Metric.infDist x (frontier Ω) < τ} ≤ ENNReal.ofReal (C_small * τ) := by
    calc volume {x ∈ Ω | Metric.infDist x (frontier Ω) < τ}
        ≤ volume (⋃ z ∈ t, U z) := measure_mono hcov
      _ ≤ ∑ z ∈ t, volume (U z) := measure_biUnion_finset_le t U
      _ ≤ ∑ _ ∈ t, ENNReal.ofReal ((2 * r₀) ^ m * (2 * (1 + M + M * Real.sqrt (m + 1))) * τ) :=
          Finset.sum_le_sum fun z _ ↦ hU_vol z
      _ = ENNReal.ofReal (C_small * τ) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          dsimp only [C_small]
          ring
  have hreal : volume.real {x ∈ Ω | Metric.infDist x (frontier Ω) < τ} ≤ C_small * τ := by
    have hC_small_nn : 0 ≤ C_small := by dsimp only [C_small]; positivity
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
    simpa [Measure.real, ENNReal.toReal_ofReal (mul_nonneg hC_small_nn hτ)] using hto
  exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)

end CollarVolume

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the three-dimensional unit ball $B_1(0) \subseteq \mathbb{R}^3$ is a
bounded Lipschitz domain satisfying the two-sided interior ball volume bounds, the linear boundary
collar volume estimate, and strictly positive collar volume at radius $\tau = 1 / 2$. -/
theorem exists_interiorBall_volumeReal_bounds_and_collar_unitBall3 :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    IsBoundedLipschitzDomain B ∧
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 3)) (frontier B) = 1 ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ B, c * τ ^ 3 ≤ volume.real (Metric.ball x τ ∩ B)) ∧
        (∀ τ : ℝ, 0 ≤ τ → ∀ x : EuclideanSpace ℝ (Fin 3),
          volume.real (Metric.ball x τ ∩ B) ≤ C * τ ^ 3)) ∧
      (∃ C_col > 0, ∀ τ : ℝ, 0 ≤ τ →
        volume.real {x ∈ B | Metric.infDist x (frontier B) < τ} ≤ C_col * τ) ∧
      0 < volume.real {x ∈ B | Metric.infDist x (frontier B) < 1 / 2} := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB : IsBoundedLipschitzDomain B := isBoundedLipschitzDomain_ball3 0 one_pos
  refine ⟨hB, ?_, hB.exists_interiorBall_volumeReal_bounds, hB.exists_collar_volumeReal_le, ?_⟩
  · have hfr : frontier B = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      frontier_ball 0 one_ne_zero
    rw [hfr]
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp [e₀]
    refine le_antisymm ?_ ((Metric.le_infDist ⟨e₀, he₀⟩).mpr fun y hy ↦ ?_)
    · calc Metric.infDist 0 (Metric.sphere 0 1) ≤ dist 0 e₀ := Metric.infDist_le_dist_of_mem he₀
        _ = 1 := by rw [dist_zero_left]; simpa [mem_sphere_zero_iff_norm] using he₀
    · rw [dist_zero_left, mem_sphere_zero_iff_norm.mp hy]
  · let p : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (3 / 4 : ℝ) else 0
    let e₀ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0
    have he₀ : e₀ ∈ frontier B := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [e₀]
    have hp_norm : ‖p‖ = 3 / 4 := by
      have hsq : ‖p‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [p]
      nlinarith [norm_nonneg p]
    have hpe₀ : dist p e₀ = 1 / 4 := by
      have hsub : p - e₀ = WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (-1 / 4 : ℝ) else 0 := by
        ext i; fin_cases i <;> simp [p, e₀]; norm_num
      have hsq : ‖p - e₀‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [hsub, EuclideanSpace.norm_sq_eq]
        simp; norm_num
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (p - e₀)]
    have hsub : Metric.ball p (1 / 8) ⊆ {x ∈ B | Metric.infDist x (frontier B) < 1 / 2} := by
      intro x hx
      have hxp : dist x p < 1 / 8 := Metric.mem_ball.mp hx
      have hxB : x ∈ B := by
        rw [mem_ball_zero_iff]
        calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
          _ ≤ dist x p + dist p 0 := dist_triangle x p 0
          _ < 1 / 8 + 3 / 4 := by rw [dist_zero_right, hp_norm]; linarith
          _ < 1 := by norm_num
      have hxd : Metric.infDist x (frontier B) < 1 / 2 := by
        calc Metric.infDist x (frontier B) ≤ dist x e₀ := Metric.infDist_le_dist_of_mem he₀
          _ ≤ dist x p + dist p e₀ := dist_triangle x p e₀
          _ < 1 / 8 + 1 / 4 := by linarith
          _ < 1 / 2 := by norm_num
      exact ⟨hxB, hxd⟩
    have hpos : 0 < volume.real (Metric.ball p (1 / 8)) :=
      Metric.measureReal_ball_pos volume p (by norm_num)
    have hfin : volume {x ∈ B | Metric.infDist x (frontier B) < 1 / 2} ≠ ⊤ :=
      measure_ne_top_of_subset (fun _ hx ↦ hx.1) measure_ball_lt_top.ne
    exact hpos.trans_le (measureReal_mono hsub hfin)

/-- Unbounded open union of shrinking disjoint balls
$\bigcup_{k \in \mathbb{N}} B_{1/(k+2)}(k) \subseteq \mathbb{R}^1$. -/
def shrinkingBallsUnion : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ k : ℕ, Metric.ball (WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ)) (1 / ((k : ℝ) + 2))

/-- Unfolding of `shrinkingBallsUnion`. -/
theorem shrinkingBallsUnion_def :
    shrinkingBallsUnion =
      ⋃ k : ℕ, Metric.ball (WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ)) (1 / ((k : ℝ) + 2)) := rfl

/-- `shrinkingBallsUnion` is an open subset of $\mathbb{R}^1$. -/
theorem isOpen_shrinkingBallsUnion : IsOpen shrinkingBallsUnion :=
  isOpen_iUnion fun _ ↦ isOpen_ball

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

/-- Sharpness witness: on the unbounded open union `shrinkingBallsUnion` of shrinking balls in
$\mathbb{R}^1$, the uniform interior ball volume lower bound fails for every $c > 0$. -/
theorem not_exists_interiorBall_volumeReal_lower_shrinkingBallsUnion :
    ¬ ∃ c > 0, ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ shrinkingBallsUnion,
      c * τ ^ 1 ≤ volume.real (Metric.ball x τ ∩ shrinkingBallsUnion) := by
  rintro ⟨c, hc_pos, hc⟩
  let ω₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * ω₁ / c)
  let c_k : ℕ → EuclideanSpace ℝ (Fin 1) := fun m ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (m : ℝ)
  have hck_mem : c_k k ∈ shrinkingBallsUnion := by
    refine mem_iUnion.mpr ⟨k, Metric.mem_ball_self ?_⟩
    positivity
  have hsub : Metric.ball (c_k k) (1 / 4) ∩ shrinkingBallsUnion ⊆
      Metric.ball (c_k k) (1 / ((k : ℝ) + 2)) := by
    intro x ⟨hx_ball, hx_om⟩
    rcases mem_iUnion.mp hx_om with ⟨m, hxm⟩
    by_cases hmk : m = k
    · rwa [hmk] at hxm
    · have hdist_cm : 1 ≤ dist (c_k k) (c_k m) := by
        rw [dist_eq_norm, norm_fin_one]
        have hdiff : (c_k k - c_k m) 0 = (k : ℝ) - m := rfl
        rw [hdiff]
        have hne : (k : ℤ) - m ≠ 0 := by omega
        have hge : (1 : ℤ) ≤ |(k : ℤ) - m| := Int.one_le_abs hne
        exact_mod_cast hge
      have hrm : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hx_dist1 : dist x (c_k k) < 1 / 4 := Metric.mem_ball.mp hx_ball
      have hx_dist2 : dist x (c_k m) < 1 / 2 := (Metric.mem_ball.mp hxm).trans_le hrm
      have htri := dist_triangle_left (c_k k) (c_k m) x
      rw [dist_comm x (c_k k)] at hx_dist1
      linarith [dist_triangle (c_k k) x (c_k m)]
  have hfin : volume (Metric.ball (c_k k) (1 / ((k : ℝ) + 2))) ≠ ⊤ := measure_ball_lt_top.ne
  have hle := hc (1 / 4) ⟨by norm_num, by norm_num⟩ (c_k k) hck_mem
  have hmono : volume.real (Metric.ball (c_k k) (1 / 4) ∩ shrinkingBallsUnion) ≤
      volume.real (Metric.ball (c_k k) (1 / ((k : ℝ) + 2))) := measureReal_mono hsub hfin
  have hball : volume.real (Metric.ball (c_k k) (1 / ((k : ℝ) + 2))) =
      (1 / ((k : ℝ) + 2)) * ω₁ := by
    have hr_pos : 0 < (1 / ((k : ℝ) + 2) : ℝ) := by positivity
    simpa [finrank_euclideanSpace_fin, ω₁, pow_one] using
      Measure.addHaar_real_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 1))) (c_k k) hr_pos
  have hk_gt : 4 * ω₁ < c * (k : ℝ) := by linarith [(div_lt_iff₀ hc_pos).mp hk]
  have hω₁_pos : 0 < ω₁ := Metric.measureReal_ball_pos volume 0 one_pos
  have hk_lt : (1 / ((k : ℝ) + 2)) * ω₁ < c * (1 / 4) ^ 1 := by
    rw [pow_one, one_div_mul_eq_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    nlinarith
  linarith

/-- Consequently, `shrinkingBallsUnion` does not admit a uniform Lipschitz boundary for any
parameters $r_0, M$. -/
theorem not_hasLipschitzBoundary_shrinkingBallsUnion (r₀ M : ℝ) :
    ¬ HasLipschitzBoundary r₀ M shrinkingBallsUnion := fun hL ↦
  not_exists_interiorBall_volumeReal_lower_shrinkingBallsUnion
    (exists_interiorBall_volumeReal_lower_of_hasLipschitzBoundary hL)

/-- Bounded open union of shrinking disjoint balls
$\bigcup_{k \in \mathbb{N}} B_{4^{-(k+2)}}(2^{-(k+1)}) \subseteq \mathbb{R}^1$. -/
def boundedShrinkingBallsUnion : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ k : ℕ, Metric.ball (WithLp.toLp 2 fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1)) ((4⁻¹ : ℝ) ^ (k + 2))

/-- Unfolding of `boundedShrinkingBallsUnion`. -/
theorem boundedShrinkingBallsUnion_def :
    boundedShrinkingBallsUnion =
      ⋃ k : ℕ, Metric.ball (WithLp.toLp 2 fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1))
        ((4⁻¹ : ℝ) ^ (k + 2)) := rfl

/-- `boundedShrinkingBallsUnion` is open and bounded in $\mathbb{R}^1$. -/
theorem isOpen_and_isBounded_boundedShrinkingBallsUnion :
    IsOpen boundedShrinkingBallsUnion ∧ Bornology.IsBounded boundedShrinkingBallsUnion := by
  refine ⟨isOpen_iUnion fun _ ↦ isOpen_ball, (isBounded_ball (x := 0) (r := 1)).subset ?_⟩
  intro x hx
  rcases mem_iUnion.mp hx with ⟨k, hxk⟩
  rw [mem_ball_zero_iff]
  have hck : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1))‖ = (2⁻¹ : ℝ) ^ (k + 1) := by
    rw [norm_fin_one]; simp [abs_of_nonneg]
  have h1 : (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    simpa [pow_one] using pow_le_pow_of_le_one (by positivity) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
      (by omega : 1 ≤ k + 1)
  have h2 : (4⁻¹ : ℝ) ^ (k + 2) ≤ 1 / 16 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num : (4⁻¹ : ℝ) ≤ 1)
      (by omega : 2 ≤ k + 2)).trans (by norm_num)
  have hdx : dist x (WithLp.toLp 2 fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1)) < (4⁻¹ : ℝ) ^ (k + 2) :=
    Metric.mem_ball.mp hxk
  calc ‖x‖ = dist x 0 := (dist_zero_right x).symm
    _ ≤ dist x (WithLp.toLp 2 fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1)) +
          ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1))‖ := by
        simpa [dist_zero_right] using
          dist_triangle x (WithLp.toLp 2 fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (k + 1)) 0
    _ < 1 / 16 + 1 / 2 := by linarith
    _ < 1 := by norm_num

/-- Sharpness witness: even on the bounded open union `boundedShrinkingBallsUnion` in
$\mathbb{R}^1$, the uniform interior ball volume lower bound fails for every $c > 0$. -/
theorem not_exists_interiorBall_volumeReal_lower_boundedShrinkingBallsUnion :
    ¬ ∃ c > 0, ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ boundedShrinkingBallsUnion,
      c * τ ^ 1 ≤ volume.real (Metric.ball x τ ∩ boundedShrinkingBallsUnion) := by
  rintro ⟨c, hc_pos, hc⟩
  let ω₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
  obtain ⟨k, hk⟩ := exists_nat_gt (ω₁ / c)
  let c_k : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun m ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (2⁻¹ : ℝ) ^ (m + 1)
  let r_k : ℕ → ℝ := fun m ↦ (4⁻¹ : ℝ) ^ (m + 2)
  let τ : ℝ := (2⁻¹ : ℝ) ^ (k + 3)
  have hτ_pos : 0 < τ := by positivity
  have hτ_le : τ ≤ 1 := by
    dsimp only [τ]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hck_mem : c_k k ∈ boundedShrinkingBallsUnion :=
    mem_iUnion.mpr ⟨k, Metric.mem_ball_self (by positivity)⟩
  have hsub : Metric.ball (c_k k) τ ∩ boundedShrinkingBallsUnion ⊆
      Metric.ball (c_k k) (r_k k) := by
    intro x ⟨hx_ball, hx_om⟩
    rcases mem_iUnion.mp hx_om with ⟨m, hxm⟩
    have hrm_le : ∀ j : ℕ, r_k j ≤ (2⁻¹ : ℝ) ^ (j + 4) := fun j ↦ by
      dsimp only [r_k]
      have h4 : (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 := by norm_num
      rw [h4, ← pow_mul]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : j + 4 ≤ 2 * (j + 2))
    rcases lt_trichotomy m k with hmk | rfl | hkm
    · exfalso
      have hgap : (2⁻¹ : ℝ) ^ (m + 2) ≤ (c_k m) 0 - (c_k k) 0 := by
        have hmk1 : m + 2 ≤ k + 1 := by omega
        have hpow_le : (2⁻¹ : ℝ) ^ (k + 1) ≤ (2⁻¹ : ℝ) ^ (m + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hmk1
        have hsplit : (2⁻¹ : ℝ) ^ (m + 1) = 2 * (2⁻¹ : ℝ) ^ (m + 2) := by
          rw [pow_succ]; ring
        change (2⁻¹ : ℝ) ^ (m + 2) ≤ (2⁻¹ : ℝ) ^ (m + 1) - (2⁻¹ : ℝ) ^ (k + 1)
        linarith
      have hτ_small : τ ≤ (2⁻¹ : ℝ) ^ (m + 4) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : m + 4 ≤ k + 3)
      have hdx1 : dist x (c_k k) < τ := Metric.mem_ball.mp hx_ball
      have hdx2 : dist x (c_k m) < r_k m := Metric.mem_ball.mp hxm
      have hdist_cm : (c_k m) 0 - (c_k k) 0 ≤ dist (c_k k) (c_k m) := by
        have hdiff : (c_k k - c_k m) 0 = (c_k k) 0 - (c_k m) 0 := rfl
        rw [dist_eq_norm, norm_fin_one, hdiff, abs_sub_comm]
        exact le_abs_self _
      have hpow_sum : (2⁻¹ : ℝ) ^ (m + 4) + (2⁻¹ : ℝ) ^ (m + 4) = (2⁻¹ : ℝ) ^ (m + 3) := by
        rw [pow_succ _ (m + 3)]; ring
      have hhalf : (2⁻¹ : ℝ) ^ (m + 3) < (2⁻¹ : ℝ) ^ (m + 2) := by
        rw [pow_succ _ (m + 2)]
        have hp : 0 < (2⁻¹ : ℝ) ^ (m + 2) := by positivity
        linarith
      have htri := dist_triangle (c_k k) x (c_k m)
      rw [dist_comm (c_k k) x] at htri
      linarith [hrm_le m]
    · exact hxm
    · exfalso
      have hgap : (2⁻¹ : ℝ) ^ (k + 2) ≤ (c_k k) 0 - (c_k m) 0 := by
        have hkm1 : k + 2 ≤ m + 1 := by omega
        have hpow_le : (2⁻¹ : ℝ) ^ (m + 1) ≤ (2⁻¹ : ℝ) ^ (k + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hkm1
        have hsplit : (2⁻¹ : ℝ) ^ (k + 1) = 2 * (2⁻¹ : ℝ) ^ (k + 2) := by
          rw [pow_succ]; ring
        change (2⁻¹ : ℝ) ^ (k + 2) ≤ (2⁻¹ : ℝ) ^ (k + 1) - (2⁻¹ : ℝ) ^ (m + 1)
        linarith
      have hrm_small : r_k m ≤ (2⁻¹ : ℝ) ^ (k + 5) :=
        (hrm_le m).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
      have hdx1 : dist x (c_k k) < τ := Metric.mem_ball.mp hx_ball
      have hdx2 : dist x (c_k m) < r_k m := Metric.mem_ball.mp hxm
      have hdist_cm : (c_k k) 0 - (c_k m) 0 ≤ dist (c_k k) (c_k m) := by
        rw [dist_eq_norm, norm_fin_one]
        exact le_abs_self _
      have hsum : τ + (2⁻¹ : ℝ) ^ (k + 5) < (2⁻¹ : ℝ) ^ (k + 2) := by
        dsimp only [τ]
        have h1 : (2⁻¹ : ℝ) ^ (k + 3) = (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ (k + 2) := by
          rw [pow_succ]; ring
        have h2 : (2⁻¹ : ℝ) ^ (k + 5) = (1 / 8 : ℝ) * (2⁻¹ : ℝ) ^ (k + 2) := by
          rw [show k + 5 = k + 2 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ]; ring
        have hp : 0 < (2⁻¹ : ℝ) ^ (k + 2) := by positivity
        linarith
      have htri := dist_triangle (c_k k) x (c_k m)
      rw [dist_comm (c_k k) x] at htri
      linarith
  have hfin : volume (Metric.ball (c_k k) (r_k k)) ≠ ⊤ := measure_ball_lt_top.ne
  have hle := hc τ ⟨hτ_pos, hτ_le⟩ (c_k k) hck_mem
  have hmono : volume.real (Metric.ball (c_k k) τ ∩ boundedShrinkingBallsUnion) ≤
      volume.real (Metric.ball (c_k k) (r_k k)) := measureReal_mono hsub hfin
  have hball : volume.real (Metric.ball (c_k k) (r_k k)) = r_k k * ω₁ := by
    have hr_pos : 0 < r_k k := by dsimp [r_k]; positivity
    simpa [finrank_euclideanSpace_fin, ω₁, pow_one] using
      Measure.addHaar_real_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin 1))) (c_k k) hr_pos
  have hr_eq : r_k k = (2⁻¹ : ℝ) ^ (k + 1) * τ := by
    dsimp only [r_k, τ]
    have h4 : (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 := by norm_num
    rw [h4, ← pow_mul, ← pow_add]
    congr 1; omega
  have hω₁_pos : 0 < ω₁ := Metric.measureReal_ball_pos volume 0 one_pos
  have hk_lt : (2⁻¹ : ℝ) ^ (k + 1) * ω₁ < c := by
    have h2k : (k : ℝ) + 1 ≤ 2 ^ (k + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
    have hk2 : ω₁ / c < 2 ^ (k + 1) := lt_of_lt_of_le (by linarith) h2k
    have hpow2 : (2⁻¹ : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1))⁻¹ := by rw [inv_pow]
    rw [hpow2, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ hc_pos).mp hk2
    linarith
  have hlt : r_k k * ω₁ < c * τ ^ 1 := by
    rw [pow_one, hr_eq]
    nlinarith
  linarith

/-- Consequently, `boundedShrinkingBallsUnion` does not admit a uniform Lipschitz boundary for any
parameters $r_0, M$. -/
theorem not_hasLipschitzBoundary_boundedShrinkingBallsUnion (r₀ M : ℝ) :
    ¬ HasLipschitzBoundary r₀ M boundedShrinkingBallsUnion := fun hL ↦
  not_exists_interiorBall_volumeReal_lower_boundedShrinkingBallsUnion
    (exists_interiorBall_volumeReal_lower_of_hasLipschitzBoundary hL)

end Witnesses

end MeasureTheory

end
