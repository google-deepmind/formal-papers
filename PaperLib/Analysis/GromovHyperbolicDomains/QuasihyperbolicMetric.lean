module

public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length

/-!
# Boundary Distance, Distance-Ratio Metric, and Quasihyperbolic Length

This module develops the metric and analytic foundations of boundary distance, Seittenranta's
distance-ratio metric, and the Gehring--Palka quasihyperbolic path length on open proper subsets of
metric and real normed spaces, together with ball evaluations and comparison with the Poincaré
hyperbolic path length on the complex unit disc:

- **Boundary distance (`Metric.boundaryDist`)**: for $s \subseteq X$ in a pseudometric space $X$,
  $\delta_s(x) = \mathrm{infDist}(x, s^c)$ is nonnegative, $1$-Lipschitz, continuous, and strictly
  positive at every $x \in s$ whenever $s$ is open and $s^c \neq \emptyset$.
- **Weighted distance-ratio and Seittenranta's theorem (`Metric.weightDistRatio`,
  `Metric.distRatio`, `Metric.distRatioMetricSpace`)**: for any positive $1$-Lipschitz weight
  $w : X \to \mathbb{R}$, $j_w(x, y) = \log(1 + \mathrm{dist}(x, y) / \min(w(x), w(y)))$ dominates
  $|\log w(x) - \log w(y)|$ and satisfies the triangle inequality. Specializing to $w = \delta_s$ on
  an open proper subset $s \subsetneq X$ yields a metric $j_s$ on $s$ inducing the ambient subspace
  topology, invariant under translations and nonzero scalar dilations in real normed spaces.
- **Quasihyperbolic density, length, and the Gehring--Palka lower bound
  (`Metric.quasihyperbolicDensity`, `Metric.quasihyperbolicLength`,
  `Metric.distRatio_le_quasihyperbolicLength`)**: integrating the quasihyperbolic density
  $\delta_s(x)^{-1}$ via `TauCeti.densityLength` yields an unoriented, affinely invariant path
  length $k_s(\gamma; a, b)$ dominating both $j_s(\gamma(a), \gamma(b))$ and
  $|\log \delta_s(\gamma(b)) - \log \delta_s(\gamma(a))|$ for $C^1$ paths in $s$, with equality
  attained along radial rays in punctured normed spaces $E \setminus \{0\}$.
- **Open balls and Poincaré hyperbolic comparison (`Metric.boundaryDist_ball`,
  `Metric.half_quasihyperbolicLength_le_hyperbolicLength`,
  `Metric.hyperbolicLength_le_quasihyperbolicLength`)**: on any open ball $B(c, r)$ in a nontrivial
  real normed space, $\delta_{B(c, r)}(x) = r - \mathrm{dist}(x, c)$; on the unit disc
  $B(0, 1) \subset \mathbb{C}$, the Poincaré length `TauCeti.hyperbolicLength` satisfies
  $\frac{1}{2} k_{B(0, 1)}(\gamma; a, b) \le \ell_{\mathbb{D}}(\gamma; a, b) \le
  k_{B(0, 1)}(\gamma; a, b)$.

## Main declarations

- `Metric.boundaryDist`: boundary distance $\delta_s(x) = \mathrm{infDist}(x, s^c)$.
- `Metric.lipschitzWith_one_boundaryDist`, `Metric.abs_boundaryDist_sub_le`,
  `Metric.continuous_boundaryDist`, `Metric.boundaryDist_pos_of_isOpen`: $1$-Lipschitz continuity
  and strict positivity on open proper subsets.
- `Metric.weightDistRatio`, `Metric.abs_log_sub_le_weightDistRatio`,
  `Metric.weightDistRatio_triangle`: Seittenranta's weighted distance-ratio functional, logarithmic
  weight oscillation bound, and triangle inequality.
- `Metric.distRatio`, `Metric.distRatio_triangle`, `Metric.distRatioMetricSpace`,
  `Metric.distRatio_add_left`, `Metric.distRatio_smul₀`: geometric distance-ratio metric on open
  proper subsets, topology-compatible `MetricSpace` instance on `s`, and similarity invariance.
- `Metric.quasihyperbolicDensity`, `Metric.quasihyperbolicLength`: quasihyperbolic density
  $\delta_s(x)^{-1}$ and `TauCeti.densityLength`-based quasihyperbolic path length.
- `Metric.distRatio_le_quasihyperbolicLength`,
  `Metric.abs_log_boundaryDist_sub_le_quasihyperbolicLength`: Gehring--Palka distance-ratio and
  logarithmic boundary-distance lower bounds for $C^1$ curves.
- `Metric.quasihyperbolicLength_ray_compl_zero`,
  `Metric.quasihyperbolicLength_ray_compl_zero_eq_distRatio`: radial ray sharpness on $E \setminus
  \{0\}$ and concrete nontrivial witnesses on $\mathbb{R}$.
- `Metric.boundaryDist_ball`, `Metric.boundaryDist_unitBall`,
  `Metric.half_quasihyperbolicLength_le_hyperbolicLength`,
  `Metric.hyperbolicLength_le_quasihyperbolicLength`: open-ball boundary distance and two-sided
  comparison with `TauCeti.hyperbolicLength` on $B(0, 1) \subset \mathbb{C}$.
-/

namespace Metric

@[expose] public section

open MeasureTheory Set TauCeti
open scoped Pointwise

/-! ### Boundary distance -/

section BoundaryDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The **boundary distance** $\delta_s(x)$ of a point $x \in X$ with respect to a subset
$s \subseteq X$, defined as $\mathrm{infDist}(x, s^c)$. When $s = X$ so that $s^c = \emptyset$,
this inherits `Metric.infDist`'s totalized value $0$; strict positivity results explicitly assume
$s^c \neq \emptyset$. -/
noncomputable def boundaryDist (s : Set X) (x : X) : ℝ :=
  infDist x sᶜ

/-- Definitional unfolding of `Metric.boundaryDist` as `Metric.infDist` to the complement $s^c$. -/
lemma boundaryDist_def (s : Set X) (x : X) : boundaryDist s x = infDist x sᶜ :=
  rfl

/-- The boundary distance with respect to the ambient space `Set.univ` vanishes identically by
totalization of `Metric.infDist` on the empty complement. -/
@[simp, grind =]
lemma boundaryDist_univ (x : X) : boundaryDist (Set.univ : Set X) x = 0 := by
  simp [boundaryDist_def]

/-- The boundary distance with respect to the empty set vanishes identically. -/
@[simp, grind =]
lemma boundaryDist_empty (x : X) : boundaryDist (∅ : Set X) x = 0 := by
  rw [boundaryDist_def, compl_empty]
  exact infDist_zero_of_mem (mem_univ x)

/-- On the complement $\{p\}^c$ of a singleton, the boundary distance equals the distance to $p$. -/
@[simp, grind =]
lemma boundaryDist_compl_singleton (p x : X) : boundaryDist ({p}ᶜ : Set X) x = dist x p := by
  simp [boundaryDist_def]

/-- Any point outside $s$ has boundary distance $0$ with respect to $s$. -/
lemma boundaryDist_eq_zero_of_notMem {s : Set X} {x : X} (hx : x ∉ s) :
    boundaryDist s x = 0 :=
  infDist_zero_of_mem hx

/-- For any point $y \notin s$, the boundary distance $\delta_s(x)$ is at most
$\mathrm{dist}(x, y)$. -/
lemma boundaryDist_le_dist_of_notMem {s : Set X} {x y : X} (hy : y ∉ s) :
    boundaryDist s x ≤ dist x y :=
  infDist_le_dist_of_mem hy

/-- The boundary distance $\delta_s(x)$ is always nonnegative. -/
lemma boundaryDist_nonneg (s : Set X) (x : X) : 0 ≤ boundaryDist s x :=
  infDist_nonneg

/-- The boundary distance function $x \mapsto \delta_s(x)$ is $1$-Lipschitz. -/
lemma lipschitzWith_one_boundaryDist (s : Set X) : LipschitzWith 1 (boundaryDist s) :=
  lipschitz_infDist_pt sᶜ

/-- For all $x, y \in X$, $|\delta_s(x) - \delta_s(y)| \le \mathrm{dist}(x, y)$. -/
lemma abs_boundaryDist_sub_le (s : Set X) (x y : X) :
    |boundaryDist s x - boundaryDist s y| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitzWith_one_boundaryDist s).dist_le_mul x y

/-- The boundary distance function $x \mapsto \delta_s(x)$ is continuous on $X$. -/
@[continuity, fun_prop]
lemma continuous_boundaryDist (s : Set X) : Continuous (boundaryDist s) :=
  continuous_infDist_pt sᶜ

/-- At every point $x$ of an open set $s$ with nonempty complement $s^c$, the boundary distance
$\delta_s(x)$ is strictly positive. -/
theorem boundaryDist_pos_of_isOpen {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) {x : X}
    (hx : x ∈ s) : 0 < boundaryDist s x := by
  rw [boundaryDist_def, ← hs.isClosed_compl.notMem_iff_infDist_pos hne]
  exact notMem_compl_iff.mpr hx

/-- For an open set $s$ with nonempty complement $s^c$, $\delta_s(x) > 0$ if and only if
$x \in s$. -/
theorem boundaryDist_pos_iff_of_isOpen {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) {x : X} :
    0 < boundaryDist s x ↔ x ∈ s := by
  rw [boundaryDist_def, ← hs.isClosed_compl.notMem_iff_infDist_pos hne, notMem_compl_iff]

end BoundaryDist

/-! ### Weighted distance-ratio and Seittenranta's theorem -/

section WeightDistRatio

variable {X : Type*} [PseudoMetricSpace X]

/-- The **weighted distance-ratio** functional
$j_w(x, y) = \log\left(1 + \frac{\mathrm{dist}(x, y)}{\min(w(x), w(y))}\right)$
associated with a real-valued weight $w : X \to \mathbb{R}$. -/
noncomputable def weightDistRatio (w : X → ℝ) (x y : X) : ℝ :=
  Real.log (1 + dist x y / min (w x) (w y))

/-- Definitional unfolding of `Metric.weightDistRatio`. -/
lemma weightDistRatio_def (w : X → ℝ) (x y : X) :
    weightDistRatio w x y = Real.log (1 + dist x y / min (w x) (w y)) := rfl

/-- The weighted distance-ratio from any point to itself vanishes. -/
@[simp, grind =]
lemma weightDistRatio_self (w : X → ℝ) (x : X) : weightDistRatio w x x = 0 := by
  simp [weightDistRatio_def]

/-- The weighted distance-ratio functional is symmetric in $x$ and $y$. -/
lemma weightDistRatio_comm (w : X → ℝ) (x y : X) :
    weightDistRatio w x y = weightDistRatio w y x := by
  rw [weightDistRatio_def, weightDistRatio_def, dist_comm, min_comm]

/-- For strictly positive weights $w(x) > 0$ and $w(y) > 0$, $j_w(x, y) \ge 0$. -/
lemma weightDistRatio_nonneg {w : X → ℝ} {x y : X} (hx : 0 < w x) (hy : 0 < w y) :
    0 ≤ weightDistRatio w x y := by
  rw [weightDistRatio_def]
  exact Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dist_nonneg (lt_min hx hy).le))

/-- If $w(x) > 0$, $w(y) > 0$, and $|w(x) - w(y)| \le \mathrm{dist}(x, y)$, then the logarithmic
variation $|\log w(x) - \log w(y)|$ is bounded above by $j_w(x, y)$. -/
theorem abs_log_sub_le_weightDistRatio {w : X → ℝ} {x y : X} (hx : 0 < w x) (hy : 0 < w y)
    (hlip : |w x - w y| ≤ dist x y) :
    |Real.log (w x) - Real.log (w y)| ≤ weightDistRatio w x y := by
  wlog hxy : w x ≤ w y generalizing x y
  · rw [abs_sub_comm, weightDistRatio_comm]
    exact this hy hx (abs_sub_comm (w y) (w x) ▸ dist_comm y x ▸ hlip) (le_of_not_ge hxy)
  have hlog_le : Real.log (w x) ≤ Real.log (w y) := Real.log_le_log hx hxy
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog_le), ← Real.log_div hy.ne' hx.ne',
    weightDistRatio_def, min_eq_left hxy]
  refine Real.log_le_log (div_pos hy hx) ?_
  have hsub : w y - w x ≤ dist x y :=
    (le_abs_self (w y - w x)).trans (abs_sub_comm (w x) (w y) ▸ hlip)
  have hdiv : (w y - w x) / w x ≤ dist x y / w x :=
    div_le_div_of_nonneg_right hsub hx.le
  have hsplit : w y / w x = 1 + (w y - w x) / w x := by
    have hne : w x ≠ 0 := hx.ne'
    field_simp
    ring
  linarith

/-- **Seittenranta's triangle inequality for weighted distance-ratios**: for any strictly positive
$1$-Lipschitz weight $w : X \to \mathbb{R}$ on a pseudometric space $X$, $j_w$ satisfies
$j_w(x, z) \le j_w(x, y) + j_w(y, z)$ for all $x, y, z \in X$. -/
theorem weightDistRatio_triangle {w : X → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_lip : ∀ x y, |w x - w y| ≤ dist x y) (x y z : X) :
    weightDistRatio w x z ≤ weightDistRatio w x y + weightDistRatio w y z := by
  wlog hxz : w x ≤ w z generalizing x z
  · rw [weightDistRatio_comm w x z, weightDistRatio_comm w y z, weightDistRatio_comm w x y,
      add_comm]
    exact this z x (le_of_not_ge hxz)
  have hx : 0 < w x := hw_pos x
  have hy : 0 < w y := hw_pos y
  have hz : 0 < w z := hw_pos z
  have hxy_pos : 0 < 1 + dist x y / min (w x) (w y) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg (lt_min hx hy).le)
  have hyz_pos : 0 < 1 + dist y z / min (w y) (w z) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg (lt_min hy hz).le)
  have hxz_pos : 0 < 1 + dist x z / w x :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hx.le)
  rw [weightDistRatio_def, weightDistRatio_def, weightDistRatio_def, min_eq_left hxz,
    ← Real.log_mul hxy_pos.ne' hyz_pos.ne']
  refine Real.log_le_log hxz_pos ?_
  have htri : 1 + dist x z / w x ≤ 1 + (dist x y + dist y z) / w x :=
    add_le_add_right (div_le_div_of_nonneg_right (dist_triangle x y z) hx.le) 1
  refine htri.trans ?_
  rcases le_or_gt (w x) (w y) with hxy | hyx
  · rw [min_eq_left hxy]
    have hwy_le : w y ≤ w x + dist x y := by
      have hsub : w y - w x ≤ dist x y :=
        (le_abs_self (w y - w x)).trans (abs_sub_comm (w x) (w y) ▸ hw_lip x y)
      linarith
    have hmin_le : min (w y) (w z) ≤ w x + dist x y := (min_le_left _ _).trans hwy_le
    have hdiv_le : dist y z / (w x + dist x y) ≤ dist y z / min (w y) (w z) :=
      div_le_div_of_nonneg_left dist_nonneg (lt_min hy hz) hmin_le
    have hprod_eq :
        1 + (dist x y + dist y z) / w x =
          (1 + dist x y / w x) * (1 + dist y z / (w x + dist x y)) := by
      have hwx_ne : w x ≠ 0 := hx.ne'
      have hsum_ne : w x + dist x y ≠ 0 := (add_pos_of_pos_of_nonneg hx dist_nonneg).ne'
      field_simp
      ring
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv_le 1) (min_eq_left hxy ▸ hxy_pos.le)
  · rw [min_eq_right hyx.le, min_eq_left (hyx.le.trans hxz)]
    have hdiv_le : (dist x y + dist y z) / w x ≤ (dist x y + dist y z) / w y :=
      div_le_div_of_nonneg_left (add_nonneg dist_nonneg dist_nonneg) hy hyx.le
    have hnonneg : 0 ≤ (dist x y * dist y z) / (w y * w y) :=
      div_nonneg (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg hy.le hy.le)
    have hexpand :
        (1 + dist x y / w y) * (1 + dist y z / w y) =
          1 + (dist x y + dist y z) / w y + (dist x y * dist y z) / (w y * w y) := by
      have hwy_ne : w y ≠ 0 := hy.ne'
      field_simp
      ring
    linarith

end WeightDistRatio

section WeightDistRatioMetric

variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, for strictly positive weights $w(x) > 0$ and $w(y) > 0$,
$j_w(x, y) = 0$ if and only if $x = y$. -/
lemma weightDistRatio_eq_zero_iff {w : X → ℝ} {x y : X} (hx : 0 < w x) (hy : 0 < w y) :
    weightDistRatio w x y = 0 ↔ x = y := by
  have hmin : 0 < min (w x) (w y) := lt_min hx hy
  constructor
  · intro hzero
    rw [weightDistRatio_def, Real.log_eq_zero] at hzero
    have hge : 1 ≤ 1 + dist x y / min (w x) (w y) :=
      le_add_of_nonneg_right (div_nonneg dist_nonneg hmin.le)
    rcases hzero with h0 | h1 | hm1
    · linarith
    · have hdiv : dist x y / min (w x) (w y) = 0 := by linarith
      exact dist_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hmin.ne')
    · linarith
  · rintro rfl
    exact weightDistRatio_self w x

end WeightDistRatioMetric

/-! ### Geometric distance-ratio metric on open proper subsets -/

section DistRatio

variable {X : Type*} [PseudoMetricSpace X]

/-- The **distance-ratio** $j_s(x, y) = \log\left(1 + \frac{\mathrm{dist}(x, y)}{\min(\delta_s(x),
\delta_s(y))}\right)$ on a subset $s \subseteq X$, defined as `Metric.weightDistRatio` with weight
`Metric.boundaryDist s`. -/
noncomputable def distRatio (s : Set X) (x y : X) : ℝ :=
  weightDistRatio (boundaryDist s) x y

/-- Definitional unfolding of `Metric.distRatio` in terms of `Metric.weightDistRatio`. -/
lemma distRatio_def (s : Set X) (x y : X) :
    distRatio s x y = weightDistRatio (boundaryDist s) x y := rfl

/-- Explicit logarithmic formula for `Metric.distRatio`. -/
lemma distRatio_eq_log (s : Set X) (x y : X) :
    distRatio s x y = Real.log (1 + dist x y / min (boundaryDist s x) (boundaryDist s y)) := rfl

/-- The distance-ratio from any point to itself vanishes. -/
@[simp, grind =]
lemma distRatio_self (s : Set X) (x : X) : distRatio s x x = 0 :=
  weightDistRatio_self (boundaryDist s) x

/-- The distance-ratio is symmetric in $x$ and $y$. -/
lemma distRatio_comm (s : Set X) (x y : X) : distRatio s x y = distRatio s y x :=
  weightDistRatio_comm (boundaryDist s) x y

/-- On an open proper subset $s \subsetneq X$, $j_s(x, y) \ge 0$ for all $x, y \in s$. -/
lemma distRatio_nonneg {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : 0 ≤ distRatio s x y :=
  weightDistRatio_nonneg (boundaryDist_pos_of_isOpen hs hne hx)
    (boundaryDist_pos_of_isOpen hs hne hy)

/-- On an open proper subset $s \subsetneq X$, $|\log \delta_s(x) - \log \delta_s(y)| \le
j_s(x, y)$ for all $x, y \in s$. -/
theorem abs_log_boundaryDist_sub_le_distRatio {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    |Real.log (boundaryDist s x) - Real.log (boundaryDist s y)| ≤ distRatio s x y :=
  abs_log_sub_le_weightDistRatio (boundaryDist_pos_of_isOpen hs hne hx)
    (boundaryDist_pos_of_isOpen hs hne hy) (abs_boundaryDist_sub_le s x y)

/-- **Seittenranta's theorem for the distance-ratio metric**: on any open proper subset
$s \subsetneq X$ of a pseudometric space $X$, $j_s(x, z) \le j_s(x, y) + j_s(y, z)$ for all
$x, y, z \in s$. -/
theorem distRatio_triangle {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) {x y z : X}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    distRatio s x z ≤ distRatio s x y + distRatio s y z :=
  weightDistRatio_triangle (X := s) (w := fun p : s ↦ boundaryDist s p.val)
    (fun p ↦ boundaryDist_pos_of_isOpen hs hne p.property)
    (fun p q ↦ abs_boundaryDist_sub_le s p.val q.val)
    ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

end DistRatio

section DistRatioMetricSpace

variable {X : Type*} [MetricSpace X]

/-- In a metric space $X$, on an open proper subset $s \subsetneq X$, $j_s(x, y) = 0$ if and only
if $x = y$ for $x, y \in s$. -/
lemma distRatio_eq_zero_iff {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : distRatio s x y = 0 ↔ x = y :=
  weightDistRatio_eq_zero_iff (boundaryDist_pos_of_isOpen hs hne hx)
    (boundaryDist_pos_of_isOpen hs hne hy)

/-- Equivalence between subspace metric openness and distance-ratio $\varepsilon$-ball openness on
an open proper subset $s \subsetneq X$. -/
theorem isOpen_iff_distRatio {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) (u : Set s) :
    IsOpen u ↔ ∀ x ∈ u, ∃ ε > 0, ∀ y : s, distRatio s x.val y.val < ε → y ∈ u := by
  rw [Metric.isOpen_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hδ : 0 < boundaryDist s x.val := boundaryDist_pos_of_isOpen hs hne x.property
  constructor
  · rintro ⟨r, hr, hball⟩
    refine ⟨Real.log (1 + r / boundaryDist s x.val),
      Real.log_pos (lt_add_of_pos_right 1 (div_pos hr hδ)), fun y hy ↦ hball ?_⟩
    have hy_pos : 0 < boundaryDist s y.val := boundaryDist_pos_of_isOpen hs hne y.property
    have hmin_pos : 0 < min (boundaryDist s x.val) (boundaryDist s y.val) := lt_min hδ hy_pos
    have harg_pos : 0 < 1 + dist x.val y.val / min (boundaryDist s x.val) (boundaryDist s y.val) :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hmin_pos.le)
    have hlt_one_add :
        1 + dist x.val y.val / min (boundaryDist s x.val) (boundaryDist s y.val) <
          1 + r / boundaryDist s x.val :=
      (Real.log_lt_log_iff harg_pos
        (add_pos_of_pos_of_nonneg one_pos (div_nonneg hr.le hδ.le))).mp hy
    have hdiv_lt : dist x.val y.val / min (boundaryDist s x.val) (boundaryDist s y.val) <
        r / boundaryDist s x.val := by linarith
    have hdist_lt :
        dist x.val y.val < r / boundaryDist s x.val * min (boundaryDist s x.val)
          (boundaryDist s y.val) :=
      (div_lt_iff₀ hmin_pos).mp hdiv_lt
    have hmul_le : r / boundaryDist s x.val * min (boundaryDist s x.val) (boundaryDist s y.val) ≤
      r := by
      calc r / boundaryDist s x.val * min (boundaryDist s x.val) (boundaryDist s y.val)
          ≤ r / boundaryDist s x.val * boundaryDist s x.val :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (div_pos hr hδ).le
        _ = r := div_mul_cancel₀ r hδ.ne'
    rw [mem_ball, Subtype.dist_eq, dist_comm]
    exact hdist_lt.trans_le hmul_le
  · rintro ⟨ε, hε, hball⟩
    have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    let η := min (boundaryDist s x.val / 2) (boundaryDist s x.val / 2 * (Real.exp ε - 1))
    have hη : 0 < η := lt_min (half_pos hδ) (mul_pos (half_pos hδ) hexp)
    refine ⟨η, hη, fun y hy ↦ hball y ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_comm] at hy
    have hy_lt1 : dist x.val y.val < boundaryDist s x.val / 2 := hy.trans_le (min_le_left _ _)
    have hy_lt2 : dist x.val y.val < boundaryDist s x.val / 2 * (Real.exp ε - 1) :=
      hy.trans_le (min_le_right _ _)
    have hδy_half : boundaryDist s x.val / 2 < boundaryDist s y.val := by
      have hsub : boundaryDist s x.val - boundaryDist s y.val ≤ dist x.val y.val :=
        (le_abs_self _).trans (abs_boundaryDist_sub_le s x.val y.val)
      linarith
    have hmin_gt : boundaryDist s x.val / 2 ≤ min (boundaryDist s x.val) (boundaryDist s y.val) :=
      le_min (half_le_self hδ.le) hδy_half.le
    have hmin_pos : 0 < min (boundaryDist s x.val) (boundaryDist s y.val) :=
      (half_pos hδ).trans_le hmin_gt
    have hdiv_lt :
        dist x.val y.val / min (boundaryDist s x.val) (boundaryDist s y.val) < Real.exp ε - 1 := by
      have h1 :
          dist x.val y.val / min (boundaryDist s x.val) (boundaryDist s y.val) ≤
            dist x.val y.val / (boundaryDist s x.val / 2) :=
        div_le_div_of_nonneg_left dist_nonneg (half_pos hδ) hmin_gt
      have h2 : dist x.val y.val / (boundaryDist s x.val / 2) < Real.exp ε - 1 :=
        (div_lt_iff₀ (half_pos hδ)).mpr (mul_comm (boundaryDist s x.val / 2) _ ▸ hy_lt2)
      exact h1.trans_lt h2
    rw [distRatio_eq_log, ← Real.log_exp ε]
    refine Real.log_lt_log
      (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hmin_pos.le)) ?_
    linarith

/-- The **distance-ratio metric space** structure on an open proper subset $s \subsetneq X$ of a
metric space $X$, constructed via `MetricSpace.ofDistTopology` so that its underlying topology
coincides definitionally with the subspace topology on $s$. -/
@[instance_reducible]
noncomputable def distRatioMetricSpace {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) :
    MetricSpace s :=
  MetricSpace.ofDistTopology
    (fun x y ↦ distRatio s x.val y.val)
    (fun x ↦ distRatio_self s x.val)
    (fun x y ↦ distRatio_comm s x.val y.val)
    (fun x y z ↦ distRatio_triangle hs hne x.property y.property z.property)
    (isOpen_iff_distRatio hs hne)
    (fun x y h ↦ Subtype.ext ((distRatio_eq_zero_iff hs hne x.property y.property).mp h))

/-- Evaluation of the distance in `Metric.distRatioMetricSpace` as `Metric.distRatio`. -/
@[simp, grind =]
theorem distRatioMetricSpace_dist {s : Set X} (hs : IsOpen s) (hne : sᶜ.Nonempty) (x y : s) :
    @Dist.dist s (distRatioMetricSpace hs hne).toDist x y = distRatio s x.val y.val :=
  rfl

end DistRatioMetricSpace

/-! ### Similarity invariance in real normed spaces -/

section TranslationInvariance

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Boundary distance is invariant under left translation in a seminormed additive group. -/
theorem boundaryDist_add_left (v : E) (s : Set E) (x : E) :
    boundaryDist ((v + ·) '' s) (v + x) = boundaryDist s x := by
  have hbij : Function.Bijective (v + ·) := (Equiv.addLeft v).bijective
  have hiso : Isometry (v + ·) := (IsometryEquiv.addLeft v).isometry
  rw [boundaryDist_def, boundaryDist_def, ← image_compl_eq hbij]
  exact infDist_image hiso

/-- The distance-ratio $j_s$ is invariant under left translation in a seminormed additive group. -/
theorem distRatio_add_left (v : E) (s : Set E) (x y : E) :
    distRatio ((v + ·) '' s) (v + x) (v + y) = distRatio s x y := by
  simp only [distRatio_eq_log, boundaryDist_add_left, dist_add_left]

end TranslationInvariance

section DilationInvariance

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Boundary distance scales by $|c|$ under dilation by a nonzero real scalar $c \neq 0$. -/
theorem boundaryDist_smul₀ {c : ℝ} (hc : c ≠ 0) (s : Set E) (x : E) :
    boundaryDist (c • s) (c • x) = |c| * boundaryDist s x := by
  have hcompl : (c • s)ᶜ = c • sᶜ := by
    rw [← image_smul, ← image_smul]
    exact (image_compl_eq (MulAction.bijective (Units.mk0 c hc))).symm
  rw [boundaryDist_def, boundaryDist_def, hcompl, infDist_smul₀, Real.norm_eq_abs]

/-- The distance-ratio $j_s$ is invariant under dilation by a nonzero real scalar $c \neq 0$. -/
theorem distRatio_smul₀ {c : ℝ} (hc : c ≠ 0) (s : Set E) (x y : E) :
    distRatio (c • s) (c • x) (c • y) = distRatio s x y := by
  have habs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [distRatio_eq_log, distRatio_eq_log, boundaryDist_smul₀ hc, boundaryDist_smul₀ hc,
    ← mul_min_of_nonneg _ _ (abs_nonneg c), dist_smul₀, Real.norm_eq_abs,
    mul_div_mul_left _ _ habs]

end DilationInvariance

/-! ### Quasihyperbolic density, length, and the Gehring--Palka lower bound -/

section QuasihyperbolicDensity

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **quasihyperbolic density** $\delta_s(x)^{-1}$ at $x \in E$ with respect to
$s \subseteq E$. -/
noncomputable def quasihyperbolicDensity (s : Set E) (x : E) : ℝ :=
  (boundaryDist s x)⁻¹

/-- Definitional unfolding of `Metric.quasihyperbolicDensity`. -/
lemma quasihyperbolicDensity_def (s : Set E) (x : E) :
    quasihyperbolicDensity s x = (boundaryDist s x)⁻¹ := rfl

/-- The quasihyperbolic density is nonnegative everywhere. -/
lemma quasihyperbolicDensity_nonneg (s : Set E) (x : E) :
    0 ≤ quasihyperbolicDensity s x :=
  inv_nonneg.mpr (boundaryDist_nonneg s x)

/-- On an open proper subset $s \subsetneq E$, the quasihyperbolic density is strictly positive at
every $x \in s$. -/
lemma quasihyperbolicDensity_pos_of_isOpen {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {x : E} (hx : x ∈ s) : 0 < quasihyperbolicDensity s x :=
  inv_pos.mpr (boundaryDist_pos_of_isOpen hs hne hx)

/-- On an open proper subset $s \subsetneq E$, the quasihyperbolic density is continuous on $s$. -/
lemma continuousOn_quasihyperbolicDensity {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty) :
    ContinuousOn (quasihyperbolicDensity s) s :=
  (continuous_boundaryDist s).continuousOn.inv₀ fun _ hx ↦
    (boundaryDist_pos_of_isOpen hs hne hx).ne'

end QuasihyperbolicDensity

section QuasihyperbolicLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **quasihyperbolic length** $k_s(\gamma; a, b) = \int_{\mathrm{uIcc}(a, b)}
\frac{\|\gamma'(t)\|}{\delta_s(\gamma(t))}\,dt$ of a curve $\gamma : \mathbb{R} \to E$ over the
unordered parameter interval with endpoints $a$ and $b$, defined via `TauCeti.densityLength`
against `Metric.quasihyperbolicDensity s`. -/
noncomputable def quasihyperbolicLength (s : Set E) (γ : ℝ → E) (a b : ℝ) : ℝ :=
  TauCeti.densityLength (quasihyperbolicDensity s) γ a b

/-- Definitional unfolding of `Metric.quasihyperbolicLength` via `TauCeti.densityLength`. -/
lemma quasihyperbolicLength_def (s : Set E) (γ : ℝ → E) (a b : ℝ) :
    quasihyperbolicLength s γ a b = TauCeti.densityLength (quasihyperbolicDensity s) γ a b := rfl

/-- A degenerate parameter interval $[a, a]$ carries zero quasihyperbolic length. -/
@[simp, grind =]
lemma quasihyperbolicLength_self (s : Set E) (γ : ℝ → E) (a : ℝ) :
    quasihyperbolicLength s γ a a = 0 :=
  TauCeti.densityLength_self _ γ a

/-- Quasihyperbolic length is independent of the orientation of the parameter interval. -/
lemma quasihyperbolicLength_symm (s : Set E) (γ : ℝ → E) (a b : ℝ) :
    quasihyperbolicLength s γ b a = quasihyperbolicLength s γ a b :=
  TauCeti.densityLength_symm _ γ a b

/-- A constant path has zero quasihyperbolic length. -/
@[simp]
lemma quasihyperbolicLength_const (s : Set E) (c : E) (a b : ℝ) :
    quasihyperbolicLength s (fun _ ↦ c) a b = 0 :=
  TauCeti.densityLength_const _ c a b

/-- Quasihyperbolic length over an ordered parameter interval $a \le b$ computed from an explicit
interior derivative $\gamma'$. -/
lemma quasihyperbolicLength_eq_integral {s : Set E} {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) :
    quasihyperbolicLength s γ a b = ∫ t in a..b, ‖γ' t‖ / boundaryDist s (γ t) := by
  rw [quasihyperbolicLength_def]
  simpa only [quasihyperbolicDensity_def, div_eq_inv_mul] using
    TauCeti.densityLength_eq_integral (ρ := quasihyperbolicDensity s) hab hderiv

/-- Quasihyperbolic length is always nonnegative. -/
lemma quasihyperbolicLength_nonneg (s : Set E) (γ : ℝ → E) (a b : ℝ) :
    0 ≤ quasihyperbolicLength s γ a b :=
  TauCeti.densityLength_nonneg fun t _ ↦ quasihyperbolicDensity_nonneg s (γ t)

/-- Additivity of quasihyperbolic length at an intermediate parameter $b \in \mathrm{uIcc}(a, c)$
when the quasihyperbolic speed is interval integrable on $a..c$. -/
lemma quasihyperbolicLength_add {s : Set E} {γ : ℝ → E} {a b c : ℝ} (hb : b ∈ uIcc a c)
    (hint : IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖)
      volume a c) :
    quasihyperbolicLength s γ a b + quasihyperbolicLength s γ b c =
      quasihyperbolicLength s γ a c :=
  TauCeti.densityLength_add hb hint

/-- Invariance of quasihyperbolic length under affine reparametrisation $t \mapsto c t + d$. -/
lemma quasihyperbolicLength_comp_mul_add (s : Set E) (γ : ℝ → E) (c d a b : ℝ) :
    quasihyperbolicLength s (fun t ↦ γ (c * t + d)) a b =
      quasihyperbolicLength s γ (c * a + d) (c * b + d) :=
  TauCeti.densityLength_comp_mul_add _ γ c d a b

/-- For a $C^1$ path $\gamma$ remaining in an open proper subset $s \subsetneq E$ on
$\mathrm{uIcc}(a, b)$, the quasihyperbolic speed is interval integrable over $a..b$. -/
lemma intervalIntegrable_quasihyperbolicSpeed {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {γ γ' : ℝ → E} {a b : ℝ} (hγ : ContinuousOn γ (uIcc a b))
    (hderiv : ∀ t ∈ uIoo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b)) (hmem : ∀ t ∈ uIcc a b, γ t ∈ s) :
    IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖) volume a b := by
  have hcont : ContinuousOn (fun t ↦ quasihyperbolicDensity s (γ t) * ‖γ' t‖) (uIcc a b) :=
    ((continuousOn_quasihyperbolicDensity hs hne).comp hγ hmem).mul hγ'.norm
  exact hcont.intervalIntegrable.congr_uIoo fun t ht ↦ by rw [(hderiv t ht).deriv]

/-- Oriented one-sided Gehring--Palka inequality bounding
$\log(1 + \mathrm{dist}(\gamma(a), \gamma(b)) / \delta_s(\gamma(a)))$ by the quasihyperbolic length
when $a \le b$. -/
private lemma log_one_add_dist_div_boundaryDist_left_le {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {γ γ' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ s) :
    Real.log (1 + dist (γ a) (γ b) / boundaryDist s (γ a)) ≤ quasihyperbolicLength s γ a b := by
  let f : ℝ → ℝ := fun τ ↦ ‖γ' (projIcc a b hab τ)‖
  have hf_cont : Continuous f :=
    (continuous_norm.comp_continuousOn hγ').comp_continuous
      (continuous_subtypeVal.comp continuous_projIcc) fun τ ↦ (projIcc a b hab τ).property
  have hf_nonneg : ∀ τ, 0 ≤ f τ := fun _ ↦ norm_nonneg _
  have hf_eq : ∀ τ ∈ Icc a b, f τ = ‖γ' τ‖ := fun τ hτ ↦ by
    simp [f, projIcc_of_mem hab hτ]
  let L : ℝ → ℝ := fun t ↦ ∫ τ in a..t, f τ
  have hL_deriv : ∀ t, HasDerivAt L (f t) t := fun t ↦
    (hf_cont.integral_hasStrictDerivAt a t).hasDerivAt
  have hL_cont : Continuous L :=
    Differentiable.continuous fun t ↦ (hL_deriv t).differentiableAt
  have hL_zero : L a = 0 := intervalIntegral.integral_same
  have hL_nonneg : ∀ t ∈ Icc a b, 0 ≤ L t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun τ _ ↦ hf_nonneg τ
  have hdist_le_L : ∀ t ∈ Icc a b, dist (γ a) (γ t) ≤ L t := by
    intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hIoosub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
    have hlen : ‖γ t - γ a‖ ≤ TauCeti.densityLength (fun _ : E ↦ (1 : ℝ)) γ a t := by
      refine TauCeti.norm_sub_le_densityLength (uIcc_of_le ht.1 ▸ hγ.mono hsub)
        (fun τ hτ ↦
          (hderiv τ (hIoosub (uIoo_of_le ht.1 ▸ hτ))).differentiableAt.differentiableWithinAt)
        (Filter.Eventually.of_forall fun τ _ ↦ by simp) ?_
      have hint1 : ContinuousOn (fun τ ↦ (1 : ℝ) * ‖γ' τ‖) (uIcc a t) :=
        continuousOn_const.mul ((hγ'.mono hsub).norm.mono (by rw [uIcc_of_le ht.1]))
      exact hint1.intervalIntegrable.congr_uIoo fun τ hτ ↦ by
        rw [(hderiv τ (hIoosub (uIoo_of_le ht.1 ▸ hτ))).deriv]
    rw [dist_comm, dist_eq_norm]
    refine hlen.trans_eq ?_
    rw [TauCeti.densityLength_eq_integral ht.1 fun τ hτ ↦ hderiv τ (hIoosub hτ)]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1] at hτ
    rw [one_mul, hf_eq τ (hsub hτ)]
  have hδa : 0 < boundaryDist s (γ a) :=
    boundaryDist_pos_of_isOpen hs hne (hmem a (left_mem_Icc.mpr hab))
  let ψ : ℝ → ℝ := fun t ↦ Real.log (boundaryDist s (γ a) + L t)
  have hψ_cont : ContinuousOn ψ (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_const.add hL_cont.continuousOn).log fun t ht ↦
      (add_pos_of_pos_of_nonneg hδa (hL_nonneg t ht)).ne'
  have hψ_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt ψ (‖γ' t‖ / (boundaryDist s (γ a) + L t)) t := by
    intro t ht
    have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hpos : 0 < boundaryDist s (γ a) + L t :=
      add_pos_of_pos_of_nonneg hδa (hL_nonneg t ht_mem)
    simpa only [hf_eq t ht_mem] using
      ((hL_deriv t).const_add (boundaryDist s (γ a))).log hpos.ne'
  have hψ_diff : DifferentiableOn ℝ ψ (uIoo a b) := by
    rw [uIoo_of_le hab]
    exact fun t ht ↦ (hψ_deriv t ht).differentiableAt.differentiableWithinAt
  have hψ_bound : ∀ᵐ t, t ∈ uIoo a b →
      ‖deriv ψ t‖ ≤ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖ := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoo_of_le hab] at ht
    have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hδt : 0 < boundaryDist s (γ t) := boundaryDist_pos_of_isOpen hs hne (hmem t ht_mem)
    have hδt_le : boundaryDist s (γ t) ≤ boundaryDist s (γ a) + L t := by
      have hlip : boundaryDist s (γ t) - boundaryDist s (γ a) ≤ dist (γ a) (γ t) := by
        calc boundaryDist s (γ t) - boundaryDist s (γ a)
            ≤ |boundaryDist s (γ t) - boundaryDist s (γ a)| := le_abs_self _
          _ ≤ dist (γ t) (γ a) := abs_boundaryDist_sub_le s (γ t) (γ a)
          _ = dist (γ a) (γ t) := dist_comm _ _
      linarith [hdist_le_L t ht_mem]
    rw [(hψ_deriv t ht).deriv, (hderiv t ht).deriv, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (hδt.trans_le hδt_le).le),
      quasihyperbolicDensity_def, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδt hδt_le
  have hint : IntervalIntegrable (fun t ↦ quasihyperbolicDensity s (γ t) * ‖deriv γ t‖)
      volume a b :=
    intervalIntegrable_quasihyperbolicSpeed hs hne (uIcc_of_le hab ▸ hγ)
      (uIoo_of_le hab ▸ hderiv) (uIcc_of_le hab ▸ hγ') (uIcc_of_le hab ▸ hmem)
  have hdisp : ‖ψ b - ψ a‖ ≤ quasihyperbolicLength s γ a b :=
    TauCeti.norm_sub_le_densityLength hψ_cont hψ_diff hψ_bound hint
  have hψ_diff_eq : ψ b - ψ a = Real.log (1 + L b / boundaryDist s (γ a)) := by
    simp only [ψ, hL_zero, add_zero]
    have hpos_b : 0 < boundaryDist s (γ a) + L b :=
      add_pos_of_pos_of_nonneg hδa (hL_nonneg b (right_mem_Icc.mpr hab))
    rw [← Real.log_div hpos_b.ne' hδa.ne']
    congr 1
    have hne_a : boundaryDist s (γ a) ≠ 0 := hδa.ne'
    field_simp
  have hlog_le : Real.log (1 + dist (γ a) (γ b) / boundaryDist s (γ a)) ≤
      Real.log (1 + L b / boundaryDist s (γ a)) :=
    Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg dist_nonneg hδa.le))
      (add_le_add_right
        (div_le_div_of_nonneg_right (hdist_le_L b (right_mem_Icc.mpr hab)) hδa.le) 1)
  exact hlog_le.trans (hψ_diff_eq ▸ (le_abs_self (ψ b - ψ a)).trans (Real.norm_eq_abs _ ▸ hdisp))

/-- **Gehring--Palka lower bound**: for any open proper subset $s \subsetneq E$ of a real normed
space $E$ and any $C^1$ curve $\gamma : \mathbb{R} \to E$ remaining in $s$ on $\mathrm{uIcc}(a, b)$,
the distance-ratio between the endpoints is at most the quasihyperbolic length:
$j_s(\gamma(a), \gamma(b)) \le k_s(\gamma; a, b)$. -/
theorem distRatio_le_quasihyperbolicLength {s : Set E} (hs : IsOpen s) (hne : sᶜ.Nonempty)
    {γ γ' : ℝ → E} {a b : ℝ} (hγ : ContinuousOn γ (uIcc a b))
    (hderiv : ∀ t ∈ uIoo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b)) (hmem : ∀ t ∈ uIcc a b, γ t ∈ s) :
    distRatio s (γ a) (γ b) ≤ quasihyperbolicLength s γ a b := by
  wlog hab : a ≤ b generalizing γ γ' a b
  · rw [distRatio_comm, quasihyperbolicLength_symm]
    exact this (uIcc_comm a b ▸ hγ) (fun t ht ↦ hderiv t (uIoo_comm a b ▸ ht))
      (uIcc_comm a b ▸ hγ') (fun t ht ↦ hmem t (uIcc_comm a b ▸ ht)) (le_of_not_ge hab)
  rw [uIcc_of_le hab] at hγ hγ' hmem
  rw [uIoo_of_le hab] at hderiv
  have hleft : Real.log (1 + dist (γ a) (γ b) / boundaryDist s (γ a)) ≤
      quasihyperbolicLength s γ a b :=
    log_one_add_dist_div_boundaryDist_left_le hs hne hab hγ hderiv hγ' hmem
  let φ : ℝ → ℝ := fun t ↦ -1 * t + (a + b)
  have hφ_maps_Icc : MapsTo φ (Icc a b) (Icc a b) := fun t ht ↦
    ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hφ_maps_Ioo : MapsTo φ (Ioo a b) (Ioo a b) := fun t ht ↦
    ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hφ_cont : Continuous φ := by fun_prop
  have hrev_deriv : ∀ t ∈ Ioo a b, HasDerivAt (γ ∘ φ) (-γ' (φ t)) t := by
    intro t ht
    have hφ_d : HasDerivAt φ (-1) t := by
      have hd := ((hasDerivAt_id' t).const_mul (-1 : ℝ)).add_const (a + b)
      rwa [mul_one] at hd
    simpa only [neg_one_smul] using (hderiv (φ t) (hφ_maps_Ioo ht)).scomp t hφ_d
  have hrev := log_one_add_dist_div_boundaryDist_left_le hs hne hab
    (hγ.comp hφ_cont.continuousOn hφ_maps_Icc) hrev_deriv
    ((hγ'.comp hφ_cont.continuousOn hφ_maps_Icc).neg)
    (fun t ht ↦ hmem (φ t) (hφ_maps_Icc ht))
  have hφa : φ a = b := by dsimp [φ]; ring
  have hφb : φ b = a := by dsimp [φ]; ring
  have hrev_len : quasihyperbolicLength s (γ ∘ φ) a b =
      quasihyperbolicLength s γ a b := by
    change quasihyperbolicLength s (fun u ↦ γ (-1 * u + (a + b))) a b = _
    rw [quasihyperbolicLength_comp_mul_add, show -1 * a + (a + b) = b by ring,
      show -1 * b + (a + b) = a by ring, quasihyperbolicLength_symm]
  simp only [Function.comp_apply, hφa, hφb, dist_comm, hrev_len] at hrev
  rw [distRatio_eq_log]
  rcases le_total (boundaryDist s (γ a)) (boundaryDist s (γ b)) with hle | hge
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hge]

/-- **Logarithmic boundary-distance oscillation bound**: for any $C^1$ curve $\gamma$ in an open
proper subset $s \subsetneq E$, $|\log \delta_s(\gamma(b)) - \log \delta_s(\gamma(a))| \le
k_s(\gamma; a, b)$. -/
theorem abs_log_boundaryDist_sub_le_quasihyperbolicLength {s : Set E} (hs : IsOpen s)
    (hne : sᶜ.Nonempty) {γ γ' : ℝ → E} {a b : ℝ} (hγ : ContinuousOn γ (uIcc a b))
    (hderiv : ∀ t ∈ uIoo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b)) (hmem : ∀ t ∈ uIcc a b, γ t ∈ s) :
    |Real.log (boundaryDist s (γ b)) - Real.log (boundaryDist s (γ a))| ≤
      quasihyperbolicLength s γ a b := by
  refine (abs_log_boundaryDist_sub_le_distRatio hs hne (hmem b right_mem_uIcc)
    (hmem a left_mem_uIcc)).trans ?_
  rw [distRatio_comm]
  exact distRatio_le_quasihyperbolicLength hs hne hγ hderiv hγ' hmem

/-! ### Radial ray sharpness and concrete witnesses -/

/-- Along a radial ray $t \mapsto t \cdot u$ ($\|u\| = 1$, $0 < a \le b$) in the punctured space
$E \setminus \{0\}$, the quasihyperbolic length equals $\log(b / a)$. -/
theorem quasihyperbolicLength_ray_compl_zero {u : E} (hu : ‖u‖ = 1) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    quasihyperbolicLength ({0}ᶜ : Set E) (fun t ↦ t • u) a b = Real.log (b / a) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ τ • u) u t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const u
  rw [quasihyperbolicLength_eq_integral hab fun t _ ↦ hderiv t]
  have hcongr : ∫ t in a..b, ‖u‖ / boundaryDist ({0}ᶜ : Set E) (t • u) = ∫ t in a..b, t⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have ht_pos : 0 < t := ha.trans_le ht.1
    rw [hu, boundaryDist_compl_singleton, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, hu, mul_one, one_div]
  rw [hcongr]
  have hlog_deriv : ∀ t ∈ uIcc a b, HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact Real.hasDerivAt_log (ha.trans_le ht.1).ne'
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun t ht ↦ (ha.trans_le ht.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint_inv,
    Real.log_div (ha.trans_le hab).ne' ha.ne']

/-- Along a radial ray in $E \setminus \{0\}$ with $\|u\| = 1$ and $0 < a \le b$, the distance-ratio
$j_{E \setminus \{0\}}(a u, b u)$ equals $\log(b / a)$. -/
theorem distRatio_ray_compl_zero {u : E} (hu : ‖u‖ = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    distRatio ({0}ᶜ : Set E) (a • u) (b • u) = Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hba : boundaryDist ({0}ᶜ : Set E) (a • u) = a := by
    rw [boundaryDist_compl_singleton, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, hu, mul_one]
  have hbb : boundaryDist ({0}ᶜ : Set E) (b • u) = b := by
    rw [boundaryDist_compl_singleton, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hb, hu, mul_one]
  have hdist : dist (a • u) (b • u) = b - a := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab), hu, mul_one]
  rw [distRatio_eq_log, hba, hbb, min_eq_left hab, hdist]
  congr 1
  have hne : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- **Sharpness of the Gehring--Palka lower bound**: along any radial ray $t \mapsto t \cdot u$
($\|u\| = 1$, $0 < a \le b$) in $E \setminus \{0\}$, quasihyperbolic length coincides with the
distance-ratio $j_{E \setminus \{0\}}(a u, b u)$. -/
theorem quasihyperbolicLength_ray_compl_zero_eq_distRatio {u : E} (hu : ‖u‖ = 1) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    quasihyperbolicLength ({0}ᶜ : Set E) (fun t ↦ t • u) a b =
      distRatio ({0}ᶜ : Set E) (a • u) (b • u) := by
  rw [quasihyperbolicLength_ray_compl_zero hu ha hab, distRatio_ray_compl_zero hu ha hab]

end QuasihyperbolicLength

section RealWitnesses

/-- Positive non-vacuity witness on $\mathbb{R} \setminus \{0\}$: the identity path on $[1, 2]$ has
strictly positive quasihyperbolic length $\log 2 > 0$. -/
theorem exists_quasihyperbolicLength_pos_real :
    ∃ γ : ℝ → ℝ, 0 < quasihyperbolicLength ({0}ᶜ : Set ℝ) γ 1 2 := by
  refine ⟨fun t ↦ t • (1 : ℝ), ?_⟩
  rw [quasihyperbolicLength_ray_compl_zero norm_one zero_lt_one one_le_two, div_one]
  exact Real.log_pos one_lt_two

/-- Complementary witness on $\mathbb{R} \setminus \{0\}$: a constant path in $\mathbb{R} \setminus
\{0\}$ on $[1, 2]$ has non-positive (zero) quasihyperbolic length. -/
theorem exists_not_quasihyperbolicLength_pos_real :
    ∃ γ : ℝ → ℝ, (∀ t ∈ uIcc (1 : ℝ) 2, γ t ∈ ({0}ᶜ : Set ℝ)) ∧
      ¬ 0 < quasihyperbolicLength ({0}ᶜ : Set ℝ) γ 1 2 := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ mem_compl_singleton_iff.mpr one_ne_zero, ?_⟩
  rw [quasihyperbolicLength_const]
  exact lt_irrefl 0

end RealWitnesses

/-! ### Open balls and comparison with Poincaré hyperbolic length -/

section BallAndHyperbolicComparison

/-- On any open ball $B(c, r)$ in a nontrivial real normed space $E$, the boundary distance at
$x \in B(c, r)$ equals $r - \mathrm{dist}(x, c)$. -/
theorem boundaryDist_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {r : ℝ} {x : E} (hx : x ∈ ball c r) :
    boundaryDist (ball c r) x = r - dist x c := by
  rw [mem_ball] at hx
  have hr : 0 < r := dist_nonneg.trans_lt hx
  have hu_exists : ∃ u : E, ‖u‖ = 1 ∧ x = c + dist x c • u := by
    rcases eq_or_ne x c with rfl | hne
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      refine ⟨‖v‖⁻¹ • v, ?_, by simp⟩
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_norm]
    · have hpos : 0 < ‖x - c‖ := norm_sub_pos_iff.mpr hne
      refine ⟨‖x - c‖⁻¹ • (x - c), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']
      · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  obtain ⟨u, hu_norm, hx_eq⟩ := hu_exists
  let y : E := c + r • u
  have hy_notMem : y ∈ (ball c r)ᶜ := by
    rw [mem_compl_iff, mem_ball, not_lt]
    have hyd : dist y c = r := by
      simp only [y, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hu_norm, mul_one]
    exact hyd.ge
  have hxy_dist : dist x y = r - dist x c := by
    calc dist x y
        = ‖(c + dist x c • u) - (c + r • u)‖ := by rw [dist_eq_norm, ← hx_eq]
      _ = ‖(dist x c - r) • u‖ := by rw [add_sub_add_left_eq_sub, sub_smul]
      _ = |dist x c - r| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = r - dist x c := by
          rw [hu_norm, mul_one, abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]
  refine le_antisymm ?_ ?_
  · exact (boundaryDist_le_dist_of_notMem hy_notMem).trans_eq hxy_dist
  · rw [boundaryDist_def, le_infDist ⟨y, hy_notMem⟩]
    intro z hz
    rw [mem_compl_iff, mem_ball, not_lt] at hz
    have htri : dist z c ≤ dist x z + dist x c := dist_triangle_left z c x
    linarith

/-- On the open unit ball $B(0, 1)$ in a nontrivial real normed space $E$, the boundary distance at
$x$ with $\|x\| < 1$ equals $1 - \|x\|$. -/
theorem boundaryDist_unitBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {x : E} (hx : ‖x‖ < 1) :
    boundaryDist (ball (0 : E) 1) x = 1 - ‖x‖ := by
  simpa only [dist_zero_right] using boundaryDist_ball (0 : E) (mem_ball_zero_iff.mpr hx)

/-- Complement nonemptiness of the complex open unit disc $B(0, 1) \subset \mathbb{C}$. -/
private lemma unitBall_compl_nonempty_complex : (ball (0 : ℂ) 1)ᶜ.Nonempty :=
  ⟨1, by simp⟩

/-- **Lower Poincaré--quasihyperbolic comparison on the unit disc**: for any $C^1$ path
$\gamma : \mathbb{R} \to \mathbb{C}$ remaining in $B(0, 1)$ on $\mathrm{uIcc}(a, b)$, half its
quasihyperbolic length is at most its Poincaré hyperbolic length:
$\frac{1}{2} k_{B(0, 1)}(\gamma; a, b) \le \ell_{\mathbb{D}}(\gamma; a, b)$. -/
theorem half_quasihyperbolicLength_le_hyperbolicLength {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (hderiv : ∀ t ∈ uIoo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b)) (hmem : ∀ t ∈ uIcc a b, γ t ∈ ball (0 : ℂ) 1) :
    quasihyperbolicLength (ball (0 : ℂ) 1) γ a b / 2 ≤ TauCeti.hyperbolicLength γ a b := by
  have hmem_norm : ∀ t ∈ uIcc a b, ‖γ t‖ < 1 := fun t ht ↦ mem_ball_zero_iff.mp (hmem t ht)
  have hqh_int : IntervalIntegrable
      (fun t ↦ (quasihyperbolicDensity (ball (0 : ℂ) 1) (γ t) / 2) * ‖deriv γ t‖) volume a b := by
    simpa only [div_mul_eq_mul_div] using
      (intervalIntegrable_quasihyperbolicSpeed isOpen_ball unitBall_compl_nonempty_complex
        hγ hderiv hγ' hmem).div_const 2
  have hhyp_int : IntervalIntegrable
      (fun t ↦ (1 - ‖γ t‖ ^ 2)⁻¹ * ‖deriv γ t‖) volume a b := by
    simpa only [div_eq_inv_mul] using
      TauCeti.intervalIntegrable_norm_deriv_div_one_sub_norm_sq hγ hγ' hderiv hmem_norm
  have hhalf_eq : quasihyperbolicLength (ball (0 : ℂ) 1) γ a b / 2 =
      TauCeti.densityLength (fun z ↦ quasihyperbolicDensity (ball (0 : ℂ) 1) z / 2) γ a b := by
    simp only [quasihyperbolicLength_def, TauCeti.densityLength_def, ← MeasureTheory.integral_div,
      div_mul_eq_mul_div]
  have hhyp_eq : TauCeti.hyperbolicLength γ a b =
      TauCeti.densityLength (fun z : ℂ ↦ (1 - ‖z‖ ^ 2)⁻¹) γ a b := by
    simp only [TauCeti.hyperbolicLength_def, TauCeti.densityLength_def, div_eq_inv_mul]
  rw [hhalf_eq, hhyp_eq]
  refine TauCeti.densityLength_le_densityLength hqh_int hhyp_int
    (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have ht_norm : ‖γ t‖ < 1 := hmem_norm t (uIoo_subset_uIcc_self ht)
  have h1 : 0 < 1 - ‖γ t‖ := sub_pos.mpr ht_norm
  have h2 : 0 < 1 - ‖γ t‖ ^ 2 := by nlinarith [norm_nonneg (γ t)]
  have hden_le : 1 - ‖γ t‖ ^ 2 ≤ 2 * (1 - ‖γ t‖) := by nlinarith
  have hdens_le : quasihyperbolicDensity (ball (0 : ℂ) 1) (γ t) / 2 ≤ (1 - ‖γ t‖ ^ 2)⁻¹ := by
    rw [quasihyperbolicDensity_def, boundaryDist_unitBall ht_norm,
      show (1 - ‖γ t‖)⁻¹ / 2 = (2 * (1 - ‖γ t‖))⁻¹ by field_simp]
    exact inv_anti₀ h2 hden_le
  exact mul_le_mul_of_nonneg_right hdens_le (norm_nonneg _)

/-- **Upper Poincaré--quasihyperbolic comparison on the unit disc**: for any $C^1$ path
$\gamma : \mathbb{R} \to \mathbb{C}$ remaining in $B(0, 1)$ on $\mathrm{uIcc}(a, b)$, its Poincaré
hyperbolic length is at most its quasihyperbolic length:
$\ell_{\mathbb{D}}(\gamma; a, b) \le k_{B(0, 1)}(\gamma; a, b)$. -/
theorem hyperbolicLength_le_quasihyperbolicLength {γ γ' : ℝ → ℂ} {a b : ℝ}
    (hγ : ContinuousOn γ (uIcc a b)) (hderiv : ∀ t ∈ uIoo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (uIcc a b)) (hmem : ∀ t ∈ uIcc a b, γ t ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicLength γ a b ≤ quasihyperbolicLength (ball (0 : ℂ) 1) γ a b := by
  have hmem_norm : ∀ t ∈ uIcc a b, ‖γ t‖ < 1 := fun t ht ↦ mem_ball_zero_iff.mp (hmem t ht)
  have hhyp_int : IntervalIntegrable
      (fun t ↦ (1 - ‖γ t‖ ^ 2)⁻¹ * ‖deriv γ t‖) volume a b := by
    simpa only [div_eq_inv_mul] using
      TauCeti.intervalIntegrable_norm_deriv_div_one_sub_norm_sq hγ hγ' hderiv hmem_norm
  have hqh_int : IntervalIntegrable
      (fun t ↦ quasihyperbolicDensity (ball (0 : ℂ) 1) (γ t) * ‖deriv γ t‖) volume a b :=
    intervalIntegrable_quasihyperbolicSpeed isOpen_ball unitBall_compl_nonempty_complex
      hγ hderiv hγ' hmem
  have hhyp_eq : TauCeti.hyperbolicLength γ a b =
      TauCeti.densityLength (fun z : ℂ ↦ (1 - ‖z‖ ^ 2)⁻¹) γ a b := by
    simp only [TauCeti.hyperbolicLength_def, TauCeti.densityLength_def, div_eq_inv_mul]
  rw [hhyp_eq, quasihyperbolicLength_def]
  refine TauCeti.densityLength_le_densityLength hhyp_int hqh_int
    (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have ht_norm : ‖γ t‖ < 1 := hmem_norm t (uIoo_subset_uIcc_self ht)
  have h1 : 0 < 1 - ‖γ t‖ := sub_pos.mpr ht_norm
  have hden_le : 1 - ‖γ t‖ ≤ 1 - ‖γ t‖ ^ 2 := by
    nlinarith [norm_nonneg (γ t)]
  have hdens_le : (1 - ‖γ t‖ ^ 2)⁻¹ ≤ quasihyperbolicDensity (ball (0 : ℂ) 1) (γ t) := by
    rw [quasihyperbolicDensity_def, boundaryDist_unitBall ht_norm]
    exact inv_anti₀ h1 hden_le
  exact mul_le_mul_of_nonneg_right hdens_le (norm_nonneg _)

end BallAndHyperbolicComparison

end

end Metric
