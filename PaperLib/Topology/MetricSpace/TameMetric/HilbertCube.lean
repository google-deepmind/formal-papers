module

public import PaperLib.Topology.Metrizable.HilbertCube

/-!
# Metric Geometry and Finite Covering Estimates on the Hilbert Cube

This module equips the Hilbert cube `TopologicalSpace.HilbertCube` ($[0, 1]^{\mathbb{N}}$) with its
canonical weighted $\ell^1$ metric `PaperLib.TopologicalSpace.hilbertCubeDist`, shows that this
metric is jointly continuous and generates the product topology on `TopologicalSpace.HilbertCube`,
and proves geometric tail truncation bounds. It also develops the metric
`PaperLib.Metric.hilbertCubeInducedDist` induced on a topological space $X$ by a sequence of
continuous maps $X \to [0, 1]$, finite $\varepsilon$-spanning cell-covering bounds in
`PaperLib.Metric.exists_finset_openSpan_hilbertCubeInducedDist`, and dominated Hilbert-cube
metrics on compact metrizable spaces.

## Main definitions

- `PaperLib.TopologicalSpace.hilbertCubeDist`: the weighted Hilbert-cube metric
  $d(u, v) = \sum_{n=0}^{\infty} 2^{-(n+1)} |u_n - v_n|$ on `TopologicalSpace.HilbertCube`.
- `PaperLib.TopologicalSpace.hilbertCubeMetricSpace`: explicit non-instance `MetricSpace` structure
  on `TopologicalSpace.HilbertCube` induced by `PaperLib.TopologicalSpace.hilbertCubeDist`.
- `PaperLib.Metric.hilbertCubeInducedDist`: pullback Hilbert-cube distance induced on $X$ by a
  sequence $f : \mathbb{N} \to C(X, [0, 1])$.
- `PaperLib.Metric.hilbertCubeInducedMetricSpace`: explicit non-instance `MetricSpace` structure on
  $X$ induced by a point-separating sequence $f : \mathbb{N} \to C(X, [0, 1])$.

## Main results

- `PaperLib.TopologicalSpace.hilbertCubeDist_def`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_summable`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_nonneg`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_le_one`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_self`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_comm`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_triangle`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_eq_zero_iff`:
  summability and metric axioms for `PaperLib.TopologicalSpace.hilbertCubeDist`.
- `PaperLib.TopologicalSpace.continuous_hilbertCubeDist`,
  `PaperLib.TopologicalSpace.hilbertCubeMetricSpace_dist`,
  `PaperLib.TopologicalSpace.hilbertCubeMetricSpace_topology_eq`,
  `PaperLib.TopologicalSpace.hilbertCubeDist_tail_bound`:
  joint continuity, compatibility with the product topology, and geometric tail truncation bounds.
- `PaperLib.Metric.hilbertCubeInducedDist_def`,
  `PaperLib.Metric.hilbertCubeInducedDist_nonneg`,
  `PaperLib.Metric.hilbertCubeInducedDist_self`,
  `PaperLib.Metric.hilbertCubeInducedDist_comm`,
  `PaperLib.Metric.hilbertCubeInducedDist_triangle`,
  `PaperLib.Metric.hilbertCubeInducedDist_le_one`,
  `PaperLib.Metric.continuous_hilbertCubeInducedDist`,
  `PaperLib.Metric.hilbertCubeInducedMetricSpace_dist`,
  `PaperLib.Metric.hilbertCubeInducedMetricSpace_topology_eq`:
  pseudometric/metric properties, joint continuity, and topology agreement on compact spaces.
- `PaperLib.Metric.exists_finset_openSpan_hilbertCubeInducedDist`,
  `PaperLib.Metric.exists_hilbertCubeInducedMetricSpace_le`,
  `PaperLib.Metric.hilbertCubeDist_zero_one_eq_one`:
  finite $\varepsilon$-spanning cell bounds $(1 + 4/\varepsilon)^N$, dominated Hilbert-cube metrics
  on compact metrizable spaces, and explicit witness evaluating $d(0, 1) = 1$.

## References

- E. Lindenstrauss, *Mean dimension, small entropy factors and an embedding theorem*,
  Publ. Math. IHÉS (1999), DOI `10.1007/bf02698858`.
- A. N. Kolmogorov and V. M. Tikhomirov, *$\varepsilon$-entropy and $\varepsilon$-capacity of sets
  in functional spaces*, Amer. Math. Soc. Transl. (1961), DOI `10.1090/trans2/017/10`.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
- C. Bessaga and A. Pełczyński, *Selected Topics in Infinite-Dimensional Topology*, PWN, 1975.
- T. A. Chapman, *Lectures on Hilbert Cube Manifolds*, CBMS Reg. Conf. Ser. Math.,
  Amer. Math. Soc., 1976, DOI `10.1090/cbms/028`.
- R. D. Anderson, *Topological properties of the Hilbert cube and the infinite product of open
  intervals*, Trans. Amer. Math. Soc. (1967), DOI `10.1090/s0002-9947-1967-0205212-3`.
- J. R. Munkres, *Topology*, Prentice Hall, 2000, ISBN `0-13-181629-2`.
* Xianqiang Li, Zhuowei Liu, *Equivalence of Sofic $p$-Metric Mean Dimensions and a Tame-Metric
  Variational Formula*, arXiv:2607.21376 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

private lemma metricSpace_t2Space {X : Type*} (m : MetricSpace X) :
    @T2Space X m.toUniformSpace.toTopologicalSpace := by
  let : MetricSpace X := m
  exact inferInstance

private lemma topology_le_of_continuous_dist {X : Type*} [tX : TopologicalSpace X]
    (m : MetricSpace X)
    (hcont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X tX tX) inferInstance
      (fun p : X × X ↦ @dist X m.toDist p.1 p.2)) :
    tX ≤ m.toUniformSpace.toTopologicalSpace := by
  rw [← @continuous_id_iff_le X tX m.toUniformSpace.toTopologicalSpace,
    @continuous_def X X tX m.toUniformSpace.toTopologicalSpace]
  intro U hU
  rw [@_root_.Metric.isOpen_iff X m.toPseudoMetricSpace] at hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hU x hx with ⟨ε, hε, hball⟩
  have hx_cont : Continuous (fun y : X ↦ @dist X m.toDist y x) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  refine ⟨(fun y ↦ @dist X m.toDist y x) ⁻¹' Set.Iio ε, hball,
    isOpen_Iio.preimage hx_cont, ?_⟩
  simpa [@dist_self X m.toPseudoMetricSpace] using hε

private lemma topology_eq_of_compact_continuous_dist {X : Type*} [tX : TopologicalSpace X]
    [CompactSpace X] (m : MetricSpace X)
    (hcont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X tX tX) inferInstance
      (fun p : X × X ↦ @dist X m.toDist p.1 p.2)) :
    m.toUniformSpace.toTopologicalSpace = tX := by
  have hle : tX ≤ m.toUniformSpace.toTopologicalSpace := topology_le_of_continuous_dist m hcont
  have hid12 : @Continuous X X tX m.toUniformSpace.toTopologicalSpace id :=
    (@continuous_id_iff_le X tX m.toUniformSpace.toTopologicalSpace).mpr hle
  have ht2 : @T2Space X m.toUniformSpace.toTopologicalSpace := metricSpace_t2Space m
  let he := @Continuous.homeoOfEquivCompactToT2 X X tX m.toUniformSpace.toTopologicalSpace
    ‹CompactSpace X› ht2 (Equiv.refl X) hid12
  have hid21 : @Continuous X X m.toUniformSpace.toTopologicalSpace tX id :=
    @Homeomorph.continuous_invFun X X tX m.toUniformSpace.toTopologicalSpace he
  exact le_antisymm
    ((@continuous_id_iff_le X m.toUniformSpace.toTopologicalSpace tX).mp hid21) hle

private lemma continuous_dist_right_div_of_topology_eq {X : Type*} [tX : TopologicalSpace X]
    (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = tX) (y : X) (M : ℝ) :
    Continuous (fun x : X ↦ @dist X m.toDist x y / M) := by
  subst hm
  let : MetricSpace X := m
  exact (continuous_id.dist continuous_const).div_const M

private lemma isOpen_ball_of_topology_eq {X : Type*} [tX : TopologicalSpace X]
    (m : MetricSpace X) (hm : m.toUniformSpace.toTopologicalSpace = tX) (x : X) (r : ℝ) :
    IsOpen (@_root_.Metric.ball X m.toPseudoMetricSpace x r) := by
  subst hm
  exact @_root_.Metric.isOpen_ball X m.toPseudoMetricSpace x r

namespace PaperLib.TopologicalSpace

open _root_.TopologicalSpace

private lemma coord_abs_sub_le_one (a b : Set.Icc (0 : ℝ) 1) : |(a : ℝ) - (b : ℝ)| ≤ 1 := by
  have ha0 : (0 : ℝ) ≤ a := a.property.1
  have ha1 : (a : ℝ) ≤ 1 := a.property.2
  have hb0 : (0 : ℝ) ≤ b := b.property.1
  have hb1 : (b : ℝ) ≤ 1 := b.property.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ_eq_one : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = 1 := by
    rw [tsum_mul_left, tsum_geometric_two]
    norm_num
  simpa only [pow_succ'] using h

/-- The canonical weighted $\ell^1$ metric on the Hilbert cube `TopologicalSpace.HilbertCube`,
defined by $d(u, v) = \sum_{n=0}^{\infty} 2^{-(n+1)} |u(n) - v(n)|$. -/
@[expose]
noncomputable def hilbertCubeDist (u v : HilbertCube) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)|

/-- Definitional unfolding of `PaperLib.TopologicalSpace.hilbertCubeDist`. -/
lemma hilbertCubeDist_def (u v : HilbertCube) :
    hilbertCubeDist u v = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)| :=
  rfl

/-- The defining series for `PaperLib.TopologicalSpace.hilbertCubeDist` is summable for all
points $u, v \in [0, 1]^{\mathbb{N}}$. -/
theorem hilbertCubeDist_summable (u v : HilbertCube) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)| := by
  refine summable_half_pow_succ.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
  exact mul_le_of_le_one_right (by positivity) (coord_abs_sub_le_one (u n) (v n))

/-- The Hilbert cube distance `PaperLib.TopologicalSpace.hilbertCubeDist` is non-negative. -/
theorem hilbertCubeDist_nonneg (u v : HilbertCube) : 0 ≤ hilbertCubeDist u v :=
  tsum_nonneg fun _ ↦ by positivity

/-- The Hilbert cube distance `PaperLib.TopologicalSpace.hilbertCubeDist` is bounded above
by $1$. -/
theorem hilbertCubeDist_le_one (u v : HilbertCube) : hilbertCubeDist u v ≤ 1 := by
  calc
    hilbertCubeDist u v ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
      refine (hilbertCubeDist_summable u v).tsum_le_tsum (fun n ↦ ?_) summable_half_pow_succ
      exact mul_le_of_le_one_right (by positivity) (coord_abs_sub_le_one (u n) (v n))
    _ = 1 := tsum_half_pow_succ_eq_one

/-- The Hilbert cube distance from any point to itself vanishes. -/
@[simp, grind =]
theorem hilbertCubeDist_self (u : HilbertCube) : hilbertCubeDist u u = 0 := by
  simp [hilbertCubeDist]

/-- Symmetry of the Hilbert cube distance `PaperLib.TopologicalSpace.hilbertCubeDist`. -/
theorem hilbertCubeDist_comm (u v : HilbertCube) :
    hilbertCubeDist u v = hilbertCubeDist v u := by
  simp only [hilbertCubeDist, abs_sub_comm]

/-- Triangle inequality for the Hilbert cube distance
`PaperLib.TopologicalSpace.hilbertCubeDist`. -/
theorem hilbertCubeDist_triangle (u v w : HilbertCube) :
    hilbertCubeDist u w ≤ hilbertCubeDist u v + hilbertCubeDist v w := by
  rw [hilbertCubeDist_def, hilbertCubeDist_def, hilbertCubeDist_def,
    ← (hilbertCubeDist_summable u v).tsum_add (hilbertCubeDist_summable v w)]
  refine (hilbertCubeDist_summable u w).tsum_le_tsum (fun n ↦ ?_)
    ((hilbertCubeDist_summable u v).add (hilbertCubeDist_summable v w))
  have htri : |(u n : ℝ) - (w n : ℝ)| ≤ |(u n : ℝ) - (v n : ℝ)| + |(v n : ℝ) - (w n : ℝ)| :=
    abs_sub_le (u n : ℝ) (v n : ℝ) (w n : ℝ)
  calc
    (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (w n : ℝ)|
      ≤ (1 / 2 : ℝ) ^ (n + 1) * (|(u n : ℝ) - (v n : ℝ)| + |(v n : ℝ) - (w n : ℝ)|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)| +
          (1 / 2 : ℝ) ^ (n + 1) * |(v n : ℝ) - (w n : ℝ)| := by ring

/-- Two points in the Hilbert cube have zero `PaperLib.TopologicalSpace.hilbertCubeDist` distance
if and only if they are equal. -/
@[simp]
theorem hilbertCubeDist_eq_zero_iff (u v : HilbertCube) :
    hilbertCubeDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ funext fun n ↦ Subtype.ext ?_, fun h ↦ h ▸ hilbertCubeDist_self u⟩
  have hle : (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)| ≤ hilbertCubeDist u v :=
    (hilbertCubeDist_summable u v).le_tsum n fun k _ ↦ by positivity
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)| := by positivity
  have hzero : (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)| = 0 :=
    le_antisymm (hle.trans_eq h) hnonneg
  rcases mul_eq_zero.mp hzero with hpow | habs
  · exact False.elim (pow_ne_zero (n + 1) (by norm_num) hpow)
  · exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- The Hilbert cube distance `PaperLib.TopologicalSpace.hilbertCubeDist` is jointly continuous on
`TopologicalSpace.HilbertCube × TopologicalSpace.HilbertCube` with respect to the product
topology. -/
theorem continuous_hilbertCubeDist :
    Continuous (fun p : HilbertCube × HilbertCube ↦ hilbertCubeDist p.1 p.2) := by
  refine continuous_tsum (fun n ↦ ?_) summable_half_pow_succ (fun n p ↦ ?_)
  · exact continuous_const.mul
      (((continuous_subtypeVal.comp ((continuous_apply n).comp continuous_fst)).sub
        (continuous_subtypeVal.comp ((continuous_apply n).comp continuous_snd))).abs)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (coord_abs_sub_le_one (p.1 n) (p.2 n))

/-- Explicit `MetricSpace` structure on `TopologicalSpace.HilbertCube` induced by
`PaperLib.TopologicalSpace.hilbertCubeDist`. Marked as a non-instance definition so it does not
pollute type class resolution on `ℕ → Set.Icc (0 : ℝ) 1`. -/
@[expose, instance_reducible]
noncomputable def hilbertCubeMetricSpace : MetricSpace HilbertCube where
  dist := hilbertCubeDist
  dist_self := hilbertCubeDist_self
  dist_comm := hilbertCubeDist_comm
  dist_triangle := hilbertCubeDist_triangle
  eq_of_dist_eq_zero := fun {u v} h ↦ (hilbertCubeDist_eq_zero_iff u v).mp h

/-- The distance function of `PaperLib.TopologicalSpace.hilbertCubeMetricSpace` is
`PaperLib.TopologicalSpace.hilbertCubeDist`. -/
lemma hilbertCubeMetricSpace_dist (u v : HilbertCube) :
    @dist HilbertCube hilbertCubeMetricSpace.toDist u v = hilbertCubeDist u v :=
  rfl

/-- The metric topology of `PaperLib.TopologicalSpace.hilbertCubeMetricSpace` coincides with the
canonical product topology on `TopologicalSpace.HilbertCube`. -/
theorem hilbertCubeMetricSpace_topology_eq :
    hilbertCubeMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : _root_.TopologicalSpace HilbertCube) :=
  topology_eq_of_compact_continuous_dist hilbertCubeMetricSpace continuous_hilbertCubeDist

/-- Geometric tail bound and partial-sum approximation for
`PaperLib.TopologicalSpace.hilbertCubeDist`: for any $N \in \mathbb{N}$, the tail starting at $N$
is at most $2^{-N}$, and `hilbertCubeDist u v` is at most its first $N$ terms plus $2^{-N}$. -/
theorem hilbertCubeDist_tail_bound (u v : HilbertCube) (N : ℕ) :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1) * |(u (n + N) : ℝ) - (v (n + N) : ℝ)|) ≤
      (1 / 2 : ℝ) ^ N ∧
    hilbertCubeDist u v ≤
      (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * |(u n : ℝ) - (v n : ℝ)|) +
        (1 / 2 : ℝ) ^ N := by
  have htail_sum :
      Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ N)
  have htail_term :
      Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N + 1) * |(u (n + N) : ℝ) - (v (n + N) : ℝ)|) := by
    refine htail_sum.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    have hpow : (1 / 2 : ℝ) ^ (n + N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [show n + N + 1 = N + (n + 1) by omega, pow_add]
    rw [hpow]
    exact mul_le_of_le_one_right (by positivity) (coord_abs_sub_le_one (u (n + N)) (v (n + N)))
  have htail :
      (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1) * |(u (n + N) : ℝ) - (v (n + N) : ℝ)|) ≤
        (1 / 2 : ℝ) ^ N := by
    calc
      (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1) * |(u (n + N) : ℝ) - (v (n + N) : ℝ)|)
        ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (n + 1) := by
          refine htail_term.tsum_le_tsum (fun n ↦ ?_) htail_sum
          have hpow : (1 / 2 : ℝ) ^ (n + N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (n + 1) := by
            rw [show n + N + 1 = N + (n + 1) by omega, pow_add]
          rw [hpow]
          exact mul_le_of_le_one_right (by positivity)
            (coord_abs_sub_le_one (u (n + N)) (v (n + N)))
      _ = (1 / 2 : ℝ) ^ N * (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ N := by rw [tsum_half_pow_succ_eq_one, mul_one]
  refine ⟨htail, ?_⟩
  have hsplit := (hilbertCubeDist_summable u v).sum_add_tsum_nat_add N
  rw [← hilbertCubeDist_def] at hsplit
  linarith

end PaperLib.TopologicalSpace

namespace PaperLib.Metric

section InducedMetric

variable {X : Type*} [_root_.TopologicalSpace X]

/-- The Hilbert-cube distance induced on $X$ by a sequence of continuous maps
$f : \mathbb{N} \to C(X, [0, 1])$. -/
@[expose]
noncomputable def hilbertCubeInducedDist (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x y : X) : ℝ :=
  PaperLib.TopologicalSpace.hilbertCubeDist (fun n ↦ f n x) (fun n ↦ f n y)

/-- Definitional unfolding of `PaperLib.Metric.hilbertCubeInducedDist`. -/
lemma hilbertCubeInducedDist_def (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x y : X) :
    hilbertCubeInducedDist f x y =
      PaperLib.TopologicalSpace.hilbertCubeDist (fun n ↦ f n x) (fun n ↦ f n y) :=
  rfl

/-- `PaperLib.Metric.hilbertCubeInducedDist` is non-negative. -/
theorem hilbertCubeInducedDist_nonneg (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x y : X) :
    0 ≤ hilbertCubeInducedDist f x y :=
  PaperLib.TopologicalSpace.hilbertCubeDist_nonneg _ _

/-- `PaperLib.Metric.hilbertCubeInducedDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem hilbertCubeInducedDist_self (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x : X) :
    hilbertCubeInducedDist f x x = 0 :=
  PaperLib.TopologicalSpace.hilbertCubeDist_self _

/-- Symmetry of `PaperLib.Metric.hilbertCubeInducedDist`. -/
theorem hilbertCubeInducedDist_comm (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x y : X) :
    hilbertCubeInducedDist f x y = hilbertCubeInducedDist f y x :=
  PaperLib.TopologicalSpace.hilbertCubeDist_comm _ _

/-- Triangle inequality for `PaperLib.Metric.hilbertCubeInducedDist`. -/
theorem hilbertCubeInducedDist_triangle (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x y z : X) :
    hilbertCubeInducedDist f x z ≤
      hilbertCubeInducedDist f x y + hilbertCubeInducedDist f y z :=
  PaperLib.TopologicalSpace.hilbertCubeDist_triangle _ _ _

/-- `PaperLib.Metric.hilbertCubeInducedDist` is bounded above by $1$. -/
theorem hilbertCubeInducedDist_le_one (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (x y : X) :
    hilbertCubeInducedDist f x y ≤ 1 :=
  PaperLib.TopologicalSpace.hilbertCubeDist_le_one _ _

/-- The induced Hilbert-cube distance `PaperLib.Metric.hilbertCubeInducedDist` is jointly
continuous on $X \times X$. -/
theorem continuous_hilbertCubeInducedDist (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) :
    Continuous (fun p : X × X ↦ hilbertCubeInducedDist f p.1 p.2) := by
  have hmap : Continuous (fun x : X ↦ (fun n ↦ f n x)) :=
    continuous_pi fun n ↦ (f n).continuous
  exact PaperLib.TopologicalSpace.continuous_hilbertCubeDist.comp (hmap.prodMap hmap)

/-- Explicit `MetricSpace` structure on $X$ induced by a point-separating sequence
$f : \mathbb{N} \to C(X, [0, 1])$. Marked as a non-instance definition so it does not register a
global metric instance on $X$. -/
@[expose, instance_reducible]
noncomputable def hilbertCubeInducedMetricSpace (f : ℕ → C(X, Set.Icc (0 : ℝ) 1))
    (hf : ∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) : MetricSpace X where
  dist := hilbertCubeInducedDist f
  dist_self := hilbertCubeInducedDist_self f
  dist_comm := hilbertCubeInducedDist_comm f
  dist_triangle := hilbertCubeInducedDist_triangle f
  eq_of_dist_eq_zero := by
    intro x y h
    by_contra hne
    obtain ⟨n, hn⟩ := hf hne
    have hfun : (fun k ↦ f k x) = (fun k ↦ f k y) :=
      (PaperLib.TopologicalSpace.hilbertCubeDist_eq_zero_iff _ _).mp h
    exact hn (congrFun hfun n)

/-- The distance function of `PaperLib.Metric.hilbertCubeInducedMetricSpace` is
`PaperLib.Metric.hilbertCubeInducedDist`. -/
lemma hilbertCubeInducedMetricSpace_dist (f : ℕ → C(X, Set.Icc (0 : ℝ) 1))
    (hf : ∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) (x y : X) :
    @dist X (hilbertCubeInducedMetricSpace f hf).toDist x y = hilbertCubeInducedDist f x y :=
  rfl

/-- On a compact space $X$, the metric topology generated by
`PaperLib.Metric.hilbertCubeInducedMetricSpace` agrees with the original topology on $X$. -/
theorem hilbertCubeInducedMetricSpace_topology_eq [CompactSpace X]
    (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (hf : ∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) :
    (hilbertCubeInducedMetricSpace f hf).toUniformSpace.toTopologicalSpace =
      ‹_root_.TopologicalSpace X› :=
  topology_eq_of_compact_continuous_dist (hilbertCubeInducedMetricSpace f hf)
    (continuous_hilbertCubeInducedDist f)

private lemma abs_sub_le_inv_of_same_cell {k : ℕ} (hk : 1 < k) {t s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (heq : min (Nat.floor ((k : ℝ) * t)) (k - 1) = min (Nat.floor ((k : ℝ) * s)) (k - 1)) :
    |t - s| ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_trans zero_lt_one hk
  set a := min (Nat.floor ((k : ℝ) * t)) (k - 1)
  have bound : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      min (Nat.floor ((k : ℝ) * u)) (k - 1) = a →
      (a : ℝ) / k ≤ u ∧ u ≤ ((a : ℝ) + 1) / k := by
    intro u hu0 hu1 hua
    have ha_le : a ≤ k - 1 := hua ▸ Nat.min_le_right _ _
    have hlow : (a : ℝ) ≤ (k : ℝ) * u := by
      have ha_fl : a ≤ Nat.floor ((k : ℝ) * u) := hua ▸ Nat.min_le_left _ _
      exact (Nat.cast_le.mpr ha_fl).trans (Nat.floor_le (mul_nonneg hk_pos.le hu0))
    have hhigh : (k : ℝ) * u ≤ (a : ℝ) + 1 := by
      rcases lt_or_eq_of_le ha_le with hlt | heq_k
      · have hfl : Nat.floor ((k : ℝ) * u) = a := by
          have := hua
          omega
        exact le_of_lt (by simpa [hfl] using Nat.lt_floor_add_one ((k : ℝ) * u))
      · have hk_eq : (a : ℝ) + 1 = (k : ℝ) := by
          have h1 : a + 1 = k := by omega
          exact_mod_cast h1
        rw [hk_eq]
        exact mul_le_of_le_one_right hk_pos.le hu1
    exact ⟨(div_le_iff₀ hk_pos).mpr (by linarith), (le_div_iff₀ hk_pos).mpr (by linarith)⟩
  obtain ⟨htL, htR⟩ := bound ht0 ht1 rfl
  obtain ⟨hsL, hsR⟩ := bound hs0 hs1 heq.symm
  have hgap : ((a : ℝ) + 1) / k - (a : ℝ) / k = 1 / (k : ℝ) := by ring
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- **Hilbert cube finite $\varepsilon$-spanning cell bound**: on any topological space $X$, for a
sequence $f : \mathbb{N} \to C(X, [0, 1])$, scale $0 < \varepsilon < 1 / 4$, and cutoff
$N \in \mathbb{N}$ with $2^{-N} < \varepsilon / 4$, there exists a finite subset $E \subseteq X$
that is $\varepsilon$-spanning for `PaperLib.Metric.hilbertCubeInducedDist` and has cardinality at
most $(1 + 4 / \varepsilon)^N$. -/
theorem exists_finset_openSpan_hilbertCubeInducedDist
    (f : ℕ → C(X, Set.Icc (0 : ℝ) 1)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (N : ℕ) (hN : (1 / 2 : ℝ) ^ N < ε / 4) :
    ∃ E : Finset X,
      (∀ y : X, ∃ x ∈ E, hilbertCubeInducedDist f x y < ε) ∧
      (E.card : ℝ) ≤ (1 + 4 / ε) ^ N := by
  classical
  let k : ℕ := Nat.floor (4 / ε) + 1
  have hk_gt_one : 1 < k := by
    have h4ε : ((1 : ℕ) : ℝ) ≤ 4 / ε := by
      rw [Nat.cast_one, le_div_iff₀ hε0]
      linarith
    have hfl : 1 ≤ Nat.floor (4 / ε) := Nat.le_floor h4ε
    omega
  have hk_sub_lt : k - 1 < k := Nat.sub_lt (lt_trans zero_lt_one hk_gt_one) zero_lt_one
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast lt_trans zero_lt_one hk_gt_one
  have hk_lt_inv : 1 / (k : ℝ) < ε / 4 := by
    have h4ε_lt : 4 / ε < (k : ℝ) := by
      simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (4 / ε)
    rw [div_lt_div_iff₀ hk_pos zero_lt_four]
    have hmul := (div_lt_iff₀ hε0).mp h4ε_lt
    linarith
  have hk_le_real : (k : ℝ) ≤ 1 + 4 / ε := by
    have hfl_le : (Nat.floor (4 / ε) : ℝ) ≤ 4 / ε := Nat.floor_le (by positivity)
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith
  let cell : X → (Fin N → Fin k) := fun x i ↦
    ⟨min (Nat.floor ((k : ℝ) * (f i.val x : ℝ))) (k - 1),
      lt_of_le_of_lt (Nat.min_le_right _ _) hk_sub_lt⟩
  let nonemptyCells : Finset (Fin N → Fin k) :=
    Finset.univ.filter fun c ↦ ∃ x : X, cell x = c
  let rep : (c : Fin N → Fin k) → c ∈ nonemptyCells → X := fun c hc ↦
    ((Finset.mem_filter.mp hc).2).choose
  let E : Finset X := nonemptyCells.attach.image fun c ↦ rep c.val c.property
  refine ⟨E, fun y ↦ ?_, ?_⟩
  · have hy_mem : cell y ∈ nonemptyCells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩
    let x : X := rep (cell y) hy_mem
    have hxE : x ∈ E := Finset.mem_image.mpr ⟨⟨cell y, hy_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hcell : cell x = cell y := ((Finset.mem_filter.mp hy_mem).2).choose_spec
    refine ⟨x, hxE, ?_⟩
    have htail :=
      (PaperLib.TopologicalSpace.hilbertCubeDist_tail_bound (fun n ↦ f n x) (fun n ↦ f n y) N).2
    have hcoord : ∀ n ∈ Finset.range N, |(f n x : ℝ) - (f n y : ℝ)| ≤ 1 / (k : ℝ) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have hci := congrArg Fin.val (congrFun hcell ⟨n, hnN⟩)
      exact abs_sub_le_inv_of_same_cell hk_gt_one (f n x).property.1 (f n x).property.2
        (f n y).property.1 (f n y).property.2 hci
    have hsum_le :
        (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * |(f n x : ℝ) - (f n y : ℝ)|) ≤
          1 / (k : ℝ) := by
      calc
        (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * |(f n x : ℝ) - (f n y : ℝ)|)
          ≤ ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * (1 / (k : ℝ)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            exact mul_le_mul_of_nonneg_left (hcoord n hn) (by positivity)
        _ = (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1)) * (1 / (k : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (1 / (k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle_tsum := PaperLib.TopologicalSpace.summable_half_pow_succ.sum_le_tsum
              (Finset.range N) (fun _ _ ↦ by positivity)
            exact hle_tsum.trans_eq PaperLib.TopologicalSpace.tsum_half_pow_succ_eq_one
        _ = 1 / (k : ℝ) := one_mul _
    rw [hilbertCubeInducedDist_def]
    linarith
  · calc
      (E.card : ℝ) ≤ (nonemptyCells.attach.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      _ = (nonemptyCells.card : ℝ) := by simp only [Finset.card_attach]
      _ ≤ (Fintype.card (Fin N → Fin k) : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      _ = (k : ℝ) ^ N := by simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      _ ≤ (1 + 4 / ε) ^ N := pow_le_pow_left₀ hk_pos.le hk_le_real N

/-- On a compact metrizable nonempty space $X$ with a compatible metric $m$, there exists a
point-separating sequence $f : \mathbb{N} \to C(X, [0, 1])$ whose induced Hilbert-cube metric
`PaperLib.Metric.hilbertCubeInducedDist` is pointwise dominated by the distance of $m$. -/
theorem exists_hilbertCubeInducedMetricSpace_le [CompactSpace X]
    [_root_.TopologicalSpace.MetrizableSpace X] [Nonempty X] (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = ‹_root_.TopologicalSpace X›) :
    ∃ f : ℕ → C(X, Set.Icc (0 : ℝ) 1),
      (∀ ⦃x y : X⦄, x ≠ y → ∃ n, f n x ≠ f n y) ∧
      ∀ x y : X, hilbertCubeInducedDist f x y ≤ @dist X m.toDist x y := by
  have : _root_.TopologicalSpace.SeparableSpace X :=
    have : PseudoMetricSpace X := _root_.TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    have : SecondCountableTopology X := inferInstance
    inferInstance
  obtain ⟨d, hd⟩ := _root_.TopologicalSpace.exists_dense_seq X
  have hcomp_m : @CompactSpace X m.toUniformSpace.toTopologicalSpace := by
    rw [hm]
    exact ‹CompactSpace X›
  have hbdd : @Bornology.IsBounded X m.toPseudoMetricSpace.toBornology Set.univ :=
    (@CompactSpace.isCompact_univ X m.toUniformSpace.toTopologicalSpace hcomp_m).isBounded
  let M : ℝ := max 1 (@_root_.Metric.diam X m.toPseudoMetricSpace Set.univ)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hdist_le_M : ∀ (x : X) (n : ℕ), @dist X m.toDist x (d n) ≤ M := fun x n ↦
    (@_root_.Metric.dist_le_diam_of_mem X Set.univ x (d n) m.toPseudoMetricSpace hbdd
      (Set.mem_univ x) (Set.mem_univ (d n))).trans (le_max_right _ _)
  let f : ℕ → C(X, Set.Icc (0 : ℝ) 1) := fun n ↦
    ⟨fun x ↦ ⟨@dist X m.toDist x (d n) / M,
      div_nonneg (@dist_nonneg X m.toPseudoMetricSpace x (d n)) hM_pos.le,
      (div_le_one hM_pos).mpr (hdist_le_M x n)⟩,
      (continuous_dist_right_div_of_topology_eq m hm (d n) M).subtype_mk _⟩
  refine ⟨f, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · have hpos : 0 < @dist X m.toDist x y := (@dist_pos X m x y).mpr hxy
    have hopen :
        IsOpen (@_root_.Metric.ball X m.toPseudoMetricSpace x (@dist X m.toDist x y / 2)) :=
      isOpen_ball_of_topology_eq m hm x (@dist X m.toDist x y / 2)
    have hne :
        (@_root_.Metric.ball X m.toPseudoMetricSpace x (@dist X m.toDist x y / 2)).Nonempty :=
      ⟨x, @_root_.Metric.mem_ball_self X m.toPseudoMetricSpace x (@dist X m.toDist x y / 2)
        (half_pos hpos)⟩
    obtain ⟨n, hn⟩ := hd.exists_mem_open hopen hne
    rw [@_root_.Metric.mem_ball X m.toPseudoMetricSpace, @dist_comm X m.toPseudoMetricSpace] at hn
    have htri := @dist_triangle X m.toPseudoMetricSpace x (d n) y
    rw [@dist_comm X m.toPseudoMetricSpace (d n) y] at htri
    have hlt : @dist X m.toDist x (d n) < @dist X m.toDist y (d n) := by linarith
    refine ⟨n, fun h_eq ↦ ?_⟩
    have hval := congrArg Subtype.val h_eq
    simp only [f, ContinuousMap.coe_mk] at hval
    have hdiv_lt : @dist X m.toDist x (d n) / M < @dist X m.toDist y (d n) / M :=
      div_lt_div_of_pos_right hlt hM_pos
    exact hdiv_lt.ne hval
  · calc
      hilbertCubeInducedDist f x y
        = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |(f n x : ℝ) - (f n y : ℝ)| := rfl
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * @dist X m.toDist x y := by
          refine (PaperLib.TopologicalSpace.hilbertCubeDist_summable _ _).tsum_le_tsum
            (fun n ↦ ?_)
            (PaperLib.TopologicalSpace.summable_half_pow_succ.mul_right (@dist X m.toDist x y))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : |(f n x : ℝ) - (f n y : ℝ)| =
              |@dist X m.toDist x (d n) - @dist X m.toDist y (d n)| / M := by
            simp only [f, ContinuousMap.coe_mk]
            rw [← sub_div, abs_div, abs_of_pos hM_pos]
          rw [hsub]
          have hlip : |@dist X m.toDist x (d n) - @dist X m.toDist y (d n)| ≤
              @dist X m.toDist x y :=
            @abs_dist_sub_le X m.toPseudoMetricSpace x y (d n)
          calc
            |@dist X m.toDist x (d n) - @dist X m.toDist y (d n)| / M
              ≤ @dist X m.toDist x y / M := div_le_div_of_nonneg_right hlip hM_pos.le
            _ ≤ @dist X m.toDist x y :=
                div_le_self (@dist_nonneg X m.toPseudoMetricSpace x y) hM_ge
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) * @dist X m.toDist x y := tsum_mul_right
      _ = @dist X m.toDist x y := by
          rw [PaperLib.TopologicalSpace.tsum_half_pow_succ_eq_one, one_mul]

end InducedMetric

/-- Concrete witness: the distance between the constant zero sequence
`TopologicalSpace.hilbertCubeZero` and the constant one sequence
`TopologicalSpace.hilbertCubeOne` in the Hilbert cube equals $1$. -/
theorem hilbertCubeDist_zero_one_eq_one :
    PaperLib.TopologicalSpace.hilbertCubeDist _root_.TopologicalSpace.hilbertCubeZero
      _root_.TopologicalSpace.hilbertCubeOne = 1 := by
  simp only [PaperLib.TopologicalSpace.hilbertCubeDist_def,
    _root_.TopologicalSpace.coe_hilbertCubeZero_apply,
    _root_.TopologicalSpace.coe_hilbertCubeOne_apply, zero_sub, abs_neg, abs_one, mul_one]
  exact PaperLib.TopologicalSpace.tsum_half_pow_succ_eq_one

end PaperLib.Metric
