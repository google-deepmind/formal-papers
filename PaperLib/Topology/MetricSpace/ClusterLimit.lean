module

public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cluster Sets of Sequences in Topological and Metric Spaces

This module develops the topological and metric theory of sequential cluster sets
$\Omega(u) = \{x \in X \mid \mathrm{MapClusterPt}\ x\ \mathrm{atTop}\ u\}$ for sequences
$u : \mathbb{N} \to X$, together with connectedness and convergence criteria under vanishing
step size $d(u_{n+1}, u_n) \to 0$.

In an arbitrary topological space, $\Omega(u)$ equals the nested intersection of tail closures
$\bigcap_{N \ge a} \overline{u([N, \infty))}$ and is therefore closed. When $u$ eventually remains
in a compact subset $K$, $\Omega(u)$ is nonempty, and when $X$ is Hausdorff, $\Omega(u)$ is
compact and subsingleton cluster sets force convergence $u_n \to x \in K$. In a metric space,
asymptotically vanishing step size $d(u_{n+1}, u_n) \to 0$ prevents the tail from jumping across a
positive metric separation between disjoint compact subsets of $\Omega(u)$, forcing $\Omega(u)$ to
be connected; consequently, a finite cluster set is a singleton and the sequence converges.

## Main declarations

- `Filter.setOf_mapClusterPt_atTop_eq_iInter`, `Filter.setOf_mapClusterPt_atTop_nat_eq_iInter`:
  tail-closure intersection formulas for $\{x \mid \mathrm{MapClusterPt}\ x\ \mathrm{atTop}\ u\}$.
- `Filter.isClosed_setOf_mapClusterPt_atTop`,
  `Filter.setOf_mapClusterPt_atTop_subset_of_isClosed`: closedness and closed confinement of the
  sequential cluster set.
- `Filter.isCompact_setOf_mapClusterPt_atTop`, `Filter.nonempty_setOf_mapClusterPt_atTop`,
  `Filter.tendsto_atTop_of_isCompact_of_subsingleton_mapClusterPt`: compactness, nonemptiness, and
  subsingleton convergence criterion under compact confinement.
- `Filter.mapClusterPt_comp_of_continuousAt`: forward invariance of sequential cluster points under
  maps continuous at the limit point.
- `Filter.mapClusterPt_of_tendsto_dist`, `Filter.eq_of_mapClusterPt_of_tendsto_dist`:
  asymptotic equivalence of cluster points and fixed-point identification in metric spaces.
- `Filter.isConnected_setOf_mapClusterPt_atTop`,
  `Filter.exists_tendsto_atTop_of_setOf_mapClusterPt_finite`: connectedness of the cluster set and
  convergence from finiteness under vanishing step size.
- `Filter.unitSawtoothSeq`, `Filter.unitSawtoothSeq_def`, `Filter.unitSawtoothSeq_zero`,
  `Filter.unitSawtoothSeq_one`, `Filter.isConnected_setOf_mapClusterPt_unitSawtoothSeq`,
  `Filter.setOf_mapClusterPt_unitSawtoothSeq_eq_Icc`,
  `Filter.not_isPreconnected_setOf_mapClusterPt_neg_one_pow`: nontrivial positive and negative
  sharpness witnesses on $\mathbb{R}$.

## References

* Vance Faber, Jarek Liesen, Jörg Liesen, Petr Tichý, *On the cyclic limiting behavior of the
  restarted Arnoldi algorithm for real symmetric matrices with restart length $s=2$*,
  arXiv:2610.16492 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Topology

namespace Filter

/-! ### General Topological Cluster-Set Properties -/

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X}

/-- The cluster set of a sequence `u : ℕ → X` is the intersection of the closures of its tails
from any starting index `a : ℕ`. -/
theorem setOf_mapClusterPt_atTop_eq_iInter (a : ℕ) :
    {x | MapClusterPt x atTop u} =
      ⋂ N : {N : ℕ // a ≤ N}, closure (u '' Set.Ici (N : ℕ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, mapClusterPt_atTop_iff_forall_mem_closure, Set.mem_iInter,
    Subtype.forall]
  refine ⟨fun h N _ ↦ h N, fun h N ↦ ?_⟩
  exact closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left N a)))
    (h (max N a) (le_max_right N a))

/-- The cluster set of a sequence `u : ℕ → X` is the intersection of the closures of all tails
`u '' Set.Ici N`. -/
theorem setOf_mapClusterPt_atTop_nat_eq_iInter :
    {x | MapClusterPt x atTop u} = ⋂ N : ℕ, closure (u '' Set.Ici N) := by
  ext x
  simp only [Set.mem_ofPred_eq, mapClusterPt_atTop_iff_forall_mem_closure, Set.mem_iInter]

/-- The cluster set of a sequence `u : ℕ → X` is closed. -/
theorem isClosed_setOf_mapClusterPt_atTop :
    IsClosed {x | MapClusterPt x atTop u} :=
  isClosed_setOfPred_clusterPt

/-- If `u` eventually lies in a closed set `K`, then every cluster point of `u` belongs to `K`. -/
theorem setOf_mapClusterPt_atTop_subset_of_isClosed {K : Set X} (hK : IsClosed K)
    (hu : ∀ᶠ n in atTop, u n ∈ K) :
    {x | MapClusterPt x atTop u} ⊆ K :=
  fun _ hx ↦ hK.mem_of_mapClusterPt hx hu

/-- In a Hausdorff space, if `u` eventually lies in a compact set `K`, then its cluster set is
compact. -/
theorem isCompact_setOf_mapClusterPt_atTop [T2Space X] {K : Set X} (hK : IsCompact K)
    (hu : ∀ᶠ n in atTop, u n ∈ K) :
    IsCompact {x | MapClusterPt x atTop u} :=
  hK.of_isClosed_subset isClosed_setOf_mapClusterPt_atTop
    (setOf_mapClusterPt_atTop_subset_of_isClosed hK.isClosed hu)

/-- If `u` eventually lies in a compact set `K`, then `u` has at least one cluster point. -/
theorem nonempty_setOf_mapClusterPt_atTop {K : Set X} (hK : IsCompact K)
    (hu : ∀ᶠ n in atTop, u n ∈ K) :
    {x | MapClusterPt x atTop u}.Nonempty :=
  let ⟨x, _, hx⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hu)
  ⟨x, hx⟩

/-- In a Hausdorff space, if `u` eventually lies in a compact set `K` and has at most one cluster
point, then `u` converges to a point of `K`. -/
theorem tendsto_atTop_of_isCompact_of_subsingleton_mapClusterPt [T2Space X] {K : Set X}
    (hK : IsCompact K) (hu : ∀ᶠ n in atTop, u n ∈ K)
    (hsub : {x | MapClusterPt x atTop u}.Subsingleton) :
    ∃ x ∈ K, Tendsto u atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := nonempty_setOf_mapClusterPt_atTop hK hu
  have hxK : x ∈ K := setOf_mapClusterPt_atTop_subset_of_isClosed hK.isClosed hu hx
  exact ⟨x, hxK, hK.tendsto_nhds_of_unique_mapClusterPt hu fun _ _ hy ↦ hsub hy hx⟩

/-- If `z` is a cluster point of `u` and `T` is continuous at `z`, then `T z` is a cluster point of
`fun n ↦ T (u n)`. -/
theorem mapClusterPt_comp_of_continuousAt {Y : Type*} [TopologicalSpace Y] {T : X → Y} {z : X}
    (hz : MapClusterPt z atTop u) (hT : ContinuousAt T z) :
    MapClusterPt (T z) atTop (fun n ↦ T (u n)) :=
  hz.continuousAt_comp hT

end TopologicalSpace

/-! ### Metric-Space Connectedness and Convergence -/

section MetricSpace

variable {X : Type*} [MetricSpace X]

/-- If `z` is a cluster point of `u` and `dist (v n) (u n) → 0`, then `z` is also a cluster point
of `v`. -/
theorem mapClusterPt_of_tendsto_dist {u v : ℕ → X} {z : X}
    (hz : MapClusterPt z atTop u) (hdist : Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0)) :
    MapClusterPt z atTop v := by
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  have hfreq : ∃ᶠ n in atTop, u n ∈ Metric.ball z (ε / 2) :=
    Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mp hz (ε / 2) (half_pos hε)
  have hev : ∀ᶠ n in atTop, dist (v n) (u n) < ε / 2 := by
    filter_upwards [hdist.eventually (gt_mem_nhds (half_pos hε))] with n hn
    exact hn
  exact (hfreq.and_eventually hev).mono fun n ⟨hun, hvn⟩ ↦ by
    rw [Metric.mem_ball] at hun ⊢
    exact (dist_triangle (v n) (u n) z).trans_lt (by linarith)

/-- If `z` is a cluster point of `u`, `T` is continuous at `z`, and `dist (T (u n)) (u n) → 0`,
then `T z = z`. -/
theorem eq_of_mapClusterPt_of_tendsto_dist {u : ℕ → X} {T : X → X} {z : X}
    (hz : MapClusterPt z atTop u) (hdist : Tendsto (fun n ↦ dist (T (u n)) (u n)) atTop (𝓝 0))
    (hT : ContinuousAt T z) :
    T z = z := by
  refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hT (ε / 3) (by positivity)
  have hfreq : ∃ᶠ n in atTop, u n ∈ Metric.ball z (min δ (ε / 3)) :=
    Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mp hz (min δ (ε / 3))
      (lt_min hδ (by positivity))
  have hev : ∀ᶠ n in atTop, dist (T (u n)) (u n) < ε / 3 :=
    hdist.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hun, hstep⟩ := (hfreq.and_eventually hev).exists
  rw [Metric.mem_ball, lt_min_iff] at hun
  have hTz : dist (T z) (T (u n)) < ε / 3 := by
    rw [dist_comm]
    exact hcont hun.1
  calc
    dist (T z) z ≤ dist (T z) (T (u n)) + dist (T (u n)) (u n) + dist (u n) z :=
      dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hTz hstep) hun.2
    _ = ε := by ring

/-- If a sequence `u` in a metric space eventually stays in a compact set `K` and satisfies
`dist (u (n + 1)) (u n) → 0`, then its cluster set `{x | MapClusterPt x atTop u}` is connected. -/
theorem isConnected_setOf_mapClusterPt_atTop {K : Set X} {u : ℕ → X}
    (hK : IsCompact K) (hmaps : ∀ᶠ n in atTop, u n ∈ K)
    (hstep : Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0)) :
    IsConnected {x | MapClusterPt x atTop u} := by
  let Ω : Set X := {x | MapClusterPt x atTop u}
  refine ⟨nonempty_setOf_mapClusterPt_atTop hK hmaps, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_setOf_mapClusterPt_atTop]
  intro A B hA hB hΩAB hAB
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨x, hxΩ, hxA⟩ := Set.not_subset.mp hnot.1
  obtain ⟨y, hyΩ, hyB⟩ := Set.not_subset.mp hnot.2
  have hxB : x ∈ B := (hΩAB hxΩ).resolve_left hxA
  have hyA : y ∈ A := (hΩAB hyΩ).resolve_right hyB
  have hΩC : IsCompact Ω := isCompact_setOf_mapClusterPt_atTop hK hmaps
  have hC₁ : IsCompact (Ω ∩ A) := hΩC.inter_right hA
  have hC₂ : IsCompact (Ω ∩ B) := hΩC.inter_right hB
  have hdisj : Disjoint (Ω ∩ A) (Ω ∩ B) := hAB.mono inter_subset_right inter_subset_right
  obtain ⟨δ, hδ, hthick⟩ := hdisj.exists_thickenings hC₁ hC₂.isClosed
  let U : Set X := Metric.thickening (δ / 2) (Ω ∩ A)
  let V : Set X := Metric.thickening (δ / 2) (Ω ∩ B)
  have hU : IsOpen U := Metric.isOpen_thickening
  have hV : IsOpen V := Metric.isOpen_thickening
  have hΩUV : Ω ⊆ U ∪ V := fun z hz ↦
    (hΩAB hz).elim
      (fun hzA ↦ Or.inl (Metric.self_subset_thickening (half_pos hδ) _ ⟨hz, hzA⟩))
      (fun hzB ↦ Or.inr (Metric.self_subset_thickening (half_pos hδ) _ ⟨hz, hzB⟩))
  have hev_UV : ∀ᶠ n in atTop, u n ∈ U ∪ V :=
    (hK.tendsto_nhdsSet_of_mapClusterPt hmaps (fun _ _ hx ↦ hx)).eventually
      ((hU.union hV).mem_nhdsSet.mpr hΩUV)
  have hev_step : ∀ᶠ n in atTop, dist (u (n + 1)) (u n) < δ / 2 :=
    hstep.eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_UV.and hev_step)
  have hfreqU : ∃ᶠ n in atTop, u n ∈ U :=
    mapClusterPt_iff_frequently.mp hyΩ U
      (hU.mem_nhds (Metric.self_subset_thickening (half_pos hδ) _ ⟨hyΩ, hyA⟩))
  have hfreqV : ∃ᶠ n in atTop, u n ∈ V :=
    mapClusterPt_iff_frequently.mp hxΩ V
      (hV.mem_nhds (Metric.self_subset_thickening (half_pos hδ) _ ⟨hxΩ, hxB⟩))
  obtain ⟨n₁, hn₁N, hn₁U⟩ := frequently_atTop.mp hfreqU N
  have hUV_sep : ∀ p ∈ U, ∀ q ∈ V, δ / 2 ≤ dist p q := fun p hp q hq ↦ by
    by_contra! hlt
    obtain ⟨a, ha, hpa⟩ := Metric.mem_thickening_iff.mp hp
    have hq_thick : q ∈ Metric.thickening δ (Ω ∩ A) :=
      Metric.mem_thickening_iff.mpr ⟨a, ha, by
        calc
          dist q a ≤ dist q p + dist p a := dist_triangle _ _ _
          _ = dist p q + dist p a := by rw [dist_comm q p]
          _ < δ / 2 + δ / 2 := add_lt_add hlt hpa
          _ = δ := add_halves δ⟩
    have hq_thick' : q ∈ Metric.thickening δ (Ω ∩ B) :=
      Metric.thickening_mono (half_le_self hδ.le) _ hq
    exact Set.disjoint_left.mp hthick hq_thick hq_thick'
  have hstayU : ∀ k : ℕ, u (n₁ + k) ∈ U := by
    intro k
    induction k with
    | zero => simpa using hn₁U
    | succ k ih =>
      have hkN : N ≤ n₁ + k := hn₁N.trans (Nat.le_add_right n₁ k)
      have hmem := (hN (n₁ + k + 1) (hkN.trans (Nat.le_succ _))).1
      rcases hmem with hU' | hV'
      · exact hU'
      · exfalso
        have hsep : δ / 2 ≤ dist (u (n₁ + k)) (u (n₁ + k + 1)) := hUV_sep _ ih _ hV'
        rw [dist_comm] at hsep
        exact (hN (n₁ + k) hkN).2.not_ge hsep
  obtain ⟨n₂, hn₂, hn₂V⟩ := frequently_atTop.mp hfreqV n₁
  have hn₂U : u n₂ ∈ U := by
    have heq : n₁ + (n₂ - n₁) = n₂ := Nat.add_sub_cancel' hn₂
    simpa [heq] using hstayU (n₂ - n₁)
  have hsep : δ / 2 ≤ dist (u n₂) (u n₂) := hUV_sep _ hn₂U _ hn₂V
  rw [dist_self] at hsep
  linarith

/-- If a sequence `u` in a metric space eventually stays in a compact set `K`, satisfies
`dist (u (n + 1)) (u n) → 0`, and has a finite cluster set, then `u` converges to a point of
`K`. -/
theorem exists_tendsto_atTop_of_setOf_mapClusterPt_finite {K : Set X} {u : ℕ → X}
    (hK : IsCompact K) (hmaps : ∀ᶠ n in atTop, u n ∈ K)
    (hstep : Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0))
    (hfin : {x | MapClusterPt x atTop u}.Finite) :
    ∃ x ∈ K, Tendsto u atTop (𝓝 x) := by
  have hconn := isConnected_setOf_mapClusterPt_atTop hK hmaps hstep
  have hsub : {x | MapClusterPt x atTop u}.Subsingleton := by
    intro x hx y hy
    have hpre := (isPreconnected_iff_subset_of_fully_disjoint_closed
      isClosed_setOf_mapClusterPt_atTop).mp hconn.isPreconnected
    have hcov :
        {z | MapClusterPt z atTop u} ⊆ ({x} : Set X) ∪ ({z | MapClusterPt z atTop u} \ {x}) :=
      fun z hz ↦ by by_cases hzx : z = x <;> simp [hz, hzx]
    have hchoice := hpre ({x} : Set X) ({z | MapClusterPt z atTop u} \ {x})
      isClosed_singleton (hfin.subset sdiff_subset).isClosed hcov disjoint_sdiff_self_right
    rcases hchoice with h1 | h2
    · exact (h1 hy).symm
    · exfalso
      exact (h2 hx).2 rfl
  exact tendsto_atTop_of_isCompact_of_subsingleton_mapClusterPt hK hmaps hsub

end MetricSpace

/-! ### Concrete Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section RealWitnesses

/-- A deterministic discrete sawtooth sequence in `[0, 1]` whose step length
`1 / (2 * Nat.sqrt n + 1)` tends to `0` while visiting `0` at `(2k)^2` and `1` at `(2k + 1)^2`. -/
@[expose] noncomputable def unitSawtoothSeq (n : ℕ) : ℝ :=
  let m := Nat.sqrt n
  let q : ℝ := ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)
  if Even m then q else 1 - q

/-- Definitional unfolding of `Filter.unitSawtoothSeq`. -/
theorem unitSawtoothSeq_def (n : ℕ) :
    unitSawtoothSeq n =
      if Even (Nat.sqrt n) then
        ((n - (Nat.sqrt n) ^ 2 : ℕ) : ℝ) / (2 * (Nat.sqrt n : ℝ) + 1)
      else
        1 - ((n - (Nat.sqrt n) ^ 2 : ℕ) : ℝ) / (2 * (Nat.sqrt n : ℝ) + 1) :=
  rfl

/-- Evaluation of `Filter.unitSawtoothSeq` at `0`. -/
@[simp]
theorem unitSawtoothSeq_zero : unitSawtoothSeq 0 = 0 := by
  simp [unitSawtoothSeq_def]

/-- Evaluation of `Filter.unitSawtoothSeq` at `1`. -/
@[simp]
theorem unitSawtoothSeq_one : unitSawtoothSeq 1 = 1 := by
  simp [unitSawtoothSeq_def]

private lemma sqrt_sq_eq (m : ℕ) : Nat.sqrt (m ^ 2) = m := by
  rw [pow_two]
  exact Nat.sqrt_eq m

private lemma sqrt_eq_of_sq_le_lt {n m : ℕ} (hle : m ^ 2 ≤ n) (hlt : n < (m + 1) ^ 2) :
    Nat.sqrt n = m := by
  apply le_antisymm
  · rw [← Nat.lt_succ_iff, Nat.sqrt_lt']
    simpa [pow_two] using hlt
  · rw [Nat.le_sqrt]
    simpa [pow_two] using hle

/-- Evaluation of `Filter.unitSawtoothSeq` at even squares `(2 * k) ^ 2`. -/
theorem unitSawtoothSeq_even_sq (k : ℕ) : unitSawtoothSeq ((2 * k) ^ 2) = 0 := by
  simp [unitSawtoothSeq_def]

/-- Evaluation of `Filter.unitSawtoothSeq` at odd squares `(2 * k + 1) ^ 2`. -/
theorem unitSawtoothSeq_odd_sq (k : ℕ) : unitSawtoothSeq ((2 * k + 1) ^ 2) = 1 := by
  have hnot : ¬ Even (2 * k + 1) := by
    rw [Nat.even_add_one]
    exact not_not.mpr (even_two_mul k)
  simp [unitSawtoothSeq_def, hnot]

/-- Every term of `Filter.unitSawtoothSeq` lies in `[0, 1]`. -/
theorem unitSawtoothSeq_mem_Icc_zero_one (n : ℕ) :
    unitSawtoothSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  set m := Nat.sqrt n
  have hm_le : m ^ 2 ≤ n := by
    simpa [pow_two] using Nat.sqrt_le n
  have hn_lt : n < (m + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt n
  have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have hdiff_le : n - m ^ 2 ≤ 2 * m := by omega
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hq0 : 0 ≤ ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) := by positivity
  have hq1 : ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hcast : ((n - m ^ 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hdiff_le
    linarith
  rw [unitSawtoothSeq_def]
  change (if Even m then _ else _) ∈ Set.Icc (0 : ℝ) 1
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Exact step distance of `Filter.unitSawtoothSeq`. -/
theorem dist_unitSawtoothSeq_succ (n : ℕ) :
    dist (unitSawtoothSeq (n + 1)) (unitSawtoothSeq n) = 1 / (2 * (Nat.sqrt n : ℝ) + 1) := by
  set m := Nat.sqrt n
  have hm_le : m ^ 2 ≤ n := by
    simpa [pow_two] using Nat.sqrt_le n
  have hn_lt : n < (m + 1) ^ 2 := by
    simpa [pow_two] using Nat.lt_succ_sqrt n
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [Real.dist_eq, unitSawtoothSeq_def, unitSawtoothSeq_def]
  change |(if Even (Nat.sqrt (n + 1)) then _ else _) -
      (if Even m then ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)
       else 1 - ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1))| = _
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hn_lt) with hlt | heq
  · have hsqrt : Nat.sqrt (n + 1) = m :=
      sqrt_eq_of_sq_le_lt (hm_le.trans (Nat.le_succ n)) hlt
    have hsub : n + 1 - m ^ 2 = (n - m ^ 2) + 1 := by omega
    rw [hsqrt, hsub, Nat.cast_add, Nat.cast_one]
    by_cases heven : Even m
    · simp only [heven, ↓reduceIte]
      have hdiff : ((n - m ^ 2 : ℕ) + (1 : ℝ)) / (2 * (m : ℝ) + 1) -
          ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1) = 1 / (2 * (m : ℝ) + 1) := by ring
      rw [hdiff, abs_of_pos (one_div_pos.mpr hden_pos)]
    · simp only [heven, ↓reduceIte]
      have hdiff : (1 - ((n - m ^ 2 : ℕ) + (1 : ℝ)) / (2 * (m : ℝ) + 1)) -
          (1 - ((n - m ^ 2 : ℕ) : ℝ) / (2 * (m : ℝ) + 1)) = -(1 / (2 * (m : ℝ) + 1)) := by ring
      rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hden_pos)]
  · rw [Nat.succ_eq_add_one] at heq
    have hsqrt : Nat.sqrt (n + 1) = m + 1 := by
      rw [heq, sqrt_sq_eq]
    have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    have hn_sub : n - m ^ 2 = 2 * m := by omega
    rw [hsqrt, heq, Nat.sub_self, Nat.cast_zero, zero_div, hn_sub]
    push_cast
    by_cases heven : Even m
    · have hnot : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [heven, hnot, ↓reduceIte, sub_zero]
      have hdiff : 1 - (2 * (m : ℝ)) / (2 * (m : ℝ) + 1) = 1 / (2 * (m : ℝ) + 1) := by
        field_simp
        ring
      rw [hdiff, abs_of_pos (one_div_pos.mpr hden_pos)]
    · have heven' : Even (m + 1) := Nat.even_add_one.mpr heven
      simp only [heven, heven', ↓reduceIte]
      have hdiff : 0 - (1 - (2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) = -(1 / (2 * (m : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hden_pos)]

/-- The step distances of `Filter.unitSawtoothSeq` tend to `0`. -/
theorem tendsto_dist_unitSawtoothSeq_succ :
    Tendsto (fun n ↦ dist (unitSawtoothSeq (n + 1)) (unitSawtoothSeq n)) atTop (𝓝 0) := by
  simp_rw [dist_unitSawtoothSeq_succ]
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨K ^ 2, fun n hn ↦ ?_⟩
    simpa [sqrt_sq_eq] using Nat.sqrt_le_sqrt hn
  have hcast : Tendsto (fun n : ℕ ↦ 2 * (Nat.sqrt n : ℝ) + 1) atTop atTop := by
    have hreal : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds)
    exact hreal.comp hsqrt
  exact tendsto_const_nhds.div_atTop hcast

/-- The cluster set of `Filter.unitSawtoothSeq` is `[0, 1]`. -/
theorem setOf_mapClusterPt_unitSawtoothSeq_eq_Icc :
    {x | MapClusterPt x atTop unitSawtoothSeq} = Set.Icc (0 : ℝ) 1 := by
  have hmem01 : ∀ n, unitSawtoothSeq n ∈ Set.Icc (0 : ℝ) 1 := unitSawtoothSeq_mem_Icc_zero_one
  have hsub : {x | MapClusterPt x atTop unitSawtoothSeq} ⊆ Set.Icc (0 : ℝ) 1 :=
    setOf_mapClusterPt_atTop_subset_of_isClosed isClosed_Icc (Eventually.of_forall hmem01)
  have h0 : (0 : ℝ) ∈ {x | MapClusterPt x atTop unitSawtoothSeq} := by
    have hcomp : Tendsto (fun k : ℕ ↦ (2 * k) ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      refine ⟨K, fun k hk ↦ ?_⟩
      calc
        K ≤ k := hk
        _ ≤ 2 * k := by omega
        _ ≤ (2 * k) * (2 * k) := Nat.le_mul_self _
        _ = (2 * k) ^ 2 := (pow_two _).symm
    have hlim : Tendsto (unitSawtoothSeq ∘ fun k : ℕ ↦ (2 * k) ^ 2) atTop (𝓝 0) := by
      have heq : (unitSawtoothSeq ∘ fun k : ℕ ↦ (2 * k) ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext k
        exact unitSawtoothSeq_even_sq k
      rw [heq]
      exact tendsto_const_nhds
    exact hlim.mapClusterPt.of_comp hcomp
  have h1 : (1 : ℝ) ∈ {x | MapClusterPt x atTop unitSawtoothSeq} := by
    have hcomp : Tendsto (fun k : ℕ ↦ (2 * k + 1) ^ 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      refine ⟨K, fun k hk ↦ ?_⟩
      calc
        K ≤ k := hk
        _ ≤ 2 * k + 1 := by omega
        _ ≤ (2 * k + 1) * (2 * k + 1) := Nat.le_mul_self _
        _ = (2 * k + 1) ^ 2 := (pow_two _).symm
    have hlim : Tendsto (unitSawtoothSeq ∘ fun k : ℕ ↦ (2 * k + 1) ^ 2) atTop (𝓝 1) := by
      have heq : (unitSawtoothSeq ∘ fun k : ℕ ↦ (2 * k + 1) ^ 2) = fun _ ↦ (1 : ℝ) := by
        ext k
        exact unitSawtoothSeq_odd_sq k
      rw [heq]
      exact tendsto_const_nhds
    exact hlim.mapClusterPt.of_comp hcomp
  have hconn := isConnected_setOf_mapClusterPt_atTop isCompact_Icc (Eventually.of_forall hmem01)
    tendsto_dist_unitSawtoothSeq_succ
  exact subset_antisymm hsub (hconn.isPreconnected.ordConnected.out h0 h1)

/-- Positive non-vacuity witness on `ℝ`: `Filter.unitSawtoothSeq` remains in the compact interval
`[-1, 1]` with `dist (u (n + 1)) (u n) → 0`, its cluster set is connected and contains both `0`
and `1` (hence is not a subsingleton, and the sequence does not converge). -/
theorem isConnected_setOf_mapClusterPt_unitSawtoothSeq :
    (∀ n, unitSawtoothSeq n ∈ Set.Icc (-1 : ℝ) 1) ∧
      Tendsto (fun n ↦ dist (unitSawtoothSeq (n + 1)) (unitSawtoothSeq n)) atTop (𝓝 0) ∧
      IsConnected {x | MapClusterPt x atTop unitSawtoothSeq} ∧
      (0 : ℝ) ∈ {x | MapClusterPt x atTop unitSawtoothSeq} ∧
      (1 : ℝ) ∈ {x | MapClusterPt x atTop unitSawtoothSeq} := by
  refine ⟨fun n ↦ ?_, tendsto_dist_unitSawtoothSeq_succ, ?_, ?_, ?_⟩
  · have h := unitSawtoothSeq_mem_Icc_zero_one n
    exact ⟨by linarith [h.1], h.2⟩
  · rw [setOf_mapClusterPt_unitSawtoothSeq_eq_Icc]
    exact isConnected_Icc (by norm_num)
  · rw [setOf_mapClusterPt_unitSawtoothSeq_eq_Icc]
    norm_num
  · rw [setOf_mapClusterPt_unitSawtoothSeq_eq_Icc]
    norm_num

/-- Negative sharpness witness on `ℝ`: the alternating sequence `n ↦ (-1 : ℝ) ^ n` stays in the
compact set `{-1, 1}`, yet its cluster set equals `{-1, 1}` and is not preconnected, demonstrating
that `Tendsto (fun n ↦ dist (u (n + 1)) (u n)) atTop (𝓝 0)` cannot be omitted in
`Filter.isConnected_setOf_mapClusterPt_atTop`. -/
theorem not_isPreconnected_setOf_mapClusterPt_neg_one_pow :
    (∀ n : ℕ, (-1 : ℝ) ^ n ∈ ({-1, 1} : Set ℝ)) ∧
      {x | MapClusterPt x atTop (fun n : ℕ ↦ (-1 : ℝ) ^ n)} = ({-1, 1} : Set ℝ) ∧
      ¬ IsPreconnected {x | MapClusterPt x atTop (fun n : ℕ ↦ (-1 : ℝ) ^ n)} := by
  let v : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hv_mem : ∀ n : ℕ, v n ∈ ({-1, 1} : Set ℝ) := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · right
      simp [v, ← two_mul, pow_mul]
    · left
      simp [v, pow_add, pow_mul]
  have hv_eq : {x | MapClusterPt x atTop v} = ({-1, 1} : Set ℝ) := by
    refine subset_antisymm
      (setOf_mapClusterPt_atTop_subset_of_isClosed
        (Set.toFinite ({-1, 1} : Set ℝ)).isClosed (Eventually.of_forall hv_mem))
      ?_
    intro x hx
    rcases hx with rfl | rfl
    · have hcomp : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        exact fun K ↦ ⟨K, fun k hk ↦ by omega⟩
      have hlim : Tendsto (v ∘ fun k : ℕ ↦ 2 * k + 1) atTop (𝓝 (-1)) := by
        have heq : (v ∘ fun k : ℕ ↦ 2 * k + 1) = fun _ ↦ (-1 : ℝ) := by
          ext k
          simp [v, pow_add, pow_mul]
        rw [heq]
        exact tendsto_const_nhds
      exact hlim.mapClusterPt.of_comp hcomp
    · have hcomp : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop := by
        rw [tendsto_atTop_atTop]
        exact fun K ↦ ⟨K, fun k hk ↦ by omega⟩
      have hlim : Tendsto (v ∘ fun k : ℕ ↦ 2 * k) atTop (𝓝 1) := by
        have heq : (v ∘ fun k : ℕ ↦ 2 * k) = fun _ ↦ (1 : ℝ) := by
          ext k
          simp [v, pow_mul]
        rw [heq]
        exact tendsto_const_nhds
      exact hlim.mapClusterPt.of_comp hcomp
  refine ⟨hv_mem, hv_eq, ?_⟩
  rw [hv_eq]
  intro hpre
  have h0 : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) :=
    hpre.ordConnected.out (by simp : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ))
      (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ)) ⟨by norm_num, by norm_num⟩
  norm_num at h0

end RealWitnesses

end Filter

end
