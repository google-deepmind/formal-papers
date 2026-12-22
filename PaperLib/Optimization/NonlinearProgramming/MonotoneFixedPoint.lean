module

public import PaperLib.Optimization.TrustRegion.ClusterSet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Meyer's Monotone Fixed-Point Convergence Theorem

Global convergence theory for deterministic iterative optimization algorithms governed by a
continuous descent map on a compact metric set (Meyer 1976, Theorem 3.1):

Given a compact set `K`, a continuous self-map `S : X → X` on `K`, and a continuous objective
`f : X → ℝ` on `K` satisfying the strict monotonicity condition `S z ≠ z → f (S z) < f z` on `K`,
every orbit `x (k + 1) = S (x k)` initialized at `x 0 ∈ K` satisfies:

1. **Orbit invariance and objective monotonicity**: `x k ∈ K` for all `k`
   (`Optimization.orbit_mem_of_mapsTo`), `k ↦ f (x k)` is antitone
   (`Optimization.antitone_eval_orbit`), and `f (x k)` converges to a finite limit `fStar` equal
   to `f y` at every cluster point `y ∈ clusterSet x`
   (`Optimization.exists_tendsto_eval_orbit`).
2. **Fixed-point inclusion and vanishing steps**: every sequential cluster point of `(x k)` lies
   in `K` and is a fixed point of `S` (`Optimization.eq_fixedPt_of_mem_clusterSet`), and
   successive step distances vanish: `dist (x (k + 1)) (x k) → 0`
   (`Optimization.tendsto_dist_succ_zero_of_strictMono`).
3. **Full convergence dichotomy and isolated fixed points**: combining vanishing steps with
   Ostrowski's connectedness theorem
   (`Optimization.isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ`), `clusterSet x` is
   nonempty, compact, connected, and contained in `{y ∈ K | S y = y}`, yielding either convergence
   of the full sequence to a fixed point or a nontrivial continuum of fixed points
   (`Optimization.meyer_monotone_convergence`), together with full-sequence convergence
   corollaries for isolated and unique fixed points
   (`Optimization.tendsto_of_isolated_mem_clusterSet_strictMono`,
   `Optimization.tendsto_of_unique_fixedPt_strictMono`).

## Main declarations

- `Optimization.orbit_mem_of_mapsTo`, `Optimization.antitone_eval_orbit`,
  `Optimization.exists_tendsto_eval_orbit`, `Optimization.eq_fixedPt_of_mem_clusterSet`,
  `Optimization.tendsto_dist_succ_zero_of_strictMono`, `Optimization.meyer_monotone_convergence`.
- `Optimization.tendsto_of_isolated_mem_clusterSet_strictMono`,
  `Optimization.tendsto_of_unique_fixedPt_strictMono`.

## References

* Brayan M. Shali, Henk J. van Waarde, *Kernel-based identification of nonlinear
  port-Hamiltonian systems*, arXiv:2606.12163 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### Orbit invariance and objective monotonicity -/

section OrbitMonotonicity

variable {X : Type*}

/-- Every iterate of an orbit `x (k + 1) = S (x k)` initialized in `K` remains in `K` whenever
`S` maps `K` into `K`. -/
theorem orbit_mem_of_mapsTo {K : Set X} {S : X → X} (hSK : ∀ z ∈ K, S z ∈ K) {x : ℕ → X}
    (hx0 : x 0 ∈ K) (hxstep : ∀ k, x (k + 1) = S (x k)) : ∀ k, x k ∈ K := by
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [hxstep k]
    exact hSK (x k) ih

/-- Under strict monotonicity off fixed points, the objective sequence `k ↦ f (x k)` along an
orbit in `K` is antitone. -/
theorem antitone_eval_orbit {K : Set X} {S : X → X} (hSK : ∀ z ∈ K, S z ∈ K) {f : X → ℝ}
    (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X} (hx0 : x 0 ∈ K)
    (hxstep : ∀ k, x (k + 1) = S (x k)) : Antitone (fun k ↦ f (x k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [hxstep k]
  rcases eq_or_ne (S (x k)) (x k) with heq | hne
  · rw [heq]
  · exact (hmono (x k) (orbit_mem_of_mapsTo hSK hx0 hxstep k) hne).le

end OrbitMonotonicity

/-! ### Objective limits and fixed points in Hausdorff spaces -/

section HausdorffFixedPoints

private lemma mapClusterPt_comp_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set X} {x : ℕ → X} {g : X → Y} {y : X}
    (hmem : ∀ k, x k ∈ K) (hyK : y ∈ K) (hg : ContinuousOn g K) (hy : y ∈ clusterSet x) :
    MapClusterPt (g y) atTop (fun k ↦ g (x k)) := by
  have hle : 𝓝 y ⊓ map x atTop ≤ 𝓝[K] y ⊓ map x atTop :=
    le_inf (le_inf inf_le_left
      (inf_le_right.trans (tendsto_principal.mpr (Eventually.of_forall hmem)))) inf_le_right
  have hy_ne : NeBot (𝓝 y ⊓ map x atTop) := hy
  have hne : NeBot (𝓝[K] y ⊓ map x atTop) := hy_ne.mono hle
  exact (hne.map g).mono (Filter.map_inf_le.trans (inf_le_inf (hg y hyK).tendsto le_rfl))

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff space, if `f` is continuous on a compact `S`-invariant set `K` and strictly
decreases at non-fixed points in `K`, then `f (x k)` converges to a real value `fStar` attained at
every cluster point of `x`. -/
theorem exists_tendsto_eval_orbit {K : Set X} {S : X → X} (hK : IsCompact K)
    (hSK : ∀ z ∈ K, S z ∈ K) {f : X → ℝ} (hfcont : ContinuousOn f K)
    (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X} (hx0 : x 0 ∈ K)
    (hxstep : ∀ k, x (k + 1) = S (x k)) :
    ∃ fStar : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) ∧ ∀ y ∈ clusterSet x, f y = fStar := by
  have hmem := orbit_mem_of_mapsTo hSK hx0 hxstep
  have hanti := antitone_eval_orbit hSK hmono hx0 hxstep
  obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hfcont).bddBelow
  have hbdd : BddBelow (Set.range fun k ↦ f (x k)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hm ⟨x k, hmem k, rfl⟩
  have hlim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (⨅ k, f (x k))) :=
    tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ k, f (x k), hlim, fun y hy ↦ ?_⟩
  have hyK : y ∈ K :=
    clusterSet_subset_of_eventually_mem hK.isClosed (Eventually.of_forall hmem) hy
  have hcl := mapClusterPt_comp_continuousOn hmem hyK hfcont hy
  exact eq_of_nhds_neBot (hcl.clusterPt.mono hlim)

/-- In a Hausdorff space, every cluster point of an orbit generated by a continuous self-map `S`
on a compact set `K` with a continuous strictly monotone descent function `f` lies in `K` and is a
fixed point of `S`. -/
theorem eq_fixedPt_of_mem_clusterSet {K : Set X} {S : X → X} (hK : IsCompact K)
    (hSK : ∀ z ∈ K, S z ∈ K) (hScont : ContinuousOn S K) {f : X → ℝ}
    (hfcont : ContinuousOn f K) (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X}
    (hx0 : x 0 ∈ K) (hxstep : ∀ k, x (k + 1) = S (x k)) :
    ∀ y ∈ clusterSet x, y ∈ K ∧ S y = y := by
  have hmem := orbit_mem_of_mapsTo hSK hx0 hxstep
  obtain ⟨fStar, _, hfcluster⟩ := exists_tendsto_eval_orbit hK hSK hfcont hmono hx0 hxstep
  intro y hy
  have hyK : y ∈ K :=
    clusterSet_subset_of_eventually_mem hK.isClosed (Eventually.of_forall hmem) hy
  refine ⟨hyK, ?_⟩
  by_contra hne
  have hlt : f (S y) < f y := hmono y hyK hne
  have hSy_succ : MapClusterPt (S y) atTop (fun k ↦ x (k + 1)) := by
    have hstep_eq : (fun k ↦ x (k + 1)) = fun k ↦ S (x k) := funext hxstep
    rw [hstep_eq]
    exact mapClusterPt_comp_continuousOn hmem hyK hScont hy
  have hSy_cl : S y ∈ clusterSet x :=
    hSy_succ.of_comp (tendsto_add_atTop_nat 1)
  have hfy : f y = fStar := hfcluster y hy
  have hfSy : f (S y) = fStar := hfcluster (S y) hSy_cl
  linarith

end HausdorffFixedPoints

/-! ### Vanishing steps and Meyer's convergence theorem in metric spaces -/

section MetricConvergence

variable {X : Type*} [MetricSpace X]

/-- Under the hypotheses of Meyer's theorem on a metric space, successive step distances
`dist (x (k + 1)) (x k)` tend to `0`. -/
theorem tendsto_dist_succ_zero_of_strictMono {K : Set X} {S : X → X} (hK : IsCompact K)
    (hSK : ∀ z ∈ K, S z ∈ K) (hScont : ContinuousOn S K) {f : X → ℝ}
    (hfcont : ContinuousOn f K) (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X}
    (hx0 : x 0 ∈ K) (hxstep : ∀ k, x (k + 1) = S (x k)) :
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, ε ≤ dist (x (k + 1)) (x k) := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hkN, hle⟩ := hfreq N
    refine ⟨k, hkN, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg (x := x (k + 1)) (y := x k))] using hle
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hmem := orbit_mem_of_mapsTo hSK hx0 hxstep
  obtain ⟨y, hyK, ψ, hψ_mono, hψ_lim⟩ := hK.isSeqCompact fun j ↦ hmem (φ j)
  change Tendsto (fun m ↦ x (φ (ψ m))) atTop (𝓝 y) at hψ_lim
  have hcomp_top : Tendsto (φ ∘ ψ) atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hy_cl : y ∈ clusterSet x := hψ_lim.mapClusterPt.of_comp hcomp_top
  have hy_fix : S y = y :=
    (eq_fixedPt_of_mem_clusterSet hK hSK hScont hfcont hmono hx0 hxstep y hy_cl).2
  have hS_lim : Tendsto (fun m ↦ S (x (φ (ψ m)))) atTop (𝓝 (S y)) :=
    (hScont y hyK).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
        (Eventually.of_forall fun m ↦ hmem (φ (ψ m))))
  have hdist_lim : Tendsto (fun m ↦ dist (x (φ (ψ m) + 1)) (x (φ (ψ m)))) atTop (𝓝 0) := by
    have hstep_lim : Tendsto (fun m ↦ x (φ (ψ m) + 1)) atTop (𝓝 y) := by
      simpa only [hxstep, hy_fix] using hS_lim
    simpa only [dist_self] using hstep_lim.dist hψ_lim
  obtain ⟨m, hm⟩ := Filter.Eventually.exists (hdist_lim.eventually (Iio_mem_nhds hε))
  exact absurd (hφ_ge (ψ m)) hm.not_ge

/-- **Meyer's monotone algorithm convergence theorem** (Meyer 1976, Theorem 3.1): for a continuous
self-map `S` on a compact metric set `K` and a continuous objective `f` strictly decreasing off
fixed points of `S`, every orbit `x (k + 1) = S (x k)` initialized in `K` has a nonempty, compact,
connected cluster-point set contained in `{y ∈ K | S y = y}`, vanishing successive steps
`dist (x (k + 1)) (x k) → 0`, objective convergence `f (x k) → fStar` equal to `f` on
`clusterSet x`, and either full-sequence convergence to a fixed point in `K` or a nontrivial
continuum of cluster points. -/
theorem meyer_monotone_convergence {K : Set X} {S : X → X} (hK : IsCompact K)
    (hSK : ∀ z ∈ K, S z ∈ K) (hScont : ContinuousOn S K) {f : X → ℝ}
    (hfcont : ContinuousOn f K) (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X}
    (hx0 : x 0 ∈ K) (hxstep : ∀ k, x (k + 1) = S (x k)) :
    (clusterSet x).Nonempty ∧
    IsCompact (clusterSet x) ∧
    IsConnected (clusterSet x) ∧
    clusterSet x ⊆ {y ∈ K | S y = y} ∧
    Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) ∧
    (∃ fStar : ℝ, Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) ∧ ∀ y ∈ clusterSet x, f y = fStar) ∧
    ((∃ yStar ∈ K, S yStar = yStar ∧ Tendsto x atTop (𝓝 yStar)) ∨ (clusterSet x).Nontrivial) := by
  have hev : ∀ᶠ k in atTop, x k ∈ K := Eventually.of_forall (orbit_mem_of_mapsTo hSK hx0 hxstep)
  have hne := clusterSet_nonempty_of_isCompact hK hev
  have hcomp := isCompact_clusterSet_of_isCompact hK hev
  have hstep := tendsto_dist_succ_zero_of_strictMono hK hSK hScont hfcont hmono hx0 hxstep
  have hconn := isConnected_clusterSet_of_isCompact_of_tendsto_dist_succ hK hev hstep
  have hfix := eq_fixedPt_of_mem_clusterSet hK hSK hScont hfcont hmono hx0 hxstep
  have hsub : clusterSet x ⊆ {y ∈ K | S y = y} := fun y hy ↦ hfix y hy
  have hval := exists_tendsto_eval_orbit hK hSK hfcont hmono hx0 hxstep
  refine ⟨hne, hcomp, hconn, hsub, hstep, hval, ?_⟩
  rcases Set.subsingleton_or_nontrivial (clusterSet x) with hss | hnt
  · obtain ⟨yStar, hyStar⟩ := hne
    have hEq : clusterSet x = {yStar} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hyStar, fun z hz ↦ hss hz hyStar⟩
    have hyFix := hfix yStar hyStar
    have hlim := (clusterSet_eq_singleton_iff_tendsto_of_isCompact hK hev).mp hEq
    exact Or.inl ⟨yStar, hyFix.1, hyFix.2, hlim⟩
  · exact Or.inr hnt

/-- If a cluster point `yStar` of a Meyer orbit is isolated among the fixed points of `S` in `K`,
then `clusterSet x = {yStar}` and the entire orbit converges to `yStar`. -/
theorem tendsto_of_isolated_mem_clusterSet_strictMono {K : Set X} {S : X → X} (hK : IsCompact K)
    (hSK : ∀ z ∈ K, S z ∈ K) (hScont : ContinuousOn S K) {f : X → ℝ}
    (hfcont : ContinuousOn f K) (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X}
    (hx0 : x 0 ∈ K) (hxstep : ∀ k, x (k + 1) = S (x k)) {yStar : X}
    (hyStar : yStar ∈ clusterSet x) (hisol : ∃ U ∈ 𝓝 yStar, U ∩ {y ∈ K | S y = y} ⊆ {yStar}) :
    yStar ∈ K ∧ S yStar = yStar ∧ clusterSet x = {yStar} ∧ Tendsto x atTop (𝓝 yStar) := by
  have hev : ∀ᶠ k in atTop, x k ∈ K := Eventually.of_forall (orbit_mem_of_mapsTo hSK hx0 hxstep)
  have hstep := tendsto_dist_succ_zero_of_strictMono hK hSK hScont hfcont hmono hx0 hxstep
  have hfix := eq_fixedPt_of_mem_clusterSet hK hSK hScont hfcont hmono hx0 hxstep
  obtain ⟨U, hU_nhds, hU_sub⟩ := hisol
  have hisol_cl : ∃ U ∈ 𝓝 yStar, U ∩ clusterSet x ⊆ {yStar} :=
    ⟨U, hU_nhds, fun y ⟨hyU, hycl⟩ ↦ hU_sub ⟨hyU, hfix y hycl⟩⟩
  obtain ⟨hEq, hlim⟩ :=
    eq_singleton_and_tendsto_of_isolated_mem_clusterSet hK hev hstep hyStar hisol_cl
  exact ⟨(hfix yStar hyStar).1, (hfix yStar hyStar).2, hEq, hlim⟩

/-- If `S` has at most one fixed point `yStar` in `K`, then under Meyer's hypotheses `yStar` is
the unique fixed point of `S` in `K`, `clusterSet x = {yStar}`, and `x` converges to `yStar`. -/
theorem tendsto_of_unique_fixedPt_strictMono {K : Set X} {S : X → X} (hK : IsCompact K)
    (hSK : ∀ z ∈ K, S z ∈ K) (hScont : ContinuousOn S K) {f : X → ℝ}
    (hfcont : ContinuousOn f K) (hmono : ∀ z ∈ K, S z ≠ z → f (S z) < f z) {x : ℕ → X}
    (hx0 : x 0 ∈ K) (hxstep : ∀ k, x (k + 1) = S (x k)) {yStar : X}
    (huniq : ∀ y ∈ K, S y = y → y = yStar) :
    yStar ∈ K ∧ S yStar = yStar ∧ clusterSet x = {yStar} ∧ Tendsto x atTop (𝓝 yStar) := by
  have hev : ∀ᶠ k in atTop, x k ∈ K := Eventually.of_forall (orbit_mem_of_mapsTo hSK hx0 hxstep)
  obtain ⟨hne, _, _, hsub, _⟩ :=
    meyer_monotone_convergence hK hSK hScont hfcont hmono hx0 hxstep
  obtain ⟨y0, hy0⟩ := hne
  have hEq : clusterSet x = {yStar} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨?_, fun y hy ↦ huniq y (hsub hy).1 (hsub hy).2⟩
    rwa [huniq y0 (hsub hy0).1 (hsub hy0).2] at hy0
  have hyStar_mem : yStar ∈ clusterSet x := hEq ▸ Set.mem_singleton yStar
  exact ⟨(hsub hyStar_mem).1, (hsub hyStar_mem).2, hEq,
    (clusterSet_eq_singleton_iff_tendsto_of_isCompact hK hev).mp hEq⟩

end MetricConvergence

end Optimization
