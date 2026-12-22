module

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time LaSalle Invariance Principle and Compact $\omega$-Limit Sets

This module develops discrete-time $\omega$-limit set geometry and the discrete-time LaSalle
invariance principle for forward-invariant compact subsets of Hausdorff topological and pseudometric
spaces, building on `Dynamics.discreteOmegaLimit` from `PaperLib.Topology.Homeomorph.Conjugacy`:

1. **Compact $\omega$-limit basics and complete invariance**
   (`Dynamics.discreteOmegaLimit_subset_of_isCompact_mapsTo`,
   `Dynamics.discreteOmegaLimit_nonempty_of_isCompact_mapsTo`,
   `Dynamics.isCompact_discreteOmegaLimit_of_isCompact_mapsTo`,
   `Dynamics.eventually_mem_of_isOpen_of_discreteOmegaLimit_subset`,
   `Dynamics.mapsTo_discreteOmegaLimit_of_continuousOn`,
   `Dynamics.discreteOmegaLimit_subset_image_of_continuousOn`,
   `Dynamics.image_discreteOmegaLimit_eq_of_continuousOn`): containment, nonemptiness,
   compactness, eventual entrance into open neighborhoods, and complete invariance
   $f(\omega_f(x_0)) = \omega_f(x_0)$ without first-countability assumptions.
2. **Discrete-time LaSalle invariance principle and attraction**
   (`Dynamics.discreteLaSalle_exists_const_on_omegaLimit`,
   `Dynamics.discreteLaSalle_const_along_omegaLimit`,
   `Dynamics.discreteLaSalle_omegaLimit_subset_invariantSet`,
   `Dynamics.tendsto_infDist_of_omegaLimit_subset`, `Dynamics.discreteLaSalle_tendsto_infDist`,
   `Dynamics.tendsto_iterate_of_discreteOmegaLimit_subset_singleton`,
   `Dynamics.discreteLaSalle_tendsto_of_invariantSet_subset_singleton`): constancy of a continuous
   Lyapunov function along $\omega_f(x_0)$, inclusion of $\omega_f(x_0)$ in the largest
   forward-invariant zero-dissipation locus, pseudometric attraction $\mathrm{dist}(f^{[k]}(x_0),
   E) \to 0$, and singleton convergence in general Hausdorff spaces.
3. **Planar limit-cycle witness and hypothesis sharpness**
   (`Dynamics.discreteLaSalle_planarReflection_witness`,
   `Dynamics.discreteOmegaLimit_discontinuousHalfJump_not_mapsTo`,
   `Dynamics.discreteOmegaLimit_addOne_real_eq_empty`): convergence of a planar non-contractive
   orbit to the two-point cycle $\{(0, 1), (0, -1)\}$ on the invariant line $\{y_0 = 0\}$, together
   with discontinuity and non-compactness counterexamples.

## Main declarations

* `Dynamics.discreteOmegaLimit_subset_of_isCompact_mapsTo`,
  `Dynamics.discreteOmegaLimit_nonempty_of_isCompact_mapsTo`,
  `Dynamics.isCompact_discreteOmegaLimit_of_isCompact_mapsTo`,
  `Dynamics.eventually_mem_of_isOpen_of_discreteOmegaLimit_subset`,
  `Dynamics.mapsTo_discreteOmegaLimit_of_continuousOn`,
  `Dynamics.discreteOmegaLimit_subset_image_of_continuousOn`,
  `Dynamics.image_discreteOmegaLimit_eq_of_continuousOn`.
* `Dynamics.discreteLaSalle_tendsto_iInf_and_eq_on_omegaLimit`,
  `Dynamics.discreteLaSalle_exists_const_on_omegaLimit`,
  `Dynamics.discreteLaSalle_const_along_omegaLimit`,
  `Dynamics.discreteLaSalle_omegaLimit_subset_zeroDiff`,
  `Dynamics.discreteLaSalle_omegaLimit_subset_invariantSet`,
  `Dynamics.mapsTo_discreteLaSalle_invariantSet`,
  `Dynamics.subset_discreteLaSalle_invariantSet_of_mapsTo`,
  `Dynamics.tendsto_infDist_of_omegaLimit_subset`,
  `Dynamics.discreteLaSalle_tendsto_infDist`,
  `Dynamics.discreteLaSalle_tendsto_infDist_zeroDiff`,
  `Dynamics.discreteLaSalle_tendsto_infDist_invariantSet`,
  `Dynamics.tendsto_iterate_of_discreteOmegaLimit_subset_singleton`,
  `Dynamics.discreteLaSalle_tendsto_of_invariantSet_subset_singleton`.
* `Dynamics.discreteLaSalle_planarReflection_witness`,
  `Dynamics.discreteOmegaLimit_discontinuousHalfJump_not_mapsTo`,
  `Dynamics.discreteOmegaLimit_addOne_real_eq_empty`.

## References

* Aron Karakai, Jaap Eising, Andrea Martinelli, Florian Dörfler, *Convergence Analysis of
  Distributed Optimization: A Dissipativity Framework*, arXiv:2510.27645 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology

namespace Dynamics

/-! ### Section 1: Compact $\omega$-Limit Basics and Complete Invariance -/

section CompactOmegaLimit

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X} {K : Set X} {x₀ : X}

/-- If $K \subseteq X$ is compact, $f(K) \subseteq K$, and $x_0 \in K$, then the discrete
$\omega$-limit set $\omega_f(x_0)$ is contained in $K$. -/
theorem discreteOmegaLimit_subset_of_isCompact_mapsTo
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hx₀ : x₀ ∈ K) :
    discreteOmegaLimit f x₀ ⊆ K := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  refine (Set.iInter_subset _ 0).trans (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨n, -, rfl⟩
  exact hf_maps.iterate n hx₀

/-- If $K \subseteq X$ is compact, $f(K) \subseteq K$, and $x_0 \in K$, then the discrete
$\omega$-limit set $\omega_f(x_0)$ is nonempty. -/
theorem discreteOmegaLimit_nonempty_of_isCompact_mapsTo
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hx₀ : x₀ ∈ K) :
    (discreteOmegaLimit f x₀).Nonempty := by
  rw [discreteOmegaLimit_def]
  refine nonempty_omegaLimit_of_isCompact_absorbing Filter.atTop (fun n y ↦ f^[n] y) {x₀} hK
    ?_ (singleton_nonempty x₀)
  refine ⟨Set.univ, Filter.univ_mem, closure_minimal ?_ hK.isClosed⟩
  rintro _ ⟨n, -, y, hy, rfl⟩
  obtain rfl := mem_singleton_iff.mp hy
  exact hf_maps.iterate n hx₀

/-- If $K \subseteq X$ is compact, $f(K) \subseteq K$, and $x_0 \in K$, then the discrete
$\omega$-limit set $\omega_f(x_0)$ is compact. -/
theorem isCompact_discreteOmegaLimit_of_isCompact_mapsTo
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hx₀ : x₀ ∈ K) :
    IsCompact (discreteOmegaLimit f x₀) :=
  hK.of_isClosed_subset (isClosed_discreteOmegaLimit f x₀)
    (discreteOmegaLimit_subset_of_isCompact_mapsTo hK hf_maps hx₀)

/-- If $K \subseteq X$ is compact, $f(K) \subseteq K$, $x_0 \in K$, and $U \subseteq X$ is an
open neighborhood of $\omega_f(x_0)$, then $f^{[n]}(x_0) \in U$ for all sufficiently large
$n \in \mathbb{N}$. -/
theorem eventually_mem_of_isOpen_of_discreteOmegaLimit_subset
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hx₀ : x₀ ∈ K)
    {U : Set X} (hU : IsOpen U) (hsub : discreteOmegaLimit f x₀ ⊆ U) :
    ∀ᶠ n : ℕ in atTop, f^[n] x₀ ∈ U := by
  rw [discreteOmegaLimit_def] at hsub
  have hmaps := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop (fun n y ↦ f^[n] y) {x₀} hK
    (Eventually.of_forall fun n y hy ↦ by
      obtain rfl := mem_singleton_iff.mp hy
      exact hf_maps.iterate n hx₀)
    hU hsub
  exact hmaps.mono fun n hn ↦ hn (mem_singleton x₀)

/-- Forward invariance of $\omega_f(x_0)$: if $K \subseteq X$ is compact, $f(K) \subseteq K$,
$f$ is continuous on $K$, and $x_0 \in K$, then $f(\omega_f(x_0)) \subseteq \omega_f(x_0)$. -/
theorem mapsTo_discreteOmegaLimit_of_continuousOn
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) (hx₀ : x₀ ∈ K) :
    MapsTo f (discreteOmegaLimit f x₀) (discreteOmegaLimit f x₀) := by
  intro y hy
  have hyK : y ∈ K := discreteOmegaLimit_subset_of_isCompact_mapsTo hK hf_maps hx₀ hy
  have hy_cl : MapClusterPt y atTop (fun n : ℕ ↦ f^[n] x₀) :=
    mem_discreteOmegaLimit_iff_mapClusterPt.mp hy
  have hmemK : map (fun n : ℕ ↦ f^[n] x₀) atTop ≤ 𝓟 K :=
    tendsto_principal.mpr (Eventually.of_forall fun n ↦ hf_maps.iterate n hx₀)
  have htend : Tendsto f (𝓝 y ⊓ map (fun n : ℕ ↦ f^[n] x₀) atTop) (𝓝 (f y)) :=
    (hf_cont y hyK).tendsto.mono_left (le_inf inf_le_left (inf_le_right.trans hmemK))
  have hcl_succ : MapClusterPt (f y) atTop (fun n : ℕ ↦ f (f^[n] x₀)) :=
    hy_cl.tendsto_comp' htend
  have hcl_shift : MapClusterPt (f y) atTop ((fun n : ℕ ↦ f^[n] x₀) ∘ (· + 1)) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using hcl_succ
  exact mem_discreteOmegaLimit_iff_mapClusterPt.mpr
    (hcl_shift.of_comp (tendsto_add_atTop_nat 1))

/-- Surjective invariance $\omega_f(x_0) \subseteq f(\omega_f(x_0))$ in any compact
forward-invariant subset $K$ on which $f$ is continuous, with no first-countability hypothesis. -/
theorem discreteOmegaLimit_subset_image_of_continuousOn
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) (hx₀ : x₀ ∈ K) :
    discreteOmegaLimit f x₀ ⊆ f '' discreteOmegaLimit f x₀ := by
  intro y hy
  let T : ℕ → Set X := fun N ↦ closure ((fun n : ℕ ↦ f^[n] x₀) '' Set.Ici N)
  have hT_sub : ∀ N, T N ⊆ K := fun N ↦ closure_minimal
    (by rintro _ ⟨n, -, rfl⟩; exact hf_maps.iterate n hx₀) hK.isClosed
  have hT_comp : ∀ N, IsCompact (T N) := fun N ↦
    hK.of_isClosed_subset isClosed_closure (hT_sub N)
  have himg_closed : ∀ N, IsClosed (f '' T N) := fun N ↦
    ((hT_comp N).image_of_continuousOn (hf_cont.mono (hT_sub N))).isClosed
  have htail_sub : ∀ N, (fun k : ℕ ↦ f^[k] x₀) '' Set.Ici (N + 1) ⊆ f '' T N := by
    rintro N _ ⟨k, hk, rfl⟩
    have hk_ge1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 N) hk
    refine ⟨f^[k - 1] x₀, subset_closure ⟨k - 1, Nat.le_sub_of_add_le hk, rfl⟩, ?_⟩
    calc f (f^[k - 1] x₀) = f^[(k - 1) + 1] x₀ := (Function.iterate_succ_apply' f (k - 1) x₀).symm
      _ = f^[k] x₀ := by rw [Nat.sub_add_cancel hk_ge1]
  have hT_succ_sub : ∀ N, T (N + 1) ⊆ f '' T N := fun N ↦
    closure_minimal (htail_sub N) (himg_closed N)
  have hyT : ∀ N, y ∈ T N := by
    rw [discreteOmegaLimit_eq_iInter_closure] at hy
    exact mem_iInter.mp hy
  let C : ℕ → Set X := fun N ↦ T N ∩ (K ∩ f ⁻¹' {y})
  have hKf_closed : IsClosed (K ∩ f ⁻¹' {y}) :=
    hf_cont.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hC_closed : ∀ N, IsClosed (C N) := fun N ↦ isClosed_closure.inter hKf_closed
  have hC_comp : ∀ N, IsCompact (C N) := fun N ↦
    hK.of_isClosed_subset (hC_closed N) (inter_subset_left.trans (hT_sub N))
  have hC_ne : ∀ N, (C N).Nonempty := fun N ↦ by
    obtain ⟨z, hzT, hzy⟩ := hT_succ_sub N (hyT (N + 1))
    exact ⟨z, hzT, hT_sub N hzT, hzy⟩
  have hC_dir : Directed (· ⊇ ·) C := fun N₁ N₂ ↦
    ⟨max N₁ N₂,
      inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_left _ _)))),
      inter_subset_inter_left _ (closure_mono (image_mono (Ici_subset_Ici.mpr (le_max_right _ _))))⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hC_dir hC_ne hC_comp hC_closed
  have hz_mem : z ∈ discreteOmegaLimit f x₀ := by
    rw [discreteOmegaLimit_eq_iInter_closure]
    exact mem_iInter.mpr fun N ↦ (mem_iInter.mp hz N).1
  exact ⟨z, hz_mem, (mem_iInter.mp hz 0).2.2⟩

/-- Complete invariance $f(\omega_f(x_0)) = \omega_f(x_0)$ for a continuous self-map on a compact
forward-invariant subset $K \subseteq X$ of a Hausdorff space $X$. -/
theorem image_discreteOmegaLimit_eq_of_continuousOn
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) (hx₀ : x₀ ∈ K) :
    f '' discreteOmegaLimit f x₀ = discreteOmegaLimit f x₀ :=
  Subset.antisymm
    (image_subset_iff.mpr (mapsTo_discreteOmegaLimit_of_continuousOn hK hf_maps hf_cont hx₀))
    (discreteOmegaLimit_subset_image_of_continuousOn hK hf_maps hf_cont hx₀)

end CompactOmegaLimit

/-! ### Section 2: Discrete-Time LaSalle Invariance Principle and Attraction -/

section DiscreteLaSalle

section TopologicalLaSalle

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X} {K : Set X} {x₀ : X}

/-- Under compact forward invariance $f(K) \subseteq K$ and continuity of a nonincreasing Lyapunov
function $V$ on $K$, the orbit sequence $n \mapsto V(f^{[n]}(x_0))$ converges to $c = \inf_{n}
V(f^{[n]}(x_0))$, and $V$ equals $c$ identically on $\omega_f(x_0)$. -/
theorem discreteLaSalle_tendsto_iInf_and_eq_on_omegaLimit
    (hK : IsCompact K) (hf_maps : MapsTo f K K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    Tendsto (fun n : ℕ ↦ V (f^[n] x₀)) atTop (𝓝 (⨅ n : ℕ, V (f^[n] x₀))) ∧
      ∀ y ∈ discreteOmegaLimit f x₀, V y = ⨅ n : ℕ, V (f^[n] x₀) := by
  let u : ℕ → ℝ := fun n ↦ V (f^[n] x₀)
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    simpa only [u, Function.iterate_succ_apply'] using hV_dec (f^[n] x₀) (hf_maps.iterate n hx₀)
  have hu_bdd : BddBelow (range u) := by
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hV_cont).bddBelow
    exact ⟨m, by rintro _ ⟨n, rfl⟩; exact hm ⟨f^[n] x₀, hf_maps.iterate n hx₀, rfl⟩⟩
  have hu_lim : Tendsto u atTop (𝓝 (⨅ n : ℕ, u n)) := tendsto_atTop_ciInf hu_anti hu_bdd
  refine ⟨hu_lim, fun y hy ↦ ?_⟩
  have hyK : y ∈ K := discreteOmegaLimit_subset_of_isCompact_mapsTo hK hf_maps hx₀ hy
  have hy_cl : MapClusterPt y atTop (fun n : ℕ ↦ f^[n] x₀) :=
    mem_discreteOmegaLimit_iff_mapClusterPt.mp hy
  have hmemK : map (fun n : ℕ ↦ f^[n] x₀) atTop ≤ 𝓟 K :=
    tendsto_principal.mpr (Eventually.of_forall fun n ↦ hf_maps.iterate n hx₀)
  have htend : Tendsto V (𝓝 y ⊓ map (fun n : ℕ ↦ f^[n] x₀) atTop) (𝓝 (V y)) :=
    (hV_cont y hyK).tendsto.mono_left (le_inf inf_le_left (inf_le_right.trans hmemK))
  have hcl_V : MapClusterPt (V y) atTop u := hy_cl.tendsto_comp' htend
  have hne : (𝓝 (V y) ⊓ map u atTop).NeBot := hcl_V
  exact tendsto_nhds_unique (f := id) (tendsto_id.mono_left inf_le_left)
    (tendsto_id.mono_left (inf_le_right.trans hu_lim))

/-- Constancy of a continuous Lyapunov function $V$ on the discrete $\omega$-limit set
$\omega_f(x_0)$: there exists $c \in \mathbb{R}$ such that $V(y) = c$ for all
$y \in \omega_f(x_0)$. -/
theorem discreteLaSalle_exists_const_on_omegaLimit
    (hK : IsCompact K) (hf_maps : MapsTo f K K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    ∃ c : ℝ, ∀ y ∈ discreteOmegaLimit f x₀, V y = c :=
  ⟨⨅ n : ℕ, V (f^[n] x₀),
    (discreteLaSalle_tendsto_iInf_and_eq_on_omegaLimit hK hf_maps hV_cont hV_dec hx₀).2⟩

/-- **Discrete LaSalle invariance principle (constancy along $\omega$-limit orbits)**: under
compact forward invariance $f(K) \subseteq K$, continuity of $f$ and $V$ on $K$, and $V(f(x)) \le
V(x)$ on $K$, every $y \in \omega_f(x_0)$ satisfies $V(f(y)) = V(y)$ and $V(f^{[k]}(y)) = V(y)$ for
all $k \in \mathbb{N}$. -/
theorem discreteLaSalle_const_along_omegaLimit
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    (∀ y ∈ discreteOmegaLimit f x₀, V (f y) = V y) ∧
      (∀ y ∈ discreteOmegaLimit f x₀, ∀ k : ℕ, V (f^[k] y) = V y) := by
  obtain ⟨c, hc⟩ := discreteLaSalle_exists_const_on_omegaLimit hK hf_maps hV_cont hV_dec hx₀
  have hmaps : MapsTo f (discreteOmegaLimit f x₀) (discreteOmegaLimit f x₀) :=
    mapsTo_discreteOmegaLimit_of_continuousOn hK hf_maps hf_cont hx₀
  refine ⟨fun y hy ↦ ?_, fun y hy k ↦ ?_⟩
  · rw [hc (f y) (hmaps hy), hc y hy]
  · rw [hc (f^[k] y) (hmaps.iterate k hy), hc y hy]

/-- Inclusion of $\omega_f(x_0)$ in the zero-dissipation locus $\{y \in K \mid V(f(y)) = V(y)\}$.
-/
theorem discreteLaSalle_omegaLimit_subset_zeroDiff
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    discreteOmegaLimit f x₀ ⊆ {y ∈ K | V (f y) = V y} := by
  have hsub := discreteOmegaLimit_subset_of_isCompact_mapsTo hK hf_maps hx₀
  have hconst := (discreteLaSalle_const_along_omegaLimit hK hf_maps hf_cont hV_cont hV_dec hx₀).1
  exact fun y hy ↦ ⟨hsub hy, hconst y hy⟩

/-- **Discrete LaSalle invariance principle (invariant-set inclusion)**: $\omega_f(x_0)$ is
contained in the forward-invariant zero-dissipation locus
$\{y \in K \mid \forall k \in \mathbb{N},\; V(f^{[k]}(y)) = V(y)\}$. -/
theorem discreteLaSalle_omegaLimit_subset_invariantSet
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    discreteOmegaLimit f x₀ ⊆ {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} := by
  have hsub := discreteOmegaLimit_subset_of_isCompact_mapsTo hK hf_maps hx₀
  have hconst := (discreteLaSalle_const_along_omegaLimit hK hf_maps hf_cont hV_cont hV_dec hx₀).2
  exact fun y hy ↦ ⟨hsub hy, hconst y hy⟩

end TopologicalLaSalle

section InvariantLevelSet

variable {X : Type*} {f : X → X} {K : Set X}

/-- Whenever $f(K) \subseteq K$, the set $\{y \in K \mid \forall k \in \mathbb{N},\;
V(f^{[k]}(y)) = V(y)\}$ is forward-invariant under $f$. -/
theorem mapsTo_discreteLaSalle_invariantSet (hf_maps : MapsTo f K K) (V : X → ℝ) :
    MapsTo f {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} := by
  rintro y ⟨hyK, hyV⟩
  refine ⟨hf_maps hyK, fun k ↦ ?_⟩
  have hk1 : V (f^[k] (f y)) = V y := by
    simpa only [Function.iterate_succ_apply] using hyV (k + 1)
  have hk0 : V (f y) = V y := by
    simpa only [Function.iterate_one] using hyV 1
  exact hk1.trans hk0.symm

/-- Maximality of $\{y \in K \mid \forall k \in \mathbb{N},\; V(f^{[k]}(y)) = V(y)\}$: every
forward-invariant subset $S \subseteq \{y \in K \mid V(f(y)) = V(y)\}$ is contained in it. -/
theorem subset_discreteLaSalle_invariantSet_of_mapsTo {S : Set X} {V : X → ℝ}
    (hSK : S ⊆ {y ∈ K | V (f y) = V y}) (hfS : MapsTo f S S) :
    S ⊆ {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} := by
  intro y hyS
  refine ⟨(hSK hyS).1, fun k ↦ ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hfk : f^[k] y ∈ S := hfS.iterate k hyS
    have heq := (hSK hfk).2
    simpa only [Function.iterate_succ_apply'] using heq.trans ih

end InvariantLevelSet

section PseudoMetricLaSalle

variable {X : Type*} [PseudoMetricSpace X] [T2Space X] {f : X → X} {K : Set X} {x₀ : X}

/-- In a Hausdorff pseudometric space, if $K$ is compact, $f(K) \subseteq K$, $x_0 \in K$, and
$\omega_f(x_0) \subseteq E$, then $\mathrm{dist}(f^{[k]}(x_0), E) \to 0$ as $k \to \infty$. -/
theorem tendsto_infDist_of_omegaLimit_subset
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hx₀ : x₀ ∈ K)
    {E : Set X} (hsub : discreteOmegaLimit f x₀ ⊆ E) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) E) atTop (𝓝 0) := by
  have hE_ne : E.Nonempty :=
    (discreteOmegaLimit_nonempty_of_isCompact_mapsTo hK hf_maps hx₀).mono hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ k : ℕ in atTop, f^[k] x₀ ∈ Metric.thickening ε E :=
    eventually_mem_of_isOpen_of_discreteOmegaLimit_subset hK hf_maps hx₀
      Metric.isOpen_thickening (hsub.trans (Metric.self_subset_thickening hε E))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (Metric.mem_thickening_iff_infDist_lt hE_ne).mp (hN k hk)

/-- **Discrete LaSalle attraction theorem (pseudometric distance convergence)**: under compact
forward invariance $f(K) \subseteq K$, continuity of $f$ and $V$ on $K$, and $V(f(x)) \le V(x)$ on
$K$, if $\{y \in K \mid \forall k \in \mathbb{N},\; V(f^{[k]}(y)) = V(y)\} \subseteq E$, then
$\mathrm{dist}(f^{[k]}(x_0), E) \to 0$ as $k \to \infty$. -/
theorem discreteLaSalle_tendsto_infDist
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K)
    {E : Set X} (hE : {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} ⊆ E) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) E) atTop (𝓝 0) :=
  tendsto_infDist_of_omegaLimit_subset hK hf_maps hx₀
    ((discreteLaSalle_omegaLimit_subset_invariantSet hK hf_maps hf_cont hV_cont hV_dec hx₀).trans
      hE)

/-- Pseudometric attraction to the zero-dissipation locus $\{y \in K \mid V(f(y)) = V(y)\}$ under
the discrete LaSalle hypotheses. -/
theorem discreteLaSalle_tendsto_infDist_zeroDiff
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) {y ∈ K | V (f y) = V y}) atTop (𝓝 0) :=
  tendsto_infDist_of_omegaLimit_subset hK hf_maps hx₀
    (discreteLaSalle_omegaLimit_subset_zeroDiff hK hf_maps hf_cont hV_cont hV_dec hx₀)

/-- Pseudometric attraction to the largest forward-invariant zero-dissipation locus
$\{y \in K \mid \forall k \in \mathbb{N},\; V(f^{[k]}(y)) = V(y)\}$ under the discrete LaSalle
hypotheses. -/
theorem discreteLaSalle_tendsto_infDist_invariantSet
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K) :
    Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y})
      atTop (𝓝 0) :=
  discreteLaSalle_tendsto_infDist hK hf_maps hf_cont hV_cont hV_dec hx₀ Subset.rfl

end PseudoMetricLaSalle

section SingletonConvergence

variable {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X} {K : Set X} {x₀ : X}

/-- In a Hausdorff topological space, if $K$ is compact, $f(K) \subseteq K$, $x_0 \in K$, and
$\omega_f(x_0) \subseteq \{x^*\}$, then $f^{[k]}(x_0) \to x^*$ as $k \to \infty$. -/
theorem tendsto_iterate_of_discreteOmegaLimit_subset_singleton
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hx₀ : x₀ ∈ K) {xStar : X}
    (hsub : discreteOmegaLimit f x₀ ⊆ {xStar}) :
    Tendsto (fun k : ℕ ↦ f^[k] x₀) atTop (𝓝 xStar) := by
  rw [tendsto_nhds]
  intro U hU hxU
  exact eventually_mem_of_isOpen_of_discreteOmegaLimit_subset hK hf_maps hx₀ hU
    (hsub.trans (singleton_subset_iff.mpr hxU))

/-- **Discrete LaSalle singleton convergence**: if the invariant zero-dissipation locus
$\{y \in K \mid \forall k \in \mathbb{N},\; V(f^{[k]}(y)) = V(y)\}$ is contained in $\{x^*\}$,
then $f^{[k]}(x_0) \to x^*$ as $k \to \infty$. -/
theorem discreteLaSalle_tendsto_of_invariantSet_subset_singleton
    (hK : IsCompact K) (hf_maps : MapsTo f K K) (hf_cont : ContinuousOn f K) {V : X → ℝ}
    (hV_cont : ContinuousOn V K) (hV_dec : ∀ x ∈ K, V (f x) ≤ V x) (hx₀ : x₀ ∈ K)
    {xStar : X} (hsub : {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} ⊆ {xStar}) :
    Tendsto (fun k : ℕ ↦ f^[k] x₀) atTop (𝓝 xStar) :=
  tendsto_iterate_of_discreteOmegaLimit_subset_singleton hK hf_maps hx₀
    ((discreteLaSalle_omegaLimit_subset_invariantSet hK hf_maps hf_cont hV_cont hV_dec hx₀).trans
      hsub)

end SingletonConvergence

end DiscreteLaSalle

/-! ### Section 3: Planar Limit-Cycle Witness and Hypothesis Sharpness -/

section Witnesses

/-- Positive planar witness on `Fin 2 → ℝ`: for $f(x_0, x_1) = (x_0 / 2, -x_1)$ on the compact
square $K = [-1, 1]^2$ with $V(x_0, x_1) = x_0^2$ and initial state $(1, 1)$, the orbit satisfies
the discrete LaSalle hypotheses, has the two-point periodic $\omega$-limit set
$\{(0, 1), (0, -1)\}$ on which $V \circ f = V$, attracts in distance to the invariant line
$\{y_0 = 0\}$, and does not converge to any single point. -/
theorem discreteLaSalle_planarReflection_witness :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 / 2, -x 1]
    let K : Set (Fin 2 → ℝ) := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
    let V : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    let x₀ : Fin 2 → ℝ := ![1, 1]
    IsCompact K ∧ MapsTo f K K ∧ ContinuousOn f K ∧ ContinuousOn V K ∧
      (∀ x ∈ K, V (f x) ≤ V x) ∧ x₀ ∈ K ∧
      discreteOmegaLimit f x₀ = {![0, 1], ![0, -1]} ∧
      (∀ y ∈ discreteOmegaLimit f x₀, V (f y) = V y) ∧
      f ![0, 1] = ![0, -1] ∧ (![0, 1] : Fin 2 → ℝ) ≠ ![0, -1] ∧
      Tendsto (fun k : ℕ ↦ Metric.infDist (f^[k] x₀) {y : Fin 2 → ℝ | y 0 = 0})
        atTop (𝓝 0) ∧
      ¬ ∃ p : Fin 2 → ℝ, Tendsto (fun k : ℕ ↦ f^[k] x₀) atTop (𝓝 p) := by
  intro f K V x₀
  have hK_eq : K = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [K, mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
      Set.mem_Icc, abs_le]
  have hK_comp : IsCompact K := hK_eq ▸ isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hf_maps : MapsTo f K K := by
    rintro x ⟨hx0, hx1⟩
    refine ⟨?_, ?_⟩
    · change |x 0 / 2| ≤ 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · change |-x 1| ≤ 1
      rw [abs_neg]
      exact hx1
  have hf_cont_global : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · change Continuous fun x : Fin 2 → ℝ ↦ x 0 / 2
      exact (continuous_apply (0 : Fin 2) : Continuous fun x : Fin 2 → ℝ ↦ x 0).div_const 2
    · change Continuous fun x : Fin 2 → ℝ ↦ -x 1
      exact (continuous_apply (1 : Fin 2) : Continuous fun x : Fin 2 → ℝ ↦ x 1).neg
  have hf_cont : ContinuousOn f K := hf_cont_global.continuousOn
  have hV_cont_global : Continuous V := (continuous_apply 0).pow 2
  have hV_cont : ContinuousOn V K := hV_cont_global.continuousOn
  have hV_dec : ∀ x ∈ K, V (f x) ≤ V x := fun x _ ↦ by
    dsimp [V, f]
    nlinarith [sq_nonneg (x 0)]
  have hx₀K : x₀ ∈ K := by norm_num [K, x₀]
  have hiter : ∀ k : ℕ, f^[k] x₀ = ![(1 / 2 : ℝ) ^ k, (-1 : ℝ) ^ k] := fun k ↦ by
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp [x₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext i
      fin_cases i
      · simp [f, pow_succ]; ring
      · simp [f, pow_succ]
  have h2m_top : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp; omega) tendsto_id
  have h2m1_top : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp; omega) tendsto_id
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h2m_top
  have hpow_odd : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp h2m1_top
  have h_even_lim : Tendsto (fun m : ℕ ↦ f^[2 * m] x₀) atTop (𝓝 ![0, 1]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [hiter]
      change Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * m)) atTop (𝓝 0)
      exact hpow
    · simp only [hiter]
      change Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m)) atTop (𝓝 1)
      simp only [even_two, Even.mul_right, Even.neg_one_pow]
      exact tendsto_const_nhds
  have h_odd_lim : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x₀) atTop (𝓝 ![0, -1]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp only [hiter]
      change Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (2 * m + 1)) atTop (𝓝 0)
      exact hpow_odd
    · simp only [hiter]
      change Tendsto (fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1)) atTop (𝓝 (-1))
      simp only [pow_add, pow_one, even_two, Even.mul_right, Even.neg_one_pow, one_mul]
      exact tendsto_const_nhds
  have hmem_pos : (![0, 1] : Fin 2 → ℝ) ∈ discreteOmegaLimit f x₀ := by
    rw [mem_discreteOmegaLimit_iff_mapClusterPt]
    exact h_even_lim.mapClusterPt.of_comp h2m_top
  have hmem_neg : (![0, -1] : Fin 2 → ℝ) ∈ discreteOmegaLimit f x₀ := by
    rw [mem_discreteOmegaLimit_iff_mapClusterPt]
    exact h_odd_lim.mapClusterPt.of_comp h2m1_top
  have hω_eq : discreteOmegaLimit f x₀ = {![0, 1], ![0, -1]} := by
    refine Subset.antisymm (fun y hy ↦ ?_) ?_
    · have hy_inv := discreteLaSalle_omegaLimit_subset_zeroDiff hK_comp hf_maps hf_cont hV_cont
        hV_dec hx₀K hy
      have hy0 : y 0 = 0 := by
        have hVeq : (y 0 / 2) ^ 2 = (y 0) ^ 2 := hy_inv.2
        have hsq : (y 0) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp hsq
      have hS_closed : IsClosed {z : Fin 2 → ℝ | z 1 = 1 ∨ z 1 = -1} :=
        (isClosed_eq (continuous_apply 1) continuous_const).union
          (isClosed_eq (continuous_apply 1) continuous_const)
      have hy1 : y 1 = 1 ∨ y 1 = -1 := by
        refine hS_closed.mem_of_mapClusterPt (mem_discreteOmegaLimit_iff_mapClusterPt.mp hy)
          (Eventually.of_forall fun k ↦ ?_)
        rw [mem_ofPred_eq, hiter k]
        simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using neg_one_pow_eq_or ℝ k
      rcases hy1 with hy1 | hy1
      · left
        ext i
        fin_cases i <;> simp [hy0, hy1]
      · right
        ext i
        fin_cases i <;> simp [hy0, hy1]
    · rintro y (rfl | rfl)
      · exact hmem_pos
      · exact hmem_neg
  have hline : {y ∈ K | ∀ k : ℕ, V (f^[k] y) = V y} ⊆ {y : Fin 2 → ℝ | y 0 = 0} := by
    rintro y ⟨-, hyV⟩
    have h1 : V (f^[1] y) = V y := hyV 1
    simp only [Function.iterate_one, V, f, Matrix.cons_val_zero] at h1
    have hsq : (y 0) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  have hne_pts : (![0, 1] : Fin 2 → ℝ) ≠ ![0, -1] := fun h ↦ by
    have h1 := congrFun h 1
    norm_num at h1
  refine ⟨hK_comp, hf_maps, hf_cont, hV_cont, hV_dec, hx₀K, hω_eq,
    (discreteLaSalle_const_along_omegaLimit hK_comp hf_maps hf_cont hV_cont hV_dec hx₀K).1,
    ?_, hne_pts,
    discreteLaSalle_tendsto_infDist hK_comp hf_maps hf_cont hV_cont hV_dec hx₀K hline, ?_⟩
  · ext i
    fin_cases i <;> norm_num [f]
  · rintro ⟨p, hp⟩
    have hp_even : Tendsto (fun m : ℕ ↦ f^[2 * m] x₀) atTop (𝓝 p) := hp.comp h2m_top
    have hp_odd : Tendsto (fun m : ℕ ↦ f^[2 * m + 1] x₀) atTop (𝓝 p) := hp.comp h2m1_top
    have h1 : p = ![0, 1] := tendsto_nhds_unique hp_even h_even_lim
    have h2 : p = ![0, -1] := tendsto_nhds_unique hp_odd h_odd_lim
    exact hne_pts (h1.symm.trans h2)

/-- Sharpness counterexample 1 (continuity on $K$ cannot be dropped from $\omega$-limit invariance):
the discontinuous map $f(0) = 1$, $f(x) = x / 2$ ($x \ne 0$) preserves the compact interval
$K = [0, 1]$, satisfies $\omega_f(1) = \{0\}$, yet $f(0) = 1 \notin \omega_f(1)$. -/
theorem discreteOmegaLimit_discontinuousHalfJump_not_mapsTo :
    let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else x / 2
    let K : Set ℝ := Set.Icc 0 1
    IsCompact K ∧ MapsTo f K K ∧ (1 : ℝ) ∈ K ∧
      discreteOmegaLimit f 1 = {0} ∧ (0 : ℝ) ∈ discreteOmegaLimit f 1 ∧
      f 0 ∉ discreteOmegaLimit f 1 ∧
      ¬ MapsTo f (discreteOmegaLimit f 1) (discreteOmegaLimit f 1) := by
  intro f K
  have hK_comp : IsCompact K := isCompact_Icc
  have hf_maps : MapsTo f K K := by
    rintro x ⟨hx0, hx1⟩
    dsimp [f]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by linarith, by linarith⟩
  have h1K : (1 : ℝ) ∈ K := ⟨zero_le_one, le_rfl⟩
  have hiter : ∀ k : ℕ, f^[k] 1 = (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hne : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      dsimp [f]
      rw [ite_eq_right hne, pow_succ]
      ring
  have hlim : Tendsto (fun k : ℕ ↦ f^[k] 1) atTop (𝓝 0) := by
    simpa only [hiter] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ discreteOmegaLimit f 1 :=
    mem_discreteOmegaLimit_iff_mapClusterPt.mpr hlim.mapClusterPt
  have hω_eq : discreteOmegaLimit f 1 = {0} := by
    refine Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.mpr h0_mem)
    have hcl : MapClusterPt y atTop (fun k : ℕ ↦ f^[k] 1) :=
      mem_discreteOmegaLimit_iff_mapClusterPt.mp hy
    have hne : (𝓝 y ⊓ map (fun k : ℕ ↦ f^[k] 1) atTop).NeBot := hcl
    exact mem_singleton_iff.mpr (tendsto_nhds_unique (f := id)
      (tendsto_id.mono_left inf_le_left) (tendsto_id.mono_left (inf_le_right.trans hlim)))
  have hf0_not : f 0 ∉ discreteOmegaLimit f 1 := by
    rw [hω_eq, mem_singleton_iff]
    norm_num [f]
  refine ⟨hK_comp, hf_maps, h1K, hω_eq, h0_mem, hf0_not, ?_⟩
  intro hmaps
  exact hf0_not (hmaps h0_mem)

/-- Sharpness counterexample 2 (compactness of $K$ cannot be dropped from nonemptiness of
$\omega_f(x_0)$): the continuous shift $f(x) = x + 1$ on $\mathbb{R}$ preserves $K = \mathbb{R}$
and strictly decreases $V(x) = -x$, yet $\omega_f(0) = \emptyset$. -/
theorem discreteOmegaLimit_addOne_real_eq_empty :
    let f : ℝ → ℝ := fun x ↦ x + 1
    let V : ℝ → ℝ := fun x ↦ -x
    Continuous f ∧ Continuous V ∧ MapsTo f Set.univ Set.univ ∧
      (∀ x : ℝ, V (f x) ≤ V x) ∧ ¬ IsCompact (Set.univ : Set ℝ) ∧
      discreteOmegaLimit f 0 = ∅ := by
  intro f V
  refine ⟨continuous_id.add continuous_const, continuous_neg, mapsTo_univ _ _,
    fun x ↦ by dsimp [V, f]; linarith, noncompact_univ ℝ, ?_⟩
  ext y
  simp only [mem_empty_iff_false, iff_false]
  intro hy
  have hiter : ∀ n : ℕ, f^[n] 0 = (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [f]
  rw [discreteOmegaLimit_eq_iInter_closure, mem_iInter] at hy
  obtain ⟨N, hN⟩ := exists_nat_gt (y + 1)
  have hsub : (fun n : ℕ ↦ f^[n] 0) '' Set.Ici N ⊆ Set.Ici (N : ℝ) := by
    rintro _ ⟨n, hn, rfl⟩
    dsimp only
    rw [hiter n, mem_Ici]
    exact Nat.cast_le.mpr hn
  have hy_ge : (N : ℝ) ≤ y := (closure_minimal hsub isClosed_Ici) (hy N)
  linarith

end Witnesses

end Dynamics
