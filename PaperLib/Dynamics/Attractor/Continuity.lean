module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Semigroup.HausdorffSemidistance
public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Discrete Metric Attractors and Generic Parameter Continuity

This module develops reusable discrete-time metric attractor theory, Hausdorff convergence of
nested compact families, Hoang--Olson--Robinson / Glendinning--Simpson parameter continuity of
attractors, and geometric Hausdorff and measure bounds:

1. **Discrete metric attractors**: dense forward orbits on subsets
   (`Dynamics.HasDenseForwardOrbitOn`), discrete metric attractors (`Dynamics.IsDiscreteAttractor`)
   with complete `@[simp]`/`_def`/`_iff` and projection APIs, and Birkhoff's transitivity theorem
   on compact metric subsets (`Dynamics.hasDenseForwardOrbitOn_of_topologicallyTransitive`).
2. **Nested compact Hausdorff convergence & `NonemptyCompacts` operations**: nonemptiness,
   compactness, and Hausdorff-metric convergence of antitone sequences of nonempty compact sets
   (`Dynamics.iInterNonemptyCompacts`, `Dynamics.tendsto_antitone_nonemptyCompacts_iInter`),
   together with continuity of binary/finite unions and parameter-dependent continuous images in
   `TopologicalSpace.NonemptyCompacts X`.
3. **Attractor continuation theory**: continuity of $n$-step trapping-region images
   (`Dynamics.continuous_iterateImageNonemptyCompacts`), continuity under uniform Hausdorff
   convergence (`Dynamics.continuous_of_tendstoUniformly_iterateImage`), and generic (comeagre /
   dense $G_\delta$) continuity of attractor families via Baire class one maps
   (`Dynamics.mem_residual_continuousAt_attractor`, `Dynamics.dense_continuousAt_attractor`).
4. **Geometric Hausdorff & measure bounds**: the 2D Euclidean area-to-frontier distance bound
   (`Dynamics.infDist_frontier_le_sqrt_volume_div_pi`) and the 1D interval-to-finite-set Hausdorff
   semidistance lower bound (`Dynamics.hausdorffSemidist_Icc_finset_ge`).
5. **Nontrivial concrete witnesses**: attracting contraction $x \mapsto \tfrac{1}{2} x$ on
   $\mathbb{R}$, non-attracting identity map on $\mathbb{R}$, and a constant parametric family
   witness.

## Main declarations

- `Dynamics.HasDenseForwardOrbitOn`, `Dynamics.hasDenseForwardOrbitOn_def`,
  `Dynamics.hasDenseForwardOrbitOn_iff`, `Dynamics.HasDenseForwardOrbitOn.nonempty`,
  `Dynamics.hasDenseForwardOrbitOn_iff_exists_dense_subtype`.
- `Dynamics.IsDiscreteAttractor`, `Dynamics.isDiscreteAttractor_def`,
  `Dynamics.isDiscreteAttractor_iff`, `Dynamics.IsDiscreteAttractor.nonempty`,
  `Dynamics.IsDiscreteAttractor.isClosed`, `Dynamics.IsDiscreteAttractor.mapsTo`,
  `Dynamics.IsDiscreteAttractor.image_eq`, `Dynamics.IsDiscreteAttractor.toNonemptyCompacts`.
- `Dynamics.hasDenseForwardOrbitOn_of_topologicallyTransitive`.
- `Dynamics.nonempty_iInter_of_antitone_nonemptyCompacts`,
  `Dynamics.isCompact_iInter_of_antitone_nonemptyCompacts`,
  `Dynamics.iInterNonemptyCompacts`, `Dynamics.tendsto_antitone_nonemptyCompacts_iInter`,
  `Dynamics.tendsto_hausdorffDist_antitone_nonemptyCompacts_iInter`,
  `Dynamics.continuous_sup_nonemptyCompacts`, `Dynamics.continuous_finsetSup'_nonemptyCompacts`,
  `Dynamics.continuous_image_nonemptyCompacts`.
- `Dynamics.continuous_param_iterate`, `Dynamics.iterateImageNonemptyCompacts`,
  `Dynamics.continuous_iterateImageNonemptyCompacts`,
  `Dynamics.continuous_of_tendstoUniformly_iterateImage`,
  `Dynamics.continuous_of_uniform_hausdorffDist_iterateImage`,
  `Dynamics.mem_residual_continuousAt_of_tendsto_pointwise`,
  `Dynamics.dense_continuousAt_of_tendsto_pointwise`,
  `Dynamics.mem_residual_continuousAt_attractor`, `Dynamics.dense_continuousAt_attractor`.
- `Dynamics.infDist_frontier_le_sqrt_volume_div_pi`,
  `Dynamics.hausdorffSemidist_Icc_finset_ge`, `Dynamics.hausdorffDist_Icc_finset_ge`.
- `Dynamics.isDiscreteAttractor_zero_half_mul`, `Dynamics.not_isDiscreteAttractor_zero_id`,
  `Dynamics.exists_isDiscreteAttractor_real`, `Dynamics.exists_not_isDiscreteAttractor_real`,
  `Dynamics.continuous_const_attractor_family`.

## References

* Cristian Constantin Lalescu, *Patterns in the sine map bifurcation diagram*, arXiv:1011.6552
  (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace MeasureTheory
open scoped ENNReal Topology

namespace Dynamics

/-! ### Discrete metric attractors and Birkhoff transitivity -/

section DiscreteAttractor

section DenseForwardOrbit

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ admits a dense forward orbit under $f : X \to X$ if there exists
$x \in A$ whose forward orbit $\{f^{[n]}(x) \mid n \in \mathbb{N}\}$ has closure containing $A$. -/
def HasDenseForwardOrbitOn (f : X → X) (A : Set X) : Prop :=
  ∃ x ∈ A, A ⊆ closure (Set.range fun n : ℕ ↦ f^[n] x)

/-- Definitional equality for `Dynamics.HasDenseForwardOrbitOn`. -/
lemma hasDenseForwardOrbitOn_def (f : X → X) (A : Set X) :
    HasDenseForwardOrbitOn f A =
      (∃ x ∈ A, A ⊆ closure (Set.range fun n : ℕ ↦ f^[n] x)) :=
  rfl

/-- Equivalence characterizing `Dynamics.HasDenseForwardOrbitOn`. -/
@[simp, grind =]
lemma hasDenseForwardOrbitOn_iff {f : X → X} {A : Set X} :
    HasDenseForwardOrbitOn f A ↔
      ∃ x ∈ A, A ⊆ closure (Set.range fun n : ℕ ↦ f^[n] x) :=
  Iff.rfl

/-- Any subset admitting a dense forward orbit is nonempty. -/
lemma HasDenseForwardOrbitOn.nonempty {f : X → X} {A : Set X}
    (h : HasDenseForwardOrbitOn f A) : A.Nonempty := by
  obtain ⟨x, hx, _⟩ := h
  exact ⟨x, hx⟩

omit [TopologicalSpace X] in
private lemma mapsTo_restrict_iterate {f : X → X} {A : Set X} (hmap : MapsTo f A A) (n : ℕ)
    (x : A) : ((hmap.restrict f A A)^[n] x : X) = f^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, MapsTo.restrict]
    exact ih ⟨f x.val, hmap x.property⟩

/-- When $A$ is forward-invariant under $f$, `HasDenseForwardOrbitOn f A` is equivalent to the
existence of a transitive point for the restricted self-map $f|_A : A \to A$. -/
theorem hasDenseForwardOrbitOn_iff_exists_dense_subtype {f : X → X} {A : Set X}
    (hmap : MapsTo f A A) :
    HasDenseForwardOrbitOn f A ↔
      ∃ x : A, IsTransitivePoint (hmap.restrict f A A) x := by
  constructor
  · rintro ⟨x, hxA, hsub⟩
    refine ⟨⟨x, hxA⟩, isTransitivePoint_iff.mpr (dense_iff_closure_eq.mpr ?_)⟩
    ext y
    simp only [mem_univ, iff_true]
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
    have himg : Subtype.val '' (Set.range fun n : ℕ ↦ (hmap.restrict f A A)^[n] ⟨x, hxA⟩) =
        Set.range fun n : ℕ ↦ f^[n] x := by
      ext z
      simp only [mem_image, mem_range, exists_exists_eq_and, mapsTo_restrict_iterate]
    rw [himg]
    exact hsub y.property
  · rintro ⟨x, hx⟩
    refine ⟨x.val, x.property, fun y hyA ↦ ?_⟩
    have hy : (⟨y, hyA⟩ : A) ∈ closure (Set.range fun n : ℕ ↦ (hmap.restrict f A A)^[n] x) := by
      rw [(isTransitivePoint_iff.mp hx).closure_eq]
      exact mem_univ _
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage] at hy
    have himg : Subtype.val '' (Set.range fun n : ℕ ↦ (hmap.restrict f A A)^[n] x) =
        Set.range fun n : ℕ ↦ f^[n] x.val := by
      ext z
      simp only [mem_image, mem_range, exists_exists_eq_and, mapsTo_restrict_iterate]
    rwa [himg] at hy

end DenseForwardOrbit

section MetricAttractor

variable {X : Type*} [MetricSpace X]

/-- A subset $A \subseteq X$ of a metric space is a **discrete metric attractor** for $f : X \to X$
if $A$ is compact, $f(A) = A$, $A$ contains a dense forward orbit of $f$, and there exists a
uniform attraction radius $r > 0$ such that every point $x$ in the closed $r$-neighborhood
`Metric.cthickening r A` satisfies $\mathrm{dist}(f^{[n]}(x), A) \to 0$ as $n \to \infty$. -/
def IsDiscreteAttractor (f : X → X) (A : Set X) : Prop :=
  IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
    ∃ r > 0, ∀ x ∈ Metric.cthickening r A,
      Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0)

/-- Definitional equality for `Dynamics.IsDiscreteAttractor`. -/
lemma isDiscreteAttractor_def (f : X → X) (A : Set X) :
    IsDiscreteAttractor f A =
      (IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
        ∃ r > 0, ∀ x ∈ Metric.cthickening r A,
          Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0)) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsDiscreteAttractor`. -/
@[simp, grind =]
lemma isDiscreteAttractor_iff {f : X → X} {A : Set X} :
    IsDiscreteAttractor f A ↔
      IsCompact A ∧ f '' A = A ∧ HasDenseForwardOrbitOn f A ∧
        ∃ r > 0, ∀ x ∈ Metric.cthickening r A,
          Tendsto (fun n : ℕ ↦ Metric.infDist (f^[n] x) A) atTop (𝓝 0) :=
  Iff.rfl

/-- Every discrete metric attractor is nonempty. -/
lemma IsDiscreteAttractor.nonempty {f : X → X} {A : Set X}
    (h : IsDiscreteAttractor f A) : A.Nonempty :=
  h.2.2.1.nonempty

/-- Every discrete metric attractor is closed. -/
lemma IsDiscreteAttractor.isClosed {f : X → X} {A : Set X}
    (h : IsDiscreteAttractor f A) : IsClosed A :=
  h.1.isClosed

/-- Every discrete metric attractor satisfies $f(A) = A$. -/
lemma IsDiscreteAttractor.image_eq {f : X → X} {A : Set X}
    (h : IsDiscreteAttractor f A) : f '' A = A :=
  h.2.1

/-- Every discrete metric attractor is forward-invariant under $f$. -/
lemma IsDiscreteAttractor.mapsTo {f : X → X} {A : Set X}
    (h : IsDiscreteAttractor f A) : MapsTo f A A := by
  intro x hx
  rw [← h.2.1]
  exact ⟨x, hx, rfl⟩

/-- Packages a discrete metric attractor as an element of `TopologicalSpace.NonemptyCompacts X`. -/
def IsDiscreteAttractor.toNonemptyCompacts {f : X → X} {A : Set X}
    (h : IsDiscreteAttractor f A) : NonemptyCompacts X :=
  ⟨⟨A, h.1⟩, h.nonempty⟩

@[simp, grind =]
lemma IsDiscreteAttractor.coe_toNonemptyCompacts {f : X → X} {A : Set X}
    (h : IsDiscreteAttractor f A) : (h.toNonemptyCompacts : Set X) = A :=
  rfl

/-- **Birkhoff Transitivity Theorem on Compact Metric Subsets**: if $A \subseteq X$ is a nonempty
compact subset of a metric space, $f : X \to X$ is continuous on $A$ with $f(A) \subseteq A$, and
every pair of nonempty relatively open subsets $U, V \subseteq A$ admits $n \in \mathbb{N}$ with
$(f^{[n]}(U) \cap V)$ nonempty, then $A$ contains a dense forward orbit of $f$. -/
theorem hasDenseForwardOrbitOn_of_topologicallyTransitive {f : X → X} {A : Set X}
    (hA : IsCompact A) (hAne : A.Nonempty) (hf : ContinuousOn f A) (hmap : MapsTo f A A)
    (htrans : ∀ U V : Set A, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, ((hmap.restrict f A A)^[n] '' U ∩ V).Nonempty) :
    HasDenseForwardOrbitOn f A := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : Nonempty A := hAne.to_subtype
  have : CompleteSpace A := hA.isComplete.completeSpace_coe
  let g : A → A := hmap.restrict f A A
  have hg : Continuous g := hf.mapsToRestrict hmap
  let B := {U : Set A | U ∈ TopologicalSpace.countableBasis A ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis A).mono fun _ hu ↦ hu.1
  have : Countable B := hB.to_subtype
  have hres : (⋂ b : B, ⋃ n : ℕ, g^[n] ⁻¹' b.val) ∈ residual A := by
    refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open
      (isOpen_iUnion fun n ↦
        ((TopologicalSpace.isBasis_countableBasis A).isOpen b.property.1).preimage (hg.iterate n))
      ((TopologicalSpace.isBasis_countableBasis A).dense_iff.mpr fun V hV hVne ↦ ?_)
    obtain ⟨n, _, ⟨y, hyV, rfl⟩, hyb⟩ := htrans V b.val
      ((TopologicalSpace.isBasis_countableBasis A).isOpen hV) hVne
      ((TopologicalSpace.isBasis_countableBasis A).isOpen b.property.1) b.property.2
    exact ⟨y, hyV, mem_iUnion.mpr ⟨n, hyb⟩⟩
  obtain ⟨x, hx⟩ := (dense_of_mem_residual hres).nonempty
  refine (hasDenseForwardOrbitOn_iff_exists_dense_subtype hmap).mpr
    ⟨x, isTransitivePoint_iff.mpr
      ((TopologicalSpace.isBasis_countableBasis A).dense_iff.mpr fun U hU hUne ↦ ?_)⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (mem_iInter.mp hx ⟨U, hU, hUne⟩)
  exact ⟨g^[n] x, hn, ⟨n, rfl⟩⟩

end MetricAttractor

end DiscreteAttractor

/-! ### Hausdorff convergence of nested compact sets and `NonemptyCompacts` operations -/

section NestedCompacts

section MetricNested

variable {X : Type*} [MetricSpace X]

/-- The countable intersection of an antitone sequence of nonempty compact subsets of a metric
space is nonempty. -/
theorem nonempty_iInter_of_antitone_nonemptyCompacts (K : ℕ → NonemptyCompacts X)
    (hK : ∀ n, (K (n + 1) : Set X) ⊆ (K n : Set X)) :
    (⋂ n, (K n : Set X)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (K n : Set X)) hK (fun n ↦ (K n).nonempty) (K 0).isCompact
    (fun n ↦ (K n).isCompact.isClosed)

/-- The countable intersection of an antitone sequence of nonempty compact subsets of a metric
space is compact. -/
theorem isCompact_iInter_of_antitone_nonemptyCompacts (K : ℕ → NonemptyCompacts X) :
    IsCompact (⋂ n, (K n : Set X)) :=
  (K 0).isCompact.of_isClosed_subset
    (isClosed_iInter fun n ↦ (K n).isCompact.isClosed) (iInter_subset _ 0)

/-- The intersection of an antitone sequence of nonempty compact subsets of a metric space,
bundled as a `TopologicalSpace.NonemptyCompacts X`. -/
def iInterNonemptyCompacts (K : ℕ → NonemptyCompacts X)
    (hK : ∀ n, (K (n + 1) : Set X) ⊆ (K n : Set X)) : NonemptyCompacts X :=
  ⟨⟨⋂ n, (K n : Set X), isCompact_iInter_of_antitone_nonemptyCompacts K⟩,
    nonempty_iInter_of_antitone_nonemptyCompacts K hK⟩

/-- Definitional equality for `Dynamics.iInterNonemptyCompacts`. -/
lemma iInterNonemptyCompacts_def (K : ℕ → NonemptyCompacts X)
    (hK : ∀ n, (K (n + 1) : Set X) ⊆ (K n : Set X)) :
    iInterNonemptyCompacts K hK =
      ⟨⟨⋂ n, (K n : Set X), isCompact_iInter_of_antitone_nonemptyCompacts K⟩,
        nonempty_iInter_of_antitone_nonemptyCompacts K hK⟩ :=
  rfl

@[simp, grind =]
lemma coe_iInterNonemptyCompacts (K : ℕ → NonemptyCompacts X)
    (hK : ∀ n, (K (n + 1) : Set X) ⊆ (K n : Set X)) :
    (iInterNonemptyCompacts K hK : Set X) = ⋂ n, (K n : Set X) :=
  rfl

/-- An antitone sequence of nonempty compact sets in a metric space converges in the Hausdorff
metric (`NonemptyCompacts X`) to its intersection `iInterNonemptyCompacts K hK`. -/
theorem tendsto_antitone_nonemptyCompacts_iInter (K : ℕ → NonemptyCompacts X)
    (hK : ∀ n, (K (n + 1) : Set X) ⊆ (K n : Set X)) :
    Tendsto K atTop (𝓝 (iInterNonemptyCompacts K hK)) := by
  let L := iInterNonemptyCompacts K hK
  have hanti : Antitone fun n ↦ (K n : Set X) := antitone_nat_of_succ_le hK
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsub_open : (L : Set X) ⊆ Metric.thickening (ε / 2) (L : Set X) :=
    Metric.self_subset_thickening (half_pos hε) _
  have hcov : ⋂ n, ((K n : Set X) \ Metric.thickening (ε / 2) (L : Set X)) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall]
    by_contra! h
    have hxL : x ∈ (L : Set X) := mem_iInter.mpr fun n ↦ (h n).1
    exact (h 0).2 (hsub_open hxL)
  have hN : ∃ N, (K N : Set X) \ Metric.thickening (ε / 2) (L : Set X) = ∅ := by
    by_contra! hne
    have hstep : ∀ n, (K (n + 1) : Set X) \ Metric.thickening (ε / 2) (L : Set X) ⊆
        (K n : Set X) \ Metric.thickening (ε / 2) (L : Set X) :=
      fun n ↦ sdiff_subset_sdiff_left (hK n)
    have hcl : ∀ n, IsClosed ((K n : Set X) \ Metric.thickening (ε / 2) (L : Set X)) :=
      fun n ↦ (K n).isCompact.isClosed.sdiff Metric.isOpen_thickening
    have hcomp0 : IsCompact ((K 0 : Set X) \ Metric.thickening (ε / 2) (L : Set X)) :=
      (K 0).isCompact.of_isClosed_subset (hcl 0) sdiff_subset
    have hnonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (K n : Set X) \ Metric.thickening (ε / 2) (L : Set X)) hstep hne hcomp0 hcl
    rw [hcov] at hnonempty
    exact hnonempty.ne_empty rfl
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have hsub_kn : (K n : Set X) ⊆ Metric.thickening (ε / 2) (L : Set X) :=
    (hanti hn).trans (Set.sdiff_eq_empty.mp hN)
  have hle : Metric.hausdorffDist (K n : Set X) (L : Set X) ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_infDist (half_pos hε).le ?_ ?_
    · intro x hx
      obtain ⟨y, hyL, hxy⟩ := Metric.mem_thickening_iff.mp (hsub_kn hx)
      exact (Metric.infDist_le_dist_of_mem hyL).trans hxy.le
    · intro y hyL
      have hyK : y ∈ (K n : Set X) := mem_iInter.mp hyL n
      rw [Metric.infDist_zero_of_mem hyK]
      exact (half_pos hε).le
  exact hle.trans_lt (half_lt_self hε)

/-- Raw Hausdorff distance convergence `Metric.hausdorffDist (K n) (⋂ m, K m) → 0` for any
antitone sequence of nonempty compact subsets of a metric space. -/
theorem tendsto_hausdorffDist_antitone_nonemptyCompacts_iInter (K : ℕ → NonemptyCompacts X)
    (hK : ∀ n, (K (n + 1) : Set X) ⊆ (K n : Set X)) :
    Tendsto (fun n ↦ Metric.hausdorffDist (K n : Set X) (⋂ m, (K m : Set X))) atTop (𝓝 0) := by
  have h := tendsto_antitone_nonemptyCompacts_iInter K hK
  rw [tendsto_iff_dist_tendsto_zero] at h
  simpa only [TopologicalSpace.NonemptyCompacts.dist_eq, coe_iInterNonemptyCompacts] using h

end MetricNested

section NonemptyCompactsContinuity

variable {M X Y : Type*} [TopologicalSpace M] [MetricSpace X] [MetricSpace Y]

/-- Binary union (`⊔`) on `NonemptyCompacts X` preserves continuity of parameter-dependent compact
sets. -/
theorem continuous_sup_nonemptyCompacts {K L : M → NonemptyCompacts X}
    (hK : Continuous K) (hL : Continuous L) :
    Continuous fun μ ↦ K μ ⊔ L μ :=
  NonemptyCompacts.lipschitz_sup.continuous.comp (hK.prodMk hL)

/-- Indexed finite union (`Finset.sup'`) of continuous families in `NonemptyCompacts X` is
continuous. -/
theorem continuous_finsetSup'_nonemptyCompacts {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {K : ι → M → NonemptyCompacts X} (hK : ∀ i ∈ s, Continuous (K i)) :
    Continuous fun μ ↦ s.sup' hs (fun i ↦ K i μ) := by
  classical
  refine Finset.Nonempty.cons_induction (motive := fun s hs ↦
      (∀ i ∈ s, Continuous (K i)) → Continuous fun μ ↦ s.sup' hs (fun i ↦ K i μ)) ?_ ?_ hs hK
  · intro a ha
    simpa using ha a (Finset.mem_singleton_self a)
  · intro a t hat ht ih hcons
    have hKa : Continuous (K a) := hcons a (Finset.mem_cons_self a t)
    have hKt : Continuous fun μ ↦ t.sup' ht (fun i ↦ K i μ) :=
      ih fun i hi ↦ hcons i (Finset.mem_cons_of_mem hi)
    have heq : (fun μ ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat)
        (fun i ↦ K i μ)) = fun μ ↦ K a μ ⊔ t.sup' ht (fun i ↦ K i μ) :=
      funext fun μ ↦ Finset.sup'_cons ht (f := fun i ↦ K i μ)
    rw [heq]
    exact continuous_sup_nonemptyCompacts hKa hKt

/-- If `f : M → X → Y` is jointly continuous on `M × X` and `N : M → NonemptyCompacts X` is
continuous, then the image map `μ ↦ (N μ).map (f μ) ...` is continuous from `M` to
`NonemptyCompacts Y`. -/
theorem continuous_image_nonemptyCompacts
    {f : M → X → Y} (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    {N : M → NonemptyCompacts X} (hN : Continuous N) :
    Continuous fun μ ↦
      (N μ).map (f μ) (hf.comp (continuous_const.prodMk continuous_id)) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hpt : ∀ x ∈ (N μ₀ : Set X),
      ∃ U ∈ 𝓝 μ₀, ∃ δ > 0, ∀ μ ∈ U, ∀ y, dist y x < δ →
        dist (f μ y) (f μ₀ x) < ε / 4 := by
    intro x _
    have hcont : ContinuousAt (fun p : M × X ↦ f p.1 p.2) (μ₀, x) := hf.continuousAt
    have hmem : (fun p : M × X ↦ f p.1 p.2) ⁻¹' Metric.ball (f μ₀ x) (ε / 4) ∈ 𝓝 (μ₀, x) :=
      hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε4)
    rw [nhds_prod_eq] at hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨U, hU, δ, hδ, fun μ hμ y hy ↦ ?_⟩
    have hpair : (μ, y) ∈ U ×ˢ V := ⟨hμ, hball hy⟩
    exact Metric.mem_ball.mp (hUV hpair)
  choose U hU δ hδ hbound using fun x : (N μ₀ : Set X) ↦ hpt x.val x.property
  have hcov : (N μ₀ : Set X) ⊆ ⋃ x : (N μ₀ : Set X), Metric.ball x.val (δ x / 2) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hδ ⟨y, hy⟩))⟩
  obtain ⟨t, ht⟩ := (N μ₀).isCompact.elim_finite_subcover
    (fun x : (N μ₀ : Set X) ↦ Metric.ball x.val (δ x / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have htne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (N μ₀).nonempty
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (ht hx₀)
    exact ⟨a, ha⟩
  let δ₀ : ℝ := t.inf' htne fun x ↦ δ x / 2
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff htne).mpr fun x _ ↦ half_pos (hδ x)
  have hU_mem : (⋂ x ∈ t, U x) ∈ 𝓝 μ₀ :=
    (Filter.biInter_finset_mem t).mpr fun x _ ↦ hU x
  have hN_mem : {μ : M | dist (N μ) (N μ₀) < δ₀} ∈ 𝓝 μ₀ :=
    hN.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (N μ₀) hδ₀)
  filter_upwards [hU_mem, hN_mem] with μ hμU hμN
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyCompacts.coe_map, NonemptyCompacts.coe_map]
  have hμN' : Metric.hausdorffDist (N μ : Set X) (N μ₀ : Set X) < δ₀ := hμN
  have hfin : Metric.hausdorffEDist (N μ : Set X) (N μ₀ : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (N μ).nonempty (N μ₀).nonempty
      (N μ).isCompact.isBounded (N μ₀).isCompact.isBounded
  have hμU' : ∀ a ∈ t, μ ∈ U a := fun a ha ↦ mem_iInter₂.mp hμU a ha
  have hle : Metric.hausdorffDist (f μ '' (N μ : Set X)) (f μ₀ '' (N μ₀ : Set X)) ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_
    · rintro _ ⟨y, hyN, rfl⟩
      obtain ⟨z, hzN₀, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyN hμN' hfin
      obtain ⟨a, hat, hza⟩ := mem_iUnion₂.mp (ht hzN₀)
      have hδa : δ₀ ≤ δ a / 2 := Finset.inf'_le (f := fun x ↦ δ x / 2) hat
      have hya : dist y a.val < δ a := by
        calc
          dist y a.val ≤ dist y z + dist z a.val := dist_triangle y z a.val
          _ < δ₀ + δ a / 2 := add_lt_add hyz (Metric.mem_ball.mp hza)
          _ ≤ δ a / 2 + δ a / 2 := by linarith
          _ = δ a := add_halves _
      exact ⟨f μ₀ a.val, ⟨a.val, a.property, rfl⟩,
        (hbound a μ (hμU' a hat) y hya).le.trans (by linarith)⟩
    · rintro _ ⟨z, hzN₀, rfl⟩
      obtain ⟨a, hat, hza⟩ := mem_iUnion₂.mp (ht hzN₀)
      have hδa : δ₀ ≤ δ a / 2 := Finset.inf'_le (f := fun x ↦ δ x / 2) hat
      obtain ⟨y, hyN, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hzN₀ hμN' hfin
      have hya : dist y a.val < δ a := by
        calc
          dist y a.val ≤ dist y z + dist z a.val := dist_triangle y z a.val
          _ < δ₀ + δ a / 2 := add_lt_add hyz (Metric.mem_ball.mp hza)
          _ ≤ δ a / 2 + δ a / 2 := by linarith
          _ = δ a := add_halves _
      have h1 : dist (f μ₀ z) (f μ₀ a.val) < ε / 4 :=
        hbound a μ₀ (mem_of_mem_nhds (hU a)) z
          ((Metric.mem_ball.mp hza).trans (half_lt_self (hδ a)))
      have h2 : dist (f μ y) (f μ₀ a.val) < ε / 4 := hbound a μ (hμU' a hat) y hya
      refine ⟨f μ y, ⟨y, hyN, rfl⟩, ?_⟩
      calc
        dist (f μ₀ z) (f μ y) ≤ dist (f μ₀ z) (f μ₀ a.val) + dist (f μ₀ a.val) (f μ y) :=
          dist_triangle _ _ _
        _ = dist (f μ₀ z) (f μ₀ a.val) + dist (f μ y) (f μ₀ a.val) := by rw [dist_comm (f μ₀ a.val)]
        _ ≤ ε / 4 + ε / 4 := add_le_add h1.le h2.le
        _ = ε / 2 := by ring
  exact hle.trans_lt (half_lt_self hε)

end NonemptyCompactsContinuity

end NestedCompacts

/-! ### Attractor continuation: uniform and generic (residual) parameter continuity -/

section AttractorContinuation

section IterateFamily

variable {M X : Type*} [TopologicalSpace M] [MetricSpace X]

/-- Continuity of the $n$-fold parameter-dependent iterate `(μ, x) ↦ (f μ)^[n] x` when
`(μ, x) ↦ f μ x` is jointly continuous. -/
lemma continuous_param_iterate {f : M → X → X}
    (hf : Continuous fun p : M × X ↦ f p.1 p.2) (n : ℕ) :
    Continuous fun p : M × X ↦ (f p.1)^[n] p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have hcomp : (fun p : M × X ↦ (f p.1)^[n + 1] p.2) =
        (fun p : M × X ↦ f p.1 p.2) ∘ fun p : M × X ↦ (p.1, (f p.1)^[n] p.2) := by
      ext p
      exact Function.iterate_succ_apply' (f p.1) n p.2
    rw [hcomp]
    exact hf.comp (continuous_fst.prodMk ih)

/-- The $n$-step image `(f μ)^[n] '' (N μ)` of a parameter-dependent nonempty compact trapping
region `N μ`, bundled as an element of `TopologicalSpace.NonemptyCompacts X`. -/
def iterateImageNonemptyCompacts (f : M → X → X)
    (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    (N : M → NonemptyCompacts X) (n : ℕ) (μ : M) : NonemptyCompacts X :=
  (N μ).map ((f μ)^[n])
    ((continuous_param_iterate hf n).comp (continuous_const.prodMk continuous_id))

/-- Definitional equality for `Dynamics.iterateImageNonemptyCompacts`. -/
lemma iterateImageNonemptyCompacts_def (f : M → X → X)
    (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    (N : M → NonemptyCompacts X) (n : ℕ) (μ : M) :
    iterateImageNonemptyCompacts f hf N n μ =
      (N μ).map ((f μ)^[n])
        ((continuous_param_iterate hf n).comp (continuous_const.prodMk continuous_id)) :=
  rfl

@[simp, grind =]
lemma coe_iterateImageNonemptyCompacts (f : M → X → X)
    (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    (N : M → NonemptyCompacts X) (n : ℕ) (μ : M) :
    (iterateImageNonemptyCompacts f hf N n μ : Set X) = (f μ)^[n] '' (N μ : Set X) :=
  rfl

/-- For every fixed iterate $n \in \mathbb{N}$, the map $\mu \mapsto f_\mu^{[n]}(N(\mu))$ into
`NonemptyCompacts X` is continuous whenever `(μ, x) ↦ f μ x` is jointly continuous and
`N : M → NonemptyCompacts X` is continuous. -/
theorem continuous_iterateImageNonemptyCompacts (f : M → X → X)
    (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    (N : M → NonemptyCompacts X) (hN : Continuous N) (n : ℕ) :
    Continuous (iterateImageNonemptyCompacts f hf N n) :=
  continuous_image_nonemptyCompacts (continuous_param_iterate hf n) hN

/-- **Uniform Attractor Continuity Theorem**: if the $n$-step trapping-region images
`iterateImageNonemptyCompacts f hf N n` converge uniformly on $M$ to
$A : M \to \mathrm{NonemptyCompacts}\ X$ in the Hausdorff metric, then $A$ is continuous on $M$. -/
theorem continuous_of_tendstoUniformly_iterateImage {f : M → X → X}
    (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    {N : M → NonemptyCompacts X} (hN : Continuous N)
    {A : M → NonemptyCompacts X}
    (hunif : TendstoUniformly (iterateImageNonemptyCompacts f hf N) A atTop) :
    Continuous A :=
  hunif.continuous
    (Eventually.of_forall (continuous_iterateImageNonemptyCompacts f hf N hN)).frequently

/-- $\varepsilon$-$N$ Hausdorff-distance form of the Uniform Attractor Continuity Theorem: if
$d_H(f_\mu^{[n]}(N(\mu)), A(\mu)) < \varepsilon$ uniformly in $\mu \in M$ for all sufficiently
large $n$, then $A : M \to \mathrm{NonemptyCompacts}\ X$ is continuous. -/
theorem continuous_of_uniform_hausdorffDist_iterateImage {f : M → X → X}
    (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    {N : M → NonemptyCompacts X} (hN : Continuous N)
    {A : M → NonemptyCompacts X}
    (hunif : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ μ : M,
      Metric.hausdorffDist ((f μ)^[n] '' (N μ : Set X)) (A μ : Set X) < ε) :
    Continuous A := by
  refine continuous_of_tendstoUniformly_iterateImage hf hN ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hunif ε hε
  refine eventually_atTop.mpr ⟨N₀, fun n hn μ ↦ ?_⟩
  rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq, coe_iterateImageNonemptyCompacts]
  exact hN₀ n hn μ

end IterateFamily

section ResidualContinuity

/-- **Baire Residual Continuity Lemma**: if a sequence of continuous maps $g_n : M \to Y$ from a
topological space $M$ into a metric space $Y$ converges pointwise to $h : M \to Y$, then the
continuity locus $\{x \in M \mid \mathrm{ContinuousAt}\ h\ x\}$ is comeagre (`∈ residual M`). -/
theorem mem_residual_continuousAt_of_tendsto_pointwise {M Y : Type*}
    [TopologicalSpace M] [MetricSpace Y]
    {g : ℕ → M → Y} {h : M → Y}
    (hg : ∀ n, Continuous (g n))
    (hlim : ∀ μ, Tendsto (fun n ↦ g n μ) atTop (𝓝 (h μ))) :
    {μ : M | ContinuousAt h μ} ∈ residual M :=
  (isBaireClassOne_iff.mpr ⟨g, hg, hlim⟩).mem_residual_continuousAt

/-- On a complete metric space $M$, the continuity locus of any pointwise limit of continuous
maps $g_n : M \to Y$ into a metric space $Y$ is dense in $M$. -/
theorem dense_continuousAt_of_tendsto_pointwise {M Y : Type*}
    [MetricSpace M] [CompleteSpace M] [MetricSpace Y]
    {g : ℕ → M → Y} {h : M → Y}
    (hg : ∀ n, Continuous (g n))
    (hlim : ∀ μ, Tendsto (fun n ↦ g n μ) atTop (𝓝 (h μ))) :
    Dense {μ : M | ContinuousAt h μ} :=
  (isBaireClassOne_iff.mpr ⟨g, hg, hlim⟩).dense_setOf_continuousAt

/-- **Hoang--Olson--Robinson / Glendinning--Simpson Generic Attractor Continuity Theorem**: if
`f : M → X → X` is jointly continuous, `N : M → NonemptyCompacts X` is a continuous family of
forward-invariant compact trapping regions (`∀ μ, MapsTo (f μ) (N μ) (N μ)`), and
`A : M → NonemptyCompacts X` satisfies $A(\mu) = \overline{\bigcap_{n \ge 0} f_\mu^{[n]}(N(\mu))}$
for every $\mu \in M$, then the continuity locus of $A$ is comeagre (`∈ residual M`). -/
theorem mem_residual_continuousAt_attractor {M X : Type*}
    [TopologicalSpace M] [MetricSpace X]
    {f : M → X → X} (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    {N : M → NonemptyCompacts X} (hN : Continuous N)
    (hinv : ∀ μ, MapsTo (f μ) (N μ : Set X) (N μ : Set X))
    {A : M → NonemptyCompacts X}
    (hA : ∀ μ, (A μ : Set X) = closure (⋂ n : ℕ, (f μ)^[n] '' (N μ : Set X))) :
    {μ : M | ContinuousAt A μ} ∈ residual M := by
  refine mem_residual_continuousAt_of_tendsto_pointwise
    (g := iterateImageNonemptyCompacts f hf N)
    (continuous_iterateImageNonemptyCompacts f hf N hN) fun μ ↦ ?_
  have hstep : ∀ n, (iterateImageNonemptyCompacts f hf N (n + 1) μ : Set X) ⊆
      (iterateImageNonemptyCompacts f hf N n μ : Set X) := by
    intro n
    simp only [coe_iterateImageNonemptyCompacts, Function.iterate_succ, Set.image_comp]
    exact Set.image_mono (hinv μ).image_subset
  have hEq : A μ =
      iInterNonemptyCompacts (fun n ↦ iterateImageNonemptyCompacts f hf N n μ) hstep := by
    ext x
    rw [hA μ, coe_iInterNonemptyCompacts]
    have hcl : IsClosed (⋂ n : ℕ, (f μ)^[n] '' (N μ : Set X)) :=
      isClosed_iInter fun n ↦
        (iterateImageNonemptyCompacts f hf N n μ).isCompact.isClosed
    rw [hcl.closure_eq]
    rfl
  rw [hEq]
  exact tendsto_antitone_nonemptyCompacts_iInter
    (fun n ↦ iterateImageNonemptyCompacts f hf N n μ) hstep

/-- On a complete metric parameter space $M$ (in particular any compact metric space), the
continuity locus of the nested-intersection attractor family
$A : M \to \mathrm{NonemptyCompacts}\ X$ is dense in $M$. -/
theorem dense_continuousAt_attractor {M X : Type*}
    [MetricSpace M] [CompleteSpace M] [MetricSpace X]
    {f : M → X → X} (hf : Continuous fun p : M × X ↦ f p.1 p.2)
    {N : M → NonemptyCompacts X} (hN : Continuous N)
    (hinv : ∀ μ, MapsTo (f μ) (N μ : Set X) (N μ : Set X))
    {A : M → NonemptyCompacts X}
    (hA : ∀ μ, (A μ : Set X) = closure (⋂ n : ℕ, (f μ)^[n] '' (N μ : Set X))) :
    Dense {μ : M | ContinuousAt A μ} :=
  dense_of_mem_residual (mem_residual_continuousAt_attractor hf hN hinv hA)

end ResidualContinuity

end AttractorContinuation

/-! ### Geometric Hausdorff and measure bounds -/

section GeometricBounds

/-- If a point $x \in S$ in a normed real vector space satisfies
$\mathrm{ball}(x, r) \cap \partial S = \emptyset$, then the entire open ball
$\mathrm{ball}(x, r)$ is contained in $S$. -/
private lemma ball_subset_of_disjoint_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {r : ℝ} (hx : x ∈ S) (hdisj : Disjoint (Metric.ball x r) (frontier S)) :
    Metric.ball x r ⊆ S := by
  intro y hy
  by_cases hr : 0 < r
  · have hconn : IsPreconnected (Metric.ball x r) := (convex_ball x r).isPreconnected
    have hsub : Metric.ball x r ⊆ interior S ∪ (closure S)ᶜ := by
      intro z hz
      by_cases hzc : z ∈ closure S
      · left
        by_contra hzi
        exact Set.disjoint_left.mp hdisj hz ⟨hzc, hzi⟩
      · exact Or.inr hzc
    have hx_int : x ∈ interior S := by
      have hx_ball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
      rcases hsub hx_ball with h | h
      · exact h
      · exact (h (subset_closure hx)).elim
    have hsub_int : Metric.ball x r ⊆ interior S :=
      hconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
        (Set.disjoint_left.mpr fun z hzi hzc ↦ hzc (interior_subset_closure hzi))
        hsub ⟨x, Metric.mem_ball_self hr, hx_int⟩
    exact interior_subset (hsub_int hy)
  · exfalso
    rw [Metric.ball_eq_empty.mpr (not_lt.mp hr)] at hy
    exact hy

/-- **2D Euclidean Area-to-Frontier Distance Bound**: for any subset
$S \subseteq \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) of finite Lebesgue measure and any point
$x \in S$, the distance from $x$ to the topological frontier $\partial S$ satisfies
$\mathrm{infDist}(x, \partial S) \le \sqrt{\mathrm{vol}(S) / \pi}$. -/
theorem infDist_frontier_le_sqrt_volume_div_pi {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : volume S ≠ ⊤) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) :
    Metric.infDist x (frontier S) ≤ Real.sqrt ((volume S).toReal / Real.pi) := by
  set r := Metric.infDist x (frontier S)
  have hr_nonneg : 0 ≤ r := Metric.infDist_nonneg
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · rw [← hr0]
    exact Real.sqrt_nonneg _
  · have hdisj : Disjoint (Metric.ball x r) (frontier S) := by
      rw [Set.disjoint_left]
      intro y hy hyf
      have hle : r ≤ dist x y := Metric.infDist_le_dist_of_mem hyf
      have hlt : dist y x < r := Metric.mem_ball.mp hy
      rw [dist_comm] at hlt
      exact not_lt_of_ge hle hlt
    have hball_sub : Metric.ball x r ⊆ S := ball_subset_of_disjoint_frontier hx hdisj
    have hvol_le : volume (Metric.ball x r) ≤ volume S := measure_mono hball_sub
    rw [EuclideanSpace.volume_ball_fin_two x r] at hvol_le
    have hmul_le : r ^ 2 * Real.pi ≤ (volume S).toReal := by
      have h1 : ENNReal.ofReal (r ^ 2 * Real.pi) ≤ volume S := by
        rw [ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr_nonneg]
        exact hvol_le
      exact (ENNReal.ofReal_le_iff_le_toReal hS).mp h1
    have hsq_le : r ^ 2 ≤ (volume S).toReal / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr hmul_le
    calc
      r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr_nonneg).symm
      _ ≤ Real.sqrt ((volume S).toReal / Real.pi) := Real.sqrt_le_sqrt hsq_le

/-- **1D Interval-to-Finite-Set Hausdorff Semidistance Lower Bound**: for any $a, b \in \mathbb{R}$
and any nonempty finite subset $F \subset \mathbb{R}$,
$(b - a) / (2 |F|) \le \mathrm{hausdorffSemidist}([a, b], F)$. -/
theorem hausdorffSemidist_Icc_finset_ge (a b : ℝ) {F : Finset ℝ} (hF : F.Nonempty) :
    (b - a) / (2 * (F.card : ℝ)) ≤ Metric.hausdorffSemidist (Set.Icc a b) (F : Set ℝ) := by
  set d := Metric.hausdorffSemidist (Set.Icc a b) (F : Set ℝ)
  have hd_nonneg : 0 ≤ d := Metric.hausdorffSemidist_nonneg _ _
  have hFne : (F : Set ℝ).Nonempty := Finset.coe_nonempty.mpr hF
  have hcov : Set.Icc a b ⊆ ⋃ p ∈ F, Metric.closedBall p d := by
    intro x hx
    have hinf_le : Metric.infDist x (F : Set ℝ) ≤ d :=
      Metric.infDist_le_hausdorffSemidist (Metric.isBounded_Icc a b) hx
    obtain ⟨p, hpF, hxp⟩ := F.finite_toSet.isCompact.exists_infDist_eq_dist hFne x
    rw [mem_iUnion₂]
    refine ⟨p, hpF, Metric.mem_closedBall.mpr ?_⟩
    rw [← hxp]
    exact hinf_le
  have hvol : volume (Set.Icc a b) ≤ ∑ p ∈ F, volume (Metric.closedBall p d) := by
    calc
      volume (Set.Icc a b) ≤ volume (⋃ p ∈ F, Metric.closedBall p d) := measure_mono hcov
      _ ≤ ∑ p ∈ F, volume (Metric.closedBall p d) := measure_biUnion_finset_le F _
  simp only [Real.volume_Icc, Real.volume_closedBall, Finset.sum_const, nsmul_eq_mul] at hvol
  have hreal : b - a ≤ (F.card : ℝ) * (2 * d) := by
    have h1 : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal ((F.card : ℝ) * (2 * d)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast]
      exact hvol
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg zero_le_two hd_nonneg))).mp h1
  have hpos : 0 < 2 * (F.card : ℝ) := by
    have hcard : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    positivity
  rw [div_le_iff₀ hpos]
  linarith

/-- Symmetric Hausdorff distance corollary of `hausdorffSemidist_Icc_finset_ge`: for any
$a, b \in \mathbb{R}$ and nonempty finite $F \subset \mathbb{R}$,
$(b - a) / (2 |F|) \le \mathrm{hausdorffDist}([a, b], F)$. -/
theorem hausdorffDist_Icc_finset_ge (a b : ℝ) {F : Finset ℝ} (hF : F.Nonempty) :
    (b - a) / (2 * (F.card : ℝ)) ≤ Metric.hausdorffDist (Set.Icc a b) (F : Set ℝ) := by
  by_cases hab : a ≤ b
  · have hfin : Metric.hausdorffEDist (Set.Icc a b) (F : Set ℝ) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.nonempty_Icc.mpr hab)
        (Finset.coe_nonempty.mpr hF) (Metric.isBounded_Icc a b) F.finite_toSet.isBounded
    exact (hausdorffSemidist_Icc_finset_ge a b hF).trans
      (Metric.hausdorffSemidist_le_hausdorffDist hfin)
  · have hneg : b - a ≤ 0 := by linarith
    have hpos : (0 : ℝ) ≤ 2 * (F.card : ℝ) := by positivity
    exact (div_nonpos_of_nonpos_of_nonneg hneg hpos).trans Metric.hausdorffDist_nonneg

end GeometricBounds

/-! ### Nontrivial concrete witnesses -/

section Witnesses

private lemma half_mul_iterate (n : ℕ) (x : ℝ) :
    ((fun y : ℝ ↦ (1 / 2 : ℝ) * y)^[n] x) = (1 / 2 : ℝ) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

/-- Positive `[Nontrivial]` witness: `{0}` is a discrete metric attractor for the contraction
$x \mapsto \tfrac{1}{2} x$ on $\mathbb{R}$. -/
theorem isDiscreteAttractor_zero_half_mul :
    IsDiscreteAttractor (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ({0} : Set ℝ) := by
  refine ⟨isCompact_singleton, ?_, ?_, 1, zero_lt_one, ?_⟩
  · ext y
    simp
  · refine ⟨0, mem_singleton 0, ?_⟩
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact subset_closure ⟨0, rfl⟩
  · intro x _
    have hinf : (fun n : ℕ ↦ Metric.infDist (((fun y : ℝ ↦ (1 / 2 : ℝ) * y)^[n]) x) {0}) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |x| := by
      ext n
      rw [Metric.infDist_singleton, half_mul_iterate, Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)]
    rw [hinf]
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow.mul_const |x|

/-- Negative `[Nontrivial]` witness: `{0}` is not a discrete metric attractor for `id : ℝ → ℝ`. -/
theorem not_isDiscreteAttractor_zero_id :
    ¬ IsDiscreteAttractor (id : ℝ → ℝ) ({0} : Set ℝ) := by
  rintro ⟨_, _, _, r, hr, hattr⟩
  have hmem : r ∈ Metric.cthickening r ({0} : Set ℝ) := by
    refine Metric.mem_cthickening_of_dist_le r 0 r {0} (mem_singleton 0) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
  have htend := hattr r hmem
  have hconst : (fun n : ℕ ↦ Metric.infDist ((id : ℝ → ℝ)^[n] r) {0}) = fun _ ↦ r := by
    ext n
    simp [Metric.infDist_singleton, abs_of_pos hr]
  rw [hconst] at htend
  have h0 : (0 : ℝ) = r := tendsto_nhds_unique htend tendsto_const_nhds
  exact hr.ne h0

/-- Non-vacuity witness for `Dynamics.IsDiscreteAttractor` on $\mathbb{R}$. -/
theorem exists_isDiscreteAttractor_real :
    ∃ (f : ℝ → ℝ) (A : Set ℝ), IsDiscreteAttractor f A :=
  ⟨fun x ↦ (1 / 2 : ℝ) * x, {0}, isDiscreteAttractor_zero_half_mul⟩

/-- Non-tautology witness for `Dynamics.IsDiscreteAttractor` on $\mathbb{R}$. -/
theorem exists_not_isDiscreteAttractor_real :
    ∃ (f : ℝ → ℝ) (A : Set ℝ), ¬ IsDiscreteAttractor f A :=
  ⟨id, {0}, not_isDiscreteAttractor_zero_id⟩

/-- Concrete parametric family witness: for the constant contraction family
$f_\mu(x) = \tfrac{1}{2} x$ on $\mathbb{R}$ over the compact parameter interval $M = [0, 1]$ with
trapping region $N(\mu) = [-1, 1]$, the constant attractor family $A(\mu) = \{0\}$ is continuous on
$M$. -/
theorem continuous_const_attractor_family :
    Continuous (fun _ : Set.Icc (0 : ℝ) 1 ↦
      (⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty 0⟩ : NonemptyCompacts ℝ)) := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x
  have hf : Continuous fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ f p.1 p.2 :=
    continuous_const.mul continuous_snd
  let N : Set.Icc (0 : ℝ) 1 → NonemptyCompacts ℝ := fun _ ↦
    ⟨⟨Set.Icc (-1) 1, isCompact_Icc⟩, Set.nonempty_Icc.mpr (by norm_num)⟩
  refine continuous_of_uniform_hausdorffDist_iterateImage (N := N) hf continuous_const
    fun ε hε ↦ ?_
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨N₀, fun n hn _ ↦ ?_⟩
  have hbound : (1 / 2 : ℝ) ^ n < ε := by
    have h := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) n)] at h
  have hle : Metric.hausdorffDist ((fun x : ℝ ↦ (1 / 2 : ℝ) * x)^[n] '' Set.Icc (-1) 1) {0} ≤
      (1 / 2 : ℝ) ^ n := by
    refine Metric.hausdorffDist_le_of_mem_dist (pow_nonneg (by norm_num) n) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨0, mem_singleton 0, ?_⟩
      rw [half_mul_iterate, Real.dist_eq, sub_zero, abs_mul,
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)]
      have hxabs : |x| ≤ 1 := abs_le.mpr hx
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    · intro y hy
      rw [mem_singleton_iff.mp hy]
      refine ⟨0, ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩, by simp⟩
      rw [half_mul_iterate, mul_zero]
  exact hle.trans_lt hbound

end Witnesses

end Dynamics
