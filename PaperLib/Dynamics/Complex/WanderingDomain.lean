/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Complex.FatouJulia

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Topology.ConnectedComponents

/-!
# Planar Fatou Components and Wandering Domains

This module develops the theory of connected components of the planar Fatou set
$\mathcal{F}(f) \subseteq \mathbb{C}$ (planar Fatou components) and disjoint-iterate wandering
domains for self-maps $f : \mathbb{C} \to \mathbb{C}$, building on
`PaperLib.Dynamics.Complex.FatouJulia`.

We establish the basic topological structure of planar Fatou components (openness, connectedness,
nonemptiness, boundary containment in the Julia set, and the equality-or-disjointness dichotomy),
frontier and Fatou-criterion recognition theorems, forward component-mapping and
iterate-surjectivity for proper maps or bounded components of nonconstant entire maps, equivalence
between image-disjointness and component-disjointness under properness or boundedness, affine
conjugacy and positive-iterate invariance, periodic exclusion of wandering domains, and complete
classifications for constant maps, degree-$d$ monomials ($d \ge 2$), and complex affine maps. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Dynamics.PlanarFatouComponent`: predicate asserting that $U \subseteq \mathbb{C}$ is the
  connected component in $\mathcal{F}(f)$ of some point $z \in \mathcal{F}(f)$.
- `Dynamics.DisjointIterateWanderingDomain`: predicate asserting that $U$ is a planar Fatou
  component whose forward iterate images $f^{[m]}(U)$ ($m \in \mathbb{N}$) are pairwise disjoint.

## Main results

- `Dynamics.PlanarFatouComponent.isOpen`, `Dynamics.PlanarFatouComponent.nonempty`,
  `Dynamics.PlanarFatouComponent.isConnected`, `Dynamics.PlanarFatouComponent.subset_fatouSet`,
  `Dynamics.PlanarFatouComponent.frontier_subset_juliaSet`,
  `Dynamics.PlanarFatouComponent.connectedComponentIn_eq`,
  `Dynamics.PlanarFatouComponent.eq_of_not_disjoint`,
  `Dynamics.PlanarFatouComponent.eq_or_disjoint`: topological structure and partition dichotomy.
- `Dynamics.planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet`,
  `Dynamics.planarFatouComponent_iff_frontier_subset_juliaSet`,
  `Dynamics.planarFatouComponent_of_isLocallyBoundedOn`,
  `Dynamics.planarFatouComponent_of_mapsTo_bounded`,
  `Dynamics.planarFatouComponent_of_tendstoLocallyUniformlyCoboundedOn`: boundary and analytic
  Fatou-component recognition criteria.
- `Dynamics.PlanarFatouComponent.mapsTo_connectedComponentIn`,
  `Dynamics.PlanarFatouComponent.image_iterate_eq_connectedComponentIn_of_tendsto_cobounded`,
  `Dynamics.PlanarFatouComponent.image_iterate_eq_connectedComponentIn_of_isBounded`,
  `Dynamics.DisjointIterateWanderingDomain.disjoint_connectedComponentIn_iterate`,
  `Dynamics.disjointIterateWanderingDomain_of_pairwise_disjoint_components`,
  `Dynamics.disjointIterateWanderingDomain_iff_pairwise_disjoint_components_of_tendsto_cobounded`,
  `Dynamics.disjointIterateWanderingDomain_iff_pairwise_disjoint_components_of_isBounded`:
  dynamical component mapping, forward surjectivity, and wandering-component equivalence.
- `Dynamics.PlanarFatouComponent.affine_conj`, `Dynamics.planarFatouComponent_affine_conj_iff`,
  `Dynamics.DisjointIterateWanderingDomain.affine_conj`,
  `Dynamics.disjointIterateWanderingDomain_affine_conj_iff`,
  `Dynamics.planarFatouComponent_iterate_iff`, `Dynamics.DisjointIterateWanderingDomain.iterate`,
  `Dynamics.disjointIterateWanderingDomain_iterate_iff`,
  `Dynamics.disjointIterateWanderingDomain_polynomial_iterate_iff`: affine conjugacy and iterate
  invariance.
- `Dynamics.not_disjointIterateWanderingDomain_of_periodic`,
  `Dynamics.not_disjointIterateWanderingDomain_const`,
  `Dynamics.planarFatouComponent_pow_iff`, `Dynamics.not_disjointIterateWanderingDomain_pow`,
  `Dynamics.fatouSet_affine`, `Dynamics.planarFatouComponent_affine_iff`,
  `Dynamics.not_disjointIterateWanderingDomain_affine`: non-wandering criteria and concrete
  classifications.

## References

- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006, §§4–5, ISBN 978-0-691-12488-9.
- A. F. Beardon, *Iteration of Rational Functions: Complex Analytic Dynamical Systems*, Graduate
  Texts in Mathematics 132, Springer-Verlag, New York, 1991, Chapters 5 & 9,
  DOI: 10.1007/978-1-4612-4422-6, ISBN 978-0-387-97589-4.
- L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext: Tracts in Mathematics,
  Springer-Verlag, New York, 1993, Chapters III–IV, DOI: 10.1007/978-1-4612-4364-9,
  ISBN 978-0-387-97942-7.
- W. Bergweiler, *Iteration of meromorphic functions*, Bull. Amer. Math. Soc. (N.S.) 29 (1993),
  no. 2, 151–188, DOI: 10.1090/S0273-0979-1993-00432-4.
* Adi Glücksam, Leticia Pardo-Simón, *Simply Connected Wandering Domains of Small Order Entire
  Functions*, arXiv:2511.23343 (2025) (source licensed under CC BY 4.0).

## Tags

Fatou component, wandering domain, complex dynamics, entire function
-/

public section

namespace Dynamics

open Filter Metric Polynomial Set Topology

/-! ### Planar Fatou Components and Wandering Domains: Definitions -/

section Definitions

/-- A subset $U \subseteq \mathbb{C}$ is a **planar Fatou component** of $f : \mathbb{C} \to
\mathbb{C}$ if it is the connected component of some point $z \in \mathcal{F}(f)$ inside
$\mathcal{F}(f)$. -/
@[expose] def PlanarFatouComponent (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z

/-- Definitional unfolding of `Dynamics.PlanarFatouComponent`. -/
theorem planarFatouComponent_def (f : ℂ → ℂ) (U : Set ℂ) :
    PlanarFatouComponent f U = (∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z) :=
  rfl

/-- Characterization of `Dynamics.PlanarFatouComponent`. -/
@[simp, grind =]
theorem planarFatouComponent_iff {f : ℂ → ℂ} {U : Set ℂ} :
    PlanarFatouComponent f U ↔ ∃ z ∈ fatouSet f, U = connectedComponentIn (fatouSet f) z :=
  Iff.rfl

/-- A subset $U \subseteq \mathbb{C}$ is a **disjoint-iterate wandering domain** of $f : \mathbb{C}
\to \mathbb{C}$ if $U$ is a planar Fatou component of $f$ whose forward iterate images $f^{[n]}(U)$
($n \in \mathbb{N}$) are pairwise disjoint. -/
@[expose] def DisjointIterateWanderingDomain (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  PlanarFatouComponent f U ∧ Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' U) (f^[n] '' U)

/-- Definitional unfolding of `Dynamics.DisjointIterateWanderingDomain`. -/
theorem disjointIterateWanderingDomain_def (f : ℂ → ℂ) (U : Set ℂ) :
    DisjointIterateWanderingDomain f U =
      (PlanarFatouComponent f U ∧ Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' U) (f^[n] '' U)) :=
  rfl

/-- Characterization of `Dynamics.DisjointIterateWanderingDomain`. -/
@[simp, grind =]
theorem disjointIterateWanderingDomain_iff {f : ℂ → ℂ} {U : Set ℂ} :
    DisjointIterateWanderingDomain f U ↔
      PlanarFatouComponent f U ∧ Pairwise fun m n : ℕ ↦ Disjoint (f^[m] '' U) (f^[n] '' U) :=
  Iff.rfl

/-- Every disjoint-iterate wandering domain of $f$ is a planar Fatou component of $f$. -/
theorem DisjointIterateWanderingDomain.planarFatouComponent {f : ℂ → ℂ} {U : Set ℂ}
    (hU : DisjointIterateWanderingDomain f U) : PlanarFatouComponent f U :=
  hU.1

/-- Distinct iterates of a wandering domain $U$ have disjoint images $f^{[m]}(U)$ and
$f^{[n]}(U)$. -/
theorem DisjointIterateWanderingDomain.disjoint_iterate_image {f : ℂ → ℂ} {U : Set ℂ}
    (hU : DisjointIterateWanderingDomain f U) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (f^[m] '' U) (f^[n] '' U) :=
  hU.2 hmn

/-- No positive iterate of a point in a wandering domain $U$ returns to $U$. -/
theorem DisjointIterateWanderingDomain.iterate_apply_notMem {f : ℂ → ℂ} {U : Set ℂ}
    (hU : DisjointIterateWanderingDomain f U) {z : ℂ} (hz : z ∈ U) {n : ℕ} (hn : 0 < n) :
    f^[n] z ∉ U := by
  intro hmem
  have hdisj := hU.disjoint_iterate_image hn.ne'
  refine disjoint_left.mp hdisj (mem_image_of_mem (f^[n]) hz) ?_
  simpa using hmem

/-- Distinct iterates of points in a wandering domain never coincide. -/
theorem DisjointIterateWanderingDomain.iterate_apply_ne {f : ℂ → ℂ} {U : Set ℂ}
    (hU : DisjointIterateWanderingDomain f U) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U)
    {m n : ℕ} (hmn : m ≠ n) :
    f^[m] z ≠ f^[n] w := fun heq ↦
  disjoint_left.mp (hU.disjoint_iterate_image hmn) (mem_image_of_mem _ hz)
    ⟨w, hw, heq.symm⟩

end Definitions

/-! ### Topological Structure and Recognition Criteria for Planar Fatou Components -/

section PlanarFatouComponentTopology

namespace PlanarFatouComponent

variable {f : ℂ → ℂ} {U V : Set ℂ}

/-- Every planar Fatou component of $f$ is contained in $\mathcal{F}(f)$. -/
theorem subset_fatouSet (hU : PlanarFatouComponent f U) : U ⊆ fatouSet f := by
  obtain ⟨_, -, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

/-- Every planar Fatou component is nonempty. -/
theorem nonempty (hU : PlanarFatouComponent f U) : U.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨z, mem_connectedComponentIn hz⟩

/-- Every planar Fatou component is connected. -/
theorem isConnected (hU : PlanarFatouComponent f U) : IsConnected U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩

/-- Every planar Fatou component is open in $\mathbb{C}$. -/
theorem isOpen (hU : PlanarFatouComponent f U) : IsOpen U := by
  obtain ⟨_, -, rfl⟩ := hU
  exact (isOpen_fatouSet f).connectedComponentIn

/-- A planar Fatou component equals the connected component in $\mathcal{F}(f)$ of any of its
points. -/
theorem connectedComponentIn_eq (hU : PlanarFatouComponent f U) {w : ℂ} (hw : w ∈ U) :
    U = connectedComponentIn (fatouSet f) w := by
  obtain ⟨z, -, rfl⟩ := hU
  exact _root_.connectedComponentIn_eq hw

/-- The topological frontier $\partial U$ of every planar Fatou component $U$ lies in the Julia
set $\mathcal{J}(f)$. -/
theorem frontier_subset_juliaSet (hU : PlanarFatouComponent f U) : frontier U ⊆ juliaSet f := by
  obtain ⟨z, -, rfl⟩ := hU
  intro w hw hwF
  exact TauCeti.frontier_connectedComponentIn_subset_compl (isOpen_fatouSet f) z hw hwF

/-- No point of a planar Fatou component belongs to its frontier. -/
theorem notMem_frontier (hU : PlanarFatouComponent f U) {w : ℂ} (hw : w ∈ U) :
    w ∉ frontier U := fun hw_fr ↦
  hw_fr.2 (hU.isOpen.interior_eq.symm ▸ hw)

/-- Two planar Fatou components of $f$ that are not disjoint must be equal. -/
theorem eq_of_not_disjoint (hU : PlanarFatouComponent f U) (hV : PlanarFatouComponent f V)
    (hne : ¬ Disjoint U V) : U = V := by
  obtain ⟨w, hwU, hwV⟩ := not_disjoint_iff.mp hne
  exact (hU.connectedComponentIn_eq hwU).trans (hV.connectedComponentIn_eq hwV).symm

/-- Any two planar Fatou components of $f$ are either equal or disjoint. -/
theorem eq_or_disjoint (hU : PlanarFatouComponent f U) (hV : PlanarFatouComponent f V) :
    U = V ∨ Disjoint U V := by
  by_cases hdisj : Disjoint U V
  · exact Or.inr hdisj
  · exact Or.inl (hU.eq_of_not_disjoint hV hdisj)

end PlanarFatouComponent

/-- **Boundary recognition criterion for planar Fatou components**: any connected nonempty subset
$U \subseteq \mathcal{F}(f)$ whose topological frontier $\partial U$ lies in $\mathcal{J}(f)$ is
a planar Fatou component of $f$ (in particular, $U$ is automatically open). -/
theorem planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet
    {f : ℂ → ℂ} {U : Set ℂ} (hUc : IsConnected U) (hUF : U ⊆ fatouSet f)
    (hfr : frontier U ⊆ juliaSet f) : PlanarFatouComponent f U := by
  have hU_open : IsOpen U := interior_eq_iff_isOpen.mp <| Subset.antisymm interior_subset
    fun x hx ↦ by_contra fun hx_int ↦ hfr ⟨subset_closure hx, hx_int⟩ (hUF hx)
  obtain ⟨z, hzU⟩ := hUc.nonempty
  have hzF : z ∈ fatouSet f := hUF hzU
  let C : Set ℂ := connectedComponentIn (fatouSet f) z
  have hUC : U ⊆ C := hUc.isPreconnected.subset_connectedComponentIn hzU hUF
  have hCU : C ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU_open
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨z, mem_connectedComponentIn hzF, hzU⟩
    intro x hxC
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · refine Or.inr fun hx_cl ↦ ?_
      have hx_int : x ∉ interior U := fun hxi ↦ hxU (interior_subset hxi)
      exact hfr ⟨hx_cl, hx_int⟩ (connectedComponentIn_subset (fatouSet f) z hxC)
  exact ⟨z, hzF, Subset.antisymm hUC hCU⟩

/-- **Exact topological characterization of planar Fatou components**: $U \subseteq \mathbb{C}$
is a planar Fatou component of $f$ if and only if $U$ is connected, $U \subseteq \mathcal{F}(f)$,
and $\partial U \subseteq \mathcal{J}(f)$. -/
theorem planarFatouComponent_iff_frontier_subset_juliaSet
    {f : ℂ → ℂ} {U : Set ℂ} :
    PlanarFatouComponent f U ↔ IsConnected U ∧ U ⊆ fatouSet f ∧ frontier U ⊆ juliaSet f :=
  ⟨fun hU ↦ ⟨hU.isConnected, hU.subset_fatouSet, hU.frontier_subset_juliaSet⟩,
    fun ⟨hUc, hUF, hfr⟩ ↦
      planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet
        hUc hUF hfr⟩

/-- **Local-boundedness recognition criterion for planar Fatou components**: if $f$ is entire,
$U \subseteq \mathbb{C}$ is open and connected, $(f^{[n]})$ is locally bounded on $U$, and
$\partial U \subseteq \mathcal{J}(f)$, then $U$ is a planar Fatou component of $f$. -/
theorem planarFatouComponent_of_isLocallyBoundedOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hUo : IsOpen U) (hUc : IsConnected U)
    (hbdd : TauCeti.IsLocallyBoundedOn (fun n : ℕ ↦ f^[n]) U)
    (hfr : frontier U ⊆ juliaSet f) : PlanarFatouComponent f U :=
  planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet hUc
    (subset_fatouSet_of_isLocallyBoundedOn hf hUo hbdd) hfr

/-- **Bounded-image recognition criterion for planar Fatou components**: if $f$ is entire,
$U \subseteq \mathbb{C}$ is open and connected, every iterate maps $U$ into a fixed bounded set
$B$, and $\partial U \subseteq \mathcal{J}(f)$, then $U$ is a planar Fatou component of $f$. -/
theorem planarFatouComponent_of_mapsTo_bounded {f : ℂ → ℂ} {U B : Set ℂ}
    (hf : Differentiable ℂ f) (hUo : IsOpen U) (hUc : IsConnected U)
    (hB : Bornology.IsBounded B) (hmaps : ∀ n : ℕ, MapsTo (f^[n]) U B)
    (hfr : frontier U ⊆ juliaSet f) : PlanarFatouComponent f U :=
  planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet hUc
    (subset_fatouSet_of_mapsTo_bounded hf hUo hB hmaps) hfr

/-- **Escape recognition criterion for planar Fatou components**: if $f$ is entire,
$U \subseteq \mathbb{C}$ is open and connected, $(f^{[n]})$ diverges locally uniformly to $\infty$
on $U$, and $\partial U \subseteq \mathcal{J}(f)$, then $U$ is a planar Fatou component of $f$. -/
theorem planarFatouComponent_of_tendstoLocallyUniformlyCoboundedOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hUo : IsOpen U) (hUc : IsConnected U)
    (hesc : TendstoLocallyUniformlyCoboundedOn (fun n : ℕ ↦ f^[n]) U)
    (hfr : frontier U ⊆ juliaSet f) : PlanarFatouComponent f U :=
  planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet hUc
    (subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn hf hUo hesc) hfr

end PlanarFatouComponentTopology

/-! ### Dynamical Mapping, Wandering Component Equivalence, Conjugacy, and Iterates -/

section DynamicsAndInvariance

private lemma isOpenMap_of_nonconstant_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) : IsOpenMap f := by
  rcases (hf.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with
    ⟨w, hw⟩ | hopen
  · obtain ⟨z₁, z₂, hne⟩ := hnc
    exact False.elim (hne (by rw [hw z₁, hw z₂]))
  · exact hopen

private lemma mapsTo_iterate_fatouSet_of_nonconstant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) (n : ℕ) :
    MapsTo (f^[n]) (fatouSet f) (fatouSet f) := by
  induction n with
  | zero => exact mapsTo_id _
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    exact mapsTo_fatouSet_of_nonconstant hf hnc (ih hz)

private lemma mapsTo_iterate_juliaSet {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    MapsTo (f^[n]) (juliaSet f) (juliaSet f) := by
  induction n with
  | zero => exact mapsTo_id _
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    exact mapsTo_juliaSet hf (ih hz)

private lemma image_eq_connectedComponentIn_of_isClosed_in_component {f : ℂ → ℂ} {U V : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hUo : IsOpen U) (hU_ne : U.Nonempty) (hVc : IsConnected V)
    (hmaps : MapsTo f U V) (hcl : closure (f '' U) ∩ V ⊆ f '' U) : f '' U = V := by
  have hopen : IsOpen (f '' U) := (isOpenMap_of_nonconstant_entire hf hnc) U hUo
  have hsub_clopen : IsClopen (((↑) : V → ℂ) ⁻¹' (f '' U)) :=
    ⟨(by
        ext ⟨w, hwV⟩
        exact ⟨fun hw ↦ subset_closure hw, fun hw ↦ hcl ⟨hw, hwV⟩⟩ :
          ((↑) : V → ℂ) ⁻¹' (f '' U) = ((↑) : V → ℂ) ⁻¹' closure (f '' U)) ▸
        isClosed_closure.preimage continuous_subtypeVal,
      hopen.preimage continuous_subtypeVal⟩
  have hpre : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hVc.isPreconnected
  obtain ⟨w, hwU⟩ := hU_ne
  have huniv := hsub_clopen.eq_univ ⟨⟨f w, hmaps hwU⟩, w, hwU, rfl⟩
  refine Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) fun y hyV ↦ ?_
  exact (huniv ▸ mem_univ (⟨y, hyV⟩ : V) : (⟨y, hyV⟩ : V) ∈ ((↑) : V → ℂ) ⁻¹' (f '' U))

private lemma image_eq_connectedComponentIn_of_closure_mem {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) {w : ℂ} (hw : w ∈ U)
    (hsurj : ∀ y ∈ closure (f '' U) ∩ connectedComponentIn (fatouSet f) (f w),
      ∃ a ∈ closure U, f a = y) :
    f '' U = connectedComponentIn (fatouSet f) (f w) := by
  let V : Set ℂ := connectedComponentIn (fatouSet f) (f w)
  have hfwF : f w ∈ fatouSet f :=
    mapsTo_fatouSet_of_nonconstant hf hnc (hU.subset_fatouSet hw)
  have hVc : IsConnected V :=
    ⟨⟨f w, mem_connectedComponentIn hfwF⟩, isPreconnected_connectedComponentIn⟩
  have hmaps : MapsTo f U V := by
    have hpre : IsPreconnected (f '' U) :=
      hU.isConnected.isPreconnected.image f hf.continuous.continuousOn
    exact mapsTo_iff_image_subset.mpr <| hpre.subset_connectedComponentIn (mem_image_of_mem f hw)
      (image_subset_iff.mpr fun z hz ↦
        mapsTo_fatouSet_of_nonconstant hf hnc (hU.subset_fatouSet hz))
  refine image_eq_connectedComponentIn_of_isClosed_in_component hf hnc hU.isOpen hU.nonempty hVc
    hmaps fun y hy ↦ ?_
  obtain ⟨a, ha_cl, hfa⟩ := hsurj y hy
  have ha_not_fr : a ∉ frontier U := fun ha_fr ↦
    mapsTo_juliaSet hf (hU.frontier_subset_juliaSet ha_fr)
      (hfa.symm ▸ connectedComponentIn_subset (fatouSet f) (f w) hy.2)
  have haU : a ∈ U := hU.isOpen.interior_eq ▸ by_contra fun hni ↦ ha_not_fr ⟨ha_cl, hni⟩
  exact ⟨a, haU, hfa⟩

private lemma image_eq_connectedComponentIn_of_tendsto_cobounded {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hU : PlanarFatouComponent f U) {w : ℂ} (hw : w ∈ U) :
    f '' U = connectedComponentIn (fatouSet f) (f w) := by
  refine image_eq_connectedComponentIn_of_closure_mem hf hnc hU hw fun y ⟨hy_cl, _⟩ ↦ ?_
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hy_cl
  choose x hxU hfx using hu_mem
  have hnorm_cob : Tendsto (fun z : ℂ ↦ ‖f z‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hcob
  obtain ⟨M, -, hM⟩ :=
    (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp
      ((tendsto_atTop.mp hnorm_cob) (‖y‖ + 1))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_lim 1 zero_lt_one
  have hx_le : ∀ k ≥ N, x k ∈ closedBall (0 : ℂ) M := fun k hk ↦ by_contra fun hk_not ↦ by
    have hlt : ‖y‖ + 1 ≤ ‖f (x k)‖ := hM hk_not
    have hdist : dist (u k) y < 1 := hN k hk
    have htri : ‖u k‖ ≤ ‖y‖ + dist (u k) y := by
      have hsum : y + (u k - y) = u k := by ring
      calc
        ‖u k‖ = ‖y + (u k - y)‖ := by rw [hsum]
        _ ≤ ‖y‖ + ‖u k - y‖ := norm_add_le y (u k - y)
        _ = ‖y‖ + dist (u k) y := by rw [dist_eq_norm]
    rw [hfx k] at hlt
    linarith
  obtain ⟨a, -, φ, hφ, ha_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq (fun k ↦ hx_le (k + N) (Nat.le_add_left N k))
  have ha_cl : a ∈ closure U := mem_closure_of_tendsto ha_lim (Eventually.of_forall fun k ↦ hxU _)
  have hsub_lim : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 y) :=
    hu_lim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hsub_f : Tendsto (fun k ↦ f (x (φ k + N))) atTop (𝓝 y) := by
    simpa only [hfx] using hsub_lim
  exact ⟨a, ha_cl, tendsto_nhds_unique (hf.continuous.continuousAt.tendsto.comp ha_lim) hsub_f⟩

private lemma image_eq_connectedComponentIn_of_isBounded {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (hUbdd : Bornology.IsBounded U) {w : ℂ} (hw : w ∈ U) :
    f '' U = connectedComponentIn (fatouSet f) (f w) := by
  refine image_eq_connectedComponentIn_of_closure_mem hf hnc hU hw fun y ⟨hy_cl, _⟩ ↦ ?_
  have hcpt : IsClosed (f '' closure U) := (hUbdd.isCompact_closure.image hf.continuous).isClosed
  exact (closure_minimal (image_mono subset_closure) hcpt) hy_cl

/-- **Forward component mapping for nonconstant entire maps**: if $f : \mathbb{C} \to
\mathbb{C}$ is nonconstant and entire, and $U$ is a planar Fatou component of $f$ containing $w$,
then for every $n \in \mathbb{N}$ the iterate $f^{[n]}$ maps $U$ into the planar Fatou component
of $f^{[n]}(w)$. -/
theorem PlanarFatouComponent.mapsTo_connectedComponentIn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (n : ℕ) {w : ℂ} (hw : w ∈ U) :
    MapsTo (f^[n]) U (connectedComponentIn (fatouSet f) (f^[n] w)) := by
  have hpre : IsPreconnected (f^[n] '' U) :=
    hU.isConnected.isPreconnected.image (f^[n]) (hf.continuous.iterate n).continuousOn
  refine mapsTo_iff_image_subset.mpr ?_
  exact hpre.subset_connectedComponentIn (mem_image_of_mem (f^[n]) hw)
    (image_subset_iff.mpr fun z hz ↦
      mapsTo_iterate_fatouSet_of_nonconstant hf hnc n (hU.subset_fatouSet hz))

/-- For a nonconstant entire map $f$ and any $w$ in a planar Fatou component $U$, the component of
$f^{[n]}(w)$ in $\mathcal{F}(f)$ is a planar Fatou component of $f$. -/
theorem PlanarFatouComponent.planarFatouComponent_connectedComponentIn_iterate {f : ℂ → ℂ}
    {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (n : ℕ) {w : ℂ} (hw : w ∈ U) :
    PlanarFatouComponent f (connectedComponentIn (fatouSet f) (f^[n] w)) :=
  ⟨f^[n] w, mapsTo_iterate_fatouSet_of_nonconstant hf hnc n (hU.subset_fatouSet hw), rfl⟩

/-- For a nonconstant entire map $f$ and planar Fatou component $U$, each iterate $f^{[n]}$ maps $U$
into some planar Fatou component $V$ of $f$. -/
theorem PlanarFatouComponent.exists_planarFatouComponent_mapsTo_iterate {f : ℂ → ℂ}
    {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (n : ℕ) :
    ∃ V : Set ℂ, PlanarFatouComponent f V ∧ MapsTo (f^[n]) U V := by
  obtain ⟨w, hw⟩ := hU.nonempty
  exact ⟨connectedComponentIn (fatouSet f) (f^[n] w),
    hU.planarFatouComponent_connectedComponentIn_iterate hf hnc n hw,
    hU.mapsTo_connectedComponentIn hf hnc n hw⟩

/-- **Exact forward-image surjectivity for proper entire maps**: if $f : \mathbb{C} \to \mathbb{C}$
is nonconstant, entire, and proper at infinity ($\lim_{\lVert z \rVert \to \infty} \lVert f(z)
\rVert = \infty$), then for every planar Fatou component $U$ containing $w$ and every $n \in
\mathbb{N}$, $f^{[n]}(U)$ equals the entire Fatou component containing $f^{[n]}(w)$. -/
theorem PlanarFatouComponent.image_iterate_eq_connectedComponentIn_of_tendsto_cobounded
    {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hU : PlanarFatouComponent f U) (n : ℕ) {w : ℂ} (hw : w ∈ U) :
    f^[n] '' U = connectedComponentIn (fatouSet f) (f^[n] w) := by
  induction n with
  | zero => simpa using hU.connectedComponentIn_eq hw
  | succ n ih =>
    have hUn : PlanarFatouComponent f (f^[n] '' U) := by
      rw [ih]
      exact hU.planarFatouComponent_connectedComponentIn_iterate hf hnc n hw
    have hwn : f^[n] w ∈ f^[n] '' U := mem_image_of_mem _ hw
    rw [Function.iterate_succ', Set.image_comp, Function.comp_apply]
    exact image_eq_connectedComponentIn_of_tendsto_cobounded hf hnc hcob hUn hwn

/-- **Exact forward-image surjectivity for bounded planar Fatou components**: if
$f : \mathbb{C} \to \mathbb{C}$ is nonconstant and entire, and $U$ is a bounded planar Fatou
component containing $w$, then for every $n \in \mathbb{N}$, $f^{[n]}(U)$ is bounded and equals
the full planar Fatou component of $f^{[n]}(w)$. -/
theorem PlanarFatouComponent.image_iterate_eq_connectedComponentIn_of_isBounded
    {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (hUbdd : Bornology.IsBounded U) (n : ℕ) {w : ℂ}
    (hw : w ∈ U) :
    Bornology.IsBounded (f^[n] '' U) ∧
      f^[n] '' U = connectedComponentIn (fatouSet f) (f^[n] w) := by
  induction n with
  | zero => exact ⟨by simpa using hUbdd, by simpa using hU.connectedComponentIn_eq hw⟩
  | succ n ih =>
    obtain ⟨hbdd_n, heq_n⟩ := ih
    have hUn : PlanarFatouComponent f (f^[n] '' U) := by
      rw [heq_n]
      exact hU.planarFatouComponent_connectedComponentIn_iterate hf hnc n hw
    have hwn : f^[n] w ∈ f^[n] '' U := mem_image_of_mem _ hw
    have hstep := image_eq_connectedComponentIn_of_isBounded hf hnc hUn hbdd_n hwn
    have hbdd_succ : Bornology.IsBounded (f '' (f^[n] '' U)) :=
      ((hbdd_n.isCompact_closure.image hf.continuous).isBounded).subset (image_mono subset_closure)
    rw [Function.iterate_succ', Set.image_comp, Function.comp_apply]
    exact ⟨hbdd_succ, hstep⟩

/-- For any nonconstant entire map $f$ and wandering domain $U$ containing $w$, $U$ is disjoint
from the Fatou component of $f^{[n]}(w)$ for every $n \ge 1$. -/
theorem DisjointIterateWanderingDomain.disjoint_connectedComponentIn_iterate
    {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : DisjointIterateWanderingDomain f U) {w : ℂ} (hw : w ∈ U) {n : ℕ} (hn : 0 < n) :
    Disjoint U (connectedComponentIn (fatouSet f) (f^[n] w)) := by
  have hUn : PlanarFatouComponent f (connectedComponentIn (fatouSet f) (f^[n] w)) :=
    hU.planarFatouComponent.planarFatouComponent_connectedComponentIn_iterate hf hnc n hw
  rcases hU.planarFatouComponent.eq_or_disjoint hUn with heq | hdisj
  · exfalso
    have hmem : f^[n] w ∈ U := heq ▸ mem_connectedComponentIn
      (mapsTo_iterate_fatouSet_of_nonconstant hf hnc n
        (hU.planarFatouComponent.subset_fatouSet hw))
    exact hU.iterate_apply_notMem hw hn hmem
  · exact hdisj

/-- For a proper nonconstant entire map $f$, every wandering domain $U$ containing $w$ has
pairwise disjoint forward Fatou components `connectedComponentIn (fatouSet f) (f^[n] w)`. -/
theorem DisjointIterateWanderingDomain.pairwise_disjoint_connectedComponentIn_of_tendsto_cobounded
    {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hU : DisjointIterateWanderingDomain f U) {w : ℂ} (hw : w ∈ U) :
    Pairwise fun m n : ℕ ↦
      Disjoint (connectedComponentIn (fatouSet f) (f^[m] w))
        (connectedComponentIn (fatouSet f) (f^[n] w)) := by
  intro m n hmn
  rw [← hU.planarFatouComponent.image_iterate_eq_connectedComponentIn_of_tendsto_cobounded
      hf hnc hcob m hw,
    ← hU.planarFatouComponent.image_iterate_eq_connectedComponentIn_of_tendsto_cobounded
      hf hnc hcob n hw]
  exact hU.disjoint_iterate_image hmn

/-- For any nonconstant entire map $f$ and bounded wandering domain $U$ containing $w$, the forward
Fatou components `connectedComponentIn (fatouSet f) (f^[n] w)` are pairwise disjoint. -/
theorem DisjointIterateWanderingDomain.pairwise_disjoint_connectedComponentIn_of_isBounded
    {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : DisjointIterateWanderingDomain f U) (hUbdd : Bornology.IsBounded U)
    {w : ℂ} (hw : w ∈ U) :
    Pairwise fun m n : ℕ ↦
      Disjoint (connectedComponentIn (fatouSet f) (f^[m] w))
        (connectedComponentIn (fatouSet f) (f^[n] w)) := by
  intro m n hmn
  rw [← (hU.planarFatouComponent.image_iterate_eq_connectedComponentIn_of_isBounded
      hf hnc hUbdd m hw).2,
    ← (hU.planarFatouComponent.image_iterate_eq_connectedComponentIn_of_isBounded
      hf hnc hUbdd n hw).2]
  exact hU.disjoint_iterate_image hmn

/-- If a wandering domain $U$ maps surjectively onto each forward Fatou component
$U_n = \mathrm{comp}_{\mathcal{F}(f)}(f^{[n]}(w))$, then the components $U_n$ are pairwise
disjoint. -/
theorem DisjointIterateWanderingDomain.pairwise_disjoint_connectedComponentIn_of_image_eq
    {f : ℂ → ℂ} {U : Set ℂ} (hU : DisjointIterateWanderingDomain f U) {w : ℂ}
    (hsurj : ∀ n : ℕ, f^[n] '' U = connectedComponentIn (fatouSet f) (f^[n] w)) :
    Pairwise fun m n : ℕ ↦
      Disjoint (connectedComponentIn (fatouSet f) (f^[m] w))
        (connectedComponentIn (fatouSet f) (f^[n] w)) := fun m n hmn ↦ by
  dsimp only
  rw [← hsurj m, ← hsurj n]
  exact hU.disjoint_iterate_image hmn

/-- **Component-disjointness implies wandering**: if $f$ is nonconstant entire and $U$ is a
planar Fatou component containing $w$ whose forward components
$\mathrm{comp}_{\mathcal{F}(f)}(f^{[n]}(w))$ ($n \in \mathbb{N}$) are pairwise disjoint, then $U$
is a wandering domain of $f$. -/
theorem disjointIterateWanderingDomain_of_pairwise_disjoint_components {f : ℂ → ℂ} {U : Set ℂ}
    {w : ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (hw : w ∈ U)
    (hdisj : Pairwise fun m n : ℕ ↦
      Disjoint (connectedComponentIn (fatouSet f) (f^[m] w))
        (connectedComponentIn (fatouSet f) (f^[n] w))) :
    DisjointIterateWanderingDomain f U := by
  refine ⟨hU, fun m n hmn ↦ ?_⟩
  exact (hdisj hmn).mono
    (mapsTo_iff_image_subset.mp (hU.mapsTo_connectedComponentIn hf hnc m hw))
    (mapsTo_iff_image_subset.mp (hU.mapsTo_connectedComponentIn hf hnc n hw))

/-- For a proper nonconstant entire map $f$ and planar Fatou component $U$ containing $w$, $U$ is
wandering if and only if the forward components `connectedComponentIn (fatouSet f) (f^[n] w)` are
pairwise disjoint. -/
theorem disjointIterateWanderingDomain_iff_pairwise_disjoint_components_of_tendsto_cobounded
    {f : ℂ → ℂ} {U : Set ℂ} {w : ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hU : PlanarFatouComponent f U) (hw : w ∈ U) :
    DisjointIterateWanderingDomain f U ↔
      Pairwise fun m n : ℕ ↦
        Disjoint (connectedComponentIn (fatouSet f) (f^[m] w))
          (connectedComponentIn (fatouSet f) (f^[n] w)) :=
  ⟨fun hW ↦ hW.pairwise_disjoint_connectedComponentIn_of_tendsto_cobounded hf hnc hcob hw,
    fun hdisj ↦ disjointIterateWanderingDomain_of_pairwise_disjoint_components hf hnc hU hw hdisj⟩

/-- For a nonconstant entire map $f$ and bounded planar Fatou component $U$ containing $w$, $U$ is
wandering if and only if the forward components `connectedComponentIn (fatouSet f) (f^[n] w)` are
pairwise disjoint. -/
theorem disjointIterateWanderingDomain_iff_pairwise_disjoint_components_of_isBounded
    {f : ℂ → ℂ} {U : Set ℂ} {w : ℂ} (hf : Differentiable ℂ f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (hU : PlanarFatouComponent f U) (hUbdd : Bornology.IsBounded U) (hw : w ∈ U) :
    DisjointIterateWanderingDomain f U ↔
      Pairwise fun m n : ℕ ↦
        Disjoint (connectedComponentIn (fatouSet f) (f^[m] w))
          (connectedComponentIn (fatouSet f) (f^[n] w)) :=
  ⟨fun hW ↦ hW.pairwise_disjoint_connectedComponentIn_of_isBounded hf hnc hUbdd hw,
    fun hdisj ↦ disjointIterateWanderingDomain_of_pairwise_disjoint_components hf hnc hU hw hdisj⟩

private lemma affine_iterate_conj {f g : ℂ → ℂ} {a b : ℂ}
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) (n : ℕ) (z : ℂ) :
    g^[n] (a * z + b) = a * f^[n] z + b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← hconj, Function.iterate_succ_apply']

private lemma image_affine_iterate_conj {f g : ℂ → ℂ} {a b : ℂ} (U : Set ℂ)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) (k : ℕ) :
    g^[k] '' ((fun z : ℂ ↦ a * z + b) '' U) = (fun z : ℂ ↦ a * z + b) '' (f^[k] '' U) := by
  rw [← Set.image_comp, ← Set.image_comp]
  ext y
  simp only [mem_image, Function.comp_apply]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ by rw [affine_iterate_conj hconj k z]

private lemma affine_conj_symm {f g : ℂ → ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) (w : ℂ) :
    a⁻¹ * g w + -a⁻¹ * b = f (a⁻¹ * w + -a⁻¹ * b) := by
  have harg : a * (a⁻¹ * w + -a⁻¹ * b) + b = w := by
    calc
      a * (a⁻¹ * w + -a⁻¹ * b) + b = a * a⁻¹ * w - a * a⁻¹ * b + b := by ring
      _ = w := by rw [mul_inv_cancel₀ ha]; ring
  have h1 := hconj (a⁻¹ * w + -a⁻¹ * b)
  rw [harg] at h1
  calc
    a⁻¹ * g w + -a⁻¹ * b = a⁻¹ * (a * f (a⁻¹ * w + -a⁻¹ * b) + b) + -a⁻¹ * b := by rw [← h1]
    _ = a⁻¹ * a * f (a⁻¹ * w + -a⁻¹ * b) + (a⁻¹ * b - a⁻¹ * b) := by ring
    _ = f (a⁻¹ * w + -a⁻¹ * b) := by rw [inv_mul_cancel₀ ha, one_mul, sub_self, add_zero]

private lemma image_affine_inv_image {a b : ℂ} (ha : a ≠ 0) (U : Set ℂ) :
    (fun w : ℂ ↦ a⁻¹ * w + -a⁻¹ * b) '' ((fun z : ℂ ↦ a * z + b) '' U) = U := by
  ext z
  simp only [mem_image, exists_exists_and_eq_and]
  have hcancel : ∀ x : ℂ, a⁻¹ * (a * x + b) + -a⁻¹ * b = x := fun x ↦ by
    calc
      a⁻¹ * (a * x + b) + -a⁻¹ * b = a⁻¹ * a * x + (a⁻¹ * b - a⁻¹ * b) := by ring
      _ = x := by rw [inv_mul_cancel₀ ha, one_mul, sub_self, add_zero]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ (hcancel x ▸ hzx) ▸ hx, fun hz ↦ ⟨z, hz, hcancel z⟩⟩

/-- **Affine conjugacy equivariance for planar Fatou components**: if $\alpha(z) = a z + b$
($a \ne 0$) conjugates $f$ to $g$ ($\alpha(f(z)) = g(\alpha(z))$), then $\alpha$ maps every planar
Fatou component of $f$ to a planar Fatou component of $g$. -/
theorem PlanarFatouComponent.affine_conj {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) (hU : PlanarFatouComponent f U) :
    PlanarFatouComponent g ((fun z : ℂ ↦ a * z + b) '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  let α : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  refine ⟨α z, (image_fatouSet_affine_conj ha hconj) ▸ mem_image_of_mem α hz, ?_⟩
  change (α : ℂ → ℂ) '' connectedComponentIn (fatouSet f) z =
    connectedComponentIn (fatouSet g) (α z)
  rw [α.image_connectedComponentIn hz, ← image_fatouSet_affine_conj ha hconj]
  rfl

/-- **Affine conjugacy invariance of planar Fatou components**: for $\alpha(z) = a z + b$
($a \ne 0$) conjugating $f$ to $g$, $\alpha(U)$ is a planar Fatou component of $g$ if and only if
$U$ is a planar Fatou component of $f$. -/
theorem planarFatouComponent_affine_conj_iff {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    PlanarFatouComponent g ((fun z : ℂ ↦ a * z + b) '' U) ↔ PlanarFatouComponent f U := by
  refine ⟨fun hV ↦ ?_, fun hU ↦ hU.affine_conj ha hconj⟩
  have hback := hV.affine_conj (inv_ne_zero ha) (affine_conj_symm ha hconj)
  rwa [image_affine_inv_image ha U] at hback

/-- **Affine conjugacy equivariance for wandering domains**: if $\alpha(z) = a z + b$ ($a \ne 0$)
conjugates $f$ to $g$ ($\alpha(f(z)) = g(\alpha(z))$), then $\alpha$ maps every wandering domain
$U$ of $f$ to a wandering domain of $g$. -/
theorem DisjointIterateWanderingDomain.affine_conj {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ} (ha : a ≠ 0)
    (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b))
    (hU : DisjointIterateWanderingDomain f U) :
    DisjointIterateWanderingDomain g ((fun z : ℂ ↦ a * z + b) '' U) := by
  refine ⟨hU.1.affine_conj ha hconj, fun m n hmn ↦ ?_⟩
  let α : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  have hα_inj : Function.Injective (fun z : ℂ ↦ a * z + b) := α.injective
  dsimp only
  rw [image_affine_iterate_conj U hconj m, image_affine_iterate_conj U hconj n]
  exact (Set.disjoint_image_iff hα_inj).mpr (hU.disjoint_iterate_image hmn)

/-- **Affine conjugacy invariance of wandering domains**: for $\alpha(z) = a z + b$ ($a \ne 0$)
conjugating $f$ to $g$, $\alpha(U)$ is a wandering domain of $g$ if and only if $U$ is a wandering
domain of $f$. -/
theorem disjointIterateWanderingDomain_affine_conj_iff {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ}
    (ha : a ≠ 0) (hconj : ∀ z : ℂ, a * f z + b = g (a * z + b)) :
    DisjointIterateWanderingDomain g ((fun z : ℂ ↦ a * z + b) '' U) ↔
      DisjointIterateWanderingDomain f U := by
  refine ⟨fun hV ↦ ?_, fun hU ↦ hU.affine_conj ha hconj⟩
  refine ⟨(planarFatouComponent_affine_conj_iff ha hconj).mp hV.1, fun m n hmn ↦ ?_⟩
  have hdisj := hV.disjoint_iterate_image hmn
  rw [image_affine_iterate_conj U hconj m, image_affine_iterate_conj U hconj n] at hdisj
  exact disjoint_left.mpr fun z hzm hzn ↦
    disjoint_left.mp hdisj (mem_image_of_mem _ hzm) (mem_image_of_mem _ hzn)

/-- **Iterate invariance of planar Fatou components**: for an entire map $f$ proper at infinity and
$m \ge 1$, $U$ is a planar Fatou component of $f^{[m]}$ if and only if it is a planar Fatou
component of $f$. -/
theorem planarFatouComponent_iterate_iff {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {m : ℕ} (hm : 0 < m) :
    PlanarFatouComponent (f^[m]) U ↔ PlanarFatouComponent f U := by
  simp only [planarFatouComponent_iff, fatouSet_iterate hf hcob hm]

/-- Every wandering domain of $f$ is also a wandering domain of $f^{[m]}$ for $m \ge 1$ whenever
$f$ is entire and proper at infinity. -/
theorem DisjointIterateWanderingDomain.iterate {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {m : ℕ} (hm : 0 < m)
    (hU : DisjointIterateWanderingDomain f U) : DisjointIterateWanderingDomain (f^[m]) U := by
  refine ⟨(planarFatouComponent_iterate_iff hf hcob hm).mpr hU.1, fun j k hjk ↦ ?_⟩
  dsimp only
  rw [← Function.iterate_mul f m j, ← Function.iterate_mul f m k]
  exact hU.disjoint_iterate_image fun heq ↦ hjk (Nat.eq_of_mul_eq_mul_left hm heq)

private lemma nonconstant_of_tendsto_cobounded {f : ℂ → ℂ}
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) :
    ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := by
  by_contra hconst
  push Not at hconst
  have hnorm : Tendsto (fun z : ℂ ↦ ‖f z‖) (Bornology.cobounded ℂ) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hcob
  obtain ⟨R, -, hR⟩ :=
    (hasBasis_cobounded_compl_ball (0 : ℂ)).eventually_iff.mp
      ((tendsto_atTop.mp hnorm) (‖f 0‖ + 1))
  let w : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hnonneg : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
  have hw_not : w ∉ ball (0 : ℂ) R := by
    simp only [mem_ball, dist_zero_right, not_lt, w, Complex.norm_real,
      Real.norm_of_nonneg hnonneg]
    linarith [le_max_left R 0]
  have hle : ‖f 0‖ + 1 ≤ ‖f w‖ := hR hw_not
  rw [hconst w 0] at hle
  linarith

private lemma iterate_wandering_contra {f : ℂ → ℂ} {U : Set ℂ} (hf : Differentiable ℂ f)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {m : ℕ} (hm : 0 < m)
    (hUm : DisjointIterateWanderingDomain (f^[m]) U) (hU : PlanarFatouComponent f U)
    {j k : ℕ} (hlt : j < k) (hndisj : ¬ Disjoint (f^[j] '' U) (f^[k] '' U)) : False := by
  have hnc := nonconstant_of_tendsto_cobounded hcob
  obtain ⟨w, hw⟩ := hU.nonempty
  have hUj : PlanarFatouComponent f (f^[j] '' U) := by
    rw [hU.image_iterate_eq_connectedComponentIn_of_tendsto_cobounded hf hnc hcob j hw]
    exact hU.planarFatouComponent_connectedComponentIn_iterate hf hnc j hw
  have hUk : PlanarFatouComponent f (f^[k] '' U) := by
    rw [hU.image_iterate_eq_connectedComponentIn_of_tendsto_cobounded hf hnc hcob k hw]
    exact hU.planarFatouComponent_connectedComponentIn_iterate hf hnc k hw
  have heq_jk : f^[j] '' U = f^[k] '' U := hUj.eq_of_not_disjoint hUk hndisj
  obtain ⟨p, hp_pos, rfl⟩ : ∃ p > 0, k = j + p := ⟨k - j, Nat.sub_pos_of_lt hlt, by omega⟩
  have hper : ∀ r : ℕ, f^[j + r * p] '' U = f^[j] '' U := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← add_assoc, add_comm (j + r * p) p, Function.iterate_add, Set.image_comp,
        ih, ← Set.image_comp, ← Function.iterate_add, add_comm p j, ← heq_jk]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, j ≤ m * q := ⟨j, Nat.le_mul_of_pos_left j hm⟩
  have hstep : f^[m * q] '' U = f^[m * (q + p)] '' U := by
    have heq_shift : ∀ s : ℕ, f^[m * q + s * p] '' U = f^[m * q] '' U := fun s ↦ by
      have hdecomp : m * q + s * p = (m * q - j) + (j + s * p) := by
        rw [← add_assoc, Nat.sub_add_cancel hq]
      have hdecomp0 : (m * q - j) + j = m * q := Nat.sub_add_cancel hq
      rw [hdecomp, Function.iterate_add, Set.image_comp, hper s, ← Set.image_comp,
        ← Function.iterate_add, hdecomp0]
    rw [Nat.mul_add m q p]
    exact (heq_shift m).symm
  have hdisj := hUm.disjoint_iterate_image (m := q) (n := q + p)
    (Nat.ne_of_lt (Nat.lt_add_of_pos_right hp_pos))
  rw [← Function.iterate_mul f m q, ← Function.iterate_mul f m (q + p), ← hstep] at hdisj
  obtain ⟨y, hy⟩ := hU.nonempty.image (f^[m * q])
  exact disjoint_left.mp hdisj hy hy

/-- **Iterate invariance of wandering domains**: for an entire map $f$ proper at infinity and any
$m \ge 1$, $U$ is a wandering domain of $f^{[m]}$ if and only if $U$ is a wandering domain of
$f$. -/
theorem disjointIterateWanderingDomain_iterate_iff {f : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f)
    (hcob : Tendsto f (Bornology.cobounded ℂ) (Bornology.cobounded ℂ)) {m : ℕ} (hm : 0 < m) :
    DisjointIterateWanderingDomain (f^[m]) U ↔ DisjointIterateWanderingDomain f U := by
  refine ⟨fun hUm ↦ ?_, fun hU ↦ hU.iterate hf hcob hm⟩
  have hU : PlanarFatouComponent f U := (planarFatouComponent_iterate_iff hf hcob hm).mp hUm.1
  refine ⟨hU, fun j k hjk ↦ ?_⟩
  by_contra hndisj
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact iterate_wandering_contra hf hcob hm hUm hU hlt hndisj
  · exact hjk heq
  · exact iterate_wandering_contra hf hcob hm hUm hU hgt (fun h ↦ hndisj h.symm)

end DynamicsAndInvariance

/-! ### Non-Wandering Criteria and Concrete Classifications -/

section NonWanderingAndWitnesses

/-- A planar Fatou component $U$ whose $p$-th iterate image ($p > 0$) meets $U$ is not a wandering
domain. -/
theorem not_disjointIterateWanderingDomain_of_periodic {f : ℂ → ℂ} {U : Set ℂ} {p : ℕ}
    (hp : 0 < p) (hne : (f^[p] '' U ∩ U).Nonempty) :
    ¬ DisjointIterateWanderingDomain f U := by
  intro hW
  obtain ⟨z, hz1, hz2⟩ := hne
  exact disjoint_left.mp (hW.disjoint_iterate_image hp.ne') hz1
    (by rwa [Function.iterate_zero, Set.image_id])

/-- A planar Fatou component $U$ containing a point $z$ with $f^{[p]}(z) \in U$ for some $p > 0$
is not a wandering domain. -/
theorem not_disjointIterateWanderingDomain_of_exists_iterate_mem {f : ℂ → ℂ} {U : Set ℂ} {p : ℕ}
    (hp : 0 < p) (hex : ∃ z ∈ U, f^[p] z ∈ U) :
    ¬ DisjointIterateWanderingDomain f U := by
  obtain ⟨z, hz, hfpz⟩ := hex
  exact not_disjointIterateWanderingDomain_of_periodic hp ⟨f^[p] z, mem_image_of_mem _ hz, hfpz⟩

/-- Any periodic planar Fatou component ($p > 0$ and $f^{[p]}(U) \subseteq U$) is not a wandering
domain. -/
theorem not_disjointIterateWanderingDomain_of_mapsTo_iterate {f : ℂ → ℂ} {U : Set ℂ} {p : ℕ}
    (hp : 0 < p) (hmaps : MapsTo (f^[p]) U U) :
    ¬ DisjointIterateWanderingDomain f U := by
  intro hW
  obtain ⟨z, hz⟩ := hW.planarFatouComponent.nonempty
  exact not_disjointIterateWanderingDomain_of_exists_iterate_mem hp ⟨z, hz, hmaps hz⟩ hW

/-- Any planar Fatou component containing a periodic point of period $p > 0$ is not a wandering
domain. -/
theorem not_disjointIterateWanderingDomain_of_isPeriodicPt {f : ℂ → ℂ} {U : Set ℂ} {p : ℕ}
    {z : ℂ} (hp : 0 < p) (hz : z ∈ U) (hper : Function.IsPeriodicPt f p z) :
    ¬ DisjointIterateWanderingDomain f U :=
  not_disjointIterateWanderingDomain_of_exists_iterate_mem hp ⟨z, hz, by rwa [hper.eq]⟩

/-- Any preperiodic planar Fatou component ($f^{[m+p]}(U) \cap f^{[m]}(U) \ne \emptyset$ for
some $m \in \mathbb{N}$ and $p > 0$) is not a wandering domain. -/
theorem not_disjointIterateWanderingDomain_of_eventually_periodic {f : ℂ → ℂ} {U : Set ℂ}
    {m p : ℕ} (hp : 0 < p) (hne : (f^[m + p] '' U ∩ f^[m] '' U).Nonempty) :
    ¬ DisjointIterateWanderingDomain f U := by
  intro hW
  obtain ⟨z, hz1, hz2⟩ := hne
  exact disjoint_left.mp (hW.disjoint_iterate_image (by omega : m + p ≠ m)) hz1 hz2

/-- For every constant map $z \mapsto c$, `Set.univ` is a planar Fatou component. -/
theorem planarFatouComponent_const_univ (c : ℂ) :
    PlanarFatouComponent (fun _ : ℂ ↦ c) Set.univ := by
  refine ⟨0, by simp [fatouSet_const], ?_⟩
  rw [fatouSet_const, connectedComponentIn_univ]
  exact (Subset.antisymm (subset_univ _)
    (isPreconnected_univ.subset_connectedComponent (mem_univ 0))).symm

/-- The unique planar Fatou component of a constant map $z \mapsto c$ is `Set.univ`. -/
theorem planarFatouComponent_const_iff (c : ℂ) {U : Set ℂ} :
    PlanarFatouComponent (fun _ : ℂ ↦ c) U ↔ U = Set.univ := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU ▸ planarFatouComponent_const_univ c⟩
  exact hU.eq_of_not_disjoint (planarFatouComponent_const_univ c)
    (not_disjoint_iff.mpr ⟨hU.nonempty.some, hU.nonempty.some_mem, mem_univ _⟩)

/-- **Constant maps have no wandering domains**: for every $c \in \mathbb{C}$ and
$U \subseteq \mathbb{C}$, `¬ DisjointIterateWanderingDomain (fun _ ↦ c) U`. -/
theorem not_disjointIterateWanderingDomain_const (c : ℂ) (U : Set ℂ) :
    ¬ DisjointIterateWanderingDomain (fun _ : ℂ ↦ c) U := by
  intro hW
  obtain rfl := (planarFatouComponent_const_iff c).mp hW.planarFatouComponent
  exact not_disjointIterateWanderingDomain_of_exists_iterate_mem Nat.one_pos
    ⟨0, mem_univ _, mem_univ _⟩ hW

/-- For every $d \ge 2$, the open unit disc $B(0, 1)$ is a planar Fatou component of
$z \mapsto z^d$. -/
theorem planarFatouComponent_pow_ball {d : ℕ} (hd : 2 ≤ d) :
    PlanarFatouComponent (fun z : ℂ ↦ z ^ d) (ball (0 : ℂ) 1) := by
  refine planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩) ?_ ?_
  · rw [fatouSet_pow hd]
    exact subset_union_left
  · rw [juliaSet_pow hd]
    intro z hz
    have hz_cl : z ∈ closedBall (0 : ℂ) 1 :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall) hz.1
    have hz_nball : z ∉ ball (0 : ℂ) 1 := fun hzb ↦
      hz.2 ((Metric.isOpen_ball : IsOpen (ball (0 : ℂ) 1)).interior_eq.symm ▸ hzb)
    rw [mem_closedBall, dist_zero_right] at hz_cl
    rw [mem_ball, dist_zero_right, not_lt] at hz_nball
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm hz_cl hz_nball

/-- For every $d \ge 2$, the exterior $\{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$ is a planar
Fatou component of $z \mapsto z^d$. -/
theorem planarFatouComponent_pow_exterior {d : ℕ} (hd : 2 ≤ d) :
    PlanarFatouComponent (fun z : ℂ ↦ z ^ d) {z : ℂ | 1 < ‖z‖} := by
  have hset : {z : ℂ | 1 < ‖z‖} = Complex.exp '' {w : ℂ | 0 < w.re} := by
    ext z
    simp only [mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; linarith
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      rw [← Real.one_lt_exp_iff, ← Complex.norm_exp, Complex.exp_log hz0]
      exact hz
    · rintro ⟨w, hw, rfl⟩
      rwa [Complex.norm_exp, Real.one_lt_exp_iff]
  have hconv : Convex ℝ {w : ℂ | 0 < w.re} := fun x hx y hy a b ha hb hab ↦ by
    change 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;>
      nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
  have hconn : IsConnected {z : ℂ | 1 < ‖z‖} := by
    rw [hset]
    exact (hconv.isConnected ⟨1, by simp⟩).image Complex.exp Complex.continuous_exp.continuousOn
  refine planarFatouComponent_of_isConnected_of_subset_fatouSet_of_frontier_subset_juliaSet hconn
    ?_ ?_
  · rw [fatouSet_pow hd]
    exact subset_union_right
  · rw [juliaSet_pow hd]
    intro z hz
    have hz_cl : 1 ≤ ‖z‖ :=
      (closure_minimal (fun _ hw ↦ le_of_lt hw) (isClosed_le continuous_const continuous_norm)) hz.1
    have hz_ni : ¬ (1 < ‖z‖) := fun hlt ↦
      hz.2 (((isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (1 : ℝ))
        continuous_norm)).interior_eq.symm ▸ hlt)
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (not_lt.mp hz_ni) hz_cl

/-- For every $d \ge 2$, the planar Fatou components of $z \mapsto z^d$ are precisely $B(0, 1)$
and $\{z \in \mathbb{C} \mid 1 < \lVert z \rVert\}$. -/
theorem planarFatouComponent_pow_iff {d : ℕ} (hd : 2 ≤ d) {U : Set ℂ} :
    PlanarFatouComponent (fun z : ℂ ↦ z ^ d) U ↔
      U = ball (0 : ℂ) 1 ∨ U = {z : ℂ | 1 < ‖z‖} := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hU.nonempty
    have hwF : w ∈ fatouSet (fun z : ℂ ↦ z ^ d) := hU.subset_fatouSet hw
    rw [fatouSet_pow hd] at hwF
    rcases hwF with hw_ball | hw_ext
    · exact Or.inl (hU.eq_of_not_disjoint (planarFatouComponent_pow_ball hd)
        (not_disjoint_iff.mpr ⟨w, hw, hw_ball⟩))
    · exact Or.inr (hU.eq_of_not_disjoint (planarFatouComponent_pow_exterior hd)
        (not_disjoint_iff.mpr ⟨w, hw, hw_ext⟩))
  · rintro (rfl | rfl)
    · exact planarFatouComponent_pow_ball hd
    · exact planarFatouComponent_pow_exterior hd

/-- **Degree-$d$ monomials have no wandering domains**: for every $d \ge 2$ and every
$U \subseteq \mathbb{C}$, `¬ DisjointIterateWanderingDomain (fun z ↦ z ^ d) U`. -/
theorem not_disjointIterateWanderingDomain_pow {d : ℕ} (hd : 2 ≤ d) (U : Set ℂ) :
    ¬ DisjointIterateWanderingDomain (fun z : ℂ ↦ z ^ d) U := by
  intro hW
  rcases (planarFatouComponent_pow_iff hd).mp hW.planarFatouComponent with rfl | rfl
  · refine not_disjointIterateWanderingDomain_of_exists_iterate_mem Nat.one_pos
      ⟨0, mem_ball_self zero_lt_one, ?_⟩ hW
    simp [zero_pow (by omega : d ≠ 0)]
  · refine not_disjointIterateWanderingDomain_of_exists_iterate_mem Nat.one_pos ⟨2, by simp, ?_⟩ hW
    simp only [Function.iterate_one, Set.mem_ofPred_eq, norm_pow, Complex.norm_ofNat]
    exact_mod_cast (by norm_num : (1 : ℝ) < 2 ^ 2).trans_le
      (pow_le_pow_right₀ (by norm_num) hd)

private lemma iterate_const_succ (c : ℂ) (k : ℕ) :
    (fun _ : ℂ ↦ c)^[k + 1] = fun _ : ℂ ↦ c := by
  induction k with
  | zero => rfl
  | succ k ih => funext z; rw [Function.iterate_succ_apply, ih]

/-- **Polynomial iterate invariance of wandering domains**: for every complex polynomial
$P \in \mathbb{C}[X]$ (constant or nonconstant) and every $m \ge 1$, $U$ is a wandering domain of
$P^{[m]}$ if and only if $U$ is a wandering domain of $P$. -/
theorem disjointIterateWanderingDomain_polynomial_iterate_iff (P : ℂ[X]) {m : ℕ} (hm : 0 < m)
    (U : Set ℂ) :
    DisjointIterateWanderingDomain ((fun z : ℂ ↦ P.eval z)^[m]) U ↔
      DisjointIterateWanderingDomain (fun z : ℂ ↦ P.eval z) U := by
  by_cases hdeg : 0 < P.degree
  · exact disjointIterateWanderingDomain_iterate_iff P.differentiable
      (tendsto_norm_atTop_iff_cobounded.mp (P.tendsto_norm_atTop hdeg tendsto_norm_cobounded_atTop))
      hm
  · have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero (not_lt.mp hdeg)
    have heval : (fun z : ℂ ↦ P.eval z) = fun _ : ℂ ↦ P.coeff 0 := by
      funext z; conv_lhs => rw [hP]; exact Polynomial.eval_C
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [heval, iterate_const_succ]

private lemma affine_iterate_sub_fixedPt (a b z : ℂ) (ha1 : a ≠ 1) (n : ℕ) :
    (fun w : ℂ ↦ a * w + b)^[n] z - b / (1 - a) = a ^ n * (z - b / (1 - a)) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    have hfix : a * (b / (1 - a)) + b = b / (1 - a) := by
      field_simp [h1a]; ring
    calc
      a * ((fun w : ℂ ↦ a * w + b)^[n] z) + b - b / (1 - a)
          = a * ((fun w : ℂ ↦ a * w + b)^[n] z) + b - (a * (b / (1 - a)) + b) := by rw [hfix]
      _ = a * ((fun w : ℂ ↦ a * w + b)^[n] z - b / (1 - a)) := by ring

private lemma add_const_iterate (b z : ℂ) (n : ℕ) :
    (fun w : ℂ ↦ w + b)^[n] z = z + (n : ℂ) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
    ring

private lemma isConnected_compl_singleton_complex (z₀ : ℂ) : IsConnected ({z₀}ᶜ : Set ℂ) := by
  have hset : ({z₀}ᶜ : Set ℂ) = (fun u : ℂ ↦ z₀ + Complex.exp u) '' Set.univ := by
    ext z
    simp only [mem_compl_iff, mem_singleton_iff, mem_image, mem_univ, true_and]
    constructor
    · intro hz
      exact ⟨Complex.log (z - z₀), by rw [Complex.exp_log (sub_ne_zero.mpr hz)]; ring⟩
    · rintro ⟨u, rfl⟩
      simp [Complex.exp_ne_zero u]
  rw [hset]
  exact isConnected_univ.image _ (continuous_const.add Complex.continuous_exp).continuousOn

private lemma fatouSet_add_const (b : ℂ) : fatouSet (fun z : ℂ ↦ 1 * z + b) = Set.univ := by
  let f : ℂ → ℂ := fun z ↦ 1 * z + b
  have hf_diff : Differentiable ℂ f := (differentiable_id.const_mul 1).add_const b
  have hf_add : f = fun z : ℂ ↦ z + b := by funext z; simp [f]
  refine eq_univ_of_forall fun z₀ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0
    have hid : f = id := by funext z; simp [f]
    refine subset_fatouSet_of_isLocallyBoundedOn hf_diff isOpen_univ ?_ (mem_univ z₀)
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨R, fun n z hz ↦ ?_⟩
    rw [hid, Function.iterate_id]
    simpa [mem_closedBall, dist_zero_right] using hR hz
  · refine subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn hf_diff isOpen_univ ?_
      (mem_univ z₀)
    intro K _ hK M
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt ((max M 0 + R) / ‖b‖)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
    have hnb : (N : ℝ) * ‖b‖ ≤ (n : ℝ) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (norm_nonneg b)
    have hgt : max M 0 + R < (N : ℝ) * ‖b‖ := (div_lt_iff₀ (norm_pos_iff.mpr hb0)).mp hN
    have hiter : f^[n] z = z + (n : ℂ) * b := by rw [hf_add, add_const_iterate]
    have htri : ‖(n : ℂ) * b‖ ≤ ‖z + (n : ℂ) * b‖ + ‖z‖ := by
      simpa using norm_add_le (z + (n : ℂ) * b) (-z)
    change M ≤ ‖f^[n] z‖
    rw [hiter]
    simp only [norm_mul, Complex.norm_natCast] at htri
    linarith [le_max_left M 0]

private lemma fatouSet_affine_le_one {a b : ℂ} (ha_le : ‖a‖ ≤ 1) :
    fatouSet (fun z : ℂ ↦ a * z + b) = Set.univ := by
  by_cases ha1 : a = 1
  · subst ha1; exact fatouSet_add_const b
  · let f : ℂ → ℂ := fun z ↦ a * z + b
    have hf_diff : Differentiable ℂ f := (differentiable_id.const_mul a).add_const b
    refine eq_univ_of_forall fun z₀ ↦
      subset_fatouSet_of_isLocallyBoundedOn hf_diff isOpen_univ ?_ (mem_univ z₀)
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let zfix : ℂ := b / (1 - a)
    refine ⟨‖zfix‖ + R + ‖zfix‖, fun n z hz ↦ ?_⟩
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hz
    have hsub := affine_iterate_sub_fixedPt a b z ha1 n
    have htri1 : ‖f^[n] z‖ ≤ ‖f^[n] z - zfix‖ + ‖zfix‖ := by
      simpa using norm_add_le (f^[n] z - zfix) zfix
    have htri2 : ‖z - zfix‖ ≤ ‖z‖ + ‖zfix‖ := norm_sub_le z zfix
    have hpow : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le
    calc
      ‖f^[n] z‖ ≤ ‖a ^ n * (z - zfix)‖ + ‖zfix‖ := by rwa [← hsub]
      _ = ‖a ^ n‖ * ‖z - zfix‖ + ‖zfix‖ := by rw [norm_mul]
      _ ≤ 1 * (R + ‖zfix‖) + ‖zfix‖ := by gcongr; linarith
      _ = ‖zfix‖ + R + ‖zfix‖ := by ring

private lemma fatouSet_affine_one_lt {a b : ℂ} (ha_gt : 1 < ‖a‖) :
    fatouSet (fun z : ℂ ↦ a * z + b) = ({b / (1 - a)}ᶜ : Set ℂ) := by
  let f : ℂ → ℂ := fun z ↦ a * z + b
  have hf_diff : Differentiable ℂ f := (differentiable_id.const_mul a).add_const b
  have ha1 : a ≠ 1 := fun h ↦ by simp [h] at ha_gt
  let zfix : ℂ := b / (1 - a)
  have hfix : f zfix = zfix := by
    have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
    dsimp [f, zfix]; field_simp [h1a]; ring
  have hderiv : deriv (f^[1]) zfix = a := by
    rw [Function.iterate_one]
    simp [f]
  have hzfix_julia : zfix ∈ juliaSet f :=
    mem_juliaSet_of_isPeriodicPt_of_one_lt_norm_deriv hf_diff Nat.one_pos
      (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hfix) (by rwa [hderiv])
  refine Subset.antisymm
    (fun z hz hmem ↦ hzfix_julia (by rw [mem_singleton_iff.mp hmem] at hz; exact hz))
    (subset_fatouSet_of_tendstoLocallyUniformlyCoboundedOn hf_diff
      isClosed_singleton.isOpen_compl ?_)
  intro K hK_sub hK M
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ hz ↦ False.elim hz
  · obtain ⟨z_min, hz_min_K, hz_min⟩ :=
      hK.exists_isMinOn hKne (continuous_id.sub continuous_const).norm.continuousOn
    have hδ : 0 < ‖z_min - zfix‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hK_sub hz_min_K))
    have htend : Tendsto (fun n : ℕ ↦ ‖a‖ ^ n * ‖z_min - zfix‖ - ‖zfix‖) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt ha_gt).atTop_mul_const hδ).atTop_add
        tendsto_const_nhds
    filter_upwards [(tendsto_atTop.mp htend) M] with n hn z hz
    have hle_z : ‖z_min - zfix‖ ≤ ‖z - zfix‖ := hz_min hz
    have hsub := affine_iterate_sub_fixedPt a b z ha1 n
    have htri : ‖f^[n] z - zfix‖ ≤ ‖f^[n] z‖ + ‖zfix‖ := norm_sub_le (f^[n] z) zfix
    rw [hsub, norm_mul, norm_pow] at htri
    have hmul_le : ‖a‖ ^ n * ‖z_min - zfix‖ ≤ ‖a‖ ^ n * ‖z - zfix‖ :=
      mul_le_mul_of_nonneg_left hle_z (pow_nonneg (norm_nonneg a) n)
    linarith

/-- **Fatou set of any complex affine map**: for $f(z) = a z + b$, $\mathcal{F}(f) = \mathbb{C}$
if $\lVert a \rVert \le 1$, whereas $\mathcal{F}(f) = \mathbb{C} \setminus \{b / (1 - a)\}$ if
$1 < \lVert a \rVert$. -/
theorem fatouSet_affine (a b : ℂ) :
    fatouSet (fun z : ℂ ↦ a * z + b) =
      if ‖a‖ ≤ 1 then Set.univ else ({b / (1 - a)}ᶜ : Set ℂ) := by
  split_ifs with ha_le
  · exact fatouSet_affine_le_one ha_le
  · exact fatouSet_affine_one_lt (lt_of_not_ge ha_le)

/-- Classification of the planar Fatou components of any complex affine map $z \mapsto a z + b$:
the sole component is $\mathbb{C}$ when $\lVert a \rVert \le 1$, and $\mathbb{C} \setminus \{b /
(1 - a)\}$ when $1 < \lVert a \rVert$. -/
theorem planarFatouComponent_affine_iff (a b : ℂ) {U : Set ℂ} :
    PlanarFatouComponent (fun z : ℂ ↦ a * z + b) U ↔
      U = if ‖a‖ ≤ 1 then Set.univ else ({b / (1 - a)}ᶜ : Set ℂ) := by
  let f : ℂ → ℂ := fun z ↦ a * z + b
  have hF_conn : IsConnected (fatouSet f) := by
    rw [fatouSet_affine a b]
    split_ifs
    · exact isConnected_univ
    · exact isConnected_compl_singleton_complex _
  have hcomp : ∀ z ∈ fatouSet f, connectedComponentIn (fatouSet f) z = fatouSet f := fun z hz ↦
    Subset.antisymm (connectedComponentIn_subset _ _)
      (hF_conn.isPreconnected.subset_connectedComponentIn hz Subset.rfl)
  refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hU
    rw [hcomp z hz, fatouSet_affine a b]
  · obtain ⟨z, hz⟩ := hF_conn.nonempty
    refine ⟨z, hz, ?_⟩
    rw [hcomp z hz, hU, fatouSet_affine a b]

/-- **Complex affine maps have no wandering domains**: for every $a, b \in \mathbb{C}$ and every
$U \subseteq \mathbb{C}$, `¬ DisjointIterateWanderingDomain (fun z ↦ a * z + b) U`. -/
theorem not_disjointIterateWanderingDomain_affine (a b : ℂ) (U : Set ℂ) :
    ¬ DisjointIterateWanderingDomain (fun z : ℂ ↦ a * z + b) U := by
  intro hW
  obtain rfl := (planarFatouComponent_affine_iff a b).mp hW.planarFatouComponent
  by_cases ha_le : ‖a‖ ≤ 1
  · simp only [ha_le, ↓reduceIte] at hW
    exact not_disjointIterateWanderingDomain_of_exists_iterate_mem Nat.one_pos
      ⟨0, mem_univ _, mem_univ _⟩ hW
  · simp only [ha_le, ↓reduceIte] at hW
    have ha1 : a ≠ 1 := fun h ↦ ha_le (by simp [h])
    let zfix : ℂ := b / (1 - a)
    let w : ℂ := zfix + 1
    have hw : w ∈ ({zfix}ᶜ : Set ℂ) := by simp [w]
    have hfw : a * w + b ∈ ({zfix}ᶜ : Set ℂ) := by
      intro hmem
      have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
      have hfix : a * zfix + b = zfix := by dsimp [zfix]; field_simp [h1a]; ring
      have heq : a * w + b = zfix := mem_singleton_iff.mp hmem
      have ha0 : a = 0 := by
        have : a * (w - zfix) = 0 := by linear_combination heq - hfix
        simpa [w] using this
      exact ha_le (by simp [ha0])
    exact not_disjointIterateWanderingDomain_of_exists_iterate_mem Nat.one_pos
      ⟨w, hw, by simpa using hfw⟩ hW

/-- For every $d \ge 2$, `Set.univ` is not a planar Fatou component of $z \mapsto z^d$. -/
theorem not_planarFatouComponent_univ_pow {d : ℕ} (hd : 2 ≤ d) :
    ¬ PlanarFatouComponent (fun z : ℂ ↦ z ^ d) Set.univ := fun hU ↦
  (juliaSet_pow hd ▸ mem_sphere_zero_iff_norm.mpr norm_one : (1 : ℂ) ∈ juliaSet (fun z ↦ z ^ d))
    (hU.subset_fatouSet (mem_univ 1))

/-- The open disc $B(0, 1/2)$ is open, connected, nonempty, and contained in
$\mathcal{F}(z \mapsto z^2)$, yet is not a planar Fatou component of $z \mapsto z^2$ (demonstrating
sharpness of the boundary condition $\partial U \subseteq \mathcal{J}(f)$). -/
theorem not_planarFatouComponent_half_ball_sq :
    IsOpen (ball (0 : ℂ) (1 / 2)) ∧ IsConnected (ball (0 : ℂ) (1 / 2)) ∧
      ball (0 : ℂ) (1 / 2) ⊆ fatouSet (fun z : ℂ ↦ z ^ 2) ∧
      ¬ PlanarFatouComponent (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) (1 / 2)) := by
  refine ⟨isOpen_ball, (convex_ball (0 : ℂ) (1 / 2)).isConnected ⟨0, mem_ball_self (by norm_num)⟩,
    ?_, fun hU ↦ ?_⟩
  · rw [fatouSet_pow (le_refl 2)]
    exact (ball_subset_ball (by norm_num)).trans subset_union_left
  · rcases (planarFatouComponent_pow_iff (le_refl 2)).mp hU with heq | heq
    · have hmem : ((3 / 4 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
      rw [← heq, mem_ball, dist_zero_right, Complex.norm_real] at hmem
      norm_num at hmem
    · have hmem : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
      rw [heq] at hmem
      norm_num at hmem

end NonWanderingAndWitnesses

end Dynamics
