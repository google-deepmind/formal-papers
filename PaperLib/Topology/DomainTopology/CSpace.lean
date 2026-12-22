module

public import PaperLib.Topology.DomainTopology.Rudin
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# $c$-Spaces and Hoffmann's Complete Distributivity Characterization

This module defines Hoffmann's $c$-spaces (`TopologicalSpace.IsCSpace`), establishes their
equivalence with complete distributivity of the open-set lattice `TopologicalSpace.Opens X`
(`TopologicalSpace.IsCSpace.completelyDistribLatticeOpens`,
`TopologicalSpace.isCSpace_iff_nonempty_completelyDistribLatticeOpens`), and provides
`[Nontrivial]` positive and negative witnesses (discrete/Alexandrov spaces such as `Bool`, and
`ℝ`).

## Main declarations

- `TopologicalSpace.IsCSpace`: mixin class asserting that for every $x \in X$ and open neighborhood
  $U$ of $x$, there exists $y \in U$ such that $x \in \mathrm{int}(\uparrow y)$ with respect to the
  specialization preorder (`specializes`).
- `TopologicalSpace.isCSpace_iff`: unfolding characterization of `TopologicalSpace.IsCSpace`.
- `TopologicalSpace.IsCSpace.completelyDistribLatticeOpens`: for any $c$-space `X`,
  `TopologicalSpace.Opens X` is a `CompletelyDistribLattice`.
- `TopologicalSpace.isCSpace_of_iInf_iSup_eq_opens`: if `TopologicalSpace.Opens X` satisfies the
  complete distributivity law (at the universe of `X`), then `X` is a $c$-space.
- `TopologicalSpace.isCSpace_iff_nonempty_completelyDistribLatticeOpens`: for any topological
  space `X`, `IsCSpace X` holds if and only if `Opens X` admits a `CompletelyDistribLattice`
  structure extending its canonical `CompleteLattice` order (in particular, for every $T_0$-space
  `X`, `X` is a $c$-space iff its open-set lattice is completely distributive).
- `TopologicalSpace.instIsCSpaceOfAlexandrovDiscrete`, `TopologicalSpace.isCSpace_bool`,
  `TopologicalSpace.not_isCSpace_real`: positive and negative `[Nontrivial]` witnesses.

## References

* Zhiwei Zou, Qingguo Li, Weng Kin Ho, *Domains via approximation operators*, arXiv:1607.01164
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology

namespace TopologicalSpace

universe u

/-- A topological space `X` is a *$c$-space* (in the sense of Hoffmann, 1981) if for every point
`x : X` and every open neighborhood `U` of `x`, there exists `y ∈ U` such that
`x ∈ interior {z : X | z ⤳ y}` (equivalently, `x ∈ interior (↑y)` in the specialization
preorder, where `y ≤ z ↔ z ⤳ y`). -/
class IsCSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every open neighborhood `U` of `x` contains a point `y` with `x ∈ interior (↑y)`. -/
  exists_mem_interior :
    ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U → ∃ y ∈ U, x ∈ interior {z : X | z ⤳ y}

section CSpaceBasic

variable {X : Type u} [TopologicalSpace X]

/-- Unfolding characterization of `TopologicalSpace.IsCSpace`. -/
@[simp, grind =]
theorem isCSpace_iff :
    IsCSpace X ↔
      ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U → ∃ y ∈ U, x ∈ interior {z : X | z ⤳ y} :=
  ⟨fun h ↦ h.exists_mem_interior, fun h ↦ ⟨h⟩⟩

/-- Extraction lemma for `TopologicalSpace.IsCSpace`. -/
theorem IsCSpace.exists_mem_interior_specializationIci [IsCSpace X] {x : X} {U : Set X}
    (hU : IsOpen U) (hxU : x ∈ U) : ∃ y ∈ U, x ∈ interior {z : X | z ⤳ y} :=
  IsCSpace.exists_mem_interior hU hxU

/-- Characterization of `IsCSpace` via `Specialization X`: `y ≤ z` in `Specialization X` is
`z ⤳ y`. -/
theorem isCSpace_iff_specialization :
    IsCSpace X ↔
      ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U →
        ∃ y ∈ U, x ∈ interior {z : X | Specialization.toEquiv y ≤ Specialization.toEquiv z} :=
  isCSpace_iff

/-- Every Alexandrov-discrete space is a $c$-space: for every `x ∈ U`, the specialization principal
upper set `{z | z ⤳ x}` is already open and contains `x`. -/
instance instIsCSpaceOfAlexandrovDiscrete [AlexandrovDiscrete X] : IsCSpace X where
  exists_mem_interior x U _ hxU := by
    refine ⟨x, hxU, ?_⟩
    have hopen : IsOpen {z : X | z ⤳ x} :=
      isOpen_iff_forall_specializes.mpr fun _ _ ha hba ↦ ha.trans hba
    rw [hopen.interior_eq]
    exact specializes_rfl

/-- `IsCSpace` is preserved by homeomorphisms. -/
theorem IsCSpace.of_homeomorph {Y : Type*} [TopologicalSpace Y] [IsCSpace X] (e : X ≃ₜ Y) :
    IsCSpace Y where
  exists_mem_interior x U hU hxU := by
    have hxpre : e.symm x ∈ e ⁻¹' U := by
      simp only [mem_preimage, Homeomorph.apply_symm_apply]
      exact hxU
    obtain ⟨y, hyU, hxy⟩ := IsCSpace.exists_mem_interior (hU.preimage e.continuous) hxpre
    refine ⟨e y, hyU, ?_⟩
    have heq : {z : Y | z ⤳ e y} = e.symm ⁻¹' {w : X | w ⤳ y} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage]
      constructor
      · intro hz
        have h1 := hz.map e.symm.continuous
        simpa using h1
      · intro hz
        have h1 := hz.map e.continuous
        simpa using h1
    rw [heq, ← e.symm.preimage_interior]
    exact hxy

/-- `IsCSpace` is invariant under homeomorphism. -/
theorem isCSpace_iff_of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsCSpace X ↔ IsCSpace Y :=
  ⟨fun h ↦ @IsCSpace.of_homeomorph X _ Y _ h e,
    fun h ↦ @IsCSpace.of_homeomorph Y _ X _ h e.symm⟩

end CSpaceBasic

section HoffmannCharacterization

variable {X : Type u} [TopologicalSpace X]

/-- Complete distributivity minimal axioms for `Opens X` when `X` is a $c$-space. -/
theorem IsCSpace.opens_iInf_iSup_eq [IsCSpace X] {ι : Type u} {κ : ι → Type u}
    (f : ∀ i, κ i → Opens X) :
    (⨅ i, ⨆ j, f i j) = ⨆ g : ∀ i, κ i, ⨅ i, f i (g i) := by
  refine le_antisymm ?_ le_iInf_iSup
  intro x hx
  have hx_open : IsOpen ((⨅ i, ⨆ j, f i j : Opens X) : Set X) := (⨅ i, ⨆ j, f i j).isOpen
  obtain ⟨y, hy, hxy⟩ := IsCSpace.exists_mem_interior hx_open hx
  have hy_all : ∀ i : ι, ∃ j : κ i, y ∈ f i j := by
    intro i
    have hyi : y ∈ ((⨆ j, f i j : Opens X) : Set X) :=
      (iInf_le (fun a ↦ ⨆ j, f a j) i : (⨅ a, ⨆ j, f a j) ≤ ⨆ j, f i j) hy
    simpa [Opens.coe_iSup, mem_iUnion] using hyi
  choose g hg using hy_all
  have hsub : interior {z : X | z ⤳ y} ⊆ ((⨅ i, f i (g i) : Opens X) : Set X) := by
    change (Opens.interior {z : X | z ⤳ y} : Set X) ⊆ ((⨅ i, f i (g i) : Opens X) : Set X)
    change Opens.interior {z : X | z ⤳ y} ≤ ⨅ i, f i (g i)
    refine le_iInf fun i z hz ↦ ?_
    have hzy : z ⤳ y := interior_subset hz
    exact hzy.mem_open (f i (g i)).isOpen (hg i)
  have hxg : x ∈ ((⨅ i, f i (g i) : Opens X) : Set X) := hsub hxy
  exact (le_iSup (fun h : ∀ i, κ i ↦ ⨅ i, f i (h i)) g :
    (⨅ i, f i (g i)) ≤ ⨆ h : ∀ i, κ i, ⨅ i, f i (h i)) hxg

/-- **Hoffmann's Theorem (forward direction)**: for any $c$-space `X`, the open-set lattice
`TopologicalSpace.Opens X` is a `CompletelyDistribLattice`. -/
@[instance_reducible]
noncomputable def IsCSpace.completelyDistribLatticeOpens [IsCSpace X] :
    CompletelyDistribLattice (Opens X) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ IsCSpace.opens_iInf_iSup_eq f }

/-- **Hoffmann's Theorem (converse direction)**: if `Opens X` satisfies the complete distributivity
identity (indexed in the universe of `Opens X`), then `X` is a $c$-space. -/
theorem isCSpace_of_iInf_iSup_eq_opens
    (hcd : ∀ {ι : Type u} {κ : ι → Type u} (f : ∀ i, κ i → Opens X),
      (⨅ i, ⨆ j, f i j) = ⨆ g : ∀ i, κ i, ⨅ i, f i (g i)) :
    IsCSpace X := by
  classical
  refine isCSpace_iff.mpr fun x U hU hxU ↦ ?_
  let Uo : Opens X := ⟨U, hU⟩
  let Cover : Type u := {S : Set (Opens X) // Uo ≤ sSup S}
  let κ : Cover → Type u := fun S ↦ S.val
  let f : ∀ S : Cover, κ S → Opens X := fun _ V ↦ V.val
  have hle : Uo ≤ ⨅ S : Cover, ⨆ V : κ S, f S V := by
    refine le_iInf fun S ↦ ?_
    have hsup : (⨆ V : κ S, f S V) = sSup S.val := by
      apply le_antisymm
      · exact iSup_le fun V ↦ le_sSup V.property
      · exact sSup_le fun V hV ↦ le_iSup (f S) ⟨V, hV⟩
    rw [hsup]
    exact S.property
  rw [hcd f] at hle
  have hx_rhs : x ∈ ((⨆ g : ∀ S : Cover, κ S, ⨅ S : Cover, f S (g S) : Opens X) : Set X) :=
    hle hxU
  rw [Opens.coe_iSup, mem_iUnion] at hx_rhs
  obtain ⟨g, hxg⟩ := hx_rhs
  let W : Opens X := ⨅ S : Cover, f S (g S)
  have hW_exists : ∃ y ∈ U, (W : Set X) ⊆ {z : X | z ⤳ y} := by
    by_contra hno
    push Not at hno
    have hsep : ∀ y : U, ∃ V : Opens X, (y : X) ∈ V ∧ ¬ (W : Set X) ⊆ (V : Set X) := by
      rintro ⟨y, hyU⟩
      obtain ⟨z, hzW, hzy⟩ := not_subset.mp (hno y hyU)
      rw [mem_ofPred_eq, specializes_iff_forall_open] at hzy
      push Not at hzy
      obtain ⟨V, hVopen, hyV, hzV⟩ := hzy
      exact ⟨⟨V, hVopen⟩, hyV, fun hsub ↦ hzV (hsub hzW)⟩
    choose V hVy hVnW using hsep
    let S₀ : Set (Opens X) := range V
    have hS₀ : Uo ≤ sSup S₀ := by
      intro y hyU
      have hyV : y ∈ V ⟨y, hyU⟩ := hVy ⟨y, hyU⟩
      exact (le_sSup (mem_range_self (⟨y, hyU⟩ : U)) : V ⟨y, hyU⟩ ≤ sSup S₀) hyV
    let c₀ : Cover := ⟨S₀, hS₀⟩
    have hgmem : (g c₀).val ∈ S₀ := (g c₀).property
    obtain ⟨y₀, hy₀⟩ := hgmem
    have hWle : W ≤ f c₀ (g c₀) := iInf_le (fun S ↦ f S (g S)) c₀
    have hWsub : (W : Set X) ⊆ (V y₀ : Set X) := by
      change (W : Set X) ⊆ ((f c₀ (g c₀) : Opens X) : Set X) at hWle
      simpa [f, hy₀] using hWle
    exact hVnW y₀ hWsub
  obtain ⟨y, hyU, hWsub⟩ := hW_exists
  exact ⟨y, hyU, interior_maximal hWsub W.isOpen hxg⟩

/-- **Hoffmann's Characterization of $c$-Spaces**: a topological space `X` is a $c$-space if and
only if its open-set lattice `Opens X` admits a `CompletelyDistribLattice` structure extending its
canonical `CompleteLattice` order (in particular, this holds for every $T_0$-space `X`). -/
theorem isCSpace_iff_nonempty_completelyDistribLatticeOpens :
    IsCSpace X ↔
      ∃ inst : CompletelyDistribLattice (Opens X),
        inst.toCompleteLattice = (inferInstance : CompleteLattice (Opens X)) := by
  constructor
  · intro h
    refine ⟨IsCSpace.completelyDistribLatticeOpens, ?_⟩
    rfl
  · rintro ⟨inst, hcl⟩
    refine isCSpace_of_iInf_iSup_eq_opens fun {ι} {κ} f ↦ ?_
    have h := @CompletelyDistribLattice.iInf_iSup_eq (Opens X) inst ι κ f
    have h' : @iInf (Opens X) ι inst.toCompleteLattice.toInfSet
        (fun i ↦ @iSup (Opens X) (κ i) inst.toCompleteLattice.toSupSet (f i)) =
        @iSup (Opens X) (∀ i, κ i) inst.toCompleteLattice.toSupSet
        (fun g ↦ @iInf (Opens X) ι inst.toCompleteLattice.toInfSet (fun i ↦ f i (g i))) := h
    rw [hcl] at h'
    exact h'

end HoffmannCharacterization

section Witnesses

/-- Positive `[Nontrivial]` witness: `Bool` with its discrete topology is a $c$-space. -/
theorem isCSpace_bool : IsCSpace Bool :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `ℝ` with its Euclidean topology is not a $c$-space, because
`ℝ` is $T_1$ (so specialization principal upper sets are singletons) and has no isolated points. -/
theorem not_isCSpace_real : ¬ IsCSpace ℝ := by
  intro h
  obtain ⟨y, _, hy⟩ := @IsCSpace.exists_mem_interior ℝ _ h 0 univ isOpen_univ trivial
  have hsing : {z : ℝ | z ⤳ y} = {y} := by
    ext z
    simp [specializes_iff_eq]
  rw [hsing] at hy
  have h0y : (0 : ℝ) = y := interior_subset hy
  subst h0y
  have hopen : IsOpen (interior ({(0 : ℝ)} : Set ℝ)) := isOpen_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hy
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hzero : ε / 2 ∈ ({(0 : ℝ)} : Set ℝ) := interior_subset (hball hmem)
  rw [mem_singleton_iff] at hzero
  linarith

end Witnesses

end TopologicalSpace
