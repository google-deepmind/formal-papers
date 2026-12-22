module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.WithTopology

import Mathlib.Topology.Algebra.Group.Basic

/-!
# Homogeneous Topological Spaces and the Arkhangel'skiĭ–Motorov Symmetry Theorem

A topological space $X$ is *homogeneous* (`TopologicalSpace.IsHomogeneous`) if its autohomeomorphism
group acts transitively on $X$, i.e., for every $x, y \in X$ there exists a homeomorphism
$e : X \simeqₜ X$ sending $x$ to $y$. Every semitopological group (and in particular every
topological group) is homogeneous via left translations.

Arkhangel'skiĭ (1985, Corollary 1) proved that every homogeneous space in which singleton closures
$\overline{\{x\}}$ are compact satisfies the $R_0$ separation axiom (`R0Space X`), generalizing
Motorov's theorem (1984/85) that every homogeneous compact space is $R_0$.

## Main declarations

- `TopologicalSpace.IsHomogeneous`, `TopologicalSpace.isHomogeneous_iff`: topological homogeneity
  of a space via its autohomeomorphism group.
- `TopologicalSpace.IsHomogeneous.of_separatelyContinuousMul`,
  `TopologicalSpace.IsHomogeneous.of_isTopologicalGroup`,
  `Homeomorph.isHomogeneous_iff`: homogeneity of semitopological and topological groups and
  invariance under homeomorphisms.
- `TopologicalSpace.IsHomogeneous.r0Space`: Arkhangel'skiĭ's theorem that every homogeneous space
  with compact singleton closures is an $R_0$ space.
- `TopologicalSpace.IsHomogeneous.r0Space_of_compactSpace`: Motorov's theorem that every
  homogeneous compact space is an $R_0$ space.
- `TopologicalSpace.isHomogeneous_real`, `TopologicalSpace.not_isHomogeneous_sierpinski`:
  nontrivial positive and negative witnesses.

## References

* Evgenii Reznichenko, *Almost paratopological groups*, arXiv:2306.06241 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Set Topology

namespace TopologicalSpace

/-- A topological space `X` is *homogeneous* if for every `x y : X` there exists an
autohomeomorphism `e : X ≃ₜ X` mapping `x` to `y`. -/
def IsHomogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ e : X ≃ₜ X, e x = y

/-- Unfolding equivalence for `TopologicalSpace.IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff {X : Type*} [TopologicalSpace X] :
    IsHomogeneous X ↔ ∀ x y : X, ∃ e : X ≃ₜ X, e x = y :=
  Iff.rfl

/-- Every group with separately continuous multiplication (semitopological group) is a homogeneous
topological space via left translations. -/
theorem IsHomogeneous.of_separatelyContinuousMul (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] : IsHomogeneous G := by
  intro x y
  refine ⟨Homeomorph.mulLeft (y * x⁻¹), ?_⟩
  simp

/-- Every topological group is a homogeneous topological space. -/
theorem IsHomogeneous.of_isTopologicalGroup (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsHomogeneous G :=
  IsHomogeneous.of_separatelyContinuousMul G

/-- **Arkhangel'skiĭ's Theorem** (1985, Corollary 1): every homogeneous topological space in which
the closure of every singleton is compact satisfies the $R_0$ separation axiom. -/
theorem IsHomogeneous.r0Space {X : Type*} [TopologicalSpace X] (hHom : IsHomogeneous X)
    (hComp : ∀ x : X, IsCompact (closure ({x} : Set X))) : R0Space X := by
  refine ⟨⟨fun x₀ y₀ hxy ↦ ?_⟩⟩
  by_contra hyx
  rw [specializes_iff_mem_closure] at hxy hyx
  let C : Set X := closure ({x₀} : Set X)
  let 𝒜 : Set (Set X) := {F : Set X | ∃ z ∈ C, F = closure ({z} : Set X)}
  have hchain : ∀ ℒ ⊆ 𝒜, IsChain (· ⊆ ·) ℒ → ∃ F₀ ∈ 𝒜, ∀ F ∈ ℒ, F₀ ⊆ F := by
    intro ℒ hℒsub hℒchain
    rcases ℒ.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · exact ⟨C, ⟨x₀, subset_closure (Set.mem_singleton x₀), rfl⟩, by simp⟩
    · have hclosed : ∀ F : ℒ, IsClosed (F : Set X) := by
        rintro ⟨F, hF⟩
        obtain ⟨z, _, rfl⟩ := hℒsub hF
        exact isClosed_closure
      have hne : (C ∩ ⋂ F : ℒ, (F : Set X)).Nonempty := by
        refine (hComp x₀).inter_iInter_nonempty (fun F : ℒ ↦ (F : Set X)) hclosed fun s ↦ ?_
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · exact ⟨x₀, subset_closure (Set.mem_singleton x₀), by simp⟩
        · obtain ⟨Fₘ, hFₘs, hFₘmin⟩ := s.exists_minimal hsne
          obtain ⟨z, hzC, hFₘeq⟩ := hℒsub Fₘ.property
          refine ⟨z, hzC, Set.mem_iInter.2 fun G ↦ Set.mem_iInter.2 fun hGs ↦ ?_⟩
          have hzFₘ : z ∈ (Fₘ : Set X) := by
            rw [hFₘeq]
            exact subset_closure (Set.mem_singleton z)
          rcases hℒchain.total Fₘ.property G.property with hsub | hsub
          · exact hsub hzFₘ
          · exact hFₘmin hGs hsub hzFₘ
      obtain ⟨z, hzC, hzInter⟩ := hne
      refine ⟨closure ({z} : Set X), ⟨z, hzC, rfl⟩, fun F hFℒ ↦ ?_⟩
      have hzF : z ∈ F := Set.mem_iInter.1 hzInter ⟨F, hFℒ⟩
      obtain ⟨w, _, rfl⟩ := hℒsub hFℒ
      exact isClosed_closure.closure_subset_iff.2 (Set.singleton_subset_iff.2 hzF)
  obtain ⟨_, ⟨z, hzC, rfl⟩, hmin⟩ := zorn_superset 𝒜 hchain
  obtain ⟨e, he⟩ := hHom x₀ z
  let w : X := e y₀
  have hw_mem : w ∈ closure ({z} : Set X) := by
    have : e y₀ ∈ e '' closure ({x₀} : Set X) := ⟨y₀, hxy, rfl⟩
    rwa [e.image_closure, Set.image_singleton, he] at this
  have hwC : w ∈ C := isClosed_closure.closure_subset_iff.2 (Set.singleton_subset_iff.2 hzC) hw_mem
  have hw_sub : closure ({w} : Set X) ⊆ closure ({z} : Set X) :=
    isClosed_closure.closure_subset_iff.2 (Set.singleton_subset_iff.2 hw_mem)
  have hz_sub : closure ({z} : Set X) ⊆ closure ({w} : Set X) :=
    hmin ⟨w, hwC, rfl⟩ hw_sub
  have hz_in_w : z ∈ closure ({w} : Set X) := hz_sub (subset_closure (Set.mem_singleton z))
  have hx0_in : x₀ ∈ closure ({y₀} : Set X) := by
    have h1 : e.symm z ∈ e.symm '' closure ({w} : Set X) := ⟨z, hz_in_w, rfl⟩
    rw [e.symm.image_closure, Set.image_singleton] at h1
    have hew : e.symm w = y₀ := e.symm_apply_apply y₀
    have hez : e.symm z = x₀ := e.symm_apply_eq.2 he.symm
    rwa [hew, hez] at h1
  exact hyx hx0_in

/-- **Motorov's Theorem** (1984/85): every homogeneous compact topological space is an $R_0$
space. -/
theorem IsHomogeneous.r0Space_of_compactSpace {X : Type*} [TopologicalSpace X]
    (hHom : IsHomogeneous X) [CompactSpace X] : R0Space X :=
  hHom.r0Space fun _ ↦ isClosed_closure.isCompact

/-- The Euclidean real line $\mathbb{R}$ is a nontrivial homogeneous topological space. -/
theorem isHomogeneous_real : IsHomogeneous ℝ := by
  intro x y
  refine ⟨Homeomorph.addRight (y - x), ?_⟩
  simp

/-- The Sierpiński topology on `Bool` (with `{true}` open and `{false}` not open) is compact and
not $R_0$, hence not homogeneous. -/
theorem not_isHomogeneous_sierpinski :
    ¬ IsHomogeneous (WithTopology Bool (TopologicalSpace.generateFrom {({true} : Set Bool)})) := by
  let τ := TopologicalSpace.generateFrom {({true} : Set Bool)}
  let S := WithTopology Bool τ
  intro hHom
  have hR0 : R0Space S := hHom.r0Space_of_compactSpace
  let t : S := WithTopology.toTopology τ true
  let f : S := WithTopology.toTopology τ false
  have htf : t ≠ f := fun h ↦ Bool.noConfusion ((WithTopology.equiv Bool τ).symm.injective h)
  have hpre_t : WithTopology.toTopology τ ⁻¹' ({t} : Set S) = {true} := by
    ext b
    cases b <;> simp [t]
  have hopen_t : IsOpen ({t} : Set S) := by
    change TopologicalSpace.GenerateOpen {({true} : Set Bool)} _
    rw [hpre_t]
    exact TopologicalSpace.GenerateOpen.basic _ (Set.mem_singleton _)
  have hclosed_f : IsClosed ({f} : Set S) := by
    rw [← isOpen_compl_iff]
    have hcompl : ({f} : Set S)ᶜ = {t} := by
      ext x
      rcases (WithTopology.equiv Bool τ).symm.surjective x with ⟨b, rfl⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      cases b
      · change ¬ f = f ↔ f = t; simp [htf.symm]
      · change ¬ t = f ↔ t = t; simp [htf]
    rw [hcompl]
    exact hopen_t
  have hspec : t ⤳ f := by
    rw [specializes_iff_mem_closure, mem_closure_iff]
    intro U hUo hfU
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have htU : t ∉ U := fun ht ↦ by
      have : t ∈ U ∩ {t} := ⟨ht, rfl⟩
      rw [hdisj] at this
      exact this
    have hsub : U ⊆ {f} := by
      intro x hxU
      rcases (WithTopology.equiv Bool τ).symm.surjective x with ⟨b, rfl⟩
      cases b
      · rfl
      · exact (htU hxU).elim
    have hUeq : U = {f} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.2 hfU)
    have hopen_f : IsOpen ({f} : Set S) := hUeq ▸ hUo
    have hpre_f : WithTopology.toTopology τ ⁻¹' ({f} : Set S) = {false} := by
      ext b
      cases b <;> simp [f]
    have hgen_f : TopologicalSpace.GenerateOpen {({true} : Set Bool)} ({false} : Set Bool) := by
      rw [← hpre_f]
      exact hopen_f
    have hfalse_imp : ∀ s : Set Bool,
        TopologicalSpace.GenerateOpen {({true} : Set Bool)} s → false ∈ s → true ∈ s := by
      intro s hs
      induction hs with
      | basic u hu =>
        simp only [Set.mem_singleton_iff] at hu
        subst hu
        simp
      | univ =>
        intro _
        exact Set.mem_univ true
      | inter u v _ _ ihu ihv =>
        rintro ⟨hfu, hfv⟩
        exact ⟨ihu hfu, ihv hfv⟩
      | sUnion 𝒮 _ ih =>
        rintro ⟨u, hu𝒮, hfu⟩
        exact ⟨u, hu𝒮, ih u hu𝒮 hfu⟩
    have htrue : true ∈ ({false} : Set Bool) := hfalse_imp {false} hgen_f rfl
    simp at htrue
  have hsym := hspec.symm
  rw [specializes_iff_mem_closure, hclosed_f.closure_eq] at hsym
  exact htf (Set.mem_singleton_iff.1 hsym)

end TopologicalSpace

section Homeomorph

/-- Homogeneity is invariant under homeomorphisms. -/
theorem Homeomorph.isHomogeneous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsHomogeneous X ↔ TopologicalSpace.IsHomogeneous Y := by
  constructor
  · intro hX y₁ y₂
    obtain ⟨f, hf⟩ := hX (e.symm y₁) (e.symm y₂)
    refine ⟨(e.symm.trans f).trans e, ?_⟩
    simp [hf]
  · intro hY x₁ x₂
    obtain ⟨g, hg⟩ := hY (e x₁) (e x₂)
    refine ⟨(e.trans g).trans e.symm, ?_⟩
    simp [hg]

end Homeomorph
