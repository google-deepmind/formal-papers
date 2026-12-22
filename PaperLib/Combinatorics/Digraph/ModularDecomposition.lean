module

public import PaperLib.Combinatorics.Digraph.Modular
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation

import Mathlib.Tactic.FinCases

/-!
# Strong Closures, Maximal Child Modules, and Directed Quotient Classification

This module develops the canonical strong-module hierarchy and the Gallai–Ehrenfeucht–Rozenberg
four-way quotient classification for directed modular decomposition (Gallai 1967; Ehrenfeucht,
Harju, and Rozenberg 1999; McConnell and de Montgolfier 2005; Habib and Paul 2010).

## Main declarations

* `Digraph.strongClosure`, `Digraph.isStrongModule_strongClosure`,
  `Digraph.strongClosure_eq_self_iff`, `Digraph.IsWeakModule.ssubset_strongClosure`
* `Digraph.IsChildModule`, `Digraph.ChildModule`, `Digraph.childPart`,
  `Digraph.existsUnique_isChildModule_mem`, `Digraph.isModularPartition_childPart_induce`,
  `Digraph.childQuotient`, `Digraph.isStrongModule_childQuotient_iff`,
  `Digraph.isChildModule_weak_iff`, `Digraph.childQuotientWeakIso`
* `Digraph.IsSeriesQuotient`, `Digraph.IsParallelQuotient`, `Digraph.IsOrderedQuotient`,
  `Digraph.IsPrimeQuotient`, `Digraph.quotient_classification_of_trivial_strong`,
  `Digraph.childQuotient_classification`, `Digraph.childQuotient_classification_of_isSymmetric`

## References

* Henning Koehler, *Modular decomposition of transitive graphs and transitively orienting their
  complements*, arXiv:1710.04333 (2017) (source licensed under CC BY 4.0).
-/

public section

open Function

namespace Digraph

/-! ### 1. Minimal Enclosing Strong Module (`strongClosure`) -/

section StrongClosure
variable {V : Type*} {D : Digraph V} {M S : Set V}

/-- The *strong closure* `D.strongClosure M` of `M : Set V` is the intersection of all strong
modules of `D` containing `M`. -/
def strongClosure (D : Digraph V) (M : Set V) : Set V :=
  ⋂₀ {S : Set V | M ⊆ S ∧ D.IsStrongModule S}

theorem strongClosure_def (D : Digraph V) (M : Set V) :
    D.strongClosure M = ⋂₀ {S : Set V | M ⊆ S ∧ D.IsStrongModule S} := by rfl

@[grind =] theorem mem_strongClosure_iff {v : V} :
    v ∈ D.strongClosure M ↔ ∀ ⦃S : Set V⦄, M ⊆ S → D.IsStrongModule S → v ∈ S := by
  simp [strongClosure_def]

theorem subset_strongClosure : M ⊆ D.strongClosure M := fun _ hv _ ⟨hMS, _⟩ ↦ hMS hv

theorem strongClosure_mono : Monotone D.strongClosure :=
  fun _ _ h₁₂ _ hv K ⟨h₂K, hK⟩ ↦ hv K ⟨h₁₂.trans h₂K, hK⟩

theorem strongClosure_le_of_isStrongModule (hMS : M ⊆ S) (hS : D.IsStrongModule S) :
    D.strongClosure M ⊆ S := Set.sInter_subset_of_mem ⟨hMS, hS⟩

theorem IsStrongModule.strongClosure_eq (hM : D.IsStrongModule M) : D.strongClosure M = M :=
  (strongClosure_le_of_isStrongModule subset_rfl hM).antisymm subset_strongClosure

@[simp] theorem strongClosure_reverse (D : Digraph V) (M : Set V) :
    D.reverse.strongClosure M = D.strongClosure M := by
  simp only [strongClosure_def, isStrongModule_reverse_iff]

@[simp] theorem strongClosure_loopless (D : Digraph V) (M : Set V) :
    D.loopless.strongClosure M = D.strongClosure M := by
  simp only [strongClosure_def, isStrongModule_loopless_iff]

@[simp] theorem strongClosure_compl (D : Digraph V) (M : Set V) :
    Dᶜ.strongClosure M = D.strongClosure M := by
  simp only [strongClosure_def, isStrongModule_compl_iff]

/-- On a finite vertex type, `D.strongClosure M` is the minimum strong module containing any
nonempty subset `M`. -/
theorem isStrongModule_strongClosure [Finite V] (hM : M.Nonempty) :
    D.IsStrongModule (D.strongClosure M) := by
  rcases hM with ⟨v₀, hv₀⟩; have : Nonempty V := ⟨v₀⟩
  obtain ⟨S₀, hS₀⟩ := exists_minimal_of_wellFoundedLT (fun S : Set V ↦ M ⊆ S ∧ D.IsStrongModule S)
    ⟨Set.univ, Set.subset_univ M, D.isStrongModule_univ⟩
  have heq : D.strongClosure M = S₀ :=
    (strongClosure_le_of_isStrongModule hS₀.prop.1 hS₀.prop.2).antisymm <|
      Set.subset_sInter fun S ⟨hMS, hS⟩ ↦
        (hS₀.prop.2.subset_or_subset_of_nonempty_inter hS.isModule
          ⟨v₀, hS₀.prop.1 hv₀, hMS hv₀⟩).elim id ((minimal_subset_iff'.mp hS₀).2 ⟨hMS, hS⟩)
  exact heq ▸ hS₀.prop.2

/-- For nonempty `M` in a finite digraph `D`, `D.strongClosure M = M` iff `D.IsStrongModule M`. -/
theorem strongClosure_eq_self_iff [Finite V] (hM : M.Nonempty) :
    D.strongClosure M = M ↔ D.IsStrongModule M :=
  ⟨fun h ↦ h ▸ isStrongModule_strongClosure hM, IsStrongModule.strongClosure_eq⟩

/-- Every weak module `M` of a finite digraph is strictly contained in `D.strongClosure M`. -/
theorem IsWeakModule.ssubset_strongClosure [Finite V] (hM : D.IsWeakModule M) :
    M ⊂ D.strongClosure M :=
  Set.ssubset_iff_subset_ne.mpr ⟨subset_strongClosure,
    fun heq ↦ hM.not_isStrongModule ((strongClosure_eq_self_iff hM.nonempty).mp heq.symm)⟩

theorem IsWeakModule.nontrivial_strongClosure (hM : D.IsWeakModule M) :
    (D.strongClosure M).Nontrivial := hM.nontrivial.mono subset_strongClosure

end StrongClosure

/-! ### 2. Maximal Proper Strong Submodules and Child Quotients -/

section ChildModules
variable {V : Type*} {D : Digraph V} {M N C : Set V}

/-- `D.IsChildModule M C` holds when `C` is maximal under inclusion among proper strong submodules
`K ⊂ M` of `D`. -/
def IsChildModule (D : Digraph V) (M C : Set V) : Prop :=
  Maximal (fun K : Set V ↦ K ⊂ M ∧ D.IsStrongModule K) C

theorem isChildModule_def (D : Digraph V) (M C : Set V) :
    D.IsChildModule M C = Maximal (fun K : Set V ↦ K ⊂ M ∧ D.IsStrongModule K) C := by rfl

@[grind =] theorem isChildModule_iff :
    D.IsChildModule M C ↔ Maximal (fun K : Set V ↦ K ⊂ M ∧ D.IsStrongModule K) C := by rfl

theorem IsChildModule.ssubset (h : D.IsChildModule M C) : C ⊂ M := h.prop.1

theorem IsChildModule.subset (h : D.IsChildModule M C) : C ⊆ M := h.prop.1.subset

theorem IsChildModule.isStrongModule (h : D.IsChildModule M C) : D.IsStrongModule C := h.prop.2

theorem IsChildModule.nonempty (h : D.IsChildModule M C) : C.Nonempty := h.isStrongModule.nonempty

theorem IsChildModule.isModule (h : D.IsChildModule M C) : D.IsModule C := h.isStrongModule.isModule

/-- Distinct child modules of `M` are disjoint. -/
theorem IsChildModule.disjoint_of_ne {C₁ C₂ : Set V} (h₁ : D.IsChildModule M C₁)
    (h₂ : D.IsChildModule M C₂) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  by_contra hndisj
  rcases h₁.isStrongModule.subset_or_subset_of_nonempty_inter h₂.isModule
    (Set.not_disjoint_iff_nonempty_inter.mp hndisj) with h12 | h21
  exacts [hne (h₁.eq_of_subset h₂.prop h12), hne (h₂.eq_of_subset h₁.prop h21).symm]

/-- Subtype of maximal proper strong submodules of `M` in `D`. -/
abbrev ChildModule (D : Digraph V) (M : Set V) : Type _ := {C : Set V // D.IsChildModule M C}

/-- Underlying vertex set of a child module `c : D.ChildModule M`. -/
def childPart (D : Digraph V) (M : Set V) (c : D.ChildModule M) : Set V := c.val

theorem childPart_def (D : Digraph V) (M : Set V) (c : D.ChildModule M) :
    D.childPart M c = c.val := by rfl

@[simp, grind =] theorem childPart_apply (D : Digraph V) (M : Set V) (c : D.ChildModule M) :
    D.childPart M c = c.val := by rfl

/-- On a finite vertex type, every `v ∈ M` of a nontrivial set `M` lies in a unique child module. -/
theorem existsUnique_isChildModule_mem [Finite V] (hnt : M.Nontrivial) {v : V} (hv : v ∈ M) :
    ∃! C : Set V, D.IsChildModule M C ∧ v ∈ C := by
  have hsing : ({v} : Set V) ⊂ M := Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hv,
    fun heq ↦ Set.subsingleton_singleton.not_nontrivial (heq ▸ hnt)⟩
  obtain ⟨C, hC⟩ := {K | (K ⊂ M ∧ D.IsStrongModule K) ∧ v ∈ K}.toFinite.exists_maximal
    ⟨{v}, ⟨hsing, D.isStrongModule_singleton v⟩, rfl⟩
  have hCc : D.IsChildModule M C := maximal_subset_iff'.mpr ⟨hC.prop.1,
    fun K hK hCK ↦ (maximal_subset_iff'.mp hC).2 ⟨hK, hCK hC.prop.2⟩ hCK⟩
  exact ⟨C, ⟨hCc, hC.prop.2⟩, fun C' ⟨hC', hv'⟩ ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hC'.disjoint_of_ne hCc hne) hv' hC.prop.2⟩

/-- On a finite vertex type, any nontrivial subset `M` has at least two distinct child modules. -/
theorem nontrivial_childModule [Finite V] (hnt : M.Nontrivial) : Nontrivial (D.ChildModule M) := by
  obtain ⟨u, hu⟩ := hnt.nonempty
  obtain ⟨Cu, ⟨hCu, -⟩, -⟩ := existsUnique_isChildModule_mem (D := D) hnt hu
  obtain ⟨w, hwM, hwCu⟩ := Set.exists_of_ssubset hCu.ssubset
  obtain ⟨Cw, ⟨hCw, hwCw⟩, -⟩ := existsUnique_isChildModule_mem (D := D) hnt hwM
  exact ⟨⟨Cu, hCu⟩, ⟨Cw, hCw⟩, fun heq ↦ hwCu (by cases heq; exact hwCw)⟩

/-- On a finite vertex type, the child modules of `M` form a modular partition of `D.induce M`. -/
theorem isModularPartition_childPart_induce [Finite V] (hnt : M.Nontrivial) :
    (D.induce M).IsModularPartition (fun c : D.ChildModule M ↦ Subtype.val ⁻¹' c.val) := by
  refine isModularPartition_iff.mpr ⟨fun c ↦ let ⟨x, hx⟩ :=
      c.property.nonempty; ⟨⟨x, c.property.subset hx⟩, hx⟩,
    fun c₁ c₂ hne ↦ (c₁.property.disjoint_of_ne c₂.property
        (Subtype.coe_ne_coe.mpr hne)).preimage Subtype.val,
    Set.eq_univ_of_forall fun ⟨v, hv⟩ ↦ ?_, fun c ↦ c.property.isModule.induce M⟩
  obtain ⟨C, ⟨hC, hvC⟩, -⟩ := existsUnique_isChildModule_mem (D := D) hnt hv
  exact Set.mem_iUnion.mpr ⟨⟨C, hC⟩, hvC⟩

/-- The *child quotient digraph* `D.childQuotient M` on `D.ChildModule M`, defined as the modular
quotient of `D.induce M` by its child modules. -/
def childQuotient (D : Digraph V) (M : Set V) : Digraph (D.ChildModule M) :=
  (D.induce M).modularQuotient (fun c ↦ Subtype.val ⁻¹' c.val)

theorem childQuotient_def (D : Digraph V) (M : Set V) :
    D.childQuotient M = (D.induce M).modularQuotient (fun c ↦ Subtype.val ⁻¹' c.val) := by rfl

@[simp, grind =] theorem childQuotient_adj_iff_exists {c₁ c₂ : D.ChildModule M} :
    (D.childQuotient M).Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ u ∈ c₁.val, ∃ v ∈ c₂.val, D.Adj u v := by
  rw [childQuotient_def, modularQuotient_adj]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨u, hu, v, hv, hadj⟩ ↦ ⟨u.val, hu, v.val, hv, induce_adj.mp hadj⟩,
      fun ⟨u, hu, v, hv, hadj⟩ ↦ ⟨⟨u, c₁.property.subset hu⟩, hu, ⟨v, c₂.property.subset hv⟩, hv,
        induce_adj.mpr hadj⟩⟩

/-- Universal arc characterization between distinct child modules `c₁ ≠ c₂` of `M`. -/
theorem childQuotient_adj_iff_forall {c₁ c₂ : D.ChildModule M} (hne : c₁ ≠ c₂) :
    (D.childQuotient M).Adj c₁ c₂ ↔ ∀ u ∈ c₁.val, ∀ v ∈ c₂.val, D.Adj u v := by
  rw [childQuotient_adj_iff_exists, and_iff_right hne]
  have hdisj := c₁.property.disjoint_of_ne c₂.property (Subtype.coe_ne_coe.mpr hne)
  exact ⟨fun ⟨u₀, hu₀, v₀, hv₀, hadj⟩ u hu v hv ↦
    (c₂.property.isModule.adj_iff_right (Set.disjoint_left.mp hdisj hu) hv₀ hv).mp
      ((c₁.property.isModule.adj_iff_left (Set.disjoint_right.mp hdisj hv₀) hu₀ hu).mp hadj),
    fun hall ↦ let ⟨u, hu⟩ := c₁.property.nonempty; let ⟨v, hv⟩ := c₂.property.nonempty
      ⟨u, hu, v, hv, hall u hu v hv⟩⟩

@[simp] theorem isLoopless_childQuotient (D : Digraph V) (M : Set V) :
    (D.childQuotient M).IsLoopless := by
  rw [childQuotient_def]; exact isLoopless_modularQuotient _ _

theorem IsSymmetric.childQuotient (hsymm : D.IsSymmetric) (M : Set V) :
    (D.childQuotient M).IsSymmetric := by
  rw [childQuotient_def]; exact (hsymm.induce M).modularQuotient _

/-- For a nontrivial strong module `N` of a finite digraph `D`, the strong modules of
`D.childQuotient N` are precisely `Set.univ` and the singletons `{c}`. -/
theorem isStrongModule_childQuotient_iff [Finite V] (hN : D.IsStrongModule N)
    (hnt : N.Nontrivial) {S : Set (D.ChildModule N)} :
    (D.childQuotient N).IsStrongModule S ↔ S = Set.univ ∨ ∃ c, S = {c} := by
  have : Nontrivial (D.ChildModule N) := nontrivial_childModule hnt
  let P : D.ChildModule N → Set N := fun c ↦ Subtype.val ⁻¹' c.val
  have hP : (D.induce N).IsModularPartition P := isModularPartition_childPart_induce hnt
  have hPstr : ∀ c, (D.induce N).IsStrongModule (P c) :=
    fun c ↦ (hN.isStrongModule_subset_iff c.property.subset).mp c.property.isStrongModule
  have heq_c : ∀ {c d : D.ChildModule N} {x}, x ∈ c.val → x ∈ d.val → c = d := fun {c d _} hc hd ↦
    Subtype.ext (by_contra fun hne ↦ Set.disjoint_left.mp
        (c.property.disjoint_of_ne d.property hne) hc hd)
  refine ⟨fun hS ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ isStrongModule_univ _)
    fun ⟨c, hc⟩ ↦ hc ▸ isStrongModule_singleton _ c⟩
  rw [childQuotient_def, ← hP.isStrongModule_biUnion_iff hPstr,
    ← hN.isStrongModule_image_iff_induce] at hS
  set U : Set V := Subtype.val '' (⋃ c ∈ S, P c)
  have hU_eq : U = ⋃ c ∈ S, c.val := by
    ext x; simp only [U, P, Set.mem_image, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact ⟨fun ⟨y, ⟨c, hcS, hyc⟩, hyx⟩ ↦ ⟨c, hcS, hyx ▸ hyc⟩,
      fun ⟨c, hcS, hxc⟩ ↦ ⟨⟨x, c.property.subset hxc⟩, ⟨c, hcS, hxc⟩, rfl⟩⟩
  by_cases heq : U = N
  · refine .inl (Set.eq_univ_of_forall fun c ↦ ?_)
    obtain ⟨x, hx⟩ := c.property.nonempty
    obtain ⟨c', hc'S, hxc'⟩ := Set.mem_iUnion₂.mp (hU_eq ▸ heq.symm ▸ c.property.subset hx)
    exact heq_c hx hxc' ▸ hc'S
  · obtain ⟨x₀, hx₀⟩ := hS.nonempty; obtain ⟨c₀, hc₀S, -⟩ := Set.mem_iUnion₂.mp (hU_eq ▸ hx₀)
    have hUc₀ : U = c₀.val := (c₀.property.eq_of_subset
      ⟨ssubset_of_subset_of_ne (Subtype.coe_image_subset N _) heq, hS⟩
      (show c₀.val ⊆ U from hU_eq ▸ Set.subset_biUnion_of_mem hc₀S)).symm
    refine .inr ⟨c₀, Set.Subset.antisymm (fun c hcS ↦ ?_) (Set.singleton_subset_iff.mpr hc₀S)⟩
    obtain ⟨x, hx⟩ := c.property.nonempty
    exact Set.mem_singleton_iff.mpr (heq_c hx (hUc₀ ▸ hU_eq.symm ▸ Set.mem_biUnion hcS hx))

/-- Every child module of `D.strongClosure M` for a weak module `M` is disjoint from or `⊆ M`. -/
theorem disjoint_or_subset_of_isChildModule_strongClosure (hM : D.IsWeakModule M)
    {C : Set V} (hC : D.IsChildModule (D.strongClosure M) C) : Disjoint C M ∨ C ⊆ M :=
  ((isStrongModule_iff_disjoint_or_subset.mp hC.isStrongModule).2.2 hM.isModule).imp_right
    fun h ↦ h.resolve_right fun hMC ↦
      hC.ssubset.not_subset (strongClosure_le_of_isStrongModule hMC hC.isStrongModule)

/-- For a weak module `M` of a finite digraph `D`, the child modules of `M` are precisely the child
modules of `D.strongClosure M` contained in `M`. -/
theorem isChildModule_weak_iff [Finite V] (hM : D.IsWeakModule M) {C : Set V} :
    D.IsChildModule M C ↔ D.IsChildModule (D.strongClosure M) C ∧ C ⊆ M := by
  have hbwd : ∀ {X : Set V}, D.IsChildModule (D.strongClosure M) X → X ⊆ M →
      D.IsChildModule M X := fun hX hXM ↦ maximal_subset_iff'.mpr
    ⟨⟨ssubset_of_subset_of_ne hXM fun heq ↦ hM.not_isStrongModule (heq ▸ hX.isStrongModule),
      hX.isStrongModule⟩, fun K ⟨hKM, hKstr⟩ hXK ↦
      (maximal_subset_iff'.mp hX).2 ⟨hKM.trans hM.ssubset_strongClosure, hKstr⟩ hXK⟩
  refine ⟨fun hC ↦ ⟨?_, hC.subset⟩, fun ⟨hC, hCM⟩ ↦ hbwd hC hCM⟩
  obtain ⟨v, hvC⟩ := hC.nonempty
  obtain ⟨C', ⟨hC', hvC'⟩, -⟩ := existsUnique_isChildModule_mem (D := D)
    hM.nontrivial_strongClosure (subset_strongClosure (hC.subset hvC))
  have hC'M : C' ⊆ M := (disjoint_or_subset_of_isChildModule_strongClosure hM hC').resolve_left
    (Set.not_disjoint_iff.mpr ⟨v, hvC', hC.subset hvC⟩)
  exact (by_contra fun hne ↦
    Set.disjoint_left.mp (hC.disjoint_of_ne (hbwd hC' hC'M) hne) hvC hvC') ▸ hC'

/-- For a weak module `M` of a finite digraph `D`, `{c | c.1 ⊆ M}` is a proper nontrivial module
of `D.childQuotient (D.strongClosure M)`. -/
theorem isModule_childQuotient_strongClosure [Finite V] (hM : D.IsWeakModule M) :
    (D.childQuotient (D.strongClosure M)).IsModule {c | c.val ⊆ M} ∧
      ({c : D.ChildModule (D.strongClosure M) | c.val ⊆ M} : Set _) ≠ Set.univ ∧
      ({c : D.ChildModule (D.strongClosure M) | c.val ⊆ M} : Set _).Nontrivial := by
  have hP := isModularPartition_childPart_induce (D := D) hM.nontrivial_strongClosure
  have hpre : (Subtype.val ⁻¹' M : Set (D.strongClosure M)) =
      ⋃ c ∈ ({c : D.ChildModule
          (D.strongClosure M) | c.val ⊆ M} : Set _), Subtype.val ⁻¹' c.val := by
    ext ⟨x, hxS⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hxM ↦ ?_, fun ⟨_, hcM, hxc⟩ ↦ hcM hxc⟩
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ :=
      existsUnique_isChildModule_mem (D := D) hM.nontrivial_strongClosure hxS
    exact ⟨⟨C, hC⟩, (disjoint_or_subset_of_isChildModule_strongClosure hM hC).resolve_left
      (Set.not_disjoint_iff.mpr ⟨x, hxC, hxM⟩), hxC⟩
  refine ⟨by rw [childQuotient_def, ← hP.isModule_biUnion_iff, ← hpre]; exact hM.isModule.induce _,
    fun huniv ↦ ?_, ?_⟩
  · obtain ⟨w, hwS, hwM⟩ := Set.exists_of_ssubset hM.ssubset_strongClosure
    obtain ⟨Cw, ⟨hCw, hwCw⟩, -⟩ :=
      existsUnique_isChildModule_mem (D := D) hM.nontrivial_strongClosure hwS
    exact hwM ((Set.eq_univ_iff_forall.mp huniv ⟨Cw, hCw⟩) hwCw)
  · obtain ⟨c₁, c₂, hne⟩ := nontrivial_childModule (D := D) hM.nontrivial
    exact ⟨⟨c₁.val, ((isChildModule_weak_iff hM).mp c₁.property).1⟩,
        ((isChildModule_weak_iff hM).mp c₁.property).2,
      ⟨c₂.val, ((isChildModule_weak_iff hM).mp c₂.property).1⟩,
          ((isChildModule_weak_iff hM).mp c₂.property).2,
      fun h ↦ hne (Subtype.ext (congrArg (fun x ↦ x.val) h))⟩

/-- Canonical digraph isomorphism between `D.childQuotient M` for a weak module `M` and the
subdigraph of `D.childQuotient (D.strongClosure M)` induced by `{c | c.1 ⊆ M}`. -/
def childQuotientWeakIso [Finite V] (hM : D.IsWeakModule M) :
    (D.childQuotient M).Iso ((D.childQuotient (D.strongClosure M)).induce {c | c.val ⊆ M}) where
  toFun c := ⟨⟨c.val, ((isChildModule_weak_iff hM).mp c.property).1⟩,
      ((isChildModule_weak_iff hM).mp c.property).2⟩
  invFun c := ⟨c.val.val, (isChildModule_weak_iff hM).mpr ⟨c.val.property, c.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_rel_iff' := by
    intro c₁ c₂
    simp only [Equiv.coe_fn_mk, induce_adj, childQuotient_adj_iff_exists, ne_eq, Subtype.ext_iff]

@[simp] theorem coe_childQuotientWeakIso_apply [Finite V] (hM : D.IsWeakModule M)
    (c : D.ChildModule M) :
    (((D.childQuotientWeakIso hM c).val : D.ChildModule _) : Set V) = c.val := by rfl

end ChildModules

/-! ### 3. Gallai–Ehrenfeucht–Rozenberg 4-Way Classification of Directed Quotients -/

section QuotientClassification
variable {V W W' : Type*} {Q : Digraph W} {Q' : Digraph W'}

/-- `Q.IsSeriesQuotient` holds when `W` is nontrivial and all distinct vertices have both arcs. -/
def IsSeriesQuotient (Q : Digraph W) : Prop := Nontrivial W ∧ ∀ ⦃u v : W⦄, u ≠ v → Q.Adj u v

theorem isSeriesQuotient_def (Q : Digraph W) :
    Q.IsSeriesQuotient = (Nontrivial W ∧ ∀ ⦃u v : W⦄, u ≠ v → Q.Adj u v) := by rfl

@[grind =] theorem isSeriesQuotient_iff :
    Q.IsSeriesQuotient ↔ Nontrivial W ∧ ∀ ⦃u v : W⦄, u ≠ v → Q.Adj u v := by rfl

/-- `Q.IsParallelQuotient` holds when `W` is nontrivial and `Q` has no arcs. -/
def IsParallelQuotient (Q : Digraph W) : Prop := Nontrivial W ∧ ∀ ⦃u v : W⦄, ¬ Q.Adj u v

theorem isParallelQuotient_def (Q : Digraph W) :
    Q.IsParallelQuotient = (Nontrivial W ∧ ∀ ⦃u v : W⦄, ¬ Q.Adj u v) := by rfl

@[grind =] theorem isParallelQuotient_iff :
    Q.IsParallelQuotient ↔ Nontrivial W ∧ ∀ ⦃u v : W⦄, ¬ Q.Adj u v := by rfl

/-- `Q.IsOrderedQuotient` holds when `W` is nontrivial and `Q` is a transitive tournament. -/
def IsOrderedQuotient (Q : Digraph W) : Prop := Nontrivial W ∧ Q.IsTournament ∧ Q.IsTransitive

theorem isOrderedQuotient_def (Q : Digraph W) :
    Q.IsOrderedQuotient = (Nontrivial W ∧ Q.IsTournament ∧ Q.IsTransitive) := by rfl

@[grind =] theorem isOrderedQuotient_iff :
    Q.IsOrderedQuotient ↔ Nontrivial W ∧ Q.IsTournament ∧ Q.IsTransitive := by rfl

theorem isOrderedQuotient_iff_isTrans :
    Q.IsOrderedQuotient ↔ Nontrivial W ∧ Q.IsTournament ∧ IsTrans W Q.Adj :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ⟨@h3⟩⟩, fun ⟨h1, h2, ⟨h3⟩⟩ ↦ ⟨h1, h2, @h3⟩⟩

/-- `Q.IsPrimeQuotient` holds when `3 ≤ Nat.card W` and `Q` is a prime digraph. -/
def IsPrimeQuotient (Q : Digraph W) : Prop := 3 ≤ Nat.card W ∧ Q.IsPrimeDigraph

theorem isPrimeQuotient_def (Q : Digraph W) :
    Q.IsPrimeQuotient = (3 ≤ Nat.card W ∧ Q.IsPrimeDigraph) := by rfl

@[grind =] theorem isPrimeQuotient_iff :
    Q.IsPrimeQuotient ↔ 3 ≤ Nat.card W ∧ Q.IsPrimeDigraph := by rfl

theorem IsSeriesQuotient.not_isParallelQuotient (h : Q.IsSeriesQuotient) :
    ¬ Q.IsParallelQuotient := fun hp ↦ let ⟨_, _, hne⟩ := h.1; hp.2 (h.2 hne)

theorem IsSeriesQuotient.not_isOrderedQuotient (h : Q.IsSeriesQuotient) : ¬ Q.IsOrderedQuotient :=
  fun ho ↦ let ⟨_, _, hne⟩ := h.1; ho.2.1.isOriented.not_adj_symm (h.2 hne) (h.2 hne.symm)

theorem IsParallelQuotient.not_isOrderedQuotient (h : Q.IsParallelQuotient) :
    ¬ Q.IsOrderedQuotient :=
  fun ho ↦ let ⟨_, _, hne⟩ := h.1; (ho.2.1.adj_or_adj hne).elim (fun a ↦ h.2 a) (fun a ↦ h.2 a)

theorem not_isOrderedQuotient_of_isSymmetric (hsymm : Q.IsSymmetric) : ¬ Q.IsOrderedQuotient :=
  fun ho ↦ let ⟨_, _, hne⟩ := ho.1
    (ho.2.1.adj_or_adj hne).elim (fun huv ↦ ho.2.1.isOriented.not_adj_symm huv (hsymm huv))
      (fun hvu ↦ ho.2.1.isOriented.not_adj_symm hvu (hsymm hvu))

private lemma exists_ne_univ_nontrivial_of_three_le_card (hcard : 3 ≤ Nat.card W) :
    ∃ M : Set W, M ≠ Set.univ ∧ M.Nontrivial := by
  have : Finite W := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, -, b, -, hab⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < (Set.univ : Set W).ncard by rw [Set.ncard_univ]; omega)
  obtain ⟨c, -, hcab⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show ({a, b} : Set W).ncard < Set.univ.ncard by rw [Set.ncard_pair hab, Set.ncard_univ]; omega)
  exact ⟨{a, b}, fun hu ↦ hcab (hu ▸ Set.mem_univ c), ⟨a, by simp, b, by simp, hab⟩⟩

theorem IsSeriesQuotient.not_isPrimeQuotient (h : Q.IsSeriesQuotient) : ¬ Q.IsPrimeQuotient := by
  rintro ⟨hcard, hprime⟩; obtain ⟨M, hMu, hMnt⟩ := exists_ne_univ_nontrivial_of_three_le_card hcard
  exact not_isPrimeDigraph_iff.mpr ⟨M, isModule_iff.mpr fun x hx u v hu hv ↦
    have hxu : x ≠ u := fun heq ↦ hx (heq ▸ hu); have hxv : x ≠ v := fun heq ↦ hx (heq ▸ hv)
    ⟨iff_of_true (h.2 hxu) (h.2 hxv), iff_of_true (h.2 hxu.symm) (h.2 hxv.symm)⟩,
    hMu, hMnt⟩ hprime

theorem IsParallelQuotient.not_isPrimeQuotient (h : Q.IsParallelQuotient) :
    ¬ Q.IsPrimeQuotient := by
  rintro ⟨hcard, hprime⟩; obtain ⟨M, hMu, hMnt⟩ := exists_ne_univ_nontrivial_of_three_le_card hcard
  exact not_isPrimeDigraph_iff.mpr ⟨M, isModule_iff.mpr fun _ _ _ _ _ _ ↦
    ⟨iff_of_false (@h.2 _ _) (@h.2 _ _), iff_of_false (@h.2 _ _) (@h.2 _ _)⟩, hMu, hMnt⟩ hprime

theorem IsOrderedQuotient.not_isPrimeQuotient (h : Q.IsOrderedQuotient) : ¬ Q.IsPrimeQuotient := by
  rintro ⟨hcard, hprime⟩
  have : Finite W := Nat.finite_of_card_ne_zero (by omega); have : Nonempty W := h.1.to_nonempty
  let _ : Fintype W := Fintype.ofFinite W; let l : LinearOrder W := h.2.1.toLinearOrder ⟨@h.2.2⟩
  let m : W := @Finset.min' W l Finset.univ Finset.univ_nonempty
  have hm : ∀ u : W, u ≠ m → Q.Adj m u ∧ ¬ Q.Adj u m := fun u hne ↦ by
    have hle : @LE.le W l.toLE m u := @Finset.min'_le W l Finset.univ u (Finset.mem_univ u)
    exact ⟨hle.resolve_left hne.symm, h.2.1.isOriented.not_adj_symm (hle.resolve_left hne.symm)⟩
  refine not_isPrimeDigraph_iff.mpr ⟨{m}ᶜ, isModule_iff.mpr fun x hx u v hu hv ↦ ?_,
    fun huniv ↦ (huniv ▸ Set.mem_univ m : m ∈ ({m}ᶜ : Set W)) rfl, ?_⟩ hprime
  · rw [by_contra fun hne : x ≠ m ↦ hx hne]
    exact ⟨iff_of_true (hm u hu).1 (hm v hv).1, iff_of_false (hm u hu).2 (hm v hv).2⟩
  · rw [← Set.one_lt_ncard_iff_nontrivial]
    have hsum := Set.ncard_add_ncard_compl ({m} : Set W); rw [Set.ncard_singleton] at hsum; omega

private lemma isSeriesQuotient_of_iso (φ : Q.Iso Q') (h : Q.IsSeriesQuotient) :
    Q'.IsSeriesQuotient := ⟨φ.toEquiv.nontrivial_congr.mp h.1, fun x y hne ↦ by
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  exact φ.map_rel_iff.mpr (h.2 fun huv ↦ hne (congrArg φ huv))⟩

theorem Iso.isSeriesQuotient_iff (φ : Q.Iso Q') : Q.IsSeriesQuotient ↔ Q'.IsSeriesQuotient :=
  ⟨isSeriesQuotient_of_iso φ, isSeriesQuotient_of_iso φ.symm⟩

private lemma isParallelQuotient_of_iso (φ : Q.Iso Q') (h : Q.IsParallelQuotient) :
    Q'.IsParallelQuotient := ⟨φ.toEquiv.nontrivial_congr.mp h.1, fun x y ↦ by
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  exact mt φ.map_rel_iff.mp (@h.2 u v)⟩

theorem Iso.isParallelQuotient_iff (φ : Q.Iso Q') : Q.IsParallelQuotient ↔ Q'.IsParallelQuotient :=
  ⟨isParallelQuotient_of_iso φ, isParallelQuotient_of_iso φ.symm⟩

private lemma isOrderedQuotient_of_iso (φ : Q.Iso Q') (h : Q.IsOrderedQuotient) :
    Q'.IsOrderedQuotient := ⟨φ.toEquiv.nontrivial_congr.mp h.1, φ.isTournament_iff.mp h.2.1,
  fun x y z hxy hyz ↦ by
    obtain ⟨a, rfl⟩ := φ.surjective x; obtain ⟨b, rfl⟩ := φ.surjective y
    obtain ⟨c, rfl⟩ := φ.surjective z
    exact φ.map_rel_iff.mpr (h.2.2 (φ.map_rel_iff.mp hxy) (φ.map_rel_iff.mp hyz))⟩

theorem Iso.isOrderedQuotient_iff (φ : Q.Iso Q') : Q.IsOrderedQuotient ↔ Q'.IsOrderedQuotient :=
  ⟨isOrderedQuotient_of_iso φ, isOrderedQuotient_of_iso φ.symm⟩

theorem Iso.isPrimeQuotient_iff (φ : Q.Iso Q') : Q.IsPrimeQuotient ↔ Q'.IsPrimeQuotient := by
  rw [Digraph.isPrimeQuotient_iff, Digraph.isPrimeQuotient_iff, Nat.card_congr φ.toEquiv,
    φ.isPrimeDigraph_iff]

theorem IsSeriesQuotient.induce (h : Q.IsSeriesQuotient) {S : Set W} (hS : S.Nontrivial) :
    (Q.induce S).IsSeriesQuotient :=
  ⟨Set.nontrivial_coe_sort.mpr hS, fun _ _ hne ↦ induce_adj.mpr (h.2 (Subtype.coe_ne_coe.mpr hne))⟩

theorem IsParallelQuotient.induce (h : Q.IsParallelQuotient) {S : Set W} (hS : S.Nontrivial) :
    (Q.induce S).IsParallelQuotient :=
  ⟨Set.nontrivial_coe_sort.mpr hS, fun _ _ hadj ↦ h.2 (induce_adj.mp hadj)⟩

theorem IsOrderedQuotient.induce (h : Q.IsOrderedQuotient) {S : Set W} (hS : S.Nontrivial) :
    (Q.induce S).IsOrderedQuotient :=
  ⟨Set.nontrivial_coe_sort.mpr hS, h.2.1.induce S, h.2.2.induce S⟩

private lemma isStrongModule_connectedComponent_inclusive (Q : Digraph W)
    (c : Q.toSimpleGraphInclusive.ConnectedComponent) : Q.IsStrongModule c.supp := by
  refine isStrongModule_iff.mpr ⟨c.nonempty_supp, isModule_iff.mpr fun x hx u v hu hv ↦ ?_,
    fun N hN hov ↦ ?_⟩
  · have hno : ∀ w ∈ c.supp, ¬ Q.Adj x w ∧ ¬ Q.Adj w x := fun w hw ↦
      have hxw : x ≠ w := fun heq ↦ hx (heq ▸ hw)
      ⟨fun h ↦ hx (c.mem_supp_of_adj_mem_supp hw ⟨hxw.symm, .inr h⟩),
        fun h ↦ hx (c.mem_supp_of_adj_mem_supp hw ⟨hxw.symm, .inl h⟩)⟩
    exact ⟨iff_of_false (hno u hu).1 (hno v hv).1, iff_of_false (hno u hu).2 (hno v hv).2⟩
  · rcases modulesOverlap_iff.mp hov with ⟨⟨a, haC, haN⟩, hCA, hNC⟩
    obtain ⟨b, hbC, hbN⟩ := Set.not_subset.mp hCA; obtain ⟨z, hzN, hzC⟩ := Set.not_subset.mp hNC
    obtain ⟨p⟩ : Q.toSimpleGraphInclusive.Reachable a b :=
      SimpleGraph.ConnectedComponent.exact (haC.trans hbC.symm)
    have hwalk : ∀ {x y : W} (q : Q.toSimpleGraphInclusive.Walk x y),
        x ∈ c.supp → x ∈ N → y ∉ N → False := by
      intro x y q; induction q with
      | nil => exact fun _ hxN hyN ↦ hyN hxN
      | @cons x u y hadj q ih =>
        intro hxC hxN hyN; have huC : u ∈ c.supp := c.mem_supp_of_adj_mem_supp hxC hadj
        by_cases huN : u ∈ N
        · exact ih huC huN hyN
        · exact hzC (c.mem_supp_of_adj_mem_supp huC (SimpleGraph.adj_symm _
            ⟨fun heq ↦ huN (heq ▸ hzN), hadj.2.imp
              (fun hxu ↦ (hN.adj_iff_left huN hxN hzN).mp hxu)
              (fun hux ↦ (hN.adj_iff_right huN hxN hzN).mp hux)⟩))
    exact hwalk p haC haN hbN

private lemma isParallelQuotient_of_not_connected_inclusive [Nontrivial W] (hloop : Q.IsLoopless)
    (hstrong : ∀ ⦃S : Set W⦄, Q.IsStrongModule S → S = Set.univ ∨ S.Subsingleton)
    (hnc : ¬ Q.toSimpleGraphInclusive.Connected) : Q.IsParallelQuotient := by
  refine ⟨‹Nontrivial W›, fun u v huv ↦ ?_⟩
  have hne : u ≠ v := hloop.ne_of_adj huv
  let c := Q.toSimpleGraphInclusive.connectedComponentMk u
  have hu : u ∈ c.supp := rfl
  have hv : v ∈ c.supp := c.mem_supp_of_adj_mem_supp hu ⟨hne, .inl huv⟩
  rcases hstrong (isStrongModule_connectedComponent_inclusive Q c) with huniv | hsub
  · exact hnc ⟨fun x y ↦ SimpleGraph.ConnectedComponent.exact
      ((huniv ▸ Set.mem_univ x : x ∈ c.supp).trans (huniv ▸ Set.mem_univ y : y ∈ c.supp).symm)⟩
  · exact hne (hsub hu hv)

private def HasOrderedBlocks (Q : Digraph W) (m : ℕ) : Prop :=
  ∃ f : W → ℕ, (Set.range f).ncard = m ∧ ∀ ⦃u v : W⦄, f u < f v → Q.Adj u v ∧ ¬ Q.Adj v u

private lemma not_reachable_of_forall_compl_not_adj {G : SimpleGraph W} {A : Set W}
    (h : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v) {a c : W} (ha : a ∈ A) (hc : c ∉ A) :
    ¬ G.Reachable a c := by
  rintro ⟨p⟩; induction p with
  | nil => exact hc ha
  | @cons u v _ hadj _ ih => by_cases hv : v ∈ A; exacts [ih hv hc, h u ha v hv hadj]

private lemma mk_hasOrderedBlocks_two {X : Set W} {x₀ y₀ : W} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∉ X)
    (hXY : ∀ x ∈ X, ∀ y ∉ X, Q.Adj x y ∧ ¬ Q.Adj y x) : HasOrderedBlocks Q 2 := by
  classical
  let f : W → ℕ := fun w ↦ if w ∈ X then 0 else 1
  have hrange : Set.range f = {0, 1} := Set.Subset.antisymm
    (by rintro _ ⟨w, rfl⟩; dsimp [f]; split_ifs <;> simp) fun n hn ↦ by
      rcases hn with rfl | rfl; exacts [⟨x₀, by simp [f, hx₀]⟩, ⟨y₀, by simp [f, hy₀]⟩]
  refine ⟨f, by rw [hrange, Set.ncard_pair (by decide)], fun u v hlt ↦ ?_⟩
  dsimp only [f] at hlt; split_ifs at hlt with hu hv; exacts [by omega, hXY u hu v hv, by omega,
    by omega]

private lemma hasOrderedBlocks_two_of_cut (hconn_inc : Q.toSimpleGraphInclusive.Connected)
    (hconn_str : (Q.toSimpleGraphStrict)ᶜ.Connected) {A : Set W} {a₀ c₀ : W} (ha₀ : a₀ ∈ A)
    (hc₀ : c₀ ∉ A)
    (hcut : ∀ a ∈ A, ∀ y ∉ A, (Q.Adj a y ↔ Q.Adj a₀ c₀) ∧ (Q.Adj y a ↔ Q.Adj c₀ a₀)) :
    HasOrderedBlocks Q 2 := by
  have hnot_both : ¬ (Q.Adj a₀ c₀ ∧ Q.Adj c₀ a₀) := fun ⟨hp, hq⟩ ↦
    not_reachable_of_forall_compl_not_adj (G := (Q.toSimpleGraphStrict)ᶜ) (A := A)
      (fun u hu v hv ⟨hne, hns⟩ ↦ hns ⟨hne, (hcut u hu v hv).1.mpr hp, (hcut u hu v hv).2.mpr hq⟩)
      ha₀ hc₀ (hconn_str a₀ c₀)
  have hor : Q.Adj a₀ c₀ ∨ Q.Adj c₀ a₀ := by
    by_contra hnone; push Not at hnone
    exact not_reachable_of_forall_compl_not_adj (G := Q.toSimpleGraphInclusive) (A := A)
      (fun u hu v hv ⟨_, hor'⟩ ↦ hor'.elim (fun h ↦ hnone.1 ((hcut u hu v hv).1.mp h))
        (fun h ↦ hnone.2 ((hcut u hu v hv).2.mp h))) ha₀ hc₀ (hconn_inc a₀ c₀)
  by_cases hp : Q.Adj a₀ c₀
  · have hnq : ¬ Q.Adj c₀ a₀ := fun hq ↦ hnot_both ⟨hp, hq⟩
    exact mk_hasOrderedBlocks_two ha₀ hc₀ fun a ha y hy ↦
      ⟨(hcut a ha y hy).1.mpr hp, (hcut a ha y hy).2.not.mpr hnq⟩
  · have hq : Q.Adj c₀ a₀ := hor.resolve_left hp
    exact mk_hasOrderedBlocks_two (X := Aᶜ) hc₀ (not_not.mpr ha₀) fun y hy a ha ↦
      ⟨(hcut a (not_not.mp ha) y hy).2.mpr hq, (hcut a (not_not.mp ha) y hy).1.not.mpr hp⟩

private lemma split_hasOrderedBlocks [Finite W] {f : W → ℕ}
    (hord : ∀ ⦃u v : W⦄, f u < f v → Q.Adj u v ∧ ¬ Q.Adj v u) {k : ℕ} {V : Set W}
    (hVF : ∀ v ∈ V, f v = k) (hUne : ({w | f w = k} \ V).Nonempty) (hVne : V.Nonempty)
    (hUV : ∀ u ∈ {w | f w = k} \ V, ∀ v ∈ V, Q.Adj u v ∧ ¬ Q.Adj v u) :
    ∃ m', (Set.range f).ncard < m' ∧ HasOrderedBlocks Q m' := by
  classical
  let g : W → ℕ := fun w ↦ 2 * f w + if w ∈ V then 1 else 0
  have hg_ord : ∀ ⦃u v : W⦄, g u < g v → Q.Adj u v ∧ ¬ Q.Adj v u := fun u v hg ↦ by
    by_cases hlt : f u < f v
    · exact hord hlt
    · by_cases huV : u ∈ V <;> by_cases hvV : v ∈ V <;> simp only [g, huV, hvV, ↓reduceIte] at hg
      all_goals try omega
      exact hUV u ⟨show f u = k by have := hVF v hvV; omega, huV⟩ v hvV
  let dbl : ℕ → ℕ := (2 * ·)
  have hdbl_inj : Injective dbl := fun _ _ h ↦ by dsimp [dbl] at h; omega
  have hsub : dbl '' Set.range f ⊆ Set.range g := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    by_cases hwk : f w = k
    · obtain ⟨u₀, hu₀k, hu₀V⟩ := hUne; have hu₀fk : f u₀ = k := hu₀k
      exact ⟨u₀, by simp [g, dbl, hwk, hu₀fk, hu₀V]⟩
    · exact ⟨w, by simp [g, dbl, show w ∉ V from fun hwV ↦ hwk (hVF w hwV)]⟩
  obtain ⟨v₀, hv₀⟩ := hVne
  have hssub : dbl '' Set.range f ⊂ Set.range g := Set.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun heq ↦ by
      have hmem : 2 * k + 1 ∈ dbl '' Set.range f := heq ▸ ⟨v₀, by simp [g, hVF v₀ hv₀, hv₀]⟩
      rcases hmem with ⟨n, -, hn⟩; dsimp [dbl] at hn; omega⟩
  exact ⟨(Set.range g).ncard, (Set.ncard_image_of_injective _ hdbl_inj).symm.trans_lt
    (Set.ncard_lt_ncard hssub (Set.toFinite _)), g, rfl, hg_ord⟩

/-- **Gallai–Ehrenfeucht–Rozenberg Quotient Classification Theorem**: every finite nontrivial
loopless digraph `Q` whose strong modules are trivial (`Set.univ` or subsingletons) is a series
quotient, a parallel quotient, an ordered quotient, or a prime quotient. -/
theorem quotient_classification_of_trivial_strong [Finite W] [Nontrivial W] (hloop : Q.IsLoopless)
    (hstrong : ∀ ⦃S : Set W⦄, Q.IsStrongModule S → S = Set.univ ∨ S.Subsingleton) :
    Q.IsSeriesQuotient ∨ Q.IsParallelQuotient ∨ Q.IsOrderedQuotient ∨ Q.IsPrimeQuotient := by
  by_cases hconn_inc : Q.toSimpleGraphInclusive.Connected
  · by_cases hconn_str : (Q.toSimpleGraphStrict)ᶜ.Connected
    · by_cases hprimeq : Q.IsPrimeQuotient
      · exact .inr (.inr (.inr hprimeq))
      · classical
        have h2 : HasOrderedBlocks Q 2 := by
          by_cases hcard : Nat.card W ≤ 2
          · obtain ⟨u, v, huv_ne⟩ := ‹Nontrivial W›
            have huniv : ({u, v} : Set W) = Set.univ := Set.eq_of_subset_of_ncard_le
              (Set.subset_univ _) (by rw [Set.ncard_pair huv_ne, Set.ncard_univ]; exact hcard)
              Set.univ.toFinite
            refine hasOrderedBlocks_two_of_cut hconn_inc hconn_str (A := {u}) rfl huv_ne.symm
              fun a ha y hy ↦ ?_
            rcases (huniv ▸ Set.mem_univ y : y ∈ ({u, v} : Set W)) with rfl | rfl
            exacts [(hy rfl).elim, by rw [ha]; exact ⟨Iff.rfl, Iff.rfl⟩]
          · push Not at hcard
            obtain ⟨M₀, hM₀⟩ := not_isPrimeDigraph_iff.mp (fun hp ↦ hprimeq ⟨hcard, hp⟩)
            obtain ⟨M, hMmax⟩ :=
              {M | Q.IsModule M ∧ M ≠ Set.univ ∧ M.Nontrivial}.toFinite.exists_maximal ⟨M₀, hM₀⟩
            rcases hMmax.prop with ⟨hMmod, hMuniv, hMnt⟩
            obtain ⟨_, K, hKmod, hov⟩ := isWeakModule_iff_exists_overlap.mp (isWeakModule_iff.mpr
              ⟨hMnt.nonempty, hMmod,
                fun hs ↦ (hstrong hs).elim hMuniv fun hsub ↦ hsub.not_nontrivial hMnt⟩)
            rcases modulesOverlap_iff.mp hov with ⟨hb_ne, hnMK, hnKM⟩
            have hMK_univ : M ∪ K = Set.univ := by_contra fun hne_u ↦ hnKM
              (Set.subset_union_right.trans ((maximal_subset_iff'.mp hMmax).2
                ⟨hMmod.union_of_nonempty_inter hKmod hb_ne, hne_u,
                  hMnt.mono Set.subset_union_left⟩ Set.subset_union_left))
            obtain ⟨a₀, ha₀⟩ := Set.not_subset.mp hnMK; obtain ⟨c₀, hc₀⟩ := Set.not_subset.mp hnKM
            refine hasOrderedBlocks_two_of_cut hconn_inc hconn_str (A := M \ K) ha₀
              (fun h ↦ h.2 hc₀.1) fun a ha y hyA ↦ ?_
            have hyK : y ∈ K := (Set.eq_univ_iff_forall.mp hMK_univ y).elim
              (fun hyM ↦ by_contra fun hyK ↦ hyA ⟨hyM, hyK⟩) id
            exact ⟨(hKmod.adj_iff_right ha.2 hyK hc₀.1).trans
              (hMmod.adj_iff_left hc₀.2 ha.1 ha₀.1),
              (hKmod.adj_iff_left ha.2 hyK hc₀.1).trans (hMmod.adj_iff_right hc₀.2 ha.1 ha₀.1)⟩
        have hbound : ∀ k, HasOrderedBlocks Q k → k ≤ Nat.card W := fun _ ⟨f, hfk, _⟩ ↦ by
          rw [← hfk, ← Set.image_univ, ← Set.ncard_univ]; exact Set.ncard_image_le Set.univ.toFinite
        let m := Nat.findGreatest (HasOrderedBlocks Q) (Nat.card W)
        have hm_ge : 2 ≤ m := Nat.le_findGreatest (hbound 2 h2) h2
        obtain ⟨f, hfm, hord⟩ := Nat.findGreatest_spec (hbound 2 h2) h2
        have hf_inj : Injective f := fun u₁ u₂ hu₁₂ ↦ by
          by_contra hne; let F : Set W := {w | f w = f u₁}
          have hFmod : Q.IsModule F := isModule_iff.mpr fun x hx u v hu hv ↦ by
            dsimp only [F, Set.mem_ofPred_eq] at hx hu hv
            rcases lt_or_gt_of_ne hx with hlt | hgt
            · have hxu := hord (hlt.trans_eq hu.symm); have hxv := hord (hlt.trans_eq hv.symm)
              exact ⟨iff_of_true hxu.1 hxv.1, iff_of_false hxu.2 hxv.2⟩
            · have hxu := hord (hu.trans_lt hgt); have hxv := hord (hv.trans_lt hgt)
              exact ⟨iff_of_false hxu.2 hxv.2, iff_of_true hxu.1 hxv.1⟩
          have hFnt : F.Nontrivial := ⟨u₁, rfl, u₂, hu₁₂.symm, hne⟩
          have hFuniv : F ≠ Set.univ := fun hu ↦ by
            have hle : (Set.range f).ncard ≤ ({f u₁} : Set ℕ).ncard := Set.ncard_le_ncard
              (by rintro _ ⟨w, rfl⟩; exact Set.eq_univ_iff_forall.mp hu w) (Set.toFinite _)
            rw [hfm, Set.ncard_singleton] at hle; omega
          obtain ⟨_, L, hLmod, hovL⟩ := isWeakModule_iff_exists_overlap.mp (isWeakModule_iff.mpr
            ⟨⟨u₁, rfl⟩, hFmod, fun hs ↦ (hstrong hs).elim hFuniv fun hs' ↦ hs'.not_nontrivial hFnt⟩)
          rcases modulesOverlap_iff.mp hovL with ⟨⟨w₀, hw₀F, hw₀L⟩, hnFL, hnLF⟩
          obtain ⟨w₁, hw₁F, hw₁L⟩ := Set.not_subset.mp hnFL; obtain ⟨z, hzL, hzF⟩ :=
            Set.not_subset.mp hnLF
          have hex : ∃ m', (Set.range f).ncard < m' ∧ HasOrderedBlocks Q m' := by
            rcases lt_or_gt_of_ne (hzF : f z ≠ f u₁) with hlt | hgt
            · refine split_hasOrderedBlocks hord (V := F \ L) (fun _ hv ↦ hv.1)
                ⟨w₀, hw₀F, fun hwV ↦ hwV.2 hw₀L⟩ ⟨w₁, hw₁F, hw₁L⟩ fun u ⟨huF, huV⟩ v ⟨hvF, hvL⟩ ↦ ?_
              have huL : u ∈ L := by_contra fun huL ↦ huV ⟨huF, huL⟩
              have hzv := hord (hlt.trans_eq hvF.symm)
              exact ⟨(hLmod.adj_iff_left hvL huL hzL).mpr hzv.1,
                (hLmod.adj_iff_right hvL huL hzL).not.mpr hzv.2⟩
            · refine split_hasOrderedBlocks hord (V := F ∩ L) (fun _ hv ↦ hv.1)
                ⟨w₁, hw₁F, fun hwV ↦ hw₁L hwV.2⟩ ⟨w₀, hw₀F, hw₀L⟩ fun u ⟨huF, huV⟩ v ⟨hvF, hvL⟩ ↦ ?_
              have huL : u ∉ L := fun huL ↦ huV ⟨huF, huL⟩
              have huz := hord (huF.trans_lt hgt)
              exact ⟨(hLmod.adj_iff_right huL hvL hzL).mpr huz.1,
                (hLmod.adj_iff_left huL hvL hzL).not.mpr huz.2⟩
          obtain ⟨m', hm', hhm'⟩ := hex; rw [hfm] at hm'
          exact Nat.findGreatest_is_greatest hm' (hbound m' hhm') hhm'
        have hadj_iff : ∀ u v : W, Q.Adj u v ↔ f u < f v := fun u v ↦ by
          rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
          · exact iff_of_true (hord hlt).1 hlt
          · rw [hf_inj heq]; exact iff_of_false (hloop v) (lt_irrefl _)
          · exact iff_of_false (hord hgt).2 (asymm hgt)
        refine .inr (.inr (.inl ⟨‹Nontrivial W›, isTournament_iff_isLoopless_and_forall_ne.mpr
          ⟨hloop, fun u v hne ↦ ?_⟩, isTransitive_iff.mpr fun a b c hab hbc ↦ ?_⟩))
        · rw [hadj_iff, hadj_iff]
          exact ⟨asymm, fun hn ↦ (lt_or_gt_of_ne (hf_inj.ne hne)).resolve_right hn⟩
        · rw [hadj_iff] at hab hbc ⊢; exact lt_trans hab hbc
    · have heq_inc : (Qᶜ.loopless).toSimpleGraphInclusive = (Q.toSimpleGraphStrict)ᶜ := by
        rw [toSimpleGraphInclusive_loopless]; ext u v
        simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.compl_adj,
          SimpleGraph.compl_adj, toSimpleGraphStrict]
        by_cases hne : u = v <;> [simp [hne]; tauto]
      have hpar := isParallelQuotient_of_not_connected_inclusive (isLoopless_loopless Qᶜ)
        (fun S hS ↦ hstrong (by simpa using hS)) (heq_inc.symm ▸ hconn_str)
      exact .inl ⟨‹Nontrivial W›, fun u v hne ↦
        by_contra fun hn ↦ hpar.2 (u := u) (v := v) ⟨hn, hne⟩⟩
  · exact .inr (.inl (isParallelQuotient_of_not_connected_inclusive hloop hstrong hconn_inc))

/-- **Directed Modular Decomposition Child-Quotient Classification**: for any nontrivial strong
module `N` of a finite digraph `D`, its child quotient `D.childQuotient N` is a series quotient, a
parallel quotient, an ordered quotient, or a prime quotient. -/
theorem childQuotient_classification [Finite V] {D : Digraph V} {N : Set V}
    (hN : D.IsStrongModule N) (hnt : N.Nontrivial) :
    (D.childQuotient N).IsSeriesQuotient ∨ (D.childQuotient N).IsParallelQuotient ∨
      (D.childQuotient N).IsOrderedQuotient ∨ (D.childQuotient N).IsPrimeQuotient := by
  have : Nontrivial (D.ChildModule N) := nontrivial_childModule hnt
  exact quotient_classification_of_trivial_strong (D.isLoopless_childQuotient N) fun S hS ↦
    ((isStrongModule_childQuotient_iff hN hnt).mp hS).imp_right
      fun ⟨c, hc⟩ ↦ hc ▸ Set.subsingleton_singleton

/-- **Gallai Undirected Specialization**: for any nontrivial strong module `N` of a finite
*symmetric* digraph `D`, `D.childQuotient N` is series, parallel, or prime (never ordered). -/
theorem childQuotient_classification_of_isSymmetric [Finite V] {D : Digraph V} {N : Set V}
    (hsymm : D.IsSymmetric) (hN : D.IsStrongModule N) (hnt : N.Nontrivial) :
    (D.childQuotient N).IsSeriesQuotient ∨ (D.childQuotient N).IsParallelQuotient ∨
      (D.childQuotient N).IsPrimeQuotient := by
  rcases childQuotient_classification hN hnt with hs | hp | ho | hpr
  exacts [.inl hs, .inr (.inl hp),
    (not_isOrderedQuotient_of_isSymmetric (hsymm.childQuotient N) ho).elim, .inr (.inr hpr)]

end QuotientClassification

/-! ### 4. Concrete Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- In the transitive `3`-tournament `0 → 1 → 2` (`0 → 2`) on `Fin 3`, `{0, 1}` is a weak module
whose strong closure is `Set.univ`, and `D.childQuotient Set.univ` is an ordered quotient. -/
theorem exists_fin_three_strongClosure_and_isOrderedQuotient :
    ∃ D : Digraph (Fin 3), D.IsWeakModule {0, 1} ∧
      D.strongClosure {0, 1} = Set.univ ∧ (D.childQuotient Set.univ).IsOrderedQuotient := by
  let D : Digraph (Fin 3) := ⟨(· < ·)⟩
  have h01 : D.IsModule {0, 1} := isModule_iff.mpr fun x hx u v hu hv ↦ by
    have hx2 : x = 2 := by fin_cases x <;> simp_all
    subst hx2; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  have h12 : D.IsModule {1, 2} := isModule_iff.mpr fun x hx u v hu hv ↦ by
    have hx0 : x = 0 := by fin_cases x <;> simp_all
    subst hx0; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  have hov : ModulesOverlap ({0, 1} : Set (Fin 3)) {1, 2} := modulesOverlap_iff.mpr
    ⟨⟨1, by simp, by simp⟩, fun h ↦ by have := h (.inl rfl); simp at this,
      fun h ↦ by have := h (.inr rfl); simp at this⟩
  have hweak : D.IsWeakModule {0, 1} := isWeakModule_iff_exists_overlap.mpr ⟨h01, {1, 2}, h12, hov⟩
  have hsc : D.strongClosure {0, 1} = Set.univ := by
    obtain ⟨w, hwS, hw01⟩ := Set.exists_of_ssubset hweak.ssubset_strongClosure
    have hw2 : w = 2 := by fin_cases w <;> simp_all
    subst hw2; refine Set.eq_univ_of_forall fun x ↦ ?_
    fin_cases x <;> [exact subset_strongClosure (.inl rfl);
      exact subset_strongClosure (.inr rfl); exact hwS]
  have hntU : (Set.univ : Set (Fin 3)).Nontrivial := ⟨0, trivial, 1, trivial, by decide⟩
  rcases childQuotient_classification D.isStrongModule_univ hntU with hs | hp | ho | hpr
  · obtain ⟨c₁, c₂, hne⟩ := hs.1; obtain ⟨u, hu⟩ := c₁.property.nonempty; obtain ⟨v, hv⟩ :=
      c₂.property.nonempty
    exact (lt_asymm ((childQuotient_adj_iff_forall hne).mp (hs.2 hne) u hu v hv)
      ((childQuotient_adj_iff_forall hne.symm).mp (hs.2 hne.symm) v hv u hu)).elim
  · obtain ⟨C₀, ⟨hC₀, h0C⟩, -⟩ := existsUnique_isChildModule_mem (D := D) hntU (Set.mem_univ 0)
    obtain ⟨C₂, ⟨hC₂, h2C⟩, -⟩ := existsUnique_isChildModule_mem (D := D) hntU (Set.mem_univ 2)
    have hne : (⟨C₀, hC₀⟩ : D.ChildModule Set.univ) ≠ ⟨C₂, hC₂⟩ := fun heq ↦ by
      rcases disjoint_or_subset_of_isChildModule_strongClosure hweak (hsc.symm ▸ hC₀) with hd | hs'
      · exact Set.disjoint_left.mp hd h0C (.inl rfl)
      · cases heq; have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hs' h2C; simp at this
    exact (hp.2 (childQuotient_adj_iff_exists.mpr ⟨hne, 0, h0C, 2, h2C, by decide⟩)).elim
  · exact ⟨D, hweak, hsc, ho⟩
  · obtain ⟨hm, hne_u, hnt_m⟩ := isModule_childQuotient_strongClosure hweak
    rw [hsc] at hm hne_u hnt_m; exact (not_isPrimeDigraph_iff.mpr ⟨_, hm, hne_u, hnt_m⟩ hpr.2).elim

/-- The directed `4`-path `0 → 1 → 2 → 3` on `Fin 4` is a prime quotient on `4` vertices. -/
theorem exists_fin_four_isPrimeQuotient :
    ∃ Q : Digraph (Fin 4), Q.IsLoopless ∧ Q.IsOriented ∧ Q.IsPrimeQuotient := by
  let Q : Digraph (Fin 4) := ⟨fun u v ↦ v.val = u.val + 1⟩
  have hdec : ∀ b0 b1 b2 b3 : Bool, let m : Fin 4 → Bool := ![b0, b1, b2, b3]
      (∀ x u v : Fin 4, m x = false → m u = true → m v = true →
        (Q.Adj x u ↔ Q.Adj x v) ∧ (Q.Adj u x ↔ Q.Adj v x)) →
      (∀ x : Fin 4, m x = true) ∨ (∀ u v : Fin 4, m u = true → m v = true → u = v) := by decide
  refine ⟨Q, fun u h ↦ by fin_cases u <;> revert h <;> decide,
    fun u v huv hvu ↦ by fin_cases u <;> fin_cases v <;> revert huv hvu <;> decide,
    by simp, isPrimeDigraph_iff.mpr fun M hM ↦ ?_⟩
  classical
  have hm : ∀ x : Fin 4, (![decide (0 ∈ M), decide (1 ∈ M), decide (2 ∈ M), decide (3 ∈ M)] x =
      true) ↔ x ∈ M := fun x ↦ by fin_cases x <;> simp
  have hm0 : ∀ x : Fin 4, (![decide (0 ∈ M), decide (1 ∈ M), decide (2 ∈ M), decide (3 ∈ M)] x =
      false) ↔ x ∉ M := fun x ↦ by fin_cases x <;> simp
  rcases hdec (decide (0 ∈ M)) (decide (1 ∈ M)) (decide (2 ∈ M)) (decide (3 ∈ M))
    (fun x u v hx hu hv ↦ isModule_iff.mp hM ((hm0 x).mp hx) ((hm u).mp hu) ((hm v).mp hv)) with
    hall | hsub
  exacts [.inl (Set.eq_univ_of_forall fun x ↦ (hm x).mp (hall x)),
    .inr fun u hu v hv ↦ hsub u v ((hm u).mpr hu) ((hm v).mpr hv)]

end Witnesses

end Digraph
