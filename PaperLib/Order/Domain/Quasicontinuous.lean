module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Topology.DomainTopology.Rudin
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Quasicontinuous and Meet-Continuous Posets and Rudin's Lemma

This module develops the finite-subset way-below relation `Order.SetWayBelow` ($F \ll G$), the
order-theoretic Rudin lemma (`Order.exists_directedOn_inter_of_filtered_finite`), quasicontinuous
preorders (`Order.IsQuasicontinuous`), the Scott-openness of `{z | SetWayBelow F {z}}` on
quasicontinuous preorders (`Topology.IsScott.isOpen_setOf_setWayBelow`), meet-continuous preorders
(`Order.IsMeetContinuous`) with their meet-semilattice distributive characterization
(`Order.isMeetContinuous_iff_isLUB_inf`), and the Gierz--Lawson theorem proving that every
meet-continuous quasicontinuous dcpo is a continuous dcpo
(`Order.isContinuousPreorder_of_isQuasicontinuous_of_isMeetContinuous`), together with
`[Nontrivial]` separating witnesses.

## Main declarations

- `Order.SetWayBelow`: finite/subset way-below relation `F ≪ G` asserting that every nonempty
  directed subset admitting a least upper bound above some element of `G` meets `↑F`, with `_def`,
  `_iff`, monotonicity, singleton reduction to `Order.WayBelow`, finite-subset union/interpolation,
  and Scott-interior sufficiency.
- `Order.exists_directedOn_inter_of_filtered_finite`: **Order-Theoretic Rudin Lemma** — for any
  filtered family `ℱ` of nonempty finite subsets (under upward-closure inclusion) and any lower set
  `C` meeting every `↑F`, there exists a nonempty directed subset `D ⊆ C ∩ ⋃₀ ℱ` meeting every
  `↑F` for `F ∈ ℱ`.
- `Order.IsQuasicontinuous`, `Order.isQuasicontinuous_iff`: quasicontinuous preorders and their
  interpolation theorem `Order.IsQuasicontinuous.exists_between`.
- `Topology.IsScott.isOpen_setOf_setWayBelow`,
  `Topology.IsScott.isTopologicalBasis_setOf_setWayBelow`: Scott-openness of `{z | SetWayBelow F
  {z}}` and the Scott-topology basis of upper closures of finite sets `↑F ≪ {x}` on quasicontinuous
  preorders.
- `Order.IsMeetContinuous`, `Order.isMeetContinuous_iff`,
  `Order.isMeetContinuous_iff_isLUB_inf`: meet-continuous preorders and the distributive
  equivalence `x ⊓ ⨆ D = ⨆ d ∈ D, x ⊓ d` on meet-semilattice dcpos.
- `Order.isContinuousPreorder_of_isQuasicontinuous_of_isMeetContinuous`,
  `Order.isContinuousPreorder_iff_isQuasicontinuous_of_isMeetContinuous`: a meet-continuous dcpo is
  continuous if and only if it is quasicontinuous.
- `Nat.instIsQuasicontinuous`, `Nat.instIsMeetContinuous`, `Order.DoubleChainDcpo`: `[Nontrivial]`
  positive witness (`ℕ`) and negative witness (the double-chain dcpo `Order.DoubleChainDcpo` which
  is quasicontinuous and locally finitary compact in its Scott topology, yet fails both
  meet-continuity and continuity).

## References

* Z. Lyu, X. Xie, H. Kou, *A Note on the Category of c-spaces*, arXiv:2211.12734 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Topology

namespace Order

section SetWayBelow

variable {P : Type*} [Preorder P]

/-- For subsets `F, G ⊆ P` of a preorder `P`, `F` is *way below* `G` (`SetWayBelow F G`, written
$F \ll G$) if every nonempty directed subset `D ⊆ P` with a least upper bound `u` satisfying
`g ≤ u` for some `g ∈ G` meets the upward closure `↑F`. -/
def SetWayBelow (F G : Set P) : Prop :=
  ∀ ⦃D : Set P⦄ (u : P), D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u →
    (∃ g ∈ G, g ≤ u) → ∃ d ∈ D, d ∈ (upperClosure F : Set P)

/-- Unfolding equation for `Order.SetWayBelow`. -/
theorem setWayBelow_def (F G : Set P) :
    SetWayBelow F G =
      (∀ ⦃D : Set P⦄ (u : P), D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u →
        (∃ g ∈ G, g ≤ u) → ∃ d ∈ D, d ∈ (upperClosure F : Set P)) :=
  rfl

/-- Characterization of `Order.SetWayBelow`. -/
@[grind =]
theorem setWayBelow_iff {F G : Set P} :
    SetWayBelow F G ↔
      ∀ ⦃D : Set P⦄ (u : P), D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u →
        (∃ g ∈ G, g ≤ u) → ∃ d ∈ D, d ∈ (upperClosure F : Set P) :=
  Iff.rfl

/-- For singletons `{x}` and `{y}`, `SetWayBelow {x} {y}` coincides with `WayBelow x y`. -/
@[simp, grind =]
theorem setWayBelow_singleton_iff {x y : P} :
    SetWayBelow ({x} : Set P) {y} ↔ WayBelow x y := by
  simp only [setWayBelow_iff, wayBelow_iff, mem_singleton_iff, exists_eq_left,
    upperClosure_singleton, UpperSet.coe_Ici, mem_Ici]

/-- `SetWayBelow` is antitone in upward closure on the left and antitone in upward closure on the
right (`↑F ⊆ ↑F'` and `G' ⊆ ↑G` with `SetWayBelow F' G` implies `SetWayBelow F G'`). -/
theorem SetWayBelow.mono {F' F G G' : Set P} (hF : (upperClosure F' : Set P) ⊆ upperClosure F)
    (h : SetWayBelow F' G) (hG : G' ⊆ (upperClosure G : Set P)) :
    SetWayBelow F G' := by
  intro D u hDne hDdir hDlub ⟨g', hg'G', hg'u⟩
  obtain ⟨g, hgG, hgg'⟩ := mem_upperClosure.mp (hG hg'G')
  obtain ⟨d, hdD, hdF'⟩ := h u hDne hDdir hDlub ⟨g, hgG, hgg'.trans hg'u⟩
  exact ⟨d, hdD, hF hdF'⟩

/-- If `F' ⊆ F`, `SetWayBelow F' G`, and `G' ⊆ G`, then `SetWayBelow F G'`. -/
theorem SetWayBelow.mono_subset {F' F G G' : Set P} (hF : F' ⊆ F) (h : SetWayBelow F' G)
    (hG : G' ⊆ G) : SetWayBelow F G' :=
  h.mono (upperClosure_anti hF) (hG.trans subset_upperClosure)

/-- `SetWayBelow F G` entails `G ⊆ ↑F`. -/
theorem SetWayBelow.subset_upperClosure {F G : Set P} (h : SetWayBelow F G) :
    G ⊆ (upperClosure F : Set P) := by
  intro g hg
  obtain ⟨d, hd, hdF⟩ :=
    h g (singleton_nonempty g) (directedOn_singleton g) isLUB_singleton ⟨g, hg, le_rfl⟩
  rwa [mem_singleton_iff.mp hd] at hdF

/-- `SetWayBelow` is preserved by finite unions on the right. -/
theorem SetWayBelow.union_right {F G₁ G₂ : Set P} (h₁ : SetWayBelow F G₁)
    (h₂ : SetWayBelow F G₂) : SetWayBelow F (G₁ ∪ G₂) := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rcases hg with hg₁ | hg₂
  · exact h₁ u hDne hDdir hDlub ⟨g, hg₁, hgu⟩
  · exact h₂ u hDne hDdir hDlub ⟨g, hg₂, hgu⟩

/-- An empty set `∅` satisfies `SetWayBelow F ∅` vacuously. -/
@[simp]
theorem setWayBelow_empty_right (F : Set P) : SetWayBelow F ∅ :=
  fun _ _ _ _ _ ⟨_, hg, _⟩ ↦ hg.elim

/-- If every member `g ∈ G` satisfies `SetWayBelow F {g}`, then `SetWayBelow F G`. -/
theorem setWayBelow_of_forall_singleton {F G : Set P} (h : ∀ g ∈ G, SetWayBelow F {g}) :
    SetWayBelow F G := by
  intro D u hDne hDdir hDlub ⟨g, hgG, hgu⟩
  exact h g hgG u hDne hDdir hDlub ⟨g, mem_singleton g, hgu⟩

/-- Conversely, `SetWayBelow F G` implies `SetWayBelow F {g}` for every `g ∈ G`. -/
theorem SetWayBelow.singleton_of_mem {F G : Set P} (h : SetWayBelow F G) {g : P} (hg : g ∈ G) :
    SetWayBelow F {g} :=
  h.mono Subset.rfl ((singleton_subset_iff.mpr hg).trans _root_.subset_upperClosure)

/-- Characterization of `SetWayBelow F G` via singleton targets. -/
theorem setWayBelow_iff_forall_singleton {F G : Set P} :
    SetWayBelow F G ↔ ∀ g ∈ G, SetWayBelow F {g} :=
  ⟨fun h _ hg ↦ h.singleton_of_mem hg, setWayBelow_of_forall_singleton⟩

/-- If `x` lies in the Scott interior of `↑F`, then `SetWayBelow F {x}`. -/
theorem SetWayBelow.of_mem_interior_scott {F : Set P} {x : P}
    (hx : x ∈ @interior P (Topology.scott P univ) (upperClosure F : Set P)) :
    SetWayBelow F {x} := by
  let : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg
  subst hg
  have hopen : IsOpen (@interior P (Topology.scott P univ) (upperClosure F : Set P)) :=
    isOpen_interior
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)] at hopen
  have hu_int : u ∈ @interior P (Topology.scott P univ) (upperClosure F : Set P) :=
    hopen.1 hgu hx
  obtain ⟨d, hdD, hd_int⟩ :=
    (dirSupInaccOn_univ.mp hopen.2) hDne hDdir hDlub hu_int
  exact ⟨d, hdD, interior_subset hd_int⟩

/-- More generally, if every `g ∈ G` lies in the Scott interior of `↑F`, then `SetWayBelow F G`. -/
theorem SetWayBelow.of_subset_interior_scott {F G : Set P}
    (hG : G ⊆ @interior P (Topology.scott P univ) (upperClosure F : Set P)) :
    SetWayBelow F G :=
  setWayBelow_of_forall_singleton fun _ hg ↦ SetWayBelow.of_mem_interior_scott (hG hg)

/-- `SetWayBelow` is transitive. -/
theorem SetWayBelow.trans {F G H : Set P} (hFG : SetWayBelow F G) (hGH : SetWayBelow G H) :
    SetWayBelow F H := by
  intro D u hDne hDdir hDlub ⟨h, hhH, hhu⟩
  obtain ⟨d, hdD, hdG⟩ := hGH u hDne hDdir hDlub ⟨h, hhH, hhu⟩
  obtain ⟨g, hgG, hgd⟩ := mem_upperClosure.mp hdG
  exact hFG u hDne hDdir hDlub ⟨g, hgG, hgd.trans (hDlub.1 hdD)⟩

end SetWayBelow

section OrderRudin

variable {P : Type*} [Preorder P]

private lemma isDirectedOn_of_isIrreducible_withUpperSet {Q : Type*} [Preorder Q]
    {A : Set (Topology.WithUpperSet Q)} (hA : IsIrreducible A) :
    DirectedOn (· ≤ ·) (Topology.WithUpperSet.ofUpperSet '' A) := by
  rintro _ ⟨x', hx'A, rfl⟩ _ ⟨y', hy'A, rfl⟩
  have hUx : IsOpen (Topology.WithUpperSet.ofUpperSet ⁻¹'
      (Ici (Topology.WithUpperSet.ofUpperSet x'))) :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
  have hUy : IsOpen (Topology.WithUpperSet.ofUpperSet ⁻¹'
      (Ici (Topology.WithUpperSet.ofUpperSet y'))) :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
  obtain ⟨z', hz'A, hzx, hzy⟩ := hA.isPreirreducible _ _ hUx hUy
    ⟨x', hx'A, le_rfl⟩ ⟨y', hy'A, le_rfl⟩
  exact ⟨Topology.WithUpperSet.ofUpperSet z', ⟨z', hz'A, rfl⟩, hzx, hzy⟩

/-- **Order-Theoretic Rudin Lemma (with lower-set hitting constraint)**: let `ℱ` be a nonempty
family of nonempty finite subsets of a preorder `P` that is filtered with respect to upward closures
(`∀ F₁ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ, F₃ ⊆ ↑F₁ ∩ ↑F₂`), and let `C ⊆ P` be a lower set meeting `↑F` for
every `F ∈ ℱ`. Then there exists a nonempty directed subset `D ⊆ C ∩ ⋃₀ ℱ` such that
`(D ∩ ↑F).Nonempty` for every `F ∈ ℱ`. -/
theorem exists_directedOn_inter_of_filtered_finite {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty)
    (hℱfin : ∀ F ∈ ℱ, F.Finite)
    (hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    {C : Set P} (hClow : IsLowerSet C)
    (hChit : ∀ F ∈ ℱ, (C ∩ (upperClosure F : Set P)).Nonempty) :
    ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ D ⊆ C ∩ ⋃₀ ℱ ∧
      ∀ F ∈ ℱ, (D ∩ (upperClosure F : Set P)).Nonempty := by
  classical
  let M := (⋃₀ ℱ : Set P)
  let toM : M → Topology.WithUpperSet M := Topology.WithUpperSet.toUpperSet
  let ofM : Topology.WithUpperSet M → M := Topology.WithUpperSet.ofUpperSet
  let φ : Set P → Set (Topology.WithUpperSet M) :=
    fun F ↦ toM '' (Subtype.val ⁻¹' (upperClosure F : Set P))
  have hφ_comp : ∀ F ∈ ℱ, IsCompact (φ F) := by
    intro F hF
    let Fsub : Set (Topology.WithUpperSet M) :=
      {x : Topology.WithUpperSet M | (ofM x).val ∈ F}
    have hFsub_fin : Fsub.Finite := by
      have hinj : Function.Injective (fun x : Topology.WithUpperSet M ↦ (ofM x).val) :=
        Subtype.val_injective.comp Topology.WithUpperSet.ofUpperSet.injective
      exact (hℱfin F hF).preimage hinj.injOn
    have hker : nhdsKer Fsub = φ F := by
      ext x
      rw [mem_nhdsKer_iff_specializes]
      simp only [Topology.IsUpperSet.specializes_iff_le, Fsub, φ, mem_ofPred_eq,
        mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hyF, hxy⟩
        have hle : (ofM y).val ≤ (ofM x).val := hxy
        exact ⟨ofM x, mem_upperClosure.mpr ⟨(ofM y).val, hyF, hle⟩,
          Topology.WithUpperSet.toUpperSet_ofUpperSet x⟩
      · rintro ⟨y, hyF, rfl⟩
        obtain ⟨a, haF, hay⟩ := mem_upperClosure.mp hyF
        refine ⟨toM ⟨a, mem_sUnion_of_mem haF hF⟩, haF, ?_⟩
        exact hay
    rw [← hker]
    exact hFsub_fin.isCompact.nhdsKer
  let 𝒦 : Set (Set (Topology.WithUpperSet M)) := φ '' ℱ
  have h𝒦_filt : TopologicalSpace.IsFilteredFamily 𝒦 := by
    refine ⟨hℱne.image φ, ?_⟩
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    obtain ⟨F₃, hF₃, hsub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
    refine ⟨φ F₃, ⟨F₃, hF₃, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx₃, rfl⟩
      obtain ⟨y, hy₃, hyx⟩ := mem_upperClosure.mp hx₃
      have h12 := hsub hy₃
      obtain ⟨a, ha₁, hay⟩ := mem_upperClosure.mp h12.1
      exact ⟨x, mem_upperClosure.mpr ⟨a, ha₁, hay.trans hyx⟩, rfl⟩
    · rintro _ ⟨x, hx₃, rfl⟩
      obtain ⟨y, hy₃, hyx⟩ := mem_upperClosure.mp hx₃
      have h12 := hsub hy₃
      obtain ⟨b, hb₂, hby⟩ := mem_upperClosure.mp h12.2
      exact ⟨x, mem_upperClosure.mpr ⟨b, hb₂, hby.trans hyx⟩, rfl⟩
  let C₀ : Set (Topology.WithUpperSet M) := toM '' (Subtype.val ⁻¹' C)
  have hC₀_hit : C₀ ∈ TopologicalSpace.hitCloseds 𝒦 := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, Topology.IsUpperSet.isOpen_iff_isUpperSet]
      intro x y hxy hx hy
      apply hx
      obtain ⟨z, hzC, hzx⟩ := hy
      have hz_eq : z = ofM y := congrArg ofM hzx
      have hxy' : (ofM x).val ≤ (ofM y).val := hxy
      exact ⟨ofM x, hClow hxy' (hz_eq ▸ hzC), Topology.WithUpperSet.toUpperSet_ofUpperSet x⟩
    · rintro _ ⟨F, hF, rfl⟩
      obtain ⟨c, hcC, hcF⟩ := hChit F hF
      obtain ⟨a, haF, hac⟩ := mem_upperClosure.mp hcF
      have haM : a ∈ M := mem_sUnion_of_mem haF hF
      refine ⟨toM ⟨a, haM⟩, ⟨⟨a, haM⟩, hClow hac hcC, rfl⟩,
        ⟨⟨a, haM⟩, _root_.subset_upperClosure haF, rfl⟩⟩
  obtain ⟨A, hAmin, hAC₀⟩ :=
    TopologicalSpace.exists_minimalHitCloseds_subset
      (hK := fun K (hK : K ∈ 𝒦) ↦ by rcases hK with ⟨F, hF, rfl⟩; exact hφ_comp F hF) hC₀_hit
  have hAirr : IsIrreducible A :=
    TopologicalSpace.isIrreducible_of_mem_minimalHitCloseds h𝒦_filt hAmin
  have hAdir : DirectedOn (· ≤ ·) (Subtype.val '' (ofM '' A)) := by
    have hdirM := isDirectedOn_of_isIrreducible_withUpperSet hAirr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := hdirM x hx y hy
    exact ⟨z.val, ⟨z, hz, rfl⟩, hxz, hyz⟩
  refine ⟨Subtype.val '' (ofM '' A), (hAirr.nonempty.image ofM).image Subtype.val, hAdir,
    ?_, ?_⟩
  · rintro _ ⟨x, ⟨x', hx'A, rfl⟩, rfl⟩
    obtain ⟨y, hyC, hyx'⟩ := hAC₀ hx'A
    have hy_eq : y = ofM x' := by
      have := congrArg ofM hyx'
      simpa [toM, ofM] using this
    exact ⟨hy_eq ▸ hyC, x'.property⟩
  · intro F hF
    obtain ⟨y, hyA, hyφ⟩ := hAmin.prop.2 (φ F) ⟨F, hF, rfl⟩
    obtain ⟨x, hxF, rfl⟩ := hyφ
    exact ⟨x.val, ⟨x, ⟨toM x, hyA, rfl⟩, rfl⟩, hxF⟩

/-- **Order-Theoretic Rudin Lemma**: for any nonempty family `ℱ` of nonempty finite subsets of a
preorder `P` that is filtered with respect to upward closures, there exists a nonempty directed
subset `D ⊆ ⋃₀ ℱ` meeting `↑F` for every `F ∈ ℱ`. -/
theorem exists_directedOn_of_filtered_finite {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty)
    (hℱfin : ∀ F ∈ ℱ, F.Finite)
    (hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    (hFne : ∀ F ∈ ℱ, F.Nonempty) :
    ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ D ⊆ ⋃₀ ℱ ∧
      ∀ F ∈ ℱ, (D ∩ (upperClosure F : Set P)).Nonempty := by
  obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
    exists_directedOn_inter_of_filtered_finite hℱne hℱfin hℱfilt isLowerSet_univ fun F hF ↦
      let ⟨a, ha⟩ := hFne F hF
      ⟨a, trivial, subset_upperClosure ha⟩
  exact ⟨D, hDne, hDdir, hDsub.trans inter_subset_right, hDhit⟩

end OrderRudin

section Quasicontinuous

/-- A preorder `P` is *quasicontinuous* if for every `x : P` there exists a nonempty family `ℱ` of
nonempty finite subsets way below `{x}` that is filtered with respect to upward closures and whose
upward closures intersect to `↑x`. -/
class IsQuasicontinuous (P : Type*) [Preorder P] : Prop where
  /-- Every element `x : P` is approximated by a filtered family of finite sets way below `{x}`. -/
  exists_filtered_finite : ∀ x : P, ∃ ℱ : Set (Set P),
    ℱ.Nonempty ∧
    (∀ F ∈ ℱ, F.Nonempty ∧ F.Finite ∧ SetWayBelow F {x}) ∧
    (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
    (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ Ici x

/-- Unfolding characterization of `Order.IsQuasicontinuous`. -/
@[simp, grind =]
theorem isQuasicontinuous_iff {P : Type*} [Preorder P] :
    IsQuasicontinuous P ↔
      ∀ x : P, ∃ ℱ : Set (Set P),
        ℱ.Nonempty ∧
        (∀ F ∈ ℱ, F.Nonempty ∧ F.Finite ∧ SetWayBelow F {x}) ∧
        (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
          F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
        (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ Ici x :=
  ⟨fun h ↦ h.exists_filtered_finite, fun h ↦ ⟨h⟩⟩

/-- Every continuous preorder is quasicontinuous. -/
instance IsQuasicontinuous.of_isContinuousPreorder {P : Type*} [Preorder P]
    [IsContinuousPreorder P] : IsQuasicontinuous P where
  exists_filtered_finite x := by
    let ℱ : Set (Set P) := (fun y : P ↦ ({y} : Set P)) '' {y : P | WayBelow y x}
    refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
    · obtain ⟨y, hy⟩ := IsContinuousPreorder.nonempty_wayBelow x
      exact ⟨{y}, y, hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨singleton_nonempty y, finite_singleton y, setWayBelow_singleton_iff.mpr hy⟩
    · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
      obtain ⟨y₃, hy₃, h₁₃, h₂₃⟩ := IsContinuousPreorder.directedOn_wayBelow x y₁ hy₁ y₂ hy₂
      refine ⟨{y₃}, ⟨y₃, hy₃, rfl⟩, ?_⟩
      simp only [singleton_subset_iff, mem_inter_iff, upperClosure_singleton, UpperSet.coe_Ici,
        mem_Ici]
      exact ⟨h₁₃, h₂₃⟩
    · intro z hz
      simp only [mem_iInter, upperClosure_singleton, UpperSet.coe_Ici, mem_Ici, ℱ,
        forall_mem_image] at hz
      exact (IsContinuousPreorder.isLUB_wayBelow x).2 fun y hy ↦ hz (mem_ofPred_eq.mpr hy)

section QuasicontinuousProps

variable {P : Type*} [Preorder P] [IsQuasicontinuous P]

/-- If `¬ x ≤ y` in a quasicontinuous preorder, there exists a nonempty finite subset `F` with
`SetWayBelow F {x}` and `y ∉ ↑F`. -/
theorem IsQuasicontinuous.exists_finite_setWayBelow_notMem {x y : P} (hxy : ¬ x ≤ y) :
    ∃ F : Set P, F.Nonempty ∧ F.Finite ∧ SetWayBelow F {x} ∧ y ∉ (upperClosure F : Set P) := by
  obtain ⟨ℱ, _, hℱprop, _, hℱinter⟩ := IsQuasicontinuous.exists_filtered_finite x
  by_contra! hnot
  have hy_inter : y ∈ ⋂ F ∈ ℱ, (upperClosure F : Set P) := by
    simp only [mem_iInter]
    intro F hF
    obtain ⟨hne, hfin, hwb⟩ := hℱprop F hF
    exact hnot F hne hfin hwb
  exact hxy (hℱinter hy_inter)

/-- **Finite-set interpolation on quasicontinuous dcpos**: if `P` is quasicontinuous and
directed-complete, and `SetWayBelow F {x}`, then there exists a nonempty finite set `G` such that
`SetWayBelow F G` and `SetWayBelow G {x}`. -/
theorem IsQuasicontinuous.exists_between [IsDirectedComplete P] {F : Set P} {x : P}
    (hFx : SetWayBelow F {x}) :
    ∃ G : Set P, G.Nonempty ∧ G.Finite ∧ SetWayBelow F G ∧ SetWayBelow G {x} := by
  classical
  obtain ⟨ℱ₀, hℱ₀ne, hℱ₀prop, hℱ₀filt, hℱ₀inter⟩ := IsQuasicontinuous.exists_filtered_finite x
  let ℋ : Set (Set P) := {H : Set P | H.Nonempty ∧ H.Finite ∧
    ∃ G : Set P, G.Nonempty ∧ G.Finite ∧ SetWayBelow H G ∧ SetWayBelow G {x}}
  have hℋ_ne : ℋ.Nonempty := by
    obtain ⟨G₀, hG₀⟩ := hℱ₀ne
    obtain ⟨hG₀ne, hG₀fin, hG₀x⟩ := hℱ₀prop G₀ hG₀
    have h_ex_g : ∀ g : G₀, ∃ H : Set P, H.Nonempty ∧ H.Finite ∧ SetWayBelow H {g.val} := by
      intro g
      obtain ⟨ℱg, hℱgne, hℱgprop, _, _⟩ := IsQuasicontinuous.exists_filtered_finite g.val
      obtain ⟨H, hH⟩ := hℱgne
      exact ⟨H, (hℱgprop H hH).1, (hℱgprop H hH).2.1, (hℱgprop H hH).2.2⟩
    choose H_g hH_g_ne hH_g_fin hH_g_wb using h_ex_g
    let H₀ : Set P := ⋃ g : G₀, H_g g
    have hH₀ne : H₀.Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hG₀ne
      obtain ⟨y, hy⟩ := hH_g_ne ⟨g₀, hg₀⟩
      exact ⟨y, mem_iUnion.mpr ⟨⟨g₀, hg₀⟩, hy⟩⟩
    have hH₀fin : H₀.Finite := by
      have : Finite G₀ := hG₀fin.to_subtype
      exact finite_iUnion fun g ↦ hH_g_fin g
    have hH₀G₀ : SetWayBelow H₀ G₀ :=
      setWayBelow_of_forall_singleton fun g hgG₀ ↦
        (hH_g_wb ⟨g, hgG₀⟩).mono (upperClosure_anti (subset_iUnion H_g ⟨g, hgG₀⟩))
          _root_.subset_upperClosure
    exact ⟨H₀, hH₀ne, hH₀fin, G₀, hG₀ne, hG₀fin, hH₀G₀, hG₀x⟩
  have hℋ_filt : ∀ H₁ ∈ ℋ, ∀ H₂ ∈ ℋ, ∃ H₃ ∈ ℋ,
      H₃ ⊆ (upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P) := by
    rintro H₁ ⟨_, _, G₁, hG₁ne, hG₁fin, hH₁G₁, hG₁x⟩
      H₂ ⟨_, _, G₂, hG₂ne, hG₂fin, hH₂G₂, hG₂x⟩
    let 𝒰 : Set P := (upperClosure G₁ : Set P) ∩ (upperClosure G₂ : Set P)
    have h_ex : ∃ G₃ ∈ ℱ₀, G₃ ⊆ 𝒰 := by
      by_contra! hnot
      have hhit : ∀ G ∈ ℱ₀, ((𝒰ᶜ) ∩ (upperClosure G : Set P)).Nonempty := by
        intro G hG
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hnot G hG
        intro y hyG
        by_contra hy𝒰
        have hy_mem : y ∈ 𝒰ᶜ ∩ (upperClosure G : Set P) := ⟨hy𝒰, subset_upperClosure hyG⟩
        rw [hemp] at hy_mem
        exact hy_mem
      have h𝒰c_low : IsLowerSet (𝒰ᶜ : Set P) := by
        intro a b hab ha hb
        exact ha ⟨(upperClosure G₁).upper hab hb.1, (upperClosure G₂).upper hab hb.2⟩
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
        exists_directedOn_inter_of_filtered_finite hℱ₀ne
          (fun G hG ↦ (hℱ₀prop G hG).2.1) hℱ₀filt h𝒰c_low hhit
      obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hDne hDdir
      have hxu : x ≤ u := by
        refine hℱ₀inter ?_
        simp only [mem_iInter]
        intro G hG
        obtain ⟨d, hdD, hdG⟩ := hDhit G hG
        exact (upperClosure G).upper (hu.1 hdD) hdG
      obtain ⟨d₁, hd₁D, hd₁G₁⟩ := hG₁x u hDne hDdir hu ⟨x, mem_singleton x, hxu⟩
      obtain ⟨d₂, hd₂D, hd₂G₂⟩ := hG₂x u hDne hDdir hu ⟨x, mem_singleton x, hxu⟩
      obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
      exact (hDsub hdD).1 ⟨(upperClosure G₁).upper hd₁d hd₁G₁,
        (upperClosure G₂).upper hd₂d hd₂G₂⟩
    obtain ⟨G₃, hG₃, hG₃sub⟩ := h_ex
    obtain ⟨hG₃ne, hG₃fin, hG₃x⟩ := hℱ₀prop G₃ hG₃
    have h_for_g : ∀ g : G₃, ∃ H : Set P, H.Nonempty ∧ H.Finite ∧
        SetWayBelow H {g.val} ∧ H ⊆ (upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P) := by
      intro g
      obtain ⟨ℱg, hℱgne, hℱgprop, hℱgfilt, hℱginter⟩ :=
          IsQuasicontinuous.exists_filtered_finite g.val
      have hg𝒰 := hG₃sub g.property
      by_contra! hnot
      have hhit : ∀ K ∈ ℱg,
          (((upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P))ᶜ ∩
            (upperClosure K : Set P)).Nonempty := by
        intro K hK
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        obtain ⟨hKne, hKfin, hKwb⟩ := hℱgprop K hK
        apply hnot K hKne hKfin hKwb
        intro y hyK
        by_contra hy_not
        have hy_mem : y ∈ ((upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P))ᶜ ∩
            (upperClosure K : Set P) := ⟨hy_not, subset_upperClosure hyK⟩
        rw [hemp] at hy_mem
        exact hy_mem
      have hlow : IsLowerSet (((upperClosure H₁ : Set P) ∩ (upperClosure H₂ : Set P))ᶜ : Set P) :=
        fun _ _ hab ha hb ↦ ha ⟨(upperClosure H₁).upper hab hb.1, (upperClosure H₂).upper hab hb.2⟩
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
        exists_directedOn_inter_of_filtered_finite hℱgne
          (fun K hK ↦ (hℱgprop K hK).2.1) hℱgfilt hlow hhit
      obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hDne hDdir
      have hgu : g.val ≤ u := by
        refine hℱginter ?_
        simp only [mem_iInter]
        intro K hK
        obtain ⟨d, hdD, hdK⟩ := hDhit K hK
        exact (upperClosure K).upper (hu.1 hdD) hdK
      obtain ⟨g₁, hg₁G₁, hg₁g⟩ := mem_upperClosure.mp hg𝒰.1
      obtain ⟨g₂, hg₂G₂, hg₂g⟩ := mem_upperClosure.mp hg𝒰.2
      obtain ⟨d₁, hd₁D, hd₁H₁⟩ := hH₁G₁ u hDne hDdir hu ⟨g₁, hg₁G₁, hg₁g.trans hgu⟩
      obtain ⟨d₂, hd₂D, hd₂H₂⟩ := hH₂G₂ u hDne hDdir hu ⟨g₂, hg₂G₂, hg₂g.trans hgu⟩
      obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
      exact (hDsub hdD).1 ⟨(upperClosure H₁).upper hd₁d hd₁H₁,
        (upperClosure H₂).upper hd₂d hd₂H₂⟩
    choose H_g hH_g_ne hH_g_fin hH_g_wb hH_g_sub using h_for_g
    let H₃ : Set P := ⋃ g : G₃, H_g g
    have hH₃ne : H₃.Nonempty := by
      obtain ⟨g₀, hg₀⟩ := hG₃ne
      obtain ⟨y, hy⟩ := hH_g_ne ⟨g₀, hg₀⟩
      exact ⟨y, mem_iUnion.mpr ⟨⟨g₀, hg₀⟩, hy⟩⟩
    have hH₃fin : H₃.Finite := by
      have : Finite G₃ := hG₃fin.to_subtype
      exact finite_iUnion fun g ↦ hH_g_fin g
    have hH₃G₃ : SetWayBelow H₃ G₃ := by
      refine setWayBelow_of_forall_singleton fun g hgG₃ ↦ ?_
      exact (hH_g_wb ⟨g, hgG₃⟩).mono (upperClosure_anti (subset_iUnion H_g ⟨g, hgG₃⟩))
        (subset_upperClosure : ({g} : Set P) ⊆ _)
    refine ⟨H₃, ⟨hH₃ne, hH₃fin, G₃, hG₃ne, hG₃fin, hH₃G₃, hG₃x⟩, ?_⟩
    intro y hyH₃
    obtain ⟨g, hyHg⟩ := mem_iUnion.mp hyH₃
    exact hH_g_sub g hyHg
  have h_exists_H : ∃ H ∈ ℋ, H ⊆ (upperClosure F : Set P) := by
    by_contra! hnot
    have hhit : ∀ H ∈ ℋ, (((upperClosure F : Set P)ᶜ) ∩ (upperClosure H : Set P)).Nonempty := by
      intro H hH
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hnot H hH
      intro y hyH
      by_contra hyF
      have hy_mem : y ∈ (upperClosure F : Set P)ᶜ ∩ (upperClosure H : Set P) :=
        ⟨hyF, subset_upperClosure hyH⟩
      rw [hemp] at hy_mem
      exact hy_mem
    have hFlow : IsLowerSet ((upperClosure F : Set P)ᶜ : Set P) := fun _ _ hab ha hb ↦
      ha ((upperClosure F).upper hab hb)
    obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
      exists_directedOn_inter_of_filtered_finite hℋ_ne
        (fun H hH ↦ hH.2.1) hℋ_filt hFlow hhit
    obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hDne hDdir
    have hxu : x ≤ u := by
      refine hℱ₀inter (mem_iInter₂.mpr fun G₀ hG₀ ↦ ?_)
      by_contra hu_notG₀
      have h_not_le : ∀ g ∈ G₀, ¬ g ≤ u := fun g hg hgu ↦
        hu_notG₀ (mem_upperClosure.mpr ⟨g, hg, hgu⟩)
      have h_ex_H : ∀ g : G₀, ∃ Hk : Set P, Hk.Nonempty ∧ Hk.Finite ∧
          SetWayBelow Hk {g.val} ∧ u ∉ (upperClosure Hk : Set P) := fun g ↦
        IsQuasicontinuous.exists_finite_setWayBelow_notMem (h_not_le g.val g.property)
      choose Hk hHk_ne hHk_fin hHk_wb hHk_miss using h_ex_H
      obtain ⟨hG₀ne, hG₀fin, hG₀x⟩ := hℱ₀prop G₀ hG₀
      let Hstar : Set P := ⋃ g : G₀, Hk g
      have hHstar_ne : Hstar.Nonempty := by
        obtain ⟨g₀, hg₀⟩ := hG₀ne
        obtain ⟨y, hy⟩ := hHk_ne ⟨g₀, hg₀⟩
        exact ⟨y, mem_iUnion.mpr ⟨⟨g₀, hg₀⟩, hy⟩⟩
      have hHstar_fin : Hstar.Finite := by
        have : Finite G₀ := hG₀fin.to_subtype
        exact finite_iUnion fun g ↦ hHk_fin g
      have hHstar_G₀ : SetWayBelow Hstar G₀ :=
        setWayBelow_of_forall_singleton fun g hgG₀ ↦
          (hHk_wb ⟨g, hgG₀⟩).mono (upperClosure_anti (subset_iUnion Hk ⟨g, hgG₀⟩))
            _root_.subset_upperClosure
      have hHstar_mem : Hstar ∈ ℋ := ⟨hHstar_ne, hHstar_fin, G₀, hG₀ne, hG₀fin, hHstar_G₀, hG₀x⟩
      obtain ⟨d, hdD, hdHstar⟩ := hDhit Hstar hHstar_mem
      obtain ⟨h, hhHstar, hhd⟩ := mem_upperClosure.mp hdHstar
      obtain ⟨g, hhg⟩ := mem_iUnion.mp hhHstar
      exact hHk_miss g (mem_upperClosure.mpr ⟨h, hhg, hhd.trans (hu.1 hdD)⟩)
    obtain ⟨d, hdD, hdF⟩ := hFx u hDne hDdir hu ⟨x, mem_singleton x, hxu⟩
    exact (hDsub hdD).1 hdF
  obtain ⟨H, ⟨_, _, G, hGne, hGfin, hHG, hGx⟩, hHF⟩ := h_exists_H
  exact ⟨G, hGne, hGfin, hHG.mono (upperClosure_min hHF (UpperSet.upper _))
    _root_.subset_upperClosure, hGx⟩

end QuasicontinuousProps

end Quasicontinuous

end Order

namespace Topology

namespace IsScott

open Order

section QuasicontinuousBasis

/-- In a quasicontinuous dcpo equipped with the Scott topology, the set
`{z : P | Order.SetWayBelow F {z}}` is Scott-open for every `F : Set P`. -/
theorem isOpen_setOf_setWayBelow {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    [Order.IsQuasicontinuous P] (F : Set P) :
    IsOpen[Topology.scott P univ] {z : P | Order.SetWayBelow F {z}} := by
  let : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  refine ⟨fun z₁ z₂ hz₁₂ hz₁ ↦ hz₁.mono Subset.rfl fun w hw ↦
      mem_upperClosure.mpr ⟨z₁, rfl, hz₁₂.trans (mem_singleton_iff.mp hw).symm.le⟩,
    fun D hDne hDdir u hDlub huF ↦ ?_⟩
  obtain ⟨G, hGne, _, hFG, hGu⟩ := IsQuasicontinuous.exists_between huF
  obtain ⟨d, hdD, hdG⟩ := hGu u hDne hDdir hDlub ⟨u, mem_singleton u, le_rfl⟩
  obtain ⟨g, hgG, hgd⟩ := mem_upperClosure.mp hdG
  exact ⟨d, hdD, hFG.mono Subset.rfl fun z hz ↦
    mem_upperClosure.mpr ⟨g, hgG, hgd.trans (mem_singleton_iff.mp hz).symm.le⟩⟩

/-- In a quasicontinuous dcpo equipped with the Scott topology, the sets
`{z : P | Order.SetWayBelow F {z}}` for nonempty finite `F` form a topological basis. -/
theorem isTopologicalBasis_setOf_setWayBelow {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    [Order.IsQuasicontinuous P] :
    TopologicalSpace.IsTopologicalBasis (t := Topology.scott P univ)
      {U : Set P | ∃ F : Set P, F.Nonempty ∧ F.Finite ∧
        U = {z : P | Order.SetWayBelow F {z}}} := by
  let : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨F, _, _, rfl⟩
    exact isOpen_setOf_setWayBelow F
  · intro x U hxU hUopen
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ := IsQuasicontinuous.exists_filtered_finite x
    have h_ex : ∃ F ∈ ℱ, F ⊆ U := by
      by_contra! hnot
      have hhit : ∀ F ∈ ℱ, (Uᶜ ∩ (upperClosure F : Set P)).Nonempty := by
        intro F hF
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hnot F hF
        intro y hyF
        by_contra hyU
        have hy_mem : y ∈ Uᶜ ∩ (upperClosure F : Set P) := ⟨hyU, subset_upperClosure hyF⟩
        rw [hemp] at hy_mem
        exact hy_mem
      have hUclow : IsLowerSet (Uᶜ : Set P) :=
        fun _ _ hab ha hb ↦ ha ((isUpperSet_of_isOpen (D := univ) hUopen) hab hb)
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ := exists_directedOn_inter_of_filtered_finite hℱne
        (fun F hF ↦ (hℱprop F hF).2.1) hℱfilt hUclow hhit
      obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hDne hDdir
      have hxu : x ≤ u := hℱinter (mem_iInter₂.mpr fun F hF ↦ by
        obtain ⟨d, hdD, hdF⟩ := hDhit F hF
        exact (upperClosure F).upper (hu.1 hdD) hdF)
      have huU : u ∈ U := (isUpperSet_of_isOpen (D := univ) hUopen) hxu hxU
      have hU_inacc := (isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hUopen).2
      obtain ⟨d, hdD, hdU⟩ := (dirSupInaccOn_univ.mp hU_inacc) hDne hDdir hu huU
      exact (hDsub hdD).1 hdU
    obtain ⟨F, hF, hFU⟩ := h_ex
    obtain ⟨hFne, hFfin, hFx⟩ := hℱprop F hF
    refine ⟨{z : P | SetWayBelow F {z}}, ⟨F, hFne, hFfin, rfl⟩, hFx, fun z hz ↦ ?_⟩
    obtain ⟨f, hfF, hfz⟩ := mem_upperClosure.mp (hz.subset_upperClosure (mem_singleton z))
    exact (isUpperSet_of_isOpen (D := univ) hUopen) hfz (hFU hfF)

end QuasicontinuousBasis

end IsScott

end Topology

namespace Order

section MeetContinuous

/-- A preorder `P` is *meet-continuous* if whenever `D : Set P` is nonempty and directed with least
upper bound `u` and `x ≤ u`, `x` lies in the Scott closure of `↓x ∩ ↓D`. Equivalently (for
meet-semilattice dcpos), `x ⊓ ⨆ D = ⨆ d ∈ D, x ⊓ d`. -/
class IsMeetContinuous (P : Type*) [Preorder P] : Prop where
  /-- Every `x ≤ lub D` lies in the Scott closure of `↓x ∩ ↓D`. -/
  mem_closure_scott_lower_inter : ∀ ⦃x u : P⦄ ⦃D : Set P⦄,
    D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
      x ∈ @closure P (Topology.scott P univ) (Iic x ∩ (lowerClosure D : Set P))

/-- Unfolding characterization of `Order.IsMeetContinuous`. -/
@[simp, grind =]
theorem isMeetContinuous_iff {P : Type*} [Preorder P] :
    IsMeetContinuous P ↔
      ∀ ⦃x u : P⦄ ⦃D : Set P⦄,
        D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u → x ≤ u →
          x ∈ @closure P (Topology.scott P univ) (Iic x ∩ (lowerClosure D : Set P)) :=
  ⟨fun h ↦ h.mem_closure_scott_lower_inter, fun h ↦ ⟨h⟩⟩

/-- On a meet-semilattice preorder, `IsMeetContinuous` is equivalent to the binary-meet
distributivity law `IsLUB ((fun d ↦ x ⊓ d) '' D) (x ⊓ u)` for all nonempty directed `D` with
`IsLUB D u`. -/
theorem isMeetContinuous_iff_isLUB_inf {P : Type*} [SemilatticeInf P] :
    IsMeetContinuous P ↔
      ∀ (x : P) ⦃D : Set P⦄ {u : P}, D.Nonempty → DirectedOn (· ≤ ·) D → IsLUB D u →
        IsLUB ((fun d ↦ x ⊓ d) '' D) (x ⊓ u) := by
  let : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  constructor
  · intro hMC x D u hDne hDdir hDlub
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨d, hdD, rfl⟩
      exact inf_le_inf_left x (hDlub.1 hdD)
    · have h_sub : (Iic (x ⊓ u) ∩ (lowerClosure D : Set P)) ⊆ Iic b := by
        rintro y ⟨hyx, hyD⟩
        obtain ⟨d, hdD, hyd⟩ := mem_lowerClosure.mp hyD
        have hy_le_xd : y ≤ x ⊓ d := le_inf (hyx.trans inf_le_left) hyd
        exact hy_le_xd.trans (hb ⟨d, hdD, rfl⟩)
      have h_mem : x ⊓ u ∈ closure (Iic (x ⊓ u) ∩ (lowerClosure D : Set P)) :=
        hMC.mem_closure_scott_lower_inter hDne hDdir hDlub inf_le_right
      exact isClosed_Iic.closure_subset_iff.mpr h_sub h_mem
  · intro hinf
    refine ⟨fun x u D hDne hDdir hDlub hxu ↦ ?_⟩
    have hDx_ne : ((fun d ↦ x ⊓ d) '' D).Nonempty := hDne.image _
    have hDx_dir : DirectedOn (· ≤ ·) ((fun d ↦ x ⊓ d) '' D) := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨x ⊓ d₃, ⟨d₃, hd₃, rfl⟩, inf_le_inf_left x h₁₃, inf_le_inf_left x h₂₃⟩
    have hDx_lub : IsLUB ((fun d ↦ x ⊓ d) '' D) x := by
      simpa [inf_eq_left.mpr hxu] using hinf x hDne hDdir hDlub
    rw [mem_closure_iff]
    intro U hUopen hxU
    have hUinacc := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (D := univ).mp hUopen).2
    obtain ⟨_, ⟨d, hdD, rfl⟩, hxdU⟩ :=
      (dirSupInaccOn_univ.mp hUinacc) hDx_ne hDx_dir hDx_lub hxU
    exact ⟨x ⊓ d, hxdU, inf_le_left, mem_lowerClosure.mpr ⟨d, hdD, inf_le_right⟩⟩

/-- Every continuous dcpo is meet-continuous. -/
instance IsMeetContinuous.of_isContinuousPreorder {P : Type*} [Preorder P]
    [IsContinuousPreorder P] : IsMeetContinuous P where
  mem_closure_scott_lower_inter x u D hDne hDdir hDlub hxu := by
    let : TopologicalSpace P := Topology.scott P univ
    have : Topology.IsScott P univ := ⟨rfl⟩
    rw [mem_closure_iff]
    intro U hUopen hxU
    obtain ⟨y, hyU, hyx⟩ := (Topology.IsScott.isOpen_iff_wayBelow.mp hUopen).2 x hxU
    obtain ⟨d, hdD, hyd⟩ := hyx u hDne hDdir hDlub hxu
    exact ⟨y, hyU, hyx.le_of_preorder, mem_lowerClosure.mpr ⟨d, hdD, hyd⟩⟩

end MeetContinuous

section GierzLawsonTheorem

/-- **Gierz--Lawson Theorem (from `[Gierz03]`)**: every meet-continuous quasicontinuous dcpo
is a continuous preorder (`Order.IsContinuousPreorder`). -/
theorem isContinuousPreorder_of_isQuasicontinuous_of_isMeetContinuous {P : Type*} [Preorder P]
    [IsDirectedComplete P] [IsQuasicontinuous P] [IsMeetContinuous P] :
    IsContinuousPreorder P := by
  let : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  have h_finite_singleton : ∀ (x : P) (F : Set P), F.Nonempty → F.Finite → SetWayBelow F {x} →
      ∃ a ∈ F, WayBelow a x := by
    intro x F hFne hFfin hFx
    induction F, hFfin using Set.Finite.induction_on generalizing x with
    | empty => exact absurd rfl hFne.ne_empty
    | @insert a s has hs ih =>
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · rw [insert_empty_eq] at hFx
        exact ⟨a, mem_insert a ∅, setWayBelow_singleton_iff.mp hFx⟩
      · have h_open : IsOpen {z : P | SetWayBelow (insert a s) {z}} :=
          Topology.IsScott.isOpen_setOf_setWayBelow (insert a s)
        by_contra! hnot
        have hnot_s : ¬ SetWayBelow s {x} := fun hsx ↦ by
          obtain ⟨b, hbs, hbx⟩ := ih x hsne hsx
          exact hnot b (mem_insert_of_mem a hbs) hbx
        have hnot_a : ¬ WayBelow a x := fun hax ↦ hnot a (mem_insert a s) hax
        rw [setWayBelow_iff] at hnot_s
        push Not at hnot_s
        obtain ⟨D₁, u₁, hD₁ne, hD₁dir, hD₁lub, ⟨g₁, hg₁, hg₁u₁⟩, hD₁miss⟩ := hnot_s
        rw [mem_singleton_iff] at hg₁
        have hx₁u₁ : x ≤ u₁ := hg₁ ▸ hg₁u₁
        rw [wayBelow_iff] at hnot_a
        push Not at hnot_a
        obtain ⟨D₂, u₂, hD₂ne, hD₂dir, hD₂lub, hxu₂, hD₂miss⟩ := hnot_a
        have h_cl₁ : x ∈ closure (Iic x ∩ (lowerClosure D₁ : Set P)) :=
          IsMeetContinuous.mem_closure_scott_lower_inter hD₁ne hD₁dir hD₁lub hx₁u₁
        obtain ⟨z₁, hz₁_open, hz₁_x, hz₁_D₁⟩ := mem_closure_iff.mp h_cl₁
          {z : P | SetWayBelow (insert a s) {z}} h_open hFx
        have h_cl₂ : z₁ ∈ closure (Iic z₁ ∩ (lowerClosure D₂ : Set P)) :=
          IsMeetContinuous.mem_closure_scott_lower_inter hD₂ne hD₂dir hD₂lub (hz₁_x.trans hxu₂)
        obtain ⟨z₂, hz₂_open, hz₂_z₁, hz₂_D₂⟩ := mem_closure_iff.mp h_cl₂
          {z : P | SetWayBelow (insert a s) {z}} h_open hz₁_open
        obtain ⟨d₁, hd₁D₁, hz₁d₁⟩ := mem_lowerClosure.mp hz₁_D₁
        obtain ⟨d₂, hd₂D₂, hz₂d₂⟩ := mem_lowerClosure.mp hz₂_D₂
        obtain ⟨c, hc_mem, hc_le⟩ := mem_upperClosure.mp
          (hz₂_open.subset_upperClosure (mem_singleton z₂))
        rcases mem_insert_iff.mp hc_mem with rfl | hcs
        · exact hD₂miss d₂ hd₂D₂ (hc_le.trans hz₂d₂)
        · exact hD₁miss d₁ hd₁D₁ (mem_upperClosure.mpr ⟨c, hcs, (hc_le.trans hz₂_z₁).trans hz₁d₁⟩)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨ℱ, hℱne, hℱprop, _, _⟩ := IsQuasicontinuous.exists_filtered_finite x
    obtain ⟨F, hF⟩ := hℱne
    obtain ⟨hFne, hFfin, hFx⟩ := hℱprop F hF
    obtain ⟨a, _, hax⟩ := h_finite_singleton x F hFne hFfin hFx
    exact ⟨a, hax⟩
  · intro y₁ hy₁ y₂ hy₂
    have h_open₁ : IsOpen (wayBelowIoi y₁) := by
      simpa [wayBelowIoi_def, setWayBelow_singleton_iff] using
        Topology.IsScott.isOpen_setOf_setWayBelow {y₁}
    have h_open₂ : IsOpen (wayBelowIoi y₂) := by
      simpa [wayBelowIoi_def, setWayBelow_singleton_iff] using
        Topology.IsScott.isOpen_setOf_setWayBelow {y₂}
    have h_open : IsOpen (wayBelowIoi y₁ ∩ wayBelowIoi y₂) := h_open₁.inter h_open₂
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ := IsQuasicontinuous.exists_filtered_finite x
    have h_ex : ∃ F ∈ ℱ, F ⊆ wayBelowIoi y₁ ∩ wayBelowIoi y₂ := by
      by_contra! hnot
      have hhit : ∀ F ∈ ℱ,
          ((wayBelowIoi y₁ ∩ wayBelowIoi y₂)ᶜ ∩ (upperClosure F : Set P)).Nonempty := by
        intro F hF
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        apply hnot F hF
        intro y hyF
        by_contra hy_mem
        have : y ∈ (wayBelowIoi y₁ ∩ wayBelowIoi y₂)ᶜ ∩ (upperClosure F : Set P) :=
          ⟨hy_mem, subset_upperClosure hyF⟩
        rw [hemp] at this
        exact this
      have hlow : IsLowerSet ((wayBelowIoi y₁ ∩ wayBelowIoi y₂)ᶜ : Set P) := by
        intro a b hab ha hb
        exact ha ⟨isUpperSet_wayBelowIoi y₁ hab hb.1, isUpperSet_wayBelowIoi y₂ hab hb.2⟩
      obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ := exists_directedOn_inter_of_filtered_finite hℱne
        (fun F hF ↦ (hℱprop F hF).2.1) hℱfilt hlow hhit
      obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hDne hDdir
      have hxu : x ≤ u := hℱinter (mem_iInter₂.mpr fun F hF ↦ by
        obtain ⟨d, hdD, hdF⟩ := hDhit F hF
        exact (upperClosure F).upper (hu.1 hdD) hdF)
      have hu_mem : u ∈ wayBelowIoi y₁ ∩ wayBelowIoi y₂ :=
        ⟨isUpperSet_wayBelowIoi y₁ hxu hy₁, isUpperSet_wayBelowIoi y₂ hxu hy₂⟩
      have h_inacc := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (D := univ).mp h_open).2
      obtain ⟨d, hdD, hd_mem⟩ := (dirSupInaccOn_univ.mp h_inacc) hDne hDdir hu hu_mem
      exact (hDsub hdD).1 hd_mem
    obtain ⟨F, hF, hFsub⟩ := h_ex
    obtain ⟨hFne, hFfin, hFx⟩ := hℱprop F hF
    obtain ⟨a, haF, hax⟩ := h_finite_singleton x F hFne hFfin hFx
    obtain ⟨hay₁, hay₂⟩ := hFsub haF
    exact ⟨a, hax, hay₁.le_of_preorder, hay₂.le_of_preorder⟩
  · refine ⟨fun _ hy ↦ hy.le_of_preorder, fun b hb ↦ ?_⟩
    by_contra hxnb
    obtain ⟨F, hFne, hFfin, hFx, hbnotF⟩ :=
      IsQuasicontinuous.exists_finite_setWayBelow_notMem hxnb
    obtain ⟨a, haF, hax⟩ := h_finite_singleton x F hFne hFfin hFx
    exact hbnotF (mem_upperClosure.mpr ⟨a, haF, hb hax⟩)

/-- **Gierz--Lawson Equivalence**: a meet-continuous dcpo is continuous if and only if it is
quasicontinuous. -/
theorem isContinuousPreorder_iff_isQuasicontinuous_of_isMeetContinuous {P : Type*} [Preorder P]
    [IsDirectedComplete P] [IsMeetContinuous P] :
    IsContinuousPreorder P ↔ IsQuasicontinuous P :=
  ⟨fun _ ↦ IsQuasicontinuous.of_isContinuousPreorder,
   fun _ ↦ isContinuousPreorder_of_isQuasicontinuous_of_isMeetContinuous⟩

end GierzLawsonTheorem

section Witnesses

/-- `ℕ` is a quasicontinuous preorder (as a continuous preorder). -/
instance _root_.Nat.instIsQuasicontinuous : IsQuasicontinuous ℕ :=
  IsQuasicontinuous.of_isContinuousPreorder

/-- `ℕ` is a meet-continuous preorder (as a continuous preorder). -/
instance _root_.Nat.instIsMeetContinuous : IsMeetContinuous ℕ :=
  IsMeetContinuous.of_isContinuousPreorder

/-- The double-chain dcpo consisting of a bottom element `bot`, two disjoint `ℕ`-chains
`left n` and `right n`, and a top element `top`. It is a quasicontinuous dcpo (so its Scott
space is locally finitary compact), yet fails both meet-continuity and continuity. -/
inductive DoubleChainDcpo : Type
  | bot : DoubleChainDcpo
  | left : ℕ → DoubleChainDcpo
  | right : ℕ → DoubleChainDcpo
  | top : DoubleChainDcpo
  deriving DecidableEq

namespace DoubleChainDcpo

/-- `Order.DoubleChainDcpo` is nontrivial. -/
instance instNontrivial : Nontrivial DoubleChainDcpo :=
  ⟨⟨.bot, .top, fun h ↦ DoubleChainDcpo.noConfusion h⟩⟩

/-- Order relation on `Order.DoubleChainDcpo`. -/
@[simp]
def le : DoubleChainDcpo → DoubleChainDcpo → Prop
  | .bot, _ => True
  | _, .top => True
  | .left m, .left n => m ≤ n
  | .right m, .right n => m ≤ n
  | _, _ => False

/-- Partial order instance on `Order.DoubleChainDcpo`. -/
instance instPartialOrder : PartialOrder DoubleChainDcpo where
  le := le
  le_refl a := by cases a <;> simp
  le_trans a b c hab hbc := by
    match a, b, c with
    | .bot, _, _ => exact trivial
    | .left _, _, .top | .right _, _, .top | .top, _, .top => exact trivial
    | .left _, .left _, .left _ => exact Nat.le_trans hab hbc
    | .right _, .right _, .right _ => exact Nat.le_trans hab hbc
    | .left _, .bot, _ => exact False.elim hab
    | .left _, .right _, .left _ => exact False.elim hab
    | .left _, .right _, .right _ => exact False.elim hab
    | .right _, .bot, _ => exact False.elim hab
    | .right _, .left _, .left _ => exact False.elim hab
    | .right _, .left _, .right _ => exact False.elim hab
    | .top, .bot, _ => exact False.elim hab
    | .top, .left _, .left _ => exact False.elim hab
    | .top, .left _, .right _ => exact False.elim hab
    | .top, .right _, .left _ => exact False.elim hab
    | .top, .right _, .right _ => exact False.elim hab
    | .left _, .left _, .bot => exact False.elim hbc
    | .left _, .left _, .right _ => exact False.elim hbc
    | .right _, .right _, .bot => exact False.elim hbc
    | .right _, .right _, .left _ => exact False.elim hbc
    | _, .top, .bot => exact False.elim hbc
    | _, .top, .left _ => exact False.elim hbc
    | _, .top, .right _ => exact False.elim hbc
  le_antisymm a b hab hba := by
    match a, b with
    | .bot, .bot => rfl
    | .top, .top => rfl
    | .left _, .left _ => exact congrArg _ (Nat.le_antisymm hab hba)
    | .right _, .right _ => exact congrArg _ (Nat.le_antisymm hab hba)
    | .bot, .left _ | .bot, .right _ | .bot, .top => exact False.elim hba
    | .left _, .bot | .right _, .bot | .top, .bot => exact False.elim hab
    | .left _, .top | .right _, .top => exact False.elim hba
    | .top, .left _ | .top, .right _ => exact False.elim hab
    | .left _, .right _ | .right _, .left _ => exact False.elim hab

@[simp]
lemma bot_le (x : DoubleChainDcpo) : .bot ≤ x := by cases x <;> trivial

@[simp]
lemma le_top (x : DoubleChainDcpo) : x ≤ .top := by cases x <;> trivial

@[simp]
lemma left_le_left_iff {m n : ℕ} : DoubleChainDcpo.left m ≤ .left n ↔ m ≤ n := Iff.rfl

@[simp]
lemma right_le_right_iff {m n : ℕ} : DoubleChainDcpo.right m ≤ .right n ↔ m ≤ n := Iff.rfl

private lemma isDirectedComplete_aux (D : Set DoubleChainDcpo) (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) : ∃ u : DoubleChainDcpo, IsLUB D u := by
  classical
  by_cases htop : DoubleChainDcpo.top ∈ D
  · exact ⟨.top, fun _ _ ↦ le_top _, fun _ hb ↦ hb htop⟩
  by_cases hleft : ∃ m, DoubleChainDcpo.left m ∈ D
  · by_cases hright : ∃ k, DoubleChainDcpo.right k ∈ D
    · obtain ⟨m, hm⟩ := hleft
      obtain ⟨k, hk⟩ := hright
      obtain ⟨z, hzD, hmz, hkz⟩ := hDdir _ hm _ hk
      cases z with
      | bot => cases hmz
      | left _ => cases hkz
      | right _ => cases hmz
      | top => exact False.elim (htop hzD)
    · by_cases hbdd : ∃ N : ℕ, ∀ m, DoubleChainDcpo.left m ∈ D → m ≤ N
      · obtain ⟨N, hN⟩ := hbdd
        let S : Set ℕ := {m : ℕ | DoubleChainDcpo.left m ∈ D}
        have hSne : S.Nonempty := hleft
        have hSfin : S.Finite := (Set.finite_le_nat N).subset hN
        let m₀ := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hSne)
        have hm₀D : DoubleChainDcpo.left m₀ ∈ D :=
          hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
        refine ⟨.left m₀, fun x hxD ↦ ?_, fun b hb ↦ hb hm₀D⟩
        cases x with
        | bot => exact bot_le _
        | left m => exact Finset.le_max' _ _ (hSfin.mem_toFinset.mpr hxD)
        | right k => exact False.elim (hright ⟨k, hxD⟩)
        | top => exact False.elim (htop hxD)
      · push Not at hbdd
        refine ⟨.top, fun _ _ ↦ le_top _, fun b hb ↦ ?_⟩
        cases b with
        | bot => obtain ⟨m, hm⟩ := hleft; cases hb hm
        | left n =>
          obtain ⟨m, hmD, hnm⟩ := hbdd n
          exact absurd (hb hmD) (by simpa using hnm.not_ge)
        | right k => obtain ⟨m, hm⟩ := hleft; cases hb hm
        | top => rfl
  · by_cases hright : ∃ k, DoubleChainDcpo.right k ∈ D
    · by_cases hbdd : ∃ N : ℕ, ∀ k, DoubleChainDcpo.right k ∈ D → k ≤ N
      · obtain ⟨N, hN⟩ := hbdd
        let S : Set ℕ := {k : ℕ | DoubleChainDcpo.right k ∈ D}
        have hSne : S.Nonempty := hright
        have hSfin : S.Finite := (Set.finite_le_nat N).subset hN
        let k₀ := hSfin.toFinset.max' (hSfin.toFinset_nonempty.mpr hSne)
        have hk₀D : DoubleChainDcpo.right k₀ ∈ D :=
          hSfin.mem_toFinset.mp (Finset.max'_mem _ _)
        refine ⟨.right k₀, fun x hxD ↦ ?_, fun b hb ↦ hb hk₀D⟩
        cases x with
        | bot => exact bot_le _
        | left m => exact False.elim (hleft ⟨m, hxD⟩)
        | right k => exact Finset.le_max' _ _ (hSfin.mem_toFinset.mpr hxD)
        | top => exact False.elim (htop hxD)
      · push Not at hbdd
        refine ⟨.top, fun _ _ ↦ le_top _, fun b hb ↦ ?_⟩
        cases b with
        | bot => obtain ⟨k, hk⟩ := hright; cases hb hk
        | left n => obtain ⟨k, hk⟩ := hright; cases hb hk
        | right n =>
          obtain ⟨k, hkD, hnk⟩ := hbdd n
          exact absurd (hb hkD) (by simpa using hnk.not_ge)
        | top => rfl
    · have hD_bot : D = {.bot} := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · cases x with
          | bot => rfl
          | left m => exact False.elim (hleft ⟨m, hx⟩)
          | right k => exact False.elim (hright ⟨k, hx⟩)
          | top => exact False.elim (htop hx)
        · rw [mem_singleton_iff.mp hx]
          obtain ⟨y, hy⟩ := hDne
          cases y with
          | bot => exact hy
          | left m => exact False.elim (hleft ⟨m, hy⟩)
          | right k => exact False.elim (hright ⟨k, hy⟩)
          | top => exact False.elim (htop hy)
      subst hD_bot
      exact ⟨.bot, isLUB_singleton⟩

/-- `Order.DoubleChainDcpo` is directed-complete. -/
instance instIsDirectedComplete : IsDirectedComplete DoubleChainDcpo where
  exists_isLUB _ hne hdir := isDirectedComplete_aux _ hne hdir

private lemma lub_eq_top_hits_left_or_right {D : Set DoubleChainDcpo}
    (_hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) (hDlub : IsLUB D .top) (n m : ℕ) :
    ∃ d ∈ D,
      d ∈ (upperClosure ({.left n, .right m} : Set DoubleChainDcpo) : Set DoubleChainDcpo) := by
  by_contra! hmiss
  have htop : DoubleChainDcpo.top ∉ D := fun ht ↦
    hmiss .top ht (mem_upperClosure.mpr ⟨.left n, Or.inl rfl, le_top _⟩)
  have hleft_bdd : ∀ k, DoubleChainDcpo.left k ∈ D → k < n := by
    intro k hk
    by_contra hkn
    exact hmiss (.left k) hk (mem_upperClosure.mpr ⟨.left n, Or.inl rfl, not_lt.mp hkn⟩)
  have hright_bdd : ∀ r, DoubleChainDcpo.right r ∈ D → r < m := by
    intro r hr
    by_contra hrm
    exact hmiss (.right r) hr (mem_upperClosure.mpr ⟨.right m, Or.inr rfl, not_lt.mp hrm⟩)
  by_cases hleft : ∃ k, DoubleChainDcpo.left k ∈ D
  · obtain ⟨k₀, hk₀⟩ := hleft
    have h_no_right : ∀ r, DoubleChainDcpo.right r ∉ D := fun r hr ↦ by
      obtain ⟨z, hzD, hkz, hrz⟩ := hDdir _ hk₀ _ hr
      cases z with
      | bot => cases hkz
      | left _ => cases hrz
      | right _ => cases hkz
      | top => exact htop hzD
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
      have := hleft_bdd k₀ hk₀; omega
    have hle : DoubleChainDcpo.top ≤ .left (n - 1) := hDlub.2 fun d hdD ↦ by
      cases d with
      | bot => exact bot_le _
      | left k => exact Nat.le_sub_one_of_lt (hleft_bdd k hdD)
      | right r => exact False.elim (h_no_right r hdD)
      | top => exact False.elim (htop hdD)
    cases hle
  · by_cases hright : ∃ r, DoubleChainDcpo.right r ∈ D
    · obtain ⟨r₀, hr₀⟩ := hright
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        have := hright_bdd r₀ hr₀; omega
      have hle : DoubleChainDcpo.top ≤ .right (m - 1) := hDlub.2 fun d hdD ↦ by
        cases d with
        | bot => exact bot_le _
        | left k => exact False.elim (hleft ⟨k, hdD⟩)
        | right r => exact Nat.le_sub_one_of_lt (hright_bdd r hdD)
        | top => exact False.elim (htop hdD)
      cases hle
    · have hle : DoubleChainDcpo.top ≤ .bot := hDlub.2 fun d hdD ↦ by
        cases d with
        | bot => rfl
        | left k => exact False.elim (hleft ⟨k, hdD⟩)
        | right r => exact False.elim (hright ⟨r, hdD⟩)
        | top => exact False.elim (htop hdD)
      cases hle

private lemma setWayBelow_pair_left_top (n m : ℕ) :
    SetWayBelow ({DoubleChainDcpo.left n, .right m} : Set DoubleChainDcpo) {.left n} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | bot => cases hgu
  | right _ => cases hgu
  | top => exact lub_eq_top_hits_left_or_right hDne hDdir hDlub n m
  | left k =>
    by_contra! hmiss
    have htop : DoubleChainDcpo.top ∉ D := fun ht ↦
      hmiss .top ht (mem_upperClosure.mpr ⟨.left n, Or.inl rfl, le_top _⟩)
    have h_no_right : ∀ r, DoubleChainDcpo.right r ∉ D := fun r hr ↦ by
      cases hDlub.1 hr
    have hleft_bdd : ∀ j, DoubleChainDcpo.left j ∈ D → j < n := by
      intro j hj
      by_contra hjn
      exact hmiss (.left j) hj (mem_upperClosure.mpr ⟨.left n, Or.inl rfl, not_lt.mp hjn⟩)
    by_cases hleft : ∃ j, DoubleChainDcpo.left j ∈ D
    · obtain ⟨j₀, hj₀⟩ := hleft
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        have := hleft_bdd j₀ hj₀; omega
      have hle : DoubleChainDcpo.left k ≤ .left (n - 1) := hDlub.2 fun d hdD ↦ by
        cases d with
        | bot => exact bot_le _
        | left j => exact Nat.le_sub_one_of_lt (hleft_bdd j hdD)
        | right r => exact False.elim (h_no_right r hdD)
        | top => exact False.elim (htop hdD)
      have hnk : n ≤ k := hgu
      have hkn : k ≤ n - 1 := hle
      omega
    · have hle : DoubleChainDcpo.left k ≤ .bot := hDlub.2 fun d hdD ↦ by
        cases d with
        | bot => rfl
        | left j => exact False.elim (hleft ⟨j, hdD⟩)
        | right r => exact False.elim (h_no_right r hdD)
        | top => exact False.elim (htop hdD)
      cases hle

private lemma setWayBelow_pair_right_top (n m : ℕ) :
    SetWayBelow ({DoubleChainDcpo.left n, .right m} : Set DoubleChainDcpo) {.right m} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  cases u with
  | bot => cases hgu
  | left _ => cases hgu
  | top => exact lub_eq_top_hits_left_or_right hDne hDdir hDlub n m
  | right k =>
    by_contra! hmiss
    have htop : DoubleChainDcpo.top ∉ D := fun ht ↦
      hmiss .top ht (mem_upperClosure.mpr ⟨.right m, Or.inr rfl, le_top _⟩)
    have h_no_left : ∀ j, DoubleChainDcpo.left j ∉ D := fun j hj ↦ by
      cases hDlub.1 hj
    have hright_bdd : ∀ r, DoubleChainDcpo.right r ∈ D → r < m := by
      intro r hr
      by_contra hrm
      exact hmiss (.right r) hr (mem_upperClosure.mpr ⟨.right m, Or.inr rfl, not_lt.mp hrm⟩)
    by_cases hright : ∃ r, DoubleChainDcpo.right r ∈ D
    · obtain ⟨r₀, hr₀⟩ := hright
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        have := hright_bdd r₀ hr₀; omega
      have hle : DoubleChainDcpo.right k ≤ .right (m - 1) := hDlub.2 fun d hdD ↦ by
        cases d with
        | bot => exact bot_le _
        | left j => exact False.elim (h_no_left j hdD)
        | right r => exact Nat.le_sub_one_of_lt (hright_bdd r hdD)
        | top => exact False.elim (htop hdD)
      have hmk : m ≤ k := hgu
      have hkm : k ≤ m - 1 := hle
      omega
    · have hle : DoubleChainDcpo.right k ≤ .bot := hDlub.2 fun d hdD ↦ by
        cases d with
        | bot => rfl
        | left j => exact False.elim (h_no_left j hdD)
        | right r => exact False.elim (hright ⟨r, hdD⟩)
        | top => exact False.elim (htop hdD)
      cases hle

private lemma setWayBelow_pair_top (n m : ℕ) :
    SetWayBelow ({DoubleChainDcpo.left n, .right m} : Set DoubleChainDcpo) {.top} := by
  intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
  rw [mem_singleton_iff] at hg; subst hg
  have hutop : u = .top := le_antisymm (le_top u) hgu
  subst hutop
  exact lub_eq_top_hits_left_or_right hDne hDdir hDlub n m

/-- `Order.DoubleChainDcpo` is a quasicontinuous dcpo. -/
instance instIsQuasicontinuous : IsQuasicontinuous DoubleChainDcpo where
  exists_filtered_finite x := by
    cases x with
    | bot =>
      refine ⟨{{.bot}}, ⟨{.bot}, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ rfl
        refine ⟨singleton_nonempty _, finite_singleton _, ?_⟩
        intro D _ hDne _ _ _
        obtain ⟨d, hd⟩ := hDne
        exact ⟨d, hd, mem_upperClosure.mpr ⟨.bot, rfl, bot_le d⟩⟩
      · rintro _ rfl _ rfl
        exact ⟨{.bot}, rfl,
          singleton_subset_iff.mpr ⟨subset_upperClosure rfl, subset_upperClosure rfl⟩⟩
      · intro z hz
        exact bot_le z
    | left n =>
      let ℱ : Set (Set DoubleChainDcpo) := Set.range fun m : ℕ ↦ {.left n, .right m}
      refine ⟨ℱ, ⟨{.left n, .right 0}, 0, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨m, rfl⟩
        exact ⟨⟨.left n, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_left_top n m⟩
      · rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩
        refine ⟨{.left n, .right (max m₁ m₂)}, ⟨max m₁ m₂, rfl⟩, ?_⟩
        rintro y (rfl | rfl)
        · exact ⟨mem_upperClosure.mpr ⟨.left n, Or.inl rfl, le_rfl⟩,
            mem_upperClosure.mpr ⟨.left n, Or.inl rfl, le_rfl⟩⟩
        · exact ⟨mem_upperClosure.mpr ⟨.right m₁, Or.inr rfl, le_max_left m₁ m₂⟩,
            mem_upperClosure.mpr ⟨.right m₂, Or.inr rfl, le_max_right m₁ m₂⟩⟩
      · intro z hz
        simp only [mem_iInter, ℱ, forall_mem_range] at hz
        cases z with
        | bot =>
          obtain ⟨a, ha_eq, habot⟩ := mem_upperClosure.mp (hz 0)
          rcases ha_eq with rfl | hbot
          · cases habot
          · rw [mem_singleton_iff] at hbot; subst hbot; cases habot
        | left k =>
          obtain ⟨a, ha_eq, hak⟩ := mem_upperClosure.mp (hz 0)
          rcases ha_eq with rfl | hbot
          · exact hak
          · rw [mem_singleton_iff] at hbot; subst hbot; cases hak
        | right r =>
          obtain ⟨a, ha_eq, har⟩ := mem_upperClosure.mp (hz (r + 1))
          rcases ha_eq with rfl | hbot
          · cases har
          · rw [mem_singleton_iff] at hbot; subst hbot
            exact False.elim ((Nat.lt_succ_self r).not_ge har)
        | top => exact mem_Ici.mpr (le_top _)
    | right m =>
      let ℱ : Set (Set DoubleChainDcpo) := Set.range fun n : ℕ ↦ {.left n, .right m}
      refine ⟨ℱ, ⟨{.left 0, .right m}, 0, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨⟨.left n, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_right_top n m⟩
      · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
        refine ⟨{.left (max n₁ n₂), .right m}, ⟨max n₁ n₂, rfl⟩, ?_⟩
        rintro y (rfl | rfl)
        · exact ⟨mem_upperClosure.mpr ⟨.left n₁, Or.inl rfl, le_max_left n₁ n₂⟩,
            mem_upperClosure.mpr ⟨.left n₂, Or.inl rfl, le_max_right n₁ n₂⟩⟩
        · exact ⟨mem_upperClosure.mpr ⟨.right m, Or.inr rfl, le_rfl⟩,
            mem_upperClosure.mpr ⟨.right m, Or.inr rfl, le_rfl⟩⟩
      · intro z hz
        simp only [mem_iInter, ℱ, forall_mem_range] at hz
        cases z with
        | bot =>
          obtain ⟨a, ha_eq, habot⟩ := mem_upperClosure.mp (hz 0)
          rcases ha_eq with rfl | hbot
          · cases habot
          · rw [mem_singleton_iff] at hbot; subst hbot; cases habot
        | left k =>
          obtain ⟨a, ha_eq, hak⟩ := mem_upperClosure.mp (hz (k + 1))
          rcases ha_eq with rfl | hbot
          · exact False.elim ((Nat.lt_succ_self k).not_ge hak)
          · rw [mem_singleton_iff] at hbot; subst hbot; cases hak
        | right r =>
          obtain ⟨a, ha_eq, har⟩ := mem_upperClosure.mp (hz 0)
          rcases ha_eq with rfl | hbot
          · cases har
          · rw [mem_singleton_iff] at hbot; subst hbot; exact har
        | top => exact mem_Ici.mpr (le_top _)
    | top =>
      let ℱ : Set (Set DoubleChainDcpo) := Set.range fun n : ℕ ↦ {.left n, .right n}
      refine ⟨ℱ, ⟨{.left 0, .right 0}, 0, rfl⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨⟨.left n, Or.inl rfl⟩, (finite_singleton _).insert _, setWayBelow_pair_top n n⟩
      · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
        refine ⟨{.left (max n₁ n₂), .right (max n₁ n₂)}, ⟨max n₁ n₂, rfl⟩, ?_⟩
        rintro y (rfl | rfl)
        · exact ⟨mem_upperClosure.mpr ⟨.left n₁, Or.inl rfl, le_max_left n₁ n₂⟩,
            mem_upperClosure.mpr ⟨.left n₂, Or.inl rfl, le_max_right n₁ n₂⟩⟩
        · exact ⟨mem_upperClosure.mpr ⟨.right n₁, Or.inr rfl, le_max_left n₁ n₂⟩,
            mem_upperClosure.mpr ⟨.right n₂, Or.inr rfl, le_max_right n₁ n₂⟩⟩
      · intro z hz
        simp only [mem_iInter, ℱ, forall_mem_range] at hz
        cases z with
        | bot =>
          obtain ⟨a, ha_eq, habot⟩ := mem_upperClosure.mp (hz 0)
          rcases ha_eq with rfl | hbot
          · cases habot
          · rw [mem_singleton_iff] at hbot; subst hbot; cases habot
        | left k =>
          obtain ⟨a, ha_eq, hak⟩ := mem_upperClosure.mp (hz (k + 1))
          rcases ha_eq with rfl | hbot
          · exact False.elim ((Nat.lt_succ_self k).not_ge hak)
          · rw [mem_singleton_iff] at hbot; subst hbot; cases hak
        | right r =>
          obtain ⟨a, ha_eq, har⟩ := mem_upperClosure.mp (hz (r + 1))
          rcases ha_eq with rfl | hbot
          · cases har
          · rw [mem_singleton_iff] at hbot; subst hbot
            exact False.elim ((Nat.lt_succ_self r).not_ge har)
        | top => exact mem_Ici.mpr le_rfl

private lemma isLUB_range_right : IsLUB (Set.range DoubleChainDcpo.right) .top := by
  refine ⟨fun _ _ ↦ le_top _, fun b hb ↦ ?_⟩
  cases b with
  | bot => cases hb ⟨0, rfl⟩
  | left _ => cases hb ⟨0, rfl⟩
  | right n => exact absurd (hb ⟨n + 1, rfl⟩) (Nat.lt_succ_self n).not_ge
  | top => rfl

private lemma directedOn_range_right : DirectedOn (· ≤ ·) (Set.range DoubleChainDcpo.right) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact ⟨.right (max m n), ⟨max m n, rfl⟩, le_max_left m n, le_max_right m n⟩

/-- Negative `[Nontrivial]` witness: `Order.DoubleChainDcpo` is not meet-continuous (though it is a
quasicontinuous dcpo), showing meet-continuity is essential in the Gierz--Lawson theorem. -/
theorem not_isMeetContinuous : ¬ IsMeetContinuous DoubleChainDcpo := by
  intro hMC
  let : TopologicalSpace DoubleChainDcpo := Topology.scott DoubleChainDcpo univ
  have : Topology.IsScott DoubleChainDcpo univ := ⟨rfl⟩
  have hmem := hMC.mem_closure_scott_lower_inter (x := .left 0) (u := .top)
    (D := Set.range DoubleChainDcpo.right) ⟨.right 0, 0, rfl⟩ directedOn_range_right
    isLUB_range_right (le_top _)
  have hsub : Iic (.left 0 : DoubleChainDcpo) ∩ (lowerClosure (Set.range DoubleChainDcpo.right) :
      Set DoubleChainDcpo) ⊆ Iic .bot := by
    rintro y ⟨hyle, hyD⟩
    obtain ⟨_, ⟨r, rfl⟩, hyr⟩ := mem_lowerClosure.mp hyD
    cases y with
    | bot => exact mem_Iic.mpr le_rfl
    | left _ => cases hyr
    | right _ => cases hyle
    | top => cases hyle
  have hbot := isClosed_Iic.closure_subset_iff.mpr hsub hmem
  cases hbot

/-- Negative `[Nontrivial]` witness: `Order.DoubleChainDcpo` is not a continuous preorder. -/
theorem not_isContinuousPreorder : ¬ IsContinuousPreorder DoubleChainDcpo := by
  intro hCP
  have hle : DoubleChainDcpo.left 0 ≤ .bot := (hCP.isLUB_wayBelow (.left 0)).2 fun y hy ↦ by
    obtain ⟨_, ⟨r, rfl⟩, hyr⟩ := hy .top
      (⟨.right 0, 0, rfl⟩ : (Set.range DoubleChainDcpo.right).Nonempty)
      directedOn_range_right isLUB_range_right (le_top _)
    cases y with
    | bot => rfl
    | left _ => cases hyr
    | right _ => cases hy.le_of_preorder
    | top => cases hy.le_of_preorder
  cases hle

end DoubleChainDcpo

end Witnesses

end Order

