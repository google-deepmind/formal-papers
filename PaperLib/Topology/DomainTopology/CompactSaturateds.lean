module

public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.UpperVietoris
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Topology.Order.ScottTopology

/-!
# Compact Saturated Lattices and Complete Heyting Algebras in the Scott Topology

This module develops the order-theoretic structure of compact saturated subsets and nonempty
compact saturated subsets of topological spaces, proves well-filteredness and closure under
arbitrary intersections of compact saturated sets in the Scott topology on complete lattices, and
equips the duals `(TopologicalSpace.CompactSaturateds (Topology.WithScott L))ᵒᵈ` and
`(TopologicalSpace.NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ` (ordered by reverse
inclusion) with `CompleteLattice` and complete Heyting algebra (`Order.Frame`) structures.

## Main declarations

- `TopologicalSpace.compactSaturateds`, `TopologicalSpace.CompactSaturateds`,
  `TopologicalSpace.NonemptyCompactSaturateds`: subset family and bundled types of compact
  saturated and nonempty compact saturated subsets with `SetLike`, `PartialOrder`, `CanLift`,
  `UpperVietorisSpace` equivalences (`equivUpperVietoris`), and `@[simp, grind =]` API.
- `Topology.WithScott.instCompleteLattice`, `Topology.IsScott.isCompactSaturated_univ`,
  `Topology.IsScott.isCompactSaturated_singleton_top`,
  `Topology.IsScott.isCompactSaturated_inter`, `Topology.IsScott.isWellFilteredSpace`,
  `Topology.IsScott.isCompactSaturated_sInter`, `Topology.IsScott.isCompactSaturated_biInter`,
  `Topology.IsScott.isCompactSaturated_iInter`,
  `Topology.WithScott.instIsWellFilteredSpaceOfCompleteLattice`: well-filteredness of
  `Topology.WithScott L` for complete lattices `L` and closure of compact saturated sets under
  binary and arbitrary intersections.
- `TopologicalSpace.CompactSaturateds.instCompleteLatticeOrderDual`,
  `TopologicalSpace.CompactSaturateds.instFrameOrderDual`,
  `TopologicalSpace.NonemptyCompactSaturateds.top_mem`,
  `TopologicalSpace.NonemptyCompactSaturateds.instCompleteLatticeOrderDual`,
  `TopologicalSpace.NonemptyCompactSaturateds.instFrameOrderDual`: `CompleteLattice` and complete
  Heyting algebra (`Order.Frame`) structures on
  `(TopologicalSpace.CompactSaturateds (Topology.WithScott L))ᵒᵈ` and
  `(TopologicalSpace.NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ` with `@[simp]` formulas
  `coe_sSup`, `coe_top`, `coe_bot`, `coe_sup`, `coe_inf`, and `coe_iSup`.
- `Topology.isWellFilteredSpace_withScott_prop`, `Topology.isWellFilteredSpace_withScott_set_nat`,
  `Topology.exists_not_sup_compl_eq_top_compactSaturateds_prop`,
  `Topology.exists_not_sup_compl_eq_top_nonemptyCompactSaturateds_set_nat`: `[Nontrivial]`
  positive and non-Boolean sharpness witnesses.

## References

* Zhengmao He, Bin Zhao, *Some problems about co-consonance of topological spaces*,
  arXiv:2211.10202 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Order Set TopologicalSpace Topology

namespace TopologicalSpace

/-! ### 1. Bundled Compact Saturated and Nonempty Compact Saturated Subsets -/

/-- The family $\mathcal{Q}(X)$ of all compact saturated subsets of a topological space $X$. -/
@[expose]
def compactSaturateds (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {K : Set X | IsCompactSaturated K}

/-- Explicit set-builder formula for `TopologicalSpace.compactSaturateds`. -/
theorem compactSaturateds_def (X : Type*) [TopologicalSpace X] :
    compactSaturateds X = {K : Set X | IsCompactSaturated K} := rfl

/-- Membership characterization for `TopologicalSpace.compactSaturateds`. -/
@[simp, grind =]
theorem mem_compactSaturateds_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    K ∈ compactSaturateds X ↔ IsCompactSaturated K := Iff.rfl

/-- A bundled compact saturated subset of a topological space `X`. -/
@[ext]
structure CompactSaturateds (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Witness that `carrier` is compact and saturated. -/
  isCompactSaturated : IsCompactSaturated carrier

/-- The empty set as an element of `CompactSaturateds X`. -/
@[expose]
def CompactSaturateds.empty (X : Type*) [TopologicalSpace X] : CompactSaturateds X :=
  ⟨∅, isCompactSaturated_empty⟩

namespace CompactSaturateds

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The projection `CompactSaturateds.carrier` is injective. -/
theorem carrier_injective : Function.Injective (carrier : CompactSaturateds X → Set X) :=
  fun _ _ h ↦ CompactSaturateds.ext h

instance : SetLike (CompactSaturateds X) X where
  coe := CompactSaturateds.carrier
  coe_injective := carrier_injective

instance : PartialOrder (CompactSaturateds X) :=
  fast_instance% .ofSetLike (CompactSaturateds X)

instance : CanLift (Set X) (CompactSaturateds X) (↑) IsCompactSaturated where
  prf s hs := ⟨⟨s, hs⟩, rfl⟩

/-- Coercion from `CompactSaturateds X` to `Set X` applied to `mk`. -/
@[simp, grind =]
theorem coe_mk (s : Set X) (hs : IsCompactSaturated s) :
    ((⟨s, hs⟩ : CompactSaturateds X) : Set X) = s := rfl

/-- Membership in `CompactSaturateds.mk s hs`. -/
@[simp, grind =]
theorem mem_mk {s : Set X} {hs : IsCompactSaturated s} {x : X} :
    x ∈ (⟨s, hs⟩ : CompactSaturateds X) ↔ x ∈ s := Iff.rfl

/-- `K.carrier` equals the coercion `(K : Set X)`. -/
@[simp]
theorem carrier_eq_coe (K : CompactSaturateds X) : K.carrier = (K : Set X) := rfl

/-- Reconstructing `CompactSaturateds.mk` from `(K : Set X)` yields `K`. -/
@[simp]
theorem mk_coe (K : CompactSaturateds X) :
    (⟨(K : Set X), K.isCompactSaturated⟩ : CompactSaturateds X) = K := rfl

/-- Coercion `(↑) : CompactSaturateds X → Set X` is injective. -/
theorem coe_injective : Function.Injective ((↑) : CompactSaturateds X → Set X) :=
  carrier_injective

/-- Extensionality for `CompactSaturateds X` in terms of set coercions. -/
theorem ext_coe {K₁ K₂ : CompactSaturateds X} (h : (K₁ : Set X) = K₂) : K₁ = K₂ :=
  SetLike.ext' h

/-- Every element of `CompactSaturateds X` is compact. -/
protected theorem isCompact (K : CompactSaturateds X) : IsCompact (K : Set X) :=
  K.isCompactSaturated.isCompact

/-- Every element of `CompactSaturateds X` is stable under generalization. -/
protected theorem stableUnderGeneralization (K : CompactSaturateds X) :
    StableUnderGeneralization (K : Set X) :=
  K.isCompactSaturated.stableUnderGeneralization

/-- The underlying set of `CompactSaturateds.empty X` is `∅`. -/
@[simp, grind =]
theorem coe_empty : ((empty X : CompactSaturateds X) : Set X) = ∅ := rfl

/-- The union of two elements of `CompactSaturateds X`. -/
@[expose]
def union (K₁ K₂ : CompactSaturateds X) : CompactSaturateds X :=
  ⟨(K₁ : Set X) ∪ K₂, K₁.isCompactSaturated.union K₂.isCompactSaturated⟩

/-- The underlying set of `K₁.union K₂` is `(K₁ : Set X) ∪ K₂`. -/
@[simp, grind =]
theorem coe_union (K₁ K₂ : CompactSaturateds X) :
    ((K₁.union K₂ : CompactSaturateds X) : Set X) = (K₁ : Set X) ∪ K₂ := rfl

/-- The upward saturation `nhdsKer {x}` of a point `x : X` in `CompactSaturateds X`. -/
@[expose]
def principal (x : X) : CompactSaturateds X :=
  ⟨nhdsKer ({x} : Set X), isCompactSaturated_nhdsKer_singleton x⟩

/-- The underlying set of `CompactSaturateds.principal x` is `nhdsKer {x}`. -/
@[simp, grind =]
theorem coe_principal (x : X) :
    ((principal x : CompactSaturateds X) : Set X) = nhdsKer ({x} : Set X) := rfl

instance : Inhabited (CompactSaturateds X) := ⟨empty X⟩

/-- Canonical equivalence between `CompactSaturateds X` and
`UpperVietorisSpace (compactSaturateds X)`. -/
@[expose]
def equivUpperVietoris : CompactSaturateds X ≃ UpperVietorisSpace (compactSaturateds X) where
  toFun K := ⟨K.carrier, K.isCompactSaturated⟩
  invFun K := ⟨K.carrier, K.mem_family⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `CompactSaturateds.equivUpperVietoris`. -/
@[simp, grind =]
theorem equivUpperVietoris_apply (K : CompactSaturateds X) :
    equivUpperVietoris K = ⟨K.carrier, K.isCompactSaturated⟩ := rfl

/-- Evaluation of `(CompactSaturateds.equivUpperVietoris).symm`. -/
@[simp, grind =]
theorem equivUpperVietoris_symm_apply (K : UpperVietorisSpace (compactSaturateds X)) :
    equivUpperVietoris.symm K = ⟨K.carrier, K.mem_family⟩ := rfl

/-- Order on `(CompactSaturateds X)ᵒᵈ` is reverse inclusion of underlying sets. -/
theorem orderDual_le_iff {K₁ K₂ : (CompactSaturateds X)ᵒᵈ} :
    K₁ ≤ K₂ ↔ (K₂.ofDual : Set X) ⊆ K₁.ofDual := Iff.rfl

end Basic

end CompactSaturateds

/-- A bundled nonempty compact saturated subset of a topological space `X`. -/
@[ext]
structure NonemptyCompactSaturateds (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Witness that `carrier` is nonempty. -/
  nonempty : carrier.Nonempty
  /-- Witness that `carrier` is compact and saturated. -/
  isCompactSaturated : IsCompactSaturated carrier

namespace NonemptyCompactSaturateds

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The projection `NonemptyCompactSaturateds.carrier` is injective. -/
theorem carrier_injective : Function.Injective (carrier : NonemptyCompactSaturateds X → Set X) :=
  fun _ _ h ↦ NonemptyCompactSaturateds.ext h

instance : SetLike (NonemptyCompactSaturateds X) X where
  coe := NonemptyCompactSaturateds.carrier
  coe_injective := carrier_injective

instance : PartialOrder (NonemptyCompactSaturateds X) :=
  fast_instance% .ofSetLike (NonemptyCompactSaturateds X)

instance :
    CanLift (Set X) (NonemptyCompactSaturateds X) (↑) (· ∈ nonemptyCompactSaturateds X) where
  prf s hs := ⟨⟨s, hs.1, hs.2⟩, rfl⟩

/-- Coercion from `NonemptyCompactSaturateds X` to `Set X` applied to `mk`. -/
@[simp, grind =]
theorem coe_mk (s : Set X) (hne : s.Nonempty) (hs : IsCompactSaturated s) :
    ((⟨s, hne, hs⟩ : NonemptyCompactSaturateds X) : Set X) = s := rfl

/-- Membership in `NonemptyCompactSaturateds.mk s hne hs`. -/
@[simp, grind =]
theorem mem_mk {s : Set X} {hne : s.Nonempty} {hs : IsCompactSaturated s} {x : X} :
    x ∈ (⟨s, hne, hs⟩ : NonemptyCompactSaturateds X) ↔ x ∈ s := Iff.rfl

/-- `Q.carrier` equals the coercion `(Q : Set X)`. -/
@[simp]
theorem carrier_eq_coe (Q : NonemptyCompactSaturateds X) : Q.carrier = (Q : Set X) := rfl

/-- Reconstructing `NonemptyCompactSaturateds.mk` from `(Q : Set X)` yields `Q`. -/
@[simp]
theorem mk_coe (Q : NonemptyCompactSaturateds X) :
    (⟨(Q : Set X), Q.nonempty, Q.isCompactSaturated⟩ : NonemptyCompactSaturateds X) = Q := rfl

/-- Coercion `(↑) : NonemptyCompactSaturateds X → Set X` is injective. -/
theorem coe_injective : Function.Injective ((↑) : NonemptyCompactSaturateds X → Set X) :=
  carrier_injective

/-- Extensionality for `NonemptyCompactSaturateds X` in terms of set coercions. -/
theorem ext_coe {Q₁ Q₂ : NonemptyCompactSaturateds X} (h : (Q₁ : Set X) = Q₂) : Q₁ = Q₂ :=
  SetLike.ext' h

/-- Every element of `NonemptyCompactSaturateds X` has nonempty underlying set. -/
protected theorem nonempty' (Q : NonemptyCompactSaturateds X) : (Q : Set X).Nonempty :=
  Q.nonempty

/-- Every element of `NonemptyCompactSaturateds X` is compact. -/
protected theorem isCompact (Q : NonemptyCompactSaturateds X) : IsCompact (Q : Set X) :=
  Q.isCompactSaturated.isCompact

/-- Every element of `NonemptyCompactSaturateds X` is stable under generalization. -/
protected theorem stableUnderGeneralization (Q : NonemptyCompactSaturateds X) :
    StableUnderGeneralization (Q : Set X) :=
  Q.isCompactSaturated.stableUnderGeneralization

/-- Forgetful embedding of `NonemptyCompactSaturateds X` into `CompactSaturateds X`. -/
@[expose]
def toCompactSaturateds (Q : NonemptyCompactSaturateds X) : CompactSaturateds X :=
  ⟨Q.carrier, Q.isCompactSaturated⟩

/-- The underlying set of `Q.toCompactSaturateds` equals `(Q : Set X)`. -/
@[simp, grind =]
theorem coe_toCompactSaturateds (Q : NonemptyCompactSaturateds X) :
    ((Q.toCompactSaturateds : CompactSaturateds X) : Set X) = Q := rfl

/-- The union of two elements of `NonemptyCompactSaturateds X`. -/
@[expose]
def union (Q₁ Q₂ : NonemptyCompactSaturateds X) : NonemptyCompactSaturateds X :=
  ⟨(Q₁ : Set X) ∪ Q₂, Q₁.nonempty'.mono Set.subset_union_left,
    Q₁.isCompactSaturated.union Q₂.isCompactSaturated⟩

/-- The underlying set of `Q₁.union Q₂` is `(Q₁ : Set X) ∪ Q₂`. -/
@[simp, grind =]
theorem coe_union (Q₁ Q₂ : NonemptyCompactSaturateds X) :
    ((Q₁.union Q₂ : NonemptyCompactSaturateds X) : Set X) = (Q₁ : Set X) ∪ Q₂ := rfl

/-- The upward saturation `nhdsKer {x}` of a point `x : X` in `NonemptyCompactSaturateds X`. -/
@[expose]
def principal (x : X) : NonemptyCompactSaturateds X :=
  ⟨nhdsKer ({x} : Set X), ⟨x, subset_nhdsKer (Set.mem_singleton x)⟩,
    isCompactSaturated_nhdsKer_singleton x⟩

/-- The underlying set of `NonemptyCompactSaturateds.principal x` is `nhdsKer {x}`. -/
@[simp, grind =]
theorem coe_principal (x : X) :
    ((principal x : NonemptyCompactSaturateds X) : Set X) = nhdsKer ({x} : Set X) := rfl

noncomputable instance [Nonempty X] : Inhabited (NonemptyCompactSaturateds X) :=
  ⟨principal (Classical.arbitrary X)⟩

/-- Canonical equivalence between `NonemptyCompactSaturateds X` and
`UpperVietorisSpace (nonemptyCompactSaturateds X)`. -/
@[expose]
def equivUpperVietoris :
    NonemptyCompactSaturateds X ≃ UpperVietorisSpace (nonemptyCompactSaturateds X) where
  toFun Q := ⟨Q.carrier, ⟨Q.nonempty, Q.isCompactSaturated⟩⟩
  invFun Q := ⟨Q.carrier, Q.mem_family.1, Q.mem_family.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `NonemptyCompactSaturateds.equivUpperVietoris`. -/
@[simp, grind =]
theorem equivUpperVietoris_apply (Q : NonemptyCompactSaturateds X) :
    equivUpperVietoris Q = ⟨Q.carrier, ⟨Q.nonempty, Q.isCompactSaturated⟩⟩ := rfl

/-- Evaluation of `(NonemptyCompactSaturateds.equivUpperVietoris).symm`. -/
@[simp, grind =]
theorem equivUpperVietoris_symm_apply (Q : UpperVietorisSpace (nonemptyCompactSaturateds X)) :
    equivUpperVietoris.symm Q = ⟨Q.carrier, Q.mem_family.1, Q.mem_family.2⟩ := rfl

/-- Order on `(NonemptyCompactSaturateds X)ᵒᵈ` is reverse inclusion of underlying sets. -/
theorem orderDual_le_iff {Q₁ Q₂ : (NonemptyCompactSaturateds X)ᵒᵈ} :
    Q₁ ≤ Q₂ ↔ (Q₂.ofDual : Set X) ⊆ Q₁.ofDual := Iff.rfl

end Basic

end NonemptyCompactSaturateds

end TopologicalSpace

/-! ### 2. Intersections of Compact Saturated Sets and Well-Filteredness on `WithScott L` -/

namespace Topology

namespace WithScott

/-- Complete-lattice instance on `Topology.WithScott L` inherited from `L`. -/
instance instCompleteLattice {L : Type*} [CompleteLattice L] : CompleteLattice (WithScott L) :=
  ‹CompleteLattice L›

end WithScott

namespace IsScott

section CompleteLatticeInter

private lemma scottContinuous_sup_left {L : Type*} [CompleteLattice L] (a : L) :
    UpperScottContinuous (fun x : L ↦ a ⊔ x) := by
  intro D hDne _ u hDlub
  refine ⟨?_, fun b hb ↦ sup_le ?_ (hDlub.2 fun d hdD ↦ le_sup_right.trans (hb ⟨d, hdD, rfl⟩))⟩
  · rintro _ ⟨d, hdD, rfl⟩
    exact sup_le_sup_left (hDlub.1 hdD) a
  · obtain ⟨d₀, hd₀D⟩ := hDne
    exact le_sup_left.trans (hb ⟨d₀, hd₀D, rfl⟩)

private lemma continuous_sup_left {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] (a : L) :
    Continuous (fun x : L ↦ a ⊔ x) := by
  rw [← upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial),
    upperScottContinuousOn_univ]
  exact scottContinuous_sup_left a

private lemma continuous_sup_right {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] (a : L) :
    Continuous (fun x : L ↦ x ⊔ a) := by
  simpa only [sup_comm] using continuous_sup_left a

private lemma isOpen_setOf_forall_sup_mem {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] {K U : Set L} (hK : IsCompact K) (hU : IsOpen U) :
    IsOpen {y : L | ∀ x ∈ K, x ⊔ y ∈ U} := by
  let W : Set L := {y : L | ∀ x ∈ K, x ⊔ y ∈ U}
  change IsOpen W
  rw [isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  have hUup : IsUpperSet U := isUpperSet_of_isOpen (D := Set.univ) hU
  refine ⟨fun y₁ y₂ hy₁₂ hy₁ x hxK ↦ hUup (sup_le_sup_left hy₁₂ x) (hy₁ x hxK), ?_⟩
  intro D hDne hDdir u hDlub huW
  have hcov : K ⊆ ⋃ d : D, (fun x : L ↦ x ⊔ d.val) ⁻¹' U := by
    intro x hxK
    have hLubx : IsLUB ((fun d : L ↦ x ⊔ d) '' D) (x ⊔ u) :=
      scottContinuous_sup_left x hDne hDdir hDlub
    have hdirx : DirectedOn (· ≤ ·) ((fun d : L ↦ x ⊔ d) '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ sup_le_sup_left h x)
    have hUinacc : DirSupInacc U :=
      dirSupInaccOn_univ.mp ((isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hU).2
    obtain ⟨_, ⟨d, hdD, rfl⟩, hxdU⟩ := hUinacc (hDne.image _) hdirx hLubx (huW x hxK)
    exact Set.mem_iUnion.mpr ⟨⟨d, hdD⟩, hxdU⟩
  classical
  have hex : ∀ t : Finset D, ∃ d₀ ∈ D, ∀ d ∈ t, d.val ≤ d₀ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨d₀, hd₀D⟩ := hDne
      exact ⟨d₀, hd₀D, fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem)⟩
    | insert a s _ ih =>
      obtain ⟨d₁, hd₁D, hd₁⟩ := ih
      obtain ⟨d₀, hd₀D, ha₀, hd₁₀⟩ := hDdir a.val a.property d₁ hd₁D
      refine ⟨d₀, hd₀D, fun d hdmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hdmem with rfl | hds
      · exact ha₀
      · exact (hd₁ d hds).trans hd₁₀
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun d : D ↦ (fun x : L ↦ x ⊔ d.val) ⁻¹' U)
    (fun d ↦ hU.preimage (continuous_sup_right d.val)) hcov
  obtain ⟨d₀, hd₀D, hd₀⟩ := hex t
  refine ⟨d₀, hd₀D, fun x hxK ↦ ?_⟩
  obtain ⟨d, hdt, hxdU⟩ := Set.mem_iUnion₂.mp (ht hxK)
  exact hUup (sup_le_sup_left (hd₀ d hdt) x) hxdU

/-- In a complete lattice equipped with the Scott topology, `Set.univ` is compact saturated. -/
theorem isCompactSaturated_univ {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] :
    IsCompactSaturated (Set.univ : Set L) := by
  refine ⟨isCompact_of_finite_subcover fun U hUo hcov ↦ ?_, stableUnderGeneralization_univ⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (⊥ : L)))
  classical
  refine ⟨{i₀}, fun x _ ↦ Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, ?_⟩⟩
  exact isUpperSet_of_isOpen (D := Set.univ) (hUo i₀) bot_le hi₀

/-- In a complete lattice equipped with the Scott topology, `{⊤}` is compact saturated. -/
theorem isCompactSaturated_singleton_top {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] :
    IsCompactSaturated ({(⊤ : L)} : Set L) := by
  refine ⟨isCompact_singleton, fun x y hxy hx ↦ ?_⟩
  have hle : x ≤ y := by
    simpa [closure_singleton] using specializes_iff_mem_closure.mp hxy
  have hxtop : x = ⊤ := Set.mem_singleton_iff.mp hx
  exact Set.mem_singleton_iff.mpr (top_unique (hxtop ▸ hle))

/-- In a complete lattice equipped with the Scott topology, the intersection of two compact
saturated sets is compact saturated. -/
theorem isCompactSaturated_inter {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] {K₁ K₂ : Set L}
    (hK₁ : IsCompactSaturated K₁) (hK₂ : IsCompactSaturated K₂) :
    IsCompactSaturated (K₁ ∩ K₂) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_,
    PaperLib.TopologicalSpace.StableUnderGeneralization.inter
      hK₁.stableUnderGeneralization hK₂.stableUnderGeneralization⟩
  classical
  let V : Finset ι → Set L := fun F ↦ ⋃ i ∈ F, U i
  have hVo : ∀ F : Finset ι, IsOpen (V F) := fun F ↦ isOpen_biUnion fun i _ ↦ hUo i
  let W : Finset ι → Set L := fun F ↦ {y : L | ∀ x ∈ K₁, x ⊔ y ∈ V F}
  have hWo : ∀ F : Finset ι, IsOpen (W F) :=
    fun F ↦ isOpen_setOf_forall_sup_mem hK₁.isCompact (hVo F)
  have hK₂cov : K₂ ⊆ ⋃ F : Finset ι, W F := by
    intro y hyK₂
    have hK₁cov : K₁ ⊆ ⋃ i : ι, (fun x : L ↦ x ⊔ y) ⁻¹' U i := by
      intro x hxK₁
      have hxcl : x ∈ closure ({x ⊔ y} : Set L) := by rw [closure_singleton]; exact le_sup_left
      have hycl : y ∈ closure ({x ⊔ y} : Set L) := by rw [closure_singleton]; exact le_sup_right
      have hxyK : x ⊔ y ∈ K₁ ∩ K₂ :=
        ⟨hK₁.stableUnderGeneralization (specializes_iff_mem_closure.mpr hxcl) hxK₁,
         hK₂.stableUnderGeneralization (specializes_iff_mem_closure.mpr hycl) hyK₂⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hxyK)
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨F, hF⟩ := hK₁.isCompact.elim_finite_subcover (fun i : ι ↦ (fun x : L ↦ x ⊔ y) ⁻¹' U i)
      (fun i ↦ (hUo i).preimage (continuous_sup_right y)) hK₁cov
    refine Set.mem_iUnion.mpr ⟨F, fun x hxK₁ ↦ ?_⟩
    obtain ⟨i, hiF, hxyU⟩ := Set.mem_iUnion₂.mp (hF hxK₁)
    exact Set.mem_iUnion₂.mpr ⟨i, hiF, hxyU⟩
  obtain ⟨ℱ, hℱ⟩ := hK₂.isCompact.elim_finite_subcover W hWo hK₂cov
  refine ⟨ℱ.sup id, fun z ⟨hzK₁, hzK₂⟩ ↦ ?_⟩
  obtain ⟨F, hFℱ, hzWF⟩ := Set.mem_iUnion₂.mp (hℱ hzK₂)
  have hzVF : z ⊔ z ∈ V F := hzWF z hzK₁
  rw [sup_idem] at hzVF
  obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp hzVF
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.le_sup (f := id) hFℱ hiF, hzi⟩

private lemma not_mem_of_mem_minimalHitCloseds_finset {L : Type*} [CompleteLattice L]
    [TopologicalSpace L] [IsScott L Set.univ] {ℱ : Set (Set L)} (hℱ : IsFilteredFamily ℱ)
    (hKc : ∀ K ∈ ℱ, IsCompact K) {A U : Set L} (hAmin : A ∈ minimalHitCloseds ℱ)
    (hAUc : A ⊆ Uᶜ) (hU : IsOpen U) {S : Finset L} (hSA : (S : Set L) ⊆ A) :
    S.sup id ∉ U := by
  have hAcl : IsClosed A := isClosed_of_mem_minimalHitCloseds hAmin
  have hUup : IsUpperSet U := isUpperSet_of_isOpen (D := Set.univ) hU
  let Good : L → Prop := fun y ↦ ∃ K ∈ ℱ, ∀ x ∈ K ∩ A, x ⊔ y ∈ U
  have hstep : ∀ a ∈ A, ∀ y : L, Good (a ⊔ y) → Good y := by
    rintro a haA y ⟨K₁, hK₁ℱ, hK₁⟩
    let W : Set L := {z : L | ∀ x ∈ K₁ ∩ A, z ⊔ (x ⊔ y) ∈ U}
    have hWo : IsOpen W := by
      have heq : W = {z : L | ∀ w ∈ (fun x : L ↦ x ⊔ y) '' (K₁ ∩ A), w ⊔ z ∈ U} := by
        ext z
        simp only [W, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
        exact forall₂_congr fun _ _ ↦ by rw [sup_comm]
      rw [heq]
      exact isOpen_setOf_forall_sup_mem ((hKc K₁ hK₁ℱ).inter_right hAcl |>.image
        (continuous_sup_right y)) hU
    have haW : a ∈ W := fun x hx ↦ by rw [sup_left_comm]; exact hK₁ x hx
    have hnot : A ∩ Wᶜ ∉ hitCloseds ℱ := by
      intro hhit
      have heq : A ∩ Wᶜ = A := hAmin.eq_of_subset hhit Set.inter_subset_left
      exact (heq.symm.subset haA).2 haW
    have hex : ∃ K₂ ∈ ℱ, ∀ z ∈ K₂ ∩ A, z ∈ W := by
      by_contra! hall
      apply hnot
      refine mem_hitCloseds_iff.mpr ⟨hAcl.inter hWo.isClosed_compl, fun K₂ hK₂ℱ ↦ ?_⟩
      obtain ⟨z, ⟨hzK₂, hzA⟩, hzW⟩ := hall K₂ hK₂ℱ
      exact ⟨z, ⟨hzA, hzW⟩, hzK₂⟩
    obtain ⟨K₂, hK₂ℱ, hK₂⟩ := hex
    obtain ⟨K₃, hK₃ℱ, h₃₁, h₃₂⟩ := hℱ.directedOn K₁ hK₁ℱ K₂ hK₂ℱ
    refine ⟨K₃, hK₃ℱ, fun x ⟨hxK₃, hxA⟩ ↦ ?_⟩
    have hxx : x ⊔ (x ⊔ y) ∈ U := hK₂ x ⟨h₃₂ hxK₃, hxA⟩ x ⟨h₃₁ hxK₃, hxA⟩
    rwa [← sup_assoc, sup_idem] at hxx
  have hind : ∀ (T : Finset L) (y : L), (T : Set L) ⊆ A → Good (y ⊔ T.sup id) → Good y := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro y _ hG
      simpa only [Finset.sup_empty, sup_bot_eq] using hG
    | insert a T' _ ih =>
      intro y hTA hG
      rw [Finset.coe_insert, Set.insert_subset_iff] at hTA
      rw [Finset.sup_insert, sup_left_comm] at hG
      exact ih y hTA.2 (hstep a hTA.1 (y ⊔ T'.sup id) hG)
  intro hSU
  obtain ⟨K₀, hK₀ℱ⟩ := hℱ.nonempty
  have hGtop : Good (⊥ ⊔ S.sup id) :=
    ⟨K₀, hK₀ℱ, fun x _ ↦ hUup le_sup_right (by simpa only [bot_sup_eq] using hSU)⟩
  obtain ⟨K, hKℱ, hK⟩ := hind S ⊥ hSA hGtop
  obtain ⟨x, hxA, hxK⟩ := (mem_hitCloseds_of_mem_minimalHitCloseds hAmin).2 K hKℱ
  exact hAUc hxA (by simpa only [sup_bot_eq] using hK x ⟨hxK, hxA⟩)

/-- Every complete lattice equipped with the Scott topology is well-filtered. -/
theorem isWellFilteredSpace {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] :
    IsWellFilteredSpace L := by
  refine ⟨fun ℱ hℱ hK U hU hsub ↦ ?_⟩
  by_contra! hnot
  have hUchit : Uᶜ ∈ hitCloseds ℱ := by
    refine mem_hitCloseds_iff.mpr ⟨hU.isClosed_compl, fun K hKmem ↦ ?_⟩
    rw [Set.inter_comm]
    exact inter_compl_nonempty_iff.mpr (hnot K hKmem)
  obtain ⟨A, hAmin, hAUc⟩ :=
    exists_minimalHitCloseds_subset (fun K hKmem ↦ (hK K hKmem).isCompact) hUchit
  have hsSupU : sSup A ∈ U := by
    refine hsub fun K hKmem ↦ ?_
    obtain ⟨x, hxA, hxK⟩ := (mem_hitCloseds_of_mem_minimalHitCloseds hAmin).2 K hKmem
    have hxsp : sSup A ⤳ x :=
      specializes_iff_mem_closure.mpr (by rw [closure_singleton]; exact le_sSup hxA)
    exact (hK K hKmem).stableUnderGeneralization hxsp hxK
  let D : Set L := {x : L | ∃ S : Finset L, (S : Set L) ⊆ A ∧ x = S.sup id}
  have hDne : D.Nonempty := ⟨⊥, ∅, by simp⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    classical
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩
    exact ⟨(S₁ ∪ S₂).sup id, ⟨S₁ ∪ S₂, by simpa [Finset.coe_union] using Set.union_subset hS₁ hS₂,
      rfl⟩, Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
  have hDlub : IsLUB D (sSup A) := by
    refine ⟨?_, fun b hb ↦ sSup_le fun a haA ↦ ?_⟩
    · rintro _ ⟨S, hSA, rfl⟩
      exact Finset.sup_le fun a haS ↦ le_sSup (hSA haS)
    · simpa only [Finset.sup_singleton, id_eq] using
        hb ⟨{a}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using haA, rfl⟩
  have hUinacc : DirSupInacc U :=
    dirSupInaccOn_univ.mp ((isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hU).2
  obtain ⟨_, ⟨S, hSA, rfl⟩, hSU⟩ := hUinacc hDne hDdir hDlub hsSupU
  exact not_mem_of_mem_minimalHitCloseds_finset hℱ (fun K hKmem ↦ (hK K hKmem).isCompact)
    hAmin hAUc hU hSA hSU

/-- In a complete lattice equipped with the Scott topology, arbitrary intersections of compact
saturated sets are compact saturated. -/
theorem isCompactSaturated_sInter {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] {𝒮 : Set (Set L)} (h𝒮 : ∀ K ∈ 𝒮, IsCompactSaturated K) :
    IsCompactSaturated (⋂₀ 𝒮) := by
  refine ⟨isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ ?_,
    stableUnderGeneralization_sInter (S := 𝒮) fun K hK ↦ (h𝒮 K hK).stableUnderGeneralization⟩
  classical
  let ℱ : Set (Set L) := {M : Set L | ∃ F : Finset 𝒮, M = ⋂ K ∈ F, (K : Set L)}
  have hℱ : IsFilteredFamily ℱ := by
    refine isFilteredFamily_iff.mpr ⟨⟨Set.univ, ∅, by simp⟩, ?_⟩
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
    refine ⟨⋂ K ∈ F₁ ∪ F₂, (K : Set L), ⟨F₁ ∪ F₂, rfl⟩, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_iInter, Finset.mem_union] at hx ⊢
      exact fun K hK ↦ hx K (Or.inl hK)
    · intro x hx
      simp only [Set.mem_iInter, Finset.mem_union] at hx ⊢
      exact fun K hK ↦ hx K (Or.inr hK)
  have hℱcs : ∀ M ∈ ℱ, IsCompactSaturated M := by
    rintro _ ⟨F, rfl⟩
    induction F using Finset.induction_on with
    | empty =>
      simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
        isCompactSaturated_univ
    | insert K F' _ ih =>
      have heq : (⋂ M ∈ insert K F', (M : Set L)) =
          (K : Set L) ∩ (⋂ M ∈ F', (M : Set L)) := by
        ext x
        simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨h K (Or.inl rfl), fun M hM ↦ h M (Or.inr hM)⟩,
          fun ⟨h₁, h₂⟩ M hM ↦ hM.elim (fun hMK ↦ hMK ▸ h₁) (h₂ M)⟩
      rw [heq]
      exact isCompactSaturated_inter (h𝒮 K.val K.property) ih
  have hℱeq : ⋂₀ ℱ = ⋂₀ 𝒮 := by
    refine Set.Subset.antisymm (fun x hx K hK ↦ ?_) (fun x hx M hM ↦ ?_)
    · exact hx K ⟨{⟨K, hK⟩}, by simp⟩
    · obtain ⟨F, rfl⟩ := hM
      exact Set.mem_iInter₂.mpr fun K _ ↦ hx K.val K.property
  have hwf : IsWellFilteredSpace L := isWellFilteredSpace
  obtain ⟨M, hMℱ, hMU⟩ :=
    hwf.exists_subset_of_sInter_subset hℱ hℱcs (isOpen_iUnion hUo) (hℱeq ▸ hcov)
  obtain ⟨t, ht⟩ := (hℱcs M hMℱ).isCompact.elim_finite_subcover U hUo hMU
  exact ⟨t, (hℱeq ▸ Set.sInter_subset_of_mem hMℱ).trans ht⟩

/-- Indexed `biInter` version of `Topology.IsScott.isCompactSaturated_sInter`. -/
theorem isCompactSaturated_biInter {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] {ι : Type*} (s : Set ι) (K : ι → Set L)
    (hK : ∀ i ∈ s, IsCompactSaturated (K i)) :
    IsCompactSaturated (⋂ i ∈ s, K i) := by
  rw [← Set.sInter_image]
  exact isCompactSaturated_sInter (by rintro _ ⟨i, hi, rfl⟩; exact hK i hi)

/-- Indexed `iInter` version of `Topology.IsScott.isCompactSaturated_sInter`. -/
theorem isCompactSaturated_iInter {L : Type*} [CompleteLattice L] [TopologicalSpace L]
    [IsScott L Set.univ] {ι : Sort*} (K : ι → Set L)
    (hK : ∀ i, IsCompactSaturated (K i)) :
    IsCompactSaturated (⋂ i, K i) := by
  rw [← Set.sInter_range]
  exact isCompactSaturated_sInter (by rintro _ ⟨i, rfl⟩; exact hK i)

end CompleteLatticeInter

end IsScott

namespace WithScott

/-- Every complete lattice equipped with `Topology.WithScott` is well-filtered. -/
instance instIsWellFilteredSpaceOfCompleteLattice {L : Type*} [CompleteLattice L] :
    IsWellFilteredSpace (WithScott L) :=
  IsScott.isWellFilteredSpace

end WithScott

end Topology

/-! ### 3. Complete Heyting Algebras on `CompactSaturateds` and `NonemptyCompactSaturateds` -/

namespace TopologicalSpace

namespace CompactSaturateds

section OrderDualFrame

/-- Complete lattice instance on `(TopologicalSpace.CompactSaturateds (Topology.WithScott L))ᵒᵈ`
ordered by reverse inclusion. -/
@[instance_reducible]
instance instCompleteLatticeOrderDual {L : Type*} [CompleteLattice L] :
    CompleteLattice (CompactSaturateds (Topology.WithScott L))ᵒᵈ where
  __ := OrderDual.instPartialOrder (CompactSaturateds (Topology.WithScott L))
  top := OrderDual.toDual ⟨∅, isCompactSaturated_empty⟩
  le_top _ := Set.empty_subset _
  bot := OrderDual.toDual ⟨Set.univ, Topology.IsScott.isCompactSaturated_univ⟩
  bot_le _ := Set.subset_univ _
  sup K₁ K₂ := OrderDual.toDual ⟨(K₁.ofDual : Set _) ∩ K₂.ofDual,
    Topology.IsScott.isCompactSaturated_inter
      K₁.ofDual.isCompactSaturated K₂.ofDual.isCompactSaturated⟩
  le_sup_left _ _ := Set.inter_subset_left
  le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  inf K₁ K₂ := OrderDual.toDual ⟨(K₁.ofDual : Set _) ∪ K₂.ofDual,
    K₁.ofDual.isCompactSaturated.union K₂.ofDual.isCompactSaturated⟩
  inf_le_left _ _ := Set.subset_union_left
  inf_le_right _ _ := Set.subset_union_right
  le_inf _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  sSup 𝒮 := OrderDual.toDual ⟨⋂ K ∈ 𝒮, (K.ofDual : Set (Topology.WithScott L)),
    Topology.IsScott.isCompactSaturated_biInter 𝒮
      (fun K ↦ (K.ofDual : Set (Topology.WithScott L))) fun K _ ↦ K.ofDual.isCompactSaturated⟩
  isLUB_sSup _ := ⟨fun _ hK ↦ Set.biInter_subset_of_mem hK,
    fun _ hB ↦ Set.subset_iInter₂ fun _ hK ↦ hB hK⟩
  sInf 𝒮 := OrderDual.toDual
    ⟨⋂ K ∈ {M : (CompactSaturateds (Topology.WithScott L))ᵒᵈ | ∀ N ∈ 𝒮, M ≤ N},
      (K.ofDual : Set (Topology.WithScott L)),
      Topology.IsScott.isCompactSaturated_biInter _
        (fun K : (CompactSaturateds (Topology.WithScott L))ᵒᵈ ↦
          (K.ofDual : Set (Topology.WithScott L)))
        fun K _ ↦ K.ofDual.isCompactSaturated⟩
  isGLB_sInf _ := ⟨fun _ hK ↦ Set.subset_iInter₂ fun _ hM ↦ hM _ hK,
    fun _ hM ↦ Set.biInter_subset_of_mem hM⟩

/-- Underlying set of `sSup 𝒮` in `(CompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_sSup {L : Type*} [CompleteLattice L]
    (𝒮 : Set (CompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((sSup 𝒮).ofDual : Set (Topology.WithScott L)) =
      ⋂ K ∈ 𝒮, (K.ofDual : Set (Topology.WithScott L)) := rfl

/-- Underlying set of `⊤` in `(CompactSaturateds (WithScott L))ᵒᵈ` is `∅`. -/
@[simp]
theorem coe_top {L : Type*} [CompleteLattice L] :
    ((⊤ : (CompactSaturateds (Topology.WithScott L))ᵒᵈ).ofDual :
      Set (Topology.WithScott L)) = ∅ := rfl

/-- Underlying set of `⊥` in `(CompactSaturateds (WithScott L))ᵒᵈ` is `Set.univ`. -/
@[simp]
theorem coe_bot {L : Type*} [CompleteLattice L] :
    ((⊥ : (CompactSaturateds (Topology.WithScott L))ᵒᵈ).ofDual :
      Set (Topology.WithScott L)) = Set.univ := rfl

/-- Underlying set of `K₁ ⊔ K₂` in `(CompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_sup {L : Type*} [CompleteLattice L]
    (K₁ K₂ : (CompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((K₁ ⊔ K₂).ofDual : Set (Topology.WithScott L)) =
      (K₁.ofDual : Set (Topology.WithScott L)) ∩ K₂.ofDual := rfl

/-- Underlying set of `K₁ ⊓ K₂` in `(CompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_inf {L : Type*} [CompleteLattice L]
    (K₁ K₂ : (CompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((K₁ ⊓ K₂).ofDual : Set (Topology.WithScott L)) =
      (K₁.ofDual : Set (Topology.WithScott L)) ∪ K₂.ofDual := rfl

/-- Underlying set of `⨆ i, f i` in `(CompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_iSup {L : Type*} [CompleteLattice L] {ι : Sort*}
    (f : ι → (CompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((⨆ i, f i).ofDual : Set (Topology.WithScott L)) =
      ⋂ i, ((f i).ofDual : Set (Topology.WithScott L)) := by
  rw [iSup, coe_sSup]; ext x; simp

/-- Complete Heyting algebra (`Order.Frame`) structure on
`(TopologicalSpace.CompactSaturateds (Topology.WithScott L))ᵒᵈ` ordered by reverse inclusion. -/
@[instance_reducible]
instance instFrameOrderDual {L : Type*} [CompleteLattice L] :
    Order.Frame (CompactSaturateds (Topology.WithScott L))ᵒᵈ :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun K 𝒮 ↦ by
        rw [orderDual_le_iff, coe_inf, coe_sSup, coe_iSup]
        intro x hx
        simp only [coe_iSup, coe_inf, Set.mem_iInter, Set.mem_union] at hx ⊢
        by_cases hK : x ∈ (K.ofDual : Set (Topology.WithScott L))
        · exact Or.inl hK
        · exact Or.inr fun M hM ↦ (hx M hM).resolve_left hK }

end OrderDualFrame

end CompactSaturateds

namespace NonemptyCompactSaturateds

section OrderDualFrame

/-- Every nonempty compact saturated subset of `Topology.WithScott L` contains `⊤`. -/
theorem top_mem {L : Type*} [CompleteLattice L]
    (Q : NonemptyCompactSaturateds (Topology.WithScott L)) :
    (⊤ : Topology.WithScott L) ∈ Q := by
  obtain ⟨x, hx⟩ := Q.nonempty'
  have hsp : (⊤ : Topology.WithScott L) ⤳ x :=
    specializes_iff_mem_closure.mpr
      (by rw [Topology.IsScott.closure_singleton]; exact le_top)
  exact Q.stableUnderGeneralization hsp hx

/-- Complete lattice instance on
`(TopologicalSpace.NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ` ordered by reverse
inclusion. -/
@[instance_reducible]
instance instCompleteLatticeOrderDual {L : Type*} [CompleteLattice L] :
    CompleteLattice (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ where
  __ := OrderDual.instPartialOrder (NonemptyCompactSaturateds (Topology.WithScott L))
  top := OrderDual.toDual ⟨{(⊤ : Topology.WithScott L)}, Set.singleton_nonempty _,
    Topology.IsScott.isCompactSaturated_singleton_top⟩
  le_top Q := Set.singleton_subset_iff.mpr Q.ofDual.top_mem
  bot := OrderDual.toDual ⟨Set.univ, ⟨⊤, Set.mem_univ _⟩,
    Topology.IsScott.isCompactSaturated_univ⟩
  bot_le _ := Set.subset_univ _
  sup Q₁ Q₂ := OrderDual.toDual ⟨(Q₁.ofDual : Set _) ∩ Q₂.ofDual,
    ⟨⊤, Q₁.ofDual.top_mem, Q₂.ofDual.top_mem⟩,
    Topology.IsScott.isCompactSaturated_inter
      Q₁.ofDual.isCompactSaturated Q₂.ofDual.isCompactSaturated⟩
  le_sup_left _ _ := Set.inter_subset_left
  le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  inf Q₁ Q₂ := OrderDual.toDual ⟨(Q₁.ofDual : Set _) ∪ Q₂.ofDual,
    Q₁.ofDual.nonempty'.mono Set.subset_union_left,
    Q₁.ofDual.isCompactSaturated.union Q₂.ofDual.isCompactSaturated⟩
  inf_le_left _ _ := Set.subset_union_left
  inf_le_right _ _ := Set.subset_union_right
  le_inf _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  sSup 𝒮 := OrderDual.toDual ⟨⋂ Q ∈ 𝒮, (Q.ofDual : Set (Topology.WithScott L)),
    ⟨⊤, Set.mem_iInter₂.mpr fun Q _ ↦ Q.ofDual.top_mem⟩,
    Topology.IsScott.isCompactSaturated_biInter 𝒮
      (fun Q ↦ (Q.ofDual : Set (Topology.WithScott L))) fun Q _ ↦ Q.ofDual.isCompactSaturated⟩
  isLUB_sSup _ := ⟨fun _ hQ ↦ Set.biInter_subset_of_mem hQ,
    fun _ hB ↦ Set.subset_iInter₂ fun _ hQ ↦ hB hQ⟩
  sInf 𝒮 := OrderDual.toDual
    ⟨⋂ Q ∈ {M : (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ | ∀ N ∈ 𝒮, M ≤ N},
      (Q.ofDual : Set (Topology.WithScott L)),
      ⟨⊤, Set.mem_iInter₂.mpr fun Q _ ↦ Q.ofDual.top_mem⟩,
      Topology.IsScott.isCompactSaturated_biInter _
        (fun Q : (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ ↦
          (Q.ofDual : Set (Topology.WithScott L)))
        fun Q _ ↦ Q.ofDual.isCompactSaturated⟩
  isGLB_sInf _ := ⟨fun _ hQ ↦ Set.subset_iInter₂ fun _ hM ↦ hM _ hQ,
    fun _ hM ↦ Set.biInter_subset_of_mem hM⟩

/-- Underlying set of `sSup 𝒮` in `(NonemptyCompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_sSup {L : Type*} [CompleteLattice L]
    (𝒮 : Set (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((sSup 𝒮).ofDual : Set (Topology.WithScott L)) =
      ⋂ Q ∈ 𝒮, (Q.ofDual : Set (Topology.WithScott L)) := rfl

/-- Underlying set of `⊤` in `(NonemptyCompactSaturateds (WithScott L))ᵒᵈ` is `{⊤}`. -/
@[simp]
theorem coe_top {L : Type*} [CompleteLattice L] :
    ((⊤ : (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ).ofDual :
      Set (Topology.WithScott L)) = {(⊤ : Topology.WithScott L)} := rfl

/-- Underlying set of `⊥` in `(NonemptyCompactSaturateds (WithScott L))ᵒᵈ` is `Set.univ`. -/
@[simp]
theorem coe_bot {L : Type*} [CompleteLattice L] :
    ((⊥ : (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ).ofDual :
      Set (Topology.WithScott L)) = Set.univ := rfl

/-- Underlying set of `Q₁ ⊔ Q₂` in `(NonemptyCompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_sup {L : Type*} [CompleteLattice L]
    (Q₁ Q₂ : (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((Q₁ ⊔ Q₂).ofDual : Set (Topology.WithScott L)) =
      (Q₁.ofDual : Set (Topology.WithScott L)) ∩ Q₂.ofDual := rfl

/-- Underlying set of `Q₁ ⊓ Q₂` in `(NonemptyCompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_inf {L : Type*} [CompleteLattice L]
    (Q₁ Q₂ : (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((Q₁ ⊓ Q₂).ofDual : Set (Topology.WithScott L)) =
      (Q₁.ofDual : Set (Topology.WithScott L)) ∪ Q₂.ofDual := rfl

/-- Underlying set of `⨆ i, f i` in `(NonemptyCompactSaturateds (WithScott L))ᵒᵈ`. -/
@[simp, grind =]
theorem coe_iSup {L : Type*} [CompleteLattice L] {ι : Sort*}
    (f : ι → (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ) :
    ((⨆ i, f i).ofDual : Set (Topology.WithScott L)) =
      ⋂ i, ((f i).ofDual : Set (Topology.WithScott L)) := by
  rw [iSup, coe_sSup]; ext x; simp

/-- Complete Heyting algebra (`Order.Frame`) structure on
`(TopologicalSpace.NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ` ordered by reverse
inclusion. -/
@[instance_reducible]
instance instFrameOrderDual {L : Type*} [CompleteLattice L] :
    Order.Frame (NonemptyCompactSaturateds (Topology.WithScott L))ᵒᵈ :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun Q 𝒮 ↦ by
        rw [orderDual_le_iff, coe_inf, coe_sSup, coe_iSup]
        intro x hx
        simp only [coe_iSup, coe_inf, Set.mem_iInter, Set.mem_union] at hx ⊢
        by_cases hQ : x ∈ (Q.ofDual : Set (Topology.WithScott L))
        · exact Or.inl hQ
        · exact Or.inr fun M hM ↦ (hx M hM).resolve_left hQ }

end OrderDualFrame

end NonemptyCompactSaturateds

end TopologicalSpace

/-! ### 4. `[Nontrivial]` Positive and Sharpness Witnesses -/

namespace Topology

/-- Positive `[Nontrivial]` witness: `Topology.WithScott Prop` is well-filtered. -/
theorem isWellFilteredSpace_withScott_prop : IsWellFilteredSpace (WithScott Prop) :=
  inferInstance

/-- Positive `[Nontrivial]` witness: `Topology.WithScott (Set ℕ)` is well-filtered. -/
theorem isWellFilteredSpace_withScott_set_nat : IsWellFilteredSpace (WithScott (Set ℕ)) :=
  inferInstance

/-- Sharpness `[Nontrivial]` witness: `(CompactSaturateds (Topology.WithScott Prop))ᵒᵈ` is a
nontrivial non-Boolean complete Heyting algebra (`Order.Frame`), witnessed by `{True}`. -/
theorem exists_not_sup_compl_eq_top_compactSaturateds_prop :
    ∃ K : (CompactSaturateds (WithScott Prop))ᵒᵈ, K ⊔ Kᶜ ≠ ⊤ := by
  let S : Set (WithScott Prop) := {p : WithScott Prop | WithScott.ofScott p}
  have hS : IsCompactSaturated S :=
    ⟨isCompact_of_finite_subcover fun U _ hcov ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (show WithScott.toScott True ∈ S from trivial))
      classical
      refine ⟨{i}, fun p hp ↦ Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, ?_⟩⟩
      have hpeq : p = WithScott.toScott True := propext ⟨fun _ ↦ trivial, fun _ ↦ hp⟩
      exact hpeq ▸ hi,
     fun p q hpq hp ↦ by
      have hpq' : p ≤ q := by
        simpa [IsScott.closure_singleton] using specializes_iff_mem_closure.mp hpq
      exact hpq' hp⟩
  let K : (CompactSaturateds (WithScott Prop))ᵒᵈ := OrderDual.toDual ⟨S, hS⟩
  refine ⟨K, fun htop ↦ ?_⟩
  have hcompl : Kᶜ = ⊥ := by
    refine le_antisymm (sSup_le fun M hM ↦ ?_) bot_le
    have hdisj : M ⊓ K = ⊥ := le_bot_iff.mp hM
    have hsub : (Set.univ : Set (WithScott Prop)) ⊆
        (M.ofDual : Set (WithScott Prop)) ∪ K.ofDual := by
      have heq := congrArg (fun X : (CompactSaturateds (WithScott Prop))ᵒᵈ ↦
        (X.ofDual : Set (WithScott Prop))) hdisj
      simpa only [CompactSaturateds.coe_inf, CompactSaturateds.coe_bot] using heq.symm.subset
    have hfalseM : WithScott.toScott False ∈ M.ofDual :=
      (hsub (Set.mem_univ (WithScott.toScott False))).resolve_right (fun hf ↦ hf)
    have hMup : IsUpperSet (M.ofDual : Set (WithScott Prop)) := fun p q hpq hpM ↦
      M.ofDual.stableUnderGeneralization
        (specializes_iff_mem_closure.mpr (by rw [IsScott.closure_singleton]; exact hpq)) hpM
    exact fun p _ ↦ hMup (show WithScott.toScott False ≤ p from False.elim) hfalseM
  rw [hcompl, sup_bot_eq] at htop
  have htrue : WithScott.toScott True ∈
      ((⊤ : (CompactSaturateds (WithScott Prop))ᵒᵈ).ofDual : Set (WithScott Prop)) := by
    rw [← htop]; exact trivial
  exact htrue

/-- Sharpness `[Nontrivial]` witness: `(NonemptyCompactSaturateds (Topology.WithScott (Set ℕ)))ᵒᵈ`
is a nontrivial non-Boolean complete Heyting algebra (`Order.Frame`), witnessed by the principal
upward saturation of `{0}`. -/
theorem exists_not_sup_compl_eq_top_nonemptyCompactSaturateds_set_nat :
    ∃ Q : (NonemptyCompactSaturateds (WithScott (Set ℕ)))ᵒᵈ, Q ⊔ Qᶜ ≠ ⊤ := by
  let x₀ : WithScott (Set ℕ) := WithScott.toScott ({0} : Set ℕ)
  let Q : (NonemptyCompactSaturateds (WithScott (Set ℕ)))ᵒᵈ :=
    OrderDual.toDual (NonemptyCompactSaturateds.principal x₀)
  refine ⟨Q, fun htop ↦ ?_⟩
  have hcompl : Qᶜ = ⊥ := by
    refine le_antisymm (sSup_le fun M hM ↦ ?_) bot_le
    have hdisj : M ⊓ Q = ⊥ := le_bot_iff.mp hM
    have hsub : (Set.univ : Set (WithScott (Set ℕ))) ⊆
        (M.ofDual : Set (WithScott (Set ℕ))) ∪ Q.ofDual := by
      have heq := congrArg (fun X : (NonemptyCompactSaturateds (WithScott (Set ℕ)))ᵒᵈ ↦
        (X.ofDual : Set (WithScott (Set ℕ)))) hdisj
      simpa only [NonemptyCompactSaturateds.coe_inf, NonemptyCompactSaturateds.coe_bot] using
        heq.symm.subset
    have hempM : WithScott.toScott (∅ : Set ℕ) ∈ M.ofDual := by
      refine (hsub (Set.mem_univ (WithScott.toScott (∅ : Set ℕ)))).resolve_right fun hempQ ↦ ?_
      dsimp only [Q] at hempQ
      rw [OrderDual.ofDual_toDual, NonemptyCompactSaturateds.coe_principal] at hempQ
      have hsp : WithScott.toScott (∅ : Set ℕ) ⤳ x₀ :=
        specializes_iff_forall_open.mpr fun U hU hx₀U ↦
          subset_nhdsKer_iff.mp (Set.singleton_subset_iff.mpr hempQ) U hU
            (Set.singleton_subset_iff.mpr hx₀U) (Set.mem_singleton _)
      have hle : x₀ ≤ WithScott.toScott (∅ : Set ℕ) := by
        simpa [IsScott.closure_singleton] using specializes_iff_mem_closure.mp hsp
      exact hle (Set.mem_singleton 0)
    have hMup : IsUpperSet (M.ofDual : Set (WithScott (Set ℕ))) := fun A B hAB hAM ↦
      M.ofDual.stableUnderGeneralization
        (specializes_iff_mem_closure.mpr (by rw [IsScott.closure_singleton]; exact hAB)) hAM
    exact fun A _ ↦ hMup (Set.empty_subset _) hempM
  rw [hcompl, sup_bot_eq] at htop
  have hx₀Q : x₀ ∈ (Q.ofDual : Set (WithScott (Set ℕ))) := by
    dsimp only [Q]
    rw [OrderDual.ofDual_toDual, NonemptyCompactSaturateds.coe_principal]
    exact subset_nhdsKer (Set.mem_singleton x₀)
  rw [htop, NonemptyCompactSaturateds.coe_top, Set.mem_singleton_iff] at hx₀Q
  have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := by
    have h1' : (1 : ℕ) ∈ WithScott.ofScott x₀ := hx₀Q ▸ Set.mem_univ (1 : ℕ)
    exact h1'
  simp at h1

end Topology
