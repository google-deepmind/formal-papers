module

public import PaperLib.Topology.Constructions.Sym.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Rat
public import TauCeti.Data.Sym.Crosses
public import TauCeti.Data.Sym.Sym2

import PaperLib.Topology.Constructions.Sym.Incidence

/-!
# Topology of the Symmetric Square and Its Bridge Homeomorphism

For a topological space `α`, the symmetric square `Sym2 α = Quot (Sym2.Rel α)` carries the quotient
topology (`instTopologicalSpaceQuot`) coinduced along the unordered-pair projection
`fun p : α × α ↦ s(p.1, p.2)` from the product topology on `α × α`.

This module develops the topological API of `Sym2 α` and bridges it to the general-degree symmetric
power `Sym α 2` (`PaperLib.Topology.Constructions.Sym.Basic`,
`PaperLib.Topology.Constructions.Sym.Incidence`) on top of `TauCeti.Data.Sym.Sym2` and
`TauCeti.Data.Sym.Crosses`:

1. **Quotient topology, saturation, and properness**: coordinate-swap formulas for the saturation
   and point-fibres of `fun p : α × α ↦ s(p.1, p.2)`, universal continuity and `Sym2.lift` descent,
   and proof that the unordered-pair projection is open, closed, an open quotient map, and
   Bourbaki-proper.
2. **Bridge homeomorphism `Sym2 α ≃ₜ Sym α 2` and naturality**: `PaperLib.Sym2.equivSymHomeomorph`
   lifting `Sym2.equivSym α`, membership preservation, naturality with respect to `Sym2.map` /
   `Sym.map` and `Sym2.diag` / `Sym.replicate 2`, and the induced homeomorphism
   `PaperLib.Sym2.homeomorphCongr` lifting `Sym2.equivCongr`.
3. **Functoriality and diagonal on `Sym2`**: full equivalences for continuity, openness,
   topological inducingness, topological/open/closed embeddings, and properness of `Sym2.map f`,
   together with unconditional topological embedding of `Sym2.diag` and Hausdorff characterizations
   of closedness of `Set.range Sym2.diag` and `{p : Sym2 α | p.IsDiag}`.
4. **Bilateral incidence, cut-crossing loci, and inherited invariants**: openness and closedness of
   unilateral (`{p | ∃ x ∈ p, x ∈ U}`) and bilateral
   (`{p | (∃ x ∈ p, x ∈ U) ∧ (∃ y ∈ p, y ∈ V)}`) incidence loci, closure upper bound and clopen
   invariance for `{p : Sym2 α | p.Crosses S}`, and equivalences/instances for compactness,
   discreteness, `T₁`, `T₂`, connectedness, separability, and path-connectedness.

## Main declarations

- `PaperLib.Sym2.preimage_image_mk`, `PaperLib.Sym2.preimage_image_mk_eq_union_image_swap`,
  `PaperLib.Sym2.preimage_mk_singleton`: swap-saturation and two-point fibre formulas for
  `fun p : α × α ↦ s(p.1, p.2)`.
- `PaperLib.Sym2.continuous_mk`, `PaperLib.Continuous.sym2Mk`, `PaperLib.Sym2.isQuotientMap_mk`,
  `PaperLib.Sym2.continuous_iff_comp_mk`, `PaperLib.Sym2.continuous_lift`,
  `PaperLib.Sym2.isOpenMap_mk`, `PaperLib.Sym2.isClosedMap_mk`,
  `PaperLib.Sym2.isOpenQuotientMap_mk`, `PaperLib.Sym2.isProperMap_mk`: quotient-map and properness
  API for the symmetric square projection.
- `PaperLib.Sym2.equivSymHomeomorph`, `PaperLib.Sym2.equivSymHomeomorph_mk`,
  `PaperLib.Sym2.equivSymHomeomorph_symm_ofFn`, `PaperLib.Sym2.mem_equivSymHomeomorph`,
  `PaperLib.Sym2.equivSymHomeomorph_map`, `PaperLib.Sym2.equivSymHomeomorph_diag`,
  `PaperLib.Sym2.homeomorphCongr`, `PaperLib.Sym2.equivSymHomeomorph_homeomorphCongr`: canonical
  homeomorphism `Sym2 α ≃ₜ Sym α 2`, functorial homeomorphism `Sym2 α ≃ₜ Sym2 β`, and naturality
  identities.
- `PaperLib.Sym2.continuous_map`, `PaperLib.Sym2.continuous_map_iff`,
  `PaperLib.Sym2.isOpenMap_map`, `PaperLib.Sym2.isOpenMap_map_iff`,
  `PaperLib.Sym2.isInducing_map`, `PaperLib.Sym2.isInducing_map_iff`,
  `PaperLib.Sym2.isEmbedding_map`, `PaperLib.Sym2.isEmbedding_map_iff`,
  `PaperLib.Sym2.isOpenEmbedding_map`, `PaperLib.Sym2.isOpenEmbedding_map_iff`,
  `PaperLib.Sym2.isClosedEmbedding_map`, `PaperLib.Sym2.isClosedEmbedding_map_iff`,
  `PaperLib.Sym2.isProperMap_map`, `PaperLib.Sym2.isProperMap_map_iff`: preservation and reflection
  of topological morphism classes by `Sym2.map`.
- `PaperLib.Sym2.continuous_diag`, `PaperLib.Sym2.isInducing_diag`,
  `PaperLib.Sym2.isEmbedding_diag`, `PaperLib.Sym2.isClosedEmbedding_diag`,
  `PaperLib.Sym2.isProperMap_diag`, `PaperLib.Sym2.isClosed_range_diag_iff`,
  `PaperLib.Sym2.isClosed_setOf_isDiag_iff`, `PaperLib.Sym2.isClosedEmbedding_diag_iff`:
  topological properties of `Sym2.diag` and Hausdorff characterizations of the diagonal locus.
- `PaperLib.Sym2.isOpen_setOf_exists_mem`, `PaperLib.Sym2.isClosed_setOf_exists_mem`,
  `PaperLib.Sym2.isOpen_setOf_mem_and_mem`, `PaperLib.Sym2.isClosed_setOf_mem_and_mem`,
  `PaperLib.Sym2.closure_setOf_crosses_subset`, `PaperLib.Sym2.isOpen_setOf_crosses`,
  `PaperLib.Sym2.isClosed_setOf_crosses`, `PaperLib.Sym2.isClopen_setOf_crosses`:
  unilateral/bilateral incidence loci and cut-crossing loci.
- `PaperLib.Sym2.instCompactSpace`, `PaperLib.Sym2.compactSpace_iff`,
  `PaperLib.Sym2.instDiscreteTopology`, `PaperLib.Sym2.discreteTopology_iff`,
  `PaperLib.Sym2.instT1Space`, `PaperLib.Sym2.t1Space_iff`, `PaperLib.Sym2.instT2Space`,
  `PaperLib.Sym2.t2Space_iff`, `PaperLib.Sym2.instConnectedSpace`,
  `PaperLib.Sym2.connectedSpace_iff`, `PaperLib.Sym2.instSeparableSpace`,
  `PaperLib.Sym2.separableSpace_iff`, `PaperLib.Sym2.instPathConnectedSpace`: topological
  invariants on `Sym2 α`.
- `PaperLib.Sym2.exists_crosses_iio_rat_closure_not_crosses`: domain-authentic witness on `ℚ`
  exhibiting crossing and non-crossing pairs for `Set.Iio (0 : ℚ)` and strict non-closedness of the
  cut-crossing locus when the cut is not clopen.
-/

public section

open Topology

namespace PaperLib

namespace Sym2

open _root_.Sym2

/-! ### Saturation and point-fibres of the unordered-pair projection -/

section Saturation

variable {α : Type*}

/-- The saturation of `s : Set (α × α)` under the unordered-pair projection
`fun p : α × α ↦ s(p.1, p.2)` equals `s ∪ Prod.swap ⁻¹' s`. -/
theorem preimage_image_mk (s : Set (α × α)) :
    (fun p : α × α ↦ s(p.1, p.2)) ⁻¹' ((fun p : α × α ↦ s(p.1, p.2)) '' s) =
      s ∪ Prod.swap ⁻¹' s := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, Prod.exists, Sym2.eq_iff,
    Prod.swap_prod_mk]
  constructor
  · rintro ⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (hab | hba)
    · exact ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, a, hba, Or.inr ⟨rfl, rfl⟩⟩

/-- The saturation of `s : Set (α × α)` under the unordered-pair projection
`fun p : α × α ↦ s(p.1, p.2)` equals `s ∪ Prod.swap '' s`. -/
theorem preimage_image_mk_eq_union_image_swap (s : Set (α × α)) :
    (fun p : α × α ↦ s(p.1, p.2)) ⁻¹' ((fun p : α × α ↦ s(p.1, p.2)) '' s) =
      s ∪ Prod.swap '' s := by
  rw [preimage_image_mk, ← congrFun Set.image_swap_eq_preimage_swap s]

/-- The fibre of `fun p : α × α ↦ s(p.1, p.2)` over `s(a, b)` consists of `(a, b)` and `(b, a)`. -/
theorem preimage_mk_singleton (a b : α) :
    (fun p : α × α ↦ s(p.1, p.2)) ⁻¹' {s(a, b)} = {(a, b), (b, a)} :=
  Sym2.mk_fiber a b

end Saturation

/-! ### Quotient topology and properness of the unordered-pair projection -/

section QuotientMap

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- The canonical unordered-pair projection `fun p : α × α ↦ s(p.1, p.2)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous fun p : α × α ↦ s(p.1, p.2) :=
  continuous_quot_mk

/-- The unordered-pair projection `fun p : α × α ↦ s(p.1, p.2)` is a topological quotient map. -/
theorem isQuotientMap_mk : Topology.IsQuotientMap fun p : α × α ↦ s(p.1, p.2) :=
  isQuotientMap_quot_mk

/-- A map `g : Sym2 α → β` is continuous if and only if its composition with the unordered-pair
projection `p ↦ g s(p.1, p.2)` is continuous on `α × α`. -/
theorem continuous_iff_comp_mk {g : Sym2 α → β} :
    Continuous g ↔ Continuous fun p : α × α ↦ g s(p.1, p.2) :=
  isQuotientMap_mk.continuous_iff

/-- `Sym2.lift f : Sym2 α → β` is continuous if and only if the uncurried symmetric map
`Function.uncurry f.1 : α × α → β` is continuous. -/
theorem continuous_lift {f : {f : α → α → β // ∀ a b, f a b = f b a}} :
    Continuous (Sym2.lift f) ↔ Continuous (Function.uncurry f.val) :=
  continuous_iff_comp_mk

/-- The unordered-pair projection `fun p : α × α ↦ s(p.1, p.2)` is an open map. -/
theorem isOpenMap_mk : IsOpenMap fun p : α × α ↦ s(p.1, p.2) := fun s hs ↦ by
  rw [← isQuotientMap_mk.isCoinducing.isOpen_preimage, preimage_image_mk]
  exact hs.union (hs.preimage continuous_swap)

/-- The unordered-pair projection `fun p : α × α ↦ s(p.1, p.2)` is a closed map. -/
theorem isClosedMap_mk : IsClosedMap fun p : α × α ↦ s(p.1, p.2) := fun s hs ↦ by
  rw [← isQuotientMap_mk.isCoinducing.isClosed_preimage, preimage_image_mk]
  exact hs.union (hs.preimage continuous_swap)

/-- The unordered-pair projection `fun p : α × α ↦ s(p.1, p.2)` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap fun p : α × α ↦ s(p.1, p.2) :=
  .of_isOpenMap_isQuotientMap isOpenMap_mk isQuotientMap_mk

/-- The unordered-pair projection `fun p : α × α ↦ s(p.1, p.2)` is a Bourbaki-proper map. -/
theorem isProperMap_mk : IsProperMap fun p : α × α ↦ s(p.1, p.2) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_mk, isClosedMap_mk, fun q ↦ ?_⟩
  induction q using Sym2.ind with
  | _ a b =>
    rw [preimage_mk_singleton]
    exact ((Set.finite_singleton (b, a)).insert (a, b)).isCompact

end QuotientMap

end Sym2

/-- Forming the unordered pair `x ↦ s(f x, g x)` of two continuous maps `f, g : X → α` is
continuous. -/
theorem Continuous.sym2Mk {α : Type*} [TopologicalSpace α] {X : Type*} [TopologicalSpace X]
    {f g : X → α} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ s(f x, g x) :=
  Sym2.continuous_mk.comp (hf.prodMk hg)

namespace Sym2

open _root_.Sym2

/-! ### Bridge homeomorphism `Sym2 α ≃ₜ Sym α 2` and naturality -/

section BridgeHomeomorph

/-- The canonical homeomorphism `Sym2 α ≃ₜ Sym α 2` identifying the symmetric square with the
degree-two symmetric power via `s(a, b) ↦ Sym.ofFn ![a, b]`. -/
@[expose]
def equivSymHomeomorph (α : Type*) [TopologicalSpace α] : Sym2 α ≃ₜ Sym α 2 where
  toEquiv := Sym2.equivSym α
  continuous_toFun := by
    change Continuous ⇑(Sym2.equivSym α)
    rw [continuous_iff_comp_mk]
    have h : (fun p : α × α ↦ Sym2.equivSym α s(p.1, p.2)) =
        Sym.ofFn ∘ fun p : α × α ↦ ![p.1, p.2] := by
      funext ⟨a, b⟩
      apply Sym.coe_injective
      rw [Function.comp_apply, Sym.coe_ofFn]
      rfl
    rw [h]
    exact Sym.continuous_ofFn.comp
      (continuous_pi <| Fin.cases continuous_fst <| Fin.cases continuous_snd fun i ↦ i.elim0)
  continuous_invFun := by
    change Continuous ⇑(Sym2.equivSym α).symm
    rw [Sym.continuous_iff_comp_ofFn]
    have h : ⇑(Sym2.equivSym α).symm ∘ (Sym.ofFn : (Fin 2 → α) → Sym α 2) =
        fun f : Fin 2 → α ↦ s(f 0, f 1) := by
      funext f
      apply (Sym2.equivSym α).injective
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      apply Sym.coe_injective
      rw [Sym.coe_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      rfl
    rw [h]
    exact PaperLib.Continuous.sym2Mk (continuous_apply 0) (continuous_apply 1)

/-- Definitional unfolding of `PaperLib.Sym2.equivSymHomeomorph`. -/
theorem equivSymHomeomorph_def (α : Type*) [TopologicalSpace α] :
    equivSymHomeomorph α =
      ⟨Sym2.equivSym α, (equivSymHomeomorph α).continuous_toFun,
        (equivSymHomeomorph α).continuous_invFun⟩ := by
  rfl

/-- The underlying equivalence of `PaperLib.Sym2.equivSymHomeomorph α` is `Sym2.equivSym α`. -/
@[simp, grind =]
theorem equivSymHomeomorph_toEquiv (α : Type*) [TopologicalSpace α] :
    (equivSymHomeomorph α).toEquiv = Sym2.equivSym α := by
  rfl

/-- `PaperLib.Sym2.equivSymHomeomorph α` sends `s(a, b)` to `Sym.ofFn ![a, b]`. -/
@[simp, grind =]
theorem equivSymHomeomorph_mk {α : Type*} [TopologicalSpace α] (a b : α) :
    equivSymHomeomorph α s(a, b) = Sym.ofFn ![a, b] := by
  apply Sym.coe_injective
  rw [Sym.coe_ofFn]
  rfl

/-- The inverse `(PaperLib.Sym2.equivSymHomeomorph α).symm` sends `Sym.ofFn f` to
`s(f 0, f 1)`. -/
@[simp, grind =]
theorem equivSymHomeomorph_symm_ofFn {α : Type*} [TopologicalSpace α] (f : Fin 2 → α) :
    (equivSymHomeomorph α).symm (Sym.ofFn f) = s(f 0, f 1) := by
  apply (equivSymHomeomorph α).injective
  rw [Homeomorph.apply_symm_apply, equivSymHomeomorph_mk]
  apply Sym.coe_injective
  rw [Sym.coe_ofFn, Sym.coe_ofFn, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

/-- `PaperLib.Sym2.equivSymHomeomorph` preserves element membership. -/
@[simp, grind =]
theorem mem_equivSymHomeomorph {α : Type*} [TopologicalSpace α] {x : α} {p : Sym2 α} :
    x ∈ equivSymHomeomorph α p ↔ x ∈ p := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [equivSymHomeomorph_mk, Sym.mem_ofFn, Sym2.mem_iff, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]

/-- Naturality of `PaperLib.Sym2.equivSymHomeomorph` with respect to `Sym2.map` and `Sym.map`. -/
theorem equivSymHomeomorph_map {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (p : Sym2 α) :
    equivSymHomeomorph β (Sym2.map f p) = Sym.map f (equivSymHomeomorph α p) := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, equivSymHomeomorph_mk, equivSymHomeomorph_mk, Sym.map_ofFn]
    congr 1
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rfl

/-- `PaperLib.Sym2.equivSymHomeomorph` intertwines `Sym2.diag` with `Sym.replicate 2`. -/
theorem equivSymHomeomorph_diag {α : Type*} [TopologicalSpace α] (a : α) :
    equivSymHomeomorph α (Sym2.diag a) = Sym.replicate 2 a := by
  change equivSymHomeomorph α s(a, a) = Sym.replicate 2 a
  rw [equivSymHomeomorph_mk, PaperLib.Sym.replicate_eq_ofFn]
  congr 1
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rfl

end BridgeHomeomorph

/-! ### Functoriality, `homeomorphCongr`, and the diagonal on `Sym2` -/

section MapFunctoriality

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

private lemma map_eq_comp_equivSymHomeomorph (f : α → β) :
    (Sym2.map f : Sym2 α → Sym2 β) =
      ⇑(equivSymHomeomorph β).symm ∘ (Sym.map f : Sym α 2 → Sym β 2) ∘ ⇑(equivSymHomeomorph α) := by
  funext p
  rw [Function.comp_apply, Function.comp_apply, ← equivSymHomeomorph_map,
    Homeomorph.symm_apply_apply]

/-- `Sym2.map f : Sym2 α → Sym2 β` is continuous if and only if `f : α → β` is continuous. -/
theorem continuous_map_iff {f : α → β} :
    Continuous (Sym2.map f) ↔ Continuous f := by
  rw [map_eq_comp_equivSymHomeomorph, (equivSymHomeomorph β).symm.comp_continuous_iff,
    (equivSymHomeomorph α).comp_continuous_iff', PaperLib.Sym.continuous_map_succ_iff]

/-- The symmetric square of a continuous map is continuous. -/
@[continuity, fun_prop]
theorem continuous_map {f : α → β} (hf : Continuous f) :
    Continuous (Sym2.map f) :=
  continuous_map_iff.mpr hf

/-- `Sym2.map f : Sym2 α → Sym2 β` is an open map if and only if `f : α → β` is an open map. -/
theorem isOpenMap_map_iff {f : α → β} :
    IsOpenMap (Sym2.map f) ↔ IsOpenMap f := by
  rw [map_eq_comp_equivSymHomeomorph, (equivSymHomeomorph β).symm.comp_isOpenMap_iff,
    (equivSymHomeomorph α).comp_isOpenMap_iff', PaperLib.Sym.isOpenMap_map_succ_iff]

/-- The symmetric square of an open map is an open map. -/
theorem isOpenMap_map {f : α → β} (hf : IsOpenMap f) :
    IsOpenMap (Sym2.map f) :=
  isOpenMap_map_iff.mpr hf

/-- `Sym2.map f : Sym2 α → Sym2 β` is topologically inducing if and only if `f : α → β` is
topologically inducing. -/
theorem isInducing_map_iff {f : α → β} :
    Topology.IsInducing (Sym2.map f) ↔ Topology.IsInducing f := by
  rw [map_eq_comp_equivSymHomeomorph, (equivSymHomeomorph β).symm.isInducing.of_comp_iff,
    ← PaperLib.Sym.isInducing_map_succ_iff (f := f) (n := 1)]
  exact ⟨fun h ↦ by
      simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id]
        using h.comp (equivSymHomeomorph α).symm.isInducing,
    fun h ↦ h.comp (equivSymHomeomorph α).isInducing⟩

/-- The symmetric square of a topologically inducing map is topologically inducing. -/
theorem isInducing_map {f : α → β} (hf : Topology.IsInducing f) :
    Topology.IsInducing (Sym2.map f) :=
  isInducing_map_iff.mpr hf

/-- `Sym2.map f : Sym2 α → Sym2 β` is a topological embedding if and only if `f : α → β` is a
topological embedding. -/
theorem isEmbedding_map_iff {f : α → β} :
    Topology.IsEmbedding (Sym2.map f) ↔ Topology.IsEmbedding f := by
  rw [map_eq_comp_equivSymHomeomorph, (equivSymHomeomorph β).symm.comp_isEmbedding_iff,
    (equivSymHomeomorph α).isEmbedding_comp_iff, PaperLib.Sym.isEmbedding_map_succ_iff]

/-- The symmetric square of a topological embedding is a topological embedding. -/
theorem isEmbedding_map {f : α → β} (hf : Topology.IsEmbedding f) :
    Topology.IsEmbedding (Sym2.map f) :=
  isEmbedding_map_iff.mpr hf

/-- `Sym2.map f : Sym2 α → Sym2 β` is an open embedding if and only if `f : α → β` is an open
embedding. -/
theorem isOpenEmbedding_map_iff {f : α → β} :
    Topology.IsOpenEmbedding (Sym2.map f) ↔ Topology.IsOpenEmbedding f := by
  rw [map_eq_comp_equivSymHomeomorph, (equivSymHomeomorph β).symm.comp_isOpenEmbedding_iff,
    (equivSymHomeomorph α).isOpenEmbedding_comp_iff, PaperLib.Sym.isOpenEmbedding_map_succ_iff]

/-- The symmetric square of an open embedding is an open embedding. -/
theorem isOpenEmbedding_map {f : α → β} (hf : Topology.IsOpenEmbedding f) :
    Topology.IsOpenEmbedding (Sym2.map f) :=
  isOpenEmbedding_map_iff.mpr hf

/-- `Sym2.map f : Sym2 α → Sym2 β` is a closed embedding if and only if `f : α → β` is a closed
embedding. -/
theorem isClosedEmbedding_map_iff {f : α → β} :
    Topology.IsClosedEmbedding (Sym2.map f) ↔ Topology.IsClosedEmbedding f := by
  rw [map_eq_comp_equivSymHomeomorph, (equivSymHomeomorph β).symm.comp_isClosedEmbedding_iff,
    (equivSymHomeomorph α).isClosedEmbedding_comp_iff, PaperLib.Sym.isClosedEmbedding_map_succ_iff]

/-- The symmetric square of a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_map {f : α → β} (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding (Sym2.map f) :=
  isClosedEmbedding_map_iff.mpr hf

/-- `Sym2.map f : Sym2 α → Sym2 β` is a Bourbaki-proper map if and only if `f : α → β` is a
Bourbaki-proper map. -/
theorem isProperMap_map_iff {f : α → β} :
    IsProperMap (Sym2.map f) ↔ IsProperMap f := by
  rw [map_eq_comp_equivSymHomeomorph, ← PaperLib.Sym.isProperMap_map_succ_iff (f := f) (n := 1)]
  refine ⟨fun h ↦ ?_,
    fun h ↦ (equivSymHomeomorph β).symm.isProperMap.comp
      (h.comp (equivSymHomeomorph α).isProperMap)⟩
  have h1 : IsProperMap ((Sym.map f : Sym α 2 → Sym β 2) ∘ ⇑(equivSymHomeomorph α)) := by
    simpa only [← Function.comp_assoc, Homeomorph.self_comp_symm, Function.id_comp] using
      (equivSymHomeomorph β).isProperMap.comp h
  simpa only [Function.comp_assoc, Homeomorph.self_comp_symm, Function.comp_id] using
    h1.comp (equivSymHomeomorph α).symm.isProperMap

/-- The symmetric square of a Bourbaki-proper map is a Bourbaki-proper map. -/
theorem isProperMap_map {f : α → β} (hf : IsProperMap f) :
    IsProperMap (Sym2.map f) :=
  isProperMap_map_iff.mpr hf

end MapFunctoriality

section HomeomorphCongr

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

/-- A homeomorphism `e : α ≃ₜ β` induces a homeomorphism `Sym2 α ≃ₜ Sym2 β` lifting
`Sym2.equivCongr e.toEquiv`. -/
@[expose]
def homeomorphCongr (e : α ≃ₜ β) : Sym2 α ≃ₜ Sym2 β where
  toEquiv := Sym2.equivCongr e.toEquiv
  continuous_toFun := by
    change Continuous ⇑(Sym2.equivCongr e.toEquiv)
    have h : ⇑(Sym2.equivCongr e.toEquiv) = Sym2.map e :=
      funext (Sym2.equivCongr_apply e.toEquiv)
    rw [h]
    exact continuous_map e.continuous
  continuous_invFun := by
    change Continuous ⇑(Sym2.equivCongr e.toEquiv).symm
    have h : ⇑(Sym2.equivCongr e.toEquiv).symm = Sym2.map e.symm :=
      funext (Sym2.equivCongr_symm_apply e.toEquiv)
    rw [h]
    exact continuous_map e.continuous_symm

/-- Definitional unfolding of `PaperLib.Sym2.homeomorphCongr`. -/
theorem homeomorphCongr_def (e : α ≃ₜ β) :
    homeomorphCongr e =
      ⟨Sym2.equivCongr e.toEquiv, (homeomorphCongr e).continuous_toFun,
        (homeomorphCongr e).continuous_invFun⟩ := by
  rfl

/-- The underlying equivalence of `PaperLib.Sym2.homeomorphCongr e` is
`Sym2.equivCongr e.toEquiv`. -/
@[simp, grind =]
theorem homeomorphCongr_toEquiv (e : α ≃ₜ β) :
    (homeomorphCongr e).toEquiv = Sym2.equivCongr e.toEquiv := by
  rfl

/-- Applying `PaperLib.Sym2.homeomorphCongr e` evaluates `Sym2.map e`. -/
@[simp, grind =]
theorem homeomorphCongr_apply (e : α ≃ₜ β) (p : Sym2 α) :
    homeomorphCongr e p = Sym2.map e p := by
  exact Sym2.equivCongr_apply e.toEquiv p

/-- The inverse of `PaperLib.Sym2.homeomorphCongr e` is `PaperLib.Sym2.homeomorphCongr e.symm`. -/
@[simp, grind =]
theorem homeomorphCongr_symm (e : α ≃ₜ β) :
    (homeomorphCongr e).symm = homeomorphCongr e.symm :=
  Homeomorph.ext fun p ↦ by
    change (Sym2.equivCongr e.toEquiv).symm p = homeomorphCongr e.symm p
    rw [Sym2.equivCongr_symm_apply, homeomorphCongr_apply]
    rfl

/-- `PaperLib.Sym2.homeomorphCongr` sends `Homeomorph.refl α` to `Homeomorph.refl (Sym2 α)`. -/
@[simp]
theorem homeomorphCongr_refl :
    homeomorphCongr (Homeomorph.refl α) = Homeomorph.refl (Sym2 α) :=
  Homeomorph.ext fun p ↦
    (homeomorphCongr_apply (Homeomorph.refl α) p).trans (congrFun Sym2.map_id' p)

/-- `PaperLib.Sym2.homeomorphCongr` preserves composition (`Homeomorph.trans`) of
homeomorphisms. -/
@[simp]
theorem homeomorphCongr_trans (e₁ : α ≃ₜ β) (e₂ : β ≃ₜ γ) :
    homeomorphCongr (e₁.trans e₂) = (homeomorphCongr e₁).trans (homeomorphCongr e₂) :=
  Homeomorph.ext fun p ↦ by
    rw [homeomorphCongr_apply, Homeomorph.trans_apply, homeomorphCongr_apply,
      homeomorphCongr_apply, Sym2.map_map]
    rfl

/-- `PaperLib.Sym2.equivSymHomeomorph` intertwines `PaperLib.Sym2.homeomorphCongr` with
`PaperLib.Sym.homeomorphCongr`. -/
theorem equivSymHomeomorph_homeomorphCongr (e : α ≃ₜ β) (p : Sym2 α) :
    equivSymHomeomorph β (homeomorphCongr e p) =
      PaperLib.Sym.homeomorphCongr e (equivSymHomeomorph α p) := by
  rw [homeomorphCongr_apply, PaperLib.Sym.homeomorphCongr_apply, equivSymHomeomorph_map]

end HomeomorphCongr

section Diagonal

variable {α : Type*} [TopologicalSpace α]

private lemma diag_eq_comp_equivSymHomeomorph :
    (Sym2.diag : α → Sym2 α) = ⇑(equivSymHomeomorph α).symm ∘ Sym.replicate 2 := by
  funext a
  rw [Function.comp_apply, ← equivSymHomeomorph_diag, Homeomorph.symm_apply_apply]

/-- The diagonal map `Sym2.diag : α → Sym2 α` (`a ↦ s(a, a)`) is continuous. -/
@[continuity, fun_prop]
theorem continuous_diag : Continuous (Sym2.diag : α → Sym2 α) := by
  rw [diag_eq_comp_equivSymHomeomorph]
  exact (equivSymHomeomorph α).symm.continuous.comp PaperLib.Sym.continuous_replicate

/-- The diagonal map `Sym2.diag : α → Sym2 α` is topologically inducing without any separation
hypothesis on `α`. -/
theorem isInducing_diag : Topology.IsInducing (Sym2.diag : α → Sym2 α) := by
  rw [diag_eq_comp_equivSymHomeomorph]
  exact (equivSymHomeomorph α).symm.isInducing.comp PaperLib.Sym.isInducing_replicate

/-- The diagonal map `Sym2.diag : α → Sym2 α` is a topological embedding without any separation
hypothesis on `α`. -/
theorem isEmbedding_diag : Topology.IsEmbedding (Sym2.diag : α → Sym2 α) := by
  rw [diag_eq_comp_equivSymHomeomorph]
  exact (equivSymHomeomorph α).symm.isEmbedding.comp PaperLib.Sym.isEmbedding_replicate

/-- The diagonal map `Sym2.diag : α → Sym2 α` is a closed embedding if and only if `α` is
Hausdorff. -/
theorem isClosedEmbedding_diag_iff :
    Topology.IsClosedEmbedding (Sym2.diag : α → Sym2 α) ↔ T2Space α := by
  rw [diag_eq_comp_equivSymHomeomorph, (equivSymHomeomorph α).symm.comp_isClosedEmbedding_iff,
    PaperLib.Sym.isClosedEmbedding_replicate_succ_succ_iff]

/-- Over a Hausdorff space `α`, the diagonal map `Sym2.diag : α → Sym2 α` is a closed embedding. -/
theorem isClosedEmbedding_diag [T2Space α] :
    Topology.IsClosedEmbedding (Sym2.diag : α → Sym2 α) :=
  isClosedEmbedding_diag_iff.mpr ‹_›

/-- Over a Hausdorff space `α`, the diagonal map `Sym2.diag : α → Sym2 α` is a Bourbaki-proper
map. -/
theorem isProperMap_diag [T2Space α] :
    IsProperMap (Sym2.diag : α → Sym2 α) :=
  isClosedEmbedding_diag.isProperMap

/-- The diagonal image `Set.range (Sym2.diag : α → Sym2 α)` is closed in `Sym2 α` if and only if
`α` is Hausdorff. -/
theorem isClosed_range_diag_iff :
    IsClosed (Set.range (Sym2.diag : α → Sym2 α)) ↔ T2Space α := by
  rw [diag_eq_comp_equivSymHomeomorph, Set.range_comp, Homeomorph.isClosed_image,
    PaperLib.Sym.isClosed_range_replicate_succ_succ_iff]

/-- The diagonal locus `{p : Sym2 α | p.IsDiag}` is closed in `Sym2 α` if and only if `α` is
Hausdorff. -/
theorem isClosed_setOf_isDiag_iff :
    IsClosed {p : Sym2 α | p.IsDiag} ↔ T2Space α := by
  rw [← Sym2.diagSet_eq_setOfPred_isDiag, ← Sym2.range_diag, isClosed_range_diag_iff]

end Diagonal

/-! ### Bilateral incidence, cut-crossing loci, and inherited invariants -/

section CrossesCombinatorial

private lemma crosses_iff_exists_mem_and_mem_compl {α : Type*} (p : Sym2 α) (S : Set α) :
    p.Crosses S ↔ (∃ x ∈ p, x ∈ S) ∧ (∃ y ∈ p, y ∈ Sᶜ) := by
  induction p using Sym2.ind with
  | _ a b =>
    rw [Sym2.crosses_mk_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact ⟨⟨a, Sym2.mem_mk_left a b, ha⟩, ⟨b, Sym2.mem_mk_right a b, hb⟩⟩
      · exact ⟨⟨b, Sym2.mem_mk_right a b, hb⟩, ⟨a, Sym2.mem_mk_left a b, ha⟩⟩
    · rintro ⟨⟨x, hxp, hxS⟩, ⟨y, hyp, hyS⟩⟩
      rcases Sym2.mem_iff.mp hxp with rfl | rfl <;> rcases Sym2.mem_iff.mp hyp with rfl | rfl
      · exact False.elim (hyS hxS)
      · exact Or.inl ⟨hxS, hyS⟩
      · exact Or.inr ⟨hxS, hyS⟩
      · exact False.elim (hyS hxS)

end CrossesCombinatorial

section CrossesAndInvariants

variable {α : Type*} [TopologicalSpace α]

/-- If `U : Set α` is open, then the unilateral incidence locus `{p : Sym2 α | ∃ x ∈ p, x ∈ U}` of
unordered pairs meeting `U` is open in `Sym2 α`. -/
theorem isOpen_setOf_exists_mem {U : Set α} (hU : IsOpen U) :
    IsOpen {p : Sym2 α | ∃ x ∈ p, x ∈ U} := by
  have heq : {p : Sym2 α | ∃ x ∈ p, x ∈ U} =
      equivSymHomeomorph α ⁻¹' {w : Sym α 2 | ∃ x ∈ w, x ∈ U} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_equivSymHomeomorph]
  rw [heq]
  exact (PaperLib.Sym.isOpen_setOf_exists_mem hU).preimage (equivSymHomeomorph α).continuous

/-- If `K : Set α` is closed, then the unilateral incidence locus `{p : Sym2 α | ∃ x ∈ p, x ∈ K}` of
unordered pairs meeting `K` is closed in `Sym2 α`. -/
theorem isClosed_setOf_exists_mem {K : Set α} (hK : IsClosed K) :
    IsClosed {p : Sym2 α | ∃ x ∈ p, x ∈ K} := by
  have heq : {p : Sym2 α | ∃ x ∈ p, x ∈ K} =
      equivSymHomeomorph α ⁻¹' {w : Sym α 2 | ∃ x ∈ w, x ∈ K} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_equivSymHomeomorph]
  rw [heq]
  exact (PaperLib.Sym.isClosed_setOf_exists_mem hK).preimage (equivSymHomeomorph α).continuous

/-- If `U, V : Set α` are open, then the bilateral incidence locus
`{p : Sym2 α | (∃ x ∈ p, x ∈ U) ∧ (∃ y ∈ p, y ∈ V)}` is open in `Sym2 α`. -/
theorem isOpen_setOf_mem_and_mem {U V : Set α} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen {p : Sym2 α | (∃ x ∈ p, x ∈ U) ∧ (∃ y ∈ p, y ∈ V)} :=
  (isOpen_setOf_exists_mem hU).inter (isOpen_setOf_exists_mem hV)

/-- If `K, L : Set α` are closed, then the bilateral incidence locus
`{p : Sym2 α | (∃ x ∈ p, x ∈ K) ∧ (∃ y ∈ p, y ∈ L)}` is closed in `Sym2 α`. -/
theorem isClosed_setOf_mem_and_mem {K L : Set α} (hK : IsClosed K) (hL : IsClosed L) :
    IsClosed {p : Sym2 α | (∃ x ∈ p, x ∈ K) ∧ (∃ y ∈ p, y ∈ L)} :=
  (isClosed_setOf_exists_mem hK).inter (isClosed_setOf_exists_mem hL)

/-- For every subset `S : Set α`, the closure of the cut-crossing locus `{p : Sym2 α | p.Crosses S}`
is contained in `{p : Sym2 α | (∃ x ∈ p, x ∈ closure S) ∧ (∃ y ∈ p, y ∈ closure Sᶜ)}`. -/
theorem closure_setOf_crosses_subset (S : Set α) :
    closure {p : Sym2 α | p.Crosses S} ⊆
      {p : Sym2 α | (∃ x ∈ p, x ∈ closure S) ∧ (∃ y ∈ p, y ∈ closure Sᶜ)} := by
  refine closure_minimal ?_ (isClosed_setOf_mem_and_mem isClosed_closure isClosed_closure)
  intro p hp
  rw [Set.mem_ofPred_eq, crosses_iff_exists_mem_and_mem_compl] at hp
  rcases hp with ⟨⟨x, hxp, hxS⟩, ⟨y, hyp, hyS⟩⟩
  exact ⟨⟨x, hxp, subset_closure hxS⟩, ⟨y, hyp, subset_closure hyS⟩⟩

/-- If `S : Set α` is clopen, then the cut-crossing locus `{p : Sym2 α | p.Crosses S}` is open in
`Sym2 α`. -/
theorem isOpen_setOf_crosses {S : Set α} (hS : IsClopen S) :
    IsOpen {p : Sym2 α | p.Crosses S} := by
  have heq : {p : Sym2 α | p.Crosses S} =
      {p : Sym2 α | (∃ x ∈ p, x ∈ S) ∧ (∃ y ∈ p, y ∈ Sᶜ)} := by
    ext p
    exact crosses_iff_exists_mem_and_mem_compl p S
  rw [heq]
  exact isOpen_setOf_mem_and_mem hS.isOpen hS.compl.isOpen

/-- If `S : Set α` is clopen, then the cut-crossing locus `{p : Sym2 α | p.Crosses S}` is closed in
`Sym2 α`. -/
theorem isClosed_setOf_crosses {S : Set α} (hS : IsClopen S) :
    IsClosed {p : Sym2 α | p.Crosses S} := by
  have heq : {p : Sym2 α | p.Crosses S} =
      {p : Sym2 α | (∃ x ∈ p, x ∈ S) ∧ (∃ y ∈ p, y ∈ Sᶜ)} := by
    ext p
    exact crosses_iff_exists_mem_and_mem_compl p S
  rw [heq]
  exact isClosed_setOf_mem_and_mem hS.isClosed hS.compl.isClosed

/-- If `S : Set α` is clopen, then the cut-crossing locus `{p : Sym2 α | p.Crosses S}` is clopen in
`Sym2 α`. -/
theorem isClopen_setOf_crosses {S : Set α} (hS : IsClopen S) :
    IsClopen {p : Sym2 α | p.Crosses S} :=
  ⟨isClosed_setOf_crosses hS, isOpen_setOf_crosses hS⟩

/-- The symmetric square of a compact space is compact. -/
scoped instance instCompactSpace [CompactSpace α] : CompactSpace (Sym2 α) :=
  Quot.compactSpace

/-- `Sym2 α` is compact if and only if `α` is compact. -/
theorem compactSpace_iff : CompactSpace (Sym2 α) ↔ CompactSpace α := by
  refine ⟨fun h ↦ ⟨?_⟩, fun _ ↦ inferInstance⟩
  refine isCompact_of_finite_subcover fun {ι} U hU hcov ↦ ?_
  have hcov2 : (Set.univ : Set (Sym2 α)) ⊆ ⋃ i : ι, {p : Sym2 α | ∃ x ∈ p, x ∈ U i} := by
    intro p _
    induction p using Sym2.ind with
    | _ a b =>
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ a))
      exact Set.mem_iUnion.mpr ⟨i, a, Sym2.mem_mk_left a b, hi⟩
  obtain ⟨t, ht⟩ :=
    h.isCompact_univ.elim_finite_subcover _ (fun i ↦ isOpen_setOf_exists_mem (hU i)) hcov2
  refine ⟨t, fun a _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ s(a, a)))
  obtain ⟨hi_mem, x, hxp, hxU⟩ := Set.mem_iUnion.mp hi
  rcases Sym2.mem_iff.mp hxp with rfl | rfl <;> exact Set.mem_biUnion hi_mem hxU

/-- The symmetric square of a discrete space carries the discrete topology. -/
scoped instance instDiscreteTopology [DiscreteTopology α] : DiscreteTopology (Sym2 α) :=
  discreteTopology_iff_forall_isOpen.mpr fun S ↦
    isQuotientMap_mk.isCoinducing.isOpen_preimage.mp
      (isOpen_discrete ((fun p : α × α ↦ s(p.1, p.2)) ⁻¹' S))

/-- `Sym2 α` carries the discrete topology if and only if `α` carries the discrete topology. -/
theorem discreteTopology_iff : DiscreteTopology (Sym2 α) ↔ DiscreteTopology α :=
  ⟨fun _ ↦ isEmbedding_diag.discreteTopology, fun _ ↦ inferInstance⟩

/-- The symmetric square of a `T₁` space is `T₁`. -/
scoped instance instT1Space [T1Space α] : T1Space (Sym2 α) := by
  refine ⟨fun q ↦ ?_⟩
  induction q using Sym2.ind with
  | _ a b =>
    rw [← isQuotientMap_mk.isCoinducing.isClosed_preimage, preimage_mk_singleton]
    exact ((Set.finite_singleton (b, a)).insert (a, b)).isClosed

/-- `Sym2 α` is `T₁` if and only if `α` is `T₁`. -/
theorem t1Space_iff : T1Space (Sym2 α) ↔ T1Space α :=
  ⟨fun _ ↦ isEmbedding_diag.t1Space, fun _ ↦ inferInstance⟩

/-- The symmetric square of a Hausdorff space is Hausdorff. -/
scoped instance instT2Space [T2Space α] : T2Space (Sym2 α) :=
  (equivSymHomeomorph α).symm.t2Space

/-- `Sym2 α` is Hausdorff if and only if `α` is Hausdorff. -/
theorem t2Space_iff : T2Space (Sym2 α) ↔ T2Space α :=
  ⟨fun _ ↦ isEmbedding_diag.t2Space, fun _ ↦ inferInstance⟩

/-- The symmetric square of a connected space is connected. -/
scoped instance instConnectedSpace [ConnectedSpace α] : ConnectedSpace (Sym2 α) :=
  Quot.mk_surjective.connectedSpace continuous_quot_mk

/-- `Sym2 α` is connected if and only if `α` is connected. -/
theorem connectedSpace_iff : ConnectedSpace (Sym2 α) ↔ ConnectedSpace α := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · exact False.elim (isEmptyElim h.toNonempty.some)
  · rw [connectedSpace_iff_clopen]
    refine ⟨hα, fun S hS ↦ ?_⟩
    rw [or_iff_not_imp_left]
    intro hne_emp
    by_contra hne_univ
    obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp hne_emp
    obtain ⟨b, hb⟩ : Sᶜ.Nonempty := Set.nonempty_compl.mpr hne_univ
    rcases isClopen_iff.mp (isClopen_setOf_crosses hS) with hC_emp | hC_univ
    · have hab : s(a, b) ∈ {p : Sym2 α | p.Crosses S} :=
        Sym2.crosses_mk_iff.mpr (Or.inl ⟨ha, hb⟩)
      rw [hC_emp] at hab
      exact Set.notMem_empty _ hab
    · have haa : s(a, a) ∈ {p : Sym2 α | p.Crosses S} := hC_univ ▸ Set.mem_univ s(a, a)
      exact Sym2.not_crosses_diag a S haa

/-- The symmetric square of a separable space is separable. -/
scoped instance instSeparableSpace [TopologicalSpace.SeparableSpace α] :
    TopologicalSpace.SeparableSpace (Sym2 α) :=
  TopologicalSpace.instSeparableSpaceQuot

/-- `Sym2 α` is separable if and only if `α` is separable. -/
theorem separableSpace_iff :
    TopologicalSpace.SeparableSpace (Sym2 α) ↔ TopologicalSpace.SeparableSpace α := by
  refine ⟨fun h ↦ ?_, fun h ↦ @instSeparableSpace α _ h⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := @TopologicalSpace.exists_countable_dense (Sym2 α) _ h
  let mkFn : α × α → Sym2 α := fun p ↦ s(p.1, p.2)
  let P : Set (α × α) := mkFn ⁻¹' D
  have hP_cnt : P.Countable := by
    have hsub : P = ⋃ q ∈ D, mkFn ⁻¹' {q} := by
      ext x
      simp [P]
    rw [hsub]
    refine hD_cnt.biUnion fun q _ ↦ ?_
    induction q using Sym2.ind with
    | _ a b =>
      rw [preimage_mk_singleton a b]
      exact ((Set.finite_singleton (b, a)).insert (a, b)).countable
  have hP_dense : Dense P := hD_dense.preimage isOpenMap_mk
  rcases isEmpty_or_nonempty α with hα | hα
  · infer_instance
  · exact ⟨⟨Prod.fst '' P, hP_cnt.image Prod.fst,
      Prod.fst_surjective.denseRange.dense_image continuous_fst hP_dense⟩⟩

/-- The symmetric square of a path-connected space is path-connected. -/
scoped instance instPathConnectedSpace [PathConnectedSpace α] : PathConnectedSpace (Sym2 α) :=
  Quot.mk_surjective.pathConnectedSpace continuous_quot_mk

end CrossesAndInvariants

/-! ### Domain-authentic non-vacuity and sharpness witness -/

/-- Non-vacuity and sharpness witness on `ℚ` equipped with its order topology: for the open cut
`Set.Iio (0 : ℚ)` (which is not clopen in `ℚ`), `s(-1, 1)` crosses `Set.Iio 0`, `s(1, 2)` does not
cross `Set.Iio 0`, and the diagonal pair `s(0, 0)` belongs to
`closure {p : Sym2 ℚ | p.Crosses (Set.Iio 0)}` while not crossing `Set.Iio 0`, witnessing that
`{p : Sym2 ℚ | p.Crosses (Set.Iio 0)}` is not closed and
`PaperLib.Sym2.closure_setOf_crosses_subset` is active and non-trivial when `S` is not clopen. -/
theorem exists_crosses_iio_rat_closure_not_crosses :
    s((-1 : ℚ), (1 : ℚ)).Crosses (Set.Iio (0 : ℚ)) ∧
    ¬ s((1 : ℚ), (2 : ℚ)).Crosses (Set.Iio (0 : ℚ)) ∧
    s((0 : ℚ), (0 : ℚ)) ∈ closure {p : Sym2 ℚ | p.Crosses (Set.Iio (0 : ℚ))} ∧
    ¬ s((0 : ℚ), (0 : ℚ)).Crosses (Set.Iio (0 : ℚ)) ∧
    ¬ IsClosed {p : Sym2 ℚ | p.Crosses (Set.Iio (0 : ℚ))} := by
  have hcl : s((0 : ℚ), (0 : ℚ)) ∈ closure {p : Sym2 ℚ | p.Crosses (Set.Iio (0 : ℚ))} := by
    have hmem : ((0 : ℚ), (0 : ℚ)) ∈ closure (Set.Iio (0 : ℚ) ×ˢ Set.Ioi (0 : ℚ)) := by
      rw [closure_prod_eq, closure_Iio, closure_Ioi]
      exact ⟨Set.mem_Iic.mpr (le_refl 0), Set.mem_Ici.mpr (le_refl 0)⟩
    have himg : s((0 : ℚ), (0 : ℚ)) ∈
        (fun p : ℚ × ℚ ↦ s(p.1, p.2)) '' closure (Set.Iio (0 : ℚ) ×ˢ Set.Ioi (0 : ℚ)) :=
      ⟨(0, 0), hmem, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_mk himg)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [Set.mem_ofPred_eq, Sym2.crosses_mk_iff]
    exact Or.inl ⟨hx, Set.notMem_Iio.mpr (le_of_lt (Set.mem_Ioi.mp hy))⟩
  refine ⟨?_, ?_, hcl, Sym2.not_crosses_diag 0 (Set.Iio 0), fun hclosed ↦ ?_⟩
  · rw [Sym2.crosses_mk_iff]
    exact Or.inl ⟨by norm_num, by norm_num⟩
  · rw [Sym2.crosses_mk_iff]
    norm_num
  · rw [hclosed.closure_eq] at hcl
    exact Sym2.not_crosses_diag 0 (Set.Iio 0) hcl

end Sym2

end PaperLib
