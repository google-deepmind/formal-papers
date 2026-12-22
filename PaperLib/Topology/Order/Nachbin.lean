module

public import TauCeti.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.Hom.Basic
public import Mathlib.Topology.Order.Priestley
public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.UnitInterval

import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Topology.UrysohnsLemma

/-!
# Nachbin's Theory of Compact Ordered Spaces and Priestley Cube Characterizations

This module develops Leopoldo Nachbin's separation, compact-hull, and monotone Urysohn theory for
preordered topological spaces alongside Hilary Priestley's zero-dimensional cube characterizations
and separating counterexamples.

## Main declarations

- `Order.IsNormallyOrderedSpace`, `Order.isNormallyOrderedSpace_iff`:
  Nachbin's ordered normality mixin class asserting that disjoint closed lower and closed upper
  subsets admit disjoint open lower and open upper neighborhoods, with `OrderDual` symmetry,
  invariance under homeomorphic order isomorphisms, and equivalence with `NormalSpace` under the
  equality order (`∀ x y, x ≤ y ↔ x = y`).
- `PriestleySpace.evalBool`, `PriestleySpace.evalBool_apply`,
  `PriestleySpace.continuous_evalBool`, `PriestleySpace.monotone_evalBool`:
  canonical evaluation map into the boolean cube `ContinuousOrderHom α Bool → Bool`.
- `orderClosedTopology_iff_nhds_disjoint`, `orderClosedTopology_iff_disjoint_upperClosure_left`,
  `orderClosedTopology_iff_disjoint_upperClosure_lowerClosure`, `orderClosedTopology_tfae`,
  `PriestleySpace.toOrderClosedTopology`:
  Nachbin's pointwise neighborhood and hull-disjointness characterizations of
  `OrderClosedTopology`, unconditional deduction from `PriestleySpace`, and permanence of
  `OrderClosedTopology` and `PriestleySpace` under products, `OrderDual`, discrete topologies, and
  order-reflecting topological embeddings.
- `IsCompact.isClosed_lowerClosure`, `IsCompact.isClosed_upperClosure_inter_lowerClosure`,
  `Order.instIsNormallyOrderedSpaceOfCompactSpace`:
  Nachbin's fundamental compact-hull closure corollaries (building on
  `IsCompact.isClosed_upperClosure` from `TauCeti.Topology.Order.OrderClosed`) and compact ordered
  normality theorem on arbitrary preordered spaces.
- `Order.isNormallyOrderedSpace_iff_exists_isOpen_isClosed_lower`,
  `Order.IsNormallyOrderedSpace.exists_continuousOrderHom_Icc`,
  `Order.isNormallyOrderedSpace_iff_monotone_urysohn`, `Order.isNormallyOrderedSpace_tfae`,
  `Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc`,
  `Order.orderClosedTopology_of_forall_continuousOrderHom_Icc`,
  `Order.exists_continuousOrderHom_Icc_one_zero_of_not_le`,
  `Order.orderClosedTopology_iff_forall_continuousOrderHom_Icc`:
  open-closed lower interpolation, Nachbin's monotone Urysohn lemma, and Nachbin's compact
  order-separation theorem.
- `PriestleySpace.tfae_of_compactSpace`:
  five-way equivalence characterizing compact Priestley spaces via clopen upper separation,
  `ContinuousOrderHom α Bool` separation, closed order-embedding of `PriestleySpace.evalBool`, and
  order-embedding into a boolean power `ι → Bool`.
- `Order.not_priestleySpace_unitInterval`, `Order.instIsNormallyOrderedSpaceWithUpperSet`,
  `Order.not_orderClosedTopology_withUpperSet_fin_two`, `Order.FinThreeOverlap`,
  `Order.FinThreeOverlap.equivFin`, `Order.FinThreeOverlap.not_isNormallyOrderedSpace`:
  nontrivial separation witnesses distinguishing compact Priestley spaces (`ℕ → Bool`), compact
  order-closed non-Priestley spaces (`Set.Icc (0 : ℝ) 1`), normally ordered non-order-closed spaces
  (`Topology.WithUpperSet (Fin 2)`), and non-normally-ordered discrete-order spaces.
-/

@[expose] public section

open Filter Function OrderDual Set TopologicalSpace Topology

universe u

/-! ### Normally ordered spaces and canonical boolean evaluation -/

namespace Order
/-- A preordered topological space $\alpha$ is *normally ordered* (in the sense of Nachbin) if for
every closed lower set $F_0 \subseteq \alpha$ and closed upper set $F_1 \subseteq \alpha$ that are
disjoint, there exist an open lower set $U_0 \subseteq \alpha$ and an open upper set
$U_1 \subseteq \alpha$ such that $F_0 \subseteq U_0$, $F_1 \subseteq U_1$, and
$U_0 \cap U_1 = \emptyset$. -/
class IsNormallyOrderedSpace (α : Type*) [Preorder α] [TopologicalSpace α] : Prop where
  /-- Disjoint closed lower and closed upper sets admit disjoint open lower and open upper
  neighborhoods. -/
  exists_disjoint_isOpen_lower_upper :
    ∀ ⦃F₀ F₁ : Set α⦄, IsClosed F₀ → IsLowerSet F₀ → IsClosed F₁ → IsUpperSet F₁ →
      Disjoint F₀ F₁ →
      ∃ U₀ U₁ : Set α, IsOpen U₀ ∧ IsLowerSet U₀ ∧ IsOpen U₁ ∧ IsUpperSet U₁ ∧
        F₀ ⊆ U₀ ∧ F₁ ⊆ U₁ ∧ Disjoint U₀ U₁

section NormallyOrderedDefs
variable {α : Type*} [Preorder α] [TopologicalSpace α]

/-- Unfolding equivalence for `Order.IsNormallyOrderedSpace`. -/
@[grind =]
theorem isNormallyOrderedSpace_iff :
    IsNormallyOrderedSpace α ↔
      ∀ ⦃F₀ F₁ : Set α⦄, IsClosed F₀ → IsLowerSet F₀ → IsClosed F₁ → IsUpperSet F₁ →
        Disjoint F₀ F₁ →
        ∃ U₀ U₁ : Set α, IsOpen U₀ ∧ IsLowerSet U₀ ∧ IsOpen U₁ ∧ IsUpperSet U₁ ∧
          F₀ ⊆ U₀ ∧ F₁ ⊆ U₁ ∧ Disjoint U₀ U₁ :=
  ⟨fun h ↦ h.exists_disjoint_isOpen_lower_upper, fun h ↦ ⟨h⟩⟩

/-- Direct accessor for separating a closed lower set and a disjoint closed upper set in a normally
ordered space. -/
theorem IsNormallyOrderedSpace.exists_disjoint_isOpen [h : IsNormallyOrderedSpace α]
    {F₀ F₁ : Set α} (hF₀ : IsClosed F₀) (hL₀ : IsLowerSet F₀) (hF₁ : IsClosed F₁)
    (hU₁ : IsUpperSet F₁) (hd : Disjoint F₀ F₁) :
    ∃ U₀ U₁ : Set α, IsOpen U₀ ∧ IsLowerSet U₀ ∧ IsOpen U₁ ∧ IsUpperSet U₁ ∧
      F₀ ⊆ U₀ ∧ F₁ ⊆ U₁ ∧ Disjoint U₀ U₁ :=
  h.exists_disjoint_isOpen_lower_upper hF₀ hL₀ hF₁ hU₁ hd

/-- Order duality preserves `Order.IsNormallyOrderedSpace` by exchanging lower and upper sets. -/
instance instIsNormallyOrderedSpaceOrderDual [IsNormallyOrderedSpace α] :
    IsNormallyOrderedSpace αᵒᵈ where
  exists_disjoint_isOpen_lower_upper F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd := by
    obtain ⟨U₀, U₁, ho₀, hl₀, ho₁, hu₁, hsub₀, hsub₁, hdisj⟩ :=
      IsNormallyOrderedSpace.exists_disjoint_isOpen (α := α)
        (F₀ := ofDual ⁻¹' F₁) (F₁ := ofDual ⁻¹' F₀) hF₁ hU₁ hF₀ hL₀ hd.symm
    exact ⟨toDual ⁻¹' U₁, toDual ⁻¹' U₀, ho₁, hu₁, ho₀, hl₀, hsub₁, hsub₀, hdisj.symm⟩

/-- `Order.IsNormallyOrderedSpace` holds on `αᵒᵈ` if and only if it holds on `α`. -/
@[simp]
theorem isNormallyOrderedSpace_orderDual_iff :
    IsNormallyOrderedSpace αᵒᵈ ↔ IsNormallyOrderedSpace α :=
  ⟨fun _ ↦ inferInstanceAs (IsNormallyOrderedSpace αᵒᵈᵒᵈ), fun _ ↦ inferInstance⟩

/-- When the preorder on `α` is equality (`∀ x y, x ≤ y ↔ x = y`), `Order.IsNormallyOrderedSpace α`
is equivalent to topological normality `NormalSpace α`. -/
theorem isNormallyOrderedSpace_iff_normalSpace_of_le_iff_eq (heq : ∀ x y : α, x ≤ y ↔ x = y) :
    IsNormallyOrderedSpace α ↔ NormalSpace α := by
  have hlow : ∀ s : Set α, IsLowerSet s := fun s a b hab ha ↦ (heq b a).mp hab ▸ ha
  have hupp : ∀ s : Set α, IsUpperSet s := fun s a b hab ha ↦ (heq a b).mp hab ▸ ha
  refine ⟨fun h ↦ ⟨fun s t hs ht hd ↦ ?_⟩, fun _ ↦ ⟨fun F₀ F₁ hF₀ _ hF₁ _ hd ↦ ?_⟩⟩
  · obtain ⟨U₀, U₁, ho₀, -, ho₁, -, hs₀, ht₁, hdisj⟩ :=
      h.exists_disjoint_isOpen hs (hlow s) ht (hupp t) hd
    exact ⟨U₀, U₁, ho₀, ho₁, hs₀, ht₁, hdisj⟩
  · obtain ⟨U₀, U₁, ho₀, ho₁, hsub₀, hsub₁, hdisj⟩ := normal_separation hF₀ hF₁ hd
    exact ⟨U₀, U₁, ho₀, hlow U₀, ho₁, hupp U₁, hsub₀, hsub₁, hdisj⟩

end NormallyOrderedDefs
end Order

section HomeomorphTransfer
variable {α β : Type*} [Preorder α] [TopologicalSpace α] [Preorder β] [TopologicalSpace β]

/-- A homeomorphism that preserves and reflects order transfers `Order.IsNormallyOrderedSpace` from
its domain to its codomain. -/
theorem Homeomorph.isNormallyOrderedSpace_of_map_le_iff (e : α ≃ₜ β)
    (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) [Order.IsNormallyOrderedSpace α] :
    Order.IsNormallyOrderedSpace β where
  exists_disjoint_isOpen_lower_upper F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd := by
    have hL₀' : IsLowerSet (e ⁻¹' F₀) := fun a b hab ha ↦ hL₀ ((hle b a).mpr hab) ha
    have hU₁' : IsUpperSet (e ⁻¹' F₁) := fun a b hab ha ↦ hU₁ ((hle a b).mpr hab) ha
    obtain ⟨U₀, U₁, ho₀, hl₀, ho₁, hu₁, hsub₀, hsub₁, hdisj⟩ :=
      Order.IsNormallyOrderedSpace.exists_disjoint_isOpen
        (hF₀.preimage e.continuous) hL₀' (hF₁.preimage e.continuous) hU₁' (hd.preimage e)
    have hsymm_le : ∀ x y : β, e.symm x ≤ e.symm y ↔ x ≤ y := fun x y ↦ by
      rw [← hle, e.apply_symm_apply, e.apply_symm_apply]
    refine ⟨e.symm ⁻¹' U₀, e.symm ⁻¹' U₁, ho₀.preimage e.symm.continuous,
      fun a b hab ha ↦ hl₀ ((hsymm_le b a).mpr hab) ha,
      ho₁.preimage e.symm.continuous,
      fun a b hab ha ↦ hu₁ ((hsymm_le a b).mpr hab) ha, ?_, ?_, hdisj.preimage e.symm⟩
    · exact fun x hx ↦ hsub₀ (show e (e.symm x) ∈ F₀ by simpa only [e.apply_symm_apply] using hx)
    · exact fun x hx ↦ hsub₁ (show e (e.symm x) ∈ F₁ by simpa only [e.apply_symm_apply] using hx)

/-- Equivalence of `Order.IsNormallyOrderedSpace` across a homeomorphism that preserves and reflects
order. -/
theorem Homeomorph.isNormallyOrderedSpace_iff_of_map_le_iff (e : α ≃ₜ β)
    (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) :
    Order.IsNormallyOrderedSpace α ↔ Order.IsNormallyOrderedSpace β := by
  have hsymm : ∀ x y : β, e.symm x ≤ e.symm y ↔ x ≤ y := fun x y ↦ by
    rw [← hle, e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨fun _ ↦ e.isNormallyOrderedSpace_of_map_le_iff hle,
    fun _ ↦ e.symm.isNormallyOrderedSpace_of_map_le_iff hsymm⟩

/-- Equivalence of `Order.IsNormallyOrderedSpace` across an order isomorphism whose forward and
inverse maps are continuous. -/
theorem OrderIso.isNormallyOrderedSpace_iff (e : α ≃o β) (hc : Continuous e)
    (hcs : Continuous e.symm) :
    Order.IsNormallyOrderedSpace α ↔ Order.IsNormallyOrderedSpace β :=
  (Homeomorph.mk e.toEquiv hc hcs).isNormallyOrderedSpace_iff_of_map_le_iff fun _ _ ↦ e.map_rel_iff

end HomeomorphTransfer

namespace PriestleySpace
section EvalBool
variable {α : Type*} [Preorder α] [TopologicalSpace α]

/-- Canonical evaluation of a point `x : α` at continuous monotone boolean-valued morphisms
`f : ContinuousOrderHom α Bool`. -/
def evalBool (x : α) (f : ContinuousOrderHom α Bool) : Bool := f x

/-- Evaluation of `PriestleySpace.evalBool x` at a continuous monotone morphism `f` equals
`f x`. -/
@[simp, grind =]
theorem evalBool_apply (x : α) (f : ContinuousOrderHom α Bool) : evalBool x f = f x := rfl

/-- Canonical boolean evaluation `PriestleySpace.evalBool` is continuous into the product topology
on `ContinuousOrderHom α Bool → Bool`. -/
@[continuity, fun_prop]
theorem continuous_evalBool : Continuous (evalBool (α := α)) :=
  continuous_pi fun f ↦ f.continuous_toFun

/-- Canonical boolean evaluation `PriestleySpace.evalBool` is monotone with respect to the pointwise
order on `ContinuousOrderHom α Bool → Bool`. -/
theorem monotone_evalBool : Monotone (evalBool (α := α)) := fun _ _ hxy f ↦ f.monotone' hxy

end EvalBool
end PriestleySpace

/-! ### Pointwise characterizations and permanence of order-closed and Priestley spaces -/

section OrderClosedCharacterizations
variable {α : Type*} [Preorder α] [TopologicalSpace α]

/-- Nachbin's pointwise neighborhood characterization of `OrderClosedTopology`: the order relation
is closed in `α × α` if and only if every pair `(x, y)` with `¬ x ≤ y` admits open neighborhoods
`U` of `x` and `V` of `y` such that `¬ u ≤ v` for all `u ∈ U` and `v ∈ V`. -/
theorem orderClosedTopology_iff_nhds_disjoint :
    OrderClosedTopology α ↔
      ∀ ⦃x y : α⦄, ¬ x ≤ y →
        ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ u ∈ U, ∀ v ∈ V, ¬ u ≤ v := by
  refine ⟨fun _ x y hxy ↦ ?_, fun h ↦ ⟨isOpen_compl_iff.mp (isOpen_prod_iff.mpr fun x y hxy ↦ ?_)⟩⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ :=
      isOpen_prod_iff.mp isClosed_le_prod.isOpen_compl x y hxy
    exact ⟨U, V, hU, hV, hxU, hyV, fun u hu v hv ↦ hsub (mk_mem_prod hu hv)⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, huv⟩ := h hxy
    exact ⟨U, V, hU, hV, hxU, hyV, fun p hp ↦ huv p.1 hp.1 p.2 hp.2⟩

/-- Pointwise upper-hull characterization of `OrderClosedTopology`: `¬ x ≤ y` is witnessed by open
neighborhoods `U` of `x` and `V` of `y` with `Disjoint (upperClosure U : Set α) V`. -/
theorem orderClosedTopology_iff_disjoint_upperClosure_left :
    OrderClosedTopology α ↔
      ∀ ⦃x y : α⦄, ¬ x ≤ y →
        ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint (upperClosure U : Set α) V := by
  rw [orderClosedTopology_iff_nhds_disjoint]
  refine forall₃_congr fun x y _ ↦ exists₂_congr fun U V ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [disjoint_left, SetLike.mem_coe, mem_upperClosure]
  exact ⟨fun h z ⟨u, hu, huz⟩ hzV ↦ h u hu z hzV huz,
    fun h u hu v hv huv ↦ h ⟨u, hu, huv⟩ hv⟩

/-- Symmetric hull characterization of `OrderClosedTopology`: `¬ x ≤ y` is witnessed by open
neighborhoods `U` of `x` and `V` of `y` with
`Disjoint (upperClosure U : Set α) (lowerClosure V : Set α)`. -/
theorem orderClosedTopology_iff_disjoint_upperClosure_lowerClosure :
    OrderClosedTopology α ↔
      ∀ ⦃x y : α⦄, ¬ x ≤ y →
        ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
          Disjoint (upperClosure U : Set α) (lowerClosure V : Set α) := by
  rw [orderClosedTopology_iff_disjoint_upperClosure_left]
  refine forall₃_congr fun x y _ ↦ exists₂_congr fun U V ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ((UpperSet.upper (upperClosure U)).disjoint_lowerClosure_right).symm

/-- Five-way equivalence (`List.TFAE`) for Nachbin's pointwise characterizations of
`OrderClosedTopology` on a preordered topological space `α`. -/
theorem orderClosedTopology_tfae :
    List.TFAE
      [OrderClosedTopology α,
        IsClosed {p : α × α | p.1 ≤ p.2},
        ∀ ⦃x y : α⦄, ¬ x ≤ y →
          ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ u ∈ U, ∀ v ∈ V, ¬ u ≤ v,
        ∀ ⦃x y : α⦄, ¬ x ≤ y →
          ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
            Disjoint (upperClosure U : Set α) V,
        ∀ ⦃x y : α⦄, ¬ x ≤ y →
          ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
            Disjoint (upperClosure U : Set α) (lowerClosure V : Set α)] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ h.isClosed_le', fun h ↦ ⟨h⟩⟩
  tfae_have 1 ↔ 3 := orderClosedTopology_iff_nhds_disjoint
  tfae_have 1 ↔ 4 := orderClosedTopology_iff_disjoint_upperClosure_left
  tfae_have 1 ↔ 5 := orderClosedTopology_iff_disjoint_upperClosure_lowerClosure
  tfae_finish

namespace PriestleySpace

/-- Unconditional Nachbin separation from Priestley separation: every preordered Priestley space has
an order-closed topology (without compactness or antisymmetry assumptions). -/
instance (priority := 100) toOrderClosedTopology [PriestleySpace α] :
    OrderClosedTopology α :=
  orderClosedTopology_iff_nhds_disjoint.mpr fun _ _ hxy ↦
    let ⟨U, hcl, hup, hx, hy⟩ := exists_isClopen_upper_of_not_le hxy
    ⟨U, Uᶜ, hcl.isOpen, hcl.compl.isOpen, hx, hy, fun _ hu _ hv huv ↦ hv (hup huv hu)⟩

end PriestleySpace

namespace OrderClosedTopology

/-- Any preorder equipped with the discrete topology is order-closed. -/
instance (priority := 100) of_discreteTopology [DiscreteTopology α] :
    OrderClosedTopology α where
  isClosed_le' := isClosed_discrete _

end OrderClosedTopology

end OrderClosedCharacterizations

section Permanence

/-- Pulling back `OrderClosedTopology` along a continuous map that preserves and reflects order. -/
theorem OrderClosedTopology.of_continuous_of_le_iff {α β : Type*}
    [Preorder α] [TopologicalSpace α] [Preorder β] [TopologicalSpace β] [OrderClosedTopology β]
    {e : α → β} (hc : Continuous e) (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) :
    OrderClosedTopology α where
  isClosed_le' := by
    have heq : {p : α × α | p.1 ≤ p.2} = {p : α × α | e p.1 ≤ e p.2} := by
      ext ⟨x, y⟩; exact (hle x y).symm
    rw [heq]
    exact isClosed_le (hc.comp continuous_fst) (hc.comp continuous_snd)

/-- Any topological embedding that preserves and reflects order pulls back `OrderClosedTopology`. -/
theorem Topology.IsEmbedding.orderClosedTopology {α β : Type*}
    [Preorder α] [TopologicalSpace α] [Preorder β] [TopologicalSpace β] [OrderClosedTopology β]
    {e : α → β} (he : IsEmbedding e) (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) :
    OrderClosedTopology α :=
  OrderClosedTopology.of_continuous_of_le_iff he.continuous hle

namespace PriestleySpace

/-- Order duality preserves `PriestleySpace` by complementing separating clopen upper sets. -/
instance instOrderDual {α : Type*} [Preorder α] [TopologicalSpace α]
    [PriestleySpace α] : PriestleySpace αᵒᵈ where
  priestley hxy := by
    obtain ⟨U, hcl, hlow, hy, hx⟩ := exists_isClopen_lower_of_not_le (α := α) hxy
    exact ⟨toDual ⁻¹' U, hcl, hlow, hx, hy⟩

/-- `PriestleySpace` holds on `αᵒᵈ` if and only if it holds on `α`. -/
@[simp]
theorem priestleySpace_orderDual_iff {α : Type*} [Preorder α] [TopologicalSpace α] :
    PriestleySpace αᵒᵈ ↔ PriestleySpace α :=
  ⟨fun _ ↦ inferInstanceAs (PriestleySpace αᵒᵈᵒᵈ), fun _ ↦ inferInstance⟩

/-- Any preorder equipped with the discrete topology satisfies the Priestley separation axiom. -/
instance (priority := 100) of_discreteTopology {α : Type*} [Preorder α]
    [TopologicalSpace α] [DiscreteTopology α] : PriestleySpace α where
  priestley {x _} hxy := ⟨Ici x, isClopen_discrete _, IsUpperSet.Ici x, le_rfl, hxy⟩

/-- Binary products of Priestley spaces are Priestley spaces. -/
instance instProd {α β : Type*} [Preorder α] [TopologicalSpace α]
    [PriestleySpace α] [Preorder β] [TopologicalSpace β] [PriestleySpace β] :
    PriestleySpace (α × β) where
  priestley {p q} hpq := by
    rw [Prod.le_def, not_and_or] at hpq
    rcases hpq with h1 | h2
    · obtain ⟨U, hcl, hup, hp, hq⟩ := exists_isClopen_upper_of_not_le h1
      exact ⟨Prod.fst ⁻¹' U, hcl.preimage continuous_fst, hup.preimage monotone_fst, hp, hq⟩
    · obtain ⟨V, hcl, hup, hp, hq⟩ := exists_isClopen_upper_of_not_le h2
      exact ⟨Prod.snd ⁻¹' V, hcl.preimage continuous_snd, hup.preimage monotone_snd, hp, hq⟩

/-- Arbitrary indexed products of Priestley spaces are Priestley spaces. -/
instance instPi {ι : Type*} {α : ι → Type*} [∀ i, Preorder (α i)]
    [∀ i, TopologicalSpace (α i)] [∀ i, PriestleySpace (α i)] :
    PriestleySpace (∀ i, α i) where
  priestley {x y} hxy := by
    rw [Pi.le_def, not_forall] at hxy
    obtain ⟨i, hi⟩ := hxy
    obtain ⟨U, hcl, hup, hx, hy⟩ := exists_isClopen_upper_of_not_le hi
    exact ⟨Function.eval i ⁻¹' U, hcl.preimage (continuous_apply i),
      hup.preimage (monotone_eval i), hx, hy⟩

/-- Any continuous map that preserves and reflects order pulls back `PriestleySpace`. -/
theorem of_continuous_of_le_iff {α β : Type*}
    [Preorder α] [TopologicalSpace α] [Preorder β] [TopologicalSpace β] [PriestleySpace β]
    {e : α → β} (hc : Continuous e) (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) :
    PriestleySpace α where
  priestley {x y} hxy := by
    obtain ⟨U, hcl, hup, hx, hy⟩ := exists_isClopen_upper_of_not_le (mt (hle x y).mp hxy)
    exact ⟨e ⁻¹' U, hcl.preimage hc, fun a b hab ha ↦ hup ((hle a b).mpr hab) ha, hx, hy⟩

end PriestleySpace

/-- Any topological embedding that preserves and reflects order pulls back `PriestleySpace`. -/
theorem Topology.IsEmbedding.priestleySpace {α β : Type*}
    [Preorder α] [TopologicalSpace α] [Preorder β] [TopologicalSpace β] [PriestleySpace β]
    {e : α → β} (he : IsEmbedding e) (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) :
    PriestleySpace α :=
  PriestleySpace.of_continuous_of_le_iff he.continuous hle

namespace PriestleySpace

/-- Subspaces of Priestley spaces inherit `PriestleySpace`. -/
instance instSubtype {α : Type*} [Preorder α] [TopologicalSpace α]
    [PriestleySpace α] (p : α → Prop) : PriestleySpace (Subtype p) :=
  IsEmbedding.subtypeVal.priestleySpace fun _ _ ↦ Iff.rfl

end PriestleySpace

/-- Equivalence of `PriestleySpace` across a homeomorphism that preserves and reflects order. -/
theorem Homeomorph.priestleySpace_iff_of_map_le_iff {α β : Type*}
    [Preorder α] [TopologicalSpace α] [Preorder β] [TopologicalSpace β]
    (e : α ≃ₜ β) (hle : ∀ x y : α, e x ≤ e y ↔ x ≤ y) :
    PriestleySpace α ↔ PriestleySpace β := by
  have hsymm : ∀ x y : β, e.symm x ≤ e.symm y ↔ x ≤ y := fun x y ↦ by
    rw [← hle, e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨fun _ ↦ PriestleySpace.of_continuous_of_le_iff e.symm.continuous hsymm,
    fun _ ↦ PriestleySpace.of_continuous_of_le_iff e.continuous hle⟩

end Permanence

/-! ### Nachbin's compact-hull closure lemma and compact ordered normality theorem -/

section CompactClosure
variable {α : Type*} [Preorder α] [TopologicalSpace α] [OrderClosedTopology α]

/-- **Nachbin's Fundamental Lower-Hull Closure Lemma**: in an order-closed preordered space, the
lower closure of any compact subset is closed. -/
theorem IsCompact.isClosed_lowerClosure {K : Set α} (hK : IsCompact K) :
    IsClosed (lowerClosure K : Set α) :=
  IsCompact.isClosed_upperClosure (α := αᵒᵈ) hK

/-- In an order-closed preordered space, the intersection of the upper closure of a compact subset
with the lower closure of a compact subset is closed. -/
theorem IsCompact.isClosed_upperClosure_inter_lowerClosure {K₁ K₂ : Set α}
    (h₁ : IsCompact K₁) (h₂ : IsCompact K₂) :
    IsClosed ((upperClosure K₁ : Set α) ∩ (lowerClosure K₂ : Set α)) :=
  h₁.isClosed_upperClosure.inter h₂.isClosed_lowerClosure

namespace Order

/-- **Nachbin's Compact Ordered Normality Theorem**: every compact order-closed preordered space is
normally ordered (requiring neither `PartialOrder` nor `T2Space`). -/
instance (priority := 100) instIsNormallyOrderedSpaceOfCompactSpace [CompactSpace α] :
    Order.IsNormallyOrderedSpace α where
  exists_disjoint_isOpen_lower_upper F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd := by
    have hsub : F₁ ×ˢ F₀ ⊆ {p : α × α | ¬ p.1 ≤ p.2} := fun ⟨_, _⟩ ⟨hv, hu⟩ hvu ↦
      disjoint_left.mp hd hu (hU₁ hvu hv)
    obtain ⟨W₁, W₀, hW₁, hW₀, hF₁W₁, hF₀W₀, hW₁W₀⟩ :=
      generalized_tube_lemma hF₁.isCompact hF₀.isCompact isClosed_le_prod.isOpen_compl hsub
    let U₀ : Set α := (upperClosure W₀ᶜ : Set α)ᶜ
    let U₁ : Set α := (lowerClosure W₁ᶜ : Set α)ᶜ
    have ho₀ : IsOpen U₀ := hW₀.isClosed_compl.isCompact.isClosed_upperClosure.isOpen_compl
    have ho₁ : IsOpen U₁ := hW₁.isClosed_compl.isCompact.isClosed_lowerClosure.isOpen_compl
    have hl₀ : IsLowerSet U₀ := (UpperSet.upper (upperClosure W₀ᶜ)).compl
    have hu₁ : IsUpperSet U₁ := (LowerSet.lower (lowerClosure W₁ᶜ)).compl
    refine ⟨U₀, U₁, ho₀, hl₀, ho₁, hu₁, ?_, ?_, disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_⟩
    · exact fun x hx hmem ↦ let ⟨_, hz, hzx⟩ := mem_upperClosure.mp hmem; hz (hF₀W₀ (hL₀ hzx hx))
    · exact fun x hx hmem ↦ let ⟨_, hz, hxz⟩ := mem_lowerClosure.mp hmem; hz (hF₁W₁ (hU₁ hxz hx))
    · have hxW₀ : x ∈ W₀ := by_contra fun hx ↦ hx₀ (subset_upperClosure hx)
      have hxW₁ : x ∈ W₁ := by_contra fun hx ↦ hx₁ (subset_lowerClosure hx)
      exact hW₁W₀ (mk_mem_prod hxW₁ hxW₀) le_rfl

/-- Every compact preordered topological space with a closed order relation satisfies Nachbin's
ordered normality condition `Order.IsNormallyOrderedSpace`. -/
theorem isNormallyOrderedSpace_of_compactSpace [CompactSpace α] :
    Order.IsNormallyOrderedSpace α := inferInstance

end Order

end CompactClosure

/-! ### Nachbin's monotone Urysohn lemma and compact order-separation -/

namespace Order
section MonotoneUrysohn
variable {α : Type*} [Preorder α] [TopologicalSpace α]

/-- Open-closed lower interpolation in a normally ordered space: between any closed lower set `F`
and open lower neighborhood `W` (`F ⊆ W`), there exist an open lower set `U` and a closed lower
set `C` with `F ⊆ U ⊆ C ⊆ W`. -/
theorem IsNormallyOrderedSpace.exists_isOpen_isClosed_lower [IsNormallyOrderedSpace α]
    {F W : Set α} (hF : IsClosed F) (hLF : IsLowerSet F) (hW : IsOpen W) (hLW : IsLowerSet W)
    (hFW : F ⊆ W) :
    ∃ U C : Set α, IsOpen U ∧ IsLowerSet U ∧ IsClosed C ∧ IsLowerSet C ∧
      F ⊆ U ∧ U ⊆ C ∧ C ⊆ W := by
  obtain ⟨U, V, hoU, hlU, hoV, huV, hFU, hWcV, hdisj⟩ :=
    IsNormallyOrderedSpace.exists_disjoint_isOpen hF hLF hW.isClosed_compl hLW.compl
      (disjoint_compl_right_iff_subset.mpr hFW)
  exact ⟨U, Vᶜ, hoU, hlU, hoV.isClosed_compl, huV.compl, hFU, hdisj.subset_compl_right,
    compl_subset_comm.mp hWcV⟩

/-- Characterization of `Order.IsNormallyOrderedSpace` via open-closed lower set interpolation. -/
theorem isNormallyOrderedSpace_iff_exists_isOpen_isClosed_lower :
    IsNormallyOrderedSpace α ↔
      ∀ ⦃F W : Set α⦄, IsClosed F → IsLowerSet F → IsOpen W → IsLowerSet W → F ⊆ W →
        ∃ U C : Set α, IsOpen U ∧ IsLowerSet U ∧ IsClosed C ∧ IsLowerSet C ∧
          F ⊆ U ∧ U ⊆ C ∧ C ⊆ W := by
  refine ⟨fun _ F W hF hLF hW hLW hFW ↦
    IsNormallyOrderedSpace.exists_isOpen_isClosed_lower hF hLF hW hLW hFW, fun h ↦ ⟨?_⟩⟩
  intro F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd
  obtain ⟨U, C, hoU, hlU, hcC, hlC, hF₀U, hUC, hCF₁c⟩ :=
    h hF₀ hL₀ hF₁.isOpen_compl hU₁.compl hd.subset_compl_right
  exact ⟨U, Cᶜ, hoU, hlU, hcC.isOpen_compl, hlC.compl, hF₀U, subset_compl_comm.mp hCF₁c,
    disjoint_compl_right_iff_subset.mpr hUC⟩

end MonotoneUrysohn

section MonotoneUrysohnResults
variable {α : Type*} [Preorder α] [TopologicalSpace α]

/-- **Nachbin's Monotone Urysohn Lemma**: in a normally ordered preordered space `α`, any disjoint
closed lower set `F₀` and closed upper set `F₁` are separated by a continuous monotone morphism
`f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1)` taking the value `0` on `F₀` and `1` on `F₁`. -/
theorem IsNormallyOrderedSpace.exists_continuousOrderHom_Icc [IsNormallyOrderedSpace α]
    {F₀ F₁ : Set α} (hF₀ : IsClosed F₀) (hL₀ : IsLowerSet F₀) (hF₁ : IsClosed F₁)
    (hU₁ : IsUpperSet F₁) (hd : Disjoint F₀ F₁) :
    ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1),
      (∀ x ∈ F₀, f x = 0) ∧ (∀ x ∈ F₁, f x = 1) := by
  let P : Set α → Set α → Prop :=
    fun C U ↦ (∃ L, IsClosed L ∧ IsLowerSet L ∧ C ⊆ L ∧ L ⊆ U) ∧ IsLowerSet U
  let c : Urysohns.CU P :=
    { C := F₀
      U := F₁ᶜ
      P_C_U := ⟨⟨F₀, hF₀, hL₀, Subset.rfl, hd.subset_compl_right⟩, hU₁.compl⟩
      closed_C := hF₀
      open_U := hF₁.isOpen_compl
      subset := hd.subset_compl_right
      hP := by
        rintro c u _ ⟨⟨L, hLcl, hLlow, hcL, hLu⟩, huLow⟩ u_open _
        obtain ⟨v, C', hvOpen, hvLow, hC'cl, hC'low, hLv, hvC', hC'u⟩ :=
          IsNormallyOrderedSpace.exists_isOpen_isClosed_lower hLcl hLlow u_open huLow hLu
        have hcl : closure v ⊆ C' := hC'cl.closure_subset_iff.mpr hvC'
        exact ⟨v, hvOpen, hcL.trans hLv, hcl.trans hC'u,
          ⟨⟨L, hLcl, hLlow, hcL, hLv⟩, hvLow⟩, ⟨⟨C', hC'cl, hC'low, hcl, hC'u⟩, huLow⟩⟩ }
  have hmono_approx : ∀ (n : ℕ) (d : Urysohns.CU P), Monotone (d.approx n) := fun n ↦
    Nat.recOn n
      (fun d x y hxy ↦ by
        by_cases hx : x ∈ d.Uᶜ
        · simp only [Urysohns.CU.approx, indicator_of_mem hx,
            indicator_of_mem (d.P_C_U.2.compl hxy hx), Pi.one_apply, le_rfl]
        · rw [Urysohns.CU.approx, indicator_of_notMem hx]
          exact d.approx_nonneg 0 y)
      (fun _ ihn d _ _ hxy ↦ midpoint_le_midpoint (ihn d.left hxy) (ihn d.right hxy))
  have hmono_lim : Monotone c.lim :=
    fun _ _ hxy ↦ ciSup_mono (c.bddAbove_range_approx _) fun n ↦ hmono_approx n c hxy
  refine ⟨⟨⟨fun x ↦ ⟨c.lim x, c.lim_mem_Icc x⟩, fun _ _ hxy ↦ hmono_lim hxy⟩,
    c.continuous_lim.subtype_mk _⟩, fun x hx ↦ Subtype.ext (c.lim_of_mem_C x hx),
    fun x hx ↦ Subtype.ext (c.lim_of_notMem_U x (notMem_compl_iff.mpr hx))⟩

/-- Equivalence between `Order.IsNormallyOrderedSpace α` and Nachbin's monotone Urysohn separation
property by continuous monotone `[0, 1]`-valued maps. -/
theorem isNormallyOrderedSpace_iff_monotone_urysohn :
    IsNormallyOrderedSpace α ↔
      ∀ ⦃F₀ F₁ : Set α⦄, IsClosed F₀ → IsLowerSet F₀ → IsClosed F₁ → IsUpperSet F₁ →
        Disjoint F₀ F₁ →
        ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1),
          (∀ x ∈ F₀, f x = 0) ∧ (∀ x ∈ F₁, f x = 1) := by
  refine ⟨fun _ F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd ↦
    IsNormallyOrderedSpace.exists_continuousOrderHom_Icc hF₀ hL₀ hF₁ hU₁ hd, fun h ↦ ⟨?_⟩⟩
  intro F₀ F₁ hF₀ hL₀ hF₁ hU₁ hd
  obtain ⟨f, hf₀, hf₁⟩ := h hF₀ hL₀ hF₁ hU₁ hd
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  refine ⟨f ⁻¹' Iio half, f ⁻¹' Ioi half, isOpen_Iio.preimage f.continuous_toFun,
    (IsLowerSet.Iio half).preimage f.monotone', isOpen_Ioi.preimage f.continuous_toFun,
    (IsUpperSet.Ioi half).preimage f.monotone', ?_, ?_, Ioi_disjoint_Iio_same.symm.preimage f⟩
  · intro x hx; rw [mem_preimage, mem_Iio, hf₀ x hx, ← Subtype.coe_lt_coe]; norm_num [half]
  · intro x hx; rw [mem_preimage, mem_Ioi, hf₁ x hx, ← Subtype.coe_lt_coe]; norm_num [half]

variable (α) in
/-- Three-way equivalence (`List.TFAE`) between `Order.IsNormallyOrderedSpace α`, open-closed lower
set interpolation, and Nachbin's monotone Urysohn separation property. -/
theorem isNormallyOrderedSpace_tfae :
    List.TFAE [
      IsNormallyOrderedSpace α,
      ∀ ⦃F W : Set α⦄, IsClosed F → IsLowerSet F → IsOpen W → IsLowerSet W → F ⊆ W →
        ∃ U C : Set α, IsOpen U ∧ IsLowerSet U ∧ IsClosed C ∧ IsLowerSet C ∧
          F ⊆ U ∧ U ⊆ C ∧ C ⊆ W,
      ∀ ⦃F₀ F₁ : Set α⦄, IsClosed F₀ → IsLowerSet F₀ → IsClosed F₁ → IsUpperSet F₁ →
        Disjoint F₀ F₁ →
        ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1),
          (∀ x ∈ F₀, f x = 0) ∧ (∀ x ∈ F₁, f x = 1) ] := by
  tfae_have 1 ↔ 2 := isNormallyOrderedSpace_iff_exists_isOpen_isClosed_lower
  tfae_have 1 ↔ 3 := isNormallyOrderedSpace_iff_monotone_urysohn
  tfae_finish

/-- Real-valued corollary of Nachbin's monotone Urysohn lemma producing a continuous monotone
function `f : α → ℝ` valued in `[0, 1]` with `f = 0` on `F₀` and `f = 1` on `F₁`. -/
theorem IsNormallyOrderedSpace.exists_continuous_monotone_Icc [IsNormallyOrderedSpace α]
    {F₀ F₁ : Set α} (hF₀ : IsClosed F₀) (hL₀ : IsLowerSet F₀) (hF₁ : IsClosed F₁)
    (hU₁ : IsUpperSet F₁) (hd : Disjoint F₀ F₁) :
    ∃ f : α → ℝ, Continuous f ∧ Monotone f ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ F₀, f x = 0) ∧ (∀ x ∈ F₁, f x = 1) := by
  obtain ⟨g, hg₀, hg₁⟩ :=
    IsNormallyOrderedSpace.exists_continuousOrderHom_Icc hF₀ hL₀ hF₁ hU₁ hd
  exact ⟨fun x ↦ (g x : ℝ), continuous_subtypeVal.comp g.continuous_toFun,
    fun x y hxy ↦ g.monotone' hxy, fun x ↦ (g x).property,
    fun x hx ↦ congrArg Subtype.val (hg₀ x hx), fun x hx ↦ congrArg Subtype.val (hg₁ x hx)⟩

/-- Pointwise separation of `¬ x ≤ y` by continuous monotone `[0, 1]`-valued maps forces
`OrderClosedTopology α`. -/
theorem orderClosedTopology_of_forall_continuousOrderHom_Icc
    (hsep : ∀ ⦃x y : α⦄, ¬ x ≤ y →
      ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1), f y < f x) :
    OrderClosedTopology α := by
  rw [orderClosedTopology_iff_nhds_disjoint]
  intro x y hxy
  obtain ⟨f, hlt⟩ := hsep hxy
  rw [← Subtype.coe_lt_coe] at hlt
  let m : Set.Icc (0 : ℝ) 1 :=
    ⟨((f y : ℝ) + (f x : ℝ)) / 2, by constructor <;> linarith [(f y).property.1, (f x).property.2]⟩
  have hxm : m < f x := Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)
  have hym : f y < m := Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)
  refine ⟨f ⁻¹' Ioi m, f ⁻¹' Iio m, isOpen_Ioi.preimage f.continuous_toFun,
    isOpen_Iio.preimage f.continuous_toFun, hxm, hym, fun u hu v hv huv ↦ ?_⟩
  exact lt_asymm hu (lt_of_le_of_lt (f.monotone' huv) hv)

/-- **Nachbin's Compact Order-Separation Theorem**: in a compact order-closed preordered space, any
pair `x, y` with `¬ x ≤ y` admits `f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1)` satisfying
`f x = 1` and `f y = 0`. -/
theorem exists_continuousOrderHom_Icc_one_zero_of_not_le [CompactSpace α] [OrderClosedTopology α]
    {x y : α} (hxy : ¬ x ≤ y) :
    ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1), f x = 1 ∧ f y = 0 := by
  have hd : Disjoint (lowerClosure ({y} : Set α) : Set α) (upperClosure ({x} : Set α) : Set α) :=
    disjoint_left.mpr fun _ hzy hxz ↦ by
      obtain ⟨_, rfl : _ = y, hzy'⟩ := mem_lowerClosure.mp hzy
      obtain ⟨_, rfl : _ = x, hxz'⟩ := mem_upperClosure.mp hxz
      exact hxy (hxz'.trans hzy')
  obtain ⟨f, hf₀, hf₁⟩ := IsNormallyOrderedSpace.exists_continuousOrderHom_Icc
    (isCompact_singleton.isClosed_lowerClosure) (LowerSet.lower _)
    (isCompact_singleton.isClosed_upperClosure) (UpperSet.upper _) hd
  exact ⟨f, hf₁ x (subset_upperClosure rfl), hf₀ y (subset_lowerClosure rfl)⟩

/-- On a compact preordered space, `OrderClosedTopology α` holds if and only if every pair with
`¬ x ≤ y` is separated by a continuous monotone map into `[0, 1]` sending `x` to `1` and `y` to
`0`. -/
theorem orderClosedTopology_iff_forall_continuousOrderHom_Icc [CompactSpace α] :
    OrderClosedTopology α ↔
      ∀ ⦃x y : α⦄, ¬ x ≤ y →
        ∃ f : ContinuousOrderHom α (Set.Icc (0 : ℝ) 1), f x = 1 ∧ f y = 0 := by
  refine ⟨fun _ x y hxy ↦ exists_continuousOrderHom_Icc_one_zero_of_not_le hxy, fun h ↦ ?_⟩
  refine orderClosedTopology_of_forall_continuousOrderHom_Icc fun x y hxy ↦ ?_
  obtain ⟨f, hfx, hfy⟩ := h hxy
  exact ⟨f, by rw [hfy, hfx]; exact zero_lt_one⟩

end MonotoneUrysohnResults
end Order

/-! ### Priestley cube characterization and separation counterexamples -/

/-- **Priestley's Cube Characterization Theorem**: for a compact partially ordered topological
space `α`, the Priestley separation axiom, separation by continuous monotone boolean morphisms,
closed order-embedding of `PriestleySpace.evalBool`, and closed order-embedding into a boolean
cube `I → Bool` are all equivalent. -/
theorem PriestleySpace.tfae_of_compactSpace {α : Type u} [PartialOrder α] [TopologicalSpace α]
    [CompactSpace α] :
    List.TFAE
      [PriestleySpace α,
        ∀ ⦃x y : α⦄, ¬ x ≤ y → ∃ U : Set α, IsClopen U ∧ IsUpperSet U ∧ x ∈ U ∧ y ∉ U,
        ∀ ⦃x y : α⦄, ¬ x ≤ y → ∃ f : ContinuousOrderHom α Bool, f x = true ∧ f y = false,
        IsClosedEmbedding (PriestleySpace.evalBool (α := α)) ∧
          ∀ x y : α, PriestleySpace.evalBool x ≤ PriestleySpace.evalBool y ↔ x ≤ y,
        ∃ (I : Type u) (e : α → (I → Bool)),
          IsClosedEmbedding e ∧ ∀ x y : α, e x ≤ e y ↔ x ≤ y] := by
  tfae_have 1 ↔ 2 := ⟨fun h _ _ hxy ↦ h.priestley hxy, fun h ↦ ⟨fun hxy ↦ h hxy⟩⟩
  tfae_have 2 → 3 := fun h x y hxy ↦ by
    obtain ⟨U, hcl, hup, hx, hy⟩ := h hxy
    refine ⟨⟨⟨U.boolIndicator, fun a b hab ↦ ?_⟩,
      (continuous_boolIndicator_iff_isClopen U).mpr hcl⟩,
      (U.mem_iff_boolIndicator x).mp hx, (U.notMem_iff_boolIndicator y).mp hy⟩
    rw [Bool.le_iff_imp, ← U.mem_iff_boolIndicator, ← U.mem_iff_boolIndicator]
    exact fun ha ↦ hup hab ha
  tfae_have 3 → 4 := by
    intro h
    have hle : ∀ x y : α, PriestleySpace.evalBool x ≤ PriestleySpace.evalBool y ↔ x ≤ y := by
      intro x y
      refine ⟨fun hev ↦ by_contra fun hxy ↦ ?_, fun hxy ↦ PriestleySpace.monotone_evalBool hxy⟩
      obtain ⟨f, hfx, hfy⟩ := h hxy
      have hf : true ≤ false := by simpa only [PriestleySpace.evalBool_apply, hfx, hfy] using hev f
      exact Bool.false_ne_true (hf rfl)
    have hinj : Function.Injective (PriestleySpace.evalBool (α := α)) := fun x y heq ↦
      le_antisymm ((hle x y).mp heq.le) ((hle y x).mp heq.ge)
    exact ⟨PriestleySpace.continuous_evalBool.isClosedEmbedding hinj, hle⟩
  tfae_have 4 → 5 := fun ⟨he, hle⟩ ↦ ⟨ContinuousOrderHom α Bool, PriestleySpace.evalBool, he, hle⟩
  tfae_have 5 → 1 := fun ⟨_, e, he, hle⟩ ↦ he.isEmbedding.priestleySpace hle
  tfae_finish

namespace Order
/-- The compact order-closed unit interval `[0, 1]` is not a Priestley space because it is
connected and nontrivial. -/
theorem not_priestleySpace_unitInterval : ¬ PriestleySpace (Set.Icc (0 : ℝ) 1) := by
  intro h
  have : TotallySeparatedSpace (Set.Icc (0 : ℝ) 1) := PriestleySpace.toTotallySeparatedSpace
  have hsub : Subsingleton (Set.Icc (0 : ℝ) 1) := subsingleton_of_preconnected_totallyDisconnected
  exact not_subsingleton (Set.Icc (0 : ℝ) 1) hsub

/-- Active separation witness: there exists a nontrivial compact order-closed partially ordered
space (namely `Set.Icc (0 : ℝ) 1`) that is not a Priestley space. -/
theorem exists_compact_orderClosed_not_priestleySpace :
    ∃ (α : Type) (_ : PartialOrder α) (_ : TopologicalSpace α),
      Nontrivial α ∧ CompactSpace α ∧ OrderClosedTopology α ∧ ¬ PriestleySpace α :=
  ⟨Set.Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_priestleySpace_unitInterval⟩

end Order

namespace Topology.WithUpperSet

/-- Partial-order instance on `Topology.WithUpperSet α` inherited from `α`. -/
instance instPartialOrder {α : Type*} [PartialOrder α] :
    PartialOrder (Topology.WithUpperSet α) := ‹PartialOrder α›

end Topology.WithUpperSet

namespace Order

/-- Every preorder equipped with the Alexandrov upper-set topology `Topology.WithUpperSet α` is
normally ordered: every closed upper set is clopen. -/
instance instIsNormallyOrderedSpaceWithUpperSet {α : Type*} [Preorder α] :
    IsNormallyOrderedSpace (Topology.WithUpperSet α) where
  exists_disjoint_isOpen_lower_upper _ F₁ _ _ hF₁ hU₁ hd :=
    ⟨F₁ᶜ, F₁, hF₁.isOpen_compl, hU₁.compl, Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr hU₁,
      hU₁, hd.subset_compl_right, Subset.rfl, disjoint_compl_left⟩

/-- `Topology.WithUpperSet (Fin 2)` is not order-closed, witnessing that ordered normality (even on
a finite compact poset) does not imply `OrderClosedTopology`. -/
theorem not_orderClosedTopology_withUpperSet_fin_two :
    ¬ OrderClosedTopology (Topology.WithUpperSet (Fin 2)) := by
  intro h
  have hnotle : ¬ (Topology.WithUpperSet.toUpperSet (1 : Fin 2) ≤
      Topology.WithUpperSet.toUpperSet 0) :=
    Topology.WithUpperSet.toUpperSet_le_iff.not.mpr (by decide)
  obtain ⟨U, V, _, hV, hxU, hyV, huv⟩ := orderClosedTopology_iff_nhds_disjoint.mp h hnotle
  have h01 : Topology.WithUpperSet.toUpperSet (0 : Fin 2) ≤ Topology.WithUpperSet.toUpperSet 1 :=
    Topology.WithUpperSet.toUpperSet_le_iff.mpr (by decide)
  exact huv _ hxU _ ((Topology.IsUpperSet.isOpen_iff_isUpperSet.mp hV) h01 hyV) le_rfl

/-- Active separation witness: there exists a nontrivial compact normally ordered partially ordered
space (namely `Topology.WithUpperSet (Fin 2)`) that is not order-closed. -/
theorem exists_normallyOrdered_not_orderClosedTopology :
    ∃ (α : Type) (_ : PartialOrder α) (_ : TopologicalSpace α),
      Nontrivial α ∧ CompactSpace α ∧ IsNormallyOrderedSpace α ∧ ¬ OrderClosedTopology α :=
  ⟨Topology.WithUpperSet (Fin 2), inferInstance, inferInstance,
    ⟨⟨Topology.WithUpperSet.toUpperSet 0, Topology.WithUpperSet.toUpperSet 1,
      Topology.WithUpperSet.toUpperSet_inj.not.mpr (by decide)⟩⟩,
    @Finite.compactSpace (Topology.WithUpperSet (Fin 2)) _
      (Finite.of_equiv (Fin 2) Topology.WithUpperSet.toUpperSet),
    inferInstance, not_orderClosedTopology_withUpperSet_fin_two⟩

/-- Three-point overlapping topological space on `Fin 3` carrying the equality partial order and
the topology where a nonempty set is open iff it contains `1`. -/
def FinThreeOverlap : Type := Fin 3

namespace FinThreeOverlap
/-- Equivalence with `Fin 3`. -/
def equivFin : FinThreeOverlap ≃ Fin 3 := Equiv.refl _

/-- Unfolding identity for `FinThreeOverlap.equivFin`. -/
theorem equivFin_def : equivFin = Equiv.refl (Fin 3) := rfl

/-- Finite type instance on `FinThreeOverlap`. -/
instance instFintype : Fintype FinThreeOverlap := Fintype.ofEquiv (Fin 3) equivFin.symm

/-- `FinThreeOverlap` is nontrivial since `0 ≠ 1`. -/
instance instNontrivial : Nontrivial FinThreeOverlap :=
  ⟨⟨equivFin.symm 0, equivFin.symm 1, equivFin.symm.injective.ne (by decide)⟩⟩

/-- Equality partial order (`x ≤ y ↔ x = y`) on `FinThreeOverlap`. -/
instance instPartialOrder : PartialOrder FinThreeOverlap where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm _ _ hab _ := hab

/-- The partial order on `Order.FinThreeOverlap` is equality. -/
@[simp, grind =]
theorem le_iff_eq {a b : FinThreeOverlap} : a ≤ b ↔ a = b := Iff.rfl

/-- Overlapping topology on `FinThreeOverlap`: a set is open iff it is empty or contains `1`. -/
instance instTopologicalSpace : TopologicalSpace FinThreeOverlap where
  IsOpen s := s = ∅ ∨ equivFin.symm 1 ∈ s
  isOpen_univ := Or.inr (mem_univ _)
  isOpen_inter s t hs ht :=
    hs.elim (fun h ↦ Or.inl (h ▸ empty_inter t)) fun h1 ↦
      ht.elim (fun h ↦ Or.inl (h ▸ inter_empty s)) fun h2 ↦ Or.inr ⟨h1, h2⟩
  isOpen_sUnion S hS := by
    by_cases hne : (⋃₀ S).Nonempty
    · obtain ⟨x, s, hsS, hxs⟩ := hne
      exact (hS s hsS).elim (fun hs ↦ False.elim (notMem_empty x (hs ▸ hxs)))
        fun h1 ↦ Or.inr ⟨s, hsS, h1⟩
    · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

/-- A subset of `Order.FinThreeOverlap` is open iff it is empty or contains `equivFin.symm 1`. -/
@[simp, grind =]
theorem isOpen_iff {s : Set FinThreeOverlap} : IsOpen s ↔ s = ∅ ∨ equivFin.symm 1 ∈ s := Iff.rfl

/-- `FinThreeOverlap` is not normally ordered: the disjoint closed singletons `{0}` and `{2}` admit
no disjoint open neighborhoods since every nonempty open set contains `1`. -/
theorem not_isNormallyOrderedSpace : ¬ IsNormallyOrderedSpace FinThreeOverlap := by
  intro h
  let p0 : FinThreeOverlap := equivFin.symm 0
  let p1 : FinThreeOverlap := equivFin.symm 1
  let p2 : FinThreeOverlap := equivFin.symm 2
  have hc0 : IsClosed ({p0} : Set FinThreeOverlap) :=
    isOpen_compl_iff.mp (Or.inr (equivFin.symm.injective.ne (by decide)))
  have hc2 : IsClosed ({p2} : Set FinThreeOverlap) :=
    isOpen_compl_iff.mp (Or.inr (equivFin.symm.injective.ne (by decide)))
  have hl0 : IsLowerSet ({p0} : Set FinThreeOverlap) := fun _ _ hab ha ↦ hab ▸ ha
  have hu2 : IsUpperSet ({p2} : Set FinThreeOverlap) := fun _ _ hab ha ↦ hab ▸ ha
  have hdisj02 : Disjoint ({p0} : Set FinThreeOverlap) {p2} :=
    disjoint_singleton.mpr (equivFin.symm.injective.ne (by decide))
  obtain ⟨U₀, U₁, ho₀, -, ho₁, -, hsub₀, hsub₂, hdisj⟩ :=
    h.exists_disjoint_isOpen hc0 hl0 hc2 hu2 hdisj02
  have h10 : p1 ∈ U₀ := ho₀.resolve_left (ne_empty_iff_nonempty.mpr ⟨p0, hsub₀ rfl⟩)
  have h12 : p1 ∈ U₁ := ho₁.resolve_left (ne_empty_iff_nonempty.mpr ⟨p2, hsub₂ rfl⟩)
  exact disjoint_left.mp hdisj h10 h12

end FinThreeOverlap

/-- Negative witness for `Order.IsNormallyOrderedSpace` on a nontrivial compact partially ordered
space. -/
theorem exists_not_isNormallyOrderedSpace :
    ∃ (α : Type) (_ : PartialOrder α) (_ : TopologicalSpace α),
      Nontrivial α ∧ CompactSpace α ∧ ¬ IsNormallyOrderedSpace α :=
  ⟨FinThreeOverlap, inferInstance, inferInstance, inferInstance, inferInstance,
    FinThreeOverlap.not_isNormallyOrderedSpace⟩

/-- Positive infinite witness: the Cantor boolean cube `ℕ → Bool` is a nontrivial, infinite,
compact Priestley space. -/
theorem exists_compact_priestleySpace_nat_bool :
    Nontrivial (ℕ → Bool) ∧ Infinite (ℕ → Bool) ∧ CompactSpace (ℕ → Bool) ∧
      PriestleySpace (ℕ → Bool) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end Order
end
