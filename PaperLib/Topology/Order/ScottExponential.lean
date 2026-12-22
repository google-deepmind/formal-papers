module

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Sets.Opens

import Mathlib.Data.Finset.Basic
import Mathlib.Topology.Order

/-!
# Scott Exponentials, Complete Distributivity, and Scott-Closed Sub-dcpos

This module develops four foundational pillars of domain theory and point-free topology under
standard Lean axioms:

1. **Scott opens of powersets (Sierpiński power $\Sigma^G$)**: the canonical order isomorphism
   `Order.powersetScottOpensOrderIso G` between upward-closed families of finite subsets
   `LowerSet (Finset G)ᵒᵈ` and the frame of Scott-open subsets
   `TopologicalSpace.Opens (Topology.WithScott (Set G))`.
2. **Scott quotient maps between dcpos**:
   `Topology.WithScott.isQuotientMap_of_surjective_scottContinuous`, showing that a surjective
   Scott-continuous join-semilattice homomorphism between directed-complete join-semilattices is a
   topological quotient map for the Scott topologies.
3. **Constructive complete distributivity and Vickers' continuity criterion**: the totally-below
   relation `Order.TotallyBelow` ($x \lll y$), the completely distributive lattice typeclass
   `Order.IsCompletelyDistributive`, the constructive proof that the frame of Scott opens of any
   continuous complete lattice is completely distributive
   (`Order.IsContinuousPreorder.isCompletelyDistributive_scottOpens`), preservation under
   sup-lattice retractions of frame embeddings
   (`Order.IsCompletelyDistributive.of_frameHom_suplatticeRetract`), and the converse continuity
   criterion (`Order.IsContinuousPreorder.of_scottOpens_completeDistrib`).
4. **Scott-closed subsets of continuous dcpos**: heredity of directed-completeness
   (`Order.IsDirectedComplete.subtype_of_isClosed`), heredity of continuity
   (`Order.IsContinuousPreorder.subtype_of_isClosed`), and coincidence of the subspace Scott
   topology with the intrinsic Scott topology on Scott-closed subsets
   (`Topology.WithScott.subtypeTopology_eq_scott_of_isClosed`).

## Main declarations

- `Order.powersetScottOpensOrderIso`, `Order.powersetScottOpensOrderIso_apply`,
  `Order.powersetScottOpensOrderIso_symm_apply`: canonical order isomorphism
  `LowerSet (Finset G)ᵒᵈ ≃o TopologicalSpace.Opens (Topology.WithScott (Set G))`.
- `Topology.WithScott.isQuotientMap_of_surjective_scottContinuous`: topological quotient property
  of surjective Scott-continuous join-semilattice homomorphisms between directed-complete
  join-semilattices.
- `Order.TotallyBelow`, `Order.totallyBelow_def`, `Order.totallyBelow_iff`,
  `Order.TotallyBelow.le`, `Order.TotallyBelow.wayBelow`, `Order.TotallyBelow.mono`: the
  point-free totally-below relation $x \lll y$ on complete lattices.
- `Order.IsCompletelyDistributive`, `Order.isCompletelyDistributive_iff`,
  `Order.IsCompletelyDistributive.toIsContinuousPreorder`,
  `Order.IsContinuousPreorder.isCompletelyDistributive_scottOpens`,
  `Order.IsCompletelyDistributive.of_frameHom_suplatticeRetract`,
  `Order.IsContinuousPreorder.of_scottOpens_completeDistrib`: constructive complete distributivity
  of frames of Scott opens, invariance under sup-lattice retracts of frame homomorphisms, and
  Vickers' characterization of continuous complete lattices.
- `Order.IsDirectedComplete.subtype_of_isClosed`,
  `Order.IsContinuousPreorder.subtype_of_isClosed`,
  `Topology.WithScott.subtypeTopology_eq_scott_of_isClosed`: Scott-closed sub-dcpo permanence,
  continuity inheritance, and Scott subspace topology coincidence.
- `Order.totallyBelow_true_true`, `Order.not_totallyBelow_bot_bot`,
  `Order.isCompletelyDistributive_bool`, `Order.isCompletelyDistributive_set_nat`,
  `Order.isCompletelyDistributive_scottOpens_set_nat`,
  `Order.nonempty_powersetScottOpensOrderIso_nat`,
  `Topology.WithScott.isQuotientMap_evenPreimage_set_nat`,
  `Order.isDirectedComplete_Iic_true_bool`, `Order.isContinuousPreorder_Iic_true_bool`:
  non-vacuity and sharpness witnesses on `Bool`, `Set ℕ`, and `Set.Iic true`.

## References

* Peter F. Faul, Graham Manuell, *Machine Space I: Weak exponentials and quantification over
  compact spaces*, arXiv:2209.11339 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Filter TopologicalSpace
open scoped Topology

universe u v

namespace Order

section PowersetScottOpens

private lemma exists_mem_directed_superset_finset {G : Type u}
    {D : Set (Topology.WithScott (Set G))} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {S : Topology.WithScott (Set G)} (hDlub : IsLUB D S) (F : Finset G)
    (hFS : (F : Set G) ⊆ Topology.WithScott.ofScott S) :
    ∃ d ∈ D, (F : Set G) ⊆ Topology.WithScott.ofScott d := by
  classical
  have hDlub' : IsLUB (Topology.WithScott.ofScott '' D) (Topology.WithScott.ofScott S) := by
    refine ⟨?_, fun B hB ↦ hDlub.2 fun d hdD ↦ hB ⟨d, hdD, rfl⟩⟩
    rintro _ ⟨d, hdD, rfl⟩
    exact hDlub.1 hdD
  have hSe : Topology.WithScott.ofScott S = ⋃ d ∈ D, Topology.WithScott.ofScott d := by
    have hsup : Topology.WithScott.ofScott S = sSup (Topology.WithScott.ofScott '' D) :=
      hDlub'.unique (isLUB_sSup (Topology.WithScott.ofScott '' D))
    rw [hsup, sSup_eq_sUnion, sUnion_eq_biUnion, biUnion_image]
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨d₀, hd₀⟩ := hDne
    exact ⟨d₀, hd₀, by simp⟩
  | @insert a F' _ ih =>
    have haS : a ∈ Topology.WithScott.ofScott S :=
      hFS (Finset.mem_coe.mpr (Finset.mem_insert_self a F'))
    rw [hSe, mem_iUnion₂] at haS
    obtain ⟨d₁, hd₁D, had₁⟩ := haS
    obtain ⟨d₂, hd₂D, hF'd₂⟩ := ih (fun x hx ↦ hFS (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx))))
    obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
    refine ⟨d, hdD, ?_⟩
    rw [Finset.coe_insert, insert_subset_iff]
    exact ⟨hd₁d had₁, hF'd₂.trans hd₂d⟩

/-- **Scott-Open Subsets of a Powerset (`\Sigma^G`)**: canonical order isomorphism between
upward-closed families of finite subsets `LowerSet (Finset G)ᵒᵈ` and the frame of Scott-open
subsets `TopologicalSpace.Opens (Topology.WithScott (Set G))`. -/
@[expose]
def powersetScottOpensOrderIso (G : Type u) :
    LowerSet (Finset G)ᵒᵈ ≃o Opens (Topology.WithScott (Set G)) :=
  RelIso.mk (r := (· ≤ ·)) (s := (· ≤ ·))
    { toFun := fun U ↦
        { carrier := {S : Topology.WithScott (Set G) |
            ∃ F : Finset G, OrderDual.toDual F ∈ U ∧
              (F : Set G) ⊆ Topology.WithScott.ofScott S}
          is_open' := by
            rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ),
              dirSupInaccOn_univ]
            refine ⟨?_, ?_⟩
            · rintro S₁ S₂ h₁₂ ⟨F, hFU, hFS₁⟩
              exact ⟨F, hFU, hFS₁.trans h₁₂⟩
            · rintro D hDne hDdir S hDlub ⟨F, hFU, hFS⟩
              obtain ⟨d, hdD, hFd⟩ := exists_mem_directed_superset_finset hDne hDdir hDlub F hFS
              exact ⟨d, hdD, F, hFU, hFd⟩ }
      invFun := fun 𝒱 ↦
        { carrier := {x : (Finset G)ᵒᵈ |
            Topology.WithScott.toScott ((OrderDual.ofDual x : Finset G) : Set G) ∈ 𝒱}
          lower' := by
            intro x y hxy hy
            have hle : (OrderDual.ofDual x : Finset G) ⊆ (OrderDual.ofDual y : Finset G) :=
              OrderDual.ofDual_le_ofDual.mpr hxy
            have hsub : Topology.WithScott.toScott ((OrderDual.ofDual x : Finset G) : Set G) ≤
                Topology.WithScott.toScott ((OrderDual.ofDual y : Finset G) : Set G) :=
              Finset.coe_subset.mpr hle
            have hup : IsUpperSet (𝒱 : Set (Topology.WithScott (Set G))) :=
              Topology.IsScott.isUpperSet_of_isOpen (D := univ) 𝒱.isOpen
            exact hup hsub hy }
      left_inv := fun U ↦ by
        ext x
        constructor
        · rintro ⟨F, hFU, hFx⟩
          have hle : x ≤ OrderDual.toDual F := Finset.coe_subset.mp hFx
          exact U.lower' hle hFU
        · intro hx
          exact ⟨(OrderDual.ofDual x : Finset G), hx, Subset.rfl⟩
      right_inv := fun 𝒱 ↦ by
        ext S
        constructor
        · rintro ⟨F, hF𝒱, hFS⟩
          have hup : IsUpperSet (𝒱 : Set (Topology.WithScott (Set G))) :=
            Topology.IsScott.isUpperSet_of_isOpen (D := univ) 𝒱.isOpen
          exact hup hFS hF𝒱
        · intro hS𝒱
          classical
          let D : Set (Topology.WithScott (Set G)) :=
            {d | ∃ F : Finset G, (F : Set G) ⊆ Topology.WithScott.ofScott S ∧
              Topology.WithScott.toScott (F : Set G) = d}
          have hDne : D.Nonempty := ⟨Topology.WithScott.toScott (∅ : Set G), ∅, by simp, by simp⟩
          have hDdir : DirectedOn (· ≤ ·) D := by
            rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
            refine ⟨Topology.WithScott.toScott ((F₁ ∪ F₂ : Finset G) : Set G),
              ⟨F₁ ∪ F₂, ?_, rfl⟩, ?_, ?_⟩
            · rw [Finset.coe_union]
              exact union_subset hF₁ hF₂
            · exact Finset.coe_subset.mpr Finset.subset_union_left
            · exact Finset.coe_subset.mpr Finset.subset_union_right
          have hDlub : IsLUB D S := by
            refine ⟨?_, fun B hB g hgS ↦ ?_⟩
            · rintro _ ⟨F, hF, rfl⟩
              exact hF
            · have hsubg : (({g} : Finset G) : Set G) ⊆ Topology.WithScott.ofScott S := by
                intro x hx
                obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hx)
                exact hgS
              have hmem : Topology.WithScott.toScott (({g} : Finset G) : Set G) ∈ D :=
                ⟨{g}, hsubg, rfl⟩
              have hle : (({g} : Finset G) : Set G) ⊆ Topology.WithScott.ofScott B := hB hmem
              exact hle (Finset.mem_coe.mpr (Finset.mem_singleton_self g))
          have hVboth :=
            (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp 𝒱.isOpen
          have hVinacc : DirSupInacc (𝒱 : Set (Topology.WithScott (Set G))) :=
            dirSupInaccOn_univ.mp hVboth.2
          obtain ⟨_, ⟨F, hFS, rfl⟩, hF𝒱⟩ := hVinacc hDne hDdir hDlub hS𝒱
          exact ⟨F, hF𝒱, hFS⟩ }
    (fun {U V} ↦ by
      constructor
      · intro hUV x hxU
        have hmem : Topology.WithScott.toScott ((OrderDual.ofDual x : Finset G) : Set G) ∈
            {S : Topology.WithScott (Set G) |
              ∃ F : Finset G, OrderDual.toDual F ∈ U ∧
                (F : Set G) ⊆ Topology.WithScott.ofScott S} :=
          ⟨(OrderDual.ofDual x : Finset G), hxU, Subset.rfl⟩
        obtain ⟨F, hFV, hFx⟩ := hUV hmem
        have hle : x ≤ OrderDual.toDual F := Finset.coe_subset.mp hFx
        exact V.lower' hle hFV
      · rintro hUV S ⟨F, hFU, hFS⟩
        exact ⟨F, hUV hFU, hFS⟩)

/-- Unfolding equation for `Order.powersetScottOpensOrderIso`. -/
theorem powersetScottOpensOrderIso_def (G : Type u) (U : LowerSet (Finset G)ᵒᵈ) :
    (powersetScottOpensOrderIso G U : Set (Topology.WithScott (Set G))) =
      {S : Topology.WithScott (Set G) |
        ∃ F : Finset G, OrderDual.toDual F ∈ U ∧ (F : Set G) ⊆ Topology.WithScott.ofScott S} :=
  rfl

/-- Membership characterization for `Order.powersetScottOpensOrderIso`. -/
@[simp, grind =]
theorem powersetScottOpensOrderIso_apply (G : Type u) (U : LowerSet (Finset G)ᵒᵈ)
    (S : Topology.WithScott (Set G)) :
    S ∈ powersetScottOpensOrderIso G U ↔
      ∃ F : Finset G, OrderDual.toDual F ∈ U ∧ (F : Set G) ⊆ Topology.WithScott.ofScott S :=
  Iff.rfl

/-- Unfolding equation for `(Order.powersetScottOpensOrderIso G).symm`. -/
theorem powersetScottOpensOrderIso_symm_def (G : Type u)
    (𝒱 : Opens (Topology.WithScott (Set G))) :
    ((powersetScottOpensOrderIso G).symm 𝒱 : Set (Finset G)ᵒᵈ) =
      {x : (Finset G)ᵒᵈ |
        Topology.WithScott.toScott ((OrderDual.ofDual x : Finset G) : Set G) ∈ 𝒱} :=
  rfl

/-- Membership characterization for `(Order.powersetScottOpensOrderIso G).symm`. -/
@[simp, grind =]
theorem powersetScottOpensOrderIso_symm_apply (G : Type u)
    (𝒱 : Opens (Topology.WithScott (Set G))) (x : (Finset G)ᵒᵈ) :
    x ∈ (powersetScottOpensOrderIso G).symm 𝒱 ↔
      Topology.WithScott.toScott ((OrderDual.ofDual x : Finset G) : Set G) ∈ 𝒱 :=
  Iff.rfl

end PowersetScottOpens

section TotallyBelowAndCompleteDistributivity

/-- In a complete lattice `L`, `x` is *totally below* `y` (`TotallyBelow x y`, written $x \lll y$)
if every subset `S : Set L` with `y ≤ sSup S` contains an element `s ∈ S` with `x ≤ s`. -/
@[expose]
def TotallyBelow {L : Type*} [CompleteLattice L] (x y : L) : Prop :=
  ∀ ⦃S : Set L⦄, y ≤ sSup S → ∃ s ∈ S, x ≤ s

/-- Unfolding equation for `Order.TotallyBelow`. -/
theorem totallyBelow_def {L : Type*} [CompleteLattice L] (x y : L) :
    TotallyBelow x y = ∀ ⦃S : Set L⦄, y ≤ sSup S → ∃ s ∈ S, x ≤ s :=
  rfl

/-- Characterization of `Order.TotallyBelow`. -/
@[grind =]
theorem totallyBelow_iff {L : Type*} [CompleteLattice L] {x y : L} :
    TotallyBelow x y ↔ ∀ ⦃S : Set L⦄, y ≤ sSup S → ∃ s ∈ S, x ≤ s :=
  Iff.rfl

/-- If `x` is totally below `y`, then `x ≤ y`. -/
theorem TotallyBelow.le {L : Type*} [CompleteLattice L] {x y : L} (h : TotallyBelow x y) :
    x ≤ y := by
  obtain ⟨s, hs, hxs⟩ := h (S := {y}) (by simp)
  exact hxs.trans (mem_singleton_iff.mp hs).le

/-- Every totally-below relation implies the way-below relation (`TotallyBelow x y → WayBelow x y`).
-/
theorem TotallyBelow.wayBelow {L : Type*} [CompleteLattice L] {x y : L} (h : TotallyBelow x y) :
    WayBelow x y :=
  wayBelow_iff_sSup.mpr fun _ _ _ hyS ↦ h hyS

/-- Monotonicity of `Order.TotallyBelow`: `x₁ ≤ x₂`, `TotallyBelow x₂ y₁`, and `y₁ ≤ y₂` imply
`TotallyBelow x₁ y₂`. -/
theorem TotallyBelow.mono {L : Type*} [CompleteLattice L] {x₁ x₂ y₁ y₂ : L}
    (hx : x₁ ≤ x₂) (h : TotallyBelow x₂ y₁) (hy : y₁ ≤ y₂) : TotallyBelow x₁ y₂ := by
  intro S hyS
  obtain ⟨s, hs, hx₂s⟩ := h (hy.trans hyS)
  exact ⟨s, hs, hx.trans hx₂s⟩

/-- Constructive complete distributivity for a complete lattice `L`: every element `y : L` is the
supremum of all elements totally below it (`sSup {x : L | TotallyBelow x y} = y`). -/
class IsCompletelyDistributive (L : Type*) [CompleteLattice L] : Prop where
  /-- Every element equals the supremum of the elements totally below it. -/
  eq_sSup_totallyBelow : ∀ y : L, sSup {x : L | TotallyBelow x y} = y

/-- Characterization of `Order.IsCompletelyDistributive`. -/
@[simp, grind =]
theorem isCompletelyDistributive_iff {L : Type*} [CompleteLattice L] :
    IsCompletelyDistributive L ↔ ∀ y : L, sSup {x : L | TotallyBelow x y} = y :=
  ⟨fun h ↦ h.eq_sSup_totallyBelow, fun h ↦ ⟨h⟩⟩

/-- Every completely distributive complete lattice is a continuous preorder. -/
theorem IsCompletelyDistributive.toIsContinuousPreorder (L : Type*) [CompleteLattice L]
    [IsCompletelyDistributive L] : IsContinuousPreorder L where
  nonempty_wayBelow y := ⟨⊥, bot_wayBelow y⟩
  directedOn_wayBelow y x₁ hx₁ x₂ hx₂ :=
    ⟨x₁ ⊔ x₂, hx₁.sup_left hx₂, le_sup_left, le_sup_right⟩
  isLUB_wayBelow y := by
    refine ⟨fun _ hx ↦ hx.le_of_preorder, fun b hb ↦ ?_⟩
    rw [← IsCompletelyDistributive.eq_sSup_totallyBelow y]
    exact sSup_le fun x hx ↦ hb hx.wayBelow

/-- **Constructive Complete Distributivity of Scott Opens**: if `L` is a continuous complete
lattice, then its frame of Scott-open subsets `TopologicalSpace.Opens (Topology.WithScott L)` is
completely distributive. -/
theorem IsContinuousPreorder.isCompletelyDistributive_scottOpens (L : Type u)
    [CompleteLattice L] [IsContinuousPreorder L] :
    IsCompletelyDistributive (Opens (Topology.WithScott L)) where
  eq_sSup_totallyBelow U := by
    refine le_antisymm (sSup_le fun V hV ↦ hV.le) fun y hyU ↦ ?_
    obtain ⟨x, hxU, hxy⟩ :=
      ((Topology.IsScott.isOpen_iff_wayBelow (P := Topology.WithScott L)).mp U.isOpen).2 y hyU
    let V : Opens (Topology.WithScott L) :=
      ⟨wayBelowIoi x, Topology.IsScott.isOpen_wayBelowIoi x⟩
    have hVU : TotallyBelow V U := by
      intro 𝒮 hU𝒮
      have hxS : x ∈ (sSup 𝒮 : Opens (Topology.WithScott L)) := hU𝒮 hxU
      rw [Opens.mem_sSup] at hxS
      obtain ⟨W, hW𝒮, hxW⟩ := hxS
      refine ⟨W, hW𝒮, fun z hzV ↦ ?_⟩
      have hup : IsUpperSet (W : Set (Topology.WithScott L)) :=
        Topology.IsScott.isUpperSet_of_isOpen (D := univ) W.isOpen
      exact hup (WayBelow.le_of_preorder hzV) hxW
    have hyV : y ∈ V := hxy
    exact (le_sSup (s := {W : Opens (Topology.WithScott L) | TotallyBelow W U}) hVU) hyV

/-- **Invariance under Sup-Lattice Retracts of Frame Embeddings**: if `i : FrameHom N M` is a
frame homomorphism and `r : M → N` is a sup-preserving left inverse (`r (i y) = y`), then complete
distributivity of `M` transfers to `N`. -/
theorem IsCompletelyDistributive.of_frameHom_suplatticeRetract {M : Type u} {N : Type v}
    [Frame M] [Frame N] [IsCompletelyDistributive M] (i : FrameHom N M) (r : M → N)
    (hr_sup : ∀ S : Set M, r (sSup S) = sSup (r '' S)) (hri : ∀ y : N, r (i y) = y) :
    IsCompletelyDistributive N where
  eq_sSup_totallyBelow y := by
    have hr_mono : Monotone r := by
      intro a b hab
      have hpair : r (sSup {a, b}) = r a ⊔ r b := by
        rw [hr_sup {a, b}, image_pair, sSup_pair]
      have hsup : sSup {a, b} = b := by
        rw [sSup_pair, sup_eq_right.mpr hab]
      rw [hsup] at hpair
      exact le_sup_left.trans_eq hpair.symm
    refine le_antisymm (sSup_le fun x hx ↦ hx.le) ?_
    have hiy : i y = sSup {a : M | TotallyBelow a (i y)} :=
      (IsCompletelyDistributive.eq_sSup_totallyBelow (i y)).symm
    have hy_eq : y = sSup (r '' {a : M | TotallyBelow a (i y)}) := by
      calc y = r (i y) := (hri y).symm
        _ = r (sSup {a : M | TotallyBelow a (i y)}) := by
            conv_lhs => rw [hiy]
        _ = sSup (r '' {a : M | TotallyBelow a (i y)}) := hr_sup _
    conv_lhs => rw [hy_eq]
    refine sSup_le_sSup ?_
    rintro _ ⟨a, ha, rfl⟩ S hyS
    have hiyS : i y ≤ sSup (i '' S) := by
      calc i y ≤ i (sSup S) := OrderHomClass.mono i hyS
        _ = sSup (i '' S) := map_sSup i S
    obtain ⟨m, ⟨s, hsS, rfl⟩, hais⟩ := ha hiyS
    exact ⟨s, hsS, (hr_mono hais).trans_eq (hri s)⟩

/-- **Vickers' Continuity Criterion**: if the frame of Scott-open subsets
`TopologicalSpace.Opens (Topology.WithScott L)` of a complete lattice `L` is completely
distributive, then `L` is a continuous complete lattice. -/
theorem IsContinuousPreorder.of_scottOpens_completeDistrib (L : Type u) [CompleteLattice L]
    [IsCompletelyDistributive (Opens (Topology.WithScott L))] :
    IsContinuousPreorder L where
  nonempty_wayBelow u := ⟨⊥, bot_wayBelow u⟩
  directedOn_wayBelow u x₁ hx₁ x₂ hx₂ :=
    ⟨x₁ ⊔ x₂, hx₁.sup_left hx₂, le_sup_left, le_sup_right⟩
  isLUB_wayBelow u := by
    refine ⟨fun _ hx ↦ hx.le_of_preorder, fun b hb ↦ ?_⟩
    by_contra hub
    let U : Opens (Topology.WithScott L) :=
      ⟨(Iic (Topology.WithScott.toScott b))ᶜ, isClosed_Iic.isOpen_compl⟩
    have huU : Topology.WithScott.toScott u ∈ U := hub
    have hUeq : U = sSup {V : Opens (Topology.WithScott L) | TotallyBelow V U} :=
      (IsCompletelyDistributive.eq_sSup_totallyBelow U).symm
    have huSup : Topology.WithScott.toScott u ∈
        sSup {V : Opens (Topology.WithScott L) | TotallyBelow V U} :=
      hUeq ▸ huU
    rw [Opens.mem_sSup] at huSup
    obtain ⟨V, hVU, huV⟩ := huSup
    let 𝒮 : Set (Opens (Topology.WithScott L)) :=
      {W : Opens (Topology.WithScott L) | ¬ (V ≤ W)}
    have hnotUS : ¬ (U ≤ sSup 𝒮) := by
      intro hle
      obtain ⟨W, hW𝒮, hVW⟩ := hVU hle
      exact hW𝒮 hVW
    have hex_z : ∃ z : Topology.WithScott L,
        z ∈ U ∧ ∀ W : Opens (Topology.WithScott L), z ∈ W → V ≤ W := by
      by_contra! hall
      refine hnotUS fun z hzU ↦ ?_
      obtain ⟨W, hzW, hnotVW⟩ := hall z hzU
      rw [Opens.mem_sSup]
      exact ⟨W, hnotVW, hzW⟩
    obtain ⟨z, hzU, hzW⟩ := hex_z
    have hz_le_V : ∀ v ∈ V, Topology.WithScott.ofScott z ≤ Topology.WithScott.ofScott v := by
      intro v hvV
      by_contra hzv
      let Wv : Opens (Topology.WithScott L) := ⟨(Iic v)ᶜ, isClosed_Iic.isOpen_compl⟩
      have hzWv : z ∈ Wv := hzv
      have hVWv : V ≤ Wv := hzW Wv hzWv
      exact hVWv hvV le_rfl
    let x : L := sInf (Topology.WithScott.ofScott '' (V : Set (Topology.WithScott L)))
    have hzx : Topology.WithScott.ofScott z ≤ x := by
      refine le_sInf ?_
      rintro _ ⟨v, hvV, rfl⟩
      exact hz_le_V v hvV
    have hxu : WayBelow x u := by
      refine wayBelow_iff_sSup.mpr fun S hSne hSdir huS ↦ ?_
      have hVboth :=
        (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp V.isOpen
      have hsupV : Topology.WithScott.toScott (sSup S) ∈ V := hVboth.1 huS huV
      let DS : Set (Topology.WithScott L) := Topology.WithScott.toScott '' S
      have hDSne : DS.Nonempty := hSne.image _
      have hDSdir : DirectedOn (· ≤ ·) DS := directedOn_image.mpr hSdir
      have hDSlub : IsLUB DS (Topology.WithScott.toScott (sSup S)) := by
        refine ⟨?_, fun w hw ↦ sSup_le fun s hsS ↦ hw ⟨s, hsS, rfl⟩⟩
        rintro _ ⟨s, hsS, rfl⟩
        exact le_sSup hsS
      have hVinacc : DirSupInacc (V : Set (Topology.WithScott L)) :=
        dirSupInaccOn_univ.mp hVboth.2
      obtain ⟨_, ⟨s, hsS, rfl⟩, hsV⟩ := hVinacc hDSne hDSdir hDSlub hsupV
      exact ⟨s, hsS, sInf_le ⟨Topology.WithScott.toScott s, hsV, rfl⟩⟩
    exact hzU (hzx.trans (hb hxu))

end TotallyBelowAndCompleteDistributivity

end Order

namespace Topology.WithScott

section QuotientMap

/-- **Scott Quotient Maps between Dcpos**: any surjective Scott-continuous join-semilattice
homomorphism from a directed-complete join-semilattice `P` onto a join-semilattice `Q` induces a
topological quotient map on the corresponding Scott spaces. -/
theorem isQuotientMap_of_surjective_scottContinuous {P : Type u} {Q : Type v}
    [SemilatticeSup P] [SemilatticeSup Q] [Order.IsDirectedComplete P]
    {f : P → Q} (hf_surj : Function.Surjective f)
    (hf_scott : UpperScottContinuous f) (hf_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) :
    IsQuotientMap (fun x : WithScott P ↦ toScott (f (ofScott x))) := by
  let g : WithScott P → WithScott Q := fun x ↦ toScott (f (ofScott x))
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun F ↦ ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩⟩
  · intro y
    obtain ⟨a, ha⟩ := hf_surj (ofScott y)
    exact ⟨toScott a, congrArg toScott ha⟩
  · have hg_cont : Continuous g :=
      (IsScott.upperScottContinuousOn_iff_continuous (D := univ) fun _ _ _ ↦ mem_univ _).mp
        hf_scott.upperScottContinuousOn
    exact hF.preimage hg_cont
  · rw [← isOpen_compl_iff] at hF ⊢
    change IsOpen (g ⁻¹' Fᶜ) at hF
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    have hpre_both :=
      (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hF
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ hy₁₂ hy₁U
      obtain ⟨a₁, ha₁⟩ := hf_surj (ofScott y₁)
      obtain ⟨b₀, hb₀⟩ := hf_surj (ofScott y₂)
      have hy₁₂' : ofScott y₁ ≤ ofScott y₂ := hy₁₂
      have hfb : f (a₁ ⊔ b₀) = ofScott y₂ := by
        rw [hf_sup, ha₁, hb₀, sup_eq_right.mpr hy₁₂']
      have ha₁_pre : toScott a₁ ∈ g ⁻¹' Fᶜ := by
        change toScott (f a₁) ∈ Fᶜ
        rw [ha₁]
        exact hy₁U
      have hb_pre : toScott (a₁ ⊔ b₀) ∈ g ⁻¹' Fᶜ :=
        hpre_both.1 (le_sup_left : a₁ ≤ a₁ ⊔ b₀) ha₁_pre
      change toScott (f (a₁ ⊔ b₀)) ∈ Fᶜ at hb_pre
      rwa [hfb] at hb_pre
    · intro D hDne hDdir y hDlub hyU
      let E : Set P := f ⁻¹' (ofScott ⁻¹' D)
      have hEne : E.Nonempty := by
        obtain ⟨d₀, hd₀D⟩ := hDne
        obtain ⟨a₀, ha₀⟩ := hf_surj (ofScott d₀)
        refine ⟨a₀, ?_⟩
        change toScott (f a₀) ∈ D
        rw [ha₀]
        exact hd₀D
      have hEdir : DirectedOn (· ≤ ·) E := by
        intro a₁ ha₁ a₂ ha₂
        obtain ⟨d, hdD, hd₁, hd₂⟩ := hDdir (toScott (f a₁)) ha₁ (toScott (f a₂)) ha₂
        obtain ⟨b₀, hb₀⟩ := hf_surj (ofScott d)
        refine ⟨(a₁ ⊔ a₂) ⊔ b₀, ?_, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left⟩
        change toScott (f ((a₁ ⊔ a₂) ⊔ b₀)) ∈ D
        have hd₁' : f a₁ ≤ ofScott d := hd₁
        have hd₂' : f a₂ ≤ ofScott d := hd₂
        have hfb : f ((a₁ ⊔ a₂) ⊔ b₀) = ofScott d := by
          rw [hf_sup, hf_sup, hb₀, sup_eq_right.mpr (sup_le hd₁' hd₂')]
        rw [hfb]
        exact hdD
      obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hEne hEdir
      have hfulub : IsLUB (f '' E) (f u) := hf_scott hEne hEdir hulub
      have hfE_eq : f '' E = ofScott ⁻¹' D := image_preimage_eq _ hf_surj
      have hDlub' : IsLUB D (toScott (f u)) := by
        refine ⟨fun d hdD ↦ ?_, fun w hw ↦ ?_⟩
        · have hd_im : ofScott d ∈ f '' E := hfE_eq.symm ▸ hdD
          exact hfulub.1 hd_im
        · refine hfulub.2 ?_
          rw [hfE_eq]
          intro d hdD
          exact hw hdD
      have hfu_eq : toScott (f u) = y := hDlub'.unique hDlub
      have hu_pre : toScott u ∈ g ⁻¹' Fᶜ := by
        change toScott (f u) ∈ Fᶜ
        rw [hfu_eq]
        exact hyU
      let ES : Set (WithScott P) := toScott '' E
      have hESne : ES.Nonempty := hEne.image _
      have hESdir : DirectedOn (· ≤ ·) ES := directedOn_image.mpr hEdir
      have hESlub : IsLUB ES (toScott u) := by
        refine ⟨?_, fun w hw ↦ hulub.2 fun e heE ↦ hw ⟨e, heE, rfl⟩⟩
        rintro _ ⟨e, heE, rfl⟩
        exact hulub.1 heE
      have hpre_inacc : DirSupInacc (g ⁻¹' Fᶜ) :=
        dirSupInaccOn_univ.mp hpre_both.2
      obtain ⟨_, ⟨e, heE, rfl⟩, he_pre⟩ := hpre_inacc hESne hESdir hESlub hu_pre
      exact ⟨toScott (f e), heE, he_pre⟩

end QuotientMap

end Topology.WithScott

namespace Order

section ClosedSubdcpo

private lemma isLowerSet_and_dirSupClosed_of_scottClosed {D : Type u} [Preorder D] {C : Set D}
    (hC : IsClosed (Topology.WithScott.ofScott ⁻¹' C)) :
    IsLowerSet C ∧ DirSupClosed C := by
  have h := (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed
    (α := Topology.WithScott D)).mp hC
  exact ⟨h.1, h.2⟩

/-- **Directed-Completeness of Scott-Closed Subsets**: every Scott-closed subset `C` of a
directed-complete poset `D` is itself a directed-complete poset under the induced order. -/
theorem IsDirectedComplete.subtype_of_isClosed {D : Type u} [PartialOrder D]
    [IsDirectedComplete D] {C : Set D} (hC : IsClosed (Topology.WithScott.ofScott ⁻¹' C)) :
    IsDirectedComplete C where
  exists_isLUB E hEne hEdir := by
    have hCdsc : DirSupClosed C :=
      (isLowerSet_and_dirSupClosed_of_scottClosed hC).2
    let E' : Set D := Subtype.val '' E
    have hE'ne : E'.Nonempty := hEne.image _
    have hE'dir : DirectedOn (· ≤ ·) E' := directedOn_image.mpr hEdir
    obtain ⟨u, hulub⟩ := IsDirectedComplete.exists_isLUB hE'ne hE'dir
    have huC : u ∈ C := hCdsc (Subtype.coe_image_subset C E) hE'ne hE'dir hulub
    refine ⟨⟨u, huC⟩, ⟨fun e heE ↦ hulub.1 ⟨e, heE, rfl⟩, fun b hb ↦ hulub.2 ?_⟩⟩
    rintro _ ⟨e, heE, rfl⟩
    exact hb heE

private lemma wayBelow_subtype_of_wayBelow_of_scottClosed {D : Type u} [PartialOrder D]
    [IsDirectedComplete D] {C : Set D} (hC : IsClosed (Topology.WithScott.ofScott ⁻¹' C))
    {x y : C} (hxy : WayBelow (x : D) (y : D)) : WayBelow x y := by
  have hCdsc : DirSupClosed C :=
    (isLowerSet_and_dirSupClosed_of_scottClosed hC).2
  refine wayBelow_iff.mpr fun E u hEne hEdir hElub hyu ↦ ?_
  let E' : Set D := Subtype.val '' E
  have hE'ne : E'.Nonempty := hEne.image _
  have hE'dir : DirectedOn (· ≤ ·) E' := directedOn_image.mpr hEdir
  obtain ⟨v, hvlub⟩ := IsDirectedComplete.exists_isLUB hE'ne hE'dir
  have hvC : v ∈ C := hCdsc (Subtype.coe_image_subset C E) hE'ne hE'dir hvlub
  have hvlubC : IsLUB E (⟨v, hvC⟩ : C) :=
    ⟨fun e heE ↦ hvlub.1 ⟨e, heE, rfl⟩,
      fun b hb ↦ hvlub.2 (by rintro _ ⟨e, heE, rfl⟩; exact hb heE)⟩
  have hvu : (⟨v, hvC⟩ : C) = u := hvlubC.unique hElub
  have hvuD : v = (u : D) := congrArg Subtype.val hvu
  rw [hvuD] at hvlub
  obtain ⟨_, ⟨d, hdE, rfl⟩, hxd⟩ := (wayBelow_iff.mp hxy) (u : D) hE'ne hE'dir hvlub hyu
  exact ⟨d, hdE, hxd⟩

/-- **Continuity of Scott-Closed Sub-dcpos**: every Scott-closed subset `C` of a continuous
directed-complete poset `D` is itself a continuous directed-complete poset. -/
theorem IsContinuousPreorder.subtype_of_isClosed {D : Type u} [PartialOrder D]
    [IsDirectedComplete D] [IsContinuousPreorder D] {C : Set D}
    (hC : IsClosed (Topology.WithScott.ofScott ⁻¹' C)) :
    IsContinuousPreorder C := by
  have hClow : IsLowerSet C := (isLowerSet_and_dirSupClosed_of_scottClosed hC).1
  obtain ⟨hneD, hdirD, hlubD⟩ := (isContinuousPreorder_iff (P := D)).mp ‹_›
  have hmemC : ∀ (y : C) (z : D), WayBelow z (y : D) → z ∈ C :=
    fun y _ hzy ↦ hClow (WayBelow.le_of_preorder hzy) y.property
  let A : C → Set C := fun y ↦ {a : C | WayBelow (a : D) (y : D)}
  have hA_sub : ∀ y : C, A y ⊆ {x : C | WayBelow x y} :=
    fun y _ ha ↦ wayBelow_subtype_of_wayBelow_of_scottClosed hC ha
  have hA_ne : ∀ y : C, (A y).Nonempty := by
    intro y
    obtain ⟨z, hzy⟩ := hneD (y : D)
    exact ⟨⟨z, hmemC y z hzy⟩, hzy⟩
  have hA_dir : ∀ y : C, DirectedOn (· ≤ ·) (A y) := by
    intro y a₁ ha₁ a₂ ha₂
    obtain ⟨z, hzy, hz₁, hz₂⟩ := hdirD (y : D) (a₁ : D) ha₁ (a₂ : D) ha₂
    exact ⟨⟨z, hmemC y z hzy⟩, hzy, hz₁, hz₂⟩
  have hA_lub : ∀ y : C, IsLUB (A y) y := by
    intro y
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha' : WayBelow (a : D) (y : D) := ha
      exact ha'.le_of_preorder
    · refine (hlubD (y : D)).2 fun z hzy ↦ ?_
      exact hb (a := ⟨z, hmemC y z hzy⟩) hzy
  refine ⟨fun y ↦ (hA_ne y).mono (hA_sub y), ?_, ?_⟩
  · intro y x₁ hx₁ x₂ hx₂
    obtain ⟨a₁, ha₁, hxa₁⟩ := (wayBelow_iff.mp hx₁) y (hA_ne y) (hA_dir y) (hA_lub y) le_rfl
    obtain ⟨a₂, ha₂, hxa₂⟩ := (wayBelow_iff.mp hx₂) y (hA_ne y) (hA_dir y) (hA_lub y) le_rfl
    obtain ⟨a, ha, ha₁a, ha₂a⟩ := hA_dir y a₁ ha₁ a₂ ha₂
    exact ⟨a, hA_sub y ha, hxa₁.trans ha₁a, hxa₂.trans ha₂a⟩
  · intro y
    refine ⟨fun _ hx ↦ WayBelow.le_of_preorder hx, fun b hb ↦ ?_⟩
    exact (hA_lub y).2 fun a ha ↦ hb (hA_sub y ha)

end ClosedSubdcpo

end Order

namespace Topology.WithScott

section SubtypeTopology

/-- **Subspace Scott Topology Coincidence**: for any Scott-closed subset `C` of a
directed-complete poset `D`, the subspace topology on `{x : WithScott D // ofScott x ∈ C}`
coincides with its intrinsic Scott topology `Topology.scott _ Set.univ`. -/
theorem subtypeTopology_eq_scott_of_isClosed {D : Type u} [PartialOrder D]
    [Order.IsDirectedComplete D] {C : Set D} (hC : IsClosed (ofScott ⁻¹' C)) :
    (inferInstance : TopologicalSpace {x : WithScott D // ofScott x ∈ C}) =
      scott {x : WithScott D // ofScott x ∈ C} univ := by
  let Y := {x : WithScott D // ofScott x ∈ C}
  let ι : Y → WithScott D := Subtype.val
  have hCboth := (IsScott.isClosed_iff_isLowerSet_and_dirSupClosed
    (α := WithScott D)).mp hC
  let tY : TopologicalSpace Y := scott Y univ
  have hIS : @IsScott Y univ _ tY := ⟨rfl⟩
  ext U
  constructor
  · intro hU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, rfl⟩ := hU
    have hVboth := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hVopen
    have hVinacc : DirSupInacc V := dirSupInaccOn_univ.mp hVboth.2
    have h_scott : IsOpen[tY] (ι ⁻¹' V) := by
      rw [@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn Y univ _ tY (ι ⁻¹' V) hIS,
        dirSupInaccOn_univ]
      refine ⟨fun y₁ y₂ hy₁₂ hy₁V ↦ hVboth.1 hy₁₂ hy₁V, ?_⟩
      intro E hEne hEdir y hElub hyV
      let E' : Set (WithScott D) := ι '' E
      have hE'ne : E'.Nonempty := hEne.image _
      have hE'dir : DirectedOn (· ≤ ·) E' := directedOn_image.mpr hEdir
      obtain ⟨u, hulub⟩ := Order.IsDirectedComplete.exists_isLUB hE'ne hE'dir
      have huC : u ∈ ofScott ⁻¹' C := by
        refine hCboth.2 ?_ hE'ne hE'dir hulub
        rintro _ ⟨e, _, rfl⟩
        exact e.property
      have hulubY : IsLUB E (⟨u, huC⟩ : Y) :=
        ⟨fun e heE ↦ hulub.1 ⟨e, heE, rfl⟩,
          fun b hb ↦ hulub.2 (by rintro _ ⟨e, heE, rfl⟩; exact hb heE)⟩
      have huy : (⟨u, huC⟩ : Y) = y := hulubY.unique hElub
      have huyD : u = ι y := congrArg Subtype.val huy
      rw [huyD] at hulub
      obtain ⟨_, ⟨e, heE, rfl⟩, heV⟩ := hVinacc hE'ne hE'dir hulub hyV
      exact ⟨e, heE, heV⟩
    exact h_scott
  · intro hU
    have hUboth :=
      (@IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn Y univ _ tY U hIS).mp hU
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    let F : Set (WithScott D) := (ofScott ⁻¹' C) \ (ι '' U)
    have hFcl : IsClosed F := by
      rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed (α := WithScott D)]
      refine ⟨?_, ?_⟩
      · rintro x₁ x₂ hx₁₂ ⟨hx₁C, hx₁U⟩
        have hx₂C : x₂ ∈ ofScott ⁻¹' C := hCboth.1 hx₁₂ hx₁C
        refine ⟨hx₂C, ?_⟩
        rintro ⟨y₂, hy₂U, hy₂eq⟩
        have hy₂le : y₂ ≤ (⟨x₁, hx₁C⟩ : Y) := by
          change ι y₂ ≤ x₁
          rw [hy₂eq]
          exact hx₁₂
        have hy₁U : (⟨x₁, hx₁C⟩ : Y) ∈ U := hUboth.1 hy₂le hy₂U
        exact hx₁U ⟨⟨x₁, hx₁C⟩, hy₁U, rfl⟩
      · intro S hSF hSne hSdir u hulub
        have huC : u ∈ ofScott ⁻¹' C :=
          hCboth.2 (hSF.trans sdiff_subset) hSne hSdir hulub
        refine ⟨huC, ?_⟩
        rintro ⟨y, hyU, hyu⟩
        have hy_eq : y = ⟨u, huC⟩ := Subtype.ext hyu
        rw [hy_eq] at hyU
        let E : Set Y := ι ⁻¹' S
        have hES : ι '' E = S := by
          ext x
          constructor
          · rintro ⟨e, heE, rfl⟩
            exact heE
          · intro hxS
            exact ⟨⟨x, (hSF hxS).1⟩, hxS, rfl⟩
        have hEne : E.Nonempty := by
          obtain ⟨x₀, hx₀S⟩ := hSne
          exact ⟨⟨x₀, (hSF hx₀S).1⟩, hx₀S⟩
        have hEdir : DirectedOn (· ≤ ·) E :=
          fun e₁ he₁ e₂ he₂ ↦ by
            obtain ⟨x, hxS, hx₁, hx₂⟩ := hSdir (ι e₁) he₁ (ι e₂) he₂
            exact ⟨⟨x, (hSF hxS).1⟩, hxS, hx₁, hx₂⟩
        have hElub : IsLUB E (⟨u, huC⟩ : Y) := by
          refine ⟨fun e heE ↦ hulub.1 heE, fun b hb ↦ hulub.2 ?_⟩
          intro x hxS
          exact hb (a := ⟨x, (hSF hxS).1⟩) hxS
        obtain ⟨e, heE, heU⟩ := hUinacc hEne hEdir hElub hyU
        exact (hSF heE).2 ⟨e, heU, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨Fᶜ, hFcl.isOpen_compl, ?_⟩
    ext y
    simp only [mem_preimage, mem_compl_iff, F, Set.mem_sdiff]
    constructor
    · intro hy
      by_contra hyU
      refine hy ⟨y.property, fun hmem ↦ ?_⟩
      obtain ⟨y', hy'U, hy'eq⟩ := hmem
      exact hyU (Subtype.ext hy'eq ▸ hy'U)
    · intro hyU hbad
      exact hbad.2 ⟨y, hyU, rfl⟩

end SubtypeTopology

end Topology.WithScott

namespace Order

section Witnesses

/-- Positive `[Nontrivial]` witness: `true` is totally below `true` in `Bool`. -/
theorem totallyBelow_true_true : TotallyBelow (true : Bool) true := by
  intro S hS
  by_contra! hall
  have hsub : S ⊆ {false} := by
    intro s hs
    have hne : s ≠ true := fun hst ↦ ne_of_lt (hall s hs) hst
    cases s <;> simp_all
  have hle : sSup S ≤ false := (sSup_le_sSup hsub).trans (by simp)
  exact Bool.false_ne_true (le_antisymm (hS.trans hle) (Bool.false_le true)).symm

/-- Negative `[Nontrivial]` witness: `⊥` is not totally below `⊥` in `Bool` (witnessed by
`S = ∅`). -/
theorem not_totallyBelow_bot_bot : ¬ TotallyBelow (⊥ : Bool) ⊥ := by
  intro h
  obtain ⟨s, hs, _⟩ := h (S := ∅) (by simp)
  exact notMem_empty s hs

/-- Positive `[Nontrivial]` witness: `Bool` is a completely distributive complete lattice. -/
theorem isCompletelyDistributive_bool : IsCompletelyDistributive Bool where
  eq_sSup_totallyBelow b := by
    cases b
    · refine le_antisymm (sSup_le fun x hx ↦ hx.le) bot_le
    · exact le_antisymm (sSup_le fun x hx ↦ hx.le) (le_sSup totallyBelow_true_true)

/-- Positive `[Nontrivial]` witness: the powerset `Set ℕ` is a completely distributive complete
lattice. -/
theorem isCompletelyDistributive_set_nat : IsCompletelyDistributive (Set ℕ) where
  eq_sSup_totallyBelow S := by
    refine le_antisymm (sSup_le fun A hA ↦ hA.le) fun n hnS ↦ ?_
    have htb : TotallyBelow ({n} : Set ℕ) S := by
      intro ℱ hSℱ
      have hn : n ∈ ⋃ T ∈ ℱ, T := by
        have hmem : n ∈ sSup ℱ := hSℱ hnS
        rwa [sSup_eq_sUnion, sUnion_eq_biUnion] at hmem
      rw [mem_iUnion₂] at hn
      obtain ⟨T, hTℱ, hnT⟩ := hn
      exact ⟨T, hTℱ, singleton_subset_iff.mpr hnT⟩
    exact (le_sSup (s := {A : Set ℕ | TotallyBelow A S}) htb) (mem_singleton n)

/-- Positive `[Nontrivial]` witness: the frame of Scott-open subsets of `Set ℕ` is completely
distributive. -/
theorem isCompletelyDistributive_scottOpens_set_nat :
    IsCompletelyDistributive (Opens (Topology.WithScott (Set ℕ))) :=
  IsContinuousPreorder.isCompletelyDistributive_scottOpens (Set ℕ)

/-- Positive `[Nontrivial]` witness: `LowerSet (Finset ℕ)ᵒᵈ` is order-isomorphic to
`TopologicalSpace.Opens (Topology.WithScott (Set ℕ))`. -/
theorem nonempty_powersetScottOpensOrderIso_nat :
    Nonempty (LowerSet (Finset ℕ)ᵒᵈ ≃o Opens (Topology.WithScott (Set ℕ))) :=
  ⟨powersetScottOpensOrderIso ℕ⟩

/-- Positive `[Nontrivial]` witness: the principal lower set `Set.Iic (true : Bool)` is directed-
complete as a Scott-closed subset of `Bool`. -/
theorem isDirectedComplete_Iic_true_bool : IsDirectedComplete (Iic (true : Bool)) :=
  IsDirectedComplete.subtype_of_isClosed isClosed_Iic

/-- Positive `[Nontrivial]` witness: the principal lower set `Set.Iic (true : Bool)` is a
continuous directed-complete poset as a Scott-closed subset of `Bool`. -/
theorem isContinuousPreorder_Iic_true_bool : IsContinuousPreorder (Iic (true : Bool)) :=
  IsContinuousPreorder.subtype_of_isClosed isClosed_Iic

end Witnesses

end Order

namespace Topology.WithScott

section Witnesses

/-- Positive `[Nontrivial]` witness: pulling back subsets of `ℕ` along `n ↦ 2 * n` induces a
surjective Scott-continuous join-semilattice homomorphism and hence a topological quotient map on
`Topology.WithScott (Set ℕ)`. -/
theorem isQuotientMap_evenPreimage_set_nat :
    IsQuotientMap (fun S : WithScott (Set ℕ) ↦
      toScott ({n : ℕ | 2 * n ∈ ofScott S} : Set ℕ)) := by
  let f : Set ℕ → Set ℕ := fun S ↦ {n : ℕ | 2 * n ∈ S}
  refine isQuotientMap_of_surjective_scottContinuous (f := f) ?_ ?_ ?_
  · intro T
    refine ⟨{m : ℕ | ∃ n ∈ T, m = 2 * n}, ?_⟩
    ext n
    simp only [f, mem_ofPred_eq]
    constructor
    · rintro ⟨k, hkT, hnk⟩
      have hnk' : n = k := by omega
      rwa [hnk']
    · intro hnT
      exact ⟨n, hnT, rfl⟩
  · intro D hDne _ u hDlub
    have hDu : u = sSup D := hDlub.unique (isLUB_sSup D)
    have hDsup : sSup D = ⋃ S ∈ D, S := by
      rw [sSup_eq_sUnion, sUnion_eq_biUnion]
    have hsup_eq : f u = ⋃ S ∈ D, f S := by
      ext n
      simp only [f, hDu, hDsup, mem_ofPred_eq, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S, hSD, rfl⟩ n hn
      change 2 * n ∈ u
      rw [hDu, hDsup, mem_iUnion₂]
      exact ⟨S, hSD, hn⟩
    · intro B hB n hn
      have h1 : n ∈ ⋃ T ∈ D, f T := hsup_eq ▸ hn
      rw [mem_iUnion₂] at h1
      obtain ⟨S, hSD, hnS⟩ := h1
      exact hB ⟨S, hSD, rfl⟩ hnS
  · intro A B
    ext n
    simp [f]

end Witnesses

end Topology.WithScott
