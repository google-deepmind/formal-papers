module

public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.Order.PartialOrder.Mereology.Involved
public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Order.WithBot
public import Mathlib.SetTheory.Cardinal.Basic

import PaperLib.Order.BooleanAlgebra.Atomic
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lattice-Theoretic Correspondence and Non-First-Order Axiomatizability of Mereology

This module establishes the order-theoretic correspondence between mereological structures and
Boolean/generalized Boolean lattices, derives the finite representation theorem for classical
mereology, and proves that classical (Leśniewskian) mereology is not first-order axiomatizable:

1. **Grzegorczykian lattices and generalized Boolean algebras**: Defines `IsGrzegorczykLattice L`
   on a lattice `L` with bottom `⊥`, proves uniqueness of the relative difference witness, and
   constructs explicit `GeneralizedBooleanAlgebra L` and (in the bounded case) `BooleanAlgebra L`
   structures preserving the underlying lattice and bounds.
2. **Zero-removal functor (`ZeroRemoved L`)**: Equips `{x : L // x ≠ ⊥}` with strict parthood
   `x.1 < y.1` and shows zero-removal sends generalized Boolean algebras (and Grzegorczykian
   lattices) to Grzegorczykian mereologies, nontrivial Boolean algebras to Grzegorczykian
   mereologies with unity, and complete Boolean algebras to classical mereologies, specializing to
   `{s : Finset α // s.Nonempty}` for finite `α`.
3. **Zero-extension functor (`WithBot U`)**: Adjoins `⊥` to a mereological structure `(U, P)` and
   constructs `GeneralizedBooleanAlgebra (WithBot U)`, `BooleanAlgebra (WithBot U)`, and
   `CompleteBooleanAlgebra (WithBot U)` extending `withBotLattice` and `@WithBot.instLE`, with
   explicit formulas for `⊔`, `⊓`, `\`, and `sSup`.
4. **Mutual inverse order isomorphisms and finite classification**: Establishes
   `ZeroRemoved (WithBot U) ≃o U` and `WithBot (ZeroRemoved L) ≃o L`, shows every nonempty
   Grzegorczykian (resp. with-unity, classical) mereology is order-isomorphic to zero-removal of a
   (generalized / complete) Boolean algebra, and deduces the finite `2 ^ n - 1` classification.
5. **Non-first-order axiomatizability of classical mereology**: Proves that
   `ZeroRemoved (TopologicalSpace.RegularCloseds ℝ)` is an atomless classical mereological
   structure, shows every atomless classical mereology has cardinality `≥ 2 ^ ℵ₀`, and applies the
   Downward Löwenheim–Skolem theorem in `FirstOrder.Language.strictOrder` (via `ULift.{u}`) to
   prove `not_firstOrderAxiomatizable_isClassicalMereology.{u}`.

## Main declarations

- Grzegorczykian lattices: `PaperLib.Mereology.IsGrzegorczykLattice`,
  `PaperLib.Mereology.isGrzegorczykLattice_unique_diff`,
  `PaperLib.Mereology.isGrzegorczykLattice_of_generalizedBooleanAlgebra`,
  `PaperLib.Mereology.generalizedBooleanAlgebraOfIsGrzegorczykLattice`,
  `PaperLib.Mereology.isGrzegorczykLattice_iff_exists_generalizedBooleanAlgebra`,
  `PaperLib.Mereology.booleanAlgebraOfIsGrzegorczykLatticeTop`,
  `PaperLib.Mereology.isGrzegorczykLattice_iff_exists_booleanAlgebra`.
- Zero-removal functor: `PaperLib.Mereology.ZeroRemoved`, `PaperLib.Mereology.zeroRemovedPart`,
  `PaperLib.Mereology.isStrictOrder_zeroRemovedPart`,
  `PaperLib.Mereology.ingrediens_zeroRemovedPart_iff`,
  `PaperLib.Mereology.overlaps_zeroRemovedPart_iff`,
  `PaperLib.Mereology.exterior_zeroRemovedPart_iff`,
  `PaperLib.Mereology.isPartSum_pair_zeroRemovedPart`,
  `PaperLib.Mereology.mereoDiff_zeroRemovedPart`,
  `PaperLib.Mereology.isGrzegorczykMereology_zeroRemovedPart`,
  `PaperLib.Mereology.isGrzegorczykMereology_zeroRemovedPart_of_isGrzegorczykLattice`,
  `PaperLib.Mereology.isGrzegorczykMereologyWithUnity_zeroRemovedPart`,
  `PaperLib.Mereology.isPartSum_sSup_zeroRemovedPart`,
  `PaperLib.Mereology.isClassicalMereology_zeroRemovedPart`,
  `PaperLib.Mereology.isClassicalMereology_nonemptyFinsetFinite`.
- Zero-extension functor: `PaperLib.Mereology.withBotLattice`,
  `PaperLib.Mereology.nontrivial_withBot`, `PaperLib.Mereology.isGrzegorczykLatticeWithBot`,
  `PaperLib.Mereology.generalizedBooleanAlgebraWithBot`,
  `PaperLib.Mereology.withBot_sup_coe_coe`,
  `PaperLib.Mereology.withBot_inf_coe_coe_of_overlaps`,
  `PaperLib.Mereology.withBot_inf_coe_coe_of_exterior`,
  `PaperLib.Mereology.withBot_sdiff_coe_coe_of_ingrediens`,
  `PaperLib.Mereology.withBot_sdiff_coe_coe_of_not_ingrediens`,
  `PaperLib.Mereology.booleanAlgebraWithBot`, `PaperLib.Mereology.completeBooleanAlgebraWithBot`,
  `PaperLib.Mereology.sSup_withBot_eq_bot`, `PaperLib.Mereology.sSup_withBot_eq_coe`.
- Isomorphisms and finite classification: `PaperLib.Mereology.zeroRemovedWithBotOrderIso`,
  `PaperLib.Mereology.zeroRemovedPart_iff_part_zeroRemovedWithBotOrderIso`,
  `PaperLib.Mereology.withBotZeroRemovedOrderIso`,
  `PaperLib.Mereology.exists_orderIso_zeroRemoved_of_isGrzegorczykMereology`,
  `PaperLib.Mereology.exists_orderIso_zeroRemoved_of_isGrzegorczykMereologyWithUnity`,
  `PaperLib.Mereology.exists_orderIso_zeroRemoved_of_isClassicalMereology`,
  `PaperLib.Mereology.exists_orderIso_nonemptyFinset_of_finite_isClassicalMereology`,
  `PaperLib.Mereology.card_eq_two_pow_sub_one_of_finite_isClassicalMereology`.
- Non-first-order axiomatizability:
  `PaperLib.Mereology.atomless_zeroRemovedPart_regularCloseds_real`,
  `PaperLib.Mereology.isClassicalMereology_zeroRemoved_regularCloseds_real`,
  `PaperLib.Mereology.cardinal_ge_two_pow_aleph0_of_atomless_isClassicalMereology`,
  `PaperLib.Mereology.not_firstOrderAxiomatizable_isClassicalMereology`.

## References

* Andrzej Pietruszczak, *Different Theories of Parts*, arXiv:2412.06663 (2024) (source licensed
  under CC BY 4.0).
-/

universe u

public section

namespace PaperLib.Mereology

/-! ### 1. Grzegorczykian lattices and equivalence with `GeneralizedBooleanAlgebra` -/

section GrzegorczykLattice

/-- A lattice `L` with bottom `⊥` is **Grzegorczykian** if whenever `¬ (x ≤ y)`, there exists a
nonzero `z ≤ x` disjoint from `y` (`z ⊓ y = ⊥`) that is greatest among all `u ≤ x` disjoint from
`y`. -/
@[expose] def IsGrzegorczykLattice (L : Type*) [Lattice L] [OrderBot L] : Prop :=
  ∀ x y : L, ¬ (x ≤ y) →
    ∃ z : L, z ≠ ⊥ ∧ z ≤ x ∧ z ⊓ y = ⊥ ∧ ∀ u : L, u ≤ x → u ⊓ y = ⊥ → u ≤ z

theorem isGrzegorczykLattice_def (L : Type*) [Lattice L] [OrderBot L] :
    IsGrzegorczykLattice L ↔
      ∀ x y : L, ¬ (x ≤ y) →
        ∃ z : L, z ≠ ⊥ ∧ z ≤ x ∧ z ⊓ y = ⊥ ∧ ∀ u : L, u ≤ x → u ⊓ y = ⊥ → u ≤ z :=
  Iff.rfl

/-- Uniqueness of the maximal disjoint difference witness in a lattice with bottom. -/
theorem isGrzegorczykLattice_unique_diff {L : Type*} [Lattice L] [OrderBot L] {x y z₁ z₂ : L}
    (hz₁x : z₁ ≤ x) (hz₁y : z₁ ⊓ y = ⊥) (hmax₁ : ∀ u, u ≤ x → u ⊓ y = ⊥ → u ≤ z₁)
    (hz₂x : z₂ ≤ x) (hz₂y : z₂ ⊓ y = ⊥) (hmax₂ : ∀ u, u ≤ x → u ⊓ y = ⊥ → u ≤ z₂) :
    z₁ = z₂ :=
  le_antisymm (hmax₂ z₁ hz₁x hz₁y) (hmax₁ z₂ hz₂x hz₂y)

private lemma le_sdiff_of_disjoint {L : Type*} [GeneralizedBooleanAlgebra L] {u x y : L}
    (hux : u ≤ x) (huy : u ⊓ y = ⊥) : u ≤ x \ y := by
  have hu : u = (u ⊓ (x ⊓ y)) ⊔ (u ⊓ (x \ y)) := by
    calc u = u ⊓ x := (inf_of_le_left hux).symm
      _ = u ⊓ ((x ⊓ y) ⊔ (x \ y)) := by rw [sup_inf_sdiff]
      _ = (u ⊓ (x ⊓ y)) ⊔ (u ⊓ (x \ y)) := inf_sup_left u (x ⊓ y) (x \ y)
  have hu0 : u ⊓ (x ⊓ y) = ⊥ := by
    rw [← inf_assoc, inf_comm u x, inf_assoc, inf_comm x (u ⊓ y), huy, bot_inf_eq]
  rw [hu, hu0, bot_sup_eq]
  exact inf_le_right

/-- Every generalized Boolean algebra is a Grzegorczykian lattice, witnessed by `x \ y`. -/
theorem isGrzegorczykLattice_of_generalizedBooleanAlgebra
    {L : Type*} [GeneralizedBooleanAlgebra L] :
    IsGrzegorczykLattice L := by
  intro x y hnxy
  refine ⟨x \ y, fun hbot ↦ hnxy ?_, sdiff_le, ?_, fun u hux huy ↦ le_sdiff_of_disjoint hux huy⟩
  · have hsup := sup_inf_sdiff x y; rw [hbot, sup_bot_eq] at hsup; exact hsup ▸ inf_le_right
  · calc (x \ y) ⊓ y = (x ⊓ (x \ y)) ⊓ y := by rw [inf_of_le_right (sdiff_le : x \ y ≤ x)]
      _ = (x ⊓ y) ⊓ (x \ y) := by ac_rfl
      _ = ⊥ := inf_inf_sdiff x y

private noncomputable def grzegorczykSdiff {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (x y : L) : L := by
  classical exact if h : x ≤ y then ⊥ else (hL x y h).choose

private lemma grzegorczykSdiff_le_left {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (x y : L) : grzegorczykSdiff hL x y ≤ x := by
  classical
  unfold grzegorczykSdiff
  split_ifs with h <;> [exact bot_le; exact (hL x y h).choose_spec.2.1]

private lemma grzegorczykSdiff_inf_right {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (x y : L) : grzegorczykSdiff hL x y ⊓ y = ⊥ := by
  classical
  unfold grzegorczykSdiff
  split_ifs with h <;> [exact bot_inf_eq _; exact (hL x y h).choose_spec.2.2.1]

private lemma le_grzegorczykSdiff {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) {x y u : L} (hux : u ≤ x) (huy : u ⊓ y = ⊥) :
    u ≤ grzegorczykSdiff hL x y := by
  classical
  unfold grzegorczykSdiff; split_ifs with h
  · rw [show u = ⊥ by rw [← huy, inf_of_le_left (hux.trans h)]]
  · exact (hL x y h).choose_spec.2.2.2 u hux huy

private lemma sup_inf_grzegorczykSdiff {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (x y : L) :
    (x ⊓ y) ⊔ grzegorczykSdiff hL x y = x := by
  set w := (x ⊓ y) ⊔ grzegorczykSdiff hL x y
  refine le_antisymm (sup_le inf_le_left (grzegorczykSdiff_le_left hL x y)) ?_
  by_contra hxw
  rcases hL x w hxw with ⟨z, hzne, hzx, hzw, _⟩
  have hzy : z ⊓ y = ⊥ := by
    rw [← inf_of_le_left hzx, inf_assoc]
    exact le_bot_iff.1 ((inf_le_inf_left z (le_sup_left : x ⊓ y ≤ w)).trans hzw.le)
  have hzw' : z ≤ w := (le_grzegorczykSdiff hL hzx hzy).trans le_sup_right
  exact hzne (by rw [← inf_of_le_left hzw', hzw])

private lemma inf_inf_grzegorczykSdiff {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (x y : L) :
    (x ⊓ y) ⊓ grzegorczykSdiff hL x y = ⊥ := by
  calc (x ⊓ y) ⊓ grzegorczykSdiff hL x y = x ⊓ (grzegorczykSdiff hL x y ⊓ y) := by ac_rfl
    _ = x ⊓ ⊥ := by rw [grzegorczykSdiff_inf_right]
    _ = ⊥ := inf_bot_eq x

private lemma inf_sup_le_grzegorczyk {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (a b c : L) :
    a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c) := by
  set x := a ⊓ (b ⊔ c); set y := (a ⊓ b) ⊔ (a ⊓ c)
  by_contra hxy
  rcases hL x y hxy with ⟨z, hzne, hzx, hzy, _⟩
  have hza : z ≤ a := hzx.trans inf_le_left
  have hbz : b ⊓ z = ⊥ := by
    rw [inf_comm, ← inf_of_le_left hza, inf_assoc]
    exact le_bot_iff.1 ((inf_le_inf_left z (le_sup_left : a ⊓ b ≤ y)).trans hzy.le)
  have hcz : c ⊓ z = ⊥ := by
    rw [inf_comm, ← inf_of_le_left hza, inf_assoc]
    exact le_bot_iff.1 ((inf_le_inf_left z (le_sup_right : a ⊓ c ≤ y)).trans hzy.le)
  have hzw : z ≤ grzegorczykSdiff hL (b ⊔ c) z := (hzx.trans inf_le_right).trans
    (sup_le (le_grzegorczykSdiff hL le_sup_left hbz) (le_grzegorczykSdiff hL le_sup_right hcz))
  exact hzne (by rw [← inf_of_le_right hzw, grzegorczykSdiff_inf_right])

private lemma le_sup_inf_grzegorczyk {L : Type*} [Lattice L] [OrderBot L]
    (hL : IsGrzegorczykLattice L) (x y z : L) :
    (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := by
  have h1 := inf_sup_le_grzegorczyk hL (x ⊔ y) x z
  have h2 : (x ⊔ y) ⊓ z ≤ (x ⊓ z) ⊔ (y ⊓ z) := by
    rw [inf_comm]
    calc z ⊓ (x ⊔ y) ≤ (z ⊓ x) ⊔ (z ⊓ y) := inf_sup_le_grzegorczyk hL z x y
      _ = (x ⊓ z) ⊔ (y ⊓ z) := by rw [inf_comm z x, inf_comm z y]
  calc (x ⊔ y) ⊓ (x ⊔ z) ≤ ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := h1
    _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_comm (x ⊔ y) x, inf_sup_self]
    _ ≤ x ⊔ ((x ⊓ z) ⊔ (y ⊓ z)) := sup_le_sup_left h2 x
    _ = (x ⊔ (x ⊓ z)) ⊔ (y ⊓ z) := (sup_assoc x (x ⊓ z) (y ⊓ z)).symm
    _ = x ⊔ (y ⊓ z) := by rw [sup_inf_self]

/-- Every Grzegorczykian lattice carries a canonical `GeneralizedBooleanAlgebra` structure
extending its lattice operations, whose relative complement `x \ y` is the maximal difference
witness. -/
@[instance_reducible]
noncomputable def generalizedBooleanAlgebraOfIsGrzegorczykLattice
    {L : Type*} [Lattice L] [OrderBot L] (hL : IsGrzegorczykLattice L) :
    GeneralizedBooleanAlgebra L where
  __ := ‹Lattice L›
  le_sup_inf := le_sup_inf_grzegorczyk hL
  toBot := ‹OrderBot L›.toBot
  sdiff := grzegorczykSdiff hL
  sup_inf_sdiff := sup_inf_grzegorczykSdiff hL
  inf_inf_sdiff := inf_inf_grzegorczykSdiff hL

/-- `generalizedBooleanAlgebraOfIsGrzegorczykLattice hL` preserves the underlying `Lattice`. -/
theorem generalizedBooleanAlgebraOfIsGrzegorczykLattice_toLattice
    {L : Type*} [instL : Lattice L] [OrderBot L] (hL : IsGrzegorczykLattice L) :
    (generalizedBooleanAlgebraOfIsGrzegorczykLattice hL).toLattice = instL := by rfl

/-- `generalizedBooleanAlgebraOfIsGrzegorczykLattice hL` preserves the underlying `Bot`. -/
theorem generalizedBooleanAlgebraOfIsGrzegorczykLattice_toBot
    {L : Type*} [Lattice L] [instBot : OrderBot L] (hL : IsGrzegorczykLattice L) :
    (generalizedBooleanAlgebraOfIsGrzegorczykLattice hL).toBot = instBot.toBot := by rfl

/-- A lattice with bottom is Grzegorczykian if and only if it extends to a
`GeneralizedBooleanAlgebra` with the same lattice structure and bottom element. -/
theorem isGrzegorczykLattice_iff_exists_generalizedBooleanAlgebra
    (L : Type*) [instL : Lattice L] [instBot : OrderBot L] :
    IsGrzegorczykLattice L ↔
      ∃ gba : GeneralizedBooleanAlgebra L,
        gba.toLattice = instL ∧ gba.toBot = instBot.toBot := by
  constructor
  · intro hL; exact ⟨generalizedBooleanAlgebraOfIsGrzegorczykLattice hL, rfl, rfl⟩
  · rintro ⟨gba, hlat, hbot⟩
    have hle : ∀ a b : L, @LE.le L gba.toLE a b ↔ a ≤ b := fun a b ↦
      (congrArg (fun l : Lattice L ↦ @LE.le L l.toLE a b) hlat).to_iff
    have hinf : ∀ a b : L, @Min.min L gba.toMin a b = @Min.min L instL.toMin a b := fun a b ↦
      congrArg (fun l : Lattice L ↦ @Min.min L l.toMin a b) hlat
    have hbot' : @Bot.bot L gba.toBot = @Bot.bot L instBot.toBot := congrArg (@Bot.bot L) hbot
    have hgrz := @isGrzegorczykLattice_of_generalizedBooleanAlgebra L gba
    intro x y hnxy
    rcases hgrz x y (fun h ↦ hnxy ((hle x y).1 h)) with ⟨z, hzne, hzx, hzy, hmax⟩
    refine ⟨z, fun hz ↦ hzne (hz.trans hbot'.symm), (hle z x).1 hzx,
      by rw [← hinf z y, ← hbot']; exact hzy,
      fun u hux huy ↦ (hle u z).1 (hmax u ((hle u x).2 hux) (by rw [hinf u y, hbot']; exact huy))⟩

private lemma gba_sdiff_eq_inf_top_sdiff {L : Type*} (gba : GeneralizedBooleanAlgebra L)
    (t : L) (ht : ∀ a : L, @LE.le L gba.toLE a t) (x y : L) :
    @SDiff.sdiff L gba.toSDiff x y =
      @Min.min L gba.toMin x (@SDiff.sdiff L gba.toSDiff t y) := by
  let _ : GeneralizedBooleanAlgebra L := gba
  have hs : (x ⊓ y) ⊔ (x ⊓ (t \ y)) = x := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
    calc x ≤ x ⊓ t := le_inf le_rfl (ht x)
      _ = x ⊓ ((t ⊓ y) ⊔ (t \ y)) := by rw [sup_inf_sdiff]
      _ = (x ⊓ (t ⊓ y)) ⊔ (x ⊓ (t \ y)) := inf_sup_left _ _ _
      _ ≤ (x ⊓ y) ⊔ (x ⊓ (t \ y)) := sup_le_sup_right (inf_le_inf_left x inf_le_right) _
  have hi : (x ⊓ y) ⊓ (x ⊓ (t \ y)) = ⊥ := by
    refine le_bot_iff.1 ?_
    calc (x ⊓ y) ⊓ (x ⊓ (t \ y)) ≤ (t ⊓ y) ⊓ (t \ y) :=
        inf_le_inf (inf_le_inf_right y (ht x)) inf_le_right
      _ = ⊥ := inf_inf_sdiff t y
  exact sdiff_unique hs hi

/-- Every bounded Grzegorczykian lattice carries a canonical `BooleanAlgebra` structure with
complement `xᶜ = ⊤ \ x`. -/
@[instance_reducible]
noncomputable def booleanAlgebraOfIsGrzegorczykLatticeTop
    {L : Type*} [Lattice L] [BoundedOrder L] (hL : IsGrzegorczykLattice L) :
    BooleanAlgebra L :=
  let gba := generalizedBooleanAlgebraOfIsGrzegorczykLattice hL
  { __ := gba.toDistribLattice
    toTop := ‹BoundedOrder L›.toTop
    toBot := ‹BoundedOrder L›.toBot
    compl := fun x ↦ gba.sdiff ⊤ x
    sdiff := gba.sdiff
    himp := fun x y ↦ y ⊔ gba.sdiff ⊤ x
    le_top := fun _ ↦ le_top
    bot_le := fun _ ↦ bot_le
    inf_compl_le_bot := fun x ↦ by
      have h : x ⊓ gba.sdiff ⊤ x = (⊤ ⊓ x) ⊓ gba.sdiff ⊤ x := by rw [top_inf_eq]
      rw [h, gba.inf_inf_sdiff ⊤ x]
    top_le_sup_compl := fun x ↦ by
      have h : x ⊔ gba.sdiff ⊤ x = (⊤ ⊓ x) ⊔ gba.sdiff ⊤ x := by rw [top_inf_eq]
      rw [h, gba.sup_inf_sdiff ⊤ x]
    sdiff_eq := fun x y ↦ gba_sdiff_eq_inf_top_sdiff gba ⊤ (fun _ ↦ le_top) x y
    himp_eq := fun _ _ ↦ rfl }

/-- `booleanAlgebraOfIsGrzegorczykLatticeTop hL` preserves the underlying `Lattice`. -/
theorem booleanAlgebraOfIsGrzegorczykLatticeTop_toLattice
    {L : Type*} [instL : Lattice L] [BoundedOrder L] (hL : IsGrzegorczykLattice L) :
    (booleanAlgebraOfIsGrzegorczykLatticeTop hL).toLattice = instL := by rfl

/-- `booleanAlgebraOfIsGrzegorczykLatticeTop hL` preserves the underlying `Top`. -/
theorem booleanAlgebraOfIsGrzegorczykLatticeTop_toTop
    {L : Type*} [Lattice L] [instBO : BoundedOrder L] (hL : IsGrzegorczykLattice L) :
    (booleanAlgebraOfIsGrzegorczykLatticeTop hL).toTop = instBO.toTop := by rfl

/-- `booleanAlgebraOfIsGrzegorczykLatticeTop hL` preserves the underlying `Bot`. -/
theorem booleanAlgebraOfIsGrzegorczykLatticeTop_toBot
    {L : Type*} [Lattice L] [instBO : BoundedOrder L] (hL : IsGrzegorczykLattice L) :
    (booleanAlgebraOfIsGrzegorczykLatticeTop hL).toBot = instBO.toBot := by rfl

/-- A bounded lattice is Grzegorczykian if and only if it extends to a `BooleanAlgebra`
preserving its underlying lattice and bounds. -/
theorem isGrzegorczykLattice_iff_exists_booleanAlgebra
    (L : Type*) [instL : Lattice L] [instBO : BoundedOrder L] :
    IsGrzegorczykLattice L ↔
      ∃ ba : BooleanAlgebra L,
        ba.toLattice = instL ∧ ba.toTop = instBO.toTop ∧ ba.toBot = instBO.toBot := by
  constructor
  · intro hL; exact ⟨booleanAlgebraOfIsGrzegorczykLatticeTop hL, rfl, rfl, rfl⟩
  · rintro ⟨ba, hlat, -, hbot⟩
    exact (isGrzegorczykLattice_iff_exists_generalizedBooleanAlgebra L).2
      ⟨ba.toGeneralizedBooleanAlgebra, hlat, hbot⟩

end GrzegorczykLattice

/-! ### 2. Zero-removal functor on `ZeroRemoved L` -/

section ZeroRemoval

/-- The nonzero elements `{x : L // x ≠ ⊥}` obtained by removing `⊥`. -/
abbrev ZeroRemoved (L : Type*) [Bot L] := {x : L // x ≠ ⊥}

/-- Strict parthood on `ZeroRemoved L`, defined by `x.1 < y.1`. -/
@[expose] def zeroRemovedPart {L : Type*} [PartialOrder L] [Bot L] (x y : ZeroRemoved L) : Prop :=
  x.val < y.val

theorem zeroRemovedPart_def {L : Type*} [PartialOrder L] [Bot L] (x y : ZeroRemoved L) :
    zeroRemovedPart x y ↔ x.val < y.val := Iff.rfl

/-- Strict parthood `zeroRemovedPart` is a strict partial order (`IsStrictOrder`) on
`ZeroRemoved L`. -/
theorem isStrictOrder_zeroRemovedPart {L : Type*} [PartialOrder L] [Bot L] :
    IsStrictOrder (ZeroRemoved L) (zeroRemovedPart (L := L)) :=
  { irrefl := fun x h ↦ lt_irrefl x.val h, trans := fun _ _ _ hxy hyz ↦ lt_trans hxy hyz }

/-- Improper parthood `ingrediens zeroRemovedPart x y` holds if and only if `x.1 ≤ y.1`. -/
@[simp, grind =]
theorem ingrediens_zeroRemovedPart_iff {L : Type*} [PartialOrder L] [Bot L]
    (x y : ZeroRemoved L) :
    ingrediens zeroRemovedPart x y ↔ x.val ≤ y.val := by
  rw [ingrediens_def, zeroRemovedPart_def, Subtype.ext_iff, le_iff_eq_or_lt]

/-- Mereological overlap in `ZeroRemoved L` holds if and only if `x.1 ⊓ y.1 ≠ ⊥`. -/
@[simp, grind =]
theorem overlaps_zeroRemovedPart_iff {L : Type*} [SemilatticeInf L] [OrderBot L]
    (x y : ZeroRemoved L) :
    overlaps zeroRemovedPart x y ↔ x.val ⊓ y.val ≠ ⊥ := by
  rw [overlaps_part_def]
  constructor
  · rintro ⟨w, hwx, hwy⟩ hbot
    rw [ingrediens_zeroRemovedPart_iff] at hwx hwy
    exact w.property (le_bot_iff.1 (le_trans (le_inf hwx hwy) hbot.le))
  · intro hne
    exact ⟨⟨x.val ⊓ y.val, hne⟩, (ingrediens_zeroRemovedPart_iff _ _).2 inf_le_left,
      (ingrediens_zeroRemovedPart_iff _ _).2 inf_le_right⟩

/-- Mereological exteriority in `ZeroRemoved L` holds if and only if `x.1 ⊓ y.1 = ⊥`. -/
@[simp, grind =]
theorem exterior_zeroRemovedPart_iff {L : Type*} [SemilatticeInf L] [OrderBot L]
    (x y : ZeroRemoved L) :
    exterior zeroRemovedPart x y ↔ x.val ⊓ y.val = ⊥ := by
  rw [← not_overlaps_iff_exterior, overlaps_zeroRemovedPart_iff, not_not]

/-- In a distributive lattice with bottom, `⟨x.1 ⊔ y.1, _⟩` is a binary mereological sum of
`{x, y}` in `ZeroRemoved L`. -/
theorem isPartSum_pair_zeroRemovedPart {L : Type*} [DistribLattice L] [OrderBot L]
    (x y : ZeroRemoved L) :
    IsPartSum zeroRemovedPart
      ⟨x.val ⊔ y.val, fun h ↦ x.property (le_bot_iff.1 (le_trans le_sup_left h.le))⟩
      ({x, y} : Set (ZeroRemoved L)) := by
  rw [isPartSum_def]
  refine ⟨fun s hs ↦ ?_, fun u huz ↦ ?_⟩
  · rw [ingrediens_zeroRemovedPart_iff]
    rcases hs with rfl | hsy
    · exact le_sup_left
    · rw [Set.mem_singleton_iff] at hsy; subst hsy; exact le_sup_right
  · rw [ingrediens_zeroRemovedPart_iff] at huz
    have hu_eq : u.val = (u.val ⊓ x.val) ⊔ (u.val ⊓ y.val) := by
      rw [← inf_sup_left, inf_of_le_left huz]
    by_cases hux : u.val ⊓ x.val = ⊥
    · have huy : u.val ⊓ y.val ≠ ⊥ := fun huy ↦ u.property (by rw [hu_eq, hux, huy, bot_sup_eq])
      exact ⟨y, Set.mem_insert_of_mem x rfl,
        overlaps_symm ((overlaps_zeroRemovedPart_iff u y).2 huy)⟩
    · exact ⟨x, Set.mem_insert x {y},
        overlaps_symm ((overlaps_zeroRemovedPart_iff u x).2 hux)⟩

private lemma gba_sdiff_ne_bot {L : Type*} [GeneralizedBooleanAlgebra L] {a b : L}
    (hab : ¬ a ≤ b) : a \ b ≠ ⊥ := fun hbot ↦ hab <| by
  have hsup := sup_inf_sdiff a b; rw [hbot, sup_bot_eq] at hsup; exact hsup ▸ inf_le_right

private lemma gba_sdiff_inf_self {L : Type*} [GeneralizedBooleanAlgebra L] (a b : L) :
    (a \ b) ⊓ b = ⊥ := by
  calc (a \ b) ⊓ b = (a ⊓ (a \ b)) ⊓ b := by rw [inf_of_le_right (sdiff_le : a \ b ≤ a)]
    _ = (a ⊓ b) ⊓ (a \ b) := by ac_rfl
    _ = ⊥ := inf_inf_sdiff a b

private lemma satisfiesSSSP_zeroRemovedPart {L : Type*} [GeneralizedBooleanAlgebra L] :
    SatisfiesSSSP (zeroRemovedPart (L := L)) := by
  rw [satisfiesSSSP_def]
  intro x y hnxy
  rw [ingrediens_zeroRemovedPart_iff] at hnxy
  refine ⟨⟨x.val \ y.val, gba_sdiff_ne_bot hnxy⟩,
    (ingrediens_zeroRemovedPart_iff _ _).2 sdiff_le,
    (exterior_zeroRemovedPart_iff _ _).2 (gba_sdiff_inf_self x.val y.val), fun u ⟨hux, huy⟩ ↦ ?_⟩
  rw [ingrediens_zeroRemovedPart_iff] at hux ⊢; rw [exterior_zeroRemovedPart_iff] at huy
  exact le_sdiff_of_disjoint hux huy

/-- Zero-removal sends every generalized Boolean algebra to a Grzegorczykian mereology. -/
theorem isGrzegorczykMereology_zeroRemovedPart {L : Type*} [GeneralizedBooleanAlgebra L] :
    IsGrzegorczykMereology (zeroRemovedPart (L := L)) := by
  rw [isGrzegorczykMereology_def, hasBinSum_def]
  exact ⟨isStrictOrder_zeroRemovedPart, satisfiesSSSP_zeroRemovedPart,
    fun x y ↦ ⟨_, isPartSum_pair_zeroRemovedPart x y⟩⟩

/-- In a generalized Boolean algebra `L`, the mereological difference of `x, y : ZeroRemoved L` with
`¬ ingrediens zeroRemovedPart x y` has underlying element `x.1 \ y.1`. -/
theorem mereoDiff_zeroRemovedPart {L : Type*} [GeneralizedBooleanAlgebra L]
    {x y : ZeroRemoved L} (hnxy : ¬ ingrediens zeroRemovedPart x y) :
    (mereoDiff (isGrzegorczykMereology_zeroRemovedPart (L := L)).satisfiesSSSP hnxy).val =
      x.val \ y.val := by
  have hspec :=
    mereoDiff_spec (isGrzegorczykMereology_zeroRemovedPart (L := L)).satisfiesSSSP hnxy
  rw [ingrediens_zeroRemovedPart_iff, exterior_zeroRemovedPart_iff] at hspec
  refine le_antisymm (le_sdiff_of_disjoint hspec.1 hspec.2.1) ?_
  have hnle : ¬ x.val ≤ y.val := fun h ↦ hnxy ((ingrediens_zeroRemovedPart_iff x y).2 h)
  have hmem := hspec.2.2 ⟨x.val \ y.val, gba_sdiff_ne_bot hnle⟩
    ⟨(ingrediens_zeroRemovedPart_iff _ _).2 sdiff_le,
     (exterior_zeroRemovedPart_iff _ _).2 (gba_sdiff_inf_self x.val y.val)⟩
  exact (ingrediens_zeroRemovedPart_iff _ _).1 hmem

/-- Zero-removal sends every Grzegorczykian lattice to a Grzegorczykian mereology. -/
theorem isGrzegorczykMereology_zeroRemovedPart_of_isGrzegorczykLattice
    {L : Type*} [Lattice L] [OrderBot L] (hL : IsGrzegorczykLattice L) :
    IsGrzegorczykMereology (zeroRemovedPart (L := L)) :=
  @isGrzegorczykMereology_zeroRemovedPart L (generalizedBooleanAlgebraOfIsGrzegorczykLattice hL)

/-- Zero-removal sends every nontrivial Boolean algebra to a Grzegorczykian mereology with unity
`⟨⊤, top_ne_bot⟩`. -/
theorem isGrzegorczykMereologyWithUnity_zeroRemovedPart
    {L : Type*} [BooleanAlgebra L] [Nontrivial L] :
    IsGrzegorczykMereologyWithUnity (zeroRemovedPart (L := L)) := by
  simp only [isGrzegorczykMereologyWithUnity_def, hasUnity_def, isUnity_def]
  exact ⟨isGrzegorczykMereology_zeroRemovedPart,
    ⟨⊤, top_ne_bot⟩, fun x ↦ (ingrediens_zeroRemovedPart_iff x ⟨⊤, top_ne_bot⟩).2 le_top⟩

/-- In a complete Boolean algebra `L`, the supremum `sSup (Subtype.val '' S)` of a nonempty subset
`S : Set (ZeroRemoved L)` is nonzero and forms a mereological sum of `S` in `ZeroRemoved L`. -/
theorem isPartSum_sSup_zeroRemovedPart {L : Type*} [CompleteBooleanAlgebra L]
    {S : Set (ZeroRemoved L)} (hS : S.Nonempty) :
    IsPartSum zeroRemovedPart
      ⟨sSup (Subtype.val '' S), by
        rcases hS with ⟨x₀, hx₀⟩
        exact fun hbot ↦ x₀.property
          (le_bot_iff.1 (le_trans (le_sSup (Set.mem_image_of_mem Subtype.val hx₀)) hbot.le))⟩
      S := by
  rw [isPartSum_def]
  refine ⟨fun x hx ↦ (ingrediens_zeroRemovedPart_iff _ _).2
    (le_sSup (Set.mem_image_of_mem Subtype.val hx)), fun u hus ↦ ?_⟩
  rw [ingrediens_zeroRemovedPart_iff] at hus
  by_contra hno; push Not at hno
  have hinf : u.val ⊓ sSup (Subtype.val '' S) = ⊥ := by
    rw [inf_sSup_eq]
    refine iSup₂_eq_bot.2 fun a ha ↦ ?_
    rcases ha with ⟨x, hx, rfl⟩
    exact (exterior_zeroRemovedPart_iff u x).1
      ((not_overlaps_iff_exterior zeroRemovedPart u x).1 (fun huv ↦ hno x hx (overlaps_symm huv)))
  apply u.property; rw [← inf_of_le_left hus, hinf]

/-- Zero-removal sends every complete Boolean algebra to a classical mereological structure. -/
theorem isClassicalMereology_zeroRemovedPart {L : Type*} [CompleteBooleanAlgebra L] :
    IsClassicalMereology (zeroRemovedPart (L := L)) := by
  have _ := isStrictOrder_zeroRemovedPart (L := L)
  rw [isClassicalMereology_def, hasArbitraryNonemptySum_def]
  exact ⟨isStrictOrder_zeroRemovedPart,
    (isGrzegorczykMereology_zeroRemovedPart (L := L)).satisfiesSSSP.satisfiesSSP.hasUniqueSum
      isAntisymmStrict_of_isStrictOrder isStrictOrder_zeroRemovedPart.toIsTrans,
    fun _ hS ↦ ⟨_, isPartSum_sSup_zeroRemovedPart hS⟩⟩

private lemma ingrediens_of_equiv {U V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (x y : U) :
    ingrediens P x y ↔ ingrediens Q (e x) (e y) := by
  rw [ingrediens_def, ingrediens_def, e.injective.eq_iff, hrel x y]

private lemma overlaps_of_equiv {U V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (x y : U) :
    overlaps P x y ↔ overlaps Q (e x) (e y) := by
  rw [overlaps_part_def, overlaps_part_def]
  constructor
  · rintro ⟨w, hwx, hwy⟩
    exact ⟨e w, (ingrediens_of_equiv e hrel w x).1 hwx, (ingrediens_of_equiv e hrel w y).1 hwy⟩
  · rintro ⟨w, hwx, hwy⟩
    refine ⟨e.symm w, (ingrediens_of_equiv e hrel _ x).2 ?_,
      (ingrediens_of_equiv e hrel _ y).2 ?_⟩ <;> simpa using ‹_›

private lemma isPartSum_of_equiv {U V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (x : U) (S : Set U) :
    IsPartSum P x S ↔ IsPartSum Q (e x) (e '' S) := by
  rw [isPartSum_def, isPartSum_def]
  constructor
  · rintro ⟨hsub, hov⟩
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact (ingrediens_of_equiv e hrel s x).1 (hsub s hs),
      fun u hux ↦ ?_⟩
    rcases hov (e.symm u) ((ingrediens_of_equiv e hrel (e.symm u) x).2 (by simpa using hux)) with
      ⟨s, hs, hsu⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, by simpa using (overlaps_of_equiv e hrel s (e.symm u)).1 hsu⟩
  · rintro ⟨hsub, hov⟩
    refine ⟨fun s hs ↦ (ingrediens_of_equiv e hrel s x).2 (hsub (e s) ⟨s, hs, rfl⟩),
      fun u hux ↦ ?_⟩
    rcases hov (e u) ((ingrediens_of_equiv e hrel u x).1 hux) with ⟨_, ⟨s, hs, rfl⟩, hsu⟩
    exact ⟨s, hs, (overlaps_of_equiv e hrel s u).2 hsu⟩

private lemma isClassicalMereology_of_equiv {U V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (hQ : IsClassicalMereology Q) :
    IsClassicalMereology P := by
  have _ := hQ.isStrictOrder
  rw [isClassicalMereology_def, hasUniqueSum_def, hasArbitraryNonemptySum_def]
  refine ⟨{ irrefl := fun x hx ↦ irrefl_of Q (e x) ((hrel x x).1 hx)
            trans := fun x y z hxy hyz ↦ (hrel x z).2
              (trans_of Q ((hrel x y).1 hxy) ((hrel y z).1 hyz)) },
    fun S x y hx hy ↦ ?_, fun S hS ↦ ?_⟩
  · rw [isPartSum_of_equiv e hrel] at hx hy
    exact e.injective ((hasUniqueSum_def Q).1 hQ.hasUniqueSum (e '' S) (e x) (e y) hx hy)
  · rcases (hasArbitraryNonemptySum_def Q).1 hQ.hasArbitraryNonemptySum (e '' S) (hS.image e) with
      ⟨z, hz⟩
    refine ⟨e.symm z, (isPartSum_of_equiv e hrel (e.symm z) S).2 ?_⟩; simpa using hz

/-- For any finite type `α`, the nonempty subsets `{s : Finset α // s.Nonempty}` ordered by strict
subset inclusion form a classical mereological structure. -/
theorem isClassicalMereology_nonemptyFinsetFinite {α : Type*} [Finite α] :
    IsClassicalMereology (fun s t : {s : Finset α // s.Nonempty} ↦ s.val ⊂ t.val) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : {s : Finset α // s.Nonempty} ≃ ZeroRemoved (Set α) :=
    { toFun := fun s ↦ ⟨(s.val : Set α), Set.ne_empty_iff_nonempty.2
        (Finset.coe_nonempty.2 s.property)⟩
      invFun := fun s ↦ ⟨s.val.toFinset, Set.toFinset_nonempty.2
          (Set.ne_empty_iff_nonempty.1 s.property)⟩
      left_inv := fun s ↦ Subtype.ext (by ext; simp)
      right_inv := fun s ↦ Subtype.ext (by ext; simp) }
  exact isClassicalMereology_of_equiv e (fun _ _ ↦ Finset.coe_ssubset.symm)
    isClassicalMereology_zeroRemovedPart

end ZeroRemoval

/-! ### 3. Zero-extension functor on `WithBot U` -/

section ZeroExtension

/-- Lattice structure on `WithBot U` induced by a Grzegorczykian mereology `(U, P)`. -/
@[expose, instance_reducible]
noncomputable def withBotLattice {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) : Lattice (WithBot U) :=
  have _ := hP.isStrictOrder
  let hcp := hP.satisfiesSSSP.hasCondProd hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  let _ := Classical.propDecidable
  have hsup := (sumEqNonemptySup_def P).1 (hP.satisfiesSSSP.sumEqNonemptySup hP.isStrictOrder)
  { WithBot.instPartialOrder with
    sup := fun x y ↦ WithBot.recBotCoe y (fun a ↦ WithBot.recBotCoe (a : WithBot U)
      (fun b ↦ ((binSum hP.hasBinSum a b : U) : WithBot U)) y) x
    inf := fun x y ↦ WithBot.recBotCoe ⊥ (fun a ↦ WithBot.recBotCoe ⊥
      (fun b ↦ if h : overlaps P a b then ((condProd hcp h : U) : WithBot U) else ⊥) y) x
    le_sup_left := fun x y ↦ by
      cases x using WithBot.recBotCoe
      · exact bot_le
      · cases y using WithBot.recBotCoe
        · exact le_rfl
        · exact WithBot.coe_le_coe.2 (((isSup_def P _ _).1
            ((hsup _ _).1 (binSum_spec hP.hasBinSum _ _)).2).1 _ (Set.mem_insert _ _))
    le_sup_right := fun x y ↦ by
      cases x using WithBot.recBotCoe
      · exact le_rfl
      · cases y using WithBot.recBotCoe
        · exact bot_le
        · exact WithBot.coe_le_coe.2 (((isSup_def P _ _).1
            ((hsup _ _).1 (binSum_spec hP.hasBinSum _ _)).2).1 _
              (Set.mem_insert_of_mem _ rfl))
    sup_le := fun x y z hxz hyz ↦ by
      cases x using WithBot.recBotCoe
      · exact hyz
      · cases y using WithBot.recBotCoe
        · exact hxz
        · cases z using WithBot.recBotCoe
          · exact (not_le_of_gt (WithBot.bot_lt_coe _) hxz).elim
          · refine WithBot.coe_le_coe.2 (((isSup_def P _ _).1
              ((hsup _ _).1 (binSum_spec hP.hasBinSum _ _)).2).2 _ fun u hu ↦ ?_)
            rcases hu with rfl | hub
            · exact WithBot.coe_le_coe.1 hxz
            · rw [Set.mem_singleton_iff] at hub; subst hub; exact WithBot.coe_le_coe.1 hyz
    inf_le_left := fun x y ↦ by
      cases x using WithBot.recBotCoe
      · exact bot_le
      · cases y using WithBot.recBotCoe
        · exact bot_le
        · dsimp only [WithBot.recBotCoe_coe]; split_ifs with h
          · exact WithBot.coe_le_coe.2 ((condProd_spec hcp h _).1 (ingrediens_refl P _)).1
          · exact bot_le
    inf_le_right := fun x y ↦ by
      cases x using WithBot.recBotCoe
      · exact bot_le
      · cases y using WithBot.recBotCoe
        · exact bot_le
        · dsimp only [WithBot.recBotCoe_coe]; split_ifs with h
          · exact WithBot.coe_le_coe.2 ((condProd_spec hcp h _).1 (ingrediens_refl P _)).2
          · exact bot_le
    le_inf := fun z x y hzx hzy ↦ by
      cases z using WithBot.recBotCoe
      · exact bot_le
      · cases x using WithBot.recBotCoe
        · exact (not_le_of_gt (WithBot.bot_lt_coe _) hzx).elim
        · cases y using WithBot.recBotCoe
          · exact (not_le_of_gt (WithBot.bot_lt_coe _) hzy).elim
          · have hca : ingrediens P _ _ := WithBot.coe_le_coe.1 hzx
            have hcb : ingrediens P _ _ := WithBot.coe_le_coe.1 hzy
            have hov : overlaps P _ _ := (overlaps_part_def P _ _).2 ⟨_, hca, hcb⟩
            dsimp only [WithBot.recBotCoe_coe]; rw [dite_eq_left hov]
            exact WithBot.coe_le_coe.2 ((condProd_spec hcp hov _).2 ⟨hca, hcb⟩) }

private lemma withBotLattice_inf_bot_right {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) (a : U) :
    (withBotLattice hP).inf (a : WithBot U) ⊥ = ⊥ := rfl

private lemma withBotLattice_inf_coe_coe_of_overlaps {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) {a b : U} (hab : overlaps P a b) :
    (withBotLattice hP).inf (a : WithBot U) (b : WithBot U) =
      ((condProd (hP.satisfiesSSSP.hasCondProd hP.isStrictOrder) hab : U) : WithBot U) := by
  classical change (if h : overlaps P a b then _ else ⊥) = _; split_ifs; rfl

private lemma withBotLattice_inf_coe_coe_of_exterior {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) {a b : U} (hab : exterior P a b) :
    (withBotLattice hP).inf (a : WithBot U) (b : WithBot U) = ⊥ := by
  classical
  change (if h : overlaps P a b then _ else ⊥) = ⊥
  split_ifs with h
  · exact ((not_overlaps_iff_exterior P a b).2 hab h).elim
  · rfl

/-- When `U` is nonempty, `WithBot U` is nontrivial. -/
theorem nontrivial_withBot {U : Type*} [Nonempty U] : Nontrivial (WithBot U) :=
  WithBot.nontrivial

/-- Adjoining `⊥` to a Grzegorczykian mereology yields a Grzegorczykian lattice on `WithBot U`. -/
theorem isGrzegorczykLatticeWithBot {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) :
    @IsGrzegorczykLattice (WithBot U) (withBotLattice hP)
      (@WithBot.instOrderBot U (@partialOrderOfSO U P hP.isStrictOrder).toLE) := by
  have _ := hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  let _ : Lattice (WithBot U) := withBotLattice hP
  intro x y hnxy
  cases x using WithBot.recBotCoe with
  | bot => exact (hnxy (@bot_le _ _ (@WithBot.instOrderBot U _) _)).elim
  | coe a => cases y using WithBot.recBotCoe with
    | bot => exact ⟨(a : WithBot U), WithBot.coe_ne_bot,
        WithBot.coe_le_coe.2 (ingrediens_refl P a), withBotLattice_inf_bot_right hP a,
        fun _ hux _ ↦ hux⟩
    | coe b =>
      have hnab : ¬ ingrediens P a b := fun hab ↦ hnxy (WithBot.coe_le_coe.2 hab)
      let d := mereoDiff hP.satisfiesSSSP hnab
      have hd_spec := mereoDiff_spec hP.satisfiesSSSP hnab
      refine ⟨(d : WithBot U), WithBot.coe_ne_bot, WithBot.coe_le_coe.2 hd_spec.1,
        withBotLattice_inf_coe_coe_of_exterior hP hd_spec.2.1, fun u hux huy ↦ ?_⟩
      cases u using WithBot.recBotCoe with
      | bot => exact @bot_le _ _ (@WithBot.instOrderBot U _) _
      | coe c =>
        have hcb : exterior P c b := (not_overlaps_iff_exterior P c b).1 fun hov ↦
          WithBot.coe_ne_bot ((withBotLattice_inf_coe_coe_of_overlaps hP hov).symm.trans huy)
        exact WithBot.coe_le_coe.2 (hd_spec.2.2 c ⟨WithBot.coe_le_coe.1 hux, hcb⟩)

/-- Adjoining `⊥` to a Grzegorczykian mereology yields a `GeneralizedBooleanAlgebra` on
`WithBot U`. -/
@[instance_reducible]
noncomputable def generalizedBooleanAlgebraWithBot {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) : GeneralizedBooleanAlgebra (WithBot U) :=
  have _ := hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  let _ : Lattice (WithBot U) := withBotLattice hP
  let _ : OrderBot (WithBot U) := @WithBot.instOrderBot U (partialOrderOfSO P).toLE
  let gba := generalizedBooleanAlgebraOfIsGrzegorczykLattice (isGrzegorczykLatticeWithBot hP)
  { __ := withBotLattice hP
    toBot := (@WithBot.instOrderBot U (partialOrderOfSO P).toLE).toBot
    le_sup_inf := gba.le_sup_inf
    sdiff := gba.sdiff
    sup_inf_sdiff := gba.sup_inf_sdiff
    inf_inf_sdiff := gba.inf_inf_sdiff }

/-- `generalizedBooleanAlgebraWithBot hP` preserves `withBotLattice hP`. -/
theorem generalizedBooleanAlgebraWithBot_toLattice {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) :
    (generalizedBooleanAlgebraWithBot hP).toLattice = withBotLattice hP := by rfl

/-- `generalizedBooleanAlgebraWithBot hP` preserves the `WithBot` ordering `≤`. -/
theorem generalizedBooleanAlgebraWithBot_toLE {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) :
    (generalizedBooleanAlgebraWithBot hP).toLE =
      @WithBot.instLE U (@partialOrderOfSO U P hP.isStrictOrder).toLE := by rfl

/-- `generalizedBooleanAlgebraWithBot hP` preserves `⊥` on `WithBot U`. -/
theorem generalizedBooleanAlgebraWithBot_toBot {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) :
    (generalizedBooleanAlgebraWithBot hP).toBot =
      (@WithBot.instOrderBot U (@partialOrderOfSO U P hP.isStrictOrder).toLE).toBot := by rfl

/-- In `generalizedBooleanAlgebraWithBot hP`, the join `(a : WithBot U) ⊔ (b : WithBot U)` equals
`(binSum hP.hasBinSum a b : WithBot U)`. -/
theorem withBot_sup_coe_coe {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) (a b : U) :
    @Max.max (WithBot U) (generalizedBooleanAlgebraWithBot hP).toMax
      (a : WithBot U) (b : WithBot U) =
      ((binSum hP.hasBinSum a b : U) : WithBot U) := by
  change (withBotLattice hP).sup (a : WithBot U) (b : WithBot U) = _; rfl

/-- In `generalizedBooleanAlgebraWithBot hP`, when `overlaps P a b`, the meet
`(a : WithBot U) ⊓ (b : WithBot U)` equals `(condProd ... hab : WithBot U)`. -/
theorem withBot_inf_coe_coe_of_overlaps {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) {a b : U} (hab : overlaps P a b) :
    @Min.min (WithBot U) (generalizedBooleanAlgebraWithBot hP).toMin
      (a : WithBot U) (b : WithBot U) =
      ((condProd (hP.satisfiesSSSP.hasCondProd hP.isStrictOrder) hab : U) : WithBot U) :=
  withBotLattice_inf_coe_coe_of_overlaps hP hab

/-- In `generalizedBooleanAlgebraWithBot hP`, when `exterior P a b`, the meet
`(a : WithBot U) ⊓ (b : WithBot U)` equals `⊥`. -/
theorem withBot_inf_coe_coe_of_exterior {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) {a b : U} (hab : exterior P a b) :
    @Min.min (WithBot U) (generalizedBooleanAlgebraWithBot hP).toMin
      (a : WithBot U) (b : WithBot U) = ⊥ :=
  withBotLattice_inf_coe_coe_of_exterior hP hab

/-- In `generalizedBooleanAlgebraWithBot hP`, when `ingrediens P a b`, the relative complement
`(a : WithBot U) \ (b : WithBot U)` equals `⊥`. -/
theorem withBot_sdiff_coe_coe_of_ingrediens {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) {a b : U} (hab : ingrediens P a b) :
    @SDiff.sdiff (WithBot U) (generalizedBooleanAlgebraWithBot hP).toSDiff
      (a : WithBot U) (b : WithBot U) = ⊥ := by
  have _ := hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  let _ : GeneralizedBooleanAlgebra (WithBot U) := generalizedBooleanAlgebraWithBot hP
  exact sdiff_eq_bot_iff.2 (WithBot.coe_le_coe.2 hab)

/-- In `generalizedBooleanAlgebraWithBot hP`, when `¬ ingrediens P a b`, the relative complement
`(a : WithBot U) \ (b : WithBot U)` equals `(mereoDiff hP.satisfiesSSSP hnab : WithBot U)`. -/
theorem withBot_sdiff_coe_coe_of_not_ingrediens {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereology P) {a b : U} (hnab : ¬ ingrediens P a b) :
    @SDiff.sdiff (WithBot U) (generalizedBooleanAlgebraWithBot hP).toSDiff
      (a : WithBot U) (b : WithBot U) =
      ((mereoDiff hP.satisfiesSSSP hnab : U) : WithBot U) := by
  have _ := hP.isStrictOrder
  let hcp := hP.satisfiesSSSP.hasCondProd hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  let _ : GeneralizedBooleanAlgebra (WithBot U) := generalizedBooleanAlgebraWithBot hP
  let d := mereoDiff hP.satisfiesSSSP hnab
  have hd := mereoDiff_spec hP.satisfiesSSSP hnab
  have hus := (hasUniqueSum_def P).1 (hP.satisfiesSSSP.satisfiesSSP.hasUniqueSum
    isAntisymmStrict_of_isStrictOrder hP.isStrictOrder.toIsTrans)
  have hi : ((a : WithBot U) ⊓ (b : WithBot U)) ⊓ (d : WithBot U) = ⊥ := by
    calc ((a : WithBot U) ⊓ (b : WithBot U)) ⊓ (d : WithBot U)
        = (a : WithBot U) ⊓ ((d : WithBot U) ⊓ (b : WithBot U)) := by ac_rfl
      _ = (a : WithBot U) ⊓ ⊥ := by rw [withBot_inf_coe_coe_of_exterior hP hd.2.1]
      _ = ⊥ := inf_bot_eq _
  have hs : ((a : WithBot U) ⊓ (b : WithBot U)) ⊔ (d : WithBot U) = (a : WithBot U) := by
    by_cases hov : overlaps P a b
    · rw [withBot_inf_coe_coe_of_overlaps hP hov, withBot_sup_coe_coe]; congr 1
      have hsum_pair := binSum_spec hP.hasBinSum (condProd hcp hov) d
      have hsup_pair := (isSup_def P _ _).1 (((sumEqNonemptySup_def P).1
        (hP.satisfiesSSSP.sumEqNonemptySup hP.isStrictOrder) _ _).1 hsum_pair).2
      refine hus {u : U | ingrediens P u a} _ a ?_ (isPartSum_ingredienses P a)
      rw [isPartSum_def] at hsum_pair ⊢
      refine ⟨fun u hua ↦ ?_, fun u hu ↦ ?_⟩
      · by_cases hub : ingrediens P u b
        · exact ingrediens_trans ((condProd_spec hcp hov u).2 ⟨hua, hub⟩)
            (hsup_pair.1 _ (Set.mem_insert _ {d}))
        · by_contra hno_u
          rcases (satisfiesSSP_def P).1 hP.satisfiesSSSP.satisfiesSSP u _ hno_u with
            ⟨v, hvu, hv_ext⟩
          have hva : ingrediens P v a := ingrediens_trans hvu hua
          by_cases hvb : ingrediens P v b
          · exact (not_overlaps_iff_exterior P v _).2 hv_ext ((overlaps_part_def P v _).2
              ⟨v, ingrediens_refl P v, ingrediens_trans ((condProd_spec hcp hov v).2 ⟨hva, hvb⟩)
                (hsup_pair.1 _ (Set.mem_insert _ {d}))⟩)
          · rcases (satisfiesSSP_def P).1 hP.satisfiesSSSP.satisfiesSSP v b hvb with ⟨q, hqv, hqb⟩
            exact (not_overlaps_iff_exterior P v _).2 hv_ext ((overlaps_part_def P v _).2
              ⟨q, hqv, ingrediens_trans (hd.2.2 q ⟨ingrediens_trans hqv hva, hqb⟩)
                (hsup_pair.1 d (Set.mem_insert_of_mem _ rfl))⟩)
      · rcases hsum_pair.2 u hu with ⟨t, ht, hut⟩
        rw [overlaps_part_def] at hut
        rcases ht with rfl | htd
        · rcases hut with ⟨w, hwp, hwu⟩
          exact ⟨w, ((condProd_spec hcp hov w).1 hwp).1,
            (overlaps_part_def P w u).2 ⟨w, ingrediens_refl P w, hwu⟩⟩
        · rw [Set.mem_singleton_iff] at htd; subst htd
          rcases hut with ⟨w, hwd, hwu⟩
          exact ⟨w, ingrediens_trans hwd hd.1,
            (overlaps_part_def P w u).2 ⟨w, ingrediens_refl P w, hwu⟩⟩
    · rw [withBot_inf_coe_coe_of_exterior hP ((not_overlaps_iff_exterior P a b).1 hov),
        bot_sup_eq]
      congr 1
      have hset : {u : U | ingrediens P u a ∧ exterior P u b} = {u : U | ingrediens P u a} :=
        Set.ext fun u ↦ ⟨fun h ↦ h.1, fun hua ↦
          ⟨hua, exterior_symm (exterior_anti_right
            (exterior_symm ((not_overlaps_iff_exterior P a b).1 hov)) hua)⟩⟩
      have hsum_d := isPartSum_mereoDiff hP.isStrictOrder hP.satisfiesSSSP hnab
      rw [hset] at hsum_d
      exact hus {u : U | ingrediens P u a} d a hsum_d (isPartSum_ingredienses P a)
  exact sdiff_unique hs hi

/-- Adjoining `⊥` to a Grzegorczykian mereology with unity yields a `BooleanAlgebra` on
`WithBot U` with top element `(unity hP.hasUnity : WithBot U)`. -/
@[instance_reducible]
noncomputable def booleanAlgebraWithBot {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereologyWithUnity P) : BooleanAlgebra (WithBot U) :=
  let gba := generalizedBooleanAlgebraWithBot hP.isGrzegorczykMereology
  let _ : GeneralizedBooleanAlgebra (WithBot U) := gba
  let t : WithBot U := ((unity hP.hasUnity : U) : WithBot U)
  let complFn : WithBot U → WithBot U := fun x ↦ gba.sdiff t x
  have ht : ∀ x : WithBot U, @LE.le (WithBot U) gba.toLE x t := fun x ↦ by
    have _ := hP.isGrzegorczykMereology.isStrictOrder
    let _ : PartialOrder U := partialOrderOfSO P
    change @LE.le (WithBot U) (generalizedBooleanAlgebraWithBot hP.isGrzegorczykMereology).toLE x t
    rw [generalizedBooleanAlgebraWithBot_toLE]
    cases x using WithBot.recBotCoe with
    | bot => exact @bot_le _ _ (@WithBot.instOrderBot U _) _
    | coe a => exact WithBot.coe_le_coe.2 ((isUnity_def P _).1 (unity_spec hP.hasUnity) a)
  { __ := gba.toDistribLattice
    toTop := ⟨t⟩
    toBot := gba.toBot
    compl := complFn
    sdiff := gba.sdiff
    himp := fun x y ↦ gba.sup y (complFn x)
    le_top := ht
    bot_le := fun x ↦ by
      have _ := hP.isGrzegorczykMereology.isStrictOrder
      let _ : PartialOrder U := partialOrderOfSO P
      rw [generalizedBooleanAlgebraWithBot_toLE, generalizedBooleanAlgebraWithBot_toBot]
      exact @bot_le _ _ (@WithBot.instOrderBot U _) x
    inf_compl_le_bot := fun x ↦ by
      have h : x ⊓ complFn x = (t ⊓ x) ⊓ gba.sdiff t x := by rw [inf_of_le_right (ht x)]
      rw [h, gba.inf_inf_sdiff]
    top_le_sup_compl := fun x ↦ by
      have h : x ⊔ complFn x = (t ⊓ x) ⊔ gba.sdiff t x := by rw [inf_of_le_right (ht x)]
      rw [h, gba.sup_inf_sdiff]
    sdiff_eq := fun x y ↦ gba_sdiff_eq_inf_top_sdiff gba t ht x y
    himp_eq := fun _ _ ↦ rfl }

/-- `booleanAlgebraWithBot hP` preserves `withBotLattice hP.isGrzegorczykMereology`. -/
theorem booleanAlgebraWithBot_toLattice {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereologyWithUnity P) :
    (booleanAlgebraWithBot hP).toLattice = withBotLattice hP.isGrzegorczykMereology := by rfl

/-- `booleanAlgebraWithBot hP` preserves the `WithBot` ordering `≤`. -/
theorem booleanAlgebraWithBot_toLE {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereologyWithUnity P) :
    (booleanAlgebraWithBot hP).toLE =
      @WithBot.instLE U (@partialOrderOfSO U P hP.isGrzegorczykMereology.isStrictOrder).toLE := by
  rfl

/-- `booleanAlgebraWithBot hP` has top element `(unity hP.hasUnity : WithBot U)`. -/
theorem booleanAlgebraWithBot_toTop {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereologyWithUnity P) :
    (booleanAlgebraWithBot hP).toTop = ⟨((unity hP.hasUnity : U) : WithBot U)⟩ := by rfl

/-- `booleanAlgebraWithBot hP` preserves `⊥` on `WithBot U`. -/
theorem booleanAlgebraWithBot_toBot {U : Type*} {P : U → U → Prop}
    (hP : IsGrzegorczykMereologyWithUnity P) :
    (booleanAlgebraWithBot hP).toBot =
      (@WithBot.instOrderBot U
        (@partialOrderOfSO U P hP.isGrzegorczykMereology.isStrictOrder).toLE).toBot := by rfl

private noncomputable def classicalSum {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) {S : Set U} (hS : S.Nonempty) : U :=
  ((hasArbitraryNonemptySum_def P).1 hP.hasArbitraryNonemptySum S hS).choose

private lemma classicalSum_isLUB {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) {S : Set U} (hS : S.Nonempty) :
    @IsLUB U (@partialOrderOfSO U P hP.isStrictOrder).toLE S (classicalSum hP hS) := by
  have _ := hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  rw [← isSup_iff_isLUB]
  exact (((sumEqNonemptySup_def P).1 hP.sumEqNonemptySup S (classicalSum hP hS)).1
    ((hasArbitraryNonemptySum_def P).1 hP.hasArbitraryNonemptySum S hS).choose_spec).2

private noncomputable def withBotSSup {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) (S : Set (WithBot U)) : WithBot U :=
  let _ := Classical.propDecidable
  if h : Set.Nonempty {a : U | (a : WithBot U) ∈ S} then
    ((@classicalSum U P hP {a : U | (a : WithBot U) ∈ S} h : U) : WithBot U)
  else ⊥

private lemma withBotSSup_isLUB {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) (S : Set (WithBot U)) :
    @IsLUB (WithBot U) (@WithBot.instLE U (@partialOrderOfSO U P hP.isStrictOrder).toLE)
      S (withBotSSup hP S) := by
  classical
  have _ := hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · cases x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      have hne : Set.Nonempty {a : U | (a : WithBot U) ∈ S} := ⟨a, hx⟩
      dsimp [withBotSSup]; rw [dite_eq_left hne]
      exact WithBot.coe_le_coe.2 ((classicalSum_isLUB hP hne).1 hx)
  · dsimp [withBotSSup]
    by_cases hne : Set.Nonempty {a : U | (a : WithBot U) ∈ S}
    · rw [dite_eq_left hne]; rcases hne with ⟨a₀, ha₀⟩
      cases z using WithBot.recBotCoe with
      | bot => exact (not_le_of_gt (WithBot.bot_lt_coe a₀) (hz ha₀)).elim
      | coe c =>
        exact WithBot.coe_le_coe.2
          ((classicalSum_isLUB hP ⟨a₀, ha₀⟩).2 fun _ ha ↦ WithBot.coe_le_coe.1 (hz ha))
    · rw [dite_eq_right hne]; exact bot_le

private noncomputable def withBotTop {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) : WithBot U :=
  let _ := Classical.propDecidable
  if hU : Nonempty U then
    ((@unity U P (@IsClassicalMereology.isGrzegorczykMereologyWithUnity U P hU hP).hasUnity : U) :
      WithBot U)
  else ⊥

private lemma withBot_le_withBotTop {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) (x : WithBot U) :
    @LE.le (WithBot U) (generalizedBooleanAlgebraWithBot hP.isGrzegorczykMereology).toLE
      x (withBotTop hP) := by
  classical
  have _ := hP.isStrictOrder
  let _ : PartialOrder U := partialOrderOfSO P
  rw [generalizedBooleanAlgebraWithBot_toLE]
  by_cases hU : Nonempty U
  · dsimp [withBotTop]; rw [dite_eq_left hU]
    cases x using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe a =>
      exact WithBot.coe_le_coe.2 ((isUnity_def P _).1
        (unity_spec (@IsClassicalMereology.isGrzegorczykMereologyWithUnity U P hU hP).hasUnity) a)
  · have _ : IsEmpty U := not_nonempty_iff.1 hU
    rw [WithBot.eq_bot_of_isEmpty (a := x), WithBot.eq_bot_of_isEmpty (a := withBotTop hP)]

/-- Adjoining `⊥` to a classical mereological structure yields a `CompleteBooleanAlgebra` on
`WithBot U`. -/
@[instance_reducible]
noncomputable def completeBooleanAlgebraWithBot {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) : CompleteBooleanAlgebra (WithBot U) :=
  let gba := generalizedBooleanAlgebraWithBot hP.isGrzegorczykMereology
  let _ : GeneralizedBooleanAlgebra (WithBot U) := gba
  let complFn : WithBot U → WithBot U := fun x ↦ gba.sdiff (withBotTop hP) x
  { __ := gba
    top := withBotTop hP
    compl := complFn
    himp := fun x y ↦ gba.sup y (complFn x)
    sSup := withBotSSup hP
    sInf := fun S ↦ withBotSSup hP (@lowerBounds (WithBot U) gba.toLE S)
    isLUB_sSup := fun S ↦ by
      rw [generalizedBooleanAlgebraWithBot_toLE]; exact withBotSSup_isLUB hP S
    isGLB_sInf := fun S ↦ by
      refine (@isLUB_lowerBounds (WithBot U) gba.toPreorder S (withBotSSup hP _)).1 ?_
      have h := withBotSSup_isLUB hP (@lowerBounds (WithBot U) gba.toLE S)
      rwa [← generalizedBooleanAlgebraWithBot_toLE hP.isGrzegorczykMereology] at h
    le_top := withBot_le_withBotTop hP
    bot_le := fun x ↦ by
      have _ := hP.isStrictOrder
      let _ : PartialOrder U := partialOrderOfSO P
      rw [generalizedBooleanAlgebraWithBot_toLE, generalizedBooleanAlgebraWithBot_toBot]
      exact @bot_le _ _ (@WithBot.instOrderBot U _) x
    inf_compl_le_bot := fun x ↦ by
      have h : x ⊓ complFn x = (withBotTop hP ⊓ x) ⊓ gba.sdiff (withBotTop hP) x := by
        rw [inf_of_le_right (withBot_le_withBotTop hP x)]
      rw [h, gba.inf_inf_sdiff]
    top_le_sup_compl := fun x ↦ by
      have h : x ⊔ complFn x = (withBotTop hP ⊓ x) ⊔ gba.sdiff (withBotTop hP) x := by
        rw [inf_of_le_right (withBot_le_withBotTop hP x)]
      rw [h, gba.sup_inf_sdiff]
    sdiff_eq := fun x y ↦ gba_sdiff_eq_inf_top_sdiff gba (withBotTop hP)
      (withBot_le_withBotTop hP) x y
    himp_eq := fun _ _ ↦ rfl }

/-- `completeBooleanAlgebraWithBot hP` preserves `withBotLattice hP.isGrzegorczykMereology`. -/
theorem completeBooleanAlgebraWithBot_toLattice {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) :
    (completeBooleanAlgebraWithBot hP).toLattice =
      withBotLattice hP.isGrzegorczykMereology := by rfl

/-- `completeBooleanAlgebraWithBot hP` preserves the `WithBot` ordering `≤`. -/
theorem completeBooleanAlgebraWithBot_toLE {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) :
    (completeBooleanAlgebraWithBot hP).toLE =
      @WithBot.instLE U (@partialOrderOfSO U P hP.isStrictOrder).toLE := by rfl

/-- `completeBooleanAlgebraWithBot hP` preserves `⊥` on `WithBot U`. -/
theorem completeBooleanAlgebraWithBot_toBot {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) :
    (completeBooleanAlgebraWithBot hP).toBot =
      (@WithBot.instOrderBot U (@partialOrderOfSO U P hP.isStrictOrder).toLE).toBot := by rfl

/-- When `U` is nonempty, the top element of `completeBooleanAlgebraWithBot hP` is the coercion
`(unity hP.hasUnity : WithBot U)`. -/
theorem completeBooleanAlgebraWithBot_top_of_nonempty {U : Type*} {P : U → U → Prop}
    [Nonempty U] (hP : IsClassicalMereology P) :
    @Top.top (WithBot U) (completeBooleanAlgebraWithBot hP).toTop =
      ((unity hP.hasUnity : U) : WithBot U) := by
  classical
  change withBotTop hP = _
  dsimp [withBotTop]; rw [dite_eq_left ‹Nonempty U›]

/-- In `completeBooleanAlgebraWithBot hP`, `sSup S = ⊥` whenever `S \ {⊥} = ∅`. -/
theorem sSup_withBot_eq_bot {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) {S : Set (WithBot U)} (hS : S \ {⊥} = ∅) :
    @SupSet.sSup (WithBot U) (completeBooleanAlgebraWithBot hP).toSupSet S = ⊥ := by
  classical
  have hne_false : ¬ Set.Nonempty {a : U | (a : WithBot U) ∈ S} := by
    rintro ⟨a, ha⟩
    have hmem : (a : WithBot U) ∈ S \ {⊥} := ⟨ha, WithBot.coe_ne_bot⟩
    rw [hS] at hmem; exact Set.notMem_empty _ hmem
  change withBotSSup hP S = ⊥
  dsimp [withBotSSup]; exact dite_eq_right hne_false

/-- In `completeBooleanAlgebraWithBot hP`, whenever `S \ {⊥}` is nonempty, `sSup S` is the
coercion of the classical mereological sum of `{a : U | (a : WithBot U) ∈ S \ {⊥}}`. -/
theorem sSup_withBot_eq_coe {U : Type*} {P : U → U → Prop}
    (hP : IsClassicalMereology P) {S : Set (WithBot U)} (hS : (S \ {⊥}).Nonempty) :
    ∃ (z : U),
      @SupSet.sSup (WithBot U) (completeBooleanAlgebraWithBot hP).toSupSet S = (z : WithBot U) ∧
        IsPartSum P z {a : U | (a : WithBot U) ∈ S \ {⊥}} := by
  classical
  have hne : Set.Nonempty {a : U | (a : WithBot U) ∈ S} := by
    rcases hS with ⟨x, hxS, hxne⟩
    cases x using WithBot.recBotCoe with | bot => exact (hxne rfl).elim | coe a => exact ⟨a, hxS⟩
  have hset : {a : U | (a : WithBot U) ∈ S} = {a : U | (a : WithBot U) ∈ S \ {⊥}} :=
    Set.ext fun a ↦ ⟨fun ha ↦ ⟨ha, WithBot.coe_ne_bot⟩, fun ha ↦ ha.1⟩
  refine ⟨classicalSum hP hne, ?_, ?_⟩
  · change withBotSSup hP S = _; dsimp [withBotSSup]; rw [dite_eq_left hne]
  · rw [← hset]
    exact ((hasArbitraryNonemptySum_def P).1 hP.hasArbitraryNonemptySum _ hne).choose_spec

end ZeroExtension

/-! ### 4. Mutual inverse order isomorphisms and finite classification -/

section MutualInverseAndFinite

/-- For any strict partial order `P` on `U` (`IsStrictOrder U P`), removing `⊥` from `WithBot U`
is order-isomorphic to `U` equipped with `partialOrderOfSO P`. -/
@[expose] def zeroRemovedWithBotOrderIso {U : Type*} {P : U → U → Prop}
    (hP : IsStrictOrder U P) :
    @OrderIso (ZeroRemoved (WithBot U)) U
      (@Subtype.instLE (WithBot U) (@WithBot.instLE U (@partialOrderOfSO U P hP).toLE) _)
      (@partialOrderOfSO U P hP).toLE where
  toFun x := x.val.unbot x.property
  invFun a := ⟨(a : WithBot U), WithBot.coe_ne_bot⟩
  left_inv x := by rcases x with ⟨_ | a, hx⟩ <;> [exact (hx rfl).elim; rfl]
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, hx⟩; · exact (hx rfl).elim
    rcases y with ⟨_ | b, hy⟩; · exact (hy rfl).elim
    let _ : PartialOrder U := @partialOrderOfSO U P hP
    exact WithBot.coe_le_coe.symm

/-- `zeroRemovedWithBotOrderIso` preserves and reflects strict parthood. -/
theorem zeroRemovedPart_iff_part_zeroRemovedWithBotOrderIso {U : Type*} {P : U → U → Prop}
    (hP : IsStrictOrder U P) (x y : ZeroRemoved (WithBot U)) :
    @zeroRemovedPart (WithBot U) (@WithBot.instPartialOrder U (@partialOrderOfSO U P hP))
      WithBot.bot x y ↔
      P (zeroRemovedWithBotOrderIso hP x) (zeroRemovedWithBotOrderIso hP y) := by
  rcases x with ⟨_ | a, hx⟩; · exact (hx rfl).elim
  rcases y with ⟨_ | b, hy⟩; · exact (hy rfl).elim
  let _ : PartialOrder U := @partialOrderOfSO U P hP
  exact WithBot.coe_lt_coe

/-- Adjoining `⊥` to the nonzero elements `ZeroRemoved L` of a partial order `L` with bottom
recovers `L` up to order isomorphism. -/
@[expose] noncomputable def withBotZeroRemovedOrderIso (L : Type*) [PartialOrder L] [OrderBot L] :
    WithBot (ZeroRemoved L) ≃o L where
  toFun x := WithBot.recBotCoe ⊥ Subtype.val x
  invFun a := by classical exact if h : a = ⊥ then ⊥ else (⟨a, h⟩ : ZeroRemoved L)
  left_inv x := by
    classical cases x using WithBot.recBotCoe with | bot => simp | coe a => simp [a.property]
  right_inv a := by classical by_cases h : a = ⊥ <;> simp [h]
  map_rel_iff' {x y} := by
    cases x using WithBot.recBotCoe with
    | bot => simp
    | coe a => cases y using WithBot.recBotCoe with
      | bot => simp [a.property]
      | coe b => exact Subtype.coe_le_coe.trans WithBot.coe_le_coe.symm

private def zeroRemovedBotLECast {L : Type*} {b₁ b₂ : Bot L} {le₁ le₂ : LE L}
    (hb : b₁ = b₂) (hle : le₁ = le₂) :
    @OrderIso (@ZeroRemoved L b₁) (@ZeroRemoved L b₂)
      (@Subtype.instLE L le₁ _) (@Subtype.instLE L le₂ _) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ by subst hb; exact Iff.rfl
  map_rel_iff' := by subst hb; subst hle; intro _ _; exact Iff.rfl

private lemma zeroRemovedPart_cast_iff {L : Type*} {p₁ p₂ : PartialOrder L} {b₁ b₂ : Bot L}
    (hle : p₁.toLE = p₂.toLE) (hb : b₁ = b₂) (x y : @ZeroRemoved L b₁) :
    @zeroRemovedPart L p₁ b₁ x y ↔
      @zeroRemovedPart L p₂ b₂ ⟨x.val, hb ▸ x.property⟩ ⟨y.val, hb ▸ y.property⟩ := by
  have hp : p₁ = p₂ := PartialOrder.ext fun a b ↦
    (congrArg (fun le : LE L ↦ @LE.le L le a b) hle).to_iff
  subst hp; subst hb; exact Iff.rfl

private lemma zeroRemovedPart_withBot_equiv {U : Type*} {P : U → U → Prop}
    (hspo : IsStrictOrder U P) (p : PartialOrder (WithBot U)) (b : Bot (WithBot U))
    (hle : p.toLE = @WithBot.instLE U (@partialOrderOfSO U P hspo).toLE)
    (hb : b = (@WithBot.instOrderBot U (@partialOrderOfSO U P hspo).toLE).toBot) :
    ∃ e : U ≃ @ZeroRemoved (WithBot U) b,
      ∀ x y : U, P x y ↔ @zeroRemovedPart (WithBot U) p b (e x) (e y) := by
  let _ : PartialOrder U := @partialOrderOfSO U P hspo
  let e₀ := (zeroRemovedWithBotOrderIso hspo).symm.toEquiv
  refine ⟨e₀.trans (zeroRemovedBotLECast hb.symm hle.symm).toEquiv, fun x y ↦ ?_⟩
  exact (zeroRemovedPart_iff_part_zeroRemovedWithBotOrderIso hspo (e₀ x) (e₀ y)).symm.trans
    (zeroRemovedPart_cast_iff hle.symm hb.symm (e₀ x) (e₀ y))

/-- Every nonempty Grzegorczykian mereology `(U, P)` is order-isomorphic (preserving both strict
parthood and ingrediens) to `ZeroRemoved L` for a nontrivial `GeneralizedBooleanAlgebra L`. -/
theorem exists_orderIso_zeroRemoved_of_isGrzegorczykMereology {U : Type u} {P : U → U → Prop}
    [Nonempty U] (hP : IsGrzegorczykMereology P) :
    ∃ (L : Type u) (_ : GeneralizedBooleanAlgebra L) (_ : Nontrivial L)
      (e : U ≃ ZeroRemoved L), ∀ x y : U, P x y ↔ zeroRemovedPart (e x) (e y) :=
  let gba := generalizedBooleanAlgebraWithBot hP
  let ⟨e, he⟩ := zeroRemovedPart_withBot_equiv hP.isStrictOrder gba.toPartialOrder gba.toBot
    (generalizedBooleanAlgebraWithBot_toLE hP) (generalizedBooleanAlgebraWithBot_toBot hP)
  ⟨WithBot U, gba, nontrivial_withBot, e, he⟩

/-- Every nonempty Grzegorczykian mereology with unity `(U, P)` is order-isomorphic to
`ZeroRemoved L` for a nontrivial `BooleanAlgebra L`. -/
theorem exists_orderIso_zeroRemoved_of_isGrzegorczykMereologyWithUnity {U : Type u}
    {P : U → U → Prop} [Nonempty U] (hP : IsGrzegorczykMereologyWithUnity P) :
    ∃ (L : Type u) (_ : BooleanAlgebra L) (_ : Nontrivial L)
      (e : U ≃ ZeroRemoved L), ∀ x y : U, P x y ↔ zeroRemovedPart (e x) (e y) :=
  let ba := booleanAlgebraWithBot hP
  let ⟨e, he⟩ := zeroRemovedPart_withBot_equiv hP.isGrzegorczykMereology.isStrictOrder
    ba.toPartialOrder ba.toBot (booleanAlgebraWithBot_toLE hP) (booleanAlgebraWithBot_toBot hP)
  ⟨WithBot U, ba, nontrivial_withBot, e, he⟩

/-- **Tarski's representation theorem**: every nonempty classical mereological structure `(U, P)`
is order-isomorphic to `ZeroRemoved L` for a nontrivial `CompleteBooleanAlgebra L`. -/
theorem exists_orderIso_zeroRemoved_of_isClassicalMereology {U : Type u} {P : U → U → Prop}
    [Nonempty U] (hP : IsClassicalMereology P) :
    ∃ (L : Type u) (_ : CompleteBooleanAlgebra L) (_ : Nontrivial L)
      (e : U ≃ ZeroRemoved L), ∀ x y : U, P x y ↔ zeroRemovedPart (e x) (e y) :=
  let cba := completeBooleanAlgebraWithBot hP
  let ⟨e, he⟩ := zeroRemovedPart_withBot_equiv hP.isStrictOrder cba.toPartialOrder cba.toBot
    (completeBooleanAlgebraWithBot_toLE hP) (completeBooleanAlgebraWithBot_toBot hP)
  ⟨WithBot U, cba, nontrivial_withBot, e, he⟩

private def finsetMapOrderIso {α β : Type*} (e : α ≃ β) : Finset α ≃o Finset β where
  toFun s := s.map e.toEmbedding
  invFun t := t.map e.symm.toEmbedding
  left_inv s := by ext x; simp
  right_inv t := by ext y; simp
  map_rel_iff' := by simp

private lemma exists_orderIso_nonemptyFinset_of_booleanAlgebra (B : Type*) [BooleanAlgebra B]
    [Fintype B] (hcard2 : 2 ≤ Fintype.card B) :
    ∃ (n : ℕ) (_ : 1 ≤ n), Nonempty (ZeroRemoved B ≃o {s : Finset (Fin n) // s ≠ ∅}) := by
  classical
  have hwf : WellFoundedLT B := Finite.to_wellFoundedLT
  let _ : Fintype {a : B // _root_.IsAtom a} := Fintype.ofFinite _
  let e₁ : B ≃o Finset {a : B // _root_.IsAtom a} := @BooleanAlgebra.finsetAtomOrderIso B _ hwf
  let e₃ := e₁.trans (finsetMapOrderIso (Fintype.equivFin {a : B // _root_.IsAtom a}))
  have hcard : Fintype.card B = 2 ^ Fintype.card {a : B // _root_.IsAtom a} :=
    BooleanAlgebra.card_eq_two_pow_card_atoms B
  have hn : 1 ≤ Fintype.card {a : B // _root_.IsAtom a} := by
    have hge : 2 ≤ 2 ^ Fintype.card {a : B // _root_.IsAtom a} := hcard ▸ hcard2
    rcases hk : Fintype.card {a : B // _root_.IsAtom a} with _ | m
    · rw [hk] at hge; simp at hge
    · omega
  have he₃_bot : e₃ ⊥ = ∅ := e₃.map_bot
  exact ⟨_, hn, ⟨{
    toFun := fun x ↦ ⟨e₃ x.val, fun h ↦ x.property (e₃.injective (h.trans he₃_bot.symm))⟩
    invFun := fun s ↦ ⟨e₃.symm s.val, fun h ↦ s.property <| by
      have h' := congrArg e₃ h; rw [e₃.apply_symm_apply, he₃_bot] at h'; exact h'⟩
    left_inv := fun x ↦ Subtype.ext (e₃.symm_apply_apply x.val)
    right_inv := fun s ↦ Subtype.ext (e₃.apply_symm_apply s.val)
    map_rel_iff' := fun {x y} ↦ e₃.map_rel_iff }⟩⟩

/-- Every finite nonempty classical mereological structure is order-isomorphic to
`{s : Finset (Fin n) // s ≠ ∅}` for some `n ≥ 1`. -/
theorem exists_orderIso_nonemptyFinset_of_finite_isClassicalMereology
    {U : Type*} {P : U → U → Prop} [Nonempty U] [Finite U] (hP : IsClassicalMereology P) :
    ∃ (n : ℕ) (_ : 1 ≤ n),
      Nonempty (@OrderIso U {s : Finset (Fin n) // s ≠ ∅}
        (@partialOrderOfSO U P hP.isStrictOrder).toLE Subtype.instLE) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : PartialOrder U := @partialOrderOfSO U P hP.isStrictOrder
  let hwu := hP.isGrzegorczykMereologyWithUnity
  let ba : BooleanAlgebra (WithBot U) := booleanAlgebraWithBot hwu
  let instFin : Fintype (WithBot U) := inferInstanceAs (Fintype (Option U))
  have hcard_opt : @Fintype.card (WithBot U) instFin = Fintype.card U + 1 := Fintype.card_option
  have hcard2 : 2 ≤ @Fintype.card (WithBot U) instFin := by
    have := Fintype.card_pos (α := U); omega
  rcases @exists_orderIso_nonemptyFinset_of_booleanAlgebra (WithBot U) ba instFin hcard2 with
    ⟨n, hn, ⟨e₄⟩⟩
  let e_cast : @OrderIso (@ZeroRemoved (WithBot U) WithBot.bot)
      (@ZeroRemoved (WithBot U) ba.toBot)
      (@Subtype.instLE (WithBot U) (@WithBot.instLE U _) _)
      (@Subtype.instLE (WithBot U) ba.toPreorder.toLE _) :=
    zeroRemovedBotLECast (booleanAlgebraWithBot_toBot hwu).symm
      (booleanAlgebraWithBot_toLE hwu).symm
  let e_left := (zeroRemovedWithBotOrderIso hP.isStrictOrder).symm.trans e_cast
  exact ⟨n, hn, ⟨@OrderIso.trans U (@ZeroRemoved (WithBot U) ba.toBot)
    {s : Finset (Fin n) // s ≠ ∅} _ (@Subtype.instLE (WithBot U) ba.toPreorder.toLE _)
    Subtype.instLE e_left e₄⟩⟩

/-- Every finite nonempty classical mereological structure has cardinality `2 ^ n - 1` for some
`n ≥ 1`. -/
theorem card_eq_two_pow_sub_one_of_finite_isClassicalMereology
    {U : Type*} {P : U → U → Prop} [Nonempty U] [Fintype U] (hP : IsClassicalMereology P) :
    ∃ (n : ℕ) (_ : 1 ≤ n), Fintype.card U = 2 ^ n - 1 := by
  classical
  rcases exists_orderIso_nonemptyFinset_of_finite_isClassicalMereology hP with ⟨n, hn, ⟨e⟩⟩
  let eqv : Option {s : Finset (Fin n) // s ≠ ∅} ≃ Finset (Fin n) :=
    { toFun := fun o ↦ o.elim ∅ Subtype.val
      invFun := fun s ↦ if h : s = ∅ then none else some ⟨s, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some s => simp [s.property]
      right_inv := fun s ↦ by by_cases h : s = ∅ <;> simp [h] }
  have hcard_opt := Fintype.card_congr eqv
  rw [Fintype.card_option, Fintype.card_finset, Fintype.card_fin,
    ← Fintype.card_congr e.toEquiv] at hcard_opt
  exact ⟨n, hn, by omega⟩

end MutualInverseAndFinite

/-! ### 5. Non-first-order axiomatizability of classical mereology -/

section NonFirstOrderAxiomatizability

/-- `zeroRemovedPart` on `ZeroRemoved (TopologicalSpace.RegularCloseds ℝ)` is atomless: every
nonzero regular closed subset of `ℝ` strictly contains a nonempty regular closed subset. -/
theorem atomless_zeroRemovedPart_regularCloseds_real :
    ∀ x : ZeroRemoved (TopologicalSpace.RegularCloseds ℝ),
      ∃ y : ZeroRemoved (TopologicalSpace.RegularCloseds ℝ), zeroRemovedPart y x := by
  intro x
  have hx_ne : (x.val : Set ℝ).Nonempty := TopologicalSpace.RegularCloseds.coe_nonempty.2 x.property
  have hx_int_ne : (interior (x.val : Set ℝ)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hx_ne.ne_empty (by rw [← x.val.isRegularClosed, hemp, closure_empty])
  rcases hx_int_ne with ⟨p, hp⟩
  rcases mem_nhds_iff_exists_Ioo_subset.1 (isOpen_interior.mem_nhds hp) with
    ⟨a, b, ⟨hap, hpb⟩, hsub⟩
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let V : TopologicalSpace.RegularCloseds ℝ :=
    ⟨Set.Icc a m, TopologicalSpace.isRegularClosed_Icc ham⟩
  have hV_ne : V ≠ ⊥ := by
    rw [← TopologicalSpace.RegularCloseds.coe_nonempty]
    exact ⟨(a + m) / 2, ⟨by linarith, by linarith⟩⟩
  have hV_sub : (V : Set ℝ) ⊆ (x.val : Set ℝ) := by
    change Set.Icc a m ⊆ (x.val : Set ℝ); rw [← closure_Ioo ham.ne]
    exact closure_minimal
      ((Set.Ioo_subset_Ioo_right hmb.le).trans (hsub.trans interior_subset)) x.val.isClosed
  have hV_ne_x : V ≠ x.val := fun heq ↦ by
    have hmid : (m + b) / 2 ∈ (x.val : Set ℝ) := interior_subset (hsub ⟨by linarith, by linarith⟩)
    rw [← heq] at hmid; exact (not_le_of_gt (by linarith : m < (m + b) / 2)) hmid.2
  exact ⟨⟨V, hV_ne⟩, lt_of_le_of_ne hV_sub hV_ne_x⟩

/-- `ZeroRemoved (TopologicalSpace.RegularCloseds ℝ)` under strict inclusion is an atomless
classical mereological structure. -/
theorem isClassicalMereology_zeroRemoved_regularCloseds_real :
    IsClassicalMereology (zeroRemovedPart (L := TopologicalSpace.RegularCloseds ℝ)) :=
  isClassicalMereology_zeroRemovedPart

private noncomputable def disjointPairSeq {U : Type*} {P : U → U → Prop} [Nonempty U]
    (hP : IsClassicalMereology P) (hatomless : ∀ x : U, ∃ y : U, P y x) : ℕ → U × U
  | 0 =>
    have _ := hP.isStrictOrder
    let a₀ : U := (hatomless (Classical.arbitrary U)).choose
    (a₀, ((satisfiesWSP_def P).1 (hP.satisfiesSSP.satisfiesWSP inferInstance) _ a₀
      (hatomless (Classical.arbitrary U)).choose_spec).choose)
  | n + 1 =>
    have _ := hP.isStrictOrder
    let rₙ : U := (disjointPairSeq hP hatomless n).2
    let aₙ₁ : U := (hatomless rₙ).choose
    (aₙ₁, ((satisfiesWSP_def P).1 (hP.satisfiesSSP.satisfiesWSP inferInstance) rₙ aₙ₁
      (hatomless rₙ).choose_spec).choose)

private lemma disjointPairSeq_spec {U : Type*} {P : U → U → Prop} [Nonempty U]
    (hP : IsClassicalMereology P) (hatomless : ∀ x : U, ∃ y : U, P y x) :
    ∀ n : ℕ,
      (∀ k ≤ n, exterior P (disjointPairSeq hP hatomless k).1
        (disjointPairSeq hP hatomless n).2) ∧
      (∀ k < n, exterior P (disjointPairSeq hP hatomless k).1
        (disjointPairSeq hP hatomless n).1) := by
  have _ := hP.isStrictOrder
  intro n
  induction n with
  | zero =>
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    exact exterior_symm (((satisfiesWSP_def P).1 (hP.satisfiesSSP.satisfiesWSP inferInstance)
      _ _ (hatomless (Classical.arbitrary U)).choose_spec).choose_spec.2)
  | succ n ih =>
    let rₙ := (disjointPairSeq hP hatomless n).2
    have haₙ₁ : P (hatomless rₙ).choose rₙ := (hatomless rₙ).choose_spec
    have hwsp := (satisfiesWSP_def P).1 (hP.satisfiesSSP.satisfiesWSP inferInstance) rₙ _ haₙ₁
    refine ⟨fun k hk ↦ ?_, fun k hk ↦
      exterior_anti_right (ih.1 k (Nat.lt_succ_iff.1 hk)) (ingrediens_of_part haₙ₁)⟩
    rcases Nat.of_le_succ hk with hkn | rfl
    · exact exterior_anti_right (ih.1 k hkn) (ingrediens_of_part hwsp.choose_spec.1)
    · exact exterior_symm hwsp.choose_spec.2

/-- Any atomless classical mereological structure on `U` admits an injection from `Set ℕ` into `U`,
and hence satisfies `Cardinal.lift.{u} (2 ^ ℵ₀) ≤ #U`. -/
theorem cardinal_ge_two_pow_aleph0_of_atomless_isClassicalMereology
    {U : Type u} {P : U → U → Prop} [Nonempty U]
    (hP : IsClassicalMereology P) (hatomless : ∀ x : U, ∃ y : U, P y x) :
    Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ≤ Cardinal.mk U := by
  let a : ℕ → U := fun n ↦ (disjointPairSeq hP hatomless n).1
  have ha_pair : Pairwise (fun i j ↦ exterior P (a i) (a j)) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (disjointPairSeq_spec hP hatomless j).2 i hlt
    · exact exterior_symm ((disjointPairSeq_spec hP hatomless i).2 j hgt)
  let embSet : Set ℕ → {I : Set ℕ // I.Nonempty} :=
    fun S ↦ ⟨insert 0 (Nat.succ '' S), Set.insert_nonempty 0 _⟩
  have hemb_inj : Function.Injective embSet := fun S₁ S₂ h ↦ by
    ext n; simpa [embSet] using congrArg (fun x : {I : Set ℕ // I.Nonempty} ↦ n + 1 ∈ x.val) h
  let Φ : Set ℕ → U := fun S ↦ classicalSum hP ((embSet S).property.image a)
  have hΦ_inj : Function.Injective Φ := fun S₁ S₂ hEq ↦ by
    apply hemb_inj; ext k
    suffices hsub : ∀ A B : {I : Set ℕ // I.Nonempty},
        classicalSum hP (A.property.image a) = classicalSum hP (B.property.image a) →
            A.val ⊆ B.val from
      ⟨fun hk ↦ hsub (embSet S₁) (embSet S₂) hEq hk,
       fun hk ↦ hsub (embSet S₂) (embSet S₁) hEq.symm hk⟩
    intro A B hAB k hkA
    have hsumA := ((hasArbitraryNonemptySum_def P).1 hP.hasArbitraryNonemptySum
      (a '' A.val) (A.property.image a)).choose_spec
    have hsumB := ((hasArbitraryNonemptySum_def P).1 hP.hasArbitraryNonemptySum
      (a '' B.val) (B.property.image a)).choose_spec
    rw [isPartSum_def] at hsumA hsumB
    have hka : ingrediens P (a k) (classicalSum hP (A.property.image a)) :=
      hsumA.1 (a k) ⟨k, hkA, rfl⟩
    rw [hAB] at hka
    rcases hsumB.2 (a k) hka with ⟨y, ⟨m, hmB, rfl⟩, hov⟩
    by_cases hkm : k = m
    · exact hkm ▸ hmB
    · exact ((not_overlaps_iff_exterior P (a k) (a m)).2 (ha_pair hkm) (overlaps_symm hov)).elim
  have hle := Cardinal.mk_le_of_injective (hΦ_inj.comp Equiv.ulift.injective)
  rw [Cardinal.mk_uLift, Cardinal.mk_set, Cardinal.mk_nat] at hle; exact hle

/-- Classical (Leśniewskian) mereology is not axiomatizable by any first-order theory in
`FirstOrder.Language.strictOrder`. -/
theorem not_firstOrderAxiomatizable_isClassicalMereology :
    ¬ ∃ T : FirstOrder.Language.strictOrder.Theory,
      ∀ (M : Type u) [Nonempty M] [FirstOrder.Language.strictOrder.Structure M],
        M ⊨ T ↔ IsClassicalMereology
          (fun x y : M ↦
            @FirstOrder.Language.Structure.RelMap FirstOrder.Language.strictOrder M _
              2 FirstOrder.Language.ltSymb ![x, y]) := by
  open FirstOrder FirstOrder.Language in
  rintro ⟨T, hT⟩
  let M₀ : Type u := ULift.{u} (ZeroRemoved (TopologicalSpace.RegularCloseds ℝ))
  let _ : Nonempty M₀ := ⟨⟨⟨⊤, top_ne_bot⟩⟩⟩
  let _ : LT M₀ := ⟨fun x y ↦ zeroRemovedPart x.down y.down⟩
  let _ : Language.strictOrder.Structure M₀ := Language.strictOrderStructure M₀
  have hM₀_cm : IsClassicalMereology
      (fun x y : M₀ ↦ @Structure.RelMap Language.strictOrder M₀ _ 2 ltSymb ![x, y]) :=
    isClassicalMereology_of_equiv Equiv.ulift (fun _ _ ↦ Iff.rfl)
      isClassicalMereology_zeroRemoved_regularCloseds_real
  have hM₀_T : M₀ ⊨ T := (hT M₀).2 hM₀_cm
  have hM₀_atomless : ∀ x : M₀, ∃ y : M₀,
      @Structure.RelMap Language.strictOrder M₀ _ 2 ltSymb ![y, x] := fun x ↦
    let ⟨y, hy⟩ := atomless_zeroRemovedPart_regularCloseds_real x.down; ⟨⟨y⟩, hy⟩
  have hM₀_card : Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ≤ Cardinal.mk M₀ :=
    cardinal_ge_two_pow_aleph0_of_atomless_isClassicalMereology hM₀_cm hM₀_atomless
  have hlang_card :
      Cardinal.lift.{0} Language.strictOrder.card ≤ Cardinal.lift.{0} Cardinal.aleph0.{0} := by
    rw [Language.strictOrder.card_eq_one, Cardinal.lift_one, Cardinal.lift_id]
    exact Cardinal.one_le_aleph0
  have hle_card :
      Cardinal.lift.{u} Cardinal.aleph0.{0} ≤ Cardinal.lift.{0} (Cardinal.mk M₀) := by
    rw [Cardinal.lift_id'.{0, u}]
    exact (Cardinal.lift_le.2 (Cardinal.cantor Cardinal.aleph0).le).trans hM₀_card
  rcases Language.exists_elementarySubstructure_card_eq (L := Language.strictOrder)
    (∅ : Set M₀) Cardinal.aleph0.{0} le_rfl (by simp) hlang_card hle_card with ⟨S, _, hScard⟩
  rw [Cardinal.lift_id'.{0, u}] at hScard
  have hS_ne : Nonempty S := Cardinal.mk_ne_zero_iff.1 (by rw [hScard]; simp)
  have hS_T : S ⊨ T := (S.theory_model_iff T).2 hM₀_T
  have hS_cm : IsClassicalMereology
      (fun x y : S ↦ @Structure.RelMap Language.strictOrder S _ 2 ltSymb ![x, y]) :=
    (hT S).1 hS_T
  have hM₀_o6 : M₀ ⊨ Language.axiomO6 Language.strictOrder :=
    (Language.realize_axiomO6_iff (L := Language.strictOrder) (M := M₀)).2 ⟨hM₀_atomless⟩
  have hS_o6 : S ⊨ Language.axiomO6 Language.strictOrder :=
    (S.realize_sentence (Language.axiomO6 Language.strictOrder)).2 hM₀_o6
  let _ : LT S := Language.ltOfStructure Language.strictOrder S
  let _ : Language.strictOrder.StrictOrderedStructure S :=
    Language.strictOrderedStructure_ltOfStructure Language.strictOrder S
  have hS_nom : NoMinOrder S :=
    (Language.realize_axiomO6_iff (L := Language.strictOrder) (M := S)).1 hS_o6
  have hS_atomless : ∀ x : S,
      ∃ y : S, @Structure.RelMap Language.strictOrder S _ 2 ltSymb ![y, x] :=
    fun x ↦ hS_nom.exists_lt x
  have hS_ge : Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ≤ Cardinal.mk S :=
    cardinal_ge_two_pow_aleph0_of_atomless_isClassicalMereology hS_cm hS_atomless
  rw [hScard, Cardinal.lift_le] at hS_ge
  exact not_le_of_gt (Cardinal.cantor Cardinal.aleph0) hS_ge

end NonFirstOrderAxiomatizability

end PaperLib.Mereology
