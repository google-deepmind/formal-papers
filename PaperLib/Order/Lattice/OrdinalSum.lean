module

public import PaperLib.Order.Lattice.GluedOrdinalSum
public import PaperLib.Order.Lattice.ZeroOneCongruence

/-!
# Glued Ordinal Sums of Lattices, Filters, Ideals, and Lattice Congruences

This module equips the glued ordinal sum $L \oplus M$ (`OrdinalSum L M`) of a lattice `L` with a
top element and a lattice `M` with a bottom element with its canonical lattice, distributive
lattice, and linear order structures, and establishes explicit decompositions and cardinal formulas
for its order filters, order ideals, and lattice congruences, culminating in the canonical order
isomorphism $\mathrm{Con}(L) \times \mathrm{Con}(M) \simeq_o \mathrm{Con}(L \oplus M)$
(`OrdinalSum.conOrderIso`). It also re-exports `PaperLib.Order.Lattice.GluedOrdinalSum` and
`PaperLib.Order.Lattice.ZeroOneCongruence`.

## Main declarations

- `OrdinalSum.preSup`, `OrdinalSum.preInf`, `OrdinalSum.instLattice`,
  `OrdinalSum.instDistribLattice`, `OrdinalSum.le_total`, `OrdinalSum.instLinearOrder`: join and
  meet operations, lattice structure, distributivity, and linear order preservation on
  `OrdinalSum L M`.
- `OrdinalSum.liftPFilterLeft`, `OrdinalSum.liftPFilterRight`, `OrdinalSum.restrictPFilterLeft`,
  `OrdinalSum.restrictPFilterRight`, `OrdinalSum.pfilterEquiv`, `OrdinalSum.pfilterSumUnitEquiv`,
  `OrdinalSum.idealSumUnitEquiv`: lifting and restriction of order filters and canonical disjoint
  sum decompositions for `Order.PFilter (OrdinalSum L M)` and `Order.Ideal (OrdinalSum L M)`.
- `OrdinalSum.conSum`, `OrdinalSum.restrictConLeft`, `OrdinalSum.restrictConRight`,
  `OrdinalSum.conOrderIso`: glued sum and summand restrictions of lattice congruences, and the
  canonical order isomorphism $\mathrm{Con}(L) \times \mathrm{Con}(M) \simeq_o
  \mathrm{Con}(L \oplus M)$.
- `Cardinal.mk_pfilter_ordinalSum_add_one`, `Cardinal.mk_ideal_ordinalSum_add_one`,
  `Cardinal.mk_latticeCon_ordinalSum`, `Cardinal.mk_latticeCon_ordinalSum_bool_bool`,
  `OrdinalSum.exists_nontrivial_latticeCon_card_four`: cardinal identities for filters, ideals,
  and lattice congruences of `OrdinalSum L M`, together with concrete nontrivial witnesses on
  `OrdinalSum Bool Bool`.

## References

* K. Adaricheva, A. Mata, S. Silberger, A. Zamojska-Dzienio, *Conjecture on Maximal Sublattices
  of Finite Semidistributive Lattices and Beyond*, arXiv:2507.22682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section OrdinalSumLattice

open Set Order OrderDual Cardinal

namespace OrdinalSum

variable {L M : Type*} [Lattice L] [Lattice M]

/-- Join operation on `L ⊕ M` prior to quotienting. -/
def preSup : L ⊕ M → L ⊕ M → L ⊕ M
  | Sum.inl a, Sum.inl b => Sum.inl (a ⊔ b)
  | Sum.inr c, Sum.inr d => Sum.inr (c ⊔ d)
  | Sum.inl _, Sum.inr d => Sum.inr d
  | Sum.inr c, Sum.inl _ => Sum.inr c

/-- `OrdinalSum.preSup` on two elements of `L` computes their join in `L`. -/
@[simp, grind =]
lemma preSup_inl_inl (a b : L) : preSup (Sum.inl a : L ⊕ M) (Sum.inl b) = Sum.inl (a ⊔ b) := rfl

/-- `OrdinalSum.preSup` on two elements of `M` computes their join in `M`. -/
@[simp, grind =]
lemma preSup_inr_inr (c d : M) : preSup (Sum.inr c : L ⊕ M) (Sum.inr d) = Sum.inr (c ⊔ d) := rfl

/-- `OrdinalSum.preSup` of an element of `L` with an element of `M` returns the `M` element. -/
@[simp, grind =]
lemma preSup_inl_inr (a : L) (d : M) : preSup (Sum.inl a : L ⊕ M) (Sum.inr d) = Sum.inr d := rfl

/-- `OrdinalSum.preSup` of an element of `M` with an element of `L` returns the `M` element. -/
@[simp, grind =]
lemma preSup_inr_inl (c : M) (b : L) : preSup (Sum.inr c : L ⊕ M) (Sum.inl b) = Sum.inr c := rfl

/-- Meet operation on `L ⊕ M` prior to quotienting. -/
def preInf : L ⊕ M → L ⊕ M → L ⊕ M
  | Sum.inl a, Sum.inl b => Sum.inl (a ⊓ b)
  | Sum.inr c, Sum.inr d => Sum.inr (c ⊓ d)
  | Sum.inl a, Sum.inr _ => Sum.inl a
  | Sum.inr _, Sum.inl b => Sum.inl b

/-- `OrdinalSum.preInf` on two elements of `L` computes their meet in `L`. -/
@[simp, grind =]
lemma preInf_inl_inl (a b : L) : preInf (Sum.inl a : L ⊕ M) (Sum.inl b) = Sum.inl (a ⊓ b) := rfl

/-- `OrdinalSum.preInf` on two elements of `M` computes their meet in `M`. -/
@[simp, grind =]
lemma preInf_inr_inr (c d : M) : preInf (Sum.inr c : L ⊕ M) (Sum.inr d) = Sum.inr (c ⊓ d) := rfl

/-- `OrdinalSum.preInf` of an element of `L` with an element of `M` returns the `L` element. -/
@[simp, grind =]
lemma preInf_inl_inr (a : L) (d : M) : preInf (Sum.inl a : L ⊕ M) (Sum.inr d) = Sum.inl a := rfl

/-- `OrdinalSum.preInf` of an element of `M` with an element of `L` returns the `L` element. -/
@[simp, grind =]
lemma preInf_inr_inl (c : M) (b : L) : preInf (Sum.inr c : L ⊕ M) (Sum.inl b) = Sum.inl b := rfl

variable [OrderTop L] [OrderBot M]

/-- Least-upper-bound characterization of `OrdinalSum.preSup` with respect to `OrdinalSum.PreLe`. -/
lemma preSup_le_iff (x y z : L ⊕ M) : PreLe (preSup x y) z ↔ PreLe x z ∧ PreLe y z := by
  rcases x with a | c <;> rcases y with b | d <;> rcases z with e | f
  exacts [sup_le_iff, iff_of_true trivial ⟨trivial, trivial⟩,
    ⟨fun h ↦ ⟨h.2 ▸ le_top, h⟩, fun h ↦ h.2⟩, ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩,
    ⟨fun h ↦ ⟨h, h.2 ▸ le_top⟩, fun h ↦ h.1⟩, ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩,
    by simp only [preSup_inr_inr, preLe_inr_inl, sup_eq_bot_iff]; tauto, sup_le_iff]

/-- Greatest-lower-bound characterization of `OrdinalSum.preInf` with respect to
`OrdinalSum.PreLe`. -/
lemma le_preInf_iff (x y z : L ⊕ M) : PreLe z (preInf x y) ↔ PreLe z x ∧ PreLe z y := by
  rcases x with a | c <;> rcases y with b | d <;> rcases z with e | f
  exacts [le_inf_iff, by simp only [preInf_inl_inl, preLe_inr_inl, inf_eq_top_iff]; tauto,
    ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩, ⟨fun h ↦ ⟨h, h.1 ▸ bot_le⟩, fun h ↦ h.1⟩,
    ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩, ⟨fun h ↦ ⟨h.1 ▸ bot_le, h⟩, fun h ↦ h.2⟩,
    iff_of_true trivial ⟨trivial, trivial⟩, le_inf_iff]

/-- `OrdinalSum.preSup` respects `OrdinalSum.GlueRel`. -/
lemma preSup_respects_glueRel {x₁ x₂ y₁ y₂ : L ⊕ M}
    (hx : GlueRel x₁ x₂) (hy : GlueRel y₁ y₂) : GlueRel (preSup x₁ y₁) (preSup x₂ y₂) := by
  rw [glueRel_iff_preLe_and_preLe] at hx hy ⊢
  refine ⟨(preSup_le_iff _ _ _).mpr ⟨?_, ?_⟩, (preSup_le_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  exacts [preLe_trans hx.1 ((preSup_le_iff _ _ _).mp (preLe_refl _)).1,
    preLe_trans hy.1 ((preSup_le_iff _ _ _).mp (preLe_refl _)).2,
    preLe_trans hx.2 ((preSup_le_iff _ _ _).mp (preLe_refl _)).1,
    preLe_trans hy.2 ((preSup_le_iff _ _ _).mp (preLe_refl _)).2]

/-- `OrdinalSum.preInf` respects `OrdinalSum.GlueRel`. -/
lemma preInf_respects_glueRel {x₁ x₂ y₁ y₂ : L ⊕ M}
    (hx : GlueRel x₁ x₂) (hy : GlueRel y₁ y₂) : GlueRel (preInf x₁ y₁) (preInf x₂ y₂) := by
  rw [glueRel_iff_preLe_and_preLe] at hx hy ⊢
  refine ⟨(le_preInf_iff _ _ _).mpr ⟨?_, ?_⟩, (le_preInf_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  exacts [preLe_trans ((le_preInf_iff _ _ _).mp (preLe_refl _)).1 hx.1,
    preLe_trans ((le_preInf_iff _ _ _).mp (preLe_refl _)).2 hy.1,
    preLe_trans ((le_preInf_iff _ _ _).mp (preLe_refl _)).1 hx.2,
    preLe_trans ((le_preInf_iff _ _ _).mp (preLe_refl _)).2 hy.2]

/-- Lattice structure on `OrdinalSum L M`. -/
instance instLattice : Lattice (OrdinalSum L M) where
  sup := Quotient.map₂ preSup fun _ _ hx _ _ hy ↦ preSup_respects_glueRel hx hy
  le_sup_left x y := Quotient.inductionOn₂ x y fun a b ↦
    ((preSup_le_iff a b (preSup a b)).mp (preLe_refl _)).1
  le_sup_right x y := Quotient.inductionOn₂ x y fun a b ↦
    ((preSup_le_iff a b (preSup a b)).mp (preLe_refl _)).2
  sup_le x y z := Quotient.inductionOn₃ x y z fun a b c h₁ h₂ ↦ (preSup_le_iff a b c).mpr ⟨h₁, h₂⟩
  inf := Quotient.map₂ preInf fun _ _ hx _ _ hy ↦ preInf_respects_glueRel hx hy
  inf_le_left x y := Quotient.inductionOn₂ x y fun a b ↦
    ((le_preInf_iff a b (preInf a b)).mp (preLe_refl _)).1
  inf_le_right x y := Quotient.inductionOn₂ x y fun a b ↦
    ((le_preInf_iff a b (preInf a b)).mp (preLe_refl _)).2
  le_inf x y z := Quotient.inductionOn₃ x y z fun c a b h₁ h₂ ↦ (le_preInf_iff a b c).mpr ⟨h₁, h₂⟩

/-- Join of two lower-summand elements in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inl_sup_inl (a₁ a₂ : L) : (inl a₁ ⊔ inl a₂ : OrdinalSum L M) = inl (a₁ ⊔ a₂) := rfl

/-- Join of two upper-summand elements in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inr_sup_inr (b₁ b₂ : M) : (inr b₁ ⊔ inr b₂ : OrdinalSum L M) = inr (b₁ ⊔ b₂) := rfl

/-- Join of a lower-summand element with an upper-summand element in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inl_sup_inr (a : L) (b : M) : (inl a ⊔ inr b : OrdinalSum L M) = inr b := rfl

/-- Join of an upper-summand element with a lower-summand element in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inr_sup_inl (b : M) (a : L) : (inr b ⊔ inl a : OrdinalSum L M) = inr b := rfl

/-- Meet of two lower-summand elements in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inl_inf_inl (a₁ a₂ : L) : (inl a₁ ⊓ inl a₂ : OrdinalSum L M) = inl (a₁ ⊓ a₂) := rfl

/-- Meet of two upper-summand elements in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inr_inf_inr (b₁ b₂ : M) : (inr b₁ ⊓ inr b₂ : OrdinalSum L M) = inr (b₁ ⊓ b₂) := rfl

/-- Meet of a lower-summand element with an upper-summand element in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inl_inf_inr (a : L) (b : M) : (inl a ⊓ inr b : OrdinalSum L M) = inl a := rfl

/-- Meet of an upper-summand element with a lower-summand element in `OrdinalSum L M`. -/
@[simp, grind =]
lemma inr_inf_inl (b : M) (a : L) : (inr b ⊓ inl a : OrdinalSum L M) = inl a := rfl

/-- Distributive lattice structure on `OrdinalSum α β` when both `α` and `β` are distributive
lattices. -/
instance instDistribLattice {α β : Type*} [DistribLattice α] [OrderTop α]
    [DistribLattice β] [OrderBot β] : DistribLattice (OrdinalSum α β) where
  le_sup_inf x y z := by
    rcases eq_inl_or_eq_inr x with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases eq_inl_or_eq_inr y with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ <;>
      rcases eq_inl_or_eq_inr z with ⟨a₃, rfl⟩ | ⟨b₃, rfl⟩ <;> simp [le_sup_inf]

/-- Total order property on `OrdinalSum α β` when both `α` and `β` are linearly ordered. -/
theorem le_total {α β : Type*} [LinearOrder α] [OrderTop α] [LinearOrder β] [OrderBot β]
    (x y : OrdinalSum α β) : x ≤ y ∨ y ≤ x := by
  rcases eq_inl_or_eq_inr x with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases eq_inl_or_eq_inr y with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
  exacts [(Std.Total.total a₁ a₂).imp inl_le_inl.mpr inl_le_inl.mpr,
    Or.inl (inl_le_inr a₁ b₂), Or.inr (inl_le_inr a₂ b₁),
    (Std.Total.total b₁ b₂).imp inr_le_inr.mpr inr_le_inr.mpr]

/-- Linear order structure on `OrdinalSum α β` when both `α` and `β` are linearly ordered. -/
noncomputable instance instLinearOrder {α β : Type*} [LinearOrder α] [OrderTop α]
    [LinearOrder β] [OrderBot β] : LinearOrder (OrdinalSum α β) where
  __ := instLattice
  le_total := le_total
  toDecidableLE := Classical.decRel _
  min a b := a ⊓ b
  max a b := a ⊔ b
  min_def a b := by
    split_ifs with h
    exacts [inf_eq_left.mpr h, inf_eq_right.mpr ((le_total a b).resolve_left h)]
  max_def a b := by
    split_ifs with h
    exacts [sup_eq_right.mpr h, sup_eq_left.mpr ((le_total a b).resolve_left h)]

/-- Lifting a filter `F : Order.PFilter L` to `(inl '' F) ∪ (inr '' univ)` in `OrdinalSum L M`. -/
def liftPFilterLeft (F : Order.PFilter L) : Order.PFilter (OrdinalSum L M) where
  dual :=
    { carrier := {z : (OrdinalSum L M)ᵒᵈ | ∀ a : L, ofDual z = inl a → a ∈ F}
      lower' := by
        intro z w hzw hz a hw
        have hzw' : ofDual z ≤ ofDual w := hzw
        rw [hw] at hzw'
        rcases eq_inl_or_eq_inr (ofDual z) with ⟨a₀, hz₀⟩ | ⟨b₀, hz₀⟩
        · rw [hz₀, inl_le_inl] at hzw'
          exact F.mem_of_le hzw' (hz a₀ hz₀)
        · rw [hz₀, inr_le_inl_iff] at hzw'
          obtain ⟨x₀, hx₀⟩ := F.nonempty
          exact hzw'.2 ▸ F.mem_of_le le_top hx₀
      nonempty' := let ⟨x₀, hx₀⟩ := F.nonempty; ⟨toDual (inl x₀), fun _ ha ↦ inl_injective ha ▸ hx₀⟩
      directed' := by
        intro z hz w hw
        refine ⟨z ⊔ w, fun c hc ↦ ?_, le_sup_left, le_sup_right⟩
        rw [ofDual_sup] at hc
        rcases eq_inl_or_eq_inr (ofDual z) with ⟨a₁, hz₁⟩ | ⟨b₁, hz₁⟩ <;>
          rcases eq_inl_or_eq_inr (ofDual w) with ⟨a₂, hw₂⟩ | ⟨b₂, hw₂⟩
        · rw [hz₁, hw₂, inl_inf_inl, inl_inj] at hc
          exact hc ▸ F.inf_mem (hz a₁ hz₁) (hw a₂ hw₂)
        · rw [hz₁, hw₂, inl_inf_inr] at hc; exact hz c (hz₁.trans hc)
        · rw [hz₁, hw₂, inr_inf_inl] at hc; exact hw c (hw₂.trans hc)
        · rw [hz₁, hw₂, inr_inf_inr, inr_eq_inl_iff] at hc
          obtain ⟨x₀, hx₀⟩ := F.nonempty
          exact hc.2 ▸ F.mem_of_le le_top hx₀ }

/-- Membership of `inl a` in `OrdinalSum.liftPFilterLeft F` is equivalent to `a ∈ F`. -/
@[simp, grind =]
lemma inl_mem_liftPFilterLeft_iff (F : Order.PFilter L) (a : L) :
    (inl a : OrdinalSum L M) ∈ liftPFilterLeft F ↔ a ∈ F :=
  ⟨fun h ↦ h a rfl, fun ha _ h ↦ inl_injective h ▸ ha⟩

/-- Every upper-summand element `inr b` belongs to `OrdinalSum.liftPFilterLeft F`. -/
@[simp]
lemma inr_mem_liftPFilterLeft (F : Order.PFilter L) (b : M) :
    (inr b : OrdinalSum L M) ∈ liftPFilterLeft F := by
  intro a h
  obtain ⟨x₀, hx₀⟩ := F.nonempty
  exact (inr_eq_inl_iff.mp h).2 ▸ F.mem_of_le le_top hx₀

/-- Lifting a filter `G : Order.PFilter M` to `inr '' G` in `OrdinalSum L M`. -/
def liftPFilterRight (G : Order.PFilter M) : Order.PFilter (OrdinalSum L M) where
  dual :=
    { carrier := {z : (OrdinalSum L M)ᵒᵈ | ∃ b ∈ G, ofDual z = inr b}
      lower' := by
        intro z w hzw ⟨b, hb, hz⟩
        have hzw' : ofDual z ≤ ofDual w := hzw
        rw [hz] at hzw'
        rcases eq_inl_or_eq_inr (ofDual w) with ⟨a', hw⟩ | ⟨b', hw⟩
        · rw [hw, inr_le_inl_iff] at hzw'
          exact ⟨⊥, hzw'.1 ▸ hb, by rw [hw, hzw'.2, inl_top_eq_inr_bot]⟩
        · rw [hw, inr_le_inr] at hzw'
          exact ⟨b', G.mem_of_le hzw' hb, hw⟩
      nonempty' := let ⟨b₀, hb₀⟩ := G.nonempty; ⟨toDual (inr b₀), ⟨b₀, hb₀, rfl⟩⟩
      directed' := by
        intro z ⟨b₁, hb₁, hz⟩ w ⟨b₂, hb₂, hw⟩
        refine ⟨z ⊔ w, ?_, le_sup_left, le_sup_right⟩
        rw [mem_ofPred_eq, ofDual_sup, hz, hw, inr_inf_inr]
        exact ⟨b₁ ⊓ b₂, G.inf_mem hb₁ hb₂, rfl⟩ }

/-- Membership of `inr b` in `OrdinalSum.liftPFilterRight G` is equivalent to `b ∈ G`. -/
@[simp, grind =]
lemma inr_mem_liftPFilterRight_iff (G : Order.PFilter M) (b : M) :
    (inr b : OrdinalSum L M) ∈ liftPFilterRight G ↔ b ∈ G :=
  ⟨fun ⟨_, hb', heq⟩ ↦ inr_injective heq ▸ hb', fun hb ↦ ⟨b, hb, rfl⟩⟩

/-- Membership of `inl a` in `OrdinalSum.liftPFilterRight G` holds iff `a = ⊤` and `⊥ ∈ G`. -/
@[simp, grind =]
lemma inl_mem_liftPFilterRight_iff (G : Order.PFilter M) (a : L) :
    (inl a : OrdinalSum L M) ∈ liftPFilterRight G ↔ a = ⊤ ∧ (⊥ : M) ∈ G :=
  ⟨fun ⟨_, hb, heq⟩ ↦ let ⟨ha, hbot⟩ := inl_eq_inr_iff.mp heq; ⟨ha, hbot ▸ hb⟩,
    fun ⟨ha, hbot⟩ ↦ ⟨⊥, hbot, ha ▸ inl_top_eq_inr_bot⟩⟩

/-- Restricting a filter `H : Order.PFilter (OrdinalSum L M)` along `OrdinalSum.inr` to `M`. -/
def restrictPFilterRight (H : Order.PFilter (OrdinalSum L M)) : Order.PFilter M where
  dual :=
    { carrier := {b : Mᵒᵈ | (inr (ofDual b) : OrdinalSum L M) ∈ H}
      lower' := fun {_ _} hb h₁ ↦ H.mem_of_le (inr_le_inr.mpr hb) h₁
      nonempty' := by
        obtain ⟨z₀, hz₀⟩ := H.nonempty
        rcases eq_inl_or_eq_inr z₀ with ⟨a, rfl⟩ | ⟨b, rfl⟩
        exacts [⟨toDual ⊥, H.mem_of_le (inl_le_inr a ⊥) hz₀⟩, ⟨toDual b, hz₀⟩]
      directed' := fun b₁ hb₁ b₂ hb₂ ↦
        ⟨b₁ ⊔ b₂, by rw [mem_ofPred_eq, ofDual_sup, ← inr_inf_inr]; exact H.inf_mem hb₁ hb₂,
          le_sup_left, le_sup_right⟩ }

/-- Membership of `b` in `OrdinalSum.restrictPFilterRight H` is equivalent to `inr b ∈ H`. -/
@[simp, grind =]
lemma mem_restrictPFilterRight_iff (H : Order.PFilter (OrdinalSum L M)) (b : M) :
    b ∈ restrictPFilterRight H ↔ (inr b : OrdinalSum L M) ∈ H := Iff.rfl

/-- If `inr ⊥ ∈ H`, then `H` restricts along `OrdinalSum.inl` to a filter on `L`. -/
def restrictPFilterLeft (H : Order.PFilter (OrdinalSum L M))
    (hbot : (inr ⊥ : OrdinalSum L M) ∈ H) : Order.PFilter L where
  dual :=
    { carrier := {a : Lᵒᵈ | (inl (ofDual a) : OrdinalSum L M) ∈ H}
      lower' := fun {_ _} ha h₁ ↦ H.mem_of_le (inl_le_inl.mpr ha) h₁
      nonempty' := ⟨toDual ⊤, by rw [mem_ofPred_eq, ofDual_toDual, inl_top_eq_inr_bot]; exact hbot⟩
      directed' := fun a₁ ha₁ a₂ ha₂ ↦
        ⟨a₁ ⊔ a₂, by rw [mem_ofPred_eq, ofDual_sup, ← inl_inf_inl]; exact H.inf_mem ha₁ ha₂,
          le_sup_left, le_sup_right⟩ }

/-- Membership of `a` in `OrdinalSum.restrictPFilterLeft H hbot` is equivalent to `inl a ∈ H`. -/
@[simp, grind =]
lemma mem_restrictPFilterLeft_iff (H : Order.PFilter (OrdinalSum L M))
    (hbot : (inr ⊥ : OrdinalSum L M) ∈ H) (a : L) :
    a ∈ restrictPFilterLeft H hbot ↔ (inl a : OrdinalSum L M) ∈ H := Iff.rfl

/-- Restricting `OrdinalSum.liftPFilterLeft F` to `L` recovers `F`. -/
@[simp, grind =]
lemma restrictPFilterLeft_liftPFilterLeft (F : Order.PFilter L)
    (hbot : (inr ⊥ : OrdinalSum L M) ∈ liftPFilterLeft F) :
    restrictPFilterLeft (liftPFilterLeft F) hbot = F :=
  SetLike.ext fun a ↦ inl_mem_liftPFilterLeft_iff F a

/-- Restricting `OrdinalSum.liftPFilterRight G` to `M` recovers `G`. -/
@[simp, grind =]
lemma restrictPFilterRight_liftPFilterRight (G : Order.PFilter M) :
    restrictPFilterRight (liftPFilterRight (L := L) G) = G :=
  SetLike.ext fun b ↦ inr_mem_liftPFilterRight_iff (L := L) G b

/-- If `inr ⊥ ∈ H`, lifting the left restriction of `H` recovers `H`. -/
theorem liftPFilterLeft_restrictPFilterLeft (H : Order.PFilter (OrdinalSum L M))
    (hbot : (inr ⊥ : OrdinalSum L M) ∈ H) :
    liftPFilterLeft (restrictPFilterLeft H hbot) = H := by
  refine SetLike.ext fun z ↦ ?_
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact inl_mem_liftPFilterLeft_iff (restrictPFilterLeft H hbot) a
  · exact iff_of_true (inr_mem_liftPFilterLeft _ b) (H.mem_of_le (inr_le_inr.mpr bot_le) hbot)

/-- If `inr ⊥ ∉ H`, lifting the right restriction of `H` recovers `H`. -/
theorem liftPFilterRight_restrictPFilterRight (H : Order.PFilter (OrdinalSum L M))
    (hbot : (inr ⊥ : OrdinalSum L M) ∉ H) :
    liftPFilterRight (restrictPFilterRight H) = H := by
  refine SetLike.ext fun z ↦ ?_
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [inl_mem_liftPFilterRight_iff, mem_restrictPFilterRight_iff]
    exact iff_of_false (fun h ↦ hbot h.2) (fun ha ↦ hbot (H.mem_of_le (inl_le_inr a ⊥) ha))
  · exact inr_mem_liftPFilterRight_iff (restrictPFilterRight H) b

variable (L M) in
/-- Canonical bijection between `Order.PFilter L ⊕ {G : Order.PFilter M // G ≠ ⊤}` and
`Order.PFilter (OrdinalSum L M)`. -/
noncomputable def pfilterEquiv :
    Order.PFilter L ⊕ {G : Order.PFilter M // G ≠ ⊤} ≃ Order.PFilter (OrdinalSum L M) where
  toFun | Sum.inl F => liftPFilterLeft F | Sum.inr G => liftPFilterRight G.val
  invFun H :=
    @dite _ ((inr ⊥ : OrdinalSum L M) ∈ H) (Classical.propDecidable _)
      (fun h ↦ Sum.inl (restrictPFilterLeft H h))
      (fun h ↦ Sum.inr ⟨restrictPFilterRight H, by
        rw [← Order.PFilter.isProper_iff_ne_top, Order.PFilter.isProper_iff_bot_notMem,
          mem_restrictPFilterRight_iff]
        exact h⟩)
  left_inv x := by
    classical
    rcases x with F | ⟨G, hG⟩
    · have h : (inr ⊥ : OrdinalSum L M) ∈ liftPFilterLeft F := inr_mem_liftPFilterLeft F ⊥
      simp only [h, ↓reduceDIte, restrictPFilterLeft_liftPFilterLeft]
    · have hbotG : (⊥ : M) ∉ G := by
        rwa [← Order.PFilter.isProper_iff_bot_notMem, Order.PFilter.isProper_iff_ne_top]
      have h : (inr ⊥ : OrdinalSum L M) ∉ liftPFilterRight G :=
        fun hm ↦ hbotG ((inr_mem_liftPFilterRight_iff G ⊥).mp hm)
      simp only [h, ↓reduceDIte, restrictPFilterRight_liftPFilterRight]
  right_inv H := by
    classical
    by_cases h : (inr ⊥ : OrdinalSum L M) ∈ H <;> simp only [h, ↓reduceDIte]
    exacts [liftPFilterLeft_restrictPFilterLeft H h, liftPFilterRight_restrictPFilterRight H h]

/-- `OrdinalSum.pfilterEquiv L M` sends `Sum.inl F` to `OrdinalSum.liftPFilterLeft F`. -/
@[simp, grind =]
lemma pfilterEquiv_apply_inl (F : Order.PFilter L) :
    pfilterEquiv L M (Sum.inl F) = liftPFilterLeft F := rfl

/-- `OrdinalSum.pfilterEquiv L M` sends `Sum.inr G` to `OrdinalSum.liftPFilterRight G.1`. -/
@[simp, grind =]
lemma pfilterEquiv_apply_inr (G : {G : Order.PFilter M // G ≠ ⊤}) :
    pfilterEquiv L M (Sum.inr G) = liftPFilterRight G.val := rfl

/-- The inverse of `OrdinalSum.pfilterEquiv L M` sends `H` containing `inr ⊥` to its left
restriction. -/
@[simp, grind =]
lemma pfilterEquiv_symm_apply_of_inr_bot_mem (H : Order.PFilter (OrdinalSum L M))
    (h : (inr ⊥ : OrdinalSum L M) ∈ H) :
    (pfilterEquiv L M).symm H = Sum.inl (restrictPFilterLeft H h) :=
  (pfilterEquiv L M).symm_apply_eq.mpr (liftPFilterLeft_restrictPFilterLeft H h).symm

/-- The inverse of `OrdinalSum.pfilterEquiv L M` sends `H` not containing `inr ⊥` to its proper
right restriction. -/
@[simp, grind =]
lemma pfilterEquiv_symm_apply_of_inr_bot_notMem (H : Order.PFilter (OrdinalSum L M))
    (h : (inr ⊥ : OrdinalSum L M) ∉ H) :
    (pfilterEquiv L M).symm H = Sum.inr ⟨restrictPFilterRight H, by
      rw [← Order.PFilter.isProper_iff_ne_top, Order.PFilter.isProper_iff_bot_notMem,
        mem_restrictPFilterRight_iff]
      exact h⟩ :=
  (pfilterEquiv L M).symm_apply_eq.mpr (liftPFilterRight_restrictPFilterRight H h).symm

variable (L M) in
/-- Canonical bijection
`Order.PFilter (OrdinalSum L M) ⊕ Unit ≃ Order.PFilter L ⊕ Order.PFilter M`. -/
noncomputable def pfilterSumUnitEquiv :
    Order.PFilter (OrdinalSum L M) ⊕ Unit ≃ Order.PFilter L ⊕ Order.PFilter M :=
  (Equiv.sumCongr (pfilterEquiv L M).symm (Equiv.refl Unit)).trans <|
    (Equiv.sumAssoc (Order.PFilter L) {G : Order.PFilter M // G ≠ ⊤} Unit).trans <|
      Equiv.sumCongr (Equiv.refl (Order.PFilter L)) (subtypeNeTopSumUnitEquiv (Order.PFilter M))

/-- `OrdinalSum.pfilterSumUnitEquiv L M` sends `Sum.inr u` to `Sum.inr ⊤`. -/
@[simp, grind =]
lemma pfilterSumUnitEquiv_apply_inr (u : Unit) :
    pfilterSumUnitEquiv L M (Sum.inr u) = Sum.inr ⊤ := by rcases u with ⟨⟩; rfl

/-- The inverse of `OrdinalSum.pfilterSumUnitEquiv L M` sends `Sum.inl F` to
`Sum.inl (liftPFilterLeft F)`. -/
@[simp, grind =]
lemma pfilterSumUnitEquiv_symm_apply_inl (F : Order.PFilter L) :
    (pfilterSumUnitEquiv L M).symm (Sum.inl F) = Sum.inl (liftPFilterLeft F) := rfl

/-- The inverse of `OrdinalSum.pfilterSumUnitEquiv L M` sends `Sum.inr ⊤` to `Sum.inr ()`. -/
@[simp, grind =]
lemma pfilterSumUnitEquiv_symm_apply_inr_top :
    (pfilterSumUnitEquiv L M).symm (Sum.inr (⊤ : Order.PFilter M)) = Sum.inr () :=
  (pfilterSumUnitEquiv L M).symm_apply_eq.mpr rfl

/-- The inverse of `OrdinalSum.pfilterSumUnitEquiv L M` sends `Sum.inr G` (with `G ≠ ⊤`) to
`Sum.inl (liftPFilterRight G)`. -/
@[simp, grind =]
lemma pfilterSumUnitEquiv_symm_apply_inr_of_ne_top {G : Order.PFilter M} (hG : G ≠ ⊤) :
    (pfilterSumUnitEquiv L M).symm (Sum.inr G) = Sum.inl (liftPFilterRight G) := by
  simp [pfilterSumUnitEquiv, hG]

variable (L M) in
/-- Canonical bijection `Order.Ideal (OrdinalSum L M) ⊕ Unit ≃ Order.Ideal L ⊕ Order.Ideal M`. -/
noncomputable def idealSumUnitEquiv :
    Order.Ideal (OrdinalSum L M) ⊕ Unit ≃ Order.Ideal L ⊕ Order.Ideal M :=
  (Equiv.sumCongr
    ((Order.PFilter.dualIdealOrderIso (OrdinalSum L M)).symm.toEquiv.trans
      (Order.PFilter.mapOrderIso (dualOrderIso (L := L) (M := M))).toEquiv)
    (Equiv.refl Unit)).trans <|
    (pfilterSumUnitEquiv Mᵒᵈ Lᵒᵈ).trans <|
      (Equiv.sumComm (Order.PFilter Mᵒᵈ) (Order.PFilter Lᵒᵈ)).trans <|
        Equiv.sumCongr
          (Order.PFilter.dualIdealOrderIso L).toEquiv
          (Order.PFilter.dualIdealOrderIso M).toEquiv

/-- `OrdinalSum.idealSumUnitEquiv L M` sends `Sum.inr u` to the top ideal of `L` in the left
summand. -/
@[simp, grind =]
lemma idealSumUnitEquiv_apply_inr (u : Unit) :
    idealSumUnitEquiv L M (Sum.inr u) =
      Sum.inl (Order.PFilter.dualIdealOrderIso L (⊤ : Order.PFilter Lᵒᵈ)) := by
  rcases u with ⟨⟩; rfl

/-- Evaluation of the inverse of `OrdinalSum.idealSumUnitEquiv L M` on `Sum.inr J`. -/
@[simp, grind =]
lemma idealSumUnitEquiv_symm_apply_inr (J : Order.Ideal M) :
    (idealSumUnitEquiv L M).symm (Sum.inr J) =
      Sum.inl (Order.PFilter.dualIdealOrderIso (OrdinalSum L M)
        ((Order.PFilter.mapOrderIso (dualOrderIso (L := L) (M := M))).symm
          (liftPFilterLeft ((Order.PFilter.dualIdealOrderIso M).symm J)))) := rfl

/-- Evaluation of the inverse of `OrdinalSum.idealSumUnitEquiv L M` on `Sum.inl I`. -/
@[simp, grind =]
lemma idealSumUnitEquiv_symm_apply_inl (I : Order.Ideal L) :
    (idealSumUnitEquiv L M).symm (Sum.inl I) =
      ((Equiv.sumCongr
        ((Order.PFilter.dualIdealOrderIso (OrdinalSum L M)).symm.toEquiv.trans
          (Order.PFilter.mapOrderIso (dualOrderIso (L := L) (M := M))).toEquiv)
        (Equiv.refl Unit)).symm
        ((pfilterSumUnitEquiv Mᵒᵈ Lᵒᵈ).symm
          (Sum.inr ((Order.PFilter.dualIdealOrderIso L).symm I)))) := rfl

/-- Relation on `L ⊕ M` prior to quotienting for the ordinal sum of two lattice congruences
`α : LatticeCon L` and `β : LatticeCon M`. -/
def PreConRel (α : LatticeCon L) (β : LatticeCon M) : L ⊕ M → L ⊕ M → Prop
  | Sum.inl a₁, Sum.inl a₂ => α a₁ a₂
  | Sum.inr b₁, Sum.inr b₂ => β b₁ b₂
  | Sum.inl a, Sum.inr b => α a ⊤ ∧ β ⊥ b
  | Sum.inr b, Sum.inl a => β b ⊥ ∧ α ⊤ a

/-- On two elements of `L`, `OrdinalSum.PreConRel α β` agrees with `α`. -/
@[simp, grind =]
lemma preConRel_inl_inl (α : LatticeCon L) (β : LatticeCon M) (a₁ a₂ : L) :
    PreConRel α β (Sum.inl a₁) (Sum.inl a₂) ↔ α a₁ a₂ := Iff.rfl

/-- On two elements of `M`, `OrdinalSum.PreConRel α β` agrees with `β`. -/
@[simp, grind =]
lemma preConRel_inr_inr (α : LatticeCon L) (β : LatticeCon M) (b₁ b₂ : M) :
    PreConRel α β (Sum.inr b₁) (Sum.inr b₂) ↔ β b₁ b₂ := Iff.rfl

/-- `Sum.inl a` and `Sum.inr b` are related by `OrdinalSum.PreConRel α β` iff `α a ⊤` and `β ⊥ b`.
-/
@[simp, grind =]
lemma preConRel_inl_inr (α : LatticeCon L) (β : LatticeCon M) (a : L) (b : M) :
    PreConRel α β (Sum.inl a) (Sum.inr b) ↔ α a ⊤ ∧ β ⊥ b := Iff.rfl

/-- `Sum.inr b` and `Sum.inl a` are related by `OrdinalSum.PreConRel α β` iff `β b ⊥` and `α ⊤ a`.
-/
@[simp, grind =]
lemma preConRel_inr_inl (α : LatticeCon L) (β : LatticeCon M) (b : M) (a : L) :
    PreConRel α β (Sum.inr b) (Sum.inl a) ↔ β b ⊥ ∧ α ⊤ a := Iff.rfl

/-- Reflexivity of `OrdinalSum.PreConRel α β`. -/
lemma preConRel_refl (α : LatticeCon L) (β : LatticeCon M) (x : L ⊕ M) : PreConRel α β x x := by
  rcases x with a | b; exacts [α.refl a, β.refl b]

/-- Symmetry of `OrdinalSum.PreConRel α β`. -/
lemma preConRel_symm {α : LatticeCon L} {β : LatticeCon M} {x y : L ⊕ M}
    (h : PreConRel α β x y) : PreConRel α β y x := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  exacts [α.symm h, ⟨β.symm h.2, α.symm h.1⟩, ⟨α.symm h.2, β.symm h.1⟩, β.symm h]

/-- Transitivity of `OrdinalSum.PreConRel α β`. -/
lemma preConRel_trans {α : LatticeCon L} {β : LatticeCon M} {x y z : L ⊕ M}
    (hxy : PreConRel α β x y) (hyz : PreConRel α β y z) : PreConRel α β x z := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂ <;> rcases z with a₃ | b₃
  exacts [α.trans hxy hyz, ⟨α.trans hxy hyz.1, hyz.2⟩, α.trans hxy.1 hyz.2,
    ⟨hxy.1, β.trans hxy.2 hyz⟩, ⟨hxy.1, α.trans hxy.2 hyz⟩, β.trans hxy.1 hyz.2,
    ⟨β.trans hxy hyz.1, hyz.2⟩, β.trans hxy hyz]

/-- `OrdinalSum.GlueRel` implies `OrdinalSum.PreConRel α β`. -/
lemma preConRel_of_glueRel (α : LatticeCon L) (β : LatticeCon M) {x y : L ⊕ M}
    (h : GlueRel x y) : PreConRel α β x y := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  exacts [h ▸ α.refl a₁, ⟨h.1 ▸ α.refl ⊤, h.2 ▸ β.refl ⊥⟩,
    ⟨h.1 ▸ β.refl ⊥, h.2 ▸ α.refl ⊤⟩, h ▸ β.refl b₁]

/-- Right-meet compatibility of `OrdinalSum.PreConRel α β` with `OrdinalSum.preInf`. -/
lemma preConRel_preInf_right {α : LatticeCon L} {β : LatticeCon M} {x₁ x₂ : L ⊕ M}
    (h : PreConRel α β x₁ x₂) (y : L ⊕ M) : PreConRel α β (preInf x₁ y) (preInf x₂ y) := by
  rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂ <;> rcases y with a₃ | b₃
  exacts [α.inf h (α.refl a₃), h, by simpa [top_inf_eq] using α.inf h.1 (α.refl a₃),
    ⟨h.1, by simpa [bot_inf_eq] using β.inf h.2 (β.refl b₃)⟩,
    by simpa [top_inf_eq] using α.inf h.2 (α.refl a₃),
    ⟨by simpa [bot_inf_eq] using β.inf h.1 (β.refl b₃), h.2⟩, α.refl a₃, β.inf h (β.refl b₃)]

/-- Left-meet compatibility of `OrdinalSum.PreConRel α β` with `OrdinalSum.preInf`. -/
lemma preConRel_preInf_left {α : LatticeCon L} {β : LatticeCon M} {y₁ y₂ : L ⊕ M}
    (x : L ⊕ M) (h : PreConRel α β y₁ y₂) : PreConRel α β (preInf x y₁) (preInf x y₂) := by
  rcases x with a₁ | b₁ <;> rcases y₁ with a₂ | b₂ <;> rcases y₂ with a₃ | b₃
  exacts [α.inf (α.refl a₁) h, by simpa [inf_top_eq] using α.inf (α.refl a₁) h.1,
    by simpa [inf_top_eq] using α.inf (α.refl a₁) h.2, α.refl a₁, h,
    ⟨h.1, by simpa [inf_bot_eq] using β.inf (β.refl b₁) h.2⟩,
    ⟨by simpa [inf_bot_eq] using β.inf (β.refl b₁) h.1, h.2⟩, β.inf (β.refl b₁) h]

/-- Right-join compatibility of `OrdinalSum.PreConRel α β` with `OrdinalSum.preSup`. -/
lemma preConRel_preSup_right {α : LatticeCon L} {β : LatticeCon M} {x₁ x₂ : L ⊕ M}
    (h : PreConRel α β x₁ x₂) (y : L ⊕ M) : PreConRel α β (preSup x₁ y) (preSup x₂ y) := by
  rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂ <;> rcases y with a₃ | b₃
  exacts [α.sup h (α.refl a₃), β.refl b₃,
    ⟨by simpa [top_sup_eq] using α.sup h.1 (α.refl a₃), h.2⟩,
    by simpa [bot_sup_eq] using β.sup h.2 (β.refl b₃),
    ⟨h.1, by simpa [top_sup_eq] using α.sup h.2 (α.refl a₃)⟩,
    by simpa [bot_sup_eq] using β.sup h.1 (β.refl b₃), h, β.sup h (β.refl b₃)]

/-- Left-join compatibility of `OrdinalSum.PreConRel α β` with `OrdinalSum.preSup`. -/
lemma preConRel_preSup_left {α : LatticeCon L} {β : LatticeCon M} {y₁ y₂ : L ⊕ M}
    (x : L ⊕ M) (h : PreConRel α β y₁ y₂) : PreConRel α β (preSup x y₁) (preSup x y₂) := by
  rcases x with a₁ | b₁ <;> rcases y₁ with a₂ | b₂ <;> rcases y₂ with a₃ | b₃
  exacts [α.sup (α.refl a₁) h, ⟨by simpa [sup_top_eq] using α.sup (α.refl a₁) h.1, h.2⟩,
    ⟨h.1, by simpa [sup_top_eq] using α.sup (α.refl a₁) h.2⟩, h, β.refl b₁,
    by simpa [sup_bot_eq] using β.sup (β.refl b₁) h.2,
    by simpa [sup_bot_eq] using β.sup (β.refl b₁) h.1, β.sup (β.refl b₁) h]

/-- The ordinal sum $\alpha \oplus \beta$ of two lattice congruences `α : LatticeCon L` and
`β : LatticeCon M` on `OrdinalSum L M`. -/
def conSum (α : LatticeCon L) (β : LatticeCon M) : LatticeCon (OrdinalSum L M) where
  r := Quotient.lift₂ (PreConRel α β) fun _ _ _ _ hx hy ↦
    propext
      ⟨fun h ↦ preConRel_trans (preConRel_symm (preConRel_of_glueRel α β hx))
        (preConRel_trans h (preConRel_of_glueRel α β hy)),
       fun h ↦ preConRel_trans (preConRel_of_glueRel α β hx)
        (preConRel_trans h (preConRel_symm (preConRel_of_glueRel α β hy)))⟩
  iseqv :=
    { refl := fun z ↦ Quotient.inductionOn z (preConRel_refl α β)
      symm := fun {z w} ↦ Quotient.inductionOn₂ z w fun _ _ ↦ preConRel_symm
      trans := fun {x y z} ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦ preConRel_trans }
  inf {w x y z} :=
    Quotient.inductionOn₂ w x fun _ x₀ ↦
      Quotient.inductionOn₂ y z fun y₀ _ h₁ h₂ ↦
        preConRel_trans (preConRel_preInf_right h₁ y₀) (preConRel_preInf_left x₀ h₂)
  sup {w x y z} :=
    Quotient.inductionOn₂ w x fun _ x₀ ↦
      Quotient.inductionOn₂ y z fun y₀ _ h₁ h₂ ↦
        preConRel_trans (preConRel_preSup_right h₁ y₀) (preConRel_preSup_left x₀ h₂)

/-- On two lower-summand elements, `OrdinalSum.conSum α β` agrees with `α`. -/
@[simp, grind =]
lemma conSum_inl_inl (α : LatticeCon L) (β : LatticeCon M) (a₁ a₂ : L) :
    conSum α β (inl a₁) (inl a₂) ↔ α a₁ a₂ := Iff.rfl

/-- On two upper-summand elements, `OrdinalSum.conSum α β` agrees with `β`. -/
@[simp, grind =]
lemma conSum_inr_inr (α : LatticeCon L) (β : LatticeCon M) (b₁ b₂ : M) :
    conSum α β (inr b₁) (inr b₂) ↔ β b₁ b₂ := Iff.rfl

/-- `OrdinalSum.conSum α β` relates `inl a` to `inr b` iff `α a ⊤` and `β ⊥ b`. -/
@[simp, grind =]
lemma conSum_inl_inr (α : LatticeCon L) (β : LatticeCon M) (a : L) (b : M) :
    conSum α β (inl a) (inr b) ↔ α a ⊤ ∧ β ⊥ b := Iff.rfl

/-- `OrdinalSum.conSum α β` relates `inr b` to `inl a` iff `β b ⊥` and `α ⊤ a`. -/
@[simp, grind =]
lemma conSum_inr_inl (α : LatticeCon L) (β : LatticeCon M) (b : M) (a : L) :
    conSum α β (inr b) (inl a) ↔ β b ⊥ ∧ α ⊤ a := Iff.rfl

/-- Restricting a lattice congruence `θ : LatticeCon (OrdinalSum L M)` to `L`. -/
def restrictConLeft (θ : LatticeCon (OrdinalSum L M)) : LatticeCon L where
  r a₁ a₂ := θ (inl a₁) (inl a₂)
  iseqv := { refl := fun a ↦ θ.refl (inl a), symm := θ.symm, trans := θ.trans }
  inf h₁ h₂ := θ.inf h₁ h₂
  sup h₁ h₂ := θ.sup h₁ h₂

/-- Restricting a lattice congruence `θ : LatticeCon (OrdinalSum L M)` to `M`. -/
def restrictConRight (θ : LatticeCon (OrdinalSum L M)) : LatticeCon M where
  r b₁ b₂ := θ (inr b₁) (inr b₂)
  iseqv := { refl := fun b ↦ θ.refl (inr b), symm := θ.symm, trans := θ.trans }
  inf h₁ h₂ := θ.inf h₁ h₂
  sup h₁ h₂ := θ.sup h₁ h₂

/-- Relational characterization of `OrdinalSum.restrictConLeft θ`. -/
@[simp, grind =]
lemma restrictConLeft_rel (θ : LatticeCon (OrdinalSum L M)) (a₁ a₂ : L) :
    restrictConLeft θ a₁ a₂ ↔ θ (inl a₁) (inl a₂) := Iff.rfl

/-- Relational characterization of `OrdinalSum.restrictConRight θ`. -/
@[simp, grind =]
lemma restrictConRight_rel (θ : LatticeCon (OrdinalSum L M)) (b₁ b₂ : M) :
    restrictConRight θ b₁ b₂ ↔ θ (inr b₁) (inr b₂) := Iff.rfl

/-- Restricting `OrdinalSum.conSum α β` to the lower summand `L` recovers `α`. -/
@[simp, grind =]
theorem restrictConLeft_conSum (α : LatticeCon L) (β : LatticeCon M) :
    restrictConLeft (conSum α β) = α := by ext a₁ a₂; rfl

/-- Restricting `OrdinalSum.conSum α β` to the upper summand `M` recovers `β`. -/
@[simp, grind =]
theorem restrictConRight_conSum (α : LatticeCon L) (β : LatticeCon M) :
    restrictConRight (conSum α β) = β := by ext b₁ b₂; rfl

/-- Every congruence on `OrdinalSum L M` is the ordinal sum of its left and right restrictions. -/
@[simp, grind =]
theorem conSum_restrictCon (θ : LatticeCon (OrdinalSum L M)) :
    conSum (restrictConLeft θ) (restrictConRight θ) = θ := by
  ext z w
  rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
  · rfl
  · rw [conSum_inl_inr, restrictConLeft_rel, restrictConRight_rel]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · rw [inl_top_eq_inr_bot] at h₁; exact θ.trans h₁ h₂
    · simpa [inl_inf_inr, inl_top_eq_inr_bot] using θ.inf h (θ.refl (inl ⊤))
    · simpa [inl_sup_inr, ← inl_top_eq_inr_bot] using θ.sup (θ.refl (inl ⊤)) h
  · rw [conSum_inr_inl, restrictConRight_rel, restrictConLeft_rel]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
    · rw [← inl_top_eq_inr_bot] at h₁; exact θ.trans h₁ h₂
    · simpa [inr_sup_inl, ← inl_top_eq_inr_bot] using θ.sup h (θ.refl (inl ⊤))
    · simpa [inr_inf_inl, inl_top_eq_inr_bot] using θ.inf (θ.refl (inl ⊤)) h
  · rfl

variable (L M) in
/-- Canonical order isomorphism $\mathrm{Con}(L) \times \mathrm{Con}(M) \simeq_o
\mathrm{Con}(L \oplus M)$ between pairs of lattice congruences on `L` and `M` and lattice
congruences on their glued ordinal sum `OrdinalSum L M`. -/
def conOrderIso : LatticeCon L × LatticeCon M ≃o LatticeCon (OrdinalSum L M) where
  toFun p := conSum p.1 p.2
  invFun θ := (restrictConLeft θ, restrictConRight θ)
  left_inv p := Prod.ext (restrictConLeft_conSum p.1 p.2) (restrictConRight_conSum p.1 p.2)
  right_inv := conSum_restrictCon
  map_rel_iff' {p q} := by
    constructor
    · intro h
      exact ⟨fun a₁ a₂ ha ↦ @h (inl a₁) (inl a₂) ha, fun b₁ b₂ hb ↦ @h (inr b₁) (inr b₂) hb⟩
    · rintro ⟨h₁, h₂⟩ z w hzw
      rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
      exacts [h₁ hzw, ⟨h₁ hzw.1, h₂ hzw.2⟩, ⟨h₂ hzw.1, h₁ hzw.2⟩, h₂ hzw]

/-- Forward evaluation of `OrdinalSum.conOrderIso L M` via `OrdinalSum.conSum`. -/
@[simp, grind =]
lemma conOrderIso_apply (p : LatticeCon L × LatticeCon M) :
    conOrderIso L M p = conSum p.1 p.2 := rfl

/-- Inverse evaluation of `OrdinalSum.conOrderIso L M` via `OrdinalSum.restrictConLeft` and
`OrdinalSum.restrictConRight`. -/
@[simp, grind =]
lemma conOrderIso_symm_apply (θ : LatticeCon (OrdinalSum L M)) :
    (conOrderIso L M).symm θ = (restrictConLeft θ, restrictConRight θ) := rfl

end OrdinalSum

/- Both summands `L` and `M` share universe `u` so filter, ideal, and congruence cardinalities live
in `Cardinal.{u}` without `Cardinal.lift`. -/
section OrdinalSumCardinal

universe u

variable (L M : Type u) [Lattice L] [OrderTop L] [Lattice M] [OrderBot M]

/-- For any lattice `L` with `⊤` and lattice `M` with `⊥` in the same universe,
`#(Order.PFilter (OrdinalSum L M)) + 1 = #(Order.PFilter L) + #(Order.PFilter M)`. -/
theorem Cardinal.mk_pfilter_ordinalSum_add_one :
    #(Order.PFilter (OrdinalSum L M)) + 1 = #(Order.PFilter L) + #(Order.PFilter M) := by
  have h := Cardinal.mk_congr (OrdinalSum.pfilterSumUnitEquiv L M)
  simpa [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_id] using h

/-- For any lattice `L` with `⊤` and lattice `M` with `⊥` in the same universe,
`#(Order.Ideal (OrdinalSum L M)) + 1 = #(Order.Ideal L) + #(Order.Ideal M)`. -/
theorem Cardinal.mk_ideal_ordinalSum_add_one :
    #(Order.Ideal (OrdinalSum L M)) + 1 = #(Order.Ideal L) + #(Order.Ideal M) := by
  have h := Cardinal.mk_congr (OrdinalSum.idealSumUnitEquiv L M)
  simpa [Cardinal.mk_sum, Cardinal.mk_unit, Cardinal.lift_id] using h

/-- For any lattice `L` with `⊤` and lattice `M` with `⊥` in the same universe,
`#(LatticeCon (OrdinalSum L M)) = #(LatticeCon L) * #(LatticeCon M)`. -/
theorem Cardinal.mk_latticeCon_ordinalSum :
    #(LatticeCon (OrdinalSum L M)) = #(LatticeCon L) * #(LatticeCon M) := by
  rw [← Cardinal.mk_congr (OrdinalSum.conOrderIso L M).toEquiv, Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.lift_id]

/-- Concrete nontrivial witness: the three-element chain `OrdinalSum Bool Bool` has exactly four
lattice congruences (`#(LatticeCon (OrdinalSum Bool Bool)) = 4`). -/
theorem Cardinal.mk_latticeCon_ordinalSum_bool_bool :
    #(LatticeCon (OrdinalSum Bool Bool)) = 4 := by
  rw [Cardinal.mk_latticeCon_ordinalSum Bool Bool,
    (isSimpleLattice_iff_card_eq_two Bool).mp isSimpleLattice_bool]
  exact_mod_cast (rfl : (2 : ℕ) * 2 = 4)

/-- Non-vacuity witness on nontrivial distributive lattices (`Bool`): `OrdinalSum Bool Bool` is
nontrivial and satisfies `#(LatticeCon (OrdinalSum Bool Bool)) = 4`. -/
theorem OrdinalSum.exists_nontrivial_latticeCon_card_four :
    ∃ (L M : Type) (_ : DistribLattice L) (_ : OrderTop L) (_ : Nontrivial L)
      (_ : DistribLattice M) (_ : OrderBot M) (_ : Nontrivial M),
      Nontrivial (OrdinalSum L M) ∧ #(LatticeCon (OrdinalSum L M)) = 4 :=
  ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Cardinal.mk_latticeCon_ordinalSum_bool_bool⟩

end OrdinalSumCardinal

end OrdinalSumLattice
