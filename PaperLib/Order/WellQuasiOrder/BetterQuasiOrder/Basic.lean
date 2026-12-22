/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Mathlib.Order.WellQuasiOrder
public import Mathlib.SetTheory.Cardinal.Order
public import PaperLib.SetTheory.Descriptive.BetterQuasiOrder
import PaperLib.SetTheory.Descriptive.SubwordQuasiOrder

/-!
# Better-quasi-orders via locally constant maps

We define better-quasi-orders (bqo) through *locally constant maps* on the space
`PaperLib.Order.BQO.InfSeq = ℕ ↪o ℕ` of increasing enumerations of infinite subsets of `ℕ`,
together with the shift `X ↦ X ∖ {min X}`, following Simpson's reformulation of
Nash-Williams' definition. The equivalence with the block (front) definition used by
Nash-Williams and Laver is `PaperLib.Order.BQO.isBQO_iff_block`; the equivalence with
`Descriptive.IsBetterQuasiOrder` (maps on `Descriptive.InfSubNat` with open fibres) is
`PaperLib.Order.BQO.isBQO_iff_isBetterBinaryRelation` and
`PaperLib.Order.BQO.isBQO_iff_isBetterQuasiOrder`.

`IsBQO` is the form of `Descriptive.IsBetterBinaryRelation` in which the proofs of the
minimal bad array lemma and of Laver's theorem are written (maps on `ℕ ↪o ℕ` instead of
`Descriptive.InfSubNat`); the bridge above identifies the two. The elementary closure
properties (bqo implies wqo, reflection along maps, subtypes and `ULift`, well-orders, in
particular `Cardinal`, are bqo) are derived from the corresponding `Descriptive` results
through this bridge. We also prove a well-founded induction principle on subsets of a wqo.

## Main declarations

- `PaperLib.Order.BQO.InfSeq`, `PaperLib.Order.BQO.shift`, `PaperLib.Order.BQO.LocConst`,
  `PaperLib.Order.BQO.IsBad`, `PaperLib.Order.BQO.IsBQO`, `PaperLib.Order.BQO.BQO`.
- `PaperLib.Order.BQO.IsBQO.wellQuasiOrdered`: every bqo is a wqo.
- `PaperLib.Order.BQO.bqo_of_wellFoundedLT`: well-orders are bqo.
- `PaperLib.Order.BQO.isBQO_iff_isBetterQuasiOrder`: bridge to
  `Descriptive.IsBetterQuasiOrder`.

## References

- C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge
  Philos. Soc. 61 (1965), 33–39, DOI: 10.1017/S0305004100038603.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- S. G. Simpson, *Bqo-theory and Fraïssé's conjecture*, Chapter 9 of R. Mansfield and
  G. Weitkamp, *Recursive Aspects of Descriptive Set Theory*, Oxford University Press, 1985.
-/

public section

universe u w

namespace PaperLib.Order.BQO

/-- Infinite subsets of `ℕ`, via their increasing enumeration. -/
abbrev InfSeq := ℕ ↪o ℕ

/-- The successor embedding `n ↦ n + 1`. -/
@[expose] def succEmb : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (· + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1)

/-- The shift of an infinite set: drop its least element. -/
@[expose] def shift (X : InfSeq) : InfSeq := succEmb.trans X

/-- The shift reads off the enumeration one step later. -/
@[simp] theorem shift_apply (X : InfSeq) (n : ℕ) : shift X n = X (n + 1) := rfl

/-- The shift commutes with restriction along an embedding. -/
theorem shift_trans (X w : InfSeq) : shift (X.trans w) = (shift X).trans w := rfl

/-- `f` is locally constant: `f X` depends only on a finite initial segment of `X`. -/
@[expose] def LocConst {β : Sort*} (f : InfSeq → β) : Prop :=
  ∀ X : InfSeq, ∃ n, ∀ Y : InfSeq, (∀ i < n, Y i = X i) → f Y = f X

/-- `f` is bad for `r`: never `r (f X) (f (shift X))`. -/
@[expose] def IsBad {α : Type*} (r : α → α → Prop) (f : InfSeq → α) : Prop :=
  ∀ X, ¬ r (f X) (f (shift X))

/-- `r` is a better-quasi-order relation: every locally constant map is good. -/
@[expose] def IsBQO {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ f : InfSeq → α, LocConst f → ∃ X, r (f X) (f (shift X))

/-- A type with `≤` is bqo. -/
abbrev BetterQuasiOrderedLE (α : Type*) [LE α] : Prop := IsBQO (α := α) (· ≤ ·)

variable {α : Type*} {β : Type*} {r : α → α → Prop}

/-- Post-composition preserves local constancy. -/
theorem LocConst.comp {f : InfSeq → α} (g : α → β) (hf : LocConst f) : LocConst (g ∘ f) := by
  intro X
  obtain ⟨n, hn⟩ := hf X
  exact ⟨n, fun Y hY ↦ by simp [Function.comp, hn Y hY]⟩

/-- Precomposition with the shift preserves local constancy. -/
theorem LocConst.shift {f : InfSeq → α} (hf : LocConst f) : LocConst (fun X ↦ f (shift X)) := by
  intro X
  obtain ⟨n, hn⟩ := hf (PaperLib.Order.BQO.shift X)
  refine ⟨n + 1, fun Y hY ↦ hn _ fun i hi ↦ ?_⟩
  simpa using hY (i + 1) (by omega)

/-- The pairing of two locally constant maps is locally constant. -/
theorem LocConst.prod {f : InfSeq → α} {g : InfSeq → β} (hf : LocConst f) (hg : LocConst g) :
    LocConst (fun X ↦ (f X, g X)) := by
  intro X
  obtain ⟨n, hn⟩ := hf X
  obtain ⟨m, hm⟩ := hg X
  refine ⟨max n m, fun Y hY ↦ ?_⟩
  dsimp only
  rw [hn Y fun i hi ↦ hY i (by omega), hm Y fun i hi ↦ hY i (by omega)]

/-- Restriction along an embedding `w` preserves local constancy. -/
theorem LocConst.restrict {f : InfSeq → α} (hf : LocConst f) (w : InfSeq) :
    LocConst (fun X ↦ f (X.trans w)) := by
  intro X
  obtain ⟨n, hn⟩ := hf (X.trans w)
  refine ⟨n, fun Y hY ↦ hn _ fun i hi ↦ ?_⟩
  simp [hY i hi]

/-- Restriction along an embedding `w` preserves badness. -/
theorem IsBad.restrict {f : InfSeq → α} (hf : IsBad r f) (w : InfSeq) :
    IsBad r (fun X ↦ f (X.trans w)) := by
  intro X
  exact hf _

/-- A relation fails to be bqo iff it admits a bad locally constant map. -/
theorem not_isBQO_iff : ¬ IsBQO r ↔ ∃ f, LocConst f ∧ IsBad r f := by
  simp [IsBQO, IsBad]

/-! ### Comparison with `Descriptive.IsBetterQuasiOrder` -/

section Bridge

open _root_.Descriptive

/-- The infinite subset of `ℕ` enumerated by `X`. -/
@[expose] noncomputable def toInfSubNat (X : InfSeq) : InfSubNat :=
  InfSubNat.ofStrictMono X X.strictMono

/-- The increasing enumeration of an infinite subset of `ℕ`. -/
@[expose] noncomputable def ofInfSubNat (Y : InfSubNat) : InfSeq :=
  OrderEmbedding.ofStrictMono Y.enum Y.strictMono_enum

/-- The enumeration of `toInfSubNat X` is `X`. -/
@[simp] theorem enum_toInfSubNat (X : InfSeq) : (toInfSubNat X).enum = X :=
  InfSubNat.enum_ofStrictMono _ _

/-- `ofInfSubNat Y` enumerates `Y`. -/
@[simp] theorem ofInfSubNat_apply (Y : InfSubNat) (i : ℕ) : ofInfSubNat Y i = Y.enum i := rfl

/-- `ofInfSubNat` is a left inverse of `toInfSubNat`. -/
@[simp] theorem ofInfSubNat_toInfSubNat (X : InfSeq) : ofInfSubNat (toInfSubNat X) = X := by
  ext i
  simp

/-- `ofInfSubNat` is a right inverse of `toInfSubNat`. -/
@[simp] theorem toInfSubNat_ofInfSubNat (Y : InfSubNat) : toInfSubNat (ofInfSubNat Y) = Y :=
  InfSubNat.ofStrictMono_enum Y

/-- `toInfSubNat` intertwines `shift` and `Descriptive.shiftMap`. -/
theorem toInfSubNat_shift (X : InfSeq) : toInfSubNat (shift X) = shiftMap (toInfSubNat X) :=
  InfSubNat.ext_enum fun i ↦ by simp

/-- `ofInfSubNat` intertwines `Descriptive.shiftMap` and `shift`. -/
theorem ofInfSubNat_shiftMap (Y : InfSubNat) :
    ofInfSubNat (shiftMap Y) = shift (ofInfSubNat Y) := by
  ext i
  simp

/-- A map `φ` on `Descriptive.InfSubNat` has open fibres iff `φ ∘ toInfSubNat` is locally
constant. -/
theorem locConst_comp_toInfSubNat_iff {A : Type*} (φ : InfSubNat → A) :
    LocConst (φ ∘ toInfSubNat) ↔ ∀ a : A, IsOpen (φ ⁻¹' {a}) := by
  constructor
  · intro hφ a
    rw [isOpen_iff_forall_mem_open]
    intro Y hY
    obtain ⟨n, hn⟩ := hφ (ofInfSubNat Y)
    refine ⟨⋂ i ∈ Finset.range n, {Z : InfSubNat | Z.enum i = Y.enum i}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hZ
      have h := hn (ofInfSubNat Z) fun i hi ↦ by simpa using hZ i hi
      simp only [Function.comp_apply, toInfSubNat_ofInfSubNat] at h
      rw [Set.mem_preimage, h]
      exact hY
    · exact isOpen_biInter_finset fun i _ ↦ (InfSubNat.isClopen_setOf_enum_eq i _).isOpen
    · simp
  · intro hφ X
    have hU : IsOpen (φ ⁻¹' {φ (toInfSubNat X)}) := hφ _
    obtain ⟨m, -, hm⟩ := hU.exists_initialFinset_infSubCylinder_subset rfl 0
    refine ⟨m, fun Z hZ ↦ ?_⟩
    have hmem : toInfSubNat Z ∈ infSubCylinder ((toInfSubNat X).initialFinset m) := by
      rw [mem_infSubCylinder_iff, isNatInitialSegment_coe_iff_eq_image_enum_Iio,
        InfSubNat.card_initialFinset, InfSubNat.coe_initialFinset, enum_toInfSubNat,
        enum_toInfSubNat]
      exact Set.image_congr fun i hi ↦ (hZ i hi).symm
    exact hm hmem

/-- The locally constant definition of better-binary-relations agrees with
`Descriptive.IsBetterBinaryRelation` (maps on `Descriptive.InfSubNat` with open fibres). -/
theorem isBQO_iff_isBetterBinaryRelation {α : Type*} (r : α → α → Prop) :
    IsBQO r ↔ IsBetterBinaryRelation r := by
  rw [isBetterBinaryRelation_iff]
  constructor
  · intro h φ hφ
    obtain ⟨X, hX⟩ := h _ ((locConst_comp_toInfSubNat_iff φ).2 hφ)
    refine ⟨toInfSubNat X, ?_⟩
    simpa only [Function.comp_apply, toInfSubNat_shift] using hX
  · intro h f hf
    have hcomp : (f ∘ ofInfSubNat) ∘ toInfSubNat = f := by
      funext X
      simp
    obtain ⟨Y, hY⟩ := h (f ∘ ofInfSubNat)
      ((locConst_comp_toInfSubNat_iff _).1 (by rw [hcomp]; exact hf))
    refine ⟨ofInfSubNat Y, ?_⟩
    simpa only [Function.comp_apply, ofInfSubNat_shiftMap] using hY

/-- `Descriptive.IsBetterQuasiOrder r` holds iff `r` is transitive and `IsBQO r`. -/
theorem isBetterQuasiOrder_iff_isBQO_and_isTrans {α : Type*} (r : α → α → Prop) :
    IsBetterQuasiOrder r ↔ IsBQO r ∧ IsTrans α r := by
  rw [isBetterQuasiOrder_iff, isBQO_iff_isBetterBinaryRelation]

/-- For a transitive relation, `IsBQO` agrees with `Descriptive.IsBetterQuasiOrder`. -/
theorem isBQO_iff_isBetterQuasiOrder {α : Type*} (r : α → α → Prop) [IsTrans α r] :
    IsBQO r ↔ IsBetterQuasiOrder r := by
  rw [isBetterQuasiOrder_iff_isBQO_and_isTrans]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, And.left⟩

/-- For a preorder, `BetterQuasiOrderedLE α` agrees with `Descriptive.IsBetterQuasiOrder` for
`≤`. -/
theorem betterQuasiOrderedLE_iff_isBetterQuasiOrder (α : Type*) [Preorder α] :
    BetterQuasiOrderedLE α ↔ IsBetterQuasiOrder (A := α) (· ≤ ·) :=
  isBQO_iff_isBetterQuasiOrder _

end Bridge

/-! ### Closure properties, derived from the `Descriptive` API -/

open _root_.Descriptive

/-- Every better-quasi-order is a well-quasi-order (from
`Descriptive.IsBetterBinaryRelation.exists_lt`). -/
theorem IsBQO.wellQuasiOrdered (h : IsBQO r) : WellQuasiOrdered r :=
  ((isBQO_iff_isBetterBinaryRelation r).1 h).exists_lt

/-- Better-quasi-ordering is reflected along relation-reflecting maps (from
`Descriptive.IsBetterBinaryRelation.comap` and `Descriptive.IsBetterBinaryRelation.mono`). -/
theorem IsBQO.of_reflect {s : β → β → Prop} (σ : β → α) (hσ : ∀ x y, r (σ x) (σ y) → s x y)
    (h : IsBQO r) : IsBQO s :=
  (isBQO_iff_isBetterBinaryRelation s).2 <|
    (((isBQO_iff_isBetterBinaryRelation r).1 h).comap σ).mono fun x y ↦ hσ x y

/-- Better-quasi-ordering is preserved by enlarging the relation. -/
theorem IsBQO.mono {s : α → α → Prop} (hrs : ∀ x y, r x y → s x y) (h : IsBQO r) : IsBQO s :=
  h.of_reflect id hrs

/-- Subtypes of a bqo are bqo. -/
theorem BetterQuasiOrderedLE.subtype [Preorder α] (h : BetterQuasiOrderedLE α) (p : α → Prop) :
    BetterQuasiOrderedLE (Subtype p) :=
  h.of_reflect Subtype.val (fun _ _ hxy ↦ hxy)

/-- `ULift` of a bqo is bqo. -/
theorem BetterQuasiOrderedLE.ulift [Preorder α] (h : BetterQuasiOrderedLE α) :
    BetterQuasiOrderedLE (ULift.{w} α) :=
  h.of_reflect ULift.down (fun _ _ hxy ↦ hxy)

/-- Well-orders are bqo (from `Descriptive.isBetterQuasiOrder_le_of_wellFoundedLT`). -/
theorem bqo_of_wellFoundedLT (α : Type*) [LinearOrder α] [WellFoundedLT α] :
    BetterQuasiOrderedLE α :=
  (isBQO_iff_isBetterQuasiOrder _).2 isBetterQuasiOrder_le_of_wellFoundedLT

/-- The cardinals form a bqo. -/
theorem bqo_cardinal : BetterQuasiOrderedLE Cardinal.{u} := bqo_of_wellFoundedLT _

/-- Induction on subsets of a wqo: a property `P` of subsets of `Q` holds for every `R` as
soon as it holds for `R` whenever it holds for all the sets `{q ∈ R | ¬ r ≤ q}`, `r ∈ R`. -/
theorem wqo_set_induction {Q : Type*} [Preorder Q] (hQ : WellQuasiOrdered (α := Q) (· ≤ ·))
    (P : Set Q → Prop) (h : ∀ R : Set Q, (∀ r ∈ R, P {q ∈ R | ¬ r ≤ q}) → P R) : ∀ R, P R := by
  intro R₀
  by_contra hR₀
  have hex : ∀ R : {R : Set Q // ¬ P R}, ∃ r ∈ R.val, ¬ P {q ∈ R.val | ¬ r ≤ q} := by
    intro R
    by_contra hc
    push Not at hc
    exact R.property (h R.val hc)
  let pt : {R : Set Q // ¬ P R} → Q := fun R ↦ Classical.choose (hex R)
  have pt_mem : ∀ R, pt R ∈ R.val := fun R ↦ (Classical.choose_spec (hex R)).1
  let next : {R : Set Q // ¬ P R} → {R : Set Q // ¬ P R} := fun R ↦
    ⟨{q ∈ R.val | ¬ pt R ≤ q}, (Classical.choose_spec (hex R)).2⟩
  let seq : ℕ → {R : Set Q // ¬ P R} := fun n ↦ next^[n] ⟨R₀, hR₀⟩
  have seq_succ : ∀ n, seq (n + 1) = next (seq n) := fun n ↦
    Function.iterate_succ_apply' _ _ _
  have anti : ∀ i k, (seq (i + k)).val ⊆ (seq i).val := by
    intro i k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      intro x hx
      rw [← add_assoc, seq_succ] at hx
      exact ih hx.1
  obtain ⟨i, j, hij, hle⟩ := hQ (fun n ↦ pt (seq n))
  have hj : pt (seq j) ∈ (seq (i + 1)).val := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    exact anti (i + 1) k (pt_mem _)
  rw [seq_succ] at hj
  exact hj.2 hle


end PaperLib.Order.BQO
