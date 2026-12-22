module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Combinatorics.SimpleGraph.Sum

import TauCeti.Data.Fin.Basic

/-!
# Toric Promotion on Simple Graphs: Foundational Theory

This module develops the foundational theory of Defant's **toric promotion** dynamical system on
labelings of a finite simple graph `G : SimpleGraph V`.

## Main declarations

- States, cyclic shift, swaps, and transport: `SimpleGraph.ToricState`,
  `SimpleGraph.ToricState.equivProd`, `SimpleGraph.card_toricState`,
  `SimpleGraph.ToricState.nextLabel`, `SimpleGraph.ToricState.prevLabel`,
  `SimpleGraph.ToricState.coin`, `SimpleGraph.ToricState.nextCoin`,
  `SimpleGraph.ToricState.advanceLabel`, `SimpleGraph.ToricState.swapVertices`,
  `SimpleGraph.ToricState.cyc`, `SimpleGraph.ToricState.cycEquiv`,
  `SimpleGraph.ToricState.mapEquiv`, `SimpleGraph.ToricState.MovesTo`.
- Promotion and orbits: `SimpleGraph.toricPromotion`, `SimpleGraph.toricPromotionEquiv`,
  `SimpleGraph.toricPromotion_bijective`, `SimpleGraph.toricOrbitLength`,
  `SimpleGraph.toricOrbitLength_cyc`, `SimpleGraph.Iso.toricOrbitLength_eq`,
  `SimpleGraph.toricOrbitLength_top`.
- Universal-cover displacement: `SimpleGraph.ToricState.stepDelta`, `SimpleGraph.stepDisp`,
  `SimpleGraph.cumDisp`, `SimpleGraph.cumDisp_mod_card_eq_labeling`,
  `SimpleGraph.cumDisp_anti_of_never_coin`, `SimpleGraph.div_sub_cumDisp_succ`,
  `SimpleGraph.div_sub_cumDisp_const_of_adj`, `SimpleGraph.div_sub_cumDisp_eq_swapCount`,
  `SimpleGraph.toricPromotion_sum_coin_inl`, `SimpleGraph.sum_inr_swapCount_eq_of_cyc`.
- Witnesses: `SimpleGraph.toricOrbitLength_top_fin_three`,
  `SimpleGraph.toricOrbitLength_pathGraph_three`,
  `SimpleGraph.toricOrbitLength_pathGraph_three_cyc`.

## References

* Kerry Seekamp, *Orbits of toric promotion on bridge sums*, arXiv:2512.00692 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. States, Promotion Map, Cyclic Shift, and Vertex Swaps -/

section StateAndOperations

/-- A state of toric promotion on a finite vertex type `V` consists of a bijective labeling
`V ≃ Fin (Fintype.card V)` together with the currently active label `label`. -/
@[ext]
structure ToricState (V : Type*) [Fintype V] where
  /-- Bijective assignment of labels in `Fin (Fintype.card V)` to vertices of `V`. -/
  labeling : V ≃ Fin (Fintype.card V)
  /-- Currently active label (stone position). -/
  label : Fin (Fintype.card V)

namespace ToricState

section Instances

/-- Equivalence between `ToricState V` and `(V ≃ Fin (Fintype.card V)) × Fin (Fintype.card V)`. -/
def equivProd (V : Type*) [Fintype V] :
    ToricState V ≃ (V ≃ Fin (Fintype.card V)) × Fin (Fintype.card V) where
  toFun s := (s.labeling, s.label)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintype (V : Type*) [Fintype V] : Fintype (ToricState V) := by
  classical exact Fintype.ofEquiv _ (equivProd V).symm

instance instDecidableEq (V : Type*) [Fintype V] : DecidableEq (ToricState V) :=
  (equivProd V).decidableEq

end Instances

section Basic

variable {V : Type*} [Fintype V]

/-- Every inhabited `ToricState V` witnesses `NeZero (Fintype.card V)`. -/
theorem neZeroCard (s : ToricState V) : NeZero (Fintype.card V) := ⟨s.label.pos.ne'⟩

/-- The cyclically next label after `s.label` in `Fin (Fintype.card V)`. -/
def nextLabel (s : ToricState V) : Fin (Fintype.card V) :=
  ⟨(s.label.val + 1) % Fintype.card V, Nat.mod_lt _ s.label.pos⟩

/-- The cyclically previous label before `s.label` in `Fin (Fintype.card V)`. -/
def prevLabel (s : ToricState V) : Fin (Fintype.card V) :=
  ⟨(s.label.val + (Fintype.card V - 1)) % Fintype.card V, Nat.mod_lt _ s.label.pos⟩

private lemma fin_subsingleton_of_card_one (h1 : Fintype.card V = 1) :
    Subsingleton (Fin (Fintype.card V)) :=
  ⟨fun a b ↦ Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩

/-- When `NeZero (Fintype.card V)` is available, `s.nextLabel` equals `s.label + 1`. -/
@[simp] theorem nextLabel_eq_add_one [NeZero (Fintype.card V)] (s : ToricState V) :
    s.nextLabel = s.label + 1 := by
  rcases eq_or_ne (Fintype.card V) 1 with h1 | hne
  · exact @Subsingleton.elim _ (fin_subsingleton_of_card_one h1) _ _
  · ext; have h2 : 2 ≤ Fintype.card V := by have := s.label.pos; omega
    simp only [nextLabel, Fin.val_add, Fin.val_one_of_two_le h2]

/-- When `NeZero (Fintype.card V)` is available, `s.prevLabel` equals `s.label - 1`. -/
@[simp] theorem prevLabel_eq_sub_one [NeZero (Fintype.card V)] (s : ToricState V) :
    s.prevLabel = s.label - 1 := by
  rcases eq_or_ne (Fintype.card V) 1 with h1 | hne
  · exact @Subsingleton.elim _ (fin_subsingleton_of_card_one h1) _ _
  · ext; have h2 : 2 ≤ Fintype.card V := by have := s.label.pos; omega
    simp only [prevLabel]
    rw [Fin.val_sub, Fin.val_one_of_two_le h2, add_comm (Fintype.card V - 1) s.label.val]

/-- Advancing the label after stepping back recovers the original label. -/
@[simp] theorem nextLabel_prevLabel (s : ToricState V) :
    (⟨s.labeling, s.prevLabel⟩ : ToricState V).nextLabel = s.label := by have := s.neZeroCard; simp

/-- Stepping back after advancing the label recovers the original label. -/
@[simp] theorem prevLabel_nextLabel (s : ToricState V) :
    (⟨s.labeling, s.nextLabel⟩ : ToricState V).prevLabel = s.label := by have := s.neZeroCard; simp

/-- Applying `finRotate (Fintype.card V)` to `s.label` yields `s.nextLabel`. -/
theorem finRotate_label (s : ToricState V) :
    finRotate (Fintype.card V) s.label = s.nextLabel := by have := s.neZeroCard; simp

/-- The vertex holding the active label `s.label` (the coin location). -/
def coin (s : ToricState V) : V := s.labeling.symm s.label

/-- The vertex holding the next label `s.nextLabel`. -/
def nextCoin (s : ToricState V) : V := s.labeling.symm s.nextLabel

/-- Evaluating `s.labeling` at `s.coin` returns `s.label`. -/
@[simp] theorem labeling_coin (s : ToricState V) : s.labeling s.coin = s.label :=
  s.labeling.apply_symm_apply s.label

/-- Evaluating `s.labeling` at `s.nextCoin` returns `s.nextLabel`. -/
@[simp] theorem labeling_nextCoin (s : ToricState V) : s.labeling s.nextCoin = s.nextLabel :=
  s.labeling.apply_symm_apply s.nextLabel

/-- When `2 ≤ Fintype.card V`, the coin vertex `s.coin` differs from `s.nextCoin`. -/
theorem coin_ne_nextCoin (s : ToricState V) (hcard : 2 ≤ Fintype.card V) :
    s.coin ≠ s.nextCoin := by
  intro h
  have hlbl := congrArg (fun x : Fin (Fintype.card V) ↦ x.val) (s.labeling.symm.injective h)
  simp only [nextLabel] at hlbl; have hlt := s.label.isLt
  by_cases heq : s.label.val + 1 = Fintype.card V
  · rw [heq, Nat.mod_self] at hlbl; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hlbl; omega

/-- Advance only the active label of `s` to `s.nextLabel`, leaving the labeling unchanged. -/
def advanceLabel (s : ToricState V) : ToricState V := ⟨s.labeling, s.nextLabel⟩

/-- Definitional expansion of `ToricState.advanceLabel`. -/
theorem advanceLabel_def (s : ToricState V) : s.advanceLabel = ⟨s.labeling, s.nextLabel⟩ := rfl

/-- `advanceLabel` preserves the vertex labeling. -/
@[simp] theorem advanceLabel_labeling (s : ToricState V) :
    s.advanceLabel.labeling = s.labeling := rfl

/-- `advanceLabel` replaces `s.label` with `s.nextLabel`. -/
@[simp] theorem advanceLabel_label (s : ToricState V) : s.advanceLabel.label = s.nextLabel := rfl

/-- The coin of `s.advanceLabel` is `s.nextCoin`. -/
@[simp] theorem advanceLabel_coin (s : ToricState V) : s.advanceLabel.coin = s.nextCoin := rfl

/-- Swap the labels assigned to vertices `u` and `v` while keeping `s.label` fixed. -/
def swapVertices (s : ToricState V) (u v : V) : ToricState V :=
  ⟨s.labeling.trans (Equiv.swap (s.labeling u) (s.labeling v)), s.label⟩

/-- Definitional expansion of `ToricState.swapVertices`. -/
theorem swapVertices_def (s : ToricState V) (u v : V) : s.swapVertices u v =
    ⟨s.labeling.trans (Equiv.swap (s.labeling u) (s.labeling v)), s.label⟩ := rfl

/-- Swapping `u` and `v` sends `u` to the old label of `v`. -/
@[simp, grind =] theorem swapVertices_labeling_apply_left (s : ToricState V) (u v : V) :
    (s.swapVertices u v).labeling u = s.labeling v := by simp [swapVertices]

/-- Swapping `u` and `v` sends `v` to the old label of `u`. -/
@[simp, grind =] theorem swapVertices_labeling_apply_right (s : ToricState V) (u v : V) :
    (s.swapVertices u v).labeling v = s.labeling u := by simp [swapVertices]

/-- Swapping `u` and `v` preserves the label of any vertex distinct from both `u` and `v`. -/
@[simp, grind =] theorem swapVertices_labeling_apply_of_ne (s : ToricState V) {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) : (s.swapVertices u v).labeling w = s.labeling w :=
  Equiv.swap_apply_of_ne_of_ne (s.labeling.injective.ne hwu) (s.labeling.injective.ne hwv)

/-- Swapping a vertex with itself leaves the state unchanged. -/
@[simp, grind =] theorem swapVertices_self (s : ToricState V) (u : V) :
    s.swapVertices u u = s := by ext w <;> simp [swapVertices]

/-- Swapping `u` and `v` is symmetric in `u` and `v`. -/
theorem swapVertices_symm (s : ToricState V) (u v : V) :
    s.swapVertices u v = s.swapVertices v u := by ext w <;> simp [swapVertices, Equiv.swap_comm]

/-- Swapping `u` and `v` twice restores the original state. -/
@[simp, grind =] theorem swapVertices_swapVertices (s : ToricState V) (u v : V) :
    (s.swapVertices u v).swapVertices u v = s := by ext w <;> simp [swapVertices, Equiv.swap_comm]

/-- `swapVertices` preserves the active label `s.label`. -/
@[simp, grind =] theorem swapVertices_label (s : ToricState V) (u v : V) :
    (s.swapVertices u v).label = s.label := rfl

/-- Cyclic shift of a toric state: rotate all labels and the active label one step clockwise. -/
def cyc (s : ToricState V) : ToricState V :=
  ⟨s.labeling.trans (finRotate (Fintype.card V)), s.nextLabel⟩

/-- Definitional expansion of `ToricState.cyc`. -/
theorem cyc_def (s : ToricState V) :
    s.cyc = ⟨s.labeling.trans (finRotate (Fintype.card V)), s.nextLabel⟩ := rfl

/-- Cyclic shift packaged as an equivalence on `ToricState V`. -/
def cycEquiv : ToricState V ≃ ToricState V where
  toFun := cyc
  invFun s := ⟨s.labeling.trans (finRotate (Fintype.card V)).symm, s.prevLabel⟩
  left_inv s := by have := s.neZeroCard; apply ToricState.ext <;> [ext v; skip] <;> simp [cyc]
  right_inv s := by have := s.neZeroCard; apply ToricState.ext <;> [ext v; skip] <;> simp [cyc]

/-- Evaluating the labeling of `s.cyc` at `v` applies `finRotate (Fintype.card V)`. -/
@[simp, grind =] theorem cyc_labeling_apply (s : ToricState V) (v : V) :
    s.cyc.labeling v = finRotate (Fintype.card V) (s.labeling v) := rfl

/-- The active label of `s.cyc` is `s.nextLabel`. -/
@[simp, grind =] theorem cyc_label (s : ToricState V) : s.cyc.label = s.nextLabel := rfl

/-- Cyclic shift preserves the coin location `s.coin`. -/
@[simp, grind =] theorem cyc_coin (s : ToricState V) : s.cyc.coin = s.coin := by
  simp only [coin, cyc, Equiv.symm_trans_apply]; rw [← finRotate_label, Equiv.symm_apply_apply]

/-- Cyclic shift preserves the next-coin location `s.nextCoin`. -/
@[simp, grind =] theorem cyc_nextCoin (s : ToricState V) : s.cyc.nextCoin = s.nextCoin := by
  have := s.neZeroCard; simp only [nextCoin, cyc]; rw [Equiv.symm_trans_apply]
  have hnl : (ToricState.mk (s.labeling.trans (finRotate (Fintype.card V)))
      s.nextLabel).nextLabel = finRotate (Fintype.card V) s.nextLabel := by simp
  rw [hnl, Equiv.symm_apply_apply]

/-- Iterating `ToricState.cyc` `k` times rotates every vertex label by `(finRotate _)^[k]`. -/
theorem cyc_iterate_labeling_apply (s : ToricState V) (k : ℕ) (v : V) :
    (cyc^[k] s).labeling v = (finRotate (Fintype.card V))^[k] (s.labeling v) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      cyc_labeling_apply]

/-- Iterating `ToricState.cyc` `k` times rotates the active label by `(finRotate _)^[k]`. -/
theorem cyc_iterate_label (s : ToricState V) (k : ℕ) :
    (cyc^[k] s).label = (finRotate (Fintype.card V))^[k] s.label := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, cyc_label,
      finRotate_label]

/-- Iterating `ToricState.cyc` `Fintype.card V` times returns to `s`. -/
theorem cyc_iterate_card (s : ToricState V) : cyc^[Fintype.card V] s = s := by
  have hrot : ∀ i : Fin (Fintype.card V),
      (finRotate (Fintype.card V))^[Fintype.card V] i = i := fun i ↦ by
    have hpow : (finRotate (Fintype.card V))^[Fintype.card V] i =
        ((finRotate (Fintype.card V)) ^ Fintype.card V) i := by simp [Equiv.Perm.coe_pow]
    rw [hpow]; ext; rw [Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  ext v <;> [rw [cyc_iterate_labeling_apply, hrot]; rw [cyc_iterate_label, hrot]]

end Basic

section Transport

variable {V W X : Type*} [Fintype V] [Fintype W] [Fintype X]

/-- Transport a `ToricState V` along a bijection `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (s : ToricState V) : ToricState W where
  labeling := e.symm.trans (s.labeling.trans (finCongr (Fintype.card_congr e)))
  label := finCongr (Fintype.card_congr e) s.label

/-- Definitional expansion of `ToricState.mapEquiv`. -/
theorem mapEquiv_def (e : V ≃ W) (s : ToricState V) :
    s.mapEquiv e = ⟨e.symm.trans (s.labeling.trans (finCongr (Fintype.card_congr e))),
      finCongr (Fintype.card_congr e) s.label⟩ := rfl

/-- Evaluation of the transported labeling `(s.mapEquiv e).labeling`. -/
@[simp] theorem mapEquiv_labeling (e : V ≃ W) (s : ToricState V) (w : W) :
    (s.mapEquiv e).labeling w = finCongr (Fintype.card_congr e) (s.labeling (e.symm w)) := rfl

/-- Active label of `s.mapEquiv e`. -/
@[simp] theorem mapEquiv_label (e : V ≃ W) (s : ToricState V) :
    (s.mapEquiv e).label = finCongr (Fintype.card_congr e) s.label := rfl

/-- Transport along `e` sends `s.coin` to `e s.coin`. -/
@[simp] theorem mapEquiv_coin (e : V ≃ W) (s : ToricState V) : (s.mapEquiv e).coin = e s.coin := by
  simp [coin, mapEquiv]

private lemma finCongr_nextLabel (e : V ≃ W) (s : ToricState V) :
    (s.mapEquiv e).nextLabel = finCongr (Fintype.card_congr e) s.nextLabel := by
  ext; simp [nextLabel, Fintype.card_congr e]

/-- Transport along `e` sends `s.nextCoin` to `e s.nextCoin`. -/
@[simp] theorem mapEquiv_nextCoin (e : V ≃ W) (s : ToricState V) :
    (s.mapEquiv e).nextCoin = e s.nextCoin := by
  simp only [nextCoin, finCongr_nextLabel]; simp [mapEquiv]

/-- Transporting along `Equiv.refl V` is the identity on `ToricState V`. -/
@[simp] theorem mapEquiv_refl (s : ToricState V) : s.mapEquiv (Equiv.refl V) = s := by
  ext v <;> rfl

/-- Transporting along `e₁.trans e₂` equals sequential transport along `e₁` then `e₂`. -/
theorem mapEquiv_trans (e₁ : V ≃ W) (e₂ : W ≃ X) (s : ToricState V) :
    (s.mapEquiv e₁).mapEquiv e₂ = s.mapEquiv (e₁.trans e₂) := by ext x <;> simp

/-- Transporting commutes with `ToricState.cyc`. -/
theorem mapEquiv_cyc (e : V ≃ W) (s : ToricState V) : s.cyc.mapEquiv e = (s.mapEquiv e).cyc := by
  have h1 : NeZero (Fintype.card V) := s.neZeroCard
  have h2 : NeZero (Fintype.card W) := (s.mapEquiv e).neZeroCard
  apply ToricState.ext
  · ext w; simp [finRotate_apply, Fin.val_add, Fintype.card_congr e]
  · rw [mapEquiv_label, cyc_label, cyc_label, finCongr_nextLabel]

private lemma equiv_swap_apply_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b x : α) : Equiv.swap (e a) (e b) (e x) = e (Equiv.swap a b x) := by
  by_cases hxa : x = a
  · subst hxa; simp
  · by_cases hxb : x = b
    · subst hxb; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne hxa) (e.injective.ne hxb),
        Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Transporting commutes with `ToricState.swapVertices`. -/
theorem mapEquiv_swapVertices (e : V ≃ W) (s : ToricState V) (u v : V) :
    (s.swapVertices u v).mapEquiv e = (s.mapEquiv e).swapVertices (e u) (e v) := by
  apply ToricState.ext
  · ext w; simp only [mapEquiv_labeling, swapVertices, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact congrArg Fin.val (equiv_swap_apply_eq (finCongr (Fintype.card_congr e))
      (s.labeling u) (s.labeling v) (s.labeling (e.symm w))).symm
  · rfl

end Transport

end ToricState

/-- The cardinality of `ToricState V` is `(Fintype.card V)! * Fintype.card V`. -/
theorem card_toricState (V : Type*) [Fintype V] :
    Fintype.card (ToricState V) = Nat.factorial (Fintype.card V) * Fintype.card V := by
  classical
  rw [Fintype.card_congr (ToricState.equivProd V), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_equiv (Fintype.equivFin V)]

section PromotionDef

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The coin moves from `u` to `v` at state `s` in `G` if `s.coin = u`, `s.nextCoin = v`, and
`G.Adj u v`. -/
def ToricState.MovesTo (s : ToricState V) (u v : V) : Prop :=
  s.coin = u ∧ s.nextCoin = v ∧ G.Adj u v

/-- Definitional expansion of `ToricState.MovesTo`. -/
theorem ToricState.movesTo_def (s : ToricState V) (u v : V) :
    s.MovesTo G u v = (s.coin = u ∧ s.nextCoin = v ∧ G.Adj u v) := rfl

/-- Logical characterization of `ToricState.MovesTo`. -/
@[simp, grind =] theorem ToricState.movesTo_iff (s : ToricState V) (u v : V) :
    s.MovesTo G u v ↔ s.coin = u ∧ s.nextCoin = v ∧ G.Adj u v := Iff.rfl

variable [DecidableRel G.Adj]

/-- The **toric promotion** map on `ToricState V` induced by a simple graph `G`: if `s.coin` and
`s.nextCoin` are adjacent in `G`, advance the active label while keeping the labeling fixed;
otherwise swap the labels `s.label` and `s.nextLabel` and advance the active label. -/
def toricPromotion (s : ToricState V) : ToricState V :=
  if G.Adj s.coin s.nextCoin then ⟨s.labeling, s.nextLabel⟩
  else ⟨s.labeling.trans (Equiv.swap s.label s.nextLabel), s.nextLabel⟩

/-- Definitional expansion of `SimpleGraph.toricPromotion`. -/
theorem toricPromotion_def (s : ToricState V) :
    G.toricPromotion s = if G.Adj s.coin s.nextCoin then ⟨s.labeling, s.nextLabel⟩
      else ⟨s.labeling.trans (Equiv.swap s.label s.nextLabel), s.nextLabel⟩ := rfl

/-- When `s.coin` and `s.nextCoin` are adjacent in `G`, `G.toricPromotion s` advances only the
active label. -/
theorem toricPromotion_eq_of_adj (s : ToricState V) (h : G.Adj s.coin s.nextCoin) :
    G.toricPromotion s = s.advanceLabel := by simp [toricPromotion, h, ToricState.advanceLabel]

/-- When `s.coin` and `s.nextCoin` are not adjacent in `G`, `G.toricPromotion s` swaps the
labels `s.label` and `s.nextLabel` and advances the active label. -/
theorem toricPromotion_eq_of_not_adj (s : ToricState V) (h : ¬ G.Adj s.coin s.nextCoin) :
    G.toricPromotion s = ⟨s.labeling.trans (Equiv.swap s.label s.nextLabel), s.nextLabel⟩ := by
  simp [toricPromotion, h]

/-- When `s.coin` and `s.nextCoin` are adjacent in `G`, the coin moves to `s.nextCoin`. -/
theorem toricPromotion_coin_of_adj (s : ToricState V) (h : G.Adj s.coin s.nextCoin) :
    (G.toricPromotion s).coin = s.nextCoin := by
  rw [toricPromotion_eq_of_adj G s h, ToricState.advanceLabel_coin]

/-- When `s.coin` and `s.nextCoin` are not adjacent in `G`, the coin stays on `s.coin`. -/
theorem toricPromotion_coin_of_not_adj (s : ToricState V) (h : ¬ G.Adj s.coin s.nextCoin) :
    (G.toricPromotion s).coin = s.coin := by
  rw [toricPromotion_eq_of_not_adj G s h]; simp [ToricState.coin]

/-- Toric promotion always advances the active label to `s.nextLabel`. -/
@[simp] theorem toricPromotion_label (s : ToricState V) :
    (G.toricPromotion s).label = s.nextLabel := by
  by_cases h : G.Adj s.coin s.nextCoin <;> simp [toricPromotion, h]

/-- When `s.coin` and `s.nextCoin` are adjacent in `G`, toric promotion preserves `s.labeling`. -/
theorem toricPromotion_labeling_of_adj (s : ToricState V) (h : G.Adj s.coin s.nextCoin) :
    (G.toricPromotion s).labeling = s.labeling := by
  rw [toricPromotion_eq_of_adj G s h, ToricState.advanceLabel_labeling]

/-- When `s.coin` and `s.nextCoin` are not adjacent in `G`, toric promotion composes
`s.labeling` with `Equiv.swap s.label s.nextLabel`. -/
theorem toricPromotion_labeling_of_not_adj (s : ToricState V) (h : ¬ G.Adj s.coin s.nextCoin) :
    (G.toricPromotion s).labeling = s.labeling.trans (Equiv.swap s.label s.nextLabel) := by
  rw [toricPromotion_eq_of_not_adj G s h]

/-- If the coin moves from `u` to `v` at `s`, then the coin after promotion is at `v`. -/
theorem ToricState.MovesTo.toricPromotion_coin {s : ToricState V} {u v : V} (h : s.MovesTo G u v) :
    (G.toricPromotion s).coin = v := by
  rcases h with ⟨hcoin, rfl, hadj⟩; exact toricPromotion_coin_of_adj G s (hcoin.symm ▸ hadj)

/-- If the coin moves from `u` to `v` at `s`, then `G.toricPromotion s = s.advanceLabel`. -/
theorem ToricState.MovesTo.toricPromotion_eq {s : ToricState V} {u v : V} (h : s.MovesTo G u v) :
    G.toricPromotion s = s.advanceLabel := by
  rcases h with ⟨rfl, rfl, hadj⟩; exact toricPromotion_eq_of_adj G s hadj

/-- The orbit length of `s` under `G.toricPromotion`, defined as its minimal period. -/
noncomputable def toricOrbitLength (s : ToricState V) : ℕ :=
  Function.minimalPeriod G.toricPromotion s

/-- Definitional expansion of `SimpleGraph.toricOrbitLength`. -/
theorem toricOrbitLength_def (s : ToricState V) :
    G.toricOrbitLength s = Function.minimalPeriod G.toricPromotion s := rfl

end PromotionDef

end StateAndOperations

/-! ### 2. Bijectivity, Equivariance, and Complete Graphs -/

section BasicProperties

section OrbitAndEquiv

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Toric promotion packaged as a permutation of `ToricState V`. -/
def toricPromotionEquiv : Equiv.Perm (ToricState V) where
  toFun := G.toricPromotion
  invFun s := if G.Adj (s.labeling.symm s.prevLabel) s.coin then ⟨s.labeling, s.prevLabel⟩
    else ⟨s.labeling.trans (Equiv.swap s.prevLabel s.label), s.prevLabel⟩
  left_inv s := by
    by_cases h : G.Adj s.coin s.nextCoin
    · rw [toricPromotion_eq_of_adj G s h]; dsimp only [ToricState.advanceLabel]
      rw [s.prevLabel_nextLabel]
      change (if G.Adj s.coin s.nextCoin then ⟨s.labeling, s.label⟩
        else ⟨s.labeling.trans (Equiv.swap s.label s.nextLabel), s.label⟩) = s
      split_ifs; ext v <;> rfl
    · rw [toricPromotion_eq_of_not_adj G s h]
      set s' : ToricState V := ⟨s.labeling.trans (Equiv.swap s.label s.nextLabel), s.nextLabel⟩
      have hp : s'.prevLabel = s.label := s.prevLabel_nextLabel
      have hnadj : ¬ G.Adj (s'.labeling.symm s'.prevLabel) s'.coin := by
        simpa [s', hp, ToricState.nextCoin, ToricState.coin, G.adj_comm] using h
      dsimp only; split_ifs; apply ToricState.ext <;> [ext v; exact hp]; simp [s', hp]
  right_inv s := by
    dsimp only; by_cases h : G.Adj (s.labeling.symm s.prevLabel) s.coin
    · split_ifs; set s' : ToricState V := ⟨s.labeling, s.prevLabel⟩
      have hn : s'.nextLabel = s.label := s.nextLabel_prevLabel
      have hnc : s'.nextCoin = s.coin := by rw [ToricState.nextCoin, hn]; rfl
      rw [toricPromotion_eq_of_adj G s' (by rwa [hnc])]; apply ToricState.ext <;> [rfl; simp [s']]
    · split_ifs
      set s' : ToricState V := ⟨s.labeling.trans (Equiv.swap s.prevLabel s.label), s.prevLabel⟩
      have hn : s'.nextLabel = s.label := s.nextLabel_prevLabel
      have hnadj : ¬ G.Adj s'.coin s'.nextCoin := by
        simpa [s', hn, ToricState.coin, ToricState.nextCoin, G.adj_comm] using h
      rw [toricPromotion_eq_of_not_adj G s' hnadj]
      apply ToricState.ext <;> [ext v; exact hn]; simp [s', hn]

@[simp] theorem toricPromotionEquiv_apply (s : ToricState V) :
    G.toricPromotionEquiv s = G.toricPromotion s := rfl

/-- `G.toricPromotion` is bijective on `ToricState V`. -/
theorem toricPromotion_bijective : Function.Bijective G.toricPromotion :=
  G.toricPromotionEquiv.bijective

/-- Every state has strictly positive orbit length under toric promotion. -/
theorem toricOrbitLength_pos (s : ToricState V) : 0 < G.toricOrbitLength s :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (G.toricPromotion_bijective.injective.mem_periodicPts s)

/-- Iterating `G.toricPromotion` `G.toricOrbitLength s` times returns `s`. -/
theorem iterate_toricOrbitLength (s : ToricState V) :
    G.toricPromotion^[G.toricOrbitLength s] s = s := Function.iterate_minimalPeriod

/-- `G.toricPromotion^[k] s = s` if and only if `G.toricOrbitLength s` divides `k`. -/
theorem toricOrbitLength_dvd_iff_iterate_eq (s : ToricState V) (k : ℕ) :
    G.toricOrbitLength s ∣ k ↔ G.toricPromotion^[k] s = s :=
  Function.isPeriodicPt_iff_minimalPeriod_dvd.symm

/-- If `k > 0` and `G.toricPromotion^[k] s = s`, then `G.toricOrbitLength s ≤ k`. -/
theorem toricOrbitLength_le_of_iterate_eq {s : ToricState V} {k : ℕ} (hk : 0 < k)
    (h : G.toricPromotion^[k] s = s) : G.toricOrbitLength s ≤ k :=
  Function.IsPeriodicPt.minimalPeriod_le hk h

/-- If `k > 0` is the first return time of `s` under `G.toricPromotion`, `toricOrbitLength = k`. -/
theorem toricOrbitLength_eq_of_first_return {s : ToricState V} {k : ℕ} (hk : 0 < k)
    (hreturn : G.toricPromotion^[k] s = s)
    (hmin : ∀ m, 0 < m → m < k → G.toricPromotion^[m] s ≠ s) : G.toricOrbitLength s = k := by
  refine le_antisymm (G.toricOrbitLength_le_of_iterate_eq hk hreturn) ?_
  by_contra! hlt
  exact hmin (G.toricOrbitLength s) (G.toricOrbitLength_pos s) hlt (G.iterate_toricOrbitLength s)

/-- All states on an orbit have the same orbit length. -/
theorem toricOrbitLength_toricPromotion (s : ToricState V) :
    G.toricOrbitLength (G.toricPromotion s) = G.toricOrbitLength s :=
  Function.minimalPeriod_apply_iterate (G.toricPromotion_bijective.injective.mem_periodicPts s) 1

/-- Every iterate `G.toricPromotion^[k] s` has the same orbit length as `s`. -/
theorem toricOrbitLength_iterate (s : ToricState V) (k : ℕ) :
    G.toricOrbitLength (G.toricPromotion^[k] s) = G.toricOrbitLength s :=
  Function.minimalPeriod_apply_iterate (G.toricPromotion_bijective.injective.mem_periodicPts s) k

/-- Toric promotion commutes with cyclic shift `ToricState.cyc`. -/
theorem toricPromotion_cyc (s : ToricState V) :
    G.toricPromotion s.cyc = (G.toricPromotion s).cyc := by
  have := s.neZeroCard
  by_cases h : G.Adj s.coin s.nextCoin
  · have hcyc : G.Adj s.cyc.coin s.cyc.nextCoin := by simpa using h
    rw [toricPromotion_eq_of_adj G s.cyc hcyc, toricPromotion_eq_of_adj G s h]
    ext v <;> simp [ToricState.advanceLabel, ToricState.cyc]
  · have hcyc : ¬ G.Adj s.cyc.coin s.cyc.nextCoin := by simpa using h
    rw [toricPromotion_eq_of_not_adj G s.cyc hcyc, toricPromotion_eq_of_not_adj G s h]
    have hnl : s.cyc.nextLabel = finRotate (Fintype.card V) s.nextLabel := by simp
    apply ToricState.ext
    · ext v; simp only [ToricState.cyc_labeling_apply, Equiv.trans_apply, ToricState.cyc_label,
        hnl]
      rw [← s.finRotate_label, ToricState.equiv_swap_apply_eq (finRotate (Fintype.card V))]
    · simp [ToricState.cyc]

/-- Iterated toric promotion commutes with `ToricState.cyc`. -/
theorem toricPromotion_iterate_cyc (s : ToricState V) (k : ℕ) :
    G.toricPromotion^[k] s.cyc = (G.toricPromotion^[k] s).cyc := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      G.toricPromotion_cyc, ih]

/-- Cyclic shift preserves orbit length. -/
theorem toricOrbitLength_cyc (s : ToricState V) :
    G.toricOrbitLength s.cyc = G.toricOrbitLength s := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [toricOrbitLength_dvd_iff_iterate_eq, G.toricPromotion_iterate_cyc,
      G.iterate_toricOrbitLength]
  · rw [toricOrbitLength_dvd_iff_iterate_eq]
    have h := G.iterate_toricOrbitLength s.cyc; rw [G.toricPromotion_iterate_cyc] at h
    exact ToricState.cycEquiv.injective h

end OrbitAndEquiv

section IsoAndComplete

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Graph isomorphisms intertwine toric promotion via `ToricState.mapEquiv`. -/
theorem Iso.toricPromotion_mapEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (s : ToricState V) :
    H.toricPromotion (s.mapEquiv e.toEquiv) = (G.toricPromotion s).mapEquiv e.toEquiv := by
  have h1 : NeZero (Fintype.card V) := s.neZeroCard
  have h2 : NeZero (Fintype.card W) := (s.mapEquiv e.toEquiv).neZeroCard
  by_cases h : G.Adj s.coin s.nextCoin
  · have h' : H.Adj (s.mapEquiv e.toEquiv).coin (s.mapEquiv e.toEquiv).nextCoin := by
      simpa [e.map_rel_iff] using h
    rw [toricPromotion_eq_of_adj H _ h', toricPromotion_eq_of_adj G s h]
    ext w <;> simp [ToricState.advanceLabel, ToricState.nextLabel, Fintype.card_congr e.toEquiv]
  · have h' : ¬ H.Adj (s.mapEquiv e.toEquiv).coin (s.mapEquiv e.toEquiv).nextCoin := by
      simpa [e.map_rel_iff] using h
    rw [toricPromotion_eq_of_not_adj H _ h', toricPromotion_eq_of_not_adj G s h]
    have hnl : (s.mapEquiv e.toEquiv).nextLabel =
        finCongr (Fintype.card_congr e.toEquiv) s.nextLabel := by
      ext; simp [ToricState.nextLabel, Fintype.card_congr e.toEquiv]
    ext w
    · simp only [ToricState.mapEquiv_labeling, Equiv.trans_apply, hnl, ToricState.mapEquiv_label]
      rw [ToricState.equiv_swap_apply_eq (finCongr (Fintype.card_congr e.toEquiv))]
    · simp [ToricState.nextLabel, Fintype.card_congr e.toEquiv]

/-- Graph isomorphisms preserve toric promotion orbit length. -/
theorem Iso.toricOrbitLength_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (s : ToricState V) :
    H.toricOrbitLength (s.mapEquiv e.toEquiv) = G.toricOrbitLength s := by
  have hiter : ∀ k : ℕ, H.toricPromotion^[k] (s.mapEquiv e.toEquiv) =
      (G.toricPromotion^[k] s).mapEquiv e.toEquiv := fun k ↦ by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        e.toricPromotion_mapEquiv, ih]
  have hinj : Function.Injective (ToricState.mapEquiv (V := V) (W := W) e.toEquiv) := fun _ _ h ↦
    by simpa [ToricState.mapEquiv_trans] using congrArg (ToricState.mapEquiv e.toEquiv.symm) h
  refine Nat.dvd_antisymm ?_ ?_
  · rw [toricOrbitLength_dvd_iff_iterate_eq, hiter, iterate_toricOrbitLength]
  · rw [toricOrbitLength_dvd_iff_iterate_eq]
    have h := iterate_toricOrbitLength H (s.mapEquiv e.toEquiv); rw [hiter] at h; exact hinj h

/-- On a complete graph `⊤ : SimpleGraph V`, every toric orbit has length `Fintype.card V`. -/
theorem toricOrbitLength_top [DecidableRel (⊤ : SimpleGraph V).Adj] (s : ToricState V) :
    (⊤ : SimpleGraph V).toricOrbitLength s = Fintype.card V := by
  rcases eq_or_ne (Fintype.card V) 1 with h1 | hne
  · have hns : s.nextLabel = s.label :=
      @Subsingleton.elim _ (ToricState.fin_subsingleton_of_card_one h1) _ _
    have hret : (⊤ : SimpleGraph V).toricPromotion^[1] s = s := by
      apply ToricState.ext
      · ext v; simp only [Function.iterate_one, toricPromotion]; split_ifs <;> simp [hns]
      · simp [hns]
    rw [h1]; exact toricOrbitLength_eq_of_first_return _ one_pos hret (fun m hm hlt ↦ by omega)
  · have h2 : 2 ≤ Fintype.card V := by have := s.label.pos; omega
    have hstep : ∀ (x : ToricState V), (⊤ : SimpleGraph V).toricPromotion x = x.advanceLabel :=
      fun x ↦ toricPromotion_eq_of_adj _ x ((top_adj _ _).mpr (x.coin_ne_nextCoin h2))
    have hiter : ∀ k (x : ToricState V), (⊤ : SimpleGraph V).toricPromotion^[k] x =
        ⟨x.labeling, (finRotate (Fintype.card V))^[k] x.label⟩ := fun k ↦ by
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, ih]
        ext v <;> [rfl; rw [ToricState.advanceLabel_label, ← x.finRotate_label]]
    have hpow : ∀ k (i : Fin (Fintype.card V)),
        ((finRotate (Fintype.card V))^[k] i).val = (i.val + k) % Fintype.card V := fun k i ↦ by
      rw [show (finRotate (Fintype.card V))^[k] i = ((finRotate (Fintype.card V)) ^ k) i by
        simp [Equiv.Perm.coe_pow], Fin.coe_finRotate_pow]
    refine toricOrbitLength_eq_of_first_return _ s.label.pos ?_ ?_
    · rw [hiter]; ext v <;> [rfl; rw [hpow, Nat.add_mod_right, Nat.mod_eq_of_lt s.label.isLt]]
    · intro m hm hlt heq
      rw [hiter] at heq; have hlbl := congrArg (fun x : ToricState V ↦ x.label.val) heq
      dsimp only at hlbl; rw [hpow] at hlbl
      have hcong : s.label.val + m ≡ s.label.val + 0 [MOD Fintype.card V] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt s.label.isLt] using hlbl
      exact Nat.not_dvd_of_pos_of_lt hm hlt
        (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' s.label.val hcong))

end IsoAndComplete

end BasicProperties

/-! ### 3. Universal-Cover Displacement and Component Non-Crossing -/

section Displacement

section CumDisp

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Single-step integer displacement on the universal cover `ℤ` of `Fin (Fintype.card V)` at
vertex `v`: `+1` for `s.coin` and `-1` for `s.nextCoin` when non-adjacent, else `0`. -/
def ToricState.stepDelta (s : ToricState V) (v : V) : ℤ :=
  if G.Adj s.coin s.nextCoin then 0
  else (if v = s.coin then 1 else 0) - (if v = s.nextCoin then 1 else 0)

/-- Definitional expansion of `ToricState.stepDelta`. -/
theorem ToricState.stepDelta_def (s : ToricState V) (v : V) : s.stepDelta G v =
    if G.Adj s.coin s.nextCoin then 0
    else (if v = s.coin then 1 else 0) - (if v = s.nextCoin then 1 else 0) := rfl

/-- Total signed step displacement of vertex `v` over `t` steps of toric promotion on `G`. -/
def stepDisp (s : ToricState V) (t : ℕ) (v : V) : ℤ :=
  match t with | 0 => 0 | t + 1 => stepDisp s t v + (G.toricPromotion^[t] s).stepDelta G v

/-- Step displacement at time `0` is `0`. -/
@[simp] theorem stepDisp_zero (s : ToricState V) (v : V) : stepDisp G s 0 v = 0 := rfl

/-- One-step recurrence for `stepDisp`. -/
theorem stepDisp_succ (s : ToricState V) (t : ℕ) (v : V) :
    stepDisp G s (t + 1) v = stepDisp G s t v + (G.toricPromotion^[t] s).stepDelta G v := rfl

/-- Additivity of `stepDisp` in the step count. -/
theorem stepDisp_add (s : ToricState V) (t₁ t₂ : ℕ) (v : V) :
    stepDisp G s (t₁ + t₂) v = stepDisp G s t₁ v + stepDisp G (G.toricPromotion^[t₁] s) t₂ v := by
  induction t₂ with
  | zero => simp
  | succ t₂ ih => rw [← Nat.add_assoc, stepDisp_succ, ih, stepDisp_succ,
      ← Function.iterate_add_apply, Nat.add_comm t₁ t₂, Function.iterate_add_apply, add_assoc]

/-- Universal-cover cumulative coordinate of vertex `v` at time `t` under `G.toricPromotion`. -/
def cumDisp (s : ToricState V) (t : ℕ) (v : V) : ℤ := (s.labeling v).val + stepDisp G s t v

/-- Definitional expansion of `SimpleGraph.cumDisp`. -/
theorem cumDisp_def (s : ToricState V) (t : ℕ) (v : V) :
    cumDisp G s t v = (s.labeling v).val + stepDisp G s t v := rfl

/-- Cumulative displacement at time `0` equals `(s.labeling v).val`. -/
@[simp] theorem cumDisp_zero (s : ToricState V) (v : V) :
    cumDisp G s 0 v = (s.labeling v).val := by simp [cumDisp]

/-- One-step recurrence for `cumDisp`. -/
theorem cumDisp_succ (s : ToricState V) (t : ℕ) (v : V) :
    cumDisp G s (t + 1) v = cumDisp G s t v + (G.toricPromotion^[t] s).stepDelta G v := by
  simp [cumDisp, stepDisp_succ, add_assoc]

/-- Splitting `cumDisp` at intermediate time `t₁`. -/
theorem cumDisp_add (s : ToricState V) (t₁ t₂ : ℕ) (v : V) :
    cumDisp G s (t₁ + t₂) v = cumDisp G s t₁ v + stepDisp G (G.toricPromotion^[t₁] s) t₂ v := by
  simp [cumDisp, stepDisp_add, add_assoc]

/-- Modulo `Fintype.card V`, `cumDisp G s t v` recovers the vertex label at time `t`. -/
theorem cumDisp_mod_card_eq_labeling (s : ToricState V) (t : ℕ) (v : V) :
    cumDisp G s t v % (Fintype.card V : ℤ) = ((G.toricPromotion^[t] s).labeling v).val := by
  induction t with
  | zero =>
    rw [cumDisp_zero, Function.iterate_zero_apply]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (s.labeling v).isLt)
  | succ t ih =>
    set s' := G.toricPromotion^[t] s
    have hlt := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (s'.labeling v).isLt)
    rw [cumDisp_succ, ← Int.emod_add_emod, ih, Function.iterate_succ_apply']
    change (((s'.labeling v).val : ℤ) + s'.stepDelta G v) % (Fintype.card V : ℤ) = _
    by_cases hadj : G.Adj s'.coin s'.nextCoin
    · rw [toricPromotion_labeling_of_adj G s' hadj]; simpa [ToricState.stepDelta, hadj] using hlt
    · rw [toricPromotion_labeling_of_not_adj G s' hadj]
      by_cases hcn : s'.coin = s'.nextCoin
      · have hlbl : s'.label = s'.nextLabel := s'.labeling.symm.injective hcn
        rw [show s'.stepDelta G v = 0 by simp [ToricState.stepDelta, hcn], add_zero, hlbl]
        simpa [Equiv.swap_self] using hlt
      · by_cases hvc : v = s'.coin
        · subst hvc; rw [show s'.stepDelta G s'.coin = 1 by simp [ToricState.stepDelta, hadj, hcn]]
          simp only [Equiv.trans_apply, ToricState.labeling_coin, Equiv.swap_apply_left,
            ToricState.nextLabel]; norm_cast
        · by_cases hvn : v = s'.nextCoin
          · subst hvn
            have hnl : ((s'.nextLabel.val : ℕ) : ℤ) =
                ((s'.label.val : ℕ) + 1 : ℤ) % (Fintype.card V : ℤ) := by
              simp only [ToricState.nextLabel]; norm_cast
            rw [show s'.stepDelta G s'.nextCoin = -1 by simp [ToricState.stepDelta, hadj, hvc],
              Equiv.trans_apply, ToricState.labeling_nextCoin, Equiv.swap_apply_right, hnl,
              Int.emod_add_emod, show ((s'.label.val : ℤ) + 1 + (-1)) = s'.label.val by omega]
            exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr s'.label.isLt)
          · rw [show s'.stepDelta G v = 0 by simp [ToricState.stepDelta, hadj, hvc, hvn], add_zero,
              Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ hvc (s'.labeling.injective (by simpa using h)))
                (fun h ↦ hvn (s'.labeling.injective (by simpa using h)))]; exact hlt

/-- If `v` does not hold the coin at time `k`, then `cumDisp` at `v` cannot increase at step `k`. -/
theorem cumDisp_succ_le_of_coin_ne (s : ToricState V) {k : ℕ} {v : V}
    (hv : (G.toricPromotion^[k] s).coin ≠ v) : cumDisp G s (k + 1) v ≤ cumDisp G s k v := by
  rw [cumDisp_succ]; have hsd : (G.toricPromotion^[k] s).stepDelta G v ≤ 0 := by
    rw [ToricState.stepDelta_def]
    split_ifs with _ hvc _ <;> first | exact absurd hvc.symm hv | omega
  omega

/-- If `v` never holds the coin during `0, ..., t - 1`, `cumDisp G s t v ≤ cumDisp G s 0 v`. -/
theorem cumDisp_anti_of_never_coin (s : ToricState V) {t : ℕ} {v : V}
    (hv : ∀ k < t, (G.toricPromotion^[k] s).coin ≠ v) : cumDisp G s t v ≤ cumDisp G s 0 v := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact le_trans (cumDisp_succ_le_of_coin_ne G s (hv t (Nat.lt_succ_self t)))
      (ih fun k hk ↦ hv k (Nat.lt_trans hk (Nat.lt_succ_self t)))

omit [DecidableEq V] G [DecidableRel G.Adj] in
private lemma emod_sub_bounds (s : ToricState V) {u v : V} (huv : u ≠ v) :
    let N : ℤ := Fintype.card V
    let r : ℤ := (((s.labeling u).val : ℤ) - ((s.labeling v).val : ℤ)) % N
    2 ≤ N ∧ 1 ≤ r ∧ r ≤ N - 1 ∧
      (u = s.coin → (r = N - 1 ↔ v = s.nextCoin)) ∧
      (v = s.nextCoin → (r = N - 1 ↔ u = s.coin)) ∧
      (u = s.nextCoin → (r = 1 ↔ v = s.coin)) ∧
      (v = s.coin → (r = 1 ↔ u = s.nextCoin)) := by
  intro N r; have hN : 2 ≤ N := Int.ofNat_le.mpr (Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩)
  set a : ℤ := ((s.labeling u).val : ℤ); set b : ℤ := ((s.labeling v).val : ℤ)
  have haN : 0 ≤ a ∧ a < N := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (s.labeling u).isLt⟩
  have hbN : 0 ≤ b ∧ b < N := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (s.labeling v).isLt⟩
  have hab : a ≠ b := fun h ↦ huv (s.labeling.injective (Fin.ext (Int.natCast_inj.mp h)))
  have hr_eq : r = if b < a then a - b else a - b + N := by
    dsimp only [r]; split_ifs with hba
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right (a - b) N]; exact Int.emod_eq_of_lt (by omega) (by omega)
  have hLN : 0 ≤ (s.label.val : ℤ) ∧ (s.label.val : ℤ) < N :=
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr s.label.isLt⟩
  have hLnext : ((s.nextLabel.val : ℕ) : ℤ) =
      if (s.label.val : ℤ) + 1 = N then 0 else (s.label.val : ℤ) + 1 := by
    simp only [ToricState.nextLabel]; split_ifs with heq
    · simp [Int.natCast_inj.mp heq]
    · have hlt' : s.label.val + 1 < Fintype.card V := by
        have := s.label.isLt
        have hne : s.label.val + 1 ≠ Fintype.card V := fun h ↦ heq (congrArg Nat.cast h); omega
      rw [Nat.mod_eq_of_lt hlt']; rfl
  have hcoin : ∀ w : V, w = s.coin ↔ ((s.labeling w).val : ℤ) = (s.label.val : ℤ) := fun w ↦
    ⟨by rintro rfl; simp, fun h ↦ s.labeling.injective
      (by rw [s.labeling_coin]; exact Fin.ext (Int.natCast_inj.mp h))⟩
  have hnext : ∀ w : V, w = s.nextCoin ↔
      ((s.labeling w).val : ℤ) = ((s.nextLabel.val : ℕ) : ℤ) := fun w ↦
    ⟨by rintro rfl; simp, fun h ↦ s.labeling.injective
      (by rw [s.labeling_nextCoin]; exact Fin.ext (Int.natCast_inj.mp h))⟩
  refine ⟨hN, by rw [hr_eq]; split_ifs <;> omega, by rw [hr_eq]; split_ifs <;> omega,
    fun hu ↦ by rw [hcoin] at hu; rw [hnext, hr_eq, hLnext]; split_ifs at * <;> omega,
    fun hv ↦ by rw [hnext] at hv; rw [hcoin]; rw [hr_eq, hLnext] at *; split_ifs at * <;> omega,
    fun hu ↦ by rw [hnext] at hu; rw [hcoin]; rw [hr_eq, hLnext] at *; split_ifs at * <;> omega,
    fun hv ↦ by rw [hcoin] at hv; rw [hnext, hr_eq, hLnext]; split_ifs at * <;> omega⟩

private lemma stepDelta_sub_in_range (s : ToricState V) {u v : V} (huv : u ≠ v)
    (h1 : ¬ (s.coin = u ∧ s.nextCoin = v)) (h2 : ¬ (s.coin = v ∧ s.nextCoin = u)) :
    let N : ℤ := Fintype.card V
    let r : ℤ := (((s.labeling u).val : ℤ) - ((s.labeling v).val : ℤ)) % N
    0 ≤ r + (s.stepDelta G u - s.stepDelta G v) ∧
      r + (s.stepDelta G u - s.stepDelta G v) < N := by
  obtain ⟨hN, _, _, huC, hvNC, huNC, hvC⟩ := emod_sub_bounds s huv
  have hcn : s.coin ≠ s.nextCoin := s.coin_ne_nextCoin (Int.ofNat_le.mp hN)
  dsimp only [ToricState.stepDelta]; by_cases hadj : G.Adj s.coin s.nextCoin
  · simp only [hadj, ↓reduceIte]; omega
  · by_cases huc : u = s.coin
    · subst huc; have hvn : v ≠ s.nextCoin := fun h ↦ h1 ⟨rfl, h.symm⟩
      have hrne : _ ≠ (Fintype.card V : ℤ) - 1 := fun hr ↦ hvn ((huC rfl).mp hr)
      simp only [hadj, huv.symm, hvn, hcn, ↓reduceIte]; omega
    · by_cases hvc : v = s.coin
      · subst hvc; have hun : u ≠ s.nextCoin := fun h ↦ h2 ⟨rfl, h.symm⟩
        have hrne : _ ≠ (1 : ℤ) := fun hr ↦ hun ((hvC rfl).mp hr)
        simp only [hadj, huc, hun, hcn, ↓reduceIte]; omega
      · by_cases hun : u = s.nextCoin
        · subst hun; have hrne : _ ≠ (1 : ℤ) := fun hr ↦ hvc ((huNC rfl).mp hr)
          simp only [hadj, hvc, huv.symm, hcn.symm, ↓reduceIte]; omega
        · by_cases hvn : v = s.nextCoin
          · subst hvn; have hrne : _ ≠ (Fintype.card V : ℤ) - 1 := fun hr ↦ huc ((hvNC rfl).mp hr)
            simp only [hadj, huc, hvc, ↓reduceIte]; omega
          · simp only [hadj, huc, hun, hvc, hvn, ↓reduceIte]; omega

/-- Exact one-step change in `(cumDisp G s t u - cumDisp G s t v) / card V` for `u ≠ v`. -/
theorem div_sub_cumDisp_succ (s : ToricState V) (t : ℕ) {u v : V} (huv : u ≠ v) :
    (cumDisp G s (t + 1) u - cumDisp G s (t + 1) v) / (Fintype.card V : ℤ) -
        (cumDisp G s t u - cumDisp G s t v) / (Fintype.card V : ℤ) =
      if (G.toricPromotion^[t] s).coin = u ∧ (G.toricPromotion^[t] s).nextCoin = v ∧
          ¬ G.Adj u v then 1
      else if (G.toricPromotion^[t] s).coin = v ∧ (G.toricPromotion^[t] s).nextCoin = u ∧
          ¬ G.Adj u v then -1
      else 0 := by
  set s' := G.toricPromotion^[t] s; set X : ℤ := cumDisp G s t u; set Y : ℤ := cumDisp G s t v
  set δ : ℤ := s'.stepDelta G u - s'.stepDelta G v
  have hXY : cumDisp G s (t + 1) u - cumDisp G s (t + 1) v = (X - Y) + δ := by
    simp only [X, Y, δ, cumDisp_succ, s']; omega
  set r : ℤ := (((s'.labeling u).val : ℤ) - ((s'.labeling v).val : ℤ)) % (Fintype.card V : ℤ)
  have hr_mod : (X - Y) % (Fintype.card V : ℤ) = r := by
    dsimp only [r, X, Y, s']; rw [Int.sub_emod, cumDisp_mod_card_eq_labeling,
      cumDisp_mod_card_eq_labeling]
  obtain ⟨hN, _, _, huC, _, _, hvC⟩ := emod_sub_bounds s' huv
  have hdiv_step : ((X - Y) + δ) / (Fintype.card V : ℤ) - (X - Y) / (Fintype.card V : ℤ) =
      (r + δ) / (Fintype.card V : ℤ) := by
    have hsplit : (X - Y) + δ = (r + δ) + (Fintype.card V : ℤ) * ((X - Y) / (Fintype.card V : ℤ)) :=
      by have := (Int.emod_add_mul_ediv (X - Y) (Fintype.card V : ℤ)).symm; rw [hr_mod] at this
         omega
    rw [hsplit, Int.add_mul_ediv_left (r + δ) ((X - Y) / (Fintype.card V : ℤ)) (by omega)]; omega
  rw [hXY, hdiv_step]
  have hz : ∀ z : ℤ, 0 ≤ z → z < (Fintype.card V : ℤ) → z / (Fintype.card V : ℤ) = 0 :=
    fun z h0 hlt ↦ Int.ediv_eq_zero_of_lt h0 hlt
  by_cases h1 : s'.coin = u ∧ s'.nextCoin = v
  · rcases h1 with ⟨rfl, rfl⟩; by_cases hadj : G.Adj s'.coin s'.nextCoin
    · rw [show δ = 0 by simp [δ, ToricState.stepDelta, hadj], add_zero, hz r (by omega) (by omega)]
      simp [hadj]
    · have h1' : (Fintype.card V : ℤ) + 1 = 1 + (Fintype.card V : ℤ) * 1 := by rw [mul_one]; omega
      have hrval : r = (Fintype.card V : ℤ) - 1 := (huC rfl).mpr rfl
      rw [show δ = 2 by simp [δ, ToricState.stepDelta, hadj, huv, huv.symm], hrval,
        show ((Fintype.card V : ℤ) - 1) + 2 = (Fintype.card V : ℤ) + 1 by omega, h1',
        Int.add_mul_ediv_left 1 1 (by omega), hz 1 (by omega) (by omega), zero_add]; simp [hadj]
  · by_cases h2 : s'.coin = v ∧ s'.nextCoin = u
    · rcases h2 with ⟨rfl, rfl⟩; by_cases hadj : G.Adj s'.coin s'.nextCoin
      · rw [show δ = 0 by simp [δ, ToricState.stepDelta, hadj], add_zero,
          hz r (by omega) (by omega)]; simp [G.adj_symm hadj]
      · have h1' : (-1 : ℤ) = ((Fintype.card V : ℤ) - 1) + (Fintype.card V : ℤ) * (-1) := by
          rw [mul_neg, mul_one]; omega
        have hrval : r = 1 := (hvC rfl).mpr rfl
        have hadj' : ¬ G.Adj s'.nextCoin s'.coin := fun h ↦ hadj (G.adj_symm h)
        rw [show δ = -2 by simp [δ, ToricState.stepDelta, hadj, huv, huv.symm], hrval,
          show (1 : ℤ) + (-2) = -1 by omega]; conv_lhs => rw [h1']
        rw [Int.add_mul_ediv_left ((Fintype.card V : ℤ) - 1) (-1) (by omega),
          hz ((Fintype.card V : ℤ) - 1) (by omega) (by omega), zero_add]; simp [huv, hadj']
    · obtain ⟨hb0, hbN⟩ := stepDelta_sub_in_range G s' huv h1 h2
      rw [hz (r + δ) hb0 hbN]; split_ifs with c1 c2
      · exact absurd ⟨c1.1, c1.2.1⟩ h1
      · exact absurd ⟨c2.1, c2.2.1⟩ h2
      · rfl

/-- If `u` and `v` are adjacent in `G`, then `(cumDisp G s t u - cumDisp G s t v) / card V` is
constant in `t`. -/
theorem div_sub_cumDisp_const_of_adj (s : ToricState V) (t : ℕ) {u v : V} (hadj : G.Adj u v) :
    (cumDisp G s t u - cumDisp G s t v) / (Fintype.card V : ℤ) =
      (cumDisp G s 0 u - cumDisp G s 0 v) / (Fintype.card V : ℤ) := by
  induction t with
  | zero => rfl
  | succ t ih => have hstep := div_sub_cumDisp_succ G s t hadj.ne
                 simp only [hadj, not_true_eq_false, and_false, ↓reduceIte] at hstep; omega

/-- When `u ≠ v` and `v` never holds the coin before time `t`, the increase in
`(cumDisp G s · u - cumDisp G s · v) / card V` equals the number of non-adjacent swaps of `u`
past `v`. -/
theorem div_sub_cumDisp_eq_swapCount (s : ToricState V) (t : ℕ) {u v : V} (huv : u ≠ v)
    (hv : ∀ k < t, (G.toricPromotion^[k] s).coin ≠ v) :
    (cumDisp G s t u - cumDisp G s t v) / (Fintype.card V : ℤ) -
        (cumDisp G s 0 u - cumDisp G s 0 v) / (Fintype.card V : ℤ) =
      (((Finset.range t).filter fun k ↦ (G.toricPromotion^[k] s).coin = u ∧
        (G.toricPromotion^[k] s).nextCoin = v ∧ ¬ G.Adj u v).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]; have hstep := div_sub_cumDisp_succ G s t huv
    have hne : (G.toricPromotion^[t] s).coin ≠ v := hv t (Nat.lt_succ_self t)
    have hcond2 : ¬ ((G.toricPromotion^[t] s).coin = v ∧
        (G.toricPromotion^[t] s).nextCoin = u ∧ ¬ G.Adj u v) := fun h ↦ hne h.1
    have ih' := ih fun k hk ↦ hv k (Nat.lt_trans hk (Nat.lt_succ_self t))
    split_ifs at hstep ⊢ with h1 <;> omega

end CumDisp

section SumNonCrossing

/-- If the coin starts in `Sum.inl a` of `G ⊕g H`, it stays in `Sum.inl` at every future step. -/
theorem toricPromotion_sum_coin_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel (G ⊕g H).Adj]
    (s : ToricState (V ⊕ W)) {a : V} (hs : s.coin = .inl a) (t : ℕ) :
    ∃ b : V, ((G ⊕g H).toricPromotion^[t] s).coin = .inl b := by
  induction t generalizing s a with
  | zero => exact ⟨a, hs⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]; by_cases hadj : (G ⊕g H).Adj s.coin s.nextCoin
    · rcases hnc : s.nextCoin with b | b
      · exact ih ((G ⊕g H).toricPromotion s) (by rw [toricPromotion_coin_of_adj _ s hadj, hnc])
      · rw [hs, hnc] at hadj; simp at hadj
    · exact ih ((G ⊕g H).toricPromotion s) (by rw [toricPromotion_coin_of_not_adj _ s hadj, hs])

/-- In `S ⊕g ⊥` with coin starting at `.inl u₀`, if `toricPromotion^[k] s = ToricState.cyc^[d] s`,
then each `s₀ : V` swaps past `.inr w₁` and `.inr w₂` equally often during `0, ..., k - 1`. -/
theorem sum_inr_swapCount_eq_of_cyc {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (S : SimpleGraph V) [DecidableRel S.Adj]
    (s : ToricState (V ⊕ W)) {u₀ : V} (hs : s.coin = .inl u₀) {k d : ℕ}
    (hcyc : (S ⊕g (⊥ : SimpleGraph W)).toricPromotion^[k] s = ToricState.cyc^[d] s)
    (s₀ : V) (w₁ w₂ : W) :
    ((Finset.range k).filter fun r ↦
        ((S ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s).coin = .inl s₀ ∧
          ((S ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s).nextCoin = .inr w₁).card =
      ((Finset.range k).filter fun r ↦
        ((S ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s).coin = .inl s₀ ∧
          ((S ⊕g (⊥ : SimpleGraph W)).toricPromotion^[r] s).nextCoin = .inr w₂).card := by
  let H : SimpleGraph (V ⊕ W) := S ⊕g (⊥ : SimpleGraph W); let N : ℤ := Fintype.card (V ⊕ W)
  have hNne : N ≠ 0 := (Int.natCast_pos.mpr s.label.pos).ne'
  let q : V ⊕ W → ℤ := fun x ↦ (cumDisp H s k x - cumDisp H s 0 x - d) / N
  have hmod : ∀ x : V ⊕ W, (cumDisp H s k x - cumDisp H s 0 x - d) % N = 0 := fun x ↦ by
    have h1 := cumDisp_mod_card_eq_labeling H s k x
    change cumDisp H s k x % N = ((H.toricPromotion^[k] s).labeling x).val at h1
    rw [hcyc, ToricState.cyc_iterate_labeling_apply] at h1
    rw [show (finRotate (Fintype.card (V ⊕ W)))^[d] (s.labeling x) =
        ((finRotate (Fintype.card (V ⊕ W))) ^ d) (s.labeling x) by simp [Equiv.Perm.coe_pow],
      Fin.coe_finRotate_pow] at h1
    have h1' : cumDisp H s k x % N = (cumDisp H s 0 x + d) % N := by rw [h1, cumDisp_zero]; rfl
    simpa [sub_sub] using show (cumDisp H s k x - (cumDisp H s 0 x + d)) % N = 0 by
      rw [Int.sub_emod, h1', sub_self, Int.zero_emod]
  have hdiff_div : ∀ x y : V ⊕ W, (cumDisp H s k x - cumDisp H s k y) / N -
      (cumDisp H s 0 x - cumDisp H s 0 y) / N = q x - q y := fun x y ↦ by
    have hdec : ∀ z : V ⊕ W, cumDisp H s k z = cumDisp H s 0 z + d + N * q z := fun z ↦ by
      have h := Int.emod_add_mul_ediv (cumDisp H s k z - cumDisp H s 0 z - d) N
      rw [hmod z, zero_add] at h; change N * q z = cumDisp H s k z - cumDisp H s 0 z - d at h
      omega
    have hxy : cumDisp H s k x - cumDisp H s k y =
        (cumDisp H s 0 x - cumDisp H s 0 y) + N * (q x - q y) := by
      have hx := hdec x; have hy := hdec y
      have hmul : N * q x - N * q y = N * (q x - q y) := (Int.mul_sub N (q x) (q y)).symm; omega
    rw [hxy, Int.add_mul_ediv_left _ _ hNne]; omega
  have hnever : ∀ (w : W) (r : ℕ), r < k → (H.toricPromotion^[r] s).coin ≠ .inr w := fun w r _ ↦
    let ⟨_, hb⟩ := toricPromotion_sum_coin_inl S (⊥ : SimpleGraph W) s hs r
    by rw [hb]; simp
  have hqw : q (.inr w₁) = q (.inr w₂) := by
    by_cases hw : w₁ = w₂
    · subst hw; rfl
    · have hsc := div_sub_cumDisp_eq_swapCount H s k (Sum.inr_injective.ne hw) (hnever w₂)
      change (cumDisp H s k (.inr w₁) - cumDisp H s k (.inr w₂)) / N -
          (cumDisp H s 0 (.inr w₁) - cumDisp H s 0 (.inr w₂)) / N = _ at hsc
      rw [hdiff_div] at hsc
      have hemp : ((Finset.range k).filter fun r ↦ (H.toricPromotion^[r] s).coin = .inr w₁ ∧
          (H.toricPromotion^[r] s).nextCoin = .inr w₂ ∧ ¬ H.Adj (.inr w₁) (.inr w₂)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r hr ⟨hc, _⟩ ↦ hnever w₁ r (Finset.mem_range.mp hr) hc
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hsc; omega
  have hcount : ∀ w : W, (((Finset.range k).filter fun r ↦ (H.toricPromotion^[r] s).coin = .inl s₀ ∧
      (H.toricPromotion^[r] s).nextCoin = .inr w).card : ℤ) = q (.inl s₀) - q (.inr w) := by
    intro w
    have hsc := div_sub_cumDisp_eq_swapCount H s k (by simp : Sum.inl s₀ ≠ Sum.inr w) (hnever w)
    change (cumDisp H s k (.inl s₀) - cumDisp H s k (.inr w)) / N -
        (cumDisp H s 0 (.inl s₀) - cumDisp H s 0 (.inr w)) / N = _ at hsc
    rw [hdiff_div] at hsc; simp only [H, sum_adj, not_false_eq_true, and_true] at hsc
    exact hsc.symm
  have h1 := hcount w₁; have h2 := hcount w₂; rw [hqw] at h1
  exact Int.ofNat.inj (h1.trans h2.symm)

end SumNonCrossing

end Displacement

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the standard state `⟨Equiv.refl (Fin 3), 0⟩` on `⊤ : SimpleGraph (Fin 3)`
has toric promotion orbit length `3`. -/
theorem toricOrbitLength_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).toricOrbitLength ⟨Equiv.refl (Fin 3), 0⟩ = 3 := toricOrbitLength_top _

/-- Concrete witness: the standard state `⟨Equiv.refl (Fin 3), 0⟩` on `pathGraph 3` has toric
promotion orbit length `6`. -/
theorem toricOrbitLength_pathGraph_three :
    (pathGraph 3).toricOrbitLength ⟨Equiv.refl (Fin 3), 0⟩ = 6 := by
  refine toricOrbitLength_eq_of_first_return (pathGraph 3) (by decide) (by decide) ?_
  intro m hm hlt; rcases m with _ | _ | _ | _ | _ | _ | m <;> first | omega | decide

/-- Concrete cyclic-shift invariance witness on `pathGraph 3`: shifting `⟨Equiv.refl (Fin 3), 0⟩`
by `ToricState.cyc` preserves the orbit length `6`. -/
theorem toricOrbitLength_pathGraph_three_cyc :
    (pathGraph 3).toricOrbitLength (ToricState.cyc ⟨Equiv.refl (Fin 3), 0⟩) = 6 := by
  rw [toricOrbitLength_cyc, toricOrbitLength_pathGraph_three]

end Witnesses

end SimpleGraph
