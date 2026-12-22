module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Sym.NatCard
import Mathlib.Tactic.FinCases

/-!
# Enumeration and Prefix-Extension Trees of Finite Order-Preserving Maps

This module develops the constructive, enumerative, and prefix-extension order theory of finite
monotone maps `Fin m →o α`:

1. **Adjacent-step constructor (`OrderHom.ofAdjacent`)**: builds `Fin (m + 1) →o α` directly from
   adjacent inequalities `f i.castSucc ≤ f i.succ` via Mathlib's `Fin.monotone_iff_le_succ`.
2. **Exact enumeration via multiset sorting and stars-and-bars strictification**:
   - `OrderHom.finLinearEquivSym` and `OrderHom.finEquivSym`: canonical bijections
     `(Fin m →o α) ≃ Sym α m` and `(Fin m →o Fin n) ≃ Sym (Fin n) m` sending a monotone tuple
     to its multiset of values and sorting a multiset back into a monotone tuple.
   - `OrderHom.finEquivOrderEmbedding`: the classical stars-and-bars strictification bijection
     `(Fin m →o Fin (k + 1)) ≃ (Fin m ↪o Fin (k + m))` sending `f` to `i ↦ f i + i`.
   - Exact `Fintype.card` and `Nat.card` formulas (`OrderHom.card_fin_eq_multichoose`,
     `OrderHom.card_fin_eq_choose`, `OrderHom.natCard_fin_eq_choose`, and general linear-order
     counterparts) valid for all `m, n : ℕ`, including the boundary cases `m = 0` and `n = 0`.
3. **Prefix restrictions, one-step extensions, open/closed targets, and pruning obstructions**:
   - `OrderHom.restrictPrefix` and `OrderHom.IsPrefixExtension` with reflexivity, transitivity,
     and pointwise `castLE` evaluation.
   - One-step `OrderHom.snoc` and `OrderHom.snocSucc` extensions characterizing all single-step
     children in the prefix-extension tree.
   - `OrderHom.openTarget`, `OrderHom.usedTargets`, `OrderHom.closedTargets`, `OrderHom.fiberSet`,
     and `OrderHom.fiberFinset`, proving **closed-target fiber invariance** over partial orders,
     **cross-order monotonicity** and **pinned-target consistency** pruning obstructions, and
     **sibling-extension fiber strict inclusion**.
4. **Concrete non-vacuity and sharpness witnesses**: concrete cardinalities on `Fin 3 →o Fin 3`,
   `Fin 0 →o Fin 0`, and `Fin 2 →o Fin 0`; multi-element closed-target invariance, sibling fiber
   strict inclusion, and pruning obstruction witnesses; and an indiscrete-preorder counterexample
   showing `[PartialOrder α]` is sharp for closed-target fiber invariance.

## Main declarations

- `OrderHom.ofAdjacent`, `OrderHom.ofAdjacent_apply`, `OrderHom.ofAdjacent_coe`.
- `OrderHom.finLinearEquivSym`, `OrderHom.finEquivSym`, `OrderHom.finEquivOrderEmbedding`,
  `OrderHom.instFintypeFin`, `OrderHom.card_fin_linear_eq_multichoose`,
  `OrderHom.natCard_fin_linear_eq_choose`, `OrderHom.card_fin_eq_multichoose`,
  `OrderHom.card_fin_eq_choose`, `OrderHom.natCard_fin_eq_choose`.
- `OrderHom.restrictPrefix`, `OrderHom.IsPrefixExtension`, `OrderHom.snoc`, `OrderHom.snocSucc`,
  `OrderHom.isPrefixExtension_succ_iff`, `OrderHom.isPrefixExtension_succ_succ_iff`.
- `OrderHom.openTarget`, `OrderHom.usedTargets`, `OrderHom.closedTargets`, `OrderHom.fiberSet`,
  `OrderHom.fiberFinset`, `OrderHom.lt_openTarget_of_mem_closedTargets`,
  `OrderHom.lt_of_apply_eq_of_mem_closedTargets`, `OrderHom.fiberSet_eq_image_of_mem_closedTargets`,
  `OrderHom.image_fiberFinset_eq_of_mem_closedTargets`.
- `OrderHom.not_exists_isPrefixExtension_forall_rel_le`,
  `OrderHom.not_exists_isPrefixExtension_eqOn`, `OrderHom.fiberSet_snocSucc_eq_insert`,
  `OrderHom.fiberSet_snocSucc_ssubset`, `OrderHom.fiberFinset_snocSucc_ssubset`.
- `OrderHom.card_fin_three_three`, `OrderHom.exists_preorder_closedTargets_not_lt_and_fiberSet_ne`.

## References

* Siqiao Li, Mahnam Saeednia, Patrick Stokkink, *Dominance-Based Feasibility Inference for
  Packing-Constrained Pickup and Delivery Problems*, arXiv:2606.25970 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace OrderHom

section Adjacent

variable {α : Type*} [Preorder α]

/-- Construct a bundled order homomorphism `Fin (m + 1) →o α` directly from an underlying
function `f : Fin (m + 1) → α` and proofs of adjacent inequalities `f i.castSucc ≤ f i.succ`. -/
def ofAdjacent {m : ℕ} (f : Fin (m + 1) → α) (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ) :
    Fin (m + 1) →o α where
  toFun := f
  monotone' := Fin.monotone_iff_le_succ.mpr hf

/-- Definitional unfolding of `OrderHom.ofAdjacent`. -/
lemma ofAdjacent_def {m : ℕ} (f : Fin (m + 1) → α)
    (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ) :
    ofAdjacent f hf = ⟨f, Fin.monotone_iff_le_succ.mpr hf⟩ := rfl

/-- Evaluating `OrderHom.ofAdjacent f hf` at `i` yields `f i`. -/
@[simp, grind =]
lemma ofAdjacent_apply {m : ℕ} (f : Fin (m + 1) → α)
    (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ) (i : Fin (m + 1)) :
    ofAdjacent f hf i = f i := rfl

/-- Re-bundling an existing `f : Fin (m + 1) →o α` via `OrderHom.ofAdjacent` recovers `f`. -/
@[simp, grind =]
lemma ofAdjacent_coe {m : ℕ} (f : Fin (m + 1) →o α)
    (hf : ∀ i : Fin m, f i.castSucc ≤ f i.succ) :
    ofAdjacent f hf = f := rfl

end Adjacent

section Enumeration

private lemma ofFn_sorted_get {m : ℕ} {α : Type*} (l : List α) (hl : l.length = m) :
    List.ofFn (fun i : Fin m ↦ l.get (i.cast hl.symm)) = l := by
  rw [← List.ofFn_congr hl l.get, List.ofFn_get]

/-- Canonical bijection between monotone maps `Fin m →o α` into a decidably linearly ordered type
`α` and length-`m` multisets `Sym α m`, given by listing `List.ofFn f` in the forward direction
and sorting `s.1.sort (· ≤ ·)` in the inverse direction. -/
def finLinearEquivSym (m : ℕ) (α : Type*) [LinearOrder α] [DecidableLE α] :
    (Fin m →o α) ≃ Sym α m where
  toFun f := ⟨(List.ofFn f : Multiset α), by rw [Multiset.coe_card, List.length_ofFn]⟩
  invFun s :=
    let l := (s : Multiset α).sort (· ≤ ·)
    have hl : l.length = m := (Multiset.length_sort (s :=
      (s : Multiset α)) (· ≤ ·)).trans s.property
    ⟨fun i ↦ l.get (i.cast hl.symm),
      (Multiset.pairwise_sort (s : Multiset α) (· ≤ ·)).sortedLE.monotone_get.comp
        (Fin.castOrderIso hl.symm).monotone⟩
  left_inv f := by
    ext1
    apply List.ofFn_injective
    change List.ofFn (fun i : Fin m ↦
      ((List.ofFn f : Multiset α).sort (· ≤ ·)).get (i.cast _)) = List.ofFn f
    rw [ofFn_sorted_get _ ((Multiset.length_sort (s := (List.ofFn f : Multiset α)) (· ≤ ·)).trans
      (by simp)), Multiset.coe_sort]
    exact List.mergeSort_eq_self _ f.monotone.sortedLE_ofFn.pairwise
  right_inv s := by
    apply Sym.ext
    change (List.ofFn (fun i : Fin m ↦ ((s : Multiset α).sort (· ≤ ·)).get (i.cast _)) :
      Multiset α) = (s : Multiset α)
    rw [ofFn_sorted_get _ ((Multiset.length_sort (s := (s : Multiset α)) (· ≤ ·)).trans s.property),
      Multiset.sort_eq]

/-- Definitional unfolding of the forward map of `OrderHom.finLinearEquivSym`. -/
lemma finLinearEquivSym_def (m : ℕ) (α : Type*) [LinearOrder α] [DecidableLE α]
    (f : Fin m →o α) :
    finLinearEquivSym m α f =
      ⟨(List.ofFn f : Multiset α), by rw [Multiset.coe_card, List.length_ofFn]⟩ := rfl

/-- Underlying multiset of `OrderHom.finLinearEquivSym m α f`. -/
@[simp, grind =]
lemma finLinearEquivSym_apply_coe (m : ℕ) (α : Type*) [LinearOrder α] [DecidableLE α]
    (f : Fin m →o α) :
    ((finLinearEquivSym m α f : Sym α m) : Multiset α) = List.ofFn f := rfl

/-- Membership in `OrderHom.finLinearEquivSym m α f` characterizes the image of `f`. -/
@[simp, grind =]
lemma mem_finLinearEquivSym_iff {m : ℕ} {α : Type*} [LinearOrder α] [DecidableLE α]
    {f : Fin m →o α} {a : α} :
    a ∈ finLinearEquivSym m α f ↔ ∃ i : Fin m, f i = a := by
  change a ∈ (List.ofFn f : Multiset α) ↔ _
  simp only [Multiset.mem_coe, List.mem_ofFn]

/-- Listing the values of `(OrderHom.finLinearEquivSym m α).symm s` produces
`(s : Multiset α).sort (· ≤ ·)`. -/
@[simp, grind =]
lemma ofFn_finLinearEquivSym_symm (m : ℕ) (α : Type*) [LinearOrder α] [DecidableLE α]
    (s : Sym α m) :
    List.ofFn ((finLinearEquivSym m α).symm s) = (s : Multiset α).sort (· ≤ ·) :=
  ofFn_sorted_get ((s : Multiset α).sort (· ≤ ·))
    ((Multiset.length_sort (s := (s : Multiset α)) (· ≤ ·)).trans s.property)

/-- Pointwise evaluation of `(OrderHom.finLinearEquivSym m α).symm s` via `Multiset.sort`. -/
lemma finLinearEquivSym_symm_apply (m : ℕ) (α : Type*) [LinearOrder α] [DecidableLE α]
    (s : Sym α m) (i : Fin m) :
    (finLinearEquivSym m α).symm s i =
      ((s : Multiset α).sort (· ≤ ·)).get
        (i.cast ((Multiset.length_sort (s := (s : Multiset α)) (· ≤ ·)).trans s.property).symm) :=
          rfl

/-- Canonical bijection `(Fin m →o Fin n) ≃ Sym (Fin n) m` sending a monotone map to the multiset
of its values and sorting a multiset back into a monotone map. -/
def finEquivSym (m n : ℕ) : (Fin m →o Fin n) ≃ Sym (Fin n) m :=
  finLinearEquivSym m (Fin n)

/-- Definitional unfolding of `OrderHom.finEquivSym`. -/
lemma finEquivSym_def (m n : ℕ) : finEquivSym m n = finLinearEquivSym m (Fin n) := rfl

/-- Underlying multiset of `OrderHom.finEquivSym m n f`. -/
@[simp, grind =]
lemma finEquivSym_apply_coe (m n : ℕ) (f : Fin m →o Fin n) :
    ((finEquivSym m n f : Sym (Fin n) m) : Multiset (Fin n)) = List.ofFn f := rfl

/-- Membership in `OrderHom.finEquivSym m n f` characterizes the image of `f`. -/
@[simp, grind =]
lemma mem_finEquivSym_iff {m n : ℕ} {f : Fin m →o Fin n} {a : Fin n} :
    a ∈ finEquivSym m n f ↔ ∃ i : Fin m, f i = a := mem_finLinearEquivSym_iff

/-- Listing the values of `(OrderHom.finEquivSym m n).symm s` produces
`(s : Multiset (Fin n)).sort (· ≤ ·)`. -/
@[simp, grind =]
lemma ofFn_finEquivSym_symm (m n : ℕ) (s : Sym (Fin n) m) :
    List.ofFn ((finEquivSym m n).symm s) = (s : Multiset (Fin n)).sort (· ≤ ·) :=
  ofFn_finLinearEquivSym_symm m (Fin n) s

/-- Pointwise evaluation of `(OrderHom.finEquivSym m n).symm s` via `Multiset.sort`. -/
lemma finEquivSym_symm_apply (m n : ℕ) (s : Sym (Fin n) m) (i : Fin m) :
    (finEquivSym m n).symm s i =
      ((s : Multiset (Fin n)).sort (· ≤ ·)).get
        (i.cast ((Multiset.length_sort (s :=
          (s : Multiset (Fin n))) (· ≤ ·)).trans s.property).symm) :=
  rfl

private lemma val_le_orderEmb_apply {m n : ℕ} (g : Fin m ↪o Fin n) (i : Fin m) :
    i.val ≤ (g i : ℕ) := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (g j.castSucc : ℕ) < (g j.succ : ℕ) := g.strictMono j.castSucc_lt_succ
      have ih' : j.val ≤ (g j.castSucc : ℕ) := by simpa only [Fin.val_castSucc] using ih
      change j.val + 1 ≤ (g j.succ : ℕ)
      omega

private lemma orderEmb_apply_add_sub_le {m n : ℕ} (g : Fin m ↪o Fin n) :
    ∀ ⦃i j : Fin m⦄, i ≤ j → (g i : ℕ) + (j.val - i.val) ≤ (g j : ℕ) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  rw [Fin.mk_le_mk] at hij
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ t hit ih =>
    have ht : t < m := Nat.lt_of_succ_lt hj
    have hlt : (g ⟨t, ht⟩ : ℕ) < (g ⟨t + 1, hj⟩ : ℕ) :=
      g.strictMono (Fin.mk_lt_mk.mpr t.lt_succ_self)
    have ih' := ih ht
    dsimp only at ih' ⊢
    omega

private lemma orderEmb_apply_val_le_add {m k : ℕ} (g : Fin m ↪o Fin (k + m)) (i : Fin m) :
    (g i : ℕ) ≤ k + i.val := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlast : i ≤ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)
  have hdiff := orderEmb_apply_add_sub_le g hlast
  have hbound : (g ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : ℕ) < k + m := Fin.isLt _
  dsimp only at hdiff
  omega

/-- Classical stars-and-bars strictification bijection
`(Fin m →o Fin (k + 1)) ≃ (Fin m ↪o Fin (k + m))` sending a weakly monotone map `f` to
`i ↦ ⟨(f i : ℕ) + i.1, _⟩` and an order embedding `g` to `i ↦ ⟨(g i : ℕ) - i.1, _⟩`. -/
def finEquivOrderEmbedding (m k : ℕ) :
    (Fin m →o Fin (k + 1)) ≃ (Fin m ↪o Fin (k + m)) where
  toFun f :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(f i : ℕ) + i.val, by have hfi := (f i).isLt; have hi := i.isLt; omega⟩)
      (fun i j hij ↦ by
        have hf : (f i : ℕ) ≤ (f j : ℕ) := f.monotone hij.le
        have hij' : i.val < j.val := hij
        change (f i : ℕ) + i.val < (f j : ℕ) + j.val
        omega)
  invFun g :=
    ⟨fun i ↦ ⟨(g i : ℕ) - i.val, by have hle := orderEmb_apply_val_le_add g i; omega⟩,
      fun i j hij ↦ by
        have hdiff := orderEmb_apply_add_sub_le g hij
        have hgi := val_le_orderEmb_apply g i
        have hij' : i.val ≤ j.val := hij
        change (g i : ℕ) - i.val ≤ (g j : ℕ) - j.val
        omega⟩
  left_inv f := by
    ext i
    change ((f i : ℕ) + i.val) - i.val = (f i : ℕ)
    omega
  right_inv g := by
    ext i
    have hgi := val_le_orderEmb_apply g i
    change ((g i : ℕ) - i.val) + i.val = (g i : ℕ)
    omega

/-- Definitional unfolding of `OrderHom.finEquivOrderEmbedding`. -/
lemma finEquivOrderEmbedding_def (m k : ℕ) (f : Fin m →o Fin (k + 1)) (i : Fin m) :
    finEquivOrderEmbedding m k f i =
      ⟨(f i : ℕ) + i.val, by have hfi := (f i).isLt; have hi := i.isLt; omega⟩ := rfl

/-- Underlying natural-number value of `OrderHom.finEquivOrderEmbedding m k f i`. -/
@[simp, grind =]
lemma finEquivOrderEmbedding_apply_val (m k : ℕ) (f : Fin m →o Fin (k + 1)) (i : Fin m) :
    ((finEquivOrderEmbedding m k f i : Fin (k + m)) : ℕ) = (f i : ℕ) + i.val := rfl

/-- Underlying natural-number value of `(OrderHom.finEquivOrderEmbedding m k).symm g i`. -/
@[simp, grind =]
lemma finEquivOrderEmbedding_symm_apply_val (m k : ℕ) (g : Fin m ↪o Fin (k + m)) (i : Fin m) :
    (((finEquivOrderEmbedding m k).symm g i : Fin (k + 1)) : ℕ) = (g i : ℕ) - i.val := rfl

/-- Order-preserving maps `Fin m →o Fin n` form a `Fintype`. -/
instance instFintypeFin (m n : ℕ) : Fintype (Fin m →o Fin n) :=
  Fintype.ofEquiv _ (equivRelHom (Fin m) (Fin n)).symm

/-- For any finite linear order `α`,
`Fintype.card (Fin m →o α) = Nat.multichoose (Fintype.card α) m`. -/
theorem card_fin_linear_eq_multichoose (m : ℕ) (α : Type*) [LinearOrder α] [Fintype α]
    [Fintype (Fin m →o α)] :
    Fintype.card (Fin m →o α) = Nat.multichoose (Fintype.card α) m := by
  classical
  rw [Fintype.card_congr (finLinearEquivSym m α), Sym.card_sym_eq_multichoose]

/-- For any finite linear order `α`,
`Fintype.card (Fin m →o α) = Nat.choose (Fintype.card α + m - 1) m`. -/
theorem card_fin_linear_eq_choose (m : ℕ) (α : Type*) [LinearOrder α] [Fintype α]
    [Fintype (Fin m →o α)] :
    Fintype.card (Fin m →o α) = Nat.choose (Fintype.card α + m - 1) m := by
  rw [card_fin_linear_eq_multichoose, Nat.multichoose_eq]

/-- For any linear order `α` (finite or infinite),
`Nat.card (Fin m →o α) = Nat.choose (Nat.card α + m - 1) m`. -/
theorem natCard_fin_linear_eq_choose (m : ℕ) (α : Type*) [LinearOrder α] :
    Nat.card (Fin m →o α) = Nat.choose (Nat.card α + m - 1) m := by
  classical
  rw [Nat.card_congr (finLinearEquivSym m α), Sym.natCard_sym_eq_choose]

/-- Exact multichoose enumeration for all `m, n : ℕ`:
`Fintype.card (Fin m →o Fin n) = Nat.multichoose n m`. -/
theorem card_fin_eq_multichoose (m n : ℕ) [Fintype (Fin m →o Fin n)] :
    Fintype.card (Fin m →o Fin n) = Nat.multichoose n m := by
  simpa only [Fintype.card_fin] using card_fin_linear_eq_multichoose m (Fin n)

/-- Exact binomial enumeration for all `m, n : ℕ` (including `n = 0`):
`Fintype.card (Fin m →o Fin n) = Nat.choose (n + m - 1) m`. -/
theorem card_fin_eq_choose (m n : ℕ) [Fintype (Fin m →o Fin n)] :
    Fintype.card (Fin m →o Fin n) = Nat.choose (n + m - 1) m := by
  rw [card_fin_eq_multichoose, Nat.multichoose_eq]

/-- `Nat.card` binomial enumeration for all `m, n : ℕ` (including `n = 0`):
`Nat.card (Fin m →o Fin n) = Nat.choose (n + m - 1) m`. -/
theorem natCard_fin_eq_choose (m n : ℕ) :
    Nat.card (Fin m →o Fin n) = Nat.choose (n + m - 1) m := by
  rw [Nat.card_eq_fintype_card, card_fin_eq_choose]

/-- Stars-and-bars cardinality identity comparing weakly monotone maps `Fin m →o Fin (k + 1)`
with order embeddings `Fin m ↪o Fin (k + m)`. -/
theorem card_fin_succ_eq_card_orderEmbedding (m k : ℕ) [Fintype (Fin m →o Fin (k + 1))]
    [Fintype (Fin m ↪o Fin (k + m))] :
    Fintype.card (Fin m →o Fin (k + 1)) = Fintype.card (Fin m ↪o Fin (k + m)) :=
  Fintype.card_congr (finEquivOrderEmbedding m k)

end Enumeration

section PrefixExtensions

variable {α : Type*} [Preorder α]

/-- Restrict a monotone map `f : Fin m →o α` to a prefix of length `ρ ≤ m`. -/
def restrictPrefix {ρ m : ℕ} (hρ : ρ ≤ m) (f : Fin m →o α) : Fin ρ →o α where
  toFun i := f (Fin.castLE hρ i)
  monotone' _ _ hij := f.monotone hij

/-- Definitional unfolding of `OrderHom.restrictPrefix`. -/
lemma restrictPrefix_def {ρ m : ℕ} (hρ : ρ ≤ m) (f : Fin m →o α) :
    f.restrictPrefix hρ = ⟨fun i ↦ f (Fin.castLE hρ i), fun _ _ hij ↦ f.monotone hij⟩ := rfl

/-- Evaluating `f.restrictPrefix hρ` at `i : Fin ρ` yields `f (Fin.castLE hρ i)`. -/
@[simp, grind =]
lemma restrictPrefix_apply {ρ m : ℕ} (hρ : ρ ≤ m) (f : Fin m →o α) (i : Fin ρ) :
    f.restrictPrefix hρ i = f (Fin.castLE hρ i) := rfl

/-- Restricting `f : Fin m →o α` to its full length `m ≤ m` returns `f`. -/
@[simp, grind =]
lemma restrictPrefix_refl {m : ℕ} (f : Fin m →o α) : f.restrictPrefix le_rfl = f := by
  ext i; rfl

/-- Prefix restriction is functorial with respect to transitivity `ρ₁ ≤ ρ₂ ≤ m`. -/
@[simp, grind =]
lemma restrictPrefix_restrictPrefix {ρ₁ ρ₂ m : ℕ} (h₁ : ρ₁ ≤ ρ₂) (h₂ : ρ₂ ≤ m)
    (f : Fin m →o α) :
    (f.restrictPrefix h₂).restrictPrefix h₁ = f.restrictPrefix (h₁.trans h₂) := by
  ext i; rfl

/-- `g : Fin m →o α` is a prefix extension of `f : Fin ρ →o α` along `hρ : ρ ≤ m` if
restricting `g` to `Fin ρ` yields `f`. -/
def IsPrefixExtension {ρ m : ℕ} (hρ : ρ ≤ m) (f : Fin ρ →o α) (g : Fin m →o α) : Prop :=
  g.restrictPrefix hρ = f

/-- Definitional equality for `OrderHom.IsPrefixExtension`. -/
lemma isPrefixExtension_def {ρ m : ℕ} (hρ : ρ ≤ m) (f : Fin ρ →o α) (g : Fin m →o α) :
    IsPrefixExtension hρ f g = (g.restrictPrefix hρ = f) := rfl

/-- Equivalence characterizing `OrderHom.IsPrefixExtension`. -/
@[simp, grind =]
lemma isPrefixExtension_iff {ρ m : ℕ} {hρ : ρ ≤ m} {f : Fin ρ →o α} {g : Fin m →o α} :
    IsPrefixExtension hρ f g ↔ g.restrictPrefix hρ = f := Iff.rfl

/-- Pointwise characterization of `OrderHom.IsPrefixExtension`. -/
lemma isPrefixExtension_iff_forall {ρ m : ℕ} (hρ : ρ ≤ m) {f : Fin ρ →o α} {g : Fin m →o α} :
    IsPrefixExtension hρ f g ↔ ∀ i : Fin ρ, g (Fin.castLE hρ i) = f i := by
  rw [isPrefixExtension_iff, OrderHom.ext_iff, funext_iff]; rfl

/-- Every `f : Fin ρ →o α` is a prefix extension of itself. -/
lemma IsPrefixExtension.refl {ρ : ℕ} (f : Fin ρ →o α) : IsPrefixExtension le_rfl f f :=
  restrictPrefix_refl f

/-- Prefix extensions compose transitively. -/
lemma IsPrefixExtension.trans {ρ₁ ρ₂ ρ₃ : ℕ} {h₁ : ρ₁ ≤ ρ₂} {h₂ : ρ₂ ≤ ρ₃}
    {f₁ : Fin ρ₁ →o α} {f₂ : Fin ρ₂ →o α} {f₃ : Fin ρ₃ →o α}
    (h₁₂ : IsPrefixExtension h₁ f₁ f₂) (h₂₃ : IsPrefixExtension h₂ f₂ f₃) :
    IsPrefixExtension (h₁.trans h₂) f₁ f₃ := by
  rw [isPrefixExtension_iff, ← restrictPrefix_restrictPrefix h₁ h₂ f₃,
    isPrefixExtension_iff.mp h₂₃, isPrefixExtension_iff.mp h₁₂]

/-- Pointwise agreement of a prefix extension `g` with `f` on `Fin.castLE hρ i`. -/
lemma IsPrefixExtension.apply_castLE {ρ m : ℕ} {hρ : ρ ≤ m} {f : Fin ρ →o α} {g : Fin m →o α}
    (h : IsPrefixExtension hρ f g) (i : Fin ρ) : g (Fin.castLE hρ i) = f i :=
  (isPrefixExtension_iff_forall hρ).mp h i

/-- Pointwise agreement of a one-step prefix extension `g : Fin (ρ + 1) →o α` with `f` on
`i.castSucc`. -/
lemma IsPrefixExtension.apply_castSucc {ρ : ℕ} {f : Fin ρ →o α} {g : Fin (ρ + 1) →o α}
    (h : IsPrefixExtension (Nat.le_succ ρ) f g) (i : Fin ρ) : g i.castSucc = f i :=
  h.apply_castLE i

/-- Append one value `a : α` satisfying `∀ i : Fin ρ, f i ≤ a` to the end of `f : Fin ρ →o α`. -/
def snoc {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) : Fin (ρ + 1) →o α where
  toFun := Fin.snoc (α := fun _ ↦ α) f a
  monotone' i j hij := by
    induction i using Fin.lastCases with
    | last =>
      obtain rfl : j = Fin.last ρ := le_antisymm (Fin.le_last j) hij
      exact le_rfl
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ha i
      | cast j =>
        simpa only [Fin.snoc_castSucc] using f.monotone (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Definitional unfolding of the underlying function of `OrderHom.snoc`. -/
lemma snoc_def {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) :
    (f.snoc a ha : Fin (ρ + 1) → α) = Fin.snoc (α := fun _ ↦ α) f a := rfl

/-- Evaluating `f.snoc a ha` at `i.castSucc` recovers `f i`. -/
@[simp, grind =]
lemma snoc_castSucc {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) (i : Fin ρ) :
    f.snoc a ha i.castSucc = f i := @Fin.snoc_castSucc ρ (fun _ ↦ α) a f i

/-- Evaluating `f.snoc a ha` at `Fin.last ρ` yields `a`. -/
@[simp, grind =]
lemma snoc_last {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) :
    f.snoc a ha (Fin.last ρ) = a := @Fin.snoc_last ρ (fun _ ↦ α) a f

/-- Restricting `f.snoc a ha` back to `Fin ρ` recovers `f`. -/
@[simp, grind =]
lemma restrictPrefix_snoc {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) :
    (f.snoc a ha).restrictPrefix (Nat.le_succ ρ) = f := by
  ext i; exact snoc_castSucc f a ha i

/-- `f.snoc a ha` is a one-step prefix extension of `f`. -/
lemma isPrefixExtension_snoc {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) :
    IsPrefixExtension (Nat.le_succ ρ) f (f.snoc a ha) := restrictPrefix_snoc f a ha

/-- Every one-step prefix extension `g : Fin (ρ + 1) →o α` of `f : Fin ρ →o α` equals
`f.snoc (g (Fin.last ρ)) _`. -/
lemma eq_snoc_of_isPrefixExtension {ρ : ℕ} {f : Fin ρ →o α} {g : Fin (ρ + 1) →o α}
    (h : IsPrefixExtension (Nat.le_succ ρ) f g) :
    g = f.snoc (g (Fin.last ρ)) fun i ↦
      (h.apply_castSucc i).symm ▸ g.monotone (Fin.le_last i.castSucc) := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [snoc_last]
  | cast j => rw [snoc_castSucc, h.apply_castSucc j]

/-- Characterization of all one-step prefix extensions of `f : Fin ρ →o α`. -/
theorem isPrefixExtension_succ_iff {ρ : ℕ} {f : Fin ρ →o α} {g : Fin (ρ + 1) →o α} :
    IsPrefixExtension (Nat.le_succ ρ) f g ↔
      ∃ (a : α) (ha : ∀ i : Fin ρ, f i ≤ a), g = f.snoc a ha :=
  ⟨fun h ↦ ⟨g (Fin.last ρ), _, eq_snoc_of_isPrefixExtension h⟩,
    fun ⟨a, ha, hg⟩ ↦ hg ▸ isPrefixExtension_snoc f a ha⟩

/-- Append one value `a : α` satisfying `f (Fin.last ρ) ≤ a` to `f : Fin (ρ + 1) →o α`. -/
def snocSucc {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α) (ha : f (Fin.last ρ) ≤ a) :
    Fin (ρ + 2) →o α :=
  f.snoc a fun i ↦ (f.monotone (Fin.le_last i)).trans ha

/-- Definitional unfolding of `OrderHom.snocSucc` in terms of `OrderHom.snoc`. -/
lemma snocSucc_def {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α) (ha : f (Fin.last ρ) ≤ a) :
    f.snocSucc a ha = f.snoc a fun i ↦ (f.monotone (Fin.le_last i)).trans ha := rfl

/-- Evaluating `f.snocSucc a ha` at `i.castSucc` recovers `f i`. -/
@[simp, grind =]
lemma snocSucc_castSucc {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α) (ha : f (Fin.last ρ) ≤ a)
    (i : Fin (ρ + 1)) : f.snocSucc a ha i.castSucc = f i := snoc_castSucc f a _ i

/-- Evaluating `f.snocSucc a ha` at `Fin.last (ρ + 1)` yields `a`. -/
@[simp, grind =]
lemma snocSucc_last {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α) (ha : f (Fin.last ρ) ≤ a) :
    f.snocSucc a ha (Fin.last (ρ + 1)) = a := snoc_last f a _

/-- Restricting `f.snocSucc a ha` back to `Fin (ρ + 1)` recovers `f`. -/
@[simp, grind =]
lemma restrictPrefix_snocSucc {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α) (ha : f (Fin.last ρ) ≤ a) :
    (f.snocSucc a ha).restrictPrefix (Nat.le_succ (ρ + 1)) = f := restrictPrefix_snoc f a _

/-- `f.snocSucc a ha` is a one-step prefix extension of `f`. -/
lemma isPrefixExtension_snocSucc {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α)
    (ha : f (Fin.last ρ) ≤ a) :
    IsPrefixExtension (Nat.le_succ (ρ + 1)) f (f.snocSucc a ha) := restrictPrefix_snocSucc f a ha

/-- Every one-step prefix extension `g : Fin (ρ + 2) →o α` of `f : Fin (ρ + 1) →o α` equals
`f.snocSucc (g (Fin.last (ρ + 1))) _`. -/
lemma eq_snocSucc_of_isPrefixExtension {ρ : ℕ} {f : Fin (ρ + 1) →o α} {g : Fin (ρ + 2) →o α}
    (h : IsPrefixExtension (Nat.le_succ (ρ + 1)) f g) :
    g = f.snocSucc (g (Fin.last (ρ + 1)))
      ((h.apply_castSucc (Fin.last ρ)).symm ▸ g.monotone (Fin.le_last (Fin.last ρ).castSucc)) := by
  ext i
  induction i using Fin.lastCases with
  | last => rw [snocSucc_last]
  | cast j => rw [snocSucc_castSucc, h.apply_castSucc j]

/-- Characterization of all one-step prefix extensions of `f : Fin (ρ + 1) →o α`. -/
theorem isPrefixExtension_succ_succ_iff {ρ : ℕ} {f : Fin (ρ + 1) →o α} {g : Fin (ρ + 2) →o α} :
    IsPrefixExtension (Nat.le_succ (ρ + 1)) f g ↔
      ∃ (a : α) (ha : f (Fin.last ρ) ≤ a), g = f.snocSucc a ha :=
  ⟨fun h ↦ ⟨g (Fin.last (ρ + 1)), _, eq_snocSucc_of_isPrefixExtension h⟩,
    fun ⟨a, ha, hg⟩ ↦ hg ▸ isPrefixExtension_snocSucc f a ha⟩

end PrefixExtensions

section TargetsAndFibers

variable {α : Type*} [Preorder α]

/-- The *open target* of a nonempty prefix `f : Fin (ρ + 1) →o α`, namely its rightmost value
`f (Fin.last ρ)`, which remains eligible to receive future indices in extensions of `f`. -/
def openTarget {ρ : ℕ} (f : Fin (ρ + 1) →o α) : α := f (Fin.last ρ)

/-- Definitional unfolding of `OrderHom.openTarget`. -/
lemma openTarget_def {ρ : ℕ} (f : Fin (ρ + 1) →o α) : f.openTarget = f (Fin.last ρ) := rfl

/-- The open target of `f.snoc a ha` is `a`. -/
@[simp, grind =]
lemma openTarget_snoc {ρ : ℕ} (f : Fin ρ →o α) (a : α) (ha : ∀ i : Fin ρ, f i ≤ a) :
    (f.snoc a ha).openTarget = a := @Fin.snoc_last ρ (fun _ ↦ α) a f

/-- The open target of `f.snocSucc a ha` is `a`. -/
@[simp, grind =]
lemma openTarget_snocSucc {ρ : ℕ} (f : Fin (ρ + 1) →o α) (a : α) (ha : f (Fin.last ρ) ≤ a) :
    (f.snocSucc a ha).openTarget = a := @Fin.snoc_last (ρ + 1) (fun _ ↦ α) a f

/-- The set of *used targets* of `f : Fin ρ →o α`, i.e., `Set.range f`. -/
def usedTargets {ρ : ℕ} (f : Fin ρ →o α) : Set α := Set.range f

/-- Definitional unfolding of `OrderHom.usedTargets`. -/
lemma usedTargets_def {ρ : ℕ} (f : Fin ρ →o α) : f.usedTargets = Set.range f := rfl

/-- Membership characterization for `OrderHom.usedTargets`. -/
@[simp, grind =]
lemma mem_usedTargets_iff {ρ : ℕ} {f : Fin ρ →o α} {b : α} :
    b ∈ f.usedTargets ↔ ∃ i : Fin ρ, f i = b := Iff.rfl

/-- The set of *closed targets* of `f : Fin (ρ + 1) →o α`, i.e., `Set.range f \ {f (Fin.last ρ)}`.
Over a partial order, no extension of `f` can assign any later index `k ≥ ρ + 1` to a closed
target. -/
def closedTargets {ρ : ℕ} (f : Fin (ρ + 1) →o α) : Set α := Set.range f \ {f (Fin.last ρ)}

/-- Definitional unfolding of `OrderHom.closedTargets`. -/
lemma closedTargets_def {ρ : ℕ} (f : Fin (ρ + 1) →o α) :
    f.closedTargets = Set.range f \ {f (Fin.last ρ)} := rfl

/-- Membership characterization for `OrderHom.closedTargets`. -/
@[simp, grind =]
lemma mem_closedTargets_iff {ρ : ℕ} {f : Fin (ρ + 1) →o α} {b : α} :
    b ∈ f.closedTargets ↔ (∃ i : Fin (ρ + 1), f i = b) ∧ b ≠ f (Fin.last ρ) := Iff.rfl

/-- Every closed target is a used target. -/
lemma closedTargets_subset_usedTargets {ρ : ℕ} (f : Fin (ρ + 1) →o α) :
    f.closedTargets ⊆ f.usedTargets := Set.sdiff_subset

/-- The open target of `f` is never a closed target of `f`. -/
lemma openTarget_notMem_closedTargets {ρ : ℕ} (f : Fin (ρ + 1) →o α) :
    f.openTarget ∉ f.closedTargets := fun h ↦ h.2 rfl

/-- The preimage fiber `{i : Fin ρ | f i = b}` as a `Set (Fin ρ)`. -/
def fiberSet {ρ : ℕ} (f : Fin ρ →o α) (b : α) : Set (Fin ρ) := {i : Fin ρ | f i = b}

/-- Definitional unfolding of `OrderHom.fiberSet`. -/
lemma fiberSet_def {ρ : ℕ} (f : Fin ρ →o α) (b : α) : f.fiberSet b = {i : Fin ρ | f i = b} := rfl

/-- Membership characterization for `OrderHom.fiberSet`. -/
@[simp, grind =]
lemma mem_fiberSet_iff {ρ : ℕ} {f : Fin ρ →o α} {b : α} {i : Fin ρ} :
    i ∈ f.fiberSet b ↔ f i = b := Iff.rfl

/-- The preimage fiber `{i : Fin ρ | f i = b}` as a `Finset (Fin ρ)` when `[DecidableEq α]`. -/
def fiberFinset [DecidableEq α] {ρ : ℕ} (f : Fin ρ →o α) (b : α) : Finset (Fin ρ) :=
  Finset.univ.filter fun i ↦ f i = b

/-- Definitional unfolding of `OrderHom.fiberFinset`. -/
lemma fiberFinset_def [DecidableEq α] {ρ : ℕ} (f : Fin ρ →o α) (b : α) :
    f.fiberFinset b = Finset.univ.filter (fun i ↦ f i = b) := rfl

/-- Membership characterization for `OrderHom.fiberFinset`. -/
@[simp, grind =]
lemma mem_fiberFinset_iff [DecidableEq α] {ρ : ℕ} {f : Fin ρ →o α} {b : α} {i : Fin ρ} :
    i ∈ f.fiberFinset b ↔ f i = b := by
  simp only [fiberFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Coercing `f.fiberFinset b` to a `Set (Fin ρ)` yields `f.fiberSet b`. -/
@[simp, grind =]
lemma coe_fiberFinset [DecidableEq α] {ρ : ℕ} (f : Fin ρ →o α) (b : α) :
    (f.fiberFinset b : Set (Fin ρ)) = f.fiberSet b := by
  ext i; simp only [Finset.mem_coe, mem_fiberFinset_iff, mem_fiberSet_iff]

end TargetsAndFibers

section ClosedTargetInvariance

variable {α : Type*} [PartialOrder α]

/-- Over a partial order, every closed target of `f : Fin (ρ + 1) →o α` is strictly less than
`f.openTarget`. -/
theorem lt_openTarget_of_mem_closedTargets {ρ : ℕ} {f : Fin (ρ + 1) →o α} {b : α}
    (hb : b ∈ f.closedTargets) : b < f.openTarget := by
  obtain ⟨⟨i, rfl⟩, hne⟩ := mem_closedTargets_iff.mp hb
  exact lt_of_le_of_ne (f.monotone (Fin.le_last i)) hne

/-- **Closed-target index bound**: over a partial order, if `g : Fin m →o α` is a prefix extension
of `f : Fin (ρ + 1) →o α` and `b ∈ f.closedTargets`, then every index `k : Fin m` mapped to `b`
by `g` satisfies `k.1 < ρ + 1`. -/
theorem lt_of_apply_eq_of_mem_closedTargets {ρ m : ℕ} {hρ : ρ + 1 ≤ m}
    {f : Fin (ρ + 1) →o α} {g : Fin m →o α} (h : IsPrefixExtension hρ f g)
    {b : α} (hb : b ∈ f.closedTargets) {k : Fin m} (hk : g k = b) :
    k.val < ρ + 1 := by
  have hlt : b < f.openTarget := lt_openTarget_of_mem_closedTargets hb
  by_contra! hge
  have hle : Fin.castLE hρ (Fin.last ρ) ≤ k := by
    rw [Fin.le_iff_val_le_val, Fin.val_castLE, Fin.val_last]
    omega
  have hmono : f.openTarget ≤ b := by
    calc
      f.openTarget = f (Fin.last ρ) := rfl
      _ = g (Fin.castLE hρ (Fin.last ρ)) := (h.apply_castLE (Fin.last ρ)).symm
      _ ≤ g k := g.monotone hle
      _ = b := hk
  exact not_le_of_gt hlt hmono

/-- **Closed-target fiber invariance (`Set` form)**: over a partial order, if `g` is a prefix
extension of `f : Fin (ρ + 1) →o α` and `b ∈ f.closedTargets`, then `g.fiberSet b` equals the
`Fin.castLE hρ` image of `f.fiberSet b`. -/
theorem fiberSet_eq_image_of_mem_closedTargets {ρ m : ℕ} {hρ : ρ + 1 ≤ m}
    {f : Fin (ρ + 1) →o α} {g : Fin m →o α} (h : IsPrefixExtension hρ f g)
    {b : α} (hb : b ∈ f.closedTargets) :
    g.fiberSet b = Fin.castLE hρ '' f.fiberSet b := by
  ext k
  refine ⟨fun hk ↦ ?_, ?_⟩
  · have hlt := lt_of_apply_eq_of_mem_closedTargets h hb hk
    refine ⟨⟨k.val, hlt⟩, ?_, Fin.ext rfl⟩
    rw [mem_fiberSet_iff, ← h.apply_castLE ⟨k.val, hlt⟩]
    exact hk
  · rintro ⟨i, hi, rfl⟩
    rw [mem_fiberSet_iff, h.apply_castLE i]
    exact hi

/-- **Closed-target fiber invariance (`Finset` form)**: over a decidable partial order, if `g` is a
prefix extension of `f : Fin (ρ + 1) →o α` and `b ∈ f.closedTargets`, then `g.fiberFinset b`
equals `Finset.image (Fin.castLE hρ) (f.fiberFinset b)`. -/
theorem image_fiberFinset_eq_of_mem_closedTargets [DecidableEq α] {ρ m : ℕ} {hρ : ρ + 1 ≤ m}
    {f : Fin (ρ + 1) →o α} {g : Fin m →o α} (h : IsPrefixExtension hρ f g)
    {b : α} (hb : b ∈ f.closedTargets) :
    Finset.image (Fin.castLE hρ) (f.fiberFinset b) = g.fiberFinset b := by
  apply Finset.coe_injective
  rw [Finset.coe_image, coe_fiberFinset, coe_fiberFinset]
  exact (fiberSet_eq_image_of_mem_closedTargets h hb).symm

/-- **Closed-target fiber cardinality invariance**: over a decidable partial order, if `g` is a
prefix extension of `f : Fin (ρ + 1) →o α` and `b ∈ f.closedTargets`, then `g.fiberFinset b` and
`f.fiberFinset b` have the same cardinality. -/
theorem card_fiberFinset_eq_of_mem_closedTargets [DecidableEq α] {ρ m : ℕ} {hρ : ρ + 1 ≤ m}
    {f : Fin (ρ + 1) →o α} {g : Fin m →o α} (h : IsPrefixExtension hρ f g)
    {b : α} (hb : b ∈ f.closedTargets) :
    (g.fiberFinset b).card = (f.fiberFinset b).card := by
  rw [← image_fiberFinset_eq_of_mem_closedTargets h hb, Finset.card_image_of_injective]
  exact (Fin.strictMono_castLE hρ).injective

end ClosedTargetInvariance

section PruningObstructions

variable {α : Type*} [Preorder α]

/-- **Cross-order monotonicity pruning obstruction (pointwise form)**: if `f : Fin ρ →o α` violates
monotonicity with respect to `r : Fin m → Fin m → Prop` on the prefix `Fin.castLE hρ`, then no
prefix extension `g : Fin m →o α` of `f` preserves `r`. -/
theorem not_forall_rel_le_of_isPrefixExtension {ρ m : ℕ} {hρ : ρ ≤ m}
    {f : Fin ρ →o α} {r : Fin m → Fin m → Prop}
    (hviol : ∃ i j : Fin ρ, r (Fin.castLE hρ i) (Fin.castLE hρ j) ∧ ¬ f i ≤ f j)
    {g : Fin m →o α} (hg : IsPrefixExtension hρ f g) :
    ¬ ∀ a b : Fin m, r a b → g a ≤ g b := by
  obtain ⟨i, j, hr, hnot⟩ := hviol
  intro hmono
  exact hnot (by simpa only [hg.apply_castLE i, hg.apply_castLE j] using hmono _ _ hr)

/-- **Cross-order monotonicity pruning obstruction (nonexistence form)**: if `f : Fin ρ →o α`
violates `r : Fin m → Fin m → Prop` on its prefix indices, there is no prefix extension
`g : Fin m →o α` of `f` satisfying `∀ a b, r a b → g a ≤ g b`. -/
theorem not_exists_isPrefixExtension_forall_rel_le {ρ m : ℕ} (hρ : ρ ≤ m)
    (f : Fin ρ →o α) (r : Fin m → Fin m → Prop)
    (hviol : ∃ i j : Fin ρ, r (Fin.castLE hρ i) (Fin.castLE hρ j) ∧ ¬ f i ≤ f j) :
    ¬ ∃ g : Fin m →o α, IsPrefixExtension hρ f g ∧ ∀ a b : Fin m, r a b → g a ≤ g b :=
  fun ⟨_, hg, hmono⟩ ↦ not_forall_rel_le_of_isPrefixExtension hviol hg hmono

/-- **Pinned-target consistency pruning obstruction (pointwise form)**: if `f : Fin ρ →o α`
disagrees with `φ : Fin m → α` at some pinned index `Fin.castLE hρ i ∈ S`, then no prefix
extension `g : Fin m →o α` agrees with `φ` on `S`. -/
theorem not_forall_eqOn_of_isPrefixExtension {ρ m : ℕ} {hρ : ρ ≤ m}
    {f : Fin ρ →o α} {S : Set (Fin m)} {φ : Fin m → α}
    (hviol : ∃ i : Fin ρ, Fin.castLE hρ i ∈ S ∧ f i ≠ φ (Fin.castLE hρ i))
    {g : Fin m →o α} (hg : IsPrefixExtension hρ f g) :
    ¬ ∀ k ∈ S, g k = φ k := by
  obtain ⟨i, hiS, hne⟩ := hviol
  intro hpin
  exact hne ((hg.apply_castLE i).symm.trans (hpin _ hiS))

/-- **Pinned-target consistency pruning obstruction (nonexistence form)**: if `f : Fin ρ →o α`
disagrees with `φ : Fin m → α` on some pinned index in `S`, there is no prefix extension
`g : Fin m →o α` agreeing with `φ` on `S`. -/
theorem not_exists_isPrefixExtension_eqOn {ρ m : ℕ} (hρ : ρ ≤ m)
    (f : Fin ρ →o α) (S : Set (Fin m)) (φ : Fin m → α)
    (hviol : ∃ i : Fin ρ, Fin.castLE hρ i ∈ S ∧ f i ≠ φ (Fin.castLE hρ i)) :
    ¬ ∃ g : Fin m →o α, IsPrefixExtension hρ f g ∧ ∀ k ∈ S, g k = φ k :=
  fun ⟨_, hg, hpin⟩ ↦ not_forall_eqOn_of_isPrefixExtension hviol hg hpin

end PruningObstructions

section SiblingInclusion

variable {α : Type*} [Preorder α]

/-- When `f (Fin.last ρ) < b`, extending `f` by `b` at index `ρ + 1` leaves `(Fin.last ρ).castSucc`
outside the `b`-fiber. -/
theorem castSucc_last_notMem_fiberSet_snocSucc {ρ : ℕ} {f : Fin (ρ + 1) →o α} {b : α}
    (hlt : f (Fin.last ρ) < b) :
    (Fin.last ρ).castSucc ∉ (f.snocSucc b (le_of_lt hlt)).fiberSet b := by
  rw [mem_fiberSet_iff, snocSucc_castSucc]
  exact ne_of_lt hlt

/-- **Sibling-extension fiber insertion identity (`Set` form)**: if `f, f' : Fin (ρ + 1) →o α`
agree on `Fin.castSucc` with `f (Fin.last ρ) < f' (Fin.last ρ)`, then extending both by
`b := f' (Fin.last ρ)` inserts `(Fin.last ρ).castSucc` into the `b`-fiber. -/
theorem fiberSet_snocSucc_eq_insert {ρ : ℕ} {f f' : Fin (ρ + 1) →o α}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    (f'.snocSucc (f' (Fin.last ρ)) le_rfl).fiberSet (f' (Fin.last ρ)) =
      insert (Fin.last ρ).castSucc
        ((f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)).fiberSet (f' (Fin.last ρ))) := by
  ext j
  simp only [mem_fiberSet_iff, Set.mem_insert_iff]
  induction j using Fin.lastCases with
  | last =>
    simp only [snocSucc_last, (Fin.castSucc_ne_last (Fin.last ρ)).symm, false_or]
  | cast i =>
    simp only [snocSucc_castSucc, Fin.castSucc_inj]
    induction i using Fin.lastCases with
    | last =>
      simp only [ne_of_lt hlt, true_or]
    | cast k =>
      have hk : k.castSucc ≠ Fin.last ρ := Fin.castSucc_ne_last k
      simp only [hcast k, hk, false_or]

/-- **Sibling-extension fiber strict inclusion (`Set` form)**: if `f, f' : Fin (ρ + 1) →o α`
agree on `Fin.castSucc` with `f (Fin.last ρ) < f' (Fin.last ρ)`, then the `f' (Fin.last ρ)`-fiber
of `f.snocSucc (f' (Fin.last ρ)) _` is a strict subset of that of
`f'.snocSucc (f' (Fin.last ρ)) le_rfl`. -/
theorem fiberSet_snocSucc_ssubset {ρ : ℕ} {f f' : Fin (ρ + 1) →o α}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)).fiberSet (f' (Fin.last ρ)) ⊂
      (f'.snocSucc (f' (Fin.last ρ)) le_rfl).fiberSet (f' (Fin.last ρ)) := by
  rw [fiberSet_snocSucc_eq_insert hcast hlt]
  exact Set.ssubset_insert (castSucc_last_notMem_fiberSet_snocSucc hlt)

/-- **Sibling-extension fiber insertion identity (`Finset` form)**: finite-set formulation of
`OrderHom.fiberSet_snocSucc_eq_insert` when `[DecidableEq α]`. -/
theorem fiberFinset_snocSucc_eq_insert [DecidableEq α] {ρ : ℕ} {f f' : Fin (ρ + 1) →o α}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    (f'.snocSucc (f' (Fin.last ρ)) le_rfl).fiberFinset (f' (Fin.last ρ)) =
      insert (Fin.last ρ).castSucc
        ((f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)).fiberFinset (f' (Fin.last ρ))) := by
  apply Finset.coe_injective
  rw [Finset.coe_insert, coe_fiberFinset, coe_fiberFinset]
  exact fiberSet_snocSucc_eq_insert hcast hlt

/-- **Sibling-extension fiber strict inclusion (`Finset` form)**: finite-set formulation of
`OrderHom.fiberSet_snocSucc_ssubset` when `[DecidableEq α]`. -/
theorem fiberFinset_snocSucc_ssubset [DecidableEq α] {ρ : ℕ} {f f' : Fin (ρ + 1) →o α}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    (f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)).fiberFinset (f' (Fin.last ρ)) ⊂
      (f'.snocSucc (f' (Fin.last ρ)) le_rfl).fiberFinset (f' (Fin.last ρ)) := by
  rw [← Finset.coe_ssubset]
  simpa only [coe_fiberFinset] using fiberSet_snocSucc_ssubset hcast hlt

/-- **Sibling-extension fiber cardinality increment**: under the hypotheses of
`OrderHom.fiberFinset_snocSucc_eq_insert`, the `f' (Fin.last ρ)`-fiber gains exactly one element. -/
theorem card_fiberFinset_snocSucc_eq_add_one [DecidableEq α] {ρ : ℕ} {f f' : Fin (ρ + 1) →o α}
    (hcast : ∀ k : Fin ρ, f k.castSucc = f' k.castSucc)
    (hlt : f (Fin.last ρ) < f' (Fin.last ρ)) :
    ((f'.snocSucc (f' (Fin.last ρ)) le_rfl).fiberFinset (f' (Fin.last ρ))).card =
      ((f.snocSucc (f' (Fin.last ρ)) (le_of_lt hlt)).fiberFinset (f' (Fin.last ρ))).card + 1 := by
  rw [fiberFinset_snocSucc_eq_insert hcast hlt, Finset.card_insert_of_notMem]
  rw [← Finset.mem_coe, coe_fiberFinset]
  exact castSucc_last_notMem_fiberSet_snocSucc hlt

end SiblingInclusion

section Witnesses

/-- Concrete enumeration check: there are exactly `10` order-preserving maps `Fin 3 →o Fin 3`. -/
theorem card_fin_three_three : Fintype.card (Fin 3 →o Fin 3) = 10 := by
  rw [card_fin_eq_choose]; decide

/-- Boundary enumeration check: there is `1` order-preserving map `Fin 0 →o Fin 0`. -/
theorem card_fin_zero_zero : Fintype.card (Fin 0 →o Fin 0) = 1 := by
  rw [card_fin_eq_choose]; decide

/-- Empty-codomain boundary enumeration check: there are `0` order-preserving maps
`Fin 2 →o Fin 0`. -/
theorem card_fin_two_zero : Fintype.card (Fin 2 →o Fin 0) = 0 := by
  rw [card_fin_eq_choose]; decide

/-- Concrete monotone map `![0, 0, 1] : Fin 3 →o Fin 3`. -/
def finThreeZeroZeroOne : Fin 3 →o Fin 3 := ofAdjacent ![0, 0, 1] (by decide)

/-- Definitional unfolding of `OrderHom.finThreeZeroZeroOne`. -/
lemma finThreeZeroZeroOne_def :
    finThreeZeroZeroOne = ofAdjacent ![0, 0, 1] (by decide) := rfl

/-- Evaluation formula for `OrderHom.finThreeZeroZeroOne`. -/
@[simp, grind =]
lemma finThreeZeroZeroOne_apply (i : Fin 3) :
    finThreeZeroZeroOne i = (![0, 0, 1] : Fin 3 → Fin 3) i := rfl

/-- Concrete monotone extension `![0, 0, 1, 2] : Fin 4 →o Fin 3`. -/
def finFourZeroZeroOneTwo : Fin 4 →o Fin 3 := ofAdjacent ![0, 0, 1, 2] (by decide)

/-- Definitional unfolding of `OrderHom.finFourZeroZeroOneTwo`. -/
lemma finFourZeroZeroOneTwo_def :
    finFourZeroZeroOneTwo = ofAdjacent ![0, 0, 1, 2] (by decide) := rfl

/-- Evaluation formula for `OrderHom.finFourZeroZeroOneTwo`. -/
@[simp, grind =]
lemma finFourZeroZeroOneTwo_apply (i : Fin 4) :
    finFourZeroZeroOneTwo i = (![0, 0, 1, 2] : Fin 4 → Fin 3) i := rfl

/-- Concrete monotone sibling `![0, 1, 1] : Fin 3 →o Fin 3`. -/
def finThreeZeroOneOne : Fin 3 →o Fin 3 := ofAdjacent ![0, 1, 1] (by decide)

/-- Definitional unfolding of `OrderHom.finThreeZeroOneOne`. -/
lemma finThreeZeroOneOne_def :
    finThreeZeroOneOne = ofAdjacent ![0, 1, 1] (by decide) := rfl

/-- Evaluation formula for `OrderHom.finThreeZeroOneOne`. -/
@[simp, grind =]
lemma finThreeZeroOneOne_apply (i : Fin 3) :
    finThreeZeroOneOne i = (![0, 1, 1] : Fin 3 → Fin 3) i := rfl

/-- Concrete multi-element closed-target invariance witness: extending `![0, 0, 1] : Fin 3 →o Fin 3`
to `![0, 0, 1, 2] : Fin 4 →o Fin 3` preserves the 2-element closed fiber `{0, 1}` over `0`. -/
theorem closed_target_invariance_witness :
    (0 : Fin 3) ∈ finThreeZeroZeroOne.closedTargets ∧
      (finThreeZeroZeroOne.fiberFinset 0).card = 2 ∧
      IsPrefixExtension (by decide : 3 ≤ 4) finThreeZeroZeroOne finFourZeroZeroOneTwo ∧
      Finset.image (Fin.castLE (by decide : 3 ≤ 4)) (finThreeZeroZeroOne.fiberFinset 0) =
        finFourZeroZeroOneTwo.fiberFinset 0 := by
  have hmem : (0 : Fin 3) ∈ finThreeZeroZeroOne.closedTargets := by
    rw [mem_closedTargets_iff]
    exact ⟨⟨0, by simp⟩, by simp⟩
  have hcard : (finThreeZeroZeroOne.fiberFinset 0).card = 2 := by
    simp only [fiberFinset_def, finThreeZeroZeroOne_apply]
    decide
  have hext : IsPrefixExtension (by decide : 3 ≤ 4) finThreeZeroZeroOne finFourZeroZeroOneTwo := by
    rw [isPrefixExtension_iff_forall]
    simp only [finFourZeroZeroOneTwo_apply, finThreeZeroZeroOne_apply]
    decide
  exact ⟨hmem, hcard, hext, image_fiberFinset_eq_of_mem_closedTargets hext hmem⟩

/-- Concrete sibling strict-inclusion witness inside `Fin 3 →o Fin 3`: `![0, 0, 1]` and
`![0, 1, 1]` arise as `snocSucc` extensions of `![0, 0]` and `![0, 1]` at `1`, with fiber
strict inclusion `finThreeZeroZeroOne.fiberFinset 1 ⊂ finThreeZeroOneOne.fiberFinset 1` and
cardinalities `1` vs `2`. -/
theorem sibling_fiber_ssubset_witness :
    finThreeZeroZeroOne.fiberSet 1 ⊂ finThreeZeroOneOne.fiberSet 1 ∧
      finThreeZeroZeroOne.fiberFinset 1 ⊂ finThreeZeroOneOne.fiberFinset 1 ∧
      (finThreeZeroZeroOne.fiberFinset 1).card = 1 ∧
      (finThreeZeroOneOne.fiberFinset 1).card = 2 := by
  let p : Fin 2 →o Fin 3 := ofAdjacent ![0, 0] (by decide)
  let p' : Fin 2 →o Fin 3 := ofAdjacent ![0, 1] (by decide)
  have hcast : ∀ k : Fin 1, p k.castSucc = p' k.castSucc := by
    intro k; fin_cases k; rfl
  have hlt : p (Fin.last 1) < p' (Fin.last 1) := by
    change (0 : Fin 3) < 1; decide
  have hg : finThreeZeroZeroOne = p.snocSucc (p' (Fin.last 1)) (le_of_lt hlt) := by
    ext i; fin_cases i <;> rfl
  have hg' : finThreeZeroOneOne = p'.snocSucc (p' (Fin.last 1)) le_rfl := by
    ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg, hg']
    exact fiberSet_snocSucc_ssubset hcast hlt
  · rw [hg, hg']
    exact fiberFinset_snocSucc_ssubset hcast hlt
  · simp only [fiberFinset_def, finThreeZeroZeroOne_apply]
    decide
  · simp only [fiberFinset_def, finThreeZeroOneOne_apply]
    decide

/-- Concrete non-vacuity witness for both cross-order monotonicity and pinned-target consistency
pruning obstructions on prefixes of `Fin 3 →o Fin 3`. -/
theorem pruning_obstructions_witness :
    (¬ ∃ g : Fin 3 →o Fin 3,
      IsPrefixExtension (by decide : 2 ≤ 3)
        (ofAdjacent (![0, 1] : Fin 2 → Fin 3) (by decide)) g ∧
        ∀ a b : Fin 3, (a = 1 ∧ b = 0) → g a ≤ g b) ∧
      (¬ ∃ g : Fin 3 →o Fin 3,
        IsPrefixExtension (by decide : 2 ≤ 3)
          (ofAdjacent (![0, 1] : Fin 2 → Fin 3) (by decide)) g ∧
          ∀ k ∈ ({1} : Set (Fin 3)), g k = (2 : Fin 3)) := by
  refine ⟨not_exists_isPrefixExtension_forall_rel_le (by decide) _ _
      ⟨1, 0, ⟨rfl, rfl⟩, by simp⟩,
    not_exists_isPrefixExtension_eqOn (by decide) _ _ _
      ⟨1, Set.mem_singleton _, by simp⟩⟩

/-- **Sharpness of `[PartialOrder α]` in closed-target fiber invariance**: on the nontrivial
indiscrete preorder on `Bool`, there exist `f : Fin 2 →o Bool` and a prefix extension
`g : Fin 3 →o Bool` with `false ∈ f.closedTargets` such that `false` is not strictly below
`f.openTarget`, `g` maps the later index `2` back to `false`, and `g.fiberSet false` strictly
exceeds the `Fin.castLE` image of `f.fiberSet false`. -/
theorem exists_preorder_closedTargets_not_lt_and_fiberSet_ne :
    ∃ (α : Type) (inst : Preorder α), Nontrivial α ∧
      ∃ (f : @OrderHom (Fin 2) α _ inst) (g : @OrderHom (Fin 3) α _ inst) (b : α),
        @IsPrefixExtension α inst 2 3 (by decide) f g ∧
          b ∈ @closedTargets α inst 1 f ∧
          ¬ (@LT.lt α inst.toLT b (@openTarget α inst 1 f)) ∧
          (∃ k : Fin 3, g k = b ∧ 2 ≤ k.val) ∧
          @fiberSet α inst 3 g b ≠ Fin.castLE (by decide : 2 ≤ 3) '' @fiberSet α inst 2 f b := by
  let inst : Preorder Bool := Preorder.lift fun _ : Bool ↦ ()
  let f : @OrderHom (Fin 2) Bool _ inst :=
    { toFun := fun i ↦ i == 1
      monotone' := fun _ _ _ ↦ show (() : Unit) ≤ () from le_rfl }
  let g : @OrderHom (Fin 3) Bool _ inst :=
    { toFun := fun i ↦ i == 1
      monotone' := fun _ _ _ ↦ show (() : Unit) ≤ () from le_rfl }
  refine ⟨Bool, inst, inferInstance, f, g, false, ?_, ?_, ?_, ?_, ?_⟩
  · refine @OrderHom.ext _ _ _ inst _ _ (funext fun i ↦ ?_)
    fin_cases i <;> rfl
  · exact ⟨⟨0, rfl⟩, Bool.false_ne_true⟩
  · intro hlt
    exact not_le_of_gt hlt (show (() : Unit) ≤ () from le_rfl)
  · exact ⟨2, rfl, le_rfl⟩
  · intro heq
    have hmem : (2 : Fin 3) ∈ @fiberSet Bool inst 3 g false := rfl
    rw [heq] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    have hval : (Fin.castLE (by decide : 2 ≤ 3) i : Fin 3).val = (2 : Fin 3).val :=
      congrArg Fin.val hi
    have hi_lt := i.isLt
    simp only [Fin.val_castLE, Fin.val_two] at hval
    omega

end Witnesses

end OrderHom
