/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PFun

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Finite.Basic

/-!
# Partial Pairing Functions on `ℕ`

This module defines partial pairing functions (`Order.PairingFn`) on `ℕ`: partial functions
`ℕ →. ℕ` whose domain equals their range and which act as involutions on their domain (matching
elements of `ℕ` in pairs, as opposed to Cantor pairing functions `ℕ × ℕ → ℕ`), together with
constructors from involutive functions (`Order.PairingFn.ofInvolution`), two-element swaps
(`Order.PairingFn.swap`), the empty pairing (`Order.PairingFn.empty`), and uniform boundedness
(`Order.PairingFn.IsBounded`).

## Main definitions

* `Order.PairingFn`: structure of partial involutions `toPFun : ℕ →. ℕ` with `dom_eq_ran` and
  `involutive`.
* `Order.PairingFn.Dom`, `Order.PairingFn.apply`, `Order.PairingFn.equivDom`: domain, evaluation
  on the domain, and induced self-inverse bijection on `↥α.Dom`.
* `Order.PairingFn.empty`, `Order.PairingFn.ofInvolution`, `Order.PairingFn.swap`: canonical
  empty, involution-induced, and two-element swap constructors.
* `Order.PairingFn.IsBounded`: uniform displacement bound `|α(n) - n| ≤ N` on `α.Dom`.

## Main results

* `Order.PairingFn.toPFun_injective`, `Order.PairingFn.ext_apply`: injectivity of `toPFun` and
  pointwise domain-value extensionality.
* `Order.PairingFn.apply_mem_dom`, `Order.PairingFn.apply_apply`,
  `Order.PairingFn.apply_injective`, `Order.PairingFn.apply_eq_iff`: closure, involution,
  injectivity, and symmetry laws on `α.Dom`.
* `Order.PairingFn.dom_empty`, `Order.PairingFn.not_mem_dom_empty`,
  `Order.PairingFn.dom_ofInvolution`, `Order.PairingFn.apply_ofInvolution`,
  `Order.PairingFn.dom_swap`, `Order.PairingFn.mem_dom_swap_iff`, `Order.PairingFn.apply_swap`,
  `Order.PairingFn.apply_swap_left`, `Order.PairingFn.apply_swap_right`,
  `Order.PairingFn.swap_comm`: domain, evaluation, and symmetry API for constructors.
* `Order.PairingFn.isBounded_empty`, `Order.PairingFn.isBounded_swap`,
  `Order.PairingFn.isBounded_of_finite`, `Order.PairingFn.exists_total_not_isBounded`,
  `Order.PairingFn.exists_pairingFn_and_not_isBounded`: boundedness for `empty`, `swap`, and
  finite-domain pairings, together with an unbounded total pairing function.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3 (Functions
  and Relations), ISBN 978-0-12-238440-0.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 1 (Permutations and Involutions), ISBN 978-1-107-60262-5.
* Ram S. Dubey, Giorgio Laguzzi, *Equitable preference relations on infinite utility streams*,
  arXiv:2012.06481 (2020) (source licensed under CC BY 4.0).

## Tags

partial function, pairing function, involution, transposition, bounded displacement
-/

public section

namespace Order

/-- A pairing function is a partial function `ℕ →. ℕ` whose domain equals its range and
which is an involution on its domain (`α(α(n)) = n` for all `n ∈ dom(α)`). Note that this
refers to a partial involution matching elements in pairs, not a Cantor pairing `ℕ × ℕ → ℕ`. -/
@[ext]
structure PairingFn where
  /-- The underlying partial function `ℕ →. ℕ`. -/
  toPFun : ℕ →. ℕ
  /-- Equality of domain and range (`dom(α) = ran(α)`). -/
  dom_eq_ran : toPFun.Dom = toPFun.ran
  /-- Involution property on `dom(α)`: `α(α(n)) = n`. -/
  involutive : ∀ n (hn : n ∈ toPFun.Dom),
    toPFun.fn (toPFun.fn n hn) (dom_eq_ran ▸ ⟨n, Part.get_mem hn⟩) = n

namespace PairingFn

/-- Injectivity of the projection `PairingFn.toPFun`. -/
theorem toPFun_injective : Function.Injective PairingFn.toPFun :=
  fun _ _ h ↦ PairingFn.ext h

/-- The domain of a pairing function `α`. -/
@[expose]
def Dom (α : PairingFn) : Set ℕ :=
  α.toPFun.Dom

/-- Definitional unfolding of `Order.PairingFn.Dom`. -/
theorem dom_def (α : PairingFn) : α.Dom = α.toPFun.Dom :=
  rfl

/-- Characterization of membership in `α.Dom` via `α.toPFun.Dom`. -/
theorem mem_dom_iff (α : PairingFn) {n : ℕ} : n ∈ α.Dom ↔ n ∈ α.toPFun.Dom :=
  Iff.rfl

/-- The range of `α.toPFun` equals `α.Dom`. -/
theorem ran_eq_dom (α : PairingFn) : α.toPFun.ran = α.Dom :=
  α.dom_eq_ran.symm

/-- Evaluation of a pairing function `α` at `n ∈ α.Dom`. -/
@[expose]
def apply (α : PairingFn) (n : ℕ) (hn : n ∈ α.Dom) : ℕ :=
  α.toPFun.fn n hn

/-- Definitional unfolding of `Order.PairingFn.apply`. -/
theorem apply_def (α : PairingFn) (n : ℕ) (hn : n ∈ α.Dom) :
    α.apply n hn = α.toPFun.fn n hn :=
  rfl

/-- `α.apply n hn` belongs to `α.Dom`. -/
theorem apply_mem_dom (α : PairingFn) {n : ℕ} (hn : n ∈ α.Dom) : α.apply n hn ∈ α.Dom :=
  (Set.ext_iff.mp α.dom_eq_ran (α.apply n hn)).mpr ⟨n, Part.get_mem hn⟩

/-- `α` is an involution on `α.Dom`. -/
@[simp, grind =]
theorem apply_apply (α : PairingFn) {n : ℕ} (hn : n ∈ α.Dom) :
    α.apply (α.apply n hn) (α.apply_mem_dom hn) = n :=
  α.involutive n hn

/-- Applying `α` is injective on `α.Dom`. -/
theorem apply_injective (α : PairingFn) {m n : ℕ} (hm : m ∈ α.Dom) (hn : n ∈ α.Dom)
    (h : α.apply m hm = α.apply n hn) : m = n := by
  have hsub : (⟨α.apply m hm, α.apply_mem_dom hm⟩ : α.Dom) =
      ⟨α.apply n hn, α.apply_mem_dom hn⟩ := Subtype.ext h
  have h1 := congrArg (fun k : α.Dom ↦ α.apply k.val k.property) hsub
  simpa only [apply_apply] using h1

private lemma apply_eq_of_eq (α : PairingFn) {m n : ℕ} (hm : m ∈ α.Dom) (hn : n ∈ α.Dom)
    (h : α.apply m hm = n) : α.apply n hn = m := by
  have hsub : (⟨α.apply m hm, α.apply_mem_dom hm⟩ : α.Dom) = ⟨n, hn⟩ := Subtype.ext h
  have h1 := congrArg (fun k : α.Dom ↦ α.apply k.val k.property) hsub
  simpa only [apply_apply] using h1.symm

/-- `α.apply m hm = n` holds if and only if `α.apply n hn = m`. -/
theorem apply_eq_iff (α : PairingFn) {m n : ℕ} (hm : m ∈ α.Dom) (hn : n ∈ α.Dom) :
    α.apply m hm = n ↔ α.apply n hn = m :=
  ⟨apply_eq_of_eq α hm hn, apply_eq_of_eq α hn hm⟩

private lemma mem_toPFun_of_dom_eq {α β : PairingFn} (hdom : α.Dom = β.Dom)
    (happ : ∀ n (hα : n ∈ α.Dom) (hβ : n ∈ β.Dom), α.apply n hα = β.apply n hβ)
    {n x : ℕ} (hx : x ∈ α.toPFun n) : x ∈ β.toPFun n := by
  have hα : n ∈ α.Dom := Part.dom_iff_mem.mpr ⟨x, hx⟩
  have hβ : n ∈ β.Dom := hdom ▸ hα
  have heq : α.apply n hα = x := Part.mem_unique (Part.get_mem hα) hx
  rw [← heq, happ n hα hβ]
  exact Part.get_mem hβ

/-- Pointwise extensionality for `PairingFn`: equality of domains and values on the domain implies
equality of pairing functions. -/
theorem ext_apply {α β : PairingFn} (hdom : α.Dom = β.Dom)
    (happ : ∀ n (hα : n ∈ α.Dom) (hβ : n ∈ β.Dom), α.apply n hα = β.apply n hβ) :
    α = β := by
  apply toPFun_injective
  ext n x
  refine ⟨mem_toPFun_of_dom_eq hdom happ, mem_toPFun_of_dom_eq hdom.symm fun m hβ hα ↦ ?_⟩
  exact (happ m hα hβ).symm

/-- Self-inverse equivalence on the subtype `↥α.Dom` induced by `α.apply`. -/
@[expose]
def equivDom (α : PairingFn) : ↥α.Dom ≃ ↥α.Dom where
  toFun k := ⟨α.apply k.val k.property, α.apply_mem_dom k.property⟩
  invFun k := ⟨α.apply k.val k.property, α.apply_mem_dom k.property⟩
  left_inv k := Subtype.ext (α.apply_apply k.property)
  right_inv k := Subtype.ext (α.apply_apply k.property)

/-- Evaluation of `α.equivDom` on `k : ↥α.Dom`. -/
@[simp, grind =]
theorem equivDom_apply (α : PairingFn) (k : ↥α.Dom) :
    (α.equivDom k : ℕ) = α.apply k.val k.property :=
  rfl

/-- `α.equivDom.symm` agrees with `α.equivDom`. -/
@[simp]
theorem equivDom_symm (α : PairingFn) : α.equivDom.symm = α.equivDom :=
  rfl

/-- The empty pairing function with empty domain and empty range. -/
@[expose]
def empty : PairingFn where
  toPFun := fun _ ↦ Part.none
  dom_eq_ran := by
    ext n
    simp only [PFun.Dom, PFun.ran, Set.mem_ofPred_eq, Part.not_none_dom,
      Part.notMem_none, exists_false]
  involutive := fun _ hn ↦ False.elim (Part.not_none_dom (α := ℕ) hn)

/-- Definitional unfolding of `Order.PairingFn.empty`. -/
theorem empty_def : empty =
    ⟨fun _ ↦ Part.none,
      by ext n; simp [PFun.Dom, PFun.ran],
      fun _ hn ↦ (by simp [PFun.Dom] at hn : False).elim⟩ :=
  rfl

/-- The domain of `PairingFn.empty` is empty. -/
@[simp, grind =]
theorem dom_empty : empty.Dom = ∅ :=
  rfl

/-- No natural number lies in `PairingFn.empty.Dom`. -/
theorem not_mem_dom_empty (n : ℕ) : n ∉ empty.Dom :=
  Set.notMem_empty n

/-- Construct a `PairingFn` from a subset `S : Set ℕ` and an involution `f : ℕ → ℕ` preserving
`S`. -/
@[expose]
def ofInvolution (S : Set ℕ) (f : ℕ → ℕ) (hmem : ∀ n ∈ S, f n ∈ S)
    (hinv : ∀ n ∈ S, f (f n) = n) : PairingFn where
  toPFun := fun n ↦ ⟨n ∈ S, fun _ ↦ f n⟩
  dom_eq_ran := by
    ext n
    simp only [PFun.dom_mk, Set.mem_ofPred_eq, PFun.ran, Part.mem_mk_iff]
    constructor
    · intro hn
      exact ⟨f n, hmem n hn, hinv n hn⟩
    · rintro ⟨m, hm, rfl⟩
      exact hmem m hm
  involutive := fun n hn ↦ hinv n hn

/-- The domain of `ofInvolution S f hmem hinv` equals `S`. -/
@[simp, grind =]
theorem dom_ofInvolution (S : Set ℕ) (f : ℕ → ℕ) (hmem : ∀ n ∈ S, f n ∈ S)
    (hinv : ∀ n ∈ S, f (f n) = n) :
    (ofInvolution S f hmem hinv).Dom = S :=
  rfl

/-- On `n ∈ S`, `(ofInvolution S f hmem hinv).apply n hn` equals `f n`. -/
@[simp, grind =]
theorem apply_ofInvolution (S : Set ℕ) (f : ℕ → ℕ) (hmem : ∀ n ∈ S, f n ∈ S)
    (hinv : ∀ n ∈ S, f (f n) = n) (n : ℕ) (hn : n ∈ S) :
    (ofInvolution S f hmem hinv).apply n hn = f n :=
  rfl

/-- Two-element swap pairing function on `{i, j}`. -/
@[expose]
def swap (i j : ℕ) : PairingFn :=
  ofInvolution {i, j} (Equiv.swap i j)
    (fun _ hn ↦ by
      rcases hn with rfl | rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.swap_apply_left, or_true]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.swap_apply_right, true_or])
    (fun n _ ↦ Equiv.swap_apply_self i j n)

/-- The domain of `swap i j` is `{i, j}`. -/
@[simp, grind =]
theorem dom_swap (i j : ℕ) : (swap i j).Dom = {i, j} :=
  rfl

/-- Membership characterization for `(swap i j).Dom`. -/
theorem mem_dom_swap_iff (i j n : ℕ) : n ∈ (swap i j).Dom ↔ n = i ∨ n = j := by
  simp only [dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Evaluating `swap i j` on `{i, j}` yields `Equiv.swap i j`. -/
@[simp, grind =]
theorem apply_swap (i j n : ℕ) (hn : n ∈ (swap i j).Dom) :
    (swap i j).apply n hn = Equiv.swap i j n :=
  rfl

/-- `swap i j` sends `i` to `j`. -/
theorem apply_swap_left (i j : ℕ) (hi : i ∈ (swap i j).Dom := by simp) :
    (swap i j).apply i hi = j := by
  simp only [apply_swap, Equiv.swap_apply_left]

/-- `swap i j` sends `j` to `i`. -/
theorem apply_swap_right (i j : ℕ) (hj : j ∈ (swap i j).Dom := by simp) :
    (swap i j).apply j hj = i := by
  simp only [apply_swap, Equiv.swap_apply_right]

/-- Symmetry of two-element swap pairings. -/
theorem swap_comm (i j : ℕ) : swap i j = swap j i := by
  apply ext_apply
  · exact Set.pair_comm i j
  · intro n _ _
    simp only [apply_swap]
    rw [Equiv.swap_comm]

/-- A pairing function `α` is bounded if `|α(n) - n|` is uniformly bounded over `n ∈ α.Dom`. -/
@[expose]
def IsBounded (α : PairingFn) : Prop :=
  ∃ N : ℕ, ∀ n (hn : n ∈ α.Dom), Int.natAbs ((α.apply n hn : ℤ) - n) ≤ N

/-- Definitional unfolding of `Order.PairingFn.IsBounded`. -/
theorem isBounded_def (α : PairingFn) :
    α.IsBounded = ∃ N : ℕ, ∀ n (hn : n ∈ α.Dom), Int.natAbs ((α.apply n hn : ℤ) - n) ≤ N :=
  rfl

/-- Characterization of `Order.PairingFn.IsBounded`. -/
theorem isBounded_iff {α : PairingFn} :
    α.IsBounded ↔ ∃ N : ℕ, ∀ n (hn : n ∈ α.Dom), Int.natAbs ((α.apply n hn : ℤ) - n) ≤ N :=
  Iff.rfl

/-- `PairingFn.empty` is vacuously bounded. -/
theorem isBounded_empty : empty.IsBounded :=
  ⟨0, fun n hn ↦ False.elim (not_mem_dom_empty n hn)⟩

/-- Every two-element swap `PairingFn.swap i j` is bounded. -/
theorem isBounded_swap (i j : ℕ) : (swap i j).IsBounded := by
  refine ⟨max i j, fun n hn ↦ ?_⟩
  rcases (mem_dom_swap_iff i j n).mp hn with rfl | rfl
  · simp only [apply_swap, Equiv.swap_apply_left]
    omega
  · simp only [apply_swap, Equiv.swap_apply_right]
    omega

/-- Every pairing function with finite domain is bounded. -/
theorem isBounded_of_finite {α : PairingFn} (hfin : α.Dom.Finite) : α.IsBounded := by
  classical
  have haux : ∀ F : Finset ℕ, ∃ N : ℕ,
      ∀ n ∈ F, ∀ hn : n ∈ α.Dom, Int.natAbs ((α.apply n hn : ℤ) - n) ≤ N := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨0, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
    | insert a s _ ih =>
      obtain ⟨N, hN⟩ := ih
      by_cases ha : a ∈ α.Dom
      · refine ⟨max (Int.natAbs ((α.apply a ha : ℤ) - a)) N, fun n hn hnDom ↦ ?_⟩
        rcases Finset.mem_insert.mp hn with rfl | hns
        · exact le_max_left _ _
        · exact (hN n hns hnDom).trans (le_max_right _ _)
      · refine ⟨N, fun n hn hnDom ↦ ?_⟩
        rcases Finset.mem_insert.mp hn with rfl | hns
        · exact absurd hnDom ha
        · exact hN n hns hnDom
  obtain ⟨N, hN⟩ := haux hfin.toFinset
  exact ⟨N, fun n hn ↦ hN n (hfin.mem_toFinset.mpr hn) hn⟩

private def sqrtPairSwap (n : ℕ) : ℕ :=
  let b := Nat.sqrt n
  if n = b * b then b * b + b
  else if n = b * b + b then b * b
  else n

private lemma sqrtPairSwap_sq (k : ℕ) : sqrtPairSwap (k * k) = k * k + k := by
  dsimp only [sqrtPairSwap]
  rw [Nat.sqrt_eq k]
  exact ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim

private lemma sqrtPairSwap_sq_add (k : ℕ) : sqrtPairSwap (k * k + k) = k * k := by
  by_cases hk : k = 0
  · subst hk
    decide
  · dsimp only [sqrtPairSwap]
    rw [Nat.sqrt_add_eq k (Nat.le_add_left k k)]
    have hne : k * k + k ≠ k * k := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma sqrtPairSwap_involutive (n : ℕ) : sqrtPairSwap (sqrtPairSwap n) = n := by
  by_cases h1 : n = Nat.sqrt n * Nat.sqrt n
  · have hfn : sqrtPairSwap n = Nat.sqrt n * Nat.sqrt n + Nat.sqrt n := by
      dsimp only [sqrtPairSwap]
      exact ite_eq_left_iff.mpr fun hne ↦ (hne h1).elim
    rw [hfn, sqrtPairSwap_sq_add, ← h1]
  · by_cases h2 : n = Nat.sqrt n * Nat.sqrt n + Nat.sqrt n
    · have hfn : sqrtPairSwap n = Nat.sqrt n * Nat.sqrt n := by
        dsimp only [sqrtPairSwap]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
      rw [hfn, sqrtPairSwap_sq, ← h2]
    · have hfn : sqrtPairSwap n = n := by
        dsimp only [sqrtPairSwap]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
      rw [hfn, hfn]

/-- There exists an unbounded total pairing function on `ℕ`, swapping `k * k` and `k * k + k`
for every `k : ℕ`. -/
theorem exists_total_not_isBounded :
    ∃ β : PairingFn, β.Dom = Set.univ ∧ ¬ β.IsBounded := by
  let β := ofInvolution Set.univ sqrtPairSwap (fun _ _ ↦ Set.mem_univ _)
    (fun n _ ↦ sqrtPairSwap_involutive n)
  refine ⟨β, rfl, fun ⟨N, hN⟩ ↦ ?_⟩
  have hmem : (N + 1) * (N + 1) ∈ β.Dom := Set.mem_univ _
  have hbound := hN ((N + 1) * (N + 1)) hmem
  have happly : β.apply ((N + 1) * (N + 1)) hmem = (N + 1) * (N + 1) + (N + 1) :=
    sqrtPairSwap_sq (N + 1)
  rw [happly] at hbound
  omega

/-- There exist both a bounded nonempty pairing function (`swap 0 3`) and an unbounded total
pairing function on `ℕ`. -/
theorem exists_pairingFn_and_not_isBounded :
    (∃ α : PairingFn, α.Dom.Nonempty ∧ α.IsBounded) ∧
      (∃ β : PairingFn, β.Dom = Set.univ ∧ ¬ β.IsBounded) :=
  ⟨⟨swap 0 3, ⟨0, by simp only [dom_swap, Set.mem_insert_iff, true_or]⟩,
    isBounded_swap 0 3⟩, exists_total_not_isBounded⟩

end PairingFn

end Order
