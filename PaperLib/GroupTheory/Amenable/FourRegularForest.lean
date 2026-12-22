module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic

/-!
# Spanning 4-Regular Forests and Free `FreeGroup (Fin 2)` Actions

This module establishes two combinatorial tools used in the construction of paradoxical
decompositions and free actions of the non-abelian free group of rank 2 on metric spaces:

1. A bounded-choice Cantor–Schröder–Bernstein theorem: any injection `φ : X × Fin n → X` (with
   `n ≠ 0`) can be upgraded to a bijection `β : X × Fin n ≃ X` such that every `β (x, i)` equals
   either `φ (x, i)` or `x`.
2. From any bijection `β : X × Fin 3 ≃ X` with bounded displacement `dist x (β (x, i)) ≤ R`, every
   connected component of the induced 3-to-1 functional graph carries a spanning 4-regular rooted
   tree whose edges have length at most `2 * max R 0`. Identifying each tree with the Cayley graph
   of `FreeGroup (Fin 2)` yields a free `MulAction (FreeGroup (Fin 2)) X` with linear displacement
   bound `dist x (γ • x) ≤ 2 * max R 0 * FreeGroup.norm γ`.

All results are proved under standard Lean axioms.

## Main results

* `PaperLib.Group.exists_equiv_fin_of_injective`: bounded-choice Cantor–Schröder–Bernstein
  bijection from an injection `X × Fin n → X`.
* `PaperLib.Group.exists_free_bounded_freeGroup_action_of_equiv_fin3`: free
  `MulAction (FreeGroup (Fin 2)) X` with linear displacement bound from a bounded-displacement
  bijection `X × Fin 3 ≃ X`.

## References

* K. Whyte, *Amenability, bi-Lipschitz equivalence, and the von Neumann conjecture*,
  Duke Math. J. 99(1) (1999), 93–112.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*,
  Springer Monographs in Mathematics, Springer-Verlag, 2010, Chapter 4.
-/

public section

namespace PaperLib.Group

universe u

/-! ### Bounded-choice Cantor–Schröder–Bernstein -/

/-- Bounded-choice Cantor–Schröder–Bernstein theorem: given an injection `φ : X × Fin n → X` with
`n ≠ 0`, there exists a bijection `β : X × Fin n ≃ X` such that for every `x : X` and `i : Fin n`,
either `β (x, i) = φ (x, i)` or `β (x, i) = x`. -/
theorem exists_equiv_fin_of_injective {X : Type u} {n : ℕ} [NeZero n]
    (φ : X × Fin n → X) (hφ : Function.Injective φ) :
    ∃ β : X × Fin n ≃ X, ∀ x i, β (x, i) = φ (x, i) ∨ β (x, i) = x := by
  classical
  let ψ : X → X × Fin n := fun x ↦ (x, 0)
  let h : X × Fin n → X × Fin n := fun z ↦ ψ (φ z)
  let S₀ : Set (X × Fin n) := {z | z.2 ≠ 0}
  let S : Set (X × Fin n) := {z | ∃ k : ℕ, ∃ z₀ ∈ S₀, h^[k] z₀ = z}
  let f : X × Fin n → X := fun z ↦ if z ∈ S then φ z else z.1
  have hnotS_snd : ∀ z, z ∉ S → z.2 = 0 := by
    intro z hz
    by_contra hne
    exact hz ⟨0, z, hne, rfl⟩
  have hf_inj : Function.Injective f := by
    intro z₁ z₂ heq
    by_cases h₁ : z₁ ∈ S <;> by_cases h₂ : z₂ ∈ S
    · simp only [f, h₁, h₂, ↓reduceIte] at heq
      exact hφ heq
    · simp only [f, h₁, h₂, ↓reduceIte] at heq
      rcases h₁ with ⟨k, z₀, hz₀, hk⟩
      have hz₂_eq : z₂ = h z₁ := Prod.ext heq.symm (hnotS_snd z₂ h₂)
      exact False.elim (h₂ ⟨k + 1, z₀, hz₀, by rw [Function.iterate_succ_apply', hk, hz₂_eq]⟩)
    · simp only [f, h₁, h₂, ↓reduceIte] at heq
      rcases h₂ with ⟨k, z₀, hz₀, hk⟩
      have hz₁_eq : z₁ = h z₂ := Prod.ext heq (hnotS_snd z₁ h₁)
      exact False.elim (h₁ ⟨k + 1, z₀, hz₀, by rw [Function.iterate_succ_apply', hk, hz₁_eq]⟩)
    · simp only [f, h₁, h₂, ↓reduceIte] at heq
      exact Prod.ext heq ((hnotS_snd z₁ h₁).trans (hnotS_snd z₂ h₂).symm)
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy : (y, (0 : Fin n)) ∈ S
    · rcases hy with ⟨k, z₀, hz₀, hk⟩
      cases k with
      | zero =>
        simp only [Function.iterate_zero_apply] at hk
        exact False.elim (hz₀ (congrArg Prod.snd hk))
      | succ k' =>
        rw [Function.iterate_succ_apply'] at hk
        refine ⟨h^[k'] z₀, ?_⟩
        have hmem : h^[k'] z₀ ∈ S := ⟨k', z₀, hz₀, rfl⟩
        simp only [f, hmem, ↓reduceIte]
        exact congrArg Prod.fst hk
    · refine ⟨(y, 0), ?_⟩
      simp only [f, hy, ↓reduceIte]
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun x i ↦ ?_⟩
  change f (x, i) = φ (x, i) ∨ f (x, i) = x
  by_cases hmem : (x, i) ∈ S
  · left; simp only [f, hmem, ↓reduceIte]
  · right; simp only [f, hmem, ↓reduceIte]

/-! ### Part A: Rooted 4-regular trees and `FreeGroup (Fin 2)` actions -/

private structure RootedTree4 (K : Type u) where
  root : K
  parent : K → K
  parent_root : parent root = root
  rank : K → ℕ
  rank_parent_lt : ∀ x, x ≠ root → rank (parent x) < rank x
  rootChild : Fin 2 × Bool → K
  rootChild_inj : Function.Injective rootChild
  rootChild_parent : ∀ ℓ, parent (rootChild ℓ) = root
  rootChild_ne_root : ∀ ℓ, rootChild ℓ ≠ root
  rootChild_surj : ∀ y, y ≠ root → parent y = root → ∃ ℓ, rootChild ℓ = y
  nodeChild : (x : K) → x ≠ root → Fin 3 → K
  nodeChild_inj : ∀ x hx, Function.Injective (nodeChild x hx)
  nodeChild_parent : ∀ x hx i, parent (nodeChild x hx i) = x
  nodeChild_surj : ∀ x hx y, y ≠ root → parent y = x → ∃ i, nodeChild x hx i = y

private theorem RootedTree4.nodeChild_ne_root {K : Type u} (T : RootedTree4 K)
    (x : K) (hx : x ≠ T.root) (i : Fin 3) : T.nodeChild x hx i ≠ T.root := by
  intro h
  have hp := T.nodeChild_parent x hx i
  rw [h, T.parent_root] at hp
  exact hx hp.symm

private def invLetter (p : Fin 2 × Bool) : Fin 2 × Bool := (p.1, !p.2)

private theorem ne_invLetter_iff {a b : Fin 2 × Bool} :
    a ≠ invLetter b ↔ (a.1 = b.1 → a.2 = b.2) := by
  revert a b; decide

private noncomputable def otherLetterEquiv (ℓ : Fin 2 × Bool) :
    {ℓ' : Fin 2 × Bool // ℓ' ≠ ℓ} ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (by revert ℓ; decide)

private noncomputable def evalWord {K : Type u} (T : RootedTree4 K) :
    List (Fin 2 × Bool) → K
  | [] => T.root
  | [a] => T.rootChild a
  | a :: b :: tl =>
    if h : a ≠ invLetter b then
      @dite _ (evalWord T (b :: tl) ≠ T.root) (Classical.propDecidable _)
        (fun hr ↦
          T.nodeChild (evalWord T (b :: tl)) hr (otherLetterEquiv (invLetter b) ⟨a, h⟩))
        (fun _ ↦ T.root)
    else T.root

private theorem evalWord_ne_root {K : Type u} (T : RootedTree4 K) :
    ∀ {L : List (Fin 2 × Bool)}, FreeGroup.IsReduced L → L ≠ [] → evalWord T L ≠ T.root
  | [], _, hne => absurd rfl hne
  | [a], _, _ => T.rootChild_ne_root a
  | a :: b :: tl, hred, _ => by
    rw [FreeGroup.isReduced_cons_cons] at hred
    have h : a ≠ invLetter b := ne_invLetter_iff.mpr hred.1
    have hr : evalWord T (b :: tl) ≠ T.root :=
      evalWord_ne_root T hred.2 (List.cons_ne_nil b tl)
    rw [evalWord, dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hr)]
    exact T.nodeChild_ne_root _ hr _

private theorem parent_evalWord {K : Type u} (T : RootedTree4 K)
    {a : Fin 2 × Bool} {tl : List (Fin 2 × Bool)}
    (hred : FreeGroup.IsReduced (a :: tl)) :
    T.parent (evalWord T (a :: tl)) = evalWord T tl := by
  cases tl with
  | nil => exact T.rootChild_parent a
  | cons b tl' =>
    rw [FreeGroup.isReduced_cons_cons] at hred
    have h : a ≠ invLetter b := ne_invLetter_iff.mpr hred.1
    have hr : evalWord T (b :: tl') ≠ T.root :=
      evalWord_ne_root T hred.2 (List.cons_ne_nil b tl')
    rw [evalWord, dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hr)]
    exact T.nodeChild_parent _ hr _

private theorem evalWord_inj {K : Type u} (T : RootedTree4 K) :
    ∀ {L₁ L₂ : List (Fin 2 × Bool)},
      FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      evalWord T L₁ = evalWord T L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: tl, _, h₂, heq =>
    absurd heq.symm (evalWord_ne_root T h₂ (List.cons_ne_nil b tl))
  | a :: tl, [], h₁, _, heq =>
    absurd heq (evalWord_ne_root T h₁ (List.cons_ne_nil a tl))
  | [a], [b], _, _, heq => congrArg (fun x ↦ [x]) (T.rootChild_inj heq)
  | [a], c :: d :: tl, h₁, h₂, heq => by
    have hp := congrArg T.parent heq
    rw [parent_evalWord T h₁, parent_evalWord T h₂] at hp
    exact absurd hp.symm (evalWord_ne_root T (FreeGroup.isReduced_cons_cons.mp h₂).2
      (List.cons_ne_nil d tl))
  | a :: b :: tl, [c], h₁, h₂, heq => by
    have hp := congrArg T.parent heq
    rw [parent_evalWord T h₁, parent_evalWord T h₂] at hp
    exact absurd hp (evalWord_ne_root T (FreeGroup.isReduced_cons_cons.mp h₁).2
      (List.cons_ne_nil b tl))
  | a :: b :: tl, a' :: b' :: tl', h₁, h₂, heq => by
    have hp := congrArg T.parent heq
    rw [parent_evalWord T h₁, parent_evalWord T h₂] at hp
    have h₁' := (FreeGroup.isReduced_cons_cons.mp h₁).2
    have h₂' := (FreeGroup.isReduced_cons_cons.mp h₂).2
    have htl : b :: tl = b' :: tl' := evalWord_inj T h₁' h₂' hp
    rcases List.cons.inj htl with ⟨rfl, rfl⟩
    have ha : a ≠ invLetter b := ne_invLetter_iff.mpr (FreeGroup.isReduced_cons_cons.mp h₁).1
    have ha' : a' ≠ invLetter b := ne_invLetter_iff.mpr (FreeGroup.isReduced_cons_cons.mp h₂).1
    have hr : evalWord T (b :: tl) ≠ T.root :=
      evalWord_ne_root T h₁' (List.cons_ne_nil b tl)
    rw [evalWord, dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true hr),
        evalWord, dite_eq_left_of_eq_true (eq_true ha'),
          dite_eq_left_of_eq_true (eq_true hr)] at heq
    have hi := T.nodeChild_inj _ hr heq
    have hs := (otherLetterEquiv (invLetter b)).injective hi
    have haeq : a = a' := congrArg Subtype.val hs
    rw [haeq]

private theorem evalWord_surj {K : Type u} (T : RootedTree4 K) (x : K) :
    ∃ L : List (Fin 2 × Bool), FreeGroup.IsReduced L ∧ evalWord T L = x := by
  suffices h : ∀ n : ℕ, ∀ y : K, T.rank y = n →
      ∃ L : List (Fin 2 × Bool), FreeGroup.IsReduced L ∧ evalWord T L = y from
    h (T.rank x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    by_cases hroot : y = T.root
    · exact ⟨[], FreeGroup.IsReduced.nil, hroot.symm⟩
    · have hlt : T.rank (T.parent y) < n := hy ▸ T.rank_parent_lt y hroot
      rcases ih (T.rank (T.parent y)) hlt (T.parent y) rfl with ⟨L, hred, hL⟩
      cases L with
      | nil =>
        rcases T.rootChild_surj y hroot hL.symm with ⟨a, ha⟩
        exact ⟨[a], FreeGroup.IsReduced.singleton, ha⟩
      | cons b tl =>
        have hr : evalWord T (b :: tl) ≠ T.root :=
          evalWord_ne_root T hred (List.cons_ne_nil b tl)
        have hpr : T.parent y ≠ T.root := hL ▸ hr
        rcases T.nodeChild_surj (T.parent y) hpr y hroot rfl with ⟨i, hi⟩
        let aSub := (otherLetterEquiv (invLetter b)).symm i
        refine ⟨aSub.val :: b :: tl, ?_, ?_⟩
        · rw [FreeGroup.isReduced_cons_cons]
          exact ⟨ne_invLetter_iff.mp aSub.property, hred⟩
        · rw [evalWord, dite_eq_left_of_eq_true (eq_true aSub.property),
          dite_eq_left_of_eq_true (eq_true hr)]
          have hsub : (⟨aSub.val, aSub.property⟩ : {ℓ' // ℓ' ≠ invLetter b}) = aSub := rfl
          rw [hsub, Equiv.apply_symm_apply]
          have hcast : T.nodeChild (evalWord T (b :: tl)) hr i =
              T.nodeChild (T.parent y) hpr i := by
            congr 1
          rw [hcast, hi]

private noncomputable def evalFreeEquiv {K : Type u} (T : RootedTree4 K) :
    FreeGroup (Fin 2) ≃ K :=
  Equiv.ofBijective (fun w ↦ evalWord T w.toWord)
    ⟨fun w₁ w₂ heq ↦
      FreeGroup.toWord_injective
        (evalWord_inj T FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord heq),
     fun x ↦ by
      rcases evalWord_surj T x with ⟨L, hred, hL⟩
      refine ⟨FreeGroup.mk L, ?_⟩
      change evalWord T (FreeGroup.mk L).toWord = x
      rw [FreeGroup.toWord_mk, hred.reduce_eq, hL]⟩

private theorem freeGroup_action_of_rootedTree4 {K : Type u} [MetricSpace K]
    (T : RootedTree4 K) {C : ℝ} (hC : ∀ x : K, dist x (T.parent x) ≤ C) :
    ∃ inst : MulAction (FreeGroup (Fin 2)) K,
      let _ := inst
      (∀ γ : FreeGroup (Fin 2), ∀ x : K, γ • x = x → γ = 1) ∧
      ∀ γ : FreeGroup (Fin 2), ∀ x : K,
        dist x (γ • x) ≤ C * (FreeGroup.norm γ : ℝ) := by
  let Φ := evalFreeEquiv T
  let inst : MulAction (FreeGroup (Fin 2)) K :=
    { smul := fun γ x ↦ Φ (γ * Φ.symm x)
      one_smul := fun x ↦ by simp [HSMul.hSMul, SMul.smul]
      mul_smul := fun γ₁ γ₂ x ↦ by simp [HSMul.hSMul, SMul.smul, mul_assoc] }
  have hstep : ∀ (ℓ : Fin 2 × Bool) (w : FreeGroup (Fin 2)),
      dist (Φ w) (Φ (FreeGroup.mk [ℓ] * w)) ≤ C := by
    intro ⟨i, b⟩ w
    have htw := FreeGroup.toWord_mk_mul_eq i b w
    cases hw : w.toWord with
    | nil =>
      rw [hw] at htw
      simp only [List.head?_nil, reduceCtorEq, ↓reduceIte] at htw
      have hp : T.parent (Φ (FreeGroup.mk [(i, b)] * w)) = Φ w := by
        change T.parent (evalWord T (FreeGroup.mk [(i, b)] * w).toWord) = evalWord T w.toWord
        have hred := FreeGroup.isReduced_toWord (x := FreeGroup.mk [(i, b)] * w)
        rw [htw] at hred ⊢
        rw [parent_evalWord T hred, hw]
      rw [dist_comm, ← hp]
      exact hC _
    | cons c tl =>
      rw [hw] at htw
      by_cases hc : c = (i, !b)
      · subst hc
        simp only [List.head?_cons, ↓reduceIte, List.tail_cons] at htw
        have hp : T.parent (Φ w) = Φ (FreeGroup.mk [(i, b)] * w) := by
          change T.parent (evalWord T w.toWord) = evalWord T (FreeGroup.mk [(i, b)] * w).toWord
          have hred := FreeGroup.isReduced_toWord (x := w)
          rw [hw] at hred ⊢
          rw [htw, parent_evalWord T hred]
        rw [← hp]
        exact hC _
      · have hne : (some c = some (i, !b)) = False := eq_false (fun h ↦ hc (Option.some.inj h))
        simp only [List.head?_cons, hne, ↓reduceIte] at htw
        have hp : T.parent (Φ (FreeGroup.mk [(i, b)] * w)) = Φ w := by
          change T.parent (evalWord T (FreeGroup.mk [(i, b)] * w).toWord) = evalWord T w.toWord
          have hred := FreeGroup.isReduced_toWord (x := FreeGroup.mk [(i, b)] * w)
          rw [htw] at hred ⊢
          rw [parent_evalWord T hred, hw]
        rw [dist_comm, ← hp]
        exact hC _
  have hlist : ∀ (L : List (Fin 2 × Bool)) (w : FreeGroup (Fin 2)),
      dist (Φ w) (Φ (FreeGroup.mk L * w)) ≤ C * (L.length : ℝ) := by
    intro L
    induction L with
    | nil =>
      intro w
      rw [← FreeGroup.one_eq_mk, one_mul, dist_self]
      simp
    | cons ℓ tl ih =>
      intro w
      have hmul : FreeGroup.mk (ℓ :: tl) * w = FreeGroup.mk [ℓ] * (FreeGroup.mk tl * w) := by
        rw [← mul_assoc, FreeGroup.mul_mk, List.singleton_append]
      rw [hmul]
      calc dist (Φ w) (Φ (FreeGroup.mk [ℓ] * (FreeGroup.mk tl * w)))
          ≤ dist (Φ w) (Φ (FreeGroup.mk tl * w)) +
              dist (Φ (FreeGroup.mk tl * w)) (Φ (FreeGroup.mk [ℓ] * (FreeGroup.mk tl * w))) :=
            dist_triangle _ _ _
        _ ≤ C * (tl.length : ℝ) + C := add_le_add (ih w) (hstep ℓ _)
        _ = C * ((ℓ :: tl).length : ℝ) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
  refine ⟨inst, ?_, ?_⟩
  · intro γ x hfix
    have heq : γ * Φ.symm x = Φ.symm x :=
      Φ.injective (by simpa [inst, HSMul.hSMul, SMul.smul] using hfix)
    exact mul_right_cancel (b := Φ.symm x) (by simpa using heq)
  · intro γ x
    have h1 := hlist γ.toWord (Φ.symm x)
    rw [FreeGroup.mk_toWord, Equiv.apply_symm_apply] at h1
    simpa [inst, HSMul.hSMul, SMul.smul, FreeGroup.norm] using h1

/-! ### Part B: Building a `RootedTree4` on a single connected component -/

private theorem dist_parent_le {K : Type u} [MetricSpace K] (β : K × Fin 3 ≃ K) {R : ℝ}
    (hR : ∀ x i, dist x (β (x, i)) ≤ R) (y : K) :
    dist y (β.symm y).1 ≤ R := by
  have hy : β ((β.symm y).1, (β.symm y).2) = y := β.apply_symm_apply y
  rw [dist_comm]
  simpa [hy] using hR (β.symm y).1 (β.symm y).2

/-- Acyclic connected component: build `RootedTree4 K` by reversing the infinite ray from a root. -/
private noncomputable def rootedTree4OfAcyclic {K : Type u} [Nonempty K]
    (β : K × Fin 3 ≃ K)
    (hconn : ∀ x y : K, ∃ m n : ℕ, (fun z ↦ (β.symm z).1)^[m] x = (fun z ↦ (β.symm z).1)^[n] y)
    (hacyc : ∀ x : K, ∀ n > 0, (fun z ↦ (β.symm z).1)^[n] x ≠ x) :
    { T : RootedTree4 K //
      ∀ x : K, T.parent x = x ∨ T.parent x = (β.symm x).1 ∨ x = (β.symm (T.parent x)).1 } := by
  classical
  let p : K → K := fun z ↦ (β.symm z).1
  let c : K → Fin 3 → K := fun x i ↦ β (x, i)
  have hp_c : ∀ x i, p (c x i) = x := fun x i ↦ by simp [p, c]
  have hc_inj : ∀ {x₁ x₂ i₁ i₂}, c x₁ i₁ = c x₂ i₂ → x₁ = x₂ ∧ i₁ = i₂ :=
    fun h ↦ Prod.mk.inj (β.injective h)
  let r : K := Classical.arbitrary K
  let ray : ℕ → K := fun m ↦ p^[m] r
  have hray_succ : ∀ m, p (ray m) = ray (m + 1) :=
    fun m ↦ (Function.iterate_succ_apply' p m r).symm
  have hray_inj : Function.Injective ray := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hloop : p^[n - m] (p^[m] r) = p^[m] r := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact hmn.symm
      exact hacyc (p^[m] r) (n - m) (Nat.sub_pos_of_lt hlt) hloop
    · have hloop : p^[m - n] (p^[n] r) = p^[n] r := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt)]
        exact hmn
      exact hacyc (p^[n] r) (m - n) (Nat.sub_pos_of_lt hgt) hloop
  let parent : K → K := fun x ↦
    if h : ∃ m : ℕ, x = ray (m + 1) then ray h.choose
    else if x = r then r
    else p x
  have hparent_root : parent r = r := by
    have hnot : ¬ ∃ m : ℕ, r = ray (m + 1) := by
      rintro ⟨m, hm⟩
      exact Nat.succ_ne_zero m (hray_inj hm.symm)
    simp only [parent, hnot, ↓reduceDIte, ↓reduceIte]
  have hparent_ray : ∀ m, parent (ray (m + 1)) = ray m := by
    intro m
    have hex : ∃ k : ℕ, ray (m + 1) = ray (k + 1) := ⟨m, rfl⟩
    simp only [parent, hex, ↓reduceDIte]
    have hch : hex.choose = m := Nat.succ.inj (hray_inj hex.choose_spec).symm
    rw [hch]
  have hparent_off : ∀ x, x ∉ Set.range ray → parent x = p x := by
    intro x hx
    have h1 : ¬ ∃ m, x = ray (m + 1) := fun ⟨m, hm⟩ ↦ hx ⟨m + 1, hm.symm⟩
    have h2 : x ≠ r := fun hr ↦ hx ⟨0, hr.symm⟩
    simp only [parent, h1, h2, ↓reduceDIte, ↓reduceIte]
  have ha_ex : ∀ x : K, ∃ a : ℕ, ∃ b : ℕ, p^[a] x = ray b := fun x ↦ hconn x r
  let a : K → ℕ := fun x ↦ Nat.find (ha_ex x)
  let b : K → ℕ := fun x ↦ (Nat.find_spec (ha_ex x)).choose
  have hab : ∀ x, p^[a x] x = ray (b x) := fun x ↦ (Nat.find_spec (ha_ex x)).choose_spec
  let rank : K → ℕ := fun x ↦ a x + b x
  have hrank_ray : ∀ m, rank (ray m) = m := by
    intro m
    have ha0 : a (ray m) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.find_min' (ha_ex (ray m)) ⟨m, rfl⟩
    have hb : b (ray m) = m := by
      have := hab (ray m)
      rw [ha0, Function.iterate_zero_apply] at this
      exact (hray_inj this).symm
    simp only [rank, ha0, hb, zero_add]
  have hrank_lt : ∀ x, x ≠ r → rank (parent x) < rank x := by
    intro x hx
    by_cases hray : x ∈ Set.range ray
    · rcases hray with ⟨m, rfl⟩
      cases m with
      | zero => exact absurd rfl hx
      | succ k =>
        rw [hparent_ray k, hrank_ray k, hrank_ray (k + 1)]
        exact Nat.lt_succ_self k
    · rw [hparent_off x hray]
      have ha_ne : a x ≠ 0 := by
        intro ha0
        have := hab x
        rw [ha0, Function.iterate_zero_apply] at this
        exact hray ⟨b x, this.symm⟩
      rcases Nat.exists_eq_succ_of_ne_zero ha_ne with ⟨k, hk⟩
      have hp_eq : p^[k] (p x) = ray (b x) := by
        rw [← Function.iterate_succ_apply, ← hk]
        exact hab x
      have ha_px : a (p x) = k := by
        apply le_antisymm
        · exact Nat.find_min' (ha_ex (p x)) ⟨b x, hp_eq⟩
        · by_contra hlt
          push Not at hlt
          have hspec : p^[a (p x) + 1] x = ray (b (p x)) := by
            rw [Function.iterate_succ_apply]
            exact hab (p x)
          have hle : a x ≤ a (p x) + 1 := Nat.find_min' (ha_ex x) ⟨b (p x), hspec⟩
          omega
      have hb_px : b (p x) = b x := by
        have h1 := hab (p x)
        rw [ha_px, hp_eq] at h1
        exact (hray_inj h1).symm
      simp only [rank, ha_px, hb_px, hk]
      omega
  have hc_root_off : ∀ i : Fin 3, c r i ∉ Set.range ray := by
    rintro i ⟨n, hn⟩
    have h1 := congrArg p hn
    rw [hray_succ, hp_c] at h1
    exact Nat.succ_ne_zero n (hray_inj h1)
  let rootChild : Fin 2 × Bool → K
    | (0, false) => ray 1
    | (0, true) => c r 0
    | (1, false) => c r 1
    | (1, true) => c r 2
  have hrootChild_inj : Function.Injective rootChild := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    fin_cases a₁ <;> cases b₁ <;> fin_cases a₂ <;> cases b₂ <;> simp only [rootChild] at heq ⊢
    · exact absurd ⟨1, heq⟩ (hc_root_off 0)
    · exact absurd ⟨1, heq⟩ (hc_root_off 1)
    · exact absurd ⟨1, heq⟩ (hc_root_off 2)
    · exact absurd ⟨1, heq.symm⟩ (hc_root_off 0)
    · exact absurd (hc_inj heq).2 (by decide)
    · exact absurd (hc_inj heq).2 (by decide)
    · exact absurd ⟨1, heq.symm⟩ (hc_root_off 1)
    · exact absurd (hc_inj heq).2 (by decide)
    · exact absurd (hc_inj heq).2 (by decide)
    · exact absurd ⟨1, heq.symm⟩ (hc_root_off 2)
    · exact absurd (hc_inj heq).2 (by decide)
    · exact absurd (hc_inj heq).2 (by decide)
  have hrootChild_parent : ∀ ℓ, parent (rootChild ℓ) = r := by
    intro ⟨a₁, b₁⟩
    fin_cases a₁ <;> cases b₁ <;> simp only [rootChild]
    · exact hparent_ray 0
    · rw [hparent_off _ (hc_root_off 0), hp_c]
    · rw [hparent_off _ (hc_root_off 1), hp_c]
    · rw [hparent_off _ (hc_root_off 2), hp_c]
  have hrootChild_ne_root : ∀ ℓ, rootChild ℓ ≠ r := by
    intro ⟨a₁, b₁⟩
    fin_cases a₁ <;> cases b₁ <;> simp only [rootChild]
    · intro h; exact Nat.succ_ne_zero 0 (hray_inj h)
    · intro h; exact hc_root_off 0 ⟨0, h.symm⟩
    · intro h; exact hc_root_off 1 ⟨0, h.symm⟩
    · intro h; exact hc_root_off 2 ⟨0, h.symm⟩
  have hc_p : ∀ y, c (p y) (β.symm y).2 = y := fun y ↦ β.apply_symm_apply y
  have hrootChild_surj : ∀ y, y ≠ r → parent y = r → ∃ ℓ, rootChild ℓ = y := by
    intro y hy hpy
    by_cases hray : y ∈ Set.range ray
    · rcases hray with ⟨m, rfl⟩
      cases m with
      | zero => exact absurd rfl hy
      | succ k =>
        rw [hparent_ray k] at hpy
        have hk0 : k = 0 := hray_inj hpy
        subst hk0
        exact ⟨(0, false), rfl⟩
    · rw [hparent_off y hray] at hpy
      have hy_eq : c r (β.symm y).2 = y := by rw [← hpy]; exact hc_p y
      generalize hi : (β.symm y).2 = idx at hy_eq
      fin_cases idx
      · exact ⟨(0, true), hy_eq⟩
      · exact ⟨(1, false), hy_eq⟩
      · exact ⟨(1, true), hy_eq⟩
  have hc_ray_off : ∀ (m : ℕ) (i : Fin 3),
      i ≠ (β.symm (ray m)).2 → c (ray (m + 1)) i ∉ Set.range ray := by
    rintro m i hi ⟨n, hn⟩
    have h1 := congrArg p hn
    rw [hray_succ, hp_c] at h1
    have hnm : n = m := Nat.succ.inj (hray_inj h1)
    subst hnm
    have hray_c : c (ray (n + 1)) (β.symm (ray n)).2 = ray n := by
      rw [← hray_succ n]; exact hc_p (ray n)
    exact hi (hc_inj (hn.symm.trans hray_c.symm)).2
  have hc_off_off : ∀ x, x ∉ Set.range ray → ∀ i : Fin 3, c x i ∉ Set.range ray := by
    rintro x hx i ⟨n, hn⟩
    have h1 := congrArg p hn
    rw [hray_succ, hp_c] at h1
    exact hx ⟨n + 1, h1⟩
  let nodeChild : (x : K) → x ≠ r → Fin 3 → K := fun x _ i ↦
    if h : ∃ m : ℕ, x = ray (m + 1) then
      let m := h.choose
      let i₀ := (β.symm (ray m)).2
      match i with
      | ⟨0, _⟩ => ray (m + 2)
      | ⟨1, _⟩ => c (ray (m + 1)) (i₀.succAbove 0)
      | ⟨2, _⟩ => c (ray (m + 1)) (i₀.succAbove 1)
    else c x i
  have hnodeChild_inj : ∀ x hx, Function.Injective (nodeChild x hx) := by
    intro x hx i j hij
    by_cases h : ∃ m : ℕ, x = ray (m + 1)
    · simp only [nodeChild, h, ↓reduceDIte] at hij
      set m := h.choose
      set i₀ := (β.symm (ray m)).2
      fin_cases i <;> fin_cases j <;> simp only at hij ⊢
      · exact absurd ⟨m + 2, hij⟩ (hc_ray_off m _ (Fin.succAbove_ne i₀ 0))
      · exact absurd ⟨m + 2, hij⟩ (hc_ray_off m _ (Fin.succAbove_ne i₀ 1))
      · exact absurd ⟨m + 2, hij.symm⟩ (hc_ray_off m _ (Fin.succAbove_ne i₀ 0))
      · exact absurd (Fin.succAbove_right_injective (hc_inj hij).2) (by decide)
      · exact absurd ⟨m + 2, hij.symm⟩ (hc_ray_off m _ (Fin.succAbove_ne i₀ 1))
      · exact absurd (Fin.succAbove_right_injective (hc_inj hij).2) (by decide)
    · simp only [nodeChild, h, ↓reduceDIte] at hij
      exact (hc_inj hij).2
  have hnodeChild_parent : ∀ x hx i, parent (nodeChild x hx i) = x := by
    intro x hx i
    by_cases h : ∃ m : ℕ, x = ray (m + 1)
    · simp only [nodeChild, h, ↓reduceDIte]
      set m := h.choose
      have hx_eq : x = ray (m + 1) := h.choose_spec
      set i₀ := (β.symm (ray m)).2
      fin_cases i <;> simp only
      · rw [hparent_ray (m + 1), ← hx_eq]
      · rw [hparent_off _ (hc_ray_off m _ (Fin.succAbove_ne i₀ 0)), hp_c, ← hx_eq]
      · rw [hparent_off _ (hc_ray_off m _ (Fin.succAbove_ne i₀ 1)), hp_c, ← hx_eq]
    · simp only [nodeChild, h, ↓reduceDIte]
      have hx_off : x ∉ Set.range ray := by
        rintro ⟨n, rfl⟩
        cases n with
        | zero => exact hx rfl
        | succ m => exact h ⟨m, rfl⟩
      rw [hparent_off _ (hc_off_off x hx_off i), hp_c]
  have hnodeChild_surj : ∀ x hx y, y ≠ r → parent y = x → ∃ i, nodeChild x hx i = y := by
    intro x hx y hy hpy
    by_cases h : ∃ m : ℕ, x = ray (m + 1)
    · have hx_eq : x = ray (h.choose + 1) := h.choose_spec
      by_cases hy_ray : y ∈ Set.range ray
      · rcases hy_ray with ⟨n, rfl⟩
        cases n with
        | zero => exact absurd rfl hy
        | succ k =>
          rw [hparent_ray k, hx_eq] at hpy
          have hk : k = h.choose + 1 := hray_inj hpy
          refine ⟨0, ?_⟩
          dsimp only [nodeChild]
          rw [dite_eq_left_of_eq_true (eq_true h), hk]
      · rw [hparent_off y hy_ray] at hpy
        have hy_c : c (ray (h.choose + 1)) (β.symm y).2 = y := by
          rw [← hx_eq, ← hpy]; exact hc_p y
        have hi_ne : (β.symm y).2 ≠ (β.symm (ray h.choose)).2 := by
          intro heq
          have hray_c : c (ray (h.choose + 1)) (β.symm (ray h.choose)).2 = ray h.choose := by
            rw [← hray_succ h.choose]; exact hc_p (ray h.choose)
          rw [heq, hray_c] at hy_c
          exact hy_ray ⟨h.choose, hy_c⟩
        rcases Fin.exists_succAbove_eq hi_ne with ⟨j, hj⟩
        fin_cases j
        · dsimp only at hj
          refine ⟨1, ?_⟩
          dsimp only [nodeChild]
          rw [dite_eq_left_of_eq_true (eq_true h)]
          exact (congrArg (c (ray (h.choose + 1))) hj).trans hy_c
        · dsimp only at hj
          refine ⟨2, ?_⟩
          dsimp only [nodeChild]
          rw [dite_eq_left_of_eq_true (eq_true h)]
          exact (congrArg (c (ray (h.choose + 1))) hj).trans hy_c
    · have hx_off : x ∉ Set.range ray := by
        rintro ⟨n, rfl⟩
        cases n with
        | zero => exact hx rfl
        | succ m => exact h ⟨m, rfl⟩
      have hy_off : y ∉ Set.range ray := by
        rintro ⟨n, rfl⟩
        cases n with
        | zero => exact hy rfl
        | succ k =>
          rw [hparent_ray k] at hpy
          exact hx_off ⟨k, hpy⟩
      rw [hparent_off y hy_off] at hpy
      refine ⟨(β.symm y).2, ?_⟩
      simp only [nodeChild, h, ↓reduceDIte]
      rw [← hpy]; exact hc_p y
  refine ⟨⟨r, parent, hparent_root, rank, hrank_lt, rootChild, hrootChild_inj,
    hrootChild_parent, hrootChild_ne_root, hrootChild_surj,
    nodeChild, hnodeChild_inj, hnodeChild_parent, hnodeChild_surj⟩, ?_⟩
  intro x
  dsimp only
  by_cases h : ∃ m : ℕ, x = ray (m + 1)
  · rcases h with ⟨m, rfl⟩
    right; right
    rw [hparent_ray m]
    exact (hray_succ m).symm
  · by_cases hxr : x = r
    · left; rw [hxr, hparent_root]
    · right; left
      simp only [parent, h, hxr, ↓reduceDIte, ↓reduceIte]
      rfl

/-- Ray gadget for the cyclic case: given a parent/child pair `(v₀, v₁)` and an invariant set `S`
avoiding `{r, p r}` and closed under `c`, builds a ray `tail` and shifted vertices `w`. -/
private structure CyclicRay {K : Type u} (β : K × Fin 3 ≃ K) (r : K) where
  v₀ : K
  v₁ : K
  S : Set K
  p_v₁ : (β.symm v₁).1 = v₀
  v₁_ne_r : v₁ ≠ r
  P_v₁ : v₁ ∈ S
  P_avoid : ∀ x, x ∈ S → x ≠ r ∧ x ≠ (β.symm r).1
  P_child : ∀ x i, x ∈ S → β (x, i) ∈ S
  v₀_mem : v₀ = r ∨ v₀ = (β.symm r).1

private def CyclicRay.tail {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) : ℕ → K
  | 0 => R.v₁
  | n + 1 => β (R.tail n, 0)

private def CyclicRay.prev {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) : ℕ → K
  | 0 => R.v₀
  | n + 1 => R.tail n

private def CyclicRay.w {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) (n : ℕ) : K :=
  β (R.tail n, 1)

private theorem CyclicRay.p_tail {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) : ∀ n, (β.symm (R.tail n)).1 = R.prev n
  | 0 => R.p_v₁
  | n + 1 => by simp [CyclicRay.tail, CyclicRay.prev]

private theorem CyclicRay.P_tail {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) : ∀ n, R.tail n ∈ R.S
  | 0 => R.P_v₁
  | n + 1 => R.P_child _ 0 (R.P_tail n)

private theorem CyclicRay.P_w {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) (n : ℕ) : R.w n ∈ R.S :=
  R.P_child _ 1 (R.P_tail n)

private theorem CyclicRay.tail_ne_v₀ {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) (n : ℕ) : R.tail n ≠ R.v₀ := by
  have hav := R.P_avoid _ (R.P_tail n)
  rcases R.v₀_mem with h | h <;> rw [h]
  · exact hav.1
  · exact hav.2

private theorem CyclicRay.w_ne_r {K : Type u} {β : K × Fin 3 ≃ K} {r : K}
    (R : CyclicRay β r) (n : ℕ) : R.w n ≠ r :=
  (R.P_avoid _ (R.P_w n)).1

/-- Assembly of a `RootedTree4 K` from two disjoint `CyclicRay`s in a cyclic component. -/
private noncomputable def rootedTree4OfTwoRays {K : Type u}
    (β : K × Fin 3 ≃ K) (r : K)
    (d₀ : K → ℕ)
    (hd₀_succ : ∀ x, x ≠ r → d₀ x = d₀ (β.symm x).1 + 1)
    (R₁ R₂ : CyclicRay β r)
    (hdisj : ∀ x, ¬ (x ∈ R₁.S ∧ x ∈ R₂.S))
    (hR₁_v₀ : R₁.v₀ = r)
    (hR₂_v₀ : R₂.v₀ = (β.symm r).1) :
    { T : RootedTree4 K //
      ∀ x : K,
        T.parent x = x ∨
        T.parent x = (β.symm x).1 ∨
        T.parent x = (β.symm (β.symm x).1).1 } := by
  classical
  let p : K → K := fun z ↦ (β.symm z).1
  let c : K → Fin 3 → K := fun x i ↦ β (x, i)
  have hp_c : ∀ x i, p (c x i) = x := fun x i ↦ by simp [p, c]
  have hc_inj : ∀ {x₁ x₂ i₁ i₂}, c x₁ i₁ = c x₂ i₂ → x₁ = x₂ ∧ i₁ = i₂ :=
    fun h ↦ Prod.mk.inj (β.injective h)
  have hd_tail : ∀ (R : CyclicRay β r) (n : ℕ), d₀ (R.tail n) = d₀ R.v₁ + n := by
    intro R n
    induction n with
    | zero => simp [CyclicRay.tail]
    | succ k ih =>
      have hne : R.tail (k + 1) ≠ r := (R.P_avoid _ (R.P_tail (k + 1))).1
      rw [hd₀_succ _ hne]
      change d₀ (p (c (R.tail k) 0)) + 1 = d₀ R.v₁ + (k + 1)
      rw [hp_c, ih, Nat.add_assoc]
  have hd_w : ∀ (R : CyclicRay β r) (n : ℕ), d₀ (R.w n) = d₀ R.v₁ + n + 1 := by
    intro R n
    rw [hd₀_succ _ (R.w_ne_r n)]
    change d₀ (p (c (R.tail n) 1)) + 1 = d₀ R.v₁ + n + 1
    rw [hp_c, hd_tail]
  have hd_prev_lt_w : ∀ (R : CyclicRay β r) (n : ℕ), d₀ (R.prev n) < d₀ (R.w n) := by
    intro R n
    cases n with
    | zero =>
      have hv₁ : d₀ R.v₁ = d₀ R.v₀ + 1 := by
        rw [hd₀_succ R.v₁ R.v₁_ne_r, R.p_v₁]
      rw [hd_w]
      change d₀ R.v₀ < d₀ R.v₁ + 0 + 1
      omega
    | succ k =>
      rw [hd_w]
      change d₀ (R.tail k) < d₀ R.v₁ + (k + 1) + 1
      rw [hd_tail]
      omega
  have htail_inj : ∀ (R : CyclicRay β r), Function.Injective R.tail := by
    intro R m n hmn
    have := congrArg d₀ hmn
    rw [hd_tail, hd_tail] at this
    omega
  have hw_inj : ∀ (R : CyclicRay β r), Function.Injective R.w := by
    intro R m n hmn
    exact htail_inj R (hc_inj hmn).1
  have hw_disj : ∀ m n, R₁.w m ≠ R₂.w n := fun m n h ↦
    hdisj (R₁.w m) ⟨R₁.P_w m, h ▸ R₂.P_w n⟩
  have htail_disj : ∀ m n, R₁.tail m ≠ R₂.tail n := fun m n h ↦
    hdisj (R₁.tail m) ⟨R₁.P_tail m, h ▸ R₂.P_tail n⟩
  let parent : K → K := fun x ↦
    if h₁ : ∃ n, x = R₁.w n then R₁.prev h₁.choose
    else if h₂ : ∃ n, x = R₂.w n then R₂.prev h₂.choose
    else if x = r then r
    else p x
  have hparent_w₁ : ∀ n, parent (R₁.w n) = R₁.prev n := by
    intro n
    have h₁ : ∃ k, R₁.w n = R₁.w k := ⟨n, rfl⟩
    simp only [parent, h₁, ↓reduceDIte]
    exact congrArg R₁.prev (hw_inj R₁ h₁.choose_spec).symm
  have hparent_w₂ : ∀ n, parent (R₂.w n) = R₂.prev n := by
    intro n
    have h₁ : ¬ ∃ k, R₂.w n = R₁.w k := fun ⟨k, hk⟩ ↦ hw_disj k n hk.symm
    have h₂ : ∃ k, R₂.w n = R₂.w k := ⟨n, rfl⟩
    simp only [parent, h₁, h₂, ↓reduceDIte]
    exact congrArg R₂.prev (hw_inj R₂ h₂.choose_spec).symm
  have hparent_root : parent r = r := by
    have h₁ : ¬ ∃ k, r = R₁.w k := fun ⟨k, hk⟩ ↦ R₁.w_ne_r k hk.symm
    have h₂ : ¬ ∃ k, r = R₂.w k := fun ⟨k, hk⟩ ↦ R₂.w_ne_r k hk.symm
    simp only [parent, h₁, h₂, ↓reduceDIte, ↓reduceIte]
  have hparent_other : ∀ x, x ≠ r → (∀ n, x ≠ R₁.w n) → (∀ n, x ≠ R₂.w n) → parent x = p x := by
    intro x hxr h₁ h₂
    have h₁' : ¬ ∃ n, x = R₁.w n := fun ⟨n, hn⟩ ↦ h₁ n hn
    have h₂' : ¬ ∃ n, x = R₂.w n := fun ⟨n, hn⟩ ↦ h₂ n hn
    simp only [parent, h₁', h₂', hxr, ↓reduceDIte, ↓reduceIte]
  have hrank_lt : ∀ x, x ≠ r → d₀ (parent x) < d₀ x := by
    intro x hx
    by_cases h₁ : ∃ n, x = R₁.w n
    · rcases h₁ with ⟨n, rfl⟩
      rw [hparent_w₁]
      exact hd_prev_lt_w R₁ n
    · by_cases h₂ : ∃ n, x = R₂.w n
      · rcases h₂ with ⟨n, rfl⟩
        rw [hparent_w₂]
        exact hd_prev_lt_w R₂ n
      · rw [hparent_other x hx (fun n hn ↦ h₁ ⟨n, hn⟩) (fun n hn ↦ h₂ ⟨n, hn⟩)]
        have hs : d₀ x = d₀ (p x) + 1 := hd₀_succ x hx
        omega
  have hc_not_w_of_not_tail : ∀ (R : CyclicRay β r) (x : K) (i : Fin 3),
      (∀ n, x ≠ R.tail n) → ∀ n, c x i ≠ R.w n := fun R x i hx n h ↦ hx n (hc_inj h).1
  have hc_not_w_of_ne_one : ∀ (R : CyclicRay β r) (x : K) (i : Fin 3),
      i ≠ 1 → ∀ n, c x i ≠ R.w n := fun R x i hi n h ↦ hi (hc_inj h).2
  -- Root children: splits on whether `p r = r` or `p r ≠ r`
  let i₀ : Fin 3 := (β.symm r).2
  have hc_pr_i₀ : c (p r) i₀ = r := β.apply_symm_apply r
  let rootChild : Fin 2 × Bool → K := fun ℓ ↦
    if _ : p r = r then
      match ℓ with
      | (0, false) => c r (i₀.succAbove 0)
      | (0, true) => c r (i₀.succAbove 1)
      | (1, false) => R₁.w 0
      | (1, true) => R₂.w 0
    else
      match ℓ with
      | (0, false) => c r 0
      | (0, true) => c r 1
      | (1, false) => c r 2
      | (1, true) => R₁.w 0
  have hcr_ne_w₁ : ∀ i, c r i ≠ R₁.w 0 := by
    intro i h
    have := (hc_inj h).1
    exact R₁.tail_ne_v₀ 0 (this.symm.trans hR₁_v₀.symm)
  have hcr_ne_w₂ : ∀ i, c r i ≠ R₂.w 0 := by
    intro i h
    have := (hc_inj h).1
    exact (R₂.P_avoid _ (R₂.P_tail 0)).1 this.symm
  have hrootChild_inj : Function.Injective rootChild := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    by_cases hpr : p r = r
    · simp only [rootChild, hpr, ↓reduceDIte] at heq
      fin_cases a₁ <;> cases b₁ <;> fin_cases a₂ <;> cases b₂ <;> simp only at heq ⊢
      · exact absurd (Fin.succAbove_right_injective (hc_inj heq).2) (by decide)
      · exact absurd heq (hcr_ne_w₁ _)
      · exact absurd heq (hcr_ne_w₂ _)
      · exact absurd (Fin.succAbove_right_injective (hc_inj heq).2) (by decide)
      · exact absurd heq (hcr_ne_w₁ _)
      · exact absurd heq (hcr_ne_w₂ _)
      · exact absurd heq.symm (hcr_ne_w₁ _)
      · exact absurd heq.symm (hcr_ne_w₁ _)
      · exact absurd heq (hw_disj 0 0)
      · exact absurd heq.symm (hcr_ne_w₂ _)
      · exact absurd heq.symm (hcr_ne_w₂ _)
      · exact absurd heq.symm (hw_disj 0 0)
    · simp only [rootChild, hpr, ↓reduceDIte] at heq
      fin_cases a₁ <;> cases b₁ <;> fin_cases a₂ <;> cases b₂ <;> simp only at heq ⊢
      · exact absurd (hc_inj heq).2 (by decide)
      · exact absurd (hc_inj heq).2 (by decide)
      · exact absurd heq (hcr_ne_w₁ _)
      · exact absurd (hc_inj heq).2 (by decide)
      · exact absurd (hc_inj heq).2 (by decide)
      · exact absurd heq (hcr_ne_w₁ _)
      · exact absurd (hc_inj heq).2 (by decide)
      · exact absurd (hc_inj heq).2 (by decide)
      · exact absurd heq (hcr_ne_w₁ _)
      · exact absurd heq.symm (hcr_ne_w₁ _)
      · exact absurd heq.symm (hcr_ne_w₁ _)
      · exact absurd heq.symm (hcr_ne_w₁ _)
  have hc_p : ∀ y, c (p y) (β.symm y).2 = y := fun y ↦ β.apply_symm_apply y
  have hcr_ne_r_of_ne : ∀ i : Fin 3, (p r = r → i ≠ i₀) → c r i ≠ r := by
    intro i hi h
    have hpr : p r = r := by
      have := congrArg p h
      rw [hp_c] at this
      exact this.symm
    have hi0 : i = i₀ := by
      have hcr0 : c r i₀ = r := by simpa [hpr] using hc_pr_i₀
      exact (hc_inj (h.trans hcr0.symm)).2
    exact hi hpr hi0
  have hrootChild_ne_root : ∀ ℓ, rootChild ℓ ≠ r := by
    intro ⟨a₁, b₁⟩
    by_cases hpr : p r = r
    · simp only [rootChild, hpr, ↓reduceDIte]
      fin_cases a₁ <;> cases b₁ <;> simp only
      · exact hcr_ne_r_of_ne _ (fun _ ↦ Fin.succAbove_ne i₀ 0)
      · exact hcr_ne_r_of_ne _ (fun _ ↦ Fin.succAbove_ne i₀ 1)
      · exact R₁.w_ne_r 0
      · exact R₂.w_ne_r 0
    · simp only [rootChild, hpr, ↓reduceDIte]
      fin_cases a₁ <;> cases b₁ <;> simp only
      · exact hcr_ne_r_of_ne 0 (fun h ↦ absurd h hpr)
      · exact hcr_ne_r_of_ne 1 (fun h ↦ absurd h hpr)
      · exact hcr_ne_r_of_ne 2 (fun h ↦ absurd h hpr)
      · exact R₁.w_ne_r 0
  have hr_not_tail₁ : ∀ n, r ≠ R₁.tail n := fun n h ↦ (R₁.P_avoid _ (R₁.P_tail n)).1 h.symm
  have hr_not_tail₂ : ∀ n, r ≠ R₂.tail n := fun n h ↦ (R₂.P_avoid _ (R₂.P_tail n)).1 h.symm
  have hrootChild_parent : ∀ ℓ, parent (rootChild ℓ) = r := by
    intro ⟨a₁, b₁⟩
    by_cases hpr : p r = r
    · simp only [rootChild, hpr, ↓reduceDIte]
      fin_cases a₁ <;> cases b₁ <;> simp only
      · rw [hparent_other _ (hcr_ne_r_of_ne _ (fun _ ↦ Fin.succAbove_ne i₀ 0))
          (hc_not_w_of_not_tail R₁ r _ hr_not_tail₁) (hc_not_w_of_not_tail R₂ r _ hr_not_tail₂),
          hp_c]
      · rw [hparent_other _ (hcr_ne_r_of_ne _ (fun _ ↦ Fin.succAbove_ne i₀ 1))
          (hc_not_w_of_not_tail R₁ r _ hr_not_tail₁) (hc_not_w_of_not_tail R₂ r _ hr_not_tail₂),
          hp_c]
      · rw [hparent_w₁ 0]; exact hR₁_v₀
      · rw [hparent_w₂ 0]; exact hR₂_v₀.trans hpr
    · simp only [rootChild, hpr, ↓reduceDIte]
      fin_cases a₁ <;> cases b₁ <;> simp only
      · rw [hparent_other _ (hcr_ne_r_of_ne 0 (fun h ↦ absurd h hpr))
          (hc_not_w_of_not_tail R₁ r _ hr_not_tail₁) (hc_not_w_of_not_tail R₂ r _ hr_not_tail₂),
          hp_c]
      · rw [hparent_other _ (hcr_ne_r_of_ne 1 (fun h ↦ absurd h hpr))
          (hc_not_w_of_not_tail R₁ r _ hr_not_tail₁) (hc_not_w_of_not_tail R₂ r _ hr_not_tail₂),
          hp_c]
      · rw [hparent_other _ (hcr_ne_r_of_ne 2 (fun h ↦ absurd h hpr))
          (hc_not_w_of_not_tail R₁ r _ hr_not_tail₁) (hc_not_w_of_not_tail R₂ r _ hr_not_tail₂),
          hp_c]
      · rw [hparent_w₁ 0]; exact hR₁_v₀
  have hrootChild_surj : ∀ y, y ≠ r → parent y = r → ∃ ℓ, rootChild ℓ = y := by
    intro y hy hpy
    by_cases h₁ : ∃ n, y = R₁.w n
    · rcases h₁ with ⟨n, rfl⟩
      rw [hparent_w₁ n] at hpy
      cases n with
      | zero =>
        by_cases hpr : p r = r
        · exact ⟨(1, false), by simp [rootChild, hpr]⟩
        · exact ⟨(1, true), by simp [rootChild, hpr]⟩
      | succ k =>
        exact absurd hpy (R₁.P_avoid _ (R₁.P_tail k)).1
    · by_cases h₂ : ∃ n, y = R₂.w n
      · rcases h₂ with ⟨n, rfl⟩
        rw [hparent_w₂ n] at hpy
        cases n with
        | zero =>
          have hpr : p r = r := hR₂_v₀.symm.trans hpy
          exact ⟨(1, true), by simp [rootChild, hpr]⟩
        | succ k =>
          exact absurd hpy (R₂.P_avoid _ (R₂.P_tail k)).1
      · rw [hparent_other y hy (fun n hn ↦ h₁ ⟨n, hn⟩) (fun n hn ↦ h₂ ⟨n, hn⟩)] at hpy
        have hy_c : c r (β.symm y).2 = y := by rw [← hpy]; exact hc_p y
        by_cases hpr : p r = r
        · have hi_ne : (β.symm y).2 ≠ i₀ := by
            intro heq
            have hcr0 : c r i₀ = r := by simpa [hpr] using hc_pr_i₀
            exact hy (by rw [← hy_c, heq, hcr0])
          rcases Fin.exists_succAbove_eq hi_ne with ⟨j, hj⟩
          fin_cases j
          · dsimp only at hj
            refine ⟨(0, false), ?_⟩
            simp only [rootChild, hpr, ↓reduceDIte]
            exact (congrArg (c r) hj).trans hy_c
          · dsimp only at hj
            refine ⟨(0, true), ?_⟩
            simp only [rootChild, hpr, ↓reduceDIte]
            exact (congrArg (c r) hj).trans hy_c
        · generalize hi : (β.symm y).2 = idx at hy_c
          fin_cases idx
          · exact ⟨(0, false), by simp only [rootChild, hpr, ↓reduceDIte]; exact hy_c⟩
          · exact ⟨(0, true), by simp only [rootChild, hpr, ↓reduceDIte]; exact hy_c⟩
          · exact ⟨(1, false), by simp only [rootChild, hpr, ↓reduceDIte]; exact hy_c⟩
  -- Node children for `x ≠ r`
  let nodeChild : (x : K) → x ≠ r → Fin 3 → K := fun x _ i ↦
    if h₁ : ∃ k, x = R₁.tail k then
      if i = 1 then R₁.w (h₁.choose + 1) else c x i
    else if h₂ : ∃ k, x = R₂.tail k then
      if i = 1 then R₂.w (h₂.choose + 1) else c x i
    else if x = p r then
      match i with
      | ⟨0, _⟩ => c x (i₀.succAbove 0)
      | ⟨1, _⟩ => c x (i₀.succAbove 1)
      | ⟨2, _⟩ => R₂.w 0
    else c x i
  have hpr_not_tail₁ : ∀ k, p r ≠ R₁.tail k := fun k h ↦ (R₁.P_avoid _ (R₁.P_tail k)).2 h.symm
  have hpr_not_tail₂ : ∀ k, p r ≠ R₂.tail k := fun k h ↦ (R₂.P_avoid _ (R₂.P_tail k)).2 h.symm
  have hnc_tail₁ : ∀ k (hx : R₁.tail k ≠ r) (i : Fin 3),
      nodeChild (R₁.tail k) hx i = if i = 1 then R₁.w (k + 1) else c (R₁.tail k) i := by
    intro k hx i
    have h₁ : ∃ m, R₁.tail k = R₁.tail m := ⟨k, rfl⟩
    dsimp only [nodeChild]
    rw [dite_eq_left_of_eq_true (eq_true h₁)]
    have hch : h₁.choose = k := (htail_inj R₁ h₁.choose_spec).symm
    rw [hch]
  have hnc_tail₂ : ∀ k (hx : R₂.tail k ≠ r) (i : Fin 3),
      nodeChild (R₂.tail k) hx i = if i = 1 then R₂.w (k + 1) else c (R₂.tail k) i := by
    intro k hx i
    have h₁ : ¬ ∃ m, R₂.tail k = R₁.tail m := fun ⟨m, hm⟩ ↦ htail_disj m k hm.symm
    have h₂ : ∃ m, R₂.tail k = R₂.tail m := ⟨k, rfl⟩
    dsimp only [nodeChild]
    rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_left_of_eq_true (eq_true h₂)]
    have hch : h₂.choose = k := (htail_inj R₂ h₂.choose_spec).symm
    rw [hch]
  have hnc_pr : ∀ (hx : p r ≠ r) (i : Fin 3),
      nodeChild (p r) hx i = match i with
        | ⟨0, _⟩ => c (p r) (i₀.succAbove 0)
        | ⟨1, _⟩ => c (p r) (i₀.succAbove 1)
        | ⟨2, _⟩ => R₂.w 0 := by
    intro hx i
    have h₁ : ¬ ∃ m, p r = R₁.tail m := fun ⟨m, hm⟩ ↦ hpr_not_tail₁ m hm
    have h₂ : ¬ ∃ m, p r = R₂.tail m := fun ⟨m, hm⟩ ↦ hpr_not_tail₂ m hm
    dsimp only [nodeChild]
    rw [dite_eq_right_of_eq_false (eq_false h₁), dite_eq_right_of_eq_false (eq_false h₂),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hnc_other : ∀ x (hx : x ≠ r),
      (∀ k, x ≠ R₁.tail k) → (∀ k, x ≠ R₂.tail k) → x ≠ p r →
      ∀ i, nodeChild x hx i = c x i := by
    intro x hx h₁ h₂ hpr i
    have h₁' : ¬ ∃ k, x = R₁.tail k := fun ⟨k, hk⟩ ↦ h₁ k hk
    have h₂' : ¬ ∃ k, x = R₂.tail k := fun ⟨k, hk⟩ ↦ h₂ k hk
    dsimp only [nodeChild]
    rw [dite_eq_right_of_eq_false (eq_false h₁'), dite_eq_right_of_eq_false (eq_false h₂'),
        ite_eq_right_of_eq_false _ _ (eq_false hpr)]
  have hcw_ne : ∀ (R : CyclicRay β r) (k : ℕ) (j : Fin 3), R.w (k + 1) ≠ c (R.tail k) j :=
    fun R k j h ↦ Nat.succ_ne_self k (htail_inj R (hc_inj h).1)
  have hnodeChild_inj : ∀ x hx, Function.Injective (nodeChild x hx) := by
    intro x hx i j hij
    by_cases h₁ : ∃ k, x = R₁.tail k
    · rcases h₁ with ⟨k, rfl⟩
      rw [hnc_tail₁ k hx, hnc_tail₁ k hx] at hij
      by_cases hi : i = 1 <;> by_cases hj : j = 1
      · exact hi.trans hj.symm
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (hcw_ne R₁ k j)
      · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij.symm (hcw_ne R₁ k i)
      · simp only [hi, hj, ↓reduceIte] at hij; exact (hc_inj hij).2
    · by_cases h₂ : ∃ k, x = R₂.tail k
      · rcases h₂ with ⟨k, rfl⟩
        rw [hnc_tail₂ k hx, hnc_tail₂ k hx] at hij
        by_cases hi : i = 1 <;> by_cases hj : j = 1
        · exact hi.trans hj.symm
        · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij (hcw_ne R₂ k j)
        · simp only [hi, hj, ↓reduceIte] at hij; exact absurd hij.symm (hcw_ne R₂ k i)
        · simp only [hi, hj, ↓reduceIte] at hij; exact (hc_inj hij).2
      · by_cases hpr : x = p r
        · subst hpr
          rw [hnc_pr hx, hnc_pr hx] at hij
          have hne_w₂ : ∀ j : Fin 3, c (p r) j ≠ R₂.w 0 :=
            fun j h ↦ hpr_not_tail₂ 0 (hc_inj h).1
          fin_cases i <;> fin_cases j <;> simp only at hij ⊢
          · exact absurd (Fin.succAbove_right_injective (hc_inj hij).2) (by decide)
          · exact absurd hij (hne_w₂ _)
          · exact absurd (Fin.succAbove_right_injective (hc_inj hij).2) (by decide)
          · exact absurd hij (hne_w₂ _)
          · exact absurd hij.symm (hne_w₂ _)
          · exact absurd hij.symm (hne_w₂ _)
        · rw [hnc_other x hx (fun k hk ↦ h₁ ⟨k, hk⟩) (fun k hk ↦ h₂ ⟨k, hk⟩) hpr,
              hnc_other x hx (fun k hk ↦ h₁ ⟨k, hk⟩) (fun k hk ↦ h₂ ⟨k, hk⟩) hpr] at hij
          exact (hc_inj hij).2
  have hc_ne_r_of_ne_pr : ∀ x, x ≠ p r → ∀ i, c x i ≠ r := by
    intro x hx i h
    have := congrArg p h
    rw [hp_c] at this
    exact hx this
  have hnodeChild_parent : ∀ x hx i, parent (nodeChild x hx i) = x := by
    intro x hx i
    by_cases h₁ : ∃ k, x = R₁.tail k
    · rcases h₁ with ⟨k, rfl⟩
      rw [hnc_tail₁ k hx]
      by_cases hi : i = 1
      · simp only [hi, ↓reduceIte]; exact hparent_w₁ (k + 1)
      · simp only [hi, ↓reduceIte]
        rw [hparent_other _ (hc_ne_r_of_ne_pr _ (R₁.P_avoid _ (R₁.P_tail k)).2 i)
          (hc_not_w_of_ne_one R₁ _ i hi) (hc_not_w_of_ne_one R₂ _ i hi), hp_c]
    · by_cases h₂ : ∃ k, x = R₂.tail k
      · rcases h₂ with ⟨k, rfl⟩
        rw [hnc_tail₂ k hx]
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte]; exact hparent_w₂ (k + 1)
        · simp only [hi, ↓reduceIte]
          rw [hparent_other _ (hc_ne_r_of_ne_pr _ (R₂.P_avoid _ (R₂.P_tail k)).2 i)
            (hc_not_w_of_ne_one R₁ _ i hi) (hc_not_w_of_ne_one R₂ _ i hi), hp_c]
      · by_cases hpr : x = p r
        · subst hpr
          rw [hnc_pr hx]
          fin_cases i <;> simp only
          · have hne : c (p r) (i₀.succAbove 0) ≠ r := by
              intro h; rw [← hc_pr_i₀] at h
              exact Fin.succAbove_ne i₀ 0 (hc_inj h).2
            rw [hparent_other _ hne (hc_not_w_of_not_tail R₁ _ _ hpr_not_tail₁)
              (hc_not_w_of_not_tail R₂ _ _ hpr_not_tail₂), hp_c]
          · have hne : c (p r) (i₀.succAbove 1) ≠ r := by
              intro h; rw [← hc_pr_i₀] at h
              exact Fin.succAbove_ne i₀ 1 (hc_inj h).2
            rw [hparent_other _ hne (hc_not_w_of_not_tail R₁ _ _ hpr_not_tail₁)
              (hc_not_w_of_not_tail R₂ _ _ hpr_not_tail₂), hp_c]
          · rw [hparent_w₂ 0]; exact hR₂_v₀
        · rw [hnc_other x hx (fun k hk ↦ h₁ ⟨k, hk⟩) (fun k hk ↦ h₂ ⟨k, hk⟩) hpr]
          rw [hparent_other _ (hc_ne_r_of_ne_pr x hpr i)
            (hc_not_w_of_not_tail R₁ x i (fun n hn ↦ h₁ ⟨n, hn⟩))
            (hc_not_w_of_not_tail R₂ x i (fun n hn ↦ h₂ ⟨n, hn⟩)), hp_c]
  have hnodeChild_surj : ∀ x hx y, y ≠ r → parent y = x → ∃ i, nodeChild x hx i = y := by
    intro x hx y hy hpy
    by_cases hy₁ : ∃ n, y = R₁.w n
    · rcases hy₁ with ⟨n, rfl⟩
      rw [hparent_w₁ n] at hpy
      cases n with
      | zero => exact absurd (hpy.symm.trans hR₁_v₀) hx
      | succ k =>
        subst hpy
        dsimp only [CyclicRay.prev] at hx ⊢
        exact ⟨1, by rw [hnc_tail₁ k hx]; simp⟩
    · by_cases hy₂ : ∃ n, y = R₂.w n
      · rcases hy₂ with ⟨n, rfl⟩
        rw [hparent_w₂ n] at hpy
        cases n with
        | zero =>
          have hx_pr : x = p r := hpy.symm.trans hR₂_v₀
          subst hx_pr
          exact ⟨2, by rw [hnc_pr hx]⟩
        | succ k =>
          subst hpy
          dsimp only [CyclicRay.prev] at hx ⊢
          exact ⟨1, by rw [hnc_tail₂ k hx]; simp⟩
      · rw [hparent_other y hy (fun n hn ↦ hy₁ ⟨n, hn⟩) (fun n hn ↦ hy₂ ⟨n, hn⟩)] at hpy
        have hy_c : c x (β.symm y).2 = y := by rw [← hpy]; exact hc_p y
        by_cases h₁ : ∃ k, x = R₁.tail k
        · rcases h₁ with ⟨k, rfl⟩
          have hi_ne : (β.symm y).2 ≠ 1 := fun heq ↦
            hy₁ ⟨k, by rw [← hy_c, heq]; rfl⟩
          exact ⟨(β.symm y).2, by
            rw [hnc_tail₁ k hx, ite_eq_right_of_eq_false _ _ (eq_false hi_ne)]; exact hy_c⟩
        · by_cases h₂ : ∃ k, x = R₂.tail k
          · rcases h₂ with ⟨k, rfl⟩
            have hi_ne : (β.symm y).2 ≠ 1 := fun heq ↦
              hy₂ ⟨k, by rw [← hy_c, heq]; rfl⟩
            exact ⟨(β.symm y).2, by
              rw [hnc_tail₂ k hx, ite_eq_right_of_eq_false _ _ (eq_false hi_ne)]; exact hy_c⟩
          · by_cases hpr : x = p r
            · subst hpr
              have hi_ne : (β.symm y).2 ≠ i₀ := fun heq ↦
                hy (by rw [← hy_c, heq, hc_pr_i₀])
              rcases Fin.exists_succAbove_eq hi_ne with ⟨j, hj⟩
              fin_cases j
              · dsimp only at hj
                exact ⟨0, by rw [hnc_pr hx]; exact (congrArg (c (p r)) hj).trans hy_c⟩
              · dsimp only at hj
                exact ⟨1, by rw [hnc_pr hx]; exact (congrArg (c (p r)) hj).trans hy_c⟩
            · exact ⟨(β.symm y).2, by
                rw [hnc_other x hx (fun k hk ↦ h₁ ⟨k, hk⟩) (fun k hk ↦ h₂ ⟨k, hk⟩) hpr]
                exact hy_c⟩
  refine ⟨⟨r, parent, hparent_root, d₀, hrank_lt, rootChild, hrootChild_inj,
    hrootChild_parent, hrootChild_ne_root, hrootChild_surj,
    nodeChild, hnodeChild_inj, hnodeChild_parent, hnodeChild_surj⟩, ?_⟩
  intro x
  dsimp only
  by_cases h₁ : ∃ n, x = R₁.w n
  · rcases h₁ with ⟨n, rfl⟩
    right; right
    rw [hparent_w₁ n]
    change R₁.prev n = p (p (c (R₁.tail n) 1))
    rw [hp_c]
    exact (R₁.p_tail n).symm
  · by_cases h₂ : ∃ n, x = R₂.w n
    · rcases h₂ with ⟨n, rfl⟩
      right; right
      rw [hparent_w₂ n]
      change R₂.prev n = p (p (c (R₂.tail n) 1))
      rw [hp_c]
      exact (R₂.p_tail n).symm
    · by_cases hxr : x = r
      · left; rw [hxr, hparent_root]
      · right; left
        exact hparent_other x hxr (fun n hn ↦ h₁ ⟨n, hn⟩) (fun n hn ↦ h₂ ⟨n, hn⟩)

/-- Cyclic connected component: construct two disjoint rays and invoke `rootedTree4OfTwoRays`. -/
private noncomputable def rootedTree4OfCyclic {K : Type u}
    (β : K × Fin 3 ≃ K)
    (hconn : ∀ x y : K, ∃ m n : ℕ, (fun z ↦ (β.symm z).1)^[m] x = (fun z ↦ (β.symm z).1)^[n] y)
    (hcyc : ∃ x : K, ∃ k > 0, (fun z ↦ (β.symm z).1)^[k] x = x) :
    { T : RootedTree4 K //
      ∀ x : K,
        T.parent x = x ∨
        T.parent x = (β.symm x).1 ∨
        T.parent x = (β.symm (β.symm x).1).1 } := by
  classical
  let p : K → K := fun z ↦ (β.symm z).1
  let c : K → Fin 3 → K := fun x i ↦ β (x, i)
  have hp_c : ∀ x i, p (c x i) = x := fun x i ↦ by simp [p, c]
  have hc_inj : ∀ {x₁ x₂ i₁ i₂}, c x₁ i₁ = c x₂ i₂ → x₁ = x₂ ∧ i₁ = i₂ :=
    fun h ↦ Prod.mk.inj (β.injective h)
  let r : K := hcyc.choose
  let k : ℕ := hcyc.choose_spec.choose
  have hk_pos : 0 < k := hcyc.choose_spec.choose_spec.1
  have hpk : p^[k] r = r := hcyc.choose_spec.choose_spec.2
  have hpk_mul : ∀ q : ℕ, p^[q * k] r = r := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hpk, ih]
  have hreach : ∀ x : K, ∃ m : ℕ, p^[m] x = r := by
    intro x
    rcases hconn x r with ⟨m, n, hmn⟩
    refine ⟨(n * k - n) + m, ?_⟩
    rw [Function.iterate_add_apply, hmn, ← Function.iterate_add_apply]
    have hle : n ≤ n * k := Nat.le_mul_of_pos_right n hk_pos
    rw [Nat.sub_add_cancel hle, hpk_mul n]
  let d₀ : K → ℕ := fun x ↦ Nat.find (hreach x)
  have hd₀_r : d₀ r = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (hreach r) (by simp))
  have hd₀_spec : ∀ x, p^[d₀ x] x = r := fun x ↦ Nat.find_spec (hreach x)
  have hd₀_succ : ∀ x, x ≠ r → d₀ x = d₀ (p x) + 1 := by
    intro x hx
    have hne0 : d₀ x ≠ 0 := by
      intro h0
      have := hd₀_spec x
      rw [h0, Function.iterate_zero_apply] at this
      exact hx this
    rcases Nat.exists_eq_succ_of_ne_zero hne0 with ⟨m, hm⟩
    have hm_le : d₀ (p x) ≤ m := by
      apply Nat.find_min' (hreach (p x))
      rw [← Function.iterate_succ_apply, ← hm]
      exact hd₀_spec x
    have hle_m : d₀ x ≤ d₀ (p x) + 1 := by
      apply Nat.find_min' (hreach x)
      rw [Function.iterate_succ_apply]
      exact hd₀_spec (p x)
    omega
  let anc₁ : K → K := fun x ↦ p^[d₀ x - 1] x
  have hanc₁_child : ∀ x i, x ≠ r → c x i ≠ r → anc₁ (c x i) = anc₁ x := by
    intro x i hxr hcr
    have hd_pos : 0 < d₀ x := by
      by_contra h0
      have : d₀ x = 0 := Nat.eq_zero_of_not_pos h0
      have hs := hd₀_spec x
      rw [this, Function.iterate_zero_apply] at hs
      exact hxr hs
    have hd_c : d₀ (c x i) = d₀ x + 1 := by
      rw [hd₀_succ _ hcr, hp_c]
    simp only [anc₁, hd_c, Nat.add_sub_cancel]
    have hsub : d₀ x = (d₀ x - 1) + 1 := (Nat.sub_add_cancel hd_pos).symm
    conv_lhs => rw [hsub]
    rw [Function.iterate_succ_apply, hp_c]
  have hanc₁_of_d₁ : ∀ x, d₀ x = 1 → anc₁ x = x := by
    intro x hx
    simp [anc₁, hx]
  have hc_ne_r_of_ne_pr : ∀ x, x ≠ p r → ∀ i, c x i ≠ r := by
    intro x hx i h
    have := congrArg p h
    rw [hp_c] at this
    exact hx this
  let i₀ : Fin 3 := (β.symm r).2
  have hc_pr_i₀ : c (p r) i₀ = r := β.apply_symm_apply r
  by_cases hpr : p r = r
  · -- Subcase 2a: `p r = r`
    let u₁ : K := c r (i₀.succAbove 0)
    let u₂ : K := c r (i₀.succAbove 1)
    have hcr_i₀ : c r i₀ = r := by simpa [hpr] using hc_pr_i₀
    have hu₁_ne_r : u₁ ≠ r := by
      intro h; rw [← hcr_i₀] at h
      exact Fin.succAbove_ne i₀ 0 (hc_inj h).2
    have hu₂_ne_r : u₂ ≠ r := by
      intro h; rw [← hcr_i₀] at h
      exact Fin.succAbove_ne i₀ 1 (hc_inj h).2
    have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h ↦ by
      have := Fin.succAbove_right_injective (hc_inj h).2
      exact absurd this (by decide)
    have hd_u₁ : d₀ u₁ = 1 := by rw [hd₀_succ u₁ hu₁_ne_r, hp_c, hd₀_r]
    have hd_u₂ : d₀ u₂ = 1 := by rw [hd₀_succ u₂ hu₂_ne_r, hp_c, hd₀_r]
    let R₁ : CyclicRay β r :=
      { v₀ := r
        v₁ := u₁
        S := {x | x ≠ r ∧ anc₁ x = u₁}
        p_v₁ := hp_c r _
        v₁_ne_r := hu₁_ne_r
        P_v₁ := ⟨hu₁_ne_r, hanc₁_of_d₁ u₁ hd_u₁⟩
        P_avoid := fun x hx ↦ ⟨hx.1, by change x ≠ p r; rw [hpr]; exact hx.1⟩
        P_child := fun x i hx ↦
          have hne : c x i ≠ r := hc_ne_r_of_ne_pr x (by rw [hpr]; exact hx.1) i
          ⟨hne, (hanc₁_child x i hx.1 hne).trans hx.2⟩
        v₀_mem := Or.inl rfl }
    let R₂ : CyclicRay β r :=
      { v₀ := r
        v₁ := u₂
        S := {x | x ≠ r ∧ anc₁ x = u₂}
        p_v₁ := hp_c r _
        v₁_ne_r := hu₂_ne_r
        P_v₁ := ⟨hu₂_ne_r, hanc₁_of_d₁ u₂ hd_u₂⟩
        P_avoid := fun x hx ↦ ⟨hx.1, by change x ≠ p r; rw [hpr]; exact hx.1⟩
        P_child := fun x i hx ↦
          have hne : c x i ≠ r := hc_ne_r_of_ne_pr x (by rw [hpr]; exact hx.1) i
          ⟨hne, (hanc₁_child x i hx.1 hne).trans hx.2⟩
        v₀_mem := Or.inl rfl }
    exact rootedTree4OfTwoRays β r d₀ hd₀_succ R₁ R₂
      (fun x ⟨h1, h2⟩ ↦ hu₁_ne_u₂ (h1.2.symm.trans h2.2)) rfl hpr.symm
  · -- Subcase 2b: `p r ≠ r`
    let r₁ : K := p r
    let u₀ : K := if c r 0 = anc₁ r₁ then c r 1 else c r 0
    have hu₀_p : p u₀ = r := by
      dsimp only [u₀]
      split_ifs <;> exact hp_c r _
    have hu₀_ne_r : u₀ ≠ r := by
      intro h
      have := congrArg p h
      rw [hu₀_p] at this
      exact hpr this.symm
    have hu₀_ne_anc : u₀ ≠ anc₁ r₁ := by
      dsimp only [u₀]
      split_ifs with h0
      · intro h1
        exact absurd (hc_inj (h1.trans h0.symm)).2 (by decide)
      · exact h0
    have hd_u₀ : d₀ u₀ = 1 := by rw [hd₀_succ u₀ hu₀_ne_r, hu₀_p, hd₀_r]
    let u₁ : K := c r₁ (i₀.succAbove 0)
    have hu₁_ne_r : u₁ ≠ r := by
      intro h; rw [← hc_pr_i₀] at h
      exact Fin.succAbove_ne i₀ 0 (hc_inj h).2
    have hd_u₁ : d₀ u₁ = d₀ r₁ + 1 := by rw [hd₀_succ u₁ hu₁_ne_r, hp_c]
    let R₁ : CyclicRay β r :=
      { v₀ := r
        v₁ := u₀
        S := {x | x ≠ r ∧ anc₁ x = u₀}
        p_v₁ := hu₀_p
        v₁_ne_r := hu₀_ne_r
        P_v₁ := ⟨hu₀_ne_r, hanc₁_of_d₁ u₀ hd_u₀⟩
        P_avoid := fun x hx ↦
          ⟨hx.1, fun hxr₁ ↦ hu₀_ne_anc (hx.2.symm.trans (congrArg anc₁ hxr₁))⟩
        P_child := fun x i hx ↦
          have hx_ne_r₁ : x ≠ r₁ := fun h ↦ hu₀_ne_anc (hx.2.symm.trans (congrArg anc₁ h))
          have hne : c x i ≠ r := hc_ne_r_of_ne_pr x hx_ne_r₁ i
          ⟨hne, (hanc₁_child x i hx.1 hne).trans hx.2⟩
        v₀_mem := Or.inl rfl }
    let R₂ : CyclicRay β r :=
      { v₀ := r₁
        v₁ := u₁
        S := {x | x ≠ r ∧ anc₁ x = anc₁ r₁ ∧ d₀ r₁ < d₀ x}
        p_v₁ := hp_c r₁ _
        v₁_ne_r := hu₁_ne_r
        P_v₁ := ⟨hu₁_ne_r, hanc₁_child r₁ _ hpr hu₁_ne_r, by omega⟩
        P_avoid := fun x hx ↦ ⟨hx.1, fun hxr₁ ↦ by subst hxr₁; exact Nat.lt_irrefl _ hx.2.2⟩
        P_child := fun x i hx ↦
          have hx_ne_r₁ : x ≠ r₁ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hx.2.2
          have hne : c x i ≠ r := hc_ne_r_of_ne_pr x hx_ne_r₁ i
          have hdc : d₀ (β (x, i)) = d₀ x + 1 := by rw [hd₀_succ _ hne, hp_c]
          ⟨hne, (hanc₁_child x i hx.1 hne).trans hx.2.1,
            Nat.lt_trans hx.2.2 (hdc ▸ Nat.lt_succ_self _)⟩
        v₀_mem := Or.inr rfl }
    exact rootedTree4OfTwoRays β r d₀ hd₀_succ R₁ R₂
      (fun x ⟨h1, h2⟩ ↦ hu₀_ne_anc (h1.2.symm.trans h2.2.1)) rfl rfl

/-- Single connected component theorem: any nonempty connected metric space with a
bounded-displacement bijection `K × Fin 3 ≃ K` carries a free `FreeGroup (Fin 2)` action
with displacement bound `2 * R * norm γ`. -/
private theorem exists_free_action_on_component {K : Type u} [MetricSpace K] [Nonempty K]
    (β : K × Fin 3 ≃ K) {R : ℝ}
    (hR : ∀ x i, dist x (β (x, i)) ≤ R)
    (hconn : ∀ x y : K, ∃ m n : ℕ, (fun z ↦ (β.symm z).1)^[m] x = (fun z ↦ (β.symm z).1)^[n] y) :
    ∃ inst : MulAction (FreeGroup (Fin 2)) K,
      let _ := inst
      (∀ γ : FreeGroup (Fin 2), ∀ x : K, γ • x = x → γ = 1) ∧
      ∀ γ : FreeGroup (Fin 2), ∀ x : K,
        dist x (γ • x) ≤ 2 * R * (FreeGroup.norm γ : ℝ) := by
  have hR0 : 0 ≤ R :=
    le_trans dist_nonneg (hR (Classical.arbitrary K) 0)
  by_cases hcyc : ∃ x : K, ∃ k > 0, (fun z ↦ (β.symm z).1)^[k] x = x
  · rcases rootedTree4OfCyclic β hconn hcyc with ⟨T, hT⟩
    refine freeGroup_action_of_rootedTree4 T (fun x ↦ ?_)
    rcases hT x with h | h | h
    · rw [h, dist_self]; linarith
    · rw [h]; linarith [dist_parent_le β hR x]
    · rw [h]
      have h1 := dist_parent_le β hR x
      have h2 := dist_parent_le β hR (β.symm x).1
      linarith [dist_triangle x (β.symm x).1 (β.symm (β.symm x).1).1]
  · push Not at hcyc
    rcases rootedTree4OfAcyclic β hconn hcyc with ⟨T, hT⟩
    refine freeGroup_action_of_rootedTree4 T (fun x ↦ ?_)
    rcases hT x with h | h | h
    · rw [h, dist_self]; linarith
    · rw [h]; linarith [dist_parent_le β hR x]
    · have h1 := dist_parent_le β hR (T.parent x)
      rw [← h, dist_comm] at h1
      linarith

/-! ### Part C: Global assembly across connected components -/

/-- Spanning 4-regular forest theorem: any metric space admitting a bounded-displacement
bijection `β : X × Fin 3 ≃ X` (with `dist x (β (x, i)) ≤ R`) carries a free left action of
`FreeGroup (Fin 2)` whose displacement is bounded linearly in the word norm by
`2 * max R 0 * FreeGroup.norm γ`. -/
theorem exists_free_bounded_freeGroup_action_of_equiv_fin3
    {X : Type u} [MetricSpace X] (β : X × Fin 3 ≃ X) {R : ℝ}
    (hR : ∀ x i, dist x (β (x, i)) ≤ R) :
    ∃ inst : MulAction (FreeGroup (Fin 2)) X,
      let _ := inst
      (∀ γ : FreeGroup (Fin 2), ∀ x : X, γ • x = x → γ = 1) ∧
      ∀ γ : FreeGroup (Fin 2), ∀ x : X,
        dist x (γ • x) ≤ 2 * max R 0 * (FreeGroup.norm γ : ℝ) := by
  by_cases hne : Nonempty X
  · have hR0 : 0 ≤ R :=
      le_trans dist_nonneg (hR (Classical.arbitrary X) 0)
    have hmax : max R 0 = R := max_eq_left hR0
    let p : X → X := fun z ↦ (β.symm z).1
    let compSetoid : Setoid X :=
      { r := fun x y ↦ ∃ m n : ℕ, p^[m] x = p^[n] y
        iseqv :=
          { refl := fun x ↦ ⟨0, 0, rfl⟩
            symm := fun ⟨m, n, h⟩ ↦ ⟨n, m, h.symm⟩
            trans := fun ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩ ↦
              ⟨m₂ + m₁, n₁ + n₂, by
                rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply,
                  Nat.add_comm, Function.iterate_add_apply, h₂, ← Function.iterate_add_apply]⟩ } }
    have hmk_c : ∀ x i, Quotient.mk compSetoid (β (x, i)) = Quotient.mk compSetoid x := by
      intro x i
      apply Quotient.sound
      exact ⟨1, 0, by simp [p]⟩
    have hmk_p : ∀ y, Quotient.mk compSetoid (p y) = Quotient.mk compSetoid y := by
      intro y
      apply Quotient.sound
      exact ⟨0, 1, by simp [p]⟩
    let βq (q : Quotient compSetoid) :
        {x : X // Quotient.mk compSetoid x = q} × Fin 3 ≃
          {x : X // Quotient.mk compSetoid x = q} :=
      { toFun := fun ⟨x, i⟩ ↦ ⟨β (x.val, i), (hmk_c x.val i).trans x.property⟩
        invFun := fun y ↦ (⟨p y.val, (hmk_p y.val).trans y.property⟩, (β.symm y.val).2)
        left_inv := fun ⟨⟨x, hx⟩, i⟩ ↦ by
          apply Prod.ext
          · apply Subtype.ext; simp [p]
          · simp
        right_inv := fun ⟨y, hy⟩ ↦ by
          apply Subtype.ext
          exact β.apply_symm_apply y }
    have hpq_iter : ∀ (q : Quotient compSetoid) (m : ℕ)
        (x : {x : X // Quotient.mk compSetoid x = q}),
        ((fun z : {x : X // Quotient.mk compSetoid x = q} ↦ ((βq q).symm z).1)^[m] x).val =
          p^[m] x.val := by
      intro q m
      induction m with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg p (ih x)
    have hcomp : ∀ q : Quotient compSetoid,
        ∃ inst : MulAction (FreeGroup (Fin 2)) {x : X // Quotient.mk compSetoid x = q},
          let _ := inst
          (∀ γ : FreeGroup (Fin 2), ∀ x : {x : X // Quotient.mk compSetoid x = q},
            γ • x = x → γ = 1) ∧
          ∀ γ : FreeGroup (Fin 2), ∀ x : {x : X // Quotient.mk compSetoid x = q},
            dist x (γ • x) ≤ 2 * R * (FreeGroup.norm γ : ℝ) := by
      intro q
      have : Nonempty {x : X // Quotient.mk compSetoid x = q} := ⟨⟨q.out, Quotient.out_eq q⟩⟩
      refine exists_free_action_on_component (βq q) (fun x i ↦ hR x.val i) (fun x y ↦ ?_)
      rcases Quotient.exact (x.property.trans y.property.symm) with ⟨m, n, hmn⟩
      exact ⟨m, n, Subtype.ext (by rw [hpq_iter, hpq_iter, hmn])⟩
    let act (q : Quotient compSetoid) := (hcomp q).choose
    have hact_free (q : Quotient compSetoid) := (hcomp q).choose_spec.1
    have hact_disp (q : Quotient compSetoid) := (hcomp q).choose_spec.2
    let e : (Σ q : Quotient compSetoid, {x : X // Quotient.mk compSetoid x = q}) ≃ X :=
      Equiv.sigmaFiberEquiv (Quotient.mk compSetoid)
    let instSig :
        MulAction (FreeGroup (Fin 2))
          (Σ q : Quotient compSetoid, {x : X // Quotient.mk compSetoid x = q}) :=
      { smul := fun γ s ↦ ⟨s.1, let _ := act s.1; γ • s.2⟩
        one_smul := fun ⟨q, x⟩ ↦ Sigma.ext rfl (heq_of_eq (let _ := act q; one_smul _ x))
        mul_smul := fun γ₁ γ₂ ⟨q, x⟩ ↦
          Sigma.ext rfl (heq_of_eq (let _ := act q; mul_smul γ₁ γ₂ x)) }
    let inst : MulAction (FreeGroup (Fin 2)) X :=
      { smul := fun γ x ↦ e (let _ := instSig; γ • e.symm x)
        one_smul := fun x ↦ by
          change e (let _ := instSig; (1 : FreeGroup (Fin 2)) • e.symm x) = x
          rw [let _ := instSig; one_smul]
          exact e.apply_symm_apply x
        mul_smul := fun γ₁ γ₂ x ↦ by
          change e (let _ := instSig; (γ₁ * γ₂) • e.symm x) =
            e (let _ := instSig; γ₁ • e.symm (e (let _ := instSig; γ₂ • e.symm x)))
          rw [e.symm_apply_apply]
          congr 1
          exact let _ := instSig; mul_smul γ₁ γ₂ (e.symm x) }
    refine ⟨inst, ?_, ?_⟩
    · intro γ x hfix
      have hs : (let _ := instSig; γ • e.symm x) = e.symm x := by
        apply e.injective
        simpa [inst, HSMul.hSMul, SMul.smul] using hfix
      have h2 : (let _ := act (e.symm x).1; γ • (e.symm x).2) = (e.symm x).2 :=
        eq_of_heq (Sigma.mk.inj hs).2
      exact hact_free (e.symm x).1 γ (e.symm x).2 h2
    · intro γ x
      rw [hmax]
      have h := hact_disp (e.symm x).1 γ (e.symm x).2
      have hdist : dist x (let _ := inst; γ • x) =
          dist (e.symm x).2 (let _ := act (e.symm x).1; γ • (e.symm x).2) := by
        rfl
      rw [hdist]
      exact h
  · rw [not_nonempty_iff] at hne
    let inst : MulAction (FreeGroup (Fin 2)) X :=
      { smul := fun _ x ↦ x
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    exact ⟨inst, fun _ x ↦ hne.elim x, fun _ x ↦ hne.elim x⟩

end PaperLib.Group
