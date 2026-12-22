module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.GroupTheory.Perm.Splice
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Planar Rotation System Surgeries

Provides general permutation orbit-count surgery primitives (`insertAfter`, `insertTwoAfter`,
`firstReturn`, `orbitCount_eq_of_rep`), base planar rotations on $K_3$ and $K_4$, and core
planarity-preserving surgeries on `SimpleGraph.PlanarRotation`:

* `SimpleGraph.PlanarRotation.ofCompleteGraphFin3`,
  `SimpleGraph.PlanarRotation.ofCompleteGraphFin4`: explicit planar rotations on $K_3$ and $K_4$.
* `SimpleGraph.PlanarRotation.deleteEdge`: deleting a non-bridge edge of degree $\ge 2$ endpoints.
* `SimpleGraph.PlanarRotation.addFaceChord`: adding a chord between two non-adjacent vertices on
  the same face, preserving face-membership outside the split face.
* `SimpleGraph.addStarVertex`, `SimpleGraph.PlanarRotation.insertStarFourFace`: inserting a new
  vertex adjacent to all four vertices of a simple $4$-face.
-/

public section

open Equiv Equiv.Perm TauCeti

namespace SimpleGraph

/-! ### 1. Permutation Surgery Primitives -/

section PermSurgery

/-- If `rep : Fin n → α` picks exactly one representative from each cycle of `σ`, then
`orbitCount σ = n`. -/
theorem orbitCount_eq_of_rep {α : Type*} (σ : Perm α) {n : ℕ} (rep : Fin n → α)
    (hpair : Pairwise fun i j ↦ ¬ σ.SameCycle (rep i) (rep j))
    (hcov : ∀ x : α, ∃ i : Fin n, σ.SameCycle x (rep i)) :
    orbitCount σ = n := by
  classical
  let e : Fin n ≃ Quotient (SameCycle.setoid σ) :=
    Equiv.ofBijective (fun i ↦ Quotient.mk (SameCycle.setoid σ) (rep i))
      ⟨fun i j hij ↦ by
        by_contra hne
        exact hpair hne (Quotient.exact hij),
       fun q ↦ Quotient.inductionOn q fun x ↦ by
        obtain ⟨i, hi⟩ := hcov x
        exact ⟨i, Quotient.sound hi.symm⟩⟩
  rw [orbitCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Insert `none` immediately after `some a` in the cycle of `a` under `σ`. -/
@[expose] def insertAfter {α : Type*} [DecidableEq α] (σ : Perm α) (a : α) : Perm (Option α) :=
  Equiv.optionCongr σ * Equiv.swap (some a) none

@[simp]
theorem insertAfter_some_eq {α : Type*} [DecidableEq α] (σ : Perm α) (a : α) :
    insertAfter σ a (some a) = none := by
  simp [insertAfter]

@[simp]
theorem insertAfter_none {α : Type*} [DecidableEq α] (σ : Perm α) (a : α) :
    insertAfter σ a none = some (σ a) := by
  simp [insertAfter]

theorem insertAfter_some_ne {α : Type*} [DecidableEq α] (σ : Perm α) {a x : α} (hx : x ≠ a) :
    insertAfter σ a (some x) = some (σ x) := by
  simp [insertAfter, Equiv.swap_apply_of_ne_of_ne (Option.some_injective α |>.ne hx)
    (Option.some_ne_none x)]

private lemma optionCongr_zpow_some {α : Type*} (σ : Perm α) (m : ℤ) (z : α) :
    ((Equiv.optionCongr σ) ^ m) (some z) = some ((σ ^ m) z) := by
  induction m using Int.induction_on generalizing z with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
    exact ih (σ z)
  | pred m ih =>
    rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
    have hinv : (Equiv.optionCongr σ)⁻¹ (some z) = some (σ⁻¹ z) := by
      apply (Equiv.optionCongr σ).injective
      rw [Perm.inv_def, (Equiv.optionCongr σ).apply_symm_apply]
      change some z = some (σ (σ⁻¹ z))
      rw [Perm.inv_def, σ.apply_symm_apply]
    rw [hinv, ih (σ⁻¹ z)]

theorem sameCycle_insertAfter_some_iff {α : Type*} [DecidableEq α] (σ : Perm α) (a x y : α) :
    (insertAfter σ a).SameCycle (some x) (some y) ↔ σ.SameCycle x y := by
  rw [insertAfter, sameCycle_mul_swap_iff_of_apply_eq_self (by simp)
    (Option.some_ne_none x) (Option.some_ne_none y)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Option.some_injective α ?_⟩
    rw [← optionCongr_zpow_some σ k x, hk]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [optionCongr_zpow_some σ k x, hk]⟩

theorem sameCycle_insertAfter_none_some {α : Type*} [DecidableEq α] (σ : Perm α) (a : α) :
    (insertAfter σ a).SameCycle none (some a) :=
  Perm.SameCycle.symm ⟨1, by simp⟩

theorem orbitCount_insertAfter {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (a : α) :
    orbitCount (insertAfter σ a) = orbitCount σ := by
  have h1 : orbitCount σ + 1 = orbitCount (Equiv.optionCongr σ) :=
    TauCeti.orbitCount_add_one_eq_of_semiconj (f := some) (p := none)
      (Option.some_injective α) (fun _ ↦ Option.some_ne_none _)
      (fun y hy ↦ by cases y with | none => exact (hy rfl).elim | some x => exact ⟨x, rfl⟩)
      (fun _ ↦ rfl)
  have h2 : orbitCount (insertAfter σ a) + 1 = orbitCount (Equiv.optionCongr σ) :=
    TauCeti.orbitCount_mul_swap_add_one (τ := Equiv.optionCongr σ) (p := none) (a := some a)
      rfl (Option.some_ne_none a)
  omega

/-- Equivalence identifying `Option (Option α)` with `α ⊕ Bool`. -/
@[expose] def optOptEquivSumBool (α : Type*) : Option (Option α) ≃ α ⊕ Bool where
  toFun
    | some (some x) => Sum.inl x
    | some none => Sum.inr false
    | none => Sum.inr true
  invFun
    | Sum.inl x => some (some x)
    | Sum.inr false => some none
    | Sum.inr true => none
  left_inv x := by rcases x with _ | (_ | _) <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

/-- Insert `inr false` right after `inl a` and `inr true` right after `inl b` (for `a ≠ b`). -/
@[expose] def insertTwoAfter {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) : Perm (α ⊕ Bool) :=
  (optOptEquivSumBool α).permCongr (insertAfter (insertAfter σ a) (some b))

theorem insertTwoAfter_inl_left {α : Type*} [DecidableEq α] (σ : Perm α) {a b : α} (hab : a ≠ b) :
    insertTwoAfter σ a b (Sum.inl a) = Sum.inr false := by
  have hne : some a ≠ some b := Option.some_injective α |>.ne hab
  simp [insertTwoAfter, optOptEquivSumBool, insertAfter_some_ne _ hne]

theorem insertTwoAfter_inr_false {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    insertTwoAfter σ a b (Sum.inr false) = Sum.inl (σ a) := by
  simp [insertTwoAfter, optOptEquivSumBool, insertAfter_some_ne _ (Option.some_ne_none b).symm]

theorem insertTwoAfter_inl_right {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    insertTwoAfter σ a b (Sum.inl b) = Sum.inr true := by
  simp [insertTwoAfter, optOptEquivSumBool]

theorem insertTwoAfter_inr_true {α : Type*} [DecidableEq α] (σ : Perm α) {a b : α} (hab : a ≠ b) :
    insertTwoAfter σ a b (Sum.inr true) = Sum.inl (σ b) := by
  simp [insertTwoAfter, optOptEquivSumBool, insertAfter_some_ne _ hab.symm]

theorem insertTwoAfter_inl_ne {α : Type*} [DecidableEq α] (σ : Perm α) {a b x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) :
    insertTwoAfter σ a b (Sum.inl x) = Sum.inl (σ x) := by
  have hne : some x ≠ some b := Option.some_injective α |>.ne hxb
  simp [insertTwoAfter, optOptEquivSumBool, insertAfter_some_ne _ hne, insertAfter_some_ne _ hxa]

theorem orbitCount_insertTwoAfter {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (a b : α) :
    orbitCount (insertTwoAfter σ a b) = orbitCount σ := by
  rw [insertTwoAfter, Equiv.orbitCount_permCongr, orbitCount_insertAfter, orbitCount_insertAfter]

theorem sameCycle_insertTwoAfter_inl_iff {α : Type*} [DecidableEq α] (σ : Perm α) (a b x y : α) :
    (insertTwoAfter σ a b).SameCycle (Sum.inl x) (Sum.inl y) ↔ σ.SameCycle x y := by
  have hx : Sum.inl x = optOptEquivSumBool α (some (some x)) := rfl
  have hy : Sum.inl y = optOptEquivSumBool α (some (some y)) := rfl
  rw [hx, hy, insertTwoAfter, sameCycle_permCongr, sameCycle_insertAfter_some_iff,
    sameCycle_insertAfter_some_iff]

theorem sameCycle_insertTwoAfter_inr_false {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    (insertTwoAfter σ a b).SameCycle (Sum.inr false) (Sum.inl a) := by
  have h1 : (Sum.inr false : α ⊕ Bool) = optOptEquivSumBool α (some none) := rfl
  have h2 : (Sum.inl a : α ⊕ Bool) = optOptEquivSumBool α (some (some a)) := rfl
  rw [h1, h2, insertTwoAfter, sameCycle_permCongr, sameCycle_insertAfter_some_iff]
  exact sameCycle_insertAfter_none_some σ a

theorem sameCycle_insertTwoAfter_inr_true {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    (insertTwoAfter σ a b).SameCycle (Sum.inr true) (Sum.inl b) := by
  have h1 : (Sum.inr true : α ⊕ Bool) = optOptEquivSumBool α none := rfl
  have h2 : (Sum.inl b : α ⊕ Bool) = optOptEquivSumBool α (some (some b)) := rfl
  rw [h1, h2, insertTwoAfter, sameCycle_permCongr]
  exact sameCycle_insertAfter_none_some (insertAfter σ a) (some b)

/-- First-return step count `≥ 1` of `σ` from `x` to the complement of `S`. -/
private noncomputable def firstReturnStep {α : Type*} (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : α) : ℕ :=
  @Nat.find (fun k ↦ (σ ^ k) (σ x) ∉ S) (Classical.decPred _) (hS (σ x)) + 1

private lemma firstReturnStep_pos {α : Type*} (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : α) :
    0 < firstReturnStep σ S hS x :=
  Nat.succ_pos _

private lemma firstReturnStep_notMem {α : Type*} (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : α) :
    (σ ^ firstReturnStep σ S hS x) x ∉ S := by
  have h := @Nat.find_spec (fun k ↦ (σ ^ k) (σ x) ∉ S) (Classical.decPred _) (hS (σ x))
  simpa only [firstReturnStep, pow_succ, Perm.mul_apply] using h

private lemma firstReturnStep_mem_of_lt {α : Type*} (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : α) {j : ℕ}
    (hj0 : 0 < j) (hjl : j < firstReturnStep σ S hS x) :
    (σ ^ j) x ∈ S := by
  have hj1 : j - 1 < @Nat.find (fun k ↦ (σ ^ k) (σ x) ∉ S) (Classical.decPred _) (hS (σ x)) := by
    unfold firstReturnStep at hjl; omega
  have h := @Nat.find_min (fun k ↦ (σ ^ k) (σ x) ∉ S) (Classical.decPred _) (hS (σ x)) (j - 1) hj1
  rw [not_not] at h
  have hpow : (σ ^ (j - 1)) (σ x) = (σ ^ j) x := by
    rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hj0]
  rwa [hpow] at h

private lemma firstReturnStep_eq {α : Type*} (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : α) {m : ℕ}
    (hm : 0 < m) (hout : (σ ^ m) x ∉ S) (hin : ∀ j, 0 < j → j < m → (σ ^ j) x ∈ S) :
    firstReturnStep σ S hS x = m := by
  set k := firstReturnStep σ S hS x
  have hkpos : 0 < k := firstReturnStep_pos σ S hS x
  have hle : k ≤ m := by
    by_contra hgt; push Not at hgt
    exact hout (firstReturnStep_mem_of_lt σ S hS x hm hgt)
  have hge : m ≤ k := by
    by_contra hlt; push Not at hlt
    exact firstReturnStep_notMem σ S hS x (hin k hkpos hlt)
  exact le_antisymm hle hge

private lemma exists_inv_pow_notMem {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) :
    ∀ x : α, ∃ k : ℕ, (σ⁻¹ ^ k) x ∉ S := by
  intro x
  obtain ⟨k, hk⟩ := hS x
  have hper := σ.injective.mem_periodicPts x
  set m := Function.minimalPeriod σ x
  have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hmod_eq : (σ ^ (k % m)) x = (σ ^ k) x := by
    simpa only [Perm.coe_pow] using Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x) (n := k)
  have hfix : (σ ^ m) x = x := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := σ) (x := x)
  have hlt : k % m < m := Nat.mod_lt k hmpos
  refine ⟨m - k % m, ?_⟩
  have heq : (σ⁻¹ ^ (m - k % m)) x = (σ ^ (k % m)) x := by
    have h1 : (σ ^ (m - k % m)) ((σ ^ (k % m)) x) = x := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le, hfix]
    have h2 : (σ⁻¹ ^ (m - k % m)) ((σ ^ (m - k % m)) ((σ ^ (k % m)) x)) = (σ ^ (k % m)) x := by
      rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply]
    rwa [h1] at h2
  rw [heq, hmod_eq]
  exact hk

private lemma firstReturn_inv_left {α : Type*} (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S)
    (hSi : ∀ x : α, ∃ k : ℕ, (σ⁻¹ ^ k) x ∉ S) (x : {a : α // a ∉ S}) :
    (σ⁻¹ ^ firstReturnStep σ⁻¹ S hSi ((σ ^ firstReturnStep σ S hS x.val) x.val))
      ((σ ^ firstReturnStep σ S hS x.val) x.val) = x.val := by
  set k := firstReturnStep σ S hS x.val
  set y := (σ ^ k) x.val
  set r := firstReturnStep σ⁻¹ S hSi y
  have hkpos : 0 < k := firstReturnStep_pos σ S hS x.val
  have hrpos : 0 < r := firstReturnStep_pos σ⁻¹ S hSi y
  have hcancel : ∀ j ≤ k, (σ⁻¹ ^ j) y = (σ ^ (k - j)) x.val := fun j hj ↦ by
    have h1 : (σ ^ j) ((σ ^ (k - j)) x.val) = y := by
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hj]
    have h2 : (σ⁻¹ ^ j) ((σ ^ j) ((σ ^ (k - j)) x.val)) = (σ ^ (k - j)) x.val := by
      rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply]
    rwa [h1] at h2
  have hle : r ≤ k := by
    by_contra hgt
    push Not at hgt
    have hk_in : (σ⁻¹ ^ k) y ∈ S := firstReturnStep_mem_of_lt σ⁻¹ S hSi y hkpos hgt
    rw [hcancel k (le_refl k), Nat.sub_self, pow_zero, Perm.one_apply] at hk_in
    exact x.property hk_in
  have hge : k ≤ r := by
    by_contra hlt
    push Not at hlt
    have hr_out : (σ⁻¹ ^ r) y ∉ S := firstReturnStep_notMem σ⁻¹ S hSi y
    rw [hcancel r hle] at hr_out
    exact hr_out (firstReturnStep_mem_of_lt σ S hS x.val (by omega) (by omega))
  have hrk : r = k := le_antisymm hle hge
  rw [hrk, hcancel k (le_refl k), Nat.sub_self, pow_zero, Perm.one_apply]

/-- The first-return permutation of `σ` on `{x : α // x ∉ S}` when `S` contains no full cycle of
`σ`. -/
noncomputable def firstReturn {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) : Perm {x : α // x ∉ S} where
  toFun x := ⟨(σ ^ firstReturnStep σ S hS x.val) x.val, firstReturnStep_notMem σ S hS x.val⟩
  invFun y := ⟨(σ⁻¹ ^ firstReturnStep σ⁻¹ S (exists_inv_pow_notMem σ S hS) y.val) y.val,
    firstReturnStep_notMem σ⁻¹ S (exists_inv_pow_notMem σ S hS) y.val⟩
  left_inv x := Subtype.ext (firstReturn_inv_left σ S hS (exists_inv_pow_notMem σ S hS) x)
  right_inv y := Subtype.ext (by
    have h := firstReturn_inv_left σ⁻¹ S (exists_inv_pow_notMem σ S hS) (by simpa using hS) y
    simpa only [inv_inv] using h)

theorem firstReturn_apply_of_notMem {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : {a : α // a ∉ S}) (h1 : σ x.val ∉ S) :
    (firstReturn σ S hS x).val = σ x.val := by
  change (σ ^ firstReturnStep σ S hS x.val) x.val = σ x.val
  have hstep : firstReturnStep σ S hS x.val = 1 :=
    firstReturnStep_eq σ S hS x.val Nat.one_pos (by simpa using h1) (fun j hj0 hj1 ↦ by omega)
  rw [hstep, pow_one]

theorem firstReturn_apply_of_mem_notMem {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : {a : α // a ∉ S})
    (h1 : σ x.val ∈ S) (h2 : σ (σ x.val) ∉ S) :
    (firstReturn σ S hS x).val = σ (σ x.val) := by
  change (σ ^ firstReturnStep σ S hS x.val) x.val = σ (σ x.val)
  have hstep : firstReturnStep σ S hS x.val = 2 :=
    firstReturnStep_eq σ S hS x.val (by omega)
      (by simpa [pow_two, Perm.mul_apply] using h2)
      (fun j hj0 hj2 ↦ by
        have hj : j = 1 := by omega
        subst hj; simpa using h1)
  rw [hstep, pow_two, Perm.mul_apply]

theorem firstReturn_apply_of_mem_mem_notMem {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x : {a : α // a ∉ S})
    (h1 : σ x.val ∈ S) (h2 : σ (σ x.val) ∈ S) (h3 : σ (σ (σ x.val)) ∉ S) :
    (firstReturn σ S hS x).val = σ (σ (σ x.val)) := by
  change (σ ^ firstReturnStep σ S hS x.val) x.val = σ (σ (σ x.val))
  have hstep : firstReturnStep σ S hS x.val = 3 :=
    firstReturnStep_eq σ S hS x.val (by omega)
      (by simpa [pow_succ, pow_two, Perm.mul_apply] using h3)
      (fun j hj0 hj3 ↦ by
        have hj : j = 1 ∨ j = 2 := by omega
        rcases hj with rfl | rfl
        · simpa using h1
        · simpa [pow_two, Perm.mul_apply] using h2)
  rw [hstep, pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply]

theorem sameCycle_firstReturn_iff {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) (x y : {a : α // a ∉ S}) :
    (firstReturn σ S hS).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  constructor
  · intro hxy
    exact hxy.map_of_forall_sameCycle_apply (g := Subtype.val) fun z ↦
      ⟨(firstReturnStep σ S hS z.val : ℤ), by rw [zpow_natCast]; rfl⟩
  · intro hxy
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
    clear hxy
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · have hxy' : x = y := Subtype.ext (by simpa using hn)
        rw [hxy']
      · set k := firstReturnStep σ S hS x.val
        have hkpos : 0 < k := firstReturnStep_pos σ S hS x.val
        have hkn : k ≤ n := by
          by_contra hlt
          push Not at hlt
          have hin := firstReturnStep_mem_of_lt σ S hS x.val (Nat.pos_of_ne_zero hn0) hlt
          rw [hn] at hin
          exact y.property hin
        have hstep : (σ ^ (n - k)) (firstReturn σ S hS x).val = y.val := by
          change (σ ^ (n - k)) ((σ ^ k) x.val) = y.val
          rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn, hn]
        have hsub : (firstReturn σ S hS).SameCycle (firstReturn σ S hS x) y :=
          ih (n - k) (by omega) (firstReturn σ S hS x) hstep
        exact Perm.SameCycle.trans ⟨1, by simp⟩ hsub

theorem orbitCount_firstReturn {α : Type*} [Finite α] (σ : Perm α) (S : Set α)
    (hS : ∀ x : α, ∃ k : ℕ, (σ ^ k) x ∉ S) :
    orbitCount (firstReturn σ S hS) = orbitCount σ := by
  let e : Quotient (SameCycle.setoid (firstReturn σ S hS)) ≃ Quotient (SameCycle.setoid σ) :=
    Equiv.ofBijective
      (Quotient.lift (fun x : {a : α // a ∉ S} ↦ Quotient.mk (SameCycle.setoid σ) x.val)
        fun _ _ h ↦ Quotient.sound ((sameCycle_firstReturn_iff σ S hS _ _).mp h))
      ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun x y h ↦
          Quotient.sound ((sameCycle_firstReturn_iff σ S hS x y).mpr (Quotient.exact h))) hq,
       fun q ↦ Quotient.inductionOn q fun z ↦ by
         obtain ⟨k, hk⟩ := hS z
         refine ⟨⟦⟨(σ ^ k) z, hk⟩⟧, Quotient.sound ?_⟩
         exact Perm.SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast]⟩⟩
  rw [orbitCount_def, orbitCount_def, Nat.card_congr e]

end PermSurgery

/-! ### 2. Base Planar Rotations on $K_3$ and $K_4$ -/

section BaseRotations

private def k3Next (i j : Fin 3) : Fin 3 := -(i + j)

private lemma k3Next_ne_left {i j : Fin 3} (h : i ≠ j) : i ≠ k3Next i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private lemma k3Next_invol {i j : Fin 3} : k3Next i (k3Next i j) = j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit planar rotation system on $K_3$. -/
def PlanarRotation.ofCompleteGraphFin3 : PlanarRotation (⊤ : SimpleGraph (Fin 3)) := by
  let rot : Perm (⊤ : SimpleGraph (Fin 3)).Dart :=
    { toFun := fun d ↦ ⟨(d.fst, k3Next d.fst d.snd), k3Next_ne_left d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, k3Next d.fst d.snd), k3Next_ne_left d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl k3Next_invol)
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl k3Next_invol) }
  have hfst : ∀ d, (rot d).fst = d.fst := fun _ ↦ rfl
  have hsame : ∀ d₁ d₂ : (⊤ : SimpleGraph (Fin 3)).Dart,
      d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro d₁ d₂ h
    by_cases h2 : d₁.snd = d₂.snd
    · have : d₁ = d₂ := Dart.ext _ _ (Prod.ext h h2)
      rw [this]
    · rcases d₁ with ⟨⟨a, b⟩, hab⟩; rcases d₂ with ⟨⟨c, e⟩, hce⟩
      dsimp only at h h2 hab hce ⊢
      subst h
      have hcases : e = k3Next a b := by
        fin_cases a <;> fin_cases b <;> fin_cases e <;>
          first | exact absurd rfl hab | exact absurd rfl hce | exact absurd rfl h2 | decide
      subst hcases
      exact ⟨1, rfl⟩
  refine ⟨rot, hfst, hsame, ?_⟩
  have hrot3 : orbitCount rot = 3 := by
    let rep : Fin 3 → (⊤ : SimpleGraph (Fin 3)).Dart :=
      fun i ↦ ⟨(i, i + 1), by fin_cases i <;> decide⟩
    refine orbitCount_eq_of_rep rot rep (fun i j hij hsc ↦ ?_) (fun d ↦ ⟨d.fst, hsame d _ rfl⟩)
    obtain ⟨k, hk⟩ := hsc
    have hpow : ∀ (m : ℤ) (x : (⊤ : SimpleGraph (Fin 3)).Dart), ((rot ^ m) x).fst = x.fst := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ m ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih (rot x)]; rfl
      | pred m ih => intro x; rw [zpow_sub_one, Perm.mul_apply, ih (rot⁻¹ x)]; rfl
    have h1 := congrArg (fun x : (⊤ : SimpleGraph (Fin 3)).Dart ↦ x.fst) hk
    rw [hpow] at h1
    exact hij h1
  have hcard6 : Nat.card (⊤ : SimpleGraph (Fin 3)).Dart = 6 := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Fintype.card (⊤ : SimpleGraph (Fin 3)).Dart =
        Fintype.card {p : Fin 3 × Fin 3 // p.1 ≠ p.2} :=
      Fintype.card_congr
        { toFun := fun d ↦ ⟨d.toProd, d.adj⟩
          invFun := fun p ↦ ⟨p.val, p.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1]; decide
  have hrev3 : orbitCount (dartRev (⊤ : SimpleGraph (Fin 3))) = 3 := by
    have hpm := (dartRev_isPerfectMatching (⊤ : SimpleGraph (Fin 3))).two_mul_orbitCount
    omega
  have hface2 : orbitCount (dartRev (⊤ : SimpleGraph (Fin 3)) * rot) = 2 := by
    set φ : Perm (⊤ : SimpleGraph (Fin 3)).Dart := dartRev (⊤ : SimpleGraph (Fin 3)) * rot
    let rep : Fin 2 → (⊤ : SimpleGraph (Fin 3)).Dart := fun
      | 0 => ⟨(0, 1), by decide⟩
      | 1 => ⟨(1, 0), by decide⟩
    have hstep0 : φ ⟨(0, 1), by decide⟩ = ⟨(2, 0), by decide⟩ := by
      apply Dart.ext; apply Prod.ext <;>
        (simp only [φ, rot, Perm.mul_apply, dartRev_apply, k3Next, Equiv.coe_fn_mk, Dart.symm]
         decide)
    have hstep1 : φ ⟨(2, 0), by decide⟩ = ⟨(1, 2), by decide⟩ := by
      apply Dart.ext; apply Prod.ext <;>
        (simp only [φ, rot, Perm.mul_apply, dartRev_apply, k3Next, Equiv.coe_fn_mk, Dart.symm]
         decide)
    have hstep2 : φ ⟨(1, 2), by decide⟩ = ⟨(0, 1), by decide⟩ := by
      apply Dart.ext; apply Prod.ext <;>
        (simp only [φ, rot, Perm.mul_apply, dartRev_apply, k3Next, Equiv.coe_fn_mk, Dart.symm]
         decide)
    have hcyc0 : ∀ d : (⊤ : SimpleGraph (Fin 3)).Dart,
        φ.SameCycle (rep 0) d → d = ⟨(0, 1), by decide⟩ ∨ d = ⟨(2, 0), by decide⟩ ∨
          d = ⟨(1, 2), by decide⟩ := by
      rintro d ⟨k, rfl⟩
      have hinv : ∀ z : (⊤ : SimpleGraph (Fin 3)).Dart,
          (z = ⟨(0, 1), by decide⟩ ∨ z = ⟨(2, 0), by decide⟩ ∨ z = ⟨(1, 2), by decide⟩) →
          (φ⁻¹ z = ⟨(0, 1), by decide⟩ ∨ φ⁻¹ z = ⟨(2, 0), by decide⟩ ∨
            φ⁻¹ z = ⟨(1, 2), by decide⟩) := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · right; right; exact φ.injective (by rw [Perm.inv_def, φ.apply_symm_apply, hstep2])
        · left; exact φ.injective (by rw [Perm.inv_def, φ.apply_symm_apply, hstep0])
        · right; left; exact φ.injective (by rw [Perm.inv_def, φ.apply_symm_apply, hstep1])
      have hmem : ∀ (m : ℤ) (z : (⊤ : SimpleGraph (Fin 3)).Dart),
          (z = ⟨(0, 1), by decide⟩ ∨ z = ⟨(2, 0), by decide⟩ ∨ z = ⟨(1, 2), by decide⟩) →
          ((φ ^ m) z = ⟨(0, 1), by decide⟩ ∨ (φ ^ m) z = ⟨(2, 0), by decide⟩ ∨
            (φ ^ m) z = ⟨(1, 2), by decide⟩) := by
        intro m
        induction m using Int.induction_on with
        | zero => intro z hz; simpa using hz
        | succ m ih =>
          intro z hz
          rw [zpow_add_one, Perm.mul_apply (φ ^ (m : ℤ)) φ]
          refine ih (φ z) ?_
          rcases hz with rfl | rfl | rfl
          · exact Or.inr (Or.inl hstep0)
          · exact Or.inr (Or.inr hstep1)
          · exact Or.inl hstep2
        | pred m ih =>
          intro z hz
          rw [zpow_sub_one, Perm.mul_apply (φ ^ (-(m : ℤ))) φ⁻¹]
          exact ih (φ⁻¹ z) (hinv z hz)
      exact hmem k (rep 0) (Or.inl rfl)
    refine orbitCount_eq_of_rep φ rep (fun i j hij hsc ↦ ?_) (fun d ↦ ?_)
    · have h01 : φ.SameCycle (rep 0) (rep 1) := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hsc
        · exact hsc.symm
        · exact (hij rfl).elim
      rcases hcyc0 (rep 1) h01 with h | h | h <;>
        exact absurd (congrArg (fun x : (⊤ : SimpleGraph (Fin 3)).Dart ↦ x.toProd) h) (by decide)
    · rcases d with ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;>
        first
          | exact (hab rfl).elim
          | exact ⟨0, Perm.SameCycle.refl φ _⟩
          | exact ⟨1, Perm.SameCycle.refl φ _⟩
          | (refine ⟨0, ⟨1, ?_⟩⟩; rw [zpow_one]; apply Dart.ext; apply Prod.ext <;>
              (simp only [φ, rot, dartRev_apply, k3Next, rep, Perm.mul_apply,
                Equiv.coe_fn_mk, Dart.symm]; decide))
          | (refine ⟨1, ⟨1, ?_⟩⟩; rw [zpow_one]; apply Dart.ext; apply Prod.ext <;>
              (simp only [φ, rot, dartRev_apply, k3Next, rep, Perm.mul_apply,
                Equiv.coe_fn_mk, Dart.symm]; decide))
          | (refine ⟨0, ⟨2, ?_⟩⟩; rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add_one, zpow_one,
              Perm.mul_apply]; apply Dart.ext; apply Prod.ext <;>
              (simp only [φ, rot, dartRev_apply, k3Next, rep, Perm.mul_apply,
                Equiv.coe_fn_mk, Dart.symm]; decide))
          | (refine ⟨1, ⟨2, ?_⟩⟩; rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add_one, zpow_one,
              Perm.mul_apply]; apply Dart.ext; apply Prod.ext <;>
              (simp only [φ, rot, dartRev_apply, k3Next, rep, Perm.mul_apply,
                Equiv.coe_fn_mk, Dart.symm]; decide))
  omega

private def k4Next : Fin 4 → Fin 4 → Fin 4
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | i, _ => i

private def k4Prev : Fin 4 → Fin 4 → Fin 4
  | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3
  | 1, 3 => 0 | 1, 2 => 3 | 1, 0 => 2
  | 2, 1 => 0 | 2, 3 => 1 | 2, 0 => 3
  | 3, 2 => 0 | 3, 1 => 2 | 3, 0 => 1
  | i, _ => i

private lemma k4Next_ne {i j : Fin 4} (h : i ≠ j) : i ≠ k4Next i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private lemma k4Prev_ne {i j : Fin 4} (h : i ≠ j) : i ≠ k4Prev i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private lemma k4Prev_k4Next {i j : Fin 4} (h : i ≠ j) : k4Prev i (k4Next i j) = j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private lemma k4Next_k4Prev {i j : Fin 4} (h : i ≠ j) : k4Next i (k4Prev i j) = j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- Explicit planar rotation system on $K_4$. -/
def PlanarRotation.ofCompleteGraphFin4 : PlanarRotation (⊤ : SimpleGraph (Fin 4)) := by
  let rot : Perm (⊤ : SimpleGraph (Fin 4)).Dart :=
    { toFun := fun d ↦ ⟨(d.fst, k4Next d.fst d.snd), k4Next_ne d.adj⟩
      invFun := fun d ↦ ⟨(d.fst, k4Prev d.fst d.snd), k4Prev_ne d.adj⟩
      left_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (k4Prev_k4Next d.adj))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl (k4Next_k4Prev d.adj)) }
  have hfst : ∀ d, (rot d).fst = d.fst := fun _ ↦ rfl
  have hsame : ∀ d₁ d₂ : (⊤ : SimpleGraph (Fin 4)).Dart,
      d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, e⟩, hce⟩ h
    dsimp only at h hab hce
    subst h
    have hcases : e = b ∨ e = k4Next a b ∨ e = k4Next a (k4Next a b) := by
      fin_cases a <;> fin_cases b <;> fin_cases e <;>
        first | exact absurd rfl hab | exact absurd rfl hce | decide
    rcases hcases with rfl | rfl | rfl
    · exact Perm.SameCycle.refl rot _
    · exact ⟨1, rfl⟩
    · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add_one, zpow_one]; rfl⟩
  refine ⟨rot, hfst, hsame, ?_⟩
  have hrot4 : orbitCount rot = 4 := by
    let rep : Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart :=
      fun i ↦ ⟨(i, i + 1), by fin_cases i <;> decide⟩
    refine orbitCount_eq_of_rep rot rep (fun i j hij hsc ↦ ?_) (fun d ↦ ⟨d.fst, hsame d _ rfl⟩)
    obtain ⟨k, hk⟩ := hsc
    have hpow : ∀ (m : ℤ) (x : (⊤ : SimpleGraph (Fin 4)).Dart), ((rot ^ m) x).fst = x.fst := by
      intro m
      induction m using Int.induction_on with
      | zero => intro x; simp
      | succ m ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih (rot x)]; rfl
      | pred m ih => intro x; rw [zpow_sub_one, Perm.mul_apply, ih (rot⁻¹ x)]; rfl
    have h1 := congrArg (fun x : (⊤ : SimpleGraph (Fin 4)).Dart ↦ x.fst) hk
    rw [hpow] at h1
    exact hij h1
  have hcard12 : Nat.card (⊤ : SimpleGraph (Fin 4)).Dart = 12 := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Fintype.card (⊤ : SimpleGraph (Fin 4)).Dart =
        Fintype.card {p : Fin 4 × Fin 4 // p.1 ≠ p.2} :=
      Fintype.card_congr
        { toFun := fun d ↦ ⟨d.toProd, d.adj⟩
          invFun := fun p ↦ ⟨p.val, p.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1]; decide
  have hrev6 : orbitCount (dartRev (⊤ : SimpleGraph (Fin 4))) = 6 := by
    have hpm := (dartRev_isPerfectMatching (⊤ : SimpleGraph (Fin 4))).two_mul_orbitCount
    omega
  have hface4 : orbitCount (dartRev (⊤ : SimpleGraph (Fin 4)) * rot) = 4 := by
    set φ : Perm (⊤ : SimpleGraph (Fin 4)).Dart := dartRev (⊤ : SimpleGraph (Fin 4)) * rot
    -- Each face avoids a unique vertex of `Fin 4`, which is invariant under `φ`.
    let faceId : (⊤ : SimpleGraph (Fin 4)).Dart → Fin 4 := fun d ↦
      2 - (d.fst + d.snd + k4Next d.fst d.snd)
    have hfaceId_step : ∀ d : (⊤ : SimpleGraph (Fin 4)).Dart, faceId (φ d) = faceId d := by
      rintro ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;>
        first
          | exact (hab rfl).elim
          | (simp only [φ, rot, dartRev_apply, k4Next, faceId, Perm.mul_apply,
              Equiv.coe_fn_mk, Dart.symm]; decide)
    have hfaceId_pow : ∀ (m : ℤ) (d : (⊤ : SimpleGraph (Fin 4)).Dart),
        faceId ((φ ^ m) d) = faceId d := by
      intro m
      induction m using Int.induction_on with
      | zero => intro d; simp
      | succ m ih => intro d; rw [zpow_add_one, Perm.mul_apply (φ ^ (m : ℤ)) φ, ih, hfaceId_step]
      | pred m ih =>
        intro d
        rw [zpow_sub_one, Perm.mul_apply (φ ^ (-(m : ℤ))) φ⁻¹, ih]
        have h := hfaceId_step (φ⁻¹ d)
        rw [Perm.inv_def, φ.apply_symm_apply] at h
        exact h.symm
    let rep : Fin 4 → (⊤ : SimpleGraph (Fin 4)).Dart := fun
      | 0 => ⟨(1, 3), by decide⟩
      | 1 => ⟨(0, 2), by decide⟩
      | 2 => ⟨(0, 3), by decide⟩
      | 3 => ⟨(0, 1), by decide⟩
    have hrep_id : ∀ i : Fin 4, faceId (rep i) = i := by intro i; fin_cases i <;> decide
    refine orbitCount_eq_of_rep φ rep (fun i j hij ⟨k, hk⟩ ↦ ?_) (fun d ↦ ?_)
    · have h := congrArg faceId hk
      rw [hfaceId_pow, hrep_id, hrep_id] at h
      exact hij h
    · refine ⟨faceId d, ?_⟩
      rcases d with ⟨⟨a, b⟩, hab⟩
      have hreach : ∃ m : ℕ, (φ ^ m) ⟨(a, b), hab⟩ = rep (faceId ⟨(a, b), hab⟩) := by
        fin_cases a <;> fin_cases b <;>
          first
            | exact (hab rfl).elim
            | (refine ⟨0, ?_⟩; rw [pow_zero]; apply Dart.ext; apply Prod.ext <;>
                (simp only [faceId, k4Next, rep, Perm.coe_one, id_eq]; decide))
            | (refine ⟨1, ?_⟩; rw [pow_one]; apply Dart.ext; apply Prod.ext <;>
                (simp only [φ, rot, dartRev_apply, k4Next, faceId, rep, Perm.mul_apply,
                  Equiv.coe_fn_mk, Dart.symm]; decide))
            | (refine ⟨2, ?_⟩; rw [pow_two, Perm.mul_apply]; apply Dart.ext; apply Prod.ext <;>
                (simp only [φ, rot, dartRev_apply, k4Next, faceId, rep, Perm.mul_apply,
                  Equiv.coe_fn_mk, Dart.symm]; decide))
      rcases hreach with ⟨m, hm⟩
      exact ⟨(m : ℤ), by rw [zpow_natCast]; exact hm⟩
  omega

end BaseRotations

/-! ### 3. Edge Deletion and Chord Addition -/

section EdgeOperations

/-- In a `2`-vertex-connected graph, every vertex has degree at least `2`, so `P.rot` has no fixed
points and no dart shares a face cycle with its reversal. -/
theorem PlanarRotation.not_sameCycle_symm_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    ¬ P.facePerm.SameCycle d d.symm ∧ P.rot d ≠ d := by
  cases nonempty_fintype V
  classical
  have hcard3 : 3 ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using h2.add_one_le_natCard
  have hrot_ne : P.rot d ≠ d := by
    intro hfix
    have hinv : P.rot⁻¹ d = d :=
      P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hfix])
    have hpow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Perm.mul_apply, hfix, ih]
      | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinv, ih]
    -- Every neighbor of `d.fst` equals `d.snd`, so deleting `d.snd` isolates `d.fst`.
    have huniq : ∀ w : V, G.Adj d.fst w → w = d.snd := fun w hw ↦ by
      obtain ⟨k, hk⟩ := P.sameCycle_of_fst_eq d ⟨(d.fst, w), hw⟩ rfl
      rw [hpow k] at hk
      exact (congrArg (fun x : G.Dart ↦ x.snd) hk).symm
    have hex : ∃ z : V, z ≠ d.fst ∧ z ≠ d.snd := by
      have hcard_pair : ({d.fst, d.snd} : Finset V).card ≤ 2 := Finset.card_le_two
      have hlt : ({d.fst, d.snd} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ⟨z, hz.1, hz.2⟩
    obtain ⟨z, hzf, hzs⟩ := hex
    have hpre : (G.induce ({d.snd}ᶜ : Set V)).Preconnected :=
      (isVertexConnected_iff.mp h2).2 (by simp)
    obtain ⟨p⟩ := hpre ⟨d.fst, d.adj.ne⟩ ⟨z, hzs⟩
    cases p with
    | nil => exact hzf rfl
    | @cons _ b _ hab _ => exact b.property (Set.mem_singleton_iff.mpr (huniq b.val hab))
  refine ⟨fun hsc ↦ ?_, hrot_ne⟩
  set y : G.Dart := P.facePerm⁻¹ d.symm
  have hfy : P.facePerm y = d.symm := by
    change P.facePerm (P.facePerm⁻¹ d.symm) = d.symm
    rw [Perm.inv_def, P.facePerm.apply_symm_apply]
  have hroty : P.rot y = d := by
    have := congrArg Dart.symm hfy; simpa using this
  have hfst : y.fst = d.fst := by rw [← P.fst_rot y, hroty]
  have hscy : P.facePerm.SameCycle d y := hsc.trans (Perm.SameCycle.symm ⟨1, by simpa using hfy⟩)
  by_cases hyd : y = d
  · rw [hyd] at hroty; exact hrot_ne hroty
  · exact P.fst_ne_of_sameCycle_facePerm h2 (Ne.symm hyd) hscy hfst.symm

/-- Deleting an edge `s(d₀.fst, d₀.snd)` that separates two distinct faces and has endpoints of
degree at least `2` preserves `PlanarRotation`. -/
noncomputable def PlanarRotation.deleteEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (d₀ : G.Dart)
    (hdiff : ¬ P.facePerm.SameCycle d₀ d₀.symm)
    (hdeg₁ : P.rot d₀ ≠ d₀) (hdeg₂ : P.rot d₀.symm ≠ d₀.symm) :
    PlanarRotation (G.deleteEdges {s(d₀.fst, d₀.snd)}) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  set G' : SimpleGraph V := G.deleteEdges {s(d₀.fst, d₀.snd)}
  set S : Set G.Dart := {d₀, d₀.symm}
  have hmemS : ∀ d : G.Dart, d ∈ S ↔ d = d₀ ∨ d = d₀.symm := fun _ ↦ Iff.rfl
  let eDart : G'.Dart ≃ {d : G.Dart // d ∉ S} :=
    { toFun := fun d ↦
        ⟨⟨d.toProd, (deleteEdges_adj.mp d.adj).1⟩, fun h ↦ by
          have hnot : s(d.fst, d.snd) ∉ ({s(d₀.fst, d₀.snd)} : Set (Sym2 V)) :=
            (deleteEdges_adj.mp d.adj).2
          rcases h with h | h
          · have h2 : d.fst = d₀.fst ∧ d.snd = d₀.snd :=
              Prod.mk.inj (congrArg (fun x : G.Dart ↦ x.toProd) h)
            exact hnot (Set.mem_singleton_iff.mpr (by rw [h2.1, h2.2]))
          · have h2 : d.fst = d₀.snd ∧ d.snd = d₀.fst :=
              Prod.mk.inj (congrArg (fun x : G.Dart ↦ x.toProd) h)
            exact hnot (Set.mem_singleton_iff.mpr (by rw [h2.1, h2.2, Sym2.eq_swap]))⟩
      invFun := fun d ↦
        ⟨d.val.toProd, deleteEdges_adj.mpr ⟨d.val.adj, fun hmem ↦ d.property (by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
          · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2)))⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hS_rot : ∀ x : G.Dart, ∃ k : ℕ, (P.rot ^ k) x ∉ S := fun x ↦ by
    by_cases hx : x ∉ S
    · exact ⟨0, by simpa using hx⟩
    · rw [not_not] at hx
      refine ⟨1, ?_⟩
      rw [pow_one]
      rcases hx with hx | hx
      · rw [hx]
        rintro (h | h)
        · exact hdeg₁ h
        · exact d₀.adj.ne ((P.fst_rot d₀).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
      · rw [hx]
        rintro (h | h)
        · exact d₀.adj.ne.symm
            ((P.fst_rot d₀.symm).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
        · exact hdeg₂ h
  let ρ_sub : Perm {d : G.Dart // d ∉ S} := firstReturn P.rot S hS_rot
  let ρ' : Perm G'.Dart := eDart.symm.permCongr ρ_sub
  set τ : Perm G.Dart := P.facePerm * Equiv.swap d₀ d₀.symm
  have hf_notS : P.facePerm d₀ ∉ S ∧ P.facePerm d₀.symm ∉ S := by
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · have := congrArg (fun z : G.Dart ↦ z.snd) h
        rw [P.facePerm_snd] at this
        exact d₀.adj.ne this
      · exact hdiff ⟨1, by simpa using h⟩
    · rintro (h | h)
      · exact hdiff (Perm.SameCycle.symm ⟨1, by simpa using h⟩)
      · have := congrArg (fun z : G.Dart ↦ z.snd) h
        rw [P.facePerm_snd] at this
        exact d₀.adj.ne this.symm
  have hS_τ : ∀ x : G.Dart, ∃ k : ℕ, (τ ^ k) x ∉ S := fun x ↦ by
    by_cases hx : x ∉ S
    · exact ⟨0, by simpa using hx⟩
    · rw [not_not] at hx
      refine ⟨1, ?_⟩
      rw [pow_one]
      rcases hx with hx | hx
      · rw [hx]; simpa [τ] using hf_notS.2
      · rw [hx]; simpa [τ] using hf_notS.1
  have hrot_fst : ∀ d : G'.Dart, (ρ' d).fst = d.fst := fun d ↦ by
    change ((ρ_sub (eDart d)).val).fst = d.fst
    change ((P.rot ^ firstReturnStep P.rot S hS_rot (eDart d).val) (eDart d).val).fst = d.fst
    have hz : ((P.rot ^ (firstReturnStep P.rot S hS_rot (eDart d).val : ℤ)) (eDart d).val).fst =
        (eDart d).val.fst := P.fst_rot_zpow _ _
    rw [zpow_natCast] at hz
    exact hz
  have hrot_sc : ∀ d₁ d₂ : G'.Dart, d₁.fst = d₂.fst → ρ'.SameCycle d₁ d₂ := fun d₁ d₂ h ↦ by
    have h1 : d₁ = eDart.symm (eDart d₁) := (eDart.symm_apply_apply d₁).symm
    have h2 : d₂ = eDart.symm (eDart d₂) := (eDart.symm_apply_apply d₂).symm
    rw [h1, h2]
    exact (sameCycle_permCongr ρ_sub eDart.symm).mpr
      ((sameCycle_firstReturn_iff P.rot S hS_rot (eDart d₁) (eDart d₂)).mpr
        (P.sameCycle_of_fst_eq (eDart d₁).val (eDart d₂).val h))
  refine ⟨ρ', hrot_fst, hrot_sc, ?_⟩
  have hface_eq : dartRev G' * ρ' = eDart.symm.permCongr (firstReturn τ S hS_τ) := by
    apply Equiv.ext
    intro d
    apply eDart.injective
    apply Subtype.ext
    set x : {z : G.Dart // z ∉ S} := eDart d
    have hLHS : (eDart ((dartRev G' * ρ') d)).val = (ρ_sub x).val.symm := rfl
    have hRHS : (eDart ((eDart.symm.permCongr (firstReturn τ S hS_τ)) d)).val =
        (firstReturn τ S hS_τ x).val := by
      simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rfl
    rw [hLHS, hRHS]
    by_cases h1 : P.rot x.val = d₀
    · have hrot2 : P.rot (P.rot x.val) ∉ S := by
        rw [h1]
        rintro (h | h)
        · exact hdeg₁ h
        · exact d₀.adj.ne ((P.fst_rot d₀).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
      have hρx : (ρ_sub x).val = P.rot d₀ := by
        rw [firstReturn_apply_of_mem_notMem P.rot S hS_rot x (h1 ▸ Or.inl rfl) hrot2, h1]
      have hfx : P.facePerm x.val = d₀.symm := by change (P.rot x.val).symm = d₀.symm; rw [h1]
      have hτx : τ x.val = d₀.symm := by
        change P.facePerm (Equiv.swap d₀ d₀.symm x.val) = d₀.symm
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ x.property (Or.inl h)) (fun h ↦ x.property
            (Or.inr h)), hfx]
      have hτ2 : τ (τ x.val) = P.facePerm d₀ := by rw [hτx]; simp [τ]
      rw [hρx, firstReturn_apply_of_mem_notMem τ S hS_τ x (hτx ▸ Or.inr rfl)
        (hτ2 ▸ hf_notS.1), hτ2]
      rfl
    · by_cases h2 : P.rot x.val = d₀.symm
      · have hrot2 : P.rot (P.rot x.val) ∉ S := by
          rw [h2]
          rintro (h | h)
          · exact d₀.adj.ne.symm
              ((P.fst_rot d₀.symm).symm.trans (congrArg (fun z : G.Dart ↦ z.fst) h))
          · exact hdeg₂ h
        have hρx : (ρ_sub x).val = P.rot d₀.symm := by
          rw [firstReturn_apply_of_mem_notMem P.rot S hS_rot x (h2 ▸ Or.inr rfl) hrot2, h2]
        have hfx : P.facePerm x.val = d₀ := by change (P.rot x.val).symm = d₀; rw [h2]; rfl
        have hτx : τ x.val = d₀ := by
          change P.facePerm (Equiv.swap d₀ d₀.symm x.val) = d₀
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ x.property (Or.inl h)) (fun h ↦ x.property
              (Or.inr h)), hfx]
        have hτ2 : τ (τ x.val) = P.facePerm d₀.symm := by rw [hτx]; simp [τ]
        rw [hρx, firstReturn_apply_of_mem_notMem τ S hS_τ x (hτx ▸ Or.inl rfl)
          (hτ2 ▸ hf_notS.2), hτ2]
        rfl
      · have hnotS : P.rot x.val ∉ S := fun h ↦ h.elim h1 h2
        have hρx : (ρ_sub x).val = P.rot x.val := firstReturn_apply_of_notMem P.rot S hS_rot x hnotS
        have hτx : τ x.val = P.facePerm x.val := by
          change P.facePerm (Equiv.swap d₀ d₀.symm x.val) = P.facePerm x.val
          rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ x.property (Or.inl h)) (fun h ↦ x.property
              (Or.inr h))]
        have hfnotS : P.facePerm x.val ∉ S := by
          rintro (h | h)
          · exact h2 (by have := congrArg Dart.symm h; simpa using this)
          · exact h1 (by have := congrArg Dart.symm h; simpa using this)
        rw [hρx, firstReturn_apply_of_notMem τ S hS_τ x (hτx ▸ hfnotS), hτx]
        rfl
  have horb_rot : orbitCount ρ' = orbitCount P.rot := by
    rw [Equiv.orbitCount_permCongr, orbitCount_firstReturn]
  have horb_face : orbitCount (dartRev G' * ρ') + 1 = orbitCount P.facePerm := by
    rw [hface_eq, Equiv.orbitCount_permCongr, orbitCount_firstReturn]
    rw [show orbitCount τ = orbitCount (Equiv.swap d₀ d₀.symm * P.facePerm) from
      orbitCount_mul_comm P.facePerm (Equiv.swap d₀ d₀.symm)]
    exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hdiff
  have hcard : Nat.card G'.Dart + 2 = Nat.card G.Dart := by
    rw [Nat.card_congr eDart, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hS_fin : Fintype.card {d : G.Dart // d ∉ S} + Fintype.card {d : G.Dart // d ∈ S} =
        Fintype.card G.Dart := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S))
    have hS2 : Fintype.card {d : G.Dart // d ∈ S} = 2 := by
      have he : Bool ≃ {d : G.Dart // d ∈ S} :=
        { toFun := fun b ↦ if b then ⟨d₀, Or.inl rfl⟩ else ⟨d₀.symm, Or.inr rfl⟩
          invFun := fun z ↦ decide (z.val = d₀)
          left_inv := fun b ↦ by cases b <;> simp [d₀.symm_ne]
          right_inv := fun z ↦ by
            rcases z.property with h | h
            · apply Subtype.ext; simp [h]
            · rw [Set.mem_singleton_iff] at h
              apply Subtype.ext; simp [h, d₀.symm_ne] }
      rw [← Fintype.card_congr he, Fintype.card_bool]
    omega
  have hpm1 := (dartRev_isPerfectMatching G).two_mul_orbitCount
  have hpm2 := (dartRev_isPerfectMatching G').two_mul_orbitCount
  have heu := P.euler_eq_two
  change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
    (Nat.card G.Dart : ℤ) + 2 at heu
  omega

private noncomputable def addFaceChordEquiv {V : Type*} {G : SimpleGraph V} {a b : G.Dart}
    (hab_fst : a.fst ≠ b.fst) (hnadj : ¬ G.Adj a.fst b.fst) :
    G.Dart ⊕ Bool ≃ (G ⊔ SimpleGraph.fromEdgeSet {s(a.fst, b.fst)}).Dart where
  toFun
    | Sum.inl d => ⟨d.toProd, Or.inl d.adj⟩
    | Sum.inr false => ⟨(a.fst, b.fst), Or.inr ⟨Set.mem_singleton _, hab_fst⟩⟩
    | Sum.inr true => ⟨(b.fst, a.fst), Or.inr ⟨by rw [Sym2.eq_swap]; rfl, hab_fst.symm⟩⟩
  invFun d :=
    @dite _ (G.Adj d.fst d.snd) (Classical.propDecidable _)
      (fun h ↦ Sum.inl ⟨d.toProd, h⟩)
      (fun _ ↦ @ite _ (d.fst = a.fst) (Classical.propDecidable _)
        (Sum.inr false) (Sum.inr true))
  left_inv z := by
    rcases z with d | (_ | _)
    · dsimp only; rw [dite_eq_left_of_eq_true (eq_true d.adj)]
    · dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnadj), ite_eq_left rfl]
    · dsimp only
      rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hnadj h.symm), ite_eq_right hab_fst.symm]
  right_inv d := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · rcases d.adj with h | h
      · exact (h1 h).elim
      · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
        rcases h.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Dart.ext _ _ (Prod.ext ha.symm hb.symm)
        · exact (hab_fst (h2.symm.trans ha)).elim
    · rcases d.adj with h | h
      · exact (h1 h).elim
      · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
        rcases h.1 with ⟨ha, _⟩ | ⟨ha, hb⟩
        · exact (h2 ha).elim
        · exact Dart.ext _ _ (Prod.ext ha.symm hb.symm)

/-- Adding a chord between two distinct, non-adjacent vertices `a.fst` and `b.fst` lying on the
same face of `P` yields a `PlanarRotation` on `G ⊔ fromEdgeSet {s(a.fst, b.fst)}`, and preserves
face cycles disjoint from the split face. -/
noncomputable def PlanarRotation.addFaceChord {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) {a b : G.Dart}
    (hab_fst : a.fst ≠ b.fst) (hnadj : ¬ G.Adj a.fst b.fst)
    (hface : P.facePerm.SameCycle a b) :
    PlanarRotation (G ⊔ SimpleGraph.fromEdgeSet {s(a.fst, b.fst)}) :=
  { rot := (addFaceChordEquiv hab_fst hnadj).permCongr
      (@insertTwoAfter _ (Classical.decEq G.Dart) P.rot a b)
    fst_rot := by
      let _ : DecidableEq G.Dart := Classical.decEq G.Dart
      set eDart := addFaceChordEquiv hab_fst hnadj
      have hab_ne : a ≠ b := fun h ↦ hab_fst (congrArg (fun z : G.Dart ↦ z.fst) h)
      intro d
      obtain ⟨z, rfl⟩ := eDart.surjective d
      rw [Equiv.permCongr_apply, eDart.symm_apply_apply]
      rcases z with x | (_ | _)
      · by_cases hxa : x = a
        · subst x; rw [insertTwoAfter_inl_left P.rot hab_ne]; rfl
        · by_cases hxb : x = b
          · subst x; rw [insertTwoAfter_inl_right P.rot]; rfl
          · rw [insertTwoAfter_inl_ne P.rot hxa hxb]; exact P.fst_rot x
      · rw [insertTwoAfter_inr_false]; exact P.fst_rot a
      · rw [insertTwoAfter_inr_true P.rot hab_ne]; exact P.fst_rot b
    sameCycle_of_fst_eq := by
      let _ : DecidableEq G.Dart := Classical.decEq G.Dart
      set eDart := addFaceChordEquiv hab_fst hnadj
      intro d₁ d₂ h
      obtain ⟨z₁, rfl⟩ := eDart.surjective d₁
      obtain ⟨z₂, rfl⟩ := eDart.surjective d₂
      rw [sameCycle_permCongr]
      have hto : ∀ z : G.Dart ⊕ Bool, ∃ x : G.Dart, x.fst = (eDart z).fst ∧
          (insertTwoAfter P.rot a b).SameCycle z (Sum.inl x) := fun z ↦ by
        rcases z with x | (_ | _)
        · exact ⟨x, rfl, Perm.SameCycle.refl _ _⟩
        · exact ⟨a, rfl, sameCycle_insertTwoAfter_inr_false P.rot a b⟩
        · exact ⟨b, rfl, sameCycle_insertTwoAfter_inr_true P.rot a b⟩
      obtain ⟨x₁, hx₁, hsc₁⟩ := hto z₁
      obtain ⟨x₂, hx₂, hsc₂⟩ := hto z₂
      exact hsc₁.trans (((sameCycle_insertTwoAfter_inl_iff P.rot a b x₁ x₂).mpr
        (P.sameCycle_of_fst_eq x₁ x₂ (hx₁.trans (h.trans hx₂.symm)))).trans hsc₂.symm)
    euler_eq_two := by
      let _ : DecidableEq G.Dart := Classical.decEq G.Dart
      classical
      cases nonempty_fintype V
      set G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(a.fst, b.fst)}
      set eDart := addFaceChordEquiv hab_fst hnadj
      set ρ' : Perm G'.Dart := eDart.permCongr
        (@insertTwoAfter _ (Classical.decEq G.Dart) P.rot a b)
      have hab_ne : a ≠ b := fun h ↦ hab_fst (congrArg (fun z : G.Dart ↦ z.fst) h)
      let flipBool : G.Dart ⊕ Bool ≃ G.Dart ⊕ Bool :=
        Equiv.sumCongr (Equiv.refl G.Dart) (Equiv.swap false true)
      let σf : Perm G.Dart := P.facePerm * Equiv.swap a b
      have hface_eq : dartRev G' * ρ' =
          (flipBool.trans eDart).permCongr
            (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b) := by
        apply Equiv.ext
        intro d
        obtain ⟨z, rfl⟩ := eDart.surjective d
        rw [Perm.mul_apply, Equiv.permCongr_apply, Equiv.permCongr_apply, eDart.symm_apply_apply]
        change (eDart (@insertTwoAfter _ (Classical.decEq G.Dart) P.rot a b z)).symm =
          eDart (flipBool (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b
            (flipBool.symm (eDart.symm (eDart z)))))
        rw [eDart.symm_apply_apply]
        rcases z with x | (_ | _)
        · by_cases hxa : x = a
          · subst x
            rw [@insertTwoAfter_inl_left _ (Classical.decEq G.Dart) P.rot _ _ hab_ne]
            change (eDart (Sum.inr false)).symm =
              eDart (flipBool (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b (Sum.inl a)))
            rw [@insertTwoAfter_inl_left _ (Classical.decEq G.Dart) σf _ _ hab_ne]; rfl
          · by_cases hxb : x = b
            · subst x
              rw [@insertTwoAfter_inl_right _ (Classical.decEq G.Dart) P.rot]
              change (eDart (Sum.inr true)).symm =
                eDart (flipBool (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b (Sum.inl b)))
              rw [@insertTwoAfter_inl_right _ (Classical.decEq G.Dart) σf]; rfl
            · rw [@insertTwoAfter_inl_ne _ (Classical.decEq G.Dart) P.rot _ _ _ hxa hxb]
              change (eDart (Sum.inl (P.rot x))).symm =
                eDart (flipBool (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b (Sum.inl x)))
              rw [@insertTwoAfter_inl_ne _ (Classical.decEq G.Dart) σf _ _ _ hxa hxb]
              have hσx : σf x = P.facePerm x := by
                simp [σf, Equiv.swap_apply_of_ne_of_ne hxa hxb]
              rw [hσx]; rfl
        · rw [@insertTwoAfter_inr_false _ (Classical.decEq G.Dart)]
          change (eDart (Sum.inl (P.rot a))).symm =
            eDart (flipBool (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b (Sum.inr true)))
          rw [@insertTwoAfter_inr_true _ (Classical.decEq G.Dart) σf _ _ hab_ne]
          have hσb : σf b = P.facePerm a := by simp [σf]
          rw [hσb]; rfl
        · rw [@insertTwoAfter_inr_true _ (Classical.decEq G.Dart) P.rot _ _ hab_ne]
          change (eDart (Sum.inl (P.rot b))).symm =
            eDart (flipBool (@insertTwoAfter _ (Classical.decEq G.Dart) σf a b (Sum.inr false)))
          rw [@insertTwoAfter_inr_false _ (Classical.decEq G.Dart) σf]
          have hσa : σf a = P.facePerm b := by simp [σf]
          rw [hσa]; rfl
      have horb_rot : orbitCount ρ' = orbitCount P.rot := by
        rw [Equiv.orbitCount_permCongr, @orbitCount_insertTwoAfter _ _ (Classical.decEq G.Dart)]
      have horb_face : orbitCount (dartRev G' * ρ') = orbitCount P.facePerm + 1 := by
        rw [hface_eq, Equiv.orbitCount_permCongr,
          @orbitCount_insertTwoAfter _ _ (Classical.decEq G.Dart)]
        rw [show orbitCount σf = orbitCount (Equiv.swap a b * P.facePerm) from
          orbitCount_mul_comm P.facePerm (Equiv.swap a b)]
        exact TauCeti.orbitCount_swap_mul_of_sameCycle hab_ne hface
      have hcard : Nat.card G'.Dart = Nat.card G.Dart + 2 := by
        rw [← Nat.card_congr eDart, Nat.card_sum, Nat.card_eq_fintype_card (α := Bool),
          Fintype.card_bool]
      have hpm1 := (dartRev_isPerfectMatching G).two_mul_orbitCount
      have hpm2 := (dartRev_isPerfectMatching G').two_mul_orbitCount
      have heu := P.euler_eq_two
      change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
        (Nat.card G.Dart : ℤ) + 2 at heu
      change (orbitCount ρ' : ℤ) + orbitCount (dartRev G') + orbitCount (dartRev G' * ρ') =
        (Nat.card G'.Dart : ℤ) + 2
      omega }

/-- Adding a chord in one face of `P` preserves `SameCycle` for any two darts lying in a different
face of `P`. -/
theorem PlanarRotation.addFaceChord_sameCycle_of_not_sameCycle {V : Type*} [Finite V]
    {G : SimpleGraph V} (P : PlanarRotation G) {a b c₁ c₂ : G.Dart}
    (hab_fst : a.fst ≠ b.fst) (hnadj : ¬ G.Adj a.fst b.fst)
    (hface : P.facePerm.SameCycle a b)
    (hnot : ¬ P.facePerm.SameCycle a c₁) (hc : P.facePerm.SameCycle c₁ c₂) :
    (P.addFaceChord hab_fst hnadj hface).facePerm.SameCycle
      ⟨c₁.toProd, Or.inl c₁.adj⟩ ⟨c₂.toProd, Or.inl c₂.adj⟩ := by
  classical
  cases nonempty_fintype V
  set P' := P.addFaceChord hab_fst hnadj hface
  have hstep : ∀ x : G.Dart, ¬ P.facePerm.SameCycle a x →
      P'.facePerm ⟨x.toProd, Or.inl x.adj⟩ =
        ⟨(P.facePerm x).toProd, Or.inl (P.facePerm x).adj⟩ := by
    intro x hax
    have hxa : x ≠ a := fun h ↦ hax (h ▸ Perm.SameCycle.refl P.facePerm a)
    have hxb : x ≠ b := fun h ↦ hax (h ▸ hface)
    have hrot_x : P'.rot ⟨x.toProd, Or.inl x.adj⟩ = ⟨(P.rot x).toProd, Or.inl (P.rot x).adj⟩ := by
      change (addFaceChordEquiv hab_fst hnadj).permCongr
        (@insertTwoAfter _ (Classical.decEq G.Dart) P.rot a b)
        (addFaceChordEquiv hab_fst hnadj (Sum.inl x)) =
          addFaceChordEquiv hab_fst hnadj (Sum.inl (P.rot x))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply,
        @insertTwoAfter_inl_ne _ (Classical.decEq G.Dart) P.rot _ _ _ hxa hxb]
    change (P'.rot ⟨x.toProd, Or.inl x.adj⟩).symm = _
    rw [hrot_x]
    rfl
  obtain ⟨k, hk⟩ := Perm.SameCycle.exists_nat_pow_eq hc
  have hpow : ∀ n : ℕ, (P'.facePerm ^ n) ⟨c₁.toProd, Or.inl c₁.adj⟩ =
      ⟨((P.facePerm ^ n) c₁).toProd, Or.inl ((P.facePerm ^ n) c₁).adj⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      have hnotn : ¬ P.facePerm.SameCycle a ((P.facePerm ^ n) c₁) := fun h ↦
        hnot (h.trans (Perm.SameCycle.symm ⟨(n : ℤ), by rw [zpow_natCast]⟩))
      exact hstep ((P.facePerm ^ n) c₁) hnotn
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, hpow k]
  apply Dart.ext
  exact congrArg (fun z : G.Dart ↦ z.toProd) hk

end EdgeOperations

/-! ### 4. Star Insertion into a Simple 4-Face -/

section StarFourFace

/-- Graph obtained from `G` on `V` by adjoining a new vertex `none : Option V` connected to all
vertices in `S`. -/
@[expose] def addStarVertex {V : Type*} (G : SimpleGraph V) (S : Set V) :
    SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => G.Adj u v
    | none, some v => v ∈ S
    | some u, none => u ∈ S
    | none, none => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a ↦ by
    cases a
    · exact id
    · exact G.loopless.irrefl _⟩

private lemma orbitCount_fin4_pred :
    orbitCount ({ toFun := fun i : Fin 4 ↦ i - 1
                  invFun := fun i : Fin 4 ↦ i + 1
                  left_inv := fun i ↦ by fin_cases i <;> decide
                  right_inv := fun i ↦ by fin_cases i <;> decide } : Perm (Fin 4)) = 1 := by
  let σ : Perm (Fin 4) :=
    { toFun := fun i ↦ i - 1
      invFun := fun i ↦ i + 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  refine orbitCount_eq_one_of_forall_sameCycle (σ := σ) fun i j ↦ ?_
  have hreach : ∀ a : Fin 4, σ.SameCycle 0 a := by
    intro a
    fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  exact (hreach i).symm.trans (hreach j)

private lemma orbitCount_fin3_succ :
    orbitCount ({ toFun := fun i : Fin 3 ↦ i + 1
                  invFun := fun i : Fin 3 ↦ i - 1
                  left_inv := fun i ↦ by fin_cases i <;> decide
                  right_inv := fun i ↦ by fin_cases i <;> decide } : Perm (Fin 3)) = 1 := by
  let σ : Perm (Fin 3) :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  refine orbitCount_eq_one_of_forall_sameCycle (σ := σ) fun i j ↦ ?_
  have hreach : ∀ a : Fin 3, σ.SameCycle 0 a := by
    intro a
    fin_cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  exact (hreach i).symm.trans (hreach j)

/-- Inserting a new star vertex `none` inside a simple `4`-face `(d₀, φ d₀, φ² d₀, φ³ d₀)` of `P`
(whose four vertices are pairwise distinct) produces a `PlanarRotation` on `addStarVertex`. -/
noncomputable def PlanarRotation.insertStarFourFace {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (d₀ : G.Dart)
    (hlen : Function.minimalPeriod P.facePerm d₀ = 4)
    (hinj : Pairwise fun i j : Fin 4 ↦
      ((P.facePerm ^ i.val) d₀).fst ≠ ((P.facePerm ^ j.val) d₀).fst) :
    PlanarRotation (addStarVertex G (Set.range fun i : Fin 4 ↦ ((P.facePerm ^ i.val) d₀).fst)) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let f : Fin 4 → G.Dart := fun i ↦ (P.facePerm ^ i.val) d₀
  let v : Fin 4 → V := fun i ↦ (f i).fst
  set G' : SimpleGraph (Option V) := addStarVertex G (Set.range v)
  have hf_step : ∀ i : Fin 4, P.facePerm (f i) = f (i + 1) := by
    intro i
    have hfix4 : (P.facePerm ^ 4) d₀ = d₀ := by
      simpa only [hlen, Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := P.facePerm) (x := d₀)
    fin_cases i
    · change P.facePerm d₀ = (P.facePerm ^ 1) d₀; simp
    · change P.facePerm ((P.facePerm ^ 1) d₀) = (P.facePerm ^ 2) d₀
      rw [← Perm.mul_apply, ← pow_succ']
    · change P.facePerm ((P.facePerm ^ 2) d₀) = (P.facePerm ^ 3) d₀
      rw [← Perm.mul_apply, ← pow_succ']
    · change P.facePerm ((P.facePerm ^ 3) d₀) = d₀
      rw [← Perm.mul_apply, ← pow_succ', hfix4]
  have hv_inj : Function.Injective v := fun i j hij ↦ by
    by_contra hne; exact hinj hne hij
  have hf_inj : Function.Injective f := fun i j hij ↦ hv_inj (congrArg (fun d : G.Dart ↦ d.fst) hij)
  let eDart : (G.Dart ⊕ Fin 4) ⊕ Fin 4 ≃ G'.Dart :=
    { toFun := fun
        | Sum.inl (Sum.inl d) => ⟨(some d.fst, some d.snd), d.adj⟩
        | Sum.inl (Sum.inr i) => ⟨(some (v i), none), ⟨i, rfl⟩⟩
        | Sum.inr i => ⟨(none, some (v i)), ⟨i, rfl⟩⟩
      invFun := fun d ↦
        match h1 : d.fst, h2 : d.snd with
        | some a, some b =>
            Sum.inl (Sum.inl ⟨(a, b), by have := d.adj; rw [h1, h2] at this; exact this⟩)
        | some a, none =>
            have ha : a ∈ Set.range v := by have := d.adj; rw [h1, h2] at this; exact this
            Sum.inl (Sum.inr ha.choose)
        | none, some b =>
            have hb : b ∈ Set.range v := by have := d.adj; rw [h1, h2] at this; exact this
            Sum.inr hb.choose
        | none, none => False.elim (by have := d.adj; rw [h1, h2] at this; exact this)
      left_inv := fun z ↦ by
        rcases z with (d | i) | i
        · rfl
        · dsimp only
          congr 2
          exact hv_inj (Exists.choose_spec (⟨i, rfl⟩ : v i ∈ Set.range v))
        · dsimp only
          congr 1
          exact hv_inj (Exists.choose_spec (⟨i, rfl⟩ : v i ∈ Set.range v))
      right_inv := fun d ↦ by
        rcases d with ⟨⟨a, b⟩, hab⟩
        cases a with
        | none =>
          cases b with
          | none => exact hab.elim
          | some w =>
            apply Dart.ext; apply Prod.ext
            · rfl
            · exact congrArg some (Exists.choose_spec (hab : w ∈ Set.range v))
        | some u =>
          cases b with
          | none =>
            apply Dart.ext; apply Prod.ext
            · exact congrArg some (Exists.choose_spec (hab : u ∈ Set.range v))
            · rfl
          | some w => rfl }
  -- Build the rotation on `G.Dart ⊕ Fin 4` by four iterated `insertAfter`s at `f 0, f 1, f 2, f 3`.
  let e4 : Option (Option (Option (Option G.Dart))) ≃ G.Dart ⊕ Fin 4 :=
    { toFun := fun
        | some (some (some (some d))) => Sum.inl d
        | some (some (some none)) => Sum.inr 0
        | some (some none) => Sum.inr 1
        | some none => Sum.inr 2
        | none => Sum.inr 3
      invFun := fun
        | Sum.inl d => some (some (some (some d)))
        | Sum.inr 0 => some (some (some none))
        | Sum.inr 1 => some (some none)
        | Sum.inr 2 => some none
        | Sum.inr 3 => none
      left_inv := fun x ↦ by rcases x with _ | (_ | (_ | (_ | _))) <;> rfl
      right_inv := fun x ↦ by
        rcases x with d | i
        · rfl
        · fin_cases i <;> rfl }
  let r1 : Perm (Option G.Dart) := insertAfter P.rot (f 0)
  let r2 : Perm (Option (Option G.Dart)) := insertAfter r1 (some (f 1))
  let r3 : Perm (Option (Option (Option G.Dart))) := insertAfter r2 (some (some (f 2)))
  let r4 : Perm (Option (Option (Option (Option G.Dart)))) :=
    insertAfter r3 (some (some (some (f 3))))
  let ρL : Perm (G.Dart ⊕ Fin 4) := e4.permCongr r4
  have h01 : f 0 ≠ f 1 := hf_inj.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf_inj.ne (by decide); have h03 : f 0 ≠ f 3 := hf_inj.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf_inj.ne (by decide); have h13 : f 1 ≠ f 3 := hf_inj.ne (by decide)
  have h23 : f 2 ≠ f 3 := hf_inj.ne (by decide)
  have hρL_f : ∀ i : Fin 4, ρL (Sum.inl (f i)) = Sum.inr i := fun i ↦ by
    fin_cases i
    · change e4 (r4 (some (some (some (some (f 0)))))) = Sum.inr 0
      simp [r4, r3, r2, r1, insertAfter_some_ne, h01, h02, h03, e4]
    · change e4 (r4 (some (some (some (some (f 1)))))) = Sum.inr 1
      simp [r4, r3, r2, r1, insertAfter_some_ne, h12, h13, e4]
    · change e4 (r4 (some (some (some (some (f 2)))))) = Sum.inr 2
      simp [r4, r3, r2, r1, insertAfter_some_ne, h23, e4]
    · change e4 (r4 (some (some (some (some (f 3)))))) = Sum.inr 3; simp [r4, e4]
  have hρL_inr : ∀ i : Fin 4, ρL (Sum.inr i) = Sum.inl (P.rot (f i)) := fun i ↦ by
    fin_cases i
    · change e4 (r4 (some (some (some none)))) = Sum.inl (P.rot (f 0))
      simp [r4, r3, r2, r1, insertAfter_some_ne, e4]
    · change e4 (r4 (some (some none))) = Sum.inl (P.rot (f 1))
      simp [r4, r3, r2, r1, insertAfter_some_ne, h01.symm, e4]
    · change e4 (r4 (some none)) = Sum.inl (P.rot (f 2))
      simp [r4, r3, r2, r1, insertAfter_some_ne, h02.symm, h12.symm, e4]
    · change e4 (r4 none) = Sum.inl (P.rot (f 3))
      simp [r4, r3, r2, r1, insertAfter_some_ne, h03.symm, h13.symm, h23.symm, e4]
  have hρL_other : ∀ d : G.Dart, (∀ i : Fin 4, d ≠ f i) → ρL (Sum.inl d) = Sum.inl (P.rot d) := by
    intro d hd
    change e4 (r4 (some (some (some (some d))))) = Sum.inl (P.rot d)
    simp [r4, r3, r2, r1, insertAfter_some_ne, hd 0, hd 1, hd 2, hd 3, e4]
  let ρR : Perm (Fin 4) :=
    { toFun := fun i ↦ i - 1
      invFun := fun i ↦ i + 1
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide }
  let ρ' : Perm G'.Dart := eDart.permCongr (Perm.sumCongr ρL ρR)
  have hfst : ∀ d : G'.Dart, (ρ' d).fst = d.fst := by
    intro d
    obtain ⟨z, rfl⟩ := eDart.surjective d
    rw [show ρ' (eDart z) = eDart (Perm.sumCongr ρL ρR z) by
      simp [ρ', Equiv.permCongr_apply]]
    rcases z with (x | i) | i
    · by_cases hx : ∃ i : Fin 4, x = f i
      · rcases hx with ⟨i, rfl⟩; simp [hρL_f i, eDart, v]
      · push Not at hx; simp [hρL_other x hx, eDart, P.fst_rot x]
    · simp [hρL_inr i, eDart, P.fst_rot (f i), v]
    · rfl
  have hsame : ∀ d₁ d₂ : G'.Dart, d₁.fst = d₂.fst → ρ'.SameCycle d₁ d₂ := by
    intro d₁ d₂ h
    obtain ⟨z₁, rfl⟩ := eDart.surjective d₁
    obtain ⟨z₂, rfl⟩ := eDart.surjective d₂
    rw [sameCycle_permCongr]
    have hρL_sc_inl : ∀ x y : G.Dart,
        ρL.SameCycle (Sum.inl x) (Sum.inl y) ↔ P.rot.SameCycle x y := by
      intro x y
      have hx : (Sum.inl x : G.Dart ⊕ Fin 4) = e4 (some (some (some (some x)))) := rfl
      have hy : (Sum.inl y : G.Dart ⊕ Fin 4) = e4 (some (some (some (some y)))) := rfl
      rw [hx, hy, sameCycle_permCongr, sameCycle_insertAfter_some_iff,
        sameCycle_insertAfter_some_iff, sameCycle_insertAfter_some_iff,
        sameCycle_insertAfter_some_iff]
    have hρL_sc_inr : ∀ i : Fin 4, ρL.SameCycle (Sum.inr i) (Sum.inl (f i)) := fun i ↦
      Perm.SameCycle.symm ⟨1, by simpa using hρL_f i⟩
    have hsum_sc_L : ∀ a b : G.Dart ⊕ Fin 4, ρL.SameCycle a b →
        (Perm.sumCongr ρL ρR).SameCycle (Sum.inl a) (Sum.inl b) := fun a b ⟨k, hk⟩ ↦
      ⟨k, by
        have hpow : ∀ (m : ℤ) (u : G.Dart ⊕ Fin 4),
            ((Perm.sumCongr ρL ρR) ^ m) (Sum.inl u) = Sum.inl ((ρL ^ m) u) := by
          intro m
          induction m using Int.induction_on with
          | zero => intro u; simp
          | succ m ih =>
            intro u
            rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]
            exact ih (ρL u)
          | pred m ih =>
            intro u
            rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
            have hinv : (Perm.sumCongr ρL ρR)⁻¹ (Sum.inl u) = Sum.inl (ρL⁻¹ u) := by
              apply (Perm.sumCongr ρL ρR).injective
              rw [Perm.inv_def, (Perm.sumCongr ρL ρR).apply_symm_apply]
              change Sum.inl u = Sum.inl (ρL (ρL⁻¹ u))
              rw [Perm.inv_def, ρL.apply_symm_apply]
            rw [hinv, ih (ρL⁻¹ u)]
        rw [hpow k a, hk]⟩
    have hsum_sc_R : ∀ i j : Fin 4,
        (Perm.sumCongr ρL ρR).SameCycle (Sum.inr i) (Sum.inr j) := fun i j ↦ by
      have h1 : orbitCount ρR = 1 := orbitCount_fin4_pred
      have hsc : ρR.SameCycle i j := orbitCount_le_one_iff.mp (le_of_eq h1) i j
      obtain ⟨k, hk⟩ := hsc
      refine ⟨k, ?_⟩
      have hpow : ∀ (m : ℤ) (u : Fin 4),
          ((Perm.sumCongr ρL ρR) ^ m) (Sum.inr u) = Sum.inr ((ρR ^ m) u) := by
        intro m
        induction m using Int.induction_on with
        | zero => intro u; simp
        | succ m ih =>
          intro u; rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply]; exact ih (ρR u)
        | pred m ih =>
          intro u
          rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply]
          have hinv : (Perm.sumCongr ρL ρR)⁻¹ (Sum.inr u) = Sum.inr (ρR⁻¹ u) := by
            apply (Perm.sumCongr ρL ρR).injective
            rw [Perm.inv_def, (Perm.sumCongr ρL ρR).apply_symm_apply]
            change Sum.inr u = Sum.inr (ρR (ρR⁻¹ u))
            rw [Perm.inv_def, ρR.apply_symm_apply]
          rw [hinv, ih (ρR⁻¹ u)]
      rw [hpow k i, hk]
    rcases z₁ with (x₁ | i₁) | i₁ <;> rcases z₂ with (x₂ | i₂) | i₂
    · exact hsum_sc_L _ _ ((hρL_sc_inl x₁ x₂).mpr (P.sameCycle_of_fst_eq x₁ x₂ (Option.some.inj h)))
    · exact hsum_sc_L _ _ (((hρL_sc_inl x₁ (f i₂)).mpr
        (P.sameCycle_of_fst_eq x₁ (f i₂) (Option.some.inj h))).trans (hρL_sc_inr i₂).symm)
    · exact absurd h (Option.some_ne_none _)
    · exact hsum_sc_L _ _ ((hρL_sc_inr i₁).trans ((hρL_sc_inl (f i₁) x₂).mpr
        (P.sameCycle_of_fst_eq (f i₁) x₂ (Option.some.inj h))))
    · exact hsum_sc_L _ _ ((hρL_sc_inr i₁).trans (((hρL_sc_inl (f i₁) (f i₂)).mpr
        (P.sameCycle_of_fst_eq (f i₁) (f i₂) (Option.some.inj h))).trans (hρL_sc_inr i₂).symm))
    · exact absurd h (Option.some_ne_none _)
    · exact absurd h (Option.some_ne_none _).symm
    · exact absurd h (Option.some_ne_none _).symm
    · exact hsum_sc_R i₁ i₂
  refine ⟨ρ', hfst, hsame, ?_⟩
  -- Compute `orbitCount ρ' = orbitCount P.rot + 1`.
  have horb_rot : orbitCount ρ' = orbitCount P.rot + 1 := by
    rw [Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, orbitCount_fin4_pred]
    change orbitCount (e4.permCongr r4) + 1 = orbitCount P.rot + 1
    rw [Equiv.orbitCount_permCongr, orbitCount_insertAfter, orbitCount_insertAfter,
      orbitCount_insertAfter, orbitCount_insertAfter]
  -- Decompose `dartRev G' * ρ'` into `P.facePerm` off the 4-face plus 4 disjoint 3-cycles.
  set F4 : Set G.Dart := Set.range f
  have hF4_inv : ∀ d : G.Dart, P.facePerm d ∈ F4 ↔ d ∈ F4 := by
    intro d
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i - 1, P.facePerm.injective ?_⟩
      rw [hf_step (i - 1), sub_add_cancel, hi]
    · rintro ⟨i, rfl⟩
      exact ⟨i + 1, (hf_step i).symm⟩
  have hF4c_inv : ∀ d : G.Dart, P.facePerm d ∈ F4ᶜ ↔ d ∈ F4ᶜ := fun d ↦ not_congr (hF4_inv d)
  let φ_out : Perm (F4ᶜ : Set G.Dart) := P.facePerm.subtypePerm hF4c_inv
  let φ_in : Perm (F4 : Set G.Dart) := P.facePerm.subtypePerm hF4_inv
  have horb_F4 : orbitCount φ_in = 1 := by
    refine orbitCount_eq_one_of_forall_sameCycle fun ⟨x, i, hi⟩ ⟨y, j, hj⟩ ↦ ?_
    have h0 : ∀ t : Fin 4, φ_in.SameCycle ⟨f 0, ⟨0, rfl⟩⟩ ⟨f t, ⟨t, rfl⟩⟩ := fun t ↦ by
      refine ⟨(t.val : ℤ), Subtype.ext ?_⟩
      have hpow : ∀ (n : ℕ) (z : F4), ((φ_in ^ n) z).val = (P.facePerm ^ n) z.val := by
        intro n
        induction n with
        | zero => intro z; rfl
        | succ n ih =>
          intro z
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply]
          exact congrArg P.facePerm (ih z)
      rw [zpow_natCast, hpow t.val ⟨f 0, ⟨0, rfl⟩⟩]
      rfl
    have hx : (⟨x, ⟨i, hi⟩⟩ : F4) = ⟨f i, ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    have hy : (⟨y, ⟨j, hj⟩⟩ : F4) = ⟨f j, ⟨j, rfl⟩⟩ := Subtype.ext hj.symm
    rw [hx, hy]
    exact (h0 i).symm.trans (h0 j)
  have horb_out : orbitCount φ_out + 1 = orbitCount P.facePerm := by
    let eC : (F4 : Set G.Dart) ⊕ (F4ᶜ : Set G.Dart) ≃ G.Dart := Equiv.Set.sumCompl F4
    have hconj : eC.permCongr (Perm.sumCongr φ_in φ_out) = P.facePerm := by
      apply Equiv.ext; intro d
      by_cases hd : d ∈ F4
      · have hs : eC.symm d = Sum.inl ⟨d, hd⟩ := Equiv.Set.sumCompl_symm_apply_of_mem hd
        simp [hs, eC, φ_in]
      · have hs : eC.symm d = Sum.inr ⟨d, hd⟩ := Equiv.Set.sumCompl_symm_apply_of_notMem hd
        simp [hs, eC, φ_out]
    have h := congrArg orbitCount hconj
    rw [Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, horb_F4] at h
    omega
  let c3 : Perm (Fin 3) :=
    { toFun := fun j ↦ j + 1
      invFun := fun j ↦ j - 1
      left_inv := fun j ↦ by fin_cases j <;> decide
      right_inv := fun j ↦ by fin_cases j <;> decide }
  let eFace : (F4ᶜ : Set G.Dart) ⊕ (Fin 4 × Fin 3) ≃ G'.Dart :=
    { toFun := fun
        | Sum.inl d => eDart (Sum.inl (Sum.inl d.val))
        | Sum.inr (i, 0) => eDart (Sum.inl (Sum.inl (f i)))
        | Sum.inr (i, 1) => eDart (Sum.inr i)
        | Sum.inr (i, 2) => eDart (Sum.inl (Sum.inr (i - 1)))
      invFun := fun d ↦
        match eDart.symm d with
        | Sum.inl (Sum.inl x) =>
            if hx : x ∈ F4 then Sum.inr (hx.choose, 0) else Sum.inl ⟨x, hx⟩
        | Sum.inl (Sum.inr j) => Sum.inr (j + 1, 2)
        | Sum.inr i => Sum.inr (i, 1)
      left_inv := fun z ↦ by
        rcases z with d | ⟨i, j⟩
        · simp only [Equiv.symm_apply_apply, Subtype.coe_eta, dite_eq_right_iff, reduceCtorEq,
            imp_false]
          exact d.property
        · fin_cases j
          · have hf : f i ∈ F4 := ⟨i, rfl⟩
            simp [hf, hf_inj hf.choose_spec]
          · simp
          · simp
      right_inv := fun d ↦ by
        obtain ⟨z, rfl⟩ := eDart.surjective d
        rcases z with (x | j) | i
        · simp only [Equiv.symm_apply_apply]
          by_cases hx : x ∈ F4
          · simp [hx, hx.choose_spec]
          · simp [hx]
        · simp
        · simp }
  have hface_eq : dartRev G' * ρ' =
      eFace.permCongr (Perm.sumCongr φ_out (Equiv.prodCongrRight fun _ : Fin 4 ↦ c3)) := by
    apply Equiv.ext
    intro d
    obtain ⟨z, rfl⟩ := eFace.surjective d
    rw [Equiv.permCongr_apply, eFace.symm_apply_apply]
    rcases z with x | ⟨i, j⟩
    · have hnot : ∀ i : Fin 4, x.val ≠ f i := fun i hi ↦ x.property ⟨i, hi.symm⟩
      change (eDart (Perm.sumCongr ρL ρR (eDart.symm (eDart (Sum.inl (Sum.inl x.val)))))).symm = _
      rw [eDart.symm_apply_apply]
      change (eDart (Sum.inl (ρL (Sum.inl x.val)))).symm =
          eDart (Sum.inl (Sum.inl (P.facePerm x.val)))
      rw [hρL_other x.val hnot]
      rfl
    · fin_cases j
      · change (eDart (Perm.sumCongr ρL ρR (eDart.symm (eDart (Sum.inl (Sum.inl (f i))))))).symm =
          eFace (Sum.inr (i, 1))
        rw [eDart.symm_apply_apply]
        change (eDart (Sum.inl (ρL (Sum.inl (f i))))).symm = eDart (Sum.inr i)
        rw [hρL_f i]; rfl
      · change (eDart (Perm.sumCongr ρL ρR (eDart.symm (eDart (Sum.inr i))))).symm =
          eFace (Sum.inr (i, 2))
        rw [eDart.symm_apply_apply]
        rfl
      · change (eDart (Perm.sumCongr ρL ρR
          (eDart.symm (eDart (Sum.inl (Sum.inr (i - 1))))))).symm = eFace (Sum.inr (i, 0))
        rw [eDart.symm_apply_apply]
        change (eDart (Sum.inl (ρL (Sum.inr (i - 1))))).symm = eDart (Sum.inl (Sum.inl (f i)))
        rw [hρL_inr (i - 1)]
        have hstep : P.facePerm (f (i - 1)) = f i := by rw [hf_step (i - 1), sub_add_cancel]
        change eDart (Sum.inl (Sum.inl (P.facePerm (f (i - 1))))) = eDart (Sum.inl (Sum.inl (f i)))
        rw [hstep]
  have horb_face : orbitCount (dartRev G' * ρ') = orbitCount P.facePerm + 3 := by
    rw [hface_eq, Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr,
      orbitCount_prodCongrRight_const, orbitCount_fin3_succ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega
  have hcard : Nat.card G'.Dart = Nat.card G.Dart + 8 := by
    rw [← Nat.card_congr eDart, Nat.card_sum, Nat.card_sum,
      Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin]
  have hpm1 := (dartRev_isPerfectMatching G).two_mul_orbitCount
  have hpm2 := (dartRev_isPerfectMatching G').two_mul_orbitCount
  have heu := P.euler_eq_two
  change (orbitCount P.rot : ℤ) + orbitCount (dartRev G) + orbitCount P.facePerm =
    (Nat.card G.Dart : ℤ) + 2 at heu
  omega

end StarFourFace

end SimpleGraph
