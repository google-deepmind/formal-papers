module

public import PaperLib.Combinatorics.SignedPermutation.Descent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Triangular Recurrence and Positivity of Type-$B$ Eulerian Numbers

This module establishes the insertion bijection $B_n \times \mathrm{Fin}(n + 1) \times \mathrm{Bool}
\xrightarrow{\sim} B_{n+1}$ inserting the signed entry $\pm(n + 1)$ at an arbitrary position,
determines the exact shift of the Coxeter type-$B$ descent statistic $\mathrm{des}_B$ under signed
insertion, and deduces the boundary identities $E^B_{n, 0} = 1$, $E^B_{n, n} = 1$, the triangular
recurrence
\[
  E^B_{n+1, k+1} = (2k + 3) E^B_{n, k+1} + (2(n - k) + 1) E^B_{n, k},
\]
and strict positivity $E^B_{n, k} > 0$ for all $0 \le k \le n$.

## Main declarations

- `SignedPerm.eulerianB_zero_right`, `SignedPerm.eulerianB_self`: outer boundary values
  $E^B_{n, 0} = 1$ and $E^B_{n, n} = 1$ for all $n \in \mathbb{N}$.
- `SignedPerm.eulerianB_succ_succ`: the type-$B$ Eulerian triangular recurrence
  $E^B_{n+1, k+1} = (2k + 3) E^B_{n, k+1} + (2(n - k) + 1) E^B_{n, k}$.
- `SignedPerm.eulerianB_one_one`, `SignedPerm.eulerianB_two_one`: concrete small-row evaluations
  $E^B_{1, 1} = 1$ and $E^B_{2, 1} = 6$.
- `SignedPerm.eulerianB_pos_of_le`, `SignedPerm.eulerianB_pos_iff`,
  `SignedPerm.eulerianB_eq_zero_iff`: strict positivity $0 < E^B_{n, k}$ for $k \le n$ and exact
  support characterization of the type-$B$ Eulerian triangle.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SignedPerm

section InsertionRecurrence

private def insertAt {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool) :
    SignedPerm (n + 1) where
  perm :=
    { toFun := p.insertNth (Fin.last n) (fun j ↦ (a.perm j).castSucc)
      invFun := fun y ↦ Fin.lastCases p (fun z ↦ p.succAbove (a.perm.symm z)) y
      left_inv := fun i ↦ by
        refine Fin.succAboveCases p ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun y ↦ by
        refine Fin.lastCases ?_ ?_ y
        · simp
        · intro z; simp }
  sign := p.insertNth neg a.sign

private lemma insertAt_perm_self {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool) :
    (insertAt a p neg).perm p = Fin.last n := by
  simp [insertAt]

private lemma insertAt_perm_succAbove {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool)
    (j : Fin n) : (insertAt a p neg).perm (p.succAbove j) = (a.perm j).castSucc := by
  simp [insertAt]

private lemma insertAt_sign_self {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool) :
    (insertAt a p neg).sign p = neg := by
  simp [insertAt]

private lemma insertAt_sign_succAbove {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool)
    (j : Fin n) : (insertAt a p neg).sign (p.succAbove j) = a.sign j := by
  simp [insertAt]

private lemma insertAt_signedVal_self {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1))
    (neg : Bool) :
    (insertAt a p neg).signedVal p = (if neg then (-1 : ℤ) else 1) * ((n : ℤ) + 1) := by
  simp [signedVal_def, insertAt_perm_self, insertAt_sign_self]

private lemma insertAt_signedVal_succAbove {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1))
    (neg : Bool) (j : Fin n) :
    (insertAt a p neg).signedVal (p.succAbove j) = a.signedVal j := by
  simp [signedVal_def, insertAt_perm_succAbove, insertAt_sign_succAbove]

private lemma insertAt_valZero_succ_self {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1))
    (neg : Bool) :
    (insertAt a p neg).valZero p.succ = (if neg then (-1 : ℤ) else 1) * ((n : ℤ) + 1) := by
  rw [valZero_succ, insertAt_signedVal_self]

private lemma succAbove_succ_eq_succ_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    p.succ.succAbove j.succ = (p.succAbove j).succ := by
  by_cases h : j.castSucc < p
  · have h1 : j.succ.castSucc < p.succ := by
      refine Fin.lt_def.mpr ?_
      have hv : j.val < p.val := Fin.lt_def.mp h
      simp [hv]
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h1]
    exact Fin.ext (by simp)
  · have hle : p ≤ j.castSucc := not_lt.mp h
    have h1 : p.succ ≤ j.succ.castSucc := by
      refine Fin.le_def.mpr ?_
      have hv : p.val ≤ j.val := Fin.le_def.mp hle
      simp [hv]
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ h1]

private lemma insertAt_valZero_succAbove {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1))
    (neg : Bool) (i : Fin (n + 1)) :
    (insertAt a p neg).valZero (p.succ.succAbove i) = a.valZero i := by
  refine Fin.cases ?_ ?_ i
  · have h0 : p.succ.succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · exact Fin.succ_pos p
    rw [h0, valZero_zero, valZero_zero]
  · intro j
    rw [succAbove_succ_eq_succ_succAbove, valZero_succ, valZero_succ,
      insertAt_signedVal_succAbove]

private lemma signedVal_lt_last {n : ℕ} (a : SignedPerm n) (j : Fin n) :
    a.signedVal j < (n : ℤ) + 1 := by
  rw [signedVal_def]
  have hj : (a.perm j).val < n := (a.perm j).isLt
  split_ifs <;> omega

private lemma neg_last_lt_signedVal {n : ℕ} (a : SignedPerm n) (j : Fin n) :
    -((n : ℤ) + 1) < a.signedVal j := by
  rw [signedVal_def]
  have hj : (a.perm j).val < n := (a.perm j).isLt
  split_ifs <;> omega

private lemma valZero_lt_last {n : ℕ} (a : SignedPerm n) (i : Fin (n + 1)) :
    a.valZero i < (n : ℤ) + 1 := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    rw [valZero_succ]
    exact signedVal_lt_last a j

private lemma neg_last_lt_valZero {n : ℕ} (a : SignedPerm n) (i : Fin (n + 1)) :
    -((n : ℤ) + 1) < a.valZero i := by
  refine Fin.cases ?_ ?_ i
  · simp; omega
  · intro j
    rw [valZero_succ]
    exact neg_last_lt_signedVal a j

private lemma insertAt_injective (n : ℕ) :
    Function.Injective
      (fun t : SignedPerm n × Fin (n + 1) × Bool ↦ insertAt t.1 t.2.1 t.2.2) := by
  rintro ⟨a₁, p₁, neg₁⟩ ⟨a₂, p₂, neg₂⟩ h
  dsimp only at h
  have hp : p₁ = p₂ := by
    have h1 : (insertAt a₁ p₁ neg₁).perm p₁ = Fin.last n := insertAt_perm_self a₁ p₁ neg₁
    have h2 : (insertAt a₂ p₂ neg₂).perm p₂ = Fin.last n := insertAt_perm_self a₂ p₂ neg₂
    rw [h] at h1
    exact (insertAt a₂ p₂ neg₂).perm.injective (h1.trans h2.symm)
  subst hp
  have hneg : neg₁ = neg₂ := by
    have h1 := insertAt_sign_self a₁ p₁ neg₁
    have h2 := insertAt_sign_self a₂ p₁ neg₂
    rw [h] at h1
    exact h1.symm.trans h2
  subst hneg
  have ha : a₁ = a₂ := by
    ext j
    · have h1 := insertAt_perm_succAbove a₁ p₁ neg₁ j
      have h2 := insertAt_perm_succAbove a₂ p₁ neg₁ j
      rw [h] at h1
      exact congrArg Fin.val (Fin.castSucc_injective n (h1.symm.trans h2))
    · have h1 := insertAt_sign_succAbove a₁ p₁ neg₁ j
      have h2 := insertAt_sign_succAbove a₂ p₁ neg₁ j
      rw [h] at h1
      exact h1.symm.trans h2
  subst ha
  rfl

private lemma insertAt_bijective (n : ℕ) :
    Function.Bijective
      (fun t : SignedPerm n × Fin (n + 1) × Bool ↦ insertAt t.1 t.2.1 t.2.2) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨insertAt_injective n, ?_⟩
  simp only [Fintype.card_prod, card_eq, Fintype.card_fin, Fintype.card_bool,
    Nat.factorial_succ, pow_succ]
  ring

private def insertKeepsDes {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool) : Prop :=
  Fin.lastCases (neg = false) (fun q ↦ a.IsTypeBDescent q) p

private lemma insertKeepsDes_last {n : ℕ} (a : SignedPerm n) (neg : Bool) :
    insertKeepsDes a (Fin.last n) neg ↔ neg = false := by
  rw [insertKeepsDes, Fin.lastCases_last]

private lemma insertKeepsDes_castSucc {n : ℕ} (a : SignedPerm n) (q : Fin n) (neg : Bool) :
    insertKeepsDes a q.castSucc neg ↔ a.IsTypeBDescent q := by
  rw [insertKeepsDes, Fin.lastCases_castSucc]

private instance instDecidableInsertKeepsDes {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1))
    (neg : Bool) : Decidable (insertKeepsDes a p neg) :=
  Fin.lastCases
    (decidable_of_iff (neg = false) (insertKeepsDes_last a neg).symm)
    (fun q ↦ decidable_of_iff (a.IsTypeBDescent q) (insertKeepsDes_castSucc a q neg).symm) p

private lemma typeBDes_insertAt {n : ℕ} (a : SignedPerm n) (p : Fin (n + 1)) (neg : Bool) :
    (insertAt a p neg).typeBDes =
      if insertKeepsDes a p neg then a.typeBDes else a.typeBDes + 1 := by
  refine Fin.lastCases ?_ ?_ p
  · have hkeeps : insertKeepsDes a (Fin.last n) neg ↔ neg = false :=
      insertKeepsDes_last a neg
    have hsplit : (insertAt a (Fin.last n) neg).typeBDescentSet =
        (a.typeBDescentSet.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ∪
          (if neg = true then {Fin.last n} else ∅) := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [mem_typeBDescentSet_iff, isTypeBDescent_iff, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        have hnotmap : ¬ ∃ x : Fin n,
            a.valZero x.succ < a.valZero x.castSucc ∧ x.castSucc = Fin.last n := by
          rintro ⟨x, -, hx⟩
          exact Fin.castSucc_ne_last x hx
        rw [or_iff_right hnotmap]
        have hleft : (insertAt a (Fin.last n) neg).valZero (Fin.last n).castSucc =
            a.valZero (Fin.last n) := by
          have : (Fin.last n).castSucc = (Fin.last n).succ.succAbove (Fin.last n) := by
            rw [Fin.succAbove_of_castSucc_lt]
            exact Fin.castSucc_lt_last _
          rw [this]
          exact insertAt_valZero_succAbove a (Fin.last n) neg (Fin.last n)
        have hright : (insertAt a (Fin.last n) neg).valZero (Fin.last n).succ =
            (if neg then (-1 : ℤ) else 1) * ((n : ℤ) + 1) :=
          insertAt_valZero_succ_self a (Fin.last n) neg
        rw [hleft, hright]
        have hlt := valZero_lt_last a (Fin.last n)
        have hgt := neg_last_lt_valZero a (Fin.last n)
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Finset.notMem_empty, iff_false,
            not_lt]
          omega
        · simp only [↓reduceIte, neg_mul, one_mul, Finset.mem_singleton, iff_true]
          omega
      · intro j
        simp only [mem_typeBDescentSet_iff, isTypeBDescent_iff, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        have hnotlast : j.castSucc ∉
            (if neg = true then ({Fin.last n} : Finset (Fin (n + 1))) else ∅) := by
          split_ifs <;> simp [Fin.castSucc_ne_last]
        simp only [hnotlast, or_false]
        have hcs : (insertAt a (Fin.last n) neg).valZero j.castSucc.castSucc =
            a.valZero j.castSucc := by
          have : j.castSucc.castSucc = (Fin.last n).succ.succAbove j.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt]
            exact Fin.lt_def.mpr (by simp)
          rw [this]
          exact insertAt_valZero_succAbove a (Fin.last n) neg j.castSucc
        have hsc : (insertAt a (Fin.last n) neg).valZero j.castSucc.succ =
            a.valZero j.succ := by
          have h1 : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
          have h2 : j.succ.castSucc = (Fin.last n).succ.succAbove j.succ := by
            rw [Fin.succAbove_of_castSucc_lt]
            exact Fin.lt_def.mpr (by simp)
          rw [h1, h2]
          exact insertAt_valZero_succAbove a (Fin.last n) neg j.succ
        rw [hcs, hsc]
        constructor
        · intro h; exact ⟨j, h, rfl⟩
        · rintro ⟨x, hx, hxj⟩
          have := Fin.castSucc_injective n hxj
          subst this
          exact hx
    have hdisj : Disjoint
        (a.typeBDescentSet.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
        (if neg = true then ({Fin.last n} : Finset (Fin (n + 1))) else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_map] at hx1
      obtain ⟨j, -, rfl⟩ := hx1
      split_ifs at hx2
      · simp [Fin.castSucc_ne_last] at hx2
      · simp at hx2
    rw [typeBDes_def, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map,
      ← typeBDes_def]
    simp only [hkeeps]
    cases neg <;> simp
  · intro q
    have hkeeps : insertKeepsDes a q.castSucc neg ↔ a.IsTypeBDescent q :=
      insertKeepsDes_castSucc a q neg
    have hval_before : (insertAt a q.castSucc neg).valZero q.castSucc.castSucc =
        a.valZero q.castSucc := by
      have : q.castSucc.castSucc = q.castSucc.succ.succAbove q.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt]
        exact Fin.lt_def.mpr (by simp)
      rw [this]
      exact insertAt_valZero_succAbove a q.castSucc neg q.castSucc
    have hval_mid : (insertAt a q.castSucc neg).valZero q.castSucc.succ =
        (if neg then (-1 : ℤ) else 1) * ((n : ℤ) + 1) :=
      insertAt_valZero_succ_self a q.castSucc neg
    have hval_after : (insertAt a q.castSucc neg).valZero q.succ.succ = a.valZero q.succ := by
      have : q.succ.succ = q.castSucc.succ.succAbove q.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        exact Fin.le_def.mpr (by simp)
      rw [this]
      exact insertAt_valZero_succAbove a q.castSucc neg q.succ
    have h_other : ∀ j : Fin n, j ≠ q →
        ((insertAt a q.castSucc neg).IsTypeBDescent (q.succ.succAbove j) ↔
          a.IsTypeBDescent j) := by
      intro j hj
      rw [isTypeBDescent_iff, isTypeBDescent_iff]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · have h1 : q.succ.succAbove j = j.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt]
          exact Fin.lt_def.mpr (by simp; omega)
        rw [h1]
        have hcs : (insertAt a q.castSucc neg).valZero j.castSucc.castSucc =
            a.valZero j.castSucc := by
          have : j.castSucc.castSucc = q.castSucc.succ.succAbove j.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt]
            exact Fin.lt_def.mpr (by simp; omega)
          rw [this]
          exact insertAt_valZero_succAbove a q.castSucc neg j.castSucc
        have hsc : (insertAt a q.castSucc neg).valZero j.castSucc.succ = a.valZero j.succ := by
          have h1' : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
          have h2' : j.succ.castSucc = q.castSucc.succ.succAbove j.succ := by
            rw [Fin.succAbove_of_castSucc_lt]
            exact Fin.lt_def.mpr (by simp [Fin.lt_def.mp hlt])
          rw [h1', h2']
          exact insertAt_valZero_succAbove a q.castSucc neg j.succ
        rw [hcs, hsc]
      · have h1 : q.succ.succAbove j = j.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          exact Fin.le_def.mpr (by
            simp only [Fin.val_succ, Fin.val_castSucc, Order.add_one_le_iff, Fin.val_fin_lt]
            exact hgt)
        rw [h1]
        have hcs : (insertAt a q.castSucc neg).valZero j.succ.castSucc =
            a.valZero j.castSucc := by
          have h1' : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
          have h2' : j.castSucc.succ = q.castSucc.succ.succAbove j.castSucc := by
            rw [Fin.succAbove_of_le_castSucc]
            exact Fin.le_def.mpr (by
              simp only [Fin.val_succ, Fin.val_castSucc, Order.add_one_le_iff, Fin.val_fin_lt]
              exact hgt)
          rw [h1', h2']
          exact insertAt_valZero_succAbove a q.castSucc neg j.castSucc
        have hsc : (insertAt a q.castSucc neg).valZero j.succ.succ = a.valZero j.succ := by
          have : j.succ.succ = q.castSucc.succ.succAbove j.succ := by
            rw [Fin.succAbove_of_le_castSucc]
            exact Fin.le_def.mpr (by simp; omega)
          rw [this]
          exact insertAt_valZero_succAbove a q.castSucc neg j.succ
        rw [hcs, hsc]
    have hdes_cs : (insertAt a q.castSucc neg).IsTypeBDescent q.castSucc ↔ neg = true := by
      rw [isTypeBDescent_iff, hval_before, hval_mid]
      have hlt := valZero_lt_last a q.castSucc
      have hgt := neg_last_lt_valZero a q.castSucc
      cases neg <;> simp <;> omega
    have hdes_sc : (insertAt a q.castSucc neg).IsTypeBDescent q.succ ↔ neg = false := by
      rw [isTypeBDescent_iff]
      have hmid' : (insertAt a q.castSucc neg).valZero q.succ.castSucc =
          (if neg then (-1 : ℤ) else 1) * ((n : ℤ) + 1) := by
        have : q.succ.castSucc = q.castSucc.succ := Fin.ext (by simp)
        rw [this, hval_mid]
      rw [hmid', hval_after]
      have hlt := valZero_lt_last a q.succ
      have hgt := neg_last_lt_valZero a q.succ
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, iff_true]
        omega
      · simp only [↓reduceIte, neg_mul, one_mul, Bool.true_eq_false, iff_false, not_lt]
        omega
    have hq_succAbove : q.succ.succAbove q = q.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt]
      exact Fin.lt_def.mpr (by simp)
    have hne_pair : q.castSucc ≠ q.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    set singlePos : Fin (n + 1) := if neg then q.castSucc else q.succ
    have hset : (insertAt a q.castSucc neg).typeBDescentSet =
        ((a.typeBDescentSet.erase q).map ⟨q.succ.succAbove, Fin.succAbove_right_injective⟩) ∪
          {singlePos} := by
      ext i
      simp only [mem_typeBDescentSet_iff, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
        Function.Embedding.coeFn_mk, Finset.mem_singleton]
      refine Fin.succAboveCases q.succ ?_ ?_ i
      · have hnotmap :
            ¬ ∃ x, (x ≠ q ∧ a.IsTypeBDescent x) ∧ q.succ.succAbove x = q.succ := by
          rintro ⟨x, -, hx⟩
          exact q.succ.succAbove_ne x hx
        simp only [hnotmap, false_or, hdes_sc, singlePos]
        cases neg <;> simp [hne_pair.symm]
      · intro j
        by_cases hj : j = q
        · subst j
          rw [hq_succAbove]
          have hnotmap :
              ¬ ∃ x, (x ≠ q ∧ a.IsTypeBDescent x) ∧ q.succ.succAbove x = q.castSucc := by
            rintro ⟨x, ⟨hxq, -⟩, hx⟩
            have : x = q := Fin.succAbove_right_injective (hx.trans hq_succAbove.symm)
            exact hxq this
          simp only [hnotmap, false_or, hdes_cs, singlePos]
          cases neg <;> simp [hne_pair]
        · have hnotS : q.succ.succAbove j ≠ singlePos := by
            cases neg
            · simp only [singlePos, Bool.false_eq_true, ↓reduceIte]
              exact q.succ.succAbove_ne j
            · simp only [singlePos, ↓reduceIte]
              intro h
              exact hj (Fin.succAbove_right_injective (h.trans hq_succAbove.symm))
          simp only [hnotS, or_false]
          rw [h_other j hj]
          constructor
          · intro h; exact ⟨j, ⟨hj, h⟩, rfl⟩
          · rintro ⟨x, ⟨-, hx⟩, hxj⟩
            have := Fin.succAbove_right_injective hxj
            subst this
            exact hx
    have hdisj : Disjoint
        ((a.typeBDescentSet.erase q).map ⟨q.succ.succAbove, Fin.succAbove_right_injective⟩)
        ({singlePos} : Finset (Fin (n + 1))) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_map]
      rintro ⟨x, hx, hxe⟩
      rw [Finset.mem_erase] at hx
      cases neg
      · simp only [singlePos, Bool.false_eq_true, ↓reduceIte] at hxe
        exact q.succ.succAbove_ne x hxe
      · simp only [singlePos, ↓reduceIte] at hxe
        exact hx.1 (Fin.succAbove_right_injective (hxe.trans hq_succAbove.symm))
    rw [typeBDes_def, hset, Finset.card_union_of_disjoint hdisj, Finset.card_map,
      Finset.card_singleton]
    simp only [hkeeps]
    by_cases hq : a.IsTypeBDescent q
    · have hmem : q ∈ a.typeBDescentSet := (mem_typeBDescentSet_iff a q).mpr hq
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hq hn), Finset.card_erase_add_one hmem,
        ← typeBDes_def]
    · have hnotmem : q ∉ a.typeBDescentSet :=
        fun hm ↦ hq ((mem_typeBDescentSet_iff a q).mp hm)
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hq), Finset.erase_eq_of_notMem hnotmem,
        ← typeBDes_def]

private lemma card_insertKeepsDes {n : ℕ} (a : SignedPerm n) :
    #{t : Fin (n + 1) × Bool | insertKeepsDes a t.1 t.2} = 2 * a.typeBDes + 1 := by
  have hpart :
      (Finset.univ.filter (fun t : Fin (n + 1) × Bool ↦ insertKeepsDes a t.1 t.2)) =
        ((a.typeBDescentSet.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ×ˢ
            (Finset.univ : Finset Bool)) ∪ {(Fin.last n, false)} := by
    ext ⟨p, neg⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_map, Function.Embedding.coeFn_mk, and_true,
      Finset.mem_singleton, Prod.mk.injEq]
    refine Fin.lastCases ?_ ?_ p
    · rw [insertKeepsDes_last]
      simp
    · intro q
      rw [insertKeepsDes_castSucc]
      simp only [Fin.castSucc_ne_last, false_and, or_false]
      constructor
      · intro h; exact ⟨q, (mem_typeBDescentSet_iff a q).mpr h, rfl⟩
      · rintro ⟨x, hx, hxq⟩
        have := Fin.castSucc_injective n hxq
        subst this
        exact (mem_typeBDescentSet_iff a x).mp hx
  have hdisj : Disjoint
      ((a.typeBDescentSet.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ×ˢ
        (Finset.univ : Finset Bool))
      ({(Fin.last n, false)} : Finset (Fin (n + 1) × Bool)) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_product, Finset.mem_map]
    rintro ⟨⟨x, -, hx⟩, -⟩
    exact Fin.castSucc_ne_last x hx
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_map,
    Finset.card_univ, Fintype.card_bool, Finset.card_singleton, ← typeBDes_def, mul_comm]

private lemma card_not_insertKeepsDes {n : ℕ} (a : SignedPerm n) :
    #{t : Fin (n + 1) × Bool | ¬ insertKeepsDes a t.1 t.2} = 2 * (n - a.typeBDes) + 1 := by
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n + 1) × Bool)))
    (p := fun t : Fin (n + 1) × Bool ↦ insertKeepsDes a t.1 t.2)
  rw [card_insertKeepsDes, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at hadd
  have hle := a.typeBDes_le
  omega

private lemma card_typeBDes_succ_eq {n : ℕ} (m : ℕ) :
    #{b : SignedPerm (n + 1) | b.typeBDes = m} =
      #{t : SignedPerm n × Fin (n + 1) × Bool |
        (insertAt t.1 t.2.1 t.2.2).typeBDes = m} := by
  let e := Equiv.ofBijective _ (insertAt_bijective n)
  refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have happ : insertAt (e.symm b).1 (e.symm b).2.1 (e.symm b).2.2 = b :=
      e.apply_symm_apply b
    rw [happ]
    exact hb
  · intro b₁ _ b₂ _ h; exact e.symm.injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨e t, by simp [e, ht], e.symm_apply_apply t⟩

private lemma card_filter_typeBDes_and {n : ℕ} (m : ℕ)
    (P : SignedPerm n → Fin (n + 1) → Bool → Prop) [∀ a p neg, Decidable (P a p neg)] :
    #{t : SignedPerm n × Fin (n + 1) × Bool | t.1.typeBDes = m ∧ P t.1 t.2.1 t.2.2} =
      ∑ a ∈ {a : SignedPerm n | a.typeBDes = m},
        #{u : Fin (n + 1) × Bool | P a u.1 u.2} := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) ?_ ?_ ?_
  · rintro ⟨a, p, neg⟩ ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht.1, ht.2]
  · rintro ⟨a₁, u₁⟩ _ ⟨a₂, u₂⟩ _ h; cases h; rfl
  · rintro ⟨a, p, neg⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨(a, p, neg), by simp [ht.1, ht.2], rfl⟩

/-- Left boundary of the type-$B$ Eulerian triangle: $E^B_{n, 0} = 1$ for every $n \in \mathbb{N}$.
-/
@[simp, grind =] theorem eulerianB_zero_right (n : ℕ) : eulerianB n 0 = 1 := by
  induction n with
  | zero => exact eulerianB_zero_zero
  | succ n ih =>
    rw [eulerianB_def, card_typeBDes_succ_eq]
    have hfilt :
        (Finset.univ.filter (fun t : SignedPerm n × Fin (n + 1) × Bool ↦
            (insertAt t.1 t.2.1 t.2.2).typeBDes = 0)) =
          Finset.univ.filter (fun t : SignedPerm n × Fin (n + 1) × Bool ↦
            t.1.typeBDes = 0 ∧ insertKeepsDes t.1 t.2.1 t.2.2) := by
      ext ⟨a, p, neg⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, typeBDes_insertAt]
      split_ifs with h <;> simp [h]
    rw [hfilt, card_filter_typeBDes_and]
    have hconst : ∀ a ∈ ({a : SignedPerm n | a.typeBDes = 0} : Finset (SignedPerm n)),
        #{u : Fin (n + 1) × Bool | insertKeepsDes a u.1 u.2} = 1 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [card_insertKeepsDes, ha]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, ← eulerianB_def,
      ih]

/-- Main diagonal of the type-$B$ Eulerian triangle: $E^B_{n, n} = 1$ for every $n \in \mathbb{N}$.
-/
@[simp, grind =] theorem eulerianB_self (n : ℕ) : eulerianB n n = 1 := by
  simpa using (eulerianB_symm (n := n) (k := 0) (Nat.zero_le n))

/-- Triangular recurrence for type-$B$ Eulerian numbers:
\[
  E^B_{n + 1, k + 1} = (2k + 3) E^B_{n, k + 1} + (2(n - k) + 1) E^B_{n, k}
\]
for all $n, k \in \mathbb{N}$. -/
theorem eulerianB_succ_succ (n k : ℕ) :
    eulerianB (n + 1) (k + 1) =
      (2 * k + 3) * eulerianB n (k + 1) + (2 * (n - k) + 1) * eulerianB n k := by
  rw [eulerianB_def, card_typeBDes_succ_eq]
  set S1 := Finset.univ.filter (fun t : SignedPerm n × Fin (n + 1) × Bool ↦
    t.1.typeBDes = k + 1 ∧ insertKeepsDes t.1 t.2.1 t.2.2)
  set S2 := Finset.univ.filter (fun t : SignedPerm n × Fin (n + 1) × Bool ↦
    t.1.typeBDes = k ∧ ¬ insertKeepsDes t.1 t.2.1 t.2.2)
  have hunion :
      (Finset.univ.filter (fun t : SignedPerm n × Fin (n + 1) × Bool ↦
          (insertAt t.1 t.2.1 t.2.2).typeBDes = k + 1)) = S1 ∪ S2 := by
    ext ⟨a, p, neg⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2,
      typeBDes_insertAt]
    split_ifs with h <;> simp [h]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S1, S2] at ht1 ht2
    exact ht2.2 ht1.2
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS1 : #S1 = (2 * k + 3) * eulerianB n (k + 1) := by
    change #{t : SignedPerm n × Fin (n + 1) × Bool |
      t.1.typeBDes = k + 1 ∧ insertKeepsDes t.1 t.2.1 t.2.2} = _
    rw [card_filter_typeBDes_and]
    have hconst : ∀ a ∈ ({a : SignedPerm n | a.typeBDes = k + 1} : Finset (SignedPerm n)),
        #{u : Fin (n + 1) × Bool | insertKeepsDes a u.1 u.2} = 2 * k + 3 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [card_insertKeepsDes, ha]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, ← eulerianB_def]
  have hS2 : #S2 = (2 * (n - k) + 1) * eulerianB n k := by
    change #{t : SignedPerm n × Fin (n + 1) × Bool |
      t.1.typeBDes = k ∧ ¬ insertKeepsDes t.1 t.2.1 t.2.2} = _
    rw [card_filter_typeBDes_and (P := fun a p neg ↦ ¬ insertKeepsDes a p neg)]
    have hconst : ∀ a ∈ ({a : SignedPerm n | a.typeBDes = k} : Finset (SignedPerm n)),
        #{u : Fin (n + 1) × Bool | ¬ insertKeepsDes a u.1 u.2} = 2 * (n - k) + 1 := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [card_not_insertKeepsDes, ha]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, ← eulerianB_def]
  rw [hS1, hS2]

/-- Small-row evaluation $E^B_{1, 1} = 1$. -/
@[grind =] theorem eulerianB_one_one : eulerianB 1 1 = 1 :=
  eulerianB_self 1

/-- Interior evaluation $E^B_{2, 1} = 6$ on the hyperoctahedral group $B_2$. -/
@[grind =] theorem eulerianB_two_one : eulerianB 2 1 = 6 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, eulerianB_succ_succ,
    eulerianB_self, eulerianB_zero_right]

/-- Strict positivity of type-$B$ Eulerian numbers inside the triangle $0 \le k \le n$. -/
theorem eulerianB_pos_of_le {n k : ℕ} (hk : k ≤ n) : 0 < eulerianB n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hpos : 0 < eulerianB n k := ih (Nat.le_of_succ_le_succ hk)
      rw [eulerianB_succ_succ]
      exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) hpos)

/-- Exact support characterization of type-$B$ Eulerian numbers: $0 < E^B_{n, k}$ iff $k \le n$.
-/
theorem eulerianB_pos_iff {n k : ℕ} : 0 < eulerianB n k ↔ k ≤ n :=
  ⟨fun h ↦ le_of_not_gt fun hlt ↦ by rw [eulerianB_eq_zero_of_lt hlt] at h; exact lt_irrefl 0 h,
   eulerianB_pos_of_le⟩

/-- Vanishing characterization of type-$B$ Eulerian numbers: $E^B_{n, k} = 0$ iff $n < k$. -/
theorem eulerianB_eq_zero_iff {n k : ℕ} : eulerianB n k = 0 ↔ n < k := by
  rw [← not_le, ← eulerianB_pos_iff, Nat.pos_iff_ne_zero, not_not]

end InsertionRecurrence

end SignedPerm
