module

public import PaperLib.Combinatorics.Enumerative.EulerMahonian.Basic

/-!
# Maximum-Value Insertion and Active Insertion Slots on Permutations

This module develops maximum-value insertion on `Equiv.Perm (Fin n)` and characterizes the exact
step updates of Rawlings's `(rDescentCount r, rMajorIndex r)` statistics under active and inactive
slot insertion under standard Lean axioms:

1. **Maximum-value insertion (`Equiv.Perm.insertMaxPerm`)**:
   Inserting `Fin.last n` at slot `p : Fin (n + 1)` into `σ : Perm (Fin n)` via `Fin.insertNth`
   yields an explicit bijection `Equiv.Perm.insertMaxPermEquiv n : Fin (n + 1) × Perm (Fin n) ≃
   Perm (Fin (n + 1))` with exact inversion update
   `(insertMaxPerm p σ).inversionsSet.card = σ.inversionsSet.card + (n - p.val)`.
2. **Active insertion slots (`Equiv.Perm.IsActiveInsertPos`)**:
   For `1 ≤ r ≤ m + 1` and `τ : Perm (Fin (m + 1))`, exactly `τ.rDescentCount r + r` slots
   `p : Fin (m + 2)` are *active*: the final slot `Fin.last (m + 1)`, the slots immediately after
   an $r$-descent of `τ`, and the slots `p < m + 1` whose occupant `τ p` satisfies
   `m + 2 ≤ τ p + r`. Inserting `Fin.last (m + 1)` at an active slot preserves `rDescentCount r`
   and increases `rMajorIndex r` by the number of active slots strictly to the right of `p`;
   inserting at an inactive slot increments `rDescentCount r` by `1` and increases `rMajorIndex r`
   by `(τ.rDescentCount r + r)` plus the number of inactive slots strictly to the left of `p`.

## Main declarations

* `Equiv.Perm.insertMaxPerm`, `Equiv.Perm.insertMaxPerm_def`,
  `Equiv.Perm.insertMaxPerm_apply_self`, `Equiv.Perm.insertMaxPerm_apply_succAbove`,
  `Equiv.Perm.insertMaxPerm_last_apply_castSucc`, `Equiv.Perm.insertMaxPerm_symm_last`,
  `Equiv.Perm.insertMaxPerm_symm_castSucc`, `Equiv.Perm.card_inversionsSet_insertMaxPerm`,
  `Equiv.Perm.insertMaxPermEquiv`: maximum-value insertion permutation, evaluation API, inversion
  update, and product bijection.
* `Equiv.Perm.IsActiveInsertPos`, `Equiv.Perm.isActiveInsertPos_iff`,
  `Equiv.Perm.instDecidablePredIsActiveInsertPos`, `Equiv.Perm.rDescentCount_add_le_succ`,
  `Equiv.Perm.card_filter_isActiveInsertPos`: active insertion slots, decidability, upper bound,
  and exact cardinality `τ.rDescentCount r + r`.
* `Equiv.Perm.rDescentCount_insertMaxPerm_of_isActiveInsertPos`,
  `Equiv.Perm.rMajorIndex_insertMaxPerm_of_isActiveInsertPos`,
  `Equiv.Perm.rDescentCount_insertMaxPerm_of_not_isActiveInsertPos`,
  `Equiv.Perm.rMajorIndex_insertMaxPerm_of_not_isActiveInsertPos`,
  `Equiv.Perm.activeInsertion_witness`: exact effect of maximum-value insertion on
  `(rDescentCount r, rMajorIndex r)` and concrete witness.

## References

* Shao-Hua Liu, *New $r$-Euler--Mahonian statistics involving Denert's statistic*,
  arXiv:2508.12717 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

/-! ### Maximum-value insertion and inversion update -/

section InsertMaxPerm

variable {n : ℕ}

/-- Insert `Fin.last n` at slot `p : Fin (n + 1)` into a permutation `σ : Perm (Fin n)`, shifting
all entries originally at positions `≥ p` one step to the right via `Fin.succAbove`. -/
def insertMaxPerm (p : Fin (n + 1)) (σ : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := p.insertNth (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (Fin.castSucc ∘ σ)
  invFun := Fin.lastCases p (fun k ↦ p.succAbove (σ.symm k))
  left_inv i := by
    induction i using Fin.succAboveCases p with
    | x => simp
    | p j => simp
  right_inv y := by
    refine Fin.lastCases ?_ (fun k ↦ ?_) y <;> simp

/-- Definitional expansion of `insertMaxPerm`. -/
lemma insertMaxPerm_def (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    ⇑(insertMaxPerm p σ) =
      p.insertNth (α := fun _ ↦ Fin (n + 1)) (Fin.last n) (Fin.castSucc ∘ σ) :=
  rfl

/-- Evaluating `insertMaxPerm p σ` at the insertion slot `p` yields `Fin.last n`. -/
@[simp, grind =]
theorem insertMaxPerm_apply_self (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    insertMaxPerm p σ p = Fin.last n := by
  rw [insertMaxPerm_def]
  exact Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) p (Fin.last n) (Fin.castSucc ∘ σ)

/-- Evaluating `insertMaxPerm p σ` away from `p` yields `(σ j).castSucc`. -/
@[simp, grind =]
theorem insertMaxPerm_apply_succAbove (p : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin n) :
    insertMaxPerm p σ (p.succAbove j) = (σ j).castSucc := by
  rw [insertMaxPerm_def]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1)) p (Fin.last n)
    (Fin.castSucc ∘ σ) j

/-- Evaluating `insertMaxPerm (Fin.last n) σ` at `i.castSucc` yields `(σ i).castSucc`. -/
@[simp, grind =]
theorem insertMaxPerm_last_apply_castSucc (σ : Perm (Fin n)) (i : Fin n) :
    insertMaxPerm (Fin.last n) σ i.castSucc = (σ i).castSucc := by
  simpa [Fin.succAbove_last] using insertMaxPerm_apply_succAbove (Fin.last n) σ i

/-- The inverse of `insertMaxPerm p σ` maps `Fin.last n` back to `p`. -/
@[simp, grind =]
theorem insertMaxPerm_symm_last (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    (insertMaxPerm p σ).symm (Fin.last n) = p :=
  (insertMaxPerm p σ).injective (by simp)

/-- The inverse of `insertMaxPerm p σ` maps `k.castSucc` to `p.succAbove (σ.symm k)`. -/
@[simp, grind =]
theorem insertMaxPerm_symm_castSucc (p : Fin (n + 1)) (σ : Perm (Fin n)) (k : Fin n) :
    (insertMaxPerm p σ).symm k.castSucc = p.succAbove (σ.symm k) :=
  (insertMaxPerm p σ).injective (by simp)

/-- Inserting `Fin.last n` at slot `p` adds exactly `n - p.val` inversions. -/
theorem card_inversionsSet_insertMaxPerm (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    (insertMaxPerm p σ).inversionsSet.card = σ.inversionsSet.card + (n - p.val) := by
  have h := Finset.card_univ_inversions_eq_comp_succAbove (insertMaxPerm p σ) p
  have hcomp :
      Finset.univ.inversions (insertMaxPerm p σ ∘ p.succAbove) = Finset.univ.inversions σ := by
    ext ⟨a, b⟩
    simp only [Finset.inversions_univ, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, insertMaxPerm_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
  have hright :
      (Finset.univ.filter fun j : Fin (n + 1) ↦
          p < j ∧ insertMaxPerm p σ j < insertMaxPerm p σ p).card =
        n - p.val := by
    have hfilt :
        (Finset.univ.filter fun j : Fin (n + 1) ↦
            p < j ∧ insertMaxPerm p σ j < insertMaxPerm p σ p) =
          Finset.univ.filter fun j : Fin (n + 1) ↦ p < j := by
      refine Finset.filter_congr fun j _ ↦ ?_
      refine and_iff_left_of_imp fun hpj ↦ ?_
      rw [insertMaxPerm_apply_self, Fin.lt_last_iff_ne_last]
      intro hlast
      exact hpj.ne'
        ((insertMaxPerm p σ).injective (hlast.trans (insertMaxPerm_apply_self p σ).symm))
    rw [hfilt]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (fun j ↦ (j : ℕ) < p.val + 1)
    have hlt :
        (Finset.univ.filter fun j : Fin (n + 1) ↦ (j : ℕ) < p.val + 1).card = p.val + 1 := by
      rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.succ_le_of_lt p.isLt)]
    have hge :
        (Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ (j : ℕ) < p.val + 1) =
          Finset.univ.filter fun j : Fin (n + 1) ↦ p < j := by
      refine Finset.filter_congr fun j _ ↦ ?_
      rw [not_lt, Nat.succ_le_iff, Fin.lt_def]
    rw [hge, hlt, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hleft :
      (Finset.univ.filter fun i : Fin (n + 1) ↦
          i < p ∧ insertMaxPerm p σ p < insertMaxPerm p σ i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ ⟨_, hlt⟩
    rw [insertMaxPerm_apply_self] at hlt
    exact (Fin.le_last _).not_gt hlt
  rw [inversionsSet_def, h, hcomp, ← inversionsSet_def, hright, hleft, add_zero]

variable (n) in
/-- Bijection `Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1))` given by inserting `Fin.last n`
at a chosen slot `p : Fin (n + 1)`. -/
noncomputable def insertMaxPermEquiv :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Function.uncurry insertMaxPerm) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨p, σ⟩ ⟨p', σ'⟩ h ↦ ?_, ?_⟩
    · have hp : p = p' := by
        have h1 := congr($h p)
        simp only [Function.uncurry_apply_pair, insertMaxPerm_apply_self] at h1
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        rw [← hj, insertMaxPerm_apply_succAbove] at h1
        exact (Fin.castSucc_lt_last (σ' j)).ne h1.symm
      subst hp
      refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
      have hj := congr($h (p.succAbove j))
      simpa only [Function.uncurry_apply_pair, insertMaxPerm_apply_succAbove,
        Fin.castSucc_inj] using hj
    · rw [Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.factorial_succ n]

/-- Forward evaluation of `insertMaxPermEquiv`. -/
@[simp, grind =]
theorem insertMaxPermEquiv_apply (x : Fin (n + 1) × Perm (Fin n)) :
    insertMaxPermEquiv n x = insertMaxPerm x.1 x.2 :=
  rfl

/-- The first coordinate of `(insertMaxPermEquiv n).symm τ` is `τ.symm (Fin.last n)`. -/
theorem insertMaxPermEquiv_symm_fst (τ : Perm (Fin (n + 1))) :
    ((insertMaxPermEquiv n).symm τ).1 = τ.symm (Fin.last n) := by
  have h : insertMaxPerm ((insertMaxPermEquiv n).symm τ).1
      ((insertMaxPermEquiv n).symm τ).2 = τ :=
    (insertMaxPermEquiv n).apply_symm_apply τ
  have hsymm := congrArg (fun π : Perm (Fin (n + 1)) ↦ π.symm (Fin.last n)) h
  simpa using hsymm

/-- The second coordinate of `(insertMaxPermEquiv n).symm τ` satisfies
`(((insertMaxPermEquiv n).symm τ).2 j).castSucc = τ ((τ.symm (Fin.last n)).succAbove j)`. -/
theorem insertMaxPermEquiv_symm_snd (τ : Perm (Fin (n + 1))) (j : Fin n) :
    (((insertMaxPermEquiv n).symm τ).2 j).castSucc =
      τ ((τ.symm (Fin.last n)).succAbove j) := by
  have h : insertMaxPerm ((insertMaxPermEquiv n).symm τ).1
      ((insertMaxPermEquiv n).symm τ).2 = τ :=
    (insertMaxPermEquiv n).apply_symm_apply τ
  rw [← insertMaxPermEquiv_symm_fst τ]
  have happly := congrArg
    (fun π : Perm (Fin (n + 1)) ↦ π (((insertMaxPermEquiv n).symm τ).1.succAbove j)) h
  simpa using happly

end InsertMaxPerm

/-! ### Active insertion slots and insertion effects on `(rDescentCount, rMajorIndex)` -/

section ActiveInsertPos

/-- A slot `p : Fin (n + 1)` is *active* for inserting `Fin.last n` into `τ : Perm (Fin n)` with
gap parameter `r` when either `p = Fin.last n`, `p` sits immediately after an $r$-descent of `τ`,
or `(p : ℕ) < n` and `n + 1 ≤ (τ ⟨p, _⟩ : ℕ) + r`. -/
def IsActiveInsertPos {n : ℕ} (τ : Perm (Fin n)) (r : ℕ) (p : Fin (n + 1)) : Prop :=
  p = Fin.last n ∨
    (∃ j : Fin n, τ.IsRDescentAt r j ∧ (j : ℕ) + 1 = (p : ℕ)) ∨
    ∃ h : (p : ℕ) < n, n + 1 ≤ (τ ⟨p, h⟩ : ℕ) + r

/-- Definitional characterization of `IsActiveInsertPos`. -/
theorem isActiveInsertPos_iff {n : ℕ} (τ : Perm (Fin n)) (r : ℕ) (p : Fin (n + 1)) :
    IsActiveInsertPos τ r p ↔
      p = Fin.last n ∨
        (∃ j : Fin n, τ.IsRDescentAt r j ∧ (j : ℕ) + 1 = (p : ℕ)) ∨
        ∃ h : (p : ℕ) < n, n + 1 ≤ (τ ⟨p, h⟩ : ℕ) + r :=
  Iff.rfl

/-- Decidability of `IsActiveInsertPos` on `Fin (n + 1)`. -/
@[instance_reducible]
instance instDecidablePredIsActiveInsertPos {n : ℕ} (τ : Perm (Fin n)) (r : ℕ) :
    DecidablePred (IsActiveInsertPos τ r) := fun p ↦
  if hp : p = Fin.last n then isTrue (Or.inl hp)
  else
    have hpn : (p : ℕ) < n := Fin.val_lt_last hp
    if h0 : 0 < (p : ℕ) then
      decidable_of_iff
        ((τ ⟨p, hpn⟩ : ℕ) + r ≤ (τ ⟨(p : ℕ) - 1, by omega⟩ : ℕ) ∨
          n + 1 ≤ (τ ⟨p, hpn⟩ : ℕ) + r)
        ⟨by
          rintro (hle | hle)
          · refine Or.inr (Or.inl ⟨⟨(p : ℕ) - 1, by omega⟩, ⟨by simp; omega, ?_⟩, by simp; omega⟩)
            have hidx : (⟨((⟨(p : ℕ) - 1, by omega⟩ : Fin n) : ℕ) + 1, by simp; omega⟩ : Fin n) =
                ⟨p, hpn⟩ :=
              Fin.ext (by simp; omega)
            rw [hidx]
            exact hle
          · exact Or.inr (Or.inr ⟨hpn, hle⟩),
        by
          rintro (rfl | ⟨j, ⟨hj, hle⟩, hjp⟩ | ⟨_, hle⟩)
          · exact absurd rfl hp
          · refine Or.inl ?_
            have hj1 : j = ⟨(p : ℕ) - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hj2 : (⟨(j : ℕ) + 1, hj⟩ : Fin n) = ⟨p, hpn⟩ := Fin.ext hjp
            rwa [← hj1, ← hj2]
          · exact Or.inr hle⟩
    else
      decidable_of_iff (n + 1 ≤ (τ ⟨p, hpn⟩ : ℕ) + r)
        ⟨fun hle ↦ Or.inr (Or.inr ⟨hpn, hle⟩),
        by
          rintro (rfl | ⟨j, _, hjp⟩ | ⟨_, hle⟩)
          · exact absurd rfl hp
          · exact absurd hjp (by omega)
          · exact hle⟩

/-- The final slot `Fin.last n` is always an active insertion slot. -/
@[simp]
theorem isActiveInsertPos_last {n : ℕ} (τ : Perm (Fin n)) (r : ℕ) :
    IsActiveInsertPos τ r (Fin.last n) :=
  Or.inl rfl

private lemma isActiveInsertPos_castSucc_iff {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ)
    (k : Fin (m + 1)) :
    IsActiveInsertPos τ r k.castSucc ↔
      (∃ j : Fin m, j.succ = k ∧ (τ j.succ : ℕ) + r ≤ (τ j.castSucc : ℕ)) ∨
        m + 2 ≤ (τ k : ℕ) + r := by
  rw [isActiveInsertPos_iff]
  constructor
  · rintro (hlast | ⟨j, ⟨hj, hle⟩, hjk⟩ | ⟨hlt, hle⟩)
    · exact absurd hlast (Fin.castSucc_ne_last k)
    · refine Or.inl ⟨⟨j.val, Nat.lt_of_succ_lt_succ hj⟩, Fin.ext ?_, ?_⟩
      · simpa [Fin.val_castSucc] using hjk
      · have hj1 : (⟨j.val, Nat.lt_of_succ_lt_succ hj⟩ : Fin m).succ = ⟨j.val + 1, hj⟩ :=
          Fin.ext rfl
        have hj2 : (⟨j.val, Nat.lt_of_succ_lt_succ hj⟩ : Fin m).castSucc = j := Fin.ext rfl
        rw [hj1, hj2]
        exact hle
    · refine Or.inr ?_
      have hk : (⟨k.castSucc, hlt⟩ : Fin (m + 1)) = k := Fin.ext rfl
      rw [← hk]
      exact hle
  · rintro (⟨j, rfl, hle⟩ | hle)
    · refine Or.inr (Or.inl ⟨j.castSucc, ?_, by simp⟩)
      refine ⟨Nat.succ_lt_succ j.isLt, ?_⟩
      have hj1 : (⟨(j.castSucc : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = j.succ :=
        Fin.ext rfl
      rw [hj1]
      exact hle
    · refine Or.inr (Or.inr ⟨k.isLt, ?_⟩)
      have hk : (⟨(k.castSucc : ℕ), k.isLt⟩ : Fin (m + 1)) = k := Fin.ext rfl
      rw [hk]
      exact hle

private lemma isActiveInsertPos_castSucc_disjoint {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ)
    (k : Fin (m + 1)) :
    ¬ ((∃ j : Fin m, j.succ = k ∧ (τ j.succ : ℕ) + r ≤ (τ j.castSucc : ℕ)) ∧
      m + 2 ≤ (τ k : ℕ) + r) := by
  rintro ⟨⟨j, rfl, hle⟩, hge⟩
  have hlt : (τ j.castSucc : ℕ) < m + 1 := (τ j.castSucc).isLt
  omega

/-- Slot `0 : Fin (m + 2)` is active iff `m + 2 ≤ (τ 0 : ℕ) + r`. -/
theorem isActiveInsertPos_zero_iff {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ) :
    IsActiveInsertPos τ r 0 ↔ m + 2 ≤ (τ 0 : ℕ) + r := by
  rw [← Fin.castSucc_zero, isActiveInsertPos_castSucc_iff]
  constructor
  · rintro (⟨j, hj, _⟩ | hle)
    · exact absurd hj (Fin.succ_ne_zero j)
    · exact hle
  · exact Or.inr

/-- Interior slot `k.succ.castSucc : Fin (m + 2)` is active iff either `k` is an $r$-descent of `τ`
or `m + 2 ≤ (τ k.succ : ℕ) + r`. -/
theorem isActiveInsertPos_succ_castSucc_iff {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ)
    (k : Fin m) :
    IsActiveInsertPos τ r k.succ.castSucc ↔
      (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ) ∨ m + 2 ≤ (τ k.succ : ℕ) + r := by
  rw [isActiveInsertPos_castSucc_iff]
  refine or_congr_left ⟨fun ⟨j, hj, hle⟩ ↦ ?_, fun hle ↦ ⟨k, rfl, hle⟩⟩
  rw [Fin.succ_inj.mp hj] at hle
  exact hle

private lemma card_filter_add_r_le {m r : ℕ} (τ : Perm (Fin (m + 1)))
    (hr : 1 ≤ r) (hrn : r ≤ m + 1) :
    (Finset.univ.filter fun j : Fin (m + 1) ↦ m + 2 ≤ (τ j : ℕ) + r).card = r - 1 := by
  rw [Finset.card_filter,
    Equiv.sum_comp τ (fun x : Fin (m + 1) ↦ if m + 2 ≤ (x : ℕ) + r then 1 else 0),
    ← Finset.card_filter]
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + 1)))) (fun x ↦ (x : ℕ) < m + 2 - r)
  have hlt :
      (Finset.univ.filter fun x : Fin (m + 1) ↦ (x : ℕ) < m + 2 - r).card = m + 2 - r := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  have hge :
      (Finset.univ.filter fun x : Fin (m + 1) ↦ ¬ (x : ℕ) < m + 2 - r) =
        Finset.univ.filter fun x : Fin (m + 1) ↦ m + 2 ≤ (x : ℕ) + r := by
    refine Finset.filter_congr fun x _ ↦ ?_
    omega
  rw [hge, hlt, Finset.card_univ, Fintype.card_fin] at hadd
  omega

/-- For `1 ≤ r ≤ m + 1`, the number of active insertion slots in `Fin (m + 2)` for
`τ : Perm (Fin (m + 1))` is `τ.rDescentCount r + r`. -/
theorem card_filter_isActiveInsertPos {m r : ℕ} (τ : Perm (Fin (m + 1)))
    (hr : 1 ≤ r) (hrn : r ≤ m + 1) :
    (Finset.univ.filter (τ.IsActiveInsertPos r)).card = τ.rDescentCount r + r := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [isActiveInsertPos_last, ↓reduceIte]
  let B : Fin (m + 1) → Prop := fun k ↦
    ∃ j : Fin m, j.succ = k ∧ (τ j.succ : ℕ) + r ≤ (τ j.castSucc : ℕ)
  let C : Fin (m + 1) → Prop := fun k ↦ m + 2 ≤ (τ k : ℕ) + r
  classical
  have hsplit (k : Fin (m + 1)) :
      (if τ.IsActiveInsertPos r k.castSucc then 1 else 0) =
        (if B k then 1 else 0) + (if C k then 1 else 0) := by
    have hiff : τ.IsActiveInsertPos r k.castSucc ↔ B k ∨ C k :=
      isActiveInsertPos_castSucc_iff τ r k
    have hdisj : ¬ (B k ∧ C k) := isActiveInsertPos_castSucc_disjoint τ r k
    by_cases hB : B k <;> by_cases hC : C k
    · exact absurd ⟨hB, hC⟩ hdisj
    · simp [hiff.mpr (Or.inl hB), hB, hC]
    · simp [hiff.mpr (Or.inr hC), hB, hC]
    · have hnot : ¬ τ.IsActiveInsertPos r k.castSucc := fun h ↦ (hiff.mp h).elim hB hC
      simp [hnot, hB, hC]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsumB : (∑ k : Fin (m + 1), if B k then 1 else 0) = τ.rDescentCount r := by
    rw [Fin.sum_univ_succ]
    have h0 : ¬ B 0 := fun ⟨j, hj, _⟩ ↦ Fin.succ_ne_zero j hj
    simp only [h0, ↓reduceIte, zero_add, rDescentCount_succ_eq_card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : B i.succ ↔ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) :=
      ⟨fun ⟨j, hj, hle⟩ ↦ Fin.succ_inj.mp hj ▸ hle, fun hle ↦ ⟨i, rfl, hle⟩⟩
    by_cases hBi : B i.succ
    · simp only [← hi, hBi, ↓reduceIte]
    · simp only [← hi, hBi, ↓reduceIte]
  have hsumC : (∑ k : Fin (m + 1), if C k then 1 else 0) = r - 1 := by
    simpa only [Finset.card_filter, C] using card_filter_add_r_le τ hr hrn
  rw [hsumB, hsumC]
  omega

/-- For `1 ≤ r ≤ n`, `τ.rDescentCount r + r ≤ n + 1`. -/
theorem rDescentCount_add_le_succ {n r : ℕ} (τ : Perm (Fin n)) (hr : 1 ≤ r) (hrn : r ≤ n) :
    τ.rDescentCount r + r ≤ n + 1 := by
  rcases n with _ | m
  · omega
  · rw [← card_filter_isActiveInsertPos τ hr hrn]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 2))

private lemma rInversions_card_insertMaxPerm {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ)
    (p : Fin (m + 2)) :
    ((insertMaxPerm p τ).rInversions r).card =
      (τ.rInversions r).card +
        ∑ j : Fin (m + 1), if p ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0 := by
  let σ := insertMaxPerm p τ
  have hcard {k : ℕ} (π : Perm (Fin k)) :
      (π.rInversions r).card =
        ∑ a : Fin k, ∑ b : Fin k,
          if a < b ∧ π b < π a ∧ (π a : ℕ) < (π b : ℕ) + r then 1 else 0 := by
    rw [rInversions_eq_filter, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [hcard σ, hcard τ, Fin.sum_univ_succAbove _ p]
  have hfirst :
      (∑ b : Fin (m + 2),
          if p < b ∧ σ b < σ p ∧ (σ p : ℕ) < (σ b : ℕ) + r then 1 else 0) =
        ∑ j : Fin (m + 1), if p ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0 := by
    rw [Fin.sum_univ_succAbove _ p]
    simp only [lt_self_iff_false, false_and, ite_false, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlt : σ (p.succAbove j) < σ p := by
      simp [σ, Fin.castSucc_lt_last]
    have hpos : p < p.succAbove j ↔ p ≤ j.castSucc := Fin.lt_succAbove_iff_le_castSucc p j
    have hval : (σ p : ℕ) < (σ (p.succAbove j) : ℕ) + r ↔ m + 2 ≤ (τ j : ℕ) + r := by
      simp [σ, Fin.val_last]
      omega
    simp only [hpos, hval, hlt, true_and]
  have hsecond :
      (∑ a : Fin (m + 1), ∑ b : Fin (m + 2),
          if p.succAbove a < b ∧ σ b < σ (p.succAbove a) ∧
              (σ (p.succAbove a) : ℕ) < (σ b : ℕ) + r then 1 else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          if a < b ∧ τ b < τ a ∧ (τ a : ℕ) < (τ b : ℕ) + r then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ p]
    have hzero :
        (if p.succAbove a < p ∧ σ p < σ (p.succAbove a) ∧
            (σ (p.succAbove a) : ℕ) < (σ p : ℕ) + r then 1 else 0) = 0 := by
      have hnot : ¬ σ p < σ (p.succAbove a) := by
        simp [σ, not_lt_of_ge (Fin.le_last _)]
      simp [hnot]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [σ, Fin.succAbove_lt_succAbove_iff, insertMaxPerm_apply_succAbove,
      Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]
  rw [hfirst, hsecond, add_comm]

private lemma card_gt_isActiveInsertPos_split {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ)
    (p : Fin (m + 2)) :
    (Finset.univ.filter fun q : Fin (m + 2) ↦ p < q ∧ τ.IsActiveInsertPos r q).card =
      (if p < Fin.last (m + 1) then 1 else 0) +
        (∑ j : Fin (m + 1),
          if p < j.castSucc ∧
              (∃ i : Fin m, i.succ = j ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ)) then
            1 else 0) +
        (∑ j : Fin (m + 1), if p < j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc]
  let B : Fin (m + 1) → Prop := fun j ↦
    ∃ i : Fin m, i.succ = j ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ)
  let C : Fin (m + 1) → Prop := fun j ↦ m + 2 ≤ (τ j : ℕ) + r
  classical
  have hterm (j : Fin (m + 1)) :
      (if p < j.castSucc ∧ τ.IsActiveInsertPos r j.castSucc then 1 else 0) =
        (if p < j.castSucc ∧ B j then 1 else 0) +
          (if p < j.castSucc ∧ C j then 1 else 0) := by
    have hdisj : ¬ (B j ∧ C j) := isActiveInsertPos_castSucc_disjoint τ r j
    by_cases hpj : p < j.castSucc
    · by_cases hB : B j <;> by_cases hC : C j
      · exact absurd ⟨hB, hC⟩ hdisj
      · simp [hpj, (isActiveInsertPos_castSucc_iff τ r j).mpr (Or.inl hB), hB, hC]
      · simp [hpj, (isActiveInsertPos_castSucc_iff τ r j).mpr (Or.inr hC), hB, hC]
      · have hnot : ¬ τ.IsActiveInsertPos r j.castSucc :=
          fun h ↦ ((isActiveInsertPos_castSucc_iff τ r j).mp h).elim hB hC
        simp [hpj, hnot, hB, hC]
    · simp [hpj]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hlast :
      (if p < Fin.last (m + 1) ∧ τ.IsActiveInsertPos r (Fin.last (m + 1)) then 1 else 0) =
        if p < Fin.last (m + 1) then 1 else 0 := by
    simp [isActiveInsertPos_last]
  rw [hlast]
  dsimp only [B, C]
  omega

private lemma card_gt_isActiveInsertPos_succ_castSucc {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ)
    (k : Fin m) :
    (Finset.univ.filter fun q : Fin (m + 2) ↦
        k.succ.castSucc < q ∧ τ.IsActiveInsertPos r q).card =
      1 + (∑ i : Fin m, if k < i ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0) +
        (∑ j : Fin (m + 1),
          if k.succ.castSucc < j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) := by
  rw [card_gt_isActiveInsertPos_split]
  simp only [Fin.castSucc_lt_last, ↓reduceIte]
  congr 2
  rw [Fin.sum_univ_succ]
  have h0 :
      ¬ (k.succ.castSucc < (0 : Fin (m + 1)).castSucc ∧
          ∃ i : Fin m, i.succ = 0 ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ)) := by
    rintro ⟨_, i, hi, _⟩
    exact Fin.succ_ne_zero i hi
  simp only [h0, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi :
      (k.succ.castSucc < i.succ.castSucc ∧
          ∃ j : Fin m, j.succ = i.succ ∧ (τ j.succ : ℕ) + r ≤ (τ j.castSucc : ℕ)) ↔
        (k < i ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ)) := by
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff]
    exact ⟨fun ⟨hki, j, hj, hle⟩ ↦ ⟨hki, Fin.succ_inj.mp hj ▸ hle⟩,
      fun ⟨hki, hle⟩ ↦ ⟨hki, i, rfl, hle⟩⟩
  simp only [hi]

private lemma sum_add_r_le_succ_castSucc {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ) (k : Fin m) :
    (∑ j : Fin (m + 1),
        if k.succ.castSucc ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) =
      (if m + 2 ≤ (τ k.succ : ℕ) + r then 1 else 0) +
        ∑ j : Fin (m + 1),
          if k.succ.castSucc < j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0 := by
  calc
    (∑ j : Fin (m + 1),
        if k.succ.castSucc ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0)
        = ∑ j : Fin (m + 1),
            ((if j = k.succ then if m + 2 ≤ (τ k.succ : ℕ) + r then 1 else 0 else 0) +
              if k.succ.castSucc < j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy k.succ j with hkj | rfl | hjk
      · have h1 : k.succ.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr hkj.le
        have h2 : k.succ.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hkj
        simp only [hkj.ne', ↓reduceIte, zero_add, h1, h2, true_and]
      · simp
      · have h1 : ¬ k.succ.castSucc ≤ j.castSucc :=
          not_le.mpr (Fin.castSucc_lt_castSucc_iff.mpr hjk)
        have h2 : ¬ k.succ.castSucc < j.castSucc :=
          not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr hjk.le)
        have hjk_ne : j ≠ k.succ := hjk.ne
        simp only [hjk_ne, ↓reduceIte, zero_add, h1, h2, false_and]
    _ = (if m + 2 ≤ (τ k.succ : ℕ) + r then 1 else 0) +
          ∑ j : Fin (m + 1),
            if k.succ.castSucc < j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0 := by
      rw [Finset.sum_add_distrib]
      simp

private lemma rDescentSet_sum_eq_sum_filter {n : ℕ} (σ : Perm (Fin (n + 1))) (r : ℕ) :
    (∑ i ∈ σ.rDescentSet r, ((i : ℕ) + 1)) =
      ∑ j : Fin n, if (σ j.succ : ℕ) + r ≤ (σ j.castSucc : ℕ) then (j : ℕ) + 1 else 0 := by
  rw [rDescentSet_succ_eq_map, Finset.sum_map, Finset.sum_filter]
  simp

private lemma insertMaxPerm_succ_castSucc_rDescent_step {m : ℕ} (τ : Perm (Fin (m + 1)))
    (r : ℕ) (k : Fin m) :
    let σ := insertMaxPerm k.succ.castSucc τ
    ((σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) ↔ ¬ m + 2 ≤ (τ k.succ : ℕ) + r) ∧
    (∀ i : Fin m,
      ((σ (k.succ.succAbove i).succ : ℕ) + r ≤ (σ (k.succ.succAbove i).castSucc : ℕ)) ↔
        (i ≠ k ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ))) ∧
    (∀ i : Fin m,
      ((k.succ.succAbove i : ℕ) + 1) = (i : ℕ) + 1 + (if k < i then 1 else 0)) := by
  intro σ
  have h_mid :
      (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) ↔ ¬ m + 2 ≤ (τ k.succ : ℕ) + r := by
    have hsa : k.succ.castSucc.succAbove k.succ = k.succ.succ :=
      Fin.succAbove_of_le_castSucc _ _ le_rfl
    change (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) ↔ _
    rw [← hsa, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_self, Fin.val_last,
      Fin.val_castSucc]
    omega
  have h_i (i : Fin m) :
      ((σ (k.succ.succAbove i).succ : ℕ) + r ≤ (σ (k.succ.succAbove i).castSucc : ℕ)) ↔
        (i ≠ k ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ)) := by
    rcases lt_trichotomy i k with hik | rfl | hki
    · have hsa_i : k.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hik.le)
      have hsa_i' : k.succ.castSucc.succAbove i.castSucc = i.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt k.succ.castSucc i.castSucc
          (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_succ_iff.mpr hik.le))
      have hsa_s : k.succ.castSucc.succAbove i.succ = i.castSucc.succ := by
        rw [Fin.succAbove_of_castSucc_lt k.succ.castSucc i.succ
          (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hik))]
        rfl
      rw [hsa_i, ← hsa_i', ← hsa_s, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove]
      simp [hik.ne]
    · have hsa_i : i.succ.succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ
      rw [hsa_i, Fin.succ_castSucc, insertMaxPerm_apply_self, Fin.val_last]
      have hlt : (σ i.castSucc.castSucc : ℕ) < m + 2 := (σ i.castSucc.castSucc).isLt
      have hne : (σ i.castSucc.castSucc : ℕ) ≠ m + 1 := by
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := i.castSucc.castSucc)
          (y := i.succ.castSucc) (Fin.castSucc_lt_castSucc_iff.mpr Fin.castSucc_lt_succ).ne
        rw [← hj, insertMaxPerm_apply_succAbove, Fin.val_castSucc]
        exact (τ j).isLt.ne
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_le]
      omega
    · have hsa_i : k.succ.succAbove i = i.succ :=
        Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hki)
      have hsa_i' : k.succ.castSucc.succAbove i.castSucc = i.succ.castSucc :=
        Fin.succAbove_of_le_castSucc k.succ.castSucc i.castSucc
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_castSucc_iff.mpr hki))
      have hsa_s : k.succ.castSucc.succAbove i.succ = i.succ.succ :=
        Fin.succAbove_of_le_castSucc k.succ.castSucc i.succ
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hki.le))
      rw [hsa_i, ← hsa_i', ← hsa_s, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove]
      simp [hki.ne']
  have hval (i : Fin m) :
      ((k.succ.succAbove i : ℕ) + 1) = (i : ℕ) + 1 + (if k < i then 1 else 0) := by
    rcases lt_or_ge k i with hki | hik
    · rw [Fin.succAbove_of_le_castSucc k.succ i (Fin.succ_le_castSucc_iff.mpr hki),
        Fin.val_succ]
      simp only [hki, ↓reduceIte]
    · rw [Fin.succAbove_of_castSucc_lt k.succ i (Fin.castSucc_lt_succ_iff.mpr hik),
        Fin.val_castSucc]
      simp only [hik.not_gt, ↓reduceIte, add_zero]
  exact ⟨h_mid, h_i, hval⟩

private lemma insertMaxPerm_succ_castSucc_rDescentCount {m : ℕ} (τ : Perm (Fin (m + 1)))
    (r : ℕ) (k : Fin m) :
    (insertMaxPerm k.succ.castSucc τ).rDescentCount r =
      (if m + 2 ≤ (τ k.succ : ℕ) + r then 0 else 1) +
        (τ.rDescentCount r - if (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ) then 1 else 0) := by
  let σ := insertMaxPerm k.succ.castSucc τ
  obtain ⟨h_mid, h_i, _⟩ := insertMaxPerm_succ_castSucc_rDescent_step τ r k
  change σ.rDescentCount r = _
  rw [rDescentCount_succ_eq_card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ k.succ]
  have h1 :
      (∑ i : Fin m,
          if (σ (k.succ.succAbove i).succ : ℕ) + r ≤
              (σ (k.succ.succAbove i).castSucc : ℕ) then 1 else 0) =
        ∑ i ∈ Finset.univ.erase k,
          if (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk0 :
        (if (σ (k.succ.succAbove k).succ : ℕ) + r ≤
            (σ (k.succ.succAbove k).castSucc : ℕ) then 1 else 0) = 0 := by
      split_ifs with hcond
      · exact absurd ((h_i k).mp hcond).1 (not_not.mpr rfl)
      · rfl
    rw [hk0, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    exact ite_congr (propext ((h_i i).trans (and_iff_right hne))) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have h2 :
      (if (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ) then 1 else 0) +
          (∑ i ∈ Finset.univ.erase k,
            if (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0) =
        τ.rDescentCount r := by
    rw [rDescentCount_succ_eq_card_filter, Finset.card_filter]
    exact Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun i ↦ if (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0) (Finset.mem_univ k)
  rw [h1]
  by_cases hC : m + 2 ≤ (τ k.succ : ℕ) + r
  · have hm : ¬ (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) :=
      h_mid.not.mpr (not_not.mpr hC)
    simp only [hC, hm, ↓reduceIte]
    omega
  · have hm : (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) := h_mid.mpr hC
    simp only [hC, hm, ↓reduceIte]
    omega

private lemma insertMaxPerm_succ_castSucc_rDescentSet_sum {m : ℕ} (τ : Perm (Fin (m + 1)))
    (r : ℕ) (k : Fin m) :
    (∑ i ∈ (insertMaxPerm k.succ.castSucc τ).rDescentSet r, ((i : ℕ) + 1)) =
      (if m + 2 ≤ (τ k.succ : ℕ) + r then 0 else (k : ℕ) + 2) +
        ((∑ i ∈ τ.rDescentSet r, ((i : ℕ) + 1)) -
          if (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ) then (k : ℕ) + 1 else 0) +
        (∑ i : Fin m, if k < i ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0) := by
  let σ := insertMaxPerm k.succ.castSucc τ
  obtain ⟨h_mid, h_i, hval⟩ := insertMaxPerm_succ_castSucc_rDescent_step τ r k
  change (∑ i ∈ σ.rDescentSet r, ((i : ℕ) + 1)) = _
  rw [rDescentSet_sum_eq_sum_filter σ r, Fin.sum_univ_succAbove _ k.succ]
  have h1 :
      (∑ i : Fin m,
          if (σ (k.succ.succAbove i).succ : ℕ) + r ≤
              (σ (k.succ.succAbove i).castSucc : ℕ) then
            (k.succ.succAbove i : ℕ) + 1 else 0) =
        ∑ i ∈ Finset.univ.erase k,
          ((if (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then (i : ℕ) + 1 else 0) +
            if k < i ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk0 :
        (if (σ (k.succ.succAbove k).succ : ℕ) + r ≤
            (σ (k.succ.succAbove k).castSucc : ℕ) then
          (k.succ.succAbove k : ℕ) + 1 else 0) = 0 := by
      split_ifs with hcond
      · exact absurd ((h_i k).mp hcond).1 (not_not.mpr rfl)
      · rfl
    rw [hk0, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k := (Finset.mem_erase.mp hi).1
    have hiff :
        ((σ (k.succ.succAbove i).succ : ℕ) + r ≤ (σ (k.succ.succAbove i).castSucc : ℕ)) ↔
          (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) :=
      (h_i i).trans (and_iff_right hne)
    rw [hval i]
    by_cases hdes : (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ)
    · have hs : (σ (k.succ.succAbove i).succ : ℕ) + r ≤
          (σ (k.succ.succAbove i).castSucc : ℕ) := hiff.mpr hdes
      simp only [hs, hdes, and_true, ↓reduceIte]
    · have hs : ¬ (σ (k.succ.succAbove i).succ : ℕ) + r ≤
          (σ (k.succ.succAbove i).castSucc : ℕ) := hiff.not.mpr hdes
      simp only [hs, hdes, and_false, ↓reduceIte, add_zero]
  rw [Finset.sum_add_distrib] at h1
  have h2 :
      (if (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ) then (k : ℕ) + 1 else 0) +
          (∑ i ∈ Finset.univ.erase k,
            if (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then (i : ℕ) + 1 else 0) =
        ∑ i ∈ τ.rDescentSet r, ((i : ℕ) + 1) := by
    rw [rDescentSet_sum_eq_sum_filter τ r]
    exact Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun i ↦ if (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then (i : ℕ) + 1 else 0)
      (Finset.mem_univ k)
  have h3 :
      (∑ i ∈ Finset.univ.erase k,
          if k < i ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0) =
        ∑ i : Fin m, if k < i ∧ (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp
  rw [h1, h3]
  have hmid_val :
      (if (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) then (k.succ : ℕ) + 1 else 0) =
        if m + 2 ≤ (τ k.succ : ℕ) + r then 0 else (k : ℕ) + 2 := by
    rw [Fin.val_succ]
    by_cases hC : m + 2 ≤ (τ k.succ : ℕ) + r
    · have hm : ¬ (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) :=
        h_mid.not.mpr (not_not.mpr hC)
      simp only [hC, hm, ↓reduceIte]
    · have hm : (σ k.succ.succ : ℕ) + r ≤ (σ k.succ.castSucc : ℕ) := h_mid.mpr hC
      simp only [hC, hm, ↓reduceIte]
  rw [hmid_val]
  omega

private lemma insertMaxPerm_zero_rDescent_aux {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ) :
    let σ := insertMaxPerm 0 τ
    σ.rDescentCount r =
      (if m + 2 ≤ (τ 0 : ℕ) + r then 0 else 1) + τ.rDescentCount r ∧
    (∑ i ∈ σ.rDescentSet r, ((i : ℕ) + 1)) =
      (if m + 2 ≤ (τ 0 : ℕ) + r then 0 else 1) +
        (∑ i ∈ τ.rDescentSet r, ((i : ℕ) + 1)) + τ.rDescentCount r := by
  intro σ
  have hfirst : (σ 1 : ℕ) + r ≤ (σ 0 : ℕ) ↔ ¬ m + 2 ≤ (τ 0 : ℕ) + r := by
    have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 2)).succAbove 0 := rfl
    change (σ (0 : Fin (m + 1)).succ : ℕ) + r ≤ (σ (0 : Fin (m + 1)).castSucc : ℕ) ↔ _
    rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, h1, insertMaxPerm_apply_succAbove,
      insertMaxPerm_apply_self, Fin.val_last, Fin.val_castSucc]
    omega
  have hrest (i : Fin m) :
      ((σ i.succ.succ : ℕ) + r ≤ (σ i.succ.castSucc : ℕ)) ↔
        (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) := by
    have hs1 : i.succ.succ = (0 : Fin (m + 2)).succAbove i.succ := rfl
    have hs2 : i.succ.castSucc = (0 : Fin (m + 2)).succAbove i.castSucc := rfl
    rw [hs1, hs2, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove,
      Fin.val_castSucc, Fin.val_castSucc]
  constructor
  · rw [rDescentCount_succ_eq_card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [hrest, Fin.succ_zero_eq_one, Fin.castSucc_zero, hfirst]
    rw [rDescentCount_succ_eq_card_filter, Finset.card_filter]
    split_ifs <;> omega
  · rw [rDescentSet_sum_eq_sum_filter σ r, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Fin.val_succ, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      hfirst]
    have hsum :
        (∑ x : Fin m,
            if (σ x.succ.succ : ℕ) + r ≤ (σ x.succ.castSucc : ℕ) then (x : ℕ) + 1 + 1 else 0) =
          (∑ i ∈ τ.rDescentSet r, ((i : ℕ) + 1)) + τ.rDescentCount r := by
      rw [rDescentSet_sum_eq_sum_filter τ r, rDescentCount_succ_eq_card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [hrest x]
      split_ifs <;> omega
    rw [hsum]
    split_ifs <;> omega

private lemma insertMaxPerm_last_rDescent_aux {m : ℕ} (τ : Perm (Fin (m + 1))) (r : ℕ) :
    let σ := insertMaxPerm (Fin.last (m + 1)) τ
    σ.rDescentCount r = τ.rDescentCount r ∧
    (∑ i ∈ σ.rDescentSet r, ((i : ℕ) + 1)) = ∑ i ∈ τ.rDescentSet r, ((i : ℕ) + 1) := by
  intro σ
  have hlast : ¬ (σ (Fin.last m).succ : ℕ) + r ≤ (σ (Fin.last m).castSucc : ℕ) := by
    have h1 : (Fin.last m).castSucc = (Fin.last (m + 1)).succAbove (Fin.last m) := by
      simp [Fin.succAbove_last]
    have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [h2, h1, insertMaxPerm_apply_self, insertMaxPerm_apply_succAbove, Fin.val_last,
      Fin.val_castSucc]
    have hlt : (τ (Fin.last m) : ℕ) < m + 1 := (τ (Fin.last m)).isLt
    omega
  have hrest (i : Fin m) :
      ((σ i.castSucc.succ : ℕ) + r ≤ (σ i.castSucc.castSucc : ℕ)) ↔
        (τ i.succ : ℕ) + r ≤ (τ i.castSucc : ℕ) := by
    have h1 : i.castSucc.castSucc = (Fin.last (m + 1)).succAbove i.castSucc := by
      simp [Fin.succAbove_last]
    have h2 : i.castSucc.succ = (Fin.last (m + 1)).succAbove i.succ := by
      simp [Fin.succAbove_last, Fin.castSucc_succ]
    rw [h1, h2, insertMaxPerm_apply_succAbove, insertMaxPerm_apply_succAbove,
      Fin.val_castSucc, Fin.val_castSucc]
  constructor
  · rw [rDescentCount_succ_eq_card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [hlast, hrest, ↓reduceIte, add_zero]
    rw [rDescentCount_succ_eq_card_filter, Finset.card_filter]
  · rw [rDescentSet_sum_eq_sum_filter σ r, Fin.sum_univ_castSucc,
      rDescentSet_sum_eq_sum_filter τ r]
    simp only [hlast, hrest, ↓reduceIte, add_zero, Fin.val_castSucc]

/-- Inserting `Fin.last (m + 1)` at an active slot `p : Fin (m + 2)` preserves `rDescentCount r`. -/
theorem rDescentCount_insertMaxPerm_of_isActiveInsertPos {m r : ℕ} (τ : Perm (Fin (m + 1)))
    {p : Fin (m + 2)} (hp : τ.IsActiveInsertPos r p) :
    (insertMaxPerm p τ).rDescentCount r = τ.rDescentCount r := by
  refine Fin.lastCases (fun _ ↦ (insertMaxPerm_last_rDescent_aux τ r).1) (fun q hq ↦ ?_) p hp
  refine Fin.cases (fun h0 ↦ ?_) (fun k hk ↦ ?_) q hq
  · rw [Fin.castSucc_zero] at h0 ⊢
    rw [isActiveInsertPos_zero_iff] at h0
    rw [(insertMaxPerm_zero_rDescent_aux τ r).1]
    simp [h0]
  · rw [isActiveInsertPos_succ_castSucc_iff] at hk
    rw [insertMaxPerm_succ_castSucc_rDescentCount τ r k]
    rcases hk with hdes | hC
    · have hnotC : ¬ m + 2 ≤ (τ k.succ : ℕ) + r := by
        have hlt : (τ k.castSucc : ℕ) < m + 1 := (τ k.castSucc).isLt
        omega
      have hpos : 0 < τ.rDescentCount r := by
        rw [rDescentCount_succ_eq_card_filter]
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdes⟩⟩
      simp only [hnotC, hdes, ↓reduceIte]
      omega
    · by_cases hdes : (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ)
      · have hlt : (τ k.castSucc : ℕ) < m + 1 := (τ k.castSucc).isLt
        omega
      · simp [hC, hdes]

/-- Inserting `Fin.last (m + 1)` at an inactive slot `p : Fin (m + 2)` increments `rDescentCount r`
by `1`. -/
theorem rDescentCount_insertMaxPerm_of_not_isActiveInsertPos {m r : ℕ} (τ : Perm (Fin (m + 1)))
    {p : Fin (m + 2)} (hp : ¬ τ.IsActiveInsertPos r p) :
    (insertMaxPerm p τ).rDescentCount r = τ.rDescentCount r + 1 := by
  refine Fin.lastCases (fun h ↦ absurd (isActiveInsertPos_last τ r) h) (fun q hq ↦ ?_) p hp
  refine Fin.cases (fun h0 ↦ ?_) (fun k hk ↦ ?_) q hq
  · rw [Fin.castSucc_zero] at h0 ⊢
    rw [isActiveInsertPos_zero_iff] at h0
    rw [(insertMaxPerm_zero_rDescent_aux τ r).1]
    simp [h0]
    omega
  · rw [isActiveInsertPos_succ_castSucc_iff, not_or] at hk
    rw [insertMaxPerm_succ_castSucc_rDescentCount τ r k]
    simp only [hk.2, hk.1, ↓reduceIte, Nat.sub_zero]
    omega

/-- Inserting `Fin.last (m + 1)` at an active slot `p : Fin (m + 2)` increases `rMajorIndex r` by
the number of active slots strictly to the right of `p`. -/
theorem rMajorIndex_insertMaxPerm_of_isActiveInsertPos {m r : ℕ} (τ : Perm (Fin (m + 1)))
    (hr : 1 ≤ r) (hrn : r ≤ m + 1) {p : Fin (m + 2)} (hp : τ.IsActiveInsertPos r p) :
    (insertMaxPerm p τ).rMajorIndex r =
      τ.rMajorIndex r +
        (Finset.univ.filter fun q : Fin (m + 2) ↦ p < q ∧ τ.IsActiveInsertPos r q).card := by
  rw [rMajorIndex_def, rMajorIndex_def, rInversions_card_insertMaxPerm]
  refine Fin.lastCases (fun _ ↦ ?_) (fun q hq ↦ ?_) p hp
  · have hdes := (insertMaxPerm_last_rDescent_aux τ r).2
    have hinv :
        (∑ j : Fin (m + 1),
            if Fin.last (m + 1) ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [(Fin.castSucc_lt_last j).not_ge]
    have hgt :
        (Finset.univ.filter fun q : Fin (m + 2) ↦
            Fin.last (m + 1) < q ∧ τ.IsActiveInsertPos r q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hq'
      exact (Fin.le_last q).not_gt hq'.1
    rw [hdes, hinv, hgt]
    omega
  · refine Fin.cases (fun h0 ↦ ?_) (fun k hk ↦ ?_) q hq
    · rw [Fin.castSucc_zero] at h0 ⊢
      rw [isActiveInsertPos_zero_iff] at h0
      have hdes := (insertMaxPerm_zero_rDescent_aux τ r).2
      simp only [h0, ↓reduceIte, zero_add] at hdes
      have hinv :
          (∑ j : Fin (m + 1),
              if (0 : Fin (m + 2)) ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) =
            r - 1 := by
        simpa only [Fin.zero_le, true_and, Finset.card_filter] using card_filter_add_r_le τ hr hrn
      have hgt :
          (Finset.univ.filter fun q : Fin (m + 2) ↦
              (0 : Fin (m + 2)) < q ∧ τ.IsActiveInsertPos r q).card =
            τ.rDescentCount r + r - 1 := by
        have hcomp := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter (τ.IsActiveInsertPos r))
          (fun q : Fin (m + 2) ↦ (0 : Fin (m + 2)) < q)
        have hfilt1 :
            (Finset.univ.filter (τ.IsActiveInsertPos r)).filter (fun q ↦ (0 : Fin (m + 2)) < q) =
              Finset.univ.filter fun q : Fin (m + 2) ↦
                (0 : Fin (m + 2)) < q ∧ τ.IsActiveInsertPos r q := by
          ext x; simp [and_comm]
        have hfilt2 :
            (Finset.univ.filter (τ.IsActiveInsertPos r)).filter
                (fun q ↦ ¬ (0 : Fin (m + 2)) < q) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Fin.le_zero_iff,
            Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hx.symm ▸ (isActiveInsertPos_zero_iff τ r).mpr h0, hx⟩⟩
        rw [hfilt1, hfilt2, Finset.card_singleton, card_filter_isActiveInsertPos τ hr hrn] at hcomp
        omega
      rw [hdes, hinv, hgt]
      omega
    · rw [isActiveInsertPos_succ_castSucc_iff] at hk
      have hdes := insertMaxPerm_succ_castSucc_rDescentSet_sum τ r k
      have hgt := card_gt_isActiveInsertPos_succ_castSucc τ r k
      have hC_eq := sum_add_r_le_succ_castSucc τ r k
      rw [hdes, hC_eq, hgt]
      rcases hk with hdes_k | hC_k
      · have hnotC : ¬ m + 2 ≤ (τ k.succ : ℕ) + r := by
          have hlt : (τ k.castSucc : ℕ) < m + 1 := (τ k.castSucc).isLt
          omega
        have hk_le : (k : ℕ) + 1 ≤ ∑ i ∈ τ.rDescentSet r, ((i : ℕ) + 1) := by
          have hk_mem : k.castSucc ∈ τ.rDescentSet r :=
            (castSucc_mem_rDescentSet_iff τ r k).mpr hdes_k
          have hle := Finset.single_le_sum (s := τ.rDescentSet r)
            (f := fun i : Fin (m + 1) ↦ (i : ℕ) + 1) (fun _ _ ↦ Nat.zero_le _) hk_mem
          simpa only [Fin.val_castSucc] using hle
        simp only [hnotC, hdes_k, ↓reduceIte]
        omega
      · by_cases hdes_k : (τ k.succ : ℕ) + r ≤ (τ k.castSucc : ℕ)
        · have hlt : (τ k.castSucc : ℕ) < m + 1 := (τ k.castSucc).isLt
          omega
        · simp only [hC_k, hdes_k, ↓reduceIte, Nat.sub_zero]
          omega

private lemma val_add_card_gt_isActiveInsertPos {m r : ℕ} (τ : Perm (Fin (m + 1)))
    (hr : 1 ≤ r) (hrn : r ≤ m + 1) {p : Fin (m + 2)} (hp : ¬ τ.IsActiveInsertPos r p) :
    (p : ℕ) + (Finset.univ.filter fun q : Fin (m + 2) ↦ p < q ∧ τ.IsActiveInsertPos r q).card =
      (τ.rDescentCount r + r) +
        (Finset.univ.filter fun q : Fin (m + 2) ↦ q < p ∧ ¬ τ.IsActiveInsertPos r q).card := by
  have hlt_card : (p : ℕ) = (Finset.univ.filter fun q : Fin (m + 2) ↦ (q : ℕ) < p.val).card := by
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (le_of_lt p.isLt)]
  have hlt_split := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Fin (m + 2) ↦ q < p) (τ.IsActiveInsertPos r)
  have hlt_eq :
      (Finset.univ.filter fun q : Fin (m + 2) ↦ (q : ℕ) < p.val) =
        Finset.univ.filter fun q : Fin (m + 2) ↦ q < p := rfl
  have h1 :
      ((Finset.univ.filter fun q : Fin (m + 2) ↦ q < p).filter (τ.IsActiveInsertPos r)).card =
        (Finset.univ.filter fun q : Fin (m + 2) ↦ q < p ∧ τ.IsActiveInsertPos r q).card := by
    congr 1; ext q; simp
  have h2 :
      ((Finset.univ.filter fun q : Fin (m + 2) ↦ q < p).filter
          (fun q ↦ ¬ τ.IsActiveInsertPos r q)).card =
        (Finset.univ.filter fun q : Fin (m + 2) ↦ q < p ∧ ¬ τ.IsActiveInsertPos r q).card := by
    congr 1; ext q; simp
  have hact_split := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (τ.IsActiveInsertPos r)) (fun q : Fin (m + 2) ↦ q < p)
  have hact1 :
      ((Finset.univ.filter (τ.IsActiveInsertPos r)).filter (fun q ↦ q < p)).card =
        (Finset.univ.filter fun q : Fin (m + 2) ↦ q < p ∧ τ.IsActiveInsertPos r q).card := by
    congr 1; ext q; simp [and_comm]
  have hact2 :
      ((Finset.univ.filter (τ.IsActiveInsertPos r)).filter (fun q ↦ ¬ q < p)).card =
        (Finset.univ.filter fun q : Fin (m + 2) ↦ p < q ∧ τ.IsActiveInsertPos r q).card := by
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨hq, hle⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact ⟨hlt, hq⟩
      · exact absurd hq hp
    · rintro ⟨hlt, hq⟩
      exact ⟨hq, hlt.le⟩
  rw [hlt_eq, ← hlt_split, h1, h2] at hlt_card
  rw [card_filter_isActiveInsertPos τ hr hrn, hact1, hact2] at hact_split
  omega

/-- Inserting `Fin.last (m + 1)` at an inactive slot `p : Fin (m + 2)` increases `rMajorIndex r` by
`(τ.rDescentCount r + r)` plus the number of inactive slots strictly to the left of `p`. -/
theorem rMajorIndex_insertMaxPerm_of_not_isActiveInsertPos {m r : ℕ} (τ : Perm (Fin (m + 1)))
    (hr : 1 ≤ r) (hrn : r ≤ m + 1) {p : Fin (m + 2)} (hp : ¬ τ.IsActiveInsertPos r p) :
    (insertMaxPerm p τ).rMajorIndex r =
      τ.rMajorIndex r + (τ.rDescentCount r + r) +
        (Finset.univ.filter fun q : Fin (m + 2) ↦ q < p ∧ ¬ τ.IsActiveInsertPos r q).card := by
  rw [rMajorIndex_def, rMajorIndex_def, rInversions_card_insertMaxPerm]
  refine Fin.lastCases (fun h ↦ absurd (isActiveInsertPos_last τ r) h) (fun q hq ↦ ?_) p hp
  refine Fin.cases (fun h0 ↦ ?_) (fun k hk ↦ ?_) q hq
  · rw [Fin.castSucc_zero] at h0 ⊢
    rw [isActiveInsertPos_zero_iff] at h0
    have hdes := (insertMaxPerm_zero_rDescent_aux τ r).2
    simp only [h0, ↓reduceIte] at hdes
    have hinv :
        (∑ j : Fin (m + 1),
            if (0 : Fin (m + 2)) ≤ j.castSucc ∧ m + 2 ≤ (τ j : ℕ) + r then 1 else 0) =
          r - 1 := by
      simpa only [Fin.zero_le, true_and, Finset.card_filter] using card_filter_add_r_le τ hr hrn
    have hlt0 :
        (Finset.univ.filter fun q : Fin (m + 2) ↦
            q < (0 : Fin (m + 2)) ∧ ¬ τ.IsActiveInsertPos r q).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact (Fin.not_lt_zero x) hx.1
    rw [hdes, hinv, hlt0]
    omega
  · have hk' := hk
    rw [isActiveInsertPos_succ_castSucc_iff, not_or] at hk
    have hdes := insertMaxPerm_succ_castSucc_rDescentSet_sum τ r k
    have hgt := card_gt_isActiveInsertPos_succ_castSucc τ r k
    have hC_eq := sum_add_r_le_succ_castSucc τ r k
    have hval := val_add_card_gt_isActiveInsertPos τ hr hrn hk'
    rw [hdes, hC_eq]
    simp only [hk.2, hk.1, ↓reduceIte, Nat.sub_zero]
    have hval_k : (k.succ.castSucc : ℕ) = (k : ℕ) + 1 := rfl
    omega

end ActiveInsertPos

/-! ### Non-vacuity and concrete computational witnesses -/

section Witnesses

/-- Concrete computational witnesses on `Fin 3` and `Fin 4` at `r = 2` checking `insertMaxPerm`,
`IsActiveInsertPos`, `card_inversionsSet_insertMaxPerm`, and both active and inactive insertion
updates of `(rDescentCount, rMajorIndex)`. -/
theorem activeInsertion_witness :
    let τ : Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
    insertMaxPerm 1 τ 0 = 2 ∧
      insertMaxPerm 1 τ 1 = 3 ∧
      insertMaxPerm 1 τ 2 = 0 ∧
      insertMaxPerm 1 τ 3 = 1 ∧
      τ.IsActiveInsertPos 2 0 ∧
      τ.IsActiveInsertPos 2 1 ∧
      ¬ τ.IsActiveInsertPos 2 2 ∧
      τ.IsActiveInsertPos 2 3 ∧
      (insertMaxPerm 1 τ).inversionsSet.card = τ.inversionsSet.card + 2 ∧
      (insertMaxPerm 1 τ).rDescentCount 2 = τ.rDescentCount 2 ∧
      (insertMaxPerm 1 τ).rMajorIndex 2 = τ.rMajorIndex 2 + 1 ∧
      (insertMaxPerm 2 τ).inversionsSet.card = τ.inversionsSet.card + 1 ∧
      (insertMaxPerm 2 τ).rDescentCount 2 = τ.rDescentCount 2 + 1 ∧
      (insertMaxPerm 2 τ).rMajorIndex 2 = τ.rMajorIndex 2 + (τ.rDescentCount 2 + 2) := by
  dsimp only
  simp only [card_inversionsSet_eq_card_filter, rMajorIndex_def, rInversions_eq_filter]
  decide

end Witnesses

end Equiv.Perm
