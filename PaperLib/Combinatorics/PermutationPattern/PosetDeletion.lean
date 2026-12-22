module

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.PermutationPattern.PosetPattern

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Permutation Deletion, Subset Erasure, Inclusion–Exclusion, and Block Standardization

Structural operations on permutations used in partially ordered pattern avoidance:
single-position and single-value deletion/insertion equivalences
(`Equiv.Perm.deletePos`, `Equiv.Perm.deleteVal`, `Equiv.Perm.insertPosVal`,
`Equiv.Perm.deletePosEquiv`, `Equiv.Perm.deleteValEquiv`), arbitrary value-subset erasure
(`Equiv.Perm.eraseValues`, `Equiv.Perm.eraseValuesEquiv`,
`PosetPattern.card_avoidFinset_filter_mem`), finite inclusion–exclusion
(`Finset.card_filter_forall_not_mem`, `Finset.card_filter_eq_sum_powerset_nonempty`,
`Finset.card_filter_eq_sum_Icc_choose`), and contiguous block standardization bridges
(`Equiv.Perm.AvoidsPosetPattern.blockStandardize`,
`PosetPattern.card_filter_blockStandardize_two`).

## Main declarations

- `Equiv.Perm.deletePos`, `Equiv.Perm.deleteVal`, `Equiv.Perm.insertPosVal`,
  `Equiv.Perm.deletePosEquiv`, `Equiv.Perm.deleteValEquiv`: computable deletion and insertion of a
  single element in `Equiv.Perm (Fin (n + 1))`, preserving relative order and POP avoidance.
- `Equiv.Perm.eraseValues`, `Equiv.Perm.eraseValuesPos`, `Equiv.Perm.eraseValuesEquiv`,
  `Equiv.Perm.AvoidsPosetPattern.eraseValues`, `PosetPattern.card_avoidFinset_filter_mem`:
  simultaneous erasure of a prescribed finset of values and exact descending-factorial counting
  equivalence.
- `Finset.card_filter_forall_not_mem`, `Finset.card_filter_eq_sum_powerset_nonempty`,
  `Finset.card_filter_eq_sum_Icc_choose`: general and symmetric finite inclusion–exclusion over
  `L.powerset`.
- `Equiv.Perm.blockStandardize_blockStandardize`,
  `Equiv.Perm.containsPosetPattern_blockStandardize_zero_iff`,
  `Equiv.Perm.AvoidsPosetPattern.blockStandardize`, `PosetPattern.card_filter_blockStandardize_two`:
  bridges between POP containment/avoidance and `Equiv.Perm.blockStandardize`.

## References

* Sergey Kitaev, Artem Pyatkin, *On permutations avoiding partially ordered patterns defined by
  bipartite graphs*, arXiv:2204.08936 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

section SingleDeletion

private def removeGap {n : ℕ} (i x : Fin (n + 1)) (hx : x ≠ i) : Fin n :=
  if h : x < i then ⟨x.val, by
    have : x.val < i.val := h
    have := i.isLt
    omega⟩
  else ⟨x.val - 1, by
    have : i.val ≤ x.val := Nat.le_of_not_lt h
    have hne : x.val ≠ i.val := fun hval ↦ hx (Fin.ext hval)
    have := x.isLt
    omega⟩

private lemma removeGap_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    removeGap i (i.succAbove j) (Fin.succAbove_ne i j) = j := by
  ext
  by_cases hij : j.castSucc < i
  · have hi : i.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt i j hij
    simp [removeGap, hi, hij]
  · have hle : i ≤ j.castSucc := not_lt.mp hij
    have hi : i.succAbove j = j.succ := Fin.succAbove_of_le_castSucc i j hle
    have hnot : ¬ j.succ < i := not_lt.mpr (le_trans hle (Fin.castSucc_le_succ j))
    simp [removeGap, hi, hnot]

private lemma succAbove_removeGap {n : ℕ} {i x : Fin (n + 1)} (hx : x ≠ i) :
    i.succAbove (removeGap i x hx) = x := by
  ext
  simp only [removeGap, Fin.succAbove]
  have hxne : x.val ≠ i.val := fun h ↦ hx (Fin.ext h)
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; rw [Fin.lt_def] at h1 h2; simp only [Fin.val_castSucc] at h2; omega
  · exfalso; rw [Fin.lt_def] at h1 h2; simp only [Fin.val_castSucc] at h2; omega
  · have : i.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hxne)
    simp only [Fin.val_succ]
    omega

private lemma removeGap_proof_irrel {n : ℕ} (i a b : Fin (n + 1)) (ha : a ≠ i) (hb : b ≠ i)
    (hab : a = b) : removeGap i a ha = removeGap i b hb := by
  subst hab
  rfl

private lemma symm_succAbove_ne {n : ℕ} (ω : Perm (Fin (n + 1))) (i : Fin (n + 1)) (j : Fin n) :
    ω (i.succAbove j) ≠ ω i :=
  fun h ↦ Fin.succAbove_ne i j (ω.injective h)

private lemma symm_succAbove_ne_self {n : ℕ} (ω : Perm (Fin (n + 1))) (i : Fin (n + 1))
    (k : Fin n) :
    ω.symm ((ω i).succAbove k) ≠ i := by
  intro h
  have := congrArg ω h
  rw [Equiv.apply_symm_apply] at this
  exact Fin.succAbove_ne (ω i) k this

/-- Delete position `i` (and its value `ω i`) from a permutation `ω : Perm (Fin (n + 1))`,
standardizing the remaining `n` entries into `Perm (Fin n)`. -/
def deletePos {n : ℕ} (ω : Perm (Fin (n + 1))) (i : Fin (n + 1)) : Perm (Fin n) where
  toFun j := removeGap (ω i) (ω (i.succAbove j)) (symm_succAbove_ne ω i j)
  invFun k := removeGap i (ω.symm ((ω i).succAbove k)) (symm_succAbove_ne_self ω i k)
  left_inv j := by
    dsimp only
    have hs : ω.symm ((ω i).succAbove (removeGap (ω i) (ω (i.succAbove j))
        (symm_succAbove_ne ω i j))) = i.succAbove j := by
      rw [succAbove_removeGap, Equiv.symm_apply_apply]
    exact (removeGap_proof_irrel i _ _ _ (Fin.succAbove_ne i j) hs).trans
      (removeGap_succAbove i j)
  right_inv k := by
    dsimp only
    have hs : ω (i.succAbove (removeGap i (ω.symm ((ω i).succAbove k))
        (symm_succAbove_ne_self ω i k))) = (ω i).succAbove k := by
      rw [succAbove_removeGap, Equiv.apply_symm_apply]
    exact (removeGap_proof_irrel (ω i) _ _ _ (Fin.succAbove_ne (ω i) k) hs).trans
      (removeGap_succAbove (ω i) k)

@[simp, grind =] theorem succAbove_deletePos {n : ℕ} (ω : Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (j : Fin n) :
    (ω i).succAbove (ω.deletePos i j) = ω (i.succAbove j) :=
  succAbove_removeGap (symm_succAbove_ne ω i j)

@[simp, grind =] theorem symm_succAbove_deletePos_symm {n : ℕ} (ω : Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (k : Fin n) :
    i.succAbove ((ω.deletePos i).symm k) = ω.symm ((ω i).succAbove k) :=
  succAbove_removeGap (symm_succAbove_ne_self ω i k)

@[simp, grind =] theorem deletePos_lt_iff {n : ℕ} (ω : Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (j₁ j₂ : Fin n) :
    ω.deletePos i j₁ < ω.deletePos i j₂ ↔ ω (i.succAbove j₁) < ω (i.succAbove j₂) := by
  rw [← (Fin.strictMono_succAbove (ω i)).lt_iff_lt, succAbove_deletePos, succAbove_deletePos]

/-- Pointwise natural-number value formula for `ω.deletePos i j`. -/
theorem val_deletePos {n : ℕ} (ω : Perm (Fin (n + 1))) (i : Fin (n + 1)) (j : Fin n) :
    (ω.deletePos i j).val =
      let w := (ω (i.succAbove j)).val
      if w < (ω i).val then w else w - 1 := by
  have hs := congrArg Fin.val (succAbove_deletePos ω i j)
  dsimp only
  by_cases hlt : (ω.deletePos i j).castSucc < ω i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt] at hs
    have hlt_val : (ω.deletePos i j).val < (ω i).val := hlt
    rw [ite_eq_left (by rw [← hs]; exact hlt_val), ← hs]; rfl
  · have hle : ω i ≤ (ω.deletePos i j).castSucc := not_lt.mp hlt
    rw [Fin.succAbove_of_le_castSucc _ _ hle] at hs
    have hle_val : (ω i).val ≤ (ω.deletePos i j).val := hle
    simp only [Fin.val_succ] at hs
    rw [ite_eq_right (by omega)]
    omega

/-- Deleting the last position of `ω : Perm (Fin (n + 1))` yields its prefix standardization
`ω.blockStandardize 0 n (by omega)`. -/
theorem deletePos_last_eq_blockStandardize {n : ℕ} (ω : Perm (Fin (n + 1))) :
    ω.deletePos (Fin.last n) = ω.blockStandardize 0 n (by omega) := by
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
  rw [deletePos_lt_iff, blockStandardize_lt_iff, Fin.succAbove_last]
  exact iff_of_eq (congrArg₂ (· < ·)
    (congrArg ω (Fin.ext (Nat.zero_add i.val).symm))
    (congrArg ω (Fin.ext (Nat.zero_add j.val).symm)))

/-- Deleting position `0` of `ω : Perm (Fin (n + 1))` yields its suffix standardization
`ω.blockStandardize 1 n (by omega)`. -/
theorem deletePos_zero_eq_blockStandardize {n : ℕ} (ω : Perm (Fin (n + 1))) :
    ω.deletePos 0 = ω.blockStandardize 1 n (by omega) := by
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
  rw [deletePos_lt_iff, blockStandardize_lt_iff, Fin.succAbove_zero]
  exact iff_of_eq (congrArg₂ (· < ·)
    (congrArg ω (Fin.ext (Nat.add_comm i.val 1)))
    (congrArg ω (Fin.ext (Nat.add_comm j.val 1))))

/-- Delete value `v` (located at position `ω.symm v`) from `ω : Perm (Fin (n + 1))`,
standardizing the remaining `n` entries into `Perm (Fin n)`. -/
def deleteVal {n : ℕ} (ω : Perm (Fin (n + 1))) (v : Fin (n + 1)) : Perm (Fin n) :=
  ω.deletePos (ω.symm v)

theorem deleteVal_def {n : ℕ} (ω : Perm (Fin (n + 1))) (v : Fin (n + 1)) :
    ω.deleteVal v = ω.deletePos (ω.symm v) := by
  rfl

@[simp, grind =] theorem succAbove_deleteVal {n : ℕ} (ω : Perm (Fin (n + 1)))
    (v : Fin (n + 1)) (j : Fin n) :
    v.succAbove (ω.deleteVal v j) = ω ((ω.symm v).succAbove j) := by
  rw [deleteVal_def, ← succAbove_deletePos ω (ω.symm v) j, Equiv.apply_symm_apply]

@[simp, grind =] theorem symm_succAbove_deleteVal_symm {n : ℕ} (ω : Perm (Fin (n + 1)))
    (v : Fin (n + 1)) (k : Fin n) :
    (ω.symm v).succAbove ((ω.deleteVal v).symm k) = ω.symm (v.succAbove k) := by
  rw [deleteVal_def, symm_succAbove_deletePos_symm, Equiv.apply_symm_apply]

@[simp, grind =] theorem deleteVal_lt_iff {n : ℕ} (ω : Perm (Fin (n + 1)))
    (v : Fin (n + 1)) (j₁ j₂ : Fin n) :
    ω.deleteVal v j₁ < ω.deleteVal v j₂ ↔
      ω ((ω.symm v).succAbove j₁) < ω ((ω.symm v).succAbove j₂) := by
  rw [← (Fin.strictMono_succAbove v).lt_iff_lt, succAbove_deleteVal, succAbove_deleteVal]

/-- Insert value `v` at position `i` into a permutation `π : Perm (Fin n)`, shifting positions
above `i` and values above `v` to produce a permutation in `Perm (Fin (n + 1))`. -/
def insertPosVal {n : ℕ} (i v : Fin (n + 1)) (π : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun x := if hx : x = i then v else v.succAbove (π (removeGap i x hx))
  invFun y := if hy : y = v then i else i.succAbove (π.symm (removeGap v y hy))
  left_inv x := by
    dsimp only
    by_cases hx : x = i
    · simp [hx]
    · have hne : v.succAbove (π (removeGap i x hx)) ≠ v := Fin.succAbove_ne v _
      rw [dite_eq_right hx, dite_eq_right hne, removeGap_succAbove, Equiv.symm_apply_apply]
      exact succAbove_removeGap hx
  right_inv y := by
    dsimp only
    by_cases hy : y = v
    · simp [hy]
    · have hne : i.succAbove (π.symm (removeGap v y hy)) ≠ i := Fin.succAbove_ne i _
      rw [dite_eq_right hy, dite_eq_right hne, removeGap_succAbove, Equiv.apply_symm_apply]
      exact succAbove_removeGap hy

@[simp, grind =] theorem insertPosVal_self {n : ℕ} (i v : Fin (n + 1)) (π : Perm (Fin n)) :
    insertPosVal i v π i = v := by
  simp [insertPosVal]

@[simp, grind =] theorem insertPosVal_succAbove {n : ℕ} (i v : Fin (n + 1))
    (π : Perm (Fin n)) (j : Fin n) :
    insertPosVal i v π (i.succAbove j) = v.succAbove (π j) := by
  change (if h : i.succAbove j = i then v else v.succAbove (π (removeGap i (i.succAbove j) h))) = _
  rw [dite_eq_right (Fin.succAbove_ne i j), removeGap_succAbove]

@[simp, grind =] theorem insertPosVal_symm_self {n : ℕ} (i v : Fin (n + 1))
    (π : Perm (Fin n)) :
    (insertPosVal i v π).symm v = i :=
  (insertPosVal i v π).symm_apply_eq.mpr (insertPosVal_self i v π).symm

@[simp, grind =] theorem insertPosVal_symm_succAbove {n : ℕ} (i v : Fin (n + 1))
    (π : Perm (Fin n)) (k : Fin n) :
    (insertPosVal i v π).symm (v.succAbove k) = i.succAbove (π.symm k) :=
  (insertPosVal i v π).symm_apply_eq.mpr (by rw [insertPosVal_succAbove, Equiv.apply_symm_apply])

@[simp, grind =] theorem deletePos_insertPosVal {n : ℕ} (i v : Fin (n + 1))
    (π : Perm (Fin n)) :
    (insertPosVal i v π).deletePos i = π := by
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun j₁ j₂ ↦ ?_
  rw [deletePos_lt_iff, insertPosVal_succAbove, insertPosVal_succAbove,
    (Fin.strictMono_succAbove v).lt_iff_lt]

@[simp, grind =] theorem deleteVal_insertPosVal {n : ℕ} (i v : Fin (n + 1))
    (π : Perm (Fin n)) :
    (insertPosVal i v π).deleteVal v = π := by
  rw [deleteVal_def, insertPosVal_symm_self, deletePos_insertPosVal]

@[simp, grind =] theorem insertPosVal_deletePos {n : ℕ} (ω : Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    insertPosVal i (ω i) (ω.deletePos i) = ω := by
  ext x
  by_cases hx : x = i
  · subst hx; simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [insertPosVal_succAbove, succAbove_deletePos]

@[simp, grind =] theorem insertPosVal_deleteVal {n : ℕ} (ω : Perm (Fin (n + 1)))
    (v : Fin (n + 1)) :
    insertPosVal (ω.symm v) v (ω.deleteVal v) = ω := by
  have h := insertPosVal_deletePos ω (ω.symm v)
  simpa only [Equiv.apply_symm_apply, deleteVal_def] using h

/-- Equivalence decomposing `Perm (Fin (n + 1))` by deleting the entry at position `i` together
with recording its value `ω i`. -/
def deletePosEquiv (n : ℕ) (i : Fin (n + 1)) :
    Perm (Fin (n + 1)) ≃ Perm (Fin n) × Fin (n + 1) where
  toFun ω := (ω.deletePos i, ω i)
  invFun p := insertPosVal i p.2 p.1
  left_inv ω := insertPosVal_deletePos ω i
  right_inv p := Prod.ext (deletePos_insertPosVal i p.2 p.1) (insertPosVal_self i p.2 p.1)

@[simp] theorem deletePosEquiv_apply {n : ℕ} (i : Fin (n + 1)) (ω : Perm (Fin (n + 1))) :
    deletePosEquiv n i ω = (ω.deletePos i, ω i) := by
  rfl

@[simp] theorem deletePosEquiv_symm_apply {n : ℕ} (i : Fin (n + 1))
    (x : Perm (Fin n) × Fin (n + 1)) :
    (deletePosEquiv n i).symm x = insertPosVal i x.2 x.1 := by
  rfl

/-- Equivalence decomposing `Perm (Fin (n + 1))` by deleting value `v` together with recording
its position `ω.symm v`. -/
def deleteValEquiv (n : ℕ) (v : Fin (n + 1)) :
    Perm (Fin (n + 1)) ≃ Perm (Fin n) × Fin (n + 1) where
  toFun ω := (ω.deleteVal v, ω.symm v)
  invFun p := insertPosVal p.2 v p.1
  left_inv ω := insertPosVal_deleteVal ω v
  right_inv p := Prod.ext (deleteVal_insertPosVal p.2 v p.1) (insertPosVal_symm_self p.2 v p.1)

@[simp] theorem deleteValEquiv_apply {n : ℕ} (v : Fin (n + 1)) (ω : Perm (Fin (n + 1))) :
    deleteValEquiv n v ω = (ω.deleteVal v, ω.symm v) := by
  rfl

@[simp] theorem deleteValEquiv_symm_apply {n : ℕ} (v : Fin (n + 1))
    (x : Perm (Fin n) × Fin (n + 1)) :
    (deleteValEquiv n v).symm x = insertPosVal x.2 v x.1 := by
  rfl

/-- Lifting POP containment across single-position deletion. -/
theorem ContainsPosetPattern.of_deletePos {n : ℕ} {ω : Perm (Fin (n + 1))} {p : PosetPattern}
    (i : Fin (n + 1)) (h : (ω.deletePos i).ContainsPosetPattern p) :
    ω.ContainsPosetPattern p := by
  rw [containsPosetPattern_iff] at h ⊢
  rcases h with ⟨e, he⟩
  rw [PosetPattern.isEmbedding_def] at he
  refine ⟨e.trans (Fin.succAboveOrderEmb i), ?_⟩
  rw [PosetPattern.isEmbedding_def]
  intro a b hab
  simpa only [RelEmbedding.coe_trans, Function.comp_apply, Fin.coe_succAboveOrderEmb,
    ← deletePos_lt_iff] using he a b hab

/-- Deleting a position preserves POP avoidance. -/
theorem AvoidsPosetPattern.deletePos {n : ℕ} {ω : Perm (Fin (n + 1))} {p : PosetPattern}
    (i : Fin (n + 1)) (h : ω.AvoidsPosetPattern p) :
    (ω.deletePos i).AvoidsPosetPattern p := by
  rw [avoidsPosetPattern_iff] at h ⊢
  exact fun hc ↦ h (hc.of_deletePos i)

/-- Lifting POP containment across single-value deletion. -/
theorem ContainsPosetPattern.of_deleteVal {n : ℕ} {ω : Perm (Fin (n + 1))} {p : PosetPattern}
    (v : Fin (n + 1)) (h : (ω.deleteVal v).ContainsPosetPattern p) :
    ω.ContainsPosetPattern p :=
  (deleteVal_def ω v ▸ h).of_deletePos (ω.symm v)

/-- Deleting a value preserves POP avoidance. -/
theorem AvoidsPosetPattern.deleteVal {n : ℕ} {ω : Perm (Fin (n + 1))} {p : PosetPattern}
    (v : Fin (n + 1)) (h : ω.AvoidsPosetPattern p) :
    (ω.deleteVal v).AvoidsPosetPattern p := by
  rw [deleteVal_def]
  exact h.deletePos (ω.symm v)

end SingleDeletion

section SubsetErasure

/-- The finset of positions in `ω : Perm (Fin n)` whose values lie outside `V`. -/
def eraseValuesPosSet {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ω i ∉ V

@[simp] theorem mem_eraseValuesPosSet {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n))
    (i : Fin n) :
    i ∈ ω.eraseValuesPosSet V ↔ ω i ∉ V := by
  simp [eraseValuesPosSet]

/-- Number of positions in `ω` whose values lie outside `V`. -/
theorem card_eraseValuesPosSet {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n)) :
    (ω.eraseValuesPosSet V).card = n - V.card := by
  have hbij : (ω.eraseValuesPosSet V).card = (Vᶜ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun i _ ↦ ω i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ ω.injective h)
      (fun v hv ↦ ⟨ω.symm v, ?_, ω.apply_symm_apply v⟩)
    · simpa only [Finset.mem_compl, ← mem_eraseValuesPosSet] using hi
    · simpa only [mem_eraseValuesPosSet, Equiv.apply_symm_apply, ← Finset.mem_compl] using hv
  rw [hbij, Finset.card_compl, Fintype.card_fin]

private lemma card_compl_fin {n : ℕ} (S : Finset (Fin n)) : Sᶜ.card = n - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

private lemma coe_orderIsoOfFin_congr {n k : ℕ} {A B : Finset (Fin n)} (hAB : A = B)
    (hA : A.card = k) (hB : B.card = k) (j : Fin k) :
    (A.orderIsoOfFin hA j : Fin n) = (B.orderIsoOfFin hB j : Fin n) := by
  cases hAB; rfl

private lemma orderIsoOfFin_symm_congr {n k : ℕ} {A B : Finset (Fin n)} (hAB : A = B)
    (hA : A.card = k) (hB : B.card = k) (x : Fin n) (hxA : x ∈ A) (hxB : x ∈ B) :
    (A.orderIsoOfFin hA).symm ⟨x, hxA⟩ = (B.orderIsoOfFin hB).symm ⟨x, hxB⟩ := by
  cases hAB; rfl

/-- Strictly increasing position map indexing the entries of `ω` whose values lie outside `V`. -/
def eraseValuesPos {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n)) :
    Fin (n - V.card) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ((ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V) j : Fin n))
    fun _ _ hij ↦ ((ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V)).lt_iff_lt.mpr
      hij

theorem eraseValuesPos_apply {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n))
    (j : Fin (n - V.card)) :
    ω.eraseValuesPos V j =
      ((ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V) j : Fin n) := by
  rfl

/-- Every position in the image of `eraseValuesPos` carries a value outside `V`. -/
theorem apply_eraseValuesPos_notMem {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n))
    (j : Fin (n - V.card)) :
    ω (ω.eraseValuesPos V j) ∉ V :=
  (mem_eraseValuesPosSet ω V _).mp
    ((ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V) j).property

/-- Erase all values in `V` from `ω : Perm (Fin n)`, standardizing the remaining `n - V.card`
entries into `Perm (Fin (n - V.card))`. -/
def eraseValues {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n)) : Perm (Fin (n - V.card)) :=
  let posIso := (ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V)
  let valIso := (Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V)
  { toFun := fun j ↦ valIso.symm ⟨ω (posIso j : Fin n),
      Finset.mem_compl.mpr ((mem_eraseValuesPosSet ω V _).mp (posIso j).property)⟩
    invFun := fun k ↦ posIso.symm ⟨ω.symm (valIso k : Fin n),
      (mem_eraseValuesPosSet ω V _).mpr
        (by rw [Equiv.apply_symm_apply]; exact Finset.mem_compl.mp (valIso k).property)⟩
    left_inv := fun j ↦ by
      dsimp only
      have hsub :
          (⟨ω.symm (valIso (valIso.symm ⟨ω (posIso j : Fin n),
              Finset.mem_compl.mpr ((mem_eraseValuesPosSet ω V _).mp
                  (posIso j).property)⟩) : Fin n),
            (mem_eraseValuesPosSet ω V _).mpr (by
              rw [Equiv.apply_symm_apply]
              exact Finset.mem_compl.mp (valIso _).property)⟩ :
            ω.eraseValuesPosSet V) = posIso j := by
        apply Subtype.ext
        dsimp only
        rw [OrderIso.apply_symm_apply, Equiv.symm_apply_apply]
      rw [hsub, OrderIso.symm_apply_apply]
    right_inv := fun k ↦ by
      dsimp only
      have hsub :
          (⟨ω (posIso (posIso.symm ⟨ω.symm (valIso k : Fin n),
              (mem_eraseValuesPosSet ω V _).mpr (by
                rw [Equiv.apply_symm_apply]
                exact Finset.mem_compl.mp (valIso k).property)⟩) : Fin n),
            Finset.mem_compl.mpr ((mem_eraseValuesPosSet ω V _).mp (posIso _).property)⟩ :
            (Vᶜ : Finset (Fin n))) = valIso k := by
        apply Subtype.ext
        dsimp only
        rw [OrderIso.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hsub, OrderIso.symm_apply_apply] }

@[simp, grind =] theorem eraseValues_lt_iff {n : ℕ} (ω : Perm (Fin n)) (V : Finset (Fin n))
    (j₁ j₂ : Fin (n - V.card)) :
    ω.eraseValues V j₁ < ω.eraseValues V j₂ ↔
      ω (ω.eraseValuesPos V j₁) < ω (ω.eraseValuesPos V j₂) := by
  let valIso := (Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V)
  change valIso.symm _ < valIso.symm _ ↔ _
  rw [valIso.symm.lt_iff_lt]
  rfl

/-- Lifting POP containment across value-subset erasure. -/
theorem ContainsPosetPattern.of_eraseValues {n : ℕ} {ω : Perm (Fin n)} {V : Finset (Fin n)}
    {p : PosetPattern} (h : (ω.eraseValues V).ContainsPosetPattern p) :
    ω.ContainsPosetPattern p := by
  rw [containsPosetPattern_iff] at h ⊢
  rcases h with ⟨e, he⟩
  rw [PosetPattern.isEmbedding_def] at he
  refine ⟨e.trans (ω.eraseValuesPos V), ?_⟩
  rw [PosetPattern.isEmbedding_def]
  intro a b hab
  simpa only [RelEmbedding.coe_trans, Function.comp_apply, ← eraseValues_lt_iff] using he a b hab

/-- Simultaneous erasure of a subset of values `V` preserves POP avoidance. -/
theorem AvoidsPosetPattern.eraseValues {n : ℕ} {ω : Perm (Fin n)} (V : Finset (Fin n))
    {p : PosetPattern} (h : ω.AvoidsPosetPattern p) :
    (ω.eraseValues V).AvoidsPosetPattern p := by
  rw [avoidsPosetPattern_iff] at h ⊢
  exact fun hc ↦ h hc.of_eraseValues

private lemma card_image_sub_embedding {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) :
    (Finset.univ.image pos).card = V.card := by
  rw [Finset.card_image_of_injective _ pos.injective, Finset.card_univ, Fintype.card_coe]

private lemma card_compl_image_sub_embedding {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) :
    ((Finset.univ.image pos)ᶜ : Finset (Fin n)).card = n - V.card := by
  rw [card_compl_fin, card_image_sub_embedding]

/-- Reconstruct an `n`-permutation from the standardized remainder `π : Perm (Fin (n - V.card))`
and an injective placement `pos : {v : Fin n // v ∈ V} ↪ Fin n` of the values in `V`. -/
noncomputable def insertValues {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) (π : Perm (Fin (n - V.card))) : Perm (Fin n) :=
  let img := Finset.univ.image pos
  let posIso := (imgᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_image_sub_embedding V pos)
  let valIso := (Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V)
  Equiv.ofBijective
    (fun x ↦ if hx : x ∈ img then (Classical.choose (Finset.mem_image.mp hx)).val
      else (valIso (π (posIso.symm ⟨x, Finset.mem_compl.mpr hx⟩)) : Fin n))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      by_cases hx : x ∈ img <;> by_cases hy : y ∈ img
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have hx' := Classical.choose_spec (Finset.mem_image.mp hx)
        have hy' := Classical.choose_spec (Finset.mem_image.mp hy)
        have hsub : Classical.choose (Finset.mem_image.mp hx) =
            Classical.choose (Finset.mem_image.mp hy) := Subtype.ext hxy
        rw [← hx'.2, ← hy'.2, hsub]
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have hv : (Classical.choose (Finset.mem_image.mp hx)).val ∈ V :=
          (Classical.choose (Finset.mem_image.mp hx)).property
        have hn : (valIso (π (posIso.symm ⟨y, Finset.mem_compl.mpr hy⟩)) : Fin n) ∉ V :=
          Finset.mem_compl.mp (valIso _).property
        exact absurd (hxy ▸ hv) hn
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have hv : (Classical.choose (Finset.mem_image.mp hy)).val ∈ V :=
          (Classical.choose (Finset.mem_image.mp hy)).property
        have hn : (valIso (π (posIso.symm ⟨x, Finset.mem_compl.mpr hx⟩)) : Fin n) ∉ V :=
          Finset.mem_compl.mp (valIso _).property
        exact absurd (hxy.symm ▸ hv) hn
      · simp only [hx, hy, ↓reduceDIte] at hxy
        have hs := posIso.symm.injective (π.injective (valIso.injective (Subtype.ext hxy)))
        exact congrArg Subtype.val hs,
      rfl⟩)

@[simp] theorem insertValues_pos {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) (π : Perm (Fin (n - V.card)))
    (v : {v : Fin n // v ∈ V}) :
    insertValues V pos π (pos v) = v.val := by
  have hx : pos v ∈ Finset.univ.image pos := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  change (if h : pos v ∈ Finset.univ.image pos then
    (Classical.choose (Finset.mem_image.mp h)).val else _) = v.val
  simp only [hx, ↓reduceDIte]
  exact congrArg Subtype.val
    (pos.injective (Classical.choose_spec (Finset.mem_image.mp hx)).2)

@[simp] theorem insertValues_symm_pos {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) (π : Perm (Fin (n - V.card)))
    (v : {v : Fin n // v ∈ V}) :
    (insertValues V pos π).symm v.val = pos v :=
  (insertValues V pos π).symm_apply_eq.mpr (insertValues_pos V pos π v).symm

private lemma eraseValuesPosSet_insertValues {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) (π : Perm (Fin (n - V.card))) :
    (insertValues V pos π).eraseValuesPosSet V = (Finset.univ.image pos)ᶜ := by
  ext x
  rw [mem_eraseValuesPosSet, Finset.mem_compl]
  by_cases hx : x ∈ Finset.univ.image pos
  · constructor
    · intro hnot
      rcases Finset.mem_image.mp hx with ⟨v, _, hvx⟩
      rw [← hvx, insertValues_pos] at hnot
      exact absurd v.property hnot
    · intro hnx; exact absurd hx hnx
  · refine ⟨fun _ ↦ hx, fun _ ↦ ?_⟩
    change (if h : x ∈ Finset.univ.image pos then _ else
      ((Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V) _ : Fin n)) ∉ V
    rw [dite_eq_right hx]
    exact Finset.mem_compl.mp ((Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V) _).property

@[simp] theorem eraseValues_insertValues {n : ℕ} (V : Finset (Fin n))
    (pos : {v : Fin n // v ∈ V} ↪ Fin n) (π : Perm (Fin (n - V.card))) :
    (insertValues V pos π).eraseValues V = π := by
  symm
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun j₁ j₂ ↦ ?_
  rw [eraseValues_lt_iff]
  let img := Finset.univ.image pos
  have hset : (insertValues V pos π).eraseValuesPosSet V = imgᶜ :=
    eraseValuesPosSet_insertValues V pos π
  let posIso := (imgᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_image_sub_embedding V pos)
  let valIso := (Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V)
  have heq : ∀ j : Fin (n - V.card),
      (insertValues V pos π).eraseValuesPos V j = (posIso j : Fin n) := fun j ↦ by
    rw [eraseValuesPos_apply]
    exact coe_orderIsoOfFin_congr hset _ _ j
  have hnot : ∀ j : Fin (n - V.card), (posIso j : Fin n) ∉ img := fun j ↦
    Finset.mem_compl.mp (posIso j).property
  have hval : ∀ j : Fin (n - V.card),
      insertValues V pos π ((insertValues V pos π).eraseValuesPos V j) = (valIso (π j) : Fin n) :=
    fun j ↦ by
    rw [heq j]
    change (if h : (posIso j : Fin n) ∈ img then _
      else (valIso (π (posIso.symm ⟨(posIso j : Fin n), Finset.mem_compl.mpr h⟩)) : Fin n)) = _
    rw [dite_eq_right (hnot j)]
    have hsub : (⟨(posIso j : Fin n), Finset.mem_compl.mpr (hnot j)⟩ : ↥(imgᶜ : Finset (Fin n))) =
        posIso j := rfl
    rw [hsub, OrderIso.symm_apply_apply]
  have hlt_sub : ∀ u v : ↥(Vᶜ : Finset (Fin n)), (u : Fin n) < (v : Fin n) ↔ u < v :=
    fun _ _ ↦ Iff.rfl
  rw [hval j₁, hval j₂, hlt_sub, valIso.lt_iff_lt]

@[simp] theorem insertValues_eraseValues {n : ℕ} (V : Finset (Fin n)) (ω : Perm (Fin n)) :
    insertValues V
      ⟨fun v ↦ ω.symm v.val, fun _ _ h ↦ Subtype.ext (ω.symm.injective h)⟩
      (ω.eraseValues V) = ω := by
  let pos : {v : Fin n // v ∈ V} ↪ Fin n :=
    ⟨fun v ↦ ω.symm v.val, fun _ _ h ↦ Subtype.ext (ω.symm.injective h)⟩
  let img := Finset.univ.image pos
  have himg_iff : ∀ x : Fin n, x ∈ img ↔ ω x ∈ V := fun x ↦ by
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ by
        change ω.symm v = x at hvx
        rw [← hvx, Equiv.apply_symm_apply]; exact hv,
      fun hx ↦ ⟨ω x, hx, ω.symm_apply_apply x⟩⟩
  have hset : ω.eraseValuesPosSet V = imgᶜ := by
    ext x; rw [mem_eraseValuesPosSet, Finset.mem_compl, himg_iff]
  let posIso := (imgᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_image_sub_embedding V pos)
  let valIso := (Vᶜ : Finset (Fin n)).orderIsoOfFin (card_compl_fin V)
  ext x
  by_cases hx : x ∈ img
  · rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    rw [insertValues_pos]
    have hpos : pos v = ω.symm v.val := rfl
    rw [hpos, Equiv.apply_symm_apply]
  · have hcoe :
        insertValues V pos (ω.eraseValues V) x =
          if h : x ∈ img then (Classical.choose (Finset.mem_image.mp h)).val
          else (valIso ((ω.eraseValues V) (posIso.symm ⟨x, Finset.mem_compl.mpr h⟩)) : Fin n) :=
      rfl
    rw [hcoe, dite_eq_right hx]
    have hxset : x ∈ ω.eraseValuesPosSet V := (hset ▸ Finset.mem_compl.mpr hx)
    let j : Fin (n - V.card) :=
      ((ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V)).symm ⟨x, hxset⟩
    have hj : j = posIso.symm ⟨x, Finset.mem_compl.mpr hx⟩ :=
      orderIsoOfFin_symm_congr hset _ _ x hxset (Finset.mem_compl.mpr hx)
    rw [← hj]
    dsimp only [eraseValues, Equiv.coe_fn_mk]
    rw [OrderIso.apply_symm_apply]
    change (ω ((ω.eraseValuesPosSet V).orderIsoOfFin (card_eraseValuesPosSet ω V) j : Fin n)).val =
      (ω x).val
    simp only [j, OrderIso.apply_symm_apply]

/-- Equivalence decomposing `Perm (Fin n)` into the standardized permutation after erasing values
in `V` and the injective position placement of `V`. -/
noncomputable def eraseValuesEquiv (n : ℕ) (V : Finset (Fin n)) :
    Perm (Fin n) ≃ Perm (Fin (n - V.card)) × ({v : Fin n // v ∈ V} ↪ Fin n) where
  toFun ω :=
    (ω.eraseValues V, ⟨fun v ↦ ω.symm v.val, fun _ _ h ↦ Subtype.ext (ω.symm.injective h)⟩)
  invFun p := insertValues V p.2 p.1
  left_inv ω := insertValues_eraseValues V ω
  right_inv p := Prod.ext (eraseValues_insertValues V p.2 p.1) (by
    ext v
    exact congrArg Fin.val (insertValues_symm_pos V p.2 p.1 v))

@[simp] theorem eraseValuesEquiv_apply {n : ℕ} (V : Finset (Fin n)) (ω : Perm (Fin n)) :
    eraseValuesEquiv n V ω =
      (ω.eraseValues V, ⟨fun v ↦ ω.symm v.val, fun _ _ h ↦ Subtype.ext (ω.symm.injective h)⟩) := by
  rfl

@[simp] theorem eraseValuesEquiv_symm_apply {n : ℕ} (V : Finset (Fin n))
    (p : Perm (Fin (n - V.card)) × ({v : Fin n // v ∈ V} ↪ Fin n)) :
    (eraseValuesEquiv n V).symm p = insertValues V p.2 p.1 := by
  rfl

end SubsetErasure

end Equiv.Perm

namespace PosetPattern

/-- Exact counting formula for `p`-avoiding `n`-permutations whose values in `V` all occur at
positions inside `C`, whenever erasing `V` preserves `p`-equivalence on that subset. -/
theorem card_avoidFinset_filter_mem {n : ℕ} (p : PosetPattern) (V C : Finset (Fin n))
    (hback : ∀ ω : Equiv.Perm (Fin n),
      (∀ v ∈ V, ω.symm v ∈ C) → (ω.eraseValues V).AvoidsPosetPattern p → ω.AvoidsPosetPattern p) :
    ((p.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦ ∀ v ∈ V, ω.symm v ∈ C).card =
      C.card.descFactorial V.card * p.avoidCount (n - V.card) := by
  let L : Finset (Equiv.Perm (Fin n)) :=
    (p.avoidFinset n).filter fun ω : Equiv.Perm (Fin n) ↦ ∀ v ∈ V, ω.symm v ∈ C
  let Emb := {v : Fin n // v ∈ V} ↪ {x : Fin n // x ∈ C}
  have hbij : L.card = (p.avoidFinset (n - V.card) ×ˢ (Finset.univ : Finset Emb)).card := by
    refine Finset.card_bij
      (fun ω hω ↦ (ω.eraseValues V,
        ⟨fun v ↦ ⟨ω.symm v.val, (Finset.mem_filter.mp hω).2 v.val v.property⟩,
          fun _ _ hab ↦ Subtype.ext (ω.symm.injective (congrArg Subtype.val hab))⟩))
      ?_ ?_ ?_
    · intro ω hω
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      rw [mem_avoidFinset]
      exact (mem_avoidFinset.mp (Finset.mem_filter.mp hω).1).eraseValues V
    · intro ω₁ _ ω₂ _ heq
      have h1 : ω₁.eraseValues V = ω₂.eraseValues V := congrArg Prod.fst heq
      have h2 : ∀ v : {v : Fin n // v ∈ V}, ω₁.symm v.val = ω₂.symm v.val := fun v ↦
        congrArg Subtype.val (congrArg (fun q : Emb ↦ q v) (congrArg Prod.snd heq))
      apply (Equiv.Perm.eraseValuesEquiv n V).injective
      refine Prod.ext h1 ?_
      ext v
      exact congrArg Fin.val (h2 v)
    · rintro ⟨π, pos⟩ hp
      rw [Finset.mem_product] at hp
      have hπ : π.AvoidsPosetPattern p := mem_avoidFinset.mp hp.1
      let pos' : {v : Fin n // v ∈ V} ↪ Fin n := pos.trans (Function.Embedding.subtype _)
      let ω := Equiv.Perm.insertValues V pos' π
      have hC : ∀ v ∈ V, ω.symm v ∈ C := fun v hv ↦ by
        have hs : ω.symm v = (pos ⟨v, hv⟩).val :=
          Equiv.Perm.insertValues_symm_pos V pos' π ⟨v, hv⟩
        rw [hs]
        exact (pos ⟨v, hv⟩).property
      refine ⟨ω, ?_, Prod.ext (Equiv.Perm.eraseValues_insertValues V pos' π) ?_⟩
      · refine Finset.mem_filter.mpr ⟨mem_avoidFinset.mpr (hback ω hC ?_), hC⟩
        simpa only [ω, Equiv.Perm.eraseValues_insertValues] using hπ
      · ext v
        exact congrArg Fin.val (Equiv.Perm.insertValues_symm_pos V pos' π v)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_coe, ← avoidCount_def, mul_comm]

end PosetPattern

namespace Finset

section InclusionExclusion

/-- General finite inclusion–exclusion formula over `L.powerset`. -/
theorem card_filter_forall_not_mem {α β : Type*}
    (U : Finset α) (L : Finset β) (bad : α → β → Prop) [∀ a b, Decidable (bad a b)] :
    ((U.filter fun a ↦ ∀ b ∈ L, ¬ bad a b).card : ℤ) =
      ∑ V ∈ L.powerset, (-1 : ℤ) ^ V.card * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ) := by
  classical
  have h1 : ∀ V : Finset β,
      (-1 : ℤ) ^ V.card * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ) =
        ∑ a ∈ U, if ∀ b ∈ V, bad a b then (-1 : ℤ) ^ V.card else 0 := fun V ↦ by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ U,
      (∑ V ∈ L.powerset, if ∀ b ∈ V, bad a b then (-1 : ℤ) ^ V.card else 0) =
        if ∀ b ∈ L, ¬ bad a b then 1 else 0 := fun a _ ↦ by
    let S : Finset β := L.filter fun b ↦ bad a b
    have hsum : (∑ V ∈ L.powerset, if ∀ b ∈ V, bad a b then (-1 : ℤ) ^ V.card else 0) =
        ∑ V ∈ S.powerset, (-1 : ℤ) ^ V.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext V
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      exact ⟨fun ⟨hVL, hbad⟩ b hbV ↦ Finset.mem_filter.mpr ⟨hVL hbV, hbad b hbV⟩,
        fun hVS ↦ ⟨fun b hbV ↦ (Finset.mem_filter.mp (hVS hbV)).1,
          fun b hbV ↦ (Finset.mem_filter.mp (hVS hbV)).2⟩⟩
    rw [hsum, Finset.sum_powerset_neg_one_pow_card]
    have hiff : S = ∅ ↔ ∀ b ∈ L, ¬ bad a b := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp [S]
    simp [hiff]
  rw [Finset.sum_congr rfl h2, Finset.card_filter, Nat.cast_sum]
  simp

/-- Finite inclusion–exclusion when every element of `U` satisfies at least one bad condition from
`L`: `|U| = ∑_{∅ ≠ V ⊆ L} (-1)^{|V| - 1} |{a ∈ U | ∀ b ∈ V, bad a b}|`. -/
theorem card_filter_eq_sum_powerset_nonempty {α β : Type*} [DecidableEq β]
    (U : Finset α) (L : Finset β) (bad : α → β → Prop) [∀ a b, Decidable (bad a b)]
    (hcov : ∀ a ∈ U, ∃ b ∈ L, bad a b) :
    (U.card : ℤ) =
      ∑ V ∈ L.powerset.erase ∅, (-1 : ℤ) ^ (V.card - 1) *
        ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ) := by
  have hzero : U.filter (fun a ↦ ∀ b ∈ L, ¬ bad a b) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases hcov a ha.1 with ⟨b, hbL, hbad⟩
    exact ha.2 b hbL hbad
  have hpie := card_filter_forall_not_mem U L bad
  rw [hzero, Finset.card_empty, Nat.cast_zero,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset L)] at hpie
  have hzero_term : (U.filter fun a ↦ ∀ b ∈ (∅ : Finset β), bad a b) = U := by
    simp
  simp only [Finset.card_empty, pow_zero, one_mul, hzero_term] at hpie
  have hneg :
      ∑ V ∈ L.powerset.erase ∅, (-1 : ℤ) ^ V.card * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ) =
        - ∑ V ∈ L.powerset.erase ∅,
            (-1 : ℤ) ^ (V.card - 1) * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hpos : 1 ≤ V.card := Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hV))
    calc
      (-1 : ℤ) ^ V.card * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ)
          = (-1 : ℤ) ^ ((V.card - 1) + 1) * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ) := by
            rw [Nat.sub_add_cancel hpos]
      _ = -((-1 : ℤ) ^ (V.card - 1) * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ)) := by
            rw [pow_succ]; ring
  rw [hneg] at hpie
  omega

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (f : ℕ → ℤ) :
    ∑ l ∈ Finset.Icc 1 m, f l = ∑ l ∈ Finset.range m, f (l + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, Finset.sum_range_succ]

/-- Symmetric finite inclusion–exclusion when the intersection count depends only on `|V|`. -/
theorem card_filter_eq_sum_Icc_choose {α β : Type*} [DecidableEq β]
    (U : Finset α) (L : Finset β) (bad : α → β → Prop) [∀ a b, Decidable (bad a b)]
    (hcov : ∀ a ∈ U, ∃ b ∈ L, bad a b) (g : ℕ → ℕ)
    (hg : ∀ V ∈ L.powerset.erase ∅, (U.filter fun a ↦ ∀ b ∈ V, bad a b).card = g V.card) :
    (U.card : ℤ) =
      ∑ l ∈ Finset.Icc 1 L.card,
        (-1 : ℤ) ^ (l - 1) * ((L.card.choose l : ℕ) : ℤ) * (g l : ℤ) := by
  have h1 :
      (∑ V ∈ L.powerset.erase ∅,
          (-1 : ℤ) ^ (V.card - 1) * ((U.filter fun a ↦ ∀ b ∈ V, bad a b).card : ℤ)) =
        ∑ V ∈ L.powerset.erase ∅, (-1 : ℤ) ^ (V.card - 1) * (g V.card : ℤ) :=
    Finset.sum_congr rfl fun V hV ↦ by rw [hg V hV]
  rw [card_filter_eq_sum_powerset_nonempty U L bad hcov, h1]
  have hsplit := Finset.sum_powerset_apply_card
    (fun l ↦ if l = 0 then (0 : ℤ) else (-1 : ℤ) ^ (l - 1) * (g l : ℤ)) (x := L)
  have hlhs :
      (∑ V ∈ L.powerset,
          if V.card = 0 then (0 : ℤ) else (-1 : ℤ) ^ (V.card - 1) * (g V.card : ℤ)) =
        ∑ V ∈ L.powerset.erase ∅, (-1 : ℤ) ^ (V.card - 1) * (g V.card : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset L)]
    simp only [Finset.card_empty, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hne : V.card ≠ 0 := Finset.card_ne_zero.mpr
      (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hV))
    simp [hne]
  rw [← hlhs, hsplit, Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
  simp only [Nat.choose_zero_right, ↓reduceIte, smul_zero, add_zero, nsmul_eq_mul,
    Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end InclusionExclusion

end Finset

namespace Equiv.Perm

section BlockStandardization

/-- Nested block standardizations compose by adding starting offsets. -/
theorem blockStandardize_blockStandardize {n p k q l : ℕ} (σ : Perm (Fin n))
    (hpk : p + k ≤ n) (hql : q + l ≤ k) :
    (σ.blockStandardize p k hpk).blockStandardize q l hql =
      σ.blockStandardize (p + q) l (by omega) := by
  symm
  refine IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm fun i j ↦ ?_
  simp only [blockStandardize_lt_iff]
  rw [show (⟨p + (q + i.val), by omega⟩ : Fin n) = ⟨p + q + i.val, by omega⟩ from
      Fin.ext (by dsimp only; omega),
    show (⟨p + (q + j.val), by omega⟩ : Fin n) = ⟨p + q + j.val, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

private def blockEmb (n m k : ℕ) (hmk : m + k ≤ n) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨m + i.val, by omega⟩) fun _ _ hij ↦
    Nat.add_lt_add_left hij m

private lemma blockEmb_apply (n m k : ℕ) (hmk : m + k ≤ n) (i : Fin k) :
    blockEmb n m k hmk i = ⟨m + i.val, by omega⟩ := rfl

/-- Lifting POP containment from any contiguous block standardization to the host permutation. -/
theorem ContainsPosetPattern.of_blockStandardize {n m k : ℕ} {ω : Perm (Fin n)}
    {hmk : m + k ≤ n} {p : PosetPattern}
    (h : (ω.blockStandardize m k hmk).ContainsPosetPattern p) :
    ω.ContainsPosetPattern p := by
  rw [containsPosetPattern_iff] at h ⊢
  rcases h with ⟨e, he⟩
  rw [PosetPattern.isEmbedding_def] at he
  refine ⟨e.trans (blockEmb n m k hmk), ?_⟩
  rw [PosetPattern.isEmbedding_def]
  intro a b hab
  dsimp only [RelEmbedding.coe_trans, Function.comp_apply, blockEmb_apply]
  exact (Equiv.Perm.blockStandardize_lt_iff ω m k hmk (e a) (e b)).mp (he a b hab)

/-- Any contiguous block standardization of a `p`-avoiding permutation also avoids `p`. -/
theorem AvoidsPosetPattern.blockStandardize {n m k : ℕ} {ω : Perm (Fin n)} {p : PosetPattern}
    (h : ω.AvoidsPosetPattern p) (hmk : m + k ≤ n) :
    (ω.blockStandardize m k hmk).AvoidsPosetPattern p := by
  rw [avoidsPosetPattern_iff] at h ⊢
  exact fun hc ↦ h hc.of_blockStandardize

/-- The prefix block of length `k` of `ω` contains a POP `p` if and only if `p` has an
embedding into `ω` whose positions all lie strictly below `k`. -/
theorem containsPosetPattern_blockStandardize_zero_iff {n k : ℕ} {ω : Perm (Fin n)}
    (hk : k ≤ n) (p : PosetPattern) :
    (ω.blockStandardize 0 k (by omega)).ContainsPosetPattern p ↔
      ∃ e : Fin p.size ↪o Fin n, (∀ a : Fin p.size, (e a).val < k) ∧ p.IsEmbedding ω e := by
  simp only [containsPosetPattern_iff, PosetPattern.isEmbedding_def]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.trans (blockEmb n 0 k (by omega)), fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · simp only [RelEmbedding.coe_trans, Function.comp_apply, blockEmb_apply, zero_add]
      exact (e a).isLt
    · dsimp only [RelEmbedding.coe_trans, Function.comp_apply, blockEmb_apply]
      exact (Equiv.Perm.blockStandardize_lt_iff ω 0 k (by omega) (e a) (e b)).mp (he a b hab)
  · rintro ⟨e, hlt, he⟩
    let e₀ : Fin p.size ↪o Fin k :=
      OrderEmbedding.ofStrictMono (fun a ↦ ⟨(e a).val, hlt a⟩) fun _ _ hab ↦ e.strictMono hab
    refine ⟨e₀, fun a b hab ↦ ?_⟩
    rw [Equiv.Perm.blockStandardize_lt_iff]
    have ha : (⟨0 + (e₀ a).val, by omega⟩ : Fin n) = e a := Fin.ext (Nat.zero_add _)
    have hb : (⟨0 + (e₀ b).val, by omega⟩ : Fin n) = e b := Fin.ext (Nat.zero_add _)
    rw [ha, hb]
    exact he a b hab

end BlockStandardization

end Equiv.Perm

namespace PosetPattern

/-- Exact two-block factorization count for POP avoidance: permutations in `Fin (k + l)` whose
prefix block belongs to `S` and whose suffix block avoids `p`. -/
theorem card_filter_blockStandardize_two {k l : ℕ} (S : Finset (Equiv.Perm (Fin k)))
    (p : PosetPattern) :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin (k + l)) ↦
        ω.blockStandardize 0 k (by omega) ∈ S ∧
          ω.blockStandardize k l le_rfl ∈ p.avoidFinset l).card =
      (k + l).choose k * S.card * p.avoidCount l := by
  rw [Equiv.Perm.card_filter_blockStandardize_two, avoidCount_def]

end PosetPattern
