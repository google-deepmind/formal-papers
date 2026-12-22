/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.EdelmanGreene.RowInsert
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord

/-!
# Edelman--Greene Tableaux, Word Insertion, and the Reduced-Word Bijection

This module packages reduced strictly increasing tableaux (`EdelmanGreene.EGTableau`), establishes
the
local Edelman--Greene insertion bijection (`EdelmanGreene.egRowInsertEquiv`), defines word-level
Edelman--Greene insertion (`EdelmanGreene.egInsertList`, `EdelmanGreene.egInsert`), proves the main
**Edelman--Greene bijection** (`EdelmanGreene.egReducedWordEquiv`) and enumeration identity
(`EdelmanGreene.card_reducedWords_eq_sum_standardCount`), and provides concrete `[Nontrivial]`
witnesses
on `Equiv.Perm (Fin 3)`:

1. **Edelman--Greene tableaux (`EdelmanGreene.EGTableau`)**: bundled reduced strictly increasing
tableaux
   of order `n` equipped with shape `EGTableau.shape : YoungDiagram`, Coxeter word product
   `EGTableau.wordProd : Equiv.Perm (Fin n)`, decidable equality, and finiteness.
2. **Local insertion bijection (`EdelmanGreene.egRowInsertEquiv`)**: equivalence between pairs `(P,
x)`
   with `P.finRowWord ++ [x]` reduced and pairs `(P', k)` where `k` is a corner row of `P'`.
3. **Edelman--Greene bijection (`EdelmanGreene.egReducedWordEquiv`)**: for every
   `σ : Equiv.Perm (Fin n)`, reduced words for `σ` biject onto pairs `(P, Q)` where
   `P : EGTableau n` has `P.wordProd = σ` and `Q : StandardYoungTableau P.shape`, giving
   `Fintype.card {ω // IsReduced ω ∧ wordProd ω = σ} = ∑ P, standardCount P.1.shape`.
4. **Concrete witnesses on `S₃` (`Fin 3`)**: `Fin.revPerm : Equiv.Perm (Fin 3)` has two reduced
   words (`[0, 1, 0]` and `[1, 0, 1]`), both inserting to `[[0, 1], [1]]` of shape `(2, 1)`.

## Main declarations

- `EdelmanGreene.EGTableau`, `EdelmanGreene.EGTableau.finRowWord`,
  `EdelmanGreene.EGTableau.wordProd`,
  `EdelmanGreene.EGTableau.shape`, `EdelmanGreene.EGTableau.instDecidableEq`,
  `EdelmanGreene.EGTableau.instFintype`:
  Edelman--Greene tableaux of order `n` and their shape and permutation API.
- `EdelmanGreene.egRowInsertEquiv`: local bijection between reduced insertions and cornered
  tableaux.
- `EdelmanGreene.egInsertList`, `EdelmanGreene.egInsert`, `EdelmanGreene.egInsertTableau`,
  `EdelmanGreene.egInsertList_fst_egRowWord`, `EdelmanGreene.egInsert_finRowWord_fst`: iterated
  Edelman--Greene insertion on words, row-word recovery, and bundled `EGTableau` output.
- `EdelmanGreene.egInsert_injOn_isReduced`, `EdelmanGreene.exists_egInsert_eq_of_egTableau`,
  `EdelmanGreene.egReducedWordEquiv`, `EdelmanGreene.card_reducedWords_eq_sum_standardCount`:
  injectivity, surjectivity, the Edelman--Greene bijection, and the enumeration identity.
- `EdelmanGreene.isEGTableauRows_two_one_witness`, `EdelmanGreene.not_isEGTableauRows_repeated_row`,
  `EdelmanGreene.not_isEGTableauRows_repeated_col`, `EdelmanGreene.egInsert_revPerm_words_three`,
  `EdelmanGreene.EGTableau.instNontrivial_three`, `EdelmanGreene.card_reducedWords_revPerm_three`,
  `EdelmanGreene.egInsertTableau_revPerm_shape_three`:
  concrete positive, negative, and `[Nontrivial]` witnesses on `Fin 3`.

## References

* P. Edelman and C. Greene, *Balanced tableaux*, Adv. Math. 63 (1987), 42--99.
* R. P. Stanley, *On the number of reduced decompositions of elements of Coxeter groups*,
  European J. Combin. 5 (1984), 359--372.
* Alex Bouquet, Andrés R. Vindas-Meléndez, *Combinatorial Results on Barcode Lattices*,
  arXiv:2312.08705 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace EdelmanGreene

open TauCeti

open List

/-! ### Edelman--Greene Tableaux and Local Insertion Equivalence -/

section EGTableau

/-- An **Edelman--Greene tableau** (reduced increasing tableau) of order `n`: a list of nonempty
strictly increasing rows over `{0, …, n - 2}` with strictly increasing columns, whose row-reading
word `T.reverse.flatten` is a reduced word in `Equiv.Perm (Fin n)`. -/
@[ext]
structure EGTableau (n : ℕ) where
  /-- The rows of the tableau, listed from top to bottom. -/
  rows : List (List ℕ)
  /-- The rows form a strictly increasing tableau (no empty rows, strictly increasing rows and
  columns). -/
  isEGTableauRows : rows.IsEGTableauRows
  /-- Every entry is a simple-generator index `< n - 1`. -/
  lt_sub_one : ∀ x ∈ rows.flatten, x < n - 1
  /-- The row-reading word `T.reverse.flatten` is reduced in `Equiv.Perm (Fin n)`. -/
  isReduced : (permCoxeterSystem n).IsReduced (egFinRowWord n rows)

namespace EGTableau

/-- The bounded row-reading word of an Edelman--Greene tableau. -/
@[expose]
def finRowWord {n : ℕ} (P : EGTableau n) : List (Fin (n - 1)) :=
  egFinRowWord n P.rows

/-- Defining equation for `EGTableau.finRowWord`. -/
theorem finRowWord_def {n : ℕ} (P : EGTableau n) :
    P.finRowWord = egFinRowWord n P.rows := (rfl)

/-- The permutation in `Equiv.Perm (Fin n)` represented by an Edelman--Greene tableau. -/
noncomputable def wordProd {n : ℕ} (P : EGTableau n) : Equiv.Perm (Fin n) :=
  (permCoxeterSystem n).wordProd P.finRowWord

/-- Defining equation for `EGTableau.wordProd`. -/
theorem wordProd_def {n : ℕ} (P : EGTableau n) :
    P.wordProd = (permCoxeterSystem n).wordProd P.finRowWord := (rfl)

/-- The shape of an Edelman--Greene tableau as a `YoungDiagram`. -/
@[expose]
def shape {n : ℕ} (P : EGTableau n) : YoungDiagram :=
  YoungDiagram.ofRowLens (P.rows.map List.length)
    P.isEGTableauRows.isTableauRows.sortedGE_map_length

/-- Defining equation for `EGTableau.shape`. -/
theorem shape_def {n : ℕ} (P : EGTableau n) :
    P.shape = YoungDiagram.ofRowLens (P.rows.map List.length)
      P.isEGTableauRows.isTableauRows.sortedGE_map_length := (rfl)

@[simp, grind =]
theorem rowLens_shape {n : ℕ} (P : EGTableau n) :
    P.shape.rowLens = P.rows.map List.length := by
  rw [shape_def]
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro k hk
  obtain ⟨row, hrow, rfl⟩ := mem_map.mp hk
  exact length_pos_iff.mpr fun hnil ↦ P.isEGTableauRows.nil_notMem (hnil ▸ hrow)

@[simp, grind =]
theorem card_shape {n : ℕ} (P : EGTableau n) :
    P.shape.card = P.rows.flatten.length := by
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_shape, length_flatten]

@[simp, grind =]
theorem rowLen_shape {n : ℕ} (P : EGTableau n) (i : ℕ) :
    P.shape.rowLen i = (P.rows.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_shape, ← List.length_nil (α := ℕ), getD_map]

@[simp, grind =]
theorem length_finRowWord {n : ℕ} (P : EGTableau n) :
    P.finRowWord.length = P.shape.card := by
  rw [finRowWord_def, length_egFinRowWord P.lt_sub_one, card_shape]

/-- Decidable equality on `EGTableau n`, inherited from `rows : List (List ℕ)`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (EGTableau n) :=
  fun P Q ↦ decidable_of_iff (P.rows = Q.rows) ⟨fun h ↦ EGTableau.ext h, fun h ↦ h ▸ rfl⟩

/-- The empty Edelman--Greene tableau. -/
instance instInhabited (n : ℕ) : Inhabited (EGTableau n) :=
  ⟨⟨[], isEGTableauRows_nil, by simp, by simp [CoxeterSystem.IsReduced]⟩⟩

private theorem length_lt_of_strictMono_lt {m : ℕ} {l : List ℕ} (hpw : l.Pairwise (· < ·))
    (hb : ∀ a ∈ l, a < m) : l.length ≤ m := by
  have hlt := sortedLT_iff_pairwise.mpr hpw
  have hinj :
      Function.Injective (fun i : Fin l.length ↦ (⟨l[i.val], hb _ (getElem_mem _)⟩ : Fin m)) :=
    fun i j hij ↦ hlt.strictMono_get.injective (congrArg Fin.val hij)
  simpa using Fintype.card_le_of_injective _ hinj

/-- The number of rows of an Edelman--Greene tableau of order `n` is at most `n - 1`. -/
theorem length_rows_le {n : ℕ} (P : EGTableau n) : P.rows.length ≤ n - 1 := by
  have hcol : (P.rows.map (fun r ↦ r.headD 0)).Pairwise (· < ·) := by
    refine pairwise_map.mpr (P.isEGTableauRows.isChain.pairwise.imp_of_mem ?_)
    intro r₁ r₂ hr₁ hr₂ hab
    have hne₂ : r₂ ≠ [] := fun h ↦ P.isEGTableauRows.nil_notMem (h ▸ hr₂)
    have hpos₂ : 0 < r₂.length := length_pos_iff.mpr hne₂
    have hpos₁ : 0 < r₁.length := hpos₂.trans_le hab.length_le
    simpa [headD_eq_head?, head?_eq_getElem?, hpos₁, hpos₂] using hab.getElem_lt 0 hpos₁ hpos₂
  have hb : ∀ a ∈ P.rows.map (fun r ↦ r.headD 0), a < n - 1 := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := mem_map.mp ha
    have hne : r ≠ [] := fun h ↦ P.isEGTableauRows.nil_notMem (h ▸ hr)
    have hpos : 0 < r.length := length_pos_iff.mpr hne
    have hmem : r.headD 0 ∈ r := by simp [head?_eq_getElem?, hpos]
    exact P.lt_sub_one _ (mem_flatten_of_mem hr hmem)
  simpa using length_lt_of_strictMono_lt hcol hb

/-- `EGTableau n` is finite for every `n`. -/
theorem finite (n : ℕ) : Finite (EGTableau n) := by
  let enc : EGTableau n → Fin (n - 1) → Fin (n - 1) → Option (Fin (n - 1)) :=
    fun P i j ↦ (P.rows[i.val]?.getD [])[j.val]?.bind fun a ↦
      if h : a < n - 1 then some ⟨a, h⟩ else none
  have hinj : Function.Injective enc := by
    intro P Q hPQ
    have hrow_len_le : ∀ (R : EGTableau n) (i : ℕ), (R.rows.getD i []).length ≤ n - 1 := by
      intro R i
      by_cases hi : i < R.rows.length
      · rw [getD_eq_getElem _ _ hi]
        exact length_lt_of_strictMono_lt (R.isEGTableauRows.pairwise_lt _ (getElem_mem hi))
          fun a ha ↦ R.lt_sub_one a (mem_flatten_of_mem (getElem_mem hi) ha)
      · rw [getD_eq_default _ _ (Nat.le_of_not_gt hi)]
        simp
    have hgetD : ∀ i < n - 1, P.rows.getD i [] = Q.rows.getD i [] := by
      intro i hi
      rw [getD_eq_getElem?_getD, getD_eq_getElem?_getD]
      refine ext_getElem? fun j ↦ ?_
      by_cases hj : j < n - 1
      · have hfun := congrFun (congrFun hPQ ⟨i, hi⟩) ⟨j, hj⟩
        simp only [enc] at hfun
        cases hp : (P.rows[i]?.getD [])[j]? with
        | none =>
          cases hq : (Q.rows[i]?.getD [])[j]? with
          | none => rfl
          | some b =>
            have hb : b < n - 1 := Q.lt_sub_one b
              (mem_flatten_of_mem_getD (getD_eq_getElem?_getD ▸ mem_of_getElem? hq))
            rw [hp, hq] at hfun
            simp [hb] at hfun
        | some a =>
          have ha : a < n - 1 := P.lt_sub_one a
            (mem_flatten_of_mem_getD (getD_eq_getElem?_getD ▸ mem_of_getElem? hp))
          cases hq : (Q.rows[i]?.getD [])[j]? with
          | none =>
            rw [hp, hq] at hfun
            simp [ha] at hfun
          | some b =>
            have hb : b < n - 1 := Q.lt_sub_one b
              (mem_flatten_of_mem_getD (getD_eq_getElem?_getD ▸ mem_of_getElem? hq))
            rw [hp, hq] at hfun
            simp only [Option.bind_some, ↓reduceDIte, ha, hb, Option.some.injEq,
              Fin.mk.injEq] at hfun
            rw [hfun]
      · have hp : (P.rows[i]?.getD []).length ≤ j := by
          rw [← getD_eq_getElem?_getD]
          exact (hrow_len_le P i).trans (Nat.le_of_not_gt hj)
        have hq : (Q.rows[i]?.getD []).length ≤ j := by
          rw [← getD_eq_getElem?_getD]
          exact (hrow_len_le Q i).trans (Nat.le_of_not_gt hj)
        rw [getElem?_eq_none hp, getElem?_eq_none hq]
    have hlen : P.rows.length = Q.rows.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hi : P.rows.length < n - 1 := hlt.trans_le (length_rows_le Q)
        have hq_eq := hgetD P.rows.length hi
        rw [getD_eq_default _ _ le_rfl, getD_eq_getElem _ _ hlt] at hq_eq
        exact Q.isEGTableauRows.nil_notMem (hq_eq ▸ getElem_mem hlt)
      · have hi : Q.rows.length < n - 1 := hgt.trans_le (length_rows_le P)
        have hp_eq := hgetD Q.rows.length hi
        rw [getD_eq_default _ _ le_rfl, getD_eq_getElem _ _ hgt] at hp_eq
        exact P.isEGTableauRows.nil_notMem (hp_eq.symm ▸ getElem_mem hgt)
    refine EGTableau.ext (ext_getElem hlen fun i hi hi' ↦ ?_)
    have hi_sub : i < n - 1 := hi.trans_le (length_rows_le P)
    simpa [getD_eq_getElem, hi, hi'] using hgetD i hi_sub
  exact Finite.of_injective enc hinj

/-- Finite type structure on `EGTableau n`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (EGTableau n) := by
  classical
  have := finite n
  exact Fintype.ofFinite (EGTableau n)

end EGTableau

/-- **Local Edelman--Greene row insertion bijection**: pairs `(P, x)` of an Edelman--Greene
tableau `P : EGTableau n` and a letter `x : Fin (n - 1)` such that `P.finRowWord ++ [x]` is
reduced are in bijection with pairs `(P', k)` of an Edelman--Greene tableau `P'` and a corner row
`k` of `P'`. -/
noncomputable def egRowInsertEquiv (n : ℕ) :
    {p : EGTableau n × Fin (n - 1) //
        (permCoxeterSystem n).IsReduced (p.1.finRowWord ++ [p.2])} ≃
      {p : EGTableau n × ℕ //
        (p.1.rows.getD (p.2 + 1) []).length < (p.1.rows.getD p.2 []).length} where
  toFun p :=
    let P := p.val.1
    let x := p.val.2
    let rows' := egRowInsert x.val P.rows
    let k := egRowInsertIndex x.val P.rows
    have htab' : rows'.IsEGTableauRows :=
      isEGTableauRows_egRowInsert x.isLt P.isEGTableauRows P.lt_sub_one p.property
    have hb' : ∀ a ∈ rows'.flatten, a < n - 1 := fun a ha ↦ by
      rcases mem_flatten_egRowInsert_subset ha with rfl | ha
      · exact x.isLt
      · exact P.lt_sub_one a ha
    have hred' : (permCoxeterSystem n).IsReduced (egFinRowWord n rows') :=
      isReduced_egFinRowWord_egRowInsert x.isLt
        (fun r hr ↦ P.isEGTableauRows.pairwise_lt r hr) P.lt_sub_one p.property
    ⟨(⟨rows', htab', hb', hred'⟩, k),
      length_getD_succ_egRowInsertIndex_lt P.isEGTableauRows.isTableauRows.sortedGE_map_length
        x.val⟩
  invFun p :=
    let P := p.val.1
    let k := p.val.2
    have hspec := exists_egReverseRowInsert_of_isEGTableauRows P.isEGTableauRows P.lt_sub_one
      P.isReduced p.property
    let res := egReverseRowInsert k P.rows
    ⟨(⟨res.1, hspec.choose_spec.1, hspec.choose_spec.2.1,
        hspec.choose_spec.2.2.2.2.2.2⟩, ⟨res.2, hspec.choose⟩), by
      refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) P.isReduced
        hspec.choose_spec.2.2.2.2.2.1 ?_
      rw [length_append, length_singleton, EGTableau.finRowWord_def,
        length_egFinRowWord hspec.choose_spec.2.1, hspec.choose_spec.2.2.2.2.1,
        length_egFinRowWord P.lt_sub_one]⟩
  left_inv p := by
    rcases p with ⟨⟨P, x⟩, hred⟩
    have hrev := egReverseRowInsert_egRowInsert x.val P.isEGTableauRows.nil_notMem
      P.isEGTableauRows.pairwise_lt
    apply Subtype.ext
    apply Prod.ext
    · exact EGTableau.ext (congrArg Prod.fst hrev)
    · exact Fin.ext (congrArg Prod.snd hrev)
  right_inv p := by
    rcases p with ⟨⟨P, k⟩, hk⟩
    obtain ⟨-, -, -, hins, hidx, -⟩ :=
      exists_egReverseRowInsert_of_isEGTableauRows P.isEGTableauRows P.lt_sub_one P.isReduced hk
    apply Subtype.ext
    apply Prod.ext
    · exact EGTableau.ext hins
    · exact hidx

@[simp, grind =]
theorem egRowInsertEquiv_apply_rows {n : ℕ}
    (p : {p : EGTableau n × Fin (n - 1) //
      (permCoxeterSystem n).IsReduced (p.1.finRowWord ++ [p.2])}) :
    (egRowInsertEquiv n p).val.1.rows = egRowInsert p.val.2.val p.val.1.rows := (rfl)

@[simp, grind =]
theorem egRowInsertEquiv_apply_snd {n : ℕ}
    (p : {p : EGTableau n × Fin (n - 1) //
      (permCoxeterSystem n).IsReduced (p.1.finRowWord ++ [p.2])}) :
    (egRowInsertEquiv n p).val.2 = egRowInsertIndex p.val.2.val p.val.1.rows := (rfl)

end EGTableau

/-! ### Edelman--Greene Word Insertion and the Reduced-Word Bijection -/

section Bijection

/-- Edelman--Greene insertion of a list of natural numbers into the empty tableau, returning the
insertion tableau and the lattice word recording the row index of each new cell. -/
@[expose]
def egInsertList (w : List ℕ) : List (List ℕ) × List ℕ :=
  w.foldl (fun p x ↦ (egRowInsert x p.1, p.2 ++ [egRowInsertIndex x p.1])) ([], [])

/-- Defining equation for `EdelmanGreene.egInsertList`. -/
theorem egInsertList_def (w : List ℕ) :
    egInsertList w =
      w.foldl (fun p x ↦ (egRowInsert x p.1, p.2 ++ [egRowInsertIndex x p.1])) ([], []) := (rfl)

@[simp, grind =]
theorem egInsertList_nil : egInsertList [] = ([], []) := (rfl)

@[simp, grind =]
theorem egInsertList_append_singleton (w : List ℕ) (x : ℕ) :
    egInsertList (w ++ [x]) =
      (egRowInsert x (egInsertList w).1,
        (egInsertList w).2 ++ [egRowInsertIndex x (egInsertList w).1]) := by
  simp [egInsertList]

/-- **Edelman--Greene insertion** of a Coxeter word `ω : List (Fin (n - 1))`, returning the
insertion tableau (over `ℕ`) and the recording lattice word. -/
@[expose]
def egInsert {n : ℕ} (ω : List (Fin (n - 1))) : List (List ℕ) × List ℕ :=
  egInsertList (ω.map Fin.val)

/-- Defining equation for `EdelmanGreene.egInsert`. -/
theorem egInsert_def {n : ℕ} (ω : List (Fin (n - 1))) :
    egInsert ω = egInsertList (ω.map Fin.val) := (rfl)

@[simp, grind =]
theorem egInsert_nil (n : ℕ) : egInsert ([] : List (Fin (n - 1))) = ([], []) := (rfl)

@[simp, grind =]
theorem egInsert_append_singleton {n : ℕ} (ω : List (Fin (n - 1))) (x : Fin (n - 1)) :
    egInsert (ω ++ [x]) =
      (egRowInsert x.val (egInsert ω).1,
        (egInsert ω).2 ++ [egRowInsertIndex x.val (egInsert ω).1]) := by
  simp [egInsert]

/-- The recording word of `egInsert ω` has the same length as `ω`. -/
@[simp, grind =]
theorem length_egInsert_snd {n : ℕ} (ω : List (Fin (n - 1))) :
    (egInsert ω).2.length = ω.length := by
  induction ω using reverseRecOn with
  | nil => simp
  | append_singleton ω x ih => simp [ih]

/-- Row `i` of `(egInsert ω).1` has as many cells as `(egInsert ω).2` has occurrences of `i`. -/
theorem length_getD_egInsert_fst {n : ℕ} (ω : List (Fin (n - 1))) (i : ℕ) :
    ((egInsert ω).1.getD i []).length = (egInsert ω).2.count i := by
  induction ω using reverseRecOn with
  | nil => simp
  | append_singleton ω x ih =>
    simp only [egInsert_append_singleton, length_getD_egRowInsert, ih, count_append,
      count_singleton, beq_iff_eq]
    split_ifs <;> omega

/-- Every entry of `(egInsert ω).1.flatten` is `< n - 1`. -/
theorem lt_sub_one_egInsert_fst {n : ℕ} (ω : List (Fin (n - 1))) :
    ∀ a ∈ (egInsert ω).1.flatten, a < n - 1 := by
  induction ω using reverseRecOn with
  | nil => simp
  | append_singleton ω x ih =>
    intro a ha
    rw [egInsert_append_singleton] at ha
    rcases mem_flatten_egRowInsert_subset ha with rfl | ha
    · exact x.isLt
    · exact ih a ha

private theorem egInsert_spec {n : ℕ} {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω) :
    (egInsert ω).1.IsEGTableauRows ∧
      (permCoxeterSystem n).IsReduced (egFinRowWord n (egInsert ω).1) ∧
      (permCoxeterSystem n).wordProd (egFinRowWord n (egInsert ω).1) =
        (permCoxeterSystem n).wordProd ω := by
  induction ω using reverseRecOn with
  | nil => simp [CoxeterSystem.IsReduced]
  | append_singleton ω x ih =>
    have hred_pre : (permCoxeterSystem n).IsReduced ω := by
      simpa using hred.take ω.length
    obtain ⟨htab, hred_T, hwp_T⟩ := ih hred_pre
    have hred_step : (permCoxeterSystem n).IsReduced (egFinRowWord n (egInsert ω).1 ++ [x]) := by
      refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hred ?_ ?_
      · rw [(permCoxeterSystem n).wordProd_append, hwp_T, ← (permCoxeterSystem n).wordProd_append]
      · rw [length_append, length_singleton, length_append, length_singleton,
          ← hred_pre.eq, ← hwp_T, hred_T.eq]
    have hx_eq : (⟨x.val, x.isLt⟩ : Fin (n - 1)) = x := Fin.ext rfl
    have hred_step' :
        (permCoxeterSystem n).IsReduced (egFinRowWord n (egInsert ω).1 ++ [⟨x.val, x.isLt⟩]) :=
      hx_eq.symm ▸ hred_step
    rw [egInsert_append_singleton]
    refine ⟨isEGTableauRows_egRowInsert x.isLt htab (lt_sub_one_egInsert_fst ω) hred_step',
      isReduced_egFinRowWord_egRowInsert x.isLt htab.pairwise_lt (lt_sub_one_egInsert_fst ω)
        hred_step', ?_⟩
    rw [wordProd_egFinRowWord_egRowInsert x.isLt htab.pairwise_lt (lt_sub_one_egInsert_fst ω),
      (permCoxeterSystem n).wordProd_append, hwp_T, ← (permCoxeterSystem n).wordProd_append, hx_eq]

/-- The insertion tableau of a reduced word is an `IsEGTableauRows`. -/
theorem isEGTableauRows_egInsert_fst {n : ℕ} {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω) : (egInsert ω).1.IsEGTableauRows :=
  (egInsert_spec hred).1

/-- The row-reading word of `(egInsert ω).1` is reduced whenever `ω` is reduced. -/
theorem isReduced_egFinRowWord_egInsert_fst {n : ℕ} {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω) :
    (permCoxeterSystem n).IsReduced (egFinRowWord n (egInsert ω).1) :=
  (egInsert_spec hred).2.1

/-- The row-reading word of `(egInsert ω).1` evaluates to the same permutation as `ω` when `ω` is
reduced. -/
theorem wordProd_egFinRowWord_egInsert_fst {n : ℕ} {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω) :
    (permCoxeterSystem n).wordProd (egFinRowWord n (egInsert ω).1) =
      (permCoxeterSystem n).wordProd ω :=
  (egInsert_spec hred).2.2

/-- The recording word `(egInsert ω).2` of a reduced word is a lattice word. -/
theorem isLatticeWord_egInsert_snd {n : ℕ} {ω : List (Fin (n - 1))}
    (hred : (permCoxeterSystem n).IsReduced ω) : (egInsert ω).2.IsLatticeWord := by
  induction ω using reverseRecOn with
  | nil => simp
  | append_singleton ω x ih =>
    have hred_pre : (permCoxeterSystem n).IsReduced ω := by
      simpa using hred.take ω.length
    rw [egInsert_append_singleton, isLatticeWord_append_singleton]
    refine ⟨ih hred_pre, fun i hi ↦ ?_⟩
    rw [← length_getD_egInsert_fst, ← length_getD_egInsert_fst]
    have htab : (egRowInsert x.val (egInsert ω).1).IsEGTableauRows := by
      simpa only [egInsert_append_singleton] using isEGTableauRows_egInsert_fst hred
    exact length_getD_succ_lt_of_egRowInsertIndex_eq_succ htab hi

/-- **Injectivity of Edelman--Greene insertion on reduced words**: a reduced word is uniquely
determined by its insertion tableau and its recording word. -/
theorem egInsert_injOn_isReduced (n : ℕ) :
    Set.InjOn (egInsert (n := n)) {ω : List (Fin (n - 1)) | (permCoxeterSystem n).IsReduced ω} := by
  intro ω hω v hv h
  induction ω using reverseRecOn generalizing v with
  | nil =>
    have := congrArg (fun p ↦ p.2.length) h
    simp only [egInsert_nil, length_nil, length_egInsert_snd] at this
    exact (length_eq_zero_iff.mp this.symm).symm
  | append_singleton ω x ih =>
    obtain rfl | ⟨v, y, rfl⟩ := v.eq_nil_or_concat'
    · have := congrArg (fun p ↦ p.2.length) h
      simp at this
    have hω' : (permCoxeterSystem n).IsReduced ω := by simpa using hω.take ω.length
    have hv' : (permCoxeterSystem n).IsReduced v := by simpa using hv.take v.length
    simp only [egInsert_append_singleton, Prod.mk.injEq, append_singleton_inj] at h
    obtain ⟨hins, hrec, hidx⟩ := h
    have h1 := egReverseRowInsert_egRowInsert x.val (isEGTableauRows_egInsert_fst hω').nil_notMem
      (isEGTableauRows_egInsert_fst hω').pairwise_lt
    have h2 := egReverseRowInsert_egRowInsert y.val (isEGTableauRows_egInsert_fst hv').nil_notMem
      (isEGTableauRows_egInsert_fst hv').pairwise_lt
    rw [hins, hidx, h2, Prod.mk.injEq] at h1
    obtain ⟨hP, hxy⟩ := h1
    rw [ih hω' hv' (Prod.ext hP.symm hrec), Fin.ext hxy.symm]

/-- **Surjectivity of Edelman--Greene insertion**: every Edelman--Greene tableau `P : EGTableau n`
and lattice word `r` of shape `P.shape` arises from a unique reduced word `ω` with the same
permutation product as `P`. -/
theorem exists_egInsert_eq_of_egTableau {n : ℕ} (P : EGTableau n) (r : List ℕ)
    (hr : r.IsLatticeWord) (hshape : ∀ i, r.count i = P.shape.rowLen i) :
    ∃ ω : List (Fin (n - 1)),
      (permCoxeterSystem n).IsReduced ω ∧
      (permCoxeterSystem n).wordProd ω = P.wordProd ∧
      egInsert ω = (P.rows, r) := by
  suffices H : ∀ (r : List ℕ) (P : List (List ℕ)),
      P.IsEGTableauRows → (∀ a ∈ P.flatten, a < n - 1) →
      (permCoxeterSystem n).IsReduced (egFinRowWord n P) →
      r.IsLatticeWord → (∀ i, (P.getD i []).length = r.count i) →
      ∃ ω : List (Fin (n - 1)),
        (permCoxeterSystem n).IsReduced ω ∧
        (permCoxeterSystem n).wordProd ω =
          (permCoxeterSystem n).wordProd (egFinRowWord n P) ∧
        egInsert ω = (P, r) from
    H r P.rows P.isEGTableauRows P.lt_sub_one P.isReduced hr
      (fun i ↦ by rw [hshape i, P.rowLen_shape])
  intro r
  induction r using reverseRecOn with
  | nil =>
    intro P hP hPb hPred hr hshape
    cases P with
    | nil => exact ⟨[], by simp [CoxeterSystem.IsReduced], rfl, rfl⟩
    | cons row rows =>
      have h0 := hshape 0
      simp only [getD_cons_zero, count_nil, length_eq_zero_iff] at h0
      exact absurd (h0 ▸ mem_cons_self) hP.nil_notMem
  | append_singleton r k ih =>
    intro P hP hPb hPred hr hshape
    obtain ⟨hr', _⟩ := isLatticeWord_append_singleton.mp hr
    have hk : (P.getD (k + 1) []).length < (P.getD k []).length := by
      have := hr'.count_succ_le k
      simp only [hshape, count_append, count_singleton, beq_iff_eq]
      split_ifs <;> omega
    obtain ⟨hx_b, hP', hPb', hins, hidx, hlen_flat, hwp, hPred'⟩ :=
      exists_egReverseRowInsert_of_isEGTableauRows hP hPb hPred hk
    have hshape' (i : ℕ) : ((egReverseRowInsert k P).1.getD i []).length = r.count i := by
      have hl := length_getD_egRowInsert (egReverseRowInsert k P).2 (egReverseRowInsert k P).1 i
      rw [hins, hidx, hshape, count_append, count_singleton] at hl
      simp only [beq_iff_eq] at hl
      split_ifs at hl <;> omega
    obtain ⟨ω, hωred, hωwp, hωins⟩ := ih (egReverseRowInsert k P).1 hP' hPb' hPred' hr' hshape'
    let x : Fin (n - 1) := ⟨(egReverseRowInsert k P).2, hx_b⟩
    have hwp_step :
        (permCoxeterSystem n).wordProd (ω ++ [x]) =
          (permCoxeterSystem n).wordProd (egFinRowWord n P) := by
      rw [(permCoxeterSystem n).wordProd_append, hωwp, ← (permCoxeterSystem n).wordProd_append]
      exact hwp
    have hred_step : (permCoxeterSystem n).IsReduced (ω ++ [x]) := by
      refine isReduced_of_wordProd_eq_of_length_eq (permCoxeterSystem n) hPred hwp_step ?_
      rw [length_append, length_singleton, ← hωred.eq, hωwp, hPred'.eq,
        length_egFinRowWord hPb', hlen_flat, length_egFinRowWord hPb]
    refine ⟨ω ++ [x], hred_step, hwp_step, ?_⟩
    rw [egInsert_append_singleton, hωins]
    simp [x, hins, hidx]

/-- Build an `EGTableau n` directly from a reduced word `ω : List (Fin (n - 1))`. -/
def egInsertTableau {n : ℕ} (ω : List (Fin (n - 1)))
    (hred : (permCoxeterSystem n).IsReduced ω) : EGTableau n where
  rows := (egInsert ω).1
  isEGTableauRows := isEGTableauRows_egInsert_fst hred
  lt_sub_one := lt_sub_one_egInsert_fst ω
  isReduced := isReduced_egFinRowWord_egInsert_fst hred

/-- Defining equation for `EdelmanGreene.egInsertTableau`. -/
theorem egInsertTableau_def {n : ℕ} (ω : List (Fin (n - 1)))
    (hred : (permCoxeterSystem n).IsReduced ω) :
    (egInsertTableau ω hred).rows = (egInsert ω).1 := (rfl)

@[simp, grind =]
theorem rows_egInsertTableau {n : ℕ} (ω : List (Fin (n - 1)))
    (hred : (permCoxeterSystem n).IsReduced ω) :
    (egInsertTableau ω hred).rows = (egInsert ω).1 := (rfl)

@[simp, grind =]
theorem wordProd_egInsertTableau {n : ℕ} (ω : List (Fin (n - 1)))
    (hred : (permCoxeterSystem n).IsReduced ω) :
    (egInsertTableau ω hred).wordProd = (permCoxeterSystem n).wordProd ω :=
  wordProd_egFinRowWord_egInsert_fst hred

/-- Reduced words of a fixed permutation `σ : Equiv.Perm (Fin n)` form a finite type. -/
theorem finite_reducedWord (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finite {ω : List (Fin (n - 1)) //
      (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} := by
  let enc :
      {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} →
        Fin ((permCoxeterSystem n).length σ) → Fin (n - 1) :=
    fun ω i ↦ ω.val[i.val]'(by
      have hlen : (permCoxeterSystem n).length σ = ω.val.length :=
        (congrArg (permCoxeterSystem n).length ω.property.2).symm.trans ω.property.1.eq
      exact hlen ▸ i.isLt)
  have hinj : Function.Injective enc := by
    intro ω₁ ω₂ h
    have hl₁ : ω₁.val.length = (permCoxeterSystem n).length σ :=
      (ω₁.property.1.eq).symm.trans (congrArg (permCoxeterSystem n).length ω₁.property.2)
    have hl₂ : ω₂.val.length = (permCoxeterSystem n).length σ :=
      (ω₂.property.1.eq).symm.trans (congrArg (permCoxeterSystem n).length ω₂.property.2)
    apply Subtype.ext
    refine ext_getElem (hl₁.trans hl₂.symm) fun i hi₁ _ ↦ ?_
    exact congrFun h ⟨i, hl₁ ▸ hi₁⟩
  exact Finite.of_injective enc hinj

/-- Finite type instance on reduced words of a fixed permutation `σ : Equiv.Perm (Fin n)`. -/
noncomputable instance instFintypeReducedWord (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype {ω : List (Fin (n - 1)) //
      (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} := by
  classical
  have := finite_reducedWord n σ
  exact Fintype.ofFinite _

/-- Finite type instance on reduced words of a permutation on `Fin (m + 1)`. -/
noncomputable instance instFintypeReducedWordSucc (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    Fintype {ω : List (Fin m) //
      (permCoxeterSystem (m + 1)).IsReduced ω ∧ (permCoxeterSystem (m + 1)).wordProd ω = σ} :=
  instFintypeReducedWord (m + 1) σ

private noncomputable def egReducedWordMap (n : ℕ) (σ : Equiv.Perm (Fin n))
    (ω : {ω : List (Fin (n - 1)) //
      (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ}) :
    Σ P : {P : EGTableau n // P.wordProd = σ}, StandardYoungTableau P.val.shape :=
  let P := egInsertTableau ω.val ω.property.1
  let hP : P.wordProd = σ := (wordProd_egInsertTableau ω.val ω.property.1).trans ω.property.2
  let Q : StandardYoungTableau P.shape :=
    (StandardYoungTableau.latticeWordEquiv P.shape).symm
      ⟨(egInsert ω.val).2, isLatticeWord_egInsert_snd ω.property.1, fun i ↦ by
        rw [P.rowLen_shape, rows_egInsertTableau, length_getD_egInsert_fst]⟩
  ⟨⟨P, hP⟩, Q⟩

private theorem sigma_syt_rowWord_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {P₁ P₂ : {P : EGTableau n // P.wordProd = σ}}
    {Q₁ : StandardYoungTableau P₁.val.shape} {Q₂ : StandardYoungTableau P₂.val.shape}
    (h : (⟨P₁, Q₁⟩ : Σ P : {P : EGTableau n // P.wordProd = σ}, StandardYoungTableau P.val.shape) =
      ⟨P₂, Q₂⟩) : Q₁.rowWord = Q₂.rowWord := by
  have hP : P₁ = P₂ := congrArg Sigma.fst h
  subst hP
  exact congrArg StandardYoungTableau.rowWord (eq_of_heq (Sigma.ext_iff.mp h).2)

private theorem sigma_syt_eq_of_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {P₁ P₂ : {P : EGTableau n // P.wordProd = σ}}
    {Q₁ : StandardYoungTableau P₁.val.shape} {Q₂ : StandardYoungTableau P₂.val.shape}
    (hP : P₁.val.rows = P₂.val.rows) (hQ : Q₁.rowWord = Q₂.rowWord) :
    (⟨P₁, Q₁⟩ : Σ P : {P : EGTableau n // P.wordProd = σ}, StandardYoungTableau P.val.shape) =
      ⟨P₂, Q₂⟩ := by
  have hP' : P₁ = P₂ := Subtype.ext (EGTableau.ext hP)
  subst hP'
  exact congrArg (Sigma.mk P₁) (StandardYoungTableau.rowWord_injective hQ)

/-- **The Edelman--Greene bijection**: for any permutation `σ : Equiv.Perm (Fin n)`, reduced
words for `σ` are in bijection with pairs `(P, Q)` where `P` is an Edelman--Greene tableau with
`P.wordProd = σ` and `Q` is a standard Young tableau of shape `P.shape`. -/
noncomputable def egReducedWordEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} ≃
      Σ P : {P : EGTableau n // P.wordProd = σ}, StandardYoungTableau P.val.shape :=
  Equiv.ofBijective (egReducedWordMap n σ) <| by
    constructor
    · intro ω₁ ω₂ h
      have hP_rows : (egInsert ω₁.val).1 = (egInsert ω₂.val).1 :=
        congrArg (fun x ↦ x.1.val.rows) h
      have hQ_rw := sigma_syt_rowWord_eq h
      dsimp only [egReducedWordMap] at hQ_rw
      rw [StandardYoungTableau.rowWord_latticeWordEquiv_symm,
        StandardYoungTableau.rowWord_latticeWordEquiv_symm] at hQ_rw
      exact Subtype.ext (egInsert_injOn_isReduced n ω₁.property.1 ω₂.property.1
        (Prod.ext hP_rows hQ_rw))
    · rintro ⟨⟨P, hP⟩, Q⟩
      obtain ⟨ω, hωred, hωwp, hωins⟩ := exists_egInsert_eq_of_egTableau P Q.rowWord
        Q.isLatticeWord_rowWord Q.count_rowWord
      refine ⟨⟨ω, hωred, hωwp.trans hP⟩, ?_⟩
      refine sigma_syt_eq_of_eq (congrArg Prod.fst hωins) ?_
      dsimp only [egReducedWordMap]
      rw [StandardYoungTableau.rowWord_latticeWordEquiv_symm]
      exact congrArg Prod.snd hωins

@[simp, grind =]
theorem egReducedWordEquiv_apply_fst_rows (n : ℕ) (σ : Equiv.Perm (Fin n))
    (ω : {ω : List (Fin (n - 1)) //
      (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ}) :
    (egReducedWordEquiv n σ ω).1.val.rows = (egInsert ω.val).1 := (rfl)

@[simp, grind =]
theorem egReducedWordEquiv_apply_snd_rowWord (n : ℕ) (σ : Equiv.Perm (Fin n))
    (ω : {ω : List (Fin (n - 1)) //
      (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ}) :
    (egReducedWordEquiv n σ ω).2.rowWord = (egInsert ω.val).2 := by
  dsimp only [egReducedWordEquiv, Equiv.ofBijective_apply, egReducedWordMap]
  exact StandardYoungTableau.rowWord_latticeWordEquiv_symm _

/-- **Edelman--Greene enumeration formula**: the number of reduced words of a permutation
`σ : Equiv.Perm (Fin n)` equals the sum of `TauCeti.standardCount P.1.shape` over all
Edelman--Greene tableaux `P` with `P.wordProd = σ`. -/
theorem card_reducedWords_eq_sum_standardCount (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = σ} =
      ∑ P : {P : EGTableau n // P.wordProd = σ}, standardCount P.val.shape := by
  rw [Fintype.card_congr (egReducedWordEquiv n σ), Fintype.card_sigma]
  simp only [standardCount_def]

@[simp, grind =]
theorem egInsert_egReducedWordEquiv_symm (n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : Σ P : {P : EGTableau n // P.wordProd = σ}, StandardYoungTableau P.val.shape) :
    egInsert ((egReducedWordEquiv n σ).symm x).val = (x.1.val.rows, x.2.rowWord) := by
  have happ := (egReducedWordEquiv n σ).apply_symm_apply x
  have h1 : (egInsert ((egReducedWordEquiv n σ).symm x).val).1 = x.1.val.rows := by
    rw [← egReducedWordEquiv_apply_fst_rows n σ, happ]
  have h2 : (egInsert ((egReducedWordEquiv n σ).symm x).val).2 = x.2.rowWord := by
    rw [← egReducedWordEquiv_apply_snd_rowWord n σ]
    exact sigma_syt_rowWord_eq happ
  exact Prod.ext h1 h2

private def egInsertFold (w : List ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  w.foldl (fun acc x ↦ egRowInsert x acc) T

private theorem egInsertFold_nil (T : List (List ℕ)) : egInsertFold [] T = T := rfl

private theorem egInsertFold_append (u v : List ℕ) (T : List (List ℕ)) :
    egInsertFold (u ++ v) T = egInsertFold v (egInsertFold u T) :=
  List.foldl_append

private theorem egInsertList_fst_eq_egInsertFold (w : List ℕ) :
    (egInsertList w).1 = egInsertFold w [] := by
  induction w using reverseRecOn with
  | nil => rfl
  | append_singleton w x ih => simp [egInsertList_append_singleton, egInsertFold, ih]

private theorem egInsertFold_singleton_row {row : List ℕ} (hne : row ≠ [])
    (hpw : row.Pairwise (· < ·)) : egInsertFold row [] = [row] := by
  induction row using reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton p x ih =>
    by_cases hp : p = []
    · subst hp; rfl
    · have hp_pw : p.Pairwise (· < ·) := (pairwise_append.mp hpw).1
      have hle : ∀ z ∈ p, z ≤ x := fun z hz ↦ ((pairwise_append.mp hpw).2.2 z hz x mem_cons_self).le
      rw [egInsertFold_append, ih hp hp_pw, egInsertFold, foldl_cons, foldl_nil,
        egRowInsert_cons_of_eq_none _ ((egRowBump_snd_eq_none_iff x p).mpr hle),
        egRowBump_of_forall_le x p hle]

private theorem egInsertFold_row_above {row r₁ : List ℕ} {ts : List (List ℕ)}
    (hrow : row.Pairwise (· < ·)) (hr₁ : r₁.Pairwise (· < ·)) (hab : row.IsRowAbove r₁) :
    egInsertFold row (r₁ :: ts) = row :: egInsertFold r₁ ts := by
  have hle_take : ∀ m (hm : m < row.length) (z : ℕ), z ∈ row.take m → z ≤ row[m] := by
    intro m hm z hz
    obtain ⟨i, hi, hzi⟩ := getElem_of_mem hz
    simp only [length_take, lt_min_iff] at hi
    rw [getElem_take] at hzi
    have hlt : row[i] < row[m] := (sortedLT_iff_pairwise.mpr hrow).getElem_lt_getElem_iff.mpr hi.1
    exact (hzi ▸ hlt).le
  have hpref : ∀ k ≤ r₁.length,
      egInsertFold (row.take k) (r₁ :: ts) =
        (row.take k ++ r₁.drop k) :: egInsertFold (r₁.take k) ts := by
    intro k hk
    induction k with
    | zero => simp [egInsertFold_nil]
    | succ k ih =>
      have hk_r : k < r₁.length := by omega
      have hk_row : k < row.length := hk_r.trans_le hab.length_le
      have htake_row : row.take (k + 1) = row.take k ++ [row[k]] := by
        rw [take_add_one, getElem?_eq_getElem hk_row]; rfl
      have htake_r₁ : r₁.take (k + 1) = r₁.take k ++ [r₁[k]] := by
        rw [take_add_one, getElem?_eq_getElem hk_r]; rfl
      have hdrop_r₁ : r₁.drop k = r₁[k] :: r₁.drop (k + 1) := drop_eq_getElem_cons hk_r
      have hnotmem : row[k] ∉ row.take k ++ r₁.drop k := by
        rw [mem_append, hdrop_r₁, mem_cons]
        rintro (hz | heq | hz)
        · obtain ⟨i, hi, hzi⟩ := getElem_of_mem hz
          simp only [length_take, lt_min_iff] at hi
          rw [getElem_take] at hzi
          have hlt : row[i] < row[k] :=
            (sortedLT_iff_pairwise.mpr hrow).getElem_lt_getElem_iff.mpr hi.1
          omega
        · have := hab.getElem_lt k hk_row hk_r; omega
        · obtain ⟨i, hi, hzi⟩ := getElem_of_mem hz
          rw [length_drop] at hi; rw [getElem_drop] at hzi
          have hlt : r₁[k] < r₁[k + 1 + i] :=
            (sortedLT_iff_pairwise.mpr hr₁).getElem_lt_getElem_iff.mpr (by omega)
          have := hab.getElem_lt k hk_row hk_r; omega
      have hbump : egRowBump row[k] (row.take k ++ r₁.drop k) =
          (row.take (k + 1) ++ r₁.drop (k + 1), some r₁[k]) := by
        refine (egRowBump_eq_some_iff row[k] r₁[k] _ _).mpr ⟨row.take k, r₁.drop (k + 1),
          by rw [hdrop_r₁], hle_take k hk_row, hab.getElem_lt k hk_row hk_r, ?_⟩
        rw [ite_eq_right (fun hc ↦ hnotmem hc.2), htake_row, append_assoc, cons_append]
        simp
      rw [htake_row, egInsertFold_append, ih (Nat.le_of_succ_le hk), egInsertFold, foldl_cons,
        foldl_nil, egRowInsert_cons_of_eq_some _ (congrArg Prod.snd hbump),
        congrArg Prod.fst hbump, htake_r₁, egInsertFold_append]
      dsimp only
      rw [← htake_row]
      simp [egInsertFold]
  have hfull : ∀ m, r₁.length ≤ m → m ≤ row.length →
      egInsertFold (row.take m) (r₁ :: ts) = row.take m :: egInsertFold r₁ ts := by
    intro m hm1 hm2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
    induction d with
    | zero => simpa using hpref r₁.length le_rfl
    | succ d ih =>
      have hlt_m : r₁.length + d < row.length := by omega
      have htake_m : row.take (r₁.length + d + 1) =
          row.take (r₁.length + d) ++ [row[r₁.length + d]] := by
        rw [take_add_one, getElem?_eq_getElem hlt_m]; rfl
      rw [← add_assoc, htake_m, egInsertFold_append, ih (by omega) (by omega), egInsertFold,
        foldl_cons, foldl_nil, egRowInsert_cons_of_eq_none _ ((egRowBump_snd_eq_none_iff _ _).mpr
          (hle_take (r₁.length + d) hlt_m)),
        egRowBump_of_forall_le _ _ (hle_take (r₁.length + d) hlt_m), ← htake_m]
  simpa using hfull row.length hab.length_le le_rfl

/-- Inserting the row-reading word `egRowWord T` of any `IsEGTableauRows` tableau `T` recovers `T`
as the insertion tableau. -/
theorem egInsertList_fst_egRowWord {T : List (List ℕ)} (hT : T.IsEGTableauRows) :
    (egInsertList (egRowWord T)).1 = T := by
  rw [egInsertList_fst_eq_egInsertFold]
  suffices H : ∀ n : ℕ, ∀ T : List (List ℕ), T.length = n → T.IsEGTableauRows →
      egInsertFold (egRowWord T) [] = T from H T.length T rfl hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn hT
    cases T with
    | nil => simp [egInsertFold_nil]
    | cons row ts =>
      obtain ⟨hne, hpw, hab, hts⟩ := isEGTableauRows_cons.mp hT
      cases ts with
      | nil =>
        rw [egRowWord_cons, egRowWord_nil, nil_append]
        exact egInsertFold_singleton_row hne hpw
      | cons r₁ ts' =>
        have h1 : egInsertFold (egRowWord (r₁ :: ts')) [] = r₁ :: ts' :=
          ih (r₁ :: ts').length (by simp [← hn]) (r₁ :: ts') rfl hts
        have h2 : egInsertFold (egRowWord ts') [] = ts' :=
          ih ts'.length (by simp [← hn]) ts' rfl hts.tail
        rw [egRowWord_cons, egInsertFold_append, h1,
          egInsertFold_row_above hpw (hts.pairwise_lt r₁ mem_cons_self) hab]
        conv_lhs => rw [← h2, ← egInsertFold_append, ← egRowWord_cons, h1]

/-- Inserting the bounded row word `P.finRowWord` of an Edelman--Greene tableau `P` recovers `P`'s
rows. -/
@[simp, grind =]
theorem egInsert_finRowWord_fst {n : ℕ} (P : EGTableau n) :
    (egInsert P.finRowWord).1 = P.rows := by
  rw [egInsert_def, EGTableau.finRowWord_def, egFinRowWord_def,
    map_val_toFinWord (fun x hx ↦ P.lt_sub_one x ((egRowWord_perm_flatten P.rows).subset hx))]
  exact egInsertList_fst_egRowWord P.isEGTableauRows

/-- Building an `EGTableau n` from `P.finRowWord` recovers `P`. -/
@[simp, grind =]
theorem egInsertTableau_finRowWord {n : ℕ} (P : EGTableau n) :
    egInsertTableau P.finRowWord P.isReduced = P :=
  EGTableau.ext (egInsert_finRowWord_fst P)

end Bijection

/-! ### Concrete `[Nontrivial]` Witnesses on `S₃` (`Fin 3`) -/

section Witnesses

/-- Positive witness for `List.IsEGTableauRows`: `[[0, 1], [1]]` is a valid strictly increasing
tableau of shape `(2, 1)`. -/
theorem isEGTableauRows_two_one_witness : List.IsEGTableauRows [[0, 1], [1]] := by
  refine isEGTableauRows_cons.mpr ⟨by simp, by simp, ⟨by simp, ?_⟩,
    isEGTableauRows_cons.mpr ⟨by simp, by simp, by simp, isEGTableauRows_nil⟩⟩
  intro j hu hl
  have hj : j = 0 := by simpa using hl
  subst hj
  simp

/-- Negative witness for `List.IsEGTableauRows`: repeated entries in a row (`[[0, 0]]`) are not
strictly increasing. -/
theorem not_isEGTableauRows_repeated_row : ¬ List.IsEGTableauRows [[0, 0]] := by
  intro h
  have hp := h.pairwise_lt [0, 0] mem_cons_self
  simp at hp

/-- Negative witness for `List.IsEGTableauRows`: equal entries in a column (`[[0], [0]]`) fail
strict column increase. -/
theorem not_isEGTableauRows_repeated_col : ¬ List.IsEGTableauRows [[0], [0]] := by
  intro h
  have hab := (isEGTableauRows_cons.mp h).2.2.1
  have := hab.getElem_lt 0 (by simp) (by simp)
  simp at this

/-- On `Fin 3`, both `[0, 1, 0]` and `[1, 0, 1]` are reduced words for `Fin.revPerm` and insert to
the Edelman--Greene tableau `[[0, 1], [1]]` with distinct recording lattice words `[0, 0, 1]` and
`[0, 1, 0]`. -/
theorem egInsert_revPerm_words_three :
    let ω₁ : List (Fin 2) := [0, 1, 0]
    let ω₂ : List (Fin 2) := [1, 0, 1]
    (permCoxeterSystem 3).IsReduced ω₁ ∧
      (permCoxeterSystem 3).IsReduced ω₂ ∧
      (permCoxeterSystem 3).wordProd ω₁ = (Fin.revPerm : Equiv.Perm (Fin 3)) ∧
      (permCoxeterSystem 3).wordProd ω₂ = (Fin.revPerm : Equiv.Perm (Fin 3)) ∧
      egInsert (n := 3) ω₁ = ([[0, 1], [1]], [0, 0, 1]) ∧
      egInsert (n := 3) ω₂ = ([[0, 1], [1]], [0, 1, 0]) := by
  have hlen : (permCoxeterSystem 3).length (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 := by
    rw [permCoxeterSystem_length_eq_card_inversion]
    decide
  have hmap : ∀ ω : List (Fin 2),
      (ω.map TauCeti.BraidGroup.transposition).prod =
        (ω.map fun i : Fin 2 ↦ Equiv.swap i.castSucc i.succ).prod := fun ω ↦ by
    congr 1
    exact List.map_congr_left fun i _ ↦
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ i
  have hw1 : (permCoxeterSystem 3).wordProd ([0, 1, 0] : List (Fin 2)) = Fin.revPerm := by
    rw [permCoxeterSystem_wordProd, hmap]
    decide
  have hw2 : (permCoxeterSystem 3).wordProd ([1, 0, 1] : List (Fin 2)) = Fin.revPerm := by
    rw [permCoxeterSystem_wordProd, hmap]
    decide
  have hb10 : egRowBump 1 [0] = ([0, 1], none) :=
    egRowBump_of_forall_le 1 [0] (by decide)
  have hb01 : egRowBump 0 [1] = ([0], some 1) :=
    (egRowBump_eq_some_iff 0 1 [1] [0]).mpr ⟨[], [], rfl, by simp, by decide, by simp⟩
  have hb001 : egRowBump 0 [0, 1] = ([0, 1], some 1) :=
    (egRowBump_eq_some_iff 0 1 [0, 1] [0, 1]).mpr
      ⟨[0], [], rfl, by decide, by decide, by simp⟩
  have hins1 : egInsert (n := 3) [0, 1, 0] = ([[0, 1], [1]], [0, 0, 1]) := by
    change egInsertList ([0, 1, 0] : List ℕ) = _
    rw [show ([0, 1, 0] : List ℕ) = ([] ++ [0]) ++ [1] ++ [0] by rfl]
    simp only [egInsertList_append_singleton, egInsertList_nil, egRowInsert_nil,
      egRowInsertIndex_nil,
      egRowInsert_cons_of_eq_none _ (congrArg Prod.snd hb10),
      egRowInsertIndex_cons_of_eq_none _ (congrArg Prod.snd hb10),
      congrArg Prod.fst hb10,
      egRowInsert_cons_of_eq_some _ (congrArg Prod.snd hb001),
      egRowInsertIndex_cons_of_eq_some _ (congrArg Prod.snd hb001),
      congrArg Prod.fst hb001]
    rfl
  have hins2 : egInsert (n := 3) [1, 0, 1] = ([[0, 1], [1]], [0, 1, 0]) := by
    change egInsertList ([1, 0, 1] : List ℕ) = _
    rw [show ([1, 0, 1] : List ℕ) = ([] ++ [1]) ++ [0] ++ [1] by rfl]
    simp only [egInsertList_append_singleton, egInsertList_nil, egRowInsert_nil,
      egRowInsertIndex_nil,
      egRowInsert_cons_of_eq_some _ (congrArg Prod.snd hb01),
      egRowInsertIndex_cons_of_eq_some _ (congrArg Prod.snd hb01),
      congrArg Prod.fst hb01,
      egRowInsert_cons_of_eq_none _ (congrArg Prod.snd hb10),
      egRowInsertIndex_cons_of_eq_none _ (congrArg Prod.snd hb10),
      congrArg Prod.fst hb10]
    rfl
  refine ⟨?_, ?_, hw1, hw2, hins1, hins2⟩
  · change (permCoxeterSystem 3).length ((permCoxeterSystem 3).wordProd [0, 1, 0]) = 3
    rw [hw1, hlen]
  · change (permCoxeterSystem 3).length ((permCoxeterSystem 3).wordProd [1, 0, 1]) = 3
    rw [hw2, hlen]

/-- The type of Edelman--Greene tableaux of order `3` is nontrivial. -/
instance EGTableau.instNontrivial_three : Nontrivial (EGTableau 3) := by
  have hw := egInsert_revPerm_words_three
  refine ⟨⟨[], isEGTableauRows_nil, by simp, by simp [CoxeterSystem.IsReduced]⟩,
    egInsertTableau [0, 1, 0] hw.1, fun h ↦ ?_⟩
  have hr := congrArg EGTableau.rows h
  rw [rows_egInsertTableau, hw.2.2.2.2.1] at hr
  simp at hr

/-- `Fin.revPerm : Equiv.Perm (Fin 3)` has exactly two reduced words (`[0, 1, 0]` and `[1, 0, 1]`).
-/
theorem card_reducedWords_revPerm_three :
    Fintype.card {ω : List (Fin 2) //
        (permCoxeterSystem 3).IsReduced ω ∧
        (permCoxeterSystem 3).wordProd ω = (Fin.revPerm : Equiv.Perm (Fin 3))} = 2 := by
  have hlen : (permCoxeterSystem 3).length (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 := by
    rw [permCoxeterSystem_length_eq_card_inversion]; decide
  have hmap : ∀ ω : List (Fin 2), (ω.map TauCeti.BraidGroup.transposition).prod =
      (ω.map fun i : Fin 2 ↦ Equiv.swap i.castSucc i.succ).prod := fun ω ↦ by
    congr 1; exact List.map_congr_left fun i _ ↦
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ i
  let e :
      {ω : List (Fin 2) // (permCoxeterSystem 3).IsReduced ω ∧
          (permCoxeterSystem 3).wordProd ω = (Fin.revPerm : Equiv.Perm (Fin 3))} ≃
        {f : Fin 3 → Fin 2 //
          ((List.ofFn f).map fun i : Fin 2 ↦ Equiv.swap i.castSucc i.succ).prod =
            (Fin.revPerm : Equiv.Perm (Fin 3))} :=
    { toFun := fun ω ↦
        ⟨fun i ↦ ω.val[i.val]'(by
          have h : (permCoxeterSystem 3).length (Fin.revPerm : Equiv.Perm (Fin 3)) = ω.val.length :=
            (congrArg (permCoxeterSystem 3).length ω.property.2).symm.trans ω.property.1.eq
          rw [hlen] at h; exact h ▸ i.isLt), by
          have hlen_eq : ω.val.length = 3 :=
            (ω.property.1.eq).symm.trans ((congrArg
              (permCoxeterSystem 3).length ω.property.2).trans hlen)
          have hofFn : List.ofFn (fun i : Fin 3 ↦ ω.val[i.val]'(hlen_eq.symm ▸ i.isLt)) = ω.val :=
            ext_getElem (by simp [hlen_eq]) fun i hi _ ↦ by rw [List.getElem_ofFn]
          rw [hofFn, ← hmap, ← permCoxeterSystem_wordProd, ω.property.2]⟩
      invFun := fun f ↦
        ⟨List.ofFn f.val,
          by
            change (permCoxeterSystem 3).length ((permCoxeterSystem 3).wordProd (List.ofFn f.val)) =
              (List.ofFn f.val).length
            rw [permCoxeterSystem_wordProd, hmap, f.property, hlen, length_ofFn],
          by rw [permCoxeterSystem_wordProd, hmap, f.property]⟩
      left_inv := fun ω ↦ Subtype.ext <| by
        have hlen_eq : ω.val.length = 3 := by rw [← ω.property.1.eq, ω.property.2, hlen]
        exact ext_getElem (by simp [hlen_eq]) fun i hi _ ↦ by dsimp only; rw [List.getElem_ofFn]
      right_inv := fun f ↦ Subtype.ext <| by ext i; dsimp only; rw [List.getElem_ofFn] }
  rw [Fintype.card_congr e]; decide

/-- The unique Edelman--Greene tableau of `Fin.revPerm : Equiv.Perm (Fin 3)` has shape `(2, 1)`. -/
theorem egInsertTableau_revPerm_shape_three :
    (egInsertTableau [0, 1, 0] egInsert_revPerm_words_three.1).shape.rowLens = [2, 1] := by
  rw [EGTableau.rowLens_shape, rows_egInsertTableau, egInsert_revPerm_words_three.2.2.2.2.1]
  decide

end Witnesses
end EdelmanGreene
