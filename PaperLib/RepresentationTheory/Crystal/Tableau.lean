module

public import PaperLib.RepresentationTheory.Crystal.RowInsertion
public import TauCeti.Combinatorics.Young.SkewTableau
public import TauCeti.RepresentationTheory.Crystal.Word
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RepresentationTheory.Crystal.Highest

/-!
# Kashiwara--Nakashima Tableau Crystals and Schur Characters

Over `(diagonalRootDatum (n + 1), diagonalRootBase n)` of `GL_{n+1}`, this module encodes bounded
semistandard Young tableaux `BoundedSSYT n μ` by semistandard row-lists and top-to-bottom,
right-to-left reading words, constructs the Kashiwara--Nakashima normal crystal on
`BoundedSSYT (n + 1) μ` with its injective strict reading-word morphism into `B_{n+1}*`, proves
nonemptiness, highest-weight uniqueness, lowering-word generation, and crystal graph connectedness,
identifies the formal character with `diagramSchurPoly` and `diagramKostkaNumber`, and provides
domain-authentic `[Nontrivial]` single-box witnesses over `GL₂`.

## Main declarations

- `TauCeti.BoundedSSYT.toRows`, `TauCeti.BoundedSSYT.ofRows`, `TauCeti.BoundedSSYT.readingWord`,
  `TauCeti.BoundedSSYT.mem_range_readingWord_of_adj`, `TauCeti.BoundedSSYT.crystal`,
  `TauCeti.BoundedSSYT.readingWordHom`.
- `TauCeti.BoundedSSYT.nonempty_iff`, `TauCeti.BoundedSSYT.isHighestWeight_crystal_iff`,
  `TauCeti.BoundedSSYT.exists_fWord_highestWeight`, `TauCeti.BoundedSSYT.connected_crystal_graph`.
- `TauCeti.BoundedSSYT.crystal_wt_eq_exponentToDiagonalWeight`,
  `TauCeti.BoundedSSYT.coeff_formalCharacter_crystal`,
  `TauCeti.BoundedSSYT.coeff_formalCharacter_crystal_eq_kostka`,
  `TauCeti.BoundedSSYT.diagramSchurPoly_eq_sum_formalCharacter`.
- `TauCeti.BoundedSSYT.singleBoxDiagram`, `TauCeti.BoundedSSYT.singleBoxOne`,
  `TauCeti.BoundedSSYT.instNontrivialSingleBoxBoundedSSYT`,
  `TauCeti.BoundedSSYT.isHighestWeight_singleBox_zero`,
  `TauCeti.BoundedSSYT.not_isHighestWeight_singleBox_one`.
-/

public section

namespace TauCeti

namespace BoundedSSYT

open GeneralLinear List

universe u

section Crystal

variable {n : ℕ} {μ : YoungDiagram}

/-- The nonempty rows of `T : BoundedSSYT n μ`, listed from top to bottom and left to right. -/
def toRows (T : BoundedSSYT n μ) : List (List (Fin n)) :=
  ofFn fun i : Fin (μ.colLen 0) ↦ ofFn fun j : Fin (μ.rowLen i) ↦
    ⟨T.val i j, T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩

/-- Defining equation for `TauCeti.BoundedSSYT.toRows`. -/
theorem toRows_def (T : BoundedSSYT n μ) :
    toRows T = ofFn fun i : Fin (μ.colLen 0) ↦ ofFn fun j : Fin (μ.rowLen i) ↦
      ⟨T.val i j, T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩ := (rfl)

/-- The number of rows in `toRows T` equals the height `μ.colLen 0`. -/
@[simp, grind =] theorem length_toRows (T : BoundedSSYT n μ) :
    (toRows T).length = μ.colLen 0 := by simp [toRows_def]

/-- The row lengths of `toRows T` match `μ.rowLens`. -/
@[simp, grind =] theorem map_length_toRows (T : BoundedSSYT n μ) :
    (toRows T).map length = μ.rowLens := by
  simp [toRows_def, YoungDiagram.rowLens, ← ofFn_getElem_eq_map]

/-- The `i`-th row of `toRows T` lists the entries of row `i` of `T` from left to right. -/
@[simp] theorem getElem_toRows (T : BoundedSSYT n μ) (i : ℕ) (hi : i < (toRows T).length) :
    (toRows T)[i] = ofFn fun j : Fin (μ.rowLen i) ↦
      ⟨T.val i j, T.entry_lt (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩ := by simp [toRows_def]

/-- The row list `toRows T` of any bounded semistandard tableau satisfies `List.IsTableauRows`. -/
theorem isTableauRows_toRows (T : BoundedSSYT n μ) : (toRows T).IsTableauRows := by
  refine ⟨?_, ?_, Pairwise.isChain ?_⟩
  · simp only [toRows_def, mem_ofFn]; rintro ⟨i, hi⟩
    have hpos := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)
    have := congrArg length hi; simp at this; omega
  · simp only [toRows_def, forall_mem_ofFn_iff]
    exact fun i ↦ sortedLE_iff_pairwise.mpr (pairwise_ofFn.mpr fun j k hjk ↦
      Fin.mk_le_mk.mpr (T.val.row_weak (Fin.lt_def.mp hjk)
        (YoungDiagram.mem_iff_lt_rowLen.mpr k.isLt)))
  · simp only [toRows_def, pairwise_ofFn]; intro i k hik
    refine ⟨by simpa using μ.rowLen_anti i k (Fin.le_def.mp hik.le), fun j hu hl ↦ ?_⟩
    simp only [length_ofFn] at hu hl
    simpa [Fin.lt_def] using T.val.col_strict (Fin.lt_def.mp hik)
      (YoungDiagram.mem_iff_lt_rowLen.mpr hl)

/-- Decoding a semistandard row-list `P` of shape `μ` into `BoundedSSYT n μ`. -/
def ofRows {P : List (List (Fin n))} (hP : P.IsTableauRows)
    (hshape : P.map length = μ.rowLens) : BoundedSSYT n μ := by
  have hlen : ∀ {i j}, (i, j) ∈ μ → i < P.length := fun h ↦ by
    simpa [← length_map (f := length), hshape] using μ.lt_colLen_zero_of_mem h
  have hjlen : ∀ {i j} (h : (i, j) ∈ μ), j < (P[i]'(hlen h)).length := fun {i j} h ↦ by
    have h1 : (P[i]'(hlen h)).length = μ.rowLen i := by
      rw [← YoungDiagram.getD_rowLens, ← hshape, getD_eq_getElem _ _ (by simpa using hlen h),
        getElem_map]
    exact h1 ▸ YoungDiagram.mem_iff_lt_rowLen.mp h
  refine ⟨{
    entry i j := if h : (i, j) ∈ μ then ((P[i]'(hlen h))[j]'(hjlen h)).val else 0
    row_weak' {i j₁ j₂} hj h₂ := by
      have h₁ := μ.up_left_mem le_rfl hj.le h₂; simp only [h₁, h₂, ↓reduceDIte]
      have hs := sortedLE_iff_pairwise.mp (hP.sortedLE _ (getElem_mem (hlen h₂)))
      exact Fin.le_def.mp ((pairwise_iff_getElem.mp hs) j₁ j₂ (hjlen h₁) (hjlen h₂) hj)
    col_strict' {i₁ i₂ j} hi h₂ := by
      have h₁ := μ.up_left_mem hi.le le_rfl h₂; simp only [h₁, h₂, ↓reduceDIte]
      have hab := (pairwise_iff_getElem.mp hP.isChain.pairwise) i₁ i₂ (hlen h₁) (hlen h₂) hi
      exact Fin.lt_def.mp (hab.getElem_lt j (hjlen h₁) (hjlen h₂))
    zeros' h := dite_eq_right_iff.mpr fun hm ↦ absurd hm h
  }, fun i j h ↦ by
    change (if h' : (i, j) ∈ μ then ((P[i]'(hlen h'))[j]'(hjlen h')).val else 0) < n
    split_ifs; exact ((P[i]'(hlen h))[j]'(hjlen h)).isLt⟩

/-- Entrywise characterization of `TauCeti.BoundedSSYT.ofRows` via `toRows`. -/
@[simp, grind =] theorem toRows_ofRows {P : List (List (Fin n))} (hP : P.IsTableauRows)
    (hshape : P.map length = μ.rowLens) : toRows (ofRows hP hshape) = P := by
  have hlen : P.length = μ.colLen 0 := by simpa using congrArg length hshape
  refine ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
  have hrlen : P[i].length = μ.rowLen i := by
    rw [← YoungDiagram.getD_rowLens, ← hshape,
      getD_eq_getElem _ _ (by simpa using hi2), getElem_map]
  rw [getElem_toRows]; refine ext_getElem (by simp [hrlen]) fun j hj1 hj2 ↦ ?_
  rw [List.getElem_ofFn]
  have hmem : (i, j) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa [hrlen] using hj2)
  ext; change (if _ : (i, j) ∈ μ then (P[i][j]).val else 0) = (P[i][j]).val; split_ifs; rfl

/-- `BoundedSSYT.toRows` is injective. -/
theorem toRows_injective : Function.Injective (toRows (n := n) (μ := μ)) := fun T U h ↦
  Subtype.ext <| _root_.SemistandardYoungTableau.ext fun i j ↦ by
    by_cases hij : (i, j) ∈ μ
    · have hi := μ.lt_colLen_zero_of_mem hij
      have hcell := congrArg (·[j]?) (show (toRows T)[i]'(by simpa using hi) =
        (toRows U)[i]'(by simpa using hi) by simp [h])
      simpa [getElem_toRows, YoungDiagram.mem_iff_lt_rowLen.mp hij] using hcell
    · rw [T.val.zeros hij, U.val.zeros hij]

/-- Applying `ofRows` to `toRows T` recovers `T`. -/
@[simp, grind =] theorem ofRows_toRows (T : BoundedSSYT n μ) :
    ofRows (isTableauRows_toRows T) (map_length_toRows T) = T :=
  toRows_injective (toRows_ofRows _ _)

/-- The **reading word** of `T : BoundedSSYT n μ`, read top to bottom and right to left. -/
def readingWord (T : BoundedSSYT n μ) : List (Fin n) := rowsReadingWord (toRows T)

/-- Defining equation for `TauCeti.BoundedSSYT.readingWord`. -/
theorem readingWord_def (T : BoundedSSYT n μ) : readingWord T = rowsReadingWord (toRows T) := (rfl)

/-- `BoundedSSYT.readingWord` is injective on `BoundedSSYT n μ`. -/
theorem readingWord_injective : Function.Injective (readingWord (n := n) (μ := μ)) := fun T U h ↦
  toRows_injective ((rowsReadingWord_eq_iff_of_map_length_eq
    ((map_length_toRows T).trans (map_length_toRows U).symm)).mp h)

private lemma map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- `(readingWord T).map Fin.val` agrees with `SkewSemistandardYoungTableau.readingWord`. -/
theorem map_val_readingWord (T : BoundedSSYT n μ) :
    (readingWord T).map Fin.val = ((BoundedSkewSSYT.botEquiv n μ).symm T).val.readingWord := by
  rw [readingWord_def, rowsReadingWord_def, SkewSemistandardYoungTableau.readingWord_def,
    toRows_def, List.ofFn_eq_map, ← map_val_finRange (μ.colLen 0)]
  simp only [List.map_map, List.map_flatten, Function.comp_def, List.map_reverse,
    SkewSemistandardYoungTableau.rowReadingWord_def, YoungDiagram.rowLen_bot, Nat.sub_zero,
    List.flatMap_def]
  congr 1; congr 1; funext i; congr 1
  rw [List.ofFn_eq_map, ← List.range_eq_range', ← map_val_finRange (μ.rowLen i),
    List.map_map, List.map_map, Function.comp_def]; congr 1; funext j; simp

private lemma count_map_val {m : ℕ} (l : List (Fin m)) (a : Fin m) :
    (l.map Fin.val).count a.val = l.count a := by
  induction l with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons, List.count_cons, beq_iff_eq, Fin.ext_iff, ih]

/-- The multiplicity of `a` in `readingWord T` equals `BoundedSSYT.weight T a`. -/
@[simp, grind =] theorem count_readingWord (T : BoundedSSYT n μ) (a : Fin n) :
    (readingWord T).count a = BoundedSSYT.weight T a := by
  have h1 := congrArg (List.count a.val) (map_val_readingWord T)
  rw [count_map_val, SkewSemistandardYoungTableau.count_readingWord,
    ← SkewSemistandardYoungTableau.content_botEquiv,
    show SkewSemistandardYoungTableau.botEquiv μ ((BoundedSkewSSYT.botEquiv n μ).symm T).val = T.val
      by ext; simp] at h1
  exact h1.trans (BoundedSSYT.weight_apply T a).symm

/-- Closure of `Set.range readingWord` under adjacency in `(standardCrystal n).wordCrystal`. -/
theorem mem_range_readingWord_of_adj {u' v' : List (Fin (n + 1))}
    (hadj : (standardCrystal.{u} n).wordCrystal.graph.Adj u' v')
    (hu' : u' ∈ Set.range (readingWord (n := n + 1) (μ := μ))) :
    v' ∈ Set.range (readingWord (n := n + 1) (μ := μ)) := by
  obtain ⟨T, rfl⟩ := hu'
  have hRS_T : (robinsonSchensted (readingWord T).reverse).1 = toRows T :=
    robinsonSchensted_fst_reverse_rowsReadingWord (isTableauRows_toRows T)
  have key : ∀ (p : (diagonalRootBase.{u} n).support) (v : List (Fin (n + 1))),
      ((standardCrystal.{u} n).wordCrystal.e p (readingWord T) = some v ∨
        (standardCrystal.{u} n).wordCrystal.f p (readingWord T) = some v) →
      ∃ U : BoundedSSYT (n + 1) μ, readingWord U = v := fun p v hor ↦ by
    obtain ⟨hv_rw, hrec⟩ : v = rowsReadingWord (robinsonSchensted v.reverse).1 ∧
        (robinsonSchensted v.reverse).2 = (robinsonSchensted (readingWord T).reverse).2 := by
      rcases hor with he | hf
      · obtain ⟨he_rs, hrec⟩ := standardCrystal_wordCrystal_e_robinsonSchensted he
        rw [hRS_T, ← readingWord_def, he] at he_rs; exact ⟨Option.some.inj he_rs, hrec⟩
      · obtain ⟨hf_rs, hrec⟩ := standardCrystal_wordCrystal_f_robinsonSchensted hf
        rw [hRS_T, ← readingWord_def, hf] at hf_rs; exact ⟨Option.some.inj hf_rs, hrec⟩
    have hPv := isTableauRows_robinsonSchensted_fst v.reverse
    have hshape_v : (robinsonSchensted v.reverse).1.map length = μ.rowLens := by
      rw [← map_length_toRows T, ← hRS_T]
      exact robinsonSchensted_fst_map_length_eq_of_snd_eq hrec
    exact ⟨ofRows hPv hshape_v, by rw [readingWord_def, toRows_ofRows, ← hv_rw]⟩
  obtain ⟨p, hp | hp⟩ := (standardCrystal.{u} n).wordCrystal.graph_adj_iff.mp hadj
  · exact key p v' (Or.inl hp)
  · exact key p v' (Or.inr ((standardCrystal.{u} n).wordCrystal.f_eq_some_iff.mpr hp))

private noncomputable def readingWordRangeEquiv (n : ℕ) (μ : YoungDiagram) :
    BoundedSSYT (n + 1) μ ≃ Set.range (readingWord (n := n + 1) (μ := μ)) :=
  Equiv.ofInjective (readingWord (n := n + 1) (μ := μ)) readingWord_injective

/-- The **Kashiwara--Nakashima normal crystal** on `BoundedSSYT (n + 1) μ` over `GL_{n+1}`. -/
noncomputable def crystal (n : ℕ) (μ : YoungDiagram) :
    NormalCrystal (diagonalRootDatum.{u} (n + 1)) (diagonalRootBase.{u} n)
      (BoundedSSYT (n + 1) μ) :=
  ((standardCrystal.{u} n).wordCrystal.restrict (Set.range (readingWord (n := n + 1) (μ := μ)))
    fun _ _ hadj hu ↦ mem_range_readingWord_of_adj hadj hu).transport
    (readingWordRangeEquiv n μ).symm

/-- The injective strict morphism `BoundedSSYT (n + 1) μ ↪ B_{n+1}*` via `readingWord`. -/
noncomputable def readingWordHom (n : ℕ) (μ : YoungDiagram) :
    NormalCrystal.StrictHom (crystal.{u} n μ) (standardCrystal.{u} n).wordCrystal where
  toFun := readingWord
  wt_toFun T := by simp [crystal, readingWordRangeEquiv]
  e_toFun p T := by
    rw [crystal, NormalCrystal.transport_e, Equiv.symm_symm, Option.map_map]
    have hcomp' : (readingWord (n := n + 1) (μ := μ)) ∘ ⇑(readingWordRangeEquiv n μ).symm =
        Subtype.val := funext fun x ↦ by
      obtain ⟨U, rfl⟩ := (readingWordRangeEquiv n μ).surjective x; simp [readingWordRangeEquiv]
    rw [hcomp']
    exact (NormalCrystal.unattach_restrict_e (readingWordRangeEquiv n μ T)).symm

/-- Coercing `readingWordHom n μ` to a function yields `BoundedSSYT.readingWord`. -/
@[simp, grind =] theorem coe_readingWordHom (n : ℕ) (μ : YoungDiagram) :
    ⇑(readingWordHom.{u} n μ) = readingWord := (rfl)

/-- Pointwise evaluation of `readingWordHom n μ` at `T` yields `readingWord T`. -/
@[grind =] theorem readingWordHom_apply (T : BoundedSSYT (n + 1) μ) :
    readingWordHom.{u} n μ T = readingWord T := (rfl)

/-- `BoundedSSYT.readingWordHom` is injective. -/
theorem readingWordHom_injective (n : ℕ) (μ : YoungDiagram) :
    Function.Injective (readingWordHom.{u} n μ) := fun _ _ h ↦ readingWord_injective h

/-- The crystal weight of `T` in `BoundedSSYT.crystal n μ` is the word-crystal weight of
`readingWord T`. -/
@[simp, grind =] theorem crystal_wt (T : BoundedSSYT (n + 1) μ) :
    (crystal.{u} n μ).wt T = (standardCrystal.{u} n).wordCrystal.wt (readingWord T) := by
  simpa using ((readingWordHom.{u} n μ).wt_apply T).symm

/-- The raising string length `ε p` on `BoundedSSYT.crystal n μ` agrees with `wordCrystal.ε p` on
`readingWord T`. -/
@[simp, grind =] theorem crystal_ε (p : (diagonalRootBase.{u} n).support)
    (T : BoundedSSYT (n + 1) μ) :
    (crystal.{u} n μ).ε p T = (standardCrystal.{u} n).wordCrystal.ε p (readingWord T) := by
  simpa using ((readingWordHom.{u} n μ).ε_apply p T).symm

/-- The lowering string length `φ p` on `BoundedSSYT.crystal n μ` agrees with `wordCrystal.φ p` on
`readingWord T`. -/
@[simp, grind =] theorem crystal_φ (p : (diagonalRootBase.{u} n).support)
    (T : BoundedSSYT (n + 1) μ) :
    (crystal.{u} n μ).φ p T = (standardCrystal.{u} n).wordCrystal.φ p (readingWord T) := by
  simpa using ((readingWordHom.{u} n μ).φ_apply p T).symm

/-- Raising `T` to `U` in `BoundedSSYT.crystal n μ` is equivalent to raising `readingWord T` to
`readingWord U` in `(standardCrystal n).wordCrystal`. -/
@[simp, grind =] theorem crystal_e_eq_some_iff {p : (diagonalRootBase.{u} n).support}
    {T U : BoundedSSYT (n + 1) μ} : (crystal.{u} n μ).e p T = some U ↔
      (standardCrystal.{u} n).wordCrystal.e p (readingWord T) = some (readingWord U) := by
  have he := (readingWordHom.{u} n μ).e_apply p T
  rw [readingWordHom_apply] at he; rw [he]
  cases (crystal.{u} n μ).e p T <;> simp [readingWord_injective.eq_iff]

/-- Lowering `T` to `U` in `BoundedSSYT.crystal n μ` is equivalent to lowering `readingWord T` to
`readingWord U` in `(standardCrystal n).wordCrystal`. -/
@[simp, grind =] theorem crystal_f_eq_some_iff {p : (diagonalRootBase.{u} n).support}
    {T U : BoundedSSYT (n + 1) μ} : (crystal.{u} n μ).f p T = some U ↔
      (standardCrystal.{u} n).wordCrystal.f p (readingWord T) = some (readingWord U) := by
  rw [(crystal.{u} n μ).f_eq_some_iff, (standardCrystal.{u} n).wordCrystal.f_eq_some_iff,
    crystal_e_eq_some_iff]

end Crystal

section HighestWeightAndCharacter

variable {n : ℕ} {μ : YoungDiagram}

/-- `BoundedSSYT n μ` is nonempty iff `μ.colLen 0 ≤ n`. -/
theorem nonempty_iff : Nonempty (BoundedSSYT n μ) ↔ μ.colLen 0 ≤ n :=
  ⟨fun ⟨T⟩ ↦ not_lt.mp fun hlt ↦ (BoundedSSYT.isEmpty_of_lt_colLen hlt).false T,
    fun hμ ↦ ⟨highestWeight μ hμ⟩⟩

private lemma eq_highestWeight_of_isLatticeWord_readingWord (T : BoundedSSYT n μ)
    (hlat : (((BoundedSkewSSYT.botEquiv n μ).symm T).val.readingWord).IsLatticeWord) :
    T.val = _root_.SemistandardYoungTableau.highestWeight μ := by
  let S := ((BoundedSkewSSYT.botEquiv n μ).symm T).val
  have hrow : ∀ r < μ.colLen 0, ∀ j < μ.rowLen r, T.val r j = r := by
    intro r; induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr j hj
      have hpos := Nat.zero_lt_of_lt hj
      have hj_le : T.val r j ≤ T.val r (μ.rowLen r - 1) := T.val.row_weak_of_le (by omega)
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_one_lt_of_lt hpos))
      suffices hlast : T.val r (μ.rowLen r - 1) ≤ r from
        le_antisymm (hj_le.trans hlast) (T.val.le_entry (YoungDiagram.mem_iff_lt_rowLen.mpr hj))
      by_contra hgt; push Not at hgt
      obtain ⟨k, hk⟩ : ∃ k, T.val r (μ.rowLen r - 1) = k + 1 :=
        ⟨T.val r (μ.rowLen r - 1) - 1, by omega⟩
      have hcnt := List.isLatticeWord_iff.mp hlat _
        (S.flatMap_range_append_prefix_readingWord (i := r) (by simpa using hpos)) k
      have hz : ∀ m ≥ r, ((List.range r).flatMap S.rowReadingWord).count m = 0 := fun m hm ↦ by
        rw [S.count_flatMap_range_rowReadingWord]
        refine Finset.sum_eq_zero fun r' hr' ↦ ?_
        have hr'lt := Finset.mem_range.mp hr'
        rw [S.rowCount_def]; refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
        intro c hc hSc; rw [YoungDiagram.rowLen_bot, Finset.mem_Ico] at hc
        have := ih r' hr'lt (hr'lt.trans hr) c hc.2
        have : T.val r' c = m := by simpa [S] using hSc
        omega
      have hSr : S r (μ.rowLen r - 1) = k + 1 := by simp [S, ← hk]
      rw [hSr, List.count_append, List.count_append, hz (k + 1) (by omega), hz k (by omega)] at hcnt
      simp at hcnt
  ext r j; by_cases hij : (r, j) ∈ μ
  · rw [hrow r (μ.lt_colLen_zero_of_mem hij) j (YoungDiagram.mem_iff_lt_rowLen.mp hij),
      _root_.SemistandardYoungTableau.highestWeight_apply, ite_eq_left hij]
  · rw [T.val.zeros hij, _root_.SemistandardYoungTableau.highestWeight_apply, ite_eq_right hij]

private lemma isHighestWeight_readingWord_highestWeight (hμ : μ.colLen 0 ≤ n + 1) :
    (standardCrystal.{u} n).wordCrystal.IsHighestWeight (readingWord (highestWeight μ hμ)) := by
  rw [NormalCrystal.isHighestWeight_iff_forall_ε_eq_zero]; intro p
  have hrep : ∀ (m : ℕ) (a : Fin (n + 1)) (rest : List (Fin (n + 1))),
      (standardCrystal.{u} n).wordCrystal.ε p (List.replicate m a ++ rest) =
        (if a = (diagonalSimpleNode n p).succ then m else 0) +
          ((standardCrystal.{u} n).wordCrystal.ε p rest -
            if a = (diagonalSimpleNode n p).castSucc then m else 0) := fun m a rest ↦ by
    have hs : (List.replicate m a).SortedLE := sortedLE_iff_pairwise.mpr (Or.inr le_rfl |>
      List.pairwise_replicate.mpr)
    conv_lhs => rw [← List.reverse_replicate]
    rw [NormalCrystal.wordCrystal_ε_append, standardCrystal_wordCrystal_ε_reverse_of_sortedLE p hs,
      standardCrystal_wordCrystal_φ_reverse_of_sortedLE p hs, List.count_replicate,
      List.count_replicate]
    simp only [beq_iff_eq]
  have hrw : readingWord (highestWeight μ hμ) =
      ((List.finRange (μ.colLen 0)).map fun r : Fin (μ.colLen 0) ↦
        List.replicate (μ.rowLen r) (⟨r.val, r.isLt.trans_le hμ⟩ : Fin (n + 1))).flatten := by
    rw [readingWord_def, rowsReadingWord_def, toRows_def, List.ofFn_eq_map, List.map_map]
    congr 1; refine List.map_congr_left fun r _ ↦ ?_
    rw [Function.comp_apply, show (ofFn fun j : Fin (μ.rowLen r) ↦
        (⟨(highestWeight μ hμ).val r j, _⟩ : Fin (n + 1))) =
        List.replicate (μ.rowLen r) ⟨r.val, r.isLt.trans_le hμ⟩ from
      List.ext_getElem (by simp) fun j hj1 _ ↦ by
        ext; simp [_root_.SemistandardYoungTableau.highestWeight_apply,
          YoungDiagram.mem_iff_lt_rowLen.mpr (show j < μ.rowLen r by simpa using hj1)],
      List.reverse_replicate]
  suffices htail : ∀ k ≤ μ.colLen 0, (standardCrystal.{u} n).wordCrystal.ε p
      ((((List.finRange (μ.colLen 0)).drop k).map fun r : Fin (μ.colLen 0) ↦
        List.replicate (μ.rowLen r) (⟨r.val, r.isLt.trans_le hμ⟩ : Fin (n + 1))).flatten) =
      if k = (diagonalSimpleNode n p).val + 1 then
        μ.rowLen ((diagonalSimpleNode n p).val + 1) else 0 by
    rw [hrw]; simpa using htail 0 (Nat.zero_le _)
  intro k hk; obtain ⟨d, hd⟩ : ∃ d, μ.colLen 0 - k = d := ⟨_, rfl⟩
  induction d generalizing k with
  | zero =>
    obtain rfl : k = μ.colLen 0 := by omega
    simp only [show (List.finRange (μ.colLen 0)).drop (μ.colLen 0) = [] by simp,
      List.map_nil, List.flatten_nil, NormalCrystal.wordCrystal_ε_nil]
    split_ifs with h0
    · exact (YoungDiagram.rowLen_eq_zero_iff.mpr h0.le).symm
    · rfl
  | succ d ihd =>
    have hklt : k < μ.colLen 0 := by omega
    rw [show (List.finRange (μ.colLen 0)).drop k =
        ⟨k, hklt⟩ :: (List.finRange (μ.colLen 0)).drop (k + 1) by
        rw [List.drop_eq_getElem_cons (by simpa using hklt)]; simp,
      List.map_cons, List.flatten_cons, hrep, ihd (k + 1) (by omega) (by omega)]
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    by_cases hki : k = (diagonalSimpleNode n p).val
    · subst hki; have := μ.rowLen_anti (diagonalSimpleNode n p).val
        ((diagonalSimpleNode n p).val + 1) (Nat.le_succ _)
      simp only [↓reduceIte, show (diagonalSimpleNode n p).val ≠
        (diagonalSimpleNode n p).val + 1 by omega]; omega
    · by_cases hki1 : k = (diagonalSimpleNode n p).val + 1
      · subst hki1; simp
      · simp [hki, hki1]

/-- **Uniqueness of the highest-weight tableau** in `BoundedSSYT.crystal n μ`. -/
@[grind =] theorem isHighestWeight_crystal_iff (hμ : μ.colLen 0 ≤ n + 1)
    (T : BoundedSSYT (n + 1) μ) :
    (crystal.{u} n μ).IsHighestWeight T ↔ T = highestWeight μ hμ := by
  rw [← (readingWordHom.{u} n μ).isHighestWeight_apply_iff, readingWordHom_apply]
  refine ⟨fun hhw ↦ ?_, fun h ↦ h ▸ isHighestWeight_readingWord_highestWeight hμ⟩
  refine Subtype.ext
    ((eq_highestWeight_of_isLatticeWord_readingWord T ?_).trans (val_highestWeight μ hμ).symm)
  rw [← map_val_readingWord T, List.isLatticeWord_iff]
  rintro pref ⟨q_nat, hq_nat⟩ k
  let p_fin := (readingWord T).take pref.length
  have htake := congrArg (List.take pref.length) hq_nat
  rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, ← List.map_take] at htake
  rw [htake]
  by_cases hkn : k < n
  · let pk : (diagonalRootBase.{u} n).support :=
      ⟨diagonalSimpleRootIndex n ⟨k, hkn⟩, (mem_diagonalRootBase_support n _).mpr ⟨⟨k, hkn⟩, rfl⟩⟩
    have hp_hw := hhw.of_isPrefix (List.take_prefix pref.length (readingWord T))
    have hdom : 0 ≤ (diagonalRootDatum.{u} (n + 1)).coroot' pk.val
        ((standardCrystal.{u} n).wordCrystal.wt p_fin) := by
      change 0 ≤ (diagonalRootDatum.{u} (n + 1)).toLinearMap
        ((standardCrystal.{u} n).wordCrystal.wt p_fin)
        ((diagonalRootDatum.{u} (n + 1)).coroot pk.val)
      rw [← hp_hw.φ_eq_pairing pk]; exact Int.natCast_nonneg _
    rw [diagonalRootDatum_coroot'_apply] at hdom
    simp only [pk, diagonalSimpleRootIndex_fst, diagonalSimpleRootIndex_snd,
      standardCrystal_wordCrystal_wt_apply] at hdom
    have hc1 := count_map_val p_fin (⟨k, hkn⟩ : Fin n).castSucc
    have hc2 := count_map_val p_fin (⟨k, hkn⟩ : Fin n).succ
    simp only [Fin.val_castSucc, Fin.val_succ] at hc1 hc2; rw [hc1, hc2]; omega
  · rw [List.count_eq_zero.mpr fun hm ↦ by
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hm; have := a.isLt; omega]
    exact Nat.zero_le _

/-- **Generation of `BoundedSSYT (n + 1) μ` by lowering words from `highestWeight μ hμ`**. -/
theorem exists_fWord_highestWeight (hμ : μ.colLen 0 ≤ n + 1) (T : BoundedSSYT (n + 1) μ) :
    ∃ w : List (diagonalRootBase.{u} n).support,
      (crystal.{u} n μ).fWord w (highestWeight μ hμ) = some T :=
  (crystal.{u} n μ).exists_fWord_eq_some_of_unique_highest
    (fun U hU ↦ (isHighestWeight_crystal_iff hμ U).mp
      ((crystal.{u} n μ).isHighestWeight_iff.mpr hU)) T

private lemma reachable_of_fWord_eq_some {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} (c : NormalCrystal P b B)
    {w : List b.support} {x y : B} (h : c.fWord w x = some y) : c.graph.Reachable x y := by
  induction w generalizing x with
  | nil => rw [NormalCrystal.fWord_nil] at h; exact Option.some.inj h ▸ SimpleGraph.Reachable.refl x
  | cons i ws ih =>
    obtain ⟨z, hz, hws⟩ := Option.bind_eq_some_iff.mp (NormalCrystal.fWord_cons c i ws x ▸ h)
    exact (c.graph_adj_of_f_eq_some hz).reachable.trans (ih hws)

/-- **Connectedness of the Kashiwara--Nakashima crystal graph** on `BoundedSSYT (n + 1) μ`. -/
theorem connected_crystal_graph (hμ : μ.colLen 0 ≤ n + 1) :
    (crystal.{u} n μ).graph.Connected where
  preconnected T U := by
    obtain ⟨wT, hwT⟩ := exists_fWord_highestWeight.{u} hμ T
    obtain ⟨wU, hwU⟩ := exists_fWord_highestWeight.{u} hμ U
    exact (reachable_of_fWord_eq_some _ hwT).symm.trans (reachable_of_fWord_eq_some _ hwU)
  nonempty := ⟨highestWeight μ hμ⟩

/-- `(BoundedSSYT.crystal n μ).wt T = exponentToDiagonalWeight (BoundedSSYT.weight T)`. -/
@[grind =] theorem crystal_wt_eq_exponentToDiagonalWeight (T : BoundedSSYT (n + 1) μ) :
    (crystal.{u} n μ).wt T = exponentToDiagonalWeight.{u} (BoundedSSYT.weight T) := by
  ext ⟨a⟩; rw [crystal_wt, standardCrystal_wordCrystal_wt_apply, count_readingWord,
    exponentToDiagonalWeight_apply]

/-- **Formal character multiplicity equals Schur coefficient**. -/
theorem coeff_formalCharacter_crystal (d : Fin (n + 1) →₀ ℕ) :
    (crystal.{u} n μ).formalCharacter.coeff (exponentToDiagonalWeight.{u} d) =
      (diagramSchurPoly (n + 1) ℤ μ).coeff d := by
  rw [NormalCrystal.coeff_formalCharacter, coeff_diagramSchurPoly, ← BoundedSSYT.card_weight_eq]
  exact congrArg Nat.cast (Nat.card_congr <| Equiv.subtypeEquivRight fun T ↦ by
    rw [crystal_wt_eq_exponentToDiagonalWeight,
      (exponentToDiagonalWeight_injective (n + 1)).eq_iff])

/-- **Formal character multiplicity equals Kostka number**. -/
theorem coeff_formalCharacter_crystal_eq_kostka (d : Fin (n + 1) →₀ ℕ) :
    (crystal.{u} n μ).formalCharacter.coeff (exponentToDiagonalWeight.{u} d) =
      (diagramKostkaNumber μ (Finsupp.mapDomain Fin.val d) : ℤ) := by
  rw [coeff_formalCharacter_crystal, coeff_diagramSchurPoly]

/-- **Schur polynomial recovered from the crystal formal character**. -/
theorem diagramSchurPoly_eq_sum_formalCharacter :
    diagramSchurPoly (n + 1) ℤ μ =
      ∑ d ∈ (diagramSchurPoly (n + 1) ℤ μ).support,
        MvPolynomial.monomial d
          ((crystal.{u} n μ).formalCharacter.coeff (exponentToDiagonalWeight.{u} d)) := by
  conv_lhs => rw [(diagramSchurPoly (n + 1) ℤ μ).as_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [coeff_formalCharacter_crystal]

end HighestWeightAndCharacter

section Witnesses

open GeneralLinear

/-- The single-box Young diagram `(1)` (`rowLens = [1]`). -/
def singleBoxDiagram : YoungDiagram :=
  YoungDiagram.ofRowLens [1] (List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩)

private lemma mem_singleBoxDiagram_iff {i j : ℕ} :
    (i, j) ∈ singleBoxDiagram ↔ i = 0 ∧ j = 0 := by
  simp [singleBoxDiagram, YoungDiagram.mem_ofRowLens]

/-- Height bound `singleBoxDiagram.colLen 0 ≤ 2` over `GL₂`. -/
theorem colLen_zero_singleBoxDiagram_le : singleBoxDiagram.colLen 0 ≤ 2 :=
  not_lt.mp fun h ↦ by
    have := mem_singleBoxDiagram_iff.mp (YoungDiagram.mem_iff_lt_colLen.mpr h); omega

/-- The single-box tableau over `GL₂` (`Fin 2`) filled with entry `1`. -/
def singleBoxOne : BoundedSSYT 2 singleBoxDiagram :=
  ⟨{ entry i j := if i = 0 ∧ j = 0 then 1 else 0
     row_weak' {_ _ _} hj h₂ := by obtain ⟨rfl, rfl⟩ := mem_singleBoxDiagram_iff.mp h₂; omega
     col_strict' {_ _ _} hi h₂ := by obtain ⟨rfl, rfl⟩ := mem_singleBoxDiagram_iff.mp h₂; omega
     zeros' h := ite_eq_right (mt mem_singleBoxDiagram_iff.mpr h) },
   fun _ _ h ↦ by obtain ⟨rfl, rfl⟩ := mem_singleBoxDiagram_iff.mp h; decide⟩

private lemma highestWeight_ne_singleBoxOne :
    highestWeight singleBoxDiagram colLen_zero_singleBoxDiagram_le ≠ singleBoxOne := fun h ↦
  Nat.zero_ne_one <| (by
      simp [_root_.SemistandardYoungTableau.highestWeight_apply,
        mem_singleBoxDiagram_iff.mpr ⟨rfl, rfl⟩] :
      (highestWeight singleBoxDiagram colLen_zero_singleBoxDiagram_le).val 0 0 = 0).symm.trans
    (congrArg (fun T : BoundedSSYT 2 singleBoxDiagram ↦ T.val 0 0) h)

/-- Domain-authentic `[Nontrivial]` instance on `BoundedSSYT 2 singleBoxDiagram`. -/
instance instNontrivialSingleBoxBoundedSSYT : Nontrivial (BoundedSSYT 2 singleBoxDiagram) :=
  ⟨⟨highestWeight singleBoxDiagram colLen_zero_singleBoxDiagram_le, singleBoxOne,
    highestWeight_ne_singleBoxOne⟩⟩

/-- Positive `[Nontrivial]` witness: entry `0` is highest-weight in
`BoundedSSYT.crystal 1 singleBoxDiagram`. -/
theorem isHighestWeight_singleBox_zero :
    Nontrivial (BoundedSSYT 2 singleBoxDiagram) ∧
      (crystal.{0} 1 singleBoxDiagram).IsHighestWeight
        (highestWeight singleBoxDiagram colLen_zero_singleBoxDiagram_le) :=
  ⟨inferInstance, (isHighestWeight_crystal_iff colLen_zero_singleBoxDiagram_le _).mpr rfl⟩

/-- Negative `[Nontrivial]` witness: entry `1` is not highest-weight in
`BoundedSSYT.crystal 1 singleBoxDiagram`. -/
theorem not_isHighestWeight_singleBox_one :
    Nontrivial (BoundedSSYT 2 singleBoxDiagram) ∧
      ¬ (crystal.{0} 1 singleBoxDiagram).IsHighestWeight singleBoxOne :=
  ⟨inferInstance, fun h ↦ highestWeight_ne_singleBoxOne
    ((isHighestWeight_crystal_iff colLen_zero_singleBoxDiagram_le _).mp h).symm⟩

end Witnesses

end BoundedSSYT

end TauCeti
