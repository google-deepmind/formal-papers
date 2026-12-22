module

public import PaperLib.Combinatorics.Chessboard.RookPolynomial
public import PaperLib.Computability.Complexity.SharpP
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Computability.Complexity.CookLevin.ParsimoniousPolyTime
import PaperLib.Computability.Complexity.OracleReducible
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.ThreeSAT
import PaperLib.Computability.Complexity.Valiant.Reduction
import Mathlib.Tactic.FinCases

/-!
# Valiant's Theorem and `#P`-Completeness of Chessboard Rook Placements

Establishes the canonical equivalence between bounded $n \times n$ chessboard instances
(`Computability.BoardInstance`) and `(0, 1)`-matrices (`Computability.ZeroOneMat`), proves
unconditional `#P`-membership and `#P`-hardness equivalence for full $n$-rook placement counting
under standard Lean axioms, provides polynomial-time base cases on diagonal instances together with
sharpness counterexamples (permanent vs. determinant, grid containment, exponential output bounds,
and encoding injectivity), proves Valiant's theorem (`Computability.valiant_permanent_isSharpPHard`)
unconditionally under standard Lean axioms via parsimonious Cook–Levin `#3SAT` compilation and
Valiant's gadget reduction (`PaperLib.Computability.Complexity.Valiant.Reduction`), and derives
`#P`-completeness of the `(0, 1)`-permanent and full chessboard rook placement counting.

## Main declarations

- **Bounded chessboard instances and `(0, 1)`-matrix equivalence**: `Computability.BoardInstance`,
  `Computability.BoardInstance.ext`, `Computability.boardEquivZeroOneMat`,
  `Computability.encodeBoardInstance`, `Computability.encodeBoardInstance_eq_encodeZeroOneMatrix`,
  `Computability.encodeBoardInstance_injective`, `Computability.boardRookCount`,
  `Computability.boardRookCount_eq_coeff_rookPoly`,
  `Computability.boardRookCount_eq_zeroOnePermCount`,
  `Computability.oracleOf_encodeBoardInstance_eq`, `Computability.boardRookCount_inSharpP`,
  `Computability.valiant_iff_rookPlacement_isSharpPHard`,
  `Computability.rookPlacement_isSharpPComplete_iff`.
- **Base cases and sharpness counterexamples**: `Computability.diagPermIndicator`,
  `Computability.zeroOnePermCount_eq_diagPermIndicator_of_diag`,
  `Computability.computableInPolyTime_diagPermIndicator`,
  `Computability.diagPermIndicator_inSharpP`,
  `Computability.boardRookCount_eq_diagPermIndicator_of_diag`,
  `Computability.boardRookCount_two_witnesses`,
  `Computability.zeroOneMatAllOnes_two_permanent_ne_det`,
  `Computability.exists_zeroOneMat_permanent_ne_det`,
  `Computability.not_rookNumber_eq_permanent_without_subset`,
  `Computability.not_inSharpP_doubleExp_zeroOneMat`,
  `Computability.not_polyTimeTuringReducible_of_noninjective`.
- **Valiant's theorem and `#P`-completeness corollaries**:
  `Computability.valiant_permanent_isSharpPHard`,
  `Computability.valiant_permanent_isSharpPComplete`, `Computability.rookPlacement_isSharpPHard`,
  `Computability.rookPlacement_isSharpPComplete`.

## References

* Peter Kagey, *Ranking and Unranking Restricted Permutations*, arXiv:2210.17021 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Computability

open Combinatorics Polynomial Turing

/-! ### Section 1: Bounded Chessboard Instances and Equivalence with `(0, 1)`-Matrices -/

/-- Canonical carrier for bounded `n × n` chessboard instances: a side length `n : ℕ` paired
with a subboard `B ⊆ squareGrid n`. -/
abbrev BoardInstance : Type :=
  Σ n : ℕ, {B : Finset (ℕ × ℕ) // B ⊆ squareGrid n}

/-- Extensionality for `Computability.BoardInstance`. -/
@[ext (iff := false)]
theorem BoardInstance.ext {B₁ B₂ : BoardInstance} (hn : B₁.1 = B₂.1)
    (hmem : ∀ i j : Fin B₁.1, ((i.val, j.val) ∈ B₁.2.val ↔ (i.val, j.val) ∈ B₂.2.val)) :
    B₁ = B₂ := by
  rcases B₁ with ⟨n₁, ⟨S₁, hS₁⟩⟩
  rcases B₂ with ⟨n₂, ⟨S₂, hS₂⟩⟩
  dsimp only at hn
  subst hn
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  ext ⟨r, c⟩
  constructor <;> intro hc
  · have hgrid := mem_squareGrid_iff.mp (hS₁ hc)
    exact (hmem ⟨r, hgrid.1⟩ ⟨c, hgrid.2⟩).mp hc
  · have hgrid := mem_squareGrid_iff.mp (hS₂ hc)
    exact (hmem ⟨r, hgrid.1⟩ ⟨c, hgrid.2⟩).mpr hc

/-- Canonical bijection between bounded `n × n` chessboard instances and `(0, 1)`-matrices. -/
@[expose] def boardEquivZeroOneMat : BoardInstance ≃ ZeroOneMat where
  toFun B := ⟨B.1, Matrix.of fun i j ↦ decide ((i.val, j.val) ∈ B.2.val)⟩
  invFun M :=
    ⟨M.1,
      ⟨(squareGrid M.1).filter fun c ↦
          if hc : c.1 < M.1 ∧ c.2 < M.1 then M.2 ⟨c.1, hc.1⟩ ⟨c.2, hc.2⟩ = true else False,
        Finset.filter_subset _ _⟩⟩
  left_inv B := by
    refine BoardInstance.ext rfl fun i j ↦ ?_
    simp [mem_squareGrid_iff]
  right_inv M := by
    refine ZeroOneMat.ext rfl fun i j ↦ ?_
    simp [mem_squareGrid_iff]

@[simp, grind =]
lemma boardEquivZeroOneMat_apply_fst (B : BoardInstance) :
    (boardEquivZeroOneMat B).1 = B.1 := rfl

@[simp, grind =]
lemma boardEquivZeroOneMat_apply_snd (B : BoardInstance) (i j : Fin B.1) :
    (boardEquivZeroOneMat B).2 i j = decide ((i.val, j.val) ∈ B.2.val) := rfl

@[simp, grind =]
lemma boardEquivZeroOneMat_symm_apply_fst (M : ZeroOneMat) :
    (boardEquivZeroOneMat.symm M).1 = M.1 := rfl

@[simp, grind =]
lemma mem_boardEquivZeroOneMat_symm_snd {M : ZeroOneMat} {c : ℕ × ℕ} :
    c ∈ (boardEquivZeroOneMat.symm M).2.val ↔
      ∃ (h1 : c.1 < M.1) (h2 : c.2 < M.1), M.2 ⟨c.1, h1⟩ ⟨c.2, h2⟩ = true := by
  simp only [boardEquivZeroOneMat, Equiv.coe_fn_symm_mk, Finset.mem_filter, mem_squareGrid_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)] at hc
    exact ⟨h1, h2, decide_eq_true_eq.mp (by simpa using hc)⟩
  · rintro ⟨h1, h2, hc⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩)]
    exact decide_eq_true hc

/-- Canonical encoding of `B : BoardInstance` into `List (Bool ⊕ Unit)` pairing unary side length
`B.1` with the row-major indicator bits of `B.2.1` over `squareGrid B.1`. -/
@[expose] def encodeBoardInstance (B : BoardInstance) : List (Bool ⊕ Unit) :=
  (encodeProdList unaryUnit id
    (B.1, (List.finRange B.1).flatMap fun i ↦
      (List.finRange B.1).map fun j ↦ decide ((i.val, j.val) ∈ B.2.val))).map Sum.swap

lemma encodeBoardInstance_def (B : BoardInstance) :
    encodeBoardInstance B =
      (encodeProdList unaryUnit id
        (B.1, (List.finRange B.1).flatMap fun i ↦
          (List.finRange B.1).map fun j ↦ decide ((i.val, j.val) ∈ B.2.val))).map Sum.swap := rfl

/-- `encodeBoardInstance B` matches `encodeZeroOneMatrix (boardEquivZeroOneMat B)` identically. -/
theorem encodeBoardInstance_eq_encodeZeroOneMatrix (B : BoardInstance) :
    encodeBoardInstance B = encodeZeroOneMatrix (boardEquivZeroOneMat B) := rfl

@[simp, grind =]
lemma length_encodeBoardInstance (B : BoardInstance) :
    (encodeBoardInstance B).length = B.1 + B.1 * B.1 := by
  rw [encodeBoardInstance_eq_encodeZeroOneMatrix, length_encodeZeroOneMatrix,
    boardEquivZeroOneMat_apply_fst]

/-- `encodeBoardInstance` is injective on `BoardInstance`. -/
theorem encodeBoardInstance_injective : Function.Injective encodeBoardInstance := by
  intro B₁ B₂ h
  rw [encodeBoardInstance_eq_encodeZeroOneMatrix, encodeBoardInstance_eq_encodeZeroOneMatrix] at h
  exact boardEquivZeroOneMat.injective (encodeZeroOneMatrix_injective h)

/-- Full `B.1`-rook placement count on a bounded chessboard instance `B : BoardInstance`. -/
@[expose] def boardRookCount (B : BoardInstance) : ℕ :=
  rookNumber B.2.val B.1

lemma boardRookCount_def (B : BoardInstance) :
    boardRookCount B = rookNumber B.2.val B.1 := rfl

/-- Coefficient characterization: `boardRookCount B` equals `[X ^ B.1] (rookPoly ℕ B.2.1)`. -/
theorem boardRookCount_eq_coeff_rookPoly (B : BoardInstance) :
    boardRookCount B = (rookPoly ℕ B.2.val).coeff B.1 := by
  rw [boardRookCount_def, coeff_rookPoly, Nat.cast_id]

/-- Exact bridge between full rook placements and `(0, 1)`-matrix permanents under
`boardEquivZeroOneMat`. -/
theorem boardRookCount_eq_zeroOnePermCount (B : BoardInstance) :
    boardRookCount B = zeroOnePermCount (boardEquivZeroOneMat B) := by
  rw [boardRookCount_def, rookNumber_eq_permanent_boardMatrix B.2.property, zeroOnePermCount_def]
  change (boardMatrix ℕ B.1 B.2.val).permanent =
    (Matrix.map (Matrix.of fun i j : Fin B.1 ↦ decide ((i.val, j.val) ∈ B.2.val))
      fun b ↦ if b then (1 : ℕ) else 0).permanent
  congr 1
  ext i j
  simp [boardMatrix_apply]

/-- Dual permanent-to-rook bridge along `boardEquivZeroOneMat.symm`. -/
theorem zeroOnePermCount_eq_boardRookCount_symm (M : ZeroOneMat) :
    zeroOnePermCount M = boardRookCount (boardEquivZeroOneMat.symm M) := by
  rw [boardRookCount_eq_zeroOnePermCount, boardEquivZeroOneMat.apply_symm_apply]

/-- The counting oracles induced by `(encodeBoardInstance, boardRookCount)` and
`(encodeZeroOneMatrix, zeroOnePermCount)` are literally equal as functions `List (Bool ⊕ Unit) →
List Bool`. -/
theorem oracleOf_encodeBoardInstance_eq :
    oracleOf encodeBoardInstance boardRookCount =
      oracleOf encodeZeroOneMatrix zeroOnePermCount := by
  classical
  funext q
  rw [oracleOf_def, oracleOf_def]
  have hex : (∃ B : BoardInstance, encodeBoardInstance B = q) ↔
      ∃ M : ZeroOneMat, encodeZeroOneMatrix M = q := by
    constructor
    · rintro ⟨B, rfl⟩
      exact ⟨boardEquivZeroOneMat B, encodeBoardInstance_eq_encodeZeroOneMatrix B⟩
    · rintro ⟨M, rfl⟩
      exact ⟨boardEquivZeroOneMat.symm M, by
        rw [encodeBoardInstance_eq_encodeZeroOneMatrix, boardEquivZeroOneMat.apply_symm_apply]⟩
  by_cases hq : ∃ B : BoardInstance, encodeBoardInstance B = q
  · have hqM : ∃ M : ZeroOneMat, encodeZeroOneMatrix M = q := hex.mp hq
    rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hqM)]
    have hMeq : boardEquivZeroOneMat hq.choose = hqM.choose :=
      encodeZeroOneMatrix_injective
        ((encodeBoardInstance_eq_encodeZeroOneMatrix hq.choose).symm.trans
          (hq.choose_spec.trans hqM.choose_spec.symm))
    rw [boardRookCount_eq_zeroOnePermCount, hMeq]
  · have hqM : ¬ ∃ M : ZeroOneMat, encodeZeroOneMatrix M = q := fun h ↦ hq (hex.mpr h)
    rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false hqM)]

/-- Unconditional `#P`-membership of full chessboard rook placement counting (`boardRookCount`),
proved under standard Lean axioms by transport from `zeroOnePermCount_inSharpP`. -/
theorem boardRookCount_inSharpP : InSharpP encodeBoardInstance boardRookCount := by
  rcases inSharpP_iff.mp zeroOnePermCount_inSharpP with ⟨q, V₀, hV₀, hcnt₀⟩
  rcases computableInPolyTime_iff.mp hV₀ with ⟨M₀⟩
  let V : BoardInstance × List Bool → Bool := fun p ↦ V₀ (boardEquivZeroOneMat p.1, p.2)
  have hV : ComputableInPolyTime (encodeProdList encodeBoardInstance id) encodeBool V :=
    computableInPolyTime_iff.mpr ⟨{ M₀ with
      outputsFun := fun ⟨B, w⟩ ↦ by
        simpa [V, encodeBoardInstance_eq_encodeZeroOneMatrix] using
          M₀.outputsFun (boardEquivZeroOneMat B, w) }⟩
  refine inSharpP_iff.mpr ⟨q, V, hV, fun B ↦ ?_⟩
  rw [boardRookCount_eq_zeroOnePermCount, hcnt₀ (boardEquivZeroOneMat B),
    ← encodeBoardInstance_eq_encodeZeroOneMatrix]

/-- `#P`-hardness of `zeroOnePermCount` and `#P`-hardness of `boardRookCount` are unconditionally
equivalent under standard Lean axioms. -/
theorem valiant_iff_rookPlacement_isSharpPHard :
    IsSharpPHard encodeZeroOneMatrix zeroOnePermCount ↔
      IsSharpPHard encodeBoardInstance boardRookCount :=
  ⟨IsSharpPHard.of_oracle_eq oracleOf_encodeBoardInstance_eq.symm,
   IsSharpPHard.of_oracle_eq oracleOf_encodeBoardInstance_eq⟩

/-- `#P`-completeness of `boardRookCount` is unconditionally equivalent to `#P`-hardness of
`zeroOnePermCount` under standard Lean axioms. -/
theorem rookPlacement_isSharpPComplete_iff :
    IsSharpPComplete encodeBoardInstance boardRookCount ↔
      IsSharpPHard encodeZeroOneMatrix zeroOnePermCount := by
  rw [isSharpPComplete_iff, valiant_iff_rookPlacement_isSharpPHard]
  exact and_iff_right boardRookCount_inSharpP

/-! ### Section 2: Unmarked Base Cases and Sharpness Counterexamples -/

/-- Diagonal permanent indicator on `(0, 1)`-matrices: `1` if every diagonal entry is `true`, and
`0` otherwise. -/
@[expose] def diagPermIndicator (M : ZeroOneMat) : ℕ :=
  if ∀ i : Fin M.1, M.2 i i = true then 1 else 0

lemma diagPermIndicator_def (M : ZeroOneMat) :
    diagPermIndicator M = if ∀ i : Fin M.1, M.2 i i = true then 1 else 0 := rfl

private def matRowMajorBits (M : ZeroOneMat) : List Bool :=
  (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j

private lemma matRowMajorBits_length (M : ZeroOneMat) :
    (matRowMajorBits M).length = M.1 * M.1 := by
  simp [matRowMajorBits, List.length_flatMap, List.sum_replicate]

private lemma flatMap_finRange_getElem_local {n : ℕ} (f : Fin n → List Bool)
    (hlen : ∀ i : Fin n, (f i).length = n) (i j : Fin n) :
    ((List.finRange n).flatMap f)[i.val * n + j.val]'(by
        rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
          List.length_finRange, List.sum_replicate, smul_eq_mul]; nlinarith [i.isLt, j.isLt]) =
      (f i)[j.val]'(by rw [hlen i]; exact j.isLt) := by
  have haux : ∀ (L : List (Fin n)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * n + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * n + j.val - (f a).length = k * n + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa using haux (List.finRange n) i.val (by simp)

private lemma matRowMajorBits_getD (M : ZeroOneMat) (i j : Fin M.1) :
    (matRowMajorBits M).getD (i.val * M.1 + j.val) false = M.2 i j := by
  have hidx : i.val * M.1 + j.val < (matRowMajorBits M).length := by
    rw [matRowMajorBits_length]; nlinarith [i.isLt, j.isLt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  simpa [matRowMajorBits] using
    flatMap_finRange_getElem_local (fun a ↦ (List.finRange M.1).map fun b ↦ M.2 a b)
      (fun _ ↦ by simp) i j

private lemma diagCheckBool_eq_true_iff (M : ZeroOneMat) :
    (List.range M.1).all (fun i ↦ (matRowMajorBits M).getD (i * M.1 + i) false) = true ↔
      ∀ i : Fin M.1, M.2 i i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i
    have hi := h i.val (List.mem_range.mpr i.isLt)
    rwa [matRowMajorBits_getD M i i] at hi
  · intro h i hi
    have hi' : i < M.1 := List.mem_range.mp hi
    rw [matRowMajorBits_getD M ⟨i, hi'⟩ ⟨i, hi'⟩]
    exact h ⟨i, hi'⟩

private def diagCheckBool (M : ZeroOneMat) : Bool :=
  (List.range M.1).all fun i ↦ (matRowMajorBits M).getD (i * M.1 + i) false

private lemma computableInPolyTime_diagCheckBool :
    ComputableInPolyTime encodeZeroOneMatrix encodeBool diagCheckBool := by
  have hDim : ComputableInPolyTime encodeZeroOneMatrix unaryUnit (fun M ↦ M.1) := by
    rcases computableInPolyTime_iff.mp (ComputableInPolyTime.comp
      (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit))
      (computableInPolyTime_length (id : List Unit → List Unit))) with ⟨Md⟩
    refine computableInPolyTime_iff.mpr ⟨{ Md with outputsFun := fun M ↦ ?_ }⟩
    have hout := Md.outputsFun (encodeZeroOneMatrix M)
    have heq : (List.filterMap Sum.getRight? (encodeZeroOneMatrix M)).length = M.1 := by
      simp [encodeZeroOneMatrix_def, List.filterMap_append, List.filterMap_map,
        Function.comp_def]
    simpa only [Function.comp_apply, id_eq, heq] using hout
  have hBits : ComputableInPolyTime encodeZeroOneMatrix (id : List Bool → List Bool)
      matRowMajorBits := by
    refine (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode
      fun M ↦ ?_
    simp [encodeZeroOneMatrix_def, matRowMajorBits, List.filterMap_append, List.filterMap_map,
      Function.comp_def]
  let enc := encodeProdList encodeZeroOneMatrix unaryUnit
  have hM : ComputableInPolyTime enc encodeZeroOneMatrix (fun p ↦ p.1) :=
    computableInPolyTime_fst encodeZeroOneMatrix unaryUnit
  have hi : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2) :=
    computableInPolyTime_snd encodeZeroOneMatrix unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := hM.comp hDim
  have hIdx : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2 * p.1.1 + p.2) :=
    (((hi.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hi).comp
      computableInPolyTime_add_unary
  have hEntry : ComputableInPolyTime enc encodeBool
      (fun p ↦ (matRowMajorBits p.1).getD (p.2 * p.1.1 + p.2) false) :=
    ((hM.comp hBits).prodMk hIdx).comp computableInPolyTime_list_getD
  exact hDim.forall_lt hEntry

/-- On every diagonal `(0, 1)`-matrix (`∀ i ≠ j, M.2 i j = false`), `zeroOnePermCount M` equals
`diagPermIndicator M`. -/
theorem zeroOnePermCount_eq_diagPermIndicator_of_diag {M : ZeroOneMat}
    (hdiag : ∀ i j : Fin M.1, i ≠ j → M.2 i j = false) :
    zeroOnePermCount M = diagPermIndicator M := by
  rw [zeroOnePermCount_eq_natCard, diagPermIndicator_def]
  by_cases h : ∀ i : Fin M.1, M.2 i i = true
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]
    have _ : Unique {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true} :=
      { default := ⟨1, fun j ↦ h j⟩
        uniq := fun ⟨σ, hσ⟩ ↦ Subtype.ext <| Equiv.ext fun j ↦ by
          by_contra hne
          have hf := hdiag (σ j) j hne
          have ht := hσ j
          rw [hf] at ht
          cases ht }
    exact Nat.card_unique
  · rw [ite_eq_right_iff.mpr fun hall ↦ (h hall).elim]
    have _ : IsEmpty {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true} := ⟨fun ⟨σ, hσ⟩ ↦ by
      apply h
      intro i
      by_cases heq : σ i = i
      · have hti := hσ i
        rwa [heq] at hti
      · have hf := hdiag (σ i) i heq
        have ht := hσ i
        rw [hf] at ht
        cases ht⟩
    exact Nat.card_of_isEmpty

/-- Polynomial-time computability of `diagPermIndicator` under standard Lean axioms
(`ComputableInPolyTime encodeZeroOneMatrix encodeBinaryNat diagPermIndicator`). -/
theorem computableInPolyTime_diagPermIndicator :
    ComputableInPolyTime encodeZeroOneMatrix encodeBinaryNat diagPermIndicator := by
  have hCond : ComputableInPolyTime encodeZeroOneMatrix (id : List Bool → List Bool)
      (fun M ↦ if diagCheckBool M then [true] else []) :=
    ComputableInPolyTime.ite computableInPolyTime_diagCheckBool
      (computableInPolyTime_const encodeZeroOneMatrix (id : List Bool → List Bool) [true])
      (computableInPolyTime_const encodeZeroOneMatrix (id : List Bool → List Bool) [])
  rcases computableInPolyTime_iff.mp hCond with ⟨Mc⟩
  refine computableInPolyTime_iff.mpr ⟨{ Mc with outputsFun := fun M ↦ ?_ }⟩
  have heq : encodeBinaryNat (diagPermIndicator M) = if diagCheckBool M then [true] else [] := by
    rw [diagPermIndicator_def]
    by_cases h : ∀ i : Fin M.1, M.2 i i = true
    · have hc : diagCheckBool M = true := (diagCheckBool_eq_true_iff M).mpr h
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hc).elim, encodeBinaryNat_def, Nat.one_bits]
    · have hc : diagCheckBool M = false := Bool.eq_false_iff.mpr fun ht ↦
        h ((diagCheckBool_eq_true_iff M).mp ht)
      rw [ite_eq_right_iff.mpr fun hall ↦ (h hall).elim,
        ite_eq_right_iff.mpr fun ht ↦ absurd ht (by rw [hc]; simp), encodeBinaryNat_zero]
  have hout := Mc.outputsFun M
  dsimp only [id_eq] at hout
  rwa [heq]

/-- Unconditional `#P`-membership of `diagPermIndicator`. -/
theorem diagPermIndicator_inSharpP : InSharpP encodeZeroOneMatrix diagPermIndicator := by
  refine inSharpP_iff.mpr ⟨0, diagCheckBool ∘ Prod.fst,
    (computableInPolyTime_fst encodeZeroOneMatrix (id : List Bool → List Bool)).comp
      computableInPolyTime_diagCheckBool, fun M ↦ ?_⟩
  simp only [Polynomial.eval_zero, allBoolListsLe_zero, List.countP_cons, List.countP_nil,
    Function.comp_apply, diagPermIndicator_def]
  by_cases h : ∀ i : Fin M.1, M.2 i i = true
  · have hc : diagCheckBool M = true := (diagCheckBool_eq_true_iff M).mpr h
    simp [h, hc]
  · have hc : diagCheckBool M = false := Bool.eq_false_iff.mpr fun ht ↦
      h ((diagCheckBool_eq_true_iff M).mp ht)
    simp [h, hc]

/-- Base-case reduction for diagonal boards: if `B.2.1` lies solely on the main diagonal
(`∀ c ∈ B.2.1, c.1 = c.2`), then `boardRookCount B = diagPermIndicator (boardEquivZeroOneMat B)`.
-/
theorem boardRookCount_eq_diagPermIndicator_of_diag {B : BoardInstance}
    (hdiag : ∀ c ∈ B.2.val, c.1 = c.2) :
    boardRookCount B = diagPermIndicator (boardEquivZeroOneMat B) := by
  rw [boardRookCount_eq_zeroOnePermCount]
  refine zeroOnePermCount_eq_diagPermIndicator_of_diag fun i j hne ↦ ?_
  change decide ((i.val, j.val) ∈ B.2.val) = false
  rw [decide_eq_false_iff_not]
  intro hmem
  exact hne (Fin.ext (hdiag (i.val, j.val) hmem))

/-- Concrete `2 × 2` bounded board witnesses: the full `2 × 2` grid has `boardRookCount = 2`,
the `2 × 2` derangement board `{(0, 1), (1, 0)}` has `boardRookCount = 1`, and the singleton
board `{(0, 0)}` inside `squareGrid 2` has `boardRookCount = 0`. -/
theorem boardRookCount_two_witnesses :
    boardRookCount ⟨2, ⟨squareGrid 2, Finset.Subset.rfl⟩⟩ = 2 ∧
      boardRookCount ⟨2, ⟨{(0, 1), (1, 0)}, by decide⟩⟩ = 1 ∧
      boardRookCount ⟨2, ⟨{(0, 0)}, by decide⟩⟩ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [boardRookCount_def] using rookNumber_squareGrid_two_two
  · simpa [boardRookCount_def] using rookNumber_derangement_two
  · rw [boardRookCount_eq_diagPermIndicator_of_diag (by decide), diagPermIndicator_def]
    decide

/-- **Permanent vs. determinant sharpness on $J_2$**: for the `2 × 2` all-ones matrix
`zeroOneMatAllOnes 2`, `zeroOnePermCount = 2` while `det = 0` over `ℤ`, separating the
`#P`-complete permanent from the polynomial-time computable determinant. -/
theorem zeroOneMatAllOnes_two_permanent_ne_det :
    zeroOnePermCount (zeroOneMatAllOnes 2) = 2 ∧
      ((zeroOneMatAllOnes 2).2.map fun b ↦ if b then (1 : ℤ) else 0).det = 0 ∧
      (zeroOnePermCount (zeroOneMatAllOnes 2) : ℤ) ≠
        ((zeroOneMatAllOnes 2).2.map fun b ↦ if b then (1 : ℤ) else 0).det := by
  have hperm : zeroOnePermCount (zeroOneMatAllOnes 2) = 2 := by
    rw [zeroOnePermCount_zeroOneMatAllOnes 2]
    decide
  have hdet : ((zeroOneMatAllOnes 2).2.map fun b ↦ if b then (1 : ℤ) else 0).det = 0 := by
    change (Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℤ))).det = 0
    rw [Matrix.det_fin_two]
    norm_num
  exact ⟨hperm, hdet, by rw [hperm, hdet]; decide⟩

/-- Existential permanent vs. determinant sharpness witness derived from
`Computability.zeroOneMatAllOnes_two_permanent_ne_det`. -/
theorem exists_zeroOneMat_permanent_ne_det :
    ∃ M : ZeroOneMat,
      (zeroOnePermCount M : ℤ) ≠ ((M.2.map fun b ↦ if b then (1 : ℤ) else 0)).det :=
  ⟨zeroOneMatAllOnes 2, zeroOneMatAllOnes_two_permanent_ne_det.2.2⟩

/-- **Grid-containment sharpness**: dropping `B ⊆ squareGrid n` breaks the permanent
identification `rookNumber B n = (boardMatrix ℕ n B).permanent` at `n = 1`, `B = {(0, 0), (1, 1)}`.
-/
theorem not_rookNumber_eq_permanent_without_subset :
    let B : Finset (ℕ × ℕ) := {(0, 0), (1, 1)}
    ¬ (B ⊆ squareGrid 1) ∧ rookNumber B 1 = 2 ∧ (boardMatrix ℕ 1 B).permanent = 1 ∧
      rookNumber B 1 ≠ (boardMatrix ℕ 1 B).permanent := by
  intro B
  have hnot : ¬ (B ⊆ squareGrid 1) := by decide
  have hperm : (boardMatrix ℕ 1 B).permanent = 1 := by decide
  have hrk : rookNumber B 1 = 2 := by
    rw [rookNumber_def]
    have hfilt : (rookPlacements B).filter (fun ρ ↦ ρ.card = 1) = {{(0, 0)}, {(1, 1)}} := by
      decide
    rw [hfilt]
    decide
  exact ⟨hnot, hrk, hperm, by omega⟩

private lemma sq_lt_two_pow_of_five_le (k : ℕ) (hk : 5 ≤ k) : k * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hmul : 2 * m + 1 < m * m := by nlinarith
    rw [pow_succ']
    nlinarith

private lemma exists_nat_two_pow_gt_poly_eval (p : Polynomial ℕ) :
    ∃ n : ℕ, p.eval (n + n * n) < 2 ^ n := by
  let C : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  let d : ℕ := p.natDegree
  let m : ℕ := C + 2 * d + 5
  let n : ℕ := 2 ^ m
  have hdeg : ∀ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * (n + n * n) ^ i ≤ p.coeff i * (n + n * n) ^ d := fun i hi ↦ by
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : 1 ≤ n + n * n := by
      have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos hi_le)
  have heval_le : p.eval (n + n * n) ≤ C * (n + n * n) ^ d := by
    rw [Polynomial.eval_eq_sum_range]
    calc
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n + n * n) ^ i
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n + n * n) ^ d :=
          Finset.sum_le_sum hdeg
      _ = C * (n + n * n) ^ d := by rw [← Finset.sum_mul]
  have hbase : n + n * n ≤ 2 ^ (2 * m + 1) := by
    have hn_sq : n * n = 2 ^ (2 * m) := by
      simp only [n, ← pow_add]
      congr 1
      omega
    have hn_le : n ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ']
    omega
  have hC_le : C ≤ 2 ^ C := Nat.lt_pow_self (by decide : 1 < 2) |>.le
  have hprod_le : C * (n + n * n) ^ d ≤ 2 ^ (C + (2 * m + 1) * d) := by
    calc
      C * (n + n * n) ^ d ≤ 2 ^ C * (2 ^ (2 * m + 1)) ^ d :=
        Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hbase d)
      _ = 2 ^ (C + (2 * m + 1) * d) := by rw [← pow_mul, ← pow_add]
  have hexp : C + (2 * m + 1) * d < n := by
    have hsq := sq_lt_two_pow_of_five_le m (by omega)
    have h1 : C + d < 5 * m := by dsimp only [m]; omega
    have hlin : C + (2 * m + 1) * d < m * m := by
      calc
        C + (2 * m + 1) * d = 2 * d * m + (C + d) := by ring
        _ < 2 * d * m + 5 * m := Nat.add_lt_add_left h1 _
        _ ≤ m * m := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right m (by dsimp only [m]; omega)
    exact hlin.trans hsq
  exact ⟨n, heval_le.trans_lt (hprod_le.trans_lt (Nat.pow_lt_pow_right (by decide) hexp))⟩

/-- **Exponential-envelope sharpness**: `M ↦ 2 ^ (2 ^ M.1)` is not in
`InSharpP encodeZeroOneMatrix`, showing that `#P`-membership strictly constrains growth by
`2 ^ poly(M.1 + M.1 ^ 2)` beyond mere `#P`-hardness. -/
theorem not_inSharpP_doubleExp_zeroOneMat :
    ¬ InSharpP encodeZeroOneMatrix (fun M ↦ 2 ^ (2 ^ M.1)) := by
  intro h
  obtain ⟨p, hp⟩ := h.le_two_pow_poly
  obtain ⟨n, hn⟩ := exists_nat_two_pow_gt_poly_eval p
  have hle := hp (zeroOneMatZero n)
  rw [length_encodeZeroOneMatrix] at hle
  change 2 ^ (2 ^ n) ≤ 2 ^ p.eval (n + n * n) at hle
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  omega

private lemma tm2_iterate_halt {tm : FinTM2} (s : ℕ) (l : List (tm.Γ tm.k₁)) :
    (flip bind tm.step)^[s] (some (haltList tm l)) =
      if s = 0 then some (haltList tm l) else none := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [Function.iterate_succ_apply]
    change (flip bind tm.step)^[s] (tm.step (haltList tm l)) = none
    have hnone : tm.step (haltList tm l) = none := rfl
    rw [hnone]
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply]; exact ih

private lemma tm2OutputsInTime_output_unique {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {l₁ l₂ : List (tm.Γ tm.k₁)} {m₁ m₂ : ℕ}
    (h₁ : TM2OutputsInTime tm L (some l₁) m₁) (h₂ : TM2OutputsInTime tm L (some l₂) m₂) :
    l₁ = l₂ := by
  have haux : ∀ {a b : List (tm.Γ tm.k₁)} {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      (flip bind tm.step)^[s₁] (some (initList tm L)) = some (haltList tm a) →
      (flip bind tm.step)^[s₂] (some (initList tm L)) = some (haltList tm b) → a = b := by
    intro a b s₁ s₂ hle ha hb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
    rw [hd, Function.iterate_add_apply, ha, tm2_iterate_halt] at hb
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [↓reduceIte, Option.some.injEq] at hb
      have hstk := congrArg (fun c : tm.Cfg ↦ c.stk tm.k₁) hb
      simpa [haltList] using hstk
    · simp [hd0] at hb
  rcases le_total h₁.steps h₂.steps with hle | hle
  · exact haux hle h₁.evals_in_steps h₂.evals_in_steps
  · exact (haux hle h₂.evals_in_steps h₁.evals_in_steps).symm

private lemma oracleTM2_iterate_halt {tm : OracleFinTM2}
    (oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)) (s : ℕ) (l : List (tm.Γ tm.k₁)) :
    (flip bind (tm.stepCfg oracle))^[s] (some (OracleFinTM2.haltList tm l)) =
      if s = 0 then some (OracleFinTM2.haltList tm l) else none := by
  cases s with
  | zero => rfl
  | succ s =>
    rw [Function.iterate_succ_apply]
    change (flip bind (tm.stepCfg oracle))^[s] (tm.stepCfg oracle (OracleFinTM2.haltList tm l)) =
      none
    have hnone : tm.stepCfg oracle (OracleFinTM2.haltList tm l) = none := by
      rw [OracleFinTM2.stepCfg_def, OracleFinTM2.step_def]
      rfl
    rw [hnone]
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply]; exact ih

private lemma oracleTM2OutputsInTime_output_unique {tm : OracleFinTM2}
    {oracle : List (tm.Γ tm.kQuery) → List (tm.Γ tm.kAns)} {L : List (tm.Γ tm.k₀)}
    {l₁ l₂ : List (tm.Γ tm.k₁)} {m₁ m₂ : ℕ}
    (h₁ : OracleTM2OutputsInTime tm oracle L (some l₁) m₁)
    (h₂ : OracleTM2OutputsInTime tm oracle L (some l₂) m₂) :
    l₁ = l₂ := by
  have haux : ∀ {a b : List (tm.Γ tm.k₁)} {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      (flip bind (tm.stepCfg oracle))^[s₁] (some (tm.initList L)) = some (tm.haltList a) →
      (flip bind (tm.stepCfg oracle))^[s₂] (some (tm.initList L)) = some (tm.haltList b) →
      a = b := by
    intro a b s₁ s₂ hle ha hb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle
    rw [hd, Function.iterate_add_apply, ha, oracleTM2_iterate_halt] at hb
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [↓reduceIte, Option.some.injEq] at hb
      have hstk := congrArg (fun c : tm.Cfg ↦ c.stk tm.k₁) hb
      have hk₁ : ∀ s : List (tm.Γ tm.k₁), (OracleFinTM2.haltList tm s).stk tm.k₁ = s :=
        fun s ↦ by
          change (@dite (List (tm.Γ tm.k₁)) (tm.k₁ = tm.k₁) (tm.kDecidableEq tm.k₁ tm.k₁)
            (fun h ↦ by rw [h]; exact s) fun _ ↦ []) = s
          exact dite_eq_left_of_eq_true (eq_true rfl)
      rwa [hk₁ a, hk₁ b] at hstk
    · simp [hd0] at hb
  rcases le_total h₁.steps h₂.steps with hle | hle
  · exact haux hle h₁.evals_in_steps h₂.evals_in_steps
  · exact (haux hle h₂.evals_in_steps h₁.evals_in_steps).symm

/-- **Encoding-injectivity sharpness**: under the collapsed constant encoding
`ea := fun _ : Bool ↦ ([] : List Bool)`, the indicator `f b := if b then 1 else 0` neither lies
in `InSharpP ea` nor admits a polynomial-time Turing reduction to any counting function `g`
relative to any encoding `eb`. -/
theorem not_polyTimeTuringReducible_of_noninjective :
    let ea : Bool → List Bool := fun _ ↦ []
    let f : Bool → ℕ := fun b ↦ if b then 1 else 0
    ¬ InSharpP ea f ∧
      ∀ {β βΓ : Type} (eb : β → List βΓ) (g : β → ℕ),
        ¬ PolyTimeTuringReducibleFun ea eb f g := by
  intro ea f
  refine ⟨fun h ↦ ?_, fun eb g hred ↦ ?_⟩
  · rcases inSharpP_iff.mp h with ⟨q, V, hV, hcnt⟩
    rcases computableInPolyTime_iff.mp hV with ⟨M⟩
    have hcnt_f := hcnt false
    have hcnt_t := hcnt true
    have heval : q.eval (ea false).length = q.eval (ea true).length := rfl
    have hV_all : ∀ w : List Bool, V (false, w) = V (true, w) := fun w ↦ by
      have houtF := M.outputsFun (false, w)
      have houtT := M.outputsFun (true, w)
      have henc : encodeProdList ea id (false, w) = encodeProdList ea id (true, w) := by
        simp [encodeProdList_apply, ea]
      rw [← henc] at houtT
      have hmap := tm2OutputsInTime_output_unique houtF houtT
      have hencB : encodeBool (V (false, w)) = encodeBool (V (true, w)) :=
        List.map_injective_iff.mpr M.outputAlphabet.symm.injective hmap
      exact (by decide : ∀ a b : Bool, encodeBool a = encodeBool b → a = b) _ _ hencB
    have hf_eq : f false = f true := by
      rw [hcnt_f, hcnt_t, heval]
      congr 1
      exact funext hV_all
    simp [f] at hf_eq
  · rcases polyTimeTuringReducibleFun_iff.mp hred with ⟨M⟩
    have houtF := M.outputsFun false
    have houtT := M.outputsFun true
    have henc : ea false = ea true := rfl
    rw [← henc] at houtT
    have hmap := oracleTM2OutputsInTime_output_unique houtF houtT
    have heq := List.map_injective_iff.mpr M.outputAlphabet.symm.injective hmap
    have hnat := encodeBinaryNat_injective heq
    simp [f] at hnat

/-! ### Section 3: Valiant's Theorem and `#P`-Completeness of Rook Placements -/

/-- **Valiant's Theorem** (L. G. Valiant, *The complexity of computing the permanent*, Theor.
Comput. Sci. 8 (1979), no. 2, 189–201, Theorem 1): the `(0, 1)`-matrix permanent counting function
`Computability.zeroOnePermCount` is `#P`-hard relative to the canonical encoding
`Computability.encodeZeroOneMatrix`.

Proved unconditionally under standard Lean axioms by composing the parsimonious Cook–Levin
reduction (`Computability.polyTimeParsimonious_of_inSharpP_threeSAT`) with Valiant's gadget
reduction (`Computability.natCard_threeSAT_eq_valiantMat_perm` and
`Computability.computableInPolyTime_valiantMat`), extracting the 3-SAT satisfying-assignment
cardinality in polynomial time modulo `2 ^ valiantK Φ`. -/
theorem valiant_permanent_isSharpPHard :
    IsSharpPHard encodeZeroOneMatrix zeroOnePermCount := by
  intro α αΓ _ ea f hf
  obtain ⟨red3, hred3, hcnt⟩ := polyTimeParsimonious_of_inSharpP_threeSAT hf
  let red : α → ZeroOneMat := fun x ↦ valiantMat (red3 x)
  have hred : ComputableInPolyTime ea encodeZeroOneMatrix red :=
    hred3.comp computableInPolyTime_valiantMat
  let post : α × ℕ → ℕ := fun p ↦
    (p.2 % 2 ^ valiantK (red3 p.1)) / 2 ^ (3 * (red3 p.1).clauses.length)
  have hα : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) encodeThreeSAT
      (fun p ↦ red3 p.1) :=
    (computableInPolyTime_fst ea encodeBinaryNat).comp hred3
  have hans : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) encodeBinaryNat Prod.snd :=
    computableInPolyTime_snd ea encodeBinaryNat
  have hK : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) unaryUnit
      (fun p ↦ valiantK (red3 p.1)) := hα.comp computableInPolyTime_valiantK
  have h3m : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) unaryUnit
      (fun p ↦ 3 * (red3 p.1).clauses.length) :=
    ((computableInPolyTime_const (encodeProdList ea encodeBinaryNat) unaryUnit 3).prodMk
      (hα.comp computableInPolyTime_numClauses_threeSAT)).comp computableInPolyTime_mul_unary
  have hpost : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) encodeBinaryNat post :=
    (((hans.prodMk hK).comp computableInPolyTime_modPowTwo_binary).prodMk h3m).comp
      computableInPolyTime_divPowTwo_binary
  exact PolyTimeTuringReducibleFun.of_poly_map_post_of_inSharpP encodeZeroOneMatrix_injective
    zeroOnePermCount_inSharpP red hred post hpost fun x ↦
      (hcnt x).trans (natCard_threeSAT_eq_valiantMat_perm (red3 x))

/-- **Valiant's `#P`-Completeness Theorem**: `zeroOnePermCount` is `#P`-complete relative to
`encodeZeroOneMatrix`, combining `zeroOnePermCount_inSharpP` with
`valiant_permanent_isSharpPHard` unconditionally under standard Lean axioms. -/
theorem valiant_permanent_isSharpPComplete :
    IsSharpPComplete encodeZeroOneMatrix zeroOnePermCount :=
  ⟨zeroOnePermCount_inSharpP, valiant_permanent_isSharpPHard⟩

/-- **Chessboard rook placement `#P`-hardness**: counting full `n`-rook placements
`boardRookCount` on arbitrary bounded `n × n` chessboards `B ⊆ squareGrid n` is `#P`-hard
relative to `encodeBoardInstance`. -/
theorem rookPlacement_isSharpPHard :
    IsSharpPHard encodeBoardInstance boardRookCount :=
  valiant_iff_rookPlacement_isSharpPHard.mp valiant_permanent_isSharpPHard

/-- **Chessboard rook placement `#P`-completeness**: counting full `n`-rook placements
`boardRookCount` on arbitrary bounded `n × n` chessboards `B ⊆ squareGrid n` is `#P`-complete
relative to `encodeBoardInstance`. -/
theorem rookPlacement_isSharpPComplete :
    IsSharpPComplete encodeBoardInstance boardRookCount :=
  ⟨boardRookCount_inSharpP, rookPlacement_isSharpPHard⟩

end Computability
