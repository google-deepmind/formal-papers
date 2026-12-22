module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Young.HookMultiplicity
public import PaperLib.Combinatorics.Young.RowLens

import TauCeti.Data.Fin.StrictAnti

/-!
# Frobenius Symbols, Arm Lifts, and Shifted Minimal Excludants

This module develops Frobenius symbols of Young diagrams, Konan's critical index and the
Frobenius-arm lift bijection, multiset part operations on Young diagrams, shifted staircases,
and shifted minimal excludants.

## Main declarations

- `YoungDiagram.frobeniusArm`, `YoungDiagram.frobeniusLeg`, `YoungDiagram.frobeniusTop`,
  `YoungDiagram.frobeniusBot`, `YoungDiagram.card_eq_durfee_add_sum_frobenius`,
  `YoungDiagram.ofFrobeniusSets`, `YoungDiagram.equivFrobeniusSets`.
- `YoungDiagram.frobeniusCritIdx`, `YoungDiagram.lt_frobeniusCritIdx_iff`,
  `YoungDiagram.mem_frobeniusTop_iff_frobeniusCritIdx`.
- `YoungDiagram.AvoidsFrobeniusTop`, `YoungDiagram.MemFrobeniusLiftDom`,
  `YoungDiagram.MemFrobeniusLiftCod`, `YoungDiagram.frobeniusArmLift`,
  `YoungDiagram.frobeniusArmLower`, `YoungDiagram.frobeniusArmLiftEquiv`.
- `YoungDiagram.joinParts`, `YoungDiagram.sdiffParts`, `YoungDiagram.shiftedStaircase`,
  `YoungDiagram.staircase`, `YoungDiagram.mexFrom`, `YoungDiagram.mex`,
  `Nat.Partition.mexFrom`, `Nat.Partition.mex`, `YoungDiagram.IsOddMexFrom`.

## References

* Isaac Konan, *A Bijective Proof of a Generalization of the Non-Negative Crank-Odd Mex
  Identity*, arXiv:2203.04267 (2022) (source licensed under CC BY 4.0).
-/

public section
open scoped BigOperators Finset
namespace YoungDiagram

/-! ### Frobenius Arms, Legs, Top/Bottom Sets, and Bijective Reconstruction -/

/-- The `i`-th Frobenius arm length `a_i(μ) = μ.rowLen i - 1 - i` of a Young diagram `μ`. -/
@[expose] def frobeniusArm (μ : YoungDiagram) (i : ℕ) : ℕ := μ.armLength (i, i)

theorem frobeniusArm_def (μ : YoungDiagram) (i : ℕ) : μ.frobeniusArm i = μ.armLength (i, i) := rfl

/-- The `i`-th Frobenius leg length `b_i(μ) = μ.colLen i - 1 - i` of a Young diagram `μ`. -/
@[expose] def frobeniusLeg (μ : YoungDiagram) (i : ℕ) : ℕ := μ.legLength (i, i)

theorem frobeniusLeg_def (μ : YoungDiagram) (i : ℕ) : μ.frobeniusLeg i = μ.legLength (i, i) := rfl

/-- Expresses the `i`-th Frobenius arm length as `μ.rowLen i - 1 - i`. -/
theorem frobeniusArm_eq_rowLen_sub (μ : YoungDiagram) (i : ℕ) :
    μ.frobeniusArm i = μ.rowLen i - 1 - i := by rw [frobeniusArm_def, armLength_def]; dsimp; omega

/-- Expresses the `i`-th Frobenius leg length as `μ.colLen i - 1 - i`. -/
theorem frobeniusLeg_eq_colLen_sub (μ : YoungDiagram) (i : ℕ) :
    μ.frobeniusLeg i = μ.colLen i - 1 - i := by rw [frobeniusLeg_def, legLength_def]; dsimp; omega

@[simp, grind =] theorem frobeniusArm_transpose (μ : YoungDiagram) (i : ℕ) :
    μ.transpose.frobeniusArm i = μ.frobeniusLeg i := by simp [frobeniusArm_def, frobeniusLeg_def]

@[simp, grind =] theorem frobeniusLeg_transpose (μ : YoungDiagram) (i : ℕ) :
    μ.transpose.frobeniusLeg i = μ.frobeniusArm i := by simp [frobeniusArm_def, frobeniusLeg_def]

private theorem durfee_le_rowLen_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.durfee ≤ μ.rowLen i := by
  have h := mem_iff_lt_rowLen.mp (le_durfee_iff_subset.mp le_rfl i hi (μ.durfee - 1) (by omega))
  omega

/-- For `i < μ.durfee`, `μ.frobeniusArm i = μ.durfeeRightArm.colLen i + (μ.durfee - 1 - i)`. -/
theorem frobeniusArm_eq_durfeeRightArm_add {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.frobeniusArm i = μ.durfeeRightArm.colLen i + (μ.durfee - 1 - i) := by
  have hle := durfee_le_rowLen_of_lt hi
  have hcol : μ.durfeeRightArm.colLen i = μ.rowLen i - μ.durfee := by
    refine eq_of_forall_lt_iff fun j ↦ ?_
    rw [← mem_iff_lt_colLen, mem_durfeeRightArm, mem_iff_lt_rowLen]; dsimp; omega
  rw [frobeniusArm_eq_rowLen_sub, hcol]; omega

/-- For `i < μ.durfee`, `μ.frobeniusLeg i = μ.durfeeBottomLeg.colLen i + (μ.durfee - 1 - i)`. -/
theorem frobeniusLeg_eq_durfeeBottomLeg_add {μ : YoungDiagram} {i : ℕ} (hi : i < μ.durfee) :
    μ.frobeniusLeg i = μ.durfeeBottomLeg.colLen i + (μ.durfee - 1 - i) := by
  rw [← frobeniusArm_transpose, ← durfeeRightArm_transpose, ← durfee_transpose]
  exact frobeniusArm_eq_durfeeRightArm_add (by simpa using hi)

theorem frobeniusArm_lt_frobeniusArm {μ : YoungDiagram} {i j : ℕ} (hij : i < j)
    (hj : j < μ.durfee) : μ.frobeniusArm j < μ.frobeniusArm i := by
  have := durfee_le_rowLen_of_lt hj; have := μ.rowLen_anti i j hij.le
  rw [frobeniusArm_eq_rowLen_sub, frobeniusArm_eq_rowLen_sub]; omega

theorem frobeniusLeg_lt_frobeniusLeg {μ : YoungDiagram} {i j : ℕ} (hij : i < j)
    (hj : j < μ.durfee) : μ.frobeniusLeg j < μ.frobeniusLeg i := by
  rw [← frobeniusArm_transpose, ← frobeniusArm_transpose]
  exact frobeniusArm_lt_frobeniusArm hij (by simpa using hj)

/-- The Frobenius arm lengths are strictly decreasing on `{i | i < μ.durfee}`. -/
theorem strictAntiOn_frobeniusArm (μ : YoungDiagram) :
    StrictAntiOn μ.frobeniusArm (Set.Iio μ.durfee) := fun _ _ _ hj hij ↦
  frobeniusArm_lt_frobeniusArm hij hj

/-- The Frobenius leg lengths are strictly decreasing on `{i | i < μ.durfee}`. -/
theorem strictAntiOn_frobeniusLeg (μ : YoungDiagram) :
    StrictAntiOn μ.frobeniusLeg (Set.Iio μ.durfee) := fun _ _ _ hj hij ↦
  frobeniusLeg_lt_frobeniusLeg hij hj

/-- The finite set of top-row Frobenius symbol entries `{a_0(μ), ..., a_{d-1}(μ)}`. -/
@[expose]
def frobeniusTop (μ : YoungDiagram) : Finset ℕ := (Finset.range μ.durfee).image μ.frobeniusArm

theorem frobeniusTop_def (μ : YoungDiagram) :
    μ.frobeniusTop = (Finset.range μ.durfee).image μ.frobeniusArm := rfl

/-- The finite set of bottom-row Frobenius symbol entries `{b_0(μ), ..., b_{d-1}(μ)}`. -/
@[expose]
def frobeniusBot (μ : YoungDiagram) : Finset ℕ := (Finset.range μ.durfee).image μ.frobeniusLeg

theorem frobeniusBot_def (μ : YoungDiagram) :
    μ.frobeniusBot = (Finset.range μ.durfee).image μ.frobeniusLeg := rfl

@[simp, grind =] theorem mem_frobeniusTop_iff {μ : YoungDiagram} {a : ℕ} :
    a ∈ μ.frobeniusTop ↔ ∃ i < μ.durfee, μ.frobeniusArm i = a := by simp [frobeniusTop_def]

@[simp, grind =] theorem mem_frobeniusBot_iff {μ : YoungDiagram} {b : ℕ} :
    b ∈ μ.frobeniusBot ↔ ∃ i < μ.durfee, μ.frobeniusLeg i = b := by simp [frobeniusBot_def]

@[simp] theorem frobeniusTop_bot : (⊥ : YoungDiagram).frobeniusTop = ∅ := by simp [frobeniusTop_def]

@[simp] theorem frobeniusBot_bot : (⊥ : YoungDiagram).frobeniusBot = ∅ := by simp [frobeniusBot_def]

@[simp] theorem card_frobeniusTop (μ : YoungDiagram) : μ.frobeniusTop.card = μ.durfee := by
  rw [frobeniusTop_def, Finset.card_image_of_injOn, Finset.card_range]
  exact fun _ hi _ hj ↦
    μ.strictAntiOn_frobeniusArm.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

@[simp] theorem card_frobeniusBot (μ : YoungDiagram) : μ.frobeniusBot.card = μ.durfee := by
  rw [frobeniusBot_def, Finset.card_image_of_injOn, Finset.card_range]
  exact fun _ hi _ hj ↦
    μ.strictAntiOn_frobeniusLeg.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

@[simp] theorem frobeniusTop_transpose (μ : YoungDiagram) :
    μ.transpose.frobeniusTop = μ.frobeniusBot := by ext a; simp

@[simp] theorem frobeniusBot_transpose (μ : YoungDiagram) :
    μ.transpose.frobeniusBot = μ.frobeniusTop := by ext b; simp

@[simp] theorem frobeniusTop_eq_empty_iff {μ : YoungDiagram} : μ.frobeniusTop = ∅ ↔ μ = ⊥ := by
  rw [← Finset.card_eq_zero, card_frobeniusTop, durfee_eq_zero_iff]

@[simp] theorem frobeniusBot_eq_empty_iff {μ : YoungDiagram} : μ.frobeniusBot = ∅ ↔ μ = ⊥ := by
  rw [← Finset.card_eq_zero, card_frobeniusBot, durfee_eq_zero_iff]

private theorem sum_range_colLen_durfeeRightArm (μ : YoungDiagram) :
    ∑ i ∈ Finset.range μ.durfee, μ.durfeeRightArm.colLen i = μ.durfeeRightArm.card := by
  rw [← card_transpose, card_eq_sum_range_rowLen μ.durfeeRightArm.transpose
    (by simpa [rowLen_transpose] using μ.durfeeRightArm_rowLen_zero_le)]
  simp [rowLen_transpose]

/-- **Frobenius cell-count formula**: `μ.card = μ.durfee + ∑ i < μ.durfee, (a_i(μ) + b_i(μ))`. -/
theorem card_eq_durfee_add_sum_frobenius (μ : YoungDiagram) :
    μ.card =
      μ.durfee + ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i + μ.frobeniusLeg i) := by
  have hcongr : ∑ i ∈ Finset.range μ.durfee, (μ.frobeniusArm i + μ.frobeniusLeg i) =
      ∑ i ∈ Finset.range μ.durfee,
        (μ.durfeeRightArm.colLen i + μ.durfeeBottomLeg.colLen i + 2 * (μ.durfee - 1 - i)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      rw [frobeniusArm_eq_durfeeRightArm_add hi', frobeniusLeg_eq_durfeeBottomLeg_add hi']; omega
  have hbot : ∑ i ∈ Finset.range μ.durfee, μ.durfeeBottomLeg.colLen i = μ.durfeeBottomLeg.card := by
    rw [← durfeeRightArm_transpose, ← durfee_transpose]
    simpa using sum_range_colLen_durfeeRightArm μ.transpose
  have hsq : μ.durfee + 2 * ∑ i ∈ Finset.range μ.durfee, (μ.durfee - 1 - i) = μ.durfee ^ 2 := by
    rw [Finset.sum_range_reflect (fun i ↦ i) μ.durfee, Finset.sum_range_id, ← Nat.choose_two_right]
    induction μ.durfee with
    | zero => rfl
    | succ d ih => rw [Nat.choose_succ_succ' d 1, Nat.choose_one_right]; ring_nf at ih ⊢; omega
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_range_colLen_durfeeRightArm, hbot, card_eq_durfee_sq_add]; omega

/-- **Frobenius set cell-count formula**:
`μ.card = μ.durfee + ∑ a ∈ μ.frobeniusTop, a + ∑ b ∈ μ.frobeniusBot, b`. -/
theorem card_eq_durfee_add_sum_top_bot (μ : YoungDiagram) :
    μ.card = μ.durfee + (∑ a ∈ μ.frobeniusTop, a) + ∑ b ∈ μ.frobeniusBot, b := by
  have htop : ∑ a ∈ μ.frobeniusTop, a = ∑ i ∈ Finset.range μ.durfee, μ.frobeniusArm i :=
    (Finset.sum_image fun _ hi _ hj ↦
      μ.strictAntiOn_frobeniusArm.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
  have hbot : ∑ b ∈ μ.frobeniusBot, b = ∑ i ∈ Finset.range μ.durfee, μ.frobeniusLeg i :=
    (Finset.sum_image fun _ hi _ hj ↦
      μ.strictAntiOn_frobeniusLeg.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
  rw [htop, hbot, card_eq_durfee_add_sum_frobenius, Finset.sum_add_distrib, add_assoc]

theorem rowLen_zero_eq_frobeniusArm_zero_add_one {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    μ.rowLen 0 = μ.frobeniusArm 0 + 1 := by
  have hd : 0 < μ.durfee := Nat.pos_of_ne_zero (mt durfee_eq_zero_iff.mp hμ)
  have := durfee_le_rowLen_of_lt hd; rw [frobeniusArm_eq_rowLen_sub]; omega

theorem colLen_zero_eq_frobeniusLeg_zero_add_one {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    μ.colLen 0 = μ.frobeniusLeg 0 + 1 := by
  rw [← rowLen_transpose, ← frobeniusArm_transpose]
  exact rowLen_zero_eq_frobeniusArm_zero_add_one fun h ↦
    hμ (by rw [← transpose_transpose μ, h]; ext c; simp)

/-- Upper bound `(ofBetaSet B).colLen 0 ≤ B.card` for any `B : Finset ℕ`. -/
theorem colLen_zero_ofBetaSet_le (B : Finset ℕ) : (ofBetaSet B).colLen 0 ≤ B.card := by
  by_contra! hlt; have hrow := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
  rw [rowLen_ofBetaSet_ge B le_rfl] at hrow; omega

/-- Reconstructs a Young diagram from equal-cardinality finite sets `A` (top Frobenius row) and
`B` (bottom Frobenius row) via the Durfee square decomposition. -/
@[expose] def ofFrobeniusSets (A B : Finset ℕ) (hAB : A.card = B.card) : YoungDiagram :=
  ofDurfeeDecomp A.card (ofBetaSet A).transpose (ofBetaSet B).transpose
    (by simpa [rowLen_transpose] using colLen_zero_ofBetaSet_le A)
    (by simpa [rowLen_transpose, hAB] using colLen_zero_ofBetaSet_le B)

theorem ofFrobeniusSets_def (A B : Finset ℕ) (hAB : A.card = B.card) :
    ofFrobeniusSets A B hAB = ofDurfeeDecomp A.card (ofBetaSet A).transpose
      (ofBetaSet B).transpose (by simpa [rowLen_transpose] using colLen_zero_ofBetaSet_le A)
      (by simpa [rowLen_transpose, hAB] using colLen_zero_ofBetaSet_le B) := rfl

@[simp] theorem durfee_ofFrobeniusSets (A B : Finset ℕ) (hAB : A.card = B.card) :
    (ofFrobeniusSets A B hAB).durfee = A.card := durfee_ofDurfeeDecomp _ _ _ _ _

private theorem frobeniusArm_ofFrobeniusSets {A B : Finset ℕ} (hAB : A.card = B.card) {i : ℕ}
    (hi : i < A.card) : (ofFrobeniusSets A B hAB).frobeniusArm i = betaDescElem A ⟨i, hi⟩ := by
  rw [frobeniusArm_eq_durfeeRightArm_add (by simpa [durfee_ofFrobeniusSets] using hi),
    ofFrobeniusSets_def, durfeeRightArm_ofDurfeeDecomp, durfee_ofDurfeeDecomp, colLen_transpose,
    rowLen_ofBetaSet_lt A hi]
  have hle := le_betaDescElem A ⟨i, hi⟩; dsimp only at hle; omega

private theorem frobeniusLeg_ofFrobeniusSets {A B : Finset ℕ} (hAB : A.card = B.card) {i : ℕ}
    (hi : i < B.card) : (ofFrobeniusSets A B hAB).frobeniusLeg i = betaDescElem B ⟨i, hi⟩ := by
  rw [frobeniusLeg_eq_durfeeBottomLeg_add (by simpa [durfee_ofFrobeniusSets, hAB] using hi),
    ofFrobeniusSets_def, durfeeBottomLeg_ofDurfeeDecomp, durfee_ofDurfeeDecomp, colLen_transpose,
    rowLen_ofBetaSet_lt B hi, hAB]
  have hle := le_betaDescElem B ⟨i, hi⟩; dsimp only at hle; omega

@[simp] theorem frobeniusTop_ofFrobeniusSets (A B : Finset ℕ) (hAB : A.card = B.card) :
    (ofFrobeniusSets A B hAB).frobeniusTop = A := by
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) (by simp)
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusTop_iff.mp ha
  rw [durfee_ofFrobeniusSets] at hi; rw [frobeniusArm_ofFrobeniusSets hAB hi]
  exact betaDescElem_mem A ⟨i, hi⟩

@[simp] theorem frobeniusBot_ofFrobeniusSets (A B : Finset ℕ) (hAB : A.card = B.card) :
    (ofFrobeniusSets A B hAB).frobeniusBot = B := by
  refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) (by simp [hAB])
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusBot_iff.mp hb
  rw [durfee_ofFrobeniusSets, hAB] at hi; rw [frobeniusLeg_ofFrobeniusSets hAB hi]
  exact betaDescElem_mem B ⟨i, hi⟩

private theorem ofBetaSet_frobeniusTop_eq (μ : YoungDiagram) :
    (ofBetaSet μ.frobeniusTop).transpose = μ.durfeeRightArm := by
  have hbd (r : Fin μ.frobeniusTop.card) : betaDescElem μ.frobeniusTop r = μ.frobeniusArm r := by
    have hfun : (fun k : Fin μ.frobeniusTop.card ↦ μ.frobeniusArm (Fin.rev k)) =
        ⇑(μ.frobeniusTop.orderEmbOfFin rfl) := Finset.orderEmbOfFin_unique rfl
      (fun k ↦ mem_frobeniusTop_iff.mpr ⟨Fin.rev k, μ.card_frobeniusTop ▸ (Fin.rev k).isLt, rfl⟩)
      (fun k₁ _ hlt ↦ frobeniusArm_lt_frobeniusArm (Fin.rev_lt_rev.mpr hlt)
        (μ.card_frobeniusTop ▸ (Fin.rev k₁).isLt))
    have hcongr := congrFun hfun (Fin.rev r); rw [Fin.rev_rev] at hcongr; exact hcongr.symm
  rw [transpose_eq_iff_eq_transpose]; refine rowLen_injective (funext fun i ↦ ?_)
  by_cases hi : i < μ.durfee
  · have hi' : i < μ.frobeniusTop.card := by simpa using hi
    have h1 := hbd ⟨i, hi'⟩; dsimp only at h1
    rw [rowLen_ofBetaSet_lt μ.frobeniusTop hi', h1, card_frobeniusTop, rowLen_transpose,
      frobeniusArm_eq_durfeeRightArm_add hi]; omega
  · have hi' : μ.frobeniusTop.card ≤ i := by simpa using Nat.not_lt.mp hi
    rw [rowLen_ofBetaSet_ge μ.frobeniusTop hi']
    exact (rowLen_eq_zero_iff.mpr (by simpa [colLen_transpose] using
      μ.durfeeRightArm_rowLen_zero_le.trans (Nat.not_lt.mp hi))).symm

@[simp] theorem ofFrobeniusSets_frobenius (μ : YoungDiagram) :
    ofFrobeniusSets μ.frobeniusTop μ.frobeniusBot
      (by rw [card_frobeniusTop, card_frobeniusBot]) = μ := by
  have hbot : (ofBetaSet μ.frobeniusBot).transpose = μ.durfeeBottomLeg := by
    rw [← frobeniusTop_transpose, ← durfeeRightArm_transpose]
    exact ofBetaSet_frobeniusTop_eq μ.transpose
  rw [ofFrobeniusSets_def]; simp_rw [ofBetaSet_frobeniusTop_eq, hbot, card_frobeniusTop]
  exact ofDurfeeDecomp_durfee μ

theorem eq_of_frobeniusTop_eq_and_frobeniusBot_eq {μ ν : YoungDiagram}
    (htop : μ.frobeniusTop = ν.frobeniusTop) (hbot : μ.frobeniusBot = ν.frobeniusBot) :
    μ = ν := by rw [← ofFrobeniusSets_frobenius μ, ← ofFrobeniusSets_frobenius ν]; congr 1

@[simp] theorem ofFrobeniusSets_empty : ofFrobeniusSets ∅ ∅ rfl = ⊥ := by
  apply eq_of_frobeniusTop_eq_and_frobeniusBot_eq <;> simp

@[simp] theorem ofFrobeniusSets_transpose (A B : Finset ℕ) (hAB : A.card = B.card) :
    (ofFrobeniusSets A B hAB).transpose = ofFrobeniusSets B A hAB.symm := by
  apply eq_of_frobeniusTop_eq_and_frobeniusBot_eq <;> simp

/-- **Bijective Frobenius symbol equivalence**: Young diagrams correspond bijectively to pairs
`(A, B)` of finite subsets of `ℕ` of equal cardinality. -/
@[expose]
def equivFrobeniusSets : YoungDiagram ≃ {p : Finset ℕ × Finset ℕ // p.1.card = p.2.card} where
  toFun μ := ⟨(μ.frobeniusTop, μ.frobeniusBot), by simp⟩
  invFun p := ofFrobeniusSets p.val.1 p.val.2 p.property
  left_inv μ := ofFrobeniusSets_frobenius μ
  right_inv p := by
    ext1; exact Prod.ext (frobeniusTop_ofFrobeniusSets _ _ _) (frobeniusBot_ofFrobeniusSets _ _ _)

@[simp] theorem equivFrobeniusSets_apply (μ : YoungDiagram) :
    (equivFrobeniusSets μ : Finset ℕ × Finset ℕ) = (μ.frobeniusTop, μ.frobeniusBot) := rfl

@[simp] theorem equivFrobeniusSets_symm_apply
    (p : {p : Finset ℕ × Finset ℕ // p.1.card = p.2.card}) :
    equivFrobeniusSets.symm p = ofFrobeniusSets p.val.1 p.val.2 p.property := rfl

/-- Size formula for a Young diagram reconstructed from equal-cardinality Frobenius sets `A, B`. -/
theorem card_ofFrobeniusSets (A B : Finset ℕ) (hAB : A.card = B.card) :
    (ofFrobeniusSets A B hAB).card = A.card + (∑ a ∈ A, a) + ∑ b ∈ B, b := by
  rw [card_eq_durfee_add_sum_top_bot, durfee_ofFrobeniusSets,
    frobeniusTop_ofFrobeniusSets, frobeniusBot_ofFrobeniusSets]

private theorem le_frobeniusLeg_zero {μ : YoungDiagram} {b : ℕ} (hb : b ∈ μ.frobeniusBot) :
    b ≤ μ.frobeniusLeg 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusBot_iff.mp hb
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  exacts [le_rfl, (frobeniusLeg_lt_frobeniusLeg hpos hi).le]

/-- Number of parts of `ofFrobeniusSets A B hAB` when `B` is nonempty: `B.max' hB + 1`. -/
theorem colLen_zero_ofFrobeniusSets {A B : Finset ℕ} (hAB : A.card = B.card) (hB : B.Nonempty) :
    (ofFrobeniusSets A B hAB).colLen 0 = B.max' hB + 1 := by
  have hne : ofFrobeniusSets A B hAB ≠ ⊥ := fun h ↦ hB.ne_empty (by
    have hb := congrArg frobeniusBot h; rwa [frobeniusBot_ofFrobeniusSets, frobeniusBot_bot] at hb)
  rw [colLen_zero_eq_frobeniusLeg_zero_add_one hne]; congr 1
  have hmem : (ofFrobeniusSets A B hAB).frobeniusLeg 0 ∈
      (ofFrobeniusSets A B hAB).frobeniusBot := mem_frobeniusBot_iff.mpr
    ⟨0, by rw [durfee_ofFrobeniusSets, hAB]; exact Finset.card_pos.mpr hB, rfl⟩
  rw [frobeniusBot_ofFrobeniusSets] at hmem
  have hm : B.max' hB ∈ (ofFrobeniusSets A B hAB).frobeniusBot := by
    rw [frobeniusBot_ofFrobeniusSets]; exact Finset.max'_mem B hB
  exact le_antisymm (Finset.le_max' B _ hmem) (le_frobeniusLeg_zero hm)

theorem rowLen_zero_ofFrobeniusSets {A B : Finset ℕ} (hAB : A.card = B.card) (hA : A.Nonempty) :
    (ofFrobeniusSets A B hAB).rowLen 0 = A.max' hA + 1 := by
  rw [← colLen_transpose, ofFrobeniusSets_transpose]; exact colLen_zero_ofFrobeniusSets hAB.symm hA

/-! ### Konan's Critical Index -/

/-- Konan's critical index `d_s(μ) = #{i | (i, i + s) ∈ μ}`. -/
@[expose] def frobeniusCritIdx (μ : YoungDiagram) (s : ℕ) : ℕ :=
  #{i ∈ Finset.range (μ.colLen 0) | (i, i + s) ∈ μ}

theorem frobeniusCritIdx_def (μ : YoungDiagram) (s : ℕ) :
    μ.frobeniusCritIdx s = #{i ∈ Finset.range (μ.colLen 0) | (i, i + s) ∈ μ} := rfl

private theorem filter_crit_eq_range (μ : YoungDiagram) (s : ℕ) :
    {i ∈ Finset.range (μ.colLen 0) | (i, i + s) ∈ μ} = Finset.range (μ.frobeniusCritIdx s) := by
  set S := {i ∈ Finset.range (μ.colLen 0) | (i, i + s) ∈ μ}; change S = Finset.range #S
  by_cases hsub : Finset.range #S ⊆ S
  · exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  · exfalso; rw [Finset.subset_iff] at hsub; push Not at hsub
    obtain ⟨k, hk_lt, hk_not⟩ := hsub; rw [Finset.mem_range] at hk_lt
    have hS_sub : S ⊆ Finset.range k := fun i hi ↦ Finset.mem_range.mpr (by
      by_contra! hki; simp only [S, Finset.mem_filter, Finset.mem_range] at hi hk_not
      exact hk_not ⟨lt_of_le_of_lt hki hi.1, μ.up_left_mem hki (by omega) hi.2⟩)
    have hcard := Finset.card_le_card hS_sub; rw [Finset.card_range] at hcard; omega

@[simp, grind =] theorem lt_frobeniusCritIdx_iff {μ : YoungDiagram} {s i : ℕ} :
    i < μ.frobeniusCritIdx s ↔ (i, i + s) ∈ μ := by
  rw [← Finset.mem_range, ← filter_crit_eq_range, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h ↦ ⟨lt_colLen_zero_of_mem h, h⟩⟩

theorem lt_frobeniusCritIdx_iff_le_rowLen {μ : YoungDiagram} {s i : ℕ} :
    i < μ.frobeniusCritIdx s ↔ i + 1 + s ≤ μ.rowLen i := by
  rw [lt_frobeniusCritIdx_iff, mem_iff_lt_rowLen]; omega

@[simp] theorem frobeniusCritIdx_zero (μ : YoungDiagram) : μ.frobeniusCritIdx 0 = μ.durfee :=
  eq_of_forall_lt_iff fun _ ↦ by simp

@[simp] theorem frobeniusCritIdx_bot (s : ℕ) : (⊥ : YoungDiagram).frobeniusCritIdx s = 0 := by
  simp [frobeniusCritIdx_def]

theorem frobeniusCritIdx_anti (μ : YoungDiagram) : Antitone μ.frobeniusCritIdx := fun _ _ _ ↦
  Nat.le_of_not_lt fun hlt ↦ lt_irrefl _ (lt_frobeniusCritIdx_iff.mpr
    (μ.up_left_mem le_rfl (by omega) (lt_frobeniusCritIdx_iff.mp hlt)))

/-- Konan's critical index is bounded above by the Durfee square side `μ.durfee`. -/
theorem frobeniusCritIdx_le_durfee (μ : YoungDiagram) (s : ℕ) :
    μ.frobeniusCritIdx s ≤ μ.durfee := by simpa using μ.frobeniusCritIdx_anti s.zero_le

/-- **Top-row characterization via Konan's critical index**. -/
theorem mem_frobeniusTop_iff_frobeniusCritIdx {μ : YoungDiagram} {s : ℕ} :
    s ∈ μ.frobeniusTop ↔ 0 < μ.frobeniusCritIdx s ∧
      μ.rowLen (μ.frobeniusCritIdx s - 1) = μ.frobeniusCritIdx s + s := by
  rw [mem_frobeniusTop_iff]; constructor
  · rintro ⟨i, hi, rfl⟩
    have := durfee_le_rowLen_of_lt hi
    have hrow : μ.rowLen i = i + 1 + μ.frobeniusArm i := by rw [frobeniusArm_eq_rowLen_sub]; omega
    have hlt : i < μ.frobeniusCritIdx (μ.frobeniusArm i) :=
      lt_frobeniusCritIdx_iff_le_rowLen.mpr (by omega)
    have hnot : ¬ i + 1 < μ.frobeniusCritIdx (μ.frobeniusArm i) := fun h ↦ by
      have := lt_frobeniusCritIdx_iff_le_rowLen.mp h
      have := μ.rowLen_anti i (i + 1) (Nat.le_succ i); omega
    have heq : μ.frobeniusCritIdx (μ.frobeniusArm i) = i + 1 := by omega
    rw [heq]; exact ⟨by omega, by simpa using hrow⟩
  · rintro ⟨hpos, hrow⟩
    refine ⟨μ.frobeniusCritIdx s - 1,
      (Nat.sub_lt hpos Nat.one_pos).trans_le (μ.frobeniusCritIdx_le_durfee s), ?_⟩
    rw [frobeniusArm_eq_rowLen_sub, hrow]; omega

/-! ### Frobenius-Arm Avoidance and the Frobenius-Arm Lift Bijection -/

/-- Predicate `μ ∈ F_r`: `r ∉ μ.frobeniusTop`. -/
@[expose] def AvoidsFrobeniusTop (μ : YoungDiagram) (r : ℕ) : Prop := r ∉ μ.frobeniusTop

theorem avoidsFrobeniusTop_def (μ : YoungDiagram) (r : ℕ) :
    μ.AvoidsFrobeniusTop r ↔ r ∉ μ.frobeniusTop := Iff.rfl

@[simp, grind =] theorem avoidsFrobeniusTop_iff {μ : YoungDiagram} {r : ℕ} :
    μ.AvoidsFrobeniusTop r ↔ r ∉ μ.frobeniusTop := Iff.rfl

/-- Decidability of `YoungDiagram.AvoidsFrobeniusTop`. -/
instance instDecidableAvoidsFrobeniusTop (μ : YoungDiagram) (r : ℕ) :
    Decidable (μ.AvoidsFrobeniusTop r) := inferInstanceAs (Decidable (r ∉ μ.frobeniusTop))

/-- Domain `D_r` of the Frobenius-arm lift: `r ∉ μ.frobeniusTop ∧ r - 1 ∈ μ.frobeniusTop`. -/
@[expose] def MemFrobeniusLiftDom (μ : YoungDiagram) (r : ℕ) : Prop :=
  r ∉ μ.frobeniusTop ∧ r - 1 ∈ μ.frobeniusTop

theorem memFrobeniusLiftDom_def (μ : YoungDiagram) (r : ℕ) :
    μ.MemFrobeniusLiftDom r ↔ r ∉ μ.frobeniusTop ∧ r - 1 ∈ μ.frobeniusTop := Iff.rfl

@[simp, grind =] theorem memFrobeniusLiftDom_iff {μ : YoungDiagram} {r : ℕ} :
    μ.MemFrobeniusLiftDom r ↔ r ∉ μ.frobeniusTop ∧ r - 1 ∈ μ.frobeniusTop := Iff.rfl

/-- Decidability of `YoungDiagram.MemFrobeniusLiftDom`. -/
instance instDecidableMemFrobeniusLiftDom (μ : YoungDiagram) (r : ℕ) :
    Decidable (μ.MemFrobeniusLiftDom r) :=
  inferInstanceAs (Decidable (r ∉ μ.frobeniusTop ∧ r - 1 ∈ μ.frobeniusTop))

/-- Codomain `E_r` of the Frobenius-arm lift: `r - 1 ∉ μ.frobeniusTop ∧ r ∈ μ.frobeniusTop`. -/
@[expose] def MemFrobeniusLiftCod (μ : YoungDiagram) (r : ℕ) : Prop :=
  r - 1 ∉ μ.frobeniusTop ∧ r ∈ μ.frobeniusTop

theorem memFrobeniusLiftCod_def (μ : YoungDiagram) (r : ℕ) :
    μ.MemFrobeniusLiftCod r ↔ r - 1 ∉ μ.frobeniusTop ∧ r ∈ μ.frobeniusTop := Iff.rfl

@[simp, grind =] theorem memFrobeniusLiftCod_iff {μ : YoungDiagram} {r : ℕ} :
    μ.MemFrobeniusLiftCod r ↔ r - 1 ∉ μ.frobeniusTop ∧ r ∈ μ.frobeniusTop := Iff.rfl

/-- Decidability of `YoungDiagram.MemFrobeniusLiftCod`. -/
instance instDecidableMemFrobeniusLiftCod (μ : YoungDiagram) (r : ℕ) :
    Decidable (μ.MemFrobeniusLiftCod r) :=
  inferInstanceAs (Decidable (r - 1 ∉ μ.frobeniusTop ∧ r ∈ μ.frobeniusTop))

private theorem card_insert_erase_eq {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∉ S) :
    (insert y (S.erase x)).card = S.card := by
  rw [Finset.card_insert_of_notMem fun h ↦ hy (Finset.mem_of_mem_erase h),
    Finset.card_erase_of_mem hx]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)

/-- **Frobenius-arm lift `U_r`**: for `1 ≤ r` and `μ ∈ D_r`, replaces `r - 1` by `r` in
`μ.frobeniusTop` while leaving `μ.frobeniusBot` unchanged (and acts as identity otherwise). -/
@[expose] def frobeniusArmLift (r : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : 1 ≤ r ∧ μ.MemFrobeniusLiftDom r then
    ofFrobeniusSets (insert r (μ.frobeniusTop.erase (r - 1))) μ.frobeniusBot
      (by rw [card_insert_erase_eq h.2.2 h.2.1, card_frobeniusTop, card_frobeniusBot])
  else μ

theorem frobeniusArmLift_def (r : ℕ) (μ : YoungDiagram) : frobeniusArmLift r μ =
    if h : 1 ≤ r ∧ μ.MemFrobeniusLiftDom r then
      ofFrobeniusSets (insert r (μ.frobeniusTop.erase (r - 1))) μ.frobeniusBot
        (by rw [card_insert_erase_eq h.2.2 h.2.1, card_frobeniusTop, card_frobeniusBot])
    else μ := rfl

/-- Inverse **Frobenius-arm lowering** operator: for `1 ≤ r` and `μ ∈ E_r`, replaces `r` by
`r - 1` in `μ.frobeniusTop` while leaving `μ.frobeniusBot` unchanged. -/
@[expose] def frobeniusArmLower (r : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if h : 1 ≤ r ∧ μ.MemFrobeniusLiftCod r then
    ofFrobeniusSets (insert (r - 1) (μ.frobeniusTop.erase r)) μ.frobeniusBot
      (by rw [card_insert_erase_eq h.2.2 h.2.1, card_frobeniusTop, card_frobeniusBot])
  else μ

theorem frobeniusArmLower_def (r : ℕ) (μ : YoungDiagram) : frobeniusArmLower r μ =
    if h : 1 ≤ r ∧ μ.MemFrobeniusLiftCod r then
      ofFrobeniusSets (insert (r - 1) (μ.frobeniusTop.erase r)) μ.frobeniusBot
        (by rw [card_insert_erase_eq h.2.2 h.2.1, card_frobeniusTop, card_frobeniusBot])
    else μ := rfl

theorem frobeniusTop_frobeniusArmLift {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hdom : μ.MemFrobeniusLiftDom r) :
    (frobeniusArmLift r μ).frobeniusTop = insert r (μ.frobeniusTop.erase (r - 1)) := by
  rw [frobeniusArmLift_def]; split_ifs with h
  exacts [frobeniusTop_ofFrobeniusSets _ _ _, absurd ⟨hr, hdom⟩ h]

@[simp] theorem frobeniusBot_frobeniusArmLift (r : ℕ) (μ : YoungDiagram) :
    (frobeniusArmLift r μ).frobeniusBot = μ.frobeniusBot := by
  rw [frobeniusArmLift_def]; split_ifs; exacts [frobeniusBot_ofFrobeniusSets _ _ _, rfl]

@[simp] theorem durfee_frobeniusArmLift (r : ℕ) (μ : YoungDiagram) :
    (frobeniusArmLift r μ).durfee = μ.durfee := by
  rw [← card_frobeniusBot, frobeniusBot_frobeniusArmLift, card_frobeniusBot]

theorem frobeniusTop_frobeniusArmLower {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hcod : μ.MemFrobeniusLiftCod r) :
    (frobeniusArmLower r μ).frobeniusTop = insert (r - 1) (μ.frobeniusTop.erase r) := by
  rw [frobeniusArmLower_def]; split_ifs with h
  exacts [frobeniusTop_ofFrobeniusSets _ _ _, absurd ⟨hr, hcod⟩ h]

@[simp] theorem frobeniusBot_frobeniusArmLower (r : ℕ) (μ : YoungDiagram) :
    (frobeniusArmLower r μ).frobeniusBot = μ.frobeniusBot := by
  rw [frobeniusArmLower_def]; split_ifs; exacts [frobeniusBot_ofFrobeniusSets _ _ _, rfl]

theorem memFrobeniusLiftCod_frobeniusArmLift {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hdom : μ.MemFrobeniusLiftDom r) : (frobeniusArmLift r μ).MemFrobeniusLiftCod r := by
  rw [memFrobeniusLiftCod_iff, frobeniusTop_frobeniusArmLift hr hdom]
  refine ⟨fun h ↦ ?_, Finset.mem_insert_self r _⟩
  simp only [Finset.mem_insert, Finset.mem_erase] at h; rcases h with h | ⟨h1, _⟩ <;> omega

theorem memFrobeniusLiftDom_frobeniusArmLower {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hcod : μ.MemFrobeniusLiftCod r) : (frobeniusArmLower r μ).MemFrobeniusLiftDom r := by
  rw [memFrobeniusLiftDom_iff, frobeniusTop_frobeniusArmLower hr hcod]
  refine ⟨fun h ↦ ?_, Finset.mem_insert_self (r - 1) _⟩
  simp only [Finset.mem_insert, Finset.mem_erase] at h; rcases h with h | ⟨h1, _⟩ <;> omega

private theorem insert_erase_insert_erase {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∉ S) :
    insert x ((insert y (S.erase x)).erase y) = S := by
  ext a; simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hax : a = x <;> by_cases hay : a = y <;> simp_all

theorem frobeniusArmLower_frobeniusArmLift {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hdom : μ.MemFrobeniusLiftDom r) : frobeniusArmLower r (frobeniusArmLift r μ) = μ := by
  have hcod := memFrobeniusLiftCod_frobeniusArmLift hr hdom
  refine eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ (by simp)
  rw [frobeniusTop_frobeniusArmLower hr hcod, frobeniusTop_frobeniusArmLift hr hdom]
  exact insert_erase_insert_erase hdom.2 hdom.1

theorem frobeniusArmLift_frobeniusArmLower {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hcod : μ.MemFrobeniusLiftCod r) : frobeniusArmLift r (frobeniusArmLower r μ) = μ := by
  have hdom := memFrobeniusLiftDom_frobeniusArmLower hr hcod
  refine eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ (by simp)
  rw [frobeniusTop_frobeniusArmLift hr hdom, frobeniusTop_frobeniusArmLower hr hcod]
  exact insert_erase_insert_erase hcod.2 hcod.1

/-- **Frobenius-arm lift bijection `U_r : D_r ≃ E_r`** for every `r ≥ 1`. -/
@[expose] def frobeniusArmLiftEquiv {r : ℕ} (hr : 1 ≤ r) :
    {μ : YoungDiagram // μ.MemFrobeniusLiftDom r} ≃
      {μ : YoungDiagram // μ.MemFrobeniusLiftCod r} where
  toFun μ := ⟨frobeniusArmLift r μ.val, memFrobeniusLiftCod_frobeniusArmLift hr μ.property⟩
  invFun μ := ⟨frobeniusArmLower r μ.val, memFrobeniusLiftDom_frobeniusArmLower hr μ.property⟩
  left_inv μ := Subtype.ext (frobeniusArmLower_frobeniusArmLift hr μ.property)
  right_inv μ := Subtype.ext (frobeniusArmLift_frobeniusArmLower hr μ.property)

@[simp] theorem frobeniusArmLiftEquiv_apply {r : ℕ} (hr : 1 ≤ r)
    (μ : {μ : YoungDiagram // μ.MemFrobeniusLiftDom r}) :
    (frobeniusArmLiftEquiv hr μ : YoungDiagram) = frobeniusArmLift r μ.val := rfl

@[simp] theorem frobeniusArmLiftEquiv_symm_apply {r : ℕ} (hr : 1 ≤ r)
    (μ : {μ : YoungDiagram // μ.MemFrobeniusLiftCod r}) :
    ((frobeniusArmLiftEquiv hr).symm μ : YoungDiagram) = frobeniusArmLower r μ.val := rfl

/-- Applying `frobeniusArmLift r` on `D_r` (`1 ≤ r`) increases cell count by `1`. -/
theorem card_frobeniusArmLift {r : ℕ} {μ : YoungDiagram} (hr : 1 ≤ r)
    (hdom : μ.MemFrobeniusLiftDom r) : (frobeniusArmLift r μ).card = μ.card + 1 := by
  rw [card_eq_durfee_add_sum_top_bot, card_eq_durfee_add_sum_top_bot, durfee_frobeniusArmLift,
    frobeniusBot_frobeniusArmLift, frobeniusTop_frobeniusArmLift hr hdom]
  have h1 : ∑ a ∈ insert r (μ.frobeniusTop.erase (r - 1)), a =
      r + ∑ a ∈ μ.frobeniusTop.erase (r - 1), a :=
    Finset.sum_insert fun h ↦ hdom.1 (Finset.mem_of_mem_erase h)
  have h2 := Finset.add_sum_erase μ.frobeniusTop id hdom.2; dsimp only [id_eq] at h2; omega

/-- `frobeniusArmLift r` unconditionally preserves the number of rows `colLen 0`. -/
@[simp] theorem colLen_zero_frobeniusArmLift (r : ℕ) (μ : YoungDiagram) :
    (frobeniusArmLift r μ).colLen 0 = μ.colLen 0 := by
  by_cases hμ : μ = ⊥
  · subst hμ; rw [frobeniusArmLift_def]; split_ifs with h
    exacts [absurd h.2.2 (by simp), rfl]
  · have hne : frobeniusArmLift r μ ≠ ⊥ := fun hbot ↦ hμ (by
      have h := congrArg frobeniusBot hbot
      rwa [frobeniusBot_frobeniusArmLift, frobeniusBot_bot, frobeniusBot_eq_empty_iff] at h)
    rw [colLen_zero_eq_frobeniusLeg_zero_add_one hμ,
      colLen_zero_eq_frobeniusLeg_zero_add_one hne]; congr 1
    have h0 : 0 < μ.durfee := Nat.pos_of_ne_zero (mt durfee_eq_zero_iff.mp hμ)
    have h1 : (frobeniusArmLift r μ).frobeniusLeg 0 ∈ μ.frobeniusBot := by
      rw [← frobeniusBot_frobeniusArmLift r μ, mem_frobeniusBot_iff]
      exact ⟨0, by simpa using h0, rfl⟩
    have h2 : μ.frobeniusLeg 0 ∈ (frobeniusArmLift r μ).frobeniusBot := by
      rw [frobeniusBot_frobeniusArmLift, mem_frobeniusBot_iff]; exact ⟨0, h0, rfl⟩
    exact le_antisymm (le_frobeniusLeg_zero h1) (le_frobeniusLeg_zero h2)

-- Concrete witness for the Frobenius symbol and arm lift `U_4` on `(7, 5, 4, 2, 1)`.
private theorem frobeniusArmLift_witness :
    let μ := ofRowLensFin ![7, 5, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let ν := ofRowLensFin ![7, 6, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.durfee = 3 ∧ μ.frobeniusTop = {6, 3, 1} ∧ μ.frobeniusBot = {4, 2, 0} ∧
      μ.MemFrobeniusLiftDom 4 ∧ frobeniusArmLift 4 μ = ν ∧
      ν.frobeniusTop = {6, 4, 1} ∧ ν.frobeniusBot = {4, 2, 0} := by
  have hd_eq (f : Fin 5 → ℕ) (hf : Antitone f) (h2 : 2 < f 2) (h3 : f 3 ≤ 3) :
      (ofRowLensFin f hf).durfee = 3 := by
    have hlt := lt_durfee_iff.mpr ((mem_ofRowLensFin_iff f hf).mpr ⟨by omega, h2⟩)
    have hnot : ¬ 3 < (ofRowLensFin f hf).durfee := fun h ↦ by
      obtain ⟨_, h3'⟩ := (mem_ofRowLensFin_iff f hf).mp (lt_durfee_iff.mp h)
      change 3 < f 3 at h3'; omega
    omega
  let μ := ofRowLensFin ![7, 5, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let ν := ofRowLensFin ![7, 6, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hdur : μ.durfee = 3 := hd_eq _ _ (by decide) (by decide)
  have hν_dur : ν.durfee = 3 := hd_eq _ _ (by decide) (by decide)
  have htop : μ.frobeniusTop = {6, 3, 1} := by
    rw [frobeniusTop_def, hdur, show Finset.range 3 = {0, 1, 2} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusArm_eq_rowLen_sub]
    rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩, rowLen_ofRowLensFin _ _ ⟨1, by decide⟩,
      rowLen_ofRowLensFin _ _ ⟨2, by decide⟩]; decide
  have hν_top : ν.frobeniusTop = {6, 4, 1} := by
    rw [frobeniusTop_def, hν_dur, show Finset.range 3 = {0, 1, 2} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, frobeniusArm_eq_rowLen_sub]
    rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩, rowLen_ofRowLensFin _ _ ⟨1, by decide⟩,
      rowLen_ofRowLensFin _ _ ⟨2, by decide⟩]; decide
  have hbot_eq : ∀ (f : Fin 5 → ℕ) (hf : Antitone f), (ofRowLensFin f hf).durfee = 3 →
      f = ![7, 5, 4, 2, 1] ∨ f = ![7, 6, 4, 2, 1] →
      (ofRowLensFin f hf).frobeniusBot = {4, 2, 0} := by
    rintro f hf hd (rfl | rfl) <;>
    · rw [frobeniusBot_def, hd, show Finset.range 3 = {0, 1, 2} by decide, Finset.image_insert,
        Finset.image_insert, Finset.image_singleton, frobeniusLeg_eq_colLen_sub,
        frobeniusLeg_eq_colLen_sub, frobeniusLeg_eq_colLen_sub, colLen_ofRowLensFin,
        colLen_ofRowLensFin, colLen_ofRowLensFin]; decide
  have hbot := hbot_eq _ _ hdur (Or.inl rfl); have hν_bot := hbot_eq _ _ hν_dur (Or.inr rfl)
  have hdom : μ.MemFrobeniusLiftDom 4 := by rw [memFrobeniusLiftDom_iff, htop]; decide
  refine ⟨hdur, htop, hbot, hdom, eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ ?_, hν_top, hν_bot⟩
  · rw [frobeniusTop_frobeniusArmLift (by decide) hdom, htop, hν_top]; decide
  · rw [frobeniusBot_frobeniusArmLift, hbot, hν_bot]

/-! ### Multiset Part Union/Removal, Staircases, and Shifted Minimal Excludants -/

/-- Multiset union of parts `μ ⊔ ν` on Young diagrams. -/
@[expose] def joinParts (μ ν : YoungDiagram) : YoungDiagram :=
  ofRowLens (((μ.rowLens : Multiset ℕ) + (ν.rowLens : Multiset ℕ)).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE

theorem joinParts_def (μ ν : YoungDiagram) : joinParts μ ν = ofRowLens
    (((μ.rowLens : Multiset ℕ) + (ν.rowLens : Multiset ℕ)).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE := rfl

/-- Multiset difference of parts `μ \ ν` on Young diagrams. -/
@[expose] def sdiffParts (μ ν : YoungDiagram) : YoungDiagram :=
  ofRowLens (((μ.rowLens : Multiset ℕ) - (ν.rowLens : Multiset ℕ)).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE

theorem sdiffParts_def (μ ν : YoungDiagram) : sdiffParts μ ν = ofRowLens
    (((μ.rowLens : Multiset ℕ) - (ν.rowLens : Multiset ℕ)).sort (· ≥ ·))
    (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE := rfl

@[simp] theorem rowLens_joinParts (μ ν : YoungDiagram) :
    ((joinParts μ ν).rowLens : Multiset ℕ) =
      (μ.rowLens : Multiset ℕ) + (ν.rowLens : Multiset ℕ) := by
  rw [joinParts_def, rowLens_ofRowLens_eq_self]
  · exact Multiset.sort_eq _ (· ≥ ·)
  · intro x hx; rw [Multiset.mem_sort, Multiset.mem_add] at hx
    exact hx.elim (μ.pos_of_mem_rowLens x) (ν.pos_of_mem_rowLens x)

@[simp] theorem rowLens_sdiffParts (μ ν : YoungDiagram) :
    ((sdiffParts μ ν).rowLens : Multiset ℕ) =
      (μ.rowLens : Multiset ℕ) - (ν.rowLens : Multiset ℕ) := by
  rw [sdiffParts_def, rowLens_ofRowLens_eq_self]
  · exact Multiset.sort_eq _ (· ≥ ·)
  · intro x hx; rw [Multiset.mem_sort] at hx
    exact μ.pos_of_mem_rowLens x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)

@[simp, grind =] theorem rowMult_joinParts (μ ν : YoungDiagram) (k : ℕ) :
    (joinParts μ ν).rowMult k = μ.rowMult k + ν.rowMult k := by
  simp only [rowMult_eq_count_rowLens, rowLens_joinParts, Multiset.count_add]

@[simp, grind =] theorem rowMult_sdiffParts (μ ν : YoungDiagram) (k : ℕ) :
    (sdiffParts μ ν).rowMult k = μ.rowMult k - ν.rowMult k := by
  simp only [rowMult_eq_count_rowLens, rowLens_sdiffParts, Multiset.count_sub]

theorem eq_iff_forall_rowMult {μ ν : YoungDiagram} : μ = ν ↔ ∀ k, μ.rowMult k = ν.rowMult k := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ rowLen_injective (funext fun i ↦ ?_)⟩
  have hrl : μ.rowLens = ν.rowLens := by
    rw [← sort_coe_rowLens μ, ← sort_coe_rowLens ν]; congr 1; ext k
    simpa [rowMult_eq_count_rowLens] using h k
  rw [← getD_rowLens, ← getD_rowLens, hrl]

theorem joinParts_comm (μ ν : YoungDiagram) : joinParts μ ν = joinParts ν μ :=
  eq_iff_forall_rowMult.mpr fun k ↦ by simp [add_comm]

theorem joinParts_assoc (μ ν γ : YoungDiagram) :
    joinParts (joinParts μ ν) γ = joinParts μ (joinParts ν γ) :=
  eq_iff_forall_rowMult.mpr fun k ↦ by simp [add_assoc]

@[simp] theorem joinParts_bot (μ : YoungDiagram) : joinParts μ ⊥ = μ :=
  eq_iff_forall_rowMult.mpr fun k ↦ by simp

@[simp] theorem bot_joinParts (μ : YoungDiagram) : joinParts ⊥ μ = μ :=
  eq_iff_forall_rowMult.mpr fun k ↦ by simp

@[simp] theorem sdiffParts_joinParts (μ ν : YoungDiagram) : sdiffParts (joinParts ν μ) ν = μ :=
  eq_iff_forall_rowMult.mpr fun k ↦ by simp

/-- Rejoining `ν` with `sdiffParts μ ν` recovers `μ` whenever `ν.rowMult ≤ μ.rowMult` pointwise. -/
theorem joinParts_sdiffParts {μ ν : YoungDiagram} (h : ∀ k, ν.rowMult k ≤ μ.rowMult k) :
    joinParts ν (sdiffParts μ ν) = μ := eq_iff_forall_rowMult.mpr fun k ↦ by
  simp only [rowMult_joinParts, rowMult_sdiffParts]; exact Nat.add_sub_of_le (h k)

@[simp] theorem card_joinParts (μ ν : YoungDiagram) : (joinParts μ ν).card = μ.card + ν.card := by
  rw [← sum_rowLens_eq_card, ← sum_rowLens_eq_card, ← sum_rowLens_eq_card, ← Multiset.sum_coe,
    ← Multiset.sum_coe, ← Multiset.sum_coe, rowLens_joinParts, Multiset.sum_add]

/-- Number of parts of `joinParts μ ν` is the sum of the numbers of parts of `μ` and `ν`. -/
theorem colLen_zero_joinParts (μ ν : YoungDiagram) :
    (joinParts μ ν).colLen 0 = μ.colLen 0 + ν.colLen 0 := by
  rw [← length_rowLens, ← length_rowLens, ← length_rowLens, ← Multiset.coe_card,
    ← Multiset.coe_card, ← Multiset.coe_card, rowLens_joinParts, Multiset.card_add]

@[simp] theorem colLen_joinParts (μ ν : YoungDiagram) (j : ℕ) :
    (joinParts μ ν).colLen j = μ.colLen j + ν.colLen j := by
  have h1 (γ : YoungDiagram) : γ.colLen j = ((γ.rowLens : Multiset ℕ).filter (j < ·)).card := by
    rw [card_filter_coe_rowLens]
    have hset : (Finset.range (γ.colLen 0)).filter (fun i ↦ j < γ.rowLen i) =
        Finset.range (γ.colLen j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_rowLen,
        ← mem_iff_lt_colLen]
      exact ⟨And.right, fun h ↦ ⟨γ.up_left_mem le_rfl j.zero_le h, h⟩⟩
    rw [hset, Finset.card_range]
  rw [h1 (joinParts μ ν), h1 μ, h1 ν, rowLens_joinParts, Multiset.filter_add, Multiset.card_add]

/-- Antitonicity helper for `shiftedStaircase`. -/
theorem shiftedStaircase_anti (r t : ℕ) : Antitone (fun i : Fin t ↦ r + (t - (i : ℕ))) :=
  fun _ _ hij ↦ by dsimp only; omega

/-- Shifted staircase Young diagram `Δ_{r, t} = (r + t, r + t - 1, ..., r + 1)`. -/
@[expose] def shiftedStaircase (r t : ℕ) : YoungDiagram :=
  ofRowLensFin (fun i : Fin t ↦ r + (t - (i : ℕ))) (shiftedStaircase_anti r t)

theorem shiftedStaircase_def (r t : ℕ) : shiftedStaircase r t =
    ofRowLensFin (fun i : Fin t ↦ r + (t - (i : ℕ))) (shiftedStaircase_anti r t) := rfl

/-- Standard staircase Young diagram `δ_r = (r, r - 1, ..., 1)`. -/
@[expose] def staircase (r : ℕ) : YoungDiagram := shiftedStaircase 0 r

theorem staircase_def (r : ℕ) : staircase r = shiftedStaircase 0 r := rfl

@[simp] theorem shiftedStaircase_zero (r : ℕ) : shiftedStaircase r 0 = ⊥ := rowLen_injective
  (funext fun i ↦ by rw [shiftedStaircase_def, rowLen_ofRowLensFin_eq_zero_of_le _ _ i.zero_le,
    rowLen_bot])

@[simp] theorem staircase_zero : staircase 0 = ⊥ := shiftedStaircase_zero 0

@[simp] theorem rowLen_shiftedStaircase (r t i : ℕ) :
    (shiftedStaircase r t).rowLen i = if i < t then r + (t - i) else 0 := by
  rw [shiftedStaircase_def]; split_ifs with hi
  exacts [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]

@[simp] theorem colLen_zero_shiftedStaircase (r t : ℕ) : (shiftedStaircase r t).colLen 0 = t := by
  refine le_antisymm (by rw [shiftedStaircase_def]; exact colLen_zero_ofRowLensFin_le _ _) ?_
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  · have hmem : (t - 1, 0) ∈ shiftedStaircase r t := by
      rw [mem_iff_lt_rowLen, rowLen_shiftedStaircase,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_lt ht Nat.one_pos) h]; omega
    have := mem_iff_lt_colLen.mp hmem; omega

@[simp] theorem colLen_zero_staircase (r : ℕ) : (staircase r).colLen 0 = r :=
  colLen_zero_shiftedStaircase 0 r

@[simp] theorem card_shiftedStaircase (r t : ℕ) :
    (shiftedStaircase r t).card = t * r + (t + 1).choose 2 := by
  rw [shiftedStaircase_def, card_ofRowLensFin, Fin.sum_univ_eq_sum_range (fun i ↦ r + (t - i)) t,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum : ∑ x ∈ Finset.range t, (t - x) = (t + 1).choose 2 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ', Nat.sub_zero, Finset.sum_congr rfl
        fun k _ ↦ Nat.succ_sub_succ t k, ih, show (t + 1 + 1).choose 2 = (t + 1).choose 2 +
        (t + 1).choose 1 from (Nat.choose_succ_succ (t + 1) 1).trans (add_comm _ _),
        Nat.choose_one_right]
  rw [hsum]

@[simp] theorem card_staircase (r : ℕ) : (staircase r).card = (r + 1).choose 2 := by
  rw [staircase_def, card_shiftedStaircase, mul_zero, zero_add]

@[simp, grind =] theorem rowMult_shiftedStaircase (r t k : ℕ) :
    (shiftedStaircase r t).rowMult k = if r < k ∧ k ≤ r + t then 1 else 0 := by
  rw [rowMult_def, colLen_zero_shiftedStaircase]; split_ifs with hk
  · rw [Finset.card_eq_one]; refine ⟨r + t - k, ?_⟩; ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, rowLen_shiftedStaircase]
    constructor
    · rintro ⟨hi, hrow⟩; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hrow
      have := hk.1; have := hk.2; omega
    · rintro rfl; refine ⟨by omega, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : r + t - k < t) h]; omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, rowLen_shiftedStaircase] at hi
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi.1 h] at hi; omega

@[simp, grind =] theorem rowMult_staircase (r k : ℕ) :
    (staircase r).rowMult k = if 0 < k ∧ k ≤ r then 1 else 0 := by
  rw [staircase_def, rowMult_shiftedStaircase, zero_add]

/-- Splitting a shifted staircase `Δ_{r, a + b}` into `Δ_{r, a}` and `Δ_{r + a, b}`. -/
theorem shiftedStaircase_add (r a b : ℕ) :
    shiftedStaircase r (a + b) = joinParts (shiftedStaircase r a) (shiftedStaircase (r + a) b) := by
  refine eq_iff_forall_rowMult.mpr fun k ↦ ?_
  simp only [rowMult_joinParts, rowMult_shiftedStaircase]
  by_cases h1 : r < k ∧ k ≤ r + a <;> by_cases h2 : r + a < k ∧ k ≤ r + a + b <;>
    split_ifs <;> omega

/-- Existence of a missing part strictly above `r` in any Young diagram `μ`. -/
theorem exists_gt_and_rowMult_eq_zero (r : ℕ) (μ : YoungDiagram) : ∃ m, r < m ∧ μ.rowMult m = 0 :=
  ⟨max r (μ.rowLen 0) + 1, by omega, rowMult_eq_zero_of_rowLen_zero_lt (by omega)⟩

/-- Shifted minimal excludant `mex_r(μ) = min {t > r : μ.rowMult t = 0}`. -/
@[expose] noncomputable def mexFrom (r : ℕ) (μ : YoungDiagram) : ℕ :=
  Nat.find (exists_gt_and_rowMult_eq_zero r μ)

theorem mexFrom_def (r : ℕ) (μ : YoungDiagram) :
    μ.mexFrom r = Nat.find (exists_gt_and_rowMult_eq_zero r μ) := rfl

/-- Ordinary minimal excludant `mex(μ) = min {t ≥ 1 : μ.rowMult t = 0}`. -/
@[expose] noncomputable def mex (μ : YoungDiagram) : ℕ := μ.mexFrom 0

theorem mex_def (μ : YoungDiagram) : μ.mex = μ.mexFrom 0 := rfl

theorem lt_mexFrom (r : ℕ) (μ : YoungDiagram) : r < μ.mexFrom r :=
  (Nat.find_spec (exists_gt_and_rowMult_eq_zero r μ)).1

theorem mex_pos (μ : YoungDiagram) : 0 < μ.mex := lt_mexFrom 0 μ

theorem rowMult_mexFrom (r : ℕ) (μ : YoungDiagram) : μ.rowMult (μ.mexFrom r) = 0 :=
  (Nat.find_spec (exists_gt_and_rowMult_eq_zero r μ)).2

theorem pos_rowMult_of_lt_mexFrom {r : ℕ} {μ : YoungDiagram} {t : ℕ}
    (hrt : r < t) (htm : t < μ.mexFrom r) : 0 < μ.rowMult t := by
  by_contra! h0
  have hle : μ.mexFrom r ≤ t :=
    Nat.find_min' (exists_gt_and_rowMult_eq_zero r μ) ⟨hrt, Nat.le_zero.mp h0⟩
  omega

/-- Characterization of `μ.mexFrom r = m`: `m > r` is absent and every `t ∈ (r, m)` occurs. -/
theorem mexFrom_eq_iff {r m : ℕ} {μ : YoungDiagram} :
    μ.mexFrom r = m ↔ r < m ∧ μ.rowMult m = 0 ∧ ∀ t, r < t → t < m → 0 < μ.rowMult t := by
  constructor
  · rintro rfl; exact ⟨lt_mexFrom r μ, rowMult_mexFrom r μ, fun _ ↦ pos_rowMult_of_lt_mexFrom⟩
  · rintro ⟨hrm, hm0, hall⟩
    refine le_antisymm (Nat.find_min' (exists_gt_and_rowMult_eq_zero r μ) ⟨hrm, hm0⟩) ?_
    by_contra! hlt; exact (hall _ (lt_mexFrom r μ) hlt).ne' (rowMult_mexFrom r μ)

/-- Characterization of `μ.mex = m`: `m > 0` is absent and every `1 ≤ t < m` occurs. -/
theorem mex_eq_iff {m : ℕ} {μ : YoungDiagram} :
    μ.mex = m ↔ 0 < m ∧ μ.rowMult m = 0 ∧ ∀ t, 0 < t → t < m → 0 < μ.rowMult t := mexFrom_eq_iff

@[simp] theorem mexFrom_bot (r : ℕ) : (⊥ : YoungDiagram).mexFrom r = r + 1 :=
  mexFrom_eq_iff.mpr ⟨by omega, by simp, fun _ _ _ ↦ by omega⟩

@[simp] theorem mex_bot : (⊥ : YoungDiagram).mex = 1 := mexFrom_bot 0

@[simp] theorem mexFrom_shiftedStaircase (r t : ℕ) :
    (shiftedStaircase r t).mexFrom r = r + t + 1 := by
  rw [mexFrom_eq_iff]; refine ⟨by omega, ?_, fun k h1 h2 ↦ ?_⟩
  · rw [rowMult_shiftedStaircase]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [rowMult_shiftedStaircase,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, Nat.lt_succ_iff.mp h2⟩ h]; omega

@[simp] theorem mex_staircase (r : ℕ) : (staircase r).mex = r + 1 := by
  rw [mex_def, staircase_def, mexFrom_shiftedStaircase, zero_add]

theorem lt_mexFrom_iff_forall_rowMult {r m : ℕ} {μ : YoungDiagram} :
    m < μ.mexFrom r ↔ ∀ k ∈ Finset.Ioc r m, 1 ≤ μ.rowMult k := by
  constructor
  · exact fun hm k hk ↦ pos_rowMult_of_lt_mexFrom
      (Finset.mem_Ioc.mp hk).1 ((Finset.mem_Ioc.mp hk).2.trans_lt hm)
  · intro hall; by_contra! hle
    have h1 := hall (μ.mexFrom r) (Finset.mem_Ioc.mpr ⟨lt_mexFrom r μ, hle⟩)
    rw [rowMult_mexFrom] at h1; omega

/-- `t < μ.mex` if and only if every integer `k ∈ {1, ..., t}` occurs as a part of `μ`. -/
theorem lt_mex_iff_forall_rowMult {t : ℕ} {μ : YoungDiagram} :
    t < μ.mex ↔ ∀ k ∈ Finset.Icc 1 t, 1 ≤ μ.rowMult k := by
  rw [mex_def, lt_mexFrom_iff_forall_rowMult]
  exact ⟨fun h k hk ↦ h k (Finset.mem_Ioc.mpr (Finset.mem_Icc.mp hk)),
    fun h k hk ↦ h k (Finset.mem_Icc.mpr (Finset.mem_Ioc.mp hk))⟩

theorem lt_mexFrom_iff_exists_joinParts_shiftedStaircase {r t : ℕ} {μ : YoungDiagram} :
    r + t < μ.mexFrom r ↔ ∃ γ, μ = joinParts (shiftedStaircase r t) γ := by
  rw [lt_mexFrom_iff_forall_rowMult]; constructor
  · intro hall
    refine ⟨sdiffParts μ (shiftedStaircase r t), (joinParts_sdiffParts fun k ↦ ?_).symm⟩
    rw [rowMult_shiftedStaircase]; split_ifs with hk
    exacts [hall k (Finset.mem_Ioc.mpr hk), Nat.zero_le _]
  · rintro ⟨γ, rfl⟩ k hk
    rw [rowMult_joinParts, rowMult_shiftedStaircase,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ioc.mp hk) h]; omega

/-- `t < μ.mex` if and only if `μ` decomposes as `joinParts (staircase t) γ`. -/
theorem lt_mex_iff_exists_joinParts_staircase {t : ℕ} {μ : YoungDiagram} :
    t < μ.mex ↔ ∃ γ, μ = joinParts (staircase t) γ := by
  simpa [mex_def, staircase_def] using
    (lt_mexFrom_iff_exists_joinParts_shiftedStaircase (r := 0) (t := t) (μ := μ))

@[simp] theorem mexFrom_joinParts_shiftedStaircase (r t : ℕ) (γ : YoungDiagram) :
    (joinParts (shiftedStaircase r t) γ).mexFrom r = γ.mexFrom (r + t) := by
  rw [mexFrom_eq_iff]; have := lt_mexFrom (r + t) γ; refine ⟨by omega, ?_, fun k h1 h2 ↦ ?_⟩
  · rw [rowMult_joinParts, rowMult_shiftedStaircase,
      ite_eq_right_iff.mpr fun h ↦ by omega, zero_add, rowMult_mexFrom]
  · rw [rowMult_joinParts, rowMult_shiftedStaircase]; split_ifs with hk
    · omega
    · have := pos_rowMult_of_lt_mexFrom (by omega : r + t < k) h2; omega

@[simp] theorem mex_joinParts_staircase (r : ℕ) (γ : YoungDiagram) :
    (joinParts (staircase r) γ).mex = γ.mexFrom r := by simp [mex_def, staircase_def]

/-- Odd-shift mex characterization: `μ.mexFrom r = r + 2t + 1` iff `μ = Δ_{r, 2t} ⊔ γ` with
`r + 2t + 1` absent from `γ`. -/
theorem mexFrom_eq_add_two_mul_add_one_iff {r t : ℕ} {μ : YoungDiagram} :
    μ.mexFrom r = r + 2 * t + 1 ↔
      ∃ γ, μ = joinParts (shiftedStaircase r (2 * t)) γ ∧ γ.rowMult (r + 2 * t + 1) = 0 := by
  constructor
  · intro heq; obtain ⟨γ, rfl⟩ :=
      lt_mexFrom_iff_exists_joinParts_shiftedStaircase.mp (by omega : r + 2 * t < μ.mexFrom r)
    refine ⟨γ, rfl, ?_⟩
    have hm := rowMult_mexFrom r (joinParts (shiftedStaircase r (2 * t)) γ)
    rw [heq, rowMult_joinParts, rowMult_shiftedStaircase,
      ite_eq_right_iff.mpr fun h ↦ by omega, zero_add] at hm; exact hm
  · rintro ⟨γ, rfl, h0⟩; rw [mexFrom_joinParts_shiftedStaircase, mexFrom_eq_iff]
    exact ⟨by omega, h0, fun _ _ _ ↦ by omega⟩

/-- Predicate `μ ∈ M_r`: `Odd (μ.mexFrom r - r)`. -/
@[expose] def IsOddMexFrom (μ : YoungDiagram) (r : ℕ) : Prop := Odd (μ.mexFrom r - r)

theorem isOddMexFrom_def (μ : YoungDiagram) (r : ℕ) :
    μ.IsOddMexFrom r ↔ Odd (μ.mexFrom r - r) := Iff.rfl

@[simp, grind =] theorem isOddMexFrom_iff {μ : YoungDiagram} {r : ℕ} :
    μ.IsOddMexFrom r ↔ ∃ t : ℕ, μ.mexFrom r = r + 2 * t + 1 := by
  rw [isOddMexFrom_def]; have hlt := lt_mexFrom r μ
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by omega⟩, fun ⟨t, ht⟩ ↦ ⟨t, by omega⟩⟩

theorem isOddMexFrom_bot (r : ℕ) : (⊥ : YoungDiagram).IsOddMexFrom r := by
  simp [isOddMexFrom_iff]

-- Concrete witness for shifted minimal excludants on `(7, 5, 4, 2, 1)`.
private theorem mex_witness :
    let μ := ofRowLensFin ![7, 5, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    μ.mexFrom 1 = 3 ∧ μ.mexFrom 2 = 3 ∧ μ.IsOddMexFrom 2 ∧ ¬ μ.IsOddMexFrom 1 := by
  let μ := ofRowLensFin ![7, 5, 4, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hrl : μ.rowLens = [7, 5, 4, 2, 1] := by
    rw [rowLens, show μ.colLen 0 = 5 by rw [colLen_ofRowLensFin]; decide,
      show List.range 5 = [0, 1, 2, 3, 4] by decide]; simp only [List.map_cons, List.map_nil]
    have hget (i : Fin 5) : μ.rowLen i = ![7, 5, 4, 2, 1] i := rowLen_ofRowLensFin _ _ i
    change [μ.rowLen (0 : Fin 5), μ.rowLen (1 : Fin 5), μ.rowLen (2 : Fin 5),
      μ.rowLen (3 : Fin 5), μ.rowLen (4 : Fin 5)] = _
    rw [hget 0, hget 1, hget 2, hget 3, hget 4]; rfl
  have hm2 : μ.rowMult 2 = 1 := by rw [rowMult_eq_count_rowLens, hrl]; decide
  have hm3 : μ.rowMult 3 = 0 := by rw [rowMult_eq_count_rowLens, hrl]; decide
  have hmex1 : μ.mexFrom 1 = 3 := mexFrom_eq_iff.mpr ⟨by omega, hm3, fun t _ _ ↦
    (show t = 2 by omega) ▸ (by omega : 0 < μ.rowMult 2)⟩
  have hmex2 : μ.mexFrom 2 = 3 := mexFrom_eq_iff.mpr ⟨by omega, hm3, fun _ _ _ ↦ by omega⟩
  exact ⟨hmex1, hmex2, by rw [isOddMexFrom_def, hmex2]; decide,
    by rw [isOddMexFrom_def, hmex1]; decide⟩

end YoungDiagram

namespace Nat.Partition
/-- Shifted minimal excludant `mex_r(p) = (YoungDiagram.ofPartition p).mexFrom r`. -/
@[expose] noncomputable def mexFrom {n : ℕ} (r : ℕ) (p : n.Partition) : ℕ :=
  (YoungDiagram.ofPartition p).mexFrom r

theorem mexFrom_def {n : ℕ} (r : ℕ) (p : n.Partition) :
    p.mexFrom r = (YoungDiagram.ofPartition p).mexFrom r := rfl

/-- Ordinary minimal excludant `mex(p) = p.mexFrom 0`. -/
@[expose] noncomputable def mex {n : ℕ} (p : n.Partition) : ℕ := p.mexFrom 0

theorem mex_def {n : ℕ} (p : n.Partition) : p.mex = p.mexFrom 0 := rfl

/-- Characterization of `p.mexFrom r = m` via part multiplicities of `p`. -/
theorem mexFrom_eq_iff {n r m : ℕ} {p : n.Partition} :
    p.mexFrom r = m ↔ r < m ∧ p.parts.count m = 0 ∧ ∀ t, r < t → t < m → 0 < p.parts.count t := by
  simp [mexFrom_def, YoungDiagram.mexFrom_eq_iff]

/-- Characterization of `p.mex = m` via part multiplicities of `p`. -/
theorem mex_eq_iff {n m : ℕ} {p : n.Partition} :
    p.mex = m ↔ 0 < m ∧ p.parts.count m = 0 ∧ ∀ t, 0 < t → t < m → 0 < p.parts.count t :=
  mexFrom_eq_iff
end Nat.Partition
