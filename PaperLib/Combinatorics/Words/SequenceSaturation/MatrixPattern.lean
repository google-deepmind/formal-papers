module

public import PaperLib.Combinatorics.Words.SequenceSaturation.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix

import Mathlib.Data.Fintype.Pi

/-!
# 0-1 Matrix Pattern Containment, u/u⁺/u⁻-Patterns, and Sequence-to-Matrix Bridges

Combinatorial matrix-pattern infrastructure for generalized sequence saturation:

1. **Zero-one matrix submatrix containment (`MatrixContainsZeroOne`)**: order-preserving row and
   column embeddings witnessing $0$-$1$ pattern containment $B \prec A$, monotonicity, dimension
   bounds, and computable decidability.
2. **Column expansion and $u$-, $u^+$-, and $u^-$-patterns (`expandTwoRowColumn`, `IsUPattern`,
   `IsUPlusPattern`, `IsUMinusPattern`)**: exact matrix encodings of a word $u$ and its
   width-$(|u| - 1)$ compressed variants merging two adjacent distinct entries into a single
   column with higher row index first ($u^+$) or lower row index first ($u^-$), with explicit
   non-vacuity witnesses on $aba$.
3. **Sequence-to-matrix bridge (`seqToZeroOneMatrix`)**: canonical $n \times N$ indicator matrix
   of a sequence over `Fin n`, equivalence `containsSeqCopy_iff_matrixContains_uPattern`, and
   non-containment of $u^+$- and $u^-$-patterns inside single-letter-per-column sequence matrices.

## Main declarations

* `Combinatorics.SequenceSaturation.MatrixContainsZeroOne`,
  `Combinatorics.SequenceSaturation.expandTwoRowColumn`
* `Combinatorics.SequenceSaturation.IsUPattern`,
  `Combinatorics.SequenceSaturation.IsUPlusPattern`,
  `Combinatorics.SequenceSaturation.IsUMinusPattern`,
  `Combinatorics.SequenceSaturation.exists_u_uPlus_uMinus_pattern_aba`
* `Combinatorics.SequenceSaturation.seqToZeroOneMatrix`,
  `Combinatorics.SequenceSaturation.containsSeqCopy_iff_matrixContains_uPattern`

## References

* Shihan Kanungo, *Upper Bounds for Sequence Saturation*, arXiv:2512.17683 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.SequenceSaturation

open scoped List

/-! ### 1. Zero-One Matrix Submatrix Containment -/

section MatrixContainment

/-- Order-preserving inclusion `Fin m ↪o Fin n` induced by `m ≤ n`. -/
def finCastLEOrderEmb {m n : ℕ} (h : m ≤ n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (Fin.castLE h) fun _ _ hab ↦ hab

/-- Definitional unfolding of `finCastLEOrderEmb`. -/
theorem finCastLEOrderEmb_def {m n : ℕ} (h : m ≤ n) :
    finCastLEOrderEmb h = OrderEmbedding.ofStrictMono (Fin.castLE h) fun _ _ hab ↦ hab := by rfl

@[simp, grind =]
theorem finCastLEOrderEmb_apply {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    finCastLEOrderEmb h i = Fin.castLE h i := by rfl

/-- `MatrixContainsZeroOne A B` holds when `A` contains `B` as a `0-1` pattern: there exist
strictly increasing row and column embeddings `ρ` and `κ` mapping every `1`-entry of `B` to a
`1`-entry of `A`. -/
def MatrixContainsZeroOne {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℕ) (B : Matrix (Fin m') (Fin n') ℕ) : Prop :=
  ∃ (ρ : Fin m' ↪o Fin m) (κ : Fin n' ↪o Fin n), ∀ i j, B i j = 1 → A (ρ i) (κ j) = 1

/-- Definitional unfolding of `MatrixContainsZeroOne`. -/
theorem matrixContainsZeroOne_def {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℕ) (B : Matrix (Fin m') (Fin n') ℕ) :
    MatrixContainsZeroOne A B = ∃ (ρ : Fin m' ↪o Fin m) (κ : Fin n' ↪o Fin n),
      ∀ i j, B i j = 1 → A (ρ i) (κ j) = 1 := by rfl

/-- Unfolding equivalence for `MatrixContainsZeroOne`. -/
theorem matrixContainsZeroOne_iff {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin m') (Fin n') ℕ} :
    MatrixContainsZeroOne A B ↔ ∃ (ρ : Fin m' ↪o Fin m) (κ : Fin n' ↪o Fin n),
      ∀ i j, B i j = 1 → A (ρ i) (κ j) = 1 := by rfl

/-- For `{0, 1}`-valued matrices, `0-1` pattern containment is equivalent to entrywise `≤` along
order-preserving row and column embeddings. -/
theorem matrixContainsZeroOne_iff_exists_le {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin m') (Fin n') ℕ}
    (hA : A.IsZeroOneValued) (hB : B.IsZeroOneValued) :
    MatrixContainsZeroOne A B ↔
      ∃ (ρ : Fin m' ↪o Fin m) (κ : Fin n' ↪o Fin n), ∀ i j, B i j ≤ A (ρ i) (κ j) := by
  rw [matrixContainsZeroOne_iff]
  refine ⟨fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ, fun i j ↦ ?_⟩, fun ⟨ρ, κ, h⟩ ↦ ⟨ρ, κ, fun i j hij ↦ ?_⟩⟩
  · rcases hB i j with h0 | h1
    · simp [h0]
    · simp [h1, h i j h1]
  · have hle := hij ▸ h i j; rcases hA (ρ i) (κ j) with h0 | h1 <;> omega

@[simp]
theorem matrixContainsZeroOne_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    MatrixContainsZeroOne A A :=
  matrixContainsZeroOne_iff.mpr ⟨RelEmbedding.refl _, RelEmbedding.refl _, fun _ _ h ↦ h⟩

/-- Transitivity of `MatrixContainsZeroOne`. -/
theorem MatrixContainsZeroOne.trans {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℕ} {B : Matrix (Fin m₂) (Fin n₂) ℕ}
    {C : Matrix (Fin m₃) (Fin n₃) ℕ} (hAB : MatrixContainsZeroOne A B)
    (hBC : MatrixContainsZeroOne B C) : MatrixContainsZeroOne A C := by
  obtain ⟨ρ₁, κ₁, h₁⟩ := matrixContainsZeroOne_iff.mp hAB
  obtain ⟨ρ₂, κ₂, h₂⟩ := matrixContainsZeroOne_iff.mp hBC
  exact matrixContainsZeroOne_iff.mpr ⟨ρ₂.trans ρ₁, κ₂.trans κ₁, fun i j hij ↦ h₁ _ _ (h₂ i j hij)⟩

/-- Monotonicity of `MatrixContainsZeroOne` in the ambient matrix. -/
theorem MatrixContainsZeroOne.mono_left {m n m' n' : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin m') (Fin n') ℕ}
    (hA : ∀ i j, A₁ i j = 1 → A₂ i j = 1) (h : MatrixContainsZeroOne A₁ B) :
    MatrixContainsZeroOne A₂ B := by
  obtain ⟨ρ, κ, hB⟩ := matrixContainsZeroOne_iff.mp h
  exact matrixContainsZeroOne_iff.mpr ⟨ρ, κ, fun i j hij ↦ hA _ _ (hB i j hij)⟩

/-- Anti-monotonicity of `MatrixContainsZeroOne` in the pattern matrix. -/
theorem MatrixContainsZeroOne.mono_right {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} {B₁ B₂ : Matrix (Fin m') (Fin n') ℕ}
    (hB : ∀ i j, B₂ i j = 1 → B₁ i j = 1) (h : MatrixContainsZeroOne A B₁) :
    MatrixContainsZeroOne A B₂ := by
  obtain ⟨ρ, κ, hA⟩ := matrixContainsZeroOne_iff.mp h
  exact matrixContainsZeroOne_iff.mpr ⟨ρ, κ, fun i j hij ↦ hA i j (hB i j hij)⟩

/-- Row-dimension bound implied by `MatrixContainsZeroOne`. -/
theorem MatrixContainsZeroOne.le_rows {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin m') (Fin n') ℕ}
    (h : MatrixContainsZeroOne A B) : m' ≤ m := by
  obtain ⟨ρ, -, -⟩ := matrixContainsZeroOne_iff.mp h
  simpa using Fintype.card_le_of_injective ρ ρ.injective

/-- Column-dimension bound implied by `MatrixContainsZeroOne`. -/
theorem MatrixContainsZeroOne.le_cols {m n m' n' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℕ} {B : Matrix (Fin m') (Fin n') ℕ}
    (h : MatrixContainsZeroOne A B) : n' ≤ n := by
  obtain ⟨-, κ, -⟩ := matrixContainsZeroOne_iff.mp h
  simpa using Fintype.card_le_of_injective κ κ.injective

/-- Every matrix of dimensions at least `m' × n'` contains the all-zero `m' × n'` pattern. -/
theorem matrixContainsZeroOne_zero_right {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℕ) (hm : m' ≤ m) (hn : n' ≤ n) :
    MatrixContainsZeroOne A (0 : Matrix (Fin m') (Fin n') ℕ) :=
  matrixContainsZeroOne_iff.mpr
    ⟨finCastLEOrderEmb hm, finCastLEOrderEmb hn, fun _ _ h ↦ by simp at h⟩

/-- Computable decidability of `0-1` matrix pattern containment on finite dimensions. -/
instance instDecidableMatrixContainsZeroOne {m n m' n' : ℕ}
    (A : Matrix (Fin m) (Fin n) ℕ) (B : Matrix (Fin m') (Fin n') ℕ) :
    Decidable (MatrixContainsZeroOne A B) :=
  let decMap (ρ : Fin m' → Fin m) (κ : Fin n' → Fin n) : Decidable
      (∀ (i : Fin m') (j : Fin n'), B i j = 1 → A (ρ i) (κ j) = 1) :=
    @Nat.decidableForallFin m' _ fun i ↦ @Nat.decidableForallFin n' _ fun j ↦ inferInstance
  let decExists : Decidable (∃ ρ : Fin m' → Fin m, ∃ κ : Fin n' → Fin n,
      (∀ a b : Fin m', a < b → ρ a < ρ b) ∧ (∀ a b : Fin n', a < b → κ a < κ b) ∧
      ∀ (i : Fin m') (j : Fin n'), B i j = 1 → A (ρ i) (κ j) = 1) :=
    @Fintype.decidableExistsFintype _ _ (fun ρ ↦
      @Fintype.decidableExistsFintype _ _ (fun κ ↦
        @instDecidableAnd _ _ inferInstance
          (@instDecidableAnd _ _ inferInstance (decMap ρ κ)))
        inferInstance)
      inferInstance
  @decidable_of_iff _ _
    ⟨fun ⟨ρ, κ, hρ, hκ, hmap⟩ ↦ matrixContainsZeroOne_iff.mpr
        ⟨OrderEmbedding.ofStrictMono ρ hρ, OrderEmbedding.ofStrictMono κ hκ, hmap⟩,
     fun h ↦ by
        obtain ⟨ρ, κ, hmap⟩ := matrixContainsZeroOne_iff.mp h
        exact ⟨ρ, κ, fun _ _ hab ↦ ρ.strictMono hab, fun _ _ hab ↦ κ.strictMono hab, hmap⟩⟩
    decExists

end MatrixContainment

/-! ### 2. Column Expansion and u / u⁺ / u⁻ Patterns -/

section PatternDefinitions

private lemma sum_eq_card_filter_eq_one {r : ℕ} {g : Fin r → ℕ} (hg : ∀ i, g i = 0 ∨ g i = 1) :
    ∑ i, g i = (Finset.univ.filter fun i ↦ g i = 1).card := by
  rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hg i with h | h <;> simp [h]

private lemma sum_eq_one_iff_existsUnique {r : ℕ} {g : Fin r → ℕ} (hg : ∀ i, g i = 0 ∨ g i = 1) :
    (∑ i, g i = 1) ↔ ∃! i, g i = 1 := by
  rw [sum_eq_card_filter_eq_one hg, Finset.card_eq_one]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_, fun j hj ↦ ?_⟩, fun ⟨i, hi, hu⟩ ↦ ⟨i, ?_⟩⟩
  · have hmem : i ∈ Finset.univ.filter (fun k ↦ g k = 1) := hi.symm ▸ Finset.mem_singleton_self i
    exact (Finset.mem_filter.mp hmem).2
  · exact Finset.mem_singleton.mp (hi ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu j, fun hj ↦ hj ▸ hi⟩

private lemma sum_eq_two_of_eq_two_rows {r : ℕ} {g : Fin r → ℕ} (hg : ∀ i, g i = 0 ∨ g i = 1)
    {i₁ i₂ : Fin r} (hlt : i₁ < i₂) (hspec : ∀ i, g i = 1 ↔ i = i₁ ∨ i = i₂) : ∑ i, g i = 2 := by
  have hset : (Finset.univ.filter fun i ↦ g i = 1) = {i₁, i₂} := by ext i; simp [hspec i]
  rw [sum_eq_card_filter_eq_one hg, hset, Finset.card_pair hlt.ne]

/-- Expand `rowOf : Fin k → α` into a length-`(k + 1)` list replacing column `c` with `[r₁, r₂]`. -/
def expandTwoRowColumn {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α) (rowOf : Fin k → α) : List α :=
  List.ofFn fun t : Fin (k + 1) ↦
    if hlt : t.val < c.val then rowOf ⟨t.val, hlt.trans c.isLt⟩
    else if t.val = c.val then r₁ else if t.val = c.val + 1 then r₂
    else rowOf ⟨t.val - 1, by have := t.isLt; omega⟩

/-- Definitional unfolding of `expandTwoRowColumn`. -/
theorem expandTwoRowColumn_def {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α) (rowOf : Fin k → α) :
    expandTwoRowColumn c r₁ r₂ rowOf = List.ofFn fun t : Fin (k + 1) ↦
      if hlt : t.val < c.val then rowOf ⟨t.val, hlt.trans c.isLt⟩
      else if t.val = c.val then r₁ else if t.val = c.val + 1 then r₂
      else rowOf ⟨t.val - 1, by have := t.isLt; omega⟩ := by rfl

@[simp, grind =]
theorem length_expandTwoRowColumn {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α) (rowOf : Fin k → α) :
    (expandTwoRowColumn c r₁ r₂ rowOf).length = k + 1 := by
  simp only [expandTwoRowColumn, List.length_ofFn]

/-- Indexing `expandTwoRowColumn` strictly before the split column `c`. -/
theorem getElem_expandTwoRowColumn_lt {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α)
    (rowOf : Fin k → α) {t : ℕ} (ht : t < c.val) :
    (expandTwoRowColumn c r₁ r₂ rowOf)[t]'(
      (length_expandTwoRowColumn c r₁ r₂ rowOf).symm ▸ ht.trans (Nat.lt_succ_of_lt c.isLt)) =
      rowOf ⟨t, ht.trans c.isLt⟩ := by
  simp only [expandTwoRowColumn, List.getElem_ofFn, ht, ↓reduceDIte]

@[simp, grind =]
theorem getElem_expandTwoRowColumn_eq {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α)
    (rowOf : Fin k → α) :
    (expandTwoRowColumn c r₁ r₂ rowOf)[c.val]'(
      (length_expandTwoRowColumn c r₁ r₂ rowOf).symm ▸ Nat.lt_succ_of_lt c.isLt) = r₁ := by
  simp only [expandTwoRowColumn, List.getElem_ofFn, lt_irrefl, ↓reduceDIte, ↓reduceIte]

@[simp, grind =]
theorem getElem_expandTwoRowColumn_succ {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α)
    (rowOf : Fin k → α) :
    (expandTwoRowColumn c r₁ r₂ rowOf)[c.val + 1]'(
      (length_expandTwoRowColumn c r₁ r₂ rowOf).symm ▸ Nat.succ_lt_succ c.isLt) = r₂ := by
  have h1 : ¬ c.val + 1 < c.val := by omega
  have h2 : c.val + 1 ≠ c.val := by omega
  simp only [expandTwoRowColumn, List.getElem_ofFn, h1, h2, ↓reduceDIte, ↓reduceIte]

/-- Indexing `expandTwoRowColumn` strictly after `c + 1`. -/
theorem getElem_expandTwoRowColumn_gt {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α)
    (rowOf : Fin k → α) {t : ℕ} (ht : t < k + 1) (hgt : c.val + 1 < t) :
    (expandTwoRowColumn c r₁ r₂ rowOf)[t]'(
      (length_expandTwoRowColumn c r₁ r₂ rowOf).symm ▸ ht) = rowOf ⟨t - 1, by omega⟩ := by
  have h1 : ¬ t < c.val := by omega
  have h2 : t ≠ c.val := by omega
  have h3 : t ≠ c.val + 1 := by omega
  simp only [expandTwoRowColumn, List.getElem_ofFn, h1, h2, h3, ↓reduceDIte, ↓reduceIte]

/-- `expandTwoRowColumn` depends on `rowOf` only away from the split column `c`. -/
theorem expandTwoRowColumn_congr {α : Type*} {k : ℕ} (c : Fin k) (r₁ r₂ : α)
    {rowOf₁ rowOf₂ : Fin k → α} (h : ∀ j, j ≠ c → rowOf₁ j = rowOf₂ j) :
    expandTwoRowColumn c r₁ r₂ rowOf₁ = expandTwoRowColumn c r₁ r₂ rowOf₂ := by
  refine List.ext_getElem (by simp) fun t ht₁ _ ↦ ?_
  have htk : t < k + 1 := by simpa using ht₁
  rcases lt_trichotomy t c.val with hlt | rfl | hgt
  · rw [getElem_expandTwoRowColumn_lt _ _ _ _ hlt, getElem_expandTwoRowColumn_lt _ _ _ _ hlt]
    exact h ⟨t, hlt.trans c.isLt⟩ (Fin.ne_of_lt hlt)
  · simp
  · rcases eq_or_ne t (c.val + 1) with rfl | hne
    · simp
    · have hgt1 : c.val + 1 < t := by omega
      rw [getElem_expandTwoRowColumn_gt _ _ _ _ htk hgt1,
        getElem_expandTwoRowColumn_gt _ _ _ _ htk hgt1]
      exact h ⟨t - 1, by omega⟩ (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)

/-- A `{0, 1}`-valued matrix `P` of size `distinctLetterCount u × u.length` is a *$u$-pattern* if
every column has exactly one `1` and the resulting column-to-row sequence is isomorphic to `u`. -/
def IsUPattern {β : Type*} (u : List β)
    (P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ) : Prop :=
  P.IsZeroOneValued ∧ (∀ j, ∑ i, P i j = 1) ∧
    ∃ f : Fin u.length → Fin (distinctLetterCount u),
      (∀ j, P (f j) j = 1) ∧ IsSeqIso u (List.ofFn f)

/-- Definitional unfolding of `IsUPattern`. -/
theorem isUPattern_def {β : Type*} (u : List β)
    (P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ) :
    IsUPattern u P = (P.IsZeroOneValued ∧ (∀ j, ∑ i, P i j = 1) ∧
      ∃ f : Fin u.length → Fin (distinctLetterCount u),
        (∀ j, P (f j) j = 1) ∧ IsSeqIso u (List.ofFn f)) := by rfl

/-- Unfolding equivalence for `IsUPattern`. -/
theorem isUPattern_iff {β : Type*} {u : List β}
    {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ} :
    IsUPattern u P ↔ P.IsZeroOneValued ∧ (∀ j, ∑ i, P i j = 1) ∧
      ∃ f : Fin u.length → Fin (distinctLetterCount u),
        (∀ j, P (f j) j = 1) ∧ IsSeqIso u (List.ofFn f) := by rfl

theorem IsUPattern.isZeroOneValued {β : Type*} {u : List β}
    {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ} (hP : IsUPattern u P) :
    P.IsZeroOneValued := (isUPattern_iff.mp hP).1

theorem IsUPattern.colSum_eq_one {β : Type*} {u : List β}
    {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ} (hP : IsUPattern u P)
    (j : Fin u.length) : ∑ i, P i j = 1 := (isUPattern_iff.mp hP).2.1 j

theorem IsUPattern.existsUnique_row {β : Type*} {u : List β}
    {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ} (hP : IsUPattern u P)
    (j : Fin u.length) : ∃! i, P i j = 1 :=
  (sum_eq_one_iff_existsUnique (fun i ↦ hP.isZeroOneValued i j)).mp (hP.colSum_eq_one j)

/-- Every row of a `u`-pattern contains at least one `1`-entry. -/
theorem IsUPattern.surjective_row {β : Type*} {u : List β}
    {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ} (hP : IsUPattern u P) :
    ∀ i : Fin (distinctLetterCount u), ∃ j : Fin u.length, P i j = 1 := by
  classical
  obtain ⟨_, _, f, hf, hiso⟩ := isUPattern_iff.mp hP
  have huniv : (List.ofFn f).toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    simpa [← distinctLetterCount_eq_toFinset_card] using hiso.distinctLetterCount_eq.symm)
  intro i; have hi : i ∈ (List.ofFn f).toFinset := huniv ▸ Finset.mem_univ i
  rw [List.mem_toFinset, List.mem_ofFn] at hi; obtain ⟨j, rfl⟩ := hi; exact ⟨j, hf j⟩

/-- A `{0, 1}`-valued matrix `Q` of size `distinctLetterCount u × (u.length - 1)` is a
*$u^+$-pattern* if `1 ≤ u.length` and some split column `c` has two `1`s at rows `i_lo < i_hi`,
every other column has sum `1`, and expanding `c` with **higher row index `i_hi` placed first**
gives a word isomorphic to `u`. -/
def IsUPlusPattern {β : Type*} (u : List β)
    (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ) : Prop :=
  1 ≤ u.length ∧ Q.IsZeroOneValued ∧
    ∃ (c : Fin (u.length - 1)) (i_lo i_hi : Fin (distinctLetterCount u)),
      i_lo < i_hi ∧ (∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) ∧ (∀ j, j ≠ c → ∑ i, Q i j = 1) ∧
      ∃ rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u),
        (∀ j, j ≠ c → Q (rowOf j) j = 1) ∧ IsSeqIso u (expandTwoRowColumn c i_hi i_lo rowOf)

/-- Definitional unfolding of `IsUPlusPattern`. -/
theorem isUPlusPattern_def {β : Type*} (u : List β)
    (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ) :
    IsUPlusPattern u Q = (1 ≤ u.length ∧ Q.IsZeroOneValued ∧
      ∃ (c : Fin (u.length - 1)) (i_lo i_hi : Fin (distinctLetterCount u)),
        i_lo < i_hi ∧ (∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) ∧ (∀ j, j ≠ c → ∑ i, Q i j = 1) ∧
        ∃ rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u),
          (∀ j, j ≠ c → Q (rowOf j) j = 1) ∧
          IsSeqIso u (expandTwoRowColumn c i_hi i_lo rowOf)) := by rfl

/-- Unfolding equivalence for `IsUPlusPattern`. -/
theorem isUPlusPattern_iff {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} :
    IsUPlusPattern u Q ↔ 1 ≤ u.length ∧ Q.IsZeroOneValued ∧
      ∃ (c : Fin (u.length - 1)) (i_lo i_hi : Fin (distinctLetterCount u)),
        i_lo < i_hi ∧ (∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) ∧ (∀ j, j ≠ c → ∑ i, Q i j = 1) ∧
        ∃ rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u),
          (∀ j, j ≠ c → Q (rowOf j) j = 1) ∧
          IsSeqIso u (expandTwoRowColumn c i_hi i_lo rowOf) := by rfl

/-- A `{0, 1}`-valued matrix `Q` of size `distinctLetterCount u × (u.length - 1)` is a
*$u^-$-pattern* if `1 ≤ u.length` and some split column `c` has two `1`s at rows `i_lo < i_hi`,
every other column has sum `1`, and expanding `c` with **lower row index `i_lo` placed first**
gives a word isomorphic to `u`. -/
def IsUMinusPattern {β : Type*} (u : List β)
    (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ) : Prop :=
  1 ≤ u.length ∧ Q.IsZeroOneValued ∧
    ∃ (c : Fin (u.length - 1)) (i_lo i_hi : Fin (distinctLetterCount u)),
      i_lo < i_hi ∧ (∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) ∧ (∀ j, j ≠ c → ∑ i, Q i j = 1) ∧
      ∃ rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u),
        (∀ j, j ≠ c → Q (rowOf j) j = 1) ∧ IsSeqIso u (expandTwoRowColumn c i_lo i_hi rowOf)

/-- Definitional unfolding of `IsUMinusPattern`. -/
theorem isUMinusPattern_def {β : Type*} (u : List β)
    (Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ) :
    IsUMinusPattern u Q = (1 ≤ u.length ∧ Q.IsZeroOneValued ∧
      ∃ (c : Fin (u.length - 1)) (i_lo i_hi : Fin (distinctLetterCount u)),
        i_lo < i_hi ∧ (∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) ∧ (∀ j, j ≠ c → ∑ i, Q i j = 1) ∧
        ∃ rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u),
          (∀ j, j ≠ c → Q (rowOf j) j = 1) ∧
          IsSeqIso u (expandTwoRowColumn c i_lo i_hi rowOf)) := by rfl

/-- Unfolding equivalence for `IsUMinusPattern`. -/
theorem isUMinusPattern_iff {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} :
    IsUMinusPattern u Q ↔ 1 ≤ u.length ∧ Q.IsZeroOneValued ∧
      ∃ (c : Fin (u.length - 1)) (i_lo i_hi : Fin (distinctLetterCount u)),
        i_lo < i_hi ∧ (∀ i, Q i c = 1 ↔ i = i_lo ∨ i = i_hi) ∧ (∀ j, j ≠ c → ∑ i, Q i j = 1) ∧
        ∃ rowOf : Fin (u.length - 1) → Fin (distinctLetterCount u),
          (∀ j, j ≠ c → Q (rowOf j) j = 1) ∧
          IsSeqIso u (expandTwoRowColumn c i_lo i_hi rowOf) := by rfl

theorem IsUPlusPattern.one_le_length {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    1 ≤ u.length := (isUPlusPattern_iff.mp hQ).1

theorem IsUMinusPattern.one_le_length {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    1 ≤ u.length := (isUMinusPattern_iff.mp hQ).1

theorem IsUPlusPattern.two_le_length {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    2 ≤ u.length := by obtain ⟨_, _, c, _⟩ := isUPlusPattern_iff.mp hQ; have := c.isLt; omega

theorem IsUMinusPattern.two_le_length {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    2 ≤ u.length := by obtain ⟨_, _, c, _⟩ := isUMinusPattern_iff.mp hQ; have := c.isLt; omega

theorem IsUPlusPattern.two_le_distinctLetterCount {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    2 ≤ distinctLetterCount u := by
  obtain ⟨_, _, _, i_lo, i_hi, hlt, _⟩ := isUPlusPattern_iff.mp hQ
  have : i_lo.val < i_hi.val := hlt; have := i_hi.isLt; omega

theorem IsUMinusPattern.two_le_distinctLetterCount {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    2 ≤ distinctLetterCount u := by
  obtain ⟨_, _, _, i_lo, i_hi, hlt, _⟩ := isUMinusPattern_iff.mp hQ
  have : i_lo.val < i_hi.val := hlt; have := i_hi.isLt; omega

theorem IsUPlusPattern.isZeroOneValued {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    Q.IsZeroOneValued := (isUPlusPattern_iff.mp hQ).2.1

theorem IsUMinusPattern.isZeroOneValued {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    Q.IsZeroOneValued := (isUMinusPattern_iff.mp hQ).2.1

/-- Every `u⁺`-pattern has a unique column with column sum `2`. -/
theorem IsUPlusPattern.existsUnique_splitCol {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    ∃! c : Fin (u.length - 1), ∑ i, Q i c = 2 := by
  obtain ⟨_, h01, c, _, _, hlt, hcol, hother, _⟩ := isUPlusPattern_iff.mp hQ
  exact ⟨c, sum_eq_two_of_eq_two_rows (fun i ↦ h01 i c) hlt hcol,
    fun j hj ↦ by by_contra hne; have := hother j hne; omega⟩

/-- Every `u⁻`-pattern has a unique column with column sum `2`. -/
theorem IsUMinusPattern.existsUnique_splitCol {β : Type*} {u : List β}
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    ∃! c : Fin (u.length - 1), ∑ i, Q i c = 2 := by
  obtain ⟨_, h01, c, _, _, hlt, hcol, hother, _⟩ := isUMinusPattern_iff.mp hQ
  exact ⟨c, sum_eq_two_of_eq_two_rows (fun i ↦ h01 i c) hlt hcol,
    fun j hj ↦ by by_contra hne; have := hother j hne; omega⟩

end PatternDefinitions

/-! ### 3. Sequence-to-Matrix Bridge (`seqToZeroOneMatrix`) -/

section SeqToMatrix

/-- Canonical `n × N` `{0, 1}`-matrix representing `s : List (Fin n)`: column `j < s.length`
contains a single `1` in row `s[j]`, and columns `j ≥ s.length` are zero. -/
def seqToZeroOneMatrix (n N : ℕ) (s : List (Fin n)) : Matrix (Fin n) (Fin N) ℕ :=
  Matrix.of fun i j ↦ if h : j.val < s.length then if s[j.val] = i then 1 else 0 else 0

/-- Definitional unfolding of `seqToZeroOneMatrix`. -/
theorem seqToZeroOneMatrix_def (n N : ℕ) (s : List (Fin n)) : seqToZeroOneMatrix n N s =
    Matrix.of fun i j ↦ if h : j.val < s.length then if s[j.val] = i then 1 else 0 else 0 := by rfl

@[simp, grind =]
theorem seqToZeroOneMatrix_apply (n N : ℕ) (s : List (Fin n)) (i : Fin n) (j : Fin N) :
    seqToZeroOneMatrix n N s i j =
      if h : j.val < s.length then if s[j.val] = i then 1 else 0 else 0 := by rfl

/-- Entry characterization of `seqToZeroOneMatrix n N s i j = 1`. -/
theorem seqToZeroOneMatrix_eq_one_iff (n N : ℕ) (s : List (Fin n)) (i : Fin n) (j : Fin N) :
    seqToZeroOneMatrix n N s i j = 1 ↔ ∃ h : j.val < s.length, s[j.val] = i := by
  rw [seqToZeroOneMatrix_apply]; by_cases hj : j.val < s.length <;> simp [hj]

/-- `seqToZeroOneMatrix n N s` is `{0, 1}`-valued. -/
theorem isZeroOneValued_seqToZeroOneMatrix (n N : ℕ) (s : List (Fin n)) :
    (seqToZeroOneMatrix n N s).IsZeroOneValued := fun i j ↦ by
  rw [seqToZeroOneMatrix_apply]; split_ifs <;> simp

theorem sum_col_seqToZeroOneMatrix_eq_one_of_lt {n N : ℕ} (s : List (Fin n)) {j : Fin N}
    (hj : j.val < s.length) : ∑ i : Fin n, seqToZeroOneMatrix n N s i j = 1 := by
  simp [seqToZeroOneMatrix_apply, hj]

theorem sum_col_seqToZeroOneMatrix_eq_zero_of_ge {n N : ℕ} (s : List (Fin n)) {j : Fin N}
    (hj : s.length ≤ j.val) : ∑ i : Fin n, seqToZeroOneMatrix n N s i j = 0 := by
  simp [seqToZeroOneMatrix_apply, Nat.not_lt.mpr hj]

/-- Every column of `seqToZeroOneMatrix n N s` has sum at most `1`. -/
theorem sum_col_seqToZeroOneMatrix_le_one (n N : ℕ) (s : List (Fin n)) (j : Fin N) :
    ∑ i : Fin n, seqToZeroOneMatrix n N s i j ≤ 1 := by
  by_cases hj : j.val < s.length
  · rw [sum_col_seqToZeroOneMatrix_eq_one_of_lt s hj]
  · rw [sum_col_seqToZeroOneMatrix_eq_zero_of_ge s (Nat.le_of_not_lt hj)]; omega

/-- Lift a sequence isomorphism `IsSeqIso u w` (`w : List (Fin n)`) into an order-preserving row
embedding `ρ : Fin (distinctLetterCount u) ↪o Fin n` and a normalized word `List.ofFn f`. -/
theorem exists_orderEmb_seqIso_ofFn {β : Type*} {n : ℕ} {u : List β} {w : List (Fin n)}
    (hiso : IsSeqIso u w) :
    ∃ (ρ : Fin (distinctLetterCount u) ↪o Fin n)
      (f : Fin u.length → Fin (distinctLetterCount u)),
      (∀ k : Fin u.length, ρ (f k) = w[k]'(hiso.length_eq ▸ k.isLt)) ∧
      IsSeqIso u (List.ofFn f) := by
  classical
  have hScard : w.toFinset.card = distinctLetterCount u := by
    rw [← distinctLetterCount_eq_toFinset_card, ← hiso.distinctLetterCount_eq]
  let iso : Fin (distinctLetterCount u) ≃o w.toFinset := w.toFinset.orderIsoOfFin hScard
  let f : Fin u.length → Fin (distinctLetterCount u) := fun k ↦
    iso.symm ⟨w[k]'(hiso.length_eq ▸ k.isLt), List.mem_toFinset.mpr (List.getElem_mem _)⟩
  have hρf : ∀ k : Fin u.length,
      (w.toFinset.orderEmbOfFin hScard) (f k) = w[k]'(hiso.length_eq ▸ k.isLt) := fun k ↦ by
    rw [← Finset.coe_orderIsoOfFin_apply w.toFinset hScard]
    exact congrArg Subtype.val (iso.apply_symm_apply _)
  refine ⟨w.toFinset.orderEmbOfFin hScard, f, hρf, ⟨by simp, fun i j ↦ ?_⟩⟩
  have hi : (w.toFinset.orderEmbOfFin hScard) (f i) = w[i.cast hiso.length_eq] := by
    simpa [Fin.getElem_fin] using hρf i
  have hj : (w.toFinset.orderEmbOfFin hScard) (f j) = w[j.cast hiso.length_eq] := by
    simpa [Fin.getElem_fin] using hρf j
  refine (hiso.2 i j).trans ?_
  rw [← hi, ← hj, (w.toFinset.orderEmbOfFin hScard).injective.eq_iff]
  simp [Fin.getElem_fin, List.getElem_ofFn]

/-- If `seqToZeroOneMatrix n N s` contains a `u`-pattern, then `s` contains a copy of `u`. -/
theorem containsSeqCopy_of_matrixContains_uPattern {β : Type*} {n N : ℕ} {s : List (Fin n)}
    {u : List β} {P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ}
    (hP : IsUPattern u P) (hcont : MatrixContainsZeroOne (seqToZeroOneMatrix n N s) P) :
    ContainsSeqCopy s u := by
  obtain ⟨ρ, κ, hmap⟩ := matrixContainsZeroOne_iff.mp hcont
  obtain ⟨_, _, f, hf, hiso⟩ := isUPattern_iff.mp hP
  have h1 : ∀ j, ∃ h : (κ j).val < s.length, s[(κ j).val] = ρ (f j) := fun j ↦
    (seqToZeroOneMatrix_eq_one_iff n N s (ρ (f j)) (κ j)).mp (hmap (f j) j (hf j))
  rw [containsSeqCopy_iff_exists_orderEmbedding]
  let e₀ : Fin u.length → Fin s.length := fun j ↦ ⟨(κ j).val, (h1 j).1⟩
  let e : Fin u.length ↪o Fin s.length :=
    OrderEmbedding.ofStrictMono e₀ fun _ _ hab ↦ κ.strictMono hab
  have he_val : ∀ j, (e j).val = (κ j).val := fun _ ↦ rfl
  refine ⟨e, fun i j ↦ ?_⟩
  have hsi : s[e i] = ρ (f i) := by simp only [Fin.getElem_fin, he_val]; exact (h1 i).2
  have hsj : s[e j] = ρ (f j) := by simp only [Fin.getElem_fin, he_val]; exact (h1 j).2
  refine (hiso.2 i j).trans ?_; simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_ofFn]
  rw [← ρ.injective.eq_iff, ← hsi, ← hsj]; rfl

/-- A sequence `s : List (Fin n)` of length at most `N` contains a copy of `u` if and only if
`seqToZeroOneMatrix n N s` contains some `u`-pattern as a `0-1` submatrix. -/
theorem containsSeqCopy_iff_matrixContains_uPattern {β : Type*} {n N : ℕ} {s : List (Fin n)}
    (hs : s.length ≤ N) (u : List β) : ContainsSeqCopy s u ↔
      ∃ P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ,
        IsUPattern u P ∧ MatrixContainsZeroOne (seqToZeroOneMatrix n N s) P := by
  refine ⟨fun hcont ↦ ?_, fun ⟨P, hP, hmat⟩ ↦ containsSeqCopy_of_matrixContains_uPattern hP hmat⟩
  obtain ⟨e, he⟩ := containsSeqCopy_iff_exists_orderEmbedding.mp hcont
  let w : List (Fin n) := List.ofFn fun j : Fin u.length ↦ s[e j]
  obtain ⟨ρ, f, hρf, hf_iso⟩ := exists_orderEmb_seqIso_ofFn
    (⟨by simp [w], fun i j ↦ by simpa [w] using he i j⟩ : IsSeqIso u w)
  let P : Matrix (Fin (distinctLetterCount u)) (Fin u.length) ℕ :=
    Matrix.of fun i j ↦ if f j = i then 1 else 0
  refine ⟨P, isUPattern_iff.mpr
    ⟨fun i j ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> simp,
     fun j ↦ by simp [P], f, fun j ↦ by simp [P], hf_iso⟩,
    matrixContainsZeroOne_iff.mpr ⟨ρ, e.trans (finCastLEOrderEmb hs), fun i j hij ↦ ?_⟩⟩
  simp only [P, Matrix.of_apply] at hij; have hfi : f j = i := by by_contra hne; simp [hne] at hij
  subst hfi; rw [seqToZeroOneMatrix_eq_one_iff]; exact ⟨(e j).isLt, by simpa [w] using (hρf j).symm⟩

private lemma not_matrixContains_twoRow_seqToZeroOneMatrix {r k n N : ℕ} {s : List (Fin n)}
    {Q : Matrix (Fin r) (Fin k) ℕ} {c : Fin k} {i₁ i₂ : Fin r} (hlt : i₁ < i₂)
    (h1 : Q i₁ c = 1) (h2 : Q i₂ c = 1) :
    ¬ MatrixContainsZeroOne (seqToZeroOneMatrix n N s) Q := by
  intro hcont; obtain ⟨ρ, κ, hmap⟩ := matrixContainsZeroOne_iff.mp hcont
  have ha := (seqToZeroOneMatrix_eq_one_iff n N s (ρ i₁) (κ c)).mp (hmap i₁ c h1)
  have hb := (seqToZeroOneMatrix_eq_one_iff n N s (ρ i₂) (κ c)).mp (hmap i₂ c h2)
  exact hlt.ne (ρ.injective (ha.2.symm.trans hb.2))

/-- No sequence indicator matrix contains a `u⁺`-pattern. -/
theorem not_matrixContains_uPlusPattern_seqToZeroOneMatrix {β : Type*} {n N : ℕ}
    (s : List (Fin n)) (u : List β)
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUPlusPattern u Q) :
    ¬ MatrixContainsZeroOne (seqToZeroOneMatrix n N s) Q := by
  obtain ⟨_, _, c, i_lo, i_hi, hlt, hcol, _⟩ := isUPlusPattern_iff.mp hQ
  exact not_matrixContains_twoRow_seqToZeroOneMatrix hlt
    ((hcol i_lo).mpr (Or.inl rfl)) ((hcol i_hi).mpr (Or.inr rfl))

/-- No sequence indicator matrix contains a `u⁻`-pattern. -/
theorem not_matrixContains_uMinusPattern_seqToZeroOneMatrix {β : Type*} {n N : ℕ}
    (s : List (Fin n)) (u : List β)
    {Q : Matrix (Fin (distinctLetterCount u)) (Fin (u.length - 1)) ℕ} (hQ : IsUMinusPattern u Q) :
    ¬ MatrixContainsZeroOne (seqToZeroOneMatrix n N s) Q := by
  obtain ⟨_, _, c, i_lo, i_hi, hlt, hcol, _⟩ := isUMinusPattern_iff.mp hQ
  exact not_matrixContains_twoRow_seqToZeroOneMatrix hlt
    ((hcol i_lo).mpr (Or.inl rfl)) ((hcol i_hi).mpr (Or.inr rfl))

end SeqToMatrix

section Witnesses

/-- Non-vacuity witness: the alternating word `[0, 1, 0]` admits explicit `u`-, `u⁺`-, and
`u⁻`-pattern matrices. -/
theorem exists_u_uPlus_uMinus_pattern_aba :
    (∃ P : Matrix (Fin (distinctLetterCount ([0, 1, 0] : List ℕ)))
        (Fin ([0, 1, 0] : List ℕ).length) ℕ, IsUPattern ([0, 1, 0] : List ℕ) P) ∧
      (∃ Qp : Matrix (Fin (distinctLetterCount ([0, 1, 0] : List ℕ)))
          (Fin (([0, 1, 0] : List ℕ).length - 1)) ℕ,
        IsUPlusPattern ([0, 1, 0] : List ℕ) Qp) ∧
      (∃ Qm : Matrix (Fin (distinctLetterCount ([0, 1, 0] : List ℕ)))
          (Fin (([0, 1, 0] : List ℕ).length - 1)) ℕ,
        IsUMinusPattern ([0, 1, 0] : List ℕ) Qm) := by
  have hdlc : distinctLetterCount ([0, 1, 0] : List ℕ) = 2 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  let eR : Fin (distinctLetterCount ([0, 1, 0] : List ℕ)) ≃o Fin 2 := Fin.castOrderIso hdlc
  have heR : ∀ i : Fin 2, (eR.symm i).val = i.val := fun i ↦ by simp [eR]
  let c₀ : Fin (([0, 1, 0] : List ℕ).length - 1) := ⟨0, by decide⟩
  let mkQ : ℕ → Matrix (Fin (distinctLetterCount ([0, 1, 0] : List ℕ)))
      (Fin (([0, 1, 0] : List ℕ).length - 1)) ℕ := fun b ↦
    Matrix.of fun i j ↦ if (eR i).val = b ∨ j.val = 0 then 1 else 0
  have hQ_props : ∀ b (hb : b < 2), (mkQ b).IsZeroOneValued ∧
      (∀ i, mkQ b i c₀ = 1 ↔ i = eR.symm 0 ∨ i = eR.symm 1) ∧
      (∀ j ≠ c₀, ∑ i, mkQ b i j = 1) ∧
      (∀ j ≠ c₀, mkQ b (eR.symm ⟨b, hb⟩) j = 1) := fun b hb ↦ by
    refine ⟨fun i j ↦ by simp only [mkQ, Matrix.of_apply]; split_ifs <;> simp, fun i ↦ ?_,
      fun j hj ↦ ?_, fun j hj ↦ by simp [mkQ, heR]⟩
    · rcases (show (eR i).val = 0 ∨ (eR i).val = 1 by omega) with h0 | h1
      · have : i = eR.symm 0 := eR.injective (by ext; simp [h0]); subst this; simp [mkQ, c₀, heR]
      · have : i = eR.symm 1 := eR.injective (by ext; simp [h1]); subst this; simp [mkQ, c₀, heR]
    · rw [← Fintype.sum_equiv eR.symm.toEquiv (fun i ↦ mkQ b (eR.symm i) j) (fun i ↦ mkQ b i j)
        (fun _ ↦ rfl)]
      fin_cases j
      · exact absurd rfl hj
      · rw [Fin.sum_univ_two]
        simp only [mkQ, Matrix.of_apply, OrderIso.apply_symm_apply, Fin.val_zero, Fin.val_one,
          one_ne_zero, or_false]
        split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · let P : Matrix (Fin (distinctLetterCount ([0, 1, 0] : List ℕ))) (Fin 3) ℕ :=
      Matrix.of fun i j ↦ if (eR i).val = ([0, 1, 0] : List ℕ)[j.val] then 1 else 0
    refine ⟨P, isUPattern_iff.mpr
      ⟨fun i j ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> simp, fun j ↦ ?_,
       ⟨fun j ↦ eR.symm ⟨([0, 1, 0] : List ℕ)[j.val], by fin_cases j <;> decide⟩,
        fun j ↦ by fin_cases j <;> simp [P, Matrix.of_apply, heR], ⟨by simp, fun i j ↦ ?_⟩⟩⟩⟩
    · rw [← Fintype.sum_equiv eR.symm.toEquiv (fun i ↦ P (eR.symm i) j) (fun i ↦ P i j)
        (fun _ ↦ rfl), Fin.sum_univ_two]; fin_cases j <;> simp [P, Matrix.of_apply, heR]
    · fin_cases i <;> fin_cases j <;> simp [eR.symm.injective.eq_iff]
  · obtain ⟨h01, hcol, hother, hrow⟩ := hQ_props 1 (by decide)
    refine ⟨mkQ 1, isUPlusPattern_iff.mpr ⟨by decide, h01, c₀, eR.symm 0, eR.symm 1, by simp,
      hcol, hother, fun _ ↦ eR.symm 1, hrow, ?_⟩⟩
    rw [show expandTwoRowColumn c₀ (eR.symm 1) (eR.symm 0) (fun _ ↦ eR.symm 1) =
      ([0, 1, 0] : List ℕ).map fun x ↦ if x = 0 then eR.symm 1 else eR.symm 0 by
      simp [expandTwoRowColumn, c₀]]
    exact isSeqIso_of_injOn fun x _ y _ hxy ↦ by split_ifs at hxy with hx hy hy <;> simp_all
  · obtain ⟨h01, hcol, hother, hrow⟩ := hQ_props 0 (by decide)
    refine ⟨mkQ 0, isUMinusPattern_iff.mpr ⟨by decide, h01, c₀, eR.symm 0, eR.symm 1, by simp,
      hcol, hother, fun _ ↦ eR.symm 0, hrow, ?_⟩⟩
    rw [show expandTwoRowColumn c₀ (eR.symm 0) (eR.symm 1) (fun _ ↦ eR.symm 0) =
      ([0, 1, 0] : List ℕ).map fun x ↦ if x = 0 then eR.symm 0 else eR.symm 1 by
      simp [expandTwoRowColumn, c₀]]
    exact isSeqIso_of_injOn fun x _ y _ hxy ↦ by split_ifs at hxy with hx hy hy <;> simp_all

end Witnesses

end Combinatorics.SequenceSaturation
