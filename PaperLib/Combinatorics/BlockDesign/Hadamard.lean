module

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Hadamard Matrices, the Hadamard Conjecture, and Symmetric Hadamard `2`-Designs

Integer Hadamard matrices on `Matrix.IsHadamard`, the open Hadamard conjecture
(`Matrix.HadamardConjectureAt` and `Matrix.HadamardConjecture`), divisibility obstructions (`n = 1`,
`n = 2`, or `4 ∣ n`), Sylvester Kronecker doubling and infinite `2^k` families, row/column
normalization, Ryser's block-intersection identity for `Finset.IsSymmetricBIBD`, and the equivalence
between `Matrix.HadamardConjectureAt m` (`2 ≤ m`) and the existence of a symmetric
`(4m - 1, 2m - 1, m - 1)`-BIBD.

## Main declarations

- **Ryser block-intersection identities (`Finset`)**:
  - `Finset.IsSymmetricBIBD.card_inter_eq`, `Finset.IsSymmetricBIBD.card_symmDiff_eq`,
    `Finset.IsSymmetricBIBD.card_filter_mem_eq`: uniform block intersection `#(β₁ ∩ β₂) = l`,
    symmetric difference `#(symmDiff β₁ β₂) = 2 * (k - l)`, and point degree
    `#(B.filter (p ∈ ·)) = k` for symmetric `(v, k, l)`-BIBDs.
- **Hadamard conjecture & order obstructions (`Matrix`)**:
  - `Matrix.HadamardConjectureAt`, `Matrix.hadamardConjectureAt_def`,
    `Matrix.hadamardConjectureAt_iff`, `Matrix.HadamardConjecture`, `Matrix.hadamardConjecture_def`,
    `Matrix.hadamardConjecture_iff`, `Matrix.hadamardConjecture_iff_forall_at`: canonical open
    conjecture predicates and finite-carrier equivalences.
  - `Matrix.IsHadamard.card_eq_one_or_two_or_four_dvd`, `Matrix.eq_one_or_eq_two_or_four_dvd`,
    `Matrix.not_exists_isHadamard_of_two_lt_of_not_four_dvd`,
    `Matrix.not_exists_isHadamard_fin_three`, `Matrix.not_isHadamard_zero`: necessary order
    divisibility and `n = 3` / zero-matrix sharpness counterexamples.
- **Explicit constructions, Sylvester doubling & unconditional `2^k` cases (`Matrix`)**:
  - `Matrix.hadamardOne`, `Matrix.hadamardTwo`, `Matrix.sylvesterDouble`,
    `Matrix.IsHadamard.sylvesterDouble`, `Matrix.hadamardFour`, `Matrix.hadamardEight`,
    `Matrix.hadamardPowTwo`, `Matrix.isHadamard_hadamardPowTwo`: explicit integer Hadamard matrices
    of orders `1, 2, 4, 8` and `2^k`.
  - `Matrix.hadamardConjectureAt_zero`, `Matrix.hadamardConjectureAt_one`,
    `Matrix.hadamardConjectureAt_two`, `Matrix.hadamardConjectureAt_pow_two`,
    `Matrix.HadamardConjecture.exists_isHadamard_iff`: unconditional proofs for `m ∈ {0, 1, 2}` and
    `m = 2^k`, plus the conditional characterization of all positive integer Hadamard orders.
- **Normalized Hadamard matrices & symmetric Hadamard `2`-designs (`Matrix`)**:
  - `Matrix.IsNormalizedHadamard`, `Matrix.normalizeHadamard`,
    `Matrix.IsHadamard.isNormalizedHadamard_normalizeHadamard`,
    `Matrix.exists_isHadamard_iff_exists_isNormalizedHadamard`: bordering normalization.
  - `Matrix.hadamardCoreBlock`, `Matrix.hadamardDesignFinset`,
    `Matrix.hadamardMatrixOfBlockFamily`,
    `Matrix.IsNormalizedHadamard.isSymmetricBIBD_hadamardDesignFinset`,
    `Matrix.exists_isNormalizedHadamard_of_isSymmetricBIBD`,
    `Matrix.hadamardConjectureAt_iff_exists_isSymmetricBIBD`,
    `Matrix.hadamardConjecture_iff_forall_exists_isSymmetricBIBD`,
    `Matrix.isSymmetricBIBD_hadamardEight`, `Matrix.not_exists_isSymmetricBIBD_fin_three`:
    equivalence between Hadamard matrices of order `4m` (`2 ≤ m`) and symmetric
    `(4m - 1, 2m - 1, m - 1)`-BIBDs, Fano `(7, 3, 1)` witness from `hadamardEight`, and `m = 1`
    boundary sharpness.
-/

@[expose] public section

namespace Finset

section SymmetricBIBDIntersections

variable {V : Type*} [Fintype V]

/-- **Ryser's block-intersection theorem for `Finset.IsSymmetricBIBD`**: in any symmetric
`(v, k, l)`-BIBD `B` with `k < v`, any two distinct blocks `β₁, β₂ ∈ B` intersect in `l` points. -/
theorem IsSymmetricBIBD.card_inter_eq [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hkv : k < v) {β₁ β₂ : Finset V}
    (hβ₁ : β₁ ∈ B) (hβ₂ : β₂ ∈ B) (hne : β₁ ≠ β₂) :
    #(β₁ ∩ β₂) = l := by
  have hv2 : 2 ≤ v := hB.card_blocks ▸ one_lt_card.mpr ⟨β₁, hβ₁, β₂, hβ₂, hne⟩
  have := hB.isBIBD.configurationIsBlockDesign
  have hcard : Nat.card V = Nat.card B := by
    rw [Nat.card_eq_fintype_card, hB.isBIBD.card_ground, Nat.card_eq_fintype_card,
      Fintype.card_coe, hB.card_blocks]
  have hV : 2 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card, hB.isBIBD.card_ground]
  have hk : k < Nat.card V := by rwa [Nat.card_eq_fintype_card, hB.isBIBD.card_ground]
  have hne_sub : (⟨β₁, hβ₁⟩ : B) ≠ ⟨β₂, hβ₂⟩ := Subtype.coe_ne_coe.mp hne
  rw [← blockInterCount_blockSubtype_eq_card_inter B ⟨β₁, hβ₁⟩ ⟨β₂, hβ₂⟩]
  exact Configuration.IsBlockDesign.blockInterCount_eq_of_card_eq (k := k) (m := l)
    hcard hV hk hB.isBIBD.pos hne_sub

/-- In any symmetric `(v, k, l)`-BIBD `B` with `k < v`, any two distinct blocks `β₁, β₂ ∈ B` have
symmetric difference of cardinality `2 * (k - l)`. -/
theorem IsSymmetricBIBD.card_symmDiff_eq [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hkv : k < v) {β₁ β₂ : Finset V}
    (hβ₁ : β₁ ∈ B) (hβ₂ : β₂ ∈ B) (hne : β₁ ≠ β₂) :
    #(symmDiff β₁ β₂) = 2 * (k - l) := by
  have h1 := card_sdiff_add_card_inter β₁ β₂
  have h2 := card_sdiff_add_card_inter β₂ β₁
  have h3 : #(symmDiff β₁ β₂) = #(β₁ \ β₂) + #(β₂ \ β₁) := by
    rw [symmDiff_def, card_union_of_disjoint (disjoint_left.mpr fun _ hx₁ hx₂ ↦
      (mem_sdiff.mp hx₁).2 (mem_sdiff.mp hx₂).1)]
  rw [hB.isBIBD.card_block hβ₁, hB.card_inter_eq hkv hβ₁ hβ₂ hne] at h1
  rw [hB.isBIBD.card_block hβ₂, inter_comm, hB.card_inter_eq hkv hβ₁ hβ₂ hne] at h2
  omega

/-- In any symmetric `(v, k, l)`-BIBD `B` with `2 ≤ v`, every point `p : V` lies in `k` blocks of
`B`. -/
theorem IsSymmetricBIBD.card_filter_mem_eq [DecidableEq V] {v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSymmetricBIBD v k l) (hv : 2 ≤ v) (p : V) :
    #(B.filter (p ∈ ·)) = k := by
  have hsym := hB.configurationIsSymmetricConfig hv
  rw [← lineCount_blockSubtype_eq_card_filter]
  exact hsym.lineCount_eq p

end SymmetricBIBDIntersections

end Finset

namespace Matrix

open scoped Finset Kronecker Matrix

/-! ### 1. The Open Hadamard Conjecture and Order Obstructions -/

section ConjectureAndOrders

/-- **Hadamard conjecture at parameter `m`**: if `0 < m`, there exists an integer Hadamard matrix
of order `4 * m`. -/
def HadamardConjectureAt (m : ℕ) : Prop :=
  0 < m → ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard

/-- Definitional equality for `Matrix.HadamardConjectureAt`. -/
theorem hadamardConjectureAt_def (m : ℕ) :
    HadamardConjectureAt m =
      (0 < m → ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard) := rfl

/-- Equivalence unfolding of `Matrix.HadamardConjectureAt`. -/
@[simp, grind =]
theorem hadamardConjectureAt_iff {m : ℕ} :
    HadamardConjectureAt m ↔
      (0 < m → ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard) := Iff.rfl

/-- **Hadamard's conjecture** (Paley 1933 / Hadamard 1893): for every positive integer `m > 0`,
there exists an integer Hadamard matrix of order `4 * m`. -/
def HadamardConjecture : Prop :=
  ∀ m : ℕ, 0 < m → ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard

/-- Definitional equality for `Matrix.HadamardConjecture`. -/
theorem hadamardConjecture_def :
    HadamardConjecture =
      ∀ m : ℕ, 0 < m → ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard := rfl

/-- Equivalence unfolding of `Matrix.HadamardConjecture`. -/
@[simp, grind =]
theorem hadamardConjecture_iff :
    HadamardConjecture ↔
      ∀ m : ℕ, 0 < m → ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard := Iff.rfl

/-- `Matrix.HadamardConjecture` holds iff `Matrix.HadamardConjectureAt m` holds for every `m`. -/
theorem hadamardConjecture_iff_forall_at :
    HadamardConjecture ↔ ∀ m : ℕ, HadamardConjectureAt m := Iff.rfl

/-- Vacuous base case `m = 0` of `Matrix.HadamardConjectureAt`. -/
theorem hadamardConjectureAt_zero : HadamardConjectureAt 0 :=
  fun h ↦ absurd h (Nat.lt_irrefl 0)

/-- Existence of an integer Hadamard matrix on a finite index type `ι` of cardinality `n` is
equivalent to existence on `Fin n`. -/
theorem exists_isHadamard_fintype_iff_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) :
    (∃ H : Matrix ι ι ℤ, H.IsHadamard) ↔ ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := by
  let e : ι ≃ Fin n := Fintype.equivOfCardEq (by simp [hcard])
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨reindex e e H, hH.reindex e e⟩,
    fun ⟨H, hH⟩ ↦ ⟨reindex e.symm e.symm H, hH.reindex e.symm e.symm⟩⟩

/-- Universe-polymorphic characterization of `Matrix.HadamardConjectureAt m` across all finite
types of cardinality `4 * m`. -/
theorem hadamardConjectureAt_iff_forall_fintype.{u} {m : ℕ} :
    HadamardConjectureAt m ↔
      (0 < m → ∀ (ι : Type u) [Fintype ι] [DecidableEq ι],
        Fintype.card ι = 4 * m → ∃ H : Matrix ι ι ℤ, H.IsHadamard) := by
  rw [hadamardConjectureAt_iff]
  refine imp_congr_right fun _ ↦ ⟨fun h ι _ _ hcard ↦
    (exists_isHadamard_fintype_iff_fin hcard).mpr h, fun h ↦ ?_⟩
  let e : ULift.{u} (Fin (4 * m)) ≃ Fin (4 * m) := Equiv.ulift
  obtain ⟨H, hH⟩ := h (ULift.{u} (Fin (4 * m))) (by simp)
  exact ⟨reindex e e H, hH.reindex e e⟩

/-- Every integer Hadamard matrix on a nonempty finite index type `ι` satisfies
`Fintype.card ι = 1`, `Fintype.card ι = 2`, or `4 ∣ Fintype.card ι`. -/
theorem IsHadamard.card_eq_one_or_two_or_four_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hpos : 0 < Fintype.card ι) {H : Matrix ι ι ℤ} (hH : H.IsHadamard) :
    Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ 4 ∣ Fintype.card ι := by
  by_cases h2 : 2 < Fintype.card ι
  · exact Or.inr (Or.inr (hH.four_dvd_card h2))
  · omega

/-- Every integer Hadamard matrix of positive order `n` has `n = 1`, `n = 2`, or `4 ∣ n`. -/
theorem eq_one_or_eq_two_or_four_dvd {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) : n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  simpa using hH.card_eq_one_or_two_or_four_dvd (by simpa using hn)

/-- Divisibility obstruction: when `2 < n` and `¬ 4 ∣ n`, no `n × n` integer Hadamard matrix
exists. -/
theorem not_exists_isHadamard_of_two_lt_of_not_four_dvd {n : ℕ} (hn : 2 < n) (hdvd : ¬ 4 ∣ n) :
    ¬ ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard := by
  rintro ⟨H, hH⟩
  rcases eq_one_or_eq_two_or_four_dvd (by omega) hH with rfl | rfl | h4 <;> omega

/-- Sharpness counterexample at `n = 3`: no `3 × 3` integer Hadamard matrix exists. -/
theorem not_exists_isHadamard_fin_three :
    ¬ ∃ H : Matrix (Fin 3) (Fin 3) ℤ, H.IsHadamard :=
  not_exists_isHadamard_of_two_lt_of_not_four_dvd (by decide) (by decide)

private lemma isHadamard_entry_pm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard)
    (i j : Fin n) : H i j = 1 ∨ H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

private lemma isHadamard_entry_mul_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) (i j : Fin n) : H i j * H i j = 1 := by
  rcases isHadamard_entry_pm hH i j with h | h <;> simp [h]

private lemma isHadamard_row_dot_eq_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) : ∑ j : Fin n, H i₁ j * H i₂ j = 0 := by
  simpa [Matrix.mul_apply, hne] using congrFun (congrFun hH.mul_conjTranspose i₁) i₂

private lemma isRegular_natCast_int {n : ℕ} (hn : 0 < n) : IsRegular (n : ℤ) :=
  isRegular_iff_ne_zero.mpr (by omega)

/-- Non-tautology witness: for `0 < n`, the zero matrix `0 : Matrix (Fin n) (Fin n) ℤ` is not
Hadamard. -/
theorem not_isHadamard_zero {n : ℕ} (hn : 0 < n) :
    ¬ (0 : Matrix (Fin n) (Fin n) ℤ).IsHadamard := fun h ↦ by
  rcases isHadamard_entry_pm h ⟨0, hn⟩ ⟨0, hn⟩ with h0 | h0 <;> simp at h0

end ConjectureAndOrders

/-! ### 2. Explicit Hadamard Matrices, Sylvester Doubling, and Unconditional `2^k` Cases -/

section ExplicitAndSylvester

/-- The `1 × 1` integer Hadamard matrix `(1)`. -/
def hadamardOne : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `Matrix.hadamardOne`. -/
theorem hadamardOne_def : hadamardOne = Matrix.of fun _ _ ↦ (1 : ℤ) := rfl

/-- Entry evaluation for `Matrix.hadamardOne`. -/
@[simp, grind =]
theorem hadamardOne_apply (i j : Fin 1) : hadamardOne i j = 1 := rfl

/-- `Matrix.hadamardOne` is an integer Hadamard matrix of order `1`. -/
theorem isHadamard_hadamardOne : hadamardOne.IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose (fun _ _ ↦ one_mem (unitary ℤ)) ?_
    (by simpa using isRegular_natCast_int Nat.one_pos)
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- The `2 × 2` Sylvester seed Hadamard matrix with entries `1` except `-1` at `(1, 1)`. -/
def hadamardTwo : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 1 then -1 else 1

/-- Definitional unfolding of `Matrix.hadamardTwo`. -/
theorem hadamardTwo_def :
    hadamardTwo = Matrix.of fun (i j : Fin 2) ↦ if i.val = 1 ∧ j.val = 1 then (-1 : ℤ) else 1 := rfl

/-- Entry evaluation for `Matrix.hadamardTwo`. -/
@[simp, grind =]
theorem hadamardTwo_apply (i j : Fin 2) :
    hadamardTwo i j = if i.val = 1 ∧ j.val = 1 then -1 else 1 := rfl

/-- `Matrix.hadamardTwo` is an integer Hadamard matrix of order `2`. -/
theorem isHadamard_hadamardTwo : hadamardTwo.IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_
    (by simpa using isRegular_natCast_int Nat.two_pos)
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one, hadamardTwo_apply]; split_ifs <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Sylvester Kronecker doubling `hadamardTwo ⊗ₖ H` reindexed along `finProdFinEquiv`. -/
def sylvesterDouble {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ :=
  reindex finProdFinEquiv finProdFinEquiv (hadamardTwo ⊗ₖ H)

/-- Definitional unfolding of `Matrix.sylvesterDouble`. -/
theorem sylvesterDouble_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    sylvesterDouble H = reindex finProdFinEquiv finProdFinEquiv (hadamardTwo ⊗ₖ H) := rfl

/-- Entry formula for `Matrix.sylvesterDouble`. -/
@[simp, grind =]
theorem sylvesterDouble_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin (2 * n)) :
    sylvesterDouble H i j =
      hadamardTwo (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
        H (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
  simp [sylvesterDouble, reindex_apply, submatrix_apply, kroneckerMap_apply]

/-- Sylvester doubling preserves `Matrix.IsHadamard`. -/
theorem IsHadamard.sylvesterDouble {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    (Matrix.sylvesterDouble H).IsHadamard :=
  (isHadamard_hadamardTwo.kronecker hH).reindex finProdFinEquiv finProdFinEquiv

/-- Explicit `4 × 4` integer Hadamard matrix obtained by Sylvester doubling `hadamardTwo`. -/
def hadamardFour : Matrix (Fin 4) (Fin 4) ℤ := sylvesterDouble hadamardTwo

/-- Definitional unfolding of `Matrix.hadamardFour`. -/
theorem hadamardFour_def : hadamardFour = sylvesterDouble hadamardTwo := rfl

/-- `Matrix.hadamardFour` is an integer Hadamard matrix of order `4`. -/
theorem isHadamard_hadamardFour : hadamardFour.IsHadamard :=
  isHadamard_hadamardTwo.sylvesterDouble

/-- Explicit `8 × 8` integer Hadamard matrix obtained by Sylvester doubling `hadamardFour`. -/
def hadamardEight : Matrix (Fin 8) (Fin 8) ℤ := sylvesterDouble hadamardFour

/-- Definitional unfolding of `Matrix.hadamardEight`. -/
theorem hadamardEight_def : hadamardEight = sylvesterDouble hadamardFour := rfl

/-- `Matrix.hadamardEight` is an integer Hadamard matrix of order `8`. -/
theorem isHadamard_hadamardEight : hadamardEight.IsHadamard :=
  isHadamard_hadamardFour.sylvesterDouble

/-- Inductive Sylvester family of integer Hadamard matrices of order `2 ^ k` for all `k : ℕ`. -/
def hadamardPowTwo : ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ
  | 0 => hadamardOne
  | k + 1 =>
    reindex (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1)))
      (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1)))
      (sylvesterDouble (hadamardPowTwo k))

/-- Base step `k = 0` of `Matrix.hadamardPowTwo`. -/
@[simp, grind =]
theorem hadamardPowTwo_zero : hadamardPowTwo 0 = hadamardOne := rfl

/-- Inductive step `k + 1` of `Matrix.hadamardPowTwo`. -/
theorem hadamardPowTwo_succ (k : ℕ) :
    hadamardPowTwo (k + 1) =
      reindex (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1)))
        (finCongr (by ring : 2 * 2 ^ k = 2 ^ (k + 1)))
        (sylvesterDouble (hadamardPowTwo k)) := rfl

/-- For every `k : ℕ`, `Matrix.hadamardPowTwo k` is an integer Hadamard matrix of order `2 ^ k`. -/
theorem isHadamard_hadamardPowTwo (k : ℕ) : (hadamardPowTwo k).IsHadamard := by
  induction k with
  | zero => exact isHadamard_hadamardOne
  | succ k ih => exact ih.sylvesterDouble.reindex _ _

/-- Unconditional proof of `Matrix.HadamardConjectureAt 1` (order `4`). -/
theorem hadamardConjectureAt_one : HadamardConjectureAt 1 :=
  fun _ ↦ ⟨hadamardFour, isHadamard_hadamardFour⟩

/-- Unconditional proof of `Matrix.HadamardConjectureAt 2` (order `8`). -/
theorem hadamardConjectureAt_two : HadamardConjectureAt 2 :=
  fun _ ↦ ⟨hadamardEight, isHadamard_hadamardEight⟩

/-- Unconditional proof of `Matrix.HadamardConjectureAt (2 ^ k)` (order `4 * 2 ^ k = 2 ^ (k + 2)`)
for every `k : ℕ`. -/
theorem hadamardConjectureAt_pow_two (k : ℕ) : HadamardConjectureAt (2 ^ k) := by
  intro _
  let e : Fin (2 ^ (k + 2)) ≃ Fin (4 * 2 ^ k) := finCongr (by ring)
  exact ⟨reindex e e (hadamardPowTwo (k + 2)), (isHadamard_hadamardPowTwo (k + 2)).reindex e e⟩

/-- Under `Matrix.HadamardConjecture`, a positive integer `n` is the order of an integer Hadamard
matrix if and only if `n = 1`, `n = 2`, or `4 ∣ n`. -/
theorem HadamardConjecture.exists_isHadamard_iff {n : ℕ} (hconj : HadamardConjecture)
    (hn : 0 < n) :
    (∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) ↔ n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  refine ⟨fun ⟨H, hH⟩ ↦ eq_one_or_eq_two_or_four_dvd hn hH, ?_⟩
  rintro (rfl | rfl | ⟨m, rfl⟩)
  · exact ⟨hadamardOne, isHadamard_hadamardOne⟩
  · exact ⟨hadamardTwo, isHadamard_hadamardTwo⟩
  · exact hconj m (by omega)

end ExplicitAndSylvester

/-! ### 3. Normalized Hadamard Matrices and Equivalence with `Finset.IsSymmetricBIBD` -/

section NormalizedAndSymmetricBIBD

/-- An `n × n` integer matrix `H` is *normalized Hadamard* (`Matrix.IsNormalizedHadamard`) if
`H.IsHadamard` holds and both initial row `0` and initial column `0` consist entirely of `1`s. -/
def IsNormalizedHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  H.IsHadamard ∧ (∀ i j : Fin n, i.val = 0 → H i j = 1) ∧ ∀ i j : Fin n, j.val = 0 → H i j = 1

/-- Definitional equality for `Matrix.IsNormalizedHadamard`. -/
theorem isNormalizedHadamard_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    H.IsNormalizedHadamard =
      (H.IsHadamard ∧ (∀ i j : Fin n, i.val = 0 → H i j = 1) ∧
        ∀ i j : Fin n, j.val = 0 → H i j = 1) := rfl

/-- Equivalence characterization of `Matrix.IsNormalizedHadamard`. -/
@[simp, grind =]
theorem isNormalizedHadamard_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} :
    H.IsNormalizedHadamard ↔
      H.IsHadamard ∧ (∀ i j : Fin n, i.val = 0 → H i j = 1) ∧
        ∀ i j : Fin n, j.val = 0 → H i j = 1 := Iff.rfl

/-- Every normalized Hadamard matrix is Hadamard. -/
theorem IsNormalizedHadamard.isHadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) : H.IsHadamard := hH.1

/-- Every entry in row `0` of a normalized Hadamard matrix equals `1`. -/
theorem IsNormalizedHadamard.row_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) {i : Fin n} (j : Fin n) (hi : i.val = 0) : H i j = 1 :=
  hH.2.1 i j hi

/-- Every entry in column `0` of a normalized Hadamard matrix equals `1`. -/
theorem IsNormalizedHadamard.col_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) (i : Fin n) {j : Fin n} (hj : j.val = 0) : H i j = 1 :=
  hH.2.2 i j hj

/-- Transposition preserves `Matrix.IsNormalizedHadamard`. -/
theorem IsNormalizedHadamard.transpose {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) : Hᵀ.IsNormalizedHadamard :=
  ⟨hH.1.transpose, fun _ j hi ↦ hH.col_zero j hi, fun i _ hj ↦ hH.row_zero i hj⟩

/-- Sylvester doubling preserves `Matrix.IsNormalizedHadamard`. -/
theorem IsNormalizedHadamard.sylvesterDouble {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) : (Matrix.sylvesterDouble H).IsNormalizedHadamard := by
  refine ⟨hH.1.sylvesterDouble, fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
  · have hmod : i.modNat.val = 0 := by simp [hi]
    simp [hi, hH.row_zero _ hmod]
  · have hmod : j.modNat.val = 0 := by simp [hj]
    simp [hj, hH.col_zero _ hmod]

/-- Normalizes an `n × n` integer matrix (`0 < n`) by multiplying row `i` and column `j` by border
signs so that row `0` and column `0` become all `1`s on `{1, -1}`-valued matrices. -/
def normalizeHadamard {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  let z : Fin n := ⟨0, hn⟩
  Matrix.of fun i j ↦ H z z * H i z * H z j * H i j

/-- Definitional unfolding of `Matrix.normalizeHadamard`. -/
theorem normalizeHadamard_def {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℤ) :
    normalizeHadamard hn H =
      Matrix.of fun i j ↦ H ⟨0, hn⟩ ⟨0, hn⟩ * H i ⟨0, hn⟩ * H ⟨0, hn⟩ j * H i j := rfl

/-- Entry formula for `Matrix.normalizeHadamard`. -/
@[simp, grind =]
theorem normalizeHadamard_apply {n : ℕ} (hn : 0 < n) (H : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    normalizeHadamard hn H i j = H ⟨0, hn⟩ ⟨0, hn⟩ * H i ⟨0, hn⟩ * H ⟨0, hn⟩ j * H i j := rfl

/-- Normalizing any integer Hadamard matrix of positive order yields a normalized Hadamard
matrix. -/
theorem IsHadamard.isNormalizedHadamard_normalizeHadamard {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    (normalizeHadamard hn H).IsNormalizedHadamard := by
  let z : Fin n := ⟨0, hn⟩
  have hsq := isHadamard_entry_mul_self hH
  refine ⟨IsHadamard.of_mul_conjTranspose (fun i j ↦ ?_) ?_
    (by simpa using isRegular_natCast_int hn), fun i j hi ↦ ?_, fun i j hj ↦ ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one, normalizeHadamard_apply]
    rcases isHadamard_entry_pm hH z z with h1 | h1 <;>
      rcases isHadamard_entry_pm hH i z with h2 | h2 <;>
      rcases isHadamard_entry_pm hH z j with h3 | h3 <;>
      rcases isHadamard_entry_pm hH i j with h4 | h4 <;> simp [z, h1, h2, h3, h4]
  · ext i₁ i₂
    rw [Matrix.mul_apply]
    have hterm : ∀ j, normalizeHadamard hn H i₁ j * (normalizeHadamard hn H)ᴴ j i₂ =
        (H i₁ z * H i₂ z) * (H i₁ j * H i₂ j) := fun j ↦ by
      simp only [conjTranspose_apply, star_trivial, normalizeHadamard_apply]
      calc (H z z * H i₁ z * H z j * H i₁ j) * (H z z * H i₂ z * H z j * H i₂ j)
          = (H z z * H z z) * (H z j * H z j) * (H i₁ z * H i₂ z) * (H i₁ j * H i₂ j) := by ring
        _ = (H i₁ z * H i₂ z) * (H i₁ j * H i₂ j) := by rw [hsq z z, hsq z j]; ring
    simp only [hterm, ← Finset.mul_sum]
    by_cases h : i₁ = i₂
    · subst h; simp [hsq]
    · simp [isHadamard_row_dot_eq_zero hH h, Matrix.smul_apply, Matrix.one_apply_ne h]
  · obtain rfl : i = z := Fin.ext hi
    rw [normalizeHadamard_apply, mul_assoc, hsq z z, one_mul, hsq z j]
  · obtain rfl : j = z := Fin.ext hj
    rw [normalizeHadamard_apply, show H z z * H i z * H z z * H i z =
      (H z z * H z z) * (H i z * H i z) by ring, hsq z z, hsq i z, mul_one]

/-- For `0 < n`, an `n × n` integer Hadamard matrix exists iff a normalized `n × n` integer
Hadamard matrix exists. -/
theorem exists_isHadamard_iff_exists_isNormalizedHadamard {n : ℕ} (hn : 0 < n) :
    (∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) ↔
      ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsNormalizedHadamard :=
  ⟨fun ⟨H, hH⟩ ↦ ⟨normalizeHadamard hn H, hH.isNormalizedHadamard_normalizeHadamard hn⟩,
    fun ⟨H, hH⟩ ↦ ⟨H, hH.isHadamard⟩⟩

private def coreSucc {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

private lemma exists_coreSucc {n : ℕ} {r : Fin n} (hr : r.val ≠ 0) :
    ∃ i : Fin (n - 1), coreSucc i = r :=
  ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp [coreSucc]; omega)⟩

private lemma sum_fin_eq_zero_add_sum_coreSucc {α : Type*} [AddCommMonoid α] {n : ℕ}
    (hn : 0 < n) (f : Fin n → α) :
    (∑ k : Fin n, f k) = f ⟨0, hn⟩ + ∑ j : Fin (n - 1), f (coreSucc j) := by
  rcases n with _ | n
  · omega
  · rw [Fin.sum_univ_succ]; rfl

/-- The `i`-th off-border core block `{j : Fin (4 * m - 1) | H_{i+1, j+1} = 1}` of a `4m × 4m`
integer matrix `H`. -/
def hadamardCoreBlock {m : ℕ} (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) (i : Fin (4 * m - 1)) :
    Finset (Fin (4 * m - 1)) :=
  Finset.univ.filter fun j ↦ H ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 1

/-- Membership in `Matrix.hadamardCoreBlock H i`. -/
@[simp, grind =]
theorem mem_hadamardCoreBlock_iff {m : ℕ} (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ)
    (i j : Fin (4 * m - 1)) :
    j ∈ hadamardCoreBlock H i ↔ H ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = 1 := by
  simp [hadamardCoreBlock]

/-- The unindexed block family `{hadamardCoreBlock H i | i : Fin (4 * m - 1)}` extracted from the
`(4m - 1) × (4m - 1)` core of `H`. -/
def hadamardDesignFinset {m : ℕ} (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) :
    Finset (Finset (Fin (4 * m - 1))) :=
  Finset.univ.image (hadamardCoreBlock H)

/-- Definitional unfolding of `Matrix.hadamardDesignFinset`. -/
theorem hadamardDesignFinset_def {m : ℕ} (H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ) :
    hadamardDesignFinset H = Finset.univ.image (hadamardCoreBlock H) := rfl

/-- Reconstructs a normalized `4m × 4m` `{1, -1}`-matrix from an indexed family of `4m - 1` blocks
in `Fin (4 * m - 1)` by bordering row `0` and column `0` with `1`s and placing `1` at `(i+1, j+1)`
iff `j ∈ B i`. -/
def hadamardMatrixOfBlockFamily {m : ℕ} (B : Fin (4 * m - 1) → Finset (Fin (4 * m - 1))) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ :=
  Matrix.of fun i j ↦
    if hi : i.val = 0 then 1
    else if hj : j.val = 0 then 1
    else if (⟨j.val - 1, by omega⟩ : Fin (4 * m - 1)) ∈ B ⟨i.val - 1, by omega⟩ then 1 else -1

/-- Core entry evaluation of `Matrix.hadamardMatrixOfBlockFamily`. -/
@[simp, grind =]
theorem hadamardMatrixOfBlockFamily_succ_succ {m : ℕ}
    (B : Fin (4 * m - 1) → Finset (Fin (4 * m - 1))) (i j : Fin (4 * m - 1)) :
    hadamardMatrixOfBlockFamily B ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ =
      if j ∈ B i then 1 else -1 := by
  simp [hadamardMatrixOfBlockFamily]

/-- Every entry in row `0` of `Matrix.hadamardMatrixOfBlockFamily B` equals `1`. -/
theorem hadamardMatrixOfBlockFamily_row_zero {m : ℕ}
    (B : Fin (4 * m - 1) → Finset (Fin (4 * m - 1))) (i j : Fin (4 * m)) (hi : i.val = 0) :
    hadamardMatrixOfBlockFamily B i j = 1 := by
  simp [hadamardMatrixOfBlockFamily, hi]

/-- Every entry in column `0` of `Matrix.hadamardMatrixOfBlockFamily B` equals `1`. -/
theorem hadamardMatrixOfBlockFamily_col_zero {m : ℕ}
    (B : Fin (4 * m - 1) → Finset (Fin (4 * m - 1))) (i j : Fin (4 * m)) (hj : j.val = 0) :
    hadamardMatrixOfBlockFamily B i j = 1 := by
  dsimp [hadamardMatrixOfBlockFamily]; split_ifs <;> rfl

/-- Every entry of `Matrix.hadamardMatrixOfBlockFamily B` equals `1` or `-1`. -/
theorem hadamardMatrixOfBlockFamily_entry_pm {m : ℕ}
    (B : Fin (4 * m - 1) → Finset (Fin (4 * m - 1))) (i j : Fin (4 * m)) :
    hadamardMatrixOfBlockFamily B i j = 1 ∨ hadamardMatrixOfBlockFamily B i j = -1 := by
  dsimp [hadamardMatrixOfBlockFamily]; split_ifs <;> simp

/-- Extracting `hadamardCoreBlock` from `hadamardMatrixOfBlockFamily B` recovers `B`. -/
@[simp, grind =]
theorem hadamardCoreBlock_hadamardMatrixOfBlockFamily {m : ℕ}
    (B : Fin (4 * m - 1) → Finset (Fin (4 * m - 1))) :
    hadamardCoreBlock (hadamardMatrixOfBlockFamily B) = B := by
  ext i j; by_cases h : j ∈ B i <;> simp [h]

namespace IsNormalizedHadamard

/-- Reconstructing `hadamardMatrixOfBlockFamily` from `hadamardCoreBlock H` recovers a normalized
`4m × 4m` Hadamard matrix `H`. -/
theorem hadamardMatrixOfBlockFamily_hadamardCoreBlock {m : ℕ}
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsNormalizedHadamard) :
    hadamardMatrixOfBlockFamily (hadamardCoreBlock H) = H := by
  ext i j
  by_cases hi : i.val = 0
  · rw [hadamardMatrixOfBlockFamily_row_zero _ i j hi, hH.row_zero j hi]
  · by_cases hj : j.val = 0
    · rw [hadamardMatrixOfBlockFamily_col_zero _ i j hj, hH.col_zero i hj]
    · obtain ⟨i', rfl⟩ := exists_coreSucc hi
      obtain ⟨j', rfl⟩ := exists_coreSucc hj
      dsimp [coreSucc]
      rw [hadamardMatrixOfBlockFamily_succ_succ]
      rcases isHadamard_entry_pm hH.1 ⟨i'.val + 1, by omega⟩ ⟨j'.val + 1, by omega⟩ with h | h <;>
        simp [h]

private lemma sum_coreSucc_mul_eq_neg_one {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    ∑ j : Fin (n - 1), H r₁ (coreSucc j) * H r₂ (coreSucc j) = -1 := by
  have horth := isHadamard_row_dot_eq_zero hH.1 hne
  rw [sum_fin_eq_zero_add_sum_coreSucc hn, hH.col_zero r₁ rfl, hH.col_zero r₂ rfl,
    mul_one] at horth
  linarith

private lemma sum_coreSucc_eq_neg_one {n : ℕ} (hn : 0 < n) {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsNormalizedHadamard) (i : Fin (n - 1)) :
    ∑ j : Fin (n - 1), H (coreSucc i) (coreSucc j) = -1 := by
  have hmul := hH.sum_coreSucc_mul_eq_neg_one hn
    (show coreSucc i ≠ ⟨0, hn⟩ by simp [coreSucc, Fin.ext_iff])
  simpa [show ∀ j, H ⟨0, hn⟩ (coreSucc j) = 1 from fun _ ↦ hH.row_zero _ rfl] using hmul

/-- Every core block `hadamardCoreBlock H i` of a normalized `4m × 4m` Hadamard matrix (`0 < m`)
has cardinality `2 * m - 1`. -/
theorem card_hadamardCoreBlock {m : ℕ} (hm : 0 < m) {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ}
    (hH : H.IsNormalizedHadamard) (i : Fin (4 * m - 1)) :
    #(hadamardCoreBlock H i) = 2 * m - 1 := by
  have hsum : ∑ j : Fin (4 * m - 1), (1 + H (coreSucc i) (coreSucc j)) =
      ∑ j : Fin (4 * m - 1), 2 * (if j ∈ hadamardCoreBlock H i then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rcases isHadamard_entry_pm hH.1 (coreSucc i) (coreSucc j) with h | h <;>
        (dsimp [coreSucc] at h ⊢; simp [h])
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hH.sum_coreSucc_eq_neg_one (by omega) i, ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  omega

/-- Any two distinct core blocks of a normalized `4m × 4m` Hadamard matrix (`0 < m`) intersect in
`m - 1` points. -/
theorem card_inter_hadamardCoreBlock {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsNormalizedHadamard)
    {i₁ i₂ : Fin (4 * m - 1)} (hne : i₁ ≠ i₂) :
    #(hadamardCoreBlock H i₁ ∩ hadamardCoreBlock H i₂) = m - 1 := by
  have hsum : ∑ j : Fin (4 * m - 1), (1 + H (coreSucc i₁) (coreSucc j) +
        H (coreSucc i₂) (coreSucc j) +
        H (coreSucc i₁) (coreSucc j) * H (coreSucc i₂) (coreSucc j)) =
      ∑ j : Fin (4 * m - 1),
        4 * (if j ∈ hadamardCoreBlock H i₁ ∩ hadamardCoreBlock H i₂ then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rcases isHadamard_entry_pm hH.1 (coreSucc i₁) (coreSucc j) with h1 | h1 <;>
        rcases isHadamard_entry_pm hH.1 (coreSucc i₂) (coreSucc j) with h2 | h2 <;>
          (dsimp [coreSucc] at h1 h2 ⊢; simp [h1, h2])
  have hne' : coreSucc i₁ ≠ coreSucc i₂ := fun h ↦
    hne (Fin.ext (by have := congrArg Fin.val h; simp [coreSucc] at this; omega))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    hH.sum_coreSucc_eq_neg_one (by omega) i₁, hH.sum_coreSucc_eq_neg_one (by omega) i₂,
    hH.sum_coreSucc_mul_eq_neg_one (by omega) hne', ← Finset.mul_sum,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  omega

/-- For `0 < m` and normalized Hadamard `H`, `hadamardCoreBlock H` is injective on
`Fin (4 * m - 1)`. -/
theorem injective_hadamardCoreBlock {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsNormalizedHadamard) :
    Function.Injective (hadamardCoreBlock H) := by
  intro i₁ i₂ heq
  by_contra hne
  have hint := hH.card_inter_hadamardCoreBlock hm hne
  rw [heq, Finset.inter_self, hH.card_hadamardCoreBlock hm i₂] at hint
  omega

/-- For `0 < m` and normalized Hadamard `H`, `hadamardDesignFinset H` has `4 * m - 1` distinct
blocks. -/
theorem card_hadamardDesignFinset {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsNormalizedHadamard) :
    #(hadamardDesignFinset H) = 4 * m - 1 := by
  rw [hadamardDesignFinset_def,
    Finset.card_image_of_injective _ (hH.injective_hadamardCoreBlock hm), Finset.card_univ,
    Fintype.card_fin]

/-- Every normalized `4m × 4m` integer Hadamard matrix with `2 ≤ m` produces a symmetric
`(4m - 1, 2m - 1, m - 1)`-BIBD `hadamardDesignFinset H` on `Fin (4 * m - 1)`. -/
theorem isSymmetricBIBD_hadamardDesignFinset {m : ℕ} (hm : 2 ≤ m)
    {H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ} (hH : H.IsNormalizedHadamard) :
    (hadamardDesignFinset H).IsSymmetricBIBD (4 * m - 1) (2 * m - 1) (m - 1) := by
  have hm_pos : 0 < m := by omega
  rw [Finset.isSymmetricBIBD_iff, Finset.isBIBD_iff]
  refine ⟨⟨Fintype.card_fin _, by omega, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩,
    hH.card_hadamardDesignFinset hm_pos⟩
  · rcases Finset.mem_image.mp hβ with ⟨i, -, rfl⟩
    exact hH.card_hadamardCoreBlock hm_pos i
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT
    have himg : (hadamardDesignFinset H).filter ({x, y} ⊆ ·) =
        (Finset.univ.filter fun i : Fin (4 * m - 1) ↦
          x ∈ hadamardCoreBlock H i ∧ y ∈ hadamardCoreBlock H i).image (hadamardCoreBlock H) := by
      ext β
      simp only [hadamardDesignFinset_def, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨⟨i, rfl⟩, hx, hy⟩; exact ⟨i, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨i, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨i, rfl⟩, hx, hy⟩
    rw [himg, Finset.card_image_of_injective _ (hH.injective_hadamardCoreBlock hm_pos)]
    convert hH.transpose.card_inter_hadamardCoreBlock hm_pos hxy using 2
    ext i; simp

end IsNormalizedHadamard

/-- **Converse Hadamard–design construction**: every symmetric `(4m - 1, 2m - 1, m - 1)`-BIBD `B`
on `Fin (4 * m - 1)` arises as `hadamardDesignFinset H` for a normalized `4m × 4m` integer Hadamard
matrix `H`. -/
theorem exists_isNormalizedHadamard_of_isSymmetricBIBD {m : ℕ}
    {B : Finset (Finset (Fin (4 * m - 1)))}
    (hB : B.IsSymmetricBIBD (4 * m - 1) (2 * m - 1) (m - 1)) :
    ∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ,
      H.IsNormalizedHadamard ∧ hadamardDesignFinset H = B := by
  have hm : 2 ≤ m := by have := hB.isBIBD.pos; omega
  let e : Fin (4 * m - 1) ≃ B := (B.equivFinOfCardEq hB.card_blocks).symm
  let fam : Fin (4 * m - 1) → Finset (Fin (4 * m - 1)) := fun i ↦ (e i).val
  let H := hadamardMatrixOfBlockFamily fam
  have hdes : hadamardDesignFinset H = B := by
    ext β
    simp only [hadamardDesignFinset_def, H, hadamardCoreBlock_hadamardMatrixOfBlockFamily,
      Finset.mem_image, Finset.mem_univ, true_and, fam]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hβ ↦ ⟨e.symm ⟨β, hβ⟩, by simp⟩⟩
  refine ⟨H, ?_, hdes⟩
  have hrow_sum : ∀ i : Fin (4 * m - 1),
      ∑ j : Fin (4 * m - 1), H (coreSucc i) (coreSucc j) = -1 := fun i ↦ by
    simp_rw [show ∀ j, H (coreSucc i) (coreSucc j) =
        2 * (if j ∈ fam i then (1 : ℤ) else 0) - 1 from fun j ↦ by
      dsimp [H, coreSucc]; rw [hadamardMatrixOfBlockFamily_succ_succ]; split_ifs <;> ring]
    have hcard_i : #(fam i) = 2 * m - 1 := hB.isBIBD.card_block (e i).property
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcard_i]
    omega
  have hrow_dot : ∀ {i₁ i₂ : Fin (4 * m - 1)}, i₁ ≠ i₂ →
      ∑ j : Fin (4 * m - 1), H (coreSucc i₁) (coreSucc j) * H (coreSucc i₂) (coreSucc j) = -1 := by
    intro i₁ i₂ hne
    simp_rw [show ∀ j, H (coreSucc i₁) (coreSucc j) * H (coreSucc i₂) (coreSucc j) =
        1 - 2 * (if j ∈ symmDiff (fam i₁) (fam i₂) then (1 : ℤ) else 0) from fun j ↦ by
      dsimp [H, coreSucc]
      rw [hadamardMatrixOfBlockFamily_succ_succ, hadamardMatrixOfBlockFamily_succ_succ]
      by_cases h1 : j ∈ fam i₁ <;> by_cases h2 : j ∈ fam i₂ <;> simp [Finset.mem_symmDiff, h1, h2]]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hfam_ne : fam i₁ ≠ fam i₂ := fun h ↦ hne (e.injective (Subtype.ext h))
    have hsd := hB.card_symmDiff_eq (by omega) (e i₁).property (e i₂).property hfam_ne
    rw [hsd]; omega
  refine ⟨IsHadamard.of_mul_conjTranspose
    (fun i j ↦
      Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hadamardMatrixOfBlockFamily_entry_pm fam i j))
    ?_ (by simpa using isRegular_natCast_int (by omega : 0 < 4 * m)),
    hadamardMatrixOfBlockFamily_row_zero fam, hadamardMatrixOfBlockFamily_col_zero fam⟩
  ext r₁ r₂
  rw [Matrix.mul_apply]; simp only [conjTranspose_apply, star_trivial]
  by_cases hr : r₁ = r₂
  · subst hr
    have hsq : ∀ k, H r₁ k * H r₁ k = 1 := fun k ↦ by
      rcases hadamardMatrixOfBlockFamily_entry_pm fam r₁ k with h | h <;> simp [H, h]
    simp [hsq]
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hr, smul_zero]
    rw [sum_fin_eq_zero_add_sum_coreSucc (by omega),
      show H r₁ ⟨0, by omega⟩ = 1 from
        hadamardMatrixOfBlockFamily_col_zero fam r₁ ⟨0, by omega⟩ rfl,
      show H r₂ ⟨0, by omega⟩ = 1 from
        hadamardMatrixOfBlockFamily_col_zero fam r₂ ⟨0, by omega⟩ rfl,
      mul_one]
    by_cases hr₁ : r₁.val = 0
    · obtain ⟨i₂, rfl⟩ := exists_coreSucc (r := r₂) (fun h ↦ hr (Fin.ext (by omega)))
      simp_rw [show ∀ j, H r₁ (coreSucc j) = 1 from
        fun j ↦ hadamardMatrixOfBlockFamily_row_zero fam r₁ _ hr₁, one_mul]
      rw [hrow_sum i₂]; ring
    · by_cases hr₂ : r₂.val = 0
      · obtain ⟨i₁, rfl⟩ := exists_coreSucc hr₁
        simp_rw [show ∀ j, H r₂ (coreSucc j) = 1 from
          fun j ↦ hadamardMatrixOfBlockFamily_row_zero fam r₂ _ hr₂, mul_one]
        rw [hrow_sum i₁]; ring
      · obtain ⟨i₁, rfl⟩ := exists_coreSucc hr₁
        obtain ⟨i₂, rfl⟩ := exists_coreSucc hr₂
        rw [hrow_dot (fun h ↦ hr (by rw [h]))]; ring

/-- For `2 ≤ m`, a `4m × 4m` integer Hadamard matrix exists iff a symmetric
`(4m - 1, 2m - 1, m - 1)`-BIBD exists on `Fin (4 * m - 1)`. -/
theorem exists_isHadamard_iff_exists_isSymmetricBIBD {m : ℕ} (hm : 2 ≤ m) :
    (∃ H : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, H.IsHadamard) ↔
      ∃ B : Finset (Finset (Fin (4 * m - 1))),
        B.IsSymmetricBIBD (4 * m - 1) (2 * m - 1) (m - 1) := by
  rw [exists_isHadamard_iff_exists_isNormalizedHadamard (by omega)]
  exact ⟨fun ⟨H, hH⟩ ↦ ⟨hadamardDesignFinset H, hH.isSymmetricBIBD_hadamardDesignFinset hm⟩,
    fun ⟨B, hB⟩ ↦ let ⟨H, hH, _⟩ := exists_isNormalizedHadamard_of_isSymmetricBIBD hB; ⟨H, hH⟩⟩

/-- **Design-theoretic equivalence of `Matrix.HadamardConjectureAt`**: for `2 ≤ m`,
`Matrix.HadamardConjectureAt m` holds iff there exists a symmetric `(4m - 1, 2m - 1, m - 1)`-BIBD
on `Fin (4 * m - 1)`. -/
theorem hadamardConjectureAt_iff_exists_isSymmetricBIBD {m : ℕ} (hm : 2 ≤ m) :
    HadamardConjectureAt m ↔
      ∃ B : Finset (Finset (Fin (4 * m - 1))),
        B.IsSymmetricBIBD (4 * m - 1) (2 * m - 1) (m - 1) := by
  rw [hadamardConjectureAt_iff, imp_iff_right (by omega : 0 < m),
    exists_isHadamard_iff_exists_isSymmetricBIBD hm]

/-- **Design-theoretic equivalence of `Matrix.HadamardConjecture`**: `Matrix.HadamardConjecture`
holds iff a symmetric `(4m - 1, 2m - 1, m - 1)`-BIBD exists on `Fin (4 * m - 1)` for every
`2 ≤ m`. -/
theorem hadamardConjecture_iff_forall_exists_isSymmetricBIBD :
    HadamardConjecture ↔
      ∀ m : ℕ, 2 ≤ m →
        ∃ B : Finset (Finset (Fin (4 * m - 1))),
          B.IsSymmetricBIBD (4 * m - 1) (2 * m - 1) (m - 1) := by
  rw [hadamardConjecture_iff_forall_at]
  refine ⟨fun h m hm ↦ (hadamardConjectureAt_iff_exists_isSymmetricBIBD hm).mp (h m), fun h m ↦ ?_⟩
  rcases m with _ | _ | m'
  · exact hadamardConjectureAt_zero
  · exact hadamardConjectureAt_one
  · exact (hadamardConjectureAt_iff_exists_isSymmetricBIBD (by omega)).mpr (h (m' + 2) (by omega))

/-- `Matrix.hadamardTwo` is normalized Hadamard of order `2`. -/
theorem isNormalizedHadamard_hadamardTwo : hadamardTwo.IsNormalizedHadamard :=
  ⟨isHadamard_hadamardTwo, fun _ _ hi ↦ by simp [hi], fun _ _ hj ↦ by simp [hj]⟩

/-- `Matrix.hadamardFour` is normalized Hadamard of order `4`. -/
theorem isNormalizedHadamard_hadamardFour : hadamardFour.IsNormalizedHadamard :=
  isNormalizedHadamard_hadamardTwo.sylvesterDouble

/-- `Matrix.hadamardEight` is normalized Hadamard of order `8`. -/
theorem isNormalizedHadamard_hadamardEight : hadamardEight.IsNormalizedHadamard :=
  isNormalizedHadamard_hadamardFour.sylvesterDouble

/-- Concrete `[Nontrivial]` witness (`m = 2`): `Matrix.hadamardEight` induces a symmetric
`(7, 3, 1)`-BIBD (Fano plane) on `Fin 7`. -/
theorem isSymmetricBIBD_hadamardEight :
    (hadamardDesignFinset (m := 2) hadamardEight).IsSymmetricBIBD 7 3 1 :=
  isNormalizedHadamard_hadamardEight.isSymmetricBIBD_hadamardDesignFinset (by decide)

/-- Boundary sharpness of `2 ≤ m` in `Matrix.hadamardConjectureAt_iff_exists_isSymmetricBIBD`:
at `m = 1`, `m - 1 = 0` violates the positive-index condition `0 < l` of `Finset.IsSymmetricBIBD`,
even though `Matrix.hadamardConjectureAt_one` holds unconditionally. -/
theorem not_exists_isSymmetricBIBD_fin_three :
    ¬ ∃ B : Finset (Finset (Fin 3)), B.IsSymmetricBIBD 3 1 0 :=
  fun ⟨_, hB⟩ ↦ Nat.lt_irrefl 0 hB.isBIBD.pos

end NormalizedAndSymmetricBIBD

end Matrix
