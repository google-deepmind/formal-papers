module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The Füredi–Hajnal and Marcus–Tardos Permutation Avoidance Bounds

This module proves the Marcus–Tardos theorem (`Equiv.Perm.card_avoidsPattern_le` and
`PatternPerm.exists_card_avoids_le`) under standard Lean axioms, using Klazar's $2 \times 2$
block-contraction reduction from the Füredi–Hajnal linear extremal bound for $0$–$1$ matrices
avoiding a permutation matrix.

## Main declarations

- **Binary ($0$–$1$) matrices and pattern containment**: `PatternPerm.BoolMatrix`,
  `PatternPerm.BoolMatrix.weight`, `PatternPerm.BoolMatrix.rowNonempty`,
  `PatternPerm.BoolMatrix.colNonempty`, `PatternPerm.BoolMatrix.ContainsPattern`,
  `PatternPerm.BoolMatrix.AvoidsPattern`, `PatternPerm.BoolMatrix.permMatrix`,
  `PatternPerm.BoolMatrix.containsPattern_permMatrix_iff`,
  `PatternPerm.BoolMatrix.avoidsPattern_permMatrix_iff`.
- **Block contraction**: `PatternPerm.BoolMatrix.contractBlocks`,
  `PatternPerm.BoolMatrix.avoids_permMatrix_contractBlocks`.
- **Füredi–Hajnal linear extremal bound**: `PatternPerm.BoolMatrix.furediHajnalConst`,
  `PatternPerm.BoolMatrix.furediHajnalConst_pos`,
  `PatternPerm.BoolMatrix.weight_le_furediHajnal_of_avoids_permMatrix`.
- **Klazar's $2 \times 2$ block-contraction theorem**:
  `PatternPerm.BoolMatrix.card_avoids_permMatrix_pow_two_le`,
  `PatternPerm.BoolMatrix.card_avoids_permMatrix_square_le`.
- **Marcus–Tardos / Stanley–Wilf theorem**: `Equiv.Perm.marcusTardosConst`,
  `Equiv.Perm.marcusTardosConst_pos`, `Equiv.Perm.card_avoidsPattern_le`,
  `PatternPerm.exists_card_avoids_le`, plus concrete witnesses
  (`Equiv.Perm.card_avoidsPattern_perm1`, `Equiv.Perm.card_avoidsPattern_perm12_fin4`,
  `PatternPerm.BoolMatrix.furediHajnal_witness_perm21`).

## References

* Reza Rastegar, *Growing Avoiders from the Right: An Operator-Theoretic Approach*,
  arXiv:2511.06118 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace PatternPerm

/-- An `m × n` Boolean ($0$–$1$) matrix represented by its entry function `Fin m → Fin n → Bool`. -/
abbrev BoolMatrix (m n : ℕ) : Type := Fin m → Fin n → Bool

namespace BoolMatrix

section Basics

/-- Number of `true` ($1$) entries of a Boolean matrix `A`. -/
def weight {m n : ℕ} (A : BoolMatrix m n) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ A p.1 p.2 = true).card

theorem weight_def {m n : ℕ} (A : BoolMatrix m n) :
    A.weight = ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ A p.1 p.2 = true).card :=
  rfl

@[simp, grind =] theorem weight_false (m n : ℕ) :
    weight (fun (_ : Fin m) (_ : Fin n) ↦ false) = 0 := by
  simp [weight]

theorem weight_le_mul {m n : ℕ} (A : BoolMatrix m n) : A.weight ≤ m * n := by
  calc
    A.weight ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_filter_le _ _
    _ = m * n := by simp

theorem weight_pos_iff {m n : ℕ} (A : BoolMatrix m n) :
    0 < A.weight ↔ ∃ i j, A i j = true := by
  rw [weight, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

theorem weight_eq_zero_iff {m n : ℕ} (A : BoolMatrix m n) :
    A.weight = 0 ↔ ∀ i j, A i j = false := by
  have hpos := weight_pos_iff A
  rw [Nat.pos_iff_ne_zero] at hpos
  constructor
  · intro h i j
    by_contra ht
    have hne : A.weight ≠ 0 := hpos.mpr ⟨i, j, Bool.eq_true_of_not_eq_false ht⟩
    exact hne h
  · intro h
    by_contra hne
    obtain ⟨i, j, hij⟩ := hpos.mp hne
    rw [h i j] at hij
    cases hij

theorem weight_le_weight_of_imp {m n : ℕ} {A B : BoolMatrix m n}
    (h : ∀ i j, A i j = true → B i j = true) : A.weight ≤ B.weight := by
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact h p.1 p.2 hp

/-- Whether row `i` of `A` contains at least one `true` entry. -/
def rowNonempty {m n : ℕ} (A : BoolMatrix m n) (i : Fin m) : Prop :=
  ∃ j : Fin n, A i j = true

/-- Whether column `j` of `A` contains at least one `true` entry. -/
def colNonempty {m n : ℕ} (A : BoolMatrix m n) (j : Fin n) : Prop :=
  ∃ i : Fin m, A i j = true

/-- Decidability of `BoolMatrix.rowNonempty`. -/
scoped instance instDecidablePredRowNonempty {m n : ℕ} (A : BoolMatrix m n) :
    DecidablePred A.rowNonempty :=
  fun i ↦ inferInstanceAs (Decidable (∃ j : Fin n, A i j = true))

/-- Decidability of `BoolMatrix.colNonempty`. -/
scoped instance instDecidablePredColNonempty {m n : ℕ} (A : BoolMatrix m n) :
    DecidablePred A.colNonempty :=
  fun j ↦ inferInstanceAs (Decidable (∃ i : Fin m, A i j = true))

/-- Boolean matrix `A` contains Boolean matrix `P` when there exist strictly increasing row and
column maps preserving every `true` entry of `P`. -/
def ContainsPattern {m n k l : ℕ} (A : BoolMatrix m n) (P : BoolMatrix k l) : Prop :=
  ∃ (r : Fin k ↪o Fin m) (c : Fin l ↪o Fin n), ∀ i j, P i j = true → A (r i) (c j) = true

theorem containsPattern_def {m n k l : ℕ} (A : BoolMatrix m n) (P : BoolMatrix k l) :
    A.ContainsPattern P ↔
      ∃ (r : Fin k ↪o Fin m) (c : Fin l ↪o Fin n), ∀ i j, P i j = true → A (r i) (c j) = true :=
  Iff.rfl

/-- Boolean matrix `A` avoids `P` when it does not contain `P`. -/
def AvoidsPattern {m n k l : ℕ} (A : BoolMatrix m n) (P : BoolMatrix k l) : Prop :=
  ¬ A.ContainsPattern P

@[simp, grind =] theorem avoidsPattern_iff {m n k l : ℕ} (A : BoolMatrix m n) (P : BoolMatrix k l) :
    A.AvoidsPattern P ↔ ¬ A.ContainsPattern P :=
  Iff.rfl

noncomputable instance instDecidableContainsPattern {m n k l : ℕ}
    (A : BoolMatrix m n) (P : BoolMatrix k l) : Decidable (A.ContainsPattern P) :=
  inferInstanceAs (Decidable (∃ r : Fin k ↪o Fin m, ∃ c : Fin l ↪o Fin n,
    ∀ i j, P i j = true → A (r i) (c j) = true))

noncomputable instance instDecidableAvoidsPattern {m n k l : ℕ}
    (A : BoolMatrix m n) (P : BoolMatrix k l) : Decidable (A.AvoidsPattern P) :=
  inferInstanceAs (Decidable (¬ A.ContainsPattern P))

theorem AvoidsPattern.anti {m n k l : ℕ} {A B : BoolMatrix m n} {P : BoolMatrix k l}
    (hA : A.AvoidsPattern P) (hBA : ∀ i j, B i j = true → A i j = true) :
    B.AvoidsPattern P := by
  rintro ⟨r, c, hrc⟩
  exact hA ⟨r, c, fun i j hp ↦ hBA _ _ (hrc i j hp)⟩

/-- Restriction of a Boolean matrix along row and column order embeddings preserves pattern
avoidance. -/
theorem AvoidsPattern.restrict {m n m' n' k l : ℕ} {A : BoolMatrix m n} {P : BoolMatrix k l}
    (hA : A.AvoidsPattern P) (f : Fin m' ↪o Fin m) (g : Fin n' ↪o Fin n) :
    AvoidsPattern (fun i j ↦ A (f i) (g j)) P := by
  rintro ⟨r, c, hrc⟩
  exact hA ⟨r.trans f, c.trans g, hrc⟩

/-- The permutation matrix of `ω : Equiv.Perm (Fin n)`, with `true` at `(i, ω i)`. -/
def permMatrix {n : ℕ} (ω : Equiv.Perm (Fin n)) : BoolMatrix n n :=
  fun i j ↦ decide (ω i = j)

@[simp, grind =] theorem permMatrix_apply_eq_true {n : ℕ} (ω : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix ω i j = true ↔ ω i = j := by
  simp [permMatrix]

theorem permMatrix_injective {n : ℕ} : Function.Injective (permMatrix (n := n)) := by
  intro ω₁ ω₂ h
  ext i
  have h1 : permMatrix ω₁ i (ω₁ i) = true := (permMatrix_apply_eq_true ω₁ i (ω₁ i)).mpr rfl
  have h2 : permMatrix ω₂ i (ω₁ i) = true := by simpa [h] using h1
  exact congrArg Fin.val ((permMatrix_apply_eq_true ω₂ i (ω₁ i)).mp h2).symm

/-- A permutation `ω : Equiv.Perm (Fin n)` contains `v : PatternPerm` iff `permMatrix ω` contains
`permMatrix v.perm`. -/
theorem containsPattern_permMatrix_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : PatternPerm) :
    (permMatrix ω).ContainsPattern (permMatrix v.perm) ↔ ω.ContainsPattern v := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨r, c, hrc⟩
    refine ⟨r, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
    have ha : ω (r a) = c (v.perm a) :=
      (permMatrix_apply_eq_true _ _ _).mp
        (hrc a (v.perm a) ((permMatrix_apply_eq_true _ _ _).mpr rfl))
    have hb : ω (r b) = c (v.perm b) :=
      (permMatrix_apply_eq_true _ _ _).mp
        (hrc b (v.perm b) ((permMatrix_apply_eq_true _ _ _).mpr rfl))
    rw [ha, hb, c.lt_iff_lt]
  · rintro ⟨r, hiso⟩
    let valFun : Fin v.size → Fin n := fun y ↦ ω (r (v.perm.symm y))
    have hsm : StrictMono valFun := fun y₁ y₂ hy ↦ by
      dsimp only [valFun]
      exact ((isOrderIsomorphic_def _ _).mp hiso _ _).mpr (by simpa using hy)
    refine ⟨r, OrderEmbedding.ofStrictMono valFun hsm, fun i j hij ↦ ?_⟩
    have hj : v.perm i = j := (permMatrix_apply_eq_true v.perm i j).mp hij
    subst hj
    rw [permMatrix_apply_eq_true]
    change ω (r i) = valFun (v.perm i)
    simp [valFun]

/-- A permutation `ω : Equiv.Perm (Fin n)` avoids `v : PatternPerm` iff `permMatrix ω` avoids
`permMatrix v.perm`. -/
theorem avoidsPattern_permMatrix_iff {n : ℕ} (ω : Equiv.Perm (Fin n)) (v : PatternPerm) :
    (permMatrix ω).AvoidsPattern (permMatrix v.perm) ↔ ω.AvoidsPattern v := by
  rw [avoidsPattern_iff, Equiv.Perm.avoidsPattern_iff, containsPattern_permMatrix_iff]

end Basics

section BlockContraction

/-- Row/column block coordinate `(a, j) ↦ a * t + j` inside a matrix of size `m`. -/
def blockCoord {t m : ℕ} (a : Fin (m / t)) (j : Fin t) : Fin m :=
  ⟨a.val * t + j.val, by
    have ha : a.val + 1 ≤ m / t := a.isLt
    have hmul : (a.val + 1) * t ≤ (m / t) * t := Nat.mul_le_mul_right t ha
    have hdiv : (m / t) * t ≤ m := Nat.div_mul_le_self m t
    have hadd : a.val * t + t = (a.val + 1) * t := by ring
    omega⟩

private lemma blockCoord_strictMono_across {t m : ℕ} {a₁ a₂ : Fin (m / t)} (ha : a₁ < a₂)
    (j₁ j₂ : Fin t) :
    blockCoord a₁ j₁ < blockCoord a₂ j₂ := by
  simp only [blockCoord, Fin.lt_def]
  have ha1 : a₁.val + 1 ≤ a₂.val := ha
  have h1 : a₁.val * t + j₁.val < (a₁.val + 1) * t := by
    rw [add_mul, one_mul]; exact Nat.add_lt_add_left j₁.isLt _
  have h2 : (a₁.val + 1) * t ≤ a₂.val * t := Nat.mul_le_mul_right t ha1
  omega

/-- Contract a Boolean matrix `A : BoolMatrix m n` into `(m / t) × (n / t)` blocks of size
`t × t` (ignoring any trailing `< t` remainder rows/columns), setting entry `(a, b)` to `true` iff
the `(a, b)` block contains at least one `true` entry. -/
def contractBlocks {m n : ℕ} (t : ℕ) (A : BoolMatrix m n) : BoolMatrix (m / t) (n / t) :=
  fun a b ↦ decide (∃ i : Fin t, ∃ j : Fin t, A (blockCoord a i) (blockCoord b j) = true)

theorem contractBlocks_apply_eq_true {m n t : ℕ} (A : BoolMatrix m n)
    (a : Fin (m / t)) (b : Fin (n / t)) :
    contractBlocks t A a b = true ↔
      ∃ i j : Fin t, A (blockCoord a i) (blockCoord b j) = true := by
  simp [contractBlocks]

/-- If `A` avoids a permutation matrix `permMatrix σ`, then any `t × t` block contraction
`A.contractBlocks t` also avoids `permMatrix σ`. -/
theorem avoids_permMatrix_contractBlocks {m n k : ℕ} (t : ℕ) {A : BoolMatrix m n}
    {σ : Equiv.Perm (Fin k)} (hA : A.AvoidsPattern (permMatrix σ)) :
    (A.contractBlocks t).AvoidsPattern (permMatrix σ) := by
  classical
  rintro ⟨r, c, hrc⟩
  have hblk : ∀ i : Fin k, ∃ a b : Fin t,
      A (blockCoord (r i) a) (blockCoord (c (σ i)) b) = true := fun i ↦
    (contractBlocks_apply_eq_true A (r i) (c (σ i))).mp
      (hrc i (σ i) ((permMatrix_apply_eq_true σ i (σ i)).mpr rfl))
  choose aWit bWit hWit using hblk
  let rowMap : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun i ↦ blockCoord (r i) (aWit i)) fun i₁ i₂ hi ↦
      blockCoord_strictMono_across (r.strictMono hi) (aWit i₁) (aWit i₂)
  let colMap : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun j ↦ blockCoord (c j) (bWit (σ.symm j))) fun j₁ j₂ hj ↦
      blockCoord_strictMono_across (c.strictMono hj) _ _
  refine hA ⟨rowMap, colMap, fun i j hij ↦ ?_⟩
  have hj : σ i = j := (permMatrix_apply_eq_true σ i j).mp hij
  subst hj
  change A (blockCoord (r i) (aWit i)) (blockCoord (c (σ i)) (bWit (σ.symm (σ i)))) = true
  simpa using hWit i

end BlockContraction

section FurediHajnal

/-- Explicit Füredi–Hajnal constant bounding the weight of any `m × n` Boolean matrix avoiding a
`k × k` permutation matrix by `furediHajnalConst k * (m + n)`. -/
def furediHajnalConst (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else k ^ 2 * (k ^ 2 * (k - 1) * Nat.choose (k ^ 2) k + (k ^ 2 - 1))

theorem furediHajnalConst_pos (k : ℕ) : 0 < furediHajnalConst k := by
  unfold furediHajnalConst
  split_ifs with h
  · exact Nat.one_pos
  · have hk2 : 4 ≤ k ^ 2 := by
      have hk : 2 ≤ k := by omega
      calc 4 = 2 * 2 := rfl
        _ ≤ k * k := Nat.mul_le_mul hk hk
        _ = k ^ 2 := (sq k).symm
    exact Nat.mul_pos (by omega) (Nat.add_pos_right _ (by omega))

private lemma avoidsPattern_permMatrix_one_eq_false {m n : ℕ} {A : BoolMatrix m n}
    {σ : Equiv.Perm (Fin 1)} (hA : A.AvoidsPattern (permMatrix σ)) (i : Fin m) (j : Fin n) :
    A i j = false := by
  by_contra h
  have ht : A i j = true := Bool.eq_true_of_not_eq_false h
  refine hA ⟨OrderEmbedding.ofStrictMono (fun _ ↦ i) (fun a b hab ↦ by omega),
    OrderEmbedding.ofStrictMono (fun _ ↦ j) (fun a b hab ↦ by omega), fun a b _ ↦ ?_⟩
  exact ht

private lemma weight_le_block_five_way {m n k : ℕ} (hk : 2 ≤ k) (A : BoolMatrix m n) :
    let t := k ^ 2
    let wideBlocks := (Finset.univ : Finset (Fin (m / t) × Fin (n / t))).filter fun q ↦
      k ≤ ((Finset.univ : Finset (Fin t)).filter
        fun j ↦ ∃ i : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true).card
    let tallBlocks := (Finset.univ : Finset (Fin (m / t) × Fin (n / t))).filter fun q ↦
      k ≤ ((Finset.univ : Finset (Fin t)).filter
        fun i ↦ ∃ j : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true).card
    A.weight ≤
      (A.contractBlocks t).weight * (k - 1) ^ 2 +
        (tallBlocks.card + wideBlocks.card) * t ^ 2 +
        (t - 1) * (n + m) := by
  classical
  intro t wideBlocks tallBlocks
  have ht : 0 < t := by dsimp [t]; positivity
  let topRows := (Finset.univ : Finset (Fin m × Fin n)).filter
    fun p ↦ A p.1 p.2 = true ∧ (m / t) * t ≤ p.1.val
  let rightCols := (Finset.univ : Finset (Fin m × Fin n)).filter
    fun p ↦ A p.1 p.2 = true ∧ (n / t) * t ≤ p.2.val
  let interior := (Finset.univ : Finset (Fin m × Fin n)).filter
    fun p ↦ A p.1 p.2 = true ∧ p.1.val < (m / t) * t ∧ p.2.val < (n / t) * t
  have hsub : ((Finset.univ : Finset (Fin m × Fin n)).filter fun p ↦ A p.1 p.2 = true) ⊆
      interior ∪ (topRows ∪ rightCols) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hm : p.1.val < (m / t) * t
    · by_cases hn : p.2.val < (n / t) * t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hm, hn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, Nat.le_of_not_lt hn⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, Nat.le_of_not_lt hm⟩))
  have htop_card : topRows.card ≤ (t - 1) * n := by
    have hrem : m - (m / t) * t ≤ t - 1 := by
      have hmod := Nat.mod_lt m ht
      have heq : m = (m / t) * t + m % t := by rw [Nat.mul_comm, Nat.div_add_mod]
      omega
    let remSet := (Finset.univ : Finset (Fin m)).filter fun i ↦ (m / t) * t ≤ i.val
    have hsubTop : topRows ⊆ remSet ×ˢ (Finset.univ : Finset (Fin n)) := by
      intro p hp
      simp only [topRows, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩,
        Finset.mem_univ _⟩
    have hrem_card : remSet.card ≤ t - 1 := by
      let injMap : remSet → Fin (t - 1) := fun i ↦ ⟨i.val.val - (m / t) * t, by
        have hi := (Finset.mem_filter.mp i.property).2
        have hlt := i.val.isLt
        omega⟩
      have hinj : Function.Injective injMap := fun a b hab ↦ Subtype.ext <| Fin.ext <| by
        have ha := (Finset.mem_filter.mp a.property).2
        have hb := (Finset.mem_filter.mp b.property).2
        have hv := congrArg Fin.val hab
        dsimp only [injMap] at hv
        omega
      simpa using Fintype.card_le_of_injective injMap hinj
    calc topRows.card
        ≤ (remSet ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_le_card hsubTop
      _ = remSet.card * n := by simp
      _ ≤ (t - 1) * n := Nat.mul_le_mul_right n hrem_card
  have hright_card : rightCols.card ≤ (t - 1) * m := by
    have hrem : n - (n / t) * t ≤ t - 1 := by
      have hmod := Nat.mod_lt n ht
      have heq : n = (n / t) * t + n % t := by rw [Nat.mul_comm, Nat.div_add_mod]
      omega
    let remSet := (Finset.univ : Finset (Fin n)).filter fun j ↦ (n / t) * t ≤ j.val
    have hsubRight : rightCols ⊆ (Finset.univ : Finset (Fin m)) ×ˢ remSet := by
      intro p hp
      simp only [rightCols, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
    have hrem_card : remSet.card ≤ t - 1 := by
      let injMap : remSet → Fin (t - 1) := fun j ↦ ⟨j.val.val - (n / t) * t, by
        have hj := (Finset.mem_filter.mp j.property).2
        have hlt := j.val.isLt
        omega⟩
      have hinj : Function.Injective injMap := fun a b hab ↦ Subtype.ext <| Fin.ext <| by
        have ha := (Finset.mem_filter.mp a.property).2
        have hb := (Finset.mem_filter.mp b.property).2
        have hv := congrArg Fin.val hab
        dsimp only [injMap] at hv
        omega
      simpa using Fintype.card_le_of_injective injMap hinj
    calc rightCols.card ≤ ((Finset.univ : Finset (Fin m)) ×ˢ remSet).card :=
          Finset.card_le_card hsubRight
      _ = m * remSet.card := by simp
      _ = remSet.card * m := Nat.mul_comm _ _
      _ ≤ (t - 1) * m := Nat.mul_le_mul_right m hrem_card
  let activeBlocks := (Finset.univ : Finset (Fin (m / t) × Fin (n / t))).filter
    fun q ↦ (A.contractBlocks t) q.1 q.2 = true
  let blockFiber (q : Fin (m / t) × Fin (n / t)) : Finset (Fin t × Fin t) :=
    (Finset.univ : Finset (Fin t × Fin t)).filter
      fun p ↦ A (blockCoord q.1 p.1) (blockCoord q.2 p.2) = true
  have hint_le : interior.card ≤ ∑ q ∈ activeBlocks, (blockFiber q).card := by
    by_cases hempty : interior = ∅
    · simp [hempty]
    · obtain ⟨p₀, hp₀⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      have hp₀' := (Finset.mem_filter.mp hp₀).2
      have hm_div_pos : 0 < m / t := by
        by_contra h0
        have hq0 : m / t = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, zero_mul] at hp₀'
        exact Nat.not_lt_zero _ hp₀'.2.1
      have hn_div_pos : 0 < n / t := by
        by_contra h0
        have hq0 : n / t = 0 := Nat.eq_zero_of_not_pos h0
        rw [hq0, zero_mul] at hp₀'
        exact Nat.not_lt_zero _ hp₀'.2.2
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun p ↦
          if hp : p.1.val < (m / t) * t ∧ p.2.val < (n / t) * t then
            ⟨(⟨p.1.val / t, (Nat.div_lt_iff_lt_mul ht).mpr hp.1⟩,
              ⟨p.2.val / t, (Nat.div_lt_iff_lt_mul ht).mpr hp.2⟩),
             (⟨p.1.val % t, Nat.mod_lt _ ht⟩, ⟨p.2.val % t, Nat.mod_lt _ ht⟩)⟩
          else ⟨(⟨0, hm_div_pos⟩, ⟨0, hn_div_pos⟩), (⟨0, ht⟩, ⟨0, ht⟩)⟩)
        ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        have hcond : p.1.val < (m / t) * t ∧ p.2.val < (n / t) * t := ⟨hp'.2.1, hp'.2.2⟩
        simp only [hcond, and_self, ↓reduceDIte]
        have ha : p.1.val / t < m / t := (Nat.div_lt_iff_lt_mul ht).mpr hp'.2.1
        have hb : p.2.val / t < n / t := (Nat.div_lt_iff_lt_mul ht).mpr hp'.2.2
        let q : Fin (m / t) × Fin (n / t) := (⟨p.1.val / t, ha⟩, ⟨p.2.val / t, hb⟩)
        let r : Fin t × Fin t := (⟨p.1.val % t, Nat.mod_lt _ ht⟩, ⟨p.2.val % t, Nat.mod_lt _ ht⟩)
        have hcoord1 : blockCoord q.1 r.1 = p.1 := Fin.ext <| by
          change (p.1.val / t) * t + p.1.val % t = p.1.val
          rw [Nat.mul_comm, Nat.div_add_mod]
        have hcoord2 : blockCoord q.2 r.2 = p.2 := Fin.ext <| by
          change (p.2.val / t) * t + p.2.val % t = p.2.val
          rw [Nat.mul_comm, Nat.div_add_mod]
        have hfib : A (blockCoord q.1 r.1) (blockCoord q.2 r.2) = true := by
          simpa only [hcoord1, hcoord2] using hp'.1
        have hact : (A.contractBlocks t) q.1 q.2 = true :=
          (contractBlocks_apply_eq_true A q.1 q.2).mpr ⟨r.1, r.2, hfib⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfib⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' := (Finset.mem_filter.mp hp₁).2.2
        have hp₂' := (Finset.mem_filter.mp hp₂).2.2
        simp only [hp₁', hp₂', and_self, ↓reduceDIte] at heq
        have hq1 : p₁.1.val / t = p₂.1.val / t := congrArg (fun x ↦ x.1.1.val) heq
        have hq2 : p₁.2.val / t = p₂.2.val / t := congrArg (fun x ↦ x.1.2.val) heq
        have hr1 : p₁.1.val % t = p₂.1.val % t := congrArg (fun x ↦ x.2.1.val) heq
        have hr2 : p₁.2.val % t = p₂.2.val % t := congrArg (fun x ↦ x.2.2.val) heq
        ext
        · calc p₁.1.val = t * (p₁.1.val / t) + p₁.1.val % t := (Nat.div_add_mod _ _).symm
            _ = t * (p₂.1.val / t) + p₂.1.val % t := by rw [hq1, hr1]
            _ = p₂.1.val := Nat.div_add_mod _ _
        · calc p₁.2.val = t * (p₁.2.val / t) + p₁.2.val % t := (Nat.div_add_mod _ _).symm
            _ = t * (p₂.2.val / t) + p₂.2.val % t := by rw [hq2, hr2]
            _ = p₂.2.val := Nat.div_add_mod _ _
  have hblock_bound : ∀ q ∈ activeBlocks, (blockFiber q).card ≤
      (k - 1) ^ 2 + (if q ∈ tallBlocks then t ^ 2 else 0) +
        (if q ∈ wideBlocks then t ^ 2 else 0) := by
    intro q _
    by_cases hT : q ∈ tallBlocks
    · have hcard : (blockFiber q).card ≤ t ^ 2 := by
        calc (blockFiber q).card ≤ (Finset.univ : Finset (Fin t × Fin t)).card :=
              Finset.card_filter_le _ _
          _ = t * t := by simp
          _ = t ^ 2 := (sq t).symm
      simp only [hT, ↓reduceIte]
      omega
    · by_cases hW : q ∈ wideBlocks
      · have hcard : (blockFiber q).card ≤ t ^ 2 := by
          calc (blockFiber q).card ≤ (Finset.univ : Finset (Fin t × Fin t)).card :=
                Finset.card_filter_le _ _
            _ = t * t := by simp
            _ = t ^ 2 := (sq t).symm
        simp only [hT, hW, ↓reduceIte]
        omega
      · have hnotTall : ((Finset.univ : Finset (Fin t)).filter
            fun i ↦ ∃ j : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true).card < k := by
          by_contra hge
          exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
        have hnotWide : ((Finset.univ : Finset (Fin t)).filter
            fun j ↦ ∃ i : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true).card < k := by
          by_contra hge
          exact hW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩)
        let rows := (Finset.univ : Finset (Fin t)).filter
          fun i ↦ ∃ j : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true
        let cols := (Finset.univ : Finset (Fin t)).filter
          fun j ↦ ∃ i : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true
        have hfib_sub : blockFiber q ⊆ rows ×ˢ cols := fun p hp ↦ by
          have hpA := (Finset.mem_filter.mp hp).2
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hpA⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1, hpA⟩⟩
        have hcore : (blockFiber q).card ≤ (k - 1) ^ 2 := by
          calc (blockFiber q).card ≤ (rows ×ˢ cols).card := Finset.card_le_card hfib_sub
            _ = rows.card * cols.card := Finset.card_product _ _
            _ ≤ (k - 1) * (k - 1) :=
                Nat.mul_le_mul (Nat.le_sub_one_of_lt hnotTall) (Nat.le_sub_one_of_lt hnotWide)
            _ = (k - 1) ^ 2 := (sq (k - 1)).symm
        simp only [hT, hW, ↓reduceIte, add_zero]
        exact hcore
  have hsum_le : ∑ q ∈ activeBlocks, (blockFiber q).card ≤
      (A.contractBlocks t).weight * (k - 1) ^ 2 + (tallBlocks.card + wideBlocks.card) * t ^ 2 := by
    calc ∑ q ∈ activeBlocks, (blockFiber q).card
        ≤ ∑ q ∈ activeBlocks,
            ((k - 1) ^ 2 + (if q ∈ tallBlocks then t ^ 2 else 0) +
              (if q ∈ wideBlocks then t ^ 2 else 0)) :=
          Finset.sum_le_sum hblock_bound
      _ = ∑ _q ∈ activeBlocks, (k - 1) ^ 2 +
            (∑ q ∈ activeBlocks, if q ∈ tallBlocks then t ^ 2 else 0) +
            (∑ q ∈ activeBlocks, if q ∈ wideBlocks then t ^ 2 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ activeBlocks.card * (k - 1) ^ 2 +
            (∑ _q ∈ tallBlocks, t ^ 2) + (∑ _q ∈ wideBlocks, t ^ 2) := by
          refine Nat.add_le_add (Nat.add_le_add (by simp) ?_) ?_
          · rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset fun x hx ↦ (Finset.mem_filter.mp hx).2
          · rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = (A.contractBlocks t).weight * (k - 1) ^ 2 +
            (tallBlocks.card + wideBlocks.card) * t ^ 2 := by
          simp [activeBlocks, weight, add_mul, add_assoc]
  calc A.weight
      ≤ (interior ∪ (topRows ∪ rightCols)).card := Finset.card_le_card hsub
    _ ≤ interior.card + (topRows ∪ rightCols).card := Finset.card_union_le _ _
    _ ≤ interior.card + (topRows.card + rightCols.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ ((A.contractBlocks t).weight * (k - 1) ^ 2 +
          (tallBlocks.card + wideBlocks.card) * t ^ 2) + ((t - 1) * n + (t - 1) * m) :=
        Nat.add_le_add (hint_le.trans hsum_le) (Nat.add_le_add htop_card hright_card)
    _ = (A.contractBlocks t).weight * (k - 1) ^ 2 +
          (tallBlocks.card + wideBlocks.card) * t ^ 2 + (t - 1) * (n + m) := by
        rw [← mul_add]

/-- Pigeonhole on tall blocks in a single block row `a`: if `A` avoids `permMatrix σ` for
`σ : Equiv.Perm (Fin k)`, then at most `(k - 1) * Nat.choose (k^2) k` block columns `b` have
at least `k` nonempty rows in block `(a, b)`. -/
private lemma card_tall_blocks_in_row_le {m n k : ℕ} {A : BoolMatrix m n}
    {σ : Equiv.Perm (Fin k)} (hA : A.AvoidsPattern (permMatrix σ))
    (a : Fin (m / k ^ 2)) :
    ((Finset.univ : Finset (Fin (n / k ^ 2))).filter fun b ↦
      k ≤ ((Finset.univ : Finset (Fin (k ^ 2))).filter
        fun i ↦ ∃ j : Fin (k ^ 2), A (blockCoord a i) (blockCoord b j) = true).card).card ≤
      (k - 1) * Nat.choose (k ^ 2) k := by
  classical
  let T := (Finset.univ : Finset (Fin (n / k ^ 2))).filter fun b ↦
    k ≤ ((Finset.univ : Finset (Fin (k ^ 2))).filter
      fun i ↦ ∃ j : Fin (k ^ 2), A (blockCoord a i) (blockCoord b j) = true).card
  let subRows (b : Fin (n / k ^ 2)) : Finset (Fin (k ^ 2)) :=
    (Finset.univ : Finset (Fin (k ^ 2))).filter
      fun i ↦ ∃ j : Fin (k ^ 2), A (blockCoord a i) (blockCoord b j) = true
  have hex : ∀ b : Fin (n / k ^ 2), b ∈ T →
      ∃ S : Finset (Fin (k ^ 2)), S.card = k ∧ S ⊆ subRows b := fun b hb ↦ by
    obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hb).2
    exact ⟨S, hcard, hsub⟩
  let chooseSig (b : Fin (n / k ^ 2)) : Finset (Fin (k ^ 2)) :=
    if hb : b ∈ T then (hex b hb).choose else ∅
  have hchoose_card : ∀ b ∈ T, (chooseSig b).card = k := fun b hb ↦ by
    simp only [chooseSig, hb, ↓reduceDIte]
    exact (hex b hb).choose_spec.1
  have hchoose_sub : ∀ b ∈ T, chooseSig b ⊆ subRows b := fun b hb ↦ by
    simp only [chooseSig, hb, ↓reduceDIte]
    exact (hex b hb).choose_spec.2
  let KSets := Finset.powersetCard k (Finset.univ : Finset (Fin (k ^ 2)))
  have hmem_KSets : ∀ b ∈ T, chooseSig b ∈ KSets := fun b hb ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hchoose_card b hb⟩
  have hfiber : ∀ S ∈ KSets, (T.filter fun b ↦ chooseSig b = S).card ≤ k - 1 := by
    intro S hS
    by_contra hgt
    have hge : k ≤ (T.filter fun b ↦ chooseSig b = S).card := by omega
    obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hge
    let colBlock : Fin k ↪o Fin (n / k ^ 2) := F.orderEmbOfFin hF_card
    let rowIdx : Fin k ↪o Fin (k ^ 2) := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
    have hF_prop : ∀ j : Fin k, chooseSig (colBlock j) = S := fun j ↦
      (Finset.mem_filter.mp (hF_sub (Finset.orderEmbOfFin_mem F hF_card j))).2
    have hF_T : ∀ j : Fin k, colBlock j ∈ T := fun j ↦
      (Finset.mem_filter.mp (hF_sub (Finset.orderEmbOfFin_mem F hF_card j))).1
    have hwit : ∀ j : Fin k, ∃ c : Fin (k ^ 2),
        A (blockCoord a (rowIdx (σ.symm j))) (blockCoord (colBlock j) c) = true := by
      intro j
      have hmemS : rowIdx (σ.symm j) ∈ S := Finset.orderEmbOfFin_mem S _ (σ.symm j)
      rw [← hF_prop j] at hmemS
      exact (Finset.mem_filter.mp (hchoose_sub (colBlock j) (hF_T j) hmemS)).2
    choose colWit hcolWit using hwit
    let rEmb : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun i ↦ blockCoord a (rowIdx i)) fun i₁ i₂ hi ↦ by
        simp only [blockCoord, Fin.lt_def, Nat.add_lt_add_iff_left]
        exact rowIdx.strictMono hi
    let cEmb : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun j ↦ blockCoord (colBlock j) (colWit j)) fun j₁ j₂ hj ↦
        blockCoord_strictMono_across (colBlock.strictMono hj) (colWit j₁) (colWit j₂)
    refine hA ⟨rEmb, cEmb, fun i j hij ↦ ?_⟩
    have hj : σ i = j := (permMatrix_apply_eq_true σ i j).mp hij
    subst hj
    change A (blockCoord a (rowIdx i)) (blockCoord (colBlock (σ i)) (colWit (σ i))) = true
    simpa using hcolWit (σ i)
  have hsum : T.card = ∑ S ∈ KSets, (T.filter fun b ↦ chooseSig b = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hb ↦ ⟨chooseSig b, hmem_KSets b hb, hb, rfl⟩,
        fun ⟨_, _, hb, _⟩ ↦ hb⟩
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
        hne ((Finset.mem_filter.mp hb₁).2.symm.trans (Finset.mem_filter.mp hb₂).2)
  calc T.card = ∑ S ∈ KSets, (T.filter fun b ↦ chooseSig b = S).card := hsum
    _ ≤ ∑ _S ∈ KSets, (k - 1) := Finset.sum_le_sum hfiber
    _ = KSets.card * (k - 1) := by simp
    _ = (k - 1) * Nat.choose (k ^ 2) k := by
        rw [Finset.card_powersetCard, Finset.card_fin, Nat.mul_comm]

/-- Pigeonhole on wide blocks in a single block column `b`: if `A` avoids `permMatrix σ` for
`σ : Equiv.Perm (Fin k)`, then at most `(k - 1) * Nat.choose (k^2) k` block rows `a` have at least
`k` nonempty columns in block `(a, b)`. -/
private lemma card_wide_blocks_in_col_le {m n k : ℕ} {A : BoolMatrix m n}
    {σ : Equiv.Perm (Fin k)} (hA : A.AvoidsPattern (permMatrix σ))
    (b : Fin (n / k ^ 2)) :
    ((Finset.univ : Finset (Fin (m / k ^ 2))).filter fun a ↦
      k ≤ ((Finset.univ : Finset (Fin (k ^ 2))).filter
        fun j ↦ ∃ i : Fin (k ^ 2), A (blockCoord a i) (blockCoord b j) = true).card).card ≤
      (k - 1) * Nat.choose (k ^ 2) k := by
  classical
  let W := (Finset.univ : Finset (Fin (m / k ^ 2))).filter fun a ↦
    k ≤ ((Finset.univ : Finset (Fin (k ^ 2))).filter
      fun j ↦ ∃ i : Fin (k ^ 2), A (blockCoord a i) (blockCoord b j) = true).card
  let subCols (a : Fin (m / k ^ 2)) : Finset (Fin (k ^ 2)) :=
    (Finset.univ : Finset (Fin (k ^ 2))).filter
      fun j ↦ ∃ i : Fin (k ^ 2), A (blockCoord a i) (blockCoord b j) = true
  have hex : ∀ a : Fin (m / k ^ 2), a ∈ W →
      ∃ S : Finset (Fin (k ^ 2)), S.card = k ∧ S ⊆ subCols a := fun a ha ↦ by
    obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp ha).2
    exact ⟨S, hcard, hsub⟩
  let chooseSig (a : Fin (m / k ^ 2)) : Finset (Fin (k ^ 2)) :=
    if ha : a ∈ W then (hex a ha).choose else ∅
  have hchoose_card : ∀ a ∈ W, (chooseSig a).card = k := fun a ha ↦ by
    simp only [chooseSig, ha, ↓reduceDIte]
    exact (hex a ha).choose_spec.1
  have hchoose_sub : ∀ a ∈ W, chooseSig a ⊆ subCols a := fun a ha ↦ by
    simp only [chooseSig, ha, ↓reduceDIte]
    exact (hex a ha).choose_spec.2
  let KSets := Finset.powersetCard k (Finset.univ : Finset (Fin (k ^ 2)))
  have hmem_KSets : ∀ a ∈ W, chooseSig a ∈ KSets := fun a ha ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hchoose_card a ha⟩
  have hfiber : ∀ S ∈ KSets, (W.filter fun a ↦ chooseSig a = S).card ≤ k - 1 := by
    intro S hS
    by_contra hgt
    have hge : k ≤ (W.filter fun a ↦ chooseSig a = S).card := by omega
    obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hge
    let rowBlock : Fin k ↪o Fin (m / k ^ 2) := F.orderEmbOfFin hF_card
    let colIdx : Fin k ↪o Fin (k ^ 2) := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
    have hF_prop : ∀ i : Fin k, chooseSig (rowBlock i) = S := fun i ↦
      (Finset.mem_filter.mp (hF_sub (Finset.orderEmbOfFin_mem F hF_card i))).2
    have hF_W : ∀ i : Fin k, rowBlock i ∈ W := fun i ↦
      (Finset.mem_filter.mp (hF_sub (Finset.orderEmbOfFin_mem F hF_card i))).1
    have hwit : ∀ i : Fin k, ∃ r : Fin (k ^ 2),
        A (blockCoord (rowBlock i) r) (blockCoord b (colIdx (σ i))) = true := by
      intro i
      have hmemS : colIdx (σ i) ∈ S := Finset.orderEmbOfFin_mem S _ (σ i)
      rw [← hF_prop i] at hmemS
      exact (Finset.mem_filter.mp (hchoose_sub (rowBlock i) (hF_W i) hmemS)).2
    choose rowWit hrowWit using hwit
    let rEmb : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun i ↦ blockCoord (rowBlock i) (rowWit i)) fun i₁ i₂ hi ↦
        blockCoord_strictMono_across (rowBlock.strictMono hi) (rowWit i₁) (rowWit i₂)
    let cEmb : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun j ↦ blockCoord b (colIdx j)) fun j₁ j₂ hj ↦ by
        simp only [blockCoord, Fin.lt_def, Nat.add_lt_add_iff_left]
        exact colIdx.strictMono hj
    refine hA ⟨rEmb, cEmb, fun i j hij ↦ ?_⟩
    have hj : σ i = j := (permMatrix_apply_eq_true σ i j).mp hij
    subst hj
    exact hrowWit i
  have hsum : W.card = ∑ S ∈ KSets, (W.filter fun a ↦ chooseSig a = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ha ↦ ⟨chooseSig a, hmem_KSets a ha, ha, rfl⟩,
        fun ⟨_, _, ha, _⟩ ↦ ha⟩
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
        hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  calc W.card = ∑ S ∈ KSets, (W.filter fun a ↦ chooseSig a = S).card := hsum
    _ ≤ ∑ _S ∈ KSets, (k - 1) := Finset.sum_le_sum hfiber
    _ = KSets.card * (k - 1) := by simp
    _ = (k - 1) * Nat.choose (k ^ 2) k := by
        rw [Finset.card_powersetCard, Finset.card_fin, Nat.mul_comm]

/-- **Füredi–Hajnal theorem** (Marcus–Tardos 2004): any `m × n` Boolean matrix avoiding a `k × k`
permutation matrix `permMatrix σ` has weight at most `furediHajnalConst k * (m + n)`. -/
theorem weight_le_furediHajnal_of_avoids_permMatrix {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∀ {m n : ℕ} (A : BoolMatrix m n),
      A.AvoidsPattern (permMatrix σ) → A.weight ≤ furediHajnalConst k * (m + n) := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk : k = 0 := by omega
    subst hk
    intro m n A hA
    exfalso
    exact hA ⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ Fin.elim0 i),
      OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ Fin.elim0 i), fun i ↦ Fin.elim0 i⟩
  · intro m n A hA
    have hw : A.weight = 0 := (weight_eq_zero_iff A).mpr fun i j ↦
      avoidsPattern_permMatrix_one_eq_false hA i j
    rw [hw]
    exact Nat.zero_le _
  · intro m n A hA
    induction hmn : m + n using Nat.strong_induction_on generalizing m n with
    | ind s ih =>
      by_cases hs : s = 0
      · have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hm0 hn0
        have hw : A.weight ≤ 0 * 0 := A.weight_le_mul
        omega
      · have hsplit := weight_le_block_five_way hk2 A
        dsimp only at hsplit
        set t := k ^ 2
        have ht_gt : 1 < t := by dsimp [t]; nlinarith
        have hB_av : (A.contractBlocks t).AvoidsPattern (permMatrix σ) :=
          avoids_permMatrix_contractBlocks t hA
        have hlt_sum : m / t + n / t < s := by
          by_cases hm0 : m = 0
          · have hn_pos : 0 < n := by omega
            have hm_div : m / t = 0 := by simp [hm0]
            have hn_lt : n / t < n := Nat.div_lt_self hn_pos ht_gt
            omega
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hm_lt : m / t < m := Nat.div_lt_self hm_pos ht_gt
            have hn_le : n / t ≤ n := Nat.div_le_self n t
            omega
        have hB_wt : (A.contractBlocks t).weight ≤
            furediHajnalConst k * (m / t + n / t) :=
          ih (m / t + n / t) hlt_sum (A.contractBlocks t) hB_av rfl
        let wideBlocks := (Finset.univ : Finset (Fin (m / t) × Fin (n / t))).filter fun q ↦
          k ≤ ((Finset.univ : Finset (Fin t)).filter
            fun j ↦ ∃ i : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true).card
        let tallBlocks := (Finset.univ : Finset (Fin (m / t) × Fin (n / t))).filter fun q ↦
          k ≤ ((Finset.univ : Finset (Fin t)).filter
            fun i ↦ ∃ j : Fin t, A (blockCoord q.1 i) (blockCoord q.2 j) = true).card
        have htall_le : tallBlocks.card ≤ (m / t) * ((k - 1) * Nat.choose t k) := by
          have hpart : tallBlocks = (Finset.univ : Finset (Fin (m / t))).biUnion fun a ↦
              ((Finset.univ : Finset (Fin (n / t))).filter fun b ↦
                k ≤ ((Finset.univ : Finset (Fin t)).filter
                  fun i ↦ ∃ j : Fin t, A (blockCoord a i) (blockCoord b j) = true).card).map
                ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
            ext q
            simp only [tallBlocks, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
              Finset.mem_filter, true_and]
            exact ⟨fun hq ↦ ⟨q.1, q.2, hq, Prod.eta q⟩,
              fun ⟨a, b, hab, hq⟩ ↦ by subst hq; exact hab⟩
          rw [hpart]
          calc ((Finset.univ : Finset (Fin (m / t))).biUnion _).card
              ≤ ∑ a : Fin (m / t),
                  (((Finset.univ : Finset (Fin (n / t))).filter fun b ↦
                    k ≤ ((Finset.univ : Finset (Fin t)).filter
                      fun i ↦ ∃ j : Fin t, A (blockCoord a i) (blockCoord b j) = true).card).map
                    ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card :=
                Finset.card_biUnion_le
            _ = ∑ a : Fin (m / t),
                  ((Finset.univ : Finset (Fin (n / t))).filter fun b ↦
                    k ≤ ((Finset.univ : Finset (Fin t)).filter fun i ↦
                      ∃ j : Fin t, A (blockCoord a i) (blockCoord b j) = true).card).card := by
                simp
            _ ≤ ∑ _a : Fin (m / t), (k - 1) * Nat.choose t k :=
                Finset.sum_le_sum fun a _ ↦ card_tall_blocks_in_row_le hA a
            _ = (m / t) * ((k - 1) * Nat.choose t k) := by simp
        have hwide_le : wideBlocks.card ≤ (n / t) * ((k - 1) * Nat.choose t k) := by
          have hpart : wideBlocks = (Finset.univ : Finset (Fin (n / t))).biUnion fun b ↦
              ((Finset.univ : Finset (Fin (m / t))).filter fun a ↦
                k ≤ ((Finset.univ : Finset (Fin t)).filter
                  fun j ↦ ∃ i : Fin t, A (blockCoord a i) (blockCoord b j) = true).card).map
                ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
            ext q
            simp only [wideBlocks, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
              Finset.mem_filter, true_and]
            exact ⟨fun hq ↦ ⟨q.2, q.1, hq, Prod.eta q⟩,
              fun ⟨b, a, hab, hq⟩ ↦ by subst hq; exact hab⟩
          rw [hpart]
          calc ((Finset.univ : Finset (Fin (n / t))).biUnion _).card
              ≤ ∑ b : Fin (n / t),
                  (((Finset.univ : Finset (Fin (m / t))).filter fun a ↦
                    k ≤ ((Finset.univ : Finset (Fin t)).filter
                      fun j ↦ ∃ i : Fin t, A (blockCoord a i) (blockCoord b j) = true).card).map
                    ⟨fun a ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card :=
                Finset.card_biUnion_le
            _ = ∑ b : Fin (n / t),
                  ((Finset.univ : Finset (Fin (m / t))).filter fun a ↦
                    k ≤ ((Finset.univ : Finset (Fin t)).filter fun j ↦
                      ∃ i : Fin t, A (blockCoord a i) (blockCoord b j) = true).card).card := by
                simp
            _ ≤ ∑ _b : Fin (n / t), (k - 1) * Nat.choose t k :=
                Finset.sum_le_sum fun b _ ↦ card_wide_blocks_in_col_le hA b
            _ = (n / t) * ((k - 1) * Nat.choose t k) := by simp
        let K := t * (k - 1) * Nat.choose t k + (t - 1)
        have hfH_eq : furediHajnalConst k = t * K := by
          have hnle : ¬ k ≤ 1 := by omega
          simp only [furediHajnalConst, hnle, ↓reduceIte, K, t, mul_assoc]
        have hblocks_wt : (tallBlocks.card + wideBlocks.card) * t ^ 2 ≤
            (m + n) * (t * (k - 1) * Nat.choose t k) := by
          have hm_mul : (m / t) * t ≤ m := Nat.div_mul_le_self m t
          have hn_mul : (n / t) * t ≤ n := Nat.div_mul_le_self n t
          calc (tallBlocks.card + wideBlocks.card) * t ^ 2
              ≤ ((m / t) * ((k - 1) * Nat.choose t k) +
                  (n / t) * ((k - 1) * Nat.choose t k)) * t ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.add_le_add htall_le hwide_le)
            _ = ((m / t) * t + (n / t) * t) * (t * (k - 1) * Nat.choose t k) := by ring
            _ ≤ (m + n) * (t * (k - 1) * Nat.choose t k) :=
                Nat.mul_le_mul_right _ (Nat.add_le_add hm_mul hn_mul)
        have hrem_wt : (tallBlocks.card + wideBlocks.card) * t ^ 2 + (t - 1) * (n + m) ≤
            K * (m + n) := by
          calc (tallBlocks.card + wideBlocks.card) * t ^ 2 + (t - 1) * (n + m)
              ≤ (m + n) * (t * (k - 1) * Nat.choose t k) + (t - 1) * (n + m) :=
                Nat.add_le_add_right hblocks_wt _
            _ = K * (m + n) := by dsimp [K]; ring
        have hcore_wt : (A.contractBlocks t).weight * (k - 1) ^ 2 ≤
            K * (k - 1) ^ 2 * (m + n) := by
          have hm_mul : t * (m / t) ≤ m := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self m t
          have hn_mul : t * (n / t) ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self n t
          calc (A.contractBlocks t).weight * (k - 1) ^ 2
              ≤ (furediHajnalConst k * (m / t + n / t)) * (k - 1) ^ 2 :=
                Nat.mul_le_mul_right _ hB_wt
            _ = K * (k - 1) ^ 2 * (t * (m / t) + t * (n / t)) := by rw [hfH_eq]; ring
            _ ≤ K * (k - 1) ^ 2 * (m + n) :=
                Nat.mul_le_mul_left _ (Nat.add_le_add hm_mul hn_mul)
        have hsq_le : (k - 1) ^ 2 + 1 ≤ t := by
          dsimp [t]
          have h1 : (k - 1) ^ 2 ≤ (k - 1) * k := by
            rw [sq]
            exact Nat.mul_le_mul_left (k - 1) (Nat.sub_le k 1)
          have h2 : (k - 1) * k + k = k ^ 2 := by
            cases k with
            | zero => omega
            | succ k' => simp [sq]; ring
          omega
        calc A.weight
            ≤ (A.contractBlocks t).weight * (k - 1) ^ 2 +
                ((tallBlocks.card + wideBlocks.card) * t ^ 2 + (t - 1) * (n + m)) := by
              simpa only [add_assoc] using hsplit
          _ ≤ K * (k - 1) ^ 2 * (m + n) + K * (m + n) := Nat.add_le_add hcore_wt hrem_wt
          _ = K * ((k - 1) ^ 2 + 1) * (m + n) := by ring
          _ ≤ K * t * (m + n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq_le)
          _ = furediHajnalConst k * (m + n) := by rw [hfH_eq]; ring
          _ = furediHajnalConst k * s := by rw [hmn]

end FurediHajnal

section KlazarReduction

/-- Pad an `m × n` Boolean matrix into a larger `M × N` Boolean matrix with `false` outside
`[0, m) × [0, n)`. -/
def padMatrix {m n M N : ℕ} (_hm : m ≤ M) (_hn : n ≤ N) (A : BoolMatrix m n) :
    BoolMatrix M N :=
  fun i j ↦
    if hi : i.val < m then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else false
    else false

theorem padMatrix_injective {m n M N : ℕ} (hm : m ≤ M) (hn : n ≤ N) :
    Function.Injective (padMatrix (m := m) (n := n) hm hn) := by
  intro A B h
  ext i j
  have h1 := congrFun (congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
    ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
  simpa only [padMatrix, i.isLt, j.isLt, ↓reduceDIte] using h1

/-- Padding with `false` preserves avoidance of any permutation matrix `permMatrix σ`. -/
theorem avoids_permMatrix_padMatrix {m n M N k : ℕ} (hm : m ≤ M) (hn : n ≤ N)
    {A : BoolMatrix m n} {σ : Equiv.Perm (Fin k)}
    (hA : A.AvoidsPattern (permMatrix σ)) :
    (padMatrix hm hn A).AvoidsPattern (permMatrix σ) := by
  rintro ⟨r, c, hrc⟩
  have hr_lt : ∀ i : Fin k, (r i).val < m := fun i ↦ by
    have h1 := hrc i (σ i) ((permMatrix_apply_eq_true σ i (σ i)).mpr rfl)
    dsimp only [padMatrix] at h1
    split_ifs at h1 with hi
    exact hi
  have hc_lt : ∀ j : Fin k, (c j).val < n := fun j ↦ by
    have h1 := hrc (σ.symm j) j ((permMatrix_apply_eq_true σ (σ.symm j) j).mpr (by simp))
    dsimp only [padMatrix] at h1
    split_ifs at h1 with hi hj
    exact hj
  let r' : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(r i).val, hr_lt i⟩) fun i₁ i₂ hi ↦ r.strictMono hi
  let c' : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨(c j).val, hc_lt j⟩) fun j₁ j₂ hj ↦ c.strictMono hj
  refine hA ⟨r', c', fun i j hij ↦ ?_⟩
  have h1 := hrc i j hij
  dsimp only [padMatrix] at h1
  change A ⟨(r i).val, hr_lt i⟩ ⟨(c j).val, hc_lt j⟩ = true
  simpa only [hr_lt i, hc_lt j, ↓reduceDIte] using h1

/-- **Klazar's $2 \times 2$ block-contraction bound**: the number of `(2^m) × (2^m)` Boolean
matrices avoiding `permMatrix σ` is at most `(256 ^ furediHajnalConst k) ^ (2 * 2^m)`. -/
theorem card_avoids_permMatrix_pow_two_le {k : ℕ} (σ : Equiv.Perm (Fin k)) (m : ℕ) :
    ((Finset.univ : Finset (BoolMatrix (2 ^ m) (2 ^ m))).filter
      fun A ↦ A.AvoidsPattern (permMatrix σ)).card ≤
      (256 ^ furediHajnalConst k) ^ (2 * 2 ^ m) := by
  classical
  induction m with
  | zero =>
    calc ((Finset.univ : Finset (BoolMatrix (2 ^ 0) (2 ^ 0))).filter
          fun A ↦ A.AvoidsPattern (permMatrix σ)).card
        ≤ (Finset.univ : Finset (BoolMatrix (2 ^ 0) (2 ^ 0))).card := Finset.card_filter_le _ _
      _ = 2 ^ ((2 ^ 0) * (2 ^ 0)) := by simp [Fintype.card_pi]
      _ = 2 := by norm_num
      _ ≤ (256 ^ furediHajnalConst k) ^ (2 * 2 ^ 0) := by
          have hpos : 0 < furediHajnalConst k := furediHajnalConst_pos k
          calc 2 ≤ 256 := by decide
            _ ≤ 256 ^ furediHajnalConst k := Nat.le_self_pow hpos.ne' 256
            _ ≤ (256 ^ furediHajnalConst k) ^ (2 * 2 ^ 0) :=
                Nat.le_self_pow (by decide) _
  | succ m ih =>
    let c := furediHajnalConst k
    let S (M : ℕ) : Finset (BoolMatrix M M) :=
      Finset.univ.filter fun A ↦ A.AvoidsPattern (permMatrix σ)
    have hpow_eq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    let N := 2 ^ m
    have hdiv_eq : 2 ^ (m + 1) / 2 = N := by rw [hpow_eq]; omega
    let contractN (A : BoolMatrix (2 ^ (m + 1)) (2 ^ (m + 1))) : BoolMatrix N N :=
      fun a b ↦ (A.contractBlocks 2) (a.cast hdiv_eq.symm) (b.cast hdiv_eq.symm)
    have hcontractN_av : ∀ A ∈ S (2 ^ (m + 1)), contractN A ∈ S N := by
      intro A hA
      rw [Finset.mem_filter] at hA ⊢
      refine ⟨Finset.mem_univ _, fun ⟨r, c', hrc⟩ ↦ ?_⟩
      have hB := avoids_permMatrix_contractBlocks 2 hA.2
      refine hB ⟨OrderEmbedding.ofStrictMono (fun i ↦ (r i).cast hdiv_eq.symm)
          (fun _ _ h ↦ r.strictMono h),
        OrderEmbedding.ofStrictMono (fun j ↦ (c' j).cast hdiv_eq.symm)
          (fun _ _ h ↦ c'.strictMono h),
        fun i j hij ↦ hrc i j hij⟩
    have hsum_part : (S (2 ^ (m + 1))).card =
        ∑ B ∈ S N, ((S (2 ^ (m + 1))).filter fun A ↦ contractN A = B).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext A
        simp only [Finset.mem_biUnion]
        exact ⟨fun hA ↦ ⟨contractN A, hcontractN_av A hA, Finset.mem_filter.mpr ⟨hA, rfl⟩⟩,
          fun ⟨_, _, hA⟩ ↦ (Finset.mem_filter.mp hA).1⟩
      · intro B₁ _ B₂ _ hne
        exact Finset.disjoint_left.mpr fun A hA₁ hA₂ ↦
          hne ((Finset.mem_filter.mp hA₁).2.symm.trans (Finset.mem_filter.mp hA₂).2)
    have hfiber_le : ∀ B ∈ S N,
        ((S (2 ^ (m + 1))).filter fun A ↦ contractN A = B).card ≤
          16 ^ (2 * c * N) := by
      intro B hB
      have hB_av : B.AvoidsPattern (permMatrix σ) := (Finset.mem_filter.mp hB).2
      have hB_wt : B.weight ≤ 2 * c * N := by
        have hfh := weight_le_furediHajnal_of_avoids_permMatrix σ B hB_av
        dsimp only [c, N] at hfh ⊢
        calc B.weight ≤ furediHajnalConst k * (2 ^ m + 2 ^ m) := hfh
          _ = 2 * furediHajnalConst k * 2 ^ m := by ring
      let activeQ := (Finset.univ : Finset (Fin N × Fin N)).filter fun q ↦ B q.1 q.2 = true
      have hactive_card : activeQ.card ≤ 2 * c * N := by simpa [activeQ, weight] using hB_wt
      let restrictToActive (A : BoolMatrix (2 ^ (m + 1)) (2 ^ (m + 1))) :
          activeQ → BoolMatrix 2 2 :=
        fun q i j ↦ A (blockCoord (q.val.1.cast hdiv_eq.symm) i)
          (blockCoord (q.val.2.cast hdiv_eq.symm) j)
      have hinj : Set.InjOn restrictToActive
          ((S (2 ^ (m + 1))).filter fun A ↦ contractN A = B : Set _) := by
        intro A₁ hA₁ A₂ hA₂ heq
        have hC₁ : contractN A₁ = B := (Finset.mem_filter.mp hA₁).2
        have hC₂ : contractN A₂ = B := (Finset.mem_filter.mp hA₂).2
        ext x y
        let a : Fin N := ⟨x.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
        let b : Fin N := ⟨y.val / 2, (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by omega)⟩
        let i : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
        let j : Fin 2 := ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩
        have hx : blockCoord (a.cast hdiv_eq.symm) i = x := Fin.ext <| by
          change (x.val / 2) * 2 + x.val % 2 = x.val; omega
        have hy : blockCoord (b.cast hdiv_eq.symm) j = y := Fin.ext <| by
          change (y.val / 2) * 2 + y.val % 2 = y.val; omega
        by_cases hBq : B a b = true
        · have hq : (a, b) ∈ activeQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBq⟩
          have h12 := congrFun (congrFun (congrFun heq ⟨(a, b), hq⟩) i) j
          simpa only [restrictToActive, hx, hy] using h12
        · have hBf : B a b = false := Bool.eq_false_iff.mpr hBq
          have hfalse₁ : (A₁.contractBlocks 2) (a.cast hdiv_eq.symm) (b.cast hdiv_eq.symm) =
              false := by
            change contractN A₁ a b = false
            rw [hC₁, hBf]
          have hfalse₂ : (A₂.contractBlocks 2) (a.cast hdiv_eq.symm) (b.cast hdiv_eq.symm) =
              false := by
            change contractN A₂ a b = false
            rw [hC₂, hBf]
          have hf1 : A₁ x y = false := by
            by_contra ht
            have htrue : A₁ (blockCoord (a.cast hdiv_eq.symm) i)
                (blockCoord (b.cast hdiv_eq.symm) j) = true := by
              rw [hx, hy]; exact Bool.eq_true_of_not_eq_false ht
            have hc1 : (A₁.contractBlocks 2) (a.cast hdiv_eq.symm) (b.cast hdiv_eq.symm) =
                true :=
              (contractBlocks_apply_eq_true A₁ _ _).mpr ⟨i, j, htrue⟩
            rw [hfalse₁] at hc1; cases hc1
          have hf2 : A₂ x y = false := by
            by_contra ht
            have htrue : A₂ (blockCoord (a.cast hdiv_eq.symm) i)
                (blockCoord (b.cast hdiv_eq.symm) j) = true := by
              rw [hx, hy]; exact Bool.eq_true_of_not_eq_false ht
            have hc2 : (A₂.contractBlocks 2) (a.cast hdiv_eq.symm) (b.cast hdiv_eq.symm) =
                true :=
              (contractBlocks_apply_eq_true A₂ _ _).mpr ⟨i, j, htrue⟩
            rw [hfalse₂] at hc2; cases hc2
          rw [hf1, hf2]
      calc ((S (2 ^ (m + 1))).filter fun A ↦ contractN A = B).card
          ≤ (Finset.univ : Finset (activeQ → BoolMatrix 2 2)).card :=
            Finset.card_le_card_of_injOn restrictToActive
              (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = (2 ^ 4) ^ activeQ.card := by simp [Fintype.card_pi]
        _ = 16 ^ activeQ.card := by norm_num
        _ ≤ 16 ^ (2 * c * N) := Nat.pow_le_pow_right (by decide : 1 ≤ 16) hactive_card
    calc (S (2 ^ (m + 1))).card
        = ∑ B ∈ S N, ((S (2 ^ (m + 1))).filter fun A ↦ contractN A = B).card := hsum_part
      _ ≤ ∑ _B ∈ S N, 16 ^ (2 * c * N) := Finset.sum_le_sum hfiber_le
      _ = (S N).card * 16 ^ (2 * c * N) := by simp
      _ ≤ (256 ^ c) ^ (2 * N) * 16 ^ (2 * c * N) := Nat.mul_le_mul_right _ ih
      _ = (256 ^ c) ^ (2 * N) * (16 ^ c) ^ (2 * N) := by
          rw [← pow_mul, ← pow_mul, show c * (2 * N) = 2 * c * N by ring]
      _ ≤ (256 ^ c) ^ (2 * N) * (256 ^ c) ^ (2 * N) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.pow_le_pow_left (by decide : 16 ≤ 256) c) _)
      _ = (256 ^ c) ^ (2 * 2 ^ (m + 1)) := by
          rw [← pow_add, show 2 * N + 2 * N = 2 * 2 ^ (m + 1) by dsimp [N]; ring]

/-- Every `n × n` Boolean matrix avoiding `permMatrix σ` pads injectively into the next
power-of-two size `2 ^ m × 2 ^ m` (`n ≤ 2 ^ m < 2 * n`), yielding the square matrix exponential
bound `|S_n(σ)| ≤ (256 ^ (4 * furediHajnalConst k)) ^ n`. -/
theorem card_avoids_permMatrix_square_le {k : ℕ} (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    ((Finset.univ : Finset (BoolMatrix n n)).filter
      fun A ↦ A.AvoidsPattern (permMatrix σ)).card ≤
      (256 ^ (4 * furediHajnalConst k)) ^ n := by
  classical
  by_cases hn : n = 0
  · subst hn
    exact (Finset.card_filter_le _ _).trans (by simp)
  · let m := Nat.log 2 n + 1
    have hlt_pow : n < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hle_pow : n ≤ 2 ^ m := hlt_pow.le
    have hpow_le_two_n : 2 ^ m ≤ 2 * n := by
      have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
      change 2 ^ (Nat.log 2 n + 1) ≤ 2 * n
      rw [pow_succ']
      omega
    let S_n := (Finset.univ : Finset (BoolMatrix n n)).filter
      fun A ↦ A.AvoidsPattern (permMatrix σ)
    let S_pow := (Finset.univ : Finset (BoolMatrix (2 ^ m) (2 ^ m))).filter
      fun A ↦ A.AvoidsPattern (permMatrix σ)
    have hle_pow_card : S_n.card ≤ S_pow.card :=
      Finset.card_le_card_of_injOn (padMatrix hle_pow hle_pow)
        (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          avoids_permMatrix_padMatrix hle_pow hle_pow (Finset.mem_filter.mp hA).2⟩)
        fun _ _ _ _ h ↦ padMatrix_injective hle_pow hle_pow h
    have hpow_bound := card_avoids_permMatrix_pow_two_le σ m
    calc S_n.card ≤ S_pow.card := hle_pow_card
      _ ≤ (256 ^ furediHajnalConst k) ^ (2 * 2 ^ m) := hpow_bound
      _ ≤ (256 ^ furediHajnalConst k) ^ (4 * n) :=
          Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by decide)) (by omega)
      _ = (256 ^ (4 * furediHajnalConst k)) ^ n := by
          rw [← pow_mul, ← pow_mul, show furediHajnalConst k * (4 * n) =
            4 * furediHajnalConst k * n by ring]

end KlazarReduction

end BoolMatrix

end PatternPerm

section MarcusTardos

open PatternPerm

namespace Equiv.Perm

/-- Explicit Stanley–Wilf / Marcus–Tardos constant for a pattern `v : PatternPerm`, satisfying
`#({ω : Equiv.Perm (Fin n) | ω.AvoidsPattern v}) ≤ (marcusTardosConst v) ^ n` for all `n`. -/
def marcusTardosConst (v : PatternPerm) : ℕ :=
  256 ^ (4 * BoolMatrix.furediHajnalConst v.size)

theorem marcusTardosConst_pos (v : PatternPerm) : 0 < marcusTardosConst v := by
  unfold marcusTardosConst
  positivity

/-- **Marcus–Tardos theorem** (2004): for any classical pattern `v : PatternPerm` and every `n : ℕ`,
the number of permutations `ω : Equiv.Perm (Fin n)` avoiding `v` is at most
`(marcusTardosConst v) ^ n`. -/
theorem card_avoidsPattern_le (v : PatternPerm) (n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ω ↦ ω.AvoidsPattern v).card ≤
      (marcusTardosConst v) ^ n := by
  classical
  let S_perm := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ω ↦ ω.AvoidsPattern v
  let S_mat := (Finset.univ : Finset (BoolMatrix n n)).filter
    fun A ↦ A.AvoidsPattern (BoolMatrix.permMatrix v.perm)
  have hle : S_perm.card ≤ S_mat.card :=
    Finset.card_le_card_of_injOn BoolMatrix.permMatrix
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (BoolMatrix.avoidsPattern_permMatrix_iff ω v).mpr (Finset.mem_filter.mp hω).2⟩)
      fun _ _ _ _ h ↦ BoolMatrix.permMatrix_injective h
  exact hle.trans (BoolMatrix.card_avoids_permMatrix_square_le v.perm n)

end Equiv.Perm

namespace PatternPerm

/-- **Stanley–Wilf exponential bound** (Marcus–Tardos 2004): for every classical pattern `v`,
there exists a positive constant `C : ℝ` (`1 ≤ C`) such that for all `n : ℕ`, the cardinality of
`v`-avoiding permutations in `Equiv.Perm (Fin n)` is at most `C ^ n`. -/
theorem exists_card_avoids_le (v : PatternPerm) :
    ∃ C : ℝ, (0 : ℝ) < C ∧ ∀ n : ℕ,
      (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun ω ↦ ω.AvoidsPattern v).card : ℝ) ≤
        C ^ n := by
  refine ⟨(Equiv.Perm.marcusTardosConst v : ℝ),
    Nat.cast_pos.mpr (Equiv.Perm.marcusTardosConst_pos v), fun n ↦ ?_⟩
  exact_mod_cast Equiv.Perm.card_avoidsPattern_le v n

end PatternPerm

section Witnesses

/-- Concrete base witness: avoiding pattern `1` leaves exactly `1` permutation of length `0` and
`0` permutations of positive length `n ≥ 1`. -/
theorem Equiv.Perm.card_avoidsPattern_perm1 (n : ℕ) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      fun ω ↦ ω.AvoidsPattern PatternPerm.perm1).card = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    have heq : (Finset.univ : Finset (Equiv.Perm (Fin 0))).filter
        (fun ω ↦ ω.AvoidsPattern PatternPerm.perm1) = Finset.univ := by
      ext ω
      simp
    rw [heq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have heq : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun ω ↦ ω.AvoidsPattern PatternPerm.perm1) = ∅ := by
      ext ω
      simp [Equiv.Perm.containsPattern_perm1_iff, hpos]
    rw [heq, Finset.card_empty]

/-- Concrete witness on `S_4`: exactly `1` permutation (`4321`) avoids `12`, matching the
exponential Marcus–Tardos bound. -/
theorem Equiv.Perm.card_avoidsPattern_perm12_fin4 :
    ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
      fun ω ↦ ω.AvoidsPattern PatternPerm.perm12).card = 1 ∧
    ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
      fun ω ↦ ω.AvoidsPattern PatternPerm.perm12).card ≤
      (Equiv.Perm.marcusTardosConst PatternPerm.perm12) ^ 4 := by
  refine ⟨by decide, Equiv.Perm.card_avoidsPattern_le PatternPerm.perm12 4⟩

/-- Concrete Füredi–Hajnal witness: the `4 × 4` permutation matrix of `1234` avoids `21` and has
weight `4 ≤ furediHajnalConst 2 * (4 + 4)`. -/
theorem PatternPerm.BoolMatrix.furediHajnal_witness_perm21 :
    (BoolMatrix.permMatrix (1 : Equiv.Perm (Fin 4))).AvoidsPattern
      (BoolMatrix.permMatrix PatternPerm.perm21.perm) ∧
    (BoolMatrix.permMatrix (1 : Equiv.Perm (Fin 4))).weight = 4 ∧
    (BoolMatrix.permMatrix (1 : Equiv.Perm (Fin 4))).weight ≤
      BoolMatrix.furediHajnalConst 2 * (4 + 4) := by
  have hav : (BoolMatrix.permMatrix (1 : Equiv.Perm (Fin 4))).AvoidsPattern
      (BoolMatrix.permMatrix PatternPerm.perm21.perm) := by
    rw [BoolMatrix.avoidsPattern_permMatrix_iff]
    decide
  refine ⟨hav, by decide,
    BoolMatrix.weight_le_furediHajnal_of_avoids_permMatrix PatternPerm.perm21.perm _ hav⟩

end Witnesses

end MarcusTardos
