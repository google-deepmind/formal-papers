module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

/-!
# Tuscan Arrays, Florentine Arrays, and Modular Shift Coincidences

Foundational definitions, transport lemmas, row-count extrema, and modular shift coincidence
bounds for Tuscan and Florentine arrays:

1. **Tuscan and Florentine array predicates**:
   `PaperLib.FlorentineArray.IsTuscanArray`, `PaperLib.FlorentineArray.IsCircularTuscanArray`,
   `PaperLib.FlorentineArray.IsFlorentineArray`,
   `PaperLib.FlorentineArray.IsCircularFlorentineArray`,
   `PaperLib.FlorentineArray.IsTuscanSquare`, `PaperLib.FlorentineArray.IsFlorentineSquare`,
   together with their definitional unfolding equations, monotonicity in the separation parameter
   `k`, circular-to-noncircular implication, row-embedding and symbol-equivalence transport, and
   automatic row injectivity for `2 ≤ n`.
2. **Maximum row counts $F(n)$ and $F_c(n)$**:
   `PaperLib.FlorentineArray.florentineMaxRows` ($F(n)$) and
   `PaperLib.FlorentineArray.circularFlorentineMaxRows` ($F_c(n)$), existence of extremal arrays
   (`PaperLib.FlorentineArray.exists_isFlorentineArray_florentineMaxRows`,
   `PaperLib.FlorentineArray.exists_isCircularFlorentineArray_circularFlorentineMaxRows`),
   elimination of explicit row injectivity for `2 ≤ n`, `F_c(n) ≤ F(n)`, and `ZMod n` permutation
   extraction.
3. **Modular shift coincidence bound**:
   `PaperLib.FlorentineArray.rowZMod`, `PaperLib.FlorentineArray.rowPerm`,
   `PaperLib.FlorentineArray.numEqShiftFinset` ($\mathcal{N}^l_{(i, j)}$), and
   `PaperLib.FlorentineArray.card_numEqShiftFinset_le_two` ($|\mathcal{N}^l_{(i, j)}| \le 2$ for
   distinct rows $i \neq j$).

## Main definitions

* `PaperLib.FlorentineArray.IsTuscanArray`, `PaperLib.FlorentineArray.IsCircularTuscanArray`:
  Tuscan-$k$ and circular Tuscan-$k$ array predicates.
* `PaperLib.FlorentineArray.IsFlorentineArray`,
  `PaperLib.FlorentineArray.IsCircularFlorentineArray`,
  `PaperLib.FlorentineArray.IsTuscanSquare`, `PaperLib.FlorentineArray.IsFlorentineSquare`:
  Florentine array and square predicates.
* `PaperLib.FlorentineArray.florentineMaxRows`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows`:
  maximum numbers of distinct rows $F(n)$ and $F_c(n)$.
* `PaperLib.FlorentineArray.zmodEquivFin`, `PaperLib.FlorentineArray.rowZMod`,
  `PaperLib.FlorentineArray.rowPerm`, `PaperLib.FlorentineArray.numEqShiftFinset`:
  canonical `ZMod n ≃ Fin n` equivalence, row permutations on `ZMod n`, and modular shift
  coincidence set $\mathcal{N}^l_{(i, j)}$.

## Main results

* `PaperLib.FlorentineArray.IsTuscanArray.mono`,
  `PaperLib.FlorentineArray.IsCircularTuscanArray.mono`,
  `PaperLib.FlorentineArray.IsCircularTuscanArray.isTuscanArray`,
  `PaperLib.FlorentineArray.IsCircularFlorentineArray.isFlorentineArray`,
  `PaperLib.FlorentineArray.isFlorentineArray_iff`,
  `PaperLib.FlorentineArray.IsFlorentineArray.comp_row`,
  `PaperLib.FlorentineArray.IsCircularFlorentineArray.comp_row`,
  `PaperLib.FlorentineArray.IsFlorentineArray.congr_symm`,
  `PaperLib.FlorentineArray.IsCircularFlorentineArray.congr_symm`,
  `PaperLib.FlorentineArray.IsFlorentineArray.injective_rows`,
  `PaperLib.FlorentineArray.IsCircularFlorentineArray.injective_rows`:
  structural properties, transport, and automatic row distinctness for `2 ≤ n`.
* `PaperLib.FlorentineArray.exists_isFlorentineArray_florentineMaxRows`,
  `PaperLib.FlorentineArray.exists_isCircularFlorentineArray_circularFlorentineMaxRows`,
  `PaperLib.FlorentineArray.le_florentineMaxRows`,
  `PaperLib.FlorentineArray.le_circularFlorentineMaxRows`,
  `PaperLib.FlorentineArray.florentineMaxRows_le_of_forall`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_le_of_forall`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_le_florentineMaxRows`,
  `PaperLib.FlorentineArray.florentineMaxRows_eq_sSup_of_two_le`,
  `PaperLib.FlorentineArray.circularFlorentineMaxRows_eq_sSup_of_two_le`,
  `PaperLib.FlorentineArray.exists_isFlorentineArray_zmod`:
  extremal row-count existence, bounds, and `ZMod n` realization.
* `PaperLib.FlorentineArray.injective_rowPerm`,
  `PaperLib.FlorentineArray.card_numEqShiftFinset_swap`,
  `PaperLib.FlorentineArray.card_numEqShiftFinset_le_two`:
  injectivity of induced row permutations and the $|\mathcal{N}^l_{(i, j)}| \le 2$ bound.

## References

* T. Etzion, S. W. Golomb, and H. Taylor, *Tuscan-$K$ squares*, Advances in Applied Mathematics
  **10** (1989), 164–174. doi:10.1016/0196-8858(89)90009-2
* S. W. Golomb and H. Taylor, *Constructions and properties of Costas arrays*, Proceedings of the
  IEEE **72** (1984), 1143–1163. doi:10.1109/proc.1984.12994
* C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman
  and Hall/CRC, Boca Raton, FL, 2006. doi:10.1201/9781420010541
* Dan Zhang, Staal A. Vinterbo, *A New Family of Perfect Polyphase Sequences with Low
  Cross-Correlation*, arXiv:2308.04837 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FlorentineArray

/-! ### Tuscan and Florentine Array Predicates -/

section ArrayDefs

variable {m n : ℕ} {α : Type*}

/-- An `m × n` array `C` over symbol type `α` is a *Tuscan-`k` array* if each row is a bijection
onto `α` and for every horizontal step `1 ≤ t ≤ k` and pair of symbols `(a, b)`, there is at most
one row in which `b` occurs `t` steps to the right of `a`. -/
def IsTuscanArray (k : ℕ) (C : Fin m → Fin n → α) : Prop :=
  (∀ i : Fin m, Function.Bijective (C i)) ∧
  ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c₁ c₂ : Fin n⦄ ⦃t : ℕ⦄, 1 ≤ t → t ≤ k →
    ∀ (h₁ : c₁.val + t < n) (h₂ : c₂.val + t < n),
      C i₁ c₁ = C i₂ c₂ → C i₁ ⟨c₁.val + t, h₁⟩ = C i₂ ⟨c₂.val + t, h₂⟩ → i₁ = i₂

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.IsTuscanArray`. -/
theorem isTuscanArray_def (k : ℕ) (C : Fin m → Fin n → α) :
    IsTuscanArray k C =
      ((∀ i : Fin m, Function.Bijective (C i)) ∧
      ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c₁ c₂ : Fin n⦄ ⦃t : ℕ⦄, 1 ≤ t → t ≤ k →
        ∀ (h₁ : c₁.val + t < n) (h₂ : c₂.val + t < n),
          C i₁ c₁ = C i₂ c₂ → C i₁ ⟨c₁.val + t, h₁⟩ = C i₂ ⟨c₂.val + t, h₂⟩ → i₁ = i₂) := by
  rfl

/-- An `m × n` array `C` over symbol type `α` is a *circular Tuscan-`k` array* if each row is a
bijection onto `α` and for every step `1 ≤ t ≤ k` and pair of symbols `(a, b)`, there is at most
one row in which `b` occurs `t` steps circularly to the right of `a`. -/
def IsCircularTuscanArray (k : ℕ) (C : Fin m → Fin n → α) : Prop :=
  (∀ i : Fin m, Function.Bijective (C i)) ∧
  ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c₁ c₂ : Fin n⦄ ⦃t : ℕ⦄, 1 ≤ t → t ≤ k →
    C i₁ c₁ = C i₂ c₂ →
    C i₁ ⟨(c₁.val + t) % n, Nat.mod_lt _ (Fin.pos c₁)⟩ =
      C i₂ ⟨(c₂.val + t) % n, Nat.mod_lt _ (Fin.pos c₂)⟩ →
    i₁ = i₂

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.IsCircularTuscanArray`. -/
theorem isCircularTuscanArray_def (k : ℕ) (C : Fin m → Fin n → α) :
    IsCircularTuscanArray k C =
      ((∀ i : Fin m, Function.Bijective (C i)) ∧
      ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c₁ c₂ : Fin n⦄ ⦃t : ℕ⦄, 1 ≤ t → t ≤ k →
        C i₁ c₁ = C i₂ c₂ →
        C i₁ ⟨(c₁.val + t) % n, Nat.mod_lt _ (Fin.pos c₁)⟩ =
          C i₂ ⟨(c₂.val + t) % n, Nat.mod_lt _ (Fin.pos c₂)⟩ →
        i₁ = i₂) := by
  rfl

/-- An `m × n` array `C` over `α` is a *Florentine array* if it is a Tuscan-`(n - 1)` array. -/
def IsFlorentineArray (C : Fin m → Fin n → α) : Prop :=
  IsTuscanArray (n - 1) C

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.IsFlorentineArray`. -/
theorem isFlorentineArray_def (C : Fin m → Fin n → α) :
    IsFlorentineArray C = IsTuscanArray (n - 1) C := by
  rfl

/-- An `m × n` array `C` over `α` is a *circular Florentine array* if it is a circular
Tuscan-`(n - 1)` array. -/
def IsCircularFlorentineArray (C : Fin m → Fin n → α) : Prop :=
  IsCircularTuscanArray (n - 1) C

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.IsCircularFlorentineArray`. -/
theorem isCircularFlorentineArray_def (C : Fin m → Fin n → α) :
    IsCircularFlorentineArray C = IsCircularTuscanArray (n - 1) C := by
  rfl

/-- An `n × n` square array is a *Tuscan-`k` square* if it is a Tuscan-`k` array. -/
def IsTuscanSquare (k : ℕ) (C : Fin n → Fin n → α) : Prop :=
  IsTuscanArray k C

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.IsTuscanSquare`. -/
theorem isTuscanSquare_def (k : ℕ) (C : Fin n → Fin n → α) :
    IsTuscanSquare k C = IsTuscanArray k C := by
  rfl

/-- An `n × n` square array is a *Florentine square* if it is a Florentine array. -/
def IsFlorentineSquare (C : Fin n → Fin n → α) : Prop :=
  IsFlorentineArray C

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.IsFlorentineSquare`. -/
theorem isFlorentineSquare_def (C : Fin n → Fin n → α) :
    IsFlorentineSquare C = IsFlorentineArray C := by
  rfl

/-- Monotonicity of `PaperLib.FlorentineArray.IsTuscanArray` in the step bound `k`. -/
theorem IsTuscanArray.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {C : Fin m → Fin n → α}
    (hC : IsTuscanArray k₂ C) : IsTuscanArray k₁ C :=
  ⟨hC.1, fun _ _ _ _ _ ht₁ ht₂ h₁ h₂ ha hb ↦ hC.2 ht₁ (le_trans ht₂ hk) h₁ h₂ ha hb⟩

/-- Monotonicity of `PaperLib.FlorentineArray.IsCircularTuscanArray` in the step bound `k`. -/
theorem IsCircularTuscanArray.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {C : Fin m → Fin n → α}
    (hC : IsCircularTuscanArray k₂ C) : IsCircularTuscanArray k₁ C :=
  ⟨hC.1, fun _ _ _ _ _ ht₁ ht₂ ha hb ↦ hC.2 ht₁ (le_trans ht₂ hk) ha hb⟩

/-- Every circular Tuscan-`k` array is a Tuscan-`k` array. -/
theorem IsCircularTuscanArray.isTuscanArray {k : ℕ} {C : Fin m → Fin n → α}
    (hC : IsCircularTuscanArray k C) : IsTuscanArray k C := by
  refine ⟨hC.1, fun i₁ i₂ c₁ c₂ t ht₁ ht₂ h₁ h₂ ha hb ↦ hC.2 ht₁ ht₂ ha ?_⟩
  have hm₁ : (⟨(c₁.val + t) % n, Nat.mod_lt _ (Fin.pos c₁)⟩ : Fin n) = ⟨c₁.val + t, h₁⟩ :=
    Fin.ext (Nat.mod_eq_of_lt h₁)
  have hm₂ : (⟨(c₂.val + t) % n, Nat.mod_lt _ (Fin.pos c₂)⟩ : Fin n) = ⟨c₂.val + t, h₂⟩ :=
    Fin.ext (Nat.mod_eq_of_lt h₂)
  rwa [hm₁, hm₂]

/-- Every circular Florentine array is a Florentine array. -/
theorem IsCircularFlorentineArray.isFlorentineArray {C : Fin m → Fin n → α}
    (hC : IsCircularFlorentineArray C) : IsFlorentineArray C :=
  hC.isTuscanArray

/-- In `PaperLib.FlorentineArray.IsFlorentineArray`, the upper step bound `t ≤ n - 1` is
automatic from `c₁.val + t < n`. -/
theorem isFlorentineArray_iff (C : Fin m → Fin n → α) :
    IsFlorentineArray C ↔
      (∀ i : Fin m, Function.Bijective (C i)) ∧
      ∀ ⦃i₁ i₂ : Fin m⦄ ⦃c₁ c₂ : Fin n⦄ ⦃t : ℕ⦄, 1 ≤ t →
        ∀ (h₁ : c₁.val + t < n) (h₂ : c₂.val + t < n),
          C i₁ c₁ = C i₂ c₂ → C i₁ ⟨c₁.val + t, h₁⟩ = C i₂ ⟨c₂.val + t, h₂⟩ → i₁ = i₂ := by
  constructor
  · intro hC
    exact ⟨hC.1, fun i₁ i₂ c₁ c₂ t ht h₁ h₂ ha hb ↦ hC.2 ht (by omega) h₁ h₂ ha hb⟩
  · intro hC
    exact ⟨hC.1, fun i₁ i₂ c₁ c₂ t ht _ h₁ h₂ ha hb ↦ hC.2 ht h₁ h₂ ha hb⟩

/-- Selecting a subset of rows via an embedding preserves
`PaperLib.FlorentineArray.IsFlorentineArray`. -/
theorem IsFlorentineArray.comp_row {m' : ℕ} (e : Fin m' ↪ Fin m) {C : Fin m → Fin n → α}
    (hC : IsFlorentineArray C) : IsFlorentineArray (fun i ↦ C (e i)) := by
  refine ⟨fun i ↦ hC.1 (e i), fun i₁ i₂ c₁ c₂ t ht₁ ht₂ h₁ h₂ ha hb ↦ ?_⟩
  exact e.injective (hC.2 ht₁ ht₂ h₁ h₂ ha hb)

/-- Selecting a subset of rows via an embedding preserves
`PaperLib.FlorentineArray.IsCircularFlorentineArray`. -/
theorem IsCircularFlorentineArray.comp_row {m' : ℕ} (e : Fin m' ↪ Fin m) {C : Fin m → Fin n → α}
    (hC : IsCircularFlorentineArray C) : IsCircularFlorentineArray (fun i ↦ C (e i)) := by
  refine ⟨fun i ↦ hC.1 (e i), fun i₁ i₂ c₁ c₂ t ht₁ ht₂ ha hb ↦ ?_⟩
  exact e.injective (hC.2 ht₁ ht₂ ha hb)

/-- Relabeling symbols along an equivalence `α ≃ β` preserves
`PaperLib.FlorentineArray.IsFlorentineArray`. -/
theorem IsFlorentineArray.congr_symm {β : Type*} (e : α ≃ β) {C : Fin m → Fin n → α}
    (hC : IsFlorentineArray C) : IsFlorentineArray (fun i c ↦ e (C i c)) := by
  refine ⟨fun i ↦ e.bijective.comp (hC.1 i), fun i₁ i₂ c₁ c₂ t ht₁ ht₂ h₁ h₂ ha hb ↦ ?_⟩
  exact hC.2 ht₁ ht₂ h₁ h₂ (e.injective ha) (e.injective hb)

/-- Relabeling symbols along an equivalence `α ≃ β` preserves
`PaperLib.FlorentineArray.IsCircularFlorentineArray`. -/
theorem IsCircularFlorentineArray.congr_symm {β : Type*} (e : α ≃ β) {C : Fin m → Fin n → α}
    (hC : IsCircularFlorentineArray C) : IsCircularFlorentineArray (fun i c ↦ e (C i c)) := by
  refine ⟨fun i ↦ e.bijective.comp (hC.1 i), fun i₁ i₂ c₁ c₂ t ht₁ ht₂ ha hb ↦ ?_⟩
  exact hC.2 ht₁ ht₂ (e.injective ha) (e.injective hb)

/-- For `2 ≤ n`, distinct rows of a Florentine array are pairwise distinct functions. -/
theorem IsFlorentineArray.injective_rows (hn : 2 ≤ n) {C : Fin m → Fin n → α}
    (hC : IsFlorentineArray C) : Function.Injective C := by
  intro i₁ i₂ hi
  have h0 : 0 < n := by omega
  have h1 : (⟨0, h0⟩ : Fin n).val + 1 < n := by dsimp; omega
  have ha : C i₁ ⟨0, h0⟩ = C i₂ ⟨0, h0⟩ := congrFun hi ⟨0, h0⟩
  have hb : C i₁ ⟨0 + 1, h1⟩ = C i₂ ⟨0 + 1, h1⟩ := congrFun hi ⟨0 + 1, h1⟩
  exact hC.2 le_rfl (by omega) h1 h1 ha hb

/-- For `2 ≤ n`, distinct rows of a circular Florentine array are pairwise distinct functions. -/
theorem IsCircularFlorentineArray.injective_rows (hn : 2 ≤ n) {C : Fin m → Fin n → α}
    (hC : IsCircularFlorentineArray C) : Function.Injective C :=
  hC.isFlorentineArray.injective_rows hn

end ArrayDefs

/-! ### Maximum Row Counts $F(n)$ and $F_c(n)$ -/

section MaxRows

private def florentineRowCounts (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ C : Fin m → Fin n → Fin n, IsFlorentineArray C ∧ Function.Injective C}

private def circularFlorentineRowCounts (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ C : Fin m → Fin n → Fin n, IsCircularFlorentineArray C ∧ Function.Injective C}

private lemma bddAbove_florentineRowCounts (n : ℕ) : BddAbove (florentineRowCounts n) := by
  refine ⟨Fintype.card (Fin n → Fin n), ?_⟩
  rintro m ⟨C, _, hCinj⟩
  simpa using Fintype.card_le_of_injective C hCinj

private lemma bddAbove_circularFlorentineRowCounts (n : ℕ) :
    BddAbove (circularFlorentineRowCounts n) := by
  refine ⟨Fintype.card (Fin n → Fin n), ?_⟩
  rintro m ⟨C, _, hCinj⟩
  simpa using Fintype.card_le_of_injective C hCinj

private lemma zero_mem_florentineRowCounts (n : ℕ) : 0 ∈ florentineRowCounts n :=
  ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i₁ ↦ Fin.elim0 i₁⟩, fun i₁ ↦ Fin.elim0 i₁⟩

private lemma zero_mem_circularFlorentineRowCounts (n : ℕ) :
    0 ∈ circularFlorentineRowCounts n :=
  ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i₁ ↦ Fin.elim0 i₁⟩, fun i₁ ↦ Fin.elim0 i₁⟩

/-- `PaperLib.FlorentineArray.florentineMaxRows n` ($F(n)$) is the maximum number of distinct rows
of an `m × n` Florentine array on `n` symbols. -/
noncomputable def florentineMaxRows (n : ℕ) : ℕ :=
  sSup (florentineRowCounts n)

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.florentineMaxRows`. -/
theorem florentineMaxRows_def (n : ℕ) :
    florentineMaxRows n =
      sSup {m : ℕ | ∃ C : Fin m → Fin n → Fin n, IsFlorentineArray C ∧ Function.Injective C} := by
  rfl

/-- `PaperLib.FlorentineArray.circularFlorentineMaxRows n` ($F_c(n)$) is the maximum number of
distinct rows of an `m × n` circular Florentine array on `n` symbols. -/
noncomputable def circularFlorentineMaxRows (n : ℕ) : ℕ :=
  sSup (circularFlorentineRowCounts n)

/-- Definitional unfolding lemma for `PaperLib.FlorentineArray.circularFlorentineMaxRows`. -/
theorem circularFlorentineMaxRows_def (n : ℕ) :
    circularFlorentineMaxRows n =
      sSup {m : ℕ | ∃ C : Fin m → Fin n → Fin n,
        IsCircularFlorentineArray C ∧ Function.Injective C} := by
  rfl

/-- There exists an `florentineMaxRows n × n` Florentine array with distinct rows for every `n`. -/
theorem exists_isFlorentineArray_florentineMaxRows (n : ℕ) :
    ∃ C : Fin (florentineMaxRows n) → Fin n → Fin n,
      IsFlorentineArray C ∧ Function.Injective C :=
  Nat.sSup_mem ⟨0, zero_mem_florentineRowCounts n⟩ (bddAbove_florentineRowCounts n)

/-- There exists a `circularFlorentineMaxRows n × n` circular Florentine array with distinct rows
for every `n`. -/
theorem exists_isCircularFlorentineArray_circularFlorentineMaxRows (n : ℕ) :
    ∃ C : Fin (circularFlorentineMaxRows n) → Fin n → Fin n,
      IsCircularFlorentineArray C ∧ Function.Injective C :=
  Nat.sSup_mem ⟨0, zero_mem_circularFlorentineRowCounts n⟩
    (bddAbove_circularFlorentineRowCounts n)

/-- Any `m × n` Florentine array with distinct rows over an `n`-element symbol type certifies
`m ≤ PaperLib.FlorentineArray.florentineMaxRows n`. -/
theorem le_florentineMaxRows {m n : ℕ} {α : Type*} [Fintype α] (hcard : Fintype.card α = n)
    {C : Fin m → Fin n → α} (hC : IsFlorentineArray C) (hCinj : Function.Injective C) :
    m ≤ florentineMaxRows n := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine le_csSup (bddAbove_florentineRowCounts n) ⟨fun i c ↦ e (C i c), hC.congr_symm e, ?_⟩
  intro i₁ i₂ h
  exact hCinj (funext fun c ↦ e.injective (congrFun h c))

/-- Any `m × n` circular Florentine array with distinct rows over an `n`-element symbol type
certifies `m ≤ PaperLib.FlorentineArray.circularFlorentineMaxRows n`. -/
theorem le_circularFlorentineMaxRows {m n : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = n) {C : Fin m → Fin n → α}
    (hC : IsCircularFlorentineArray C) (hCinj : Function.Injective C) :
    m ≤ circularFlorentineMaxRows n := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine le_csSup (bddAbove_circularFlorentineRowCounts n)
    ⟨fun i c ↦ e (C i c), hC.congr_symm e, ?_⟩
  intro i₁ i₂ h
  exact hCinj (funext fun c ↦ e.injective (congrFun h c))

/-- Universal upper-bound criterion for `PaperLib.FlorentineArray.florentineMaxRows n`. -/
theorem florentineMaxRows_le_of_forall {n B : ℕ}
    (hB : ∀ ⦃m : ℕ⦄ ⦃C : Fin m → Fin n → Fin n⦄,
      IsFlorentineArray C → Function.Injective C → m ≤ B) :
    florentineMaxRows n ≤ B :=
  csSup_le ⟨0, zero_mem_florentineRowCounts n⟩ fun _ ⟨_, hC, hCinj⟩ ↦ hB hC hCinj

/-- Universal upper-bound criterion for `PaperLib.FlorentineArray.circularFlorentineMaxRows n`. -/
theorem circularFlorentineMaxRows_le_of_forall {n B : ℕ}
    (hB : ∀ ⦃m : ℕ⦄ ⦃C : Fin m → Fin n → Fin n⦄,
      IsCircularFlorentineArray C → Function.Injective C → m ≤ B) :
    circularFlorentineMaxRows n ≤ B :=
  csSup_le ⟨0, zero_mem_circularFlorentineRowCounts n⟩ fun _ ⟨_, hC, hCinj⟩ ↦ hB hC hCinj

/-- Every circular Florentine array is a Florentine array, so `F_c(n) ≤ F(n)`. -/
theorem circularFlorentineMaxRows_le_florentineMaxRows (n : ℕ) :
    circularFlorentineMaxRows n ≤ florentineMaxRows n :=
  circularFlorentineMaxRows_le_of_forall fun _ _ hC hCinj ↦
    le_florentineMaxRows (Fintype.card_fin n) hC.isFlorentineArray hCinj

/-- For `2 ≤ n`, row injectivity is redundant in the definition of
`PaperLib.FlorentineArray.florentineMaxRows n`. -/
theorem florentineMaxRows_eq_sSup_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    florentineMaxRows n = sSup {m : ℕ | ∃ C : Fin m → Fin n → Fin n, IsFlorentineArray C} := by
  refine le_antisymm ?_ ?_
  · exact florentineMaxRows_le_of_forall fun m C hC _ ↦
      le_csSup ⟨Fintype.card (Fin n → Fin n), fun _ ⟨D, hD⟩ ↦ by
        simpa using Fintype.card_le_of_injective D (hD.injective_rows hn)⟩ ⟨C, hC⟩
  · refine csSup_le ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i₁ ↦ Fin.elim0 i₁⟩⟩ ?_
    rintro m ⟨C, hC⟩
    exact le_florentineMaxRows (Fintype.card_fin n) hC (hC.injective_rows hn)

/-- For `2 ≤ n`, row injectivity is redundant in
`PaperLib.FlorentineArray.circularFlorentineMaxRows n`. -/
theorem circularFlorentineMaxRows_eq_sSup_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    circularFlorentineMaxRows n =
      sSup {m : ℕ | ∃ C : Fin m → Fin n → Fin n, IsCircularFlorentineArray C} := by
  refine le_antisymm ?_ ?_
  · exact circularFlorentineMaxRows_le_of_forall fun m C hC _ ↦
      le_csSup ⟨Fintype.card (Fin n → Fin n), fun _ ⟨D, hD⟩ ↦ by
        simpa using Fintype.card_le_of_injective D (hD.injective_rows hn)⟩ ⟨C, hC⟩
  · refine csSup_le ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i₁ ↦ Fin.elim0 i₁⟩⟩ ?_
    rintro m ⟨C, hC⟩
    exact le_circularFlorentineMaxRows (Fintype.card_fin n) hC (hC.injective_rows hn)

/-- Existence of an extremal `florentineMaxRows n × n` Florentine array over `ZMod n`. -/
theorem exists_isFlorentineArray_zmod (n : ℕ) [NeZero n] :
    ∃ C : Fin (florentineMaxRows n) → Fin n → ZMod n,
      IsFlorentineArray C ∧ Function.Injective C := by
  obtain ⟨C, hC, hCinj⟩ := exists_isFlorentineArray_florentineMaxRows n
  let e : Fin n ≃ ZMod n := ZMod.finEquiv n
  refine ⟨fun i c ↦ e (C i c), hC.congr_symm e, fun i₁ i₂ h ↦ ?_⟩
  exact hCinj (funext fun c ↦ e.injective (congrFun h c))

end MaxRows

/-! ### Row Permutations on `ZMod n` and Modular Shift Coincidence Bounds -/

section ShiftCoincidence

/-- View row `i` of an `m × n` array `C` over `ZMod n` as a function `ZMod n → ZMod n`. -/
def rowZMod {m n : ℕ} [NeZero n] (C : Fin m → Fin n → ZMod n) (i : Fin m) (t : ZMod n) :
    ZMod n :=
  C i ⟨t.val, ZMod.val_lt t⟩

/-- Pointwise evaluation formula for `PaperLib.FlorentineArray.rowZMod`. -/
@[grind =]
theorem rowZMod_apply {m n : ℕ} [NeZero n] (C : Fin m → Fin n → ZMod n) (i : Fin m)
    (t : ZMod n) : rowZMod C i t = C i ⟨t.val, ZMod.val_lt t⟩ := by
  rfl

/-- Canonical equivalence between `ZMod n` and `Fin n` via canonical representatives. -/
def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun t := ⟨t.val, ZMod.val_lt t⟩
  invFun c := (c.val : ZMod n)
  left_inv t := ZMod.natCast_zmod_val t
  right_inv c := Fin.ext (ZMod.val_cast_of_lt c.isLt)

/-- Forward evaluation of `PaperLib.FlorentineArray.zmodEquivFin`. -/
@[simp]
theorem zmodEquivFin_apply (n : ℕ) [NeZero n] (t : ZMod n) :
    zmodEquivFin n t = ⟨t.val, ZMod.val_lt t⟩ := by
  rfl

/-- Inverse evaluation of `PaperLib.FlorentineArray.zmodEquivFin`. -/
@[simp]
theorem zmodEquivFin_symm_apply (n : ℕ) [NeZero n] (c : Fin n) :
    (zmodEquivFin n).symm c = (c.val : ZMod n) := by
  rfl

private lemma bijective_rowZMod {m n : ℕ} [NeZero n] {C : Fin m → Fin n → ZMod n}
    (hC : IsFlorentineArray C) (i : Fin m) : Function.Bijective (rowZMod C i) := by
  have heq : rowZMod C i = fun t : ZMod n ↦ C i (zmodEquivFin n t) := rfl
  rw [heq]
  exact (hC.1 i).comp (zmodEquivFin n).bijective

/-- The permutation `Equiv.Perm (ZMod n)` induced by row `i` of a Florentine array over `ZMod n`. -/
noncomputable def rowPerm {m n : ℕ} [NeZero n] {C : Fin m → Fin n → ZMod n}
    (hC : IsFlorentineArray C) (i : Fin m) : Equiv.Perm (ZMod n) :=
  Equiv.ofBijective (rowZMod C i) (bijective_rowZMod hC i)

/-- Pointwise evaluation formula for `PaperLib.FlorentineArray.rowPerm`. -/
@[simp, grind =]
theorem rowPerm_apply {m n : ℕ} [NeZero n] {C : Fin m → Fin n → ZMod n}
    (hC : IsFlorentineArray C) (i : Fin m) (t : ZMod n) :
    rowPerm hC i t = rowZMod C i t := by
  rfl

/-- Row permutations `PaperLib.FlorentineArray.rowPerm hC` are pairwise distinct whenever `C` has
distinct rows. -/
theorem injective_rowPerm {m n : ℕ} [NeZero n] {C : Fin m → Fin n → ZMod n}
    (hC : IsFlorentineArray C) (hCinj : Function.Injective C) :
    Function.Injective (rowPerm hC) := by
  intro i₁ i₂ h
  apply hCinj
  ext c
  have hval : ((c.val : ZMod n)).val = c.val := ZMod.val_cast_of_lt c.isLt
  have h1 := DFunLike.congr_fun h (c.val : ZMod n)
  simp only [rowPerm_apply, rowZMod_apply] at h1
  have hc : (⟨((c.val : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) = c := Fin.ext hval
  rwa [hc] at h1

/-- The modular shift coincidence set
$\mathcal{N}^l_{(i, j)} = \{t \in \mathbb{Z}/n\mathbb{Z} \mid \beta_i(t) = \beta_j(t + l)\}$. -/
def numEqShiftFinset {m n : ℕ} [NeZero n] (C : Fin m → Fin n → ZMod n) (i j : Fin m)
    (l : ZMod n) : Finset (ZMod n) :=
  Finset.univ.filter fun t : ZMod n ↦ rowZMod C i t = rowZMod C j (t + l)

/-- Membership characterization for `PaperLib.FlorentineArray.numEqShiftFinset`. -/
@[simp, grind =]
theorem mem_numEqShiftFinset {m n : ℕ} [NeZero n] (C : Fin m → Fin n → ZMod n) (i j : Fin m)
    (l t : ZMod n) :
    t ∈ numEqShiftFinset C i j l ↔ rowZMod C i t = rowZMod C j (t + l) := by
  simp [numEqShiftFinset]

/-- Swapping row indices negates the shift parameter in
`PaperLib.FlorentineArray.numEqShiftFinset` via `t ↦ t + l`. -/
theorem card_numEqShiftFinset_swap {m n : ℕ} [NeZero n] (C : Fin m → Fin n → ZMod n)
    (i j : Fin m) (l : ZMod n) :
    (numEqShiftFinset C i j l).card = (numEqShiftFinset C j i (-l)).card := by
  refine Finset.card_bij (fun t _ ↦ t + l) ?_ ?_ ?_
  · intro t ht
    rw [mem_numEqShiftFinset] at ht ⊢
    rw [add_neg_cancel_right, ht]
  · intro t₁ _ t₂ _ h
    exact add_right_cancel h
  · intro u hu
    refine ⟨u - l, ?_, sub_add_cancel u l⟩
    rw [mem_numEqShiftFinset] at hu ⊢
    rw [sub_add_cancel, hu, sub_eq_add_neg]

private def wrapShiftBool (n : ℕ) (l t : ZMod n) : Bool :=
  decide (n ≤ t.val + l.val)

private lemma wrapShiftBool_injOn {m n : ℕ} [NeZero n] {C : Fin m → Fin n → ZMod n}
    (hC : IsFlorentineArray C) {i j : Fin m} (hij : i ≠ j) (l : ZMod n) :
    Set.InjOn (wrapShiftBool n l) (numEqShiftFinset C i j l : Set (ZMod n)) := by
  intro t₁ ht₁ t₂ ht₂ hwrap
  by_contra hne
  have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val :=
    lt_or_gt_of_ne (fun hv ↦ hne (ZMod.val_injective n hv))
  suffices hstep : ∀ {a b : ZMod n}, a ∈ numEqShiftFinset C i j l →
      b ∈ numEqShiftFinset C i j l → a.val < b.val →
      wrapShiftBool n l a = wrapShiftBool n l b → False by
    rcases hlt_or with h | h
    · exact hstep ht₁ ht₂ h hwrap
    · exact hstep ht₂ ht₁ h hwrap.symm
  intro a b ha hb hab hwrap_ab
  rw [mem_numEqShiftFinset, rowZMod_apply, rowZMod_apply] at ha hb
  set step : ℕ := b.val - a.val
  have hstep_eq : a.val + step = b.val := Nat.add_sub_of_le (le_of_lt hab)
  have hstep_pos : 1 ≤ step := by omega
  have hstep_le : step ≤ n - 1 := by
    have hb_lt : b.val < n := ZMod.val_lt b
    omega
  have ha_lt : a.val < n := ZMod.val_lt a
  have hb_lt : b.val < n := ZMod.val_lt b
  have hl_lt : l.val < n := ZMod.val_lt l
  have ha_add : a.val + step < n := by rw [hstep_eq]; exact hb_lt
  have hal_val : (a + l).val = (a.val + l.val) % n := ZMod.val_add a l
  have hbl_val : (b + l).val = (b.val + l.val) % n := ZMod.val_add b l
  have hdiff_mod : (a + l).val + step = (b + l).val := by
    by_cases hca : n ≤ a.val + l.val
    · have hcb : n ≤ b.val + l.val := by
        have hba : wrapShiftBool n l b = true := by
          rw [← hwrap_ab, wrapShiftBool, decide_eq_true_iff]
          exact hca
        exact decide_eq_true_iff.mp hba
      have hm1 : (a.val + l.val) % n = a.val + l.val - n := by
        rw [Nat.mod_eq_sub_mod hca, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (b.val + l.val) % n = b.val + l.val - n := by
        rw [Nat.mod_eq_sub_mod hcb, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hcb : ¬ n ≤ b.val + l.val := by
        have hba : wrapShiftBool n l b = false := by
          rw [← hwrap_ab, wrapShiftBool, decide_eq_false_iff_not]
          exact hca
        exact decide_eq_false_iff_not.mp hba
      have hm1 : (a.val + l.val) % n = a.val + l.val := Nat.mod_eq_of_lt (by omega)
      have hm2 : (b.val + l.val) % n = b.val + l.val := Nat.mod_eq_of_lt (by omega)
      omega
  have hal_add : (a + l).val + step < n := by
    rw [hdiff_mod]
    exact ZMod.val_lt (b + l)
  have hfin_a : (⟨a.val + step, ha_add⟩ : Fin n) = ⟨b.val, hb_lt⟩ := Fin.ext hstep_eq
  have hfin_al : (⟨(a + l).val + step, hal_add⟩ : Fin n) = ⟨(b + l).val, ZMod.val_lt (b + l)⟩ :=
    Fin.ext hdiff_mod
  have hcol0 : C i ⟨a.val, ha_lt⟩ = C j ⟨(a + l).val, ZMod.val_lt (a + l)⟩ := ha
  have hcol1 : C i ⟨a.val + step, ha_add⟩ = C j ⟨(a + l).val + step, hal_add⟩ := by
    rw [hfin_a, hfin_al]
    exact hb
  exact hij (hC.2 hstep_pos hstep_le ha_add hal_add hcol0 hcol1)

/-- **Modular shift coincidence bound**: for distinct rows `i ≠ j` of an `m × n` Florentine
array over `ZMod n` and any cyclic shift `l : ZMod n`, $|\mathcal{N}^l_{(i, j)}| \le 2$. -/
theorem card_numEqShiftFinset_le_two {m n : ℕ} [NeZero n] {C : Fin m → Fin n → ZMod n}
    (hC : IsFlorentineArray C) {i j : Fin m} (hij : i ≠ j) (l : ZMod n) :
    (numEqShiftFinset C i j l).card ≤ 2 := by
  have hcard : (numEqShiftFinset C i j l).card ≤ (Finset.univ : Finset Bool).card :=
    Finset.card_le_card_of_injOn (wrapShiftBool n l)
      (fun t _ ↦ Finset.mem_univ (wrapShiftBool n l t))
      (wrapShiftBool_injOn hC hij l)
  simpa using hcard

end ShiftCoincidence

end PaperLib.FlorentineArray
