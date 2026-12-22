module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Permutation.StirlingPermutation.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized `m`-Stirling Permutations and Stirling Eulerian Polynomials

This module develops the combinatorial theory of generalized `m`-Stirling permutations
(`PaperLib.Combinatorics.IsGeneralizedStirlingPerm` and
`PaperLib.Combinatorics.GeneralizedStirlingPerm`), i.e., words of length `m * n` over `Fin n` in
which every letter `v : Fin n` occurs exactly `m` times and every letter strictly between two
occurrences of `v` is at least `v`.

All results are proved under standard Lean axioms. We establish:

* the equivalence `generalizedStirlingPermTwoEquiv` identifying `GeneralizedStirlingPerm 2 n`
  with `StirlingPermutation n`;
* the Haglund–Visontai descent statistic (`IsDescentAt`, `descentSet`, `descentCount`) with
  trailing sentinel, together with the sharp bounds `1 ≤ w.descentCount ≤ n` for `1 ≤ m, n`;
* the block-insertion equivalence `insertBlockEquiv` yielding the generalized double-factorial
  enumeration `∏ k ∈ Finset.range n, (m * k + 1)` and the exact descent-count transition law
  `descentCount_insertBlock`;
* the `m`-Stirling Eulerian numbers `stirlingEulerianNumber`, their recurrence and row-sum
  identity, the `m`-Stirling Eulerian polynomials `stirlingEulerianPoly` satisfying the
  differential recurrence, the `m = 1` bridge to `Nat.eulerianNumber`, and concrete examples.

## Main declarations

* `PaperLib.Combinatorics.IsGeneralizedStirlingPerm`,
  `PaperLib.Combinatorics.isGeneralizedStirlingPerm_def`,
  `PaperLib.Combinatorics.isGeneralizedStirlingPerm_iff`,
  `PaperLib.Combinatorics.instDecidableIsGeneralizedStirlingPerm`:
  decidable `m`-Stirling permutation predicate on `Fin (m * n) → Fin n`.
* `PaperLib.Combinatorics.GeneralizedStirlingPerm`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.instFunLike`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.instDecidableEq`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.instFintype`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.ext_iff_apply`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.count_eq`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.stirling`,
  `PaperLib.Combinatorics.generalizedStirlingPermTwoEquiv`:
  bundled type of `m`-Stirling permutations and its equivalence with `StirlingPermutation n` at
  `m = 2`.
* `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentAt`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentSet`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentCount`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.last_mem_descentSet`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.one_le_descentCount`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentCount_le`:
  descent statistic and sharp bounds.
* `PaperLib.Combinatorics.GeneralizedStirlingPerm.insertBlock`,
  `PaperLib.Combinatorics.insertBlockEquiv`,
  `PaperLib.Combinatorics.card_generalizedStirlingPerm`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentSlot`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.card_filter_isDescentSlot`,
  `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentCount_insertBlock`:
  block-insertion equivalence, enumeration, and descent step.
* `PaperLib.Combinatorics.stirlingEulerianNumber`,
  `PaperLib.Combinatorics.stirlingEulerianNumber_zero_zero`,
  `PaperLib.Combinatorics.stirlingEulerianNumber_eq_zero_of_lt`,
  `PaperLib.Combinatorics.stirlingEulerianNumber_succ_zero`,
  `PaperLib.Combinatorics.stirlingEulerianNumber_succ_succ`,
  `PaperLib.Combinatorics.sum_stirlingEulerianNumber`,
  `PaperLib.Combinatorics.stirlingEulerianNumber_one_eq_eulerianNumber`:
  `m`-Stirling Eulerian numbers, recurrence, row sum, and `m = 1` Eulerian bridge.
* `PaperLib.Combinatorics.stirlingEulerianPoly`,
  `PaperLib.Combinatorics.coeff_stirlingEulerianPoly`,
  `PaperLib.Combinatorics.stirlingEulerianPoly_zero`,
  `PaperLib.Combinatorics.stirlingEulerianPoly_succ`:
  `m`-Stirling Eulerian polynomials and differential recurrence.

## References

* Svante Janson, Markus Kuba, and Alois Panholzer, *Generalized Stirling permutations, families
  of increasing trees and urn models*, J. Combin. Theory Ser. A 118 (2011), no. 1, 94–114.
  DOI: `10.1016/j.jcta.2009.11.006`.
* James Haglund and Mirkó Visontai, *Stable multivariate Eulerian polynomials and generalized
  Stirling permutations*, European J. Combin. 33 (2012), no. 4, 477–487.
  DOI: `10.1016/j.ejc.2011.10.007`.
* Markus Kuba and Alois Panholzer, *Analysis of statistics for generalized Stirling permutations*,
  Combin. Probab. Comput. 20 (2011), no. 6, 875–910. DOI: `10.1017/s0963548311000381`.
* Shi-Mei Ma and Toufik Mansour, *The 1/k-Eulerian polynomials and k-Stirling permutations*,
  Discrete Math. 338 (2015), no. 8, 1468–1472. DOI: `10.1016/j.disc.2015.03.015`.
* Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224 (2026)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### Generalized `m`-Stirling permutation predicate and structure -/

section Definition

/-- A word `w : Fin (m * n) → Fin n` is a *generalized `m`-Stirling permutation* of order `n`
if every letter `v : Fin n` occurs exactly `m` times and every letter strictly between two
occurrences of `v` is at least `v`. -/
def IsGeneralizedStirlingPerm (m n : ℕ) (w : Fin (m * n) → Fin n) : Prop :=
  (∀ v : Fin n, (Finset.univ.filter fun i : Fin (m * n) ↦ w i = v).card = m) ∧
    (∀ ⦃i j k : Fin (m * n)⦄, i < j → j < k → w i = w k → w i ≤ w j)

/-- Definitional unfolding of `PaperLib.Combinatorics.IsGeneralizedStirlingPerm`. -/
theorem isGeneralizedStirlingPerm_def (m n : ℕ) (w : Fin (m * n) → Fin n) :
    IsGeneralizedStirlingPerm m n w ↔
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin (m * n) ↦ w i = v).card = m) ∧
        (∀ ⦃i j k : Fin (m * n)⦄, i < j → j < k → w i = w k → w i ≤ w j) := by
  rfl

/-- Characterization of `PaperLib.Combinatorics.IsGeneralizedStirlingPerm`. -/
theorem isGeneralizedStirlingPerm_iff (m n : ℕ) {w : Fin (m * n) → Fin n} :
    IsGeneralizedStirlingPerm m n w ↔
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin (m * n) ↦ w i = v).card = m) ∧
        (∀ ⦃i j k : Fin (m * n)⦄, i < j → j < k → w i = w k → w i ≤ w j) := by
  rfl

/-- Decidability instance for `PaperLib.Combinatorics.IsGeneralizedStirlingPerm`. -/
instance instDecidableIsGeneralizedStirlingPerm (m n : ℕ) (w : Fin (m * n) → Fin n) :
    Decidable (IsGeneralizedStirlingPerm m n w) :=
  decidable_of_iff
    ((∀ v : Fin n, (Finset.univ.filter fun i : Fin (m * n) ↦ w i = v).card = m) ∧
      (∀ i j k : Fin (m * n), i < j → j < k → w i = w k → w i ≤ w j))
    (Iff.trans
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ hij hjk hik ↦ h2 _ _ _ hij hjk hik⟩,
       fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ _ hij hjk hik ↦ h2 hij hjk hik⟩⟩
      (isGeneralizedStirlingPerm_iff m n).symm)

/-- A *generalized `m`-Stirling permutation* of order `n`: a word `toFun : Fin (m * n) → Fin n`
in which every letter occurs `m` times and all letters between two occurrences of `v` are at
least `v`. -/
@[ext]
structure GeneralizedStirlingPerm (m n : ℕ) where
  /-- The underlying word of length `m * n` over `Fin n`. -/
  toFun : Fin (m * n) → Fin n
  /-- Every letter `v : Fin n` occurs exactly `m` times in `toFun`. -/
  count_eq' : ∀ v : Fin n, (Finset.univ.filter fun i : Fin (m * n) ↦ toFun i = v).card = m
  /-- Every letter strictly between two equal letters is at least that letter. -/
  stirling' : ∀ ⦃i j k : Fin (m * n)⦄, i < j → j < k → toFun i = toFun k → toFun i ≤ toFun j

end Definition

namespace GeneralizedStirlingPerm

section BasicAPI

/-- Function-like coercion on `PaperLib.Combinatorics.GeneralizedStirlingPerm m n`. -/
instance instFunLike (m n : ℕ) :
    FunLike (GeneralizedStirlingPerm m n) (Fin (m * n)) (Fin n) where
  coe := GeneralizedStirlingPerm.toFun
  coe_injective _ _ h := GeneralizedStirlingPerm.ext h

/-- The `toFun` field agrees with `FunLike` function application. -/
@[simp]
theorem toFun_eq_coe {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    w.toFun = (w : Fin (m * n) → Fin n) :=
  rfl

/-- Evaluating a coerced `GeneralizedStirlingPerm.mk` recovers the underlying function. -/
@[simp, grind =]
theorem coe_mk {m n : ℕ} (f : Fin (m * n) → Fin n)
    (hc : ∀ v : Fin n, (Finset.univ.filter fun i : Fin (m * n) ↦ f i = v).card = m)
    (hs : ∀ ⦃i j k : Fin (m * n)⦄, i < j → j < k → f i = f k → f i ≤ f j) :
    ⇑(GeneralizedStirlingPerm.mk f hc hs) = f :=
  rfl

/-- Pointwise extensionality for `PaperLib.Combinatorics.GeneralizedStirlingPerm`. -/
theorem ext_iff_apply {m n : ℕ} {w₁ w₂ : GeneralizedStirlingPerm m n} :
    w₁ = w₂ ↔ ∀ i : Fin (m * n), w₁ i = w₂ i :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ GeneralizedStirlingPerm.ext (funext h)⟩

/-- Decidable equality on `PaperLib.Combinatorics.GeneralizedStirlingPerm m n`. -/
instance instDecidableEq (m n : ℕ) : DecidableEq (GeneralizedStirlingPerm m n) :=
  fun w₁ w₂ ↦ decidable_of_iff (w₁.toFun = w₂.toFun)
    ⟨fun h ↦ GeneralizedStirlingPerm.ext h, fun h ↦ h ▸ rfl⟩

/-- Equivalence between `GeneralizedStirlingPerm m n` and the subtype of words satisfying
`IsGeneralizedStirlingPerm m n`. -/
def subtypeEquiv (m n : ℕ) :
    GeneralizedStirlingPerm m n ≃
      { w : Fin (m * n) → Fin n // IsGeneralizedStirlingPerm m n w } where
  toFun w := ⟨w.toFun, (isGeneralizedStirlingPerm_iff m n).mpr ⟨w.count_eq', w.stirling'⟩⟩
  invFun w := ⟨w.val, ((isGeneralizedStirlingPerm_iff m n).mp w.property).1,
    ((isGeneralizedStirlingPerm_iff m n).mp w.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `PaperLib.Combinatorics.GeneralizedStirlingPerm m n`. -/
instance instFintype (m n : ℕ) : Fintype (GeneralizedStirlingPerm m n) :=
  Fintype.ofEquiv _ (subtypeEquiv m n).symm

/-- The underlying function of `w : GeneralizedStirlingPerm m n` satisfies
`IsGeneralizedStirlingPerm m n`. -/
theorem isGeneralizedStirlingPerm {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    IsGeneralizedStirlingPerm m n w :=
  (isGeneralizedStirlingPerm_iff m n).mpr ⟨w.count_eq', w.stirling'⟩

/-- Every value `v : Fin n` occurs exactly `m` times in `w : GeneralizedStirlingPerm m n`. -/
theorem count_eq {m n : ℕ} (w : GeneralizedStirlingPerm m n) (v : Fin n) :
    (Finset.univ.filter fun i : Fin (m * n) ↦ w i = v).card = m :=
  w.count_eq' v

/-- Stirling property of `w`: if `i < j < k` and `w i = w k`, then `w i ≤ w j`. -/
theorem stirling {m n : ℕ} (w : GeneralizedStirlingPerm m n) ⦃i j k : Fin (m * n)⦄
    (hij : i < j) (hjk : j < k) (hik : w i = w k) : w i ≤ w j :=
  w.stirling' hij hjk hik

end BasicAPI

end GeneralizedStirlingPerm

/-- Equivalence identifying generalized `2`-Stirling permutations with classical Stirling
permutations `PaperLib.Combinatorics.StirlingPermutation n`. -/
def generalizedStirlingPermTwoEquiv (n : ℕ) :
    GeneralizedStirlingPerm 2 n ≃ StirlingPermutation n where
  toFun w :=
    { toFun := w.toFun
      count_eq_two' := w.count_eq'
      stirling' := fun i j k hij hjk hik ↦ by
        refine lt_of_le_of_ne (w.stirling hij hjk hik) fun heq ↦ ?_
        have hsub :
            ({i, j, k} : Finset (Fin (2 * n))) ⊆
              Finset.univ.filter fun l : Fin (2 * n) ↦ w l = w i := by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
          rcases hl with rfl | rfl | rfl
          · rfl
          · exact heq.symm
          · exact hik.symm
        have hcard3 : ({i, j, k} : Finset (Fin (2 * n))).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hjk.ne]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hij.ne, (hij.trans hjk).ne⟩
        have hle := Finset.card_le_card hsub
        rw [hcard3, w.count_eq (w i)] at hle
        omega }
  invFun w :=
    { toFun := w.toFun
      count_eq' := w.count_eq_two'
      stirling' := fun _ _ _ hij hjk hik ↦ (w.stirling hij hjk hik).le }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.generalizedStirlingPermTwoEquiv`. -/
@[simp, grind =]
theorem generalizedStirlingPermTwoEquiv_apply (n : ℕ) (w : GeneralizedStirlingPerm 2 n)
    (i : Fin (2 * n)) :
    generalizedStirlingPermTwoEquiv n w i = w i := by
  rfl

/-- Pointwise evaluation of `(PaperLib.Combinatorics.generalizedStirlingPermTwoEquiv n).symm`. -/
@[simp, grind =]
theorem generalizedStirlingPermTwoEquiv_symm_apply (n : ℕ) (w : StirlingPermutation n)
    (i : Fin (2 * n)) :
    (generalizedStirlingPermTwoEquiv n).symm w i = w i := by
  rfl

/-! ### Descent statistic -/

namespace GeneralizedStirlingPerm

section Descents

/-- Index `i : Fin (m * n)` is a *descent* of `w : GeneralizedStirlingPerm m n` (under the
Haglund–Visontai trailing-sentinel convention) if `i` is the last position or `w (i + 1) < w i`. -/
def IsDescentAt {m n : ℕ} (w : GeneralizedStirlingPerm m n) (i : Fin (m * n)) : Prop :=
  i.val + 1 = m * n ∨ ∃ h : i.val + 1 < m * n, w ⟨i.val + 1, h⟩ < w i

/-- Definitional unfolding of `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentAt`. -/
theorem isDescentAt_def {m n : ℕ} (w : GeneralizedStirlingPerm m n) (i : Fin (m * n)) :
    w.IsDescentAt i ↔
      i.val + 1 = m * n ∨ ∃ h : i.val + 1 < m * n, w ⟨i.val + 1, h⟩ < w i := by
  rfl

/-- Characterization of `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentAt`. -/
theorem isDescentAt_iff {m n : ℕ} (w : GeneralizedStirlingPerm m n) (i : Fin (m * n)) :
    w.IsDescentAt i ↔
      i.val + 1 = m * n ∨ ∃ h : i.val + 1 < m * n, w ⟨i.val + 1, h⟩ < w i := by
  rfl

/-- Decidability instance for `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentAt`. -/
instance instDecidablePredIsDescentAt {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    DecidablePred w.IsDescentAt := fun i ↦
  if hlast : i.val + 1 = m * n then
    isTrue ((w.isDescentAt_iff i).mpr (Or.inl hlast))
  else if hlt : i.val + 1 < m * n then
    if hdesc : w ⟨i.val + 1, hlt⟩ < w i then
      isTrue ((w.isDescentAt_iff i).mpr (Or.inr ⟨hlt, hdesc⟩))
    else
      isFalse (fun h ↦ ((w.isDescentAt_iff i).mp h).elim hlast fun ⟨_, hd⟩ ↦ hdesc hd)
  else
    isFalse (fun h ↦ ((w.isDescentAt_iff i).mp h).elim hlast fun ⟨h', _⟩ ↦ hlt h')

/-- The set of descent positions of `w : GeneralizedStirlingPerm m n`. -/
def descentSet {m n : ℕ} (w : GeneralizedStirlingPerm m n) : Finset (Fin (m * n)) :=
  Finset.univ.filter w.IsDescentAt

/-- Definitional unfolding of `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentSet`. -/
theorem descentSet_def {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    w.descentSet = Finset.univ.filter w.IsDescentAt := by
  rfl

/-- Membership characterization of `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentSet`. -/
@[simp, grind =]
theorem mem_descentSet {m n : ℕ} (w : GeneralizedStirlingPerm m n) (i : Fin (m * n)) :
    i ∈ w.descentSet ↔ w.IsDescentAt i := by
  rw [descentSet_def, Finset.mem_filter]
  simp

/-- The number of descents of `w : GeneralizedStirlingPerm m n`. -/
def descentCount {m n : ℕ} (w : GeneralizedStirlingPerm m n) : ℕ :=
  w.descentSet.card

/-- Definitional unfolding of `PaperLib.Combinatorics.GeneralizedStirlingPerm.descentCount`. -/
theorem descentCount_def {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    w.descentCount = w.descentSet.card := by
  rfl

/-- For `1 ≤ m` and `1 ≤ n`, the final index `m * n - 1` is always a descent of `w`. -/
theorem last_mem_descentSet {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : GeneralizedStirlingPerm m n) :
    (⟨m * n - 1, Nat.sub_lt (Nat.mul_pos hm hn) Nat.zero_lt_one⟩ : Fin (m * n)) ∈
      w.descentSet := by
  rw [mem_descentSet, isDescentAt_iff]
  left
  have hpos : 1 ≤ m * n := Nat.mul_pos hm hn
  dsimp only
  omega

/-- Every `w : GeneralizedStirlingPerm m n` with `1 ≤ m` and `1 ≤ n` has at least one descent. -/
theorem one_le_descentCount {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : GeneralizedStirlingPerm m n) :
    1 ≤ w.descentCount := by
  rw [descentCount_def]
  exact Finset.card_pos.mpr ⟨_, w.last_mem_descentSet hm hn⟩

private theorem le_of_mem_descentSet_of_eq {m n : ℕ} (w : GeneralizedStirlingPerm m n)
    {i j : Fin (m * n)} (hi : i ∈ w.descentSet) (heq : w j = w i) : j ≤ i := by
  by_contra hnot
  have hij : i < j := lt_of_not_ge hnot
  rw [mem_descentSet, isDescentAt_iff] at hi
  rcases hi with hlast | ⟨hlt, hdesc⟩
  · have : i.val < j.val := hij
    have : j.val < m * n := j.isLt
    omega
  · let i' : Fin (m * n) := ⟨i.val + 1, hlt⟩
    have hi'_le : i' ≤ j := by
      change i.val + 1 ≤ j.val
      exact hij
    rcases eq_or_lt_of_le hi'_le with rfl | hi'_lt
    · exact lt_irrefl (w i) (heq ▸ hdesc)
    · have hi_lt : i < i' := by
        change i.val < i.val + 1
        omega
      have hst := w.stirling hi_lt hi'_lt heq.symm
      exact not_lt_of_ge hst hdesc

/-- Every `w : GeneralizedStirlingPerm m n` has at most `n` descents, since at most the final
occurrence of each letter `v : Fin n` can be a descent. -/
theorem descentCount_le {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    w.descentCount ≤ n := by
  rw [descentCount_def]
  have hle : w.descentSet.card ≤ (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ w i) (fun _ _ ↦ Finset.mem_univ _) ?_
    intro i₁ hi₁ i₂ hi₂ heq
    exact le_antisymm
      (le_of_mem_descentSet_of_eq w hi₂ heq)
      (le_of_mem_descentSet_of_eq w hi₁ heq.symm)
  simpa using hle

end Descents

end GeneralizedStirlingPerm

/-! ### Block insertion equivalence and generalized double-factorial enumeration -/

section BlockInsertion

private def blockGapMap {m n : ℕ} (k : Fin (m * n + 1)) (j : Fin (m * n)) :
    Fin (m * (n + 1)) :=
  if j.val < k.val then
    ⟨j.val, by have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n; omega⟩
  else
    ⟨j.val + m, by have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n; omega⟩

private theorem blockGapMap_strictMono {m n : ℕ} (k : Fin (m * n + 1)) :
    StrictMono (blockGapMap k) := by
  intro j₁ j₂ hj
  simp only [blockGapMap, Fin.lt_def] at hj ⊢
  split_ifs <;> simp <;> omega

private theorem blockGapMap_not_mem_block {m n : ℕ} (k : Fin (m * n + 1)) (j : Fin (m * n)) :
    ¬ (k.val ≤ (blockGapMap k j).val ∧ (blockGapMap k j).val < k.val + m) := by
  simp only [blockGapMap]
  split_ifs <;> simp <;> omega

private theorem blockGapMap_apply_lt {m n : ℕ} (k : Fin (m * n + 1)) {j : Fin (m * n)}
    (h : j.val < k.val) : (blockGapMap k j).val = j.val := by
  simp [blockGapMap, h]

private theorem blockGapMap_apply_ge {m n : ℕ} (k : Fin (m * n + 1)) {j : Fin (m * n)}
    (h : ¬ j.val < k.val) : (blockGapMap k j).val = j.val + m := by
  simp [blockGapMap, h]

private theorem eq_block_or_blockGapMap {m n : ℕ} (k : Fin (m * n + 1))
    (i : Fin (m * (n + 1))) :
    (k.val ≤ i.val ∧ i.val < k.val + m) ∨ ∃ j : Fin (m * n), blockGapMap k j = i := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  by_cases h1 : i.val < k.val
  · refine Or.inr ⟨⟨i.val, by omega⟩, ?_⟩
    simp [blockGapMap, h1]
  · by_cases h2 : i.val < k.val + m
    · exact Or.inl ⟨by omega, h2⟩
    · refine Or.inr ⟨⟨i.val - m, by omega⟩, ?_⟩
      have hlt : ¬ i.val - m < k.val := by omega
      simp [blockGapMap, hlt, Fin.ext_iff]
      omega

private def insertBlockFun {m n : ℕ} (w : Fin (m * n) → Fin n) (k : Fin (m * n + 1))
    (i : Fin (m * (n + 1))) : Fin (n + 1) :=
  if _ : i.val < k.val then
    (w ⟨i.val, by omega⟩).castSucc
  else if _ : i.val < k.val + m then
    Fin.last n
  else
    (w ⟨i.val - m, by have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n; omega⟩).castSucc

private theorem insertBlockFun_blockGapMap {m n : ℕ} (w : Fin (m * n) → Fin n)
    (k : Fin (m * n + 1)) (j : Fin (m * n)) :
    insertBlockFun w k (blockGapMap k j) = (w j).castSucc := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  by_cases hjk : j.val < k.val
  · have hv : (blockGapMap k j).val = j.val := blockGapMap_apply_lt k hjk
    have hlt : (blockGapMap k j).val < k.val := by omega
    simp only [insertBlockFun]
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact congrArg Fin.castSucc (congrArg w (Fin.ext hv))
  · have hv : (blockGapMap k j).val = j.val + m := blockGapMap_apply_ge k hjk
    have hn1 : ¬ (blockGapMap k j).val < k.val := by omega
    have hn2 : ¬ (blockGapMap k j).val < k.val + m := by omega
    simp only [insertBlockFun]
    rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_right_of_eq_false (eq_false hn2)]
    have hj_eq : (⟨(blockGapMap k j).val - m, by
        have := (blockGapMap k j).isLt
        omega⟩ : Fin (m * n)) = j := Fin.ext (by simp [hv])
    exact congrArg Fin.castSucc (congrArg w hj_eq)

private theorem insertBlockFun_mem_block {m n : ℕ} (w : Fin (m * n) → Fin n)
    (k : Fin (m * n + 1)) {i : Fin (m * (n + 1))} (h1 : k.val ≤ i.val) (h2 : i.val < k.val + m) :
    insertBlockFun w k i = Fin.last n := by
  have hnot : ¬ i.val < k.val := by omega
  simp [insertBlockFun, hnot, h2]

namespace GeneralizedStirlingPerm

/-- Insert a contiguous block of `m` copies of the largest letter `Fin.last n` into
`w : GeneralizedStirlingPerm m n` starting at index `k : Fin (m * n + 1)`. -/
def insertBlock {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) :
    GeneralizedStirlingPerm m (n + 1) where
  toFun := insertBlockFun w k
  count_eq' v := by
    have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
    induction v using Fin.lastCases with
    | last =>
      have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
      refine Eq.trans (Finset.card_bij
        (fun (r : Fin m) _ ↦ (⟨k.val + r.val, by omega⟩ : Fin (m * (n + 1))))
        (fun r _ ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_) (fun i hi ↦ ?_)).symm hcard
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact insertBlockFun_mem_block w k (by simp) (by simp [r.isLt])
      · have hval : k.val + r₁.val = k.val + r₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      · have hval : insertBlockFun w k i = Fin.last n := (Finset.mem_filter.mp hi).2
        rcases eq_block_or_blockGapMap k i with ⟨h1, h2⟩ | ⟨j, hj⟩
        · refine ⟨⟨i.val - k.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only
          omega
        · exfalso
          rw [← hj, insertBlockFun_blockGapMap] at hval
          exact (Fin.castSucc_lt_last (w j)).ne hval
    | cast u =>
      have hcnt : (Finset.univ.filter fun j : Fin (m * n) ↦ w j = u).card = m := w.count_eq u
      refine Eq.trans (Finset.card_bij (fun j _ ↦ blockGapMap k j)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ (blockGapMap_strictMono k).injective h)
        (fun i hi ↦ ?_)).symm hcnt
      · rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by rw [insertBlockFun_blockGapMap, hj.2]⟩
      · have hval : insertBlockFun w k i = u.castSucc := (Finset.mem_filter.mp hi).2
        rcases eq_block_or_blockGapMap k i with ⟨h1, h2⟩ | ⟨j, hj⟩
        · exfalso
          rw [insertBlockFun_mem_block w k h1 h2] at hval
          exact (Fin.castSucc_lt_last u).ne hval.symm
        · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj⟩
          rw [← hj, insertBlockFun_blockGapMap, Fin.castSucc_inj] at hval
          exact hval
  stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃ := by
    rcases eq_block_or_blockGapMap k i₁ with ⟨h1a, h1b⟩ | ⟨j₁, rfl⟩
    · rw [insertBlockFun_mem_block w k h1a h1b] at h₁₃ ⊢
      rcases eq_block_or_blockGapMap k i₃ with ⟨_h3a, _h3b⟩ | ⟨j₃, rfl⟩
      · have h2a : k.val ≤ i₂.val := by have : i₁.val < i₂.val := h₁₂; omega
        have h2b : i₂.val < k.val + m := by have : i₂.val < i₃.val := h₂₃; omega
        rw [insertBlockFun_mem_block w k h2a h2b]
      · rw [insertBlockFun_blockGapMap] at h₁₃
        exact absurd h₁₃.symm (Fin.castSucc_lt_last _).ne
    · rcases eq_block_or_blockGapMap k i₃ with ⟨h3a, h3b⟩ | ⟨j₃, rfl⟩
      · rw [insertBlockFun_blockGapMap, insertBlockFun_mem_block w k h3a h3b] at h₁₃
        exact absurd h₁₃ (Fin.castSucc_lt_last _).ne
      · rw [insertBlockFun_blockGapMap, insertBlockFun_blockGapMap, Fin.castSucc_inj] at h₁₃
        rw [insertBlockFun_blockGapMap]
        rcases eq_block_or_blockGapMap k i₂ with ⟨h2a, h2b⟩ | ⟨j₂, rfl⟩
        · rw [insertBlockFun_mem_block w k h2a h2b]
          exact Fin.le_last _
        · rw [insertBlockFun_blockGapMap]
          have hj₁₂ : j₁ < j₂ := (blockGapMap_strictMono k).lt_iff_lt.mp h₁₂
          have hj₂₃ : j₂ < j₃ := (blockGapMap_strictMono k).lt_iff_lt.mp h₂₃
          exact Fin.castSucc_le_castSucc_iff.mpr (w.stirling hj₁₂ hj₂₃ h₁₃)

/-- Pointwise evaluation of `insertBlock` strictly before index `k`. -/
theorem insertBlock_apply_lt {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1))
    {i : Fin (m * (n + 1))} (hi : i.val < k.val) :
    w.insertBlock k i = (w ⟨i.val, by omega⟩).castSucc := by
  change insertBlockFun w k i = _
  simp [insertBlockFun, hi]

/-- Pointwise evaluation of `insertBlock` inside the inserted block `[k, k + m)`. -/
theorem insertBlock_apply_mem {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1))
    {i : Fin (m * (n + 1))} (h1 : k.val ≤ i.val) (h2 : i.val < k.val + m) :
    w.insertBlock k i = Fin.last n :=
  insertBlockFun_mem_block w k h1 h2

/-- Pointwise evaluation of `insertBlock` at or after `k + m`. -/
theorem insertBlock_apply_ge {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1))
    {i : Fin (m * (n + 1))} (hi : k.val + m ≤ i.val) :
    w.insertBlock k i =
      (w ⟨i.val - m,
        by have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n; omega⟩).castSucc := by
  change insertBlockFun w k i = _
  have h1 : ¬ i.val < k.val := by omega
  have h2 : ¬ i.val < k.val + m := by omega
  simp [insertBlockFun, h1, h2]

private theorem insertBlock_blockGapMap {m n : ℕ} (w : GeneralizedStirlingPerm m n)
    (k : Fin (m * n + 1)) (j : Fin (m * n)) :
    w.insertBlock k (blockGapMap k j) = (w j).castSucc :=
  insertBlockFun_blockGapMap w k j

end GeneralizedStirlingPerm

private theorem lastFiber_nonempty {m n : ℕ} (hm : 1 ≤ m)
    (z : GeneralizedStirlingPerm m (n + 1)) :
    (Finset.univ.filter fun i : Fin (m * (n + 1)) ↦ z i = Fin.last n).Nonempty :=
  Finset.card_pos.mp (by rw [z.count_eq]; omega)

private theorem lastFiber_eq_Icc {m n : ℕ} (hm : 1 ≤ m)
    (z : GeneralizedStirlingPerm m (n + 1)) :
    let S := Finset.univ.filter fun i : Fin (m * (n + 1)) ↦ z i = Fin.last n
    S = Finset.Icc (S.min' (lastFiber_nonempty hm z)) (S.max' (lastFiber_nonempty hm z)) := by
  intro S
  have hne := lastFiber_nonempty hm z
  let p := S.min' hne
  let q := S.max' hne
  have hp : z p = Fin.last n := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hq : z q = Fin.last n := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  ext i
  simp only [Finset.mem_Icc]
  constructor
  · intro hi
    exact ⟨Finset.min'_le S i hi, Finset.le_max' S i hi⟩
  · rintro ⟨hpi, hiq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rcases eq_or_lt_of_le hpi with rfl | hp_lt
    · exact hp
    · rcases eq_or_lt_of_le hiq with rfl | hq_lt
      · exact hq
      · have hst := z.stirling hp_lt hq_lt (hp.trans hq.symm)
        rw [hp] at hst
        exact le_antisymm (Fin.le_last _) hst

private theorem lastFiber_max_val {m n : ℕ} (hm : 1 ≤ m)
    (z : GeneralizedStirlingPerm m (n + 1)) :
    let S := Finset.univ.filter fun i : Fin (m * (n + 1)) ↦ z i = Fin.last n
    (S.max' (lastFiber_nonempty hm z)).val + 1 = (S.min' (lastFiber_nonempty hm z)).val + m := by
  intro S
  have hne := lastFiber_nonempty hm z
  let p := S.min' hne
  let q := S.max' hne
  have hpq : p ≤ q := Finset.min'_le S q (Finset.max'_mem S hne)
  have heq : S = Finset.Icc p q := lastFiber_eq_Icc hm z
  have hcard : S.card = q.val + 1 - p.val := by rw [heq, Fin.card_Icc]
  have hcnt : S.card = m := z.count_eq (Fin.last n)
  have : p.val ≤ q.val := hpq
  omega

private def lastBlockStart {m n : ℕ} (hm : 1 ≤ m)
    (z : GeneralizedStirlingPerm m (n + 1)) : Fin (m * n + 1) :=
  let S := Finset.univ.filter fun i : Fin (m * (n + 1)) ↦ z i = Fin.last n
  have hne := lastFiber_nonempty hm z
  have hmax : (S.max' hne).val + 1 = (S.min' hne).val + m := lastFiber_max_val hm z
  ⟨(S.min' hne).val, by
    have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
    have := (S.max' hne).isLt
    omega⟩

private theorem apply_eq_last_iff_mem_block {m n : ℕ} (hm : 1 ≤ m)
    (z : GeneralizedStirlingPerm m (n + 1)) (i : Fin (m * (n + 1))) :
    z i = Fin.last n ↔
      (lastBlockStart hm z).val ≤ i.val ∧ i.val < (lastBlockStart hm z).val + m := by
  let S := Finset.univ.filter fun j : Fin (m * (n + 1)) ↦ z j = Fin.last n
  have hne := lastFiber_nonempty hm z
  have heq : S = Finset.Icc (S.min' hne) (S.max' hne) := lastFiber_eq_Icc hm z
  have hmax : (S.max' hne).val + 1 = (S.min' hne).val + m := lastFiber_max_val hm z
  have hmem : z i = Fin.last n ↔ i ∈ S := by simp [S]
  rw [hmem, heq, Finset.mem_Icc]
  change (S.min' hne).val ≤ i.val ∧ i.val ≤ (S.max' hne).val ↔
    (S.min' hne).val ≤ i.val ∧ i.val < (S.min' hne).val + m
  omega

private def deleteLastBlock {m n : ℕ} (hm : 1 ≤ m)
    (z : GeneralizedStirlingPerm m (n + 1)) : GeneralizedStirlingPerm m n :=
  let k := lastBlockStart hm z
  have hlt : ∀ j : Fin (m * n), (z (blockGapMap k j)).val < n := fun j ↦ by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (z (blockGapMap k j)).isLt) fun h ↦ ?_
    have hlast : z (blockGapMap k j) = Fin.last n := Fin.ext h
    exact blockGapMap_not_mem_block k j ((apply_eq_last_iff_mem_block hm z _).mp hlast)
  { toFun := fun j ↦ ⟨(z (blockGapMap k j)).val, hlt j⟩
    count_eq' := fun v ↦ by
      have hcnt : (Finset.univ.filter fun i : Fin (m * (n + 1)) ↦ z i = v.castSucc).card = m :=
        z.count_eq v.castSucc
      refine Eq.trans ?_ hcnt
      refine Finset.card_bij (fun j _ ↦ blockGapMap k j)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ (blockGapMap_strictMono k).injective h)
        (fun i hi ↦ ?_)
      · rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
        exact congrArg (Fin.val : Fin n → ℕ) hj.2
      · have hval : z i = v.castSucc := (Finset.mem_filter.mp hi).2
        rcases eq_block_or_blockGapMap k i with ⟨h1, h2⟩ | ⟨j, hj⟩
        · exfalso
          have hlast := (apply_eq_last_iff_mem_block hm z i).mpr ⟨h1, h2⟩
          rw [hlast] at hval
          exact (Fin.castSucc_lt_last v).ne hval.symm
        · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.ext ?_⟩, hj⟩
          have hval' : z (blockGapMap k j) = v.castSucc := hj.symm ▸ hval
          exact congrArg (Fin.val : Fin (n + 1) → ℕ) hval'
    stirling' := fun j₁ j₂ j₃ h₁₂ h₂₃ h₁₃ ↦ by
      have h13_val : (z (blockGapMap k j₁)).val = (z (blockGapMap k j₃)).val :=
        congrArg (Fin.val : Fin n → ℕ) h₁₃
      exact z.stirling (blockGapMap_strictMono k h₁₂) (blockGapMap_strictMono k h₂₃)
        (Fin.ext h13_val) }

private theorem lastBlockStart_insertBlock {m n : ℕ} (hm : 1 ≤ m)
    (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) :
    lastBlockStart hm (w.insertBlock k) = k := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  let S := Finset.univ.filter fun i : Fin (m * (n + 1)) ↦ w.insertBlock k i = Fin.last n
  have hne := lastFiber_nonempty hm (w.insertBlock k)
  let ik : Fin (m * (n + 1)) := ⟨k.val, by omega⟩
  have hik : ik ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, w.insertBlock_apply_mem k (by simp [ik]) (by simp [ik]; omega)⟩
  have hle1 : (S.min' hne).val ≤ k.val := Finset.min'_le S ik hik
  have hmem : w.insertBlock k (S.min' hne) = Fin.last n :=
    (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hle2 : k.val ≤ (S.min' hne).val := by
    rcases eq_block_or_blockGapMap k (S.min' hne) with ⟨h1, _⟩ | ⟨j, hj⟩
    · exact h1
    · exfalso
      rw [← hj, w.insertBlock_blockGapMap] at hmem
      exact (Fin.castSucc_lt_last (w j)).ne hmem
  exact Fin.ext (le_antisymm hle1 hle2)

/-- **Block-insertion equivalence**: for `1 ≤ m`, inserting `m` adjacent copies of `Fin.last n`
at one of the `m * n + 1` slots gives a bijection
`GeneralizedStirlingPerm m n × Fin (m * n + 1) ≃ GeneralizedStirlingPerm m (n + 1)`. -/
def insertBlockEquiv (m n : ℕ) (hm : 1 ≤ m) :
    GeneralizedStirlingPerm m n × Fin (m * n + 1) ≃ GeneralizedStirlingPerm m (n + 1) where
  toFun p := p.1.insertBlock p.2
  invFun z := (deleteLastBlock hm z, lastBlockStart hm z)
  left_inv p := by
    rcases p with ⟨w, k⟩
    have hk : lastBlockStart hm (w.insertBlock k) = k := lastBlockStart_insertBlock hm w k
    refine Prod.ext ?_ hk
    ext j
    change ((w.insertBlock k) (blockGapMap (lastBlockStart hm (w.insertBlock k)) j)).val = (w j).val
    rw [hk, w.insertBlock_blockGapMap]
    rfl
  right_inv z := by
    ext i
    let k := lastBlockStart hm z
    change ((deleteLastBlock hm z).insertBlock k i).val = (z i).val
    rcases eq_block_or_blockGapMap k i with ⟨h1, h2⟩ | ⟨j, rfl⟩
    · rw [(deleteLastBlock hm z).insertBlock_apply_mem k h1 h2,
        (apply_eq_last_iff_mem_block hm z i).mpr ⟨h1, h2⟩]
    · rw [(deleteLastBlock hm z).insertBlock_blockGapMap k j]
      rfl

/-- Pointwise evaluation of `PaperLib.Combinatorics.insertBlockEquiv`. -/
@[simp, grind =]
theorem insertBlockEquiv_apply (m n : ℕ) (hm : 1 ≤ m)
    (p : GeneralizedStirlingPerm m n × Fin (m * n + 1)) :
    insertBlockEquiv m n hm p = p.1.insertBlock p.2 := by
  rfl

/-- **Generalized Gessel–Stanley enumeration**: for `1 ≤ m`, the number of `m`-Stirling
permutations of order `n` equals `∏ k ∈ Finset.range n, (m * k + 1)`. -/
theorem card_generalizedStirlingPerm (m n : ℕ) (hm : 1 ≤ m) :
    Fintype.card (GeneralizedStirlingPerm m n) = ∏ k ∈ Finset.range n, (m * k + 1) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero]
    let w₀ : GeneralizedStirlingPerm m 0 :=
      { toFun := fun i ↦ Fin.elim0 (by simpa using i)
        count_eq' := fun v ↦ Fin.elim0 v
        stirling' := fun i _ _ _ _ _ ↦ Fin.elim0 (by simpa using i) }
    have huniq : Unique (GeneralizedStirlingPerm m 0) :=
      { default := w₀
        uniq := fun w ↦
          GeneralizedStirlingPerm.ext (funext fun i ↦ Fin.elim0 (by simpa using i)) }
    exact Fintype.card_unique
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    calc
      Fintype.card (GeneralizedStirlingPerm m (n + 1))
          = Fintype.card (GeneralizedStirlingPerm m n × Fin (m * n + 1)) :=
            Fintype.card_congr (insertBlockEquiv m n hm).symm
      _ = Fintype.card (GeneralizedStirlingPerm m n) * (m * n + 1) := by
            rw [Fintype.card_prod, Fintype.card_fin]

end BlockInsertion

/-! ### Descent count under block insertion -/

namespace GeneralizedStirlingPerm

section DescentStep

/-- Insertion slot `k : Fin (m * n + 1)` is a *descent slot* of `w : GeneralizedStirlingPerm m n`
if `k > 0` and position `k - 1` is a descent of `w`. -/
def IsDescentSlot {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) : Prop :=
  ∃ h : 0 < k.val, w.IsDescentAt ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentSlot`. -/
theorem isDescentSlot_def {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) :
    w.IsDescentSlot k ↔ ∃ h : 0 < k.val, w.IsDescentAt ⟨k.val - 1, by omega⟩ := by
  rfl

/-- Characterization of `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentSlot`. -/
theorem isDescentSlot_iff {m n : ℕ} (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) :
    w.IsDescentSlot k ↔ ∃ h : 0 < k.val, w.IsDescentAt ⟨k.val - 1, by omega⟩ := by
  rfl

/-- Decidability instance for `PaperLib.Combinatorics.GeneralizedStirlingPerm.IsDescentSlot`. -/
instance instDecidablePredIsDescentSlot {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    DecidablePred w.IsDescentSlot := fun k ↦
  if hk : 0 < k.val then
    if hd : w.IsDescentAt ⟨k.val - 1, by omega⟩ then
      isTrue ((w.isDescentSlot_iff k).mpr ⟨hk, hd⟩)
    else
      isFalse (fun h ↦ hd ((w.isDescentSlot_iff k).mp h).2)
  else
    isFalse (fun h ↦ hk ((w.isDescentSlot_iff k).mp h).1)

/-- The number of descent slots of `w` equals `w.descentCount`. -/
theorem card_filter_isDescentSlot {m n : ℕ} (w : GeneralizedStirlingPerm m n) :
    (Finset.univ.filter w.IsDescentSlot).card = w.descentCount := by
  rw [descentCount_def]
  refine (Finset.card_bij (fun (i : Fin (m * n)) _ ↦ (⟨i.val + 1, by omega⟩ : Fin (m * n + 1)))
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun k hk ↦ ?_)).symm
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (w.isDescentSlot_iff _).mpr ?_⟩
    exact ⟨Nat.succ_pos i.val, by simpa [mem_descentSet] using hi⟩
  · exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  · rcases (w.isDescentSlot_iff k).mp (Finset.mem_filter.mp hk).2 with ⟨hpos, hd⟩
    refine ⟨⟨k.val - 1, by omega⟩, (w.mem_descentSet _).mpr hd, Fin.ext ?_⟩
    dsimp only
    omega

private theorem isDescentAt_insertBlock_blockEnd {m n : ℕ} (hm : 1 ≤ m)
    (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) :
    (w.insertBlock k).IsDescentAt
      ⟨k.val + m - 1, by have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n; omega⟩ := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  rw [isDescentAt_iff]
  by_cases hlast : k.val = m * n
  · left
    dsimp only
    omega
  · right
    have hlt : k.val + m - 1 + 1 < m * (n + 1) := by omega
    refine ⟨hlt, ?_⟩
    rw [w.insertBlock_apply_ge k (by dsimp only; omega),
      w.insertBlock_apply_mem k (by dsimp only; omega) (by dsimp only; omega)]
    exact Fin.castSucc_lt_last _

private theorem not_isDescentAt_insertBlock_blockInit {m n : ℕ}
    (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) {i : Fin (m * (n + 1))}
    (h1 : k.val ≤ i.val) (h2 : i.val + 1 < k.val + m) :
    ¬ (w.insertBlock k).IsDescentAt i := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  rw [isDescentAt_iff]
  rintro (hlast | ⟨hlt, hdesc⟩)
  · omega
  · rw [w.insertBlock_apply_mem k h1 (by omega),
      w.insertBlock_apply_mem k (by dsimp only; omega) (by dsimp only; omega)] at hdesc
    exact lt_irrefl _ hdesc

private theorem not_isDescentAt_insertBlock_pred {m n : ℕ} (hm : 1 ≤ m)
    (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) {j : Fin (m * n)}
    (hj : j.val + 1 = k.val) :
    ¬ (w.insertBlock k).IsDescentAt (blockGapMap k j) := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  have hval : (blockGapMap k j).val = j.val := blockGapMap_apply_lt k (by omega)
  rw [isDescentAt_iff]
  rintro (hlast | ⟨hlt, hdesc⟩)
  · omega
  · rw [w.insertBlock_blockGapMap,
      w.insertBlock_apply_mem k (by dsimp only; omega) (by dsimp only; omega)] at hdesc
    exact not_lt_of_ge (Fin.le_last _) hdesc

private theorem isDescentAt_insertBlock_blockGapMap_iff {m n : ℕ}
    (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) {j : Fin (m * n)}
    (hj : j.val + 1 ≠ k.val) :
    (w.insertBlock k).IsDescentAt (blockGapMap k j) ↔ w.IsDescentAt j := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  by_cases hjk : j.val < k.val
  · have hlt1 : (blockGapMap k j).val = j.val := blockGapMap_apply_lt k hjk
    have hlt_mn : j.val + 1 < m * n := by omega
    have hlt_mns : (blockGapMap k j).val + 1 < m * (n + 1) := by omega
    rw [isDescentAt_iff, isDescentAt_iff]
    constructor
    · rintro (hlast | ⟨_, hdesc⟩)
      · omega
      · right
        refine ⟨hlt_mn, ?_⟩
        rw [w.insertBlock_blockGapMap, w.insertBlock_apply_lt k (by dsimp only; omega)] at hdesc
        have heq : (⟨(blockGapMap k j).val + 1, by omega⟩ : Fin (m * n)) = ⟨j.val + 1, hlt_mn⟩ :=
          Fin.ext (by simp [hlt1])
        rw [heq] at hdesc
        exact Fin.castSucc_lt_castSucc_iff.mp hdesc
    · rintro (hlast | ⟨_, hdesc⟩)
      · omega
      · right
        refine ⟨hlt_mns, ?_⟩
        rw [w.insertBlock_blockGapMap, w.insertBlock_apply_lt k (by dsimp only; omega)]
        have heq : (⟨(blockGapMap k j).val + 1, by omega⟩ : Fin (m * n)) = ⟨j.val + 1, hlt_mn⟩ :=
          Fin.ext (by simp [hlt1])
        rw [heq]
        exact Fin.castSucc_lt_castSucc_iff.mpr hdesc
  · have hge : (blockGapMap k j).val = j.val + m := blockGapMap_apply_ge k hjk
    rw [isDescentAt_iff, isDescentAt_iff]
    constructor
    · rintro (hlast | ⟨hlt, hdesc⟩)
      · exact Or.inl (by omega)
      · right
        have hlt_mn : j.val + 1 < m * n := by omega
        refine ⟨hlt_mn, ?_⟩
        rw [w.insertBlock_blockGapMap, w.insertBlock_apply_ge k (by dsimp only; omega)] at hdesc
        have heq :
            (⟨(blockGapMap k j).val + 1 - m, by omega⟩ : Fin (m * n)) = ⟨j.val + 1, hlt_mn⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq] at hdesc
        exact Fin.castSucc_lt_castSucc_iff.mp hdesc
    · rintro (hlast | ⟨hlt, hdesc⟩)
      · exact Or.inl (by omega)
      · right
        have hlt_mns : (blockGapMap k j).val + 1 < m * (n + 1) := by omega
        refine ⟨hlt_mns, ?_⟩
        rw [w.insertBlock_blockGapMap, w.insertBlock_apply_ge k (by dsimp only; omega)]
        have heq :
            (⟨(blockGapMap k j).val + 1 - m, by omega⟩ : Fin (m * n)) = ⟨j.val + 1, hlt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq]
        exact Fin.castSucc_lt_castSucc_iff.mpr hdesc

/-- **Descent-count transition under block insertion**: for `1 ≤ m`, inserting a block of `m`
copies of `Fin.last n` into `w` at slot `k` preserves `descentCount` if `k` is a descent slot of
`w`, and increases `descentCount` by `1` otherwise. -/
theorem descentCount_insertBlock {m n : ℕ} (hm : 1 ≤ m)
    (w : GeneralizedStirlingPerm m n) (k : Fin (m * n + 1)) :
    if w.IsDescentSlot k then
      (w.insertBlock k).descentCount = w.descentCount
    else
      (w.insertBlock k).descentCount = w.descentCount + 1 := by
  have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
  let b : Fin (m * (n + 1)) := ⟨k.val + m - 1, by omega⟩
  let f : Fin (m * n) ↪ Fin (m * (n + 1)) := ⟨blockGapMap k, (blockGapMap_strictMono k).injective⟩
  have hb_block : k.val ≤ b.val ∧ b.val < k.val + m := ⟨by dsimp [b]; omega, by dsimp [b]; omega⟩
  have hb_not_mem : ∀ s : Finset (Fin (m * n)), b ∉ s.map f := fun s hs ↦ by
    rcases Finset.mem_map.mp hs with ⟨j, _, hj⟩
    have hj' : blockGapMap k j = b := hj
    exact blockGapMap_not_mem_block k j (hj' ▸ hb_block)
  split_ifs with hslot
  · rcases (w.isDescentSlot_iff k).mp hslot with ⟨hk_pos, hd⟩
    let j₀ : Fin (m * n) := ⟨k.val - 1, by omega⟩
    have hj₀_mem : j₀ ∈ w.descentSet := (w.mem_descentSet j₀).mpr hd
    have hset : (w.insertBlock k).descentSet = insert b ((w.descentSet.erase j₀).map f) := by
      ext i
      rw [mem_descentSet, Finset.mem_insert, Finset.mem_map]
      rcases eq_block_or_blockGapMap k i with ⟨h1, h2⟩ | ⟨j, rfl⟩
      · by_cases hib : i = b
        · subst hib
          exact iff_of_true (isDescentAt_insertBlock_blockEnd hm w k) (Or.inl rfl)
        · have hlt : i.val + 1 < k.val + m := by
            have : i.val ≠ k.val + m - 1 := fun h ↦ hib (Fin.ext h)
            omega
          refine iff_of_false (not_isDescentAt_insertBlock_blockInit w k h1 hlt) ?_
          rintro (rfl | ⟨j, _, hj⟩)
          · exact hib rfl
          · have hj' : blockGapMap k j = i := hj
            exact blockGapMap_not_mem_block k j (hj' ▸ ⟨h1, h2⟩)
      · have hne_b : blockGapMap k j ≠ b := fun h ↦
          blockGapMap_not_mem_block k j (h ▸ hb_block)
        simp only [hne_b, false_or]
        by_cases hj : j.val + 1 = k.val
        · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
          subst hjeq
          refine iff_of_false (not_isDescentAt_insertBlock_pred hm w k hj) ?_
          rintro ⟨j', hj', hfj⟩
          exact (Finset.mem_erase.mp hj').1 (f.injective hfj)
        · have hjne : j ≠ j₀ := fun h ↦ hj (by rw [h]; dsimp [j₀]; omega)
          rw [isDescentAt_insertBlock_blockGapMap_iff w k hj]
          exact ⟨fun hjd ↦ ⟨j, Finset.mem_erase.mpr ⟨hjne, (w.mem_descentSet j).mpr hjd⟩, rfl⟩,
            fun ⟨j', hj', hfj⟩ ↦ (f.injective hfj) ▸ (w.mem_descentSet j').mp
              (Finset.mem_erase.mp hj').2⟩
    rw [descentCount_def, hset, Finset.card_insert_of_notMem (hb_not_mem _), Finset.card_map,
      Finset.card_erase_of_mem hj₀_mem, descentCount_def]
    have hpos : 0 < w.descentSet.card := Finset.card_pos.mpr ⟨j₀, hj₀_mem⟩
    omega
  · have hset : (w.insertBlock k).descentSet = insert b (w.descentSet.map f) := by
      ext i
      rw [mem_descentSet, Finset.mem_insert, Finset.mem_map]
      rcases eq_block_or_blockGapMap k i with ⟨h1, h2⟩ | ⟨j, rfl⟩
      · by_cases hib : i = b
        · subst hib
          exact iff_of_true (isDescentAt_insertBlock_blockEnd hm w k) (Or.inl rfl)
        · have hlt : i.val + 1 < k.val + m := by
            have : i.val ≠ k.val + m - 1 := fun h ↦ hib (Fin.ext h)
            omega
          refine iff_of_false (not_isDescentAt_insertBlock_blockInit w k h1 hlt) ?_
          rintro (rfl | ⟨j, _, hj⟩)
          · exact hib rfl
          · have hj' : blockGapMap k j = i := hj
            exact blockGapMap_not_mem_block k j (hj' ▸ ⟨h1, h2⟩)
      · have hne_b : blockGapMap k j ≠ b := fun h ↦
          blockGapMap_not_mem_block k j (h ▸ hb_block)
        simp only [hne_b, false_or]
        by_cases hj : j.val + 1 = k.val
        · have hnd : ¬ w.IsDescentAt j := fun hd ↦ hslot ((w.isDescentSlot_iff k).mpr
            ⟨by omega, by
              have hjeq : (⟨k.val - 1, by omega⟩ : Fin (m * n)) = j :=
                  Fin.ext (by dsimp only; omega)
              rwa [hjeq]⟩)
          refine iff_of_false (not_isDescentAt_insertBlock_pred hm w k hj) ?_
          rintro ⟨j', hj', hfj⟩
          exact hnd ((f.injective hfj) ▸ (w.mem_descentSet j').mp hj')
        · rw [isDescentAt_insertBlock_blockGapMap_iff w k hj]
          exact ⟨fun hjd ↦ ⟨j, (w.mem_descentSet j).mpr hjd, rfl⟩,
            fun ⟨j', hj', hfj⟩ ↦ (f.injective hfj) ▸ (w.mem_descentSet j').mp hj'⟩
    rw [descentCount_def, hset, Finset.card_insert_of_notMem (hb_not_mem _), Finset.card_map,
      descentCount_def]

end DescentStep

end GeneralizedStirlingPerm

/-! ### `m`-Stirling Eulerian numbers and polynomials -/

section EulerianNumbers

/-- The *`m`-Stirling Eulerian number* `stirlingEulerianNumber m n k` counts the number of
generalized `m`-Stirling permutations of order `n + 1` having exactly `k + 1` descents. -/
def stirlingEulerianNumber (m n k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : GeneralizedStirlingPerm m (n + 1) ↦ w.descentCount = k + 1).card

/-- Definitional unfolding of `PaperLib.Combinatorics.stirlingEulerianNumber`. -/
theorem stirlingEulerianNumber_def (m n k : ℕ) :
    stirlingEulerianNumber m n k =
      (Finset.univ.filter fun w : GeneralizedStirlingPerm m (n + 1) ↦
        w.descentCount = k + 1).card := by
  rfl

/-- `stirlingEulerianNumber m n k = 0` whenever `n < k`. -/
theorem stirlingEulerianNumber_eq_zero_of_lt {m n k : ℕ} (hk : n < k) :
    stirlingEulerianNumber m n k = 0 := by
  rw [stirlingEulerianNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hcnt
  have hle := w.descentCount_le
  omega

/-- For `1 ≤ m`, `stirlingEulerianNumber m 0 0 = 1`. -/
theorem stirlingEulerianNumber_zero_zero {m : ℕ} (hm : 1 ≤ m) :
    stirlingEulerianNumber m 0 0 = 1 := by
  rw [stirlingEulerianNumber_def]
  have huniv :
      (Finset.univ.filter fun w : GeneralizedStirlingPerm m 1 ↦ w.descentCount = 1) =
        Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 := w.one_le_descentCount hm le_rfl
    have h2 := w.descentCount_le
    omega
  rw [huniv, Finset.card_univ, card_generalizedStirlingPerm m 1 hm]
  simp

private theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ p (a, b)).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem card_filter_descentCount_succ {m : ℕ} (hm : 1 ≤ m) (n d : ℕ) :
    (Finset.univ.filter fun z : GeneralizedStirlingPerm m (n + 2) ↦
        z.descentCount = d + 1).card =
      (d + 1) * (Finset.univ.filter fun w : GeneralizedStirlingPerm m (n + 1) ↦
          w.descentCount = d + 1).card +
        (m * (n + 1) + 1 - d) * (Finset.univ.filter fun w : GeneralizedStirlingPerm m (n + 1) ↦
          w.descentCount = d).card := by
  let S : Finset (GeneralizedStirlingPerm m (n + 1) × Fin (m * (n + 1) + 1)) :=
    Finset.univ.filter fun p ↦ (p.1.insertBlock p.2).descentCount = d + 1
  have hbij :
      (Finset.univ.filter fun z : GeneralizedStirlingPerm m (n + 2) ↦
          z.descentCount = d + 1).card = S.card := by
    refine (Finset.card_bij (fun p _ ↦ insertBlockEquiv m (n + 1) hm p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ (insertBlockEquiv m (n + 1) hm).injective h)
      (fun z hz ↦ ⟨(insertBlockEquiv m (n + 1) hm).symm z, ?_,
        (insertBlockEquiv m (n + 1) hm).apply_symm_apply z⟩)).symm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (insertBlockEquiv m (n + 1) hm
      ((insertBlockEquiv m (n + 1) hm).symm z)).descentCount = d + 1
    rw [(insertBlockEquiv m (n + 1) hm).apply_symm_apply]
    exact (Finset.mem_filter.mp hz).2
  rw [hbij, ← Finset.card_filter_add_card_filter_not (fun p ↦ p.1.IsDescentSlot p.2)]
  have hfilt₁ :
      (S.filter fun p ↦ p.1.IsDescentSlot p.2) =
        Finset.univ.filter fun p : GeneralizedStirlingPerm m (n + 1) × Fin (m * (n + 1) + 1) ↦
          (p.1.insertBlock p.2).descentCount = d + 1 ∧ p.1.IsDescentSlot p.2 := by
    ext p; simp [S]
  have hfilt₂ :
      (S.filter fun p ↦ ¬ p.1.IsDescentSlot p.2) =
        Finset.univ.filter fun p : GeneralizedStirlingPerm m (n + 1) × Fin (m * (n + 1) + 1) ↦
          (p.1.insertBlock p.2).descentCount = d + 1 ∧ ¬ p.1.IsDescentSlot p.2 := by
    ext p; simp [S]
  rw [hfilt₁, hfilt₂, card_filter_prod, card_filter_prod]
  have hterm₁ :
      ∀ w : GeneralizedStirlingPerm m (n + 1),
        (Finset.univ.filter fun k : Fin (m * (n + 1) + 1) ↦
            (w.insertBlock k).descentCount = d + 1 ∧ w.IsDescentSlot k).card =
          if w.descentCount = d + 1 then d + 1 else 0 := fun w ↦ by
    split_ifs with hw
    · have heq :
          (Finset.univ.filter fun k : Fin (m * (n + 1) + 1) ↦
              (w.insertBlock k).descentCount = d + 1 ∧ w.IsDescentSlot k) =
            Finset.univ.filter w.IsDescentSlot := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hslot
        have hstep := w.descentCount_insertBlock hm k
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hslot hn), hw] at hstep
        exact hstep
      rw [heq, w.card_filter_isDescentSlot, hw]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro k _ ⟨hcnt, hslot⟩
      have hstep := w.descentCount_insertBlock hm k
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hslot hn)] at hstep
      exact hw (hstep.symm.trans hcnt)
  have hterm₂ :
      ∀ w : GeneralizedStirlingPerm m (n + 1),
        (Finset.univ.filter fun k : Fin (m * (n + 1) + 1) ↦
            (w.insertBlock k).descentCount = d + 1 ∧ ¬ w.IsDescentSlot k).card =
          if w.descentCount = d then m * (n + 1) + 1 - d else 0 := fun w ↦ by
    split_ifs with hw
    · have heq :
          (Finset.univ.filter fun k : Fin (m * (n + 1) + 1) ↦
              (w.insertBlock k).descentCount = d + 1 ∧ ¬ w.IsDescentSlot k) =
            Finset.univ.filter (fun k ↦ ¬ w.IsDescentSlot k) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hnslot
        have hstep := w.descentCount_insertBlock hm k
        rw [ite_eq_right_iff.mpr (fun hs ↦ absurd hs hnslot), hw] at hstep
        exact hstep
      rw [heq]
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) w.IsDescentSlot
      rw [Finset.card_univ, Fintype.card_fin, w.card_filter_isDescentSlot, hw] at htot
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro k _ ⟨hcnt, hnslot⟩
      have hstep := w.descentCount_insertBlock hm k
      rw [ite_eq_right_iff.mpr (fun hs ↦ absurd hs hnslot)] at hstep
      exact hw (Nat.succ.inj (hstep.symm.trans hcnt))
  simp_rw [hterm₁, hterm₂]
  simp [Finset.sum_ite, mul_comm]

/-- For `1 ≤ m`, `stirlingEulerianNumber m n 0 = 1` for every `n : ℕ`. -/
theorem stirlingEulerianNumber_zero_right {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    stirlingEulerianNumber m n 0 = 1 := by
  induction n with
  | zero => exact stirlingEulerianNumber_zero_zero hm
  | succ n ih =>
    rw [stirlingEulerianNumber_def, card_filter_descentCount_succ hm n 0]
    have hzero :
        (Finset.univ.filter fun w : GeneralizedStirlingPerm m (n + 1) ↦
            w.descentCount = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hcnt
      have h1 := w.one_le_descentCount hm (Nat.succ_pos n)
      omega
    simp only [hzero, mul_zero, add_zero, zero_add, one_mul]
    rw [← stirlingEulerianNumber_def, ih]

/-- For `1 ≤ m`, `stirlingEulerianNumber m (n + 1) 0 = 1`. -/
theorem stirlingEulerianNumber_succ_zero {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    stirlingEulerianNumber m (n + 1) 0 = 1 :=
  stirlingEulerianNumber_zero_right hm (n + 1)

/-- **Recurrence for `m`-Stirling Eulerian numbers**: for `1 ≤ m`,
`stirlingEulerianNumber m (n + 1) (k + 1) = (k + 2) * stirlingEulerianNumber m n (k + 1) +
(m * (n + 1) - k) * stirlingEulerianNumber m n k`. -/
theorem stirlingEulerianNumber_succ_succ {m : ℕ} (hm : 1 ≤ m) (n k : ℕ) :
    stirlingEulerianNumber m (n + 1) (k + 1) =
      (k + 2) * stirlingEulerianNumber m n (k + 1) +
        (m * (n + 1) - k) * stirlingEulerianNumber m n k := by
  rw [stirlingEulerianNumber_def, card_filter_descentCount_succ hm n (k + 1)]
  simp only [stirlingEulerianNumber_def, Nat.add_sub_add_right]

/-- The row sum of `m`-Stirling Eulerian numbers equals the generalized double factorial
`∏ j ∈ Finset.range (n + 1), (m * j + 1)`. -/
theorem sum_stirlingEulerianNumber {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), stirlingEulerianNumber m n k =
      ∏ j ∈ Finset.range (n + 1), (m * j + 1) := by
  rw [← card_generalizedStirlingPerm m (n + 1) hm]
  have hmaps :
      ∀ w ∈ (Finset.univ : Finset (GeneralizedStirlingPerm m (n + 1))),
        w.descentCount - 1 ∈ Finset.range (n + 1) := fun w _ ↦ by
    rw [Finset.mem_range]
    have h1 := w.one_le_descentCount hm (Nat.succ_pos n)
    have h2 := w.descentCount_le
    omega
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stirlingEulerianNumber_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := w.one_le_descentCount hm (Nat.succ_pos n)
  omega

/-- At `m = 1`, the `1`-Stirling Eulerian numbers recover the classical Eulerian numbers
`Nat.eulerianNumber (n + 1) k`. -/
theorem stirlingEulerianNumber_one_eq_eulerianNumber (n k : ℕ) :
    stirlingEulerianNumber 1 n k = Nat.eulerianNumber (n + 1) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [stirlingEulerianNumber_zero_zero le_rfl, Nat.eulerianNumber_succ_zero]
    | succ k =>
      rw [stirlingEulerianNumber_eq_zero_of_lt (Nat.zero_lt_succ k),
        Nat.eulerianNumber_eq_zero_of_le le_rfl (Nat.succ_le_succ (Nat.zero_le k))]
  | succ n ih =>
    cases k with
    | zero =>
      rw [stirlingEulerianNumber_succ_zero le_rfl, Nat.eulerianNumber_succ_zero]
    | succ k =>
      rw [stirlingEulerianNumber_succ_succ le_rfl n k, Nat.eulerianNumber_succ_succ, one_mul,
        ih (k + 1), ih k]

end EulerianNumbers

section EulerianPolynomials

/-- The *`m`-Stirling Eulerian polynomial* over a semiring `R`:
`∑ k ∈ Finset.range (n + 1), C (stirlingEulerianNumber m n k : R) * X ^ k`. -/
noncomputable def stirlingEulerianPoly (R : Type*) [Semiring R] (m n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (stirlingEulerianNumber m n k : R) * Polynomial.X ^ k

/-- Definitional unfolding of `PaperLib.Combinatorics.stirlingEulerianPoly`. -/
theorem stirlingEulerianPoly_def (R : Type*) [Semiring R] (m n : ℕ) :
    stirlingEulerianPoly R m n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (stirlingEulerianNumber m n k : R) * Polynomial.X ^ k := by
  rfl

/-- Every coefficient of `PaperLib.Combinatorics.stirlingEulerianPoly R m n` equals the
corresponding `m`-Stirling Eulerian number cast to `R`. -/
@[simp, grind =]
theorem coeff_stirlingEulerianPoly (R : Type*) [Semiring R] (m n k : ℕ) :
    (stirlingEulerianPoly R m n).coeff k = (stirlingEulerianNumber m n k : R) := by
  rw [stirlingEulerianPoly_def]
  change Polynomial.lcoeff R k
      (∑ j ∈ Finset.range (n + 1),
        Polynomial.C (stirlingEulerianNumber m n j : R) * Polynomial.X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    rw [stirlingEulerianNumber_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- For `1 ≤ m`, `stirlingEulerianPoly R m 0 = 1`. -/
theorem stirlingEulerianPoly_zero (R : Type*) [Semiring R] {m : ℕ} (hm : 1 ≤ m) :
    stirlingEulerianPoly R m 0 = 1 := by
  rw [stirlingEulerianPoly_def, Finset.sum_range_one, stirlingEulerianNumber_zero_zero hm]
  simp

/-- **Differential recurrence for `m`-Stirling Eulerian polynomials**: over any commutative ring
`R`, for `1 ≤ m`,
`stirlingEulerianPoly R m (n + 1) = (1 + C (m * (n + 1)) * X) * stirlingEulerianPoly R m n +
X * (1 - X) * (stirlingEulerianPoly R m n).derivative`. -/
theorem stirlingEulerianPoly_succ {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    stirlingEulerianPoly R m (n + 1) =
      (1 + Polynomial.C ((m * (n + 1) : ℕ) : R) * Polynomial.X) * stirlingEulerianPoly R m n +
        Polynomial.X * (1 - Polynomial.X) * (stirlingEulerianPoly R m n).derivative := by
  let P : Polynomial R := stirlingEulerianPoly R m n
  have hring :
      (1 + Polynomial.C ((m * (n + 1) : ℕ) : R) * Polynomial.X) * P +
          Polynomial.X * (1 - Polynomial.X) * P.derivative =
        P + Polynomial.C ((m * (n + 1) : ℕ) : R) * (Polynomial.X * P) +
          Polynomial.X * P.derivative - Polynomial.X * (Polynomial.X * P.derivative) := by
    ring
  rw [show (1 + Polynomial.C ((m * (n + 1) : ℕ) : R) * Polynomial.X) * stirlingEulerianPoly R m n +
      Polynomial.X * (1 - Polynomial.X) * (stirlingEulerianPoly R m n).derivative =
      P + Polynomial.C ((m * (n + 1) : ℕ) : R) * (Polynomial.X * P) +
      Polynomial.X * P.derivative - Polynomial.X * (Polynomial.X * P.derivative) from hring]
  ext j
  cases j with
  | zero =>
    simp [P, stirlingEulerianNumber_succ_zero hm, stirlingEulerianNumber_zero_right hm]
  | succ k =>
    simp only [coeff_stirlingEulerianPoly, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, P]
    have hX2 :
        (Polynomial.X * (stirlingEulerianPoly R m n).derivative).coeff k =
          (k : R) * (stirlingEulerianNumber m n k : R) := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, coeff_stirlingEulerianPoly]
        push_cast
        ring
    rw [hX2, stirlingEulerianNumber_succ_succ hm n k, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    by_cases hle : k ≤ m * (n + 1)
    · rw [Nat.cast_sub hle]
      push_cast
      ring
    · have hlt : n < k := by nlinarith
      rw [stirlingEulerianNumber_eq_zero_of_lt hlt]
      push_cast
      ring

end EulerianPolynomials

/-! ### Concrete examples -/

section Examples

example :
    IsGeneralizedStirlingPerm 3 2 (![0, 1, 1, 1, 0, 0] : Fin (3 * 2) → Fin 2) := by
  rw [isGeneralizedStirlingPerm_iff]
  refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
  · fin_cases v <;> decide
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

example :
    ¬ IsGeneralizedStirlingPerm 3 2 (![0, 1, 0, 1, 0, 1] : Fin (3 * 2) → Fin 2) := by
  rw [isGeneralizedStirlingPerm_iff]
  rintro ⟨_, hst⟩
  have hle := hst (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)
  exact absurd hle (by decide)

/-- Concrete value `stirlingEulerianNumber 2 1 1 = 2`. -/
theorem stirlingEulerianNumber_two_one_one : stirlingEulerianNumber 2 1 1 = 2 := by
  rw [stirlingEulerianNumber_succ_succ (by decide : 1 ≤ 2) 0 0,
    stirlingEulerianNumber_eq_zero_of_lt (by decide : 0 < 1),
    stirlingEulerianNumber_zero_zero (by decide : 1 ≤ 2)]

/-- Concrete value `stirlingEulerianNumber 2 2 1 = 8`. -/
theorem stirlingEulerianNumber_two_two_one : stirlingEulerianNumber 2 2 1 = 8 := by
  rw [stirlingEulerianNumber_succ_succ (by decide : 1 ≤ 2) 1 0,
    stirlingEulerianNumber_two_one_one,
    stirlingEulerianNumber_succ_zero (by decide : 1 ≤ 2) 0]

/-- Concrete value `stirlingEulerianNumber 2 2 2 = 6`. -/
theorem stirlingEulerianNumber_two_two_two : stirlingEulerianNumber 2 2 2 = 6 := by
  rw [stirlingEulerianNumber_succ_succ (by decide : 1 ≤ 2) 1 1,
    stirlingEulerianNumber_eq_zero_of_lt (by decide : 1 < 2),
    stirlingEulerianNumber_two_one_one]

/-- Concrete `2`-Stirling Eulerian polynomial at `n = 1`: `1 + 2 X`. -/
theorem stirlingEulerianPoly_two_one (R : Type*) [Semiring R] :
    stirlingEulerianPoly R 2 1 = 1 + 2 * Polynomial.X := by
  rw [stirlingEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
    stirlingEulerianNumber_succ_zero (by decide : 1 ≤ 2) 0,
    stirlingEulerianNumber_two_one_one]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one]

/-- Concrete `2`-Stirling Eulerian polynomial at `n = 2`: `1 + 8 X + 6 X ^ 2`. -/
theorem stirlingEulerianPoly_two_two (R : Type*) [Semiring R] :
    stirlingEulerianPoly R 2 2 = 1 + 8 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  rw [stirlingEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, stirlingEulerianNumber_succ_zero (by decide : 1 ≤ 2) 1,
    stirlingEulerianNumber_two_two_one, stirlingEulerianNumber_two_two_two]
  simp only [Nat.cast_one, Nat.cast_ofNat, map_one, map_ofNat, pow_zero, pow_one, mul_one]

end Examples

end PaperLib.Combinatorics
