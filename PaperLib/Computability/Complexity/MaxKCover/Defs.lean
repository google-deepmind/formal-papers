module

public import PaperLib.Computability.Complexity.MaxKCover.Encoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Canonical Max-$k$-Cover Carriers and Row-Major Instance Encodings

Canonical set-system carrier (`PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance`),
coverage and approximation predicates, decision language
(`PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage`), row-major instance and
decision encodings (`PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCover`,
`PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCoverDecision`), and their polynomial-time
extractors and constructors over multi-stack Turing machines.

## Main declarations

- **Max-$k$-Cover carrier & set-system API**:
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.HasDistinctSets`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.IsFeasible`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.coverSet`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.coverCard`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.feasibleFinsets`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.opt`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.IsApprox`,
  `PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage`,
  `PaperLib.Computability.Complexity.MaxKCover.mem_maxKCoverDecisionLanguage_iff_exists`,
  `PaperLib.Computability.Complexity.MaxKCover.triangleCoverInstance`,
  `PaperLib.Computability.Complexity.MaxKCover.exists_mem_and_not_mem_maxKCoverDecisionLanguage`.
- **Row-major instance & decision encodings**:
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.incidenceBits`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.length_incidenceBits`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance.getD_incidenceBits`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverAlphabet`,
  `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverDecisionAlphabet`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCoverDecision`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCover_injective`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCoverDecision_injective`,
  `PaperLib.Computability.Complexity.MaxKCover.length_encodeMaxKCover`,
  `PaperLib.Computability.Complexity.MaxKCover.length_encodeMaxKCoverDecision`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_maxKCover_n`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_maxKCover_m`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_maxKCover_incidenceBits`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_maxKCover_k`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_maxKCoverDecision_fst`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_maxKCoverDecision_snd`,
  `PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.mkMaxKCover`.

## References

* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover
open _root_.Computability

/-! ### Section 1: Max-$k$-Cover Carrier, Coverage Functional, Optimum, and Decision Language -/

/-- Canonical finite-family instance of the Maximum $k$-Coverage problem: a ground universe size
`n`, an index family size `m`, an indexed family `sets : Fin m → Finset (Fin n)` of subsets of
`Fin n`, and a selection cardinality budget `k`. -/
structure MaxKCoverInstance where
  /-- Cardinality $n$ of the finite ground universe $\{0, \dots, n - 1\}$. -/
  n : ℕ
  /-- Number $m$ of indexed subsets in the family. -/
  m : ℕ
  /-- Indexed family of subsets $S_i \subseteq \mathrm{Fin}\,n$ for $i \in \mathrm{Fin}\,m$. -/
  sets : Fin m → Finset (Fin n)
  /-- Cardinality budget $k$ on the number of chosen subsets. -/
  k : ℕ
  deriving DecidableEq

/-- Extensionality for `PaperLib.Computability.Complexity.MaxKCover.MaxKCoverInstance`. -/
@[ext]
theorem MaxKCoverInstance.ext {I₁ I₂ : MaxKCoverInstance} (hn : I₁.n = I₂.n) (hm : I₁.m = I₂.m)
    (hsets : HEq I₁.sets I₂.sets) (hk : I₁.k = I₂.k) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hm hsets hk; subst hn hm hk; cases hsets; rfl

namespace MaxKCoverInstance

/-- An instance `I` has distinct sets if the map `i ↦ I.sets i` is injective on `Fin I.m`. -/
@[expose] def HasDistinctSets (I : MaxKCoverInstance) : Prop := Function.Injective I.sets

lemma hasDistinctSets_def (I : MaxKCoverInstance) :
    I.HasDistinctSets = Function.Injective I.sets := by rfl

@[simp, grind =] lemma hasDistinctSets_iff (I : MaxKCoverInstance) :
    I.HasDistinctSets ↔ Function.Injective I.sets := by rfl

/-- Decidability of `MaxKCoverInstance.HasDistinctSets`. -/
instance instDecidableHasDistinctSets (I : MaxKCoverInstance) : Decidable I.HasDistinctSets :=
  inferInstanceAs (Decidable (Function.Injective I.sets))

/-- A finite index set `J : Finset ℕ` is feasible for `I` if every `i ∈ J` satisfies `i < I.m`
and `J.card ≤ I.k`. -/
@[expose] def IsFeasible (I : MaxKCoverInstance) (J : Finset ℕ) : Prop :=
  (∀ i ∈ J, i < I.m) ∧ J.card ≤ I.k

lemma isFeasible_def (I : MaxKCoverInstance) (J : Finset ℕ) :
    I.IsFeasible J = ((∀ i ∈ J, i < I.m) ∧ J.card ≤ I.k) := by rfl

@[grind =] lemma isFeasible_iff (I : MaxKCoverInstance) (J : Finset ℕ) :
    I.IsFeasible J ↔ (∀ i ∈ J, i < I.m) ∧ J.card ≤ I.k := by rfl

/-- The empty index set is feasible for every `MaxKCoverInstance`. -/
lemma isFeasible_empty (I : MaxKCoverInstance) : I.IsFeasible ∅ := by
  exact ⟨by simp, Nat.zero_le I.k⟩

/-- Decidability of `MaxKCoverInstance.IsFeasible`. -/
instance instDecidablePredIsFeasible (I : MaxKCoverInstance) : DecidablePred I.IsFeasible :=
  fun J ↦ inferInstanceAs (Decidable ((∀ i ∈ J, i < I.m) ∧ J.card ≤ I.k))

/-- Covered ground subset $\bigcup_{i \in J,\, i < m} S_i \subseteq \mathrm{Fin}\,n$ of an index
set `J : Finset ℕ`. -/
@[expose] def coverSet (I : MaxKCoverInstance) (J : Finset ℕ) : Finset (Fin I.n) :=
  (Finset.univ.filter fun i : Fin I.m ↦ i.val ∈ J).biUnion I.sets

lemma coverSet_def (I : MaxKCoverInstance) (J : Finset ℕ) :
    I.coverSet J = (Finset.univ.filter fun i : Fin I.m ↦ i.val ∈ J).biUnion I.sets := by rfl

@[grind =] lemma mem_coverSet_iff (I : MaxKCoverInstance) (J : Finset ℕ) (j : Fin I.n) :
    j ∈ I.coverSet J ↔ ∃ i : Fin I.m, i.val ∈ J ∧ j ∈ I.sets i := by simp [coverSet_def]

@[simp, grind =] lemma coverSet_empty (I : MaxKCoverInstance) : I.coverSet ∅ = ∅ := by
  ext j; simp [mem_coverSet_iff]

@[simp] lemma coverSet_union (I : MaxKCoverInstance) (J₁ J₂ : Finset ℕ) :
    I.coverSet (J₁ ∪ J₂) = I.coverSet J₁ ∪ I.coverSet J₂ := by
  ext j; simp only [mem_coverSet_iff, Finset.mem_union]
  exact ⟨fun ⟨i, hi, hj⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hj⟩) (fun h ↦ Or.inr ⟨i, h, hj⟩),
    fun h ↦ h.elim (fun ⟨i, hi, hj⟩ ↦ ⟨i, Or.inl hi, hj⟩) (fun ⟨i, hi, hj⟩ ↦ ⟨i, Or.inr hi, hj⟩)⟩

/-- Inserting a valid index `i < I.m` into `J` adjoins `I.sets ⟨i, hi⟩` to `I.coverSet J`. -/
lemma coverSet_insert_of_lt (I : MaxKCoverInstance) (J : Finset ℕ) {i : ℕ} (hi : i < I.m) :
    I.coverSet (insert i J) = I.sets ⟨i, hi⟩ ∪ I.coverSet J := by
  ext j; simp only [mem_coverSet_iff, Finset.mem_insert, Finset.mem_union]
  exact ⟨fun ⟨r, hr, hj⟩ ↦ hr.elim (fun h ↦ Or.inl (by subst h; exact hj))
      (fun h ↦ Or.inr ⟨r, h, hj⟩),
    fun h ↦ h.elim (fun hj ↦ ⟨⟨i, hi⟩, Or.inl rfl, hj⟩) (fun ⟨r, hr, hj⟩ ↦ ⟨r, Or.inr hr, hj⟩)⟩

/-- Monotonicity of `MaxKCoverInstance.coverSet` with respect to index-set inclusion. -/
lemma coverSet_mono (I : MaxKCoverInstance) {J₁ J₂ : Finset ℕ} (h : J₁ ⊆ J₂) :
    I.coverSet J₁ ⊆ I.coverSet J₂ := fun j hj ↦ by
  rcases (I.mem_coverSet_iff J₁ j).mp hj with ⟨i, hi, hjs⟩
  exact (I.mem_coverSet_iff J₂ j).mpr ⟨i, h hi, hjs⟩

/-- Coverage cardinality $|\mathrm{Cov}_I(J)|$ of an index selection `J : Finset ℕ`. -/
@[expose] def coverCard (I : MaxKCoverInstance) (J : Finset ℕ) : ℕ := (I.coverSet J).card

lemma coverCard_def (I : MaxKCoverInstance) (J : Finset ℕ) :
    I.coverCard J = (I.coverSet J).card := by rfl

@[simp, grind =] lemma coverCard_empty (I : MaxKCoverInstance) : I.coverCard ∅ = 0 := by
  simp [coverCard_def]

/-- Every index selection covers at most `I.n` ground elements. -/
lemma coverCard_le_n (I : MaxKCoverInstance) (J : Finset ℕ) : I.coverCard J ≤ I.n := by
  simpa [coverCard_def] using (I.coverSet J).card_le_univ

/-- Monotonicity of `MaxKCoverInstance.coverCard` with respect to index-set inclusion. -/
lemma coverCard_mono (I : MaxKCoverInstance) {J₁ J₂ : Finset ℕ} (h : J₁ ⊆ J₂) :
    I.coverCard J₁ ≤ I.coverCard J₂ := by exact Finset.card_le_card (I.coverSet_mono h)

/-- Finite family of all feasible index subsets $J \subseteq \{0, \dots, m - 1\}$ with
$|J| \le k$. -/
def feasibleFinsets (I : MaxKCoverInstance) : Finset (Finset ℕ) :=
  (Finset.range I.m).powerset.filter fun J ↦ J.card ≤ I.k

lemma feasibleFinsets_def (I : MaxKCoverInstance) :
    I.feasibleFinsets = (Finset.range I.m).powerset.filter fun J ↦ J.card ≤ I.k := by rfl

@[simp, grind =] lemma mem_feasibleFinsets_iff (I : MaxKCoverInstance) (J : Finset ℕ) :
    J ∈ I.feasibleFinsets ↔ I.IsFeasible J := by
  simp [feasibleFinsets_def, isFeasible_iff, Finset.subset_iff]

/-- The empty index set belongs to `I.feasibleFinsets`. -/
lemma empty_mem_feasibleFinsets (I : MaxKCoverInstance) : ∅ ∈ I.feasibleFinsets := by
  simp [isFeasible_empty]

/-- The finite family `I.feasibleFinsets` is always nonempty. -/
lemma feasibleFinsets_nonempty (I : MaxKCoverInstance) : I.feasibleFinsets.Nonempty :=
  ⟨∅, I.empty_mem_feasibleFinsets⟩

/-- Optimal $k$-coverage value $\mathrm{OPT}(I) = \max_{J \in \mathrm{feasibleFinsets}(I)}
\mathrm{coverCard}_I(J)$. -/
def opt (I : MaxKCoverInstance) : ℕ :=
  I.feasibleFinsets.sup' I.feasibleFinsets_nonempty I.coverCard

lemma opt_def (I : MaxKCoverInstance) :
    I.opt = I.feasibleFinsets.sup' I.feasibleFinsets_nonempty I.coverCard := by rfl

/-- Every feasible index selection has coverage cardinality at most `I.opt`. -/
lemma coverCard_le_opt (I : MaxKCoverInstance) {J : Finset ℕ} (hJ : I.IsFeasible J) :
    I.coverCard J ≤ I.opt := by
  exact Finset.le_sup' I.coverCard ((I.mem_feasibleFinsets_iff J).mpr hJ)

/-- Upper-bound characterization of `I.opt` against any threshold `t : ℕ`. -/
lemma opt_le_iff (I : MaxKCoverInstance) (t : ℕ) :
    I.opt ≤ t ↔ ∀ J, I.IsFeasible J → I.coverCard J ≤ t := by
  exact ⟨fun h _ hJ ↦ (I.coverCard_le_opt hJ).trans h,
   fun h ↦ Finset.sup'_le I.feasibleFinsets_nonempty I.coverCard fun J hJ ↦
     h J ((I.mem_feasibleFinsets_iff J).mp hJ)⟩

/-- Every `MaxKCoverInstance` admits a feasible index selection attaining `I.opt`. -/
lemma exists_isFeasible_coverCard_eq_opt (I : MaxKCoverInstance) :
    ∃ J, I.IsFeasible J ∧ I.coverCard J = I.opt := by
  obtain ⟨J, hJ, heq⟩ := Finset.exists_mem_eq_sup' I.feasibleFinsets_nonempty I.coverCard
  exact ⟨J, (I.mem_feasibleFinsets_iff J).mp hJ, heq.symm⟩

/-- The optimal coverage value `I.opt` never exceeds the universe size `I.n`. -/
lemma opt_le_n (I : MaxKCoverInstance) : I.opt ≤ I.n :=
  (I.opt_le_iff I.n).mpr fun J _ ↦ I.coverCard_le_n J

/-- Predicate asserting that `J : Finset ℕ` is a `c`-approximate solution for `I`: `J` is feasible
and `c * (I.opt : ℝ) ≤ (I.coverCard J : ℝ)`. -/
def IsApprox (I : MaxKCoverInstance) (c : ℝ) (J : Finset ℕ) : Prop :=
  I.IsFeasible J ∧ c * (I.opt : ℝ) ≤ (I.coverCard J : ℝ)

lemma isApprox_def (I : MaxKCoverInstance) (c : ℝ) (J : Finset ℕ) :
    I.IsApprox c J = (I.IsFeasible J ∧ c * (I.opt : ℝ) ≤ (I.coverCard J : ℝ)) := by rfl

@[simp, grind =] lemma isApprox_iff (I : MaxKCoverInstance) (c : ℝ) (J : Finset ℕ) :
    I.IsApprox c J ↔ I.IsFeasible J ∧ c * (I.opt : ℝ) ≤ (I.coverCard J : ℝ) := by rfl

/-- Monotonicity of `MaxKCoverInstance.IsApprox` under weakening the approximation ratio
`c₁ ≤ c₂`. -/
lemma isApprox_of_le (I : MaxKCoverInstance) {c₁ c₂ : ℝ} {J : Finset ℕ}
    (h : I.IsApprox c₂ J) (hc : c₁ ≤ c₂) : I.IsApprox c₁ J := by
  exact ⟨h.1, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg I.opt)).trans h.2⟩

end MaxKCoverInstance

/-- The Max-$k$-Cover decision language: pairs `(I, t)` where `t ≤ I.opt`. -/
def maxKCoverDecisionLanguage : Set (MaxKCoverInstance × ℕ) := {p | p.2 ≤ p.1.opt}

lemma maxKCoverDecisionLanguage_def :
    maxKCoverDecisionLanguage = {p : MaxKCoverInstance × ℕ | p.2 ≤ p.1.opt} := by rfl

@[simp, grind =] lemma mem_maxKCoverDecisionLanguage_iff (p : MaxKCoverInstance × ℕ) :
    p ∈ maxKCoverDecisionLanguage ↔ p.2 ≤ p.1.opt := by rfl

/-- Existential witness characterization of
`PaperLib.Computability.Complexity.MaxKCover.maxKCoverDecisionLanguage`:
`(I, t)` belongs to `maxKCoverDecisionLanguage` if and only if there exists a feasible index subset
`J` covering at least `t` elements. -/
theorem mem_maxKCoverDecisionLanguage_iff_exists (p : MaxKCoverInstance × ℕ) :
    p ∈ maxKCoverDecisionLanguage ↔ ∃ J, p.1.IsFeasible J ∧ p.2 ≤ p.1.coverCard J := by
  rw [mem_maxKCoverDecisionLanguage_iff]
  refine ⟨fun h ↦ ?_, fun ⟨J, hJ, hle⟩ ↦ hle.trans (p.1.coverCard_le_opt hJ)⟩
  obtain ⟨J, hJ, heq⟩ := p.1.exists_isFeasible_coverCard_eq_opt
  exact ⟨J, hJ, heq ▸ h⟩

/-- Concrete non-degenerate benchmark `MaxKCoverInstance` on `{0, 1, 2}` with three distinct
2-element subsets `{0, 1}`, `{1, 2}`, `{0, 2}` and budget `k = 2`. -/
@[expose] def triangleCoverInstance : MaxKCoverInstance where
  n := 3
  m := 3
  sets := fun | 0 => {0, 1} | 1 => {1, 2} | 2 => {0, 2}
  k := 2

/-- `triangleCoverInstance` has pairwise distinct sets and optimal 2-coverage equal to `3`. -/
theorem triangleCoverInstance_hasDistinctSets_and_opt :
    triangleCoverInstance.HasDistinctSets ∧ triangleCoverInstance.opt = 3 := by
  refine ⟨by decide, le_antisymm triangleCoverInstance.opt_le_n ?_⟩
  have hfeas : triangleCoverInstance.IsFeasible {0, 1} := by decide
  have hcard : triangleCoverInstance.coverCard {0, 1} = 3 := by decide
  exact hcard ▸ triangleCoverInstance.coverCard_le_opt hfeas

/-- Non-vacuity: `maxKCoverDecisionLanguage` contains both yes-instances and no-instances on
non-degenerate distinct-set families. -/
theorem exists_mem_and_not_mem_maxKCoverDecisionLanguage :
    ∃ p₁ p₂ : MaxKCoverInstance × ℕ, p₁.1.HasDistinctSets ∧ p₂.1.HasDistinctSets ∧
      p₁ ∈ maxKCoverDecisionLanguage ∧ p₂ ∉ maxKCoverDecisionLanguage := by
  obtain ⟨hd, hopt⟩ := triangleCoverInstance_hasDistinctSets_and_opt
  exact ⟨(triangleCoverInstance, 3), (triangleCoverInstance, 4), hd, hd,
    by simp [hopt], by simp [hopt]⟩

/-! ### Section 2: Row-Major Instance and Decision Encodings -/

private lemma getElem?_flatMap_of_length_eq {α β : Type*} (xs : List α) (f : α → List β) (n : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = n) {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    (xs.flatMap f)[i * n + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = n := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem?_append_left (hx ▸ hj)]
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * n + j = (f x).length + (i' * n + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) hi'

namespace MaxKCoverInstance

/-- Row-major incidence bit-table of `I : MaxKCoverInstance` of length `I.m * I.n`, whose entry at
`i * I.n + j` records `decide (j ∈ I.sets i)`. -/
def incidenceBits (I : MaxKCoverInstance) : List Bool :=
  (List.finRange I.m).flatMap fun i ↦ (List.finRange I.n).map fun j ↦ decide (j ∈ I.sets i)

lemma incidenceBits_def (I : MaxKCoverInstance) :
    I.incidenceBits =
      (List.finRange I.m).flatMap fun i ↦
        (List.finRange I.n).map fun j ↦ decide (j ∈ I.sets i) := by rfl

/-- The row-major incidence bit-list `I.incidenceBits` has exact length `I.m * I.n`. -/
@[simp, grind =] theorem length_incidenceBits (I : MaxKCoverInstance) :
    I.incidenceBits.length = I.m * I.n := by simp [incidenceBits_def]

/-- Indexing into `I.incidenceBits` at `i * I.n + j` (for `i < I.m` and `j < I.n`) recovers
`decide (⟨j, hj⟩ ∈ I.sets ⟨i, hi⟩)`. -/
theorem getD_incidenceBits (I : MaxKCoverInstance) {i j : ℕ} (hi : i < I.m) (hj : j < I.n) :
    I.incidenceBits.getD (i * I.n + j) false = decide (⟨j, hj⟩ ∈ I.sets ⟨i, hi⟩) := by
  rw [incidenceBits_def, List.getD_eq_getElem?_getD,
    getElem?_flatMap_of_length_eq (List.finRange I.m)
      (fun r ↦ (List.finRange I.n).map fun c ↦ decide (c ∈ I.sets r)) I.n (by simp)
      (by simpa using hi) hj]
  simp [hj]

end MaxKCoverInstance

/-- Finite alphabet for `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCover`. -/
abbrev MaxKCoverAlphabet : Type := ((Unit ⊕ Unit) ⊕ Bool) ⊕ Unit

/-- Finite alphabet for `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCoverDecision`. -/
abbrev MaxKCoverDecisionAlphabet : Type := MaxKCoverAlphabet ⊕ Unit

/-- Canonical row-major tagged encoding of `I : MaxKCoverInstance`, pairing `unaryUnit I.n`,
`unaryUnit I.m`, `I.incidenceBits`, and `unaryUnit I.k`. -/
def encodeMaxKCover (I : MaxKCoverInstance) : List MaxKCoverAlphabet :=
  encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
    unaryUnit (((I.n, I.m), I.incidenceBits), I.k)

lemma encodeMaxKCover_def (I : MaxKCoverInstance) :
    encodeMaxKCover I =
      encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        unaryUnit (((I.n, I.m), I.incidenceBits), I.k) := by rfl

/-- Canonical tagged encoding of a Max-$k$-Cover decision pair `(I, t) : MaxKCoverInstance × ℕ`. -/
def encodeMaxKCoverDecision : MaxKCoverInstance × ℕ → List MaxKCoverDecisionAlphabet :=
  encodeProdList encodeMaxKCover unaryUnit

lemma encodeMaxKCoverDecision_def :
    encodeMaxKCoverDecision = encodeProdList encodeMaxKCover unaryUnit := by rfl

private lemma unaryUnit_injective : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa only [length_unaryUnit] using congrArg List.length h

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hR : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (ha hL) (hb hR)

/-- The row-major instance encoding
`PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCover` is injective. -/
theorem encodeMaxKCover_injective : Function.Injective encodeMaxKCover := by
  intro I₁ I₂ h
  have hinj := encodeProdList_injective
    (encodeProdList_injective (encodeProdList_injective unaryUnit_injective unaryUnit_injective)
      Function.injective_id)
    unaryUnit_injective h
  rcases I₁ with ⟨n₁, m₁, sets₁, k₁⟩; rcases I₂ with ⟨n₂, m₂, sets₂, k₂⟩
  simp only [Prod.mk.injEq] at hinj
  rcases hinj with ⟨⟨⟨rfl, rfl⟩, hbits⟩, rfl⟩
  congr 1; funext ⟨i, hi⟩; ext ⟨j, hj⟩
  have hget := congrArg (fun L : List Bool ↦ L.getD (i * n₁ + j) false) hbits
  rwa [MaxKCoverInstance.getD_incidenceBits _ hi hj,
    MaxKCoverInstance.getD_incidenceBits _ hi hj, decide_eq_decide] at hget

/-- The decision encoding `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCoverDecision`
is injective. -/
theorem encodeMaxKCoverDecision_injective : Function.Injective encodeMaxKCoverDecision := by
  exact encodeProdList_injective encodeMaxKCover_injective unaryUnit_injective

/-- Exact length formula for `PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCover`. -/
@[simp, grind =] theorem length_encodeMaxKCover (I : MaxKCoverInstance) :
    (encodeMaxKCover I).length = I.n + I.m + I.m * I.n + I.k := by
  simp [encodeMaxKCover_def]; omega

/-- Exact length formula for
`PaperLib.Computability.Complexity.MaxKCover.encodeMaxKCoverDecision`. -/
@[simp, grind =] theorem length_encodeMaxKCoverDecision (p : MaxKCoverInstance × ℕ) :
    (encodeMaxKCoverDecision p).length = p.1.n + p.1.m + p.1.m * p.1.n + p.1.k + p.2 := by
  simp [encodeMaxKCoverDecision_def]

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

end LocalCombinators

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma computableInPolyTime_maxKCover_tuple :
    ComputableInPolyTime encodeMaxKCover
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        unaryUnit)
      (fun I ↦ (((I.n, I.m), I.incidenceBits), I.k)) :=
  (computableInPolyTime_id (id : List MaxKCoverAlphabet → List MaxKCoverAlphabet)).reencode
    fun _ ↦ rfl

/-- Extracting the ground universe size `I.n` from `encodeMaxKCover I` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_maxKCover_n :
    ComputableInPolyTime encodeMaxKCover unaryUnit MaxKCoverInstance.n :=
  (((computableInPolyTime_maxKCover_tuple.comp pfst).comp pfst).comp pfst).of_eq fun _ ↦ rfl

/-- Extracting the subset count `I.m` from `encodeMaxKCover I` is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_maxKCover_m :
    ComputableInPolyTime encodeMaxKCover unaryUnit MaxKCoverInstance.m :=
  (((computableInPolyTime_maxKCover_tuple.comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl

/-- Extracting the row-major incidence bit-list `I.incidenceBits` from `encodeMaxKCover I` is
computable in deterministic polynomial time. -/
theorem computableInPolyTime_maxKCover_incidenceBits :
    ComputableInPolyTime encodeMaxKCover (id : List Bool → List Bool)
      MaxKCoverInstance.incidenceBits :=
  ((computableInPolyTime_maxKCover_tuple.comp pfst).comp psnd).of_eq fun _ ↦ rfl

/-- Extracting the selection budget `I.k` from `encodeMaxKCover I` is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_maxKCover_k :
    ComputableInPolyTime encodeMaxKCover unaryUnit MaxKCoverInstance.k :=
  (computableInPolyTime_maxKCover_tuple.comp psnd).of_eq fun _ ↦ rfl

/-- Extracting the `MaxKCoverInstance` component from `encodeMaxKCoverDecision` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_maxKCoverDecision_fst :
    ComputableInPolyTime encodeMaxKCoverDecision encodeMaxKCover Prod.fst := by
  exact computableInPolyTime_fst encodeMaxKCover unaryUnit

/-- Extracting the coverage target `t : ℕ` in unary from `encodeMaxKCoverDecision` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_maxKCoverDecision_snd :
    ComputableInPolyTime encodeMaxKCoverDecision unaryUnit Prod.snd := by
  exact computableInPolyTime_snd encodeMaxKCover unaryUnit

/-- Polynomial-time constructor combinator for `MaxKCoverInstance`: any map `f : X →
MaxKCoverInstance` whose components `n`, `m`, `incidenceBits`, and `k` are computable in polynomial
time is itself computable in polynomial time into `encodeMaxKCover`. -/
theorem ComputableInPolyTime.mkMaxKCover {X : Type} {Γ : Type} {eX : X → List Γ}
    {f : X → MaxKCoverInstance} {fn fm fk : X → ℕ} {fb : X → List Bool}
    (hn : ComputableInPolyTime eX unaryUnit fn)
    (hm : ComputableInPolyTime eX unaryUnit fm)
    (hb : ComputableInPolyTime eX (id : List Bool → List Bool) fb)
    (hk : ComputableInPolyTime eX unaryUnit fk)
    (heq_n : ∀ x, (f x).n = fn x) (heq_m : ∀ x, (f x).m = fm x)
    (heq_b : ∀ x, (f x).incidenceBits = fb x) (heq_k : ∀ x, (f x).k = fk x) :
    ComputableInPolyTime eX encodeMaxKCover f := by
  have htup := (((hn.prodMk hm).prodMk hb).prodMk hk).comp
    ((computableInPolyTime_id (id : List MaxKCoverAlphabet → List MaxKCoverAlphabet)).reencode
      (ea := encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        unaryUnit)
      (eb := id) fun _ ↦ rfl)
  exact of_encode_eq htup fun x ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [encodeMaxKCover_def, heq_n x, heq_m x, heq_b x, heq_k x]

end PaperLib.Computability.Complexity.MaxKCover
