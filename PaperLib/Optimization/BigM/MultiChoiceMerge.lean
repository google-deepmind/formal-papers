module

public import PaperLib.Optimization.BigM.Sos1McCormick
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Choice Big-$M$ Merging and Relaxation Tightening

Reusable optimization infrastructure for merging families of disjoint Big-$M$ inequalities over
simplex/SOS1 selectors `y : ι → ℝ` (`0 ≤ y i`, `∑ i, y i = 1`) into a single multi-choice Big-$M$
inequality over a selected subset `K : Finset ι`.

1. **Multi-choice and disjoint Big-$M$ envelopes**:
   `Optimization.SatisfiesMultiChoiceBigM` (`v ≤ ∑ i ∈ K, w i * y i + M * (1 - ∑ i ∈ K, y i)`)
   and `Optimization.SatisfiesDisjointBigM` (`∀ i ∈ K, v ≤ w i * y i + M * (1 - y i)`),
   together with their dual lower-bounding counterparts `Optimization.SatisfiesMultiChoiceLowerBigM`
   and `Optimization.SatisfiesDisjointLowerBigM` (`v ≥ ...`).
2. **Binary exactness**: when `y` is an SOS1 binary selector (`IsSos1 y`) and `∀ i ∈ K, w i ≤ M`,
   and either `K.Nonempty` or `v ≤ M` (in particular whenever `K = Finset.univ` on `[Nonempty ι]`
   or `K.Nonempty`), `SatisfiesMultiChoiceBigM` and `SatisfiesDisjointBigM` cut out the exact
   same feasible set (`Optimization.satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1`).
   Equally, for lower bounds with `∀ i ∈ K, m ≤ w i`, `SatisfiesMultiChoiceLowerBigM` and
   `SatisfiesDisjointLowerBigM` are equivalent when `K.Nonempty`.
3. **Continuous relaxation strict tightening**: on the continuous simplex (`∀ i, 0 ≤ y i` and
   `∑ i, y i = 1`), `SatisfiesMultiChoiceBigM` implies `SatisfiesDisjointBigM` whenever
   `∀ i ∈ K, w i ≤ M`. Moreover, whenever `2 ≤ K.card` and `∀ i ∈ K, w i < M`, the inclusion is
   strict: the uniform simplex point `y i = 1 / (Fintype.card ι : ℝ)` with
   `v = (K.inf' hKne w) / card ι + ((card ι : ℝ) - 1) / card ι * M` belongs to
   `SatisfiesDisjointBigM` and strictly violates `SatisfiesMultiChoiceBigM`.
   Both subset and strict separation statements are provided in pointwise propositional form and
   `Set (ℝ × (ι → ℝ))` set-inclusion (`⊂`) form.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 3` (`k = 2` active choices inside a
   `3`-option simplex) positive and strict-separation witnesses, as well as a singleton `k = 1`
   sharpness witness showing `2 ≤ K.card` is necessary for strict relaxation tightening and a
   counterexample showing `w i ≤ M` is necessary for binary equivalence.

## Main declarations

- **Upper Big-$M$ systems**: `Optimization.SatisfiesMultiChoiceBigM`,
  `Optimization.satisfiesMultiChoiceBigM_def`, `Optimization.satisfiesMultiChoiceBigM_iff`,
  `Optimization.SatisfiesDisjointBigM`, `Optimization.satisfiesDisjointBigM_def`,
  `Optimization.satisfiesDisjointBigM_iff`,
  `Optimization.satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg`,
  `Optimization.satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1`,
  `Optimization.exists_satisfiesDisjointBigM_not_multiChoiceBigM`,
  `Optimization.multiChoiceBigM_binary_set_eq`,
  `Optimization.multiChoiceBigM_relax_set_ssubset`.
- **Lower Big-$M$ systems**: `Optimization.SatisfiesMultiChoiceLowerBigM`,
  `Optimization.satisfiesMultiChoiceLowerBigM_def`,
  `Optimization.satisfiesMultiChoiceLowerBigM_iff`, `Optimization.SatisfiesDisjointLowerBigM`,
  `Optimization.satisfiesDisjointLowerBigM_def`,
  `Optimization.satisfiesDisjointLowerBigM_iff`,
  `Optimization.satisfiesMultiChoiceLowerBigM_imp_disjoint_of_nonneg`,
  `Optimization.satisfiesMultiChoiceLowerBigM_iff_disjoint_of_isSos1`,
  `Optimization.exists_satisfiesDisjointLowerBigM_not_multiChoiceLowerBigM`,
  `Optimization.multiChoiceLowerBigM_binary_set_eq`,
  `Optimization.multiChoiceLowerBigM_relax_set_ssubset`.
- **Witnesses**: `Optimization.multiChoiceBigM_fin3_witness`,
  `Optimization.multiChoiceBigM_singleton_eq_witness`,
  `Optimization.multiChoiceBigM_small_M_sharpness_witness`.

## References

* Jongeun Kim, Sven Leyffer, Prasanna Balaprakash, *Learning Symbolic Expressions: Mixed-Integer
  Formulations, Cuts, and Heuristics*, arXiv:2102.08351 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Optimization

/-! ### Upper multi-choice Big-$M$ merging -/

section MultiChoiceUpper

variable {ι : Type*}

/-- Multi-choice merged upper Big-$M$ constraint for `v : ℝ` over a finite option set
`K : Finset ι` with weights `w : ι → ℝ`, big-$M$ parameter `M : ℝ`, and selector vector
`y : ι → ℝ`: `v ≤ (∑ i ∈ K, w i * y i) + M * (1 - ∑ i ∈ K, y i)`. -/
def SatisfiesMultiChoiceBigM (K : Finset ι) (w : ι → ℝ) (M : ℝ) (v : ℝ) (y : ι → ℝ) : Prop :=
  v ≤ (∑ i ∈ K, w i * y i) + M * (1 - ∑ i ∈ K, y i)

/-- Definitional equality for `Optimization.SatisfiesMultiChoiceBigM`. -/
lemma satisfiesMultiChoiceBigM_def (K : Finset ι) (w : ι → ℝ) (M : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesMultiChoiceBigM K w M v y =
      (v ≤ (∑ i ∈ K, w i * y i) + M * (1 - ∑ i ∈ K, y i)) := rfl

/-- Unfolding equivalence for `Optimization.SatisfiesMultiChoiceBigM`. -/
@[simp, grind =]
lemma satisfiesMultiChoiceBigM_iff (K : Finset ι) (w : ι → ℝ) (M : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesMultiChoiceBigM K w M v y ↔
      v ≤ (∑ i ∈ K, w i * y i) + M * (1 - ∑ i ∈ K, y i) := Iff.rfl

/-- Disjoint (individual) upper Big-$M$ constraints for `v : ℝ` over a finite option set
`K : Finset ι` with weights `w : ι → ℝ`, big-$M$ parameter `M : ℝ`, and selector vector
`y : ι → ℝ`: `∀ i ∈ K, v ≤ w i * y i + M * (1 - y i)`. -/
def SatisfiesDisjointBigM (K : Finset ι) (w : ι → ℝ) (M : ℝ) (v : ℝ) (y : ι → ℝ) : Prop :=
  ∀ i ∈ K, v ≤ w i * y i + M * (1 - y i)

/-- Definitional equality for `Optimization.SatisfiesDisjointBigM`. -/
lemma satisfiesDisjointBigM_def (K : Finset ι) (w : ι → ℝ) (M : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesDisjointBigM K w M v y = (∀ i ∈ K, v ≤ w i * y i + M * (1 - y i)) := rfl

/-- Unfolding equivalence for `Optimization.SatisfiesDisjointBigM`. -/
@[simp, grind =]
lemma satisfiesDisjointBigM_iff (K : Finset ι) (w : ι → ℝ) (M : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesDisjointBigM K w M v y ↔ ∀ i ∈ K, v ≤ w i * y i + M * (1 - y i) := Iff.rfl

private lemma multiChoice_rhs_le_disjoint_rhs {K : Finset ι} {w : ι → ℝ}
    {M : ℝ} {y : ι → ℝ} (hM : ∀ i ∈ K, w i ≤ M) (hy : ∀ i ∈ K, 0 ≤ y i) {j : ι} (hj : j ∈ K) :
    (∑ i ∈ K, w i * y i) + M * (1 - ∑ i ∈ K, y i) ≤ w j * y j + M * (1 - y j) := by
  classical
  have hsum_w : ∑ i ∈ K, w i * y i = w j * y j + ∑ i ∈ K.erase j, w i * y i :=
    (Finset.add_sum_erase K (fun i ↦ w i * y i) hj).symm
  have hsum_y : ∑ i ∈ K, y i = y j + ∑ i ∈ K.erase j, y i :=
    (Finset.add_sum_erase K y hj).symm
  have herase_le : ∑ i ∈ K.erase j, w i * y i ≤ ∑ i ∈ K.erase j, M * y i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hiK : i ∈ K := Finset.mem_of_mem_erase hi
    exact mul_le_mul_of_nonneg_right (hM i hiK) (hy i hiK)
  have hM_sum : ∑ i ∈ K.erase j, M * y i = M * ∑ i ∈ K.erase j, y i :=
    (Finset.mul_sum (K.erase j) y M).symm
  rw [hsum_w, hsum_y]
  linarith

/-- On any vector `y` nonnegative on `K`, if `w i ≤ M` for all `i ∈ K`, then the merged
multi-choice Big-$M$ constraint implies all individual disjoint Big-$M$ constraints. -/
theorem satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg {K : Finset ι} {w : ι → ℝ} {M : ℝ}
    {v : ℝ} {y : ι → ℝ} (hM : ∀ i ∈ K, w i ≤ M) (hy : ∀ i ∈ K, 0 ≤ y i)
    (hmulti : SatisfiesMultiChoiceBigM K w M v y) :
    SatisfiesDisjointBigM K w M v y := by
  classical
  intro j hj
  exact hmulti.trans (multiChoice_rhs_le_disjoint_rhs hM hy hj)

/-- On an SOS1 binary selector `y` (`IsSos1 y`), if `K.Nonempty` and `w i ≤ M` for all `i ∈ K`,
the merged multi-choice Big-$M$ constraint is equivalent to the disjoint Big-$M$ system. -/
theorem satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1 [Fintype ι] {K : Finset ι}
    (hKne : K.Nonempty) {w : ι → ℝ} {M : ℝ} {v : ℝ} {y : ι → ℝ}
    (hy : IsSos1 y) (hM : ∀ i ∈ K, w i ≤ M) :
    SatisfiesMultiChoiceBigM K w M v y ↔ SatisfiesDisjointBigM K w M v y := by
  classical
  refine ⟨satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg hM fun i _ ↦ hy.nonneg i, fun hdisj ↦ ?_⟩
  obtain ⟨j, hj1, _⟩ := hy.existsUnique_eq_one
  have hy_ne : ∀ i, i ≠ j → y i = 0 := fun i hij ↦ hy.eq_zero_of_ne hj1 hij
  by_cases hjK : j ∈ K
  · have hsum_w : ∑ i ∈ K, w i * y i = w j := by
      rw [Finset.sum_eq_single j]
      · simp [hj1]
      · intro i _ hij; simp [hy_ne i hij]
      · intro h; exact absurd hjK h
    have hsum_y : ∑ i ∈ K, y i = 1 := by
      rw [Finset.sum_eq_single j]
      · exact hj1
      · intro i _ hij; exact hy_ne i hij
      · intro h; exact absurd hjK h
    have hv := hdisj j hjK
    rw [satisfiesMultiChoiceBigM_iff, hsum_w, hsum_y]
    simpa [hj1] using hv
  · obtain ⟨k, hk⟩ := hKne
    have hyk0 : y k = 0 := hy_ne k (fun h ↦ hjK (h ▸ hk))
    have hsum_w : ∑ i ∈ K, w i * y i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [hy_ne i (fun h ↦ hjK (h ▸ hi))]
    have hsum_y : ∑ i ∈ K, y i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hy_ne i (fun h ↦ hjK (h ▸ hi))
    have hv := hdisj k hk
    rw [satisfiesMultiChoiceBigM_iff, hsum_w, hsum_y, zero_add, sub_zero, mul_one]
    simpa [hyk0] using hv

/-- Set-theoretic binary exactness of upper multi-choice Big-$M$ merging: when `K.Nonempty` and
`∀ i ∈ K, w i ≤ M`, the binary feasible sets of `SatisfiesMultiChoiceBigM` and
`SatisfiesDisjointBigM` coincide. -/
theorem multiChoiceBigM_binary_set_eq [Fintype ι] {K : Finset ι} (hKne : K.Nonempty)
    (w : ι → ℝ) {M : ℝ} (hM : ∀ i ∈ K, w i ≤ M) :
    {p : ℝ × (ι → ℝ) | IsSos1 p.2 ∧ SatisfiesMultiChoiceBigM K w M p.1 p.2} =
      {p : ℝ × (ι → ℝ) | IsSos1 p.2 ∧ SatisfiesDisjointBigM K w M p.1 p.2} := by
  ext ⟨v, y⟩
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hy
  exact satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1 hKne hy hM

/-- Strict relaxation separation witness for upper multi-choice Big-$M$ merging: whenever
`2 ≤ K.card` and `w i < M` for all `i ∈ K`, the uniform point `y i = 1 / card ι` with
`v = (K.inf' hKne w) / card ι + (card ι - 1) / card ι * M` belongs to the continuous simplex
(`∀ i, 0 ≤ y i` and `∑ i, y i = 1`), satisfies `SatisfiesDisjointBigM K w M v y`, and violates
`SatisfiesMultiChoiceBigM K w M v y`. -/
theorem exists_satisfiesDisjointBigM_not_multiChoiceBigM [Fintype ι] {K : Finset ι}
    (hK : 2 ≤ K.card) {w : ι → ℝ} {M : ℝ} (hM : ∀ i ∈ K, w i < M) :
    ∃ (v : ℝ) (y : ι → ℝ), (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧
      SatisfiesDisjointBigM K w M v y ∧ ¬ SatisfiesMultiChoiceBigM K w M v y := by
  classical
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hjK, hj_min⟩ := K.exists_min_image w hKne
  have hcardK : K.card ≤ Fintype.card ι := Finset.card_le_univ K
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℝ := (Fintype.card ι : ℝ)
  let y : ι → ℝ := fun _ ↦ 1 / m
  let v : ℝ := (w j + (m - 1) * M) / m
  refine ⟨v, y, fun _ ↦ by positivity, ?_, ?_, ?_⟩
  · simp [y, m, hm_pos.ne']
  · intro i hiK
    have hwij : w j ≤ w i := hj_min i hiK
    have hEq : w i * y i + M * (1 - y i) = (w i + (m - 1) * M) / m := by
      simp only [y]
      rw [one_sub_div hm_pos.ne']
      simp only [m]
      field_simp [hm_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  · rw [satisfiesMultiChoiceBigM_iff]
    have hsum_w : ∑ i ∈ K, w i * y i = (∑ i ∈ K, w i) / m := by
      simp only [y, div_eq_mul_inv, one_mul, ← Finset.sum_mul]
    have hsum_y : ∑ i ∈ K, y i = (K.card : ℝ) / m := by
      simp [y, div_eq_mul_inv]
    have hrhs : (∑ i ∈ K, w i * y i) + M * (1 - ∑ i ∈ K, y i) =
        ((∑ i ∈ K, w i) + (m - (K.card : ℝ)) * M) / m := by
      rw [hsum_w, hsum_y, one_sub_div hm_pos.ne']
      simp only [m]
      field_simp [hm_pos.ne']
    rw [hrhs]
    have herase_ne : (K.erase j).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hjK]
      omega
    have hgap_pos : 0 < ∑ i ∈ K.erase j, (M - w i) :=
      Finset.sum_pos (fun i hi ↦ sub_pos.mpr (hM i (Finset.mem_of_mem_erase hi))) herase_ne
    have hsum_split : ∑ i ∈ K, w i = w j + ∑ i ∈ K.erase j, w i :=
      (Finset.add_sum_erase K w hjK).symm
    have hcard_erase : ((K.erase j).card : ℝ) = (K.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hjK, Nat.cast_sub (by omega), Nat.cast_one]
    have hdiff : v - ((∑ i ∈ K, w i) + (m - (K.card : ℝ)) * M) / m =
        (∑ i ∈ K.erase j, (M - w i)) / m := by
      simp only [v, hsum_split]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      field_simp [hm_pos.ne']
      ring
    intro hle
    have hpos : 0 < v - ((∑ i ∈ K, w i) + (m - (K.card : ℝ)) * M) / m := by
      rw [hdiff]
      exact div_pos hgap_pos hm_pos
    linarith

/-- Set-theoretic strict continuous-relaxation tightening for upper multi-choice Big-$M$ merging:
whenever `2 ≤ K.card` and `w i < M` for all `i ∈ K`, the multi-choice continuous relaxation is a
strict subset of the disjoint continuous relaxation on the unit simplex. -/
theorem multiChoiceBigM_relax_set_ssubset [Fintype ι] {K : Finset ι} (hK : 2 ≤ K.card)
    {w : ι → ℝ} {M : ℝ} (hM : ∀ i ∈ K, w i < M) :
    {p : ℝ × (ι → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ SatisfiesMultiChoiceBigM K w M p.1 p.2} ⊂
      {p : ℝ × (ι → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ SatisfiesDisjointBigM K w M p.1 p.2} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro ⟨v, y⟩ ⟨hy0, hysum, hmulti⟩
    exact ⟨hy0, hysum, satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg
      (fun i hi ↦ (hM i hi).le) (fun i _ ↦ hy0 i) hmulti⟩
  · intro heq
    obtain ⟨v, y, hy0, hysum, hdisj, hnot⟩ :=
      exists_satisfiesDisjointBigM_not_multiChoiceBigM hK hM
    have hmem : (v, y) ∈ {p : ℝ × (ι → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ SatisfiesMultiChoiceBigM K w M p.1 p.2} := by
      rw [heq]
      exact ⟨hy0, hysum, hdisj⟩
    exact hnot hmem.2.2

end MultiChoiceUpper

/-! ### Lower multi-choice Big-$M$ merging -/

section MultiChoiceLower

variable {ι : Type*}

/-- Multi-choice merged lower Big-$M$ constraint for `v : ℝ` over a finite option set
`K : Finset ι` with weights `w : ι → ℝ`, big-$M$ lower bound `m : ℝ`, and selector vector
`y : ι → ℝ`: `(∑ i ∈ K, w i * y i) + m * (1 - ∑ i ∈ K, y i) ≤ v`. -/
def SatisfiesMultiChoiceLowerBigM (K : Finset ι) (w : ι → ℝ) (m : ℝ) (v : ℝ) (y : ι → ℝ) : Prop :=
  (∑ i ∈ K, w i * y i) + m * (1 - ∑ i ∈ K, y i) ≤ v

/-- Definitional equality for `Optimization.SatisfiesMultiChoiceLowerBigM`. -/
lemma satisfiesMultiChoiceLowerBigM_def (K : Finset ι) (w : ι → ℝ) (m : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesMultiChoiceLowerBigM K w m v y =
      ((∑ i ∈ K, w i * y i) + m * (1 - ∑ i ∈ K, y i) ≤ v) := rfl

/-- Unfolding equivalence for `Optimization.SatisfiesMultiChoiceLowerBigM`. -/
@[simp, grind =]
lemma satisfiesMultiChoiceLowerBigM_iff (K : Finset ι) (w : ι → ℝ) (m : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesMultiChoiceLowerBigM K w m v y ↔
      (∑ i ∈ K, w i * y i) + m * (1 - ∑ i ∈ K, y i) ≤ v := Iff.rfl

/-- Disjoint (individual) lower Big-$M$ constraints for `v : ℝ` over a finite option set
`K : Finset ι` with weights `w : ι → ℝ`, big-$M$ lower bound `m : ℝ`, and selector vector
`y : ι → ℝ`: `∀ i ∈ K, w i * y i + m * (1 - y i) ≤ v`. -/
def SatisfiesDisjointLowerBigM (K : Finset ι) (w : ι → ℝ) (m : ℝ) (v : ℝ) (y : ι → ℝ) : Prop :=
  ∀ i ∈ K, w i * y i + m * (1 - y i) ≤ v

/-- Definitional equality for `Optimization.SatisfiesDisjointLowerBigM`. -/
lemma satisfiesDisjointLowerBigM_def (K : Finset ι) (w : ι → ℝ) (m : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesDisjointLowerBigM K w m v y =
      (∀ i ∈ K, w i * y i + m * (1 - y i) ≤ v) := rfl

/-- Unfolding equivalence for `Optimization.SatisfiesDisjointLowerBigM`. -/
@[simp, grind =]
lemma satisfiesDisjointLowerBigM_iff (K : Finset ι) (w : ι → ℝ) (m : ℝ) (v : ℝ) (y : ι → ℝ) :
    SatisfiesDisjointLowerBigM K w m v y ↔
      ∀ i ∈ K, w i * y i + m * (1 - y i) ≤ v := Iff.rfl

private lemma satisfiesMultiChoiceLowerBigM_iff_neg (K : Finset ι) (w : ι → ℝ) (m v : ℝ)
    (y : ι → ℝ) :
    SatisfiesMultiChoiceLowerBigM K w m v y ↔
      SatisfiesMultiChoiceBigM K (-w) (-m) (-v) y := by
  simp only [satisfiesMultiChoiceLowerBigM_iff, satisfiesMultiChoiceBigM_iff, Pi.neg_apply,
    neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> linarith

private lemma satisfiesDisjointLowerBigM_iff_neg (K : Finset ι) (w : ι → ℝ) (m v : ℝ)
    (y : ι → ℝ) :
    SatisfiesDisjointLowerBigM K w m v y ↔
      SatisfiesDisjointBigM K (-w) (-m) (-v) y := by
  simp only [satisfiesDisjointLowerBigM_iff, satisfiesDisjointBigM_iff, Pi.neg_apply, neg_mul]
  refine forall₂_congr fun i _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- On any vector `y` nonnegative on `K`, if `m ≤ w i` for all `i ∈ K`, then the merged
multi-choice lower Big-$M$ constraint implies all individual disjoint lower Big-$M$ constraints. -/
theorem satisfiesMultiChoiceLowerBigM_imp_disjoint_of_nonneg {K : Finset ι} {w : ι → ℝ} {m : ℝ}
    {v : ℝ} {y : ι → ℝ} (hm : ∀ i ∈ K, m ≤ w i) (hy : ∀ i ∈ K, 0 ≤ y i)
    (hmulti : SatisfiesMultiChoiceLowerBigM K w m v y) :
    SatisfiesDisjointLowerBigM K w m v y := by
  rw [satisfiesDisjointLowerBigM_iff_neg]
  rw [satisfiesMultiChoiceLowerBigM_iff_neg] at hmulti
  exact satisfiesMultiChoiceBigM_imp_disjoint_of_nonneg
    (fun i hi ↦ neg_le_neg (hm i hi)) hy hmulti

/-- On an SOS1 binary selector `y` (`IsSos1 y`), if `K.Nonempty` and `m ≤ w i` for all `i ∈ K`,
the merged multi-choice lower Big-$M$ constraint is equivalent to the disjoint lower Big-$M$
system. -/
theorem satisfiesMultiChoiceLowerBigM_iff_disjoint_of_isSos1 [Fintype ι] {K : Finset ι}
    (hKne : K.Nonempty) {w : ι → ℝ} {m : ℝ} {v : ℝ} {y : ι → ℝ}
    (hy : IsSos1 y) (hm : ∀ i ∈ K, m ≤ w i) :
    SatisfiesMultiChoiceLowerBigM K w m v y ↔ SatisfiesDisjointLowerBigM K w m v y := by
  rw [satisfiesMultiChoiceLowerBigM_iff_neg, satisfiesDisjointLowerBigM_iff_neg]
  exact satisfiesMultiChoiceBigM_iff_disjoint_of_isSos1 hKne hy (fun i hi ↦ neg_le_neg (hm i hi))

/-- Set-theoretic binary exactness of lower multi-choice Big-$M$ merging. -/
theorem multiChoiceLowerBigM_binary_set_eq [Fintype ι] {K : Finset ι} (hKne : K.Nonempty)
    (w : ι → ℝ) {m : ℝ} (hm : ∀ i ∈ K, m ≤ w i) :
    {p : ℝ × (ι → ℝ) | IsSos1 p.2 ∧ SatisfiesMultiChoiceLowerBigM K w m p.1 p.2} =
      {p : ℝ × (ι → ℝ) | IsSos1 p.2 ∧ SatisfiesDisjointLowerBigM K w m p.1 p.2} := by
  ext ⟨v, y⟩
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hy
  exact satisfiesMultiChoiceLowerBigM_iff_disjoint_of_isSos1 hKne hy hm

/-- Strict relaxation separation witness for lower multi-choice Big-$M$ merging: whenever
`2 ≤ K.card` and `m < w i` for all `i ∈ K`, there exists a unit-simplex point `(v, y)`
satisfying `SatisfiesDisjointLowerBigM K w m v y` and violating
`SatisfiesMultiChoiceLowerBigM K w m v y`. -/
theorem exists_satisfiesDisjointLowerBigM_not_multiChoiceLowerBigM [Fintype ι] {K : Finset ι}
    (hK : 2 ≤ K.card) {w : ι → ℝ} {m : ℝ} (hm : ∀ i ∈ K, m < w i) :
    ∃ (v : ℝ) (y : ι → ℝ), (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧
      SatisfiesDisjointLowerBigM K w m v y ∧ ¬ SatisfiesMultiChoiceLowerBigM K w m v y := by
  obtain ⟨v, y, hy0, hysum, hdisj, hnot⟩ :=
    exists_satisfiesDisjointBigM_not_multiChoiceBigM hK (w := -w) (M := -m)
      (fun i hi ↦ neg_lt_neg (hm i hi))
  refine ⟨-v, y, hy0, hysum, ?_, ?_⟩
  · rw [satisfiesDisjointLowerBigM_iff_neg, neg_neg]
    exact hdisj
  · rw [satisfiesMultiChoiceLowerBigM_iff_neg, neg_neg]
    exact hnot

/-- Set-theoretic strict continuous-relaxation tightening for lower multi-choice Big-$M$ merging:
whenever `2 ≤ K.card` and `m < w i` for all `i ∈ K`, the multi-choice continuous relaxation is a
strict subset of the disjoint continuous relaxation on the unit simplex. -/
theorem multiChoiceLowerBigM_relax_set_ssubset [Fintype ι] {K : Finset ι} (hK : 2 ≤ K.card)
    {w : ι → ℝ} {m : ℝ} (hm : ∀ i ∈ K, m < w i) :
    {p : ℝ × (ι → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ SatisfiesMultiChoiceLowerBigM K w m p.1 p.2} ⊂
      {p : ℝ × (ι → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ SatisfiesDisjointLowerBigM K w m p.1 p.2} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro ⟨v, y⟩ ⟨hy0, hysum, hmulti⟩
    exact ⟨hy0, hysum, satisfiesMultiChoiceLowerBigM_imp_disjoint_of_nonneg
      (fun i hi ↦ (hm i hi).le) (fun i _ ↦ hy0 i) hmulti⟩
  · intro heq
    obtain ⟨v, y, hy0, hysum, hdisj, hnot⟩ :=
      exists_satisfiesDisjointLowerBigM_not_multiChoiceLowerBigM hK hm
    have hmem : (v, y) ∈ {p : ℝ × (ι → ℝ) |
        (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i = 1 ∧ SatisfiesMultiChoiceLowerBigM K w m p.1 p.2} := by
      rw [heq]
      exact ⟨hy0, hysum, hdisj⟩
    exact hnot hmem.2.2

end MultiChoiceLower

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 3` (`k = 2` choices inside `m = 3` options) non-vacuity and strict separation
witness for multi-choice Big-$M$ merging: with `K = {0, 1}`, `w = ![1, 2, 0]`, `M = 4`, at the
midpoint `y = ![1 / 3, 1 / 3, 1 / 3]` and `v = 3`, `SatisfiesDisjointBigM` holds while
`SatisfiesMultiChoiceBigM` fails (`3 ≤ 7 / 3` is false); binary vectors `y = ![1, 0, 0]` at
`v = 1` and `y = ![0, 0, 1]` at `v = 4` satisfy both systems. -/
theorem multiChoiceBigM_fin3_witness :
    let K : Finset (Fin 3) := {0, 1}
    let w : Fin 3 → ℝ := ![1, 2, 0]
    (SatisfiesDisjointBigM K w 4 3 (fun _ ↦ 1 / 3) ∧
      ¬ SatisfiesMultiChoiceBigM K w 4 3 (fun _ ↦ 1 / 3)) ∧
    (SatisfiesMultiChoiceBigM K w 4 1 ![1, 0, 0] ∧
      SatisfiesDisjointBigM K w 4 1 ![1, 0, 0]) ∧
    (SatisfiesMultiChoiceBigM K w 4 4 ![0, 0, 1] ∧
      SatisfiesDisjointBigM K w 4 4 ![0, 0, 1]) := by
  simp only [SatisfiesDisjointBigM, SatisfiesMultiChoiceBigM, Finset.mem_insert,
    Finset.mem_singleton]
  have hsum_w1 : (∑ i ∈ ({0, 1} : Finset (Fin 3)), (![1, 2, 0] : Fin 3 → ℝ) i * (1 / 3)) = 1 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hsum_y1 : (∑ _i ∈ ({0, 1} : Finset (Fin 3)), (1 / 3 : ℝ)) = 2 / 3 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hsum_w2 : (∑ i ∈ ({0, 1} : Finset (Fin 3)),
      (![1, 2, 0] : Fin 3 → ℝ) i * (![1, 0, 0] : Fin 3 → ℝ) i) = 1 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hsum_y2 : (∑ i ∈ ({0, 1} : Finset (Fin 3)), (![1, 0, 0] : Fin 3 → ℝ) i) = 1 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hsum_w3 : (∑ i ∈ ({0, 1} : Finset (Fin 3)),
      (![1, 2, 0] : Fin 3 → ℝ) i * (![0, 0, 1] : Fin 3 → ℝ) i) = 0 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  have hsum_y3 : (∑ i ∈ ({0, 1} : Finset (Fin 3)), (![0, 0, 1] : Fin 3 → ℝ) i) = 0 := by
    rw [Finset.sum_pair (by decide)]
    norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro i (rfl | rfl) <;> norm_num
  · rw [hsum_w1, hsum_y1]; norm_num
  · rw [hsum_w2, hsum_y2]; norm_num
  · rintro i (rfl | rfl) <;> norm_num
  · rw [hsum_w3, hsum_y3]; norm_num
  · rintro i (rfl | rfl) <;> norm_num

/-- Sharpness witness for `2 ≤ K.card` in continuous-relaxation strictness: when `K = {0}` is a
singleton (`K.card = 1`), `SatisfiesMultiChoiceBigM` and `SatisfiesDisjointBigM` are identical for
every `(v, y)`, so strict inclusion `⊂` fails. -/
theorem multiChoiceBigM_singleton_eq_witness (j : Fin 2) (w : Fin 2 → ℝ) (M v : ℝ)
    (y : Fin 2 → ℝ) :
    SatisfiesMultiChoiceBigM {j} w M v y ↔ SatisfiesDisjointBigM {j} w M v y := by
  simp [satisfiesMultiChoiceBigM_iff, satisfiesDisjointBigM_iff]

/-- Sharpness witness for `w i ≤ M` in binary exactness: on `Fin 2` with `K = {0, 1}`,
`w = ![5, 1]`, and `M = 3` (so `M < w 0`), the SOS1 point `y = ![1, 0]` with `v = 5` satisfies
`SatisfiesMultiChoiceBigM` (`5 ≤ 5`) while violating `SatisfiesDisjointBigM` at `i = 1`
(`5 ≤ 0 + 3` is false). -/
theorem multiChoiceBigM_small_M_sharpness_witness :
    let K : Finset (Fin 2) := {0, 1}
    let w : Fin 2 → ℝ := ![5, 1]
    IsSos1 (![1, 0] : Fin 2 → ℝ) ∧
      SatisfiesMultiChoiceBigM K w 3 5 ![1, 0] ∧
      ¬ SatisfiesDisjointBigM K w 3 5 ![1, 0] := by
  refine ⟨⟨fun k ↦ by fin_cases k <;> simp [isBinary_iff],
    by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩
  · rw [satisfiesMultiChoiceBigM_iff]
    have hw : (∑ i ∈ ({0, 1} : Finset (Fin 2)),
        (![5, 1] : Fin 2 → ℝ) i * (![1, 0] : Fin 2 → ℝ) i) = 5 := by
      rw [Finset.sum_pair (by decide)]; norm_num
    have hy : (∑ i ∈ ({0, 1} : Finset (Fin 2)), (![1, 0] : Fin 2 → ℝ) i) = 1 := by
      rw [Finset.sum_pair (by decide)]; norm_num
    rw [hw, hy]; norm_num
  · intro h
    have h1 := h 1 (by simp)
    norm_num at h1

end Witnesses

end Optimization
