module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Permutation Ascents, Major Index, and Reversal Dualities

This module develops the complementary ascent theory and the major index (MacMahon's 1-indexed
descent position sum) on the finite symmetric group `Equiv.Perm (Fin n)`. Building on the descent
and ascent definitions from `Excedance` and `TopStatistics`, it establishes the disjoint partition
of non-terminal positions into descents and ascents, the three `Fin.revPerm` reversal dualities
(position reversal `σ * Fin.revPerm`, value reversal `Fin.revPerm * σ`, and conjugation
`Fin.revPerm * σ * Fin.revPerm`), and the exact sum and conjugation identities for `majorIndex`
and `ascentIndexSum`.

## Main declarations

* `Equiv.Perm.ascentSet_succ_eq_map`, `Equiv.Perm.ascentSet_perm_one`,
  `Equiv.Perm.ascentCount_succ_eq_card_filter`, `Equiv.Perm.ascentCount_perm_one`,
  `Equiv.Perm.ascentCount_le_pred`: filter-map descriptions, identity-permutation evaluations, and
  the sharp upper bound `σ.ascentCount ≤ n - 1`.
* `Equiv.Perm.isAscentAt_iff_not_isDescentAt`, `Equiv.Perm.disjoint_descentSet_ascentSet`,
  `Equiv.Perm.mem_descentSet_or_ascentSet_iff`, `Equiv.Perm.descentSet_union_ascentSet_succ`,
  `Equiv.Perm.descentCount_add_ascentCount`, `Equiv.Perm.ascentCount_eq_pred_sub_descentCount`,
  `Equiv.Perm.descentCount_eq_pred_sub_ascentCount`: disjointness and exhaustive partition of
  non-terminal indices `{i : Fin n | (i : ℕ) + 1 < n}` into descents and ascents, yielding
  `σ.descentCount + σ.ascentCount = n - 1`.
* `Equiv.Perm.castSucc_mem_ascentSet_mul_revPerm_iff`,
  `Equiv.Perm.castSucc_mem_descentSet_mul_revPerm_iff`, `Equiv.Perm.ascentCount_mul_revPerm`,
  `Equiv.Perm.descentCount_mul_revPerm`, `Equiv.Perm.castSucc_mem_descentSet_revPerm_mul_iff`,
  `Equiv.Perm.castSucc_mem_ascentSet_revPerm_mul_iff`, `Equiv.Perm.descentSet_revPerm_mul`,
  `Equiv.Perm.ascentSet_revPerm_mul`, `Equiv.Perm.descentCount_revPerm_mul`,
  `Equiv.Perm.ascentCount_revPerm_mul`,
  `Equiv.Perm.castSucc_mem_ascentSet_revPerm_mul_revPerm_iff`,
  `Equiv.Perm.castSucc_mem_descentSet_revPerm_mul_revPerm_iff`,
  `Equiv.Perm.ascentCount_revPerm_mul_revPerm`, `Equiv.Perm.descentCount_revPerm_mul_revPerm`:
  position-reversal, value-reversal, and conjugation symmetries of descent and ascent statistics
  under `Fin.revPerm`.
* `Equiv.Perm.majorIndex`, `Equiv.Perm.majorIndex_def`, `Equiv.Perm.ascentIndexSum`,
  `Equiv.Perm.ascentIndexSum_def`, `Equiv.Perm.majorIndex_succ_eq_sum_filter`,
  `Equiv.Perm.ascentIndexSum_succ_eq_sum_filter`, `Equiv.Perm.majorIndex_add_ascentIndexSum`,
  `Equiv.Perm.majorIndex_le_choose_two`, `Equiv.Perm.ascentIndexSum_le_choose_two`: the major
  index $\mathrm{maj}(\sigma) = \sum_{i \in \mathrm{Des}(\sigma)} (i + 1)$ and complementary
  ascent-index sum $\mathrm{amaj}(\sigma) = \sum_{i \in \mathrm{Asc}(\sigma)} (i + 1)$, with their
  triangular partition identity $\mathrm{maj}(\sigma) + \mathrm{amaj}(\sigma) = \binom{n}{2}$.
* `Equiv.Perm.sum_sub_succ_ascentSet_add_ascentIndexSum`,
  `Equiv.Perm.sum_sub_succ_descentSet_add_majorIndex`,
  `Equiv.Perm.sum_sub_succ_ascentSet_revPerm_conj`,
  `Equiv.Perm.ascentIndexSum_revPerm_conj_add`, `Equiv.Perm.majorIndex_revPerm_conj_add`:
  complementary index sums and conjugation identities
  $\mathrm{amaj}(\mathrm{rev}_n \sigma \mathrm{rev}_n) + \mathrm{amaj}(\sigma) =
  n \cdot \mathrm{asc}(\sigma)$ and
  $\mathrm{maj}(\mathrm{rev}_n \sigma \mathrm{rev}_n) + \mathrm{maj}(\sigma) =
  n \cdot \mathrm{des}(\sigma)$.
* `Equiv.Perm.exists_isAscentAt`, `Equiv.Perm.exists_not_isAscentAt`,
  `Equiv.Perm.majorIndex_ascentIndexSum_witness_fin3`: non-vacuity and non-tautology witnesses on
  `Fin 3`.

## References

* Matthias Beck, Benjamin Braun, Alvaro Cornejo, *Generating functions of $q$-chromatic
  polynomials*, arXiv:2509.22946 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

attribute [local instance] instDecidablePredIsDescentAt

/-! ### Ascent statistics on `Fin (n + 1)` and identity evaluations -/

section Ascent

variable {n : ℕ}

/-- On `Fin (n + 1)`, `σ.ascentSet` is the `Fin.castSuccEmb` image of
`{j : Fin n | σ j.castSucc < σ j.succ}`. -/
theorem ascentSet_succ_eq_map (σ : Perm (Fin (n + 1))) :
    σ.ascentSet =
      (Finset.univ.filter fun j : Fin n ↦ σ j.castSucc < σ j.succ).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [castSucc_mem_ascentSet_iff]
    simp

variable (n) in
/-- Every non-terminal position of `Fin n` is an ascent of the identity permutation `1`. -/
theorem ascentSet_perm_one :
    (1 : Perm (Fin n)).ascentSet = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n := by
  ext i
  simp only [mem_ascentSet_iff, isAscentAt_iff, Perm.one_apply, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Fin.lt_def.mpr (Nat.lt_succ_self _)⟩⟩

/-- On `Fin (n + 1)`, `σ.ascentCount` equals the cardinality of
`{j : Fin n | σ j.castSucc < σ j.succ}`. -/
theorem ascentCount_succ_eq_card_filter (σ : Perm (Fin (n + 1))) :
    σ.ascentCount = (Finset.univ.filter fun j : Fin n ↦ σ j.castSucc < σ j.succ).card := by
  rw [ascentCount_def, ascentSet_succ_eq_map, Finset.card_map]

variable (n) in
/-- The identity permutation on `Fin n` has ascent count `n - 1`. -/
@[simp, grind =]
theorem ascentCount_perm_one : (1 : Perm (Fin n)).ascentCount = n - 1 := by
  rcases n with _ | m
  · simp
  · rw [ascentCount_succ_eq_card_filter, Nat.add_sub_cancel]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦
        (1 : Perm (Fin (m + 1))) j.castSucc < (1 : Perm (Fin (m + 1))) j.succ) = Finset.univ := by
      ext j
      simp
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Every permutation $\sigma \in \mathfrak{S}_n$ has at most $n - 1$ ascents. -/
theorem ascentCount_le_pred (σ : Perm (Fin n)) : σ.ascentCount ≤ n - 1 := by
  rcases n with _ | m
  · simp
  · rw [ascentCount_succ_eq_card_filter, Nat.add_sub_cancel]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

end Ascent

/-! ### Descent--ascent partition and count complementation -/

section Partition

variable {n : ℕ}

/-- At every non-terminal index `(i : ℕ) + 1 < n`, a permutation has an ascent if and only if it
does not have a descent. -/
theorem isAscentAt_iff_not_isDescentAt (σ : Perm (Fin n)) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    σ.IsAscentAt i ↔ ¬ σ.IsDescentAt i := by
  rw [isAscentAt_iff, isDescentAt_iff]
  constructor
  · rintro ⟨_, hlt⟩ ⟨_, hgt⟩
    exact lt_asymm hlt hgt
  · intro hnot
    refine ⟨hi, lt_of_le_of_ne ?_ ?_⟩
    · exact not_lt.mp fun hgt ↦ hnot ⟨hi, hgt⟩
    · intro heq
      have hidx : i = ⟨(i : ℕ) + 1, hi⟩ := σ.injective heq
      have hval : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val hidx
      omega

/-- The descent finset and ascent finset of any permutation `σ : Perm (Fin n)` are disjoint. -/
theorem disjoint_descentSet_ascentSet (σ : Perm (Fin n)) :
    _root_.Disjoint σ.descentSet σ.ascentSet := by
  rw [Finset.disjoint_left]
  intro i hdesc hasc
  rw [mem_descentSet_iff] at hdesc
  rw [mem_ascentSet_iff] at hasc
  have ⟨hi, _⟩ := hasc
  exact (isAscentAt_iff_not_isDescentAt σ hi).mp hasc hdesc

/-- Every index `i : Fin n` belongs to either `σ.descentSet` or `σ.ascentSet` if and only if
`(i : ℕ) + 1 < n`. -/
theorem mem_descentSet_or_ascentSet_iff (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ σ.descentSet ∨ i ∈ σ.ascentSet ↔ (i : ℕ) + 1 < n := by
  rw [mem_descentSet_iff, mem_ascentSet_iff]
  constructor
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  · intro hi
    by_cases hdesc : σ.IsDescentAt i
    · exact Or.inl hdesc
    · exact Or.inr ((isAscentAt_iff_not_isDescentAt σ hi).mpr hdesc)

/-- On `Fin (n + 1)`, the disjoint union of `σ.descentSet` and `σ.ascentSet` is
`Finset.univ.erase (Fin.last n)`. -/
theorem descentSet_union_ascentSet_succ (σ : Perm (Fin (n + 1))) :
    σ.descentSet ∪ σ.ascentSet = Finset.univ.erase (Fin.last n) := by
  ext i
  rw [Finset.mem_union, mem_descentSet_or_ascentSet_iff, Finset.mem_erase,
    and_iff_left (Finset.mem_univ i), Nat.succ_lt_succ_iff]
  simpa [Fin.lt_def] using Fin.lt_last_iff_ne_last (a := i)

/-- For every permutation $\sigma \in \mathfrak{S}_n$,
$\mathrm{des}(\sigma) + \mathrm{asc}(\sigma) = n - 1$. -/
theorem descentCount_add_ascentCount (σ : Perm (Fin n)) :
    σ.descentCount + σ.ascentCount = n - 1 := by
  rcases n with _ | m
  · simp
  · rw [descentCount_def, ascentCount_def,
      ← Finset.card_union_of_disjoint (disjoint_descentSet_ascentSet σ),
      descentSet_union_ascentSet_succ]
    simp

/-- Ascent count expressed via descent count: `σ.ascentCount = n - 1 - σ.descentCount`. -/
theorem ascentCount_eq_pred_sub_descentCount (σ : Perm (Fin n)) :
    σ.ascentCount = n - 1 - σ.descentCount := by
  have hsum := descentCount_add_ascentCount σ
  omega

/-- Descent count expressed via ascent count: `σ.descentCount = n - 1 - σ.ascentCount`. -/
theorem descentCount_eq_pred_sub_ascentCount (σ : Perm (Fin n)) :
    σ.descentCount = n - 1 - σ.ascentCount := by
  have hsum := descentCount_add_ascentCount σ
  omega

end Partition

/-! ### Reversal dualities under `Fin.revPerm` -/

section Reversal

variable {n : ℕ}

/-- Under position reversal `σ * Fin.revPerm`, `j.castSucc` is an ascent if and only if
`j.rev.castSucc` is a descent of `σ`. -/
theorem castSucc_mem_ascentSet_mul_revPerm_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ (σ * Fin.revPerm).ascentSet ↔ j.rev.castSucc ∈ σ.descentSet := by
  rw [castSucc_mem_ascentSet_iff, castSucc_mem_descentSet_iff]
  simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]

/-- Under position reversal `σ * Fin.revPerm`, `j.castSucc` is a descent if and only if
`j.rev.castSucc` is an ascent of `σ`. -/
theorem castSucc_mem_descentSet_mul_revPerm_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ (σ * Fin.revPerm).descentSet ↔ j.rev.castSucc ∈ σ.ascentSet := by
  rw [castSucc_mem_descentSet_iff, castSucc_mem_ascentSet_iff]
  simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]

/-- Position reversal exchanges descent and ascent counts:
`(σ * Fin.revPerm).ascentCount = σ.descentCount`. -/
theorem ascentCount_mul_revPerm (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).ascentCount = σ.descentCount := by
  rcases n with _ | m
  · simp
  · have h1 := descentCount_add_ascentCount (σ * Fin.revPerm)
    have h2 := descentCount_mul_revPerm_add σ
    omega

/-- Position reversal exchanges ascent and descent counts:
`(σ * Fin.revPerm).descentCount = σ.ascentCount`. -/
theorem descentCount_mul_revPerm (σ : Perm (Fin n)) :
    (σ * Fin.revPerm).descentCount = σ.ascentCount := by
  rcases n with _ | m
  · simp
  · have h1 := descentCount_mul_revPerm_add σ
    have h2 := descentCount_add_ascentCount σ
    omega

/-- Under value reversal `Fin.revPerm * σ`, `j.castSucc` is a descent if and only if
`j.castSucc` is an ascent of `σ`. -/
theorem castSucc_mem_descentSet_revPerm_mul_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ (Fin.revPerm * σ).descentSet ↔ j.castSucc ∈ σ.ascentSet := by
  rw [castSucc_mem_descentSet_iff, castSucc_mem_ascentSet_iff]
  simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Under value reversal `Fin.revPerm * σ`, `j.castSucc` is an ascent if and only if
`j.castSucc` is a descent of `σ`. -/
theorem castSucc_mem_ascentSet_revPerm_mul_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ (Fin.revPerm * σ).ascentSet ↔ j.castSucc ∈ σ.descentSet := by
  rw [castSucc_mem_ascentSet_iff, castSucc_mem_descentSet_iff]
  simp only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Value reversal sends the descent finset of `Fin.revPerm * σ` to `σ.ascentSet`. -/
@[simp]
theorem descentSet_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).descentSet = σ.ascentSet := by
  ext i
  simp only [mem_descentSet_iff, mem_ascentSet_iff, isDescentAt_iff, isAscentAt_iff,
    Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Value reversal sends the ascent finset of `Fin.revPerm * σ` to `σ.descentSet`. -/
@[simp]
theorem ascentSet_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).ascentSet = σ.descentSet := by
  ext i
  simp only [mem_ascentSet_iff, mem_descentSet_iff, isAscentAt_iff, isDescentAt_iff,
    Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]

/-- Value reversal sends the descent count of `Fin.revPerm * σ` to `σ.ascentCount`. -/
@[simp]
theorem descentCount_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).descentCount = σ.ascentCount := by
  rw [descentCount_def, descentSet_revPerm_mul, ascentCount_def]

/-- Value reversal sends the ascent count of `Fin.revPerm * σ` to `σ.descentCount`. -/
@[simp]
theorem ascentCount_revPerm_mul (σ : Perm (Fin n)) :
    (Fin.revPerm * σ).ascentCount = σ.descentCount := by
  rw [ascentCount_def, ascentSet_revPerm_mul, descentCount_def]

/-- Under simultaneous value and position reversal `Fin.revPerm * σ * Fin.revPerm`, `j.castSucc`
is an ascent if and only if `j.rev.castSucc` is an ascent of `σ`. -/
theorem castSucc_mem_ascentSet_revPerm_mul_revPerm_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ (Fin.revPerm * σ * Fin.revPerm).ascentSet ↔ j.rev.castSucc ∈ σ.ascentSet := by
  rw [mul_assoc, castSucc_mem_ascentSet_revPerm_mul_iff,
    castSucc_mem_descentSet_mul_revPerm_iff]

/-- Under simultaneous value and position reversal `Fin.revPerm * σ * Fin.revPerm`, `j.castSucc`
is a descent if and only if `j.rev.castSucc` is a descent of `σ`. -/
theorem castSucc_mem_descentSet_revPerm_mul_revPerm_iff (σ : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ (Fin.revPerm * σ * Fin.revPerm).descentSet ↔ j.rev.castSucc ∈ σ.descentSet := by
  rw [mul_assoc, castSucc_mem_descentSet_revPerm_mul_iff,
    castSucc_mem_ascentSet_mul_revPerm_iff]

/-- Conjugation by `Fin.revPerm` preserves the ascent count. -/
@[simp]
theorem ascentCount_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).ascentCount = σ.ascentCount := by
  rw [mul_assoc, ascentCount_revPerm_mul, descentCount_mul_revPerm]

/-- Conjugation by `Fin.revPerm` preserves the descent count. -/
@[simp]
theorem descentCount_revPerm_mul_revPerm (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).descentCount = σ.descentCount := by
  rw [mul_assoc, descentCount_revPerm_mul, ascentCount_mul_revPerm]

end Reversal

/-! ### Major index and ascent-index sum -/

section MajorIndex

variable {n : ℕ}

private lemma sum_fin_succ_eq_choose_two (m : ℕ) :
    (∑ j : Fin m, ((j : ℕ) + 1)) = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    simp only [Fin.val_castSucc]
    rw [ih, add_comm]

/-- The major index $\mathrm{maj}(\sigma) = \sum_{i \in \mathrm{Des}(\sigma)} (i + 1)$ of a
permutation $\sigma \in \mathfrak{S}_n$, summing the $1$-indexed descent positions. -/
def majorIndex (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.descentSet, ((i : ℕ) + 1)

/-- Definitional expansion of `majorIndex`. -/
theorem majorIndex_def (σ : Perm (Fin n)) :
    σ.majorIndex = ∑ i ∈ σ.descentSet, ((i : ℕ) + 1) := rfl

/-- The ascent-index sum $\mathrm{amaj}(\sigma) = \sum_{i \in \mathrm{Asc}(\sigma)} (i + 1)$ of a
permutation $\sigma \in \mathfrak{S}_n$, summing the $1$-indexed ascent positions. -/
def ascentIndexSum (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.ascentSet, ((i : ℕ) + 1)

/-- Definitional expansion of `ascentIndexSum`. -/
theorem ascentIndexSum_def (σ : Perm (Fin n)) :
    σ.ascentIndexSum = ∑ i ∈ σ.ascentSet, ((i : ℕ) + 1) := rfl

/-- On `Fin (n + 1)`, `σ.majorIndex` sums `(j : ℕ) + 1` over
`{j : Fin n | σ j.succ < σ j.castSucc}`. -/
theorem majorIndex_succ_eq_sum_filter (σ : Perm (Fin (n + 1))) :
    σ.majorIndex =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc, ((j : ℕ) + 1) := by
  rw [majorIndex_def, descentSet_succ_eq_map, Finset.sum_map]
  rfl

/-- On `Fin (n + 1)`, `σ.ascentIndexSum` sums `(j : ℕ) + 1` over
`{j : Fin n | σ j.castSucc < σ j.succ}`. -/
theorem ascentIndexSum_succ_eq_sum_filter (σ : Perm (Fin (n + 1))) :
    σ.ascentIndexSum =
      ∑ j ∈ Finset.univ.filter fun j : Fin n ↦ σ j.castSucc < σ j.succ, ((j : ℕ) + 1) := by
  rw [ascentIndexSum_def, ascentSet_succ_eq_map, Finset.sum_map]
  rfl

/-- Every permutation on `Fin 0` has major index `0`. -/
@[simp, grind =]
theorem majorIndex_zero (σ : Perm (Fin 0)) : σ.majorIndex = 0 := by simp [majorIndex_def]

/-- Every permutation on `Fin 1` has major index `0`. -/
@[simp, grind =]
theorem majorIndex_one (σ : Perm (Fin 1)) : σ.majorIndex = 0 := by simp [majorIndex_def]

variable (n) in
/-- The identity permutation on `Fin n` has major index `0`. -/
@[simp, grind =]
theorem majorIndex_perm_one : (1 : Perm (Fin n)).majorIndex = 0 := by simp [majorIndex_def]

/-- Every permutation on `Fin 0` has ascent-index sum `0`. -/
@[simp, grind =]
theorem ascentIndexSum_zero (σ : Perm (Fin 0)) : σ.ascentIndexSum = 0 := by
  simp [ascentIndexSum_def]

/-- Every permutation on `Fin 1` has ascent-index sum `0`. -/
@[simp, grind =]
theorem ascentIndexSum_one (σ : Perm (Fin 1)) : σ.ascentIndexSum = 0 := by
  simp [ascentIndexSum_def]

variable (n) in
/-- The identity permutation on `Fin n` has ascent-index sum `n.choose 2`. -/
theorem ascentIndexSum_perm_one : (1 : Perm (Fin n)).ascentIndexSum = n.choose 2 := by
  rcases n with _ | m
  · simp
  · rw [ascentIndexSum_succ_eq_sum_filter]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦
        (1 : Perm (Fin (m + 1))) j.castSucc < (1 : Perm (Fin (m + 1))) j.succ) = Finset.univ := by
      ext j
      simp
    rw [hfilt, sum_fin_succ_eq_choose_two]

/-- Triangular partition identity for the major index and ascent-index sum:
`σ.majorIndex + σ.ascentIndexSum = n.choose 2`. -/
theorem majorIndex_add_ascentIndexSum (σ : Perm (Fin n)) :
    σ.majorIndex + σ.ascentIndexSum = n.choose 2 := by
  rcases n with _ | m
  · simp
  · rw [majorIndex_def, ascentIndexSum_def,
      ← Finset.sum_union (disjoint_descentSet_ascentSet σ), descentSet_union_ascentSet_succ]
    have herase : (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
        Finset.univ.map Fin.castSuccEmb := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp [Fin.castSucc_ne_last]
    rw [herase, Finset.sum_map]
    exact sum_fin_succ_eq_choose_two m

/-- Sharp upper bound on the major index: `σ.majorIndex ≤ n.choose 2`. -/
theorem majorIndex_le_choose_two (σ : Perm (Fin n)) : σ.majorIndex ≤ n.choose 2 := by
  have hsum := majorIndex_add_ascentIndexSum σ
  omega

/-- Sharp upper bound on the ascent-index sum: `σ.ascentIndexSum ≤ n.choose 2`. -/
theorem ascentIndexSum_le_choose_two (σ : Perm (Fin n)) : σ.ascentIndexSum ≤ n.choose 2 := by
  have hsum := majorIndex_add_ascentIndexSum σ
  omega

/-- Complementary ascent-index identity:
`(∑ j ∈ σ.ascentSet, (n - ((j : ℕ) + 1))) + σ.ascentIndexSum = n * σ.ascentCount`. -/
theorem sum_sub_succ_ascentSet_add_ascentIndexSum (σ : Perm (Fin n)) :
    (∑ j ∈ σ.ascentSet, (n - ((j : ℕ) + 1))) + σ.ascentIndexSum = n * σ.ascentCount := by
  rw [ascentIndexSum_def, ← Finset.sum_add_distrib]
  have hcongr : ∑ j ∈ σ.ascentSet, (n - ((j : ℕ) + 1) + ((j : ℕ) + 1)) =
      ∑ _j ∈ σ.ascentSet, n := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_ascentSet_iff, isAscentAt_iff] at hj
    exact Nat.sub_add_cancel hj.1.le
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, ascentCount_def]

/-- Complementary major-index identity:
`(∑ j ∈ σ.descentSet, (n - ((j : ℕ) + 1))) + σ.majorIndex = n * σ.descentCount`. -/
theorem sum_sub_succ_descentSet_add_majorIndex (σ : Perm (Fin n)) :
    (∑ j ∈ σ.descentSet, (n - ((j : ℕ) + 1))) + σ.majorIndex = n * σ.descentCount := by
  rw [majorIndex_def, ← Finset.sum_add_distrib]
  have hcongr : ∑ j ∈ σ.descentSet, (n - ((j : ℕ) + 1) + ((j : ℕ) + 1)) =
      ∑ _j ∈ σ.descentSet, n := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mem_descentSet_iff, isDescentAt_iff] at hj
    exact Nat.sub_add_cancel hj.1.le
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, descentCount_def]

/-- Under conjugation by `Fin.revPerm`, the complementary ascent sum recovers `σ.ascentIndexSum`:
`∑ j ∈ (Fin.revPerm * σ * Fin.revPerm).ascentSet, (n - ((j : ℕ) + 1)) = σ.ascentIndexSum`. -/
theorem sum_sub_succ_ascentSet_revPerm_conj (σ : Perm (Fin n)) :
    (∑ j ∈ (Fin.revPerm * σ * Fin.revPerm : Perm (Fin n)).ascentSet, (n - ((j : ℕ) + 1))) =
      σ.ascentIndexSum := by
  rcases n with _ | m
  · simp
  · rw [ascentSet_succ_eq_map, Finset.sum_map, ascentIndexSum_succ_eq_sum_filter]
    let A : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦
      (Fin.revPerm * σ * Fin.revPerm : Perm (Fin (m + 1))) j.castSucc <
        (Fin.revPerm * σ * Fin.revPerm : Perm (Fin (m + 1))) j.succ
    let B : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ σ k.castSucc < σ k.succ
    have hmap : A = B.map Fin.revPerm.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply, Fin.revPerm_apply, A, B]
      constructor
      · intro hj
        refine ⟨j.rev, ?_, Fin.rev_rev j⟩
        rw [← castSucc_mem_ascentSet_iff,
          ← castSucc_mem_ascentSet_revPerm_mul_revPerm_iff, castSucc_mem_ascentSet_iff]
        exact hj
      · rintro ⟨k, hk, rfl⟩
        rw [← castSucc_mem_ascentSet_iff,
          castSucc_mem_ascentSet_revPerm_mul_revPerm_iff, Fin.rev_rev,
          castSucc_mem_ascentSet_iff]
        exact hk
    change (∑ j ∈ A, (m + 1 - ((j.castSucc : ℕ) + 1))) = ∑ k ∈ B, ((k : ℕ) + 1)
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_castSucc, Fin.val_rev]
    omega

/-- Conjugation duality for the ascent-index sum:
`(Fin.revPerm * σ * Fin.revPerm).ascentIndexSum + σ.ascentIndexSum = n * σ.ascentCount`. -/
theorem ascentIndexSum_revPerm_conj_add (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).ascentIndexSum + σ.ascentIndexSum = n * σ.ascentCount := by
  have h1 := sum_sub_succ_ascentSet_add_ascentIndexSum (Fin.revPerm * σ * Fin.revPerm)
  rw [sum_sub_succ_ascentSet_revPerm_conj, ascentCount_revPerm_mul_revPerm] at h1
  omega

/-- Conjugation duality for the major index:
`(Fin.revPerm * σ * Fin.revPerm).majorIndex + σ.majorIndex = n * σ.descentCount`. -/
theorem majorIndex_revPerm_conj_add (σ : Perm (Fin n)) :
    (Fin.revPerm * σ * Fin.revPerm).majorIndex + σ.majorIndex = n * σ.descentCount := by
  have h1 := majorIndex_add_ascentIndexSum (Fin.revPerm * σ * Fin.revPerm)
  have h2 := majorIndex_add_ascentIndexSum σ
  have h3 := ascentIndexSum_revPerm_conj_add σ
  have h4 := descentCount_add_ascentCount σ
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hmul : n * (σ.descentCount + σ.ascentCount) = n * (n - 1) := by rw [h4]
  rw [Nat.mul_add] at hmul
  omega

end MajorIndex

/-! ### Non-vacuity and non-tautology witnesses on `Fin 3` -/

section Witnesses

/-- Non-vacuity witness for `IsAscentAt` on `Fin 3`. -/
theorem exists_isAscentAt : ∃ (σ : Perm (Fin 3)) (i : Fin 3), σ.IsAscentAt i :=
  ⟨1, 0, ⟨by decide, by decide⟩⟩

/-- Non-tautology witness for `IsAscentAt` on `Fin 3`. -/
theorem exists_not_isAscentAt : ∃ (σ : Perm (Fin 3)) (i : Fin 3), ¬ σ.IsAscentAt i :=
  ⟨Fin.revPerm, 0, by rw [isAscentAt_iff]; decide⟩

/-- Explicit non-triviality and partition witnesses for `majorIndex` and `ascentIndexSum` on
`Fin 3`. -/
theorem majorIndex_ascentIndexSum_witness_fin3 :
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).majorIndex = 2 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).ascentIndexSum = 1 ∧
      (Fin.revPerm : Perm (Fin 3)).majorIndex = 3 ∧
      (Fin.revPerm : Perm (Fin 3)).ascentIndexSum = 0 ∧
      (1 : Perm (Fin 3)).majorIndex = 0 ∧
      (1 : Perm (Fin 3)).ascentIndexSum = 3 := by
  decide

end Witnesses

end Equiv.Perm
