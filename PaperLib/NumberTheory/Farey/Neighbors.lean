module

public import PaperLib.NumberTheory.Farey.Mediant
public import PaperLib.NumberTheory.Farey.Sequence

/-!
# Consecutive Farey Fractions, Neighbor Identities, and Telescoping Sums

This module develops the consecutive neighbor theory of the classical order-$Q$ Farey sequence
$\mathcal{F}(Q)$ directly on `ℚ`, `ℕ`, and `ℝ`:

- **Consecutive Farey pairs, immediate successor, Farey index, and half-open slices**:
  `Rat.IsConsecutiveFarey`, `Rat.fareySucc`, `Rat.fareyIndex`, `Rat.fareyHalfOpenSlice`,
  `Rat.fareyConsecutivePairs`, `Rat.fareyConsecutiveFstEquiv`, and `Rat.fareyConsecutiveSndEquiv`.
- **Unimodular determinant, gap law, and lowest-terms mediant**: equivalence between
  consecutive pairs and adjacent `Rat.fareyElem` terms, minimum-denominator barrier
  `Rat.den_add_le_den_of_areFareyNeighbors`, `Rat.IsConsecutiveFarey.areFareyNeighbors`,
  `Rat.IsConsecutiveFarey.areFareyNeighbors_reducedPair`,
  `Rat.IsConsecutiveFarey.lt_add_den`, `Rat.IsConsecutiveFarey.sub_eq_inv_mul_den`,
  `Rat.IsConsecutiveFarey.sub_le_inv`, and mediant properties via `Rat.mediant`.
- **Characterization of consecutive denominator pairs**: modular inverse relation
  `Rat.IsConsecutiveFarey.den_mul_num_modEq`, denominator-$1$ specialization
  `Rat.IsConsecutiveFarey.of_den_eq_one`, `Rat.existsUnique_isConsecutiveFarey_of_coprime`, and
  `Rat.exists_isConsecutiveFarey_den_eq_iff`.
- **Three-term Farey index recurrence and telescoping sums**:
  `Rat.IsConsecutiveFarey.fareyIndex_mul_den_eq_add_den`,
  `Rat.IsConsecutiveFarey.fareyIndex_mul_num_eq_add_num`,
  `Rat.IsConsecutiveFarey.mediant_eq_of_isConsecutiveFarey`,
  `Rat.sum_Ico_inv_mul_fareyElem_den`, `Rat.sum_range_inv_mul_fareyElem_den`, and
  `Rat.abs_sum_fareyHalfOpenSlice_inv_mul_den_sub_le`.

## Main declarations

- `Rat.IsConsecutiveFarey`, `Rat.fareySucc`, `Rat.fareyIndex`, `Rat.fareyHalfOpenSlice`,
  `Rat.fareyConsecutivePairs`, `Rat.fareyConsecutiveFstEquiv`, `Rat.fareyConsecutiveSndEquiv`
- `Rat.isConsecutiveFarey_iff_exists_fareyElem`, `Rat.isConsecutiveFarey_fareySucc`,
  `Rat.injOn_fareySucc`, `Rat.den_add_le_den_of_areFareyNeighbors`,
  `Rat.isConsecutiveFarey_of_areFareyNeighbors_of_lt`,
  `Rat.isConsecutiveFarey_iff_areFareyNeighbors`, `Rat.isConsecutiveFarey_one_sub_iff`,
  `Rat.card_fareyConsecutivePairs`
- `Rat.IsConsecutiveFarey.areFareyNeighbors`,
  `Rat.IsConsecutiveFarey.areFareyNeighbors_reducedPair`,
  `Rat.IsConsecutiveFarey.isStandardFareyInterval`, `Rat.IsConsecutiveFarey.lt_add_den`,
  `Rat.IsConsecutiveFarey.sub_eq_inv_mul_den`, `Rat.IsConsecutiveFarey.sub_le_inv`
- `Rat.IsConsecutiveFarey.coprime_den`, `Rat.IsConsecutiveFarey.den_mul_num_modEq`,
  `Rat.existsUnique_isConsecutiveFarey_of_coprime`, `Rat.exists_isConsecutiveFarey_den_eq_iff`
- `Rat.IsConsecutiveFarey.fareyIndex_mul_den_eq_add_den`,
  `Rat.IsConsecutiveFarey.fareyIndex_mul_num_eq_add_num`,
  `Rat.IsConsecutiveFarey.mediant_eq_of_isConsecutiveFarey`,
  `Rat.sum_Ico_inv_mul_fareyElem_den`, `Rat.sum_range_inv_mul_fareyElem_den`,
  `Rat.abs_sum_fareyHalfOpenSlice_inv_mul_den_sub_le`

## References

* Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices*, arXiv:2607.02832 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Rat

/-! ### Consecutive Farey Pairs, Immediate Successor, Farey Index, and Half-Open Slices -/

/-- Two rationals $r, r' \in \mathbb{Q}$ form a consecutive Farey pair of order $Q \in \mathbb{N}$
if $r, r' \in \mathcal{F}(Q)$, $r < r'$, and no $s \in \mathcal{F}(Q)$ satisfies $r < s < r'$. -/
def IsConsecutiveFarey (Q : ℕ) (r r' : ℚ) : Prop :=
  r ∈ fareyFinset Q ∧ r' ∈ fareyFinset Q ∧ r < r' ∧ ∀ s ∈ fareyFinset Q, ¬ (r < s ∧ s < r')

/-- Definitional characterization of `Rat.IsConsecutiveFarey`. -/
lemma isConsecutiveFarey_def (Q : ℕ) (r r' : ℚ) :
    IsConsecutiveFarey Q r r' ↔
      r ∈ fareyFinset Q ∧ r' ∈ fareyFinset Q ∧ r < r' ∧
        ∀ s ∈ fareyFinset Q, ¬ (r < s ∧ s < r') := Iff.rfl

/-- Characterization of `Rat.IsConsecutiveFarey` as membership in `Rat.fareyFinset Q`, strict
ordering, and absence of intermediate elements of `Rat.fareyFinset Q`. -/
@[grind =]
lemma isConsecutiveFarey_iff {Q : ℕ} {r r' : ℚ} :
    IsConsecutiveFarey Q r r' ↔
      r ∈ fareyFinset Q ∧ r' ∈ fareyFinset Q ∧ r < r' ∧
        ∀ s ∈ fareyFinset Q, ¬ (r < s ∧ s < r') := Iff.rfl

/-- Decidability instance for `Rat.IsConsecutiveFarey`. -/
instance instDecidableIsConsecutiveFarey (Q : ℕ) (r r' : ℚ) :
    Decidable (IsConsecutiveFarey Q r r') :=
  inferInstanceAs
    (Decidable (r ∈ fareyFinset Q ∧ r' ∈ fareyFinset Q ∧ r < r' ∧
      ∀ s ∈ fareyFinset Q, ¬ (r < s ∧ s < r')))

namespace IsConsecutiveFarey

/-- The left element of a consecutive Farey pair belongs to `Rat.fareyFinset Q`. -/
lemma left_mem {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : r ∈ fareyFinset Q := h.1

/-- The right element of a consecutive Farey pair belongs to `Rat.fareyFinset Q`. -/
lemma right_mem {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : r' ∈ fareyFinset Q := h.2.1

/-- A consecutive Farey pair satisfies strict ordering $r < r'$. -/
lemma lt {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : r < r' := h.2.2.1

/-- No element of `Rat.fareyFinset Q` lies strictly between a consecutive Farey pair. -/
lemma not_between {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') {s : ℚ}
    (hs : s ∈ fareyFinset Q) : ¬ (r < s ∧ s < r') := h.2.2.2 s hs

/-- Any consecutive Farey pair of order $Q$ forces $1 \le Q$. -/
lemma one_le_order {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : 1 ≤ Q :=
  le_trans r.pos (mem_fareyFinset.mp h.left_mem).2

/-- The left element of a consecutive Farey pair lies in `Rat.fareyHalfOpenFinset Q`. -/
lemma left_mem_fareyHalfOpenFinset {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    r ∈ fareyHalfOpenFinset Q := by
  have hr := mem_fareyFinset.mp h.left_mem
  have hr' := mem_fareyFinset.mp h.right_mem
  exact mem_fareyHalfOpenFinset.mpr ⟨⟨hr.1.1, lt_of_lt_of_le h.lt hr'.1.2⟩, hr.2⟩

/-- Uniqueness of the immediate Farey successor above $r$ in `Rat.fareyFinset Q`. -/
lemma right_eq_of_isConsecutiveFarey {Q : ℕ} {r r' r'' : ℚ}
    (h1 : IsConsecutiveFarey Q r r') (h2 : IsConsecutiveFarey Q r r'') : r' = r'' := by
  rcases lt_trichotomy r' r'' with hlt | rfl | hgt
  · exact False.elim (h2.not_between h1.right_mem ⟨h1.lt, hlt⟩)
  · rfl
  · exact False.elim (h1.not_between h2.right_mem ⟨h2.lt, hgt⟩)

end IsConsecutiveFarey

/-- At order $Q = 0$, no pair of rationals is consecutive. -/
lemma not_isConsecutiveFarey_zero (r r' : ℚ) : ¬ IsConsecutiveFarey 0 r r' := fun h ↦ by
  simpa using h.left_mem

/-- Immediate successor $\sigma_Q(r)$ in `Rat.fareyList Q` (returning $0$ when $r \notin
\mathcal{F}(Q)$ or $r = 1$). -/
def fareySucc (Q : ℕ) (r : ℚ) : ℚ :=
  if r ∈ fareyFinset Q then fareyElem Q ((fareyList Q).idxOf r + 1) else 0

/-- Definitional unfolding of `Rat.fareySucc`. -/
lemma fareySucc_def (Q : ℕ) (r : ℚ) :
    fareySucc Q r = if r ∈ fareyFinset Q then fareyElem Q ((fareyList Q).idxOf r + 1) else 0 := rfl

/-- At order $Q = 0$, `Rat.fareySucc` returns $0$. -/
@[simp, grind =]
lemma fareySucc_zero_left (r : ℚ) : fareySucc 0 r = 0 := by simp [fareySucc_def]

/-- Outside `Rat.fareyFinset Q`, `Rat.fareySucc` returns $0$. -/
lemma fareySucc_of_not_mem {Q : ℕ} {r : ℚ} (hr : r ∉ fareyFinset Q) : fareySucc Q r = 0 := by
  simp [fareySucc_def, hr]

private lemma fareyElem_eq_getElem {Q i : ℕ} (hi : i < (fareyList Q).length) :
    fareyElem Q i = (fareyList Q)[i] :=
  Option.some.inj ((getElem?_fareyList_eq_some_fareyElem hi).symm.trans
    (List.getElem?_eq_getElem hi))

private lemma idxOf_fareyElem_eq {Q i : ℕ} (hi : i < (fareyList Q).length) :
    (fareyList Q).idxOf (fareyElem Q i) = i := by
  have hmem : fareyElem Q i ∈ fareyList Q := by
    rw [fareyElem_eq_getElem hi]; exact List.getElem_mem hi
  have hj := List.idxOf_lt_length_of_mem hmem
  exact ((sortedLT_fareyList Q).nodup.getElem_inj_iff).mp
    (by rw [List.getElem_idxOf hj, fareyElem_eq_getElem hi])

private lemma exists_idx_of_mem_fareyFinset {Q : ℕ} (hQ : 1 ≤ Q) {s : ℚ} (hs : s ∈ fareyFinset Q) :
    ∃ k ≤ fareyCard Q, s = fareyElem Q k := by
  have hk_len := List.idxOf_lt_length_of_mem (mem_fareyList.mpr hs)
  have hk_le : (fareyList Q).idxOf s ≤ fareyCard Q := by
    rw [length_fareyList_eq_add_one hQ] at hk_len; omega
  exact ⟨(fareyList Q).idxOf s, hk_le,
    by rw [fareyElem_eq_getElem hk_len]; exact (List.getElem_idxOf hk_len).symm⟩

private lemma one_le_of_lt_fareyCard {Q i : ℕ} (hi : i < fareyCard Q) : 1 ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ; · simp at hi
  exact hQ

private lemma one_le_of_mem_fareyHalfOpenFinset {Q : ℕ} {r : ℚ}
    (hr : r ∈ fareyHalfOpenFinset Q) : 1 ≤ Q := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ; · simp at hr
  exact hQ

/-- For $Q \ge 1$ and $i < N(Q)$, `Rat.fareySucc` shifts `Rat.fareyElem Q i` to
`Rat.fareyElem Q (i + 1)`. -/
lemma fareySucc_fareyElem {Q i : ℕ} (hQ : 1 ≤ Q) (hi : i < fareyCard Q) :
    fareySucc Q (fareyElem Q i) = fareyElem Q (i + 1) := by
  have hmem : fareyElem Q i ∈ fareyFinset Q := fareyElem_mem_fareyFinset hQ hi.le
  have hlen : i < (fareyList Q).length := by rw [length_fareyList_eq_add_one hQ]; omega
  simp only [fareySucc_def, hmem, ↓reduceIte, idxOf_fareyElem_eq hlen]

/-- At the terminal element $1$, `Rat.fareySucc Q 1` evaluates to the default $0$. -/
@[simp, grind =]
lemma fareySucc_one (Q : ℕ) : fareySucc Q 1 = 0 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact fareySucc_zero_left 1
  · have hmem : (1 : ℚ) ∈ fareyFinset Q := one_mem_fareyFinset hQ
    have hcard_lt : fareyCard Q < (fareyList Q).length := by
      rw [length_fareyList_eq_add_one hQ]; omega
    have hidx : (fareyList Q).idxOf 1 = fareyCard Q := by
      rw [← fareyElem_fareyCard hQ]; exact idxOf_fareyElem_eq hcard_lt
    simp only [fareySucc_def, hmem, ↓reduceIte, hidx]
    exact fareyElem_of_fareyCard_lt (Nat.lt_succ_self _)

/-- For $Q \ge 1$, the immediate Farey successor of $0$ is $1 / Q$. -/
lemma fareySucc_zero {Q : ℕ} (hQ : 1 ≤ Q) : fareySucc Q 0 = 1 / (Q : ℚ) := by
  rw [← fareyElem_zero Q, fareySucc_fareyElem hQ (fareyCard_pos hQ), zero_add, fareyElem_one hQ]

/-- Exact characterization of `Rat.fareyHalfOpenFinset Q` as the image of
`{0, ..., Rat.fareyCard Q - 1}` under `Rat.fareyElem Q`. -/
theorem mem_fareyHalfOpenFinset_iff_exists_fareyElem {Q : ℕ} {r : ℚ} :
    r ∈ fareyHalfOpenFinset Q ↔ ∃ i < fareyCard Q, r = fareyElem Q i := by
  constructor
  · intro hr
    have hQ := one_le_of_mem_fareyHalfOpenFinset hr
    rcases exists_idx_of_mem_fareyFinset hQ (fareyHalfOpenFinset_subset_fareyFinset Q hr) with
      ⟨i, hi_le, hri⟩
    rcases eq_or_lt_of_le hi_le with hcard | hlt
    · exfalso
      exact (mem_fareyHalfOpenFinset.mp hr).1.2.ne (by rw [hri, hcard, fareyElem_fareyCard hQ])
    · exact ⟨i, hlt, hri⟩
  · rintro ⟨i, hi, rfl⟩
    have hQ := one_le_of_lt_fareyCard hi
    have hmem := fareyElem_mem_fareyFinset hQ hi.le
    have hlt1 : fareyElem Q i < 1 := by
      rw [← fareyElem_fareyCard hQ]
      exact strictMonoOn_fareyElem hQ (by simp [hi.le]) (by simp) hi
    exact mem_fareyHalfOpenFinset.mpr ⟨⟨(mem_fareyFinset.mp hmem).1.1, hlt1⟩,
      (mem_fareyFinset.mp hmem).2⟩

/-- For $r \in \mathcal{F}_{[0, 1)}(Q)$, `Rat.fareySucc Q r` lies in `Rat.fareyFinset Q`. -/
lemma mem_fareyFinset_fareySucc {Q : ℕ} {r : ℚ} (hr : r ∈ fareyHalfOpenFinset Q) :
    fareySucc Q r ∈ fareyFinset Q := by
  have hQ := one_le_of_mem_fareyHalfOpenFinset hr
  rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp hr with ⟨i, hi, rfl⟩
  rw [fareySucc_fareyElem hQ hi]; exact fareyElem_mem_fareyFinset hQ hi

/-- For $r \in \mathcal{F}_{[0, 1)}(Q)$, `(Rat.fareySucc Q r).den ≤ Q`. -/
lemma fareySucc_den_le {Q : ℕ} {r : ℚ} (hr : r ∈ fareyHalfOpenFinset Q) :
    (fareySucc Q r).den ≤ Q := (mem_fareyFinset.mp (mem_fareyFinset_fareySucc hr)).2

/-- Every $r \in \mathcal{F}_{[0, 1)}(Q)$ satisfies $r < \sigma_Q(r)$. -/
lemma lt_fareySucc_of_mem_fareyHalfOpenFinset {Q : ℕ} {r : ℚ} (hr : r ∈ fareyHalfOpenFinset Q) :
    r < fareySucc Q r := by
  have hQ := one_le_of_mem_fareyHalfOpenFinset hr
  rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp hr with ⟨i, hi, rfl⟩
  rw [fareySucc_fareyElem hQ hi]
  exact strictMonoOn_fareyElem hQ (by simp [hi.le]) (by simp [hi]) (Nat.lt_succ_self i)

/-- A pair $(r, r')$ is consecutive in $\mathcal{F}(Q)$ if and only if $r = \gamma_i$ and
$r' = \gamma_{i + 1}$ for some index $0 \le i < N(Q)$. -/
theorem isConsecutiveFarey_iff_exists_fareyElem {Q : ℕ} {r r' : ℚ} :
    IsConsecutiveFarey Q r r' ↔
      ∃ i < fareyCard Q, r = fareyElem Q i ∧ r' = fareyElem Q (i + 1) := by
  constructor
  · intro h
    have hQ := h.one_le_order
    rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp h.left_mem_fareyHalfOpenFinset with
      ⟨i, hi, rfl⟩
    rcases exists_idx_of_mem_fareyFinset hQ h.right_mem with ⟨j, hj_le, hr'j⟩
    have hmono := (strictMonoOn_fareyElem hQ).monotoneOn
    have hij : i < j := lt_of_not_ge fun hji ↦ (not_le_of_gt h.lt)
      (hr'j ▸ hmono (by simp [hj_le]) (by simp [hi.le]) hji)
    have hj_eq : j = i + 1 := by
      by_contra hne
      exact h.not_between (fareyElem_mem_fareyFinset hQ hi)
        ⟨strictMonoOn_fareyElem hQ (by simp [hi.le]) (by simp [hi]) (Nat.lt_succ_self i),
          hr'j ▸ strictMonoOn_fareyElem hQ (by simp [hi]) (by simp [hj_le]) (by omega)⟩
    exact ⟨i, hi, rfl, by rw [hr'j, hj_eq]⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    have hQ := one_le_of_lt_fareyCard hi
    have hmono := (strictMonoOn_fareyElem hQ).monotoneOn
    refine ⟨fareyElem_mem_fareyFinset hQ hi.le, fareyElem_mem_fareyFinset hQ hi,
      strictMonoOn_fareyElem hQ (by simp [hi.le]) (by simp [hi]) (Nat.lt_succ_self i),
      fun s hs ⟨hlt1, hlt2⟩ ↦ ?_⟩
    rcases exists_idx_of_mem_fareyFinset hQ hs with ⟨k, hk_le, hsk⟩
    have hik : i < k := lt_of_not_ge fun hki ↦ (not_le_of_gt hlt1)
      (hsk ▸ hmono (by simp [hk_le]) (by simp [hi.le]) hki)
    have hki1 : k < i + 1 := lt_of_not_ge fun hi1k ↦ (not_le_of_gt hlt2)
      (hsk ▸ hmono (by simp [hi]) (by simp [hk_le]) hi1k)
    omega

/-- Every $r \in \mathcal{F}_{[0, 1)}(Q)$ forms a consecutive Farey pair with
`Rat.fareySucc Q r`. -/
theorem isConsecutiveFarey_fareySucc {Q : ℕ} {r : ℚ} (hr : r ∈ fareyHalfOpenFinset Q) :
    IsConsecutiveFarey Q r (fareySucc Q r) := by
  have hQ := one_le_of_mem_fareyHalfOpenFinset hr
  rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp hr with ⟨i, hi, rfl⟩
  rw [fareySucc_fareyElem hQ hi]
  exact isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨i, hi, rfl, rfl⟩

/-- If $(r, r')$ is a consecutive Farey pair of order $Q$, then $r' = \sigma_Q(r)$. -/
theorem eq_fareySucc_of_isConsecutiveFarey {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    r' = fareySucc Q r :=
  h.right_eq_of_isConsecutiveFarey (isConsecutiveFarey_fareySucc h.left_mem_fareyHalfOpenFinset)

/-- The Farey successor map $\sigma_Q$ is injective on $\mathcal{F}_{[0, 1)}(Q)$. -/
theorem injOn_fareySucc (Q : ℕ) : Set.InjOn (fareySucc Q) (fareyHalfOpenFinset Q) := by
  intro r₁ hr₁ r₂ hr₂ heq
  have hQ := one_le_of_mem_fareyHalfOpenFinset hr₁
  rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp hr₁ with ⟨i₁, hi₁, rfl⟩
  rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp hr₂ with ⟨i₂, hi₂, rfl⟩
  rw [fareySucc_fareyElem hQ hi₁, fareySucc_fareyElem hQ hi₂] at heq
  rw [Nat.succ.inj ((strictMonoOn_fareyElem hQ).injOn (by simp [hi₁]) (by simp [hi₂]) heq)]

/-- Farey index $\nu_Q(r) := \lfloor (Q + q_{i - 1}) / q_i \rfloor$ of $r = \gamma_i \in
\mathcal{F}(Q)$ at index $0 < i \le N(Q)$ (and $0$ otherwise). -/
def fareyIndex (Q : ℕ) (r : ℚ) : ℕ :=
  if r ∈ fareyFinset Q ∧ 0 < (fareyList Q).idxOf r then
    (Q + (fareyElem Q ((fareyList Q).idxOf r - 1)).den) / r.den
  else 0

/-- Definitional unfolding of `Rat.fareyIndex`. -/
lemma fareyIndex_def (Q : ℕ) (r : ℚ) :
    fareyIndex Q r =
      if r ∈ fareyFinset Q ∧ 0 < (fareyList Q).idxOf r then
        (Q + (fareyElem Q ((fareyList Q).idxOf r - 1)).den) / r.den
      else 0 := rfl

/-- At order $Q = 0$, `Rat.fareyIndex` vanishes. -/
@[simp, grind =]
lemma fareyIndex_zero_left (r : ℚ) : fareyIndex 0 r = 0 := by simp [fareyIndex_def]

/-- At $r = 0$, `Rat.fareyIndex` vanishes for every order $Q \in \mathbb{N}$. -/
@[simp, grind =]
lemma fareyIndex_zero_right (Q : ℕ) : fareyIndex Q 0 = 0 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · exact fareyIndex_zero_left 0
  · have hlen : 0 < (fareyList Q).length := by rw [length_fareyList_eq_add_one hQ]; omega
    have hidx : (fareyList Q).idxOf 0 = 0 := by
      rw [← fareyElem_zero Q]; exact idxOf_fareyElem_eq hlen
    simp [fareyIndex_def, hidx]

/-- Outside `Rat.fareyFinset Q`, `Rat.fareyIndex` vanishes. -/
lemma fareyIndex_of_not_mem {Q : ℕ} {r : ℚ} (hr : r ∉ fareyFinset Q) : fareyIndex Q r = 0 := by
  simp [fareyIndex_def, hr]

/-- For any consecutive Farey pair $(r_0, r_1)$ of order $Q$,
$\nu_Q(r_1) = \lfloor (Q + r_0.\mathrm{den}) / r_1.\mathrm{den} \rfloor$. -/
theorem fareyIndex_eq_add_div_of_isConsecutiveFarey {Q : ℕ} {r₀ r₁ : ℚ}
    (h : IsConsecutiveFarey Q r₀ r₁) : fareyIndex Q r₁ = (Q + r₀.den) / r₁.den := by
  have hQ := h.one_le_order
  rcases isConsecutiveFarey_iff_exists_fareyElem.mp h with ⟨i, hi, rfl, rfl⟩
  have hmem := fareyElem_mem_fareyFinset hQ hi
  have hlen : i + 1 < (fareyList Q).length := by rw [length_fareyList_eq_add_one hQ]; omega
  have hidx := idxOf_fareyElem_eq hlen
  simp [fareyIndex_def, hmem, hidx]

/-- Half-open subinterval slice $\mathcal{F}_{[0, 1)}(Q; I) = \{r \in \mathcal{F}_{[0, 1)}(Q) :
(r : \mathbb{R}) \in I\}$. -/
noncomputable def fareyHalfOpenSlice (Q : ℕ) (I : Set ℝ) : Finset ℚ := by
  classical
  exact (fareyHalfOpenFinset Q).filter fun (r : ℚ) ↦ (r : ℝ) ∈ I

/-- Definitional unfolding of `Rat.fareyHalfOpenSlice`. -/
lemma fareyHalfOpenSlice_def (Q : ℕ) (I : Set ℝ) :
    fareyHalfOpenSlice Q I =
      (by classical exact (fareyHalfOpenFinset Q).filter fun (r : ℚ) ↦ (r : ℝ) ∈ I) := rfl

/-- Membership characterization for `Rat.fareyHalfOpenSlice`. -/
@[simp, grind =]
lemma mem_fareyHalfOpenSlice {Q : ℕ} {I : Set ℝ} {r : ℚ} :
    r ∈ fareyHalfOpenSlice Q I ↔ r ∈ fareyHalfOpenFinset Q ∧ (r : ℝ) ∈ I := by
  classical
  change r ∈ (fareyHalfOpenFinset Q).filter (fun (s : ℚ) ↦ (s : ℝ) ∈ I) ↔ _
  exact Finset.mem_filter

/-- `Rat.fareyHalfOpenSlice Q` is monotone in the subset $I \subseteq \mathbb{R}$. -/
lemma fareyHalfOpenSlice_mono (Q : ℕ) : Monotone (fareyHalfOpenSlice Q) := by
  intro _ _ hI _ hr; rw [mem_fareyHalfOpenSlice] at hr ⊢; exact ⟨hr.1, hI hr.2⟩

/-- `Rat.fareyHalfOpenSlice · I` is monotone in the Farey order $Q \in \mathbb{N}$. -/
lemma fareyHalfOpenSlice_mono_order (I : Set ℝ) : Monotone (fun Q ↦ fareyHalfOpenSlice Q I) := by
  intro _ _ hQ _ hr; rw [mem_fareyHalfOpenSlice] at hr ⊢
  exact ⟨fareyHalfOpenFinset_mono hQ hr.1, hr.2⟩

/-- Every element of `Rat.fareyHalfOpenSlice Q I` belongs to `Rat.fareyHalfOpenFinset Q`. -/
lemma fareyHalfOpenSlice_subset_fareyHalfOpenFinset (Q : ℕ) (I : Set ℝ) :
    fareyHalfOpenSlice Q I ⊆ fareyHalfOpenFinset Q := fun _ hr ↦
  (mem_fareyHalfOpenSlice.mp hr).1

/-- At order $Q = 0$, `Rat.fareyHalfOpenSlice` is empty. -/
@[simp, grind =]
lemma fareyHalfOpenSlice_zero (I : Set ℝ) : fareyHalfOpenSlice 0 I = ∅ := by ext r; simp

/-- Over the empty set $\emptyset \subseteq \mathbb{R}$, `Rat.fareyHalfOpenSlice` is empty. -/
@[simp, grind =]
lemma fareyHalfOpenSlice_empty (Q : ℕ) : fareyHalfOpenSlice Q ∅ = ∅ := by ext r; simp

/-! ### Unimodular Determinant, Gap Law, and Lowest-Terms Mediant -/

/-- Minimum-denominator barrier: if $r, r' \in \mathbb{Q}$ are Farey neighbors in canonical
reduced form, then every rational $s$ with $r < s < r'$ satisfies
$r.\mathrm{den} + r'.\mathrm{den} \le s.\mathrm{den}$. -/
theorem den_add_le_den_of_areFareyNeighbors {r r' s : ℚ}
    (h : Int.AreFareyNeighbors r.reducedPair r'.reducedPair) (hrs : r < s) (hsr' : s < r') :
    r.den + r'.den ≤ s.den := by
  have hdet : r'.num * (r.den : ℤ) - r.num * (r'.den : ℤ) = 1 := by
    simpa [Int.areFareyNeighbors_iff] using h
  have h1 : 0 < s.num * (r.den : ℤ) - r.num * (s.den : ℤ) := by
    have hr := (Rat.lt_iff r s).mp hrs; omega
  have h2 : 0 < r'.num * (s.den : ℤ) - s.num * (r'.den : ℤ) := by
    have hs := (Rat.lt_iff s r').mp hsr'; omega
  have hdecomp :
      (s.den : ℤ) =
        (r.den : ℤ) * (r'.num * (s.den : ℤ) - s.num * (r'.den : ℤ)) +
          (r'.den : ℤ) * (s.num * (r.den : ℤ) - r.num * (s.den : ℤ)) := by
    linear_combination -(s.den : ℤ) * hdet
  have hZ : (r.den : ℤ) + (r'.den : ℤ) ≤ (s.den : ℤ) := by nlinarith [r.pos, r'.pos]
  exact_mod_cast hZ

/-- Sufficient condition for consecutive Farey neighbors: if $r, r' \in \mathcal{F}(Q)$ satisfy
$r'.\mathrm{num}\, r.\mathrm{den} - r.\mathrm{num}\, r'.\mathrm{den} = 1$ and
$r.\mathrm{den} + r'.\mathrm{den} > Q$, then $(r, r')$ is consecutive in $\mathcal{F}(Q)$. -/
theorem isConsecutiveFarey_of_areFareyNeighbors_of_lt {Q : ℕ} {r r' : ℚ}
    (hr : r ∈ fareyFinset Q) (hr' : r' ∈ fareyFinset Q)
    (h : Int.AreFareyNeighbors r.reducedPair r'.reducedPair) (hQ : Q < r.den + r'.den) :
    IsConsecutiveFarey Q r r' := by
  have hlt : r < r' := by
    simpa using Int.pairToRat_lt_of_areFareyNeighbors h r.reducedPair_snd_pos r'.reducedPair_snd_pos
  refine ⟨hr, hr', hlt, fun s hs ⟨hrs, hsr'⟩ ↦ ?_⟩
  have hs_den := (mem_fareyFinset.mp hs).2
  have hadd := den_add_le_den_of_areFareyNeighbors h hrs hsr'
  omega

/-- Concrete positive witness: $(0, 1/2)$ is a consecutive Farey pair of order $2$. -/
theorem isConsecutiveFarey_two_zero_half : IsConsecutiveFarey 2 0 (1 / 2) := by
  have hhalf_eq : (1 / 2 : ℚ) = Int.pairToRat (1, 2) := by norm_num [Int.pairToRat_def]
  have hhalf_pair : (1 / 2 : ℚ).reducedPair = (1, 2) :=
    hhalf_eq ▸ Rat.reducedPair_pairToRat (by decide) (by decide)
  have hhalf_den : (1 / 2 : ℚ).den = 2 := by simp [one_div]
  refine isConsecutiveFarey_of_areFareyNeighbors_of_lt (zero_mem_fareyFinset (by decide))
    (by simpa using inv_natCast_mem_fareyFinset (Q := 2) (by decide)) ?_
    (by rw [hhalf_den]; norm_num)
  rw [hhalf_pair, Int.areFareyNeighbors_iff, reducedPair_fst, reducedPair_snd]; norm_num

/-- Concrete negative witness: $0, 1 \in \mathcal{F}(2)$ satisfy $0 < 1$ without being consecutive
in $\mathcal{F}(2)$. -/
theorem not_isConsecutiveFarey_two_zero_one :
    (0 : ℚ) ∈ fareyFinset 2 ∧ (1 : ℚ) ∈ fareyFinset 2 ∧ (0 : ℚ) < 1 ∧
      ¬ IsConsecutiveFarey 2 0 1 := by
  refine ⟨zero_mem_fareyFinset (by decide), one_mem_fareyFinset (by decide), zero_lt_one, ?_⟩
  intro h
  have hhalf : (1 / 2 : ℚ) ∈ fareyFinset 2 := by
    simpa using inv_natCast_mem_fareyFinset (Q := 2) (by decide)
  exact h.not_between hhalf ⟨by norm_num, by norm_num⟩

/-- Non-vacuity witness for `Rat.IsConsecutiveFarey`. -/
theorem exists_isConsecutiveFarey : ∃ Q : ℕ, ∃ r r' : ℚ, IsConsecutiveFarey Q r r' :=
  ⟨2, 0, 1 / 2, isConsecutiveFarey_two_zero_half⟩

/-- Non-tautology witness for `Rat.IsConsecutiveFarey`. -/
theorem exists_not_isConsecutiveFarey :
    ∃ Q : ℕ, ∃ r r' : ℚ,
      r ∈ fareyFinset Q ∧ r' ∈ fareyFinset Q ∧ r < r' ∧ ¬ IsConsecutiveFarey Q r r' :=
  ⟨2, 0, 1, not_isConsecutiveFarey_two_zero_one⟩

private lemma int_bounds_of_det {a b p p' : ℤ} (ha : 0 < a) (hb : 1 ≤ b) (hp0 : 0 ≤ p)
    (hpa : p < a) (hdet : p' * a - p * b = 1) : 0 ≤ p' ∧ p' ≤ b := by
  have hp'_nn : 0 ≤ p' := by
    have hmul : 0 < p' * a := by nlinarith
    by_contra hlt
    exact absurd hmul (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by omega) ha.le))
  exact ⟨hp'_nn, Int.le_of_mul_le_mul_right (by nlinarith : p' * a ≤ b * a) ha⟩

private lemma exists_consecutive_partner {Q : ℕ} {r : ℚ} (hr : r ∈ fareyHalfOpenFinset Q) :
    ∃ r'' : ℚ, IsConsecutiveFarey Q r r'' ∧
      Int.AreFareyNeighbors r.reducedPair r''.reducedPair ∧ Q < r.den + r''.den := by
  have hr_mem := mem_fareyHalfOpenFinset.mp hr
  have hr_num0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr_mem.1.1
  have hr_num_lt : r.num < (r.den : ℤ) := by simpa using (Rat.lt_iff r 1).mp hr_mem.1.2
  have hq_pos : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  rcases r.isCoprime_reducedPair with ⟨a₀, b₀, hbez⟩
  rw [reducedPair_fst, reducedPair_snd] at hbez
  let q : ℤ := r.den
  let x₀ : ℤ := b₀
  let y₀ : ℤ := -a₀
  have hxy : x₀ * q - r.num * y₀ = 1 := by dsimp only [x₀, y₀, q]; linarith
  let k : ℤ := ((Q : ℤ) - y₀) / q
  let q'' : ℤ := y₀ + q * k
  let p'' : ℤ := x₀ + r.num * k
  have hrem : (Q : ℤ) - q'' = ((Q : ℤ) - y₀) % q := by
    have hdiv := Int.mul_ediv_add_emod ((Q : ℤ) - y₀) q
    dsimp only [q'', k]; linarith
  have hrem_nn : 0 ≤ (Q : ℤ) - q'' := hrem ▸ Int.emod_nonneg _ hq_pos.ne'
  have hrem_lt : (Q : ℤ) - q'' < q := hrem ▸ Int.emod_lt_of_pos _ hq_pos
  have hqZ : q ≤ (Q : ℤ) := Int.ofNat_le.mpr hr_mem.2
  have hq''_pos : 1 ≤ q'' := by omega
  have hq''_le : q'' ≤ Q := by omega
  have hdet : p'' * q - r.num * q'' = 1 := by dsimp only [p'', q'']; linear_combination hxy
  have ⟨hp''_nn, hp''_le⟩ := int_bounds_of_det hq_pos hq''_pos hr_num0 hr_num_lt hdet
  have hneigh_raw : Int.AreFareyNeighbors r.reducedPair (p'', q'') := by
    rw [Int.areFareyNeighbors_iff, reducedPair_fst, reducedPair_snd]; exact hdet
  have hgcd := hneigh_raw.gcd_right_eq_one
  let r'' : ℚ := Int.pairToRat (p'', q'')
  have hr''_pair : r''.reducedPair = (p'', q'') := Rat.reducedPair_pairToRat (by omega) hgcd
  have hunit : Int.IsUnitReducedPair (p'', q'') :=
    Int.isUnitReducedPair_iff.mpr ⟨⟨by omega, hgcd⟩, hp''_nn, hp''_le⟩
  have hr''_den : r''.den = q''.natAbs := by
    have h := congrArg Prod.snd hr''_pair; rw [reducedPair_snd] at h; omega
  have hr''_fin : r'' ∈ fareyFinset Q :=
    mem_fareyFinset.mpr ⟨⟨hunit.pairToRat_nonneg, hunit.pairToRat_le_one⟩, by omega⟩
  have hneigh : Int.AreFareyNeighbors r.reducedPair r''.reducedPair := by
    simpa [hr''_pair] using hneigh_raw
  have hgt : Q < r.den + r''.den := by omega
  exact ⟨r'', isConsecutiveFarey_of_areFareyNeighbors_of_lt
    (fareyHalfOpenFinset_subset_fareyFinset Q hr) hr''_fin hneigh hgt, hneigh, hgt⟩

namespace IsConsecutiveFarey

/-- Any consecutive Farey pair $(r, r')$ of order $Q$ has reduced pairs forming Farey neighbors
$r'.\mathrm{num}\, r.\mathrm{den} - r.\mathrm{num}\, r'.\mathrm{den} = 1$. -/
theorem areFareyNeighbors_reducedPair {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    Int.AreFareyNeighbors r.reducedPair r'.reducedPair := by
  rcases exists_consecutive_partner h.left_mem_fareyHalfOpenFinset with ⟨r'', hr'', hneigh, _⟩
  rwa [h.right_eq_of_isConsecutiveFarey hr'']

/-- Any consecutive Farey pair $(r, r')$ of order $Q$ forms a standard Farey interval. -/
theorem isStandardFareyInterval {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    Int.IsStandardFareyInterval (r.reducedPair, r'.reducedPair) :=
  Int.isStandardFareyInterval_iff.mpr
    ⟨Int.isUnitReducedPair_reducedPair_iff.mpr (mem_fareyFinset.mp h.left_mem).1,
      Int.isUnitReducedPair_reducedPair_iff.mpr (mem_fareyFinset.mp h.right_mem).1,
      h.areFareyNeighbors_reducedPair⟩

/-- Any consecutive Farey pair $(r, r')$ of order $Q$ satisfies
$Q < r.\mathrm{den} + r'.\mathrm{den}$. -/
theorem lt_add_den {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : Q < r.den + r'.den := by
  rcases exists_consecutive_partner h.left_mem_fareyHalfOpenFinset with ⟨r'', hr'', _, hgt⟩
  rwa [h.right_eq_of_isConsecutiveFarey hr'']

/-- Exact Farey gap identity $r' - r = 1 / (r.\mathrm{den} \cdot r'.\mathrm{den})$ for consecutive
Farey neighbors. -/
theorem sub_eq_inv_mul_den {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    r' - r = 1 / ((r.den : ℚ) * (r'.den : ℚ)) := by
  simpa using h.isStandardFareyInterval.pairToRat_sub_pairToRat

/-- Farey gap upper bound $r' - r \le 1 / Q$ for consecutive Farey neighbors of order
$Q \ge 1$. -/
theorem sub_le_inv {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') (hQ : 1 ≤ Q) :
    r' - r ≤ 1 / (Q : ℚ) := by
  rw [h.sub_eq_inv_mul_den]
  have hQ_pos : (0 : ℚ) < (Q : ℚ) := by exact_mod_cast hQ
  have hadd : Q + 1 ≤ r.den + r'.den := h.lt_add_den
  have hmul : (Q : ℚ) ≤ (r.den : ℚ) * (r'.den : ℚ) := by
    exact_mod_cast (by nlinarith [r.pos, r'.pos] : Q ≤ r.den * r'.den)
  exact one_div_le_one_div_of_le hQ_pos hmul

/-- Consecutive elements of `Rat.fareyFinset Q` are unimodular rational Farey neighbors in the
sense of `Rat.AreFareyNeighbors`. -/
theorem areFareyNeighbors {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    AreFareyNeighbors r r' :=
  areFareyNeighbors_iff_int.mpr h.areFareyNeighbors_reducedPair

/-- Canonical reduced pair of `Rat.mediant r r'` for a consecutive Farey pair. -/
lemma reducedPair_mediant {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    (mediant r r').reducedPair = Int.fareyMediant r.reducedPair r'.reducedPair :=
  h.areFareyNeighbors.reducedPair_mediant

/-- Reduced numerator of `Rat.mediant r r'` for a consecutive Farey pair. -/
lemma mediant_num {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    (mediant r r').num = r.num + r'.num :=
  h.areFareyNeighbors.num_mediant

/-- Reduced denominator of `Rat.mediant r r'` for a consecutive Farey pair. -/
lemma mediant_den {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    (mediant r r').den = r.den + r'.den :=
  h.areFareyNeighbors.den_mediant

/-- The Farey mediant of a consecutive Farey pair of order $Q$ has reduced denominator $> Q$. -/
theorem lt_mediant_den {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    Q < (mediant r r').den := by rw [h.mediant_den]; exact h.lt_add_den

/-- Strict left ordering $r < \mathfrak{m}(r, r')$ for a consecutive Farey pair. -/
lemma lt_mediant {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    r < mediant r r' := Rat.lt_mediant h.lt

/-- Strict right ordering $\mathfrak{m}(r, r') < r'$ for a consecutive Farey pair. -/
lemma mediant_lt {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    mediant r r' < r' := Rat.mediant_lt h.lt

/-- Denominator minimality of the mediant on $(r, r')$ for a consecutive Farey pair. -/
theorem mediant_den_le {Q : ℕ} {r r' s : ℚ} (h : IsConsecutiveFarey Q r r')
    (hrs : r < s) (hsr' : s < r') : (mediant r r').den ≤ s.den := by
  rw [h.mediant_den]; exact h.areFareyNeighbors.add_den_le_of_between hrs hsr'

/-! ### Characterization of Consecutive Farey Denominators -/

private lemma det_eq_one {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    r'.num * (r.den : ℤ) - r.num * (r'.den : ℤ) = 1 := by
  simpa [Int.areFareyNeighbors_iff, reducedPair_fst, reducedPair_snd] using
    h.areFareyNeighbors_reducedPair

/-- Consecutive Farey fractions have coprime reduced denominators. -/
theorem coprime_den {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    Nat.Coprime r.den r'.den := by
  have hdet := det_eq_one h
  have hcop : IsCoprime (r.den : ℤ) (r'.den : ℤ) := ⟨r'.num, -r.num, by linarith⟩
  simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hcop

/-- The left element of a consecutive Farey pair has nonnegative reduced numerator. -/
lemma num_nonneg {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : 0 ≤ r.num :=
  Rat.num_nonneg.mpr (mem_fareyHalfOpenFinset.mp h.left_mem_fareyHalfOpenFinset).1.1

/-- The left element of a consecutive Farey pair has reduced numerator $< r.\mathrm{den}$. -/
lemma num_lt_den {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') : r.num < (r.den : ℤ) := by
  simpa using (Rat.lt_iff r 1).mp (mem_fareyHalfOpenFinset.mp h.left_mem_fareyHalfOpenFinset).1.2

/-- Modular inverse relation $r'.\mathrm{den} \cdot r.\mathrm{num} \equiv -1 \pmod{r.\mathrm{den}}$
for consecutive Farey neighbors. -/
theorem den_mul_num_modEq {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') :
    (r'.den : ℤ) * r.num ≡ -1 [ZMOD r.den] := by
  have hdet := det_eq_one h
  rw [Int.modEq_iff_dvd]; exact ⟨-r'.num, by linarith⟩

/-- When the left member of a consecutive Farey pair has denominator $1$, it is $0$ and its
successor is $1 / Q$. -/
theorem of_den_eq_one {Q : ℕ} {r r' : ℚ} (h : IsConsecutiveFarey Q r r') (hr : r.den = 1) :
    r = 0 ∧ r'.den = Q ∧ r' = 1 / (Q : ℚ) := by
  have hnum0 : r.num = 0 := by have := h.num_nonneg; have := h.num_lt_den; omega
  have hr_zero : r = 0 := by rw [← Rat.num_div_den r, hnum0]; simp
  have hr'_den : r'.den = Q := by
    have hle := (mem_fareyFinset.mp h.right_mem).2; have hgt := h.lt_add_den; omega
  have hr'_num : r'.num = 1 := by
    have hdet := det_eq_one h; rw [hnum0, hr] at hdet; norm_num at hdet; exact hdet
  exact ⟨hr_zero, hr'_den, by rw [← Rat.num_div_den r', hr'_num, hr'_den]; simp⟩

end IsConsecutiveFarey

/-- Converse existence and uniqueness: for any $a, b \le Q$ with $\gcd(a, b) = 1$ and $a + b > Q$,
there exists a unique consecutive Farey pair $(r, r')$ of order $Q$ with reduced denominators $a$
and $b$. -/
theorem existsUnique_isConsecutiveFarey_of_coprime {Q a b : ℕ} (ha : a ≤ Q) (hb : b ≤ Q)
    (hcop : Nat.Coprime a b) (hsum : Q < a + b) :
    ∃! p : ℚ × ℚ, IsConsecutiveFarey Q p.1 p.2 ∧ p.1.den = a ∧ p.2.den = b := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have ha_pos : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr ha1
  have hcopZ : IsCoprime (a : ℤ) (b : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hcop)
  have ⟨u₀, v₀, huv⟩ := hcopZ
  let p : ℤ := (-v₀) % (a : ℤ)
  let p' : ℤ := u₀ - (b : ℤ) * ((-v₀) / (a : ℤ))
  have hp_nn : 0 ≤ p := Int.emod_nonneg _ ha_pos.ne'
  have hp_lt : p < (a : ℤ) := Int.emod_lt_of_pos _ ha_pos
  have hdiv := Int.mul_ediv_add_emod (-v₀) (a : ℤ)
  have hdet : p' * (a : ℤ) - p * (b : ℤ) = 1 := by
    dsimp only [p', p]; linear_combination huv - (b : ℤ) * hdiv
  have ⟨hp'_nn, hp'_le⟩ := int_bounds_of_det ha_pos (Int.ofNat_le.mpr hb1) hp_nn hp_lt hdet
  have hneigh_raw : Int.AreFareyNeighbors (p, (a : ℤ)) (p', (b : ℤ)) := by
    rw [Int.areFareyNeighbors_iff]; exact hdet
  have hgcd1 := hneigh_raw.gcd_left_eq_one
  have hgcd2 := hneigh_raw.gcd_right_eq_one
  let r : ℚ := Int.pairToRat (p, (a : ℤ))
  let r' : ℚ := Int.pairToRat (p', (b : ℤ))
  have hr_pair : r.reducedPair = (p, (a : ℤ)) := Rat.reducedPair_pairToRat ha_pos hgcd1
  have hr'_pair : r'.reducedPair = (p', (b : ℤ)) :=
    Rat.reducedPair_pairToRat (Int.natCast_pos.mpr hb1) hgcd2
  have hr_den : r.den = a :=
    Int.ofNat.inj (by simpa [reducedPair_snd] using congrArg Prod.snd hr_pair)
  have hr'_den : r'.den = b :=
    Int.ofNat.inj (by simpa [reducedPair_snd] using congrArg Prod.snd hr'_pair)
  have hunit1 : Int.IsUnitReducedPair (p, (a : ℤ)) :=
    Int.isUnitReducedPair_iff.mpr ⟨⟨ha_pos, hgcd1⟩, hp_nn, hp_lt.le⟩
  have hunit2 : Int.IsUnitReducedPair (p', (b : ℤ)) :=
    Int.isUnitReducedPair_iff.mpr ⟨⟨Int.natCast_pos.mpr hb1, hgcd2⟩, hp'_nn, hp'_le⟩
  have hr_fin : r ∈ fareyFinset Q :=
    mem_fareyFinset.mpr ⟨⟨hunit1.pairToRat_nonneg, hunit1.pairToRat_le_one⟩, hr_den ▸ ha⟩
  have hr'_fin : r' ∈ fareyFinset Q :=
    mem_fareyFinset.mpr ⟨⟨hunit2.pairToRat_nonneg, hunit2.pairToRat_le_one⟩, hr'_den ▸ hb⟩
  have hneigh : Int.AreFareyNeighbors r.reducedPair r'.reducedPair := by
    simpa [hr_pair, hr'_pair] using hneigh_raw
  have hcons := isConsecutiveFarey_of_areFareyNeighbors_of_lt hr_fin hr'_fin hneigh (by omega)
  refine ⟨(r, r'), ⟨hcons, hr_den, hr'_den⟩, ?_⟩
  rintro ⟨r₁, r₁'⟩ ⟨hcons₁, hr₁_den, hr₁'_den⟩
  dsimp only at hcons₁ hr₁_den hr₁'_den
  have hmod1 : (b : ℤ) * r₁.num ≡ -1 [ZMOD (a : ℤ)] := by
    simpa [hr₁_den, hr₁'_den] using hcons₁.den_mul_num_modEq
  have hmod : (b : ℤ) * r.num ≡ -1 [ZMOD (a : ℤ)] := by
    simpa [hr_den, hr'_den] using hcons.den_mul_num_modEq
  have hdvd : (a : ℤ) ∣ (b : ℤ) * (r.num - r₁.num) := by
    simpa [mul_sub] using Int.modEq_iff_dvd.mp (hmod1.trans hmod.symm)
  have hnum_eq : r₁.num = r.num := by
    rcases hcopZ.dvd_of_dvd_mul_left hdvd with ⟨m, hm⟩
    have h1_nn := hcons₁.num_nonneg; have h1_lt : r₁.num < (a : ℤ) := hr₁_den ▸ hcons₁.num_lt_den
    have h0_nn := hcons.num_nonneg; have h0_lt : r.num < (a : ℤ) := hr_den ▸ hcons.num_lt_den
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm; omega
  have hr1_eq : r₁ = r := by
    rw [← Rat.num_div_den r₁, ← Rat.num_div_den r, hnum_eq, hr₁_den, hr_den]
  exact Prod.ext hr1_eq (by
    rw [eq_fareySucc_of_isConsecutiveFarey hcons₁,
      eq_fareySucc_of_isConsecutiveFarey hcons, hr1_eq])

/-- Exact characterization of pairs of consecutive Farey denominators up to order $Q$. -/
theorem exists_isConsecutiveFarey_den_eq_iff {Q a b : ℕ} (ha : a ≤ Q) (hb : b ≤ Q) :
    (∃ r r' : ℚ, IsConsecutiveFarey Q r r' ∧ r.den = a ∧ r'.den = b) ↔
      Nat.Coprime a b ∧ Q < a + b := by
  constructor
  · rintro ⟨r, r', hcons, rfl, rfl⟩; exact ⟨hcons.coprime_den, hcons.lt_add_den⟩
  · rintro ⟨hcop, hsum⟩
    rcases existsUnique_isConsecutiveFarey_of_coprime ha hb hcop hsum with ⟨⟨r, r'⟩, hr, _⟩
    exact ⟨r, r', hr⟩

/-! ### Three-Term Farey Index Recurrence and Telescoping Sums -/

namespace IsConsecutiveFarey

/-- Three-term Farey denominator recurrence: for consecutive pairs $(r_0, r_1)$ and $(r_1, r_2)$
of order $Q$, $\nu_Q(r_1) \cdot r_1.\mathrm{den} = r_0.\mathrm{den} + r_2.\mathrm{den}$. -/
theorem fareyIndex_mul_den_eq_add_den {Q : ℕ} {r₀ r₁ r₂ : ℚ}
    (h01 : IsConsecutiveFarey Q r₀ r₁) (h12 : IsConsecutiveFarey Q r₁ r₂) :
    fareyIndex Q r₁ * r₁.den = r₀.den + r₂.den := by
  have hdet01 := det_eq_one h01
  have hdet12 := det_eq_one h12
  have hcop : IsCoprime (r₁.den : ℤ) r₁.num := by
    simpa [reducedPair_fst, reducedPair_snd] using r₁.isCoprime_reducedPair.symm
  have hdvdZ : (r₁.den : ℤ) ∣ ((r₀.den + r₂.den : ℕ) : ℤ) :=
    hcop.dvd_of_dvd_mul_left ⟨r₀.num + r₂.num, by push_cast; linarith⟩
  let k : ℕ := (r₀.den + r₂.den) / r₁.den
  have hk_mul : k * r₁.den = r₀.den + r₂.den := Nat.div_mul_cancel (Int.ofNat_dvd.mp hdvdZ)
  have hk_le : k * r₁.den ≤ Q + r₀.den := by
    have := (mem_fareyFinset.mp h12.right_mem).2; omega
  have hk_lt : Q + r₀.den < (k + 1) * r₁.den := by
    have := h12.lt_add_den; rw [Nat.add_mul, one_mul]; omega
  have hk_eq : (Q + r₀.den) / r₁.den = k :=
    le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul r₁.pos).mpr hk_lt))
      ((Nat.le_div_iff_mul_le r₁.pos).mpr hk_le)
  rw [fareyIndex_eq_add_div_of_isConsecutiveFarey h01, hk_eq, hk_mul]

/-- Explicit successor denominator formula $r_2.\mathrm{den} = \nu_Q(r_1)\,r_1.\mathrm{den} -
r_0.\mathrm{den}$ for consecutive pairs $(r_0, r_1)$ and $(r_1, r_2)$. -/
theorem den_eq_fareyIndex_mul_den_sub {Q : ℕ} {r₀ r₁ r₂ : ℚ}
    (h01 : IsConsecutiveFarey Q r₀ r₁) (h12 : IsConsecutiveFarey Q r₁ r₂) :
    r₂.den = fareyIndex Q r₁ * r₁.den - r₀.den := by
  have h := h01.fareyIndex_mul_den_eq_add_den h12; omega

/-- Three-term Farey numerator recurrence: for consecutive pairs $(r_0, r_1)$ and $(r_1, r_2)$ of
order $Q$, $\nu_Q(r_1) \cdot r_1.\mathrm{num} = r_0.\mathrm{num} + r_2.\mathrm{num}$. -/
theorem fareyIndex_mul_num_eq_add_num {Q : ℕ} {r₀ r₁ r₂ : ℚ}
    (h01 : IsConsecutiveFarey Q r₀ r₁) (h12 : IsConsecutiveFarey Q r₁ r₂) :
    (fareyIndex Q r₁ : ℤ) * r₁.num = r₀.num + r₂.num := by
  have hdet01 := det_eq_one h01
  have hdet12 := det_eq_one h12
  have hden_rec : (fareyIndex Q r₁ : ℤ) * (r₁.den : ℤ) = (r₀.den : ℤ) + (r₂.den : ℤ) := by
    exact_mod_cast h01.fareyIndex_mul_den_eq_add_den h12
  have hmul :
      ((fareyIndex Q r₁ : ℤ) * r₁.num) * (r₁.den : ℤ) = (r₀.num + r₂.num) * (r₁.den : ℤ) := by
    rw [mul_right_comm, hden_rec]; linarith
  exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr r₁.pos.ne') hmul

/-- Explicit successor numerator formula $r_2.\mathrm{num} = \nu_Q(r_1)\,r_1.\mathrm{num} -
r_0.\mathrm{num}$ for consecutive pairs $(r_0, r_1)$ and $(r_1, r_2)$. -/
theorem num_eq_fareyIndex_mul_num_sub {Q : ℕ} {r₀ r₁ r₂ : ℚ}
    (h01 : IsConsecutiveFarey Q r₀ r₁) (h12 : IsConsecutiveFarey Q r₁ r₂) :
    r₂.num = (fareyIndex Q r₁ : ℤ) * r₁.num - r₀.num := by
  have h := h01.fareyIndex_mul_num_eq_add_num h12; omega

/-- Every interior term $r_1$ in consecutive pairs $(r_0, r_1)$ and $(r_1, r_2)$ of order $Q$
equals the Farey mediant of its outer neighbors $r_0$ and $r_2$. -/
theorem mediant_eq_of_isConsecutiveFarey {Q : ℕ} {r₀ r₁ r₂ : ℚ}
    (h01 : IsConsecutiveFarey Q r₀ r₁) (h12 : IsConsecutiveFarey Q r₁ r₂) :
    mediant r₀ r₂ = r₁ :=
  (h01.areFareyNeighbors.eq_mediant_of_right h12.areFareyNeighbors).symm

end IsConsecutiveFarey

/-- Telescoping sum of reciprocal products of consecutive Farey denominators over an index interval
$[a, b) \subseteq [0, N(Q)]$: $\sum_{i=a}^{b-1} \frac{1}{q_i q_{i+1}} = \gamma_b - \gamma_a$. -/
theorem sum_Ico_inv_mul_fareyElem_den {Q a b : ℕ} (hab : a ≤ b) (hb : b ≤ fareyCard Q) :
    ∑ i ∈ Finset.Ico a b,
      (1 : ℚ) / (((fareyElem Q i).den : ℚ) * ((fareyElem Q (i + 1)).den : ℚ)) =
      fareyElem Q b - fareyElem Q a := by
  have hterm : ∀ i ∈ Finset.Ico a b,
      (1 : ℚ) / (((fareyElem Q i).den : ℚ) * ((fareyElem Q (i + 1)).den : ℚ)) =
        fareyElem Q (i + 1) - fareyElem Q i := fun i hi ↦
    (isConsecutiveFarey_iff_exists_fareyElem.mpr
      ⟨i, lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hb, rfl, rfl⟩).sub_eq_inv_mul_den.symm
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_Ico_sub (fareyElem Q) hab

/-- Full-interval telescoping identity $\sum_{i=0}^{N(Q)-1} \frac{1}{q_i q_{i+1}} = 1$ for every
order $Q \ge 1$. -/
theorem sum_range_inv_mul_fareyElem_den {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ i ∈ Finset.range (fareyCard Q),
      (1 : ℚ) / (((fareyElem Q i).den : ℚ) * ((fareyElem Q (i + 1)).den : ℚ)) = 1 := by
  rw [← Nat.Ico_zero_eq_range, sum_Ico_inv_mul_fareyElem_den (Nat.zero_le _) le_rfl,
    fareyElem_fareyCard hQ, fareyElem_zero, sub_zero]

/-- Subinterval telescoping discrepancy bound: for $Q \ge 1$ and $0 \le \alpha \le \beta \le 1$,
$\left|\sum_{r \in \mathcal{F}_{[0, 1)}(Q; [\alpha, \beta))}
\frac{1}{q(r) q(\sigma_Q(r))} - (\beta - \alpha)\right| \le \frac{1}{Q}$. -/
theorem abs_sum_fareyHalfOpenSlice_inv_mul_den_sub_le {Q : ℕ} (hQ : 1 ≤ Q) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    |∑ r ∈ fareyHalfOpenSlice Q (Set.Ico α β),
        (1 : ℝ) / ((r.den : ℝ) * ((fareySucc Q r).den : ℝ)) - (β - α)| ≤
      1 / (Q : ℝ) := by
  let J : Finset ℕ := (Finset.range (fareyCard Q)).filter fun i ↦
    α ≤ (fareyElem Q i : ℝ) ∧ (fareyElem Q i : ℝ) < β
  have hbij :
      ∑ r ∈ fareyHalfOpenSlice Q (Set.Ico α β),
          (1 : ℝ) / ((r.den : ℝ) * ((fareySucc Q r).den : ℝ)) =
        ∑ i ∈ J, (1 : ℝ) / (((fareyElem Q i).den : ℝ) * ((fareyElem Q (i + 1)).den : ℝ)) := by
    refine (Finset.sum_bij (fun i _ ↦ fareyElem Q i) ?_ ?_ ?_ ?_).symm
    · intro i hi; rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_I⟩
      exact mem_fareyHalfOpenSlice.mpr
        ⟨mem_fareyHalfOpenFinset_iff_exists_fareyElem.mpr ⟨i, Finset.mem_range.mp hi_r, rfl⟩, hi_I⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      exact (strictMonoOn_fareyElem hQ).injOn
        (by simp [(Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1).le])
        (by simp [(Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1).le]) heq
    · intro r hr; rcases mem_fareyHalfOpenSlice.mp hr with ⟨hr_f, hr_I⟩
      rcases mem_fareyHalfOpenFinset_iff_exists_fareyElem.mp hr_f with ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hr_I⟩, rfl⟩
    · intro i hi; rw [fareySucc_fareyElem hQ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)]
  have hadj_le : ∀ (i : ℕ), i < fareyCard Q →
      (fareyElem Q (i + 1) : ℝ) - (fareyElem Q i : ℝ) ≤ 1 / (Q : ℝ) := by
    intro i hi
    have hcons := isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨i, hi, rfl, rfl⟩
    have hle := Rat.cast_le (K := ℝ).mpr (hcons.sub_le_inv hQ)
    push_cast at hle; exact hle
  rw [hbij]
  rcases J.eq_empty_or_nonempty with hJ_empty | hJ_ne
  · rw [hJ_empty, Finset.sum_empty, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hαβ)]
    let K : Finset ℕ := (Finset.Iic (fareyCard Q)).filter fun k ↦ β ≤ (fareyElem Q k : ℝ)
    have hK_ne : K.Nonempty := ⟨fareyCard Q, Finset.mem_filter.mpr
      ⟨Finset.mem_Iic.mpr le_rfl, by rw [fareyElem_fareyCard hQ, Rat.cast_one]; exact hβ⟩⟩
    let k := K.min' hK_ne
    have hk_mem := Finset.mem_filter.mp (K.min'_mem hK_ne)
    have hk_le : k ≤ fareyCard Q := Finset.mem_Iic.mp hk_mem.1
    have hkβ : β ≤ (fareyElem Q k : ℝ) := hk_mem.2
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, fareyElem_zero, Rat.cast_zero] at hkβ
      have hQ_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
      linarith
    · let m := k - 1
      have hm_succ : m + 1 = k := Nat.sub_add_cancel hk_pos
      have hm_lt : m < fareyCard Q := by omega
      have hm_not_K : m ∉ K := fun hmK ↦ by have := K.min'_le m hmK; omega
      have hm_lt_β : (fareyElem Q m : ℝ) < β := by
        by_contra hge
        exact hm_not_K (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hm_lt.le, not_lt.mp hge⟩)
      have hm_not_J : m ∉ J := by rw [hJ_empty]; exact Finset.notMem_empty m
      have hm_lt_α : (fareyElem Q m : ℝ) < α := by
        by_contra hge
        exact hm_not_J (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, not_lt.mp hge, hm_lt_β⟩)
      have hgap := hadj_le m hm_lt
      rw [hm_succ] at hgap
      linarith
  · let i₀ := J.min' hJ_ne
    let m := J.max' hJ_ne
    have hi₀_mem := Finset.mem_filter.mp (J.min'_mem hJ_ne)
    have hm_mem := Finset.mem_filter.mp (J.max'_mem hJ_ne)
    have hi₀_lt : i₀ < fareyCard Q := Finset.mem_range.mp hi₀_mem.1
    have hm_lt : m < fareyCard Q := Finset.mem_range.mp hm_mem.1
    have hi₀_le_m : i₀ ≤ m := J.min'_le m (J.max'_mem hJ_ne)
    have hJ_eq : J = Finset.Ico i₀ (m + 1) := by
      ext i; rw [Finset.mem_Ico]
      refine ⟨fun hi ↦ ⟨J.min'_le i hi, Nat.lt_succ_of_le (J.le_max' i hi)⟩, ?_⟩
      rintro ⟨hi0, him⟩
      have him_le : i ≤ m := Nat.lt_succ_iff.mp him
      have hi_lt : i < fareyCard Q := lt_of_le_of_lt him_le hm_lt
      have hle1 : (fareyElem Q i₀ : ℝ) ≤ (fareyElem Q i : ℝ) := Rat.cast_le.mpr
        ((strictMonoOn_fareyElem hQ).monotoneOn (by simp [hi₀_lt.le]) (by simp [hi_lt.le]) hi0)
      have hle2 : (fareyElem Q i : ℝ) ≤ (fareyElem Q m : ℝ) := Rat.cast_le.mpr
        ((strictMonoOn_fareyElem hQ).monotoneOn (by simp [hi_lt.le]) (by simp [hm_lt.le]) him_le)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hi_lt, le_trans hi₀_mem.2.1 hle1, lt_of_le_of_lt hle2 hm_mem.2.2⟩
    have hsum_eq :
        ∑ i ∈ J, (1 : ℝ) / (((fareyElem Q i).den : ℝ) * ((fareyElem Q (i + 1)).den : ℝ)) =
          (fareyElem Q (m + 1) : ℝ) - (fareyElem Q i₀ : ℝ) := by
      rw [hJ_eq]
      have htel := congrArg (Rat.cast (K := ℝ))
        (sum_Ico_inv_mul_fareyElem_den (Nat.le_succ_of_le hi₀_le_m) hm_lt)
      push_cast at htel; exact htel
    have hleft_err : 0 ≤ (fareyElem Q i₀ : ℝ) - α ∧ (fareyElem Q i₀ : ℝ) - α ≤ 1 / (Q : ℝ) := by
      refine ⟨sub_nonneg.mpr hi₀_mem.2.1, ?_⟩
      rcases Nat.eq_zero_or_pos i₀ with hi0 | hi_pos
      · have h0 : (fareyElem Q i₀ : ℝ) = 0 := by simp [hi0]
        have hQ_nn : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
        rw [h0]; linarith
      · let j := i₀ - 1
        have hj_succ : j + 1 = i₀ := Nat.sub_add_cancel hi_pos
        have hj_lt : j < fareyCard Q := by omega
        have hj_lt_i₀ : (fareyElem Q j : ℝ) < (fareyElem Q i₀ : ℝ) := Rat.cast_lt.mpr
          (strictMonoOn_fareyElem hQ (by simp [hj_lt.le]) (by simp [hi₀_lt.le]) (by omega))
        have hj_not_J : j ∉ J := fun hjJ ↦ by have := J.min'_le j hjJ; omega
        have hj_lt_α : (fareyElem Q j : ℝ) < α := by
          by_contra hge
          exact hj_not_J (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj_lt, not_lt.mp hge, lt_trans hj_lt_i₀ hi₀_mem.2.2⟩)
        have hgap := hadj_le j hj_lt
        rw [hj_succ] at hgap; linarith
    have hright_err :
        0 ≤ (fareyElem Q (m + 1) : ℝ) - β ∧ (fareyElem Q (m + 1) : ℝ) - β ≤ 1 / (Q : ℝ) := by
      have hβ_le : β ≤ (fareyElem Q (m + 1) : ℝ) := by
        rcases eq_or_lt_of_le (Nat.add_one_le_of_lt hm_lt) with hm1 | hm1
        · rw [hm1, fareyElem_fareyCard hQ, Rat.cast_one]; exact hβ
        · have hm1_not_J : m + 1 ∉ J := fun hm1J ↦ by have := J.le_max' (m + 1) hm1J; omega
          have hm_lt_m1 : (fareyElem Q m : ℝ) < (fareyElem Q (m + 1) : ℝ) := Rat.cast_lt.mpr
            (strictMonoOn_fareyElem hQ (by simp [hm_lt.le]) (by simp [hm1.le])
              (Nat.lt_succ_self m))
          by_contra hlt
          exact hm1_not_J (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hm1, le_trans hm_mem.2.1 hm_lt_m1.le, not_le.mp hlt⟩)
      have hgap := hadj_le m hm_lt
      exact ⟨sub_nonneg.mpr hβ_le, by linarith [hm_mem.2.2]⟩
    rw [hsum_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Consecutive-Pair Finset, Reflection Symmetry, and Projection Bijections -/

/-- **Cauchy--Haros Consecutive-Neighbor Characterization**: $r$ and $r'$ are consecutive in
`Rat.fareyFinset Q` if and only if $r, r' \in \mathcal{F}(Q)$, `Rat.AreFareyNeighbors r r'`, and
$Q < r.\mathrm{den} + r'.\mathrm{den}$. -/
theorem isConsecutiveFarey_iff_areFareyNeighbors {Q : ℕ} {r r' : ℚ} :
    IsConsecutiveFarey Q r r' ↔
      r ∈ fareyFinset Q ∧ r' ∈ fareyFinset Q ∧ AreFareyNeighbors r r' ∧ Q < r.den + r'.den := by
  refine ⟨fun h ↦ ⟨h.left_mem, h.right_mem, h.areFareyNeighbors, h.lt_add_den⟩, ?_⟩
  rintro ⟨hr, hr', hneigh, hsum⟩
  exact isConsecutiveFarey_of_areFareyNeighbors_of_lt hr hr' (areFareyNeighbors_iff_int.mp hneigh)
    hsum

/-- Reflection $x \mapsto 1 - x$ reverses orientation and preserves `Rat.IsConsecutiveFarey Q`. -/
theorem isConsecutiveFarey_one_sub_iff {Q : ℕ} {r r' : ℚ} :
    IsConsecutiveFarey Q (1 - r') (1 - r) ↔ IsConsecutiveFarey Q r r' := by
  have hden : ∀ x : ℚ, (1 - x).den = x.den := fun x ↦ by
    have heq : (1 : ℚ) - x = -x + (1 : ℤ) := by push_cast; ring
    rw [heq, Rat.add_intCast_den, Rat.neg_den]
  simp only [isConsecutiveFarey_iff_areFareyNeighbors, one_sub_mem_fareyFinset_iff,
    areFareyNeighbors_one_sub_iff, hden, add_comm r'.den r.den]
  tauto

/-- Uniqueness of the left consecutive Farey predecessor: if `IsConsecutiveFarey Q r₀ r` and
`IsConsecutiveFarey Q r₁ r`, then `r₀ = r₁`. -/
lemma left_eq_of_isConsecutiveFarey {Q : ℕ} {r₀ r₁ r : ℚ}
    (h0 : IsConsecutiveFarey Q r₀ r) (h1 : IsConsecutiveFarey Q r₁ r) : r₀ = r₁ := by
  have heq := IsConsecutiveFarey.right_eq_of_isConsecutiveFarey
    (isConsecutiveFarey_one_sub_iff.mpr h0) (isConsecutiveFarey_one_sub_iff.mpr h1)
  linarith

/-- Adjacent entries `(fareyList Q)[i]` and `(fareyList Q)[i + 1]` of the strictly sorted Farey
list `Rat.fareyList Q` are consecutive in `Rat.fareyFinset Q`. -/
theorem isConsecutiveFarey_fareyList_getElem {Q i : ℕ} (hi : i + 1 < (fareyList Q).length) :
    IsConsecutiveFarey Q (fareyList Q)[i] (fareyList Q)[i + 1] := by
  have hQ : 1 ≤ Q := by
    by_contra h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, fareyList_zero] at hi
    simp at hi
  have hi_card : i < fareyCard Q := by
    rw [length_fareyList_eq_add_one hQ] at hi; omega
  have h0 : (fareyList Q)[i] = fareyElem Q i := by
    have h := getElem?_fareyList_eq_some_fareyElem (Nat.lt_of_succ_lt hi)
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)] at h
    exact Option.some.inj h
  have h1 : (fareyList Q)[i + 1] = fareyElem Q (i + 1) := by
    have h := getElem?_fareyList_eq_some_fareyElem hi
    rw [List.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  rw [h0, h1]
  exact isConsecutiveFarey_iff_exists_fareyElem.mpr ⟨i, hi_card, rfl, rfl⟩

/-- The finite set $\mathcal{P}_Q \subset \mathbb{Q} \times \mathbb{Q}$ of consecutive rational
pairs `(r, r')` in `Rat.fareyFinset Q`. -/
def fareyConsecutivePairs (Q : ℕ) : Finset (ℚ × ℚ) :=
  (fareyFinset Q ×ˢ fareyFinset Q).filter fun p ↦ IsConsecutiveFarey Q p.1 p.2

/-- Explicit `Finset.filter` formula for `Rat.fareyConsecutivePairs`. -/
lemma fareyConsecutivePairs_def (Q : ℕ) :
    fareyConsecutivePairs Q =
      (fareyFinset Q ×ˢ fareyFinset Q).filter fun p ↦ IsConsecutiveFarey Q p.1 p.2 :=
  rfl

/-- Membership in `Rat.fareyConsecutivePairs Q` coincides with `Rat.IsConsecutiveFarey Q`. -/
@[simp, grind =]
theorem mem_fareyConsecutivePairs {Q : ℕ} {p : ℚ × ℚ} :
    p ∈ fareyConsecutivePairs Q ↔ IsConsecutiveFarey Q p.1 p.2 := by
  rw [fareyConsecutivePairs_def, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.left_mem, h.right_mem⟩, h⟩⟩

/-- At order `0`, `Rat.fareyConsecutivePairs 0` is empty. -/
@[simp, grind =]
theorem fareyConsecutivePairs_zero : fareyConsecutivePairs 0 = ∅ := by
  ext p
  simp [isConsecutiveFarey_iff]

/-- At order `1`, `Rat.fareyConsecutivePairs 1 = {(0, 1)}`. -/
theorem fareyConsecutivePairs_one : fareyConsecutivePairs 1 = {(0, 1)} := by
  ext ⟨p, q⟩
  simp only [mem_fareyConsecutivePairs, isConsecutiveFarey_iff, fareyFinset_one,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl | rfl, rfl | rfl, hpq, -⟩ <;> norm_num at hpq; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- First-projection bijection `p ↦ p.1` from `Rat.fareyConsecutivePairs Q` onto
`fareyFinset Q \ {1}`. -/
def fareyConsecutiveFstEquiv (Q : ℕ) :
    fareyConsecutivePairs Q ≃ ↑(fareyFinset Q \ {1}) where
  toFun pq := ⟨pq.val.1, by
    have h := mem_fareyConsecutivePairs.mp pq.property
    have hq1 : pq.val.2 ≤ 1 := (mem_fareyFinset.mp h.right_mem).1.2
    exact Finset.mem_sdiff.mpr ⟨h.left_mem, Finset.notMem_singleton.mpr (h.lt.trans_le hq1).ne⟩⟩
  invFun p :=
    ⟨(p.val, fareySucc Q p.val), mem_fareyConsecutivePairs.mpr (isConsecutiveFarey_fareySucc (by
      rw [← fareyFinset_erase_one, Finset.erase_eq]
      exact p.property))⟩
  left_inv := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have h := mem_fareyConsecutivePairs.mp hpq
    ext
    · rfl
    · exact (eq_fareySucc_of_isConsecutiveFarey h).symm
  right_inv p := by ext; rfl

/-- Coercion of `Rat.fareyConsecutiveFstEquiv Q pq` to `ℚ` equals the first entry `pq.1.1`. -/
@[simp, grind =]
lemma coe_fareyConsecutiveFstEquiv_apply (Q : ℕ) (pq : fareyConsecutivePairs Q) :
    ((fareyConsecutiveFstEquiv Q pq : ↑(fareyFinset Q \ {1})) : ℚ) = pq.val.1 :=
  rfl

/-- Second-projection bijection `p ↦ p.2` from `Rat.fareyConsecutivePairs Q` onto
`fareyFinset Q \ {0}`. -/
def fareyConsecutiveSndEquiv (Q : ℕ) :
    fareyConsecutivePairs Q ≃ ↑(fareyFinset Q \ {0}) where
  toFun pq := ⟨pq.val.2, by
    have h := mem_fareyConsecutivePairs.mp pq.property
    have hp0 : 0 ≤ pq.val.1 := (mem_fareyFinset.mp h.left_mem).1.1
    exact Finset.mem_sdiff.mpr
      ⟨h.right_mem, Finset.notMem_singleton.mpr (hp0.trans_lt h.lt).ne'⟩⟩
  invFun q :=
    ⟨(1 - fareySucc Q (1 - q.val), q.val), mem_fareyConsecutivePairs.mpr (by
      have hq : 1 - q.val ∈ fareyHalfOpenFinset Q := by
        rw [← fareyFinset_erase_one, Finset.erase_eq, Finset.mem_sdiff, Finset.mem_singleton,
          one_sub_mem_fareyFinset_iff]
        have hmem := Finset.mem_sdiff.mp q.property
        exact ⟨hmem.1, fun h1 ↦ Finset.notMem_singleton.mp hmem.2 (by linarith)⟩
      have hcon := isConsecutiveFarey_one_sub_iff.mpr (isConsecutiveFarey_fareySucc hq)
      simpa only [sub_sub_cancel] using hcon)⟩
  left_inv := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have h := mem_fareyConsecutivePairs.mp hpq
    ext
    · have h1 := eq_fareySucc_of_isConsecutiveFarey (isConsecutiveFarey_one_sub_iff.mpr h)
      linarith
    · rfl
  right_inv q := by ext; rfl

/-- Coercion of `Rat.fareyConsecutiveSndEquiv Q pq` to `ℚ` equals the second entry `pq.1.2`. -/
@[simp, grind =]
lemma coe_fareyConsecutiveSndEquiv_apply (Q : ℕ) (pq : fareyConsecutivePairs Q) :
    ((fareyConsecutiveSndEquiv Q pq : ↑(fareyFinset Q \ {0})) : ℚ) = pq.val.2 :=
  rfl

/-- Exact cardinality of `Rat.fareyConsecutivePairs Q`:
`(fareyConsecutivePairs Q).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q`. -/
theorem card_fareyConsecutivePairs (Q : ℕ) :
    (fareyConsecutivePairs Q).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
  have h1 : (fareyFinset Q \ {1}).card = ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
    rw [← Finset.erase_eq, fareyFinset_erase_one, card_fareyHalfOpenFinset]
  rw [← Fintype.card_coe, Fintype.card_congr (fareyConsecutiveFstEquiv Q), Fintype.card_coe, h1]

end Rat
