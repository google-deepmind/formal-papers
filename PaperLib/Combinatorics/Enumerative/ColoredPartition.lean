module

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Colored Partitions, Filtered Least $r$-Gaps, and Minimal Excludant Generating Functions

Canonical carrier `Combinatorics.ColoredPartition α n` of $\alpha$-colored partitions of $n$,
equivalences to `Finset.weightedFinsuppAntidiag` and `Nat.Partition`, monotonicity of
`weightedPartitionCount` when $1 \le \alpha(1)$, filtered least $r$-gaps and minimal excludants
(`Combinatorics.ColoredPartition.leastGap`), exact fiber counting via prefix-multiset bijection,
analytic generating functions over complete normed fields (with $\mathbb{R}$ and $\mathbb{C}$
specializations), polynomial-gap-prefix sharpness counterexample, and concrete witnesses.

## Main declarations
- Carrier and equivalences: `Combinatorics.ColoredPartition`,
  `Combinatorics.ColoredPartition.empty`, `Combinatorics.ColoredPartition.insertPart`,
  `Combinatorics.ColoredPartition.erasePart`,
  `Combinatorics.ColoredPartition.equivWeightedFinsuppAntidiag`,
  `Combinatorics.card_coloredPartition`, `Combinatorics.coloredPartitionConstOneEquiv`,
  `Combinatorics.monotone_weightedPartitionCount_of_one_le`.
- Filtered least $r$-gaps: `Combinatorics.ColoredPartition.exists_gap_part`,
  `Combinatorics.ColoredPartition.leastGapSize`, `Combinatorics.ColoredPartition.leastGapColor`,
  `Combinatorics.ColoredPartition.leastGap`, `Combinatorics.ColoredPartition.leastGap_eq_iff`,
  `Combinatorics.ColoredPartition.leastGapSize_eq_iff`.
- Fiber counting: `Combinatorics.gapPrefixWeight`, `Combinatorics.shiftedWeightedPartitionCount`,
  `Combinatorics.card_filter_leastGapSize_eq`, `Combinatorics.natCast_card_filter_leastGapSize_eq`,
  `Combinatorics.sumLeastGapWeight`, `Combinatorics.sumLeastGapWeight_eq_sum_filter`,
  `Combinatorics.natCast_sumLeastGapWeight_eq_sum`,
  `Combinatorics.natCast_sumLeastGapWeight_eq_tsum`.
- Analytic generating functions & sharpness:
  `Combinatorics.summable_sumLeastGapWeight_mul_pow_of_summable`,
  `Combinatorics.tsum_sumLeastGapWeight_mul_pow_eq_of_summable`,
  `Combinatorics.summable_sumLeastGapWeight_mul_pow`,
  `Combinatorics.tsum_sumLeastGapWeight_mul_pow_eq`,
  `Combinatorics.tsum_real_sumLeastGapWeight_mul_pow_eq`,
  `Combinatorics.tsum_complex_sumLeastGapWeight_mul_pow_eq`,
  `Combinatorics.hasPolyGapPrefix_of_true`, `Combinatorics.hasPolyGapPrefix_odd`,
  `Combinatorics.hasPolyGapPrefix_even`, `Combinatorics.not_summable_sumLeastGapWeight_tower_half`,
  `Combinatorics.exists_distinct_leastGap_witness`.

## References

* Hartosh Singh Bal, Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*,
  arXiv:2102.03486 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace Combinatorics

/-! ### Canonical colored partition carrier -/

/-- A colored integer partition of `n` with color multiplicity sequence `α : ℕ → ℕ`, represented
as a finite multiset of `(size, color)` pairs `(m, c)` with `0 < m`, `c < α m`, and part sizes
summing to `n`. -/
@[ext]
structure ColoredPartition (α : ℕ → ℕ) (n : ℕ) where
  /-- Multiset of colored parts `(size, color)`. -/
  parts : Multiset (ℕ × ℕ)
  /-- Every part size is strictly positive. -/
  parts_pos : ∀ {p}, p ∈ parts → 0 < p.1
  /-- Every part color is strictly less than the color multiplicity `α p.1`. -/
  parts_color : ∀ {p}, p ∈ parts → p.2 < α p.1
  /-- Sum of all part sizes equals `n`. -/
  parts_sum : (parts.map Prod.fst).sum = n
deriving DecidableEq

namespace ColoredPartition

/-- Every part size appearing in a colored partition of `n` is at most `n`. -/
theorem le_of_mem_parts {α : ℕ → ℕ} {n : ℕ} {Λ : ColoredPartition α n} {p : ℕ × ℕ}
    (h : p ∈ Λ.parts) : p.1 ≤ n := by
  simpa only [Λ.parts_sum] using Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst h)

/-- The unique empty colored partition of `0`. -/
def empty (α : ℕ → ℕ) : ColoredPartition α 0 where
  parts := 0
  parts_pos := by simp
  parts_color := by simp
  parts_sum := by simp

@[simp] theorem empty_parts (α : ℕ → ℕ) : (empty α).parts = 0 := rfl

/-- Every colored partition of `0` has empty multiset of parts. -/
theorem eq_empty {α : ℕ → ℕ} (Λ : ColoredPartition α 0) : Λ = empty α := by
  ext1; rw [empty_parts, Multiset.eq_zero_iff_forall_notMem]
  intro p hp; have := Λ.parts_pos hp; have := Λ.le_of_mem_parts hp; omega

/-- Unique instance for colored partitions of `0`. -/
instance instUniqueColoredPartitionZero (α : ℕ → ℕ) : Unique (ColoredPartition α 0) where
  default := empty α; uniq := eq_empty

/-- Cast a colored partition along an equality of target sums. -/
def cast {α : ℕ → ℕ} {n₁ n₂ : ℕ} (h : n₁ = n₂) (Λ : ColoredPartition α n₁) :
    ColoredPartition α n₂ := ⟨Λ.parts, Λ.parts_pos, Λ.parts_color, h ▸ Λ.parts_sum⟩

@[simp] theorem cast_parts {α : ℕ → ℕ} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (Λ : ColoredPartition α n₁) : (Λ.cast h).parts = Λ.parts := rfl

@[simp] theorem cast_rfl {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) :
    Λ.cast rfl = Λ := by ext1; rfl

/-- Insert a single valid colored part `(m, c)` into `Λ : ColoredPartition α n`. -/
def insertPart {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (m c : ℕ)
    (hm : 0 < m) (hc : c < α m) : ColoredPartition α (n + m) where
  parts := (m, c) ::ₘ Λ.parts
  parts_pos hp := (Multiset.mem_cons.mp hp).elim (fun h ↦ h ▸ hm) Λ.parts_pos
  parts_color hp := (Multiset.mem_cons.mp hp).elim (fun h ↦ h ▸ hc) Λ.parts_color
  parts_sum := by simp [Λ.parts_sum, add_comm]

@[simp] theorem insertPart_parts {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    (m c : ℕ) (hm : 0 < m) (hc : c < α m) :
    (Λ.insertPart m c hm hc).parts = (m, c) ::ₘ Λ.parts := rfl

/-- Erase one occurrence of `(m, c)` from `Λ : ColoredPartition α n` when `(m, c) ∈ Λ.parts`. -/
def erasePart {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n) (m c : ℕ)
    (hmem : (m, c) ∈ Λ.parts) : ColoredPartition α (n - m) where
  parts := Λ.parts.erase (m, c)
  parts_pos hp := Λ.parts_pos (Multiset.mem_of_mem_erase hp)
  parts_color hp := Λ.parts_color (Multiset.mem_of_mem_erase hp)
  parts_sum := by
    have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
      (Multiset.cons_erase hmem)
    simp only [Multiset.map_cons, Multiset.sum_cons, Λ.parts_sum] at hsum; omega

@[simp] theorem erasePart_parts {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    (m c : ℕ) (hmem : (m, c) ∈ Λ.parts) :
    (Λ.erasePart m c hmem).parts = Λ.parts.erase (m, c) := rfl

/-- Erasing `(m, c)` after inserting `(m, c)` recovers the original partition. -/
theorem erasePart_insertPart {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    (m c : ℕ) (hm : 0 < m) (hc : c < α m) :
    ((Λ.insertPart m c hm hc).erasePart m c (by simp)).cast (Nat.add_sub_cancel n m) = Λ := by
  ext1; simp [Multiset.erase_cons_head]

/-- Inserting `(m, c)` after erasing `(m, c)` recovers the original partition. -/
theorem insertPart_erasePart {α : ℕ → ℕ} {n : ℕ} (Λ : ColoredPartition α n)
    {m c : ℕ} (hmem : (m, c) ∈ Λ.parts) :
    ((Λ.erasePart m c hmem).insertPart m c (Λ.parts_pos hmem) (Λ.parts_color hmem)).cast
      (Nat.sub_add_cancel (Λ.le_of_mem_parts hmem)) = Λ := by
  ext1; simp [Multiset.cons_erase hmem]

private lemma sum_map_fst_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

private lemma sigma_pair_inj {α : ℕ → ℕ} {n : ℕ} :
    Function.Injective (fun p : (k : Fin n) × Fin (α (k.val + 1)) ↦ (p.1.val + 1, p.2.val)) := by
  intro p₁ p₂ hp; obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  have hk : p₁.1 = p₂.1 := Fin.ext (by omega)
  cases p₁; cases p₂; simp only at hk; subst hk; exact congrArg (Sigma.mk _) (Fin.ext h2)

/-- Canonical equivalence between `ColoredPartition α n` and the weighted finsupp antidiagonal
defining `weightedPartitionCount α n`. -/
noncomputable def equivWeightedFinsuppAntidiag (α : ℕ → ℕ) (n : ℕ) :
    ColoredPartition α n ≃
      Finset.univ.weightedFinsuppAntidiag
        (fun p : (k : Fin n) × Fin (α (k.val + 1)) ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩) n where
  toFun Λ :=
    ⟨Finsupp.equivFunOnFinite.symm fun p ↦ Λ.parts.count (p.1.val + 1, p.2.val),
      Finset.mem_weightedFinsuppAntidiag.mpr ⟨Finset.subset_univ _, by
        let ι := (k : Fin n) × Fin (α (k.val + 1))
        calc ∑ p : ι, (p.1.val + 1) *
              (Finsupp.equivFunOnFinite.symm fun p ↦ Λ.parts.count (p.1.val + 1, p.2.val)) p
            = ∑ p : ι, Λ.parts.count (p.1.val + 1, p.2.val) * (p.1.val + 1) :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
          _ = ∑ q ∈ Finset.univ.image (fun p : ι ↦ (p.1.val + 1, p.2.val)),
                Λ.parts.count q * q.1 := by rw [Finset.sum_image (fun _ _ _ _ h ↦ sigma_pair_inj h)]
          _ = ∑ q ∈ Λ.parts.toFinset, Λ.parts.count q * q.1 := by
              refine (Finset.sum_subset (fun q hq ↦ ?_) (fun q _ hq ↦ ?_)).symm
              · rw [Multiset.mem_toFinset] at hq
                have h1 := Λ.parts_pos hq; have hn := Λ.le_of_mem_parts hq
                exact Finset.mem_image.mpr ⟨⟨⟨q.1 - 1, by omega⟩,
                  ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.parts_color hq⟩⟩,
                  Finset.mem_univ _, Prod.ext (Nat.sub_add_cancel h1) rfl⟩
              · rw [Multiset.mem_toFinset] at hq; rw [Multiset.count_eq_zero.mpr hq, zero_mul]
          _ = (Λ.parts.map Prod.fst).sum := by
              simp_rw [← smul_eq_mul]; exact (Finset.sum_multiset_map_count Λ.parts Prod.fst).symm
          _ = n := Λ.parts_sum⟩⟩
  invFun l :=
    { parts := ∑ p : (k : Fin n) × Fin (α (k.val + 1)),
        Multiset.replicate (l.val p) (p.1.val + 1, p.2.val)
      parts_pos hp := by
        rw [Multiset.mem_sum] at hp; obtain ⟨_, _, hp⟩ := hp
        rw [(Multiset.mem_replicate.mp hp).2]; exact Nat.succ_pos _
      parts_color hp := by
        rw [Multiset.mem_sum] at hp; obtain ⟨p, _, hp⟩ := hp
        rw [(Multiset.mem_replicate.mp hp).2]; exact p.2.isLt
      parts_sum := by
        rw [sum_map_fst_finset_sum]
        simpa [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm] using
          (Finset.mem_weightedFinsuppAntidiag.mp l.property).2 }
  left_inv Λ := by
    ext1; rw [Multiset.ext]; intro q
    change (∑ p : (k : Fin n) × Fin (α (k.val + 1)),
      Multiset.replicate (Λ.parts.count (p.1.val + 1, p.2.val)) (p.1.val + 1, p.2.val)).count q =
      Λ.parts.count q
    rw [Multiset.count_sum']
    by_cases hq : q ∈ Λ.parts
    · have h1 := Λ.parts_pos hq; have hn := Λ.le_of_mem_parts hq
      let p₀ : (k : Fin n) × Fin (α (k.val + 1)) :=
        ⟨⟨q.1 - 1, by omega⟩, ⟨q.2, by simpa [Nat.sub_add_cancel h1] using Λ.parts_color hq⟩⟩
      have hp₀ : (p₀.1.val + 1, p₀.2.val) = q := Prod.ext (Nat.sub_add_cancel h1) rfl
      rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by
        simp [Multiset.count_replicate,
          show (p.1.val + 1, p.2.val) ≠ q from fun h ↦ hp (sigma_pair_inj (h.trans hp₀.symm))])
        (fun h ↦ absurd (Finset.mem_univ p₀) h)]; simp [hp₀]
    · rw [Multiset.count_eq_zero.mpr hq]
      refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Multiset.count_replicate]
      split_ifs with heq
      · subst heq; simp [Multiset.count_eq_zero.mpr hq]
      · rfl
  right_inv l := by
    ext p₀
    change (∑ p : (k : Fin n) × Fin (α (k.val + 1)),
      Multiset.replicate (l.val p) (p.1.val + 1, p.2.val)).count (p₀.1.val + 1, p₀.2.val) = l.val p₀
    rw [Multiset.count_sum', Finset.sum_eq_single p₀ (fun p _ hp ↦ by
      simp [Multiset.count_replicate,
        show (p.1.val + 1, p.2.val) ≠ (p₀.1.val + 1, p₀.2.val) from fun h ↦ hp (sigma_pair_inj h)])
      (fun h ↦ absurd (Finset.mem_univ p₀) h)]; simp

/-- `Fintype` instance on `ColoredPartition α n` transported along
`equivWeightedFinsuppAntidiag`. -/
noncomputable instance instFintypeColoredPartition (α : ℕ → ℕ) (n : ℕ) :
    Fintype (ColoredPartition α n) :=
  Fintype.ofEquiv _ (equivWeightedFinsuppAntidiag α n).symm

end ColoredPartition

/-- The cardinality of `ColoredPartition α n` equals `weightedPartitionCount α n`. -/
@[simp] theorem card_coloredPartition (α : ℕ → ℕ) (n : ℕ) :
    Fintype.card (ColoredPartition α n) = weightedPartitionCount α n := by
  rw [Fintype.card_congr (ColoredPartition.equivWeightedFinsuppAntidiag α n),
    Fintype.card_coe, weightedPartitionCount_def]

/-- Canonical equivalence between `1`-colored partitions `ColoredPartition (fun _ ↦ 1) n` and
ordinary integer partitions `Nat.Partition n`. -/
def coloredPartitionConstOneEquiv (n : ℕ) :
    ColoredPartition (fun _ ↦ 1) n ≃ Nat.Partition n where
  toFun Λ :=
    { parts := Λ.parts.map Prod.fst
      parts_pos hm := by obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hm; exact Λ.parts_pos hp
      parts_sum := Λ.parts_sum }
  invFun p :=
    { parts := p.parts.map (·, 0)
      parts_pos hm := by obtain ⟨_, hk, rfl⟩ := Multiset.mem_map.mp hm; exact p.parts_pos hk
      parts_color hp := by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact zero_lt_one
      parts_sum := by simp [p.parts_sum] }
  left_inv Λ := by
    ext1; change (Λ.parts.map Prod.fst).map (·, 0) = Λ.parts; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (Nat.lt_one_iff.mp (Λ.parts_color hp)).symm
  right_inv p := by
    ext1; change (p.parts.map (·, 0)).map Prod.fst = p.parts; rw [Multiset.map_map]; simp

@[simp] theorem coloredPartitionConstOneEquiv_apply_parts (n : ℕ)
    (Λ : ColoredPartition (fun _ ↦ 1) n) :
    (coloredPartitionConstOneEquiv n Λ).parts = Λ.parts.map Prod.fst := rfl

@[simp] theorem coloredPartitionConstOneEquiv_symm_apply_parts (n : ℕ) (p : Nat.Partition n) :
    ((coloredPartitionConstOneEquiv n).symm p).parts = p.parts.map (·, 0) := rfl

/-- When `1 ≤ α 1`, `weightedPartitionCount α` is monotone in `n`. -/
theorem monotone_weightedPartitionCount_of_one_le {α : ℕ → ℕ} (h1 : 1 ≤ α 1) :
    Monotone (weightedPartitionCount α) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← card_coloredPartition α n, ← card_coloredPartition α (n + 1)]
  refine Fintype.card_le_of_injective
    (fun Λ : ColoredPartition α n ↦ Λ.insertPart 1 0 zero_lt_one h1) fun Λ₁ Λ₂ h ↦ ?_
  have hp := congrArg ColoredPartition.parts h
  simp only [ColoredPartition.insertPart_parts, Multiset.cons_inj_right] at hp
  exact ColoredPartition.ext hp

/-! ### Filtered least $r$-gap and minimal excludant -/

namespace ColoredPartition

section LeastGap

variable (α : ℕ → ℕ) (P : ℕ → Prop)
  (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r)
include α P hinf r hr

/-- Existence of a part size `m > 0` satisfying `P m` and a color `c < α m` occurring fewer than
`r` times in `Λ`, whenever `{m | 0 < m ∧ P m ∧ 0 < α m}` is infinite and `0 < r`. -/
theorem exists_gap_part {n : ℕ} (Λ : ColoredPartition α n) :
    ∃ m, 0 < m ∧ P m ∧ ∃ c < α m, Λ.parts.count (m, c) < r := by
  obtain ⟨m, hm, hm_not⟩ := (hinf.sdiff (Set.finite_Iic n)).nonempty
  have hm_gt : n < m := lt_of_not_ge fun hle ↦ hm_not (Set.mem_Iic.mpr hle)
  refine ⟨m, hm.1, hm.2.1, 0, hm.2.2, ?_⟩
  rwa [Multiset.count_eq_zero.mpr fun hmem ↦ by have := Λ.le_of_mem_parts hmem; omega]

/-- The **filtered least $r$-gap part size** of `Λ`: the smallest `m > 0` satisfying `P m` for
which some color `c < α m` appears strictly fewer than `r` times in `Λ`. -/
noncomputable def leastGapSize {n : ℕ} (Λ : ColoredPartition α n) : ℕ :=
  @Nat.find (fun m ↦ 0 < m ∧ P m ∧ ∃ c < α m, Λ.parts.count (m, c) < r)
    (Classical.decPred _) (exists_gap_part α P hinf r hr Λ)

/-- Specification of `leastGapSize`: `0 < m`, `P m`, and some `c < α m` has count `< r`. -/
theorem leastGapSize_spec {n : ℕ} (Λ : ColoredPartition α n) :
    0 < leastGapSize α P hinf r hr Λ ∧ P (leastGapSize α P hinf r hr Λ) ∧
      ∃ c < α (leastGapSize α P hinf r hr Λ),
        Λ.parts.count (leastGapSize α P hinf r hr Λ, c) < r :=
  @Nat.find_spec _ (Classical.decPred _) (exists_gap_part α P hinf r hr Λ)

private lemma leastGapSize_min {n : ℕ} (Λ : ColoredPartition α n)
    {j : ℕ} (hj : j < leastGapSize α P hinf r hr Λ) :
    ¬ (0 < j ∧ P j ∧ ∃ c < α j, Λ.parts.count (j, c) < r) :=
  @Nat.find_min _ (Classical.decPred _) (exists_gap_part α P hinf r hr Λ) j hj

/-- The **filtered least $r$-gap color** of `Λ`: the smallest color `c < α m` occurring strictly
fewer than `r` times at `m = leastGapSize α P hinf r hr Λ`. -/
noncomputable def leastGapColor {n : ℕ} (Λ : ColoredPartition α n) : ℕ :=
  Nat.find (leastGapSize_spec α P hinf r hr Λ).2.2

/-- The **filtered least $r$-gap pair** `(leastGapSize, leastGapColor)` of `Λ`. -/
noncomputable def leastGap {n : ℕ} (Λ : ColoredPartition α n) : ℕ × ℕ :=
  (leastGapSize α P hinf r hr Λ, leastGapColor α P hinf r hr Λ)

/-- Definitional unfolding of `ColoredPartition.leastGap`. -/
theorem leastGap_def {n : ℕ} (Λ : ColoredPartition α n) :
    leastGap α P hinf r hr Λ =
      (leastGapSize α P hinf r hr Λ, leastGapColor α P hinf r hr Λ) := rfl

@[simp] theorem leastGap_fst {n : ℕ} (Λ : ColoredPartition α n) :
    (leastGap α P hinf r hr Λ).1 = leastGapSize α P hinf r hr Λ := rfl

@[simp] theorem leastGap_snd {n : ℕ} (Λ : ColoredPartition α n) :
    (leastGap α P hinf r hr Λ).2 = leastGapColor α P hinf r hr Λ := rfl

/-- The first coordinate of `leastGap` is strictly positive. -/
theorem leastGap_pos {n : ℕ} (Λ : ColoredPartition α n) : 0 < (leastGap α P hinf r hr Λ).1 :=
  (leastGapSize_spec α P hinf r hr Λ).1

/-- The first coordinate of `leastGap` satisfies the filter predicate `P`. -/
theorem leastGap_pred {n : ℕ} (Λ : ColoredPartition α n) : P (leastGap α P hinf r hr Λ).1 :=
  (leastGapSize_spec α P hinf r hr Λ).2.1

/-- The color coordinate of `leastGap` is strictly less than `α (leastGap ...).1`. -/
theorem leastGap_color_lt {n : ℕ} (Λ : ColoredPartition α n) :
    (leastGap α P hinf r hr Λ).2 < α (leastGap α P hinf r hr Λ).1 :=
  (Nat.find_spec (leastGapSize_spec α P hinf r hr Λ).2.2).1

/-- The part `(leastGap ...)` occurs strictly fewer than `r` times in `Λ`. -/
theorem leastGap_count_lt {n : ℕ} (Λ : ColoredPartition α n) :
    Λ.parts.count (leastGap α P hinf r hr Λ) < r :=
  (Nat.find_spec (leastGapSize_spec α P hinf r hr Λ).2.2).2

/-- Minimality of `leastGap`: every valid colored part `(j, c)` lexicographically preceding
`leastGap` occurs at least `r` times in `Λ`. -/
theorem leastGap_minimal {n : ℕ} (Λ : ColoredPartition α n) {j c : ℕ} (hj : 0 < j)
    (hPj : P j) (hc : c < α j)
    (hlt : j < (leastGap α P hinf r hr Λ).1 ∨
      (j = (leastGap α P hinf r hr Λ).1 ∧ c < (leastGap α P hinf r hr Λ).2)) :
    r ≤ Λ.parts.count (j, c) := by
  rcases hlt with hj_lt | ⟨rfl, hc_lt⟩
  · by_contra! hcnt; exact leastGapSize_min α P hinf r hr Λ hj_lt ⟨hj, hPj, c, hc, hcnt⟩
  · by_contra! hcnt
    exact (Nat.find_min (leastGapSize_spec α P hinf r hr Λ).2.2 hc_lt) ⟨hc, hcnt⟩

/-- Characterization of `leastGapSize α P hinf r hr Λ = m`. -/
theorem leastGapSize_eq_iff {n : ℕ} (Λ : ColoredPartition α n) (m : ℕ) :
    leastGapSize α P hinf r hr Λ = m ↔
      0 < m ∧ P m ∧ (∃ c < α m, Λ.parts.count (m, c) < r) ∧
        (∀ j, 0 < j → j < m → P j → ∀ c < α j, r ≤ Λ.parts.count (j, c)) := by
  constructor
  · rintro rfl
    exact ⟨leastGap_pos α P hinf r hr Λ, leastGap_pred α P hinf r hr Λ,
      ⟨_, leastGap_color_lt α P hinf r hr Λ, leastGap_count_lt α P hinf r hr Λ⟩,
      fun j hj hjm hPj c hc ↦ leastGap_minimal α P hinf r hr Λ hj hPj hc (Or.inl hjm)⟩
  · rintro ⟨hm0, hmP, ⟨c, hcm, hcnt⟩, hmin⟩; apply le_antisymm
    · by_contra! hlt; exact absurd ⟨hm0, hmP, c, hcm, hcnt⟩ (leastGapSize_min α P hinf r hr Λ hlt)
    · by_contra! hlt; have hspec := leastGapSize_spec α P hinf r hr Λ
      obtain ⟨c', hc', hcnt'⟩ := hspec.2.2
      exact absurd (hmin _ hspec.1 hlt hspec.2.1 c' hc') (not_le_of_gt hcnt')

/-- Characterization of `leastGap α P hinf r hr Λ = (m, c)`. -/
theorem leastGap_eq_iff {n : ℕ} (Λ : ColoredPartition α n) (m c : ℕ) :
    leastGap α P hinf r hr Λ = (m, c) ↔
      0 < m ∧ P m ∧ c < α m ∧ Λ.parts.count (m, c) < r ∧
        (∀ j, 0 < j → j < m → P j → ∀ d < α j, r ≤ Λ.parts.count (j, d)) ∧
        (∀ d < c, r ≤ Λ.parts.count (m, d)) := by
  constructor
  · intro h
    have hm : leastGapSize α P hinf r hr Λ = m := congrArg Prod.fst h
    have hc : leastGapColor α P hinf r hr Λ = c := congrArg Prod.snd h
    have hm_iff := (leastGapSize_eq_iff α P hinf r hr Λ m).mp hm
    refine ⟨hm_iff.1, hm_iff.2.1, ?_, ?_, hm_iff.2.2.2, fun d hd ↦ ?_⟩
    · simpa [hc, hm] using leastGap_color_lt α P hinf r hr Λ
    · simpa [leastGap_def, hm, hc] using leastGap_count_lt α P hinf r hr Λ
    · exact leastGap_minimal α P hinf r hr Λ hm_iff.1 hm_iff.2.1
        (hd.trans (by simpa [hc, hm] using leastGap_color_lt α P hinf r hr Λ))
        (Or.inr ⟨hm.symm, by simpa [hc] using hd⟩)
  · rintro ⟨hm0, hmP, hc, hcnt, hmin_j, hmin_c⟩
    have hm : leastGapSize α P hinf r hr Λ = m :=
      (leastGapSize_eq_iff α P hinf r hr Λ m).mpr ⟨hm0, hmP, ⟨c, hc, hcnt⟩, hmin_j⟩
    refine Prod.ext hm (le_antisymm ?_ ?_)
    · by_contra! hlt
      have := leastGap_minimal α P hinf r hr Λ hm0 hmP hc (Or.inr ⟨hm.symm, hlt⟩); omega
    · by_contra! hlt; have hcnt' := hmin_c _ hlt
      have hspec := leastGap_count_lt α P hinf r hr Λ
      rw [leastGap_def, hm] at hspec; rw [leastGap_snd] at hcnt'; omega

end LeastGap

end ColoredPartition

/-! ### Gap prefix weights, shifted counts, and exact fiber counting -/

/-- Total weight of `r` copies of every colored part `(j, c)` with `1 ≤ j < m`, `P j`, and
`c < α j`. -/
noncomputable def gapPrefixWeight (α : ℕ → ℕ) (P : ℕ → Prop) (r m : ℕ) : ℕ := by
  classical exact r * ∑ j ∈ Finset.Ico 1 m, if P j then j * α j else 0

/-- Definitional unfolding of `Combinatorics.gapPrefixWeight`. -/
theorem gapPrefixWeight_def (α : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (r m : ℕ) :
    gapPrefixWeight α P r m = r * ∑ j ∈ Finset.Ico 1 m, if P j then j * α j else 0 := by
  classical refine congrArg (r * ·) (Finset.sum_congr rfl fun _ _ ↦ ?_); split_ifs <;> rfl

@[simp] theorem gapPrefixWeight_zero (α : ℕ → ℕ) (P : ℕ → Prop) (r : ℕ) :
    gapPrefixWeight α P r 0 = 0 := by classical simp [gapPrefixWeight]

@[simp] theorem gapPrefixWeight_one (α : ℕ → ℕ) (P : ℕ → Prop) (r : ℕ) :
    gapPrefixWeight α P r 1 = 0 := by classical simp [gapPrefixWeight]

/-- Stepping formula for `gapPrefixWeight` when `1 ≤ m` and `P m` holds. -/
theorem gapPrefixWeight_succ_of_pos (α : ℕ → ℕ) (P : ℕ → Prop) (r : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (hPm : P m) :
    gapPrefixWeight α P r (m + 1) = gapPrefixWeight α P r m + r * α m * m := by
  classical
  change (r * ∑ j ∈ Finset.Ico 1 (m + 1), if P j then j * α j else 0) =
    (r * ∑ j ∈ Finset.Ico 1 m, if P j then j * α j else 0) + r * α m * m
  rw [Finset.sum_Ico_succ_top hm, ite_eq_left hPm]; ring

/-- Stepping formula for `gapPrefixWeight` when `¬ P m`. -/
theorem gapPrefixWeight_succ_of_neg (α : ℕ → ℕ) (P : ℕ → Prop) (r m : ℕ) (hPm : ¬ P m) :
    gapPrefixWeight α P r (m + 1) = gapPrefixWeight α P r m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gapPrefixWeight]
  · change (r * ∑ j ∈ Finset.Ico 1 (m + 1), if P j then j * α j else 0) =
      r * ∑ j ∈ Finset.Ico 1 m, if P j then j * α j else 0
    rw [Finset.sum_Ico_succ_top hm, ite_eq_right hPm, add_zero]

/-- Stepping formula for `gapPrefixWeight` when `1 ≤ m`. -/
theorem gapPrefixWeight_succ (α : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] (r : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    gapPrefixWeight α P r (m + 1) =
      gapPrefixWeight α P r m + if P m then r * α m * m else 0 := by
  by_cases hPm : P m
  · rw [ite_eq_left hPm, gapPrefixWeight_succ_of_pos α P r hm hPm]
  · rw [ite_eq_right hPm, add_zero, gapPrefixWeight_succ_of_neg α P r m hPm]

/-- `gapPrefixWeight α P r` is monotone in `m`. -/
theorem gapPrefixWeight_mono (α : ℕ → ℕ) (P : ℕ → Prop) (r : ℕ) :
    Monotone (gapPrefixWeight α P r) := by
  classical intro _ _ hm
  exact Nat.mul_le_mul_left r (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hm))

/-- `gapPrefixWeight` tends to `atTop` whenever `0 < r` and `{m | 0 < m ∧ P m ∧ 0 < α m}` is
infinite. -/
theorem tendsto_gapPrefixWeight_atTop (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r) :
    Tendsto (gapPrefixWeight α P r) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro N
  obtain ⟨m, hm, hm_not⟩ := (hinf.sdiff (Set.finite_Iic N)).nonempty
  have hm_gt : N < m := lt_of_not_ge fun hle ↦ hm_not (Set.mem_Iic.mpr hle)
  refine ⟨m + 1, fun k hk ↦ ?_⟩
  have h1 : N < r * α m * m := hm_gt.trans_le <| by
    simpa [one_mul] using Nat.mul_le_mul_right m (Nat.mul_pos hr hm.2.2)
  have h2 : r * α m * m ≤ gapPrefixWeight α P r (m + 1) := by
    rw [gapPrefixWeight_succ_of_pos α P r hm.1 hm.2.1]; exact Nat.le_add_left _ _
  exact (h1.le.trans h2).trans (gapPrefixWeight_mono α P r hk)

/-- Guarded shifted colored partition count: equals `weightedPartitionCount α (n - shift)` when
`shift ≤ n`, and `0` when `n < shift`. -/
noncomputable def shiftedWeightedPartitionCount (α : ℕ → ℕ) (n shift : ℕ) : ℕ :=
  if shift ≤ n then weightedPartitionCount α (n - shift) else 0

/-- Definitional unfolding of `Combinatorics.shiftedWeightedPartitionCount`. -/
theorem shiftedWeightedPartitionCount_def (α : ℕ → ℕ) (n shift : ℕ) :
    shiftedWeightedPartitionCount α n shift =
      if shift ≤ n then weightedPartitionCount α (n - shift) else 0 := rfl

@[simp] theorem shiftedWeightedPartitionCount_zero (α : ℕ → ℕ) (n : ℕ) :
    shiftedWeightedPartitionCount α n 0 = weightedPartitionCount α n := by
  simp [shiftedWeightedPartitionCount]

/-- Evaluation of `Combinatorics.shiftedWeightedPartitionCount` when `shift ≤ n`. -/
theorem shiftedWeightedPartitionCount_of_le {α : ℕ → ℕ} {n shift : ℕ} (h : shift ≤ n) :
    shiftedWeightedPartitionCount α n shift = weightedPartitionCount α (n - shift) :=
  ite_eq_left h

/-- Evaluation of `Combinatorics.shiftedWeightedPartitionCount` when `n < shift`. -/
theorem shiftedWeightedPartitionCount_of_lt {α : ℕ → ℕ} {n shift : ℕ} (h : n < shift) :
    shiftedWeightedPartitionCount α n shift = 0 :=
  ite_eq_right (not_le_of_gt h)

private noncomputable def gapPrefixMultiset (α : ℕ → ℕ) (P : ℕ → Prop) (r M : ℕ) :
    Multiset (ℕ × ℕ) := by
  classical exact ((Finset.Ico 1 M).filter P).sum fun j ↦
    (Finset.range (α j)).sum fun c ↦ Multiset.replicate r (j, c)

private lemma count_gapPrefixMultiset (α : ℕ → ℕ) (P : ℕ → Prop) (r M j c : ℕ) :
    (gapPrefixMultiset α P r M).count (j, c) =
      by classical exact if 1 ≤ j ∧ j < M ∧ P j ∧ c < α j then r else 0 := by
  classical
  change (((Finset.Ico 1 M).filter P).sum fun j' ↦
    (Finset.range (α j')).sum fun c' ↦ Multiset.replicate r (j', c')).count (j, c) = _
  rw [Multiset.count_sum']; simp_rw [Multiset.count_sum', Multiset.count_replicate]
  by_cases hj : 1 ≤ j ∧ j < M ∧ P j ∧ c < α j
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by
        simp [show (j, c') ≠ (j, c) from fun h ↦ hc' (Prod.mk.inj h).2])
        (fun h ↦ absurd (Finset.mem_range.mpr hj.2.2.2) h)]; simp
    · intro j' _ hj'; exact Finset.sum_eq_zero fun c' _ ↦ by
        simp [show (j', c') ≠ (j, c) from fun h ↦ hj' (Prod.mk.inj h).1]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj.1, hj.2.1⟩, hj.2.2.1⟩) h
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun j' hj' ↦ Finset.sum_eq_zero fun c' hc' ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Ico] at hj'; rw [Finset.mem_range] at hc'
    simp [show (j', c') ≠ (j, c) from fun h ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hj ⟨hj'.1.1, hj'.1.2, hj'.2, hc'⟩]

private lemma mem_gapPrefixMultiset {α : ℕ → ℕ} {P : ℕ → Prop} {r M : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ gapPrefixMultiset α P r M) : 1 ≤ p.1 ∧ p.1 < M ∧ P p.1 ∧ p.2 < α p.1 := by
  classical
  have hcnt : 0 < (gapPrefixMultiset α P r M).count p := Multiset.count_pos.mpr hp
  rcases p with ⟨j, c⟩; rw [count_gapPrefixMultiset] at hcnt
  split_ifs at hcnt with h
  · exact h
  · simp at hcnt

private lemma sum_map_fst_gapPrefixMultiset (α : ℕ → ℕ) (P : ℕ → Prop) (r M : ℕ) :
    ((gapPrefixMultiset α P r M).map Prod.fst).sum = gapPrefixWeight α P r M := by
  classical
  change ((((Finset.Ico 1 M).filter P).sum fun j ↦
    (Finset.range (α j)).sum fun c ↦ Multiset.replicate r (j, c)).map Prod.fst).sum =
    r * ∑ j ∈ Finset.Ico 1 M, if P j then j * α j else 0
  rw [ColoredPartition.sum_map_fst_finset_sum]
  simp_rw [ColoredPartition.sum_map_fst_finset_sum, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul, Finset.sum_const, Finset.card_range]
  rw [Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma gapPrefixMultiset_le_iff_le_leastGapSize (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r) {n : ℕ}
    (Λ : ColoredPartition α n) (M : ℕ) :
    gapPrefixMultiset α P r M ≤ Λ.parts ↔ M ≤ ColoredPartition.leastGapSize α P hinf r hr Λ := by
  classical rw [Multiset.le_iff_count]; constructor
  · intro hle; by_contra! hlt
    have hspec := ColoredPartition.leastGapSize_spec α P hinf r hr Λ
    obtain ⟨c, hc, hcnt⟩ := hspec.2.2
    have h1 := hle (ColoredPartition.leastGapSize α P hinf r hr Λ, c)
    rw [count_gapPrefixMultiset, ite_eq_left ⟨hspec.1, hlt, hspec.2.1, hc⟩] at h1; omega
  · intro hM ⟨j, c⟩; rw [count_gapPrefixMultiset]
    split_ifs with h
    · exact ColoredPartition.leastGap_minimal α P hinf r hr Λ h.1 h.2.2.1 h.2.2.2
        (Or.inl (h.2.1.trans_le hM))
    · exact Nat.zero_le _

/-- Every colored partition `Λ` of `n` satisfies
`gapPrefixWeight α P r (leastGapSize ... Λ) ≤ n`. -/
theorem gapPrefixWeight_le_of_leastGapSize (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r) {n : ℕ}
    (Λ : ColoredPartition α n) :
    gapPrefixWeight α P r (ColoredPartition.leastGapSize α P hinf r hr Λ) ≤ n := by
  have hle := (gapPrefixMultiset_le_iff_le_leastGapSize α P hinf r hr Λ _).mpr le_rfl
  have hadd := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
    (Multiset.add_sub_cancel hle)
  simp only [Multiset.map_add, Multiset.sum_add, sum_map_fst_gapPrefixMultiset, Λ.parts_sum] at hadd
  omega

private theorem card_filter_le_leastGapSize (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r) (n M : ℕ) :
    (Finset.univ.filter fun Λ : ColoredPartition α n ↦
      M ≤ ColoredPartition.leastGapSize α P hinf r hr Λ).card =
      shiftedWeightedPartitionCount α n (gapPrefixWeight α P r M) := by
  by_cases hW : gapPrefixWeight α P r M ≤ n
  · rw [shiftedWeightedPartitionCount_of_le hW, ← card_coloredPartition, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun Λ ↦
          { parts := Λ.val.parts - gapPrefixMultiset α P r M
            parts_pos := fun hp ↦ Λ.val.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
            parts_color := fun hp ↦
              Λ.val.parts_color (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
            parts_sum := by
              have hle := (gapPrefixMultiset_le_iff_le_leastGapSize α P hinf r hr Λ.val M).mpr
                  Λ.property
              have hsum := congrArg (fun s : Multiset (ℕ × ℕ) ↦ (s.map Prod.fst).sum)
                (Multiset.add_sub_cancel hle)
              simp only [Multiset.map_add, Multiset.sum_add, sum_map_fst_gapPrefixMultiset,
                Λ.val.parts_sum] at hsum; omega }
        invFun := fun Λ' ↦
          ⟨{ parts := gapPrefixMultiset α P r M + Λ'.parts
             parts_pos := fun hp ↦
               (Multiset.mem_add.mp hp).elim (fun h ↦ (mem_gapPrefixMultiset h).1) Λ'.parts_pos
             parts_color := fun hp ↦ (Multiset.mem_add.mp hp).elim
               (fun h ↦ (mem_gapPrefixMultiset h).2.2.2) Λ'.parts_color
             parts_sum := by
               simp only [Multiset.map_add, Multiset.sum_add, sum_map_fst_gapPrefixMultiset,
                 Λ'.parts_sum]; exact Nat.add_sub_of_le hW },
            (gapPrefixMultiset_le_iff_le_leastGapSize α P hinf r hr _ M).mp le_self_add⟩
        left_inv := fun Λ ↦ by
          ext1; ext1; dsimp only; rw [Multiset.add_comm]
          exact Multiset.add_sub_cancel
            ((gapPrefixMultiset_le_iff_le_leastGapSize α P hinf r hr Λ.val M).mpr Λ.property)
        right_inv := fun Λ' ↦ by
          ext1; dsimp only; rw [Multiset.add_comm]; exact Multiset.add_sub_cancel_right }
  · rw [shiftedWeightedPartitionCount_of_lt (lt_of_not_ge hW), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun Λ _ hM ↦ hW ((gapPrefixWeight_mono α P r hM).trans
      (gapPrefixWeight_le_of_leastGapSize α P hinf r hr Λ))

/-- **Exact fiber count theorem** for the filtered least $r$-gap size: for every `m` with `0 < m`
and `P m`, the count of `α`-colored partitions of `n` with `leastGapSize = m` plus
`shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m)` equals
`shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m)`. -/
theorem card_filter_leastGapSize_eq (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r) (n : ℕ)
    {m : ℕ} (hm0 : 0 < m) (hmP : P m) :
    (Finset.univ.filter fun Λ : ColoredPartition α n ↦
      ColoredPartition.leastGapSize α P hinf r hr Λ = m).card +
      shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m) =
      shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) := by
  have hpart : (Finset.univ.filter fun Λ : ColoredPartition α n ↦
      m ≤ ColoredPartition.leastGapSize α P hinf r hr Λ) =
      (Finset.univ.filter fun Λ : ColoredPartition α n ↦
        ColoredPartition.leastGapSize α P hinf r hr Λ = m) ∪
      (Finset.univ.filter fun Λ : ColoredPartition α n ↦
        m + 1 ≤ ColoredPartition.leastGapSize α P hinf r hr Λ) := by
    ext Λ; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint
      (Finset.univ.filter fun Λ : ColoredPartition α n ↦
        ColoredPartition.leastGapSize α P hinf r hr Λ = m)
      (Finset.univ.filter fun Λ : ColoredPartition α n ↦
        m + 1 ≤ ColoredPartition.leastGapSize α P hinf r hr Λ) := by
    rw [Finset.disjoint_left]; intro Λ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, card_filter_le_leastGapSize α P hinf r hr n m,
    card_filter_le_leastGapSize α P hinf r hr n (m + 1),
    gapPrefixWeight_succ_of_pos α P r hm0 hmP] at hcard
  exact hcard.symm

/-- Ring-cast difference form of `card_filter_leastGapSize_eq` over any ring `R`. -/
theorem natCast_card_filter_leastGapSize_eq (R : Type*) [Ring R] (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r) (n : ℕ)
    {m : ℕ} (hm0 : 0 < m) (hmP : P m) :
    ((Finset.univ.filter fun Λ : ColoredPartition α n ↦
      ColoredPartition.leastGapSize α P hinf r hr Λ = m).card : R) =
      (shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) : R) -
        (shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m) : R) := by
  have h := congrArg (Nat.cast (R := R)) (card_filter_leastGapSize_eq α P hinf r hr n hm0 hmP)
  rw [Nat.cast_add] at h; exact eq_sub_of_add_eq h

/-- Sum of `w (leastGapSize α P hinf r hr Λ)` over all `Λ : ColoredPartition α n`. -/
noncomputable def sumLeastGapWeight (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r)
    (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ Λ : ColoredPartition α n, w (ColoredPartition.leastGapSize α P hinf r hr Λ)

/-- Definitional unfolding of `Combinatorics.sumLeastGapWeight`. -/
theorem sumLeastGapWeight_def (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r)
    (w : ℕ → ℕ) (n : ℕ) :
    sumLeastGapWeight α P hinf r hr w n =
      ∑ Λ : ColoredPartition α n, w (ColoredPartition.leastGapSize α P hinf r hr Λ) := rfl

/-- Fiber decomposition of `sumLeastGapWeight` over any finset `s` containing all realized least
gap sizes of colored partitions of `n`. -/
theorem sumLeastGapWeight_eq_sum_filter (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r)
    (w : ℕ → ℕ) (n : ℕ) {s : Finset ℕ}
    (hs : ∀ Λ : ColoredPartition α n, ColoredPartition.leastGapSize α P hinf r hr Λ ∈ s) :
    sumLeastGapWeight α P hinf r hr w n =
      ∑ m ∈ s, w m * (Finset.univ.filter fun Λ : ColoredPartition α n ↦
        ColoredPartition.leastGapSize α P hinf r hr Λ = m).card := by
  rw [sumLeastGapWeight_def, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s)
    (g := ColoredPartition.leastGapSize α P hinf r hr) (fun Λ _ ↦ hs Λ)
    (fun Λ ↦ w (ColoredPartition.leastGapSize α P hinf r hr Λ))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl (fun Λ hΛ ↦ by rw [(Finset.mem_filter.mp hΛ).2]),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Finite-sum shifted-count representation of `(sumLeastGapWeight α P hinf r hr w n : R)` over
any ring `R`, for any cutoff `M` beyond which `n < gapPrefixWeight α P r m`. -/
theorem natCast_sumLeastGapWeight_eq_sum (R : Type*) [Ring R] (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) (r : ℕ) (hr : 0 < r)
    (w : ℕ → ℕ) (n M : ℕ) (hM : ∀ m ≥ M, n < gapPrefixWeight α P r m) :
    (sumLeastGapWeight α P hinf r hr w n : R) =
      ∑ m ∈ Finset.range M,
        @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
          ((w m : R) * ((shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) : R) -
            (shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m) : R)))
          0 := by
  have hs : ∀ Λ : ColoredPartition α n,
      ColoredPartition.leastGapSize α P hinf r hr Λ ∈ Finset.range M := fun Λ ↦ by
    rw [Finset.mem_range]; by_contra! hge
    have := hM _ hge; have := gapPrefixWeight_le_of_leastGapSize α P hinf r hr Λ; omega
  rw [sumLeastGapWeight_eq_sum_filter α P hinf r hr w n hs, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : 0 < m ∧ P m ∧ 0 < α m
  · rw [ite_eq_left hm, Nat.cast_mul,
      natCast_card_filter_leastGapSize_eq R α P hinf r hr n hm.1 hm.2.1]
  · rw [ite_eq_right hm]
    have hzero : (Finset.univ.filter fun Λ : ColoredPartition α n ↦
        ColoredPartition.leastGapSize α P hinf r hr Λ = m).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; rintro Λ _ rfl
      exact hm ⟨ColoredPartition.leastGap_pos α P hinf r hr Λ,
        ColoredPartition.leastGap_pred α P hinf r hr Λ,
        Nat.pos_of_ne_zero fun h0 ↦
          not_lt_zero (h0 ▸ ColoredPartition.leastGap_color_lt α P hinf r hr Λ)⟩
    simp [hzero]

/-- Infinite-sum shifted-count representation of `(sumLeastGapWeight α P hinf r hr w n : R)` over
any topological ring `R` (valid because the summand has finite support). -/
theorem natCast_sumLeastGapWeight_eq_tsum (R : Type*) [Ring R] [TopologicalSpace R]
    (α : ℕ → ℕ) (P : ℕ → Prop) (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m})
    (r : ℕ) (hr : 0 < r) (w : ℕ → ℕ) (n : ℕ) :
    (sumLeastGapWeight α P hinf r hr w n : R) =
      ∑' m : ℕ,
        @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
          ((w m : R) * ((shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) : R) -
            (shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m) : R)))
          0 := by
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tendsto_gapPrefixWeight_atTop α P hinf hr)) (n + 1)
  have hM' : ∀ m ≥ M, n < gapPrefixWeight α P r m := fun m hm ↦ by have := hM m hm; omega
  rw [natCast_sumLeastGapWeight_eq_sum R α P hinf r hr w n M hM']
  symm; refine tsum_eq_sum fun m hm ↦ ?_; rw [Finset.mem_range, not_lt] at hm
  split_ifs
  · rw [shiftedWeightedPartitionCount_of_lt (hM' m hm),
      shiftedWeightedPartitionCount_of_lt (by have := hM' m hm; omega)]; simp
  · rfl

/-! ### Analytic generating function theorem and sharpness -/

private lemma norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma hasSum_shiftedWeightedPartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ → ℕ} {q : 𝕜} (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1)))
    (hq : ‖q‖ < 1) (shift : ℕ) :
    HasSum (fun n : ℕ ↦ (shiftedWeightedPartitionCount α n shift : 𝕜) * q ^ n)
      (q ^ shift * ∑' k : ℕ, (weightedPartitionCount α k : 𝕜) * q ^ k) := by
  have hbase := ((summable_weightedPartitionCount_mul_pow_of_summable hα hq).hasSum).mul_left
    (q ^ shift)
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ shift + k) →
      (shiftedWeightedPartitionCount α n shift : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    have hlt : n < shift := by by_contra! hle; exact hn ⟨n - shift, Nat.add_sub_of_le hle⟩
    rw [shiftedWeightedPartitionCount_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [← (add_right_injective shift).hasSum_iff hsupp]
  refine hbase.congr_fun fun k ↦ ?_
  rw [Function.comp_apply, shiftedWeightedPartitionCount_of_le (Nat.le_add_right shift k),
    Nat.add_sub_cancel_left, pow_add]; ring

private noncomputable def gapKernelTerm {𝕜 : Type*} [Ring 𝕜] (α : ℕ → ℕ) (P : ℕ → Prop)
    (r : ℕ) (w : ℕ → ℕ) (q : 𝕜) (m n : ℕ) : 𝕜 :=
  @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
    ((w m : 𝕜) * ((shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) : 𝕜) -
      (shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m) : 𝕜)) * q ^ n)
    0

private lemma summable_norm_gapKernelTerm {𝕜 : Type*} [NormedField 𝕜]
    {α : ℕ → ℕ} {P : ℕ → Prop} {r : ℕ} {w : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1)
    (hw : Summable (fun m : ℕ ↦ @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
      ((w m : ℝ) * ‖q‖ ^ gapPrefixWeight α P r m) 0)) :
    Summable (fun p : ℕ × ℕ ↦ ‖gapKernelTerm α P r w q p.1 p.2‖) := by
  have hα' : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖‖q‖‖ ^ (k + 1)) :=
    hα.congr fun k ↦ by rw [Real.norm_of_nonneg (norm_nonneg q)]
  have hq' : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  set C : ℝ := ∑' k : ℕ, (weightedPartitionCount α k : ℝ) * ‖q‖ ^ k
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
  have hshift_sum : ∀ s : ℕ,
      Summable (fun n : ℕ ↦ (shiftedWeightedPartitionCount α n s : ℝ) * ‖q‖ ^ n) ∧
        (∑' n : ℕ, (shiftedWeightedPartitionCount α n s : ℝ) * ‖q‖ ^ n) = ‖q‖ ^ s * C :=
    fun s ↦ have h := hasSum_shiftedWeightedPartitionCount hα' hq' s; ⟨h.summable, h.tsum_eq⟩
  let F : ℕ → ℕ × ℕ → ℝ := fun k p ↦ @ite _ (0 < p.1 ∧ P p.1 ∧ 0 < α p.1) (Classical.dec _)
    ((w p.1 : ℝ) * (shiftedWeightedPartitionCount α p.2
      (gapPrefixWeight α P r p.1 + k * (r * α p.1 * p.1)) : ℝ) * ‖q‖ ^ p.2) 0
  have hF_sum : ∀ k : ℕ, k ≤ 1 → Summable (F k) := fun k _ ↦ by
    rw [summable_prod_of_nonneg (fun p ↦ by dsimp only [F]; split_ifs <;> positivity)]
    refine ⟨fun m ↦ ?_, ?_⟩
    · dsimp only [F]
      by_cases hm : 0 < m ∧ P m ∧ 0 < α m
      · simp_rw [ite_eq_left hm, mul_assoc]; exact (hshift_sum _).1.mul_left _
      · simp [hm]
    · have hrow : (fun m : ℕ ↦ ∑' n : ℕ, F k (m, n)) = fun m : ℕ ↦
          (@ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
            ((w m : ℝ) * ‖q‖ ^ (gapPrefixWeight α P r m + k * (r * α m * m))) 0) * C := by
        ext m; dsimp only [F]
        by_cases hm : 0 < m ∧ P m ∧ 0 < α m
        · simp_rw [ite_eq_left hm, mul_assoc, tsum_mul_left, (hshift_sum _).2]
        · simp [hm]
      rw [hrow]; refine (hw.mul_right C).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) ?_
      intro m; by_cases hm : 0 < m ∧ P m ∧ 0 < α m
      · rw [ite_eq_left hm, ite_eq_left hm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_add_right _ _))
          (Nat.cast_nonneg _)) hC_nn
      · simp [hm]
  refine ((hF_sum 0 zero_le_one).add (hF_sum 1 le_rfl)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  dsimp only [gapKernelTerm, F]; simp only [zero_mul, add_zero, one_mul]
  by_cases hm : 0 < p.1 ∧ P p.1 ∧ 0 < α p.1
  · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hm, norm_mul, norm_mul, norm_pow]
    have h1 := norm_natCast_le_self (𝕜 := 𝕜) (w p.1)
    have h2 : ‖(shiftedWeightedPartitionCount α p.2 (gapPrefixWeight α P r p.1) : 𝕜) -
        (shiftedWeightedPartitionCount α p.2 (gapPrefixWeight α P r p.1 + r * α p.1 * p.1) : 𝕜)‖ ≤
        (shiftedWeightedPartitionCount α p.2 (gapPrefixWeight α P r p.1) : ℝ) +
          (shiftedWeightedPartitionCount α p.2
            (gapPrefixWeight α P r p.1 + r * α p.1 * p.1) : ℝ) :=
      (norm_sub_le _ _).trans (add_le_add (norm_natCast_le_self _) (norm_natCast_le_self _))
    calc ‖(w p.1 : 𝕜)‖ *
          ‖(shiftedWeightedPartitionCount α p.2 (gapPrefixWeight α P r p.1) : 𝕜) -
            (shiftedWeightedPartitionCount α p.2
              (gapPrefixWeight α P r p.1 + r * α p.1 * p.1) : 𝕜)‖ * ‖q‖ ^ p.2
        ≤ (w p.1 : ℝ) * ((shiftedWeightedPartitionCount α p.2 (gapPrefixWeight α P r p.1) : ℝ) +
            (shiftedWeightedPartitionCount α p.2
              (gapPrefixWeight α P r p.1 + r * α p.1 * p.1) : ℝ)) * ‖q‖ ^ p.2 := by gcongr
      _ = _ := by ring
  · simp [hm]

private lemma tsum_gapKernelTerm_eq {𝕜 : Type*} [NormedField 𝕜] (α : ℕ → ℕ) (P : ℕ → Prop)
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    (w : ℕ → ℕ) (q : 𝕜) (n : ℕ) :
    (∑' m : ℕ, gapKernelTerm α P r w q m n) =
      (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n := by
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tendsto_gapPrefixWeight_atTop α P hinf hr)) (n + 1)
  have hM' : ∀ m ≥ M, n < gapPrefixWeight α P r m := fun m hm ↦ by have := hM m hm; omega
  have htsum_eq : (∑' m : ℕ, gapKernelTerm α P r w q m n) =
      ∑ m ∈ Finset.range M, gapKernelTerm α P r w q m n := by
    refine tsum_eq_sum fun m hm ↦ ?_; rw [Finset.mem_range, not_lt] at hm
    dsimp only [gapKernelTerm]; split_ifs
    · rw [shiftedWeightedPartitionCount_of_lt (hM' m hm),
        shiftedWeightedPartitionCount_of_lt (by have := hM' m hm; omega)]; simp
    · rfl
  rw [htsum_eq, natCast_sumLeastGapWeight_eq_sum 𝕜 α P hinf r hr w n M hM', Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [gapKernelTerm]; split_ifs <;> simp

private lemma tsum_gapKernelTerm_row {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α : ℕ → ℕ} {P : ℕ → Prop} {r : ℕ} {w : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' n : ℕ, gapKernelTerm α P r w q m n) =
      @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
        ((w m : 𝕜) * q ^ gapPrefixWeight α P r m * (1 - q ^ (r * α m * m))) 0 *
        ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ := by
  dsimp only [gapKernelTerm]
  by_cases hm : 0 < m ∧ P m ∧ 0 < α m
  · simp_rw [ite_eq_left hm]; rw [← tsum_weightedPartitionCount_eq_tprod_of_summable hα hq]
    have hsub := ((hasSum_shiftedWeightedPartitionCount hα hq (gapPrefixWeight α P r m)).sub
      (hasSum_shiftedWeightedPartitionCount hα hq
        (gapPrefixWeight α P r m + r * α m * m))).mul_left (w m : 𝕜)
    have hcongr : (fun n : ℕ ↦ (w m : 𝕜) *
        ((shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) : 𝕜) -
          (shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m + r * α m * m) : 𝕜)) *
        q ^ n) =
        fun n : ℕ ↦ (w m : 𝕜) *
          ((shiftedWeightedPartitionCount α n (gapPrefixWeight α P r m) : 𝕜) * q ^ n -
            (shiftedWeightedPartitionCount α n
              (gapPrefixWeight α P r m + r * α m * m) : 𝕜) * q ^ n) := by ext n; ring
    rw [hcongr, hsub.tsum_eq, pow_add]; ring
  · simp [hm]

section NormedFieldGap

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- Absolute summability of `∑' n, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n` under
summability of `∑' k, α (k + 1) * ‖q‖ ^ (k + 1)` and `∑' m, w m * ‖q‖ ^ gapPrefixWeight α P r m`. -/
theorem summable_norm_sumLeastGapWeight_mul_pow_of_summable {α : ℕ → ℕ} {P : ℕ → Prop}
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r) {w : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1)
    (hw : Summable (fun m : ℕ ↦ @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
      ((w m : ℝ) * ‖q‖ ^ gapPrefixWeight α P r m) 0)) :
    Summable (fun n : ℕ ↦ ‖(sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n‖) := by
  have hprod := (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_norm_gapKernelTerm hα hq hw)
  have hsplit := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod
  refine hsplit.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [← tsum_gapKernelTerm_eq α P hinf hr w q n]; exact norm_tsum_le_tsum_norm (hsplit.1 n)

/-- Summability of `∑' n, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n` under general
summability hypotheses. -/
theorem summable_sumLeastGapWeight_mul_pow_of_summable {α : ℕ → ℕ} {P : ℕ → Prop}
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r) {w : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1)
    (hw : Summable (fun m : ℕ ↦ @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
      ((w m : ℝ) * ‖q‖ ^ gapPrefixWeight α P r m) 0)) :
    Summable (fun n : ℕ ↦ (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n) :=
  (summable_norm_sumLeastGapWeight_mul_pow_of_summable hinf hr hα hq hw).of_norm

/-- **Master analytic generating function identity** (general summability form) over any complete
normed field `𝕜` for `‖q‖ < 1`. -/
theorem tsum_sumLeastGapWeight_mul_pow_eq_of_summable {α : ℕ → ℕ} {P : ℕ → Prop}
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r) {w : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1)
    (hw : Summable (fun m : ℕ ↦ @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
      ((w m : ℝ) * ‖q‖ ^ gapPrefixWeight α P r m) 0)) :
    (∑' n : ℕ, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n) =
      (∑' m : ℕ, @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
        ((w m : 𝕜) * q ^ gapPrefixWeight α P r m * (1 - q ^ (r * α m * m))) 0) *
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ := by
  have hprod := (summable_norm_gapKernelTerm hα hq hw).of_norm
  have hswap := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod
  rw [tsum_congr fun n ↦ (tsum_gapKernelTerm_eq α P hinf hr w q n).symm,
    (hswap.tsum_comm' (f := fun n m ↦ gapKernelTerm α P r w q m n)
      (fun n ↦ hswap.comp_injective (i := fun m : ℕ ↦ (n, m)) (fun _ _ h ↦ (Prod.mk.inj h).2))
      (fun m ↦ hprod.comp_injective (i := fun n : ℕ ↦ (m, n))
        (fun _ _ h ↦ (Prod.mk.inj h).2))).symm,
    ← tsum_mul_right]
  exact tsum_congr (tsum_gapKernelTerm_row hα hq)

private lemma gapPrefixWeight_strictMonoOn (α : ℕ → ℕ) (P : ℕ → Prop) {r : ℕ} (hr : 0 < r) :
    StrictMonoOn (gapPrefixWeight α P r) {m : ℕ | 0 < m ∧ P m ∧ 0 < α m} := fun m₁ hm₁ _ _ hlt ↦ by
  have h1 : gapPrefixWeight α P r m₁ < gapPrefixWeight α P r (m₁ + 1) := by
    rw [gapPrefixWeight_succ_of_pos α P r hm₁.1 hm₁.2.1]
    have := Nat.mul_pos (Nat.mul_pos hr hm₁.2.2) hm₁.1; omega
  exact h1.trans_le (gapPrefixWeight_mono α P r hlt)

private lemma summable_of_le_prefixWeight {α : ℕ → ℕ} {P : ℕ → Prop} {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, 0 < m → P m → 0 < α m →
      w m ≤ C * (gapPrefixWeight α P r m + 1) ^ d) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ ↦ @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
      ((w m : ℝ) * q ^ gapPrefixWeight α P r m) 0) := by
  obtain ⟨C, d, hCd⟩ := hw
  have hmaj : Summable (fun k : ℕ ↦ (C : ℝ) * ((k + 1 : ℝ) ^ d * q ^ k)) := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · exact (hasSum_ite_eq 0 ((C : ℝ) * 1 ^ d)).summable.congr fun k ↦ by
        rcases k with _ | k <;> simp
    · have h1 := summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hq0])
      refine (((h1.comp_injective Nat.succ_injective).mul_left q⁻¹).mul_left (C : ℝ)).congr
        fun k ↦ ?_
      dsimp only [Function.comp_apply]; push_cast
      calc (C : ℝ) * (q⁻¹ * ((k + 1 : ℝ) ^ d * q ^ (k + 1)))
          = (C : ℝ) * ((k + 1 : ℝ) ^ d * (q ^ k * (q * q⁻¹))) := by rw [pow_succ']; ring
        _ = (C : ℝ) * ((k + 1 : ℝ) ^ d * q ^ k) := by rw [mul_inv_cancel₀ hq_pos.ne', mul_one]
  let S : Set ℕ := {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}
  let g : ℕ → ℝ := fun m ↦ (w m : ℝ) * q ^ gapPrefixWeight α P r m
  have hf_sum : Summable (fun m : S ↦ g m.val) := by
    have hcomp := hmaj.comp_injective (i := fun m : S ↦ gapPrefixWeight α P r m.val) fun a b hab ↦
      Subtype.ext ((gapPrefixWeight_strictMonoOn α P hr).injOn a.property b.property hab)
    refine hcomp.of_nonneg_of_le (fun _ ↦ by dsimp only [g]; positivity) fun m ↦ ?_
    have hle : (w m.val : ℝ) ≤ (C : ℝ) * ((gapPrefixWeight α P r m.val : ℝ) + 1) ^ d := by
      exact_mod_cast hCd m.val m.property.1 m.property.2.1 m.property.2.2
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg hq0 _)).trans_eq (mul_assoc _ _ _)
  refine (summable_subtype_iff_indicator (f := g) |>.mp hf_sum).congr fun m ↦ ?_
  by_cases hm : 0 < m ∧ P m ∧ 0 < α m
  · rw [Set.indicator_of_mem hm, ite_eq_left hm]
  · rw [Set.indicator_of_notMem hm, ite_eq_right hm]

private lemma poly_of_poly_gapPrefix {α : ℕ → ℕ} {P : ℕ → Prop} {r : ℕ} {w : ℕ → ℕ}
    (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀) :
    ∃ C' d' : ℕ, ∀ m, 0 < m → P m → 0 < α m → w m ≤ C' * (gapPrefixWeight α P r m + 1) ^ d' := by
  obtain ⟨C, d, hCd⟩ := hw; obtain ⟨C₀, d₀, hP0⟩ := hP
  refine ⟨C * (C₀ + 1) ^ d, d₀ * d, fun m hm0 hmP hmα ↦ ?_⟩
  have hm_le : m + 1 ≤ (C₀ + 1) * (gapPrefixWeight α P r m + 1) ^ d₀ := by
    have h1 : 1 ≤ (gapPrefixWeight α P r m + 1) ^ d₀ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    linarith [hP0 m hm0 hmP hmα]
  calc w m ≤ C * (m + 1) ^ d := hCd m
    _ ≤ C * ((C₀ + 1) * (gapPrefixWeight α P r m + 1) ^ d₀) ^ d :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm_le d)
    _ = C * (C₀ + 1) ^ d * (gapPrefixWeight α P r m + 1) ^ (d₀ * d) := by
        rw [mul_pow, ← pow_mul]; ring

omit [CompleteSpace 𝕜] in
/-- Absolute summability of `∑' n, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n` under
polynomial weight growth `HasPolyWeightGrowth α`, polynomial weight `w`, and polynomial gap-prefix
growth `hP`. -/
theorem summable_norm_sumLeastGapWeight_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n‖) :=
  summable_norm_sumLeastGapWeight_mul_pow_of_summable hinf hr
    (hα.summable_succ_mul_pow (by rwa [abs_of_nonneg (norm_nonneg q)])) hq
    (summable_of_le_prefixWeight hr (poly_of_poly_gapPrefix hw hP) (norm_nonneg q) hq)

/-- Summability of `∑' n, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n` under polynomial
weight growth `HasPolyWeightGrowth α`, polynomial weight `w`, and polynomial gap-prefix growth
`hP`. -/
theorem summable_sumLeastGapWeight_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n) :=
  (summable_norm_sumLeastGapWeight_mul_pow hα hinf hr hw hP hq).of_norm

/-- **Master analytic generating function theorem** over any complete normed field `𝕜` for
`‖q‖ < 1`, under polynomial weight growth `HasPolyWeightGrowth α`, polynomial weight `w`, and
polynomial gap-prefix growth `hP`. -/
theorem tsum_sumLeastGapWeight_mul_pow_eq {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n) =
      (∑' m : ℕ, @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
        ((w m : 𝕜) * q ^ gapPrefixWeight α P r m * (1 - q ^ (r * α m * m))) 0) *
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  tsum_sumLeastGapWeight_mul_pow_eq_of_summable hinf hr
    (hα.summable_succ_mul_pow (by rwa [abs_of_nonneg (norm_nonneg q)])) hq
    (summable_of_le_prefixWeight hr (poly_of_poly_gapPrefix hw hP) (norm_nonneg q) hq)

end NormedFieldGap

/-- Real (`|q| < 1`) specialization of `summable_sumLeastGapWeight_mul_pow`. -/
theorem summable_real_sumLeastGapWeight_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : ℝ} (hq : |q| < 1) :
    Summable (fun n : ℕ ↦ (sumLeastGapWeight α P hinf r hr w n : ℝ) * q ^ n) :=
  summable_sumLeastGapWeight_mul_pow hα hinf hr hw hP (by rwa [Real.norm_eq_abs])

/-- Real (`|q| < 1`) specialization of `tsum_sumLeastGapWeight_mul_pow_eq`. -/
theorem tsum_real_sumLeastGapWeight_mul_pow_eq {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (sumLeastGapWeight α P hinf r hr w n : ℝ) * q ^ n) =
      (∑' m : ℕ, @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
        ((w m : ℝ) * q ^ gapPrefixWeight α P r m * (1 - q ^ (r * α m * m))) 0) *
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  tsum_sumLeastGapWeight_mul_pow_eq hα hinf hr hw hP (by rwa [Real.norm_eq_abs])

/-- Complex (`‖q‖ < 1`) specialization of `summable_sumLeastGapWeight_mul_pow`. -/
theorem summable_complex_sumLeastGapWeight_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (sumLeastGapWeight α P hinf r hr w n : ℂ) * q ^ n) :=
  summable_sumLeastGapWeight_mul_pow hα hinf hr hw hP hq

/-- Complex (`‖q‖ < 1`) specialization of `tsum_sumLeastGapWeight_mul_pow_eq`. -/
theorem tsum_complex_sumLeastGapWeight_mul_pow_eq {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {P : ℕ → Prop} (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r)
    {w : ℕ → ℕ} (hw : ∃ C d : ℕ, ∀ m, w m ≤ C * (m + 1) ^ d)
    (hP : ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → P m → 0 < α m → m ≤ C₀ * (gapPrefixWeight α P r m + 1) ^ d₀)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sumLeastGapWeight α P hinf r hr w n : ℂ) * q ^ n) =
      (∑' m : ℕ, @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
        ((w m : ℂ) * q ^ gapPrefixWeight α P r m * (1 - q ^ (r * α m * m))) 0) *
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  tsum_sumLeastGapWeight_mul_pow_eq hα hinf hr hw hP hq

/-! ### Polynomial gap-prefix growth helpers and sharpness counterexample -/

/-- Unfiltered (`P = fun _ ↦ True`) polynomial gap-prefix bound whenever `0 < α m` for `m ≥ 1`. -/
theorem hasPolyGapPrefix_of_true {α : ℕ → ℕ} (hα : ∀ m, 0 < m → 0 < α m) {r : ℕ} (hr : 0 < r) :
    ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → (fun _ ↦ True) m → 0 < α m →
      m ≤ C₀ * (gapPrefixWeight α (fun _ ↦ True) r m + 1) ^ d₀ := by
  refine ⟨1, 1, fun m _ _ _ ↦ ?_⟩; rw [one_mul, pow_one, gapPrefixWeight_def]
  have hsum : m - 1 ≤ ∑ j ∈ Finset.Ico 1 m, if True then j * α j else 0 :=
    (by simp : m - 1 = ∑ _j ∈ Finset.Ico 1 m, 1).trans_le <| Finset.sum_le_sum fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; rw [ite_eq_left trivial]; exact Nat.mul_pos hj.1 (hα j hj.1)
  have hmul := hsum.trans (Nat.le_mul_of_pos_left _ hr); omega

/-- Odd-filtered (`P = Odd`) polynomial gap-prefix bound whenever `0 < α m` for odd `m`. -/
theorem hasPolyGapPrefix_odd {α : ℕ → ℕ} (hα : ∀ m, Odd m → 0 < α m) {r : ℕ} (hr : 0 < r) :
    ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → Odd m → 0 < α m →
      m ≤ C₀ * (gapPrefixWeight α Odd r m + 1) ^ d₀ := by
  classical refine ⟨2, 1, fun m _ _ _ ↦ ?_⟩; rw [pow_one, gapPrefixWeight_def]
  let s : Finset ℕ := (Finset.range (m / 2)).image (fun k ↦ 2 * k + 1)
  have hsub : s ⊆ Finset.Ico 1 m := fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]; omega
  have hcard : s.card = m / 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  have hsum : m / 2 ≤ ∑ j ∈ Finset.Ico 1 m, if Odd j then j * α j else 0 :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard] : m / 2 = ∑ _j ∈ s, 1).trans_le <|
      (Finset.sum_le_sum fun j hj ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj; have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        rw [ite_eq_left hodd]; exact Nat.mul_pos (Nat.succ_pos _) (hα _ hodd)).trans
        (Finset.sum_le_sum_of_subset hsub)
  have hmul := hsum.trans (Nat.le_mul_of_pos_left _ hr); omega

/-- Even-filtered (`P = Even`) polynomial gap-prefix bound whenever `0 < α m` for positive even
`m`. -/
theorem hasPolyGapPrefix_even {α : ℕ → ℕ} (hα : ∀ m, 0 < m → Even m → 0 < α m)
    {r : ℕ} (hr : 0 < r) :
    ∃ C₀ d₀ : ℕ, ∀ m, 0 < m → Even m → 0 < α m →
      m ≤ C₀ * (gapPrefixWeight α Even r m + 1) ^ d₀ := by
  classical refine ⟨2, 1, fun m _ _ _ ↦ ?_⟩; rw [pow_one, gapPrefixWeight_def]
  let s : Finset ℕ := (Finset.Ico 1 ((m + 1) / 2)).image (fun k ↦ 2 * k)
  have hsub : s ⊆ Finset.Ico 1 m := fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; rw [Finset.mem_Ico] at hk ⊢; omega
  have hcard : s.card = (m + 1) / 2 - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Ico]
  have hsum : 2 * ((m + 1) / 2 - 1) ≤ ∑ j ∈ Finset.Ico 1 m, if Even j then j * α j else 0 :=
    (by rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm] :
      2 * ((m + 1) / 2 - 1) = ∑ _j ∈ s, 2).trans_le <|
      (Finset.sum_le_sum fun j hj ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; rw [Finset.mem_Ico] at hk
        have hev : Even (2 * k) := ⟨k, by ring⟩; rw [ite_eq_left hev]
        exact (by omega : 2 ≤ 2 * k).trans (Nat.le_mul_of_pos_right _ (hα _ (by omega) hev))).trans
        (Finset.sum_le_sum_of_subset hsub)
  have hmul := hsum.trans (Nat.le_mul_of_pos_left _ hr); omega

/-- Fast-growing tower sequence `gapTowerSeq 0 = 1`, `gapTowerSeq (k + 1) = 4 ^ gapTowerSeq k`. -/
def gapTowerSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => 4 ^ gapTowerSeq k

private lemma gapTowerSeq_pos (k : ℕ) : 0 < gapTowerSeq k := by cases k <;> simp [gapTowerSeq]

private lemma four_mul_le_four_pow (m : ℕ) (hm : 1 ≤ m) : 4 * m ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    have h4 : 4 ≤ 3 * 4 ^ m := by have : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by decide); omega
    calc 4 * (m + 1) = 4 * m + 4 := by ring
      _ ≤ 4 ^ m + 3 * 4 ^ m := Nat.add_le_add ih h4
      _ = 4 ^ (m + 1) := by rw [pow_succ]; ring

private lemma gapTowerSeq_strictMono : StrictMono gapTowerSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hpos := gapTowerSeq_pos k; have := four_mul_le_four_pow (gapTowerSeq k) hpos
    rw [gapTowerSeq]; omega

/-- The range of `gapTowerSeq` gives an infinite filtered part-size set for `α = fun _ ↦ 1`. -/
theorem infinite_range_gapTowerSeq :
    Set.Infinite {m : ℕ | 0 < m ∧ (∃ k, m = gapTowerSeq k) ∧ 0 < (fun _ : ℕ ↦ 1) m} := by
  refine (Set.infinite_range_of_injective gapTowerSeq_strictMono.injective).mono ?_
  rintro _ ⟨k, rfl⟩; exact ⟨gapTowerSeq_pos k, ⟨k, rfl⟩, zero_lt_one⟩

private lemma sum_gapTowerSeq_lt (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), gapTowerSeq i) < 2 * gapTowerSeq k := by
  induction k with
  | zero => simp [gapTowerSeq]
  | succ k ih =>
    rw [Finset.sum_range_succ, gapTowerSeq]
    have := four_mul_le_four_pow (gapTowerSeq k) (gapTowerSeq_pos k); omega

/-- **Sharpness counterexample** for the polynomial gap-prefix hypothesis `hP`: for `α = fun _ ↦ 1`,
`w = id`, `r = 1`, and `P m := ∃ k, m = gapTowerSeq k`, `HasPolyWeightGrowth α`,
`∀ m, id m ≤ 1 * (m + 1) ^ 1`, and `Set.Infinite {m | 0 < m ∧ P m ∧ 0 < α m}` all hold, yet
`∑' n, (sumLeastGapWeight α P infinite_range_gapTowerSeq 1 zero_lt_one id n : ℝ) * (1 / 2) ^ n`
diverges. -/
theorem not_summable_sumLeastGapWeight_tower_half :
    ¬ Summable (fun n : ℕ ↦
      (sumLeastGapWeight (fun _ ↦ 1) (fun m ↦ ∃ k, m = gapTowerSeq k)
        infinite_range_gapTowerSeq 1 zero_lt_one id n : ℝ) * (1 / 2 : ℝ) ^ n) := by
  intro hsum
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hsum.tendsto_atTop_zero).2 1 one_pos)
  set n := ∑ i ∈ Finset.range (N + 1), gapTowerSeq i
  have hn_ge : N ≤ n :=
    (by simp : N ≤ ∑ _i ∈ Finset.range (N + 1), 1).trans
      (Finset.sum_le_sum fun i _ ↦ gapTowerSeq_pos i)
  let Λ : ColoredPartition (fun _ ↦ 1) n :=
    { parts := (Finset.range (N + 1)).val.map fun i ↦ (gapTowerSeq i, 0)
      parts_pos hp := by obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp; exact gapTowerSeq_pos i
      parts_color hp := by obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp; exact zero_lt_one
      parts_sum := by simp only [Multiset.map_map, Function.comp_def]; rfl }
  have hgap : ColoredPartition.leastGapSize (fun _ ↦ 1) (fun m ↦ ∃ k, m = gapTowerSeq k)
      infinite_range_gapTowerSeq 1 zero_lt_one Λ = gapTowerSeq (N + 1) := by
    rw [ColoredPartition.leastGapSize_eq_iff]
    refine ⟨gapTowerSeq_pos (N + 1), ⟨N + 1, rfl⟩, ⟨0, zero_lt_one, ?_⟩, fun j _ hjm hjP d hd ↦ ?_⟩
    · have hnot : (gapTowerSeq (N + 1), 0) ∉ Λ.parts := by
        simp only [Λ, Multiset.mem_map, Finset.mem_val, Finset.mem_range]
        rintro ⟨i, hi, heq⟩; have := gapTowerSeq_strictMono.injective (Prod.mk.inj heq).1; omega
      rw [Multiset.count_eq_zero.mpr hnot]; exact zero_lt_one
    · obtain ⟨i, rfl⟩ := hjP
      have hi : i < N + 1 := by
        by_contra! hge; have := gapTowerSeq_strictMono.monotone hge; omega
      obtain rfl : d = 0 := Nat.lt_one_iff.mp hd; dsimp only [Λ]
      exact Multiset.count_pos.mpr (Multiset.mem_map.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  have hle_sum : gapTowerSeq (N + 1) ≤ sumLeastGapWeight (fun _ ↦ 1)
      (fun m ↦ ∃ k, m = gapTowerSeq k) infinite_range_gapTowerSeq 1 zero_lt_one id n := by
    rw [sumLeastGapWeight_def, ← hgap]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Λ)
  have h2n : 2 ^ n ≤ gapTowerSeq (N + 1) :=
    (Nat.pow_le_pow_right (by decide) (sum_gapTowerSeq_lt N).le).trans_eq
      (by rw [pow_mul]; norm_num [gapTowerSeq])
  have hge1 : (1 : ℝ) ≤ (sumLeastGapWeight (fun _ ↦ 1) (fun m ↦ ∃ k, m = gapTowerSeq k)
      infinite_range_gapTowerSeq 1 zero_lt_one id n : ℝ) * (1 / 2 : ℝ) ^ n := by
    have hleR : ((2 ^ n : ℕ) : ℝ) ≤ (sumLeastGapWeight (fun _ ↦ 1)
        (fun m ↦ ∃ k, m = gapTowerSeq k) infinite_range_gapTowerSeq 1 zero_lt_one id n : ℝ) := by
      exact_mod_cast h2n.trans hle_sum
    push_cast at hleR
    exact (by rw [← mul_pow]; norm_num : (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n).trans_le
      (mul_le_mul_of_nonneg_right hleR (by positivity))
  linarith [hN n hn_ge]

/-! ### Non-vacuity and concrete computation witnesses -/

/-- Concrete evaluation: for `α = fun _ ↦ 2`, `weightedPartitionCount (fun _ ↦ 2) 3 = 10`. -/
theorem weightedPartitionCount_const_two_three : weightedPartitionCount (fun _ ↦ 2) 3 = 10 := by
  rw [← weightedPartitionCompute_eq]; decide

private lemma weightedPartitionCount_const_two_small :
    weightedPartitionCount (fun _ ↦ 2) 0 = 1 ∧ weightedPartitionCount (fun _ ↦ 2) 1 = 2 ∧
      weightedPartitionCount (fun _ ↦ 2) 2 = 5 ∧ weightedPartitionCount (fun _ ↦ 2) 3 = 10 := by
  simp only [← weightedPartitionCompute_eq]; decide

/-- Concrete witness: sum of unfiltered `1`-gap sizes over `2`-colored partitions of `3` is `12`. -/
theorem sumLeastGapWeight_const_two_true_three
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ (fun _ ↦ True) m ∧ 0 < (fun _ : ℕ ↦ 2) m}) :
    sumLeastGapWeight (fun _ ↦ 2) (fun _ ↦ True) hinf 1 zero_lt_one id 3 = 12 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hM : ∀ m ≥ 4, 3 < gapPrefixWeight (fun _ ↦ 2) (fun _ ↦ True) 1 m := fun m hm ↦ by
    have h4 : gapPrefixWeight (fun _ ↦ 2) (fun _ ↦ True) 1 4 = 12 := by
      rw [gapPrefixWeight_def]; decide
    have := gapPrefixWeight_mono (fun _ ↦ 2) (fun _ ↦ True) 1 hm; omega
  rw [natCast_sumLeastGapWeight_eq_sum ℤ _ _ _ _ _ _ 3 4 hM]
  have hg2 : gapPrefixWeight (fun _ ↦ 2) (fun _ ↦ True) 1 2 = 2 := by
    rw [gapPrefixWeight_def]; decide
  have hg3 : gapPrefixWeight (fun _ ↦ 2) (fun _ ↦ True) 1 3 = 6 := by
    rw [gapPrefixWeight_def]; decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ite_eq_right (by decide : ¬ (0 < (0 : ℕ) ∧ True ∧ 0 < 2)),
    ite_eq_left (by decide : 0 < (1 : ℕ) ∧ True ∧ 0 < 2),
    ite_eq_left (by decide : 0 < (2 : ℕ) ∧ True ∧ 0 < 2),
    ite_eq_left (by decide : 0 < (3 : ℕ) ∧ True ∧ 0 < 2), gapPrefixWeight_one, hg2, hg3]
  simp only [id_eq, shiftedWeightedPartitionCount, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
    ite_true, ite_false, Nat.reduceSub, weightedPartitionCount_const_two_small.1,
    weightedPartitionCount_const_two_small.2.1, weightedPartitionCount_const_two_small.2.2.2]
  norm_num

/-- Concrete witness: sum of odd-filtered `1`-gap sizes over `2`-colored partitions of `3` is
`14`. -/
theorem sumLeastGapWeight_const_two_odd_three
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ Odd m ∧ 0 < (fun _ : ℕ ↦ 2) m}) :
    sumLeastGapWeight (fun _ ↦ 2) Odd hinf 1 zero_lt_one id 3 = 14 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hM : ∀ m ≥ 4, 3 < gapPrefixWeight (fun _ ↦ 2) Odd 1 m := fun m hm ↦ by
    have h4 : gapPrefixWeight (fun _ ↦ 2) Odd 1 4 = 8 := by rw [gapPrefixWeight_def]; decide
    have := gapPrefixWeight_mono (fun _ ↦ 2) Odd 1 hm; omega
  rw [natCast_sumLeastGapWeight_eq_sum ℤ _ _ _ _ _ _ 3 4 hM]
  have hg3 : gapPrefixWeight (fun _ ↦ 2) Odd 1 3 = 2 := by rw [gapPrefixWeight_def]; decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ite_eq_right (by decide : ¬ (0 < (0 : ℕ) ∧ Odd 0 ∧ 0 < 2)),
    ite_eq_left (by decide : 0 < (1 : ℕ) ∧ Odd 1 ∧ 0 < 2),
    ite_eq_right (by decide : ¬ (0 < (2 : ℕ) ∧ Odd 2 ∧ 0 < 2)),
    ite_eq_left (by decide : 0 < (3 : ℕ) ∧ Odd 3 ∧ 0 < 2), gapPrefixWeight_one, hg3]
  simp only [id_eq, shiftedWeightedPartitionCount, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
    ite_true, ite_false, Nat.reduceSub, weightedPartitionCount_const_two_small.2.1,
    weightedPartitionCount_const_two_small.2.2.2]
  norm_num

/-- Concrete witness: sum of even-filtered `1`-gap sizes over `2`-colored partitions of `3` is
`20`. -/
theorem sumLeastGapWeight_const_two_even_three
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ Even m ∧ 0 < (fun _ : ℕ ↦ 2) m}) :
    sumLeastGapWeight (fun _ ↦ 2) Even hinf 1 zero_lt_one id 3 = 20 := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hM : ∀ m ≥ 3, 3 < gapPrefixWeight (fun _ ↦ 2) Even 1 m := fun m hm ↦ by
    have h3 : gapPrefixWeight (fun _ ↦ 2) Even 1 3 = 4 := by rw [gapPrefixWeight_def]; decide
    have := gapPrefixWeight_mono (fun _ ↦ 2) Even 1 hm; omega
  rw [natCast_sumLeastGapWeight_eq_sum ℤ _ _ _ _ _ _ 3 3 hM]
  have hg2 : gapPrefixWeight (fun _ ↦ 2) Even 1 2 = 0 := by rw [gapPrefixWeight_def]; decide
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, ite_eq_right (by decide : ¬ (0 < (0 : ℕ) ∧ Even 0 ∧ 0 < 2)),
    ite_eq_right (by decide : ¬ (0 < (1 : ℕ) ∧ Even 1 ∧ 0 < 2)),
    ite_eq_left (by decide : 0 < (2 : ℕ) ∧ Even 2 ∧ 0 < 2), hg2]
  simp only [id_eq, shiftedWeightedPartitionCount, Nat.reduceAdd, Nat.reduceMul, Nat.reduceLeDiff,
    ite_true, ite_false, Nat.reduceSub, weightedPartitionCount_const_two_small.2.2.2]
  norm_num

/-- Non-vacuity and separation witness: for `2`-colored partitions of `3`, unfiltered, odd, and
even minimal-excludant sums `12`, `14`, `20` are pairwise distinct, and `leastGap` distinguishes the
empty partition (`(1, 0)`) from `(1, 0) + (1, 1)` (`(2, 0)`). -/
theorem exists_distinct_leastGap_witness :
    ∃ (hT : Set.Infinite {m : ℕ | 0 < m ∧ (fun _ ↦ True) m ∧ 0 < (fun _ : ℕ ↦ 2) m})
      (hO : Set.Infinite {m : ℕ | 0 < m ∧ Odd m ∧ 0 < (fun _ : ℕ ↦ 2) m})
      (hE : Set.Infinite {m : ℕ | 0 < m ∧ Even m ∧ 0 < (fun _ : ℕ ↦ 2) m}),
      sumLeastGapWeight (fun _ ↦ 2) (fun _ ↦ True) hT 1 zero_lt_one id 3 ≠
        sumLeastGapWeight (fun _ ↦ 2) Odd hO 1 zero_lt_one id 3 ∧
      sumLeastGapWeight (fun _ ↦ 2) Odd hO 1 zero_lt_one id 3 ≠
        sumLeastGapWeight (fun _ ↦ 2) Even hE 1 zero_lt_one id 3 ∧
      ColoredPartition.leastGap (fun _ ↦ 2) (fun _ ↦ True) hT 1 zero_lt_one
        (ColoredPartition.empty _) = (1, 0) ∧
      ColoredPartition.leastGap (fun _ ↦ 2) (fun _ ↦ True) hT 1 zero_lt_one
        (((ColoredPartition.empty (fun _ ↦ 2)).insertPart 1 0 zero_lt_one (by decide)).insertPart
          1 1 zero_lt_one (by decide)) = (2, 0) := by
  refine ⟨Set.infinite_of_forall_exists_gt fun n ↦
      ⟨n + 1, ⟨Nat.succ_pos n, trivial, Nat.zero_lt_two⟩, Nat.lt_succ_self n⟩,
    Set.infinite_of_forall_exists_gt fun n ↦
      ⟨2 * n + 1, ⟨Nat.succ_pos _, ⟨n, rfl⟩, Nat.zero_lt_two⟩, by omega⟩,
    Set.infinite_of_forall_exists_gt fun n ↦
      ⟨2 * (n + 1), ⟨by omega, ⟨n + 1, by ring⟩, Nat.zero_lt_two⟩, by omega⟩, ?_, ?_, ?_, ?_⟩
  · rw [sumLeastGapWeight_const_two_true_three, sumLeastGapWeight_const_two_odd_three]; decide
  · rw [sumLeastGapWeight_const_two_odd_three, sumLeastGapWeight_const_two_even_three]; decide
  · rw [ColoredPartition.leastGap_eq_iff]
    exact ⟨zero_lt_one, trivial, by decide, by simp, fun j hj _ ↦ absurd hj (by omega),
      fun d hd ↦ absurd hd (by omega)⟩
  · rw [ColoredPartition.leastGap_eq_iff]
    refine ⟨by decide, trivial, by decide, by simp, fun j hj _ _ d hd ↦ ?_,
      fun d hd ↦ absurd hd (by omega)⟩
    obtain rfl : j = 1 := by omega
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp

end Combinatorics
