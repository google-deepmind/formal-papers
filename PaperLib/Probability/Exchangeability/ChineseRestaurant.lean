module

public import PaperLib.Probability.Exchangeability.Partition
public import PaperLib.Probability.Exchangeability.FiniteEPPF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Order.Partition.Finpartition

/-!
# Pitman--Yor Two-Parameter EPPF and Chinese Restaurant Process

This module formalizes the two-parameter Pitman--Yor exchangeable partition probability function
(EPPF) and its sequential Chinese restaurant process (CRP) construction, including parameter
admissibility, one-step projective consistency, the Ionescu--Tulcea path measure, exchangeability
of the induced random partition of $\mathbb{N}$, exact finite-dimensional restrictions, and
normalization.

## Main definitions

- `PaperLib.ProbabilityTheory.IsPitmanYorParams`: admissible Pitman--Yor parameter domain
  ($0 \le \alpha < 1$, $\theta > -\alpha$, or $\alpha < 0$, $\theta = -m\alpha$ with $m \ge 1$).
- `PaperLib.ProbabilityTheory.pitmanYorEPPF`: reduced two-parameter Pitman--Yor EPPF on cluster-size
  multisets.
- `PaperLib.ProbabilityTheory.crpOccupiedTables`, `PaperLib.ProbabilityTheory.crpTableCount`,
  `PaperLib.ProbabilityTheory.crpNextTable`, `PaperLib.ProbabilityTheory.IsCrpValidPrefix`,
  `PaperLib.ProbabilityTheory.crpTableWeights`, `PaperLib.ProbabilityTheory.crpTablePMF`,
  `PaperLib.ProbabilityTheory.crpTableKernel`:
  sequential Chinese restaurant seating statistics, prefix validity, predictive transition weights,
  PMF, and Markov kernel.
- `PaperLib.ProbabilityTheory.crpPathMeasure`,
  `PaperLib.ProbabilityTheory.chineseRestaurantMeasure`: Ionescu--Tulcea path measure and induced
  random partition measure on `Setoid ℕ`.

## Main results

- `PaperLib.ProbabilityTheory.pitmanYorEPPF_nonneg`,
  `PaperLib.ProbabilityTheory.pitmanYorEPPF_eq_zero_of_lt`,
  `PaperLib.ProbabilityTheory.pitmanYorEPPF_consistency`: nonnegativity, vanishing above $m$ blocks
  in the negative-discount regime, and one-step projective EPPF consistency.
- `PaperLib.ProbabilityTheory.sum_crpTableCount`,
  `PaperLib.ProbabilityTheory.toReal_crpTableWeights_of_valid`,
  `PaperLib.ProbabilityTheory.toReal_crpTablePMF_of_valid`,
  `PaperLib.ProbabilityTheory.crpTableKernel_real_apply_singleton_of_valid`:
  total-customer occupancy sum and piecewise predictive weight, PMF, and singleton kernel formulas.
- `PaperLib.ProbabilityTheory.map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF`,
  `PaperLib.ProbabilityTheory.sum_setPartitionCount_mul_pitmanYorEPPF_eq_one`: exact identification
  of all finite restrictions with `PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF` and
  EPPF normalization.
- `PaperLib.ProbabilityTheory.isExchangeablePartition_chineseRestaurantMeasure`,
  `PaperLib.ProbabilityTheory.chineseRestaurantMeasure_card_parts_three`: exchangeability of the
  CRP partition law and exact $n = 3$ cluster-count probabilities.

## References

- J. Pitman, *Exchangeable and partially exchangeable random partitions*, Probab. Theory Related
  Fields 102 (1995), 145–158. DOI: 10.1007/bf01213386.
- J. Pitman and M. Yor, *The two-parameter Poisson–Dirichlet distribution derived from a stable
  subordinator*, Ann. Probab. 25 (1997), 855–900. DOI: 10.1214/aop/1024404422.
- O. Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Probability and Its
  Applications, Springer, New York, 2005. DOI: 10.1007/0-387-28861-9.
- J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  Berlin, 2006. DOI: 10.1007/b11601500.
* Theodore Zhu, *The distribution of the number of distinct values in a finite exchangeable
  sequence*, arXiv:2103.07518 (2021) (source licensed under CC BY 4.0).
-/

public section

open _root_.ProbabilityTheory Filter MeasureTheory Preorder

open scoped BigOperators ENNReal PaperLib.Finpartition Finset Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pitman--Yor two-parameter family and reduced EPPF -/

/-- Valid parameter pairs $(\alpha, \theta)$ for the Pitman--Yor two-parameter Chinese restaurant
process: either $0 \le \alpha < 1$ with $\theta > -\alpha$, or $\alpha < 0$ with $\theta = -m\alpha$
for some $m \ge 1$. -/
def IsPitmanYorParams (α θ : ℝ) : Prop :=
  (0 ≤ α ∧ α < 1 ∧ -α < θ) ∨ (α < 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ θ = -(m : ℝ) * α)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.IsPitmanYorParams`. -/
theorem isPitmanYorParams_def (α θ : ℝ) :
    IsPitmanYorParams α θ =
      ((0 ≤ α ∧ α < 1 ∧ -α < θ) ∨ (α < 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ θ = -(m : ℝ) * α)) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsPitmanYorParams`. -/
@[grind =]
theorem isPitmanYorParams_iff {α θ : ℝ} :
    IsPitmanYorParams α θ ↔
      (0 ≤ α ∧ α < 1 ∧ -α < θ) ∨ (α < 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ θ = -(m : ℝ) * α) :=
  Iff.rfl

/-- Under `PaperLib.ProbabilityTheory.IsPitmanYorParams α θ`, the discount parameter satisfies
$\alpha < 1$. -/
theorem isPitmanYorParams_lt_one {α θ : ℝ} (h : IsPitmanYorParams α θ) : α < 1 := by
  rcases h with ⟨_, hα, _⟩ | ⟨hα, _⟩ <;> linarith

private lemma isPitmanYorParams_one_sub_add_pos {α θ : ℝ} (h : IsPitmanYorParams α θ) (r : ℕ) :
    0 < 1 - α + (r : ℝ) := by
  linarith [isPitmanYorParams_lt_one h, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

/-- Under `PaperLib.ProbabilityTheory.IsPitmanYorParams α θ`, $\theta + t > 0$ for every positive
natural number $t \ge 1$. -/
theorem isPitmanYorParams_add_nat_pos {α θ : ℝ} (h : IsPitmanYorParams α θ) {t : ℕ}
    (ht : 1 ≤ t) : 0 < θ + (t : ℝ) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rcases h with ⟨_, hα, hθ⟩ | ⟨hα, m, hm, rfl⟩
  · linarith
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith

private lemma isPitmanYorParams_add_mul_pos_of_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hθ : -α < θ)
    {k : ℕ} (hk : 1 ≤ k) : 0 < θ + (k : ℝ) * α := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Pitman--Yor two-parameter exchangeable partition probability function $p_{\alpha,\theta}$
evaluated on a multiset of cluster sizes `parts` (with $n = \mathrm{parts.sum}$ and
$k = \mathrm{parts.card}$), using the reduced formula with the initial $\theta$ factor canceled so
$\theta = 0$ has no $0/0$ indeterminacy. -/
noncomputable def pitmanYorEPPF (α θ : ℝ) (parts : Multiset ℕ) : ℝ :=
  ((∏ i ∈ Finset.Ico 1 parts.card, (θ + (i : ℝ) * α)) *
      (parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod) /
    (∏ t ∈ Finset.Ico 1 parts.sum, (θ + (t : ℝ)))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pitmanYorEPPF`. -/
theorem pitmanYorEPPF_def (α θ : ℝ) (parts : Multiset ℕ) :
    pitmanYorEPPF α θ parts =
      ((∏ i ∈ Finset.Ico 1 parts.card, (θ + (i : ℝ) * α)) *
          (parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod) /
        (∏ t ∈ Finset.Ico 1 parts.sum, (θ + (t : ℝ))) := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.pitmanYorEPPF` on the empty multiset. -/
@[simp] theorem pitmanYorEPPF_zero (α θ : ℝ) : pitmanYorEPPF α θ 0 = 1 := by
  simp [pitmanYorEPPF_def]

/-- Evaluation of `PaperLib.ProbabilityTheory.pitmanYorEPPF` on the single-block partition `{1}`. -/
@[simp] theorem pitmanYorEPPF_singleton_one (α θ : ℝ) : pitmanYorEPPF α θ {1} = 1 := by
  simp [pitmanYorEPPF_def]

/-- Under `PaperLib.ProbabilityTheory.IsPitmanYorParams α θ`,
`PaperLib.ProbabilityTheory.pitmanYorEPPF α θ parts` is nonnegative for every multiset `parts`. -/
theorem pitmanYorEPPF_nonneg {α θ : ℝ} (h : IsPitmanYorParams α θ) (parts : Multiset ℕ) :
    0 ≤ pitmanYorEPPF α θ parts := by
  rw [pitmanYorEPPF_def]
  refine div_nonneg (mul_nonneg ?_ ?_) ?_
  · rcases h with ⟨hα0, _, hθ⟩ | ⟨hα, m, hm, rfl⟩
    · exact Finset.prod_nonneg fun _ hi ↦
        (isPitmanYorParams_add_mul_pos_of_nonneg hα0 hθ (Finset.mem_Ico.mp hi).1).le
    · by_cases hcard : m < parts.card
      · rw [Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hm, hcard⟩) (by ring)]
      · refine Finset.prod_nonneg fun i hi ↦ ?_
        have hi_lt : (i : ℝ) < (m : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hi).2.trans_le (not_lt.mp hcard)
        nlinarith
  · exact Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨s, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Finset.prod_nonneg fun r _ ↦ (isPitmanYorParams_one_sub_add_pos h r).le
  · exact Finset.prod_nonneg fun _ ht ↦
      (isPitmanYorParams_add_nat_pos h (Finset.mem_Ico.mp ht).1).le

/-- In the negative-discount regime $\theta = -m\alpha$ ($m \ge 1$), the Pitman--Yor EPPF vanishes
whenever the number of blocks exceeds $m$. -/
theorem pitmanYorEPPF_eq_zero_of_lt {α θ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hθ : θ = -(m : ℝ) * α)
    {parts : Multiset ℕ} (hcard : m < parts.card) :
    pitmanYorEPPF α θ parts = 0 := by
  rw [pitmanYorEPPF_def,
    Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨hm, hcard⟩) (by rw [hθ]; ring), zero_mul, zero_div]

private lemma prod_Ico_add_nat_ne_zero {α θ : ℝ} (h : IsPitmanYorParams α θ) (n : ℕ) :
    (∏ t ∈ Finset.Ico 1 n, (θ + (t : ℝ))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ ht ↦
    (isPitmanYorParams_add_nat_pos h (Finset.mem_Ico.mp ht).1).ne'

private lemma multiset_card_le_sum_of_pos (l : Multiset ℕ) (hl : ∀ s ∈ l, 1 ≤ s) :
    l.card ≤ l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a q ih =>
    have := hl a (Multiset.mem_cons_self a q)
    have := ih fun s hs ↦ hl s (Multiset.mem_cons_of_mem hs)
    rw [Multiset.card_cons, Multiset.sum_cons]; omega

private lemma pitmanYorEPPF_insertOne {α θ : ℝ} (h : IsPitmanYorParams α θ) {n : ℕ} (hn : 1 ≤ n)
    (p : Nat.Partition n) :
    pitmanYorEPPF α θ (Nat.Partition.insertOne p).parts =
      ((θ + (p.parts.card : ℝ) * α) / (θ + (n : ℝ))) * pitmanYorEPPF α θ p.parts := by
  have hk : 1 ≤ p.parts.card := by
    by_contra! hk0
    have hsum0 := p.parts_sum
    rw [Multiset.card_eq_zero.mp (Nat.lt_one_iff.mp hk0), Multiset.sum_zero] at hsum0
    omega
  have hden1 := (isPitmanYorParams_add_nat_pos h hn).ne'
  have hden2 := prod_Ico_add_nat_ne_zero h n
  rw [pitmanYorEPPF_def, pitmanYorEPPF_def, Nat.Partition.parts_insertOne,
    Multiset.card_cons, Multiset.sum_cons, p.parts_sum, add_comm 1 n,
    Finset.prod_Ico_succ_top hk, Finset.prod_Ico_succ_top hn, Multiset.map_cons, Multiset.prod_cons]
  simp only [tsub_self, Finset.prod_range_zero, one_mul]
  let A := ∏ i ∈ Finset.Ico 1 p.parts.card, (θ + (i : ℝ) * α)
  let S := (p.parts.map fun s ↦ ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))).prod
  let D := ∏ t ∈ Finset.Ico 1 n, (θ + (t : ℝ))
  change A * (θ + (p.parts.card : ℝ) * α) * S / (D * (θ + (n : ℝ))) =
    (θ + (p.parts.card : ℝ) * α) / (θ + (n : ℝ)) * (A * S / D)
  field_simp [hden1, hden2]

private lemma pitmanYorEPPF_succPart {α θ : ℝ} (h : IsPitmanYorParams α θ) {n : ℕ}
    (p : Nat.Partition n) {s : ℕ} (hs : s ∈ p.parts) :
    pitmanYorEPPF α θ (Nat.Partition.succPart p s).parts =
      (((s : ℝ) - α) / (θ + (n : ℝ))) * pitmanYorEPPF α θ p.parts := by
  have hspos : 1 ≤ s := p.parts_pos hs
  have hn : 1 ≤ n := by rw [← p.parts_sum]; exact hspos.trans (Multiset.le_sum_of_mem hs)
  have hk : 1 ≤ p.parts.card := Multiset.card_pos.mpr fun h0 ↦ by
    rw [h0] at hs; exact Multiset.notMem_zero s hs
  have hden1 := (isPitmanYorParams_add_nat_pos h hn).ne'
  have hden2 := prod_Ico_add_nat_ne_zero h n
  have hcard : (Nat.Partition.succPart p s).parts.card = p.parts.card := by
    rw [Nat.Partition.parts_succPart_of_mem hs, Multiset.card_cons, Multiset.card_erase_of_mem hs]
    exact Nat.sub_add_cancel hk
  have hrange : s = (s - 1) + 1 := by omega
  have hprod_s : (∏ r ∈ Finset.range ((s + 1) - 1), (1 - α + (r : ℝ))) =
      ((s : ℝ) - α) * ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ)) := by
    rw [Nat.add_sub_cancel, hrange, Finset.prod_range_succ, ← hrange,
      show ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 by rw [Nat.cast_sub hspos, Nat.cast_one]]
    ring
  have hparts_prod :
      ((p.parts.map fun x ↦ ∏ r ∈ Finset.range (x - 1), (1 - α + (r : ℝ))).prod) =
        (∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))) *
          ((p.parts.erase s).map fun x ↦
            ∏ r ∈ Finset.range (x - 1), (1 - α + (r : ℝ))).prod := by
    nth_rw 1 [← Multiset.cons_erase hs, Multiset.map_cons, Multiset.prod_cons]
  rw [pitmanYorEPPF_def, pitmanYorEPPF_def, hcard, (Nat.Partition.succPart p s).parts_sum,
    p.parts_sum, Finset.prod_Ico_succ_top hn, Nat.Partition.parts_succPart_of_mem hs,
    Multiset.map_cons, Multiset.prod_cons, hprod_s, hparts_prod]
  let A := ∏ i ∈ Finset.Ico 1 p.parts.card, (θ + (i : ℝ) * α)
  let R := ∏ r ∈ Finset.range (s - 1), (1 - α + (r : ℝ))
  let E := ((p.parts.erase s).map fun x ↦ ∏ r ∈ Finset.range (x - 1), (1 - α + (r : ℝ))).prod
  let D := ∏ t ∈ Finset.Ico 1 n, (θ + (t : ℝ))
  change A * (((s : ℝ) - α) * R * E) / (D * (θ + (n : ℝ))) =
    (((s : ℝ) - α) / (θ + (n : ℝ))) * (A * (R * E) / D)
  field_simp [hden1, hden2]

/-- **Pitman--Yor EPPF consistency**: for every integer partition `p : Nat.Partition n` and valid
parameters `IsPitmanYorParams α θ`, `pitmanYorEPPF α θ` satisfies the finite EPPF consistency
recurrence. -/
theorem pitmanYorEPPF_consistency {α θ : ℝ} (h : IsPitmanYorParams α θ) {n : ℕ}
    (p : Nat.Partition n) :
    pitmanYorEPPF α θ p.parts =
      pitmanYorEPPF α θ (Nat.Partition.insertOne p).parts +
        (p.parts.map fun s ↦ pitmanYorEPPF α θ (Nat.Partition.succPart p s).parts).sum := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun s hs ↦ by
      have hspos := p.parts_pos hs
      have hsle : s ≤ p.parts.sum := Multiset.le_sum_of_mem hs
      rw [p.parts_sum] at hsle; omega
    rw [h0, Nat.Partition.parts_insertOne, h0, Multiset.map_zero, Multiset.sum_zero, add_zero,
      pitmanYorEPPF_zero]
    simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hden1 := (isPitmanYorParams_add_nat_pos h hn).ne'
    have hmap : (p.parts.map fun s ↦ pitmanYorEPPF α θ (Nat.Partition.succPart p s).parts) =
        p.parts.map fun s : ℕ ↦ (((s : ℝ) - α) / (θ + (n : ℝ))) * pitmanYorEPPF α θ p.parts :=
      Multiset.map_congr rfl fun s hs ↦ pitmanYorEPPF_succPart h p hs
    have hlin : ∀ m : Multiset ℕ, (m.map fun s : ℕ ↦
        (((s : ℝ) - α) / (θ + (n : ℝ))) * pitmanYorEPPF α θ p.parts).sum =
        (((m.sum : ℝ) - (m.card : ℝ) * α) / (θ + (n : ℝ))) * pitmanYorEPPF α θ p.parts := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a l ihl =>
        rw [Multiset.map_cons, Multiset.sum_cons, ihl, Multiset.sum_cons, Multiset.card_cons]
        push_cast; ring
    rw [pitmanYorEPPF_insertOne h hn p, hmap, hlin, p.parts_sum]
    field_simp [hden1]; ring

/-! ### 2. Chinese restaurant process construction and finite restrictions -/

/-- Set of occupied table labels appearing in prefix assignment `x : (Finset.Iic n) → ℕ`. -/
def crpOccupiedTables {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) : Finset ℕ := Finset.univ.image x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crpOccupiedTables`. -/
theorem crpOccupiedTables_def {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpOccupiedTables x = Finset.univ.image x := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.crpOccupiedTables`:
$t \in T_n(x)$ if and only if some customer $i \le n$ sits at table $t$. -/
theorem mem_crpOccupiedTables_iff {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} {t : ℕ} :
    t ∈ crpOccupiedTables x ↔ ∃ i : Finset.Iic n, x i = t := by
  simp [crpOccupiedTables_def]

/-- Every customer's table label belongs to `PaperLib.ProbabilityTheory.crpOccupiedTables`. -/
theorem apply_mem_crpOccupiedTables {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (i : Finset.Iic n) :
    x i ∈ crpOccupiedTables x :=
  Finset.mem_image_of_mem x (Finset.mem_univ i)

/-- The occupied table set `PaperLib.ProbabilityTheory.crpOccupiedTables x` is always nonempty. -/
theorem crpOccupiedTables_nonempty {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    (crpOccupiedTables x).Nonempty :=
  ⟨x ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩, apply_mem_crpOccupiedTables x _⟩

/-- At least one table is occupied after $n + 1$ customers. -/
theorem card_crpOccupiedTables_pos {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    1 ≤ (crpOccupiedTables x).card :=
  Finset.card_pos.mpr (crpOccupiedTables_nonempty x)

/-- At most $n + 1$ tables are occupied after $n + 1$ customers. -/
theorem card_crpOccupiedTables_le {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    (crpOccupiedTables x).card ≤ n + 1 := by
  simpa [crpOccupiedTables_def, Fintype.card_coe, Nat.card_Iic] using
    (Finset.card_image_le (f := x) (s := (Finset.univ : Finset (Finset.Iic n))))

/-- Number of customers in `Finset.Iic n` seated at table `t` under assignment `x`. -/
def crpTableCount {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (t : ℕ) : ℕ :=
  #{i : Finset.Iic n | x i = t}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crpTableCount`. -/
theorem crpTableCount_def {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (t : ℕ) :
    crpTableCount x t = #{i : Finset.Iic n | x i = t} := by rfl

/-- A table has positive occupancy count if and only if it belongs to
`PaperLib.ProbabilityTheory.crpOccupiedTables`. -/
theorem crpTableCount_pos_iff {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} {t : ℕ} :
    1 ≤ crpTableCount x t ↔ t ∈ crpOccupiedTables x := by
  simp [crpTableCount_def, crpOccupiedTables_def, Finset.Nonempty]

/-- A table has occupancy count zero if and only if it is not occupied. -/
theorem crpTableCount_eq_zero_iff {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} {t : ℕ} :
    crpTableCount x t = 0 ↔ t ∉ crpOccupiedTables x := by
  rw [← crpTableCount_pos_iff, not_le, Nat.lt_one_iff]

/-- Every table occupancy count is bounded by $n + 1$. -/
theorem crpTableCount_le {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (t : ℕ) :
    crpTableCount x t ≤ n + 1 := by
  simpa [crpTableCount_def, Fintype.card_coe, Nat.card_Iic] using
    (Finset.card_filter_le (Finset.univ : Finset (Finset.Iic n)) fun i ↦ x i = t)

/-- Fresh table index chosen when opening a new table after prefix `x`. -/
def crpNextTable {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) : ℕ :=
  (crpOccupiedTables x).max'
    ⟨x ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩ + 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crpNextTable`. -/
theorem crpNextTable_def {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpNextTable x = (crpOccupiedTables x).max' (crpOccupiedTables_nonempty x) + 1 := by rfl

/-- Every occupied table label is strictly less than `PaperLib.ProbabilityTheory.crpNextTable x`. -/
theorem lt_crpNextTable_of_mem {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} {t : ℕ}
    (ht : t ∈ crpOccupiedTables x) : t < crpNextTable x := by
  have hle := Finset.le_max' (crpOccupiedTables x) t ht
  rw [crpNextTable_def]; omega

/-- Every customer's table label in prefix `x` is strictly less than
`PaperLib.ProbabilityTheory.crpNextTable x`. -/
theorem apply_lt_crpNextTable {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (i : Finset.Iic n) :
    x i < crpNextTable x :=
  lt_crpNextTable_of_mem (apply_mem_crpOccupiedTables x i)

/-- The fresh table label `PaperLib.ProbabilityTheory.crpNextTable x` is never already occupied. -/
theorem crpNextTable_notMem {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpNextTable x ∉ crpOccupiedTables x := fun hmem ↦
  (lt_crpNextTable_of_mem hmem).false

/-- The fresh table label `PaperLib.ProbabilityTheory.crpNextTable x` has occupancy count `0`. -/
theorem crpTableCount_crpNextTable {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpTableCount x (crpNextTable x) = 0 :=
  crpTableCount_eq_zero_iff.mpr (crpNextTable_notMem x)

/-- The fresh table label `PaperLib.ProbabilityTheory.crpNextTable x` is at least `1`. -/
theorem crpNextTable_pos {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) : 1 ≤ crpNextTable x := by
  rw [crpNextTable_def]; omega

/-- Adjoining `PaperLib.ProbabilityTheory.crpNextTable x` increases occupied table count by `1`. -/
theorem card_insert_crpNextTable {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    (insert (crpNextTable x) (crpOccupiedTables x)).card = (crpOccupiedTables x).card + 1 :=
  Finset.card_insert_of_notMem (crpNextTable_notMem x)

/-- Total-customer identity: the occupancy counts over all occupied tables sum to $n + 1$. -/
theorem sum_crpTableCount {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    ∑ t ∈ crpOccupiedTables x, crpTableCount x t = n + 1 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset.Iic n)))
    (t := crpOccupiedTables x) (g := x) (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))
    (fun _ ↦ (1 : ℕ))
  simpa only [crpTableCount, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_coe, Nat.card_Iic] using hfib

/-- Base case $n = 0$ for `PaperLib.ProbabilityTheory.crpOccupiedTables`. -/
theorem crpOccupiedTables_zero (x : Π _ : Finset.Iic 0, ℕ) :
    crpOccupiedTables x = {x ⟨0, Finset.mem_Iic.mpr le_rfl⟩} := by
  ext t
  simp only [mem_crpOccupiedTables_iff, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ht ↦ ⟨⟨0, Finset.mem_Iic.mpr le_rfl⟩, ht.symm⟩⟩
  have hi0 : i = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
    Subtype.ext (Nat.le_zero.mp (Finset.mem_Iic.mp i.property))
  exact hi ▸ congrArg x hi0

/-- Base case $n = 0$ for the cardinality of `PaperLib.ProbabilityTheory.crpOccupiedTables`. -/
theorem card_crpOccupiedTables_zero (x : Π _ : Finset.Iic 0, ℕ) :
    (crpOccupiedTables x).card = 1 := by
  rw [crpOccupiedTables_zero, Finset.card_singleton]

/-- Base case $n = 0$ for `PaperLib.ProbabilityTheory.crpTableCount`. -/
theorem crpTableCount_zero (x : Π _ : Finset.Iic 0, ℕ) (t : ℕ) :
    crpTableCount x t = if x ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = t then 1 else 0 := by
  by_cases ht : x ⟨0, Finset.mem_Iic.mpr le_rfl⟩ = t
  · simp only [ht, ite_true]
    have hsum := sum_crpTableCount x
    rw [crpOccupiedTables_zero, Finset.sum_singleton, ht] at hsum
    exact hsum
  · simp only [ht, ite_false, crpTableCount_eq_zero_iff, crpOccupiedTables_zero,
      Finset.mem_singleton]
    exact Ne.symm ht

/-- Base case $n = 0$ for `PaperLib.ProbabilityTheory.crpNextTable`. -/
theorem crpNextTable_zero (x : Π _ : Finset.Iic 0, ℕ) :
    crpNextTable x = x ⟨0, Finset.mem_Iic.mpr le_rfl⟩ + 1 := by
  simp [crpNextTable_def, crpOccupiedTables_zero]

/-- Prefix validity predicate for the Pitman--Yor predictive transition rule at step `n`:
the denominator `(n + 1 : ℝ) + θ` is strictly positive, `α ≤ 1`, and the new-table numerator
`θ + |T_n(x)| * α` is nonnegative. -/
def IsCrpValidPrefix (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) : Prop :=
  0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧ 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α

/-- Unfolding formula for `PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem isCrpValidPrefix_def (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    IsCrpValidPrefix α θ x =
      (0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧ 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α) := by
  rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem isCrpValidPrefix_iff {α θ : ℝ} {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} :
    IsCrpValidPrefix α θ x ↔
      0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧ 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α := by
  rfl

/-- Under the positive-discount Pitman--Yor regime ($0 \le \alpha < 1$, $\theta > -\alpha$), every
prefix `x` is valid with strictly positive new-table weight numerator
$\theta + \lvert T_n(x) \rvert \alpha \ge \theta + \alpha > 0$. -/
theorem theta_add_card_mul_pos_of_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hθ : -α < θ)
    {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    0 < θ + ((crpOccupiedTables x).card : ℝ) * α :=
  isPitmanYorParams_add_mul_pos_of_nonneg hα0 hθ (card_crpOccupiedTables_pos x)

/-- Under the positive-discount Pitman--Yor regime ($0 \le \alpha < 1$, $\theta > -\alpha$), every
prefix `x` satisfies `PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem isCrpValidPrefix_of_nonneg {α θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    IsCrpValidPrefix α θ x :=
  ⟨by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], hα1.le,
    (theta_add_card_mul_pos_of_nonneg hα0 hθ x).le⟩

/-- In the negative-discount Pitman--Yor regime ($\alpha < 0$, $\theta = -m\alpha$ with $m \ge 1$),
`θ + |T_n(x)| * α = (m - |T_n(x)|) * (-α)`. -/
theorem theta_add_card_mul_eq_of_neg {α θ : ℝ} {m : ℕ} (hθ : θ = -(m : ℝ) * α)
    {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    θ + ((crpOccupiedTables x).card : ℝ) * α =
      ((m : ℝ) - ((crpOccupiedTables x).card : ℝ)) * (-α) := by
  rw [hθ]; ring

/-- In the negative-discount Pitman--Yor regime ($\alpha < 0$, $\theta = -m\alpha$ with $m \ge 1$),
a prefix `x` is valid if and only if at most $m$ tables are occupied. -/
theorem isCrpValidPrefix_iff_of_neg {α θ : ℝ} {m : ℕ} (hα : α < 0) (hm : 1 ≤ m)
    (hθ : θ = -(m : ℝ) * α) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    IsCrpValidPrefix α θ x ↔ (crpOccupiedTables x).card ≤ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < (n + 1 : ℝ) + θ := by
    have hpos := isPitmanYorParams_add_nat_pos (Or.inr ⟨hα, m, hm, hθ⟩) (t := n + 1) (by omega)
    push_cast at hpos ⊢; linarith
  rw [isCrpValidPrefix_iff, theta_add_card_mul_eq_of_neg hθ]
  refine ⟨fun ⟨_, _, hnn⟩ ↦ ?_, fun hle ↦ ⟨hden, by linarith, ?_⟩⟩
  · have hsub : 0 ≤ (m : ℝ) - ((crpOccupiedTables x).card : ℝ) :=
      nonneg_of_mul_nonneg_left hnn (by linarith)
    exact_mod_cast (by linarith : ((crpOccupiedTables x).card : ℝ) ≤ (m : ℝ))
  · have hleR : ((crpOccupiedTables x).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
    exact mul_nonneg (by linarith) (by linarith)

/-- Unnormalized extended-real transition weights for the Pitman--Yor Chinese restaurant process
at prefix `x : (Finset.Iic n) → ℕ`. -/
noncomputable def crpTableWeights (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    ℕ → ℝ≥0∞ := fun t ↦
  if t ∈ crpOccupiedTables x then
    ENNReal.ofReal (((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ))
  else if t = crpNextTable x then
    ENNReal.ofReal ((θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ))
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crpTableWeights`. -/
theorem crpTableWeights_def (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) (t : ℕ) :
    crpTableWeights α θ x t =
      if t ∈ crpOccupiedTables x then
        ENNReal.ofReal (((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ))
      else if t = crpNextTable x then
        ENNReal.ofReal ((θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ))
      else 0 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.crpTableWeights` at occupied $t \in T_n(x)$. -/
theorem crpTableWeights_of_mem (α θ : ℝ) {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} {t : ℕ}
    (ht : t ∈ crpOccupiedTables x) :
    crpTableWeights α θ x t =
      ENNReal.ofReal (((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ)) := by
  simp [crpTableWeights_def, ht]

/-- Evaluation of `PaperLib.ProbabilityTheory.crpTableWeights` at the fresh table
`PaperLib.ProbabilityTheory.crpNextTable x`. -/
theorem crpTableWeights_next (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpTableWeights α θ x (crpNextTable x) =
      ENNReal.ofReal ((θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ)) := by
  simp [crpTableWeights_def, crpNextTable_notMem x]

/-- Vanishing of `PaperLib.ProbabilityTheory.crpTableWeights` outside
$T_n(x) \cup \{m_n(x)\}$. -/
theorem crpTableWeights_of_notMem (α θ : ℝ) {n : ℕ} {x : Π _ : Finset.Iic n, ℕ} {t : ℕ}
    (ht : t ∉ crpOccupiedTables x) (ht_next : t ≠ crpNextTable x) :
    crpTableWeights α θ x t = 0 := by
  simp [crpTableWeights_def, ht, ht_next]

/-- Under `PaperLib.ProbabilityTheory.IsCrpValidPrefix α θ x`, the real-valued transition weight at
every occupied table $t \in T_n(x)$ is nonnegative. -/
theorem crpTableWeight_real_nonneg_of_mem {α θ : ℝ} {n : ℕ} {x : Π _ : Finset.Iic n, ℕ}
    (hx : IsCrpValidPrefix α θ x) {t : ℕ} (ht : t ∈ crpOccupiedTables x) :
    0 ≤ ((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ) := by
  have h1 : (1 : ℝ) ≤ (crpTableCount x t : ℝ) := by
    exact_mod_cast crpTableCount_pos_iff.mpr ht
  exact div_nonneg (by linarith [hx.2.1]) hx.1.le

/-- Real-valued piecewise evaluation of `PaperLib.ProbabilityTheory.crpTableWeights` under
`PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem toReal_crpTableWeights_of_valid {α θ : ℝ} {n : ℕ} {x : Π _ : Finset.Iic n, ℕ}
    (hx : IsCrpValidPrefix α θ x) (t : ℕ) :
    (crpTableWeights α θ x t).toReal =
      if t ∈ crpOccupiedTables x then ((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ)
      else if t = crpNextTable x then
        (θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ)
      else 0 := by
  by_cases ht : t ∈ crpOccupiedTables x
  · simp only [ht, ite_true]
    rw [crpTableWeights_of_mem α θ ht,
      ENNReal.toReal_ofReal (crpTableWeight_real_nonneg_of_mem hx ht)]
  · by_cases hnext : t = crpNextTable x
    · subst hnext
      simp only [ht, ite_false, ite_true]
      rw [crpTableWeights_next, ENNReal.toReal_ofReal (div_nonneg hx.2.2 hx.1.le)]
    · simp only [ht, hnext, ite_false]
      rw [crpTableWeights_of_notMem α θ ht hnext, ENNReal.toReal_zero]

/-- The real-valued Pitman--Yor predictive transition weights sum to `1` over
$T_n(x) \cup \{m_n(x)\}$ whenever $n + 1 + \theta \ne 0$. -/
theorem sum_crpTableWeights_real_eq_one {α θ : ℝ} {n : ℕ} (x : Π _ : Finset.Iic n, ℕ)
    (hden : (n + 1 : ℝ) + θ ≠ 0) :
    (∑ t ∈ crpOccupiedTables x, ((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ)) +
      (θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ) = 1 := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
    sum_crpTableCount x, Nat.cast_add, Nat.cast_one]
  field_simp [hden]; ring

/-- The transition weights `PaperLib.ProbabilityTheory.crpTableWeights` sum to `1` over the
occupied tables plus `crpNextTable x` whenever the denominator and parameter signs are valid. -/
lemma crpTableWeights_sum_eq_one {α θ : ℝ} {n : ℕ} (x : Π _ : Finset.Iic n, ℕ)
    (hden : 0 < (n + 1 : ℝ) + θ) (hα : α ≤ 1)
    (hnew : 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α) :
    ∑ t ∈ insert (crpNextTable x) (crpOccupiedTables x), crpTableWeights α θ x t = 1 := by
  have hnot := crpNextTable_notMem x
  have hnn : ∀ t ∈ crpOccupiedTables x,
      0 ≤ ((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ) := fun t ht ↦
    crpTableWeight_real_nonneg_of_mem ⟨hden, hα, hnew⟩ ht
  have hold : ∑ t ∈ crpOccupiedTables x, crpTableWeights α θ x t =
      ∑ t ∈ crpOccupiedTables x,
        ENNReal.ofReal (((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ)) :=
    Finset.sum_congr rfl fun t ht ↦ crpTableWeights_of_mem α θ ht
  rw [Finset.sum_insert hnot, crpTableWeights_next, hold, ← ENNReal.ofReal_sum_of_nonneg hnn,
    ← ENNReal.ofReal_add (div_nonneg hnew hden.le) (Finset.sum_nonneg hnn),
    add_comm, sum_crpTableWeights_real_eq_one x hden.ne', ENNReal.ofReal_one]

/-- One-step predictive probability mass function on `ℕ` for customer `n + 1` given prefix `x`,
falling back to `PMF.pure 0` outside the nonnegative-weight domain. -/
noncomputable def crpTablePMF (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) : PMF ℕ :=
  if h : 0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧ 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α then
    PMF.ofFinset (crpTableWeights α θ x) (insert (crpNextTable x) (crpOccupiedTables x))
      (crpTableWeights_sum_eq_one x h.1 h.2.1 h.2.2) fun t ht ↦ by
        simp only [Finset.mem_insert, not_or] at ht; simp [crpTableWeights, ht.1, ht.2]
  else PMF.pure 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crpTablePMF`. -/
theorem crpTablePMF_def (α θ : ℝ) {n : ℕ} (x : Π _ : Finset.Iic n, ℕ) :
    crpTablePMF α θ x =
      if h : 0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧ 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α then
        PMF.ofFinset (crpTableWeights α θ x) (insert (crpNextTable x) (crpOccupiedTables x))
          (crpTableWeights_sum_eq_one x h.1 h.2.1 h.2.2) fun t ht ↦ by
            simp only [Finset.mem_insert, not_or] at ht; simp [crpTableWeights, ht.1, ht.2]
      else PMF.pure 0 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.crpTablePMF` under
`PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem crpTablePMF_apply_of_valid {α θ : ℝ} {n : ℕ} {x : Π _ : Finset.Iic n, ℕ}
    (hx : IsCrpValidPrefix α θ x) (t : ℕ) :
    crpTablePMF α θ x t = crpTableWeights α θ x t := by
  have hx' : 0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧ 0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α :=
    isCrpValidPrefix_iff.mp hx
  simp [crpTablePMF_def, hx']

/-- Fallback evaluation of `PaperLib.ProbabilityTheory.crpTablePMF` when
`PaperLib.ProbabilityTheory.IsCrpValidPrefix` fails. -/
theorem crpTablePMF_eq_pure_of_not_valid {α θ : ℝ} {n : ℕ} {x : Π _ : Finset.Iic n, ℕ}
    (hx : ¬ IsCrpValidPrefix α θ x) :
    crpTablePMF α θ x = PMF.pure 0 := by
  have hx' : ¬ (0 < (n + 1 : ℝ) + θ ∧ α ≤ 1 ∧
      0 ≤ θ + ((crpOccupiedTables x).card : ℝ) * α) := fun h ↦
    hx (isCrpValidPrefix_iff.mpr h)
  simp [crpTablePMF_def, hx']

/-- Real-valued piecewise evaluation of `PaperLib.ProbabilityTheory.crpTablePMF` under
`PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem toReal_crpTablePMF_of_valid {α θ : ℝ} {n : ℕ} {x : Π _ : Finset.Iic n, ℕ}
    (hx : IsCrpValidPrefix α θ x) (t : ℕ) :
    (crpTablePMF α θ x t).toReal =
      if t ∈ crpOccupiedTables x then ((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ)
      else if t = crpNextTable x then
        (θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ)
      else 0 := by
  rw [crpTablePMF_apply_of_valid hx, toReal_crpTableWeights_of_valid hx]

/-- Sequential table-assignment Markov kernel for the Pitman--Yor Chinese restaurant process:
given table assignments on `Finset.Iic n` (customers `0, ..., n`), customer `n + 1` joins an
occupied table `t` with probability `(count_t - α) / (n + 1 + θ)` or opens the next table
with probability `(θ + k * α) / (n + 1 + θ)`, where `k` is the number of occupied tables.
Outside the valid positive-weight domain, it defaults to `PMF.pure 0` so it is Markov everywhere. -/
noncomputable def crpTableKernel (α θ : ℝ) (n : ℕ) : Kernel (Π _ : Finset.Iic n, ℕ) ℕ where
  toFun x := (crpTablePMF α θ x).toMeasure
  measurable' := fun _ _ ↦ (Set.to_countable _).measurableSet

/-- Definitional evaluation of `PaperLib.ProbabilityTheory.crpTableKernel`. -/
theorem crpTableKernel_apply (α θ : ℝ) (n : ℕ) (x : Π _ : Finset.Iic n, ℕ) :
    crpTableKernel α θ n x = (crpTablePMF α θ x).toMeasure := by rfl

/-- Every transition kernel `PaperLib.ProbabilityTheory.crpTableKernel α θ n` is a Markov
kernel. -/
instance isMarkovKernel_crpTableKernel (α θ : ℝ) (n : ℕ) :
    IsMarkovKernel (crpTableKernel α θ n) :=
  ⟨fun x ↦ by rw [crpTableKernel_apply]; infer_instance⟩

/-- Singleton evaluation of `PaperLib.ProbabilityTheory.crpTableKernel` under
`PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem crpTableKernel_apply_singleton_of_valid {α θ : ℝ} {n : ℕ}
    {y : Π _ : Finset.Iic n, ℕ} (hden : 0 < (n + 1 : ℝ) + θ) (hα : α ≤ 1)
    (hnew : 0 ≤ θ + ((crpOccupiedTables y).card : ℝ) * α) (t : ℕ) :
    crpTableKernel α θ n y {t} = crpTableWeights α θ y t := by
  rw [crpTableKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t),
    crpTablePMF_apply_of_valid ⟨hden, hα, hnew⟩]

/-- Real-valued singleton evaluation of `PaperLib.ProbabilityTheory.crpTableKernel` under
`PaperLib.ProbabilityTheory.IsCrpValidPrefix`. -/
theorem crpTableKernel_real_apply_singleton_of_valid {α θ : ℝ} {n : ℕ}
    {x : Π _ : Finset.Iic n, ℕ} (hx : IsCrpValidPrefix α θ x) (t : ℕ) :
    (crpTableKernel α θ n x).real {t} =
      if t ∈ crpOccupiedTables x then ((crpTableCount x t : ℝ) - α) / ((n + 1 : ℝ) + θ)
      else if t = crpNextTable x then
        (θ + ((crpOccupiedTables x).card : ℝ) * α) / ((n + 1 : ℝ) + θ)
      else 0 := by
  rw [Measure.real_def, crpTableKernel_apply_singleton_of_valid hx.1 hx.2.1 hx.2.2,
    toReal_crpTableWeights_of_valid hx]

/-- Probability of opening a fresh table under `PaperLib.ProbabilityTheory.crpTableKernel` when
`PaperLib.ProbabilityTheory.IsCrpValidPrefix` holds. -/
theorem crpTableKernel_apply_compl_occupied_of_valid {α θ : ℝ} {n : ℕ}
    {y : Π _ : Finset.Iic n, ℕ} (hden : 0 < (n + 1 : ℝ) + θ) (hα : α ≤ 1)
    (hnew : 0 ≤ θ + ((crpOccupiedTables y).card : ℝ) * α) :
    crpTableKernel α θ n y {t : ℕ | t ∉ crpOccupiedTables y} =
      ENNReal.ofReal ((θ + ((crpOccupiedTables y).card : ℝ) * α) / ((n + 1 : ℝ) + θ)) := by
  have hmeas : MeasurableSet {t : ℕ | t ∉ crpOccupiedTables y} :=
    (Set.to_countable _).measurableSet
  rw [crpTableKernel_apply, (crpTablePMF α θ y).toMeasure_apply hmeas]
  refine (tsum_eq_single (crpNextTable y) fun t ht ↦ ?_).trans ?_
  · by_cases hmem : t ∈ crpOccupiedTables y
    · exact Set.indicator_of_notMem (by simp [hmem]) _
    · rw [Set.indicator_of_mem (by simp [hmem])]
      simp [crpTablePMF_apply_of_valid ⟨hden, hα, hnew⟩, crpTableWeights_of_notMem _ _ hmem ht]
  · simp [crpTablePMF_apply_of_valid ⟨hden, hα, hnew⟩, crpTableWeights_next,
      crpNextTable_notMem y]

/-- Path measure of the Chinese restaurant process on `ℕ → ℕ`, generated from customer `0` seated
at table `0` by iterating `PaperLib.ProbabilityTheory.crpTableKernel` via Ionescu--Tulcea. -/
noncomputable def crpPathMeasure (α θ : ℝ) : Measure (ℕ → ℕ) :=
  Kernel.trajMeasure (Measure.dirac 0) (crpTableKernel α θ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.crpPathMeasure`. -/
theorem crpPathMeasure_def (α θ : ℝ) :
    crpPathMeasure α θ = Kernel.trajMeasure (Measure.dirac 0) (crpTableKernel α θ) := by rfl

/-- `PaperLib.ProbabilityTheory.crpPathMeasure α θ` is a probability measure for all
parameters. -/
instance isProbabilityMeasure_crpPathMeasure (α θ : ℝ) :
    IsProbabilityMeasure (crpPathMeasure α θ) := by
  rw [crpPathMeasure_def]; infer_instance

/-- Law on `Setoid ℕ` of the random partition generated by the Pitman--Yor Chinese restaurant
process, obtained by pushing `PaperLib.ProbabilityTheory.crpPathMeasure` forward under
`Setoid.ker`. -/
noncomputable def chineseRestaurantMeasure (α θ : ℝ) : Measure (Setoid ℕ) :=
  (crpPathMeasure α θ).map Setoid.ker

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.chineseRestaurantMeasure`. -/
theorem chineseRestaurantMeasure_def (α θ : ℝ) :
    chineseRestaurantMeasure α θ = (crpPathMeasure α θ).map Setoid.ker := by rfl

private lemma measurable_setoidKer : Measurable (Setoid.ker : (ℕ → ℕ) → Setoid ℕ) := by
  refine measurable_to_setoidNat_iff.mpr fun i j ↦ ?_
  have hpre : {ω : ℕ → ℕ | (Setoid.ker ω).r i j} =
      (fun ω : ℕ → ℕ ↦ (ω i, ω j)) ⁻¹' Set.diagonal ℕ := by
    ext ω; simp [Setoid.ker_def]
  rw [hpre]
  exact (MeasurableSet.of_discrete (s := Set.diagonal ℕ)).preimage
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- `PaperLib.ProbabilityTheory.chineseRestaurantMeasure α θ` is a probability measure. -/
instance isProbabilityMeasure_chineseRestaurantMeasure (α θ : ℝ) :
    IsProbabilityMeasure (chineseRestaurantMeasure α θ) := by
  rw [chineseRestaurantMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_setoidKer .univ, Set.preimage_univ, measure_univ]⟩

private lemma measurable_restrictSetoidFin (n : ℕ) :
    Measurable fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid n).symm (r.comap Fin.val) := by
  intro s _
  have hsingle : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      MeasurableSet ((fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid n).symm (r.comap Fin.val)) ⁻¹'
        {P}) := fun P ↦ by
    have hpre :
        ((fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid n).symm (r.comap Fin.val)) ⁻¹' {P}) =
          ⋂ i : Fin n, ⋂ j : Fin n,
            if P.part i = P.part j then {r : Setoid ℕ | r.r i.val j.val}
            else {r : Setoid ℕ | r.r i.val j.val}ᶜ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Equiv.symm_apply_eq,
        finpartitionUnivEquivSetoid_apply, Setoid.ext_iff, Setoid.comap_rel, Setoid.ker_def,
        Set.mem_iInter]
      exact forall₂_congr fun i j ↦ by split_ifs with hp <;> simp [hp]
    rw [hpre]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs <;> [exact measurableSet_setoid_r i.val j.val;
      exact (measurableSet_setoid_r i.val j.val).compl]
  rw [show ((fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid n).symm (r.comap Fin.val)) ⁻¹' s) =
      ⋃ P ∈ (Set.toFinite s).toFinset,
        ((fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid n).symm (r.comap Fin.val)) ⁻¹' {P}) by
    ext r; simp]
  exact MeasurableSet.biUnion ((Set.toFinite s).toFinset.countable_toSet) fun P _ ↦ hsingle P

private noncomputable def iicToFinpartition (n : ℕ) (y : Π _ : Finset.Iic n, ℕ) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  (finpartitionUnivEquivSetoid (n + 1)).symm
    (Setoid.ker fun i : Fin (n + 1) ↦ y ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩)

private lemma measurable_iicToFinpartition (n : ℕ) : Measurable (iicToFinpartition n) :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma iicToFinpartition_part_iff (n : ℕ) (y : Π _ : Finset.Iic n, ℕ)
    (i j : Fin (n + 1)) :
    j ∈ (iicToFinpartition n y).part i ↔
      y ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩ =
        y ⟨j.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.isLt)⟩ := by
  simp [iicToFinpartition, Setoid.ker_def]

private lemma card_parts_iicToFinpartition {n : ℕ} (y : Π _ : Finset.Iic n, ℕ) :
    #(iicToFinpartition n y).parts = #(crpOccupiedTables y) := by
  classical
  let f : Fin (n + 1) → ℕ :=
    fun i ↦ y ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  let P := iicToFinpartition n y
  have hocc : crpOccupiedTables y = Finset.univ.image f := by
    ext t; simp only [crpOccupiedTables, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hi⟩, hti⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩, hti⟩,
      fun ⟨i, hti⟩ ↦ ⟨⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩, hti⟩⟩
  rw [hocc]
  refine Finset.card_bij (fun C hC ↦ f (P.nonempty_of_mem_parts hC).choose)
    (fun C _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ _)) ?_ ?_
  · intro C₁ hC₁ C₂ hC₂ hEq
    have hj : (P.nonempty_of_mem_parts hC₂).choose ∈
        P.part (P.nonempty_of_mem_parts hC₁).choose := (iicToFinpartition_part_iff n y _ _).mpr hEq
    rw [P.part_eq_of_mem hC₁ (P.nonempty_of_mem_parts hC₁).choose_spec] at hj
    exact P.eq_of_mem_parts hC₁ hC₂ hj (P.nonempty_of_mem_parts hC₂).choose_spec
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i), ((iicToFinpartition_part_iff n y i _).mp
      (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ i))).choose_spec).symm⟩

private def snocIic {n : ℕ} (y : Π _ : Finset.Iic n, ℕ) (t : ℕ) :
    Π _ : Finset.Iic (n + 1), ℕ :=
  fun i ↦ if hi : i.val ≤ n then y ⟨i.val, Finset.mem_Iic.mpr hi⟩ else t

private lemma measurable_snocIic {n : ℕ} (y : Π _ : Finset.Iic n, ℕ) :
    Measurable (snocIic y) := fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma partialTraj_succ_apply_eq_map {α θ : ℝ} (n : ℕ) (y : Π _ : Finset.Iic n, ℕ) :
    Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) n (n + 1) y =
      (crpTableKernel α θ n y).map (snocIic y) := by
  rw [Kernel.partialTraj_succ_self, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.id_apply, Kernel.map_apply _ (by fun_prop), Measure.dirac_prod,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext t i
  simp only [Function.comp_apply, IicProdIoc, MeasurableEquiv.piSingleton, snocIic]
  split_ifs with hi
  · rfl
  · have := Finset.mem_Iic.mp i.property; simp [show i.val = n + 1 by omega]

private lemma crpTableCount_eq_card_part {n : ℕ} (y : Π _ : Finset.Iic n, ℕ) (i : Fin (n + 1)) :
    crpTableCount y (y ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩) =
      #((iicToFinpartition n y).part i) :=
  Finset.card_bij (fun j _ ↦ ⟨j.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp j.property)⟩)
    (fun _ hj ↦ (iicToFinpartition_part_iff n y i _).mpr (Finset.mem_filter.mp hj).2.symm)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.isLt)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((iicToFinpartition_part_iff n y i j).mp hj).symm⟩,
      Fin.ext rfl⟩)

private lemma exists_mem_last_of_ne_singleton {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (n + 2))))
    (hlast : Q.part (Fin.last (n + 1)) ≠ {Fin.last (n + 1)}) :
    ∃ i : Fin (n + 1), i.castSucc ∈ Q.part (Fin.last (n + 1)) := by
  by_contra! hno; apply hlast; refine Finset.ext fun x ↦ ?_; rw [Finset.mem_singleton]
  rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
  · exact ⟨fun hx ↦ absurd hx (hno i), fun h ↦ absurd h (Fin.castSucc_ne_last i)⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ Q.mem_part (Finset.mem_univ _)⟩

private lemma iicToFinpartition_snoc_eq_iff {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (n + 2))))
    (y : Π _ : Finset.Iic n, ℕ) (t : ℕ) :
    iicToFinpartition (n + 1) (snocIic y t) = Q ↔
      iicToFinpartition n y = Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q ∧
        (Q.part (Fin.last (n + 1)) = {Fin.last (n + 1)} → t ∉ crpOccupiedTables y) ∧
        (∀ i : Fin (n + 1), i.castSucc ∈ Q.part (Fin.last (n + 1)) →
          t = y ⟨i.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.isLt)⟩) := by
  constructor
  · intro hQ
    have hres : iicToFinpartition n y = Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q := by
      refine Finpartition.ext_of_part fun a _ ↦ Finset.ext fun b ↦ ?_
      rw [Finpartition.mem_part_restrictFinLE_iff, iicToFinpartition_part_iff,
        ← hQ, iicToFinpartition_part_iff]
      simp [snocIic, Nat.lt_succ_iff.mp a.isLt, Nat.lt_succ_iff.mp b.isLt]
    refine ⟨hres, fun hsing ht ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨⟨j, hj⟩, _, ht_eq⟩ := Finset.mem_image.mp ht
      let jf : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le (Finset.mem_Iic.mp hj)⟩
      have hmem :
          jf.castSucc ∈ (iicToFinpartition (n + 1) (snocIic y t)).part (Fin.last (n + 1)) := by
        rw [iicToFinpartition_part_iff]
        simpa [snocIic, Fin.val_castSucc, Nat.lt_succ_iff.mp jf.isLt] using ht_eq.symm
      rw [hQ, hsing, Finset.mem_singleton] at hmem; exact Fin.castSucc_ne_last jf hmem
    · rw [← hQ, iicToFinpartition_part_iff] at hi
      simpa [snocIic, Fin.val_castSucc, Nat.lt_succ_iff.mp i.isLt] using hi
  · rintro ⟨hres, hsing, hadj⟩
    refine Finpartition.ext_of_part fun a _ ↦ Finset.ext fun b ↦ ?_
    rw [iicToFinpartition_part_iff]
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · have hpart := congrArg (fun R ↦ j ∈ R.part i) hres
        rw [Finpartition.mem_part_restrictFinLE_iff, iicToFinpartition_part_iff] at hpart
        have hi_cast : ∀ h, Fin.castLE h i = i.castSucc := fun _ ↦ Fin.ext rfl
        have hj_cast : ∀ h, Fin.castLE h j = j.castSucc := fun _ ↦ Fin.ext rfl
        rw [hi_cast, hj_cast] at hpart
        simpa [snocIic, Fin.val_castSucc, Nat.lt_succ_iff.mp i.isLt,
          Nat.lt_succ_iff.mp j.isLt] using hpart
      · rw [← Finpartition.mem_part_comm]
        simp only [snocIic, Fin.val_castSucc, Nat.lt_succ_iff.mp i.isLt, dite_true,
          Fin.val_last, Nat.not_succ_le_self, dite_false]
        refine ⟨fun hy ↦ ?_, fun hi ↦ (hadj i hi).symm⟩
        by_contra hnot
        have hq : Q.part (Fin.last (n + 1)) = {Fin.last (n + 1)} := by
          by_contra hne
          obtain ⟨k, hk⟩ := exists_mem_last_of_ne_singleton Q hne
          have hik : k ∈ (iicToFinpartition n y).part i :=
            (iicToFinpartition_part_iff n y i k).mpr (hy.trans (hadj k hk))
          rw [hres, Finpartition.mem_part_restrictFinLE_iff,
            Q.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)] at hik
          have hpart_k : Q.part k.castSucc = Q.part (Fin.last (n + 1)) :=
            Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ _)) hk
          exact hnot (by rw [← hpart_k, Q.mem_part_iff_part_eq_part (Finset.mem_univ _)
            (Finset.mem_univ _)]; exact hik.symm)
        exact hsing hq (hy ▸ Finset.mem_image_of_mem y (Finset.mem_univ _))
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
      · simp only [snocIic, Fin.val_last, Nat.not_succ_le_self, dite_false,
          Fin.val_castSucc, Nat.lt_succ_iff.mp j.isLt, dite_true]
        refine ⟨fun hty ↦ ?_, fun hj ↦ hadj j hj⟩
        by_contra hnot
        have hq : Q.part (Fin.last (n + 1)) = {Fin.last (n + 1)} := by
          by_contra hne
          obtain ⟨k, hk⟩ := exists_mem_last_of_ne_singleton Q hne
          have hjk : j ∈ (iicToFinpartition n y).part k :=
            (iicToFinpartition_part_iff n y k j).mpr ((hadj k hk).symm.trans hty)
          rw [hres, Finpartition.mem_part_restrictFinLE_iff] at hjk
          change j.castSucc ∈ Q.part k.castSucc at hjk
          rw [Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ _)) hk] at hjk
          exact hnot hjk
        exact hsing hq (hty ▸ Finset.mem_image_of_mem y (Finset.mem_univ _))
      · simp [Q.mem_part (Finset.mem_univ _)]

private def resCastSucc {n : ℕ} (C : Finset (Fin (n + 2))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ j.castSucc ∈ C

private lemma resCastSucc_parts_val {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (n + 2)))) :
    (Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q).parts.val =
      (Q.parts.erase {Fin.last (n + 1)}).val.map resCastSucc := by
  have hres_ne : ∀ C ∈ Q.parts, (resCastSucc C = ∅ ↔ C = {Fin.last (n + 1)}) := fun C hC ↦ by
    constructor
    · intro h0
      refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨Q.nonempty_of_mem_parts hC, fun x hx ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩) (h0 ▸ Finset.notMem_empty j)
      · rfl
    · rintro rfl; ext j; simp [resCastSucc, Fin.castSucc_ne_last]
  have him : (Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q).parts =
      (Q.parts.erase {Fin.last (n + 1)}).image resCastSucc := by
    rw [Finpartition.parts_restrictFinLE]; ext B; simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hB0, C, hCQ, rfl⟩
      have hC_res : (Finset.univ.filter fun i : Fin (n + 1) ↦ Fin.castLE (Nat.le_succ _) i ∈ C) =
          resCastSucc C := rfl
      exact ⟨C, ⟨fun hCs ↦ hB0 (hC_res ▸ (hres_ne C hCQ).mpr hCs), hCQ⟩, hC_res⟩
    · rintro ⟨C, ⟨hCne, hCQ⟩, rfl⟩
      exact ⟨mt (hres_ne C hCQ).mp hCne, C, hCQ, rfl⟩
  rw [him]
  refine Finset.image_val_of_injOn fun C₁ h₁ C₂ h₂ hEq ↦ ?_
  have h1CQ := (Finset.mem_erase.mp (Finset.mem_coe.mp h₁)).2
  have h2CQ := (Finset.mem_erase.mp (Finset.mem_coe.mp h₂)).2
  obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp
    (mt (hres_ne C₁ h1CQ).mp (Finset.mem_erase.mp (Finset.mem_coe.mp h₁)).1)
  have hj₂ : j ∈ resCastSucc C₂ := hEq ▸ hj
  exact Q.eq_of_mem_parts h1CQ h2CQ (Finset.mem_filter.mp hj).2
    (Finset.mem_filter.mp hj₂).2

private lemma card_resCastSucc_eq {n : ℕ} (C : Finset (Fin (n + 2))) :
    #(resCastSucc C) = #(C.erase (Fin.last (n + 1))) :=
  Finset.card_bij (fun j _ ↦ j.castSucc)
    (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.castSuccEmb.injective h)
    (fun x hx ↦ by
      rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_erase.mp hx).2⟩, rfl⟩
      · exact absurd rfl (Finset.mem_erase.mp hx).1)

private lemma toNatPartition_eq_insertOne_of_last_eq_singleton {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (n + 2))))
    (hlast : Q.part (Fin.last (n + 1)) = {Fin.last (n + 1)}) :
    Finpartition.toNatPartition Q =
      Nat.Partition.insertOne
        (Finpartition.toNatPartition (Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q)) := by
  have hmem : ({Fin.last (n + 1)} : Finset (Fin (n + 2))) ∈ Q.parts :=
    hlast ▸ Q.part_mem.mpr (Finset.mem_univ _)
  have hmap : (Q.parts.erase {Fin.last (n + 1)}).val.map Finset.card =
      ((Q.parts.erase {Fin.last (n + 1)}).val.map resCastSucc).map Finset.card := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun C hC ↦ ?_
    have hnot : Fin.last (n + 1) ∉ C := fun hm ↦
      (Finset.mem_erase.mp hC).1 (Q.eq_of_mem_parts (Finset.mem_erase.mp hC).2 hmem hm
        (Finset.mem_singleton_self _))
    rw [Function.comp_apply, card_resCastSucc_eq, Finset.erase_eq_of_notMem hnot]
  refine Nat.Partition.ext ?_
  rw [Finpartition.parts_toNatPartition, ← Multiset.cons_erase hmem, Multiset.map_cons,
    Finset.card_singleton, ← Finset.erase_val, hmap, ← resCastSucc_parts_val Q,
    Nat.Partition.parts_insertOne, Finpartition.parts_toNatPartition]

private lemma toNatPartition_eq_succPart_of_mem_last {n : ℕ}
    (Q : Finpartition (Finset.univ : Finset (Fin (n + 2)))) {i₀ : Fin (n + 1)}
    (hi₀ : i₀.castSucc ∈ Q.part (Fin.last (n + 1))) :
    Finpartition.toNatPartition Q =
      Nat.Partition.succPart
        (Finpartition.toNatPartition (Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q))
        (#((Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q).part i₀)) := by
  let P := Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q
  let L := Q.part (Fin.last (n + 1))
  have hL : L ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ _)
  have hnot_sing : ({Fin.last (n + 1)} : Finset (Fin (n + 2))) ∉ Q.parts := fun hs ↦ by
    have hEq :=
      Q.eq_of_mem_parts hL hs (Q.mem_part (Finset.mem_univ _)) (Finset.mem_singleton_self _)
    exact Fin.castSucc_ne_last i₀ (Finset.mem_singleton.mp (hEq ▸ hi₀))
  have hP_val : P.parts.val = Q.parts.val.map resCastSucc := by
    rw [resCastSucc_parts_val Q, Finset.erase_eq_of_notMem hnot_sing]
  have hresL_mem : resCastSucc L ∈ P.parts := by
    change resCastSucc L ∈ P.parts.val; rw [hP_val]; exact Multiset.mem_map.mpr ⟨L, hL, rfl⟩
  have hresL : resCastSucc L = P.part i₀ :=
    (P.part_eq_of_mem hresL_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)).symm
  have hL_pos : 1 ≤ #L := (Q.nonempty_of_mem_parts hL).card_pos
  have hL_card : #L = #(P.part i₀) + 1 := by
    rw [← hresL, card_resCastSucc_eq, Finset.card_erase_of_mem (Q.mem_part (Finset.mem_univ _))]
    exact (Nat.sub_add_cancel hL_pos).symm
  have hmap : (Q.parts.erase L).val.map Finset.card =
      ((Q.parts.erase L).val.map resCastSucc).map Finset.card := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun C hC ↦ ?_
    have hnot : Fin.last (n + 1) ∉ C := fun hm ↦
      (Finset.mem_erase.mp hC).1 (Q.eq_of_mem_parts (Finset.mem_erase.mp hC).2 hL hm
        (Q.mem_part (Finset.mem_univ _)))
    rw [Function.comp_apply, card_resCastSucc_eq, Finset.erase_eq_of_notMem hnot]
  have hP_cons :
      (Finpartition.toNatPartition P).parts =
        #(P.part i₀) ::ₘ ((Q.parts.erase L).val.map resCastSucc).map Finset.card := by
    rw [Finpartition.parts_toNatPartition, hP_val, ← Multiset.cons_erase hL, Multiset.map_cons,
      Multiset.map_cons, hresL, Finset.erase_val]
  have hmem_p : #(P.part i₀) ∈ (Finpartition.toNatPartition P).parts :=
    Multiset.mem_map.mpr ⟨P.part i₀, P.part_mem.mpr (Finset.mem_univ i₀), rfl⟩
  refine Nat.Partition.ext ?_
  rw [Finpartition.parts_toNatPartition, ← Multiset.cons_erase hL, Multiset.map_cons, hL_card,
    ← Finset.erase_val, hmap, Nat.Partition.parts_succPart_of_mem hmem_p,
    show (Finpartition.toNatPartition P).parts.erase #(P.part i₀) =
      ((Q.parts.erase L).val.map resCastSucc).map Finset.card by
        simpa [Multiset.erase_cons_head] using congrArg (Multiset.erase · #(P.part i₀)) hP_cons]

private lemma lintegral_crpStep {α θ : ℝ} {n : ℕ} (ν : Measure (Π _ : Finset.Iic n, ℕ))
    (Q : Finpartition (Finset.univ : Finset (Fin (n + 2)))) (c : ℝ≥0∞)
    (hc : ∀ y, iicToFinpartition n y = Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q →
      (crpTableKernel α θ n y) {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} = c) :
    ∫⁻ y, (crpTableKernel α θ n y) {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} ∂ν =
      c * ν {y | iicToFinpartition n y = Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q} := by
  let A : Set (Π _ : Finset.Iic n, ℕ) :=
    {y | iicToFinpartition n y = Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q}
  have hA : MeasurableSet A := (Set.to_countable _).measurableSet
  rw [← lintegral_add_compl _ hA, setLIntegral_congr_fun hA hc, setLIntegral_const,
    setLIntegral_eq_zero hA.compl (fun y hy ↦ by
      have hemp : {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun hQ ↦ hy ((iicToFinpartition_snoc_eq_iff Q y t).mp hQ).1
      simp [hemp]), add_zero]

private lemma map_partialTraj_crpTableKernel {α θ : ℝ} (h : IsPitmanYorParams α θ) (n : ℕ) :
    (Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) 0 n (fun _ ↦ 0)).map
        (iicToFinpartition n) =
      finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF α θ p.parts) := by
  induction n with
  | zero =>
    rw [Kernel.partialTraj_self, Kernel.id_apply,
      Measure.map_dirac' (measurable_iicToFinpartition 0)]
    refine Measure.ext_of_singleton fun Q ↦ ?_
    have hQ : Q = iicToFinpartition 0 (fun _ ↦ 0) :=
      Finpartition.ext_of_part fun a _ ↦ Finset.ext fun b ↦ by
        have hab : b = a := Fin.ext (by omega)
        rw [hab, iicToFinpartition_part_iff]; simp [Q.mem_part (Finset.mem_univ a)]
    have hparts1 : (Finpartition.toNatPartition Q).parts = {1} := by
      have hle :=
        multiset_card_le_sum_of_pos (Finpartition.toNatPartition Q).parts
          (fun _ ↦ (Finpartition.toNatPartition Q).parts_pos)
      have hsum_q : (Finpartition.toNatPartition Q).parts.sum = 1 :=
        (Finpartition.toNatPartition Q).parts_sum
      rw [hsum_q] at hle
      have hpos : 0 < (Finpartition.toNatPartition Q).parts.card := by
        by_contra! hz
        rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hz), Multiset.sum_zero] at hsum_q; omega
      obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (le_antisymm hle hpos)
      have hsum := (Finpartition.toNatPartition Q).parts_sum; rw [ha,
        Multiset.sum_singleton] at hsum
      have ha1 : a = 1 := hsum
      rw [ha, ha1]
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_mem (Set.mem_singleton_iff.mpr hQ.symm), Pi.one_apply,
      finPartitionMeasureOfEPPF_singleton, hparts1, pitmanYorEPPF_singleton_one, ENNReal.ofReal_one]
  | succ n ih =>
    refine Measure.ext_of_singleton fun Q ↦ ?_
    let νn := Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) 0 n (fun _ ↦ 0)
    let P := Finpartition.restrictFinLE (Nat.le_succ (n + 1)) Q
    have hmap_succ :
        ((Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) 0 (n + 1) (fun _ ↦ 0)).map
          (iicToFinpartition (n + 1))) {Q} =
          ∫⁻ y, (crpTableKernel α θ n y)
            {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} ∂νn := by
      rw [Measure.map_apply (measurable_iicToFinpartition (n + 1)) MeasurableSet.of_discrete,
        ← Kernel.partialTraj_comp_partialTraj (X := fun _ ↦ ℕ) (a := 0) (b := n) (c := n + 1)
          (Nat.zero_le n) (Nat.le_succ n),
        Kernel.comp_apply, Measure.bind_apply ((Set.to_countable _).measurableSet)
          (Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) n (n + 1)).aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      rw [partialTraj_succ_apply_eq_map n y,
        Measure.map_apply (measurable_snocIic y) ((Set.to_countable _).measurableSet)]
      rfl
    have hνn_A : νn {y | iicToFinpartition n y = P} =
        ENNReal.ofReal (pitmanYorEPPF α θ (Finpartition.toNatPartition P).parts) := by
      dsimp only [νn]
      rw [show {y | iicToFinpartition n y = P} = iicToFinpartition n ⁻¹' {P} from rfl,
        ← Measure.map_apply (measurable_iicToFinpartition n) MeasurableSet.of_discrete, ih,
        finPartitionMeasureOfEPPF_singleton]
    have hden : 0 < (n + 1 : ℝ) + θ := by
      have hpos := isPitmanYorParams_add_nat_pos h (show 1 ≤ n + 1 by omega)
      push_cast at hpos ⊢; linarith
    have hα : α ≤ 1 := (isPitmanYorParams_lt_one h).le
    by_cases hbad : ∃ m : ℕ, α < 0 ∧ 1 ≤ m ∧ θ = -(m : ℝ) * α ∧ m < #P.parts
    · obtain ⟨m, _, hm, hθ, hmP⟩ := hbad
      have hνn0 : νn {y | iicToFinpartition n y = P} = 0 := by
        rw [hνn_A, pitmanYorEPPF_eq_zero_of_lt hm hθ
          (by simpa [Finpartition.card_parts_toNatPartition] using hmP), ENNReal.ofReal_zero]
      have hmQ : m < #Q.parts := by
        refine lt_of_lt_of_le hmP ?_
        by_cases hlast : Q.part (Fin.last (n + 1)) = {Fin.last (n + 1)}
        · have ht := congrArg (fun p : Nat.Partition (n + 2) ↦ p.parts.card)
            (toNatPartition_eq_insertOne_of_last_eq_singleton Q hlast)
          simp only [Finpartition.card_parts_toNatPartition, Nat.Partition.parts_insertOne,
            Multiset.card_cons] at ht
          change #Q.parts = #P.parts + 1 at ht; omega
        · obtain ⟨i₀, hi₀⟩ := exists_mem_last_of_ne_singleton Q hlast
          have hpart_eq := toNatPartition_eq_succPart_of_mem_last Q hi₀
          change Finpartition.toNatPartition Q =
            Nat.Partition.succPart (Finpartition.toNatPartition P) (#(P.part i₀)) at hpart_eq
          have ht := congrArg (fun p : Nat.Partition (n + 2) ↦ p.parts.card) hpart_eq
          have hmem : #(P.part i₀) ∈ (Finpartition.toNatPartition P).parts :=
            Multiset.mem_map.mpr ⟨P.part i₀, P.part_mem.mpr (Finset.mem_univ i₀), rfl⟩
          rw [Finpartition.card_parts_toNatPartition, Nat.Partition.parts_succPart_of_mem hmem,
            Multiset.card_cons, Multiset.card_erase_of_mem hmem,
            Finpartition.card_parts_toNatPartition, Nat.pred_eq_sub_one] at ht
          have hpos : 1 ≤ #P.parts := Finset.card_pos.mpr ⟨_, P.part_mem.mpr (Finset.mem_univ i₀)⟩
          omega
      have hzero : ∫⁻ y, (crpTableKernel α θ n y)
          {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} ∂νn = 0 := by
        let A : Set (Π _ : Finset.Iic n, ℕ) := {y | iicToFinpartition n y = P}
        have hA : MeasurableSet A := (Set.to_countable _).measurableSet
        rw [← lintegral_add_compl _ hA, Measure.restrict_eq_zero.mpr hνn0, lintegral_zero_measure,
          zero_add]
        exact setLIntegral_eq_zero hA.compl fun y hy ↦ by
          have hemp : {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} = ∅ := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun hQ ↦ hy ((iicToFinpartition_snoc_eq_iff Q y t).mp hQ).1
          simp [hemp]
      rw [hmap_succ, hzero, finPartitionMeasureOfEPPF_singleton,
        pitmanYorEPPF_eq_zero_of_lt hm hθ
          (by simpa [Finpartition.card_parts_toNatPartition] using hmQ), ENNReal.ofReal_zero]
    · push Not at hbad
      have hnew_P : 0 ≤ θ + (#P.parts : ℝ) * α := by
        rcases h with ⟨hα0, _, hθ⟩ | ⟨hα0, m, hm, rfl⟩
        · exact (isPitmanYorParams_add_mul_pos_of_nonneg hα0 hθ
            (Finset.card_pos.mpr ⟨_, P.part_mem.mpr (Finset.mem_univ 0)⟩)).le
        · have : (#P.parts : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbad m hα0 hm rfl
          nlinarith
      have hnew_y : ∀ y, iicToFinpartition n y = P →
          0 ≤ θ + ((crpOccupiedTables y).card : ℝ) * α := fun y hy ↦ by
        rwa [← card_parts_iicToFinpartition y, hy]
      have hden_pos : 0 < θ + ((n + 1 : ℕ) : ℝ) := isPitmanYorParams_add_nat_pos h (by omega)
      by_cases hlast : Q.part (Fin.last (n + 1)) = {Fin.last (n + 1)}
      · have hconst := lintegral_crpStep νn Q
            (ENNReal.ofReal
              ((θ + ((Finpartition.toNatPartition P).parts.card : ℝ) * α) / (θ + (n + 1 : ℕ))))
            fun y hy ↦ by
          have hset : {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} =
              {t : ℕ | t ∉ crpOccupiedTables y} := by
            ext t; simp only [Set.mem_ofPred_eq, iicToFinpartition_snoc_eq_iff Q y t]
            refine ⟨fun ⟨_, hsing, _⟩ ↦ hsing hlast, fun ht ↦ ⟨hy, fun _ ↦ ht, fun i hi ↦ ?_⟩⟩
            rw [hlast, Finset.mem_singleton] at hi; exact absurd hi (Fin.castSucc_ne_last i)
          rw [hset, crpTableKernel_apply_compl_occupied_of_valid hden hα (hnew_y y hy),
            ← card_parts_iicToFinpartition y, hy, Finpartition.card_parts_toNatPartition]
          congr 2; push_cast; ring
        have hnn : 0 ≤
            (θ + ((Finpartition.toNatPartition P).parts.card : ℝ) * α) /
              (θ + ((n + 1 : ℕ) : ℝ)) := by
          rw [Finpartition.card_parts_toNatPartition]; exact div_nonneg hnew_P hden_pos.le
        rw [hmap_succ, hconst, hνn_A, finPartitionMeasureOfEPPF_singleton, ← ENNReal.ofReal_mul hnn,
          toNatPartition_eq_insertOne_of_last_eq_singleton Q hlast,
          pitmanYorEPPF_insertOne h (by omega) (Finpartition.toNatPartition P)]
      · obtain ⟨i₀, hi₀⟩ := exists_mem_last_of_ne_singleton Q hlast
        have hconst := lintegral_crpStep νn Q
            (ENNReal.ofReal (((#(P.part i₀) : ℝ) - α) / (θ + (n + 1 : ℕ)))) fun y hy ↦ by
          let t₀ := y ⟨i₀.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i₀.isLt)⟩
          have hset : {t : ℕ | iicToFinpartition (n + 1) (snocIic y t) = Q} = {t₀} := by
            ext t
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
              iicToFinpartition_snoc_eq_iff Q y t]
            refine ⟨fun ⟨_, _, hadj⟩ ↦ hadj i₀ hi₀, ?_⟩
            rintro rfl
            refine ⟨hy, fun hbad ↦ absurd hbad hlast, fun i hi ↦ ?_⟩
            have hpart : i ∈ P.part i₀ := by
              dsimp only [P]
              rw [Finpartition.mem_part_restrictFinLE_iff,
                show Fin.castLE (Nat.le_succ (n + 1)) i = i.castSucc from Fin.ext rfl,
                show Fin.castLE (Nat.le_succ (n + 1)) i₀ = i₀.castSucc from Fin.ext rfl,
                Q.part_eq_of_mem (Q.part_mem.mpr (Finset.mem_univ _)) hi₀]
              exact hi
            dsimp only [P] at hpart
            rw [← hy, iicToFinpartition_part_iff] at hpart; exact hpart
          have ht₀_mem : t₀ ∈ crpOccupiedTables y := Finset.mem_image_of_mem y (Finset.mem_univ _)
          rw [hset, crpTableKernel_apply_singleton_of_valid hden hα (hnew_y y hy) t₀,
            crpTableWeights, ite_eq_left ht₀_mem, crpTableCount_eq_card_part y i₀, hy]
          congr 2; push_cast; ring
        have hmem_p : #(P.part i₀) ∈ (Finpartition.toNatPartition P).parts :=
          Multiset.mem_map.mpr ⟨P.part i₀, P.part_mem.mpr (Finset.mem_univ i₀), rfl⟩
        have hnn : 0 ≤ ((#(P.part i₀) : ℝ) - α) / (θ + ((n + 1 : ℕ) : ℝ)) := by
          have : (1 : ℝ) ≤ (#(P.part i₀) : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨i₀, P.mem_part (Finset.mem_univ i₀)⟩
          exact div_nonneg (by linarith [isPitmanYorParams_lt_one h]) hden_pos.le
        rw [hmap_succ, hconst, hνn_A, finPartitionMeasureOfEPPF_singleton, ← ENNReal.ofReal_mul hnn,
          toNatPartition_eq_succPart_of_mem_last Q hi₀,
          pitmanYorEPPF_succPart h (Finpartition.toNatPartition P) hmem_p]

/-- **Pitman--Yor CRP finite-dimensional distribution theorem**: for valid parameters
`PaperLib.ProbabilityTheory.IsPitmanYorParams α θ` and every `1 ≤ n`, pushing
`PaperLib.ProbabilityTheory.chineseRestaurantMeasure α θ` forward to
`Finpartition (Finset.univ : Finset (Fin n))` yields
`PaperLib.ProbabilityTheory.finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF α θ p.parts)`. -/
theorem map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF {α θ : ℝ}
    (h : IsPitmanYorParams α θ) {n : ℕ} (hn : 1 ≤ n) :
    (chineseRestaurantMeasure α θ).map
        ((finpartitionUnivEquivSetoid n).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)) =
      finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF α θ p.parts) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcomp1 :
      ((fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid (m + 1)).symm (r.comap Fin.val)) ∘
          Setoid.ker) = iicToFinpartition m ∘ frestrictLe m := by
    funext x; simp only [Function.comp_apply, iicToFinpartition]; rfl
  have hfrestrict : (crpPathMeasure α θ).map (frestrictLe m) =
      Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) 0 m (fun _ ↦ 0) := by
    rw [crpPathMeasure_def, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe m),
      Kernel.traj_map_frestrictLe, Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable]
    change (Measure.dirac _).bind
      (Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) 0 m) = _
    rw [Measure.dirac_bind
      (Kernel.partialTraj (X := fun _ ↦ ℕ) (crpTableKernel α θ) 0 m).measurable]
    exact congrArg _ (funext fun _ ↦ rfl)
  rw [chineseRestaurantMeasure_def,
    show ((finpartitionUnivEquivSetoid (m + 1)).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)) =
      fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid (m + 1)).symm (r.comap Fin.val) from rfl,
    Measure.map_map (measurable_restrictSetoidFin (m + 1)) measurable_setoidKer, hcomp1,
    ← Measure.map_map (measurable_iicToFinpartition m) (measurable_frestrictLe m), hfrestrict]
  exact map_partialTraj_crpTableKernel h m

/-- Normalization of the Pitman--Yor EPPF: for `PaperLib.ProbabilityTheory.IsPitmanYorParams α θ`
and every `1 ≤ n`, `∑ λ : Nat.Partition n, C(λ) * pitmanYorEPPF α θ λ.parts = 1`. -/
theorem sum_setPartitionCount_mul_pitmanYorEPPF_eq_one {α θ : ℝ} (h : IsPitmanYorParams α θ)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ p : Nat.Partition n,
        (Nat.Partition.setPartitionCount p : ℝ) * pitmanYorEPPF α θ p.parts = 1 := by
  let proj : Setoid ℕ → Finpartition (Finset.univ : Finset (Fin n)) :=
    (finpartitionUnivEquivSetoid n).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)
  let μ := (chineseRestaurantMeasure α θ).map proj
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ, proj]
    rw [show ((finpartitionUnivEquivSetoid n).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)) =
        fun r : Setoid ℕ ↦ (finpartitionUnivEquivSetoid n).symm (r.comap Fin.val) from rfl,
      Measure.map_apply (measurable_restrictSetoidFin n) .univ, Set.preimage_univ, measure_univ]
  have hsum := sum_setPartitionCount_mul_finPartitionEPPF μ
  dsimp only [μ, proj] at hsum
  rw [map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF h hn] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) hsum
  rw [finPartitionEPPF_finPartitionMeasureOfEPPF p (pitmanYorEPPF_nonneg h p.parts)]

/-- **Exchangeability of the Chinese restaurant partition**: for valid parameters
`PaperLib.ProbabilityTheory.IsPitmanYorParams α θ`,
`PaperLib.ProbabilityTheory.chineseRestaurantMeasure α θ` is an exchangeable random partition of
$\mathbb{N}$ in the sense of `ProbabilityTheory.IsExchangeablePartition`. -/
theorem isExchangeablePartition_chineseRestaurantMeasure {α θ : ℝ}
    (h : IsPitmanYorParams α θ) :
    IsExchangeablePartition (chineseRestaurantMeasure α θ) id := by
  rw [isExchangeablePartition_iff_forall_eventually_eq]
  rintro σ ⟨N, hN⟩
  let 𝒞 : Set (Set (Setoid ℕ)) :=
    {A | ∃ F : Finset (ℕ × ℕ), A = ⋂ p ∈ F, {π : Setoid ℕ | π.r p.1 p.2}}
  have hgen : instMeasurableSpaceSetoidNat = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨i, j, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom ⟨{(i, j)}, by simp⟩
    · rintro _ ⟨F, rfl⟩
      exact Finset.measurableSet_biInter F fun p _ ↦ measurableSet_setoid_r p.1 p.2
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩ _
    classical
    refine ⟨F₁ ∪ F₂, Set.ext fun π ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    exact ⟨fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p),
      fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩⟩
  have hA_eq : ∀ A ∈ 𝒞,
      Measure.map (permSetoid σ ∘ id) (chineseRestaurantMeasure α θ) A =
        Measure.map id (chineseRestaurantMeasure α θ) A := by
    rintro _ ⟨F, rfl⟩
    let n : ℕ := max (max N 1) (F.sup (fun p ↦ max p.1 p.2) + 1)
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) (le_max_left _ _)
    have hσn : ∀ k, n ≤ k → σ k = k := fun k hk ↦
      hN k (le_trans (le_max_left N 1) (le_trans (le_max_left _ _) hk))
    have hF_lt : ∀ p ∈ F, p.1 < n ∧ p.2 < n := fun p hp ↦ by
      have := Finset.le_sup (f := fun q : ℕ × ℕ ↦ max q.1 q.2) hp
      have : max p.1 p.2 + 1 ≤ n := le_trans (Nat.add_le_add_right this 1) (le_max_right _ _)
      exact ⟨by omega, by omega⟩
    let τ : Equiv.Perm (Fin n) :=
      { toFun := fun i ↦ ⟨σ i.val, by
          by_contra! hle; have := σ.injective (hσn (σ i.val) hle); omega⟩
        invFun := fun i ↦ ⟨σ.symm i.val, by
          by_contra! hle
          have h1 := hσn (σ.symm i.val) hle; rw [Equiv.apply_symm_apply] at h1; omega⟩
        left_inv := fun i ↦ Fin.ext (σ.symm_apply_apply i.val)
        right_inv := fun i ↦ Fin.ext (σ.apply_symm_apply i.val) }
    let proj : Setoid ℕ → Finpartition (Finset.univ : Finset (Fin n)) :=
      (finpartitionUnivEquivSetoid n).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val)
    let SA : Set (Finpartition (Finset.univ : Finset (Fin n))) :=
      {P | ∀ p : F, P.part ⟨p.val.1, (hF_lt p.val p.property).1⟩ =
        P.part ⟨p.val.2, (hF_lt p.val p.property).2⟩}
    have hpreA : (⋂ p ∈ F, {π : Setoid ℕ | π.r p.1 p.2}) = proj ⁻¹' SA := by
      ext r; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, SA, Subtype.forall]
      refine forall₂_congr fun p hp ↦ ?_
      dsimp only [proj, Function.comp_apply]
      rw [← ((finpartitionUnivEquivSetoid n).symm (r.comap Fin.val)).mem_part_iff_part_eq_part
          (Finset.mem_univ _) (Finset.mem_univ _),
        mem_part_finpartitionUnivEquivSetoid_symm_iff, Setoid.comap_rel, Setoid.comm']
      rfl
    have hproj_perm : ∀ r : Setoid ℕ,
        proj (permSetoid σ r) = Finpartition.perm τ.symm (proj r) := fun r ↦
      Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ by
        dsimp only [proj, Function.comp_apply]
        rw [Finpartition.mem_part_perm_iff, mem_part_finpartitionUnivEquivSetoid_symm_iff,
          mem_part_finpartitionUnivEquivSetoid_symm_iff]
        rfl
    have hpre_perm :
        permSetoid σ ⁻¹' (proj ⁻¹' SA) = proj ⁻¹' (Finpartition.perm τ.symm ⁻¹' SA) :=
      Set.ext fun r ↦ by simp only [Set.mem_preimage, hproj_perm]
    have hexch : IsExchangeableFinPartition n ((chineseRestaurantMeasure α θ).map proj) := by
      rw [show (chineseRestaurantMeasure α θ).map proj =
          finPartitionMeasureOfEPPF (fun p ↦ pitmanYorEPPF α θ p.parts) from
        map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF h hn1]
      exact isExchangeableFinPartition_finPartitionMeasureOfEPPF _
    have hm_proj : Measurable proj := measurable_restrictSetoidFin n
    rw [Measure.map_id, Function.comp_id,
      Measure.map_apply (measurable_permSetoid σ)
        (Finset.measurableSet_biInter F fun p _ ↦ measurableSet_setoid_r p.1 p.2),
      hpreA, hpre_perm,
      ← Measure.map_apply hm_proj MeasurableSet.of_discrete,
      ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      isExchangeableFinPartition_iff.mp hexch τ.symm,
      Measure.map_apply hm_proj MeasurableSet.of_discrete]
  simpa using ext_of_generate_finite 𝒞 hgen hpi hA_eq (hA_eq Set.univ ⟨∅, by simp⟩)

private def p3_3 : Nat.Partition 3 := Nat.Partition.indiscrete 3

private def p3_21 : Nat.Partition 3 := Nat.Partition.ofSums 3 {2, 1} rfl

private def p3_111 : Nat.Partition 3 := Nat.Partition.ofSums 3 {1, 1, 1} rfl

private lemma p3_3_parts : p3_3.parts = {3} := by
  dsimp only [p3_3]; rw [Nat.Partition.indiscrete_parts (by decide)]

private lemma p3_21_parts : p3_21.parts = {2, 1} := by simp [p3_21, Multiset.filter_eq_self]

private lemma p3_111_parts : p3_111.parts = {1, 1, 1} := by simp [p3_111, Multiset.filter_eq_self]

private lemma setPartitionCount_ofSums_eq {n : ℕ} (l : Multiset ℕ) (hl : l.sum = n)
    (hpos : ∀ x ∈ l, x ≠ 0) :
    Nat.Partition.setPartitionCount (Nat.Partition.ofSums n l hl) =
      n.factorial / ∏ j ∈ l.toFinset, j.factorial ^ l.count j * (l.count j).factorial := by
  rw [Nat.Partition.setPartitionCount_def, Nat.Partition.partMultiplicity_def,
    Nat.Partition.ofSums_parts, Multiset.filter_eq_self.mpr hpos]

/-- **Exact $n = 3$ cluster-count law for the Pitman--Yor CRP**: for valid parameters
`PaperLib.ProbabilityTheory.IsPitmanYorParams α θ`, the probabilities $q_k = \mathbb{P}(K_3 = k)$
for $k = 1, 2, 3$ equal
`((1 - α) * (2 - α)) / ((1 + θ) * (2 + θ))`,
`(3 * (1 - α) * (θ + α)) / ((1 + θ) * (2 + θ))`, and
`((θ + α) * (θ + 2 * α)) / ((1 + θ) * (2 + θ))`. -/
theorem chineseRestaurantMeasure_card_parts_three {α θ : ℝ} (h : IsPitmanYorParams α θ) :
    let μ₃ := (chineseRestaurantMeasure α θ).map
      ((finpartitionUnivEquivSetoid 3).symm ∘ (fun r : Setoid ℕ ↦ r.comap Fin.val))
    μ₃.real {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 1} =
        ((1 - α) * (2 - α)) / ((1 + θ) * (2 + θ)) ∧
      μ₃.real {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 2} =
        (3 * (1 - α) * (θ + α)) / ((1 + θ) * (2 + θ)) ∧
      μ₃.real {P : Finpartition (Finset.univ : Finset (Fin 3)) | #P.parts = 3} =
        ((θ + α) * (θ + 2 * α)) / ((1 + θ) * (2 + θ)) := by
  dsimp only
  rw [map_chineseRestaurantMeasure_eq_finPartitionMeasureOfEPPF h (by omega)]
  let μ := finPartitionMeasureOfEPPF (fun p : Nat.Partition 3 ↦ pitmanYorEPPF α θ p.parts)
  have hIco : ∏ t ∈ Finset.Ico 1 (3 : ℕ), (θ + (t : ℝ)) = (1 + θ) * (2 + θ) := by
    rw [Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
      Finset.Ico_self, Finset.prod_empty, one_mul]; push_cast; ring
  have hc3 : Nat.Partition.setPartitionCount p3_3 = 1 := by
    rw [Nat.Partition.setPartitionCount_def, Nat.Partition.partMultiplicity_def, p3_3_parts]; decide
  have hc21 : Nat.Partition.setPartitionCount p3_21 = 3 :=
    (setPartitionCount_ofSums_eq _ _ (by decide)).trans (by decide)
  have hc111 : Nat.Partition.setPartitionCount p3_111 = 1 :=
    (setPartitionCount_ofSums_eq _ _ (by decide)).trans (by decide)
  have hfilt1 : (Finset.univ.filter fun p : Nat.Partition 3 ↦ p.parts.card = 1) = {p3_3} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun hp ↦ hp ▸ by rw [p3_3_parts]; decide⟩
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
    have hsum := p.parts_sum; rw [ha, Multiset.sum_singleton] at hsum
    exact Nat.Partition.ext (by rw [p3_3_parts, ha, hsum])
  have hfilt2 : (Finset.univ.filter fun p : Nat.Partition 3 ↦ p.parts.card = 2) = {p3_21} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun hp ↦ hp ▸ by rw [p3_21_parts]; decide⟩
    obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
    have ha : 0 < a := p.parts_pos (by rw [hab]; simp)
    have hb : 0 < b := p.parts_pos (by rw [hab]; simp)
    have hsum := p.parts_sum
    rw [hab, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
    exact Nat.Partition.ext (by
      rw [p3_21_parts, hab]
      rcases (by omega : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Multiset.cons_swap 1 2 0])
  have hfilt3 : (Finset.univ.filter fun p : Nat.Partition 3 ↦ p.parts.card = 3) = {p3_111} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hc ↦ ?_, fun hp ↦ hp ▸ by rw [p3_111_parts]; decide⟩
    have hall : ∀ s ∈ p.parts, s = 1 := fun s hs ↦ by
      by_contra hne
      have hs2 : 2 ≤ s := by have := p.parts_pos hs; omega
      have hcard_er : (p.parts.erase s).card = 2 := by
        rw [Multiset.card_erase_of_mem hs, hc]; decide
      have hle_er := multiset_card_le_sum_of_pos (p.parts.erase s)
        fun x hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
      have hsum_eq : p.parts.sum = s + (p.parts.erase s).sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hs]
      rw [p.parts_sum] at hsum_eq; omega
    exact Nat.Partition.ext (by rw [p3_111_parts]; exact Multiset.eq_replicate.mpr ⟨hc, hall⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [measureReal_card_parts_eq_sum_finPartitionEPPF μ 1, hfilt1, Finset.sum_singleton,
      finPartitionEPPF_finPartitionMeasureOfEPPF _ (pitmanYorEPPF_nonneg h _), hc3, Nat.cast_one,
      one_mul, pitmanYorEPPF_def, p3_3.parts_sum, p3_3_parts, hIco]
    simp only [Multiset.card_singleton, Finset.Ico_self, Finset.prod_empty, one_mul,
      Multiset.map_singleton, Multiset.prod_singleton]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    push_cast; ring
  · rw [measureReal_card_parts_eq_sum_finPartitionEPPF μ 2, hfilt2, Finset.sum_singleton,
      finPartitionEPPF_finPartitionMeasureOfEPPF _ (pitmanYorEPPF_nonneg h _), hc21,
      pitmanYorEPPF_def, p3_21.parts_sum, p3_21_parts, hIco]
    rw [show ({2, 1} : Multiset ℕ).card = 2 by decide, Finset.prod_Ico_succ_top (by omega),
      Finset.Ico_self, Finset.prod_empty, one_mul]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Nat.cast_one]
    rw [Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast; ring
  · rw [measureReal_card_parts_eq_sum_finPartitionEPPF μ 3, hfilt3, Finset.sum_singleton,
      finPartitionEPPF_finPartitionMeasureOfEPPF _ (pitmanYorEPPF_nonneg h _), hc111, Nat.cast_one,
      one_mul, pitmanYorEPPF_def, p3_111.parts_sum, p3_111_parts, hIco]
    rw [show ({1, 1, 1} : Multiset ℕ).card = 3 by decide, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.Ico_self, Finset.prod_empty, one_mul]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, tsub_self, Finset.prod_range_zero, mul_one]
    push_cast; ring

end PaperLib.ProbabilityTheory
