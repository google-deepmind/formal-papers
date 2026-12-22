module

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Assignment Penalties, Unary Slack Encodings, and Partition Duality in QUBO

Reusable optimization infrastructure for combinatorial Quadratic Unconstrained Binary
Optimization (QUBO) encodings, built on `PaperLib.UnitCommitment.IsBinaryVec`,
`PaperLib.UnitCommitment.IsBinaryMatrix`, `Optimization.Qubo`, and canonical `Mathlib` carriers
(`Matrix`, `Equiv`, `Finset`, `Fintype`, and `IsMinOn`).

## Main declarations

- **One-hot quadratic penalty**: `oneHotPenalty`, `oneHotPenalty_def`, `oneHotPenalty_apply`,
  `oneHotPenalty_nonneg`, `oneHotPenalty_eq_zero_iff`,
  `oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec`, `eq_ite_of_oneHotPenalty_eq_zero`,
  `one_le_oneHotPenalty_of_isBinaryVec_ne`.
- **Half-hot quadratic penalty**: `halfHotPenalty`, `halfHotPenalty_def`, `halfHotPenalty_apply`,
  `halfHotPenalty_eq_one_add`, `one_le_halfHotPenalty_of_isBinaryVec`,
  `halfHotPenalty_eq_one_iff_of_isBinaryVec`, `nine_le_halfHotPenalty_of_isBinaryVec_ne`.
- **Bipartite assignment / permutation matrix penalty**: `bijectionPenalty`,
  `bijectionPenalty_def`, `bijectionPenalty_apply`, `bijectionPenalty_nonneg`,
  `bijectionPenalty_eq_zero_iff_exists_equiv`, `even_bijectionPenalty_of_isBinary`,
  `two_le_bijectionPenalty_of_isBinary_ne`.
- **Unary slack encoding and quadratic penalty**: `unarySlackSum`, `unarySlackSum_def`,
  `unarySlackSum_apply`, `unarySlackSum_nonneg`, `unarySlackSum_le`, `unarySlackPenalty`,
  `unarySlackPenalty_def`, `unarySlackPenalty_apply`, `unarySlackPenalty_nonneg`,
  `unarySlackPenalty_eq_zero_iff`, `exists_isBinaryVec_unarySlackSum_eq_iff`,
  `exists_isBinaryVec_unarySlackPenalty_eq_zero_iff`.
- **Complement-partition incentive vs. penalty duality**: `partitionIncentive`,
  `partitionIncentive_def`, `partitionIncentive_apply`, `partitionPenalty`,
  `partitionPenalty_def`, `partitionPenalty_apply`, `partitionPenalty_sub_partitionIncentive`,
  `partitionIncentive_eq_partitionPenalty_sub`, `isMinOn_add_partitionIncentive_iff`,
  `card_filter_lt_card_filter_not`.
- **Two-coordinate witnesses**: `assignment_fin_two_witnesses`.

## References

* Michele Cattelan, Sheir Yarkoni, *Modeling routing problems in QUBO with application to
  ride-hailing*, arXiv:2212.04894 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization.Qubo

private lemma exists_nat_sum_eq_of_isBinaryVec {ι : Type*} [Fintype ι]
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    ∃ k : ℕ, ∑ i, x i = k := by
  classical
  let S := Finset.univ.filter fun i ↦ x i = 1
  refine ⟨S.card, ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx i with h | h <;> simp [h]

/-! ### One-hot and half-hot quadratic penalties -/

section OneHotHalfHot

variable {ι : Type*} [Fintype ι]

/-- Quadratic one-hot penalty `(1 - ∑ i, x i)^2` enforcing `∑ i, x i = 1`. -/
def oneHotPenalty (x : ι → ℝ) : ℝ := (1 - ∑ i, x i) ^ 2

lemma oneHotPenalty_def (x : ι → ℝ) : oneHotPenalty x = (1 - ∑ i, x i) ^ 2 := rfl

@[simp, grind =] lemma oneHotPenalty_apply (x : ι → ℝ) :
    oneHotPenalty x = (1 - ∑ i, x i) ^ 2 := rfl

/-- `oneHotPenalty` is always nonnegative. -/
theorem oneHotPenalty_nonneg (x : ι → ℝ) : 0 ≤ oneHotPenalty x := sq_nonneg _

/-- `oneHotPenalty x` vanishes if and only if `∑ i, x i = 1`. -/
theorem oneHotPenalty_eq_zero_iff (x : ι → ℝ) : oneHotPenalty x = 0 ↔ ∑ i, x i = 1 := by
  rw [oneHotPenalty_def, sq_eq_zero_iff, sub_eq_zero, eq_comm]

/-- On binary vectors `x ∈ {0, 1}^ι`, `oneHotPenalty x = 0` iff a unique coordinate equals `1`. -/
theorem oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    oneHotPenalty x = 0 ↔ ∃! i, x i = 1 := by
  classical
  rw [oneHotPenalty_eq_zero_iff]
  let S := Finset.univ.filter fun i ↦ x i = 1
  have hsum : ∑ i, x i = (S.card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx i with h | h <;> simp [h]
  rw [hsum, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hii : i ∈ S := hi ▸ Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hii).2, fun j hj ↦ ?_⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hi, Finset.mem_singleton] at hjS
    exact hjS
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
       fun j hj ↦ huniq j (Finset.mem_filter.mp hj).2⟩⟩

/-- If a binary vector `x ∈ {0, 1}^ι` satisfies `oneHotPenalty x = 0` and `x i = 1`, then
`x` equals the indicator vector `fun j ↦ if j = i then 1 else 0`. -/
theorem eq_ite_of_oneHotPenalty_eq_zero [DecidableEq ι]
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) (h0 : oneHotPenalty x = 0)
    {i : ι} (hi : x i = 1) :
    x = fun j ↦ if j = i then 1 else 0 := by
  obtain ⟨a, _, huniq⟩ := (oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec hx).mp h0
  have hai : i = a := huniq i hi
  ext j
  split_ifs with hji
  · rw [hji, hi]
  · rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx j with hj0 | hj1
    · exact hj0
    · exact absurd (hai ▸ huniq j hj1) hji

/-- Every binary vector `x ∈ {0, 1}^ι` with `oneHotPenalty x ≠ 0` satisfies
`1 ≤ oneHotPenalty x`. -/
theorem one_le_oneHotPenalty_of_isBinaryVec_ne
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) (hne : oneHotPenalty x ≠ 0) :
    1 ≤ oneHotPenalty x := by
  obtain ⟨k, hk⟩ := exists_nat_sum_eq_of_isBinaryVec hx
  have hk1 : k ≠ 1 := fun h ↦ hne ((oneHotPenalty_eq_zero_iff x).mpr (by simp [hk, h]))
  rw [oneHotPenalty_def, hk]
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · norm_num
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    nlinarith

/-- Quadratic half-hot penalty `(1 - 2 * ∑ i, x i)^2` enforcing `∑ i, x i ≤ 1` on `{0, 1}^ι`
with baseline value `1`. -/
def halfHotPenalty (x : ι → ℝ) : ℝ := (1 - 2 * ∑ i, x i) ^ 2

lemma halfHotPenalty_def (x : ι → ℝ) : halfHotPenalty x = (1 - 2 * ∑ i, x i) ^ 2 := rfl

@[simp, grind =] lemma halfHotPenalty_apply (x : ι → ℝ) :
    halfHotPenalty x = (1 - 2 * ∑ i, x i) ^ 2 := rfl

/-- Algebraic factorization `(1 - 2 * ∑ i, x i)^2 = 1 + 4 * (∑ i, x i) * ((∑ i, x i) - 1)`. -/
theorem halfHotPenalty_eq_one_add (x : ι → ℝ) :
    halfHotPenalty x = 1 + 4 * (∑ i, x i) * ((∑ i, x i) - 1) := by
  rw [halfHotPenalty_def]; ring

/-- Every binary vector `x ∈ {0, 1}^ι` satisfies `1 ≤ halfHotPenalty x`. -/
theorem one_le_halfHotPenalty_of_isBinaryVec
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    1 ≤ halfHotPenalty x := by
  obtain ⟨k, hk⟩ := exists_nat_sum_eq_of_isBinaryVec hx
  rw [halfHotPenalty_eq_one_add, hk]
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · norm_num
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    nlinarith

/-- On binary vectors `x ∈ {0, 1}^ι`, `halfHotPenalty x = 1` iff at most one coordinate equals `1`.
-/
theorem halfHotPenalty_eq_one_iff_of_isBinaryVec
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    halfHotPenalty x = 1 ↔ ∀ i j, x i = 1 → x j = 1 → i = j := by
  obtain ⟨k, hk⟩ := exists_nat_sum_eq_of_isBinaryVec hx
  have h01 : halfHotPenalty x = 1 ↔ k = 0 ∨ k = 1 := by
    rw [halfHotPenalty_eq_one_add, hk]
    constructor
    · intro h
      have hmul : (k : ℝ) * ((k : ℝ) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with hk0 | hk1
      · left; exact_mod_cast hk0
      · right; exact_mod_cast (sub_eq_zero.mp hk1)
    · rintro (rfl | rfl) <;> norm_num
  rw [h01]
  constructor
  · rintro (rfl | rfl) i j hi hj
    · have hsum0 : ∑ a, x a = 0 := by simpa using hk
      have hxi0 : x i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hx.nonneg a).mp hsum0 i (Finset.mem_univ i)
      linarith
    · have h1 : oneHotPenalty x = 0 := (oneHotPenalty_eq_zero_iff x).mpr (by simpa using hk)
      obtain ⟨a, _, huniq⟩ := (oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec hx).mp h1
      exact (huniq i hi).trans (huniq j hj).symm
  · intro huniq
    by_cases hex : ∃ i, x i = 1
    · right
      obtain ⟨i, hi⟩ := hex
      have h1 : oneHotPenalty x = 0 :=
        (oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec hx).mpr
          ⟨i, hi, fun j hj ↦ huniq j i hj hi⟩
      have hsum1 : ∑ a, x a = 1 := (oneHotPenalty_eq_zero_iff x).mp h1
      exact_mod_cast (hk.symm.trans hsum1)
    · left
      push Not at hex
      have hsum0 : ∑ a, x a = 0 := Finset.sum_eq_zero fun a _ ↦ by
        rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx a with ha0 | ha1
        · exact ha0
        · exact absurd ha1 (hex a)
      exact_mod_cast (hk.symm.trans hsum0)

/-- Every binary vector `x ∈ {0, 1}^ι` with `halfHotPenalty x ≠ 1` satisfies
`9 ≤ halfHotPenalty x`. -/
theorem nine_le_halfHotPenalty_of_isBinaryVec_ne
    {x : ι → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) (hne : halfHotPenalty x ≠ 1) :
    9 ≤ halfHotPenalty x := by
  obtain ⟨k, hk⟩ := exists_nat_sum_eq_of_isBinaryVec hx
  have hk0 : k ≠ 0 := fun h ↦ hne (by rw [halfHotPenalty_eq_one_add, hk, h]; norm_num)
  have hk1 : k ≠ 1 := fun h ↦ hne (by rw [halfHotPenalty_eq_one_add, hk, h]; norm_num)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  rw [halfHotPenalty_eq_one_add, hk]
  nlinarith

end OneHotHalfHot

/-! ### Bipartite assignment / permutation matrix penalty -/

section BijectionPenalty

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Quadratic bipartite assignment penalty
`(∑ v, (1 - ∑ i, x v i)^2) + ∑ i, (1 - ∑ v, x v i)^2` enforcing row and column one-hot
constraints on `Matrix V I ℝ`. -/
def bijectionPenalty (x : Matrix V I ℝ) : ℝ :=
  (∑ v, (1 - ∑ i, x v i) ^ 2) + ∑ i, (1 - ∑ v, x v i) ^ 2

lemma bijectionPenalty_def (x : Matrix V I ℝ) :
    bijectionPenalty x = (∑ v, (1 - ∑ i, x v i) ^ 2) + ∑ i, (1 - ∑ v, x v i) ^ 2 := rfl

@[simp, grind =] lemma bijectionPenalty_apply (x : Matrix V I ℝ) :
    bijectionPenalty x = (∑ v, (1 - ∑ i, x v i) ^ 2) + ∑ i, (1 - ∑ v, x v i) ^ 2 := rfl

/-- `bijectionPenalty` is always nonnegative. -/
theorem bijectionPenalty_nonneg (x : Matrix V I ℝ) : 0 ≤ bijectionPenalty x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On binary matrices `x ∈ {0, 1}^{V × I}`, `bijectionPenalty x = 0` iff `x` is the
permutation matrix of a bijection `f : I ≃ V`. -/
theorem bijectionPenalty_eq_zero_iff_exists_equiv [DecidableEq V]
    {x : Matrix V I ℝ} (hx : PaperLib.UnitCommitment.IsBinaryMatrix x) :
    bijectionPenalty x = 0 ↔ ∃ f : I ≃ V, x = Matrix.of fun v i ↦ if f i = v then 1 else 0 := by
  classical
  constructor
  · intro h0
    have hrow_nonneg : ∀ v, 0 ≤ (1 - ∑ i, x v i) ^ 2 := fun _ ↦ sq_nonneg _
    have hcol_nonneg : ∀ i, 0 ≤ (1 - ∑ v, x v i) ^ 2 := fun _ ↦ sq_nonneg _
    have hrow_sum_nonneg : 0 ≤ ∑ v, (1 - ∑ i, x v i) ^ 2 :=
      Finset.sum_nonneg fun v _ ↦ hrow_nonneg v
    have hcol_sum_nonneg : 0 ≤ ∑ i, (1 - ∑ v, x v i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ hcol_nonneg i
    rw [bijectionPenalty_def] at h0
    have hrow_sum_zero : ∑ v, (1 - ∑ i, x v i) ^ 2 = 0 := by linarith
    have hcol_sum_zero : ∑ i, (1 - ∑ v, x v i) ^ 2 = 0 := by linarith
    have hrow_zero : ∀ v, oneHotPenalty (x v) = 0 := fun v ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hrow_nonneg w).mp
        hrow_sum_zero v (Finset.mem_univ v)
    have hcol_zero : ∀ i, oneHotPenalty (fun v ↦ x v i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hcol_nonneg j).mp
        hcol_sum_zero i (Finset.mem_univ i)
    have hrow_uniq : ∀ v, ∃! i, x v i = 1 := fun v ↦
      (oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec (fun i ↦ hx v i)).mp (hrow_zero v)
    have hcol_uniq : ∀ i, ∃! v, x v i = 1 := fun i ↦
      (oneHotPenalty_eq_zero_iff_existsUnique_of_isBinaryVec (fun v ↦ hx v i)).mp (hcol_zero i)
    refine ⟨⟨fun i ↦ (hcol_uniq i).choose, fun v ↦ (hrow_uniq v).choose, ?_, ?_⟩, ?_⟩
    · intro i
      exact ((hrow_uniq ((hcol_uniq i).choose)).choose_spec.2 i
        (hcol_uniq i).choose_spec.1).symm
    · intro v
      exact ((hcol_uniq ((hrow_uniq v).choose)).choose_spec.2 v
        (hrow_uniq v).choose_spec.1).symm
    · ext v i
      simp only [Matrix.of_apply]
      split_ifs with hfi
      · rw [← hfi]
        exact (hcol_uniq i).choose_spec.1
      · rcases (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx v i with hv0 | hv1
        · exact hv0
        · exact absurd ((hcol_uniq i).choose_spec.2 v hv1) (Ne.symm hfi)
  · rintro ⟨f, rfl⟩
    have hrow : ∀ v : V, ∑ i : I, (if f i = v then (1 : ℝ) else 0) = 1 := fun v ↦ by
      rw [← Equiv.sum_comp f.symm (fun i ↦ if f i = v then (1 : ℝ) else 0)]
      simp
    have hcol : ∀ i : I, ∑ v : V, (if f i = v then (1 : ℝ) else 0) = 1 := fun i ↦ by
      simp
    simp only [bijectionPenalty_def, Matrix.of_apply, hrow, hcol, sub_self,
      zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]

/-- For any binary matrix `x ∈ {0, 1}^{V × I}` with `Fintype.card V = Fintype.card I`,
`bijectionPenalty x` is an even integer (`∃ k : ℤ, bijectionPenalty x = 2 * k`). -/
theorem even_bijectionPenalty_of_isBinary {x : Matrix V I ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryMatrix x) (hcard : Fintype.card V = Fintype.card I) :
    ∃ k : ℤ, bijectionPenalty x = 2 * k := by
  classical
  let b : Matrix V I ℤ := Matrix.of fun v i ↦ if x v i = 1 then 1 else 0
  have hxb : ∀ v i, x v i = (b v i : ℝ) := fun v i ↦ by
    rcases (PaperLib.UnitCommitment.isBinaryMatrix_iff x).mp hx v i with h | h <;> simp [b, h]
  let P : ℤ := (∑ v, (1 - ∑ i, b v i) ^ 2) + ∑ i, (1 - ∑ v, b v i) ^ 2
  have hcast : bijectionPenalty x = (P : ℝ) := by
    rw [bijectionPenalty_def]
    simp only [P, Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_one, ← hxb]
  let r : V → ℤ := fun v ↦ ∑ i, b v i
  let c : I → ℤ := fun i ↦ ∑ v, b v i
  have hrc : ∑ v, r v = ∑ i, c i := Finset.sum_comm
  have hsq_even : ∀ n : ℤ, Even (n ^ 2 - n) := fun n ↦ by
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨2 * m ^ 2 - m, by ring⟩
    · exact ⟨2 * m ^ 2 + m, by ring⟩
  have hP_eq : P = 2 * ((Fintype.card V : ℤ) - ∑ v, r v) +
      (∑ v, (r v ^ 2 - r v)) + (∑ i, (c i ^ 2 - c i)) := by
    have hr1 : ∑ v, (1 - r v) ^ 2 =
        (Fintype.card V : ℤ) - 2 * ∑ v, r v + ∑ v, r v ^ 2 := by
      calc
        ∑ v, (1 - r v) ^ 2 = ∑ v, (1 - 2 * r v + r v ^ 2) :=
          Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (∑ _v : V, (1 : ℤ)) - 2 * ∑ v, r v + ∑ v, r v ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (Fintype.card V : ℤ) - 2 * ∑ v, r v + ∑ v, r v ^ 2 := by simp
    have hc1 : ∑ i, (1 - c i) ^ 2 =
        (Fintype.card I : ℤ) - 2 * ∑ i, c i + ∑ i, c i ^ 2 := by
      calc
        ∑ i, (1 - c i) ^ 2 = ∑ i, (1 - 2 * c i + c i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ _i : I, (1 : ℤ)) - 2 * ∑ i, c i + ∑ i, c i ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (Fintype.card I : ℤ) - 2 * ∑ i, c i + ∑ i, c i ^ 2 := by simp
    have hr2 : ∑ v, (r v ^ 2 - r v) = (∑ v, r v ^ 2) - ∑ v, r v :=
      Finset.sum_sub_distrib (fun v ↦ r v ^ 2) r
    have hc2 : ∑ i, (c i ^ 2 - c i) = (∑ i, c i ^ 2) - ∑ i, c i :=
      Finset.sum_sub_distrib (fun i ↦ c i ^ 2) c
    dsimp only [P]
    rw [hr1, hc1, hr2, hc2, hcard, hrc]
    ring
  have hP_even : Even P := by
    rw [hP_eq]
    exact ((even_two_mul _).add
      (Finset.even_sum (f := fun v ↦ r v ^ 2 - r v) fun v _ ↦ hsq_even (r v))).add
      (Finset.even_sum (f := fun i ↦ c i ^ 2 - c i) fun i _ ↦ hsq_even (c i))
  obtain ⟨k, hk⟩ := hP_even
  exact ⟨k, by rw [hcast, hk, Int.cast_add]; ring⟩

/-- Every binary matrix `x ∈ {0, 1}^{V × I}` with `Fintype.card V = Fintype.card I` and
`bijectionPenalty x ≠ 0` satisfies `2 ≤ bijectionPenalty x`. -/
theorem two_le_bijectionPenalty_of_isBinary_ne {x : Matrix V I ℝ}
    (hx : PaperLib.UnitCommitment.IsBinaryMatrix x) (hcard : Fintype.card V = Fintype.card I)
    (hne : bijectionPenalty x ≠ 0) :
    2 ≤ bijectionPenalty x := by
  obtain ⟨k, hk⟩ := even_bijectionPenalty_of_isBinary hx hcard
  have hnonneg : 0 ≤ bijectionPenalty x := bijectionPenalty_nonneg x
  have hk_nonneg : (0 : ℝ) ≤ k := by linarith
  have hk_int_nonneg : 0 ≤ k := by exact_mod_cast hk_nonneg
  have hk_ne : k ≠ 0 := fun h0 ↦ hne (by rw [hk, h0, Int.cast_zero, mul_zero])
  have hk_ge_one : 1 ≤ k := by omega
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge_one
  linarith

end BijectionPenalty

/-! ### Unary slack encoding and quadratic penalty -/

section UnarySlack

/-- Unary slack decoded value `∑ c : Fin Ω, y c` for `y : Fin Ω → ℝ`. -/
def unarySlackSum {Ω : ℕ} (y : Fin Ω → ℝ) : ℝ := ∑ c : Fin Ω, y c

lemma unarySlackSum_def {Ω : ℕ} (y : Fin Ω → ℝ) : unarySlackSum y = ∑ c : Fin Ω, y c := rfl

@[simp, grind =] lemma unarySlackSum_apply {Ω : ℕ} (y : Fin Ω → ℝ) :
    unarySlackSum y = ∑ c : Fin Ω, y c := rfl

/-- Every entrywise nonnegative unary slack vector decodes to a nonnegative real value. -/
theorem unarySlackSum_nonneg {Ω : ℕ} {y : Fin Ω → ℝ} (hy : ∀ c, 0 ≤ y c) :
    0 ≤ unarySlackSum y :=
  Finset.sum_nonneg fun c _ ↦ hy c

/-- Every unary slack vector bounded entrywise by `1` decodes to at most `Ω`. -/
theorem unarySlackSum_le {Ω : ℕ} {y : Fin Ω → ℝ} (hy : ∀ c, y c ≤ 1) :
    unarySlackSum y ≤ Ω := by
  calc
    unarySlackSum y ≤ ∑ _c : Fin Ω, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦ hy c
    _ = Ω := by simp

/-- Quadratic unary slack penalty `(unarySlackSum y - s)^2` enforcing `∑ c : Fin Ω, y c = s`. -/
def unarySlackPenalty {Ω : ℕ} (s : ℝ) (y : Fin Ω → ℝ) : ℝ := (unarySlackSum y - s) ^ 2

lemma unarySlackPenalty_def {Ω : ℕ} (s : ℝ) (y : Fin Ω → ℝ) :
    unarySlackPenalty s y = (unarySlackSum y - s) ^ 2 := rfl

@[simp, grind =] lemma unarySlackPenalty_apply {Ω : ℕ} (s : ℝ) (y : Fin Ω → ℝ) :
    unarySlackPenalty s y = (∑ c : Fin Ω, y c - s) ^ 2 := rfl

/-- `unarySlackPenalty` is always nonnegative. -/
theorem unarySlackPenalty_nonneg {Ω : ℕ} (s : ℝ) (y : Fin Ω → ℝ) :
    0 ≤ unarySlackPenalty s y :=
  sq_nonneg _

/-- `unarySlackPenalty s y` vanishes if and only if `unarySlackSum y = s`. -/
theorem unarySlackPenalty_eq_zero_iff {Ω : ℕ} (s : ℝ) (y : Fin Ω → ℝ) :
    unarySlackPenalty s y = 0 ↔ unarySlackSum y = s := by
  rw [unarySlackPenalty_def, sq_eq_zero_iff, sub_eq_zero]

/-- **Exact Unary Slack Representability Theorem**: an integer `k : ℤ` admits an `Ω`-bit
unary binary representation `∑ c : Fin Ω, y c = k` if and only if `0 ≤ k ∧ k ≤ Ω`. -/
theorem exists_isBinaryVec_unarySlackSum_eq_iff {Ω : ℕ} (k : ℤ) :
    (∃ y : Fin Ω → ℝ, PaperLib.UnitCommitment.IsBinaryVec y ∧ unarySlackSum y = (k : ℝ)) ↔
      0 ≤ k ∧ k ≤ Ω := by
  constructor
  · rintro ⟨y, hy, hsum⟩
    have hnonneg : (0 : ℝ) ≤ k := hsum ▸ unarySlackSum_nonneg fun c ↦ hy.nonneg c
    have hle : (k : ℝ) ≤ Ω := hsum ▸ unarySlackSum_le fun c ↦ hy.le_one c
    exact ⟨by exact_mod_cast hnonneg, by exact_mod_cast hle⟩
  · rintro ⟨hk0, hkΩ⟩
    let m : ℕ := k.toNat
    have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg hk0
    have hm_le : m ≤ Ω := by omega
    let y : Fin Ω → ℝ := fun c ↦ if (c : ℕ) < m then 1 else 0
    refine ⟨y, (PaperLib.UnitCommitment.isBinaryVec_iff y).mpr fun c ↦ ?_, ?_⟩
    · dsimp only [y]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · have hcard : (Finset.univ.filter fun c : Fin Ω ↦ (c : ℕ) < m).card = m := by
        have hbij : (Finset.univ.filter fun c : Fin Ω ↦ (c : ℕ) < m).card =
            (Finset.univ : Finset (Fin m)).card :=
          Finset.card_bij
            (fun c hc ↦ ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hm_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        simpa using hbij
      have hsum : unarySlackSum y =
          ((Finset.univ.filter fun c : Fin Ω ↦ (c : ℕ) < m).card : ℝ) := by
        rw [unarySlackSum_def, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        dsimp only [y]; split_ifs <;> simp
      rw [hsum, hcard]
      exact_mod_cast hm_eq

/-- An integer `k : ℤ` admits an `Ω`-bit binary vector zeroing `unarySlackPenalty k y` if and
only if `0 ≤ k ∧ k ≤ Ω`. -/
theorem exists_isBinaryVec_unarySlackPenalty_eq_zero_iff {Ω : ℕ} (k : ℤ) :
    (∃ y : Fin Ω → ℝ, PaperLib.UnitCommitment.IsBinaryVec y ∧ unarySlackPenalty (k : ℝ) y = 0) ↔
      0 ≤ k ∧ k ≤ Ω := by
  simp only [unarySlackPenalty_eq_zero_iff, exists_isBinaryVec_unarySlackSum_eq_iff]

end UnarySlack

/-! ### Complement-partition incentive vs. penalty duality -/

section PartitionDuality

variable {Ω : Type*} [Fintype Ω]

/-- Complement-partition linear incentive `-∑ ω ∈ Finset.univ.filter P, z ω` rewarding
coordinates in `P`. -/
def partitionIncentive (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) : ℝ :=
  -∑ ω ∈ Finset.univ.filter P, z ω

lemma partitionIncentive_def (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) :
    partitionIncentive P z = -∑ ω ∈ Finset.univ.filter P, z ω := rfl

@[simp, grind =] lemma partitionIncentive_apply (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) :
    partitionIncentive P z = -∑ ω ∈ Finset.univ.filter P, z ω := rfl

/-- Complement-partition linear penalty `∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ P ω), z ω`
penalizing coordinates outside `P`. -/
def partitionPenalty (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ P ω), z ω

lemma partitionPenalty_def (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) :
    partitionPenalty P z = ∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ P ω), z ω := rfl

@[simp, grind =] lemma partitionPenalty_apply (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) :
    partitionPenalty P z = ∑ ω ∈ Finset.univ.filter (fun ω ↦ ¬ P ω), z ω := rfl

/-- Complement-partition conservation identity:
`partitionPenalty P z - partitionIncentive P z = ∑ ω, z ω`. -/
theorem partitionPenalty_sub_partitionIncentive
    (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) :
    partitionPenalty P z - partitionIncentive P z = ∑ ω, z ω := by
  rw [partitionPenalty_def, partitionIncentive_def, sub_neg_eq_add, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ P z

/-- Complement-partition duality identity:
`partitionIncentive P z = partitionPenalty P z - ∑ ω, z ω`. -/
theorem partitionIncentive_eq_partitionPenalty_sub
    (P : Ω → Prop) [DecidablePred P] (z : Ω → ℝ) :
    partitionIncentive P z = partitionPenalty P z - ∑ ω, z ω := by
  linarith [partitionPenalty_sub_partitionIncentive P z]

/-- **Complement-Partition Global Minimizer Preservation**: on any feasible set `S` of constant
total sum `∑ ω, z ω = M`, replacing `partitionPenalty P` by `partitionIncentive P` preserves
global minimizers. -/
theorem isMinOn_add_partitionIncentive_iff
    (P : Ω → Prop) [DecidablePred P] (f : (Ω → ℝ) → ℝ) (S : Set (Ω → ℝ)) (M : ℝ)
    (hsum : ∀ z ∈ S, ∑ ω, z ω = M) {z₀ : Ω → ℝ} (hz₀ : z₀ ∈ S) :
    IsMinOn (fun z ↦ f z + partitionIncentive P z) S z₀ ↔
      IsMinOn (fun z ↦ f z + partitionPenalty P z) S z₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun z hz ↦ ?_
  have h1 : partitionIncentive P z₀ = partitionPenalty P z₀ - M := by
    rw [partitionIncentive_eq_partitionPenalty_sub, hsum z₀ hz₀]
  have h2 : partitionIncentive P z = partitionPenalty P z - M := by
    rw [partitionIncentive_eq_partitionPenalty_sub, hsum z hz]
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- The incentive subset `P` has strictly fewer elements than its complement `¬ P` if and only
if `2 * (Finset.univ.filter P).card < Fintype.card Ω`. -/
theorem card_filter_lt_card_filter_not (P : Ω → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card < (Finset.univ.filter (fun ω ↦ ¬ P ω)).card ↔
      2 * (Finset.univ.filter P).card < Fintype.card Ω := by
  have hsum : (∑ _ω ∈ Finset.univ.filter P, 1) +
      (∑ _ω ∈ Finset.univ.filter (fun ω ↦ ¬ P ω), 1) = ∑ _ω : Ω, 1 :=
    Finset.sum_filter_add_sum_filter_not Finset.univ P (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
  omega

end PartitionDuality

/-! ### Two-coordinate witnesses -/

section Witnesses

/-- Positive and negative `Fin 2` witnesses for one-hot, half-hot, bipartite bijection, unary
slack, and complement-partition duality constructions. -/
theorem assignment_fin_two_witnesses :
    oneHotPenalty (![(1 : ℝ), 0]) = 0 ∧
      oneHotPenalty (![(1 : ℝ), 1]) = 1 ∧
      halfHotPenalty (![(0 : ℝ), 0]) = 1 ∧
      halfHotPenalty (![(1 : ℝ), 0]) = 1 ∧
      halfHotPenalty (![(1 : ℝ), 1]) = 9 ∧
      bijectionPenalty (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      bijectionPenalty (Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) = 2 ∧
      unarySlackPenalty 1 ![1, 0] = 0 ∧
      unarySlackPenalty 1 ![0, 0] = 1 ∧
      partitionPenalty (fun i : Fin 2 ↦ i = 0) ![3, 2] -
        partitionIncentive (fun i : Fin 2 ↦ i = 0) ![3, 2] = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Finset.sum_filter, Fin.sum_univ_two]
  all_goals norm_num

end Witnesses

end Optimization.Qubo
