module

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import PaperLib.NumberTheory.Diophantine.NonnegLinear

import Mathlib.Data.Sym.Card

/-!
# Linear and Bounded Denumerants

This module develops the foundational counting theory of linear and box-bounded denumerants—the
cardinalities of non-negative integer solution sets to a single linear Diophantine equation
`∑ i, a i * x i = b` with non-negative coefficients `a : Fin n → ℕ` and integer target `b : ℤ`.
The `Fin n`-indexed `Nat.linearDenumerantSet` and `Nat.linearDenumerant` specialize the canonical
`Fintype`-polymorphic `Nat.coinRepSet` and `Nat.denumerant` from
`PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius`.

## Main declarations

- `Nat.linearDenumerantSet`, `Nat.linearDenumerant`: `Fin n` specializations of `Nat.coinRepSet`
  and `Nat.denumerant`, with finiteness (`Nat.finite_linearDenumerantSet`), finite filter formula
  (`Nat.linearDenumerant_eq_card_filter`), vanishing for negative targets
  (`Nat.linearDenumerant_of_neg`), and uniqueness at zero (`Nat.linearDenumerant_zero`).
- `Nat.boundedDenumerantSet`, `Nat.boundedDenumerant`: box-constrained solution set
  `{x : Fin n → ℕ | (∀ i, x i < d i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = b}` and its cardinality,
  with finiteness (`Nat.finite_boundedDenumerantSet`), filter formula
  (`Nat.boundedDenumerant_eq_card_filter`), vanishing bounds (`Nat.boundedDenumerant_of_neg`,
  `Nat.boundedDenumerant_of_gt_sum`), and binary two-step recursion
  (`Nat.boundedDenumerant_two_step`).
- `Nat.truncChoose`: truncated binomial coefficient `if (m : ℤ) ≤ k then k.toNat.choose m else 0`.
- `Nat.linearDenumerant_const_one`, `Nat.linearDenumerant_const_one_eq_ite`: stars-and-bars
  evaluation for unit coefficients `a = fun _ ↦ 1`.
- `Nat.boundedDenumerant_eq_alternating_sum`, `Nat.boundedDenumerant_eq_sum_powersetCard`:
  inclusion-exclusion identity expressing a box-bounded denumerant as an alternating sum of
  unbounded linear denumerants.
- `Nat.linearDenumerant_eq_sum_bounded`: Euclidean block decomposition reducing `a` to
  `fun i ↦ d i * a i` over residue representatives `t i < d i`.
- `Nat.prod_dvd_lcm_pow`, `Nat.sum_boundedDenumerant_lcm_eq`: divisibility and coprime
  residue-fiber sum formula over the period `M = Finset.univ.lcm a`.

## References

* Eteri Samsonadze, *On the number of integer non-negative solutions of a linear Diophantine
  equation*, arXiv:2108.04756 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Linear denumerant sets and basic finiteness -/

section LinearDenumerant

/-- The set of non-negative integer tuples `x : Fin n → ℕ` solving
`∑ i, (a i : ℤ) * (x i : ℤ) = b`, specializing `Nat.coinRepSet` to `Fin n`. -/
@[expose] def linearDenumerantSet {n : ℕ} (a : Fin n → ℕ) (b : ℤ) : Set (Fin n → ℕ) :=
  coinRepSet a b

/-- Definitional expansion of `Nat.linearDenumerantSet`. -/
theorem linearDenumerantSet_def {n : ℕ} (a : Fin n → ℕ) (b : ℤ) :
    linearDenumerantSet a b = {x | ∑ i, (a i : ℤ) * (x i : ℤ) = b} := rfl

/-- Membership characterization for `Nat.linearDenumerantSet`. -/
@[simp, grind =]
theorem mem_linearDenumerantSet_iff {n : ℕ} {a : Fin n → ℕ} {b : ℤ} {x : Fin n → ℕ} :
    x ∈ linearDenumerantSet a b ↔ ∑ i, (a i : ℤ) * (x i : ℤ) = b := Iff.rfl

/-- Compatibility of `Nat.linearDenumerantSet` with `Int.IsNonnegInhomogSol`. -/
theorem mem_linearDenumerantSet_iff_isNonnegInhomogSol {n : ℕ} {a : Fin n → ℕ} {b : ℤ}
    {x : Fin n → ℕ} :
    x ∈ linearDenumerantSet a b ↔ Int.IsNonnegInhomogSol (fun i ↦ (a i : ℤ)) b x := by
  rw [mem_linearDenumerantSet_iff, Int.isNonnegInhomogSol_iff]

/-- The linear denumerant counting non-negative integer solutions to `∑ i, a i * x i = b`
(returning `0` when the solution set is infinite), specializing `Nat.denumerant` to `Fin n`. -/
@[expose] noncomputable def linearDenumerant {n : ℕ} (a : Fin n → ℕ) (b : ℤ) : ℕ :=
  denumerant a b

/-- Definitional expansion of `Nat.linearDenumerant`. -/
theorem linearDenumerant_def {n : ℕ} (a : Fin n → ℕ) (b : ℤ) :
    linearDenumerant a b = (linearDenumerantSet a b).ncard := rfl

/-- For negative target `b < 0`, `Nat.linearDenumerant a b` vanishes. -/
@[simp]
theorem linearDenumerant_of_neg {n : ℕ} (a : Fin n → ℕ) {b : ℤ} (hb : b < 0) :
    linearDenumerant a b = 0 :=
  denumerant_of_neg a hb

/-- When all coefficients `a i` are strictly positive, `x = 0` is the unique non-negative solution
for target `0`, so `Nat.linearDenumerant a 0 = 1`. -/
theorem linearDenumerant_zero {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    linearDenumerant a 0 = 1 :=
  denumerant_zero ha

private lemma linearDenumerantSet_eq_coe_filter {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℤ} (hb : 0 ≤ b) :
    linearDenumerantSet a b =
      ↑((Fintype.piFinset fun i ↦ Finset.range (b.toNat / a i + 1)).filter
        fun x ↦ ∑ i, (a i : ℤ) * (x i : ℤ) = b) := by
  ext x
  simp only [mem_linearDenumerantSet_iff, Finset.mem_coe, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun hx ↦ ⟨fun i ↦ ?_, hx⟩, fun h ↦ h.2⟩
  have hle : (a i : ℤ) * (x i : ℤ) ≤ b := hx ▸ Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
  have hle_nat : a i * x i ≤ b.toNat := by
    rw [← Int.toNat_of_nonneg hb] at hle
    exact_mod_cast hle
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (ha i)).mpr (by linarith))

/-- When all coefficients `a i` are strictly positive, `Nat.linearDenumerantSet a b` is finite. -/
theorem finite_linearDenumerantSet {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) (b : ℤ) :
    (linearDenumerantSet a b).Finite :=
  finite_coinRepSet ha b

/-- Explicit finite filter formula for `Nat.linearDenumerant a b` when all coefficients `a i` are
positive and `0 ≤ b`. -/
theorem linearDenumerant_eq_card_filter {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {b : ℤ} (hb : 0 ≤ b) :
    linearDenumerant a b =
      ((Fintype.piFinset fun i ↦ Finset.range (b.toNat / a i + 1)).filter
        fun x ↦ ∑ i, (a i : ℤ) * (x i : ℤ) = b).card := by
  rw [linearDenumerant_def, linearDenumerantSet_eq_coe_filter ha hb, Set.ncard_coe_finset]

end LinearDenumerant

/-! ### Box-bounded denumerants -/

section BoundedDenumerant

/-- The set of non-negative integer tuples `x : Fin n → ℕ` solving
`∑ i, (a i : ℤ) * (x i : ℤ) = b` within the strict box `∀ i, x i < d i`. -/
@[expose] def boundedDenumerantSet {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) : Set (Fin n → ℕ) :=
  {x | (∀ i, x i < d i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = b}

/-- Definitional expansion of `Nat.boundedDenumerantSet`. -/
theorem boundedDenumerantSet_def {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) :
    boundedDenumerantSet a d b = {x | (∀ i, x i < d i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = b} := rfl

/-- Membership characterization for `Nat.boundedDenumerantSet`. -/
@[grind =]
theorem mem_boundedDenumerantSet_iff {n : ℕ} {a d : Fin n → ℕ} {b : ℤ} {x : Fin n → ℕ} :
    x ∈ boundedDenumerantSet a d b ↔
      (∀ i, x i < d i) ∧ ∑ i, (a i : ℤ) * (x i : ℤ) = b := Iff.rfl

/-- The box-bounded denumerant counting solutions `x : Fin n → ℕ` with `∀ i, x i < d i` and
`∑ i, (a i : ℤ) * (x i : ℤ) = b`. -/
@[expose] noncomputable def boundedDenumerant {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) : ℕ :=
  (boundedDenumerantSet a d b).ncard

/-- Definitional expansion of `Nat.boundedDenumerant`. -/
theorem boundedDenumerant_def {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) :
    boundedDenumerant a d b = (boundedDenumerantSet a d b).ncard := rfl

private lemma boundedDenumerantSet_eq_coe_filter {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) :
    boundedDenumerantSet a d b =
      ↑((Fintype.piFinset fun i ↦ Finset.range (d i)).filter
        fun x ↦ ∑ i, (a i : ℤ) * (x i : ℤ) = b) := by
  ext x
  simp only [mem_boundedDenumerantSet_iff, Finset.mem_coe, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range]

/-- Every box-bounded denumerant solution set `Nat.boundedDenumerantSet a d b` is finite. -/
theorem finite_boundedDenumerantSet {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) :
    (boundedDenumerantSet a d b).Finite := by
  rw [boundedDenumerantSet_eq_coe_filter]
  exact Finset.finite_toSet _

/-- Explicit finite filter formula for `Nat.boundedDenumerant a d b`. -/
theorem boundedDenumerant_eq_card_filter {n : ℕ} (a d : Fin n → ℕ) (b : ℤ) :
    boundedDenumerant a d b =
      ((Fintype.piFinset fun i ↦ Finset.range (d i)).filter
        fun x ↦ ∑ i, (a i : ℤ) * (x i : ℤ) = b).card := by
  rw [boundedDenumerant_def, boundedDenumerantSet_eq_coe_filter, Set.ncard_coe_finset]

/-- For negative target `b < 0`, `Nat.boundedDenumerant a d b` vanishes. -/
@[simp]
theorem boundedDenumerant_of_neg {n : ℕ} (a d : Fin n → ℕ) {b : ℤ} (hb : b < 0) :
    boundedDenumerant a d b = 0 := by
  have hset : boundedDenumerantSet a d b = ∅ := by
    ext x
    simp only [mem_boundedDenumerantSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    have hnn : 0 ≤ ∑ i, (a i : ℤ) * (x i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    omega
  rw [boundedDenumerant_def, hset, Set.ncard_empty]

/-- When `∀ i, 0 < d i` and the target `b` strictly exceeds the maximum box sum
`∑ i, (a i : ℤ) * ((d i : ℤ) - 1)`, `Nat.boundedDenumerant a d b = 0`. -/
theorem boundedDenumerant_of_gt_sum {n : ℕ} (a : Fin n → ℕ) {d : Fin n → ℕ}
    (hd : ∀ i, 0 < d i) {b : ℤ} (hb : (∑ i, (a i : ℤ) * ((d i : ℤ) - 1)) < b) :
    boundedDenumerant a d b = 0 := by
  have hset : boundedDenumerantSet a d b = ∅ := by
    ext x
    simp only [mem_boundedDenumerantSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hsum
    have hle : ∑ i, (a i : ℤ) * (x i : ℤ) ≤ ∑ i, (a i : ℤ) * ((d i : ℤ) - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← Nat.cast_one, ← Nat.cast_sub (hd i)]
      exact_mod_cast Nat.le_sub_one_of_lt (hx i)
    omega
  rw [boundedDenumerant_def, hset, Set.ncard_empty]

private lemma boundedDenumerant_two_step_slice {n : ℕ} (a : Fin (n + 1) → ℕ) (b : ℤ)
    {c : ℕ} (hc : c < 2) :
    {x ∈ boundedDenumerantSet a (fun _ ↦ 2) b | x (Fin.last n) = c}.ncard =
      boundedDenumerant (Fin.init a) (fun _ ↦ 2) (b - (c : ℤ) * (a (Fin.last n) : ℤ)) := by
  rw [boundedDenumerant_def]
  refine Set.ncard_congr (fun x _ ↦ Fin.init x) (fun x hx ↦ ?_) (fun x y hx hy hxy ↦ ?_)
    (fun y hy ↦ ?_)
  · refine ⟨fun i ↦ hx.1.1 i.castSucc, ?_⟩
    have hsum := hx.1.2
    rw [Fin.sum_univ_castSucc, hx.2] at hsum
    have hsum' : ∑ i : Fin n, (Fin.init a i : ℤ) * (Fin.init x i : ℤ) +
        (a (Fin.last n) : ℤ) * (c : ℤ) = b := by
      simpa [Fin.init] using hsum
    change ∑ i : Fin n, (Fin.init a i : ℤ) * (Fin.init x i : ℤ) =
      b - (c : ℤ) * (a (Fin.last n) : ℤ)
    linarith
  · rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hxy, hx.2, hy.2]
  · let x : Fin (n + 1) → ℕ := Fin.snoc y c
    refine ⟨x, ⟨⟨Fin.forall_fin_succ'.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩, by simp [x]⟩, by simp [x]⟩
    · simpa [x] using hy.1 i
    · simpa [x] using hc
    · rw [Fin.sum_univ_castSucc, show x (Fin.last n) = c from by simp [x]]
      have hsum : ∑ i : Fin n, (Fin.init a i : ℤ) * (y i : ℤ) =
          b - (c : ℤ) * (a (Fin.last n) : ℤ) := hy.2
      have hinit : ∑ i : Fin n, (a i.castSucc : ℤ) * (x i.castSucc : ℤ) =
          ∑ i : Fin n, (Fin.init a i : ℤ) * (y i : ℤ) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [x, Fin.init]
      rw [hinit, hsum]; ring

/-- Two-step recursion on the last coordinate for binary-box denumerants (`d = fun _ ↦ 2`). -/
theorem boundedDenumerant_two_step {n : ℕ} (a : Fin (n + 1) → ℕ) (b : ℤ) :
    boundedDenumerant a (fun _ ↦ 2) b =
      boundedDenumerant (Fin.init a) (fun _ ↦ 2) b +
        boundedDenumerant (Fin.init a) (fun _ ↦ 2) (b - a (Fin.last n)) := by
  let S0 : Set (Fin (n + 1) → ℕ) :=
    {x ∈ boundedDenumerantSet a (fun _ ↦ 2) b | x (Fin.last n) = 0}
  let S1 : Set (Fin (n + 1) → ℕ) :=
    {x ∈ boundedDenumerantSet a (fun _ ↦ 2) b | x (Fin.last n) = 1}
  have hunion : boundedDenumerantSet a (fun _ ↦ 2) b = S0 ∪ S1 := by
    ext x
    simp only [S0, S1, Set.mem_union, Set.mem_ofPred_eq, mem_boundedDenumerantSet_iff]
    constructor
    · intro hx
      have hlast : x (Fin.last n) = 0 ∨ x (Fin.last n) = 1 := by
        have := hx.1 (Fin.last n); omega
      rcases hlast with h0 | h1
      · left; exact ⟨hx, h0⟩
      · right; exact ⟨hx, h1⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun _ hx0 hx1 ↦ by
    have h0 : _ = 0 := hx0.2
    have h1 : _ = 1 := hx1.2
    omega
  have hfin0 : S0.Finite := (finite_boundedDenumerantSet a (fun _ ↦ 2) b).subset fun _ h ↦ h.1
  have hfin1 : S1.Finite := (finite_boundedDenumerantSet a (fun _ ↦ 2) b).subset fun _ h ↦ h.1
  have heq0 : S0.ncard = boundedDenumerant (Fin.init a) (fun _ ↦ 2) b := by
    simpa [S0] using boundedDenumerant_two_step_slice a b (c := 0) (by decide)
  have heq1 : S1.ncard = boundedDenumerant (Fin.init a) (fun _ ↦ 2) (b - a (Fin.last n)) := by
    simpa [S1] using boundedDenumerant_two_step_slice a b (c := 1) (by decide)
  rw [boundedDenumerant_def, hunion, Set.ncard_union_eq hdisj hfin0 hfin1, heq0, heq1]

end BoundedDenumerant

/-! ### Truncated binomial coefficients and stars-and-bars -/

section StarsAndBars

/-- Truncated integer-argument binomial coefficient: `k.toNat.choose m` when `(m : ℤ) ≤ k`,
and `0` otherwise. -/
@[expose] def truncChoose (k : ℤ) (m : ℕ) : ℕ :=
  if (m : ℤ) ≤ k then k.toNat.choose m else 0

/-- Definitional expansion of `Nat.truncChoose`. -/
theorem truncChoose_def (k : ℤ) (m : ℕ) :
    truncChoose k m = if (m : ℤ) ≤ k then k.toNat.choose m else 0 := rfl

/-- Evaluation of `Nat.truncChoose k m` when `(m : ℤ) ≤ k`. -/
@[simp]
theorem truncChoose_of_le {k : ℤ} {m : ℕ} (h : (m : ℤ) ≤ k) :
    truncChoose k m = k.toNat.choose m :=
  ite_eq_left h

/-- Vanishing of `Nat.truncChoose k m` when `k < (m : ℤ)`. -/
@[simp]
theorem truncChoose_of_lt {k : ℤ} {m : ℕ} (h : k < (m : ℤ)) :
    truncChoose k m = 0 :=
  ite_eq_right (not_le_of_gt h)

/-- For any non-negative integer `0 ≤ k`, `Nat.truncChoose k m` agrees with `k.toNat.choose m`. -/
theorem truncChoose_nonneg_eq_choose {k : ℤ} (hk : 0 ≤ k) (m : ℕ) :
    truncChoose k m = k.toNat.choose m := by
  by_cases hm : (m : ℤ) ≤ k
  · exact truncChoose_of_le hm
  · push Not at hm
    rw [truncChoose_of_lt hm, Nat.choose_eq_zero_of_lt]
    omega

/-- **Stars-and-bars formula** for the unit-coefficient linear denumerant (`1 ≤ n`, `d : ℤ`) in
terms of `Nat.truncChoose`. -/
theorem linearDenumerant_const_one {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    linearDenumerant (fun _ : Fin n ↦ 1) d = truncChoose (d + n - 1) (n - 1) := by
  rcases lt_or_ge d 0 with hd | hd
  · rw [linearDenumerant_of_neg _ hd, truncChoose_of_lt (by omega)]
  · let k := d.toNat
    have hdk : d = (k : ℤ) := (Int.toNat_of_nonneg hd).symm
    have hset : linearDenumerantSet (fun _ : Fin n ↦ 1) d =
        ↑(Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) := by
      ext x
      simp only [mem_linearDenumerantSet_iff, Nat.cast_one, one_mul, hdk, Finset.mem_coe,
        Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
      exact_mod_cast Iff.rfl
    have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k).card =
        (k + n - 1).choose (n - 1) := by
      rw [← Finset.map_sym_eq_piAntidiag Finset.univ k, Finset.card_map, Finset.sym_univ,
        Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
      rw [show n + k - 1 = k + n - 1 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have htrunc : truncChoose (d + n - 1) (n - 1) = (k + n - 1).choose (n - 1) := by
      rw [truncChoose_of_le (by omega)]
      congr 1
      omega
    rw [linearDenumerant_def, hset, Set.ncard_coe_finset, hcard, htrunc]

/-- Piecewise binomial form of the stars-and-bars formula (`1 ≤ n`, `d : ℤ`). -/
theorem linearDenumerant_const_one_eq_ite {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    linearDenumerant (fun _ : Fin n ↦ 1) d =
      if 0 ≤ d then (d.toNat + n - 1).choose (n - 1) else 0 := by
  rw [linearDenumerant_const_one hn d]
  split_ifs with hd
  · rw [truncChoose_nonneg_eq_choose (by omega)]
    congr 1
    omega
  · exact truncChoose_of_lt (by omega)

end StarsAndBars

/-! ### Box inclusion-exclusion -/

section BoxInclusionExclusion

/-- **Box inclusion-exclusion identity**: for strictly positive coefficients `a : Fin n → ℕ`,
arbitrary upper bounds `d : Fin n → ℕ`, and `b : ℤ`, the box-bounded denumerant equals the
alternating sum over subsets `S : Finset (Fin n)` of shifted unbounded denumerants. -/
theorem boundedDenumerant_eq_alternating_sum {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (d : Fin n → ℕ) (b : ℤ) :
    (boundedDenumerant a d b : ℤ) =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
        (linearDenumerant a (b - ∑ i ∈ S, (a i : ℤ) * (d i : ℤ)) : ℤ) := by
  classical
  rcases lt_or_ge b 0 with hb | hb
  · rw [boundedDenumerant_of_neg a d hb, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hsum_nn : 0 ≤ ∑ i ∈ S, (a i : ℤ) * (d i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [linearDenumerant_of_neg a (by omega), Nat.cast_zero, mul_zero]
  · let B : Finset (Fin n → ℕ) :=
      (Fintype.piFinset fun i ↦ Finset.range (b.toNat / a i + 1)).filter
        fun x ↦ ∑ i, (a i : ℤ) * (x i : ℤ) = b
    have hB_coe : (B : Set (Fin n → ℕ)) = linearDenumerantSet a b :=
      (linearDenumerantSet_eq_coe_filter ha hb).symm
    have hshift (S : Finset (Fin n)) :
        linearDenumerant a (b - ∑ i ∈ S, (a i : ℤ) * (d i : ℤ)) =
          (B.filter fun x ↦ ∀ i ∈ S, d i ≤ x i).card := by
      rw [linearDenumerant_def, ← Set.ncard_coe_finset]
      let shift : Fin n → ℕ := fun i ↦ if i ∈ S then d i else 0
      have hsum_shift : ∑ i, (a i : ℤ) * (shift i : ℤ) = ∑ i ∈ S, (a i : ℤ) * (d i : ℤ) := by
        simp only [shift, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter]
      refine Set.ncard_congr (fun y _ i ↦ y i + shift i) (fun y hy ↦ ?_)
        (fun y₁ y₂ _ _ hxy ↦ funext fun i ↦ Nat.add_right_cancel (congrFun hxy i))
        (fun x hx ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hB_coe,
          mem_linearDenumerantSet_iff]
        refine ⟨?_, fun i hi ↦ ?_⟩
        · have hy' : ∑ i, (a i : ℤ) * (y i : ℤ) = b - ∑ i ∈ S, (a i : ℤ) * (d i : ℤ) := hy
          simp only [Nat.cast_add, mul_add, Finset.sum_add_distrib, hy', hsum_shift]
          ring
        · simp [shift, hi]
      · rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, hB_coe,
          mem_linearDenumerantSet_iff] at hx
        have hle (i : Fin n) : shift i ≤ x i := by
          dsimp only [shift]
          split_ifs with hi
          · exact hx.2 i hi
          · exact Nat.zero_le _
        refine ⟨fun i ↦ x i - shift i, ?_, funext fun i ↦ Nat.sub_add_cancel (hle i)⟩
        rw [mem_linearDenumerantSet_iff]
        have hsub : ∑ i, (a i : ℤ) * ((x i - shift i : ℕ) : ℤ) =
            ∑ i, (a i : ℤ) * (x i : ℤ) - ∑ i, (a i : ℤ) * (shift i : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.cast_sub (hle i), mul_sub]
        rw [hsub, hx.1, hsum_shift]
    have hsum_eq :
        ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
          (linearDenumerant a (b - ∑ i ∈ S, (a i : ℤ) * (d i : ℤ)) : ℤ) =
        ∑ x ∈ B, ∑ S : Finset (Fin n),
          if (∀ i ∈ S, d i ≤ x i) then (-1 : ℤ) ^ S.card else 0 := by
      simp_rw [hshift]
      calc ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card *
              (((B.filter fun x ↦ ∀ i ∈ S, d i ≤ x i).card : ℕ) : ℤ)
          = ∑ S : Finset (Fin n), ∑ x ∈ B,
              if (∀ i ∈ S, d i ≤ x i) then (-1 : ℤ) ^ S.card else 0 := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ x ∈ B, ∑ S : Finset (Fin n),
              if (∀ i ∈ S, d i ≤ x i) then (-1 : ℤ) ^ S.card else 0 := Finset.sum_comm
    have hinner (x : Fin n → ℕ) :
        (∑ S : Finset (Fin n), if (∀ i ∈ S, d i ≤ x i) then (-1 : ℤ) ^ S.card else 0) =
          if (∀ i, x i < d i) then 1 else 0 := by
      let U : Finset (Fin n) := Finset.univ.filter fun i ↦ d i ≤ x i
      have hU_eq : (∑ S : Finset (Fin n),
            if (∀ i ∈ S, d i ≤ x i) then (-1 : ℤ) ^ S.card else 0) =
          ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext S; simp [U, Finset.subset_iff]) fun _ _ ↦ rfl
      rw [hU_eq, Finset.sum_powerset_neg_one_pow_card]
      have hU_empty : U = ∅ ↔ ∀ i, x i < d i := by
        simp [U, Finset.eq_empty_iff_forall_notMem, not_le]
      simp [hU_empty]
    have hbound : (boundedDenumerant a d b : ℤ) =
        ∑ x ∈ B, if (∀ i, x i < d i) then (1 : ℤ) else 0 := by
      have hset : boundedDenumerantSet a d b = ↑(B.filter fun x ↦ ∀ i, x i < d i) := by
        ext x
        rw [mem_boundedDenumerantSet_iff, Finset.mem_coe, Finset.mem_filter,
          ← Finset.mem_coe, hB_coe, mem_linearDenumerantSet_iff, and_comm]
      rw [boundedDenumerant_def, hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    rw [hbound, hsum_eq]
    exact Finset.sum_congr rfl fun x _ ↦ (hinner x).symm

/-- Powerset-cardinality grouped form of box inclusion-exclusion. -/
theorem boundedDenumerant_eq_sum_powersetCard {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (d : Fin n → ℕ) (b : ℤ) :
    (boundedDenumerant a d b : ℤ) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ m *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (linearDenumerant a (b - ∑ i ∈ S, (a i : ℤ) * (d i : ℤ)) : ℤ) := by
  rw [boundedDenumerant_eq_alternating_sum ha d b]
  have huniv : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by
    ext S; simp
  rw [huniv, Finset.powerset_card_biUnion, Finset.card_univ, Fintype.card_fin,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

end BoxInclusionExclusion

/-! ### Euclidean block decomposition -/

section BlockDecomposition

/-- **Euclidean block decomposition**: for positive coefficients `a` and block sizes `d`, the
linear denumerant `Nat.linearDenumerant a b` splits over residue tuples `t i < d i` into
rescaled linear denumerants with coefficients `fun i ↦ d i * a i`. -/
theorem linearDenumerant_eq_sum_bounded {n : ℕ} {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) (b : ℤ) :
    linearDenumerant a b =
      ∑ t ∈ Fintype.piFinset (fun i ↦ Finset.range (d i)),
        linearDenumerant (fun i ↦ d i * a i) (b - ∑ i, (a i : ℤ) * (t i : ℤ)) := by
  classical
  rcases lt_or_ge b 0 with hb | hb
  · rw [linearDenumerant_of_neg a hb]
    symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hnn : 0 ≤ ∑ i, (a i : ℤ) * (t i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact linearDenumerant_of_neg _ (by omega)
  · let B : Finset (Fin n → ℕ) :=
      (Fintype.piFinset fun i ↦ Finset.range (b.toNat / a i + 1)).filter
        fun x ↦ ∑ i, (a i : ℤ) * (x i : ℤ) = b
    let T : Finset (Fin n → ℕ) := Fintype.piFinset fun i ↦ Finset.range (d i)
    let rem : (Fin n → ℕ) → (Fin n → ℕ) := fun x i ↦ x i % d i
    have hmaps : ∀ x ∈ B, rem x ∈ T := fun x _ ↦
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.mod_lt _ (hd i))
    have hcard_B : linearDenumerant a b = B.card := linearDenumerant_eq_card_filter ha hb
    rw [hcard_B, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_lt : ∀ i, t i < d i := by
      simpa [T, Fintype.mem_piFinset, Finset.mem_range] using ht
    rw [linearDenumerant_def, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ i ↦ x i / d i) (fun x hx ↦ ?_)
      (fun x y hx hy hxy ↦ ?_) (fun q hq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [mem_linearDenumerantSet_iff]
      have hx_sol : ∑ i, (a i : ℤ) * (x i : ℤ) = b := (Finset.mem_filter.mp hx.1).2
      have hdiv (i : Fin n) : ((d i * a i : ℕ) : ℤ) * ((x i / d i : ℕ) : ℤ) =
          (a i : ℤ) * (x i : ℤ) - (a i : ℤ) * (t i : ℤ) := by
        have hti : x i % d i = t i := congrFun hx.2 i
        have hnat : d i * (x i / d i) + t i = x i := hti ▸ Nat.div_add_mod (x i) (d i)
        have hint : (d i : ℤ) * ((x i / d i : ℕ) : ℤ) + (t i : ℤ) = (x i : ℤ) := by
          exact_mod_cast hnat
        calc ((d i * a i : ℕ) : ℤ) * ((x i / d i : ℕ) : ℤ)
            = (a i : ℤ) * ((d i : ℤ) * ((x i / d i : ℕ) : ℤ)) := by rw [Nat.cast_mul]; ring
          _ = (a i : ℤ) * ((x i : ℤ) - (t i : ℤ)) := by rw [eq_sub_of_add_eq hint]
          _ = (a i : ℤ) * (x i : ℤ) - (a i : ℤ) * (t i : ℤ) := by ring
      calc ∑ i, ((d i * a i : ℕ) : ℤ) * ((x i / d i : ℕ) : ℤ)
          = ∑ i, ((a i : ℤ) * (x i : ℤ) - (a i : ℤ) * (t i : ℤ)) :=
            Finset.sum_congr rfl fun i _ ↦ hdiv i
        _ = (∑ i, (a i : ℤ) * (x i : ℤ)) - ∑ i, (a i : ℤ) * (t i : ℤ) := by
            simp only [Finset.sum_sub_distrib]
        _ = b - ∑ i, (a i : ℤ) * (t i : ℤ) := by rw [hx_sol]
    · rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      ext i
      have hq_i : x i / d i = y i / d i := congrFun hxy i
      have hr_x : x i % d i = t i := congrFun hx.2 i
      have hr_y : y i % d i = t i := congrFun hy.2 i
      rw [← Nat.div_add_mod (x i) (d i), ← Nat.div_add_mod (y i) (d i), hq_i, hr_x, hr_y]
    · let x : Fin n → ℕ := fun i ↦ d i * q i + t i
      have hx_sol : ∑ i, (a i : ℤ) * (x i : ℤ) = b := by
        have hq' : ∑ i, ((d i * a i : ℕ) : ℤ) * (q i : ℤ) =
            b - ∑ i, (a i : ℤ) * (t i : ℤ) := hq
        have hsplit : ∑ i, (a i : ℤ) * (x i : ℤ) =
            (∑ i, ((d i * a i : ℕ) : ℤ) * (q i : ℤ)) + ∑ i, (a i : ℤ) * (t i : ℤ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [x, Nat.cast_add, Nat.cast_mul]
          ring
        rw [hsplit, hq', sub_add_cancel]
      have hx_mem_B : x ∈ B := by
        have hx_set : x ∈ linearDenumerantSet a b := hx_sol
        rwa [linearDenumerantSet_eq_coe_filter ha hb, Finset.mem_coe] at hx_set
      have hx_rem : rem x = t := funext fun i ↦ by
        simp [rem, x, Nat.mod_eq_of_lt (ht_lt i)]
      have hx_div : (fun i ↦ x i / d i) = q := funext fun i ↦ by
        simp [x, Nat.mul_add_div (hd i), Nat.div_eq_of_lt (ht_lt i)]
      exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx_mem_B, hx_rem⟩), hx_div⟩

end BlockDecomposition

/-! ### Coprime residue-sum formula -/

section CoprimeFiber

/-- Divisibility of `(Finset.univ.lcm a) ^ (n - 1)` by `∏ i, a i` when `1 ≤ n`, all `a i` are
positive, and `Finset.univ.gcd a = 1`. -/
theorem prod_dvd_lcm_pow {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : Finset.univ.gcd a = 1) :
    (∏ i, a i) ∣ (Finset.univ.lcm a) ^ (n - 1) := by
  let M : ℕ := Finset.univ.lcm a
  have ha_ne (i : Fin n) : a i ≠ 0 := Nat.ne_of_gt (ha i)
  have hprod_ne : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_ne i
  have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ ha_ne i
  rw [← Nat.factorization_le_iff_dvd hprod_ne (pow_ne_zero _ hM_ne), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · have hndvd : ¬ p ∣ Finset.univ.gcd a := by
      rw [hcop]
      exact hp.not_dvd_one
    rw [Finset.dvd_gcd_iff] at hndvd
    push Not at hndvd
    obtain ⟨i₀, _, hi₀⟩ := hndvd
    have hi₀_fac : (a i₀).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hi₀
    have hcard : (Finset.univ.erase i₀).card = n - 1 := by
      have h1 : (Finset.univ.erase i₀).card + 1 = n := by
        simpa using Finset.card_erase_add_one (Finset.mem_univ i₀)
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
      omega
    have hle_sum :
        (∏ i, a i).factorization p ≤ ∑ i ∈ Finset.univ.erase i₀, M.factorization p := by
      rw [Nat.factorization_prod (fun i _ ↦ ha_ne i), FunLike.coe_sum, Finset.sum_apply,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ (a i).factorization p) (Finset.mem_univ i₀),
        hi₀_fac, zero_add]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (Nat.factorization_le_iff_dvd (ha_ne i) hM_ne).mpr
        (Finset.dvd_lcm (Finset.mem_univ i)) p
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul, ← hcard]
    simpa [Finset.sum_const, smul_eq_mul] using hle_sum
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private noncomputable def lcmResidueHom {n : ℕ} (a : Fin n → ℕ) (M : ℕ)
    (ha : ∀ i, 0 < a i) (hM : M ≠ 0) (hdvd : ∀ i, a i ∣ M) :
    (Π i : Fin n, ZMod (M / a i)) →+ ZMod M where
  toFun t := ∑ i, (a i : ZMod M) * ((t i).val : ZMod M)
  map_zero' := by simp
  map_add' t₁ t₂ := by
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have instM : NeZero M := ⟨hM⟩
    have instD (i : Fin n) : NeZero (M / a i) :=
      ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hM_pos (hdvd i)) (ha i))⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.add_apply, ZMod.val_add]
    let d := M / a i
    let q := ((t₁ i).val + (t₂ i).val) / d
    let rem := ((t₁ i).val + (t₂ i).val) % d
    have hq : d * q + rem = (t₁ i).val + (t₂ i).val := Nat.div_add_mod _ _
    have hM_mul : a i * d = M := Nat.mul_div_cancel' (hdvd i)
    have hnat : M * q + a i * rem = a i * ((t₁ i).val + (t₂ i).val) := by
      calc M * q + a i * rem
          = (a i * d) * q + a i * rem := by rw [hM_mul]
        _ = a i * (d * q + rem) := by ring
        _ = a i * ((t₁ i).val + (t₂ i).val) := by rw [hq]
    have hcast := congrArg (Nat.cast (R := ZMod M)) hnat
    simpa [ZMod.natCast_self, mul_add] using hcast

private lemma lcmResidueHom_surjective {n : ℕ} {a : Fin n → ℕ} {M : ℕ}
    (ha : ∀ i, 0 < a i) (hM : M ≠ 0) (hdvd : ∀ i, a i ∣ M) (hcop : Finset.univ.gcd a = 1) :
    Function.Surjective (lcmResidueHom a M ha hM hdvd) := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  have instM : NeZero M := ⟨hM⟩
  have instD (i : Fin n) : NeZero (M / a i) :=
    ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hM_pos (hdvd i)) (ha i))⟩
  have hgcd_one : Int.tupleGcd (fun i ↦ (a i : ℤ)) = 1 := by
    have hdvd1 : Int.tupleGcd (fun i ↦ (a i : ℤ)) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ ↦
        Int.natCast_dvd_natCast.mp (Int.tupleGcd_dvd (fun i ↦ (a i : ℤ)) i)
    rw [hcop] at hdvd1
    exact Nat.dvd_one.mp hdvd1
  intro y
  have hsol : Matrix.IsRowLinearSolvable (fun i ↦ (a i : ℤ)) (y.val : ℤ) := by
    rw [Matrix.isRowLinearSolvable_int_iff_tupleGcd_dvd, hgcd_one]
    exact one_dvd _
  obtain ⟨z, hz⟩ := Matrix.isRowLinearSolvable_iff.mp hsol
  refine ⟨fun i ↦ (z i : ZMod (M / a i)), ?_⟩
  have hterm (i : Fin n) : (a i : ZMod M) * (((z i : ZMod (M / a i)).val : ℕ) : ZMod M) =
      ((a i : ℤ) * z i : ZMod M) := by
    have hmod : (((z i : ZMod (M / a i)).val : ℤ) : ZMod (M / a i)) =
        (z i : ZMod (M / a i)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hmod
    obtain ⟨q, hq⟩ := hmod
    have hM_mul : (a i : ℤ) * ((M / a i : ℕ) : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd i)
    have hdvd_M_int :
        ((M : ℕ) : ℤ) ∣ (a i : ℤ) * z i - (a i : ℤ) * ((z i : ZMod (M / a i)).val : ℤ) := by
      refine ⟨q, ?_⟩
      calc (a i : ℤ) * z i - (a i : ℤ) * ((z i : ZMod (M / a i)).val : ℤ)
          = (a i : ℤ) * (z i - ((z i : ZMod (M / a i)).val : ℤ)) := by ring
        _ = (a i : ℤ) * (((M / a i : ℕ) : ℤ) * q) := by rw [hq]
        _ = (M : ℤ) * q := by rw [← mul_assoc, hM_mul]
    have heq := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mpr hdvd_M_int
    simpa [Int.cast_mul, Int.cast_natCast] using heq
  calc lcmResidueHom a M ha hM hdvd (fun i ↦ (z i : ZMod (M / a i)))
      = ∑ i, (a i : ZMod M) * (((z i : ZMod (M / a i)).val : ℕ) : ZMod M) := rfl
    _ = ∑ i, ((a i : ℤ) * z i : ZMod M) := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((∑ i, (a i : ℤ) * z i : ℤ) : ZMod M) := by push_cast; rfl
    _ = ((y.val : ℕ) : ZMod M) := by
        have hz' : ∑ i, (a i : ℤ) * z i = (y.val : ℤ) := hz
        rw [hz', Int.cast_natCast]
    _ = y := ZMod.natCast_zmod_val y

/-- **Coprime residue-sum formula**: for `1 ≤ n`, positive coprime weights `a : Fin n → ℕ`
(`Finset.univ.gcd a = 1`), period `M = Finset.univ.lcm a`, and residue `r < M`, summing the
box-bounded denumerants on `[0, M / a i)` over targets `r + k * M` (`k < n`) equals
`M ^ (n - 1) / ∏ i, a i`. -/
theorem sum_boundedDenumerant_lcm_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : Finset.univ.gcd a = 1) {r : ℕ} (hr : r < Finset.univ.lcm a) :
    ∑ k ∈ Finset.range n,
      boundedDenumerant a (fun i ↦ Finset.univ.lcm a / a i)
        ((r : ℤ) + k * Finset.univ.lcm a) =
      Finset.univ.lcm a ^ (n - 1) / ∏ i, a i := by
  classical
  let M : ℕ := Finset.univ.lcm a
  have ha_ne (i : Fin n) : a i ≠ 0 := Nat.ne_of_gt (ha i)
  have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ ↦ ha_ne i
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  have instM : NeZero M := ⟨hM_ne⟩
  have hdvd_M (i : Fin n) : a i ∣ M := Finset.dvd_lcm (Finset.mem_univ i)
  have instD (i : Fin n) : NeZero (M / a i) :=
    ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hM_pos (hdvd_M i)) (ha i))⟩
  let f := lcmResidueHom a M ha hM_ne hdvd_M
  have hsurj : Function.Surjective f := lcmResidueHom_surjective ha hM_ne hdvd_M hcop
  let F (h : ZMod M) : Finset (Π i : Fin n, ZMod (M / a i)) :=
    Finset.univ.filter fun t ↦ f t = h
  have hfiber_eq (h : ZMod M) : (F h).card = (F (r : ZMod M)).card := by
    have h0 (u : ZMod M) : (F 0).card = (F u).card := by
      obtain ⟨g₀, hg₀⟩ := hsurj u
      refine Finset.card_bij (fun t _ ↦ t + g₀) (fun t ht ↦ ?_)
        (fun t₁ _ t₂ _ h12 ↦ add_right_cancel h12) (fun s hs ↦ ?_)
      · rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ _, by rw [map_add, ht.2, zero_add, hg₀]⟩
      · rw [Finset.mem_filter] at hs
        refine ⟨s - g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel s g₀⟩
        rw [map_sub, hs.2, hg₀, sub_self]
    exact (h0 h).symm.trans (h0 (r : ZMod M))
  have hcard_G : Fintype.card (Π i : Fin n, ZMod (M / a i)) = M * (F (r : ZMod M)).card := by
    rw [Fintype.card, Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hsum : ∑ h : ZMod M, (F h).card = ∑ _h : ZMod M, (F (r : ZMod M)).card :=
      Finset.sum_congr rfl fun h _ ↦ hfiber_eq h
    simpa [F, Finset.sum_const, ZMod.card] using hsum
  have hcard_G_prod : Fintype.card (Π i : Fin n, ZMod (M / a i)) = ∏ i : Fin n, (M / a i) := by
    simp [Fintype.card_pi, ZMod.card]
  have hpow_n : M ^ n = M * M ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hprod_mul : (∏ i : Fin n, (M / a i)) * (∏ i : Fin n, a i) = M * M ^ (n - 1) := by
    rw [← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ ↦ Nat.div_mul_cancel (hdvd_M i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hpow_n]
  have hdiv_M : (∏ i : Fin n, (M / a i)) = M * (M ^ (n - 1) / ∏ i, a i) := by
    have hprod_pos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
    refine Nat.eq_of_mul_eq_mul_right hprod_pos ?_
    rw [hprod_mul, mul_assoc, Nat.div_mul_cancel (prod_dvd_lcm_pow hn ha hcop)]
  have hF_card : (F (r : ZMod M)).card = M ^ (n - 1) / ∏ i, a i :=
    Nat.eq_of_mul_eq_mul_left hM_pos (by rw [← hcard_G, hcard_G_prod, hdiv_M])
  let kMap : (Π i : Fin n, ZMod (M / a i)) → ℕ := fun t ↦ (∑ i, a i * (t i).val) / M
  have hk_maps : ∀ t ∈ F (r : ZMod M), kMap t ∈ Finset.range n := fun t _ ↦ by
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hM_pos]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt : ∑ i : Fin n, a i * (t i).val < ∑ _i : Fin n, M := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
      calc a i * (t i).val < a i * (M / a i) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (ha i)
        _ = M := Nat.mul_div_cancel' (hdvd_M i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlt
  symm
  rw [← hF_card, Finset.card_eq_sum_card_fiberwise hk_maps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [boundedDenumerant_eq_card_filter]
  refine Finset.card_bij (fun t _ i ↦ (t i).val) (fun t ht ↦ ?_)
    (fun t₁ _ t₂ _ h12 ↦ funext fun i ↦ ?_) (fun x hx ↦ ?_)
  · rw [Finset.mem_filter] at ht
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hphi : ((∑ i, a i * (t i).val : ℕ) : ZMod M) = (r : ZMod M) := by
      have ht1 : ∑ i, (a i : ZMod M) * ((t i).val : ZMod M) = (r : ZMod M) :=
        (Finset.mem_filter.mp ht.1).2
      simpa [Nat.cast_sum, Nat.cast_mul] using ht1
    have hmod : (∑ i, a i * (t i).val) % M = r := by
      rw [ZMod.natCast_eq_natCast_iff'] at hphi
      exact hphi.trans (Nat.mod_eq_of_lt hr)
    have hnat : ∑ i, a i * (t i).val = r + k * M := by
      have hdm := Nat.div_add_mod (∑ i, a i * (t i).val) M
      have hk_eq : (∑ i, a i * (t i).val) / M = k := ht.2
      rw [hk_eq, hmod] at hdm
      linarith
    exact_mod_cast hnat
  · rw [← ZMod.natCast_zmod_val (t₁ i), ← ZMod.natCast_zmod_val (t₂ i), congrFun h12 i]
  · rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    have hx_lt (i : Fin n) : x i < M / a i := Finset.mem_range.mp (hx.1 i)
    let t : Π i : Fin n, ZMod (M / a i) := fun i ↦ (x i : ZMod (M / a i))
    have ht_val (i : Fin n) : (t i).val = x i := ZMod.val_natCast_of_lt (hx_lt i)
    have hx_nat : ∑ i, a i * x i = r + k * M := by exact_mod_cast hx.2
    have ht_phi : f t = (r : ZMod M) := by
      change ∑ i, (a i : ZMod M) * ((t i).val : ZMod M) = (r : ZMod M)
      simp_rw [ht_val]
      have hsum_cast :
          ∑ i, (a i : ZMod M) * (x i : ZMod M) = ((∑ i, a i * x i : ℕ) : ZMod M) := by
        push_cast; rfl
      rw [hsum_cast, hx_nat]
      simp
    have ht_k : kMap t = k := by
      change (∑ i, a i * (t i).val) / M = k
      simp_rw [ht_val]
      rw [hx_nat, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hr, zero_add]
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_phi⟩, ht_k⟩,
      funext ht_val⟩

end CoprimeFiber

/-! ### Concrete benchmark examples on `Fin 2` -/

section Witnesses

example :
    linearDenumerant ![2, 3] 6 = 2 ∧
      linearDenumerant ![2, 4] 3 = 0 ∧
      boundedDenumerant ![1, 2] ![2, 2] 3 = 1 := by
  have h1 : linearDenumerantSet ![2, 3] 6 = {![3, 0], ![0, 2]} := by
    ext x
    simp only [mem_linearDenumerantSet_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hcases : x 0 = 3 ∧ x 1 = 0 ∨ x 0 = 0 ∧ x 1 = 2 := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> norm_num
  have hne : (![3, 0] : Fin 2 → ℕ) ≠ ![0, 2] := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  have h2 : linearDenumerantSet ![2, 4] 3 = ∅ := by
    ext x
    simp only [mem_linearDenumerantSet_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_empty_iff_false, iff_false]
    omega
  have h3 : boundedDenumerantSet ![1, 2] ![2, 2] 3 = {![1, 1]} := by
    ext x
    simp only [mem_boundedDenumerantSet_iff, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hsum⟩
      ext i
      fin_cases i <;> simp <;> omega
    · rintro rfl
      norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [linearDenumerant_def, h1, Set.ncard_pair hne]
  · rw [linearDenumerant_def, h2, Set.ncard_empty]
  · rw [boundedDenumerant_def, h3, Set.ncard_singleton]

end Witnesses

end Nat
