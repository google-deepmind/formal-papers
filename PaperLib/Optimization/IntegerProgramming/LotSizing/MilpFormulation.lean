module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.Basic

import Mathlib.Tactic.Linarith

/-!
# Uncapacitated Single-Item Lot-Sizing MILP and LP Relaxation

This module formalizes the classical finite-horizon uncapacitated single-item lot-sizing
mixed-integer linear program (MILP) and its linear programming relaxation over `n : ℕ` periods
(`Fin n`):

- Cumulative demand `PaperLib.Optimization.LotSizing.cumDemand d i j = ∑ k ∈ Finset.Icc i j, d k`,
  together with single-period, empty-interval, prefix, suffix, and interval-splitting identities.
- Coordinate projections `PaperLib.Optimization.LotSizing.prodVar`,
  `PaperLib.Optimization.LotSizing.setupVar`, and constructor
  `PaperLib.Optimization.LotSizing.joinVars` on `(Fin n ⊕ Fin n) → ℝ`.
- Linear objective `PaperLib.Optimization.LotSizing.milpObj p f w = ∑ i, p i * prodVar w i +
  ∑ i, f i * setupVar w i`.
- LP relaxation feasible set `PaperLib.Optimization.LotSizing.lpRelaxSet d` (cumulative demand
  satisfaction, total production balance, variable setup upper bounds
  `x i ≤ cumDemand d i (last) * y i`, and box bounds `0 ≤ x i`, `0 ≤ y i ≤ 1`) and MILP feasible
  set `PaperLib.Optimization.LotSizing.milpFeasibleSet d =
  lpRelaxSet d ∩ mixedIntPoints (Set.range Sum.inr)`.
- Structural theorems: inclusion `milpFeasibleSet_subset_lpRelaxSet`, convexity
  `convex_lpRelaxSet`, lot-for-lot integer feasibility `lotForLot_mem_milpFeasibleSet`, and a
  3-period fractional-setup integrality gap witness.

## Main definitions

- `PaperLib.Optimization.LotSizing.cumDemand`: cumulative period demand
  `∑ k ∈ Finset.Icc i j, d k`.
- `PaperLib.Optimization.LotSizing.prodVar`, `PaperLib.Optimization.LotSizing.setupVar`,
  `PaperLib.Optimization.LotSizing.joinVars`, `PaperLib.Optimization.LotSizing.milpObj`:
  production/setup variable projections, constructor, and linear objective.
- `PaperLib.Optimization.LotSizing.lpRelaxSet`,
  `PaperLib.Optimization.LotSizing.milpFeasibleSet`: LP relaxation and MILP feasible sets.

## Main results

- `PaperLib.Optimization.LotSizing.cumDemand_def`,
  `PaperLib.Optimization.LotSizing.cumDemand_self`,
  `PaperLib.Optimization.LotSizing.cumDemand_eq_zero_of_gt`,
  `PaperLib.Optimization.LotSizing.cumDemand_nonneg`: cumulative period demand properties.
- `PaperLib.Optimization.LotSizing.mem_lpRelaxSet_iff`,
  `PaperLib.Optimization.LotSizing.mem_milpFeasibleSet_iff`,
  `PaperLib.Optimization.LotSizing.milpFeasibleSet_subset_lpRelaxSet`,
  `PaperLib.Optimization.LotSizing.convex_lpRelaxSet`,
  `PaperLib.Optimization.LotSizing.lotForLot_mem_milpFeasibleSet`,
  `PaperLib.Optimization.LotSizing.milpFeasibleSet_nonempty_of_nonneg`,
  `PaperLib.Optimization.LotSizing.lpRelaxSet_nonempty_of_nonneg`: membership characterizations,
  convexity, and lot-for-lot feasibility.
- `PaperLib.Optimization.LotSizing.finThree_lp_witness_mem_lpRelaxSet`,
  `PaperLib.Optimization.LotSizing.finThree_lp_witness_obj_lt_milp`: 3-period fractional-setup
  integrality gap witness.

## References

- Y. Pochet and L. A. Wolsey, *Production Planning by Mixed Integer Programming*, Springer, 2006,
  `doi:10.1007/0-387-33477-7`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
* Santanu S. Dey, Prachi Shah, *Lower bound on size of branch-and-bound trees for solving
  lot-sizing problem*, arXiv:2112.03965 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Optimization

namespace PaperLib.Optimization.LotSizing

/-! ### 1. Cumulative Demand, Variables, and MILP / LP Feasible Sets -/

section Definitions

/-- Cumulative demand from period `i` to period `j` inclusive: `∑ k ∈ Finset.Icc i j, d k`. -/
@[expose]
def cumDemand {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k ∈ Finset.Icc i j, d k

/-- Definitional equality for `PaperLib.Optimization.LotSizing.cumDemand`. -/
lemma cumDemand_def {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    cumDemand d i j = ∑ k ∈ Finset.Icc i j, d k :=
  rfl

/-- Cumulative demand over a single period `[i, i]` equals `d i`. -/
@[simp]
lemma cumDemand_self {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    cumDemand d i i = d i := by
  simp [cumDemand]

/-- Cumulative demand over an empty interval `j < i` is `0`. -/
lemma cumDemand_eq_zero_of_gt {n : ℕ} (d : Fin n → ℝ) {i j : Fin n} (hij : j < i) :
    cumDemand d i j = 0 := by
  simp [cumDemand, Finset.Icc_eq_empty_of_lt hij]

/-- Cumulative demand is nonnegative when every period demand is nonnegative. -/
theorem cumDemand_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ k : Fin n, 0 ≤ d k) (i j : Fin n) :
    0 ≤ cumDemand d i j :=
  Finset.sum_nonneg fun k _ ↦ hd k

/-- Cumulative demand from period `0` to `i` equals `∑ k ∈ Finset.Iic i, d k`. -/
lemma cumDemand_zero_eq_sum_Iic {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i = ∑ k ∈ Finset.Iic i, d k := by
  rw [cumDemand]
  congr 1
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Iic]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le _, h⟩⟩

/-- Cumulative demand across all `n` periods (`0 < n`) equals `∑ k : Fin n, d k`. -/
lemma cumDemand_zero_last_eq_sum {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    cumDemand d ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ∑ k : Fin n, d k := by
  rw [cumDemand_zero_eq_sum_Iic]
  congr 1
  ext k
  simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]
  omega

/-- Production quantity vector `x : Fin n → ℝ` extracted from `w : (Fin n ⊕ Fin n) → ℝ`. -/
@[expose]
def prodVar {n : ℕ} (w : (Fin n ⊕ Fin n) → ℝ) : Fin n → ℝ :=
  fun i ↦ w (Sum.inl i)

/-- Definitional equality for `PaperLib.Optimization.LotSizing.prodVar`. -/
lemma prodVar_def {n : ℕ} (w : (Fin n ⊕ Fin n) → ℝ) :
    prodVar w = fun i ↦ w (Sum.inl i) :=
  rfl

/-- Setup indicator vector `y : Fin n → ℝ` extracted from `w : (Fin n ⊕ Fin n) → ℝ`. -/
@[expose]
def setupVar {n : ℕ} (w : (Fin n ⊕ Fin n) → ℝ) : Fin n → ℝ :=
  fun i ↦ w (Sum.inr i)

/-- Definitional equality for `PaperLib.Optimization.LotSizing.setupVar`. -/
lemma setupVar_def {n : ℕ} (w : (Fin n ⊕ Fin n) → ℝ) :
    setupVar w = fun i ↦ w (Sum.inr i) :=
  rfl

/-- Pair production quantities `x` and setup variables `y` into `(Fin n ⊕ Fin n) → ℝ`. -/
@[expose]
def joinVars {n : ℕ} (x y : Fin n → ℝ) : (Fin n ⊕ Fin n) → ℝ :=
  Sum.elim x y

/-- Definitional equality for `PaperLib.Optimization.LotSizing.joinVars`. -/
lemma joinVars_def {n : ℕ} (x y : Fin n → ℝ) :
    joinVars x y = Sum.elim x y :=
  rfl

@[simp]
lemma prodVar_joinVars {n : ℕ} (x y : Fin n → ℝ) :
    prodVar (joinVars x y) = x := rfl

@[simp]
lemma setupVar_joinVars {n : ℕ} (x y : Fin n → ℝ) :
    setupVar (joinVars x y) = y := rfl

@[simp]
lemma joinVars_prodVar_setupVar {n : ℕ} (w : (Fin n ⊕ Fin n) → ℝ) :
    joinVars (prodVar w) (setupVar w) = w := by
  ext s
  cases s <;> rfl

/-- Linear objective `∑ i, p i * x i + ∑ i, f i * y i` for the uncapacitated lot-sizing MILP. -/
@[expose]
def milpObj {n : ℕ} (p f : Fin n → ℝ) (w : (Fin n ⊕ Fin n) → ℝ) : ℝ :=
  ∑ i : Fin n, p i * prodVar w i + ∑ i : Fin n, f i * setupVar w i

/-- Definitional equality for `PaperLib.Optimization.LotSizing.milpObj`. -/
lemma milpObj_def {n : ℕ} (p f : Fin n → ℝ) (w : (Fin n ⊕ Fin n) → ℝ) :
    milpObj p f w = ∑ i : Fin n, p i * prodVar w i + ∑ i : Fin n, f i * setupVar w i :=
  rfl

/-- Evaluation of `milpObj` on `joinVars x y`. -/
@[simp]
lemma milpObj_joinVars {n : ℕ} (p f x y : Fin n → ℝ) :
    milpObj p f (joinVars x y) = ∑ i : Fin n, p i * x i + ∑ i : Fin n, f i * y i :=
  rfl

/-- LP relaxation feasible set for the `n`-period uncapacitated lot-sizing problem with demand
vector `d : Fin n → ℝ`. -/
@[expose]
def lpRelaxSet {n : ℕ} (d : Fin n → ℝ) : Set ((Fin n ⊕ Fin n) → ℝ) :=
  {w | (∀ i : Fin n, (i : ℕ) + 1 < n →
        cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i ≤
            ∑ k ∈ Finset.Iic i, prodVar w k) ∧
      (∑ k : Fin n, prodVar w k = ∑ k : Fin n, d k) ∧
      (∀ i : Fin n,
        prodVar w i ≤
          cumDemand d i ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩ *
            setupVar w i) ∧
      (∀ i : Fin n, 0 ≤ prodVar w i) ∧
      (∀ i : Fin n, 0 ≤ setupVar w i ∧ setupVar w i ≤ 1)}

/-- Definitional equality for `PaperLib.Optimization.LotSizing.lpRelaxSet`. -/
lemma lpRelaxSet_def {n : ℕ} (d : Fin n → ℝ) :
    lpRelaxSet d =
      {w | (∀ i : Fin n, (i : ℕ) + 1 < n →
            cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i ≤
              ∑ k ∈ Finset.Iic i, prodVar w k) ∧
          (∑ k : Fin n, prodVar w k = ∑ k : Fin n, d k) ∧
          (∀ i : Fin n,
            prodVar w i ≤
              cumDemand d i
                ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩ *
                setupVar w i) ∧
          (∀ i : Fin n, 0 ≤ prodVar w i) ∧
          (∀ i : Fin n, 0 ≤ setupVar w i ∧ setupVar w i ≤ 1)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.LotSizing.lpRelaxSet`. -/
@[grind =]
lemma mem_lpRelaxSet_iff {n : ℕ} {d : Fin n → ℝ} {w : (Fin n ⊕ Fin n) → ℝ} :
    w ∈ lpRelaxSet d ↔
      (∀ i : Fin n, (i : ℕ) + 1 < n →
        cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i ≤
            ∑ k ∈ Finset.Iic i, prodVar w k) ∧
      (∑ k : Fin n, prodVar w k = ∑ k : Fin n, d k) ∧
      (∀ i : Fin n,
        prodVar w i ≤
          cumDemand d i ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩ *
            setupVar w i) ∧
      (∀ i : Fin n, 0 ≤ prodVar w i) ∧
      (∀ i : Fin n, 0 ≤ setupVar w i ∧ setupVar w i ≤ 1) :=
  Iff.rfl

/-- MILP feasible set for the `n`-period uncapacitated lot-sizing problem: LP-relaxation feasible
points whose setup variables `setupVar w` are integer (equivalently binary `{0, 1}`). -/
@[expose]
def milpFeasibleSet {n : ℕ} (d : Fin n → ℝ) : Set ((Fin n ⊕ Fin n) → ℝ) :=
  lpRelaxSet d ∩ mixedIntPoints (Set.range Sum.inr)

/-- Definitional equality for `PaperLib.Optimization.LotSizing.milpFeasibleSet`. -/
lemma milpFeasibleSet_def {n : ℕ} (d : Fin n → ℝ) :
    milpFeasibleSet d = lpRelaxSet d ∩ mixedIntPoints (Set.range Sum.inr) :=
  rfl

/-- Membership in `milpFeasibleSet d` is equivalent to membership in `lpRelaxSet d` together with
binarity `IsBinaryVec (setupVar w)`. -/
theorem mem_milpFeasibleSet_iff {n : ℕ} {d : Fin n → ℝ} {w : (Fin n ⊕ Fin n) → ℝ} :
    w ∈ milpFeasibleSet d ↔ w ∈ lpRelaxSet d ∧ IsBinaryVec (setupVar w) := by
  refine ⟨fun ⟨hLP, hInt⟩ ↦ ⟨hLP, fun i ↦ ?_⟩, fun ⟨hLP, hBin⟩ ↦ ⟨hLP, ?_⟩⟩
  · obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hInt (Sum.inr i) (Set.mem_range_self i)
    have hbounds := hLP.2.2.2.2 i
    have hy_eq : (z : ℝ) = setupVar w i := by simpa [setupVar] using hz
    have h1 : (0 : ℤ) ≤ z := by exact_mod_cast (hy_eq.symm ▸ hbounds.1)
    have h2 : z ≤ 1 := by exact_mod_cast (hy_eq.symm ▸ hbounds.2)
    have hz_cases : z = 0 ∨ z = 1 := by omega
    rcases hz_cases with rfl | rfl
    · exact Or.inl (by simpa using hy_eq.symm)
    · exact Or.inr (by simpa using hy_eq.symm)
  · rw [mem_mixedIntPoints_iff]
    rintro _ ⟨i, rfl⟩
    rcases hBin i with h0 | h1
    · exact ⟨0, by simpa [setupVar] using h0.symm⟩
    · exact ⟨1, by simpa [setupVar] using h1.symm⟩

/-! ### 2. Convexity of the LP Relaxation and Lot-for-Lot Feasibility -/

/-- Every MILP-feasible lot-sizing vector is LP-relaxation feasible. -/
theorem milpFeasibleSet_subset_lpRelaxSet {n : ℕ} (d : Fin n → ℝ) :
    milpFeasibleSet d ⊆ lpRelaxSet d :=
  Set.inter_subset_left

/-- The LP relaxation feasible set `lpRelaxSet d` is convex. -/
theorem convex_lpRelaxSet {n : ℕ} (d : Fin n → ℝ) :
    Convex ℝ (lpRelaxSet d) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases hw₁ with ⟨hpre₁, htot₁, hcap₁, hx₁, hy₁⟩
  rcases hw₂ with ⟨hpre₂, htot₂, hcap₂, hx₂, hy₂⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hpre₁ i hi
    have h2 := hpre₂ i hi
    have hsum : ∑ k ∈ Finset.Iic i, prodVar (a • w₁ + b • w₂) k =
        a * ∑ k ∈ Finset.Iic i, prodVar w₁ k + b * ∑ k ∈ Finset.Iic i, prodVar w₂ k := by
      simp only [prodVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum]
    calc cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i
          = (a + b) * cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i := by
              rw [hab, one_mul]
        _ = a * cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i +
              b * cumDemand d ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ i := by ring
        _ ≤ a * ∑ k ∈ Finset.Iic i, prodVar w₁ k + b * ∑ k ∈ Finset.Iic i, prodVar w₂ k :=
              add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · have hsum : ∑ k : Fin n, prodVar (a • w₁ + b • w₂) k =
        a * ∑ k : Fin n, prodVar w₁ k + b * ∑ k : Fin n, prodVar w₂ k := by
      simp only [prodVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum, htot₁, htot₂, ← add_mul, hab, one_mul]
  · intro i
    have h1 := hcap₁ i
    have h2 := hcap₂ i
    simp only [prodVar, setupVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * w₁ (Sum.inl i) + b * w₂ (Sum.inl i)
          ≤ a * (cumDemand d i
              ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩ *
              w₁ (Sum.inr i)) +
            b * (cumDemand d i
              ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩ *
              w₂ (Sum.inr i)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        _ = cumDemand d i
              ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.one_pos⟩ *
              (a * w₁ (Sum.inr i) + b * w₂ (Sum.inr i)) := by ring
  · intro i
    simp only [prodVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx₁ i)) (mul_nonneg hb (hx₂ i))
  · intro i
    simp only [setupVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha (hy₁ i).1) (mul_nonneg hb (hy₂ i).1), ?_⟩
    calc a * w₁ (Sum.inr i) + b * w₂ (Sum.inr i)
          ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hy₁ i).2 ha)
              (mul_le_mul_of_nonneg_left (hy₂ i).2 hb)
        _ = 1 := by linarith

/-- When all demands are nonnegative (`∀ i, 0 ≤ d i`), the lot-for-lot plan `(x = d, y = 1)` is
MILP-feasible. -/
theorem lotForLot_mem_milpFeasibleSet {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 ≤ d i) :
    joinVars d 1 ∈ milpFeasibleSet d := by
  rw [mem_milpFeasibleSet_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun _ ↦ Or.inr rfl⟩
  · intro i _
    rw [cumDemand_zero_eq_sum_Iic]
    rfl
  · rfl
  · intro i
    simp only [prodVar_joinVars, setupVar_joinVars, Pi.one_apply, mul_one, cumDemand]
    refine Finset.single_le_sum (fun k _ ↦ hd k) ?_
    simp only [Finset.mem_Icc, le_rfl, true_and, Fin.le_iff_val_le_val]
    omega
  · exact hd
  · intro _
    exact ⟨zero_le_one, le_rfl⟩

/-- Nonemptiness of `milpFeasibleSet d` under nonnegative demands. -/
theorem milpFeasibleSet_nonempty_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 ≤ d i) :
    (milpFeasibleSet d).Nonempty :=
  ⟨joinVars d 1, lotForLot_mem_milpFeasibleSet hd⟩

/-- Nonemptiness of `lpRelaxSet d` under nonnegative demands. -/
theorem lpRelaxSet_nonempty_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, 0 ≤ d i) :
    (lpRelaxSet d).Nonempty :=
  (milpFeasibleSet_nonempty_of_nonneg hd).mono (milpFeasibleSet_subset_lpRelaxSet d)

/-! ### 3. Concrete 3-Period Fractional-Setup Integrality Gap Witness -/

private lemma finThree_Iic_zero : Finset.Iic (0 : Fin 3) = {0} := by
  ext k; fin_cases k <;> simp

private lemma finThree_Iic_one : Finset.Iic (1 : Fin 3) = {0, 1} := by
  ext k; fin_cases k <;> simp

private lemma finThree_Icc_zero_one : Finset.Icc (⟨0, by decide⟩ : Fin 3) 1 = {0, 1} := by
  ext k; fin_cases k <;> simp

private lemma finThree_Icc_zero_two : Finset.Icc (0 : Fin 3) 2 = {0, 1, 2} := by
  ext k; fin_cases k <;> simp

private lemma finThree_Icc_one_two : Finset.Icc (1 : Fin 3) 2 = {1, 2} := by
  ext k; fin_cases k <;> simp

/-- On `n = 3` with unit costs `![3, 2, 1]`, fixed costs `![1, 1, 1]`, and demands `![1, 1, 1]`,
the fractional plan `x = ![1, 1, 1]`, `y = ![1, 1 / 2, 1]` lies in `lpRelaxSet`. -/
theorem finThree_lp_witness_mem_lpRelaxSet :
    joinVars (![1, 1, 1] : Fin 3 → ℝ) (![1, 1 / 2, 1] : Fin 3 → ℝ) ∈
      lpRelaxSet (![1, 1, 1] : Fin 3 → ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · simp [cumDemand]
    · have h01 : Finset.Icc (0 : Fin 3) 1 = {0, 1} := by ext k; fin_cases k <;> simp
      simp [cumDemand, finThree_Iic_one, h01]
    · simp at hi
  · simp [Fin.sum_univ_three]
  · intro i
    fin_cases i
    · simp [cumDemand, finThree_Icc_zero_two]
    · simp [cumDemand, finThree_Icc_one_two]
      norm_num
    · simp [cumDemand]
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp only [setupVar_joinVars] <;> norm_num

/-- On `n = 3` with unit costs `![3, 2, 1]`, fixed costs `![1, 1, 1]`, and demands `![1, 1, 1]`,
the fractional LP witness achieves cost `17 / 2`, strictly below the cost of every MILP-feasible
plan (`≥ 9`). -/
theorem finThree_lp_witness_obj_lt_milp {w : (Fin 3 ⊕ Fin 3) → ℝ}
    (hw : w ∈ milpFeasibleSet (![1, 1, 1] : Fin 3 → ℝ)) :
    milpObj (![3, 2, 1] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ)
        (joinVars (![1, 1, 1] : Fin 3 → ℝ) (![1, 1 / 2, 1] : Fin 3 → ℝ)) <
      milpObj (![3, 2, 1] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) w := by
  obtain ⟨⟨hpre, htot, hcap, _, _⟩, hbin⟩ := mem_milpFeasibleSet_iff.mp hw
  have hx0_ge : 1 ≤ prodVar w 0 := by
    have := hpre 0 (by decide)
    simpa [cumDemand, finThree_Iic_zero] using this
  have hx01_ge : 2 ≤ prodVar w 0 + prodVar w 1 := by
    have := hpre 1 (by decide)
    simp only [cumDemand, finThree_Iic_one, finThree_Icc_zero_one, Finset.sum_insert,
      Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_singleton] at this
    norm_num at this
    linarith
  have hsum_eq : prodVar w 0 + prodVar w 1 + prodVar w 2 = 3 := by
    have := htot
    simp only [Fin.sum_univ_three] at this
    norm_num at this
    linarith
  have hcap0 : prodVar w 0 ≤ 3 * setupVar w 0 := by
    have := hcap 0
    have hcd : cumDemand (![1, 1, 1] : Fin 3 → ℝ) 0 2 = 3 := by
      simp [cumDemand, finThree_Icc_zero_two]
      norm_num
    simpa [hcd] using this
  have hy0_one : setupVar w 0 = 1 := by
    rcases hbin 0 with h0 | h1
    · linarith
    · exact h1
  have hcap1 : prodVar w 1 ≤ 2 * setupVar w 1 := by
    have := hcap 1
    have hcd : cumDemand (![1, 1, 1] : Fin 3 → ℝ) 1 2 = 2 := by
      simp [cumDemand, finThree_Icc_one_two]
      norm_num
    simpa [hcd] using this
  have hcap2 : prodVar w 2 ≤ setupVar w 2 := by
    have := hcap 2
    simpa [cumDemand] using this
  have hlp_val :
      milpObj (![3, 2, 1] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ)
        (joinVars (![1, 1, 1] : Fin 3 → ℝ) (![1, 1 / 2, 1] : Fin 3 → ℝ)) = 17 / 2 := by
    simp [milpObj, Fin.sum_univ_three]
    norm_num
  have hmip_val :
      milpObj (![3, 2, 1] : Fin 3 → ℝ) (![1, 1, 1] : Fin 3 → ℝ) w =
        3 * prodVar w 0 + 2 * prodVar w 1 + prodVar w 2 +
          setupVar w 0 + setupVar w 1 + setupVar w 2 := by
    simp [milpObj, Fin.sum_univ_three]
    ring
  rcases hbin 1 with hy1_0 | hy1_1
  · have _hx1_0 : prodVar w 1 ≤ 0 := by linarith
    rcases hbin 2 with hy2_0 | hy2_1
    · have _hx2_0 : prodVar w 2 ≤ 0 := by linarith
      linarith
    · linarith
  · rcases hbin 2 with hy2_0 | hy2_1
    · have _hx2_0 : prodVar w 2 ≤ 0 := by linarith
      linarith
    · linarith

end Definitions

end PaperLib.Optimization.LotSizing
