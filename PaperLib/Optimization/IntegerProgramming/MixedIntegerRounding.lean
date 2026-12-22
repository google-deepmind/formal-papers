/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.SplitCuts.Subadditive

/-!
# Mixed-Integer Rounding Inequalities and Complemented Knapsack Sets

This module develops the mixed-integer rounding (MIR) cut-generating function, the single-row
mixed-integer knapsack set and its variable-complemented formulation, complemented MIR (c-MIR)
inequality validity, the two-variable mixed-integer split-cut reduction, and concrete separation
and sharpness examples:

- The scalar mixed-integer rounding function `Optimization.mirFun`
  ($G_f(d) = \lfloor d \rfloor + \frac{\max(\{d\} - f, 0)}{1 - f}$), its piecewise-linear
  formulas (`mirFun_eq_of_le`, `mirFun_eq_of_ge`), integer invariance (`mirFun_intCast`), upper
  and lower bounds (`floor_le_mirFun`, `mirFun_lt_floor_add_one`, `mirFun_le_self`), exact
  identity `mirFun_eq_sub_subaddTent` relating `mirFun f d` to
  `d - PaperLib.Optimization.SplitCuts.subaddTent f d`, monotonicity (`mirFun_mono`),
  superadditivity (`mirFun_le_add`, `mirFun_mul_natCast_le`, `mirFun_sum_le`), and right-hand-side
  linear bound (`mirFun_add_nonneg_le`).
- Single-row mixed-integer knapsack sets `Optimization.mixedKnapsackSet` and complemented
  single-row sets `Optimization.complKnapsackSet` parameterized by upper-bound complement index
  sets `T, U : Finset q`, together with `mixedKnapsackSet_subset_complKnapsackSet` and
  `complKnapsackSet_inter_le_eq_mixedKnapsackSet`.
- Validity of complemented mixed-integer rounding inequalities (`cmir_valid_complKnapsackSet`,
  `cmir_valid_mixedKnapsackSet`) and the uncomplemented MIR specialization
  (`mir_valid_mixedKnapsackSet`).
- The two-variable mixed-integer split set `Optimization.twoVarMixedSet`, validity of the
  fundamental MIR split inequality (`splitIneq_valid_twoVarMixedSet`), zero-slack separation
  (`splitIneq_cuts_zero_slack`, `splitIneq_cuts_zero_slack_iff`,
  `splitIneq_cuts_zero_slack_at_zero_iff`, `splitIneq_zeroSlack_violation_eq`), and antitonicity
  of the zero-slack violation and upper margin (`splitIneq_cutInterval_strictAnti`,
  `splitIneq_cutInterval_strictAntiOn`, `splitIneq_cutInterval_antitone`,
  `splitIneq_upperMargin_strictAnti`, `splitIneq_upperMargin_antitone`).
- Concrete `Fin 2` c-MIR separation of a fractional LP point (`cmir_separation_witness_fin2`) and
  `Fin 1` sharpness witnesses showing necessity of both the complemented upper bound `z j ≤ u j`
  (`cmir_sharpness_upperBound_fin1`) and integrality of `u`
  (`cmir_sharpness_nonintegral_upperBound_fin1`).

## Main definitions

- `Optimization.mirFun`: the scalar mixed-integer rounding cut-generating function.
- `Optimization.mixedKnapsackSet`, `Optimization.complKnapsackSet`: single-row mixed-integer and
  complemented knapsack sets.
- `Optimization.twoVarMixedSet`: the canonical two-variable mixed-integer split set.

## Main results

- `Optimization.mirFun_def`, `Optimization.mirFun_zero_left`, `Optimization.mirFun_eq_of_le`,
  `Optimization.mirFun_eq_of_ge`, `Optimization.mirFun_intCast`, `Optimization.mirFun_zero`,
  `Optimization.mirFun_le_self`, `Optimization.floor_le_mirFun`,
  `Optimization.mirFun_lt_floor_add_one`, `Optimization.mirFun_eq_sub_subaddTent`,
  `Optimization.mirFun_mono`, `Optimization.mirFun_le_add`, `Optimization.mirFun_mul_natCast_le`,
  `Optimization.mirFun_sum_le`, `Optimization.mirFun_add_nonneg_le`: algebraic, order, and
  superadditivity properties of `mirFun`.
- `Optimization.mixedKnapsackSet_def`, `Optimization.mem_mixedKnapsackSet_iff`,
  `Optimization.complKnapsackSet_def`, `Optimization.mem_complKnapsackSet_iff`,
  `Optimization.mixedKnapsackSet_subset_complKnapsackSet`,
  `Optimization.complKnapsackSet_inter_le_eq_mixedKnapsackSet`: membership and containment relations
  for mixed-integer and complemented knapsack sets.
- `Optimization.cmir_valid_complKnapsackSet`, `Optimization.cmir_valid_mixedKnapsackSet`,
  `Optimization.mir_valid_mixedKnapsackSet`: c-MIR and MIR inequality validity.
- `Optimization.twoVarMixedSet_def`, `Optimization.mem_twoVarMixedSet_iff`,
  `Optimization.splitIneq_valid_twoVarMixedSet`, `Optimization.splitIneq_cuts_zero_slack`,
  `Optimization.splitIneq_cuts_zero_slack_iff`,
  `Optimization.splitIneq_cuts_zero_slack_at_zero_iff`,
  `Optimization.splitIneq_zeroSlack_violation_eq`,
  `Optimization.splitIneq_cutInterval_strictAnti`,
  `Optimization.splitIneq_cutInterval_strictAntiOn`,
  `Optimization.splitIneq_cutInterval_antitone`,
  `Optimization.splitIneq_upperMargin_strictAnti`,
  `Optimization.splitIneq_upperMargin_antitone`:
  two-variable MIR split-cut reduction and separation monotonicity.
- `Optimization.cmir_separation_witness_fin2`, `Optimization.cmir_sharpness_upperBound_fin1`,
  `Optimization.cmir_sharpness_nonintegral_upperBound_fin1`: concrete separation and sharpness
  witnesses.

## References

- G. L. Nemhauser and L. A. Wolsey, "A recursive procedure to generate all cuts for 0-1 mixed
  integer programs", *Mathematical Programming* **46** (1990), 379–390.
- H. Marchand and L. A. Wolsey, "Aggregation and mixed integer rounding to solve MIPs",
  *Operations Research* **49** (2001), no. 3, 363–371.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics
  **271**, Springer, Cham, 2014, Chapter 5.
* Liding Xu, Gioni Mexi, Ksenia Bestuzheva, *Sparsity-driven Aggregation of Mixed Integer
  Programs*, arXiv:2502.01192 (2025) (source licensed under CC BY 4.0).

## Tags

mixed-integer rounding, c-MIR inequality, knapsack set, split cut, valid inequality
-/

public section

namespace Optimization

/-! ### Mixed-Integer Rounding Function `mirFun` -/

section MirFunction

/-- The scalar mixed-integer rounding (MIR) function
$G_f(d) = \lfloor d \rfloor + \frac{\max(\{d\} - f, 0)}{1 - f}$ for threshold $f < 1$. -/
@[expose] noncomputable def mirFun (f d : ℝ) : ℝ :=
  (⌊d⌋ : ℝ) + max (Int.fract d - f) 0 / (1 - f)

/-- Definitional equality for `mirFun`. -/
lemma mirFun_def (f d : ℝ) :
    mirFun f d = (⌊d⌋ : ℝ) + max (Int.fract d - f) 0 / (1 - f) :=
  rfl

/-- At `f = 0`, `mirFun 0 d = d` for every `d : ℝ`. -/
@[simp, grind =]
lemma mirFun_zero_left (d : ℝ) : mirFun 0 d = d := by
  rw [mirFun_def, sub_zero, sub_zero, div_one, max_eq_left (Int.fract_nonneg d),
    Int.floor_add_fract]

/-- Exact relation between `mirFun` and `PaperLib.Optimization.SplitCuts.subaddTent`: for `f < 1`
and `d : ℝ`, `mirFun f d = d - PaperLib.Optimization.SplitCuts.subaddTent f d`. -/
theorem mirFun_eq_sub_subaddTent {f d : ℝ} (hf1 : f < 1) :
    mirFun f d = d - PaperLib.Optimization.SplitCuts.subaddTent f d := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  have htent := PaperLib.Optimization.SplitCuts.one_sub_mul_subaddTent hf1 d
  have hfd : (⌊d⌋ : ℝ) + Int.fract d = d := Int.floor_add_fract d
  suffices h :
      (1 - f) * mirFun f d = (1 - f) * (d - PaperLib.Optimization.SplitCuts.subaddTent f d) from
    mul_left_cancel₀ h1f.ne' h
  rw [mirFun_def, mul_add, mul_div_cancel₀ _ h1f.ne', mul_sub, htent]
  rcases le_total (Int.fract d) f with hle | hge
  · have hcmp : (1 - f) * Int.fract d ≤ f * (1 - Int.fract d) := by nlinarith
    rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hcmp]
    linarith [show (1 - f) * d = (1 - f) * (⌊d⌋ : ℝ) + (1 - f) * Int.fract d by
      rw [← mul_add, hfd]]
  · have hcmp : f * (1 - Int.fract d) ≤ (1 - f) * Int.fract d := by nlinarith
    rw [max_eq_left (sub_nonneg.mpr hge), min_eq_right hcmp]
    have hmul : (1 - f) * d = (1 - f) * (⌊d⌋ : ℝ) + (1 - f) * Int.fract d := by
      rw [← mul_add, hfd]
    linarith

/-- When `Int.fract d ≤ f` and `f < 1`, `mirFun f d = ⌊d⌋`. -/
lemma mirFun_eq_of_le {f d : ℝ} (hf1 : f < 1) (h : Int.fract d ≤ f) :
    mirFun f d = (⌊d⌋ : ℝ) := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  rw [mirFun_eq_sub_subaddTent hf1]
  have htent : PaperLib.Optimization.SplitCuts.subaddTent f d = Int.fract d := by
    apply mul_left_cancel₀ h1f.ne'
    rw [PaperLib.Optimization.SplitCuts.one_sub_mul_subaddTent hf1 d]
    exact min_eq_left (by nlinarith)
  rw [htent]
  linarith [Int.floor_add_fract d]

/-- When `f ≤ Int.fract d`, `mirFun f d = ⌊d⌋ + (Int.fract d - f) / (1 - f)`. -/
lemma mirFun_eq_of_ge {f d : ℝ} (h : f ≤ Int.fract d) :
    mirFun f d = (⌊d⌋ : ℝ) + (Int.fract d - f) / (1 - f) := by
  rw [mirFun_def, max_eq_left (sub_nonneg.mpr h)]

/-- For `0 ≤ f < 1`, `mirFun f` fixes integers: `mirFun f (k : ℝ) = k`. -/
@[simp]
lemma mirFun_intCast {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (k : ℤ) :
    mirFun f (k : ℝ) = (k : ℝ) := by
  rw [mirFun_eq_of_le hf1]
  · simp
  · simp [hf0]

/-- At `0`, `mirFun f 0 = 0` for every `f ∈ [0, 1)`. -/
@[simp]
lemma mirFun_zero {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    mirFun f 0 = 0 := by
  simpa using mirFun_intCast hf0 hf1 0

/-- For `0 ≤ f < 1`, `mirFun f d ≤ d` for all `d : ℝ`. -/
theorem mirFun_le_self {f d : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    mirFun f d ≤ d := by
  rw [mirFun_eq_sub_subaddTent hf1]
  linarith [PaperLib.Optimization.SplitCuts.subaddTent_nonneg hf0 hf1 d]

/-- Lower bound `⌊d⌋ ≤ mirFun f d` for every `f < 1`. -/
lemma floor_le_mirFun {f d : ℝ} (hf1 : f < 1) : (⌊d⌋ : ℝ) ≤ mirFun f d := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  rw [mirFun_def]
  exact le_add_of_nonneg_right (div_nonneg (le_max_right _ _) h1f.le)

/-- Strict upper bound `mirFun f d < ⌊d⌋ + 1` for every `f < 1`. -/
lemma mirFun_lt_floor_add_one {f d : ℝ} (hf1 : f < 1) :
    mirFun f d < (⌊d⌋ : ℝ) + 1 := by
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  rcases le_total (Int.fract d) f with hle | hge
  · rw [mirFun_eq_of_le hf1 hle]
    linarith
  · rw [mirFun_eq_of_ge hge]
    have hfrac_lt : (Int.fract d - f) / (1 - f) < 1 := by
      rw [div_lt_one h1f]
      linarith [Int.fract_lt_one d]
    linarith

/-- For `f < 1`, `mirFun f` is monotone nondecreasing on `ℝ`. -/
theorem mirFun_mono {f : ℝ} (hf1 : f < 1) : Monotone (mirFun f) := by
  intro x y hxy
  have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  rcases eq_or_lt_of_le hfl with heq | hlt
  · have hfr : Int.fract x ≤ Int.fract y := by
      have hx := Int.floor_add_fract x
      have hy := Int.floor_add_fract y
      rw [heq] at hx
      linarith
    rw [mirFun_def, mirFun_def, heq]
    gcongr
  · have hstep : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt hlt
    exact (mirFun_lt_floor_add_one hf1).le.trans (hstep.trans (floor_le_mirFun hf1))

/-- **Superadditivity of `mirFun`.** For `f ∈ [0, 1)` and all `α, β : ℝ`,
`mirFun f α + mirFun f β ≤ mirFun f (α + β)`. -/
theorem mirFun_le_add {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (α β : ℝ) :
    mirFun f α + mirFun f β ≤ mirFun f (α + β) := by
  rw [mirFun_eq_sub_subaddTent hf1, mirFun_eq_sub_subaddTent hf1, mirFun_eq_sub_subaddTent hf1]
  linarith [PaperLib.Optimization.SplitCuts.subaddTent_add_le hf0 hf1 α β]

/-- Nonnegative integer superhomogeneity of `mirFun`: for `f ∈ [0, 1)`, `d : ℝ`, and `k : ℕ`,
`mirFun f d * k ≤ mirFun f (d * k)`. -/
theorem mirFun_mul_natCast_le {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) (d : ℝ) (k : ℕ) :
    mirFun f d * (k : ℝ) ≤ mirFun f (d * (k : ℝ)) := by
  induction k with
  | zero =>
    simp [mirFun_zero hf0 hf1]
  | succ k ih =>
    have hmul : d * ((k + 1 : ℕ) : ℝ) = d * (k : ℝ) + d := by
      push_cast
      ring
    rw [hmul]
    have hadd := mirFun_le_add hf0 hf1 (d * (k : ℝ)) d
    push_cast
    linarith

/-- Superadditivity of `mirFun` over finite sums. -/
theorem mirFun_sum_le {ι : Type*} {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (s : Finset ι) (g : ι → ℝ) :
    (∑ i ∈ s, mirFun f (g i)) ≤ mirFun f (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [mirFun_zero hf0 hf1]
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_le_add le_rfl ih).trans (mirFun_le_add hf0 hf1 (g a) (∑ i ∈ s, g i))

/-- Right-hand-side linear upper bound on `mirFun`: for `β : ℝ` and `σ ≥ 0`,
`mirFun (Int.fract β) (β + σ) ≤ ⌊β⌋ + σ / (1 - Int.fract β)`. -/
theorem mirFun_add_nonneg_le {β σ : ℝ} (hσ : 0 ≤ σ) :
    mirFun (Int.fract β) (β + σ) ≤ (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) := by
  set f := Int.fract β
  have hf0 : 0 ≤ f := Int.fract_nonneg β
  have hf1 : f < 1 := Int.fract_lt_one β
  have h1f : 0 < 1 - f := sub_pos.mpr hf1
  have hβ : (⌊β⌋ : ℝ) + f = β := Int.floor_add_fract β
  rcases lt_or_ge σ (1 - f) with hlt | hge
  · have heq : β + σ = (⌊β⌋ : ℝ) + (f + σ) := by linarith
    have hfl0 : ⌊f + σ⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    have hfl : ⌊β + σ⌋ = ⌊β⌋ := by
      rw [heq, Int.floor_intCast_add, hfl0, add_zero]
    have hfr : Int.fract (β + σ) = f + σ := by
      rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [mirFun_eq_of_ge (by rw [hfr]; linarith), hfl, hfr]
    have hsub : f + σ - f = σ := by ring
    rw [hsub]
  · have hle := mirFun_le_self hf0 hf1 (d := β + σ)
    have hlin : f + σ ≤ σ / (1 - f) := by
      rw [le_div_iff₀ h1f]
      nlinarith
    linarith

end MirFunction

/-! ### Mixed Knapsack Sets and Complemented Single-Row Sets -/

section KnapsackSets

/-- Single-row mixed-integer knapsack set with continuous slack `s ≥ 0` and bounded nonnegative
integer variables `z : q → ℤ`:
`{(s, z) | 0 ≤ s ∧ (∀ j, 0 ≤ z j) ∧ ∑ j, a j * z j ≤ b + s ∧ ∀ j, z j ≤ u j}`. -/
@[expose] def mixedKnapsackSet {q : Type*} [Fintype q] (a u : q → ℝ) (b : ℝ) : Set (ℝ × (q → ℤ)) :=
  {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, a j * (p.2 j : ℝ) ≤ b + p.1) ∧
    ∀ j, (p.2 j : ℝ) ≤ u j}

/-- Definitional equality for `mixedKnapsackSet`. -/
lemma mixedKnapsackSet_def {q : Type*} [Fintype q] (a u : q → ℝ) (b : ℝ) :
    mixedKnapsackSet a u b =
      {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, a j * (p.2 j : ℝ) ≤ b + p.1) ∧
        ∀ j, (p.2 j : ℝ) ≤ u j} :=
  rfl

/-- Membership characterization for `mixedKnapsackSet`. -/
lemma mem_mixedKnapsackSet_iff {q : Type*} [Fintype q] {a u : q → ℝ} {b : ℝ}
    {p : ℝ × (q → ℤ)} :
    p ∈ mixedKnapsackSet a u b ↔
      0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, a j * (p.2 j : ℝ) ≤ b + p.1) ∧
        ∀ j, (p.2 j : ℝ) ≤ u j :=
  Iff.rfl

/-- Complemented single-row mixed-integer knapsack set with scaling factor `δ` and index partition
`(T, U)` where variables in `U` are complemented via `u j - z j`. -/
@[expose] def complKnapsackSet {q : Type*} (a u : q → ℝ) (b δ : ℝ) (T U : Finset q) :
    Set (ℝ × (q → ℤ)) :=
  {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧
    (∑ j ∈ T, (a j / δ) * (p.2 j : ℝ)) +
        (∑ j ∈ U, (-a j / δ) * (u j - (p.2 j : ℝ))) ≤
      (b - ∑ j ∈ U, a j * u j) / δ + p.1 / δ}

/-- Definitional equality for `complKnapsackSet`. -/
lemma complKnapsackSet_def {q : Type*} (a u : q → ℝ) (b δ : ℝ) (T U : Finset q) :
    complKnapsackSet a u b δ T U =
      {p | 0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧
        (∑ j ∈ T, (a j / δ) * (p.2 j : ℝ)) +
            (∑ j ∈ U, (-a j / δ) * (u j - (p.2 j : ℝ))) ≤
          (b - ∑ j ∈ U, a j * u j) / δ + p.1 / δ} :=
  rfl

/-- Membership characterization for `complKnapsackSet`. -/
lemma mem_complKnapsackSet_iff {q : Type*} {a u : q → ℝ} {b δ : ℝ} {T U : Finset q}
    {p : ℝ × (q → ℤ)} :
    p ∈ complKnapsackSet a u b δ T U ↔
      0 ≤ p.1 ∧ (∀ j, 0 ≤ p.2 j) ∧
        (∑ j ∈ T, (a j / δ) * (p.2 j : ℝ)) +
            (∑ j ∈ U, (-a j / δ) * (u j - (p.2 j : ℝ))) ≤
          (b - ∑ j ∈ U, a j * u j) / δ + p.1 / δ :=
  Iff.rfl

private lemma complKnapsackSet_lhs_eq {q : Type*} [Fintype q] [DecidableEq q]
    (a u : q → ℝ) (δ : ℝ) {T U : Finset q} (hTU : Disjoint T U)
    (hcov : T ∪ U = Finset.univ) (z : q → ℤ) :
    (∑ j ∈ T, (a j / δ) * (z j : ℝ)) + (∑ j ∈ U, (-a j / δ) * (u j - (z j : ℝ))) =
      ((∑ j, a j * (z j : ℝ)) - ∑ j ∈ U, a j * u j) / δ := by
  have hT : ∑ j ∈ T, (a j / δ) * (z j : ℝ) = (∑ j ∈ T, a j * (z j : ℝ)) / δ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hU :
      ∑ j ∈ U, (-a j / δ) * (u j - (z j : ℝ)) =
        (∑ j ∈ U, (a j * (z j : ℝ) - a j * u j)) / δ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : ∑ j ∈ T, a j * (z j : ℝ) + ∑ j ∈ U, a j * (z j : ℝ) = ∑ j, a j * (z j : ℝ) := by
    rw [← Finset.sum_union hTU, hcov]
  rw [hT, hU, Finset.sum_sub_distrib, ← add_div]
  congr 1
  linarith

/-- For `δ > 0` and any partition `(T, U)` of `Finset.univ`, `mixedKnapsackSet a u b` is contained
in `complKnapsackSet a u b δ T U`. -/
theorem mixedKnapsackSet_subset_complKnapsackSet {q : Type*} [Fintype q] [DecidableEq q]
    (a u : q → ℝ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ) :
    mixedKnapsackSet a u b ⊆ complKnapsackSet a u b δ T U := by
  rintro ⟨s, z⟩ hmem
  rw [mem_mixedKnapsackSet_iff] at hmem
  rw [mem_complKnapsackSet_iff]
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  rw [complKnapsackSet_lhs_eq a u δ hTU hcov z, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [hmem.2.2.1]) hδ.le

/-- Intersecting `complKnapsackSet a u b δ T U` (for `δ > 0` and a partition `(T, U)` of
`Finset.univ`) with the upper-bound box `{p | ∀ j, (p.2 j : ℝ) ≤ u j}` recovers
`mixedKnapsackSet a u b`. -/
theorem complKnapsackSet_inter_le_eq_mixedKnapsackSet {q : Type*} [Fintype q] [DecidableEq q]
    (a u : q → ℝ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ) :
    complKnapsackSet a u b δ T U ∩ {p | ∀ j, (p.2 j : ℝ) ≤ u j} = mixedKnapsackSet a u b := by
  ext ⟨s, z⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_complKnapsackSet_iff,
    mem_mixedKnapsackSet_iff]
  constructor
  · rintro ⟨⟨hs, hz0, hineq⟩, hzu⟩
    refine ⟨hs, hz0, ?_, hzu⟩
    rw [complKnapsackSet_lhs_eq a u δ hTU hcov z, ← add_div, div_le_div_iff_of_pos_right hδ]
      at hineq
    linarith
  · rintro ⟨hs, hz0, hsum, hzu⟩
    refine ⟨⟨hs, hz0, ?_⟩, hzu⟩
    rw [complKnapsackSet_lhs_eq a u δ hTU hcov z, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le

end KnapsackSets

/-! ### c-MIR and MIR Inequality Validity -/

section CMIRValidity

private lemma mirFun_mul_intCast_le {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1)
    (d : ℝ) {k : ℤ} (hk : 0 ≤ k) :
    mirFun f d * (k : ℝ) ≤ mirFun f (d * (k : ℝ)) := by
  have hnat : (k.toNat : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk
  rw [← hnat]
  exact mirFun_mul_natCast_le hf0 hf1 d k.toNat

/-- **Complemented Mixed-Integer Rounding (c-MIR) inequality.** Let `δ > 0`, `u : q → ℤ` be
integral upper bounds, `(T, U)` be finite index sets, `(s, z) ∈ complKnapsackSet a u b δ T U`,
and `z j ≤ u j` for all `j ∈ U`. With `β = (b - ∑ j ∈ U, a j * u j) / δ` and `f = Int.fract β`,
`∑ j ∈ T, mirFun f (a j / δ) * z j + ∑ j ∈ U, mirFun f (-a j / δ) * (u j - z j) ≤
⌊β⌋ + s / (δ * (1 - f))`. -/
theorem cmir_valid_complKnapsackSet {q : Type*} (a : q → ℝ) (u : q → ℤ) (b : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (T U : Finset q) {s : ℝ} {z : q → ℤ}
    (hmem : (s, z) ∈ complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U)
    (hU : ∀ j ∈ U, z j ≤ u j) :
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) := by
  dsimp only
  set β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
  set f : ℝ := Int.fract β
  have hf0 : 0 ≤ f := Int.fract_nonneg β
  have hf1 : f < 1 := Int.fract_lt_one β
  rw [mem_complKnapsackSet_iff] at hmem
  rcases hmem with ⟨hs, hz0, hineq⟩
  have hT_term : ∀ j ∈ T,
      mirFun f (a j / δ) * (z j : ℝ) ≤ mirFun f ((a j / δ) * (z j : ℝ)) :=
    fun j _ ↦ mirFun_mul_intCast_le hf0 hf1 (a j / δ) (hz0 j)
  have hU_term : ∀ j ∈ U,
      mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
        mirFun f ((-a j / δ) * ((u j : ℝ) - (z j : ℝ))) := by
    intro j hj
    exact_mod_cast mirFun_mul_intCast_le hf0 hf1 (-a j / δ) (sub_nonneg.mpr (hU j hj))
  have hsum_T :
      ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) ≤
        mirFun f (∑ j ∈ T, (a j / δ) * (z j : ℝ)) :=
    (Finset.sum_le_sum hT_term).trans (mirFun_sum_le hf0 hf1 T _)
  have hsum_U :
      ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
        mirFun f (∑ j ∈ U, (-a j / δ) * ((u j : ℝ) - (z j : ℝ))) :=
    (Finset.sum_le_sum hU_term).trans (mirFun_sum_le hf0 hf1 U _)
  have hcomb :
      ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) +
          ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
        mirFun f ((∑ j ∈ T, (a j / δ) * (z j : ℝ)) +
          ∑ j ∈ U, (-a j / δ) * ((u j : ℝ) - (z j : ℝ))) :=
    (add_le_add hsum_T hsum_U).trans (mirFun_le_add hf0 hf1 _ _)
  have hmono :
      mirFun f ((∑ j ∈ T, (a j / δ) * (z j : ℝ)) +
          ∑ j ∈ U, (-a j / δ) * ((u j : ℝ) - (z j : ℝ))) ≤
        mirFun f (β + s / δ) :=
    mirFun_mono hf1 hineq
  have hrhs := mirFun_add_nonneg_le (β := β) (σ := s / δ) (div_nonneg hs hδ.le)
  rw [div_div] at hrhs
  exact hcomb.trans (hmono.trans hrhs)

/-- **c-MIR inequality validity on `mixedKnapsackSet`.** For `δ > 0`, integral upper bounds
`u : q → ℤ`, any partition `(T, U)` of `Finset.univ`, and `(s, z) ∈ mixedKnapsackSet a u b`,
the complemented MIR inequality holds. -/
theorem cmir_valid_mixedKnapsackSet {q : Type*} [Fintype q] [DecidableEq q]
    (a : q → ℝ) (u : q → ℤ) (b : ℝ) {δ : ℝ} (hδ : 0 < δ) {T U : Finset q}
    (hTU : Disjoint T U) (hcov : T ∪ U = Finset.univ)
    {s : ℝ} {z : q → ℤ} (hmem : (s, z) ∈ mixedKnapsackSet a (fun j ↦ (u j : ℝ)) b) :
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) +
        ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) := by
  have hcompl : (s, z) ∈ complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U :=
    mixedKnapsackSet_subset_complKnapsackSet a (fun j ↦ (u j : ℝ)) b hδ hTU hcov hmem
  have hU : ∀ j ∈ U, z j ≤ u j := by
    intro j _
    exact Int.cast_le.mp ((mem_mixedKnapsackSet_iff.mp hmem).2.2.2 j)
  exact cmir_valid_complKnapsackSet a u b hδ T U hcompl hU

/-- **Uncomplemented MIR inequality validity on `mixedKnapsackSet`.** Specializing `cmir_valid`
to `U = ∅`, `T = Finset.univ`, and `δ = 1` yields the basic MIR cut for any upper bounds
`u : q → ℝ` (no integrality of `u` is required when `U = ∅`). -/
theorem mir_valid_mixedKnapsackSet {q : Type*} [Fintype q] (a u : q → ℝ) (b : ℝ)
    {s : ℝ} {z : q → ℤ} (hmem : (s, z) ∈ mixedKnapsackSet a u b) :
    ∑ j : q, mirFun (Int.fract b) (a j) * (z j : ℝ) ≤
      (⌊b⌋ : ℝ) + s / (1 - Int.fract b) := by
  rw [mem_mixedKnapsackSet_iff] at hmem
  have hcompl : (s, z) ∈ complKnapsackSet a (fun _ ↦ (0 : ℝ)) b 1 Finset.univ ∅ := by
    rw [mem_complKnapsackSet_iff]
    refine ⟨hmem.1, hmem.2.1, ?_⟩
    simpa using hmem.2.2.1
  have h := cmir_valid_complKnapsackSet a (fun _ ↦ 0) b one_pos Finset.univ ∅ hcompl
    (fun _ hmem' ↦ absurd hmem' (Finset.notMem_empty _))
  simpa using h

end CMIRValidity

/-! ### Two-Variable Split Cut Reduction -/

section TwoVarSplitCut

/-- The canonical two-variable mixed-integer set
`{(σ, ζ) ∈ ℝ × ℤ | 0 ≤ σ ∧ (ζ : ℝ) ≤ β + σ}`. -/
@[expose] def twoVarMixedSet (β : ℝ) : Set (ℝ × ℤ) :=
  {p | 0 ≤ p.1 ∧ (p.2 : ℝ) ≤ β + p.1}

/-- Definitional equality for `twoVarMixedSet`. -/
lemma twoVarMixedSet_def (β : ℝ) :
    twoVarMixedSet β = {p | 0 ≤ p.1 ∧ (p.2 : ℝ) ≤ β + p.1} :=
  rfl

/-- Membership characterization for `twoVarMixedSet`. -/
@[simp, grind =]
lemma mem_twoVarMixedSet_iff {β : ℝ} {p : ℝ × ℤ} :
    p ∈ twoVarMixedSet β ↔ 0 ≤ p.1 ∧ (p.2 : ℝ) ≤ β + p.1 :=
  Iff.rfl

/-- **Fundamental two-variable MIR split inequality.** Every `(σ, ζ) ∈ twoVarMixedSet β`
satisfies `(ζ : ℝ) ≤ ⌊β⌋ + σ / (1 - Int.fract β)`. -/
theorem splitIneq_valid_twoVarMixedSet {β σ : ℝ} {ζ : ℤ}
    (hmem : (σ, ζ) ∈ twoVarMixedSet β) :
    (ζ : ℝ) ≤ (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) := by
  rw [mem_twoVarMixedSet_iff] at hmem
  set f := Int.fract β
  have hf0 : 0 ≤ f := Int.fract_nonneg β
  have hf1 : f < 1 := Int.fract_lt_one β
  have h1 : (ζ : ℝ) = mirFun f (ζ : ℝ) := (mirFun_intCast hf0 hf1 ζ).symm
  have h2 : mirFun f (ζ : ℝ) ≤ mirFun f (β + σ) := mirFun_mono hf1 hmem.2
  have h3 := mirFun_add_nonneg_le (β := β) hmem.1
  linarith

/-- Exact violation identity at a zero-slack relaxation point `(σ, β + σ)`:
`(β + σ) - (⌊β⌋ + σ / (1 - Int.fract β)) = Int.fract β * (1 - σ / (1 - Int.fract β))`. -/
theorem splitIneq_zeroSlack_violation_eq (β σ : ℝ) :
    (β + σ) - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β)) =
      Int.fract β * (1 - σ / (1 - Int.fract β)) := by
  have h1f : 1 - Int.fract β ≠ 0 := (sub_pos.mpr (Int.fract_lt_one β)).ne'
  rw [show β + σ = (⌊β⌋ : ℝ) + Int.fract β + σ by linarith [Int.floor_add_fract β]]
  field_simp [h1f]
  ring

/-- **Zero-slack cut-off.** If `0 < Int.fract β`, `σ < 1 - Int.fract β`, and `ζ = β + σ`, then the
MIR inequality strictly cuts off `(σ, ζ)`: `⌊β⌋ + σ / (1 - Int.fract β) < ζ`. -/
theorem splitIneq_cuts_zero_slack {β σ ζ : ℝ}
    (hf : 0 < Int.fract β) (hσ : σ < 1 - Int.fract β) (hζ : ζ = β + σ) :
    (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) < ζ := by
  have h1f : 0 < 1 - Int.fract β := sub_pos.mpr (Int.fract_lt_one β)
  have hpos : 0 < 1 - σ / (1 - Int.fract β) := sub_pos.mpr ((div_lt_one h1f).mpr hσ)
  rw [hζ]
  linarith [splitIneq_zeroSlack_violation_eq β σ, mul_pos hf hpos]

/-- Characterization of zero-slack separation: for `σ < 1 - Int.fract β` and `ζ = β + σ`,
`⌊β⌋ + σ / (1 - Int.fract β) < ζ` holds if and only if `0 < Int.fract β`. -/
theorem splitIneq_cuts_zero_slack_iff {β σ ζ : ℝ}
    (hσ : σ < 1 - Int.fract β) (hζ : ζ = β + σ) :
    (⌊β⌋ : ℝ) + σ / (1 - Int.fract β) < ζ ↔ 0 < Int.fract β := by
  have h1f : 0 < 1 - Int.fract β := sub_pos.mpr (Int.fract_lt_one β)
  have hpos : 0 < 1 - σ / (1 - Int.fract β) := sub_pos.mpr ((div_lt_one h1f).mpr hσ)
  constructor
  · intro hcut
    rw [hζ] at hcut
    have hmul : 0 < Int.fract β * (1 - σ / (1 - Int.fract β)) := by
      linarith [splitIneq_zeroSlack_violation_eq β σ]
    exact pos_of_mul_pos_left hmul hpos.le
  · intro hf
    exact splitIneq_cuts_zero_slack hf hσ hζ

/-- At zero slack (`σ = 0`, `ζ = β`), the MIR inequality strictly separates `(0, β)` if and only if
`0 < Int.fract β`. -/
theorem splitIneq_cuts_zero_slack_at_zero_iff (β : ℝ) :
    (⌊β⌋ : ℝ) + (0 : ℝ) / (1 - Int.fract β) < β ↔ 0 < Int.fract β :=
  splitIneq_cuts_zero_slack_iff (β := β) (σ := 0) (ζ := β)
    (sub_pos.mpr (Int.fract_lt_one β)) (add_zero β).symm

/-- When `0 < Int.fract β`, the zero-slack MIR violation
`σ ↦ (β + σ) - (⌊β⌋ + σ / (1 - Int.fract β))` is strictly decreasing on `ℝ`. -/
theorem splitIneq_cutInterval_strictAnti {β : ℝ} (hf : 0 < Int.fract β) :
    StrictAnti (fun σ : ℝ ↦ (β + σ) - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β))) := by
  intro σ₁ σ₂ hlt
  dsimp only
  have h1f : 0 < 1 - Int.fract β := sub_pos.mpr (Int.fract_lt_one β)
  rw [splitIneq_zeroSlack_violation_eq, splitIneq_zeroSlack_violation_eq]
  have hdiv : σ₁ / (1 - Int.fract β) < σ₂ / (1 - Int.fract β) :=
    div_lt_div_of_pos_right hlt h1f
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hdiv 1) hf

/-- When `0 < Int.fract β`, the zero-slack MIR violation
`σ ↦ (β + σ) - (⌊β⌋ + σ / (1 - Int.fract β))` is strictly decreasing on `[0, ∞)`. -/
theorem splitIneq_cutInterval_strictAntiOn {β : ℝ} (hf : 0 < Int.fract β) :
    StrictAntiOn (fun σ : ℝ ↦ (β + σ) - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β))) (Set.Ici 0) :=
  fun _ _ _ _ hlt ↦ splitIneq_cutInterval_strictAnti hf hlt

/-- When `0 < Int.fract β`, the zero-slack MIR violation
`σ ↦ (β + σ) - (⌊β⌋ + σ / (1 - Int.fract β))` is antitone on `[0, ∞)`. -/
theorem splitIneq_cutInterval_antitone {β : ℝ} (hf : 0 < Int.fract β) :
    AntitoneOn (fun σ : ℝ ↦ (β + σ) - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β))) (Set.Ici 0) :=
  (splitIneq_cutInterval_strictAntiOn hf).antitoneOn

/-- Unconditionally for all `β : ℝ`, the remaining upper margin
`σ ↦ β - (⌊β⌋ + σ / (1 - Int.fract β))` is strictly decreasing on `ℝ`. -/
theorem splitIneq_upperMargin_strictAnti {β : ℝ} :
    StrictAnti (fun σ : ℝ ↦ β - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β))) := by
  intro σ₁ σ₂ hlt
  dsimp only
  have h1f : 0 < 1 - Int.fract β := sub_pos.mpr (Int.fract_lt_one β)
  have hdiv : σ₁ / (1 - Int.fract β) < σ₂ / (1 - Int.fract β) :=
    div_lt_div_of_pos_right hlt h1f
  linarith

/-- Unconditionally for all `β : ℝ`, the remaining upper margin
`σ ↦ β - (⌊β⌋ + σ / (1 - Int.fract β))` is antitone on `[0, ∞)`. -/
theorem splitIneq_upperMargin_antitone {β : ℝ} :
    AntitoneOn (fun σ : ℝ ↦ β - ((⌊β⌋ : ℝ) + σ / (1 - Int.fract β))) (Set.Ici 0) :=
  fun _ _ _ _ hle ↦ splitIneq_upperMargin_strictAnti.antitone hle

end TwoVarSplitCut

/-! ### Concrete Separation and Sharpness Examples -/

section Witnesses

private lemma floor_neg_half : ⌊(-1 / 2 : ℝ)⌋ = -1 :=
  Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma floor_half : ⌊(1 / 2 : ℝ)⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma floor_neg_three_halves : ⌊(-3 / 2 : ℝ)⌋ = -2 :=
  Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma fract_neg_half : Int.fract (-1 / 2 : ℝ) = 1 / 2 := by
  rw [Int.fract, floor_neg_half]; norm_num

private lemma fract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
  rw [Int.fract, floor_half]; norm_num

private lemma fract_neg_three_halves : Int.fract (-3 / 2 : ℝ) = 1 / 2 := by
  rw [Int.fract, floor_neg_three_halves]; norm_num

/-- Nontrivial `Fin 2` c-MIR separation witness: for `3 z₀ + 2 z₁ ≤ 5 + s`, `0 ≤ z₀, z₁ ≤ 2`,
scaling `δ = 2`, and complementation `T = {1}`, `U = {0}`, every mixed-integer point in
`mixedKnapsackSet` satisfies the resulting c-MIR inequality (witnessed nonempty at `(0, ![1, 1])`),
while the LP-feasible fractional point `(0, ![5 / 3, 0])` is strictly cut off. -/
theorem cmir_separation_witness_fin2 :
    let a : Fin 2 → ℝ := ![3, 2]
    let u : Fin 2 → ℤ := ![2, 2]
    let b : ℝ := 5
    let δ : ℝ := 2
    let T : Finset (Fin 2) := {1}
    let U : Finset (Fin 2) := {0}
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    let xFrac : Fin 2 → ℝ := ![5 / 3, 0]
    (0 < δ ∧ Disjoint T U ∧ T ∪ U = Finset.univ) ∧
      ((0 : ℝ), (![1, 1] : Fin 2 → ℤ)) ∈ mixedKnapsackSet a (fun j ↦ (u j : ℝ)) b ∧
      (∀ s : ℝ, ∀ z : Fin 2 → ℤ,
        (s, z) ∈ mixedKnapsackSet a (fun j ↦ (u j : ℝ)) b →
        ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) +
            ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) ≤
          (⌊β⌋ : ℝ) + s / (δ * (1 - f))) ∧
      ((∀ j, 0 ≤ xFrac j ∧ xFrac j ≤ (u j : ℝ)) ∧
        (∑ j, a j * xFrac j ≤ b + 0) ∧
        (⌊β⌋ : ℝ) + 0 / (δ * (1 - f)) <
          ∑ j ∈ T, mirFun f (a j / δ) * xFrac j +
            ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - xFrac j)) := by
  dsimp only
  let β : ℝ := (5 - ∑ j ∈ ({0} : Finset (Fin 2)),
    (![3, 2] : Fin 2 → ℝ) j * ((![2, 2] : Fin 2 → ℤ) j : ℝ)) / 2
  have hδ : (0 : ℝ) < 2 := by norm_num
  have hTU : Disjoint ({1} : Finset (Fin 2)) {0} := by decide
  have hcov : ({1} : Finset (Fin 2)) ∪ {0} = Finset.univ := by decide
  have hpt :
      ((0 : ℝ), (![1, 1] : Fin 2 → ℤ)) ∈
        mixedKnapsackSet ![3, 2] (fun j ↦ ((![2, 2] : Fin 2 → ℤ) j : ℝ)) 5 := by
    rw [mem_mixedKnapsackSet_iff]
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num
    · rw [Fin.sum_univ_two]
      norm_num
    · intro j; fin_cases j <;> norm_num
  have hvalid : ∀ s : ℝ, ∀ z : Fin 2 → ℤ,
      (s, z) ∈ mixedKnapsackSet ![3, 2] (fun j ↦ ((![2, 2] : Fin 2 → ℤ) j : ℝ)) 5 →
      ∑ j ∈ ({1} : Finset (Fin 2)),
          mirFun (Int.fract β) ((![3, 2] : Fin 2 → ℝ) j / 2) * (z j : ℝ) +
        ∑ j ∈ ({0} : Finset (Fin 2)),
          mirFun (Int.fract β) (-(![3, 2] : Fin 2 → ℝ) j / 2) *
            (((![2, 2] : Fin 2 → ℤ) j : ℝ) - (z j : ℝ)) ≤
      (⌊β⌋ : ℝ) + s / (2 * (1 - Int.fract β)) :=
    fun s z hz ↦ cmir_valid_mixedKnapsackSet ![3, 2] ![2, 2] 5 hδ hTU hcov hz
  have hβ_eq : β = -1 / 2 := by norm_num [β]
  have hfl : (⌊β⌋ : ℝ) = -1 := by
    rw [hβ_eq, floor_neg_half]
    norm_num
  have hf_eq : Int.fract β = 1 / 2 := by
    rw [hβ_eq, fract_neg_half]
  have hmir_T : mirFun (1 / 2) (1 : ℝ) = 1 := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, mirFun_intCast (by norm_num) (by norm_num)]
  have hmir_U : mirFun (1 / 2) (-(3 / 2 : ℝ)) = -2 := by
    rw [show -(3 / 2 : ℝ) = -3 / 2 by ring,
      mirFun_eq_of_le (by norm_num) (by rw [fract_neg_three_halves]),
      floor_neg_three_halves]
    norm_num
  refine ⟨⟨hδ, hTU, hcov⟩, hpt, hvalid, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · rw [Fin.sum_univ_two]
    norm_num
  · change (⌊β⌋ : ℝ) + 0 / (2 * (1 - Int.fract β)) <
      ∑ j ∈ ({1} : Finset (Fin 2)),
          mirFun (Int.fract β) ((![3, 2] : Fin 2 → ℝ) j / 2) * (![5 / 3, 0] : Fin 2 → ℝ) j +
        ∑ j ∈ ({0} : Finset (Fin 2)),
          mirFun (Int.fract β) (-(![3, 2] : Fin 2 → ℝ) j / 2) *
            (((![2, 2] : Fin 2 → ℤ) j : ℝ) - (![5 / 3, 0] : Fin 2 → ℝ) j)
    rw [hfl, hf_eq, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [hmir_T, hmir_U]

/-- Negative sharpness witness on `Fin 1`: without `∀ j ∈ U, z j ≤ u j`,
`cmir_valid_complKnapsackSet` fails even for integral upper bounds `u : Fin 1 → ℤ`, `δ = 1 > 0`,
and `(s, z) ∈ complKnapsackSet`. -/
theorem cmir_sharpness_upperBound_fin1 :
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let u : Fin 1 → ℤ := fun _ ↦ 0
    let b : ℝ := 1 / 2
    let δ : ℝ := 1
    let T : Finset (Fin 1) := ∅
    let U : Finset (Fin 1) := Finset.univ
    let s : ℝ := 0
    let z : Fin 1 → ℤ := fun _ ↦ 1
    let β : ℝ := (b - ∑ j ∈ U, a j * (u j : ℝ)) / δ
    let f : ℝ := Int.fract β
    0 < δ ∧ Disjoint T U ∧ T ∪ U = Finset.univ ∧
      (s, z) ∈ complKnapsackSet a (fun j ↦ (u j : ℝ)) b δ T U ∧
      (∃ j ∈ U, ¬ z j ≤ u j) ∧
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) <
        ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) +
          ∑ j ∈ U, mirFun f (-a j / δ) * ((u j : ℝ) - (z j : ℝ)) := by
  dsimp only
  let β : ℝ :=
    ((1 / 2 : ℝ) - ∑ _j ∈ (Finset.univ : Finset (Fin 1)), (1 / 2 : ℝ) * ((0 : ℤ) : ℝ)) / 1
  have hβ_eq : β = 1 / 2 := by norm_num [β]
  have hfl : (⌊β⌋ : ℝ) = 0 := by
    rw [hβ_eq, floor_half]
    norm_num
  have hf_eq : Int.fract β = 1 / 2 := by
    rw [hβ_eq, fract_half]
  have hmir : mirFun (1 / 2) (-(1 / 2 : ℝ)) = -1 := by
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring,
      mirFun_eq_of_le (by norm_num) (by rw [fract_neg_half]),
      floor_neg_half]
    norm_num
  refine ⟨by norm_num, by decide, by decide, ?_, ?_, ?_⟩
  · rw [mem_complKnapsackSet_iff]
    refine ⟨le_rfl, fun _ ↦ by norm_num, ?_⟩
    simp
  · exact ⟨0, Finset.mem_univ 0, by norm_num⟩
  · change (⌊β⌋ : ℝ) + 0 / (1 * (1 - Int.fract β)) <
      ∑ _j ∈ (∅ : Finset (Fin 1)), mirFun (Int.fract β) ((1 / 2 : ℝ) / 1) * ((1 : ℤ) : ℝ) +
        ∑ _j ∈ (Finset.univ : Finset (Fin 1)),
          mirFun (Int.fract β) (-(1 / 2 : ℝ) / 1) * (((0 : ℤ) : ℝ) - ((1 : ℤ) : ℝ))
    rw [hfl, hf_eq, Finset.sum_empty, zero_add, show (Finset.univ : Finset (Fin 1)) = {0} by
      decide, Finset.sum_singleton]
    norm_num [hmir]

/-- Negative sharpness witness on `Fin 1`: without integrality of `u`,
`cmir_valid_complKnapsackSet` fails even when `δ = 1 > 0`, `(s, z) ∈ mixedKnapsackSet a u b`
(hence `(s, z) ∈ complKnapsackSet a u b δ T U` and `∀ j ∈ U, (z j : ℝ) ≤ u j`). -/
theorem cmir_sharpness_nonintegral_upperBound_fin1 :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let b : ℝ := 0
    let δ : ℝ := 1
    let T : Finset (Fin 1) := ∅
    let U : Finset (Fin 1) := Finset.univ
    let s : ℝ := 0
    let z : Fin 1 → ℤ := fun _ ↦ 0
    let β : ℝ := (b - ∑ j ∈ U, a j * u j) / δ
    let f : ℝ := Int.fract β
    0 < δ ∧ Disjoint T U ∧ T ∪ U = Finset.univ ∧
      (s, z) ∈ mixedKnapsackSet a u b ∧
      (s, z) ∈ complKnapsackSet a u b δ T U ∧
      (∀ j ∈ U, (z j : ℝ) ≤ u j) ∧
      (⌊β⌋ : ℝ) + s / (δ * (1 - f)) <
        ∑ j ∈ T, mirFun f (a j / δ) * (z j : ℝ) +
          ∑ j ∈ U, mirFun f (-a j / δ) * (u j - (z j : ℝ)) := by
  dsimp only
  let β : ℝ :=
    ((0 : ℝ) - ∑ _j ∈ (Finset.univ : Finset (Fin 1)), (1 : ℝ) * (1 / 2 : ℝ)) / 1
  have hβ_eq : β = -1 / 2 := by norm_num [β]
  have hfl : (⌊β⌋ : ℝ) = -1 := by
    rw [hβ_eq, floor_neg_half]
    norm_num
  have hf_eq : Int.fract β = 1 / 2 := by
    rw [hβ_eq, fract_neg_half]
  have hmir : mirFun (1 / 2) (-1 : ℝ) = -1 := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, mirFun_intCast (by norm_num) (by norm_num)]
  have hmem_mix :
      ((0 : ℝ), fun _ : Fin 1 ↦ (0 : ℤ)) ∈
        mixedKnapsackSet (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) 0 := by
    rw [mem_mixedKnapsackSet_iff]
    refine ⟨le_rfl, fun _ ↦ le_rfl, ?_, fun _ ↦ by norm_num⟩
    simp
  have hmem_compl :
      ((0 : ℝ), fun _ : Fin 1 ↦ (0 : ℤ)) ∈
        complKnapsackSet (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) 0 1 ∅ Finset.univ :=
    mixedKnapsackSet_subset_complKnapsackSet (fun _ ↦ 1) (fun _ ↦ 1 / 2) 0 (by norm_num)
      (by decide) (by decide) hmem_mix
  refine ⟨by norm_num, by decide, by decide, hmem_mix, hmem_compl,
    fun _ _ ↦ by norm_num, ?_⟩
  change (⌊β⌋ : ℝ) + 0 / (1 * (1 - Int.fract β)) <
    ∑ _j ∈ (∅ : Finset (Fin 1)), mirFun (Int.fract β) ((1 : ℝ) / 1) * ((0 : ℤ) : ℝ) +
      ∑ _j ∈ (Finset.univ : Finset (Fin 1)),
        mirFun (Int.fract β) (-(1 : ℝ) / 1) * ((1 / 2 : ℝ) - ((0 : ℤ) : ℝ))
  rw [hfl, hf_eq, Finset.sum_empty, zero_add, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
    Finset.sum_singleton]
  norm_num [hmir]

end Witnesses

end Optimization
