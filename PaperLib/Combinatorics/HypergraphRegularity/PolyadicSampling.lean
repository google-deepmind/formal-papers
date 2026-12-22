module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicPartition
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Space Hoeffding Bounds and Markov-Kernel Regularity Adjustment

Finitary probabilistic tools for constructing and adjusting `(δ, 1 / L, 1)`-regular cell
partitions on polyads without logarithms or measure theory:

* Elementary Bernoulli MGF bound (`TauCeti.bernoulli_mgf_le`) and product-space two-sided
  Hoeffding tail bound (`TauCeti.prod_hoeffding_tail`).
* Optimal `L¹`-coupling stochastic kernel (`TauCeti.couplingKernel`) with exact row sum, exact
  marginal pushforward, and exact mismatch mass.
* Existence of fresh `(δ, 1 / L, 1)`-regular colorings
  (`TauCeti.exists_regular_coloring_of_card_ge`) and Markov-kernel adjusted regular colorings
  (`TauCeti.exists_adjusted_regular_coloring`).
-/

public section

open Finset

namespace TauCeti

section MarkovHoeffding

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_nonneg hf).trans (add_le_add le_rfl ih)

/-- Elementary quadratic upper bound `exp x ≤ 1 + x + 2 * x ^ 2` for `|x| ≤ 1`. -/
lemma exp_le_one_add_add_two_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  have hsum : (∑ m ∈ range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    rw [sum_range_succ, sum_range_one]; simp
  rw [hsum] at hb
  have hhi := (abs_le.mp hb).2
  have hfac : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ)) = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hfac, sq_abs] at hhi
  nlinarith [sq_nonneg x]

/-- Bernoulli MGF bound: `p * exp (t * (1 - p)) + (1 - p) * exp (-t * p) ≤ exp (t ^ 2 / 2)` for
`p ∈ [0, 1]` and `|t| ≤ 1`. -/
lemma bernoulli_mgf_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : |t| ≤ 1) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 2) := by
  have h1 : |t * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - p by linarith)]
    nlinarith [abs_nonneg t]
  have h2 : |-t * p| ≤ 1 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp0]
    nlinarith [abs_nonneg t]
  have hb1 := exp_le_one_add_add_two_sq h1
  have hb2 := exp_le_one_add_add_two_sq h2
  have hquad : p * (1 + t * (1 - p) + 2 * (t * (1 - p)) ^ 2) +
      (1 - p) * (1 + (-t * p) + 2 * (-t * p) ^ 2) = 1 + 2 * t ^ 2 * p * (1 - p) := by ring
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hexp := Real.add_one_le_exp (t ^ 2 / 2)
  calc p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p)
      ≤ p * (1 + t * (1 - p) + 2 * (t * (1 - p)) ^ 2) +
          (1 - p) * (1 + (-t * p) + 2 * (-t * p) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 hp0)
          (mul_le_mul_of_nonneg_left hb2 (by linarith))
    _ = 1 + 2 * t ^ 2 * (p * (1 - p)) := by linarith
    _ ≤ 1 + 2 * t ^ 2 * (1 / 4) := by
        have : 0 ≤ 2 * t ^ 2 := by positivity
        nlinarith
    _ = t ^ 2 / 2 + 1 := by ring
    _ ≤ Real.exp (t ^ 2 / 2) := hexp

/-- Product-space two-sided Hoeffding tail bound on `K → Fin L` for any event predicate
`P : K → Fin L → Prop` and independent per-coordinate distributions `μ : K → Fin L → ℝ`. -/
lemma prod_hoeffding_tail {K : Type*} [Fintype K] [DecidableEq K] {L : ℕ}
    (μ : K → Fin L → ℝ) (hμ0 : ∀ e c, 0 ≤ μ e c) (hμ1 : ∀ e, ∑ c : Fin L, μ e c = 1)
    (P : K → Fin L → Prop) [∀ e c, Decidable (P e c)]
    (S : Finset K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let W : (K → Fin L) → ℝ := fun φ ↦ ∏ e : K, μ e (φ e)
    let p_ev : K → ℝ := fun e ↦ ∑ c ∈ univ.filter (P e), μ e c
    let X : (K → Fin L) → ℝ := fun φ ↦
      ∑ e ∈ S, ((if P e (φ e) then (1 : ℝ) else 0) - p_ev e)
    (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ |X φ|), W φ) ≤
      2 * Real.exp (-(ε ^ 2 * (#S : ℝ) / 2)) := by
  classical
  dsimp only
  set W : (K → Fin L) → ℝ := fun φ ↦ ∏ e : K, μ e (φ e)
  set p_ev : K → ℝ := fun e ↦ ∑ c ∈ univ.filter (P e), μ e c
  set X : (K → Fin L) → ℝ := fun φ ↦
    ∑ e ∈ S, ((if P e (φ e) then (1 : ℝ) else 0) - p_ev e)
  have hW0 : ∀ φ, 0 ≤ W φ := fun φ ↦ prod_nonneg fun e _ ↦ hμ0 e (φ e)
  have hp_bd : ∀ e, 0 ≤ p_ev e ∧ p_ev e ≤ 1 := fun e ↦
    ⟨sum_nonneg fun c _ ↦ hμ0 e c,
      (sum_le_univ_sum_of_nonneg fun c ↦ hμ0 e c).trans_eq (hμ1 e)⟩
  have hmgf : ∀ t : ℝ, |t| ≤ 1 →
      (∑ φ : K → Fin L, W φ * Real.exp (t * X φ)) ≤ Real.exp ((#S : ℝ) * (t ^ 2 / 2)) := by
    intro t ht
    have hprod_eq : (∑ φ : K → Fin L, W φ * Real.exp (t * X φ)) =
        ∏ e : K, ∑ c : Fin L, μ e c *
          Real.exp (if e ∈ S then t * ((if P e c then (1 : ℝ) else 0) - p_ev e) else 0) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun φ _ ↦ ?_
      rw [prod_mul_distrib, ← Real.exp_sum]
      congr 1
      rw [mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hprod_eq]
    have hterm : ∀ e : K,
        (∑ c : Fin L, μ e c *
          Real.exp (if e ∈ S then t * ((if P e c then (1 : ℝ) else 0) - p_ev e) else 0)) ≤
        if e ∈ S then Real.exp (t ^ 2 / 2) else 1 := fun e ↦ by
      by_cases he : e ∈ S
      · simp only [he, ite_true]
        rw [← sum_filter_add_sum_filter_not univ (P e)]
        have h1 : (∑ c ∈ univ.filter (P e),
            μ e c * Real.exp (t * ((if P e c then (1 : ℝ) else 0) - p_ev e))) =
            p_ev e * Real.exp (t * (1 - p_ev e)) := by
          rw [sum_mul]
          refine sum_congr rfl fun c hc ↦ by simp [(mem_filter.mp hc).2]
        have h2 : (∑ c ∈ univ.filter (fun c ↦ ¬ P e c),
            μ e c * Real.exp (t * ((if P e c then (1 : ℝ) else 0) - p_ev e))) =
            (1 - p_ev e) * Real.exp (-t * p_ev e) := by
          have hcomp : (∑ c ∈ univ.filter (fun c ↦ ¬ P e c), μ e c) = 1 - p_ev e := by
            have := sum_filter_add_sum_filter_not univ (P e) (f := μ e)
            rw [hμ1 e] at this; linarith
          rw [← hcomp, sum_mul]
          refine sum_congr rfl fun c hc ↦ by
            simp [(mem_filter.mp hc).2, neg_mul]
        rw [h1, h2]
        exact bernoulli_mgf_le (hp_bd e).1 (hp_bd e).2 ht
      · simp [he, hμ1 e]
    calc ∏ e : K, _ ≤ ∏ e : K, (if e ∈ S then Real.exp (t ^ 2 / 2) else 1) :=
          prod_le_prod₀ (fun e _ ↦ sum_nonneg fun c _ ↦ mul_nonneg (hμ0 e c) (Real.exp_pos _).le)
            (fun e _ ↦ hterm e)
      _ = Real.exp (t ^ 2 / 2) ^ #S := by rw [prod_ite, prod_const_one, mul_one, prod_const,
          filter_mem_eq_inter, univ_inter]
      _ = Real.exp ((#S : ℝ) * (t ^ 2 / 2)) := (Real.exp_natCast_mul _ _).symm
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ sgn * X φ), W φ) ≤
        Real.exp (-(ε ^ 2 * (#S : ℝ) / 2)) := fun sgn hsgn ↦ by
    have ht_abs : |sgn * ε| ≤ 1 := by
      rw [abs_mul, abs_of_pos hε0]
      rcases hsgn with rfl | rfl <;> simp [hε1]
    have hsgn2 : (sgn * ε) ^ 2 = ε ^ 2 := by
      rcases hsgn with rfl | rfl <;> ring
    have hmarkov : Real.exp (ε ^ 2 * (#S : ℝ)) *
        (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ sgn * X φ), W φ) ≤
        ∑ φ : K → Fin L, W φ * Real.exp ((sgn * ε) * X φ) := by
      rw [mul_sum]
      calc ∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ sgn * X φ),
              Real.exp (ε ^ 2 * (#S : ℝ)) * W φ
          ≤ ∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ sgn * X φ),
              W φ * Real.exp ((sgn * ε) * X φ) := by
            refine sum_le_sum fun φ hφ ↦ ?_
            rw [mul_comm (Real.exp _)]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hW0 φ)
            have hge := (mem_filter.mp hφ).2
            have : ε * (ε * (#S : ℝ)) ≤ ε * (sgn * X φ) := mul_le_mul_of_nonneg_left hge hε0.le
            linarith
        _ ≤ ∑ φ : K → Fin L, W φ * Real.exp ((sgn * ε) * X φ) :=
            sum_le_univ_sum_of_nonneg fun φ ↦ mul_nonneg (hW0 φ) (Real.exp_pos _).le
    have hle := hmarkov.trans (hmgf (sgn * ε) ht_abs)
    rw [hsgn2] at hle
    have hexp_pos : 0 < Real.exp (ε ^ 2 * (#S : ℝ)) := Real.exp_pos _
    calc (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ sgn * X φ), W φ)
        ≤ Real.exp ((#S : ℝ) * (ε ^ 2 / 2)) / Real.exp (ε ^ 2 * (#S : ℝ)) :=
          (le_div_iff₀' hexp_pos).mpr hle
      _ = Real.exp (-(ε ^ 2 * (#S : ℝ) / 2)) := by
          rw [← Real.exp_sub]; congr 1; ring
  have hsub_u : univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ |X φ|) ⊆
      univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ 1 * X φ) ∪
      univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ (-1) * X φ) := fun φ hφ ↦ by
    have hge := (mem_filter.mp hφ).2
    rcases le_or_gt 0 (X φ) with h0 | h0
    · rw [abs_of_nonneg h0] at hge
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
    · rw [abs_of_neg h0] at hge
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
  calc (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ |X φ|), W φ)
      ≤ ∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ 1 * X φ) ∪
          univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ (-1) * X φ), W φ :=
        sum_le_sum_of_subset_of_nonneg hsub_u fun φ _ _ ↦ hW0 φ
    _ ≤ (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ 1 * X φ), W φ) +
        (∑ φ ∈ univ.filter (fun φ ↦ ε * (#S : ℝ) ≤ (-1) * X φ), W φ) :=
        sum_union_le_nonneg hW0
    _ ≤ Real.exp (-(ε ^ 2 * (#S : ℝ) / 2)) + Real.exp (-(ε ^ 2 * (#S : ℝ) / 2)) :=
        add_le_add (hone_side 1 (Or.inl rfl)) (hone_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-(ε ^ 2 * (#S : ℝ) / 2)) := by ring

/-- Optimal `L¹`-coupling Markov kernel from distribution `d` to `r` on `Fin q`. -/
noncomputable def couplingKernel {q : ℕ} (d r : Fin q → ℝ) (b b' : Fin q) : ℝ :=
  let Δ := ∑ x : Fin q, max 0 (r x - d x)
  if Δ = 0 then (if b = b' then 1 else 0)
  else if d b ≤ r b then (if b = b' then 1 else 0)
  else if b = b' then r b / d b
  else ((d b - r b) / d b) * (max 0 (r b' - d b') / Δ)

/-- `couplingKernel d d` is the identity kernel. -/
@[simp] lemma couplingKernel_self {q : ℕ} (d : Fin q → ℝ) (b b' : Fin q) :
    couplingKernel d d b b' = if b = b' then 1 else 0 := by
  unfold couplingKernel
  simp

/-- Helper equality of positive and negative part totals for equal-sum vectors. -/
lemma sum_max_sub_eq {q : ℕ} {d r : Fin q → ℝ}
    (hsum : (∑ b : Fin q, d b) = ∑ b : Fin q, r b) :
    (∑ x : Fin q, max 0 (d x - r x)) = ∑ x : Fin q, max 0 (r x - d x) := by
  have hdiff : (∑ x : Fin q, (max 0 (d x - r x) - max 0 (r x - d x))) = 0 := by
    have hpt : ∀ x, max 0 (d x - r x) - max 0 (r x - d x) = d x - r x := fun x ↦ by
      rcases le_total (d x) (r x) with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [hpt, sum_sub_distrib, hsum, sub_self]
  rw [sum_sub_distrib] at hdiff
  linarith

/-- `couplingKernel d r` is nonnegative whenever `0 ≤ d, r`. -/
lemma couplingKernel_nonneg {q : ℕ} {d r : Fin q → ℝ}
    (hd : ∀ b, 0 ≤ d b) (hr : ∀ b, 0 ≤ r b) (b b' : Fin q) :
    0 ≤ couplingKernel d r b b' := by
  unfold couplingKernel
  dsimp only
  set Δ := ∑ x : Fin q, max 0 (r x - d x)
  have hΔ : 0 ≤ Δ := sum_nonneg fun x _ ↦ le_max_left _ _
  by_cases h1 : Δ = 0
  · simp only [h1, ite_true]; split_ifs <;> norm_num
  · by_cases h2 : d b ≤ r b
    · simp only [h1, h2, ite_false, ite_true]; split_ifs <;> norm_num
    · have hdb : 0 < d b := lt_of_le_of_lt (hr b) (lt_of_not_ge h2)
      have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h1)
      simp only [h1, h2, ite_false]
      split_ifs
      · exact div_nonneg (hr b) (hd b)
      · exact mul_nonneg (div_nonneg (by linarith) hdb.le) (div_nonneg (le_max_left _ _) hΔpos.le)

/-- `couplingKernel d r` is row-stochastic (`∑ b', couplingKernel d r b b' = 1`). -/
lemma sum_couplingKernel {q : ℕ} {d r : Fin q → ℝ}
    (hr : ∀ b, 0 ≤ r b) (b : Fin q) :
    (∑ b' : Fin q, couplingKernel d r b b') = 1 := by
  unfold couplingKernel
  dsimp only
  set Δ := ∑ x : Fin q, max 0 (r x - d x)
  by_cases hΔ : Δ = 0
  · simp [hΔ]
  · by_cases hle : d b ≤ r b
    · simp [hΔ, hle]
    · have hdb : 0 < d b := lt_of_le_of_lt (hr b) (lt_of_not_ge hle)
      have hmax0 : max 0 (r b - d b) = 0 := max_eq_left (by linarith)
      rw [← add_sum_erase univ _ (mem_univ b)]
      simp only [hΔ, hle, ite_false, ite_true]
      have hrest : (∑ x ∈ univ.erase b,
          if b = x then r b / d b else (d b - r b) / d b * (max 0 (r x - d x) / Δ)) =
          ((d b - r b) / d b) * ((∑ x ∈ univ.erase b, max 0 (r x - d x)) / Δ) := by
        rw [sum_div, mul_sum]
        refine sum_congr rfl fun x hx ↦ ?_
        have hne : b ≠ x := (mem_erase.mp hx).1.symm
        simp [hne]
      rw [hrest]
      have hsum_er : (∑ x ∈ univ.erase b, max 0 (r x - d x)) = Δ := by
        have := add_sum_erase univ (fun x ↦ max 0 (r x - d x)) (mem_univ b)
        rw [hmax0, zero_add] at this; exact this
      rw [hsum_er, div_self hΔ, mul_one]
      field_simp [hdb.ne']
      ring

/-- Exact marginal pushforward `∑ b, d b * couplingKernel d r b b' = r b'`. -/
lemma sum_mul_couplingKernel {q : ℕ} {d r : Fin q → ℝ}
    (hr : ∀ b, 0 ≤ r b) (hsum : (∑ b : Fin q, d b) = ∑ b : Fin q, r b) (b' : Fin q) :
    (∑ b : Fin q, d b * couplingKernel d r b b') = r b' := by
  set Δ := ∑ x : Fin q, max 0 (r x - d x)
  have hΔ_eq : (∑ x : Fin q, max 0 (d x - r x)) = Δ := sum_max_sub_eq hsum
  by_cases hΔ : Δ = 0
  · have hΔ' : (∑ x : Fin q, max 0 (r x - d x)) = 0 := hΔ
    have hEq : ∀ x, d x = r x := fun x ↦ by
      have h1 := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ le_max_left (0 : ℝ) (r y - d y))).mp
        hΔ x (mem_univ x)
      have h2 := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ le_max_left (0 : ℝ) (d y - r y))).mp
        (hΔ_eq.trans hΔ) x (mem_univ x)
      linarith [le_max_right (0 : ℝ) (r x - d x), le_max_right (0 : ℝ) (d x - r x)]
    have hterm : ∀ b : Fin q,
        d b * couplingKernel d r b b' = if b = b' then d b else 0 := fun b ↦ by
      unfold couplingKernel; dsimp only; simp [hΔ']
    simp_rw [hterm, sum_ite_eq', mem_univ, ite_true, hEq b']
  · have hΔ' : (∑ x : Fin q, max 0 (r x - d x)) ≠ 0 := hΔ
    rcases le_total (r b') (d b') with hle | hlt
    · have hmax0 : max 0 (r b' - d b') = 0 := max_eq_left (by linarith)
      have hterm : ∀ b : Fin q,
          d b * couplingKernel d r b b' = if b = b' then r b' else 0 := fun b ↦ by
        unfold couplingKernel; dsimp only
        by_cases hbb : b = b'
        · subst hbb
          by_cases hle' : d b ≤ r b
          · have : d b = r b := le_antisymm hle' hle
            simp [hΔ', this]
          · have hdb : 0 < d b := lt_of_le_of_lt (hr b) (lt_of_not_ge hle')
            simp only [hΔ', hle', ite_false, ite_true]
            exact mul_div_cancel₀ _ hdb.ne'
        · simp only [hΔ', hbb, hmax0, zero_div, mul_zero, ite_false]
          split_ifs <;> simp
      simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
    · rw [← add_sum_erase univ _ (mem_univ b')]
      have hself : d b' * couplingKernel d r b' b' = d b' := by
        unfold couplingKernel; dsimp only; simp [hΔ', hlt]
      have hrest : (∑ b ∈ univ.erase b', d b * couplingKernel d r b b') =
          (r b' - d b') / Δ * ∑ b ∈ univ.erase b', max 0 (d b - r b) := by
        rw [mul_sum]
        refine sum_congr rfl fun b hb ↦ ?_
        have hne : b ≠ b' := (mem_erase.mp hb).1
        unfold couplingKernel; dsimp only
        by_cases hdb : d b ≤ r b
        · simp [hΔ', hdb, hne]
        · have hdbpos : 0 < d b := lt_of_le_of_lt (hr b) (lt_of_not_ge hdb)
          simp only [hΔ', hdb, hne, ite_false,
            max_eq_right (by linarith : 0 ≤ r b' - d b'),
            max_eq_right (by linarith : 0 ≤ d b - r b)]
          rw [show (∑ x : Fin q, max 0 (r x - d x)) = Δ from rfl]
          field_simp [hdbpos.ne', hΔ]
      have hsum_er : (∑ b ∈ univ.erase b', max 0 (d b - r b)) = Δ := by
        have := add_sum_erase univ (fun b ↦ max 0 (d b - r b)) (mem_univ b')
        rw [max_eq_left (by linarith : d b' - r b' ≤ 0), zero_add] at this
        exact this.trans hΔ_eq
      rw [hself, hrest, hsum_er, div_mul_cancel₀ _ hΔ]
      ring

/-- Exact mismatch mass of `couplingKernel`:
`∑ b, d b * (1 - couplingKernel d r b b) = (1/2) * ∑ b, |d b - r b|`. -/
lemma sum_couplingKernel_mismatch {q : ℕ} {d r : Fin q → ℝ}
    (hr : ∀ b, 0 ≤ r b) (hsum : (∑ b : Fin q, d b) = ∑ b : Fin q, r b) :
    (∑ b : Fin q, d b * (1 - couplingKernel d r b b)) =
      (1 / 2 : ℝ) * ∑ b : Fin q, |d b - r b| := by
  set Δ := ∑ x : Fin q, max 0 (r x - d x)
  have hΔ_eq : (∑ x : Fin q, max 0 (d x - r x)) = Δ := sum_max_sub_eq hsum
  have habs_eq : (∑ x : Fin q, |d x - r x|) = 2 * Δ := by
    have hpt : ∀ x, |d x - r x| = max 0 (d x - r x) + max 0 (r x - d x) := fun x ↦ by
      rcases le_total (d x) (r x) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
    simp_rw [hpt, sum_add_distrib, hΔ_eq]; ring
  rw [habs_eq, show (1 / 2 : ℝ) * (2 * Δ) = Δ by ring, ← hΔ_eq]
  by_cases hΔ : Δ = 0
  · have hΔ' : (∑ x : Fin q, max 0 (r x - d x)) = 0 := hΔ
    have hEq : ∀ x, max 0 (d x - r x) = 0 := fun x ↦
      (sum_eq_zero_iff_of_nonneg (fun y _ ↦ le_max_left (0 : ℝ) (d y - r y))).mp
        (hΔ_eq.trans hΔ) x (mem_univ x)
    refine sum_congr rfl fun b _ ↦ ?_
    unfold couplingKernel; dsimp only; simp [hΔ', hEq b]
  · have hΔ' : (∑ x : Fin q, max 0 (r x - d x)) ≠ 0 := hΔ
    refine sum_congr rfl fun b _ ↦ ?_
    unfold couplingKernel; dsimp only
    by_cases hle : d b ≤ r b
    · simp [hΔ', hle]
    · have hdb : 0 < d b := lt_of_le_of_lt (hr b) (lt_of_not_ge hle)
      simp only [hΔ', hle, ite_false, ite_true, max_eq_right (by linarith : 0 ≤ d b - r b)]
      field_simp [hdb.ne']

/-- Zero-mass preservation: if `r b' = 0` and `0 < d b` with equal totals, then
`couplingKernel d r b b' = 0`. -/
lemma couplingKernel_eq_zero_of_target_zero {q : ℕ} {d r : Fin q → ℝ}
    (hd : ∀ b, 0 ≤ d b) (hsum : (∑ b : Fin q, d b) = ∑ b : Fin q, r b)
    {b b' : Fin q} (hdb : 0 < d b) (hr0 : r b' = 0) :
    couplingKernel d r b b' = 0 := by
  unfold couplingKernel; dsimp only
  set Δ := ∑ x : Fin q, max 0 (r x - d x)
  have hmax0 : max 0 (r b' - d b') = 0 := max_eq_left (by linarith [hd b'])
  by_cases hbb : b = b'
  · subst hbb
    have hnotle : ¬ d b ≤ r b := by linarith
    have hΔne : Δ ≠ 0 := by
      intro hΔ0
      have hΔ_eq : (∑ x : Fin q, max 0 (d x - r x)) = Δ := sum_max_sub_eq hsum
      have hle : d b - r b ≤ ∑ x : Fin q, max 0 (d x - r x) :=
        (le_max_right 0 (d b - r b)).trans
          (single_le_sum (fun x _ ↦ le_max_left 0 (d x - r x)) (mem_univ b))
      linarith
    simp [hΔne, hr0, hdb]
  · simp only [hbb, ite_false, hmax0, zero_div, mul_zero]
    split_ifs <;> rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper bounding `2 * M * 2 ^ #Phat * exp (-u) < 1` without `Real.log` whenever
`1 + M + #Phat < u`. -/
lemma union_bound_lt_one {M P : ℕ} {u : ℝ} (h : (1 : ℝ) + (M : ℝ) + (P : ℝ) < u) :
    (2 : ℝ) * (M : ℝ) * (2 : ℝ) ^ P * Real.exp (-u) < 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hM : (M : ℝ) ≤ Real.exp (M : ℝ) := by linarith [Real.add_one_le_exp (M : ℝ)]
  have h2P : (2 : ℝ) ^ P ≤ Real.exp (P : ℝ) := by
    calc (2 : ℝ) ^ P ≤ (Real.exp 1) ^ P := pow_le_pow_left₀ (by norm_num) h2 P
      _ = Real.exp ((P : ℝ) * 1) := (Real.exp_natCast_mul P 1).symm
      _ = Real.exp (P : ℝ) := by rw [mul_one]
  calc (2 : ℝ) * (M : ℝ) * (2 : ℝ) ^ P * Real.exp (-u)
      ≤ Real.exp 1 * Real.exp (M : ℝ) * Real.exp (P : ℝ) * Real.exp (-u) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul h2 hM (Nat.cast_nonneg _) (Real.exp_pos _).le) h2P
          (by positivity) (by positivity)
    _ = Real.exp ((1 : ℝ) + (M : ℝ) + (P : ℝ) - u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- Existence of a fresh `(δ, 1 / L, 1)`-regular `L`-coloring of `polyadSupportedCliques P₁ j Phat`
whenever `1 + L + #Phat < δ ^ 3 * #(polyadSupportedCliques P₁ j Phat) / 2`. -/
theorem exists_regular_coloring_of_card_ge {P₁ : Finpartition (univ : Finset V)} {j L : ℕ}
    (hL : 1 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {Phat : Finset (Finset V)}
    (hcard : (1 : ℝ) + (L : ℝ) + (#Phat : ℝ) <
      δ ^ 3 * (#(polyadSupportedCliques P₁ j Phat) : ℝ) / 2) :
    ∃ φ : Finset V → Fin L,
      ∀ c : Fin L, IsPolyadRegular P₁ j δ (1 / (L : ℝ)) 1
        ((polyadSupportedCliques P₁ j Phat).filter fun e ↦ φ e = c) Phat := by
  classical
  set K := polyadSupportedCliques P₁ j Phat
  let μ : K → Fin L → ℝ := fun _ _ ↦ 1 / (L : ℝ)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hμ0 : ∀ e c, 0 ≤ μ e c := fun _ _ ↦ by positivity
  have hμ1 : ∀ e, ∑ c : Fin L, μ e c = 1 := fun _ ↦ by
    simp [μ, mul_inv_cancel₀ hLpos.ne']
  let W : (K → Fin L) → ℝ := fun ψ ↦ ∏ e : K, μ e (ψ e)
  have hW_sum : (∑ ψ : K → Fin L, W ψ) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun e _ ↦ hμ1 e
  have hW0 : ∀ ψ, 0 ≤ W ψ := fun ψ ↦ prod_nonneg fun e _ ↦ hμ0 e (ψ e)
  let badQ (c : Fin L) (Q : Finset (Finset V)) : Finset (K → Fin L) :=
    let S : Finset K := univ.filter fun e ↦ e.val ∈ polyadSupportedCliques P₁ j Q
    if δ * (#K : ℝ) ≤ (#S : ℝ) then
      univ.filter fun ψ ↦
        δ * (#S : ℝ) ≤ |∑ e ∈ S, ((if ψ e = c then (1 : ℝ) else 0) - 1 / (L : ℝ))|
    else ∅
  let allBad : Finset (K → Fin L) :=
    (univ : Finset (Fin L)).biUnion fun c ↦ Phat.powerset.biUnion fun Q ↦ badQ c Q
  have hbad_lt : (∑ ψ ∈ allBad, W ψ) < 1 := by
    have hterm : ∀ (c : Fin L) (Q : Finset (Finset V)),
        (∑ ψ ∈ badQ c Q, W ψ) ≤ 2 * Real.exp (-(δ ^ 3 * (#K : ℝ) / 2)) := fun c Q ↦ by
      simp only [badQ]
      set S : Finset K := univ.filter fun e ↦ e.val ∈ polyadSupportedCliques P₁ j Q
      split_ifs with hbig
      · have htail := prod_hoeffding_tail μ hμ0 hμ1 (fun _ b ↦ b = c) S hδ0 hδ1
        dsimp only at htail
        have hp_eq : ∀ e : K, (∑ b ∈ univ.filter (fun b : Fin L ↦ b = c), μ e b) = 1 / (L : ℝ) :=
          fun _ ↦ by simp [μ, filter_eq']
        simp_rw [hp_eq] at htail
        refine htail.trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : δ ^ 2 * (δ * (#K : ℝ)) ≤ δ ^ 2 * (#S : ℝ) :=
          mul_le_mul_of_nonneg_left hbig (sq_nonneg δ)
        linarith
      · rw [sum_empty]; positivity
    calc (∑ ψ ∈ allBad, W ψ)
        ≤ ∑ c : Fin L, ∑ ψ ∈ Phat.powerset.biUnion (badQ c), W ψ :=
          sum_biUnion_le_nonneg hW0
      _ ≤ ∑ c : Fin L, ∑ Q ∈ Phat.powerset, ∑ ψ ∈ badQ c Q, W ψ :=
          sum_le_sum fun c _ ↦ sum_biUnion_le_nonneg hW0
      _ ≤ ∑ _c : Fin L, ∑ _Q ∈ Phat.powerset, 2 * Real.exp (-(δ ^ 3 * (#K : ℝ) / 2)) :=
          sum_le_sum fun c _ ↦ sum_le_sum fun Q _ ↦ hterm c Q
      _ = (2 : ℝ) * (L : ℝ) * (2 : ℝ) ^ #Phat * Real.exp (-(δ ^ 3 * (#K : ℝ) / 2)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, card_powerset, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ < 1 := union_bound_lt_one hcard
  have hex : ∃ ψ : K → Fin L, ψ ∉ allBad := by
    by_contra hall; push Not at hall
    have hEq : allBad = univ := eq_univ_iff_forall.mpr hall
    rw [hEq, hW_sum] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨ψ, hψ⟩ := hex
  refine ⟨fun e ↦ if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩, fun c ↦ ?_⟩
  rw [isPolyadRegular_one_iff]
  intro Q hQ hpos hbig
  set S : Finset K := univ.filter fun e ↦ e.val ∈ polyadSupportedCliques P₁ j Q
  have hKQ_sub : polyadSupportedCliques P₁ j Q ⊆ K := polyadSupportedCliques_mono hQ
  have hcardS : #S = #(polyadSupportedCliques P₁ j Q) := by
    refine card_bij (fun e _ ↦ e.val) (fun _ h ↦ (mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦
        ⟨⟨e, hKQ_sub he⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  have hnot_bad : ψ ∉ badQ c Q := fun h ↦
    hψ (mem_biUnion.mpr ⟨c, mem_univ c, mem_biUnion.mpr ⟨Q, mem_powerset.mpr hQ, h⟩⟩)
  have hbigS : δ * (#K : ℝ) ≤ (#S : ℝ) := by rwa [hcardS]
  dsimp only [badQ] at hnot_bad
  rw [show (univ.filter fun e : K ↦ e.val ∈ polyadSupportedCliques P₁ j Q) = S from rfl] at hnot_bad
  simp only [hbigS, ite_true, mem_filter, mem_univ, true_and, not_le] at hnot_bad
  have hcount : (∑ e ∈ S, if ψ e = c then (1 : ℝ) else 0) =
      (#((K.filter fun e ↦ (if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩) = c) ∩
        polyadSupportedCliques P₁ j Q) : ℝ) := by
    rw [sum_boole]
    congr 1
    refine card_bij (fun e _ ↦ e.val)
      (fun e he ↦ by
        rcases mem_filter.mp he with ⟨heS, hψc⟩
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨e.property, by simp [e.property, hψc]⟩,
            (mem_filter.mp heS).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
    rcases mem_inter.mp he with ⟨he1, he2⟩
    rcases mem_filter.mp he1 with ⟨heK, hψc⟩
    refine ⟨⟨e, heK⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he2⟩, by simpa [heK] using hψc⟩,
      rfl⟩
  have hsum_rew : (∑ e ∈ S, ((if ψ e = c then (1 : ℝ) else 0) - 1 / (L : ℝ))) =
      (#((K.filter fun e ↦ (if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩) = c) ∩
        polyadSupportedCliques P₁ j Q) : ℝ) -
      (1 / (L : ℝ)) * (#(polyadSupportedCliques P₁ j Q) : ℝ) := by
    rw [sum_sub_distrib, hcount, sum_const, nsmul_eq_mul, hcardS, mul_comm]
  rw [hsum_rew] at hnot_bad
  have hposR : (0 : ℝ) < (#(polyadSupportedCliques P₁ j Q) : ℝ) := Nat.cast_pos.mpr hpos
  have hle : |(#((K.filter fun e ↦ (if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩) = c) ∩
      polyadSupportedCliques P₁ j Q) : ℝ) -
      (1 / (L : ℝ)) * (#(polyadSupportedCliques P₁ j Q) : ℝ)| ≤
      δ * (#(polyadSupportedCliques P₁ j Q) : ℝ) := by rw [hcardS] at hnot_bad; exact hnot_bad.le
  rw [show (#((K.filter fun e ↦ (if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩) = c) ∩
      polyadSupportedCliques P₁ j Q) : ℝ) / (#(polyadSupportedCliques P₁ j Q) : ℝ) -
      1 / (L : ℝ) =
      ((#((K.filter fun e ↦ (if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩) = c) ∩
        polyadSupportedCliques P₁ j Q) : ℝ) -
        (1 / (L : ℝ)) * (#(polyadSupportedCliques P₁ j Q) : ℝ)) /
        (#(polyadSupportedCliques P₁ j Q) : ℝ) by field_simp [hposR.ne'],
    abs_div, abs_of_pos hposR, div_le_iff₀ hposR]
  exact hle

/-- Markov-kernel adjustment theorem: given a `q`-coloring `χ` whose color classes are
`(ε_reg, 1)`-self-regular on `Qhat`, and a target assignment `π : Fin L → Fin q` with counts
`m b = #{c | π c = b}` and frequencies `r b = m b / L`, there exists an `L`-coloring `φ` of
`K = polyadSupportedCliques P₁ j Qhat` whose cells are `(δ', 1 / L, 1)`-regular on `Qhat`
(`δ' = max δ (q * ε_reg + ε_h)`) and whose disagreement with `χ` via `π` is at most
`((1 / 2) * ∑ b, |d b - r b| + ε_h) * #K`. -/
theorem exists_adjusted_regular_coloring {P₁ : Finpartition (univ : Finset V)} {j q L : ℕ}
    (hq : 1 ≤ q) (hL : 1 ≤ L) {Qhat : Finset (Finset V)}
    (χ : Finset V → Fin q) (π : Fin L → Fin q)
    {ε_reg ε_h δ : ℝ} (hε_reg : 0 ≤ ε_reg) (hε_h0 : 0 < ε_h) (hε_h1 : ε_h ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hreg_χ : ∀ b : Fin q,
      IsPolyadSelfRegular P₁ j ε_reg 1
        ((polyadSupportedCliques P₁ j Qhat).filter fun e ↦ χ e = b) Qhat)
    (hcard : (1 : ℝ) + ((L + 1 : ℕ) : ℝ) + (#Qhat : ℝ) <
      ε_h ^ 2 * δ * (#(polyadSupportedCliques P₁ j Qhat) : ℝ) / 2) :
    let K := polyadSupportedCliques P₁ j Qhat
    let d : Fin q → ℝ := fun b ↦ (#(K.filter fun e ↦ χ e = b) : ℝ) / (#K : ℝ)
    let r : Fin q → ℝ := fun b ↦ (#(univ.filter fun c : Fin L ↦ π c = b) : ℝ) / (L : ℝ)
    ∃ φ : Finset V → Fin L,
      (∀ c : Fin L, IsPolyadRegular P₁ j (max δ ((q : ℝ) * ε_reg + ε_h)) (1 / (L : ℝ)) 1
        (K.filter fun e ↦ φ e = c) Qhat) ∧
      (#(K.filter fun e ↦ π (φ e) ≠ χ e) : ℝ) ≤
        ((1 / 2 : ℝ) * (∑ b : Fin q, |d b - r b|) + ε_h) * (#K : ℝ) := by
  classical
  dsimp only
  set K := polyadSupportedCliques P₁ j Qhat
  have hKpos_nat : 0 < #K := by
    by_contra h0; push Not at h0
    have hK0 : #K = 0 := by omega
    rw [hK0] at hcard; norm_num at hcard
    have : (0 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) + (#Qhat : ℝ) := by positivity
    linarith
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hKpos_nat
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set d : Fin q → ℝ := fun b ↦ (#(K.filter fun e ↦ χ e = b) : ℝ) / (#K : ℝ)
  set m : Fin q → ℕ := fun b ↦ #(univ.filter fun c : Fin L ↦ π c = b)
  set r : Fin q → ℝ := fun b ↦ (m b : ℝ) / (L : ℝ)
  have hd0 : ∀ b, 0 ≤ d b := fun _ ↦ by positivity
  have hr0 : ∀ b, 0 ≤ r b := fun _ ↦ by positivity
  have hd_sum : (∑ b : Fin q, d b) = 1 := by
    rw [← sum_div, ← Nat.cast_sum]
    have hpart : (∑ b : Fin q, #(K.filter fun e ↦ χ e = b)) = #K := by
      rw [← card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun e h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2))]
      congr 1; ext e; simp
    rw [hpart, div_self hKpos.ne']
  have hr_sum : (∑ b : Fin q, r b) = 1 := by
    rw [← sum_div, ← Nat.cast_sum]
    have hpart : (∑ b : Fin q, m b) = L := by
      rw [← card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun c h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2))]
      have : ((univ : Finset (Fin q)).biUnion fun b ↦ univ.filter fun c : Fin L ↦ π c = b) =
          univ := by ext c; simp
      rw [this, card_univ, Fintype.card_fin]
    rw [hpart, div_self hLpos.ne']
  have hsum_eq : (∑ b : Fin q, d b) = ∑ b : Fin q, r b := hd_sum.trans hr_sum.symm
  let μ : K → Fin L → ℝ := fun e c ↦
    if m (π c) = 0 then 0 else couplingKernel d r (χ e.val) (π c) / (m (π c) : ℝ)
  have hμ0 : ∀ e c, 0 ≤ μ e c := fun e c ↦ by
    simp only [μ]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (couplingKernel_nonneg hd0 hr0 _ _) (Nat.cast_nonneg _)
  have hsum_fiber : ∀ (e : K) (b : Fin q),
      (∑ c ∈ univ.filter (fun c : Fin L ↦ π c = b), μ e c) =
        couplingKernel d r (χ e.val) b := fun e b ↦ by
    by_cases hmb : m b = 0
    · have hemp : univ.filter (fun c : Fin L ↦ π c = b) = ∅ := card_eq_zero.mp hmb
      rw [hemp, sum_empty]
      have hde_pos : 0 < d (χ e.val) :=
        div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨e.val, mem_filter.mpr ⟨e.property, rfl⟩⟩)) hKpos
      exact (couplingKernel_eq_zero_of_target_zero hd0 hsum_eq hde_pos (by simp [r, hmb])).symm
    · have hmb_pos : (0 : ℝ) < (m b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmb)
      have hconst : ∀ c ∈ univ.filter (fun c : Fin L ↦ π c = b),
          μ e c = couplingKernel d r (χ e.val) b / (m b : ℝ) := fun c hc ↦ by
        simp [μ, (mem_filter.mp hc).2, hmb]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
        show #(univ.filter fun c : Fin L ↦ π c = b) = m b from rfl,
        mul_div_cancel₀ _ hmb_pos.ne']
  have hμ1 : ∀ e : K, (∑ c : Fin L, μ e c) = 1 := fun e ↦ by
    have hpart : (univ : Finset (Fin L)) =
        (univ : Finset (Fin q)).biUnion fun b ↦ univ.filter fun c : Fin L ↦ π c = b := by
      ext c; simp
    have hdisj : ((univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
        fun b ↦ univ.filter fun c : Fin L ↦ π c = b := fun b₁ _ b₂ _ hne ↦
      Finset.disjoint_left.mpr fun c h₁ h₂ ↦ hne ((mem_filter.mp h₁).2.symm.trans
        (mem_filter.mp h₂).2)
    rw [hpart, sum_biUnion hdisj]
    simp_rw [hsum_fiber e]
    exact sum_couplingKernel hr0 (χ e.val)
  let W : (K → Fin L) → ℝ := fun ψ ↦ ∏ e : K, μ e (ψ e)
  have hW_sum : (∑ ψ : K → Fin L, W ψ) = 1 := by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun e _ ↦ hμ1 e
  have hW0 : ∀ ψ, 0 ≤ W ψ := fun ψ ↦ prod_nonneg fun e _ ↦ hμ0 e (ψ e)
  let badQ (c : Fin L) (Q : Finset (Finset V)) : Finset (K → Fin L) :=
    let S : Finset K := univ.filter fun e ↦ e.val ∈ polyadSupportedCliques P₁ j Q
    if δ * (#K : ℝ) ≤ (#S : ℝ) then
      univ.filter fun ψ ↦
        ε_h * (#S : ℝ) ≤ |∑ e ∈ S, ((if ψ e = c then (1 : ℝ) else 0) - μ e c)|
    else ∅
  let p_mis : K → ℝ := fun e ↦ ∑ c ∈ univ.filter (fun c : Fin L ↦ π c ≠ χ e.val), μ e c
  let badMis : Finset (K → Fin L) :=
    univ.filter fun ψ ↦
      ε_h * (#K : ℝ) ≤ |∑ e : K, ((if π (ψ e) ≠ χ e.val then (1 : ℝ) else 0) - p_mis e)|
  let allBadQ : Finset (K → Fin L) :=
    badMis ∪ (univ : Finset (Fin L)).biUnion fun c ↦ Qhat.powerset.biUnion fun Q ↦ badQ c Q
  have hbad_lt : (∑ ψ ∈ allBadQ, W ψ) < 1 := by
    have htermQ : ∀ (c : Fin L) (Q : Finset (Finset V)),
        (∑ ψ ∈ badQ c Q, W ψ) ≤ 2 * Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) := fun c Q ↦ by
      simp only [badQ]
      set S : Finset K := univ.filter fun e ↦ e.val ∈ polyadSupportedCliques P₁ j Q
      split_ifs with hbig
      · have htail := prod_hoeffding_tail μ hμ0 hμ1 (fun _ b ↦ b = c) S hε_h0 hε_h1
        dsimp only at htail
        have hp_eq : ∀ e : K, (∑ b ∈ univ.filter (fun b : Fin L ↦ b = c), μ e b) = μ e c :=
          fun _ ↦ by simp [filter_eq']
        simp_rw [hp_eq] at htail
        refine htail.trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : ε_h ^ 2 * (δ * (#K : ℝ)) ≤ ε_h ^ 2 * (#S : ℝ) :=
          mul_le_mul_of_nonneg_left hbig (sq_nonneg ε_h)
        linarith
      · rw [sum_empty]; positivity
    have htermM : (∑ ψ ∈ badMis, W ψ) ≤ 2 * Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) := by
      have htail := prod_hoeffding_tail μ hμ0 hμ1 (fun e c ↦ π c ≠ χ e.val) univ hε_h0 hε_h1
      dsimp only at htail
      have hcard_u : (#(univ : Finset K) : ℝ) = (#K : ℝ) := by rw [card_univ, Fintype.card_coe]
      rw [hcard_u] at htail
      refine htail.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have : ε_h ^ 2 * δ * (#K : ℝ) ≤ ε_h ^ 2 * (#K : ℝ) := by
        have : 0 ≤ ε_h ^ 2 * (#K : ℝ) := by positivity
        nlinarith
      linarith
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ #Qhat := one_le_pow₀ (by norm_num)
    calc (∑ ψ ∈ allBadQ, W ψ)
        ≤ (∑ ψ ∈ badMis, W ψ) +
          ∑ ψ ∈ (univ : Finset (Fin L)).biUnion (fun c ↦ Qhat.powerset.biUnion (badQ c)), W ψ :=
          sum_union_le_nonneg hW0
      _ ≤ 2 * Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) +
          ∑ c : Fin L, ∑ Q ∈ Qhat.powerset, ∑ ψ ∈ badQ c Q, W ψ :=
          add_le_add htermM <|
            (sum_biUnion_le_nonneg hW0).trans
              (sum_le_sum fun c _ ↦ sum_biUnion_le_nonneg hW0)
      _ ≤ 2 * Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) +
          ∑ _c : Fin L, ∑ _Q ∈ Qhat.powerset,
            2 * Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) :=
          add_le_add le_rfl (sum_le_sum fun c _ ↦ sum_le_sum fun Q _ ↦ htermQ c Q)
      _ = (2 : ℝ) * (1 + (L : ℝ) * (2 : ℝ) ^ #Qhat) *
            Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, card_powerset, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ ≤ (2 : ℝ) * ((L + 1 : ℕ) : ℝ) * (2 : ℝ) ^ #Qhat *
            Real.exp (-(ε_h ^ 2 * δ * (#K : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          push_cast
          nlinarith
      _ < 1 := union_bound_lt_one hcard
  have hex : ∃ ψ : K → Fin L, ψ ∉ allBadQ := by
    by_contra hall; push Not at hall
    have hEq : allBadQ = univ := eq_univ_iff_forall.mpr hall
    rw [hEq, hW_sum] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨ψ, hψ⟩ := hex
  set φ : Finset V → Fin L := fun e ↦ if he : e ∈ K then ψ ⟨e, he⟩ else ⟨0, hL⟩
  refine ⟨φ, ?_, ?_⟩
  · intro c
    rw [isPolyadRegular_one_iff]
    intro Q hQ hpos hbig
    set δ' := max δ ((q : ℝ) * ε_reg + ε_h)
    have hδ_le : δ ≤ δ' := le_max_left _ _
    have hbigδ : δ * (#K : ℝ) ≤ (#(polyadSupportedCliques P₁ j Q) : ℝ) :=
      (mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg _)).trans hbig
    set S : Finset K := univ.filter fun e ↦ e.val ∈ polyadSupportedCliques P₁ j Q
    have hKQ_sub : polyadSupportedCliques P₁ j Q ⊆ K := polyadSupportedCliques_mono hQ
    have hcardS : #S = #(polyadSupportedCliques P₁ j Q) :=
      card_bij (fun e _ ↦ e.val) (fun _ h ↦ (mem_filter.mp h).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦
          ⟨⟨e, hKQ_sub he⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    have hnot_bad : ψ ∉ badQ c Q := fun h ↦
      hψ (mem_union_right _ (mem_biUnion.mpr ⟨c, mem_univ c,
        mem_biUnion.mpr ⟨Q, mem_powerset.mpr hQ, h⟩⟩))
    have hbigS : δ * (#K : ℝ) ≤ (#S : ℝ) := by rwa [hcardS]
    dsimp only [badQ] at hnot_bad
    rw [show (univ.filter fun e : K ↦ e.val ∈ polyadSupportedCliques P₁ j Q) =
        S from rfl] at hnot_bad
    simp only [hbigS, ite_true, mem_filter, mem_univ, true_and, not_le] at hnot_bad
    have hm_pos_c : 0 < m (π c) := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, rfl⟩⟩
    have hm_ne_c : m (π c) ≠ 0 := hm_pos_c.ne'
    have hμ_sum : (∑ e ∈ S, μ e c) =
        ∑ b : Fin q, (#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) *
          (couplingKernel d r b (π c) / (m (π c) : ℝ)) := by
      have hpartS : S = (univ : Finset (Fin q)).biUnion fun b ↦ S.filter fun e ↦ χ e.val = b := by
        ext e; simp
      have hdisjS : ((univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
          fun b ↦ S.filter fun e ↦ χ e.val = b := fun b₁ _ b₂ _ hne ↦
        Finset.disjoint_left.mpr fun e h₁ h₂ ↦
          hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
      rw [hpartS, sum_biUnion hdisjS]
      refine sum_congr rfl fun b _ ↦ ?_
      have hconst : ∀ e ∈ S.filter (fun e ↦ χ e.val = b),
          μ e c = couplingKernel d r b (π c) / (m (π c) : ℝ) := fun e he ↦ by
        simp [μ, (mem_filter.mp he).2, hm_ne_c]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      congr 1
      have hcard_b : #(S.filter fun e ↦ χ e.val = b) =
          #((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) := by
        refine card_bij (fun e _ ↦ e.val)
          (fun e he ↦ by
            rcases mem_filter.mp he with ⟨heS, hχ⟩
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨e.property, hχ⟩, (mem_filter.mp heS).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
        rcases mem_inter.mp he with ⟨he1, he2⟩
        rcases mem_filter.mp he1 with ⟨heK, hχ⟩
        exact ⟨⟨e, heK⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he2⟩, hχ⟩, rfl⟩
      exact_mod_cast hcard_b
    have htarget : (∑ b : Fin q, d b * (couplingKernel d r b (π c) / (m (π c) : ℝ))) =
        1 / (L : ℝ) := by
      have hm_posR : (0 : ℝ) < (m (π c) : ℝ) := Nat.cast_pos.mpr hm_pos_c
      simp_rw [mul_div_assoc', ← sum_div, sum_mul_couplingKernel hr0 hsum_eq (π c)]
      simp only [r]
      rw [div_div, mul_comm (L : ℝ), ← div_div, div_self hm_posR.ne']
    have hker_le1 : ∀ b : Fin q, 0 ≤ couplingKernel d r b (π c) / (m (π c) : ℝ) ∧
        couplingKernel d r b (π c) / (m (π c) : ℝ) ≤ 1 := fun b ↦ by
      have hck_le1 : couplingKernel d r b (π c) ≤ 1 := by
        calc couplingKernel d r b (π c)
            ≤ ∑ b' : Fin q, couplingKernel d r b b' :=
              single_le_sum (fun b' _ ↦ couplingKernel_nonneg hd0 hr0 b b') (mem_univ (π c))
          _ = 1 := sum_couplingKernel hr0 b
      have hm_ge1 : (1 : ℝ) ≤ (m (π c) : ℝ) := by exact_mod_cast hm_pos_c
      exact ⟨div_nonneg (couplingKernel_nonneg hd0 hr0 _ _) (by linarith),
        (div_le_one (by linarith)).mpr (hck_le1.trans hm_ge1)⟩
    have hmean_err : |∑ e ∈ S, μ e c - (1 / (L : ℝ)) * (#S : ℝ)| ≤
        ((q : ℝ) * ε_reg) * (#S : ℝ) := by
      rw [hμ_sum, ← htarget, sum_mul, ← sum_sub_distrib]
      calc |∑ b : Fin q, ((#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) *
              (couplingKernel d r b (π c) / (m (π c) : ℝ)) -
            d b * (couplingKernel d r b (π c) / (m (π c) : ℝ)) * (#S : ℝ))|
          ≤ ∑ b : Fin q, |(#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) -
              d b * (#S : ℝ)| * (couplingKernel d r b (π c) / (m (π c) : ℝ)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
            have hfac : (#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) *
                (couplingKernel d r b (π c) / (m (π c) : ℝ)) -
              d b * (couplingKernel d r b (π c) / (m (π c) : ℝ)) * (#S : ℝ) =
              ((#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) -
                d b * (#S : ℝ)) * (couplingKernel d r b (π c) / (m (π c) : ℝ)) := by ring
            rw [hfac, abs_mul, abs_of_nonneg (hker_le1 b).1]
        _ ≤ ∑ _b : Fin q, ε_reg * (#S : ℝ) := by
            refine sum_le_sum fun b _ ↦ ?_
            have hreg_b := isPolyadRegular_one_iff.mp (isPolyadSelfRegular_iff.mp (hreg_χ b))
              Q hQ hpos
            have hε_le : ε_reg ≤ δ' := by
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
              have : ε_reg ≤ (q : ℝ) * ε_reg + ε_h := by nlinarith
              exact this.trans (le_max_right _ _)
            have hbig_b : ε_reg * (#K : ℝ) ≤ (#(polyadSupportedCliques P₁ j Q) : ℝ) :=
              (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg _)).trans hbig
            have hdev := hreg_b hbig_b
            have hsubK : (K.filter fun e ↦ χ e = b) ∩ K = K.filter fun e ↦ χ e = b :=
              inter_eq_left.mpr (filter_subset _ _)
            rw [hsubK] at hdev
            have hposS : (0 : ℝ) < (#S : ℝ) := by rw [hcardS]; exact Nat.cast_pos.mpr hpos
            rw [← hcardS] at hdev
            have hdiv_eq : (#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) /
                  (#S : ℝ) - d b =
                ((#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) -
                  d b * (#S : ℝ)) / (#S : ℝ) := by
              rw [sub_div, mul_div_cancel_right₀ _ hposS.ne']
            rw [hdiv_eq, abs_div, abs_of_pos hposS, div_le_iff₀ hposS] at hdev
            calc |(#((K.filter fun e ↦ χ e = b) ∩ polyadSupportedCliques P₁ j Q) : ℝ) -
                    d b * (#S : ℝ)| * (couplingKernel d r b (π c) / (m (π c) : ℝ))
                ≤ (ε_reg * (#S : ℝ)) * 1 :=
                  mul_le_mul hdev (hker_le1 b).2 (hker_le1 b).1 (by positivity)
              _ = ε_reg * (#S : ℝ) := mul_one _
        _ = ((q : ℝ) * ε_reg) * (#S : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    set n_c : ℝ := (#((K.filter fun e ↦ φ e = c) ∩ polyadSupportedCliques P₁ j Q) : ℝ)
    have hcount : (∑ e ∈ S, if ψ e = c then (1 : ℝ) else 0) = n_c := by
      rw [sum_boole]
      congr 1
      refine card_bij (fun e _ ↦ e.val)
        (fun e he ↦ by
          rcases mem_filter.mp he with ⟨heS, hψc⟩
          exact mem_inter.mpr ⟨mem_filter.mpr ⟨e.property, by simp [φ, e.property, hψc]⟩,
            (mem_filter.mp heS).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
      rcases mem_inter.mp he with ⟨he1, he2⟩
      rcases mem_filter.mp he1 with ⟨heK, hψc⟩
      exact ⟨⟨e, heK⟩, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he2⟩,
        by simpa [φ, heK] using hψc⟩, rfl⟩
    have htot : |n_c - (1 / (L : ℝ)) * (#S : ℝ)| ≤ δ' * (#S : ℝ) := by
      have htri : |n_c - (1 / (L : ℝ)) * (#S : ℝ)| ≤
          |∑ e ∈ S, ((if ψ e = c then (1 : ℝ) else 0) - μ e c)| +
            |∑ e ∈ S, μ e c - (1 / (L : ℝ)) * (#S : ℝ)| := by
        rw [sum_sub_distrib, hcount]
        exact abs_sub_le _ _ _
      have hle_δ' : (q : ℝ) * ε_reg + ε_h ≤ δ' := le_max_right _ _
      calc _ ≤ ε_h * (#S : ℝ) + ((q : ℝ) * ε_reg) * (#S : ℝ) :=
            htri.trans (add_le_add hnot_bad.le hmean_err)
        _ = ((q : ℝ) * ε_reg + ε_h) * (#S : ℝ) := by ring
        _ ≤ δ' * (#S : ℝ) := mul_le_mul_of_nonneg_right hle_δ' (Nat.cast_nonneg _)
    have hposR : (0 : ℝ) < (#(polyadSupportedCliques P₁ j Q) : ℝ) := Nat.cast_pos.mpr hpos
    change |n_c / (#(polyadSupportedCliques P₁ j Q) : ℝ) - 1 / (L : ℝ)| ≤ δ'
    rw [show n_c / (#(polyadSupportedCliques P₁ j Q) : ℝ) - 1 / (L : ℝ) =
        (n_c - (1 / (L : ℝ)) * (#(polyadSupportedCliques P₁ j Q) : ℝ)) /
          (#(polyadSupportedCliques P₁ j Q) : ℝ) by
        rw [sub_div, mul_div_cancel_right₀ _ hposR.ne'],
      abs_div, abs_of_pos hposR, div_le_iff₀ hposR, ← hcardS]
    exact htot
  · have hnot_mis : ψ ∉ badMis := fun h ↦ hψ (mem_union_left _ h)
    simp only [badMis, mem_filter, mem_univ, true_and, not_le] at hnot_mis
    have hpmis_eq : ∀ e : K, p_mis e = 1 - couplingKernel d r (χ e.val) (χ e.val) := fun e ↦ by
      have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin L))
        (fun c : Fin L ↦ π c = χ e.val) (f := μ e)
      rw [hμ1 e, hsum_fiber e (χ e.val)] at hsplit
      simp only [p_mis]; linarith
    have hsum_pmis : (∑ e : K, p_mis e) =
        ((1 / 2 : ℝ) * ∑ b : Fin q, |d b - r b|) * (#K : ℝ) := by
      simp_rw [hpmis_eq]
      have hpartK : (univ : Finset K) =
          (univ : Finset (Fin q)).biUnion fun b ↦ univ.filter fun e : K ↦ χ e.val = b := by
        ext e; simp
      have hdisjK : ((univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
          fun b ↦ univ.filter fun e : K ↦ χ e.val = b := fun b₁ _ b₂ _ hne ↦
        Finset.disjoint_left.mpr fun e h₁ h₂ ↦ hne ((mem_filter.mp h₁).2.symm.trans
          (mem_filter.mp h₂).2)
      rw [hpartK, sum_biUnion hdisjK]
      have hterm : ∀ b : Fin q,
          (∑ e ∈ univ.filter (fun e : K ↦ χ e.val = b),
            (1 - couplingKernel d r (χ e.val) (χ e.val))) =
          d b * (1 - couplingKernel d r b b) * (#K : ℝ) := fun b ↦ by
        have hconst : ∀ e ∈ univ.filter (fun e : K ↦ χ e.val = b),
            1 - couplingKernel d r (χ e.val) (χ e.val) = 1 - couplingKernel d r b b := fun e he ↦ by
          rw [(mem_filter.mp he).2]
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
        have hcard_b : #(univ.filter fun e : K ↦ χ e.val = b) = #(K.filter fun e ↦ χ e = b) :=
          card_bij (fun e _ ↦ e.val)
            (fun e he ↦ mem_filter.mpr ⟨e.property, (mem_filter.mp he).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ ⟨⟨e, (mem_filter.mp he).1⟩, mem_filter.mpr ⟨mem_univ _,
              (mem_filter.mp he).2⟩, rfl⟩)
        rw [hcard_b]
        simp only [d]
        rw [div_mul_eq_mul_div, mul_comm, div_mul_cancel₀ _ hKpos.ne']
      simp_rw [hterm, ← sum_mul, sum_couplingKernel_mismatch hr0 hsum_eq]
    have hcount_mis : (∑ e : K, if π (ψ e) ≠ χ e.val then (1 : ℝ) else 0) =
        (#(K.filter fun e ↦ π (φ e) ≠ χ e) : ℝ) := by
      rw [sum_boole]
      congr 1
      refine card_bij (fun e _ ↦ e.val)
        (fun e he ↦ mem_filter.mpr ⟨e.property, by simpa [φ, e.property] using
            (mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun e he ↦ ?_
      rcases mem_filter.mp he with ⟨heK, hne⟩
      exact ⟨⟨e, heK⟩, mem_filter.mpr ⟨mem_univ _, by simpa [φ, heK] using hne⟩, rfl⟩
    rw [sum_sub_distrib, hcount_mis, hsum_pmis] at hnot_mis
    have hhi := (abs_le.mp hnot_mis.le).2
    linarith

end MarkovHoeffding

end TauCeti
