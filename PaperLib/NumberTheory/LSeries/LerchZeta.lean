module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# The Lerch Zeta Function

This module defines the canonical two-parameter Lerch zeta function `lerchZeta` corresponding to
$$\phi(\alpha, \beta; s) = \sum_{n=0}^{\infty} \frac{e^{2\pi i n \alpha}}{(n + \beta)^s}$$
for $\alpha \in \mathbb{R}$, $\beta > 0$, and $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$,
meromorphically/analytically continued across the vertical line $\mathrm{Re}(s) = 1$:
- when $\alpha \in \mathbb{Z}$, `lerchZeta α β s` reduces to `HurwitzZeta.hurwitzZeta` (shifted by
  the initial $\lceil \beta - 1 \rceil_+$ terms when $\beta > 1$), hence is meromorphic on
  $\mathbb{C}$ with a simple pole of residue $1$ at $s = 1$;
- when $\alpha \notin \mathbb{Z}$, `lerchZeta α β s` is defined on $\{s : \mathrm{Re}(s) > 0\}$ by
  the absolutely convergent Abel summation-by-parts series, yielding holomorphy and continuity on
  all of $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$.

## Main declarations

- `hasSum_hurwitzZeta_Ioc_of_one_lt_re`: unified Dirichlet series for `HurwitzZeta.hurwitzZeta`
  valid for all $\beta \in (0, 1]$ (including $\beta = 1$) and $\mathrm{Re}(s) > 1$.
- `lerchExpSum`, `norm_lerchExpSum_le`: geometric partial sum
  $S_\alpha(N) = \sum_{k=0}^{N-1} e^{2\pi i k \alpha}$ and bound for $\alpha \notin \mathbb{Z}$.
- `lerchZeta`: canonical Lerch zeta function $\phi(\alpha, \beta; s)$ with explicit domain guards,
  `lerchZeta_add_intCast`, `lerchZeta_add_one`, and `lerchZeta_beta_add_one`.
- `hasSum_lerchZeta_of_one_lt_re`, `lerchZeta_eq_tsum_of_one_lt_re`: exact Dirichlet series on
  $\mathrm{Re}(s) > 1$ for all $\alpha \in \mathbb{R}$ and $\beta > 0$.
- `lerchZeta_int_eq_hurwitzZeta`, `lerchZeta_zero_eq_hurwitzZeta`, `lerchZeta_one_eq_hurwitzZeta`,
  `lerchZeta_one_one_eq_riemannZeta`, `lerchZeta_zero_one_eq_riemannZeta`, `lerchZeta_half_one_one`:
  specializations to Hurwitz/Riemann zeta and witness $\phi(1/2, 1; 1) = \log 2$.
- `differentiableOn_lerchZeta_of_not_int`, `continuousOn_lerchZeta_of_not_int`,
  `continuous_lerchZeta_one_add_mul_I_of_not_int`, `differentiableOn_lerchZeta`,
  `continuousOn_lerchZeta`: holomorphy and continuity on the right half-plane.
- `tendsto_integral_norm_lerchZeta_Ioi_one`, `tendsto_integral_norm_hurwitzZeta_Ioi_one`,
  `lintegral_enorm_hurwitzZeta_Icc_eq_top`, `lintegral_enorm_lerchZeta_Icc_eq_top`,
  `le_lintegral_enorm_lerchZeta_one_of_forall_gt_one`: short-interval $L^1$ boundary limit, pole
  divergence in `ℝ≥0∞`, and unconditional lower-bound transfer to $\mathrm{Re}(s) = 1$.
-/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral PaperLib.DirichletEta
open scoped Topology ENNReal

section HurwitzDirichlet

/-- Unified Dirichlet series for `HurwitzZeta.hurwitzZeta` valid for all $\beta \in (0, 1]$
(including $\beta = 1$) and all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$. -/
theorem hasSum_hurwitzZeta_Ioc_of_one_lt_re {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n + β : ℝ) : ℂ) ^ s)
      (HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s) :=
  (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hβ.1.le, hβ.2⟩ hs).congr_fun fun _ ↦ by
    push_cast; rfl

end HurwitzDirichlet

section Definition

/-- Geometric partial sum $S_\alpha(N) = \sum_{k=0}^{N-1} e^{2\pi i k \alpha}$. -/
noncomputable def lerchExpSum (α : ℝ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range N, Complex.exp (2 * (π : ℂ) * I * (α : ℂ)) ^ k

/-- Definitional unfolding of `lerchExpSum`. -/
theorem lerchExpSum_def (α : ℝ) (N : ℕ) :
    lerchExpSum α N = ∑ k ∈ Finset.range N, Complex.exp (2 * (π : ℂ) * I * (α : ℂ)) ^ k := by
  rw [lerchExpSum]

@[simp, grind =] theorem lerchExpSum_zero (α : ℝ) : lerchExpSum α 0 = 0 := by simp [lerchExpSum]

@[simp, grind =] theorem lerchExpSum_one (α : ℝ) : lerchExpSum α 1 = 1 := by simp [lerchExpSum]

@[simp, grind =] theorem lerchExpSum_add_intCast (α : ℝ) (k : ℤ) (N : ℕ) :
    lerchExpSum (α + (k : ℝ)) N = lerchExpSum α N := by
  simp only [lerchExpSum]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ j) ?_
  rw [show 2 * (π : ℂ) * I * ((α + (k : ℝ) : ℝ) : ℂ) =
      2 * (π : ℂ) * I * (α : ℂ) + (k : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =] theorem lerchExpSum_add_one (α : ℝ) (N : ℕ) :
    lerchExpSum (α + 1) N = lerchExpSum α N := by simpa using lerchExpSum_add_intCast α 1 N

private lemma exp_two_pi_I_mul_ne_one_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    Complex.exp (2 * (π : ℂ) * I * (α : ℂ)) ≠ 1 := by
  intro h; rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
  have h2pi : (2 : ℂ) * (π : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hαC : (α : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hk)
  exact hα k (by exact_mod_cast hαC)

private lemma lerchExpSum_eq_geom {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) (N : ℕ) :
    lerchExpSum α N = (1 - Complex.exp (2 * (π : ℂ) * I * (α : ℂ)) ^ N) /
        (1 - Complex.exp (2 * (π : ℂ) * I * (α : ℂ))) := by
  have hζ := exp_two_pi_I_mul_ne_one_of_not_int hα
  rw [lerchExpSum, geom_sum_eq hζ N]
  field_simp [sub_ne_zero.mpr hζ, sub_ne_zero.mpr hζ.symm]; ring

/-- Uniform bound $\|S_\alpha(N)\| \le 2 / \|1 - e^{2\pi i \alpha}\|$ for non-integer $\alpha$. -/
theorem norm_lerchExpSum_le {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) (N : ℕ) :
    ‖lerchExpSum α N‖ ≤ 2 / ‖1 - Complex.exp (2 * (π : ℂ) * I * (α : ℂ))‖ := by
  rw [lerchExpSum_eq_geom hα N, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖1 - Complex.exp (2 * (π : ℂ) * I * (α : ℂ)) ^ N‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * (π : ℂ) * I * (α : ℂ)) ^ N‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, norm_pow, Complex.norm_exp_two_pi_mul_I_mul_ofReal, one_pow]; norm_num

/-- The two-parameter Lerch zeta function $\phi(\alpha, \beta; s)$, continuing
$\sum_{n=0}^{\infty} e^{2\pi i n \alpha} (n + \beta)^{-s}$ to $\{s : \mathrm{Re}(s) > 0\}$
(and to $\mathbb{C}$ via `HurwitzZeta.hurwitzZeta` when $\alpha \in \mathbb{Z}$).
Returns `0` when $\beta \le 0$ or when $\alpha \notin \mathbb{Z}$ and $\mathrm{Re}(s) \le 0$. -/
noncomputable def lerchZeta (α β : ℝ) (s : ℂ) : ℂ :=
  if 0 < β then
    let _ := Classical.propDecidable
    if ∃ k : ℤ, α = k then
      let m : ℕ := Nat.ceil (β - 1)
      let β₀ : ℝ := β - (m : ℝ)
      HurwitzZeta.hurwitzZeta (β₀ : UnitAddCircle) s -
        ∑ k ∈ Finset.range m, (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s)
    else if 0 < s.re then
      ∑' n : ℕ, lerchExpSum α (n + 1) *
        ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))
    else 0
  else 0

/-- Definitional unfolding of `lerchZeta`. -/
theorem lerchZeta_def (α β : ℝ) (s : ℂ) :
    lerchZeta α β s =
      if 0 < β then
        let _ := Classical.propDecidable
        if ∃ k : ℤ, α = k then
          let m : ℕ := Nat.ceil (β - 1)
          let β₀ : ℝ := β - (m : ℝ)
          HurwitzZeta.hurwitzZeta (β₀ : UnitAddCircle) s -
            ∑ k ∈ Finset.range m, (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s)
        else if 0 < s.re then
          ∑' n : ℕ, lerchExpSum α (n + 1) *
            ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))
        else 0
      else 0 := by rw [lerchZeta]

/-- Domain guard: `lerchZeta α β s = 0` whenever $\beta \le 0$. -/
@[simp, grind =] theorem lerchZeta_of_nonpos (α : ℝ) {β : ℝ} (hβ : β ≤ 0) (s : ℂ) :
    lerchZeta α β s = 0 := by rw [lerchZeta_def, ite_eq_right (not_lt.mpr hβ)]

/-- Evaluation of `lerchZeta` when $\alpha \in \mathbb{Z}$ and $\beta > 0$. -/
theorem lerchZeta_of_int {α : ℝ} (hα : ∃ k : ℤ, α = k) {β : ℝ} (hβ : 0 < β) (s : ℂ) :
    lerchZeta α β s =
      HurwitzZeta.hurwitzZeta ((β - (Nat.ceil (β - 1) : ℝ) : ℝ) : UnitAddCircle) s -
        ∑ k ∈ Finset.range (Nat.ceil (β - 1)),
          (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ^ (-s) := by
  classical rw [lerchZeta_def, ite_eq_left hβ, ite_eq_left hα]

/-- Evaluation of `lerchZeta` when $\alpha \notin \mathbb{Z}$, $\beta > 0$, $\mathrm{Re}(s) > 0$. -/
theorem lerchZeta_of_not_int_of_re_pos {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) {β : ℝ} (hβ : 0 < β)
    {s : ℂ} (hs : 0 < s.re) :
    lerchZeta α β s = ∑' n : ℕ, lerchExpSum α (n + 1) *
      ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s)) := by
  classical
  rw [lerchZeta_def, ite_eq_left hβ, ite_eq_right (by push Not; exact hα), ite_eq_left hs]

/-- Domain guard: `lerchZeta α β s = 0` when $\alpha \notin \mathbb{Z}$, $\mathrm{Re}(s) \le 0$. -/
theorem lerchZeta_of_not_int_of_re_nonpos {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) (β : ℝ)
    {s : ℂ} (hs : s.re ≤ 0) : lerchZeta α β s = 0 := by
  classical
  by_cases hβ : 0 < β
  · rw [lerchZeta_def, ite_eq_left hβ, ite_eq_right (by push Not; exact hα),
      ite_eq_right (not_lt.mpr hs)]
  · exact lerchZeta_of_nonpos α (not_lt.mp hβ) s

private lemma sub_natCeil_sub_one_mem_Ioc {β : ℝ} (hβ : 0 < β) :
    β - (Nat.ceil (β - 1) : ℝ) ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, by linarith [Nat.le_ceil (β - 1)]⟩
  by_cases hle : β ≤ 1
  · simp [Nat.ceil_eq_zero.mpr (by linarith : β - 1 ≤ 0), hβ]
  · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ β - 1 by linarith)]

private lemma natCeil_of_add_one_eq_succ {β : ℝ} (hβ : 0 < β) :
    Nat.ceil ((β + 1) - 1) = Nat.ceil (β - 1) + 1 := by
  rw [add_sub_cancel_right]
  by_cases hle : β ≤ 1
  · rw [Nat.ceil_eq_zero.mpr (by linarith : β - 1 ≤ 0), zero_add]
    exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hle))
      (Nat.one_le_iff_ne_zero.mpr fun h ↦ by linarith [Nat.ceil_eq_zero.mp h])
  · push Not at hle; conv_lhs => rw [show β = (β - 1) + 1 by ring]
    exact Nat.ceil_add_one (by linarith)

end Definition

section AbelSummability

/-- Integral representation $x^{-s} - (x + 1)^{-s} = s \int_x^{x+1} u^{-(s+1)}\,du$ ($x > 0$). -/
theorem ofReal_cpow_neg_sub_add_one {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) =
      s * ∫ u : ℝ in x..(x + 1), (u : ℂ) ^ (-(s + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs; · simp
  have h0 : (0 : ℝ) ∉ uIcc x (x + 1) := by
    rw [uIcc_of_le (by linarith)]; intro hm; linarith [hm.1]
  rw [integral_cpow (Or.inr ⟨fun h ↦ hs (by linear_combination -h), h0⟩),
    show -(s + 1) + 1 = -s by ring]
  field_simp [hs]; ring

/-- Norm bound $\|x^{-s} - (x + 1)^{-s}\| \le \|s\| x^{-(\mathrm{Re}(s) + 1)}$ ($x > 0$,
$\mathrm{Re}(s) > 0$). -/
theorem norm_ofReal_cpow_neg_sub_add_one_le {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-(s.re + 1)) := by
  rw [ofReal_cpow_neg_sub_add_one hx s, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hle : x ≤ x + 1 := by linarith
  have h1 : ‖∫ u : ℝ in x..(x + 1), (u : ℂ) ^ (-(s + 1))‖ ≤
      ∫ u : ℝ in x..(x + 1), ‖(u : ℂ) ^ (-(s + 1))‖ := norm_integral_le_integral_norm hle
  have hcont : ContinuousOn (fun u : ℝ ↦ ‖(u : ℂ) ^ (-(s + 1))‖) (uIcc x (x + 1)) := by
    refine (continuousOn_id.rpow_const (p := -(s.re + 1)) fun u hu ↦ Or.inl ?_).congr fun u hu ↦ ?_
    · rw [uIcc_of_le hle] at hu; exact (hx.trans_le hu.1).ne'
    · rw [uIcc_of_le hle] at hu; rw [norm_cpow_eq_rpow_re_of_pos (hx.trans_le hu.1)]; simp
  have h2 : (∫ u : ℝ in x..(x + 1), ‖(u : ℂ) ^ (-(s + 1))‖) ≤
      ∫ _ : ℝ in x..(x + 1), x ^ (-(s.re + 1)) := by
    refine integral_mono_on hle hcont.intervalIntegrable intervalIntegrable_const fun u hu ↦ ?_
    have hu_pos : 0 < u := hx.trans_le hu.1
    rw [norm_cpow_eq_rpow_re_of_pos hu_pos, show (-(s + 1)).re = -(s.re + 1) by simp,
      Real.rpow_neg hu_pos.le, Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_le_rpow hx.le hu.1 (by linarith))
  exact h1.trans (h2.trans (by simp))

private lemma summable_rpow_neg_add_beta {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + β) ^ (-(σ + 1))) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (σ + 1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun n ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr h1))
  have hpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [Real.rpow_neg (by positivity), one_div]
  exact inv_anti₀ (Real.rpow_pos_of_pos hpos _)
    (Real.rpow_le_rpow hpos.le (by push_cast; linarith) (by linarith))

private lemma norm_lerchAbelTerm_le {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) {β : ℝ} (hβ : 0 < β)
    {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖lerchExpSum α (n + 1) *
        ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))‖ ≤
      (2 / ‖1 - Complex.exp (2 * (π : ℂ) * I * (α : ℂ))‖) * ‖s‖ *
        ((n : ℝ) + β) ^ (-(s.re + 1)) := by
  rw [norm_mul, show (n : ℝ) + 1 + β = ((n : ℝ) + β) + 1 by ring, mul_assoc]
  exact mul_le_mul (norm_lerchExpSum_le hα (n + 1))
    (norm_ofReal_cpow_neg_sub_add_one_le (by positivity) hs) (norm_nonneg _) (by positivity)

/-- Absolute summability of the Abel summation-by-parts terms when $\alpha \notin \mathbb{Z}$,
$\beta > 0$, and $\mathrm{Re}(s) > 0$. -/
theorem summable_lerchAbelTerm {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) {β : ℝ} (hβ : 0 < β)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ lerchExpSum α (n + 1) *
      ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))) :=
  Summable.of_norm_bounded ((summable_rpow_neg_add_beta hβ hs).mul_left _)
    (norm_lerchAbelTerm_le hα hβ hs)

end AbelSummability

section PeriodicityAndShift

/-- Integer periodicity in $\alpha$: $\phi(\alpha + k, \beta; s) = \phi(\alpha, \beta; s)$ for
every $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem lerchZeta_add_intCast (α : ℝ) (k : ℤ) (β : ℝ) (s : ℂ) :
    lerchZeta (α + (k : ℝ)) β s = lerchZeta α β s := by
  by_cases hβ : 0 < β
  · by_cases hα : ∃ m : ℤ, α = m
    · rcases hα with ⟨m, rfl⟩
      rw [lerchZeta_of_int ⟨m + k, by push_cast; rfl⟩ hβ s, lerchZeta_of_int ⟨m, rfl⟩ hβ s]
    · have hnot : ∀ m : ℤ, α ≠ m := fun m hm ↦ hα ⟨m, hm⟩
      have hnot' : ∀ m : ℤ, α + (k : ℝ) ≠ m := fun m hm ↦ hnot (m - k) (by push_cast; linarith)
      by_cases hs : 0 < s.re
      · rw [lerchZeta_of_not_int_of_re_pos hnot' hβ hs,
          lerchZeta_of_not_int_of_re_pos hnot hβ hs]; simp_rw [lerchExpSum_add_intCast]
      · rw [lerchZeta_of_not_int_of_re_nonpos hnot' β (not_lt.mp hs),
          lerchZeta_of_not_int_of_re_nonpos hnot β (not_lt.mp hs)]
  · rw [lerchZeta_of_nonpos _ (not_lt.mp hβ), lerchZeta_of_nonpos _ (not_lt.mp hβ)]

/-- Unit periodicity in $\alpha$: $\phi(\alpha + 1, \beta; s) = \phi(\alpha, \beta; s)$. -/
@[simp, grind =] theorem lerchZeta_add_one (α β : ℝ) (s : ℂ) :
    lerchZeta (α + 1) β s = lerchZeta α β s := by simpa using lerchZeta_add_intCast α 1 β s

/-- Unit shift identity in $\beta > 0$ when $\alpha \in \mathbb{Z}$ (for all $s \in \mathbb{C}$):
$\phi(\alpha, \beta + 1; s) = \phi(\alpha, \beta; s) - \beta^{-s}$. -/
theorem lerchZeta_beta_add_one_of_int {α : ℝ} (hα : ∃ k : ℤ, α = k) {β : ℝ} (hβ : 0 < β)
    (s : ℂ) : lerchZeta α (β + 1) s = lerchZeta α β s - (β : ℂ) ^ (-s) := by
  rw [lerchZeta_of_int hα (by linarith : 0 < β + 1) s, lerchZeta_of_int hα hβ s,
    natCeil_of_add_one_eq_succ hβ]
  have hsub : β + 1 - ((Nat.ceil (β - 1) + 1 : ℕ) : ℝ) = β - (Nat.ceil (β - 1) : ℝ) := by
    push_cast; ring
  have hlast : (((Nat.ceil (β - 1) : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) = (β : ℂ) := by
    congr 1; ring
  rw [hsub, Finset.sum_range_succ, hlast]; ring

private lemma tendsto_ofReal_add_cpow_neg_zero {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + β : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun n : ℕ ↦ ‖(((n : ℝ) + β : ℝ) : ℂ) ^ (-s)‖) =
      fun n : ℕ ↦ ((n : ℝ) + β) ^ (-s.re) := by
    ext n; rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  rw [hnorm]
  exact (tendsto_rpow_neg_atTop hs).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma hasSum_ofReal_cpow_neg_sub_add_one {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ (((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))
      ((β : ℂ) ^ (-s)) := by
  have hsum : Summable (fun n : ℕ ↦
      (((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded ((summable_rpow_neg_add_beta hβ hs).mul_left ‖s‖) fun n ↦ ?_
    rw [show (n : ℝ) + 1 + β = ((n : ℝ) + β) + 1 by ring]
    exact norm_ofReal_cpow_neg_sub_add_one_le (by positivity) hs
  have htele : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))) =
      (β : ℂ) ^ (-s) - (((N : ℝ) + β : ℝ) : ℂ) ^ (-s) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show (((N + 1 : ℕ) : ℝ) + β) = (N : ℝ) + 1 + β by
        push_cast; ring]; ring
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s)))
      atTop (𝓝 ((β : ℂ) ^ (-s))) := by
    simp_rw [htele]; simpa using tendsto_const_nhds.sub (tendsto_ofReal_add_cpow_neg_zero hβ hs)
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend) ▸ hsum.hasSum

/-- Unit shift identity in $\beta > 0$ on $\mathrm{Re}(s) > 0$:
$\phi(\alpha, \beta + 1; s) = e^{-2\pi i \alpha} (\phi(\alpha, \beta; s) - \beta^{-s})$. -/
theorem lerchZeta_beta_add_one (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re) :
    lerchZeta α (β + 1) s =
      Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) * (lerchZeta α β s - (β : ℂ) ^ (-s)) := by
  by_cases hα : ∃ k : ℤ, α = k
  · rcases hα with ⟨k, rfl⟩
    rw [lerchZeta_beta_add_one_of_int ⟨k, rfl⟩ hβ s,
      show -2 * (π : ℂ) * I * ((k : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · have hnot : ∀ k : ℤ, α ≠ k := fun k hk ↦ hα ⟨k, hk⟩
    have hβ1 : 0 < β + 1 := by linarith
    set ζ := Complex.exp (2 * (π : ℂ) * I * (α : ℂ))
    have hinv : Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) * ζ = 1 := by
      rw [← Complex.exp_add, show -2 * (π : ℂ) * I * (α : ℂ) + 2 * (π : ℂ) * I * (α : ℂ) = 0 by
        ring, Complex.exp_zero]
    have hS : ∀ N : ℕ, lerchExpSum α (N + 1) = 1 + ζ * lerchExpSum α N := fun N ↦ by
      rw [lerchExpSum, lerchExpSum, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ ↦ pow_succ' ζ j)
    let d : ℕ → ℂ := fun n ↦
      (((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s)
    have hshift : ∀ n : ℕ,
        (((n : ℝ) + (β + 1) : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + (β + 1) : ℝ) : ℂ) ^ (-s) =
          d (n + 1) := fun n ↦ by dsimp only [d]; congr 2 <;> push_cast <;> ring
    have hs1 : Summable (fun n : ℕ ↦ lerchExpSum α (n + 1) * d n) :=
      summable_lerchAbelTerm hnot hβ hs
    have hs2 : Summable (fun n : ℕ ↦ lerchExpSum α (n + 2) * d (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs1
    have hs3 : Summable (fun n : ℕ ↦ d (n + 1)) :=
      (hasSum_ofReal_cpow_neg_sub_add_one hβ1 hs).summable.congr hshift
    have htsum3 : (∑' n : ℕ, d (n + 1)) = ((β + 1 : ℝ) : ℂ) ^ (-s) :=
      (tsum_congr fun n ↦ (hshift n).symm).trans (hasSum_ofReal_cpow_neg_sub_add_one hβ1 hs).tsum_eq
    have htsum2 : (∑' n : ℕ, lerchExpSum α (n + 2) * d (n + 1)) =
        lerchZeta α β s - ((β : ℂ) ^ (-s) - ((β + 1 : ℝ) : ℂ) ^ (-s)) := by
      rw [lerchZeta_of_not_int_of_re_pos hnot hβ hs]
      have hsplit : (∑' n : ℕ, lerchExpSum α (n + 1) * d n) =
          lerchExpSum α 1 * d 0 + ∑' n : ℕ, lerchExpSum α (n + 2) * d (n + 1) :=
        hs1.tsum_eq_zero_add
      have hd0 : lerchExpSum α 1 * d 0 = (β : ℂ) ^ (-s) - ((β + 1 : ℝ) : ℂ) ^ (-s) := by
        simp only [lerchExpSum_one, one_mul, d, Nat.cast_zero, zero_add, add_comm (1 : ℝ) β]
      rw [hd0] at hsplit; exact eq_sub_of_add_eq' hsplit.symm
    have hmul : ζ * lerchZeta α (β + 1) s = lerchZeta α β s - (β : ℂ) ^ (-s) := by
      rw [lerchZeta_of_not_int_of_re_pos hnot hβ1 hs]; simp_rw [hshift]
      rw [← tsum_mul_left, show (fun n : ℕ ↦ ζ * (lerchExpSum α (n + 1) * d (n + 1))) =
          fun n : ℕ ↦ lerchExpSum α (n + 2) * d (n + 1) - d (n + 1) by ext n; rw [hS (n + 1)]; ring,
        hs2.tsum_sub hs3, htsum2, htsum3]; ring
    calc lerchZeta α (β + 1) s
        = (Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) * ζ) * lerchZeta α (β + 1) s := by
          rw [hinv, one_mul]
      _ = Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) * (ζ * lerchZeta α (β + 1) s) := by ring
      _ = Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) * (lerchZeta α β s - (β : ℂ) ^ (-s)) := by
          rw [hmul]

end PeriodicityAndShift

section DirichletSeriesAndSpecializations

private lemma summable_lerchDirichletTerm (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦
      Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ)) / ((n + β : ℝ) : ℂ) ^ s) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) + β) ^ (-s.re)) :=
    (summable_rpow_neg_add_beta hβ (show 0 < s.re - 1 by linarith)).congr fun n ↦ by congr 1; ring
  refine Summable.of_norm_bounded hbase fun n ↦ ?_
  rw [norm_div, show 2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ) =
      2 * (π : ℂ) * I * (((n : ℝ) * α : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_two_pi_mul_I_mul_ofReal,
    norm_cpow_eq_rpow_re_of_pos (by positivity), one_div, Real.rpow_neg (by positivity)]

/-- Exact Dirichlet series on $\mathrm{Re}(s) > 1$ for all $\alpha \in \mathbb{R}$ and $\beta > 0$:
$\sum_{n=0}^{\infty} e^{2\pi i n \alpha} / (n + \beta)^s = \phi(\alpha, \beta; s)$. -/
theorem hasSum_lerchZeta_of_one_lt_re (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ)) / ((n + β : ℝ) : ℂ) ^ s)
      (lerchZeta α β s) := by
  by_cases hα : ∃ k : ℤ, α = k
  · rcases hα with ⟨k, rfl⟩
    set m : ℕ := Nat.ceil (β - 1); set β₀ : ℝ := β - (m : ℝ)
    have hshift := (hasSum_nat_add_iff' m).mpr
      (hasSum_hurwitzZeta_Ioc_of_one_lt_re (sub_natCeil_sub_one_mem_Ioc hβ) hs)
    have hsum_eq : (∑ i ∈ Finset.range m, 1 / (((i : ℝ) + β₀ : ℝ) : ℂ) ^ s) =
        ∑ i ∈ Finset.range m, (((i : ℝ) + β₀ : ℝ) : ℂ) ^ (-s) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [one_div, cpow_neg]
    rw [hsum_eq] at hshift; rw [lerchZeta_of_int ⟨k, rfl⟩ hβ s]
    refine hshift.congr_fun fun n ↦ ?_
    have hexp : Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((k : ℝ) : ℂ)) = 1 := by
      rw [show 2 * (π : ℂ) * I * (n : ℂ) * ((k : ℝ) : ℂ) =
          (((n : ℤ) * k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp, show (((n + m : ℕ) : ℝ) + β₀) = (n : ℝ) + β by dsimp only [β₀]; push_cast; ring]
  · have hnot : ∀ k : ℤ, α ≠ k := fun k hk ↦ hα ⟨k, hk⟩
    have hs0 : 0 < s.re := by linarith
    have hsumD := summable_lerchDirichletTerm α hβ hs
    have hsumA := summable_lerchAbelTerm hnot hβ hs0
    set ζ := Complex.exp (2 * (π : ℂ) * I * (α : ℂ))
    have habel : ∀ N : ℕ,
        (∑ n ∈ Finset.range N,
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ)) / ((n + β : ℝ) : ℂ) ^ s) =
        (∑ n ∈ Finset.range N, lerchExpSum α (n + 1) *
          ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))) +
        lerchExpSum α N * (((N : ℝ) + β : ℝ) : ℂ) ^ (-s) := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have hpow : Complex.exp (2 * (π : ℂ) * I * (N : ℂ) * (α : ℂ)) = ζ ^ N := by
          dsimp only [ζ]; rw [← Complex.exp_natCast_mul]; congr 1; ring
        rw [hpow, div_eq_mul_inv, ← cpow_neg,
          show (((N + 1 : ℕ) : ℝ) + β) = (N : ℝ) + 1 + β by push_cast; ring,
          show lerchExpSum α (N + 1) = lerchExpSum α N + ζ ^ N by
            simp [lerchExpSum, ζ, Finset.sum_range_succ]]; ring
    have hbdy : Tendsto (fun N : ℕ ↦ lerchExpSum α N * (((N : ℝ) + β : ℝ) : ℂ) ^ (-s))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hzero : Tendsto (fun N : ℕ ↦
          (2 / ‖1 - ζ‖) * ‖(((N : ℝ) + β : ℝ) : ℂ) ^ (-s)‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_ofReal_add_cpow_neg_zero hβ hs0)).const_mul (2 / ‖1 - ζ‖)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hzero
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_lerchExpSum_le hnot N) (norm_nonneg _)
    have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ)) / ((n + β : ℝ) : ℂ) ^ s)
        atTop (𝓝 (lerchZeta α β s)) := by
      simp_rw [habel]
      rw [lerchZeta_of_not_int_of_re_pos hnot hβ hs0, ← add_zero (∑' n : ℕ, _)]
      exact hsumA.hasSum.tendsto_sum_nat.add hbdy
    exact (tendsto_nhds_unique hsumD.hasSum.tendsto_sum_nat htend) ▸ hsumD.hasSum

/-- Series formula $\phi(\alpha, \beta; s) = \sum_{n=0}^{\infty} e^{2\pi i n \alpha} /
(n + \beta)^s$ for $\beta > 0$ and $\mathrm{Re}(s) > 1$. -/
theorem lerchZeta_eq_tsum_of_one_lt_re (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 1 < s.re) :
    lerchZeta α β s =
      ∑' n : ℕ, Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ)) / ((n + β : ℝ) : ℂ) ^ s :=
  (hasSum_lerchZeta_of_one_lt_re α hβ hs).tsum_eq.symm

/-- Specialization to `HurwitzZeta.hurwitzZeta` for $k \in \mathbb{Z}$ and $\beta \in (0, 1]$. -/
theorem lerchZeta_int_eq_hurwitzZeta (k : ℤ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (s : ℂ) :
    lerchZeta (k : ℝ) β s = HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s := by
  rw [lerchZeta_of_int ⟨k, rfl⟩ hβ.1 s]
  simp [Nat.ceil_eq_zero.mpr (by linarith [hβ.2] : β - 1 ≤ 0)]

/-- Specialization at $\alpha = 0$ and $\beta \in (0, 1]$ to `HurwitzZeta.hurwitzZeta`. -/
theorem lerchZeta_zero_eq_hurwitzZeta {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (s : ℂ) :
    lerchZeta 0 β s = HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s := by
  simpa using lerchZeta_int_eq_hurwitzZeta 0 hβ s

/-- Specialization at $\alpha = 1$ and $\beta \in (0, 1]$ to `HurwitzZeta.hurwitzZeta`. -/
theorem lerchZeta_one_eq_hurwitzZeta {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (s : ℂ) :
    lerchZeta 1 β s = HurwitzZeta.hurwitzZeta (β : UnitAddCircle) s := by
  simpa using lerchZeta_int_eq_hurwitzZeta 1 hβ s

/-- Specialization at $\alpha = 1, \beta = 1$ to `riemannZeta`. -/
theorem lerchZeta_one_one_eq_riemannZeta (s : ℂ) : lerchZeta 1 1 s = riemannZeta s := by
  rw [lerchZeta_one_eq_hurwitzZeta ⟨zero_lt_one, le_rfl⟩ s,
    show ((1 : ℝ) : UnitAddCircle) = 0 by simp, HurwitzZeta.hurwitzZeta_zero]

/-- Specialization at $\alpha = 0, \beta = 1$ to `riemannZeta`. -/
theorem lerchZeta_zero_one_eq_riemannZeta (s : ℂ) : lerchZeta 0 1 s = riemannZeta s := by
  rw [← lerchZeta_add_one 0 1 s, zero_add, lerchZeta_one_one_eq_riemannZeta]

/-- Concrete analyticity witness at $s = 1$: $\phi(1/2, 1; 1) = \log 2$, arising from the
alternating harmonic series $\sum_{n=0}^{\infty} (-1)^n / (n + 1) = \log 2$. -/
theorem lerchZeta_half_one_one : lerchZeta (1 / 2) 1 1 = Real.log 2 := by
  have hnot : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := fun k hk ↦ by
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  rw [lerchZeta_of_not_int_of_re_pos hnot zero_lt_one (by simp : 0 < (1 : ℂ).re)]
  have hexp : Complex.exp (2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * (π : ℂ) * I * ((1 / 2 : ℝ) : ℂ) = (π : ℂ) * I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hS : ∀ N : ℕ, lerchExpSum (1 / 2) N = if Even N then 0 else 1 := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [lerchExpSum, Finset.sum_range_succ, ← lerchExpSum_def, ih, hexp]
      rcases Nat.even_or_odd N with hE | hO
      · rw [ite_eq_left hE, ite_eq_right (by simpa using hE.add_one), hE.neg_one_pow, zero_add]
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hO), ite_eq_left hO.add_one, hO.neg_one_pow]
        ring
  have hsum := summable_lerchAbelTerm hnot zero_lt_one (by simp : 0 < (1 : ℂ).re)
  have hpart : ∀ K : ℕ,
      (∑ n ∈ Finset.range (2 * K), lerchExpSum (1 / 2) (n + 1) *
        ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-(1 : ℂ)) - (((n : ℝ) + 1 + 1 : ℝ) : ℂ) ^ (-(1 : ℂ)))) =
      ∑ k ∈ Finset.range K, dirichletEtaPairTerm 1 k := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        hS (2 * K + 1), ite_eq_right (Nat.not_even_iff_odd.mpr ⟨K, by omega⟩),
        hS (2 * K + 1 + 1), ite_eq_left ⟨K + 1, by omega⟩, zero_mul, add_zero, one_mul,
        dirichletEtaPairTerm_def]
      simp only [cpow_neg_one, one_div, cpow_one]; push_cast; ring
  have hL := hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun k ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id)
  have hR : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, dirichletEtaPairTerm 1 k)
      atTop (𝓝 (Real.log 2)) := by
    rw [← tsum_dirichletEtaPairTerm_one]
    exact (summable_dirichletEtaPairTerm (by simp : 0 < (1 : ℂ).re)).hasSum.tendsto_sum_nat
  dsimp only [Function.comp_def] at hL
  simp_rw [hpart] at hL; exact tendsto_nhds_unique hL hR

end DirichletSeriesAndSpecializations

section HolomorphyAndBoundary

private lemma isOpen_rectSet (σ₀ σ₁ B : ℝ) :
    IsOpen {s : ℂ | σ₀ < s.re ∧ s.re < σ₁ ∧ |s.im| < B} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))

private lemma differentiable_ofReal_cpow_neg {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ ↦ (x : ℂ) ^ (-s)) := by
  simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
  exact (differentiable_id.neg.const_mul _).cexp

/-- For $\alpha \notin \mathbb{Z}$ and $\beta > 0$, $s \mapsto \phi(\alpha, \beta; s)$ is
complex differentiable on the entire open right half-plane $\{s : \mathrm{Re}(s) > 0\}$. -/
theorem differentiableOn_lerchZeta_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k)
    {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ (lerchZeta α β) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀; have hs₀' : 0 < s₀.re := hs₀
  let σ₀ : ℝ := s₀.re / 2; let σ₁ : ℝ := s₀.re + 1; let B : ℝ := |s₀.im| + 1
  let V : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < σ₁ ∧ |s.im| < B}
  have hV_open : IsOpen V := isOpen_rectSet σ₀ σ₁ B
  have hs₀V : s₀ ∈ V := ⟨by dsimp only [σ₀]; linarith, by dsimp only [σ₁]; linarith,
    by dsimp only [B]; linarith⟩
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₁ : 0 < σ₁ := by dsimp only [σ₁]; linarith
  set C : ℝ := 2 / ‖1 - Complex.exp (2 * (π : ℂ) * I * (α : ℂ))‖ * (σ₁ + B)
  let u : ℕ → ℝ := fun n ↦
    C * max (((n : ℝ) + β) ^ (-(σ₀ + 1))) (((n : ℝ) + β) ^ (-(σ₁ + 1)))
  have hu : Summable u :=
    Summable.mul_left C (Summable.of_nonneg_of_le
      (fun n ↦ le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
      (fun n ↦ max_le_add_of_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
      ((summable_rpow_neg_add_beta hβ hσ₀).add (summable_rpow_neg_add_beta hβ hσ₁)))
  let f : ℕ → ℂ → ℂ := fun n s ↦ lerchExpSum α (n + 1) *
    ((((n : ℝ) + β : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 + β : ℝ) : ℂ) ^ (-s))
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (f n) V := fun n ↦
    ((differentiable_const _).mul ((differentiable_ofReal_cpow_neg (by positivity)).sub
      (differentiable_ofReal_cpow_neg (by positivity)))).differentiableOn
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ V → ‖f n s‖ ≤ u n := fun n s hsV ↦ by
    have hsre : 0 < s.re := hσ₀.trans hsV.1
    have hsnorm : ‖s‖ ≤ σ₁ + B := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ = s.re + |s.im| := by rw [abs_of_pos hsre]
        _ ≤ σ₁ + B := by linarith [hsV.2.1, hsV.2.2]
    have hpos : 0 < (n : ℝ) + β := by positivity
    have h1 : ‖f n s‖ ≤ C * ((n : ℝ) + β) ^ (-(s.re + 1)) :=
      (norm_lerchAbelTerm_le hα hβ hsre n).trans (by dsimp only [C]; gcongr)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_or_gt 1 ((n : ℝ) + β) with hge1 | hlt1
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hsV.1])) (le_max_left _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le (by linarith [hsV.2.1]))
        (le_max_right _ _)
  have hdiffV : DifferentiableOn ℂ (lerchZeta α β) V :=
    (differentiableOn_tsum_of_summable_norm hu hf_diff hV_open hbound).congr
      fun s hsV ↦ lerchZeta_of_not_int_of_re_pos hα hβ (hσ₀.trans hsV.1)
  exact (hdiffV.differentiableAt (hV_open.mem_nhds hs₀V)).differentiableWithinAt

/-- For $\alpha \notin \mathbb{Z}$ and $\beta > 0$, $s \mapsto \phi(\alpha, \beta; s)$ is
continuous on $\{s : \mathrm{Re}(s) > 0\}$. -/
theorem continuousOn_lerchZeta_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k)
    {β : ℝ} (hβ : 0 < β) : ContinuousOn (lerchZeta α β) {s : ℂ | 0 < s.re} :=
  (differentiableOn_lerchZeta_of_not_int hα hβ).continuousOn

/-- For $\alpha \notin \mathbb{Z}$ and $\beta > 0$, the vertical boundary trace
$t \mapsto \phi(\alpha, \beta; 1 + it)$ is continuous on all of $\mathbb{R}$. -/
theorem continuous_lerchZeta_one_add_mul_I_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k)
    {β : ℝ} (hβ : 0 < β) : Continuous (fun t : ℝ ↦ lerchZeta α β (1 + (t : ℂ) * I)) := by
  rw [← continuousOn_univ]
  exact (continuousOn_lerchZeta_of_not_int hα hβ).comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    fun t _ ↦ by simp

/-- For arbitrary $\alpha \in \mathbb{R}$ and $\beta > 0$, $s \mapsto \phi(\alpha, \beta; s)$ is
complex differentiable on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0 \wedge s \neq 1\}$. -/
theorem differentiableOn_lerchZeta (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ (lerchZeta α β) {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  by_cases hα : ∃ k : ℤ, α = k
  · intro s hs
    rw [funext (lerchZeta_of_int hα hβ)]
    have hβ₀ : 0 < β - (Nat.ceil (β - 1) : ℝ) := (sub_natCeil_sub_one_mem_Ioc hβ).1
    have hsum : DifferentiableAt ℂ (fun z : ℂ ↦
        ∑ k ∈ Finset.range (Nat.ceil (β - 1)),
          (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ^ (-z)) s :=
      DifferentiableAt.fun_sum fun k _ ↦ (differentiable_ofReal_cpow_neg (by positivity)) s
    exact ((HurwitzZeta.differentiableAt_hurwitzZeta _ hs.2).sub hsum).differentiableWithinAt
  · exact (differentiableOn_lerchZeta_of_not_int (fun k hk ↦ hα ⟨k, hk⟩) hβ).mono (fun _ hs ↦ hs.1)

/-- For arbitrary $\alpha \in \mathbb{R}$ and $\beta > 0$, $s \mapsto \phi(\alpha, \beta; s)$ is
continuous on $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0 \wedge s \neq 1\}$. -/
theorem continuousOn_lerchZeta (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (lerchZeta α β) {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
  (differentiableOn_lerchZeta α hβ).continuousOn

private lemma continuousOn_lerchZeta_comp {X : Type*} [TopologicalSpace X] (α : ℝ) {β : ℝ}
    (hβ : 0 < β) {S : Set X} {g : X → ℂ} (hg : ContinuousOn g S)
    (hre : ∀ x ∈ S, 0 < (g x).re) (hne : (∃ k : ℤ, α = k) → ∀ x ∈ S, g x ≠ 1) :
    ContinuousOn (fun x : X ↦ lerchZeta α β (g x)) S := by
  by_cases hα : ∃ k : ℤ, α = k
  · exact (continuousOn_lerchZeta α hβ).comp hg fun x hx ↦ ⟨hre x hx, hne hα x hx⟩
  · exact (continuousOn_lerchZeta_of_not_int (fun k hk ↦ hα ⟨k, hk⟩) hβ).comp hg hre

private lemma continuousOn_norm_lerchZeta_vertical (α : ℝ) {β : ℝ} (hβ : 0 < β) (T δ : ℝ)
    (havoid : (∃ k : ℤ, α = k) → (0 : ℝ) ∉ Icc T (T + δ)) {σ : ℝ} (hσ : 1 ≤ σ) :
    ContinuousOn (fun t : ℝ ↦ ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖) (Icc T (T + δ)) := by
  refine (continuousOn_lerchZeta_comp α hβ
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    (fun _ _ ↦ by simp; linarith) fun hα t ht heq ↦ ?_).norm
  exact havoid hα ((by simpa using congr_arg Complex.im heq : t = 0) ▸ ht)

/-- Short-interval $L^1$ boundary limit as $\sigma \downarrow 1$ for `lerchZeta`, valid whenever
either $\alpha \notin \mathbb{Z}$ or $0 \notin [T, T + \delta]$. -/
theorem tendsto_integral_norm_lerchZeta_Ioi_one (α : ℝ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1)
    (T : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (havoid : (∃ k : ℤ, α = k) → (0 : ℝ) ∉ Icc T (T + δ)) :
    Tendsto (fun σ : ℝ ↦ ∫ t in T..(T + δ), ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖)
      (𝓝[>] 1) (𝓝 (∫ t in T..(T + δ), ‖lerchZeta α β (1 + (t : ℂ) * I)‖)) := by
  let K : Set (ℝ × ℝ) := Icc 1 2 ×ˢ Icc T (T + δ)
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖lerchZeta α β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) K := by
    refine (continuousOn_lerchZeta_comp α hβ.1
      (((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn
      (fun p hp ↦ by simp; linarith [hp.1.1]) fun hα p hp heq ↦ ?_).norm
    exact havoid hα ((by simpa using congr_arg Complex.im heq : p.2 = 0) ▸ hp.2)
  obtain ⟨p₀, _, hp₀max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(1, T), ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by linarith⟩⟩ hcont
  set M : ℝ := ‖lerchZeta α β ((p₀.1 : ℂ) + (p₀.2 : ℂ) * I)‖
  have hev_mem : ∀ᶠ σ : ℝ in 𝓝[>] 1, σ ∈ Ioo (1 : ℝ) 2 := Ioo_mem_nhdsGT (by norm_num)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · refine hev_mem.mono fun σ hσ ↦ ?_
    have hcont_t := continuousOn_norm_lerchZeta_vertical α hβ.1 T δ havoid hσ.1.le
    have hsub : uIoc T (T + δ) ⊆ Icc T (T + δ) := by
      rw [uIoc_of_le (by linarith)]; exact Ioc_subset_Icc_self
    exact (hcont_t.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine hev_mem.mono fun σ hσ ↦ Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht; rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hmem : (σ, t) ∈ K := ⟨Ioo_subset_Icc_self hσ, Ioc_subset_Icc_self ht⟩
    exact hp₀max hmem
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hcont_σ : ContinuousOn (fun σ : ℝ ↦ ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖)
        (Icc 1 2) := by
      refine (continuousOn_lerchZeta_comp α hβ.1
        (Complex.continuous_ofReal.add continuous_const).continuousOn
        (fun σ hσ ↦ by simp; linarith [hσ.1]) fun hα _ _ heq ↦ ?_).norm
      exact havoid hα ((by simpa using congr_arg Complex.im heq : t = 0) ▸ Ioc_subset_Icc_self ht)
    have hlim := (hcont_σ.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.mono_left
      (nhdsWithin_mono (1 : ℝ) Ioo_subset_Icc_self)
    rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (1 : ℝ) < 2)]
    simpa only [ofReal_one] using hlim

/-- Short-interval $L^1$ boundary limit as $\sigma \downarrow 1$ for `HurwitzZeta.hurwitzZeta`
whenever $0 \notin [T, T + \delta]$. -/
theorem tendsto_integral_norm_hurwitzZeta_Ioi_one {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1)
    (T : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (h0 : (0 : ℝ) ∉ Icc T (T + δ)) :
    Tendsto
      (fun σ : ℝ ↦
        ∫ t in T..(T + δ), ‖HurwitzZeta.hurwitzZeta (β : UnitAddCircle) ((σ : ℂ) + (t : ℂ) * I)‖)
      (𝓝[>] 1)
      (𝓝 (∫ t in T..(T + δ), ‖HurwitzZeta.hurwitzZeta (β : UnitAddCircle) (1 + (t : ℂ) * I)‖)) := by
  simpa only [lerchZeta_one_eq_hurwitzZeta hβ] using
    tendsto_integral_norm_lerchZeta_Ioi_one 1 hβ T hδ (fun _ ↦ h0)

private lemma lintegral_Ioc_enorm_inv_eq_top {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioc (0 : ℝ) r, ‖(t : ℝ)⁻¹‖ₑ = ⊤ := by
  by_contra hne
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioc (0 : ℝ) r) :=
    continuousOn_id.inv₀ fun t (ht : t ∈ Ioc (0 : ℝ) r) ↦ ht.1.ne'
  have hint : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (0 : ℝ) r) volume :=
    ⟨hcont.aestronglyMeasurable measurableSet_Ioc, lt_top_iff_ne_top.mpr hne⟩
  rcases intervalIntegrable_inv_iff.mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr hint) with h0 | hnot
  · exact hr.ne h0
  · exact hnot (by rw [uIcc_of_le hr.le]; exact ⟨le_rfl, hr.le⟩)

private lemma lintegral_Ioo_enorm_inv_abs_eq_top {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioo (-r) (0 : ℝ), ‖|t|⁻¹‖ₑ = ⊤ := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (0 : ℝ) r = Ioo (-r) (0 : ℝ) := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
      linarith
  have hcomp := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun u : ℝ ↦ ‖|u|⁻¹‖ₑ) (Ioo (0 : ℝ) r)
  rw [hpre] at hcomp
  have hmeas : ∫⁻ t in Ioo (-r) (0 : ℝ), ‖|t|⁻¹‖ₑ = ∫⁻ t in Ioo (0 : ℝ) r, ‖t⁻¹‖ₑ :=
    (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [abs_neg]).trans
      (hcomp.trans (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]))
  rw [hmeas, restrict_Ioo_eq_restrict_Ioc]
  exact lintegral_Ioc_enorm_inv_eq_top hr

/-- Pole divergence of `HurwitzZeta.hurwitzZeta` in the extended Lebesgue integral on any
nondegenerate interval $[T, T + \delta]$ containing $0$. -/
theorem lintegral_enorm_hurwitzZeta_Icc_eq_top (a : UnitAddCircle)
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ Icc T (T + δ)) :
    ∫⁻ t in Icc T (T + δ), ‖HurwitzZeta.hurwitzZeta a (1 + (t : ℂ) * I)‖ₑ = ⊤ := by
  have hev := (HurwitzZeta.hurwitzZeta_residue_one a).eventually
    (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hbound⟩ := hev
  have hpt : ∀ t : ℝ, t ≠ 0 → |t| < r₀ →
      ((2 : ℝ≥0∞)⁻¹ * ‖|t|⁻¹‖ₑ) ≤ ‖HurwitzZeta.hurwitzZeta a (1 + (t : ℂ) * I)‖ₑ := by
    intro t ht htr
    let s : ℂ := 1 + (t : ℂ) * I
    have hs1 : s ≠ 1 := fun heq ↦ ht (by
      have : (t : ℂ) * I = 0 := by linear_combination heq
      simpa [Complex.I_ne_zero] using this)
    have hs1_norm : ‖s - 1‖ = |t| := by
      rw [show s - 1 = (t : ℂ) * I by dsimp only [s]; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hball : ‖(s - 1) * HurwitzZeta.hurwitzZeta a s - 1‖ < 1 / 2 := by
      simpa [Metric.mem_ball, Complex.dist_eq] using
        hbound (by rw [Complex.dist_eq, hs1_norm]; exact htr) hs1
    have hge_half : (1 / 2 : ℝ) ≤ |t| * ‖HurwitzZeta.hurwitzZeta a s‖ := by
      have htri := norm_sub_norm_le 1 ((s - 1) * HurwitzZeta.hurwitzZeta a s)
      rw [norm_one, norm_sub_rev, norm_mul, hs1_norm] at htri; linarith
    have hreal : (2 : ℝ)⁻¹ * |t|⁻¹ ≤ ‖HurwitzZeta.hurwitzZeta a s‖ := by
      have htabs : 0 < |t| := abs_pos.mpr ht
      rw [← mul_inv, ← one_div, div_le_iff₀ (by positivity)]; linarith
    calc (2 : ℝ≥0∞)⁻¹ * ‖|t|⁻¹‖ₑ
        = ENNReal.ofReal ((2 : ℝ)⁻¹ * |t|⁻¹) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat, Real.eNorm_eq_ofReal (inv_nonneg.mpr (abs_nonneg t))]
      _ ≤ ENNReal.ofReal ‖HurwitzZeta.hurwitzZeta a s‖ := ENNReal.ofReal_le_ofReal hreal
      _ = ‖HurwitzZeta.hurwitzZeta a s‖ₑ := ofReal_norm _
  have hsplit : 0 < T + δ ∨ T < 0 := by by_contra h; push Not at h; linarith [h.1, h.2, hδ]
  rcases hsplit with hpos | hneg
  · set r : ℝ := min (r₀ / 2) (T + δ)
    have hr : 0 < r := lt_min (by positivity) hpos
    have hle : ∫⁻ t in Ioc (0 : ℝ) r, ((2 : ℝ≥0∞)⁻¹ * ‖t⁻¹‖ₑ) ≤
        ∫⁻ t in Icc T (T + δ), ‖HurwitzZeta.hurwitzZeta a (1 + (t : ℂ) * I)‖ₑ :=
      (setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht ↦ by
        simpa [abs_of_pos ht.1] using hpt t ht.1.ne'
          (by rw [abs_of_pos ht.1]; linarith [ht.2, min_le_left (r₀ / 2) (T + δ)]))).trans
        (lintegral_mono_set fun t ht ↦ ⟨h0.1.trans ht.1.le, ht.2.trans (min_le_right _ _)⟩)
    rw [lintegral_const_mul' _ _ (by simp), lintegral_Ioc_enorm_inv_eq_top hr,
      ENNReal.mul_top (by simp)] at hle; exact top_unique hle
  · set r : ℝ := min (r₀ / 2) (-T)
    have hr : 0 < r := lt_min (by positivity) (by linarith)
    have hle : ∫⁻ t in Ioo (-r) (0 : ℝ), ((2 : ℝ≥0∞)⁻¹ * ‖|t|⁻¹‖ₑ) ≤
        ∫⁻ t in Icc T (T + δ), ‖HurwitzZeta.hurwitzZeta a (1 + (t : ℂ) * I)‖ₑ :=
      (setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun t ht ↦
        hpt t ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1, min_le_left (r₀ / 2) (-T)]))).trans
        (lintegral_mono_set fun t ht ↦
          ⟨by linarith [ht.1, min_le_right (r₀ / 2) (-T)], ht.2.le.trans h0.2⟩)
    rw [lintegral_const_mul' _ _ (by simp), lintegral_Ioo_enorm_inv_abs_eq_top hr,
      ENNReal.mul_top (by simp)] at hle; exact top_unique hle

/-- Pole divergence of `lerchZeta` in the extended Lebesgue integral when $\alpha \in \mathbb{Z}$,
$\beta \in (0, 1]$, $\delta > 0$, and $0 \in [T, T + \delta]$. -/
theorem lintegral_enorm_lerchZeta_Icc_eq_top {α : ℝ} (hα : ∃ k : ℤ, α = k)
    {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) (T : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h0 : (0 : ℝ) ∈ Icc T (T + δ)) :
    ∫⁻ t in Icc T (T + δ), ‖lerchZeta α β (1 + (t : ℂ) * I)‖ₑ = ⊤ := by
  rcases hα with ⟨k, rfl⟩
  simp_rw [lerchZeta_int_eq_hurwitzZeta k hβ]
  exact lintegral_enorm_hurwitzZeta_Icc_eq_top (β : UnitAddCircle) T hδ h0

/-- Unconditional lower-bound transfer to $\mathrm{Re}(s) = 1$: for ALL $\alpha \in \mathbb{R}$,
$\beta \in (0, 1]$, $T \in \mathbb{R}$, $\delta > 0$, and $B \in [0, \infty]$ (with no assumption
on whether $0 \in [T, T + \delta]$), if $\int_{[T, T+\delta]}^{-} \|\phi(\alpha, \beta; \sigma +
it)\|\,dt \ge B$ for every $\sigma > 1$, then
$\int_{[T, T+\delta]}^{-} \|\phi(\alpha, \beta; 1 + it)\|\,dt \ge B$. -/
theorem le_lintegral_enorm_lerchZeta_one_of_forall_gt_one (α : ℝ) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1)
    (T : ℝ) {δ : ℝ} (hδ : 0 < δ) {B : ℝ≥0∞}
    (hB : ∀ σ : ℝ, 1 < σ →
      B ≤ ∫⁻ t in Icc T (T + δ), ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖ₑ) :
    B ≤ ∫⁻ t in Icc T (T + δ), ‖lerchZeta α β (1 + (t : ℂ) * I)‖ₑ := by
  by_cases hcase : (∃ k : ℤ, α = k) ∧ (0 : ℝ) ∈ Icc T (T + δ)
  · rw [lintegral_enorm_lerchZeta_Icc_eq_top hcase.1 hβ T hδ hcase.2]; exact le_top
  · have havoid : (∃ k : ℤ, α = k) → (0 : ℝ) ∉ Icc T (T + δ) := fun hα h0 ↦ hcase ⟨hα, h0⟩
    have hEq : ∀ σ : ℝ, 1 ≤ σ →
        (∫⁻ t in Icc T (T + δ), ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖ₑ) =
          ENNReal.ofReal (∫ t in T..(T + δ), ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖) := by
      intro σ hσ
      have hint : IntegrableOn (fun t : ℝ ↦ ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖)
          (Ioc T (T + δ)) volume :=
        (continuousOn_norm_lerchZeta_vertical α hβ.1 T δ havoid hσ).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      rw [← restrict_Ioc_eq_restrict_Icc, intervalIntegral.integral_of_le (by linarith : T ≤ T + δ),
        ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (ofReal_norm _).symm
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_integral_norm_lerchZeta_Ioi_one α hβ T hδ.le havoid)
    have hEq1 := hEq 1 le_rfl
    simp only [ofReal_one] at hEq1; rw [← hEq1] at ht
    have htend_enn : Tendsto
        (fun σ : ℝ ↦ ∫⁻ t in Icc T (T + δ), ‖lerchZeta α β ((σ : ℂ) + (t : ℂ) * I)‖ₑ)
        (𝓝[>] 1) (𝓝 (∫⁻ t in Icc T (T + δ), ‖lerchZeta α β (1 + (t : ℂ) * I)‖ₑ)) :=
      ht.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun σ hσ ↦ (hEq σ (le_of_lt hσ)).symm)
    exact ge_of_tendsto htend_enn (Filter.Eventually.mono self_mem_nhdsWithin fun σ hσ ↦ hB σ hσ)

end HolomorphyAndBoundary
