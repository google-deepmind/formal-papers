module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.LSeries.LerchKernel
public import PaperLib.NumberTheory.LSeries.LerchZeta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Whole-Plane Continuation and Lerch's Functional Equation

This module defines the whole-plane analytic/meromorphic continuation `LerchZeta.lerchPhi` of the
Lerch zeta function $\phi(\alpha, \beta; s) = \sum_{n=0}^{\infty} e^{2\pi i n \alpha}
(n + \beta)^{-s}$ to all $s \in \mathbb{C}$ by extending `LerchZeta.lerchPhiIoc` from the
fundamental strip $\beta \in (0, 1]$ to all $\beta > 0$ (vanishing for $\beta \le 0$ as a domain
guard), proves agreement with `lerchZeta` on $\mathrm{Re}(s) > 0$, establishes holomorphy away
from $s = 1$ (and entirety for $\alpha \notin \mathbb{Z}$), and proves Lerch's functional equation
(both pointwise and in its unconditional removable-singularity limit form).

## Main declarations

- `LerchZeta.lerchPhi`: whole-plane Lerch zeta function $\phi(\alpha, \beta; s)$ (vanishing for
  $\beta \le 0$ as domain guard), with `LerchZeta.lerchPhi_def`, `LerchZeta.lerchPhi_of_nonpos`,
  `LerchZeta.hasSum_lerchPhi_of_one_lt_re`, `LerchZeta.differentiable_lerchPhi_of_not_int`,
  `LerchZeta.differentiableAt_lerchPhi`, `LerchZeta.lerchPhi_eq_lerchZeta_of_re_pos`,
  `LerchZeta.lerchPhi_add_intCast`, `LerchZeta.lerchPhi_add_one`, and
  `LerchZeta.lerchPhi_beta_add_one`.
- `LerchZeta.lerchPhi_one_sub`, `LerchZeta.tendsto_lerchPhi_one_sub_nhdsNE`: Lerch's functional
  equation and its removable-singularity limit form valid for all $s \in \mathbb{C}$.
-/

@[expose] public section

open Complex Real Set Filter
open scoped Topology

namespace LerchZeta

section LerchPhiContinuation

/-- Whole-plane meromorphic/analytic continuation of the Lerch zeta function
$\phi(\alpha, \beta; s) = \sum_{n=0}^{\infty} e^{2\pi i n \alpha} (n + \beta)^{-s}$ to all
$s \in \mathbb{C}$, vanishing for $\beta \le 0$ as a domain guard. -/
noncomputable def lerchPhi (α β : ℝ) (s : ℂ) : ℂ :=
  if 0 < β then
    let m : ℕ := Nat.ceil (β - 1)
    let β₀ : ℝ := β - (m : ℝ)
    Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) *
      (lerchPhiIoc α β₀ s -
        ∑ k ∈ Finset.range m,
          Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
            (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s))
  else 0

/-- Definitional unfolding of `lerchPhi`. -/
theorem lerchPhi_def (α β : ℝ) (s : ℂ) :
    lerchPhi α β s =
      if 0 < β then
        let m : ℕ := Nat.ceil (β - 1)
        let β₀ : ℝ := β - (m : ℝ)
        Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) *
          (lerchPhiIoc α β₀ s -
            ∑ k ∈ Finset.range m,
              Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
                (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s))
      else 0 := rfl

/-- Domain guard: `lerchPhi α β s = 0` whenever $\beta \le 0$. -/
@[simp, grind =]
theorem lerchPhi_of_nonpos (α : ℝ) {β : ℝ} (hβ : β ≤ 0) (s : ℂ) : lerchPhi α β s = 0 := by
  rw [lerchPhi_def, ite_eq_right (not_lt.mpr hβ)]

private lemma sub_ceil_sub_one_mem_Ioc {β : ℝ} (hβ : 0 < β) :
    β - (Nat.ceil (β - 1) : ℝ) ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨?_, by linarith [Nat.le_ceil (β - 1)]⟩
  by_cases hle : β ≤ 1
  · simp [Nat.ceil_eq_zero.mpr (by linarith : β - 1 ≤ 0), hβ]
  · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ β - 1 by linarith)]

private lemma ceil_sub_one_add_one {β : ℝ} (hβ : 0 < β) :
    Nat.ceil ((β + 1) - 1) = Nat.ceil (β - 1) + 1 := by
  rw [add_sub_cancel_right]
  by_cases hle : β ≤ 1
  · rw [Nat.ceil_eq_zero.mpr (by linarith : β - 1 ≤ 0), zero_add]
    exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hle))
      (Nat.one_le_iff_ne_zero.mpr fun h ↦ by linarith [Nat.ceil_eq_zero.mp h])
  · push Not at hle
    conv_lhs => rw [show β = (β - 1) + 1 by ring]
    exact Nat.ceil_add_one (by linarith)

private lemma lerchPhi_eq_lerchPhiIoc {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (s : ℂ) :
    lerchPhi α β s = lerchPhiIoc α β s := by
  rw [lerchPhi_def, ite_eq_left hβ0, Nat.ceil_eq_zero.mpr (by linarith : β - 1 ≤ 0)]
  simp

/-- Dirichlet series representation of `lerchPhi` on $\mathrm{Re}(s) > 1$ for all
$\alpha \in \mathbb{R}$ and $\beta > 0$. -/
theorem hasSum_lerchPhi_of_one_lt_re (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun n : ℕ ↦ Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ)) / ((n + β : ℝ) : ℂ) ^ s)
      (lerchPhi α β s) := by
  set m : ℕ := Nat.ceil (β - 1)
  set β₀ : ℝ := β - (m : ℝ)
  have hβ₀ : β₀ ∈ Ioc (0 : ℝ) 1 := sub_ceil_sub_one_mem_Ioc hβ
  have hIoc := hasSum_lerchPhiIoc α hβ₀ hs
  have hshift := (hasSum_nat_add_iff' m).mpr hIoc
  have hfin : (∑ k ∈ Finset.range m, Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) /
      (((k : ℝ) + β₀ : ℝ) : ℂ) ^ s) =
      ∑ k ∈ Finset.range m, Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
        (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [div_eq_mul_inv, cpow_neg]
  rw [hfin] at hshift
  have hmul := hshift.mul_left (Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)))
  rw [lerchPhi_def, ite_eq_left hβ]
  refine hmul.congr_fun fun n ↦ ?_
  rw [mul_div_assoc', ← Complex.exp_add,
    show -2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ) + 2 * (π : ℂ) * I * ((n + m : ℕ) : ℂ) * (α : ℂ) =
      2 * (π : ℂ) * I * (n : ℂ) * (α : ℂ) by push_cast; ring,
    show (((n + m : ℕ) : ℝ) + β₀) = (n : ℝ) + β by dsimp only [β₀]; push_cast; ring]

/-- When $\alpha \notin \mathbb{Z}$ and $\beta > 0$, `lerchPhi α β` is entire on $\mathbb{C}$. -/
theorem differentiable_lerchPhi_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) {β : ℝ} (hβ : 0 < β) :
    Differentiable ℂ (lerchPhi α β) := by
  intro s
  have hfn : lerchPhi α β = fun z ↦
      Complex.exp (-2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * (α : ℂ)) *
        (lerchPhiIoc α (β - (Nat.ceil (β - 1) : ℝ)) z -
          ∑ k ∈ Finset.range (Nat.ceil (β - 1)),
            Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
              (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ^ (-z)) :=
    funext fun z ↦ by rw [lerchPhi_def, ite_eq_left hβ]
  rw [hfn]
  refine DifferentiableAt.const_mul ?_ _
  refine (DifferentiableAt.add (differentiableAt_lerchPhiEven α _ (Or.inl hα))
    (differentiable_lerchPhiOdd α _ s)).sub ?_
  refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
  have hβ₀ : 0 < β - (Nat.ceil (β - 1) : ℝ) := (sub_ceil_sub_one_mem_Ioc hβ).1
  have hne : (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by positivity)
  have hcp : (fun z : ℂ ↦ (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) *
        (-z)) := by
    ext z; rw [cpow_def_of_ne_zero hne]
  rw [hcp]
  exact (differentiable_id.neg.const_mul _).cexp s

/-- For arbitrary $\alpha \in \mathbb{R}$ and $\beta > 0$, `lerchPhi α β` is differentiable at $s$
whenever $\alpha \notin \mathbb{Z}$ or $s \neq 1$. -/
theorem differentiableAt_lerchPhi (α : ℝ) {β : ℝ} (hβ : 0 < β) {s : ℂ}
    (hs : (∀ k : ℤ, α ≠ k) ∨ s ≠ 1) :
    DifferentiableAt ℂ (lerchPhi α β) s := by
  have hfn : lerchPhi α β = fun z ↦
      Complex.exp (-2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * (α : ℂ)) *
        (lerchPhiIoc α (β - (Nat.ceil (β - 1) : ℝ)) z -
          ∑ k ∈ Finset.range (Nat.ceil (β - 1)),
            Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
              (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ^ (-z)) :=
    funext fun z ↦ by rw [lerchPhi_def, ite_eq_left hβ]
  rw [hfn]
  refine DifferentiableAt.const_mul ?_ _
  refine (DifferentiableAt.add (differentiableAt_lerchPhiEven α _ hs)
    (differentiable_lerchPhiOdd α _ s)).sub ?_
  refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
  have hβ₀ : 0 < β - (Nat.ceil (β - 1) : ℝ) := (sub_ceil_sub_one_mem_Ioc hβ).1
  have hne : (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (by positivity)
  have hcp : (fun z : ℂ ↦ (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (((k : ℝ) + (β - (Nat.ceil (β - 1) : ℝ)) : ℝ) : ℂ) *
        (-z)) := by
    ext z; rw [cpow_def_of_ne_zero hne]
  rw [hcp]
  exact (differentiable_id.neg.const_mul _).cexp s

private lemma analyticOnNhd_lerchPhi_of_not_int {α : ℝ} (hα : ∀ k : ℤ, α ≠ k)
    {β : ℝ} (hβ : 0 < β) : AnalyticOnNhd ℂ (lerchPhi α β) Set.univ :=
  (differentiable_lerchPhi_of_not_int hα hβ).differentiableOn.analyticOnNhd isOpen_univ

/-- On the open right half-plane $\mathrm{Re}(s) > 0$, `lerchPhi` agrees with `lerchZeta`
everywhere. -/
theorem lerchPhi_eq_lerchZeta_of_re_pos (α β : ℝ) {s : ℂ} (hs : 0 < s.re) :
    lerchPhi α β s = lerchZeta α β s := by
  by_cases hβ : 0 < β
  · by_cases hα : ∃ k : ℤ, α = k
    · rcases hα with ⟨k, rfl⟩
      rw [lerchPhi_def, ite_eq_left hβ, lerchZeta_of_int ⟨k, rfl⟩ hβ s]
      dsimp only
      rw [lerchPhiIoc_of_int rfl s]
      have hexp_m : Complex.exp (-2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * ((k : ℝ) : ℂ)) =
          1 := by
        rw [show -2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * ((k : ℝ) : ℂ) =
            (((-(Nat.ceil (β - 1) : ℤ) * k) : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp_m, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp_j : Complex.exp (2 * (π : ℂ) * I * (j : ℂ) * ((k : ℝ) : ℂ)) = 1 := by
        rw [show 2 * (π : ℂ) * I * (j : ℂ) * ((k : ℝ) : ℂ) =
            (((j : ℤ) * k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp_j, one_mul]
    · have hnot : ∀ k : ℤ, α ≠ k := fun k hk ↦ hα ⟨k, hk⟩
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
      have ha1 : AnalyticOnNhd ℂ (lerchPhi α β) {z : ℂ | 0 < z.re} :=
        (analyticOnNhd_lerchPhi_of_not_int hnot hβ).mono (subset_univ _)
      have ha2 : AnalyticOnNhd ℂ (lerchZeta α β) {z : ℂ | 0 < z.re} :=
        (differentiableOn_lerchZeta_of_not_int hnot hβ).analyticOnNhd hopen
      have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), lerchPhi α β z = lerchZeta α β z := by
        refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
        have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
        filter_upwards [hmem] with z hz
        have h1 := hasSum_lerchPhi_of_one_lt_re α hβ hz
        have h2 := hasSum_lerchZeta_of_one_lt_re α hβ hz
        exact h1.unique h2
      exact ha1.eqOn_of_preconnected_of_frequently_eq ha2 hpre
        (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hfreq hs
  · rw [lerchPhi_of_nonpos α (not_lt.mp hβ), lerchZeta_of_nonpos α (not_lt.mp hβ)]

/-- Integer periodicity of `lerchPhi` in $\alpha$:
$\phi(\alpha + k, \beta; s) = \phi(\alpha, \beta; s)$ for every $k \in \mathbb{Z}$. -/
@[simp, grind =]
theorem lerchPhi_add_intCast (α : ℝ) (k : ℤ) (β : ℝ) (s : ℂ) :
    lerchPhi (α + (k : ℝ)) β s = lerchPhi α β s := by
  by_cases hβ : 0 < β
  · rw [lerchPhi_def, ite_eq_left hβ, lerchPhi_def, ite_eq_left hβ]
    dsimp only
    have hexp_m : Complex.exp (-2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) *
        ((α + (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * (α : ℂ)) := by
      rw [show -2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * ((α + (k : ℝ) : ℝ) : ℂ) =
          -2 * (π : ℂ) * I * ((Nat.ceil (β - 1) : ℕ) : ℂ) * (α : ℂ) +
            ((-(Nat.ceil (β - 1) : ℤ) * k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hIoc : lerchPhiIoc (α + (k : ℝ)) (β - (Nat.ceil (β - 1) : ℝ)) s =
        lerchPhiIoc α (β - (Nat.ceil (β - 1) : ℝ)) s := by
      rw [lerchPhiIoc_def, lerchPhiEven_add_int, lerchPhiOdd_add_int, ← lerchPhiIoc_def]
    rw [hexp_m, hIoc]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_j : Complex.exp (2 * (π : ℂ) * I * (j : ℂ) * ((α + (k : ℝ) : ℝ) : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (j : ℂ) * (α : ℂ)) := by
      rw [show 2 * (π : ℂ) * I * (j : ℂ) * ((α + (k : ℝ) : ℝ) : ℂ) =
          2 * (π : ℂ) * I * (j : ℂ) * (α : ℂ) +
            (((j : ℤ) * k : ℤ) : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_j]
  · rw [lerchPhi_of_nonpos _ (not_lt.mp hβ), lerchPhi_of_nonpos _ (not_lt.mp hβ)]

/-- Unit periodicity of `lerchPhi` in $\alpha$. -/
@[simp, grind =]
theorem lerchPhi_add_one (α β : ℝ) (s : ℂ) : lerchPhi (α + 1) β s = lerchPhi α β s := by
  simpa using lerchPhi_add_intCast α 1 β s

/-- Unit shift identity of `lerchPhi` in $\beta > 0$:
$\phi(\alpha, \beta + 1; s) = e^{-2\pi i \alpha} (\phi(\alpha, \beta; s) - \beta^{-s})$. -/
theorem lerchPhi_beta_add_one (α : ℝ) {β : ℝ} (hβ : 0 < β) (s : ℂ) :
    lerchPhi α (β + 1) s =
      Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) * (lerchPhi α β s - (β : ℂ) ^ (-s)) := by
  have hβ1 : 0 < β + 1 := by linarith
  rw [lerchPhi_def, ite_eq_left hβ1, lerchPhi_def, ite_eq_left hβ, ceil_sub_one_add_one hβ]
  dsimp only
  set m : ℕ := Nat.ceil (β - 1)
  set β₀ : ℝ := β - (m : ℝ)
  have hβ₀_eq : β + 1 - ((m + 1 : ℕ) : ℝ) = β₀ := by dsimp only [β₀]; push_cast; ring
  rw [hβ₀_eq, Finset.sum_range_succ]
  have hlast : (((m : ℝ) + β₀ : ℝ) : ℂ) = (β : ℂ) := by dsimp only [β₀]; push_cast; ring
  rw [hlast]
  have hexp_succ : Complex.exp (-2 * (π : ℂ) * I * ((m + 1 : ℕ) : ℂ) * (α : ℂ)) =
      Complex.exp (-2 * (π : ℂ) * I * (α : ℂ)) *
        Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_cancel : Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) *
      Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ) +
        2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ) = 0 by ring, Complex.exp_zero]
  rw [hexp_succ, mul_assoc]
  congr 1
  calc Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) *
        (lerchPhiIoc α β₀ s - (∑ k ∈ Finset.range m,
          Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
            (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s) +
          Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) * (β : ℂ) ^ (-s)))
      = Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) *
          (lerchPhiIoc α β₀ s - ∑ k ∈ Finset.range m,
            Complex.exp (2 * (π : ℂ) * I * (k : ℂ) * (α : ℂ)) *
              (((k : ℝ) + β₀ : ℝ) : ℂ) ^ (-s)) -
        (Complex.exp (-2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (α : ℂ))) * (β : ℂ) ^ (-s) := by ring
    _ = _ := by rw [hexp_cancel, one_mul]

end LerchPhiContinuation

section LerchFunctionalEquation

private lemma lerchPhiEven_symm_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (a : ℝ) (s : ℂ) :
    lerchPhiEven (-a) x s =
      (lerchPhi (-a) x s + Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhi a (1 - x) s) / 2 := by
  have hx1_pos : 0 < 1 - x := by linarith
  have hx1_le : 1 - x ≤ 1 := by linarith
  rw [lerchPhi_eq_lerchPhiIoc hx0 hx1.le s, lerchPhi_eq_lerchPhiIoc hx1_pos hx1_le s,
    lerchPhiIoc_def, lerchPhiIoc_def]
  have heven : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiEven a (1 - x) s =
      lerchPhiEven (-a) x s := by
    have hsuf : ∀ z : ℂ, 1 < z.re →
        Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiEven a (1 - x) z =
          lerchPhiEven (-a) x z := fun z hz ↦ by
      have h1 := hasSum_lerchPhiEven (-a) x hz
      have h2 := (hasSum_lerchPhiEven a (1 - x) hz).mul_left
        (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)))
      have h2' := ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))).hasSum_iff.mpr h2
      refine h2'.unique (h1.congr_fun fun n ↦ ?_)
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
      rw [show ((-n : ℤ) - 1 : ℤ) = (-n - 1 : ℤ) by ring]
      have hexp : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (((-n - 1 : ℤ) : ℂ)) * (a : ℂ)) =
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((-a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have habs : |((-n - 1 : ℤ) : ℝ) + (1 - x)| = |(n : ℝ) + x| := by
        rw [show ((-n - 1 : ℤ) : ℝ) + (1 - x) = -((n : ℝ) + x) by push_cast; ring, abs_neg]
      rw [mul_div_assoc', mul_div_assoc', hexp, habs]
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (rank_real_complex ▸ Nat.one_lt_ofNat) 1).isPreconnected
    have ha1 : AnalyticOnNhd ℂ
        (fun z ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiEven a (1 - x) z)
        ({1}ᶜ : Set ℂ) :=
      DifferentiableOn.analyticOnNhd
        (fun z hz ↦ ((differentiableAt_lerchPhiEven a (1 - x) (Or.inr hz)).const_mul
          _).differentiableWithinAt)
        hopen
    have ha2 : AnalyticOnNhd ℂ (lerchPhiEven (-a) x) ({1}ᶜ : Set ℂ) :=
      DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (differentiableAt_lerchPhiEven (-a) x (Or.inr hz)).differentiableWithinAt) hopen
    have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
        Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiEven a (1 - x) w =
          lerchPhiEven (-a) x w := by
      refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re)] with w hw
      exact hsuf w hw
    have heq_on : EqOn
        (fun z ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiEven a (1 - x) z)
        (lerchPhiEven (-a) x) ({1}ᶜ : Set ℂ) :=
      ha1.eqOn_of_preconnected_of_frequently_eq ha2 hpre
        (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hfreq
    rcases eq_or_ne s 1 with rfl | hs1
    · have hkf : ∀ t : ℝ, Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchEvenKernel a (1 - x) t =
          lerchEvenKernel (-a) x t := fun t ↦ by
        rcases le_or_gt t 0 with ht | ht
        · simp [lerchEvenKernel_of_nonpos _ _ ht]
        · rw [← (hasSum_int_lerchEvenKernel (-a) x ht).tsum_eq,
            ← (hasSum_int_lerchEvenKernel a (1 - x) ht).tsum_eq, ← tsum_mul_left]
          refine (Equiv.tsum_eq ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))) _).symm.trans
            (tsum_congr fun n ↦ ?_)
          simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
          rw [show ((-n : ℤ) - 1 : ℤ) = (-n - 1 : ℤ) by ring, ← mul_assoc, ← Complex.exp_add,
            show ((-n - 1 : ℤ) : ℝ) + (1 - x) = -((n : ℝ) + x) by push_cast; ring, neg_sq]
          congr 2; push_cast; ring
      have hf0_1 : lerchEvenConst a (1 - x) = 0 :=
        lerchEvenConst_of_not_int a fun n hn ↦ by
          have hx_eq : x = (n : ℝ) + 1 := by linarith
          rcases le_or_gt n (-1) with hn1 | hn0
          · have : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : n + 1 ≤ 0)
            linarith
          · have : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ n + 1)
            linarith
      have hf0_2 : lerchEvenConst (-a) x = 0 :=
        lerchEvenConst_of_not_int (-a) fun n hn ↦ by
          have hx_eq : x = -(n : ℝ) := by linarith
          rcases le_or_gt n 0 with hn0 | hn1
          · have : (1 : ℝ) ≤ -(n : ℝ) := by
              rcases eq_or_lt_of_le hn0 with rfl | hn_neg
              · norm_num at hx_eq; linarith
              · exact_mod_cast (by omega : 1 ≤ -n)
            linarith
          · have : -(n : ℝ) ≤ 0 := by exact_mod_cast (by omega : -n ≤ 0)
            linarith
      have hεg : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
          ((lerchEvenFEPair a (1 - x)).ε * (lerchEvenFEPair a (1 - x)).g₀) =
          (lerchEvenFEPair (-a) x).ε * (lerchEvenFEPair (-a) x).g₀ := by
        rw [(by rfl : (lerchEvenFEPair a (1 - x)).ε =
              Complex.exp (-2 * (π : ℂ) * I * ((1 - x : ℝ) : ℂ) * (a : ℂ))),
          (by rfl : (lerchEvenFEPair a (1 - x)).g₀ = lerchEvenConst (-(1 - x)) a),
          (by rfl : (lerchEvenFEPair (-a) x).ε =
              Complex.exp (-2 * (π : ℂ) * I * (x : ℂ) * ((-a : ℝ) : ℂ))),
          (by rfl : (lerchEvenFEPair (-a) x).g₀ = lerchEvenConst (-x) (-a)),
          lerchEvenConst_eq_ite_addCircle, lerchEvenConst_eq_ite_addCircle]
        have hiff : (a : UnitAddCircle) = 0 ↔ ((-a : ℝ) : UnitAddCircle) = 0 := by
          rw [AddCircle.coe_neg, neg_eq_zero]
        by_cases ha : (a : UnitAddCircle) = 0
        · have hna : ((-a : ℝ) : UnitAddCircle) = 0 := hiff.mp ha
          rw [ite_eq_left ha, ite_eq_left hna]
          rw [AddCircle.coe_eq_zero_iff] at ha
          rcases ha with ⟨m, hm⟩
          rw [zsmul_one] at hm
          have ha_eq : a = (m : ℝ) := hm.symm
          rw [ha_eq]
          have hexp1 : Complex.exp (2 * (π : ℂ) * I * ((m : ℝ) : ℂ)) = 1 := by
            rw [show 2 * (π : ℂ) * I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * (π : ℂ) * I) by
              push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
          have hexp2 : Complex.exp (-2 * (π : ℂ) * I * ((1 - x : ℝ) : ℂ) * ((m : ℝ) : ℂ)) *
              Complex.exp (-2 * (π : ℂ) * I * ((m : ℝ) : ℂ) * ((-(1 - x) : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add, show -2 * (π : ℂ) * I * ((1 - x : ℝ) : ℂ) * ((m : ℝ) : ℂ) +
                -2 * (π : ℂ) * I * ((m : ℝ) : ℂ) * ((-(1 - x) : ℝ) : ℂ) = 0 by push_cast; ring,
              Complex.exp_zero]
          have hexp3 : Complex.exp (-2 * (π : ℂ) * I * (x : ℂ) * ((-m : ℝ) : ℂ)) *
              Complex.exp (-2 * (π : ℂ) * I * ((-m : ℝ) : ℂ) * ((-x : ℝ) : ℂ)) = 1 := by
            rw [← Complex.exp_add, show -2 * (π : ℂ) * I * (x : ℂ) * ((-m : ℝ) : ℂ) +
                -2 * (π : ℂ) * I * ((-m : ℝ) : ℂ) * ((-x : ℝ) : ℂ) = 0 by push_cast; ring,
              Complex.exp_zero]
          push_cast at hexp1 hexp2 hexp3 ⊢
          rw [hexp1, one_mul, hexp2, hexp3]
        · have hna : ((-a : ℝ) : UnitAddCircle) ≠ 0 := mt hiff.mpr ha
          rw [ite_eq_right ha, ite_eq_right hna, mul_zero, mul_zero, mul_zero]
      have hmod : (fun t : ℝ ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
            (lerchEvenFEPair a (1 - x)).f_modif t) = (lerchEvenFEPair (-a) x).f_modif := by
        ext t
        simp only [WeakFEPair.f_modif, Pi.add_apply, mul_add]
        have hf_eq : (lerchEvenFEPair a (1 - x)).f = lerchEvenKernel a (1 - x) := rfl
        have hf'_eq : (lerchEvenFEPair (-a) x).f = lerchEvenKernel (-a) x := rfl
        have hf0_eq1 : (lerchEvenFEPair a (1 - x)).f₀ = 0 := hf0_1
        have hf0_eq2 : (lerchEvenFEPair (-a) x).f₀ = 0 := hf0_2
        have hL : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
              (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair a (1 - x)).f u -
                (lerchEvenFEPair a (1 - x)).f₀) t =
            (Ioi 1).indicator (fun u ↦ (lerchEvenFEPair (-a) x).f u -
              (lerchEvenFEPair (-a) x).f₀) t := by
          by_cases ht : t ∈ Ioi 1
          · rw [indicator_of_mem ht, indicator_of_mem ht, hf0_eq1, hf0_eq2, sub_zero, sub_zero,
              hf_eq, hf'_eq, hkf t]
          · simp [indicator_of_notMem ht]
        have hR : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
              (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair a (1 - x)).f u -
                ((lerchEvenFEPair a (1 - x)).ε * ↑(u ^ (-(lerchEvenFEPair a (1 - x)).k))) •
                  (lerchEvenFEPair a (1 - x)).g₀) t =
            (Ioo 0 1).indicator (fun u ↦ (lerchEvenFEPair (-a) x).f u -
              ((lerchEvenFEPair (-a) x).ε * ↑(u ^ (-(lerchEvenFEPair (-a) x).k))) •
                (lerchEvenFEPair (-a) x).g₀) t := by
          by_cases ht : t ∈ Ioo 0 1
          · rw [indicator_of_mem ht, indicator_of_mem ht, hf_eq, hf'_eq]
            simp only [smul_eq_mul, mul_sub]
            rw [hkf t]
            congr 1
            have hk1 : (lerchEvenFEPair a (1 - x)).k = 1 / 2 := rfl
            have hk2 : (lerchEvenFEPair (-a) x).k = 1 / 2 := rfl
            rw [hk1, hk2]
            calc Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
                  ((lerchEvenFEPair a (1 - x)).ε * ↑(t ^ (-(1 / 2 : ℝ))) *
                    (lerchEvenFEPair a (1 - x)).g₀)
                = ↑(t ^ (-(1 / 2 : ℝ))) *
                    (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
                      ((lerchEvenFEPair a (1 - x)).ε * (lerchEvenFEPair a (1 - x)).g₀)) := by
                  ring
              _ = ↑(t ^ (-(1 / 2 : ℝ))) *
                    ((lerchEvenFEPair (-a) x).ε * (lerchEvenFEPair (-a) x).g₀) := by rw [hεg]
              _ = _ := by ring
          · simp [indicator_of_notMem ht]
        rw [hL, hR]
      have hΛ : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
            (lerchEvenFEPair a (1 - x)).Λ (1 / 2) =
          (lerchEvenFEPair (-a) x).Λ (1 / 2) := by
        simp only [WeakFEPair.Λ, WeakFEPair.Λ₀]
        have hf0_eq1 : (lerchEvenFEPair a (1 - x)).f₀ = 0 := hf0_1
        have hf0_eq2 : (lerchEvenFEPair (-a) x).f₀ = 0 := hf0_2
        have hk1 : (lerchEvenFEPair a (1 - x)).k = 1 / 2 := rfl
        have hk2 : (lerchEvenFEPair (-a) x).k = 1 / 2 := rfl
        rw [hf0_eq1, hf0_eq2, hk1, hk2]
        have hmellin : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
              mellin (lerchEvenFEPair a (1 - x)).f_modif (1 / 2) =
            mellin (lerchEvenFEPair (-a) x).f_modif (1 / 2) := by
          rw [← hmod]
          simpa [smul_eq_mul] using
            (mellin_const_smul (f := (lerchEvenFEPair a (1 - x)).f_modif)
              (c := Complex.exp (2 * (π : ℂ) * I * (a : ℂ))) (s := 1 / 2)).symm
        simp only [smul_eq_mul, mul_zero, sub_zero, mul_sub]
        rw [hmellin]
        congr 1
        rw [← mul_div_right_comm]
        rw [show (1 / 2 : ℝ) - (1 / 2 : ℂ) = 0 by push_cast; ring]
        simp
      rw [lerchPhiEven_def, lerchPhiEven_def, Function.update_of_ne one_ne_zero,
        Function.update_of_ne one_ne_zero, lerchCompletedEven_def, lerchCompletedEven_def]
      calc Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
            ((lerchEvenFEPair a (1 - x)).Λ (1 / 2) / 2 / Gammaℝ 1)
          = (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
              (lerchEvenFEPair a (1 - x)).Λ (1 / 2)) / 2 / Gammaℝ 1 := by ring
        _ = (lerchEvenFEPair (-a) x).Λ (1 / 2) / 2 / Gammaℝ 1 := by rw [hΛ]
    · exact heq_on hs1
  have hodd : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiOdd a (1 - x) s =
      -lerchPhiOdd (-a) x s := by
    have ha1 : AnalyticOnNhd ℂ
        (fun z ↦ Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiOdd a (1 - x) z) Set.univ :=
      ((differentiable_lerchPhiOdd a (1 - x)).const_mul _).differentiableOn.analyticOnNhd
        isOpen_univ
    have ha2 : AnalyticOnNhd ℂ (fun z ↦ -lerchPhiOdd (-a) x z) Set.univ :=
      (differentiable_lerchPhiOdd (-a) x).neg.differentiableOn.analyticOnNhd isOpen_univ
    have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ),
        Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhiOdd a (1 - x) w =
          -lerchPhiOdd (-a) x w := by
      refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re)] with w hw
      have h1 := (hasSum_lerchPhiOdd (-a) x hw).neg
      have h2 := (hasSum_lerchPhiOdd a (1 - x) hw).mul_left
        (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)))
      have h2' := ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))).hasSum_iff.mpr h2
      refine h2'.unique (h1.congr_fun fun n ↦ ?_)
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
      rw [show ((-n : ℤ) - 1 : ℤ) = (-n - 1 : ℤ) by ring]
      have hexp : Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (((-n - 1 : ℤ) : ℂ)) * (a : ℂ)) =
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((-a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have habs : |((-n - 1 : ℤ) : ℝ) + (1 - x)| = |(n : ℝ) + x| := by
        rw [show ((-n - 1 : ℤ) : ℝ) + (1 - x) = -((n : ℝ) + x) by push_cast; ring, abs_neg]
      have hsgn : SignType.sign (((-n - 1 : ℤ) : ℝ) + (1 - x)) = -SignType.sign ((n : ℝ) + x) := by
        rw [show ((-n - 1 : ℤ) : ℝ) + (1 - x) = -((n : ℝ) + x) by push_cast; ring, Left.sign_neg]
      rw [hsgn, SignType.coe_neg, neg_mul, neg_div, neg_div, mul_neg, mul_div_assoc',
        mul_div_assoc', habs]
      calc -(Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
            ((SignType.sign ((n : ℝ) + x) : ℂ) *
              Complex.exp (2 * (π : ℂ) * I * (((-n - 1 : ℤ) : ℂ)) * (a : ℂ))) /
            ((|(n : ℝ) + x| : ℝ) : ℂ) ^ w / 2)
          = -((SignType.sign ((n : ℝ) + x) : ℂ) *
              (Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) *
                Complex.exp (2 * (π : ℂ) * I * (((-n - 1 : ℤ) : ℂ)) * (a : ℂ))) /
              ((|(n : ℝ) + x| : ℝ) : ℂ) ^ w / 2) := by ring
        _ = -((SignType.sign ((n : ℝ) + x) : ℂ) *
              Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((-a : ℝ) : ℂ)) /
              ((|(n : ℝ) + x| : ℝ) : ℂ) ^ w / 2) := by rw [hexp]
    exact ha1.eqOn_of_preconnected_of_frequently_eq ha2 isPreconnected_univ (mem_univ (2 : ℂ)) hfreq
      (mem_univ s)
  rw [mul_add, heven, hodd]; ring

private lemma lerchPhiOdd_symm_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (a : ℝ) (s : ℂ) :
    lerchPhiOdd (-a) x s =
      (lerchPhi (-a) x s - Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) * lerchPhi a (1 - x) s) / 2 := by
  have hx1_pos : 0 < 1 - x := by linarith
  have hx1_le : 1 - x ≤ 1 := by linarith
  have h1 := lerchPhiEven_symm_one_sub hx0 hx1 a s
  rw [lerchPhi_eq_lerchPhiIoc hx0 hx1.le s, lerchPhi_eq_lerchPhiIoc hx1_pos hx1_le s,
    lerchPhiIoc_def, lerchPhiIoc_def] at h1 ⊢
  linear_combination -h1

/-- Lerch's functional equation (Lerch 1887 / Berndt 1972) on the fundamental domain
$0 < x < 1$, $0 < a \le 1$, for all $s \in \mathbb{C} \setminus (-\mathbb{N})$ with
$a \neq 1 \vee s \neq 1$. -/
theorem lerchPhi_one_sub {x a : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (ha0 : 0 < a) (ha1 : a ≤ 1)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) (has : a ≠ 1 ∨ s ≠ 1) :
    lerchPhi x a (1 - s) =
      Complex.Gamma s / (2 * (π : ℂ)) ^ s *
        (Complex.exp ((π : ℂ) * I * s / 2 - 2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
            lerchPhi (-a) x s +
          Complex.exp (-(π : ℂ) * I * s / 2 + 2 * (π : ℂ) * I * (a : ℂ) * (1 - (x : ℂ))) *
            lerchPhi a (1 - x) s) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have ha_ne0 : (a : UnitAddCircle) ≠ 0 ∨ 1 - s ≠ 0 := by
    rcases has with ha1' | hs1
    · left
      rw [ne_eq, AddCircle.coe_eq_zero_iff]
      rintro ⟨k, hk⟩
      rw [zsmul_one] at hk
      have hka : a = (k : ℝ) := hk.symm
      rcases le_or_gt k 0 with hk0 | hk1
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        linarith
      · have hk_ge1 : (1 : ℤ) ≤ k := hk1
        rcases eq_or_lt_of_le hk_ge1 with rfl | hk2
        · exact ha1' (by simpa using hka)
        · have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
          linarith
    · right; exact sub_ne_zero.mpr hs1.symm
  have heven_def : lerchPhiEven x a (1 - s) = lerchCompletedEven x a (1 - s) / Gammaℝ (1 - s) := by
    rw [lerchPhiEven_def]
    rcases ne_or_eq (1 - s) 0 with h | h1s
    · rw [Function.update_of_ne h]
    · have hna : (a : UnitAddCircle) ≠ 0 := ha_ne0.resolve_right (not_not.mpr h1s)
      have hconst0 : lerchEvenConst x a = 0 := by
        rw [lerchEvenConst_eq_ite_addCircle, ite_eq_right hna]
      rw [h1s, Function.update_self, hconst0, neg_zero, zero_div, Gammaℝ,
        show -(0 : ℂ) / 2 = 0 by ring, show (0 : ℂ) / 2 = 0 by ring, Complex.Gamma_zero,
        mul_zero, div_zero]
  have heven_s : lerchPhiEven (-a) x s = lerchCompletedEven (-a) x s / Gammaℝ s := by
    rw [lerchPhiEven_def, Function.update_of_ne hs0]
  have heven_fe : lerchPhiEven x a (1 - s) =
      Gammaℂ s * Complex.cos ((π : ℂ) * s / 2) *
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) * lerchPhiEven (-a) x s := by
    rw [heven_def, div_eq_mul_inv, lerchCompletedEven_one_sub, inv_Gammaℝ_one_sub hs, heven_s]
    have hGr : Gammaℝ s ≠ 0 := by
      rw [ne_eq, Gammaℝ_eq_zero_iff, not_exists]
      intro n hn
      exact hs (2 * n) (by push_cast [hn]; ring)
    field_simp [hGr]
  have hodd_fe : lerchPhiOdd x a (1 - s) =
      I * Gammaℂ s * Complex.sin ((π : ℂ) * s / 2) *
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) * lerchPhiOdd (-a) x s := by
    rw [lerchPhiOdd_def, show (1 - s) + 1 = 2 - s by ring, div_eq_mul_inv,
      lerchCompletedOdd_one_sub, inv_Gammaℝ_two_sub hs]
    have hGr1 : Gammaℝ (s + 1) ≠ 0 := by
      rw [ne_eq, Gammaℝ_eq_zero_iff, not_exists]
      intro n hn
      exact hs (2 * n + 1) (by
        push_cast
        have h1 : s = -(2 * (n : ℂ)) - 1 := eq_sub_of_add_eq hn
        rw [h1]; ring)
    rw [lerchPhiOdd_def]
    field_simp [hGr1]
  rw [lerchPhi_eq_lerchPhiIoc ha0 ha1 (1 - s), lerchPhiIoc_def, heven_fe, hodd_fe,
    lerchPhiEven_symm_one_sub hx0 hx1 a s, lerchPhiOdd_symm_one_sub hx0 hx1 a s, Gammaℂ_def,
    Complex.cos, Complex.sin, cpow_neg]
  have hexp_p : Complex.exp ((π : ℂ) * I * s / 2 - 2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) =
      Complex.exp ((π : ℂ) * s / 2 * I) *
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_m : Complex.exp (-(π : ℂ) * I * s / 2 + 2 * (π : ℂ) * I * (a : ℂ) * (1 - (x : ℂ))) =
      Complex.exp (-((π : ℂ) * s / 2) * I) *
        Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
        Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hpi_nz : (2 * (π : ℂ)) ^ s ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))
  rw [hexp_p, hexp_m, show (π : ℂ) * s / 2 * I = (π : ℂ) * s / 2 * I by rfl,
    show -((π : ℂ) * s / 2) * I = -((π : ℂ) * s / 2 * I) by ring]
  generalize Complex.exp ((π : ℂ) * s / 2 * I) = eP
  generalize Complex.exp (-((π : ℂ) * s / 2 * I)) = eM
  generalize Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) = eAx
  generalize Complex.exp (2 * (π : ℂ) * I * (a : ℂ)) = eA
  generalize lerchPhi (-a) x s = L1
  generalize lerchPhi a (1 - x) s = L2
  field_simp [I_ne_zero, hpi_nz]
  rw [I_sq]; ring

/-- Removable-singularity limit form of Lerch's functional equation valid for **every**
$s \in \mathbb{C}$ when $0 < x < 1$ and $0 < a \le 1$. -/
theorem tendsto_lerchPhi_one_sub_nhdsNE {x a : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (s : ℂ) :
    Tendsto (fun z : ℂ ↦
        Complex.Gamma z / (2 * (π : ℂ)) ^ z *
          (Complex.exp ((π : ℂ) * I * z / 2 - 2 * (π : ℂ) * I * (a : ℂ) * (x : ℂ)) *
              lerchPhi (-a) x z +
            Complex.exp (-(π : ℂ) * I * z / 2 + 2 * (π : ℂ) * I * (a : ℂ) * (1 - (x : ℂ))) *
              lerchPhi a (1 - x) z))
      (𝓝[≠] s) (𝓝 (lerchPhi x a (1 - s))) := by
  have hx_not_int : ∀ k : ℤ, x ≠ k := fun k hk ↦ by
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  have hcont : ContinuousAt (fun z : ℂ ↦ lerchPhi x a (1 - z)) s :=
    ((differentiable_lerchPhi_of_not_int hx_not_int ha0).comp
      ((differentiable_const 1).sub differentiable_id)).continuous.continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hne_one : ∀ᶠ z in 𝓝[≠] s, z ≠ 1 := by
    by_cases hs1 : s = 1
    · subst hs1; exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin hs1
  have hne_neg : ∀ᶠ z in 𝓝[≠] s, ∀ n : ℕ, z ≠ -(n : ℂ) := by
    have hre : ∀ᶠ z in 𝓝[≠] s, |z.re - s.re| < 1 / 2 := by
      refine nhdsWithin_le_nhds ?_
      have hcont_re : ContinuousAt (fun z : ℂ ↦ |z.re - s.re|) s :=
        continuous_abs.continuousAt.comp (Complex.continuous_re.continuousAt.sub continuousAt_const)
      exact hcont_re.preimage_mem_nhds (Iio_mem_nhds (by norm_num : |s.re - s.re| < 1 / 2))
    let N : ℕ := Nat.ceil (-s.re + 1)
    have hfin : ∀ᶠ z in 𝓝[≠] s, ∀ n ∈ Finset.range (N + 1), z ≠ -(n : ℂ) := by
      rw [eventually_all_finset]
      intro n _
      by_cases hsn : s = -(n : ℂ)
      · subst hsn; exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin hsn
    filter_upwards [hre, hfin] with z hz_re hz_fin n hn
    by_cases hlt : n < N + 1
    · exact hz_fin n (Finset.mem_range.mpr hlt) hn
    · push Not at hlt
      have hN_le : -s.re + 1 ≤ (N : ℝ) := Nat.le_ceil _
      have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      have hre_eq : z.re = -(n : ℝ) := by rw [hn]; simp
      linarith [(abs_lt.mp hz_re).1]
  filter_upwards [hne_one, hne_neg] with z hz1 hz_neg
  exact lerchPhi_one_sub hx0 hx1 ha0 ha1 hz_neg (Or.inr hz1)

end LerchFunctionalEquation

end LerchZeta
