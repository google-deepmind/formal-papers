/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BarnesG
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Normalized Multiple Gamma and Multiple Sine Functions (Orders 1 and 2)

This module develops the Koyama--Kurokawa normalized multiple gamma functions $\Gamma_1, \Gamma_2$
and multiple sine functions $S_1, S_2$, together with the complex shift functional equation for
the Barnes $G$-function and the Selberg phase integral identity relating
$\exp\bigl(-2 n \int_{1/2}^s \pi (t - 1/2) \tan(\pi (t - 1/2))\,dt\bigr)$ to $S_2(s) S_2(s + 1)$
and ratios of $\Gamma_2$.

## Main declarations

* `Complex.normGammaOne`, `Complex.normSineOne`: normalized gamma and sine functions of order $1$,
  with `Complex.normSineOne_eq_two_mul_sin`, `Complex.normGammaOne_ne_zero`,
  `Complex.normGammaOne_add_one`, and `Complex.meromorphic_normGammaOne`.
* `Complex.barnesG_one`, `Complex.barnesG_two`, `Complex.barnesG_add_one`: complex normalizations
  and global shift recurrence for `AutomorphicForm.barnesG`.
* `Complex.normGammaTwo`, `Complex.normSineTwo`: normalized double gamma and double sine functions,
  with `Complex.normGammaTwo_one`, `Complex.normGammaTwo_ne_zero`,
  `Complex.meromorphic_normGammaTwo`, `Complex.differentiableAt_normGammaTwo`,
  `Complex.analyticAt_normGammaTwo`, `Complex.normGammaTwo_eq_mul_shift`,
  `Complex.normGammaTwo_add_one`, `Complex.normSineTwo_eq_barnesG_ratio`,
  `Complex.normSineTwo_one`, `Complex.normSineTwo_half`, `Complex.normSineTwo_ne_zero`,
  `Complex.meromorphic_normSineTwo`, `Complex.differentiableAt_normSineTwo`,
  `Complex.normSineTwo_mul_two_sub`, `Complex.normSineTwo_three_halves_mul_half`,
  `Complex.normSineTwo_add_one`, `Complex.normSineTwo_eq_shift_mul`,
  `Complex.normSineTwo_add_two`, and `Complex.normSineTwo_add_two_div`.
* `Complex.logDeriv_normSineTwo`, `Complex.hasDerivAt_normSineTwo`: logarithmic derivative and
  first-order differential equation of $S_2$.
* `Complex.selbergPhaseIntegral`, `Complex.selbergPhaseIntegral_half`,
  `Complex.hasDerivAt_selbergPhaseIntegral`,
  `Complex.exp_mul_selbergPhaseIntegral_eq_normSineTwo`,
  `Complex.exp_mul_selbergPhaseIntegral_eq_normGammaTwo_ratio`: the Selberg phase integral and its
  exponential double-sine and double-gamma identities on $0 < \mathrm{Re}(s) < 1$.

## References

* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Complex

/-! ### Private auxiliary helpers -/

private lemma twoPi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

private lemma twoPi_ne_zero : (2 * (Real.pi : ℂ)) ≠ 0 := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
  exact ofReal_ne_zero.mpr twoPi_pos.ne'

private lemma sqrt_twoPi_ne_zero : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr twoPi_pos).ne'

private lemma twoPi_cpow_ne_zero (z : ℂ) : (2 * (Real.pi : ℂ)) ^ z ≠ 0 := by
  rw [cpow_def_of_ne_zero twoPi_ne_zero]
  exact exp_ne_zero _

private lemma differentiable_twoPi_cpow :
    Differentiable ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z) := by
  have heq : (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ z) =
      fun z : ℂ ↦ exp (log (2 * (Real.pi : ℂ)) * z) :=
    funext fun z ↦ cpow_def_of_ne_zero twoPi_ne_zero z
  rw [heq]
  exact differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)

private lemma twoPi_cpow_half :
    (2 * (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow twoPi_pos.le, ← Real.sqrt_eq_rpow]

private lemma nonneg_int_compl_of_ne_int {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) (n : ℕ) :
    s ≠ -(n : ℂ) := fun h ↦ hs (-n) (by push_cast; exact h)

private lemma two_sub_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ k ∨ k = 1) (n : ℕ) :
    2 - s ≠ -(n : ℂ) := fun h ↦ by
  have h1 : s = ((n + 2 : ℤ) : ℂ) := by push_cast; linear_combination -h
  rcases hs (n + 2) with hne | heq
  · exact hne h1
  · omega

private lemma self_ne_neg_nat_of_int_or_one {s : ℂ} (hs : ∀ k : ℤ, s ≠ k ∨ k = 1) (n : ℕ) :
    s ≠ -(n : ℂ) := fun h ↦ by
  rcases hs (-n) with hne | heq
  · exact hne (by push_cast; exact h)
  · omega

private lemma barnesG_ne_zero_of_ne_neg_nat {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    AutomorphicForm.barnesG s ≠ 0 := fun h0 ↦ by
  obtain ⟨n, hn⟩ := (AutomorphicForm.barnesG_eq_zero_iff s).mp h0
  exact hs n hn

private lemma logDeriv_twoPi_cpow_linear (a b s : ℂ) :
    logDeriv (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (a * z + b)) s =
      a * log (2 * (Real.pi : ℂ)) := by
  have heq : (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (a * z + b)) =
      fun z : ℂ ↦ exp (log (2 * (Real.pi : ℂ)) * (a * z + b)) :=
    funext fun z ↦ cpow_def_of_ne_zero twoPi_ne_zero _
  rw [heq, logDeriv_apply]
  have harg : HasDerivAt (fun z : ℂ ↦ log (2 * (Real.pi : ℂ)) * (a * z + b))
      (log (2 * (Real.pi : ℂ)) * a) s := by
    have hlin : HasDerivAt (fun z : ℂ ↦ a * z + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    exact hlin.const_mul (log (2 * (Real.pi : ℂ)))
  rw [harg.cexp.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _), mul_comm]

private lemma logDeriv_barnesG_eq {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    logDeriv AutomorphicForm.barnesG s =
      log (2 * (Real.pi : ℂ)) / 2 - 1 / 2 - (s - 1) + (s - 1) * digamma s := by
  have hcomp : AutomorphicForm.barnesG =
      fun w : ℂ ↦ AutomorphicForm.barnesGPlusOne (w - 1) :=
    funext AutomorphicForm.barnesG_def
  rw [hcomp, logDeriv_fun_comp (f := AutomorphicForm.barnesGPlusOne) (g := fun w : ℂ ↦ w - 1)
    (AutomorphicForm.differentiable_barnesGPlusOne (s - 1))
    (differentiableAt_fun_id.sub_const 1)]
  have hshift : ∀ k : ℕ, s - 1 ≠ -((k : ℂ) + 1) := fun k hk ↦
    hs k (by linear_combination hk)
  rw [AutomorphicForm.logDeriv_barnesGPlusOne hshift, sub_add_cancel]
  simp

private lemma isOpen_compl_neg_nat : IsOpen {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  have heq : {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} = {z : ℂ | ∀ n : ℕ, z + n ≠ 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, ne_eq, add_eq_zero_iff_eq_neg]
  rw [heq]
  exact isOpen_forall_add_natCast_ne_zero

private lemma isConnected_compl_neg_nat : IsConnected {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} := by
  have hcompl : {z : ℂ | ∀ n : ℕ, z ≠ -(n : ℂ)} = (Set.range fun n : ℕ ↦ -(n : ℂ))ᶜ := by
    ext z
    simp [Set.mem_range, eq_comm]
  rw [hcompl]
  exact (Set.countable_range _).isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])

/-! ### Normalized gamma and sine functions of order 1 -/

/-- The Koyama--Kurokawa normalized gamma function of order $1$:
$\Gamma_1(s) = \Gamma(s) / \sqrt{2\pi}$. -/
noncomputable def normGammaOne (s : ℂ) : ℂ :=
  Gamma s / (Real.sqrt (2 * Real.pi) : ℂ)

/-- Definitional unfolding of `Complex.normGammaOne`. -/
theorem normGammaOne_def (s : ℂ) :
    normGammaOne s = Gamma s / (Real.sqrt (2 * Real.pi) : ℂ) := rfl

/-- The Koyama--Kurokawa normalized sine function of order $1$:
$S_1(s) = \Gamma_1(s)^{-1} \Gamma_1(1 - s)^{-1}$. -/
noncomputable def normSineOne (s : ℂ) : ℂ :=
  (normGammaOne s)⁻¹ * (normGammaOne (1 - s))⁻¹

/-- Definitional unfolding of `Complex.normSineOne`. -/
theorem normSineOne_def (s : ℂ) :
    normSineOne s = (normGammaOne s)⁻¹ * (normGammaOne (1 - s))⁻¹ := rfl

/-- Exact evaluation $S_1(s) = 2 \sin(\pi s)$ for every $s \in \mathbb{C}$, including all integer
values where $\Gamma(s)$ or $\Gamma(1 - s)$ has a pole (totalized to $0$ in Mathlib). -/
@[simp, grind =]
theorem normSineOne_eq_two_mul_sin (s : ℂ) : normSineOne s = 2 * sin (Real.pi * s) := by
  rw [normSineOne_def, normGammaOne_def, normGammaOne_def, inv_div, inv_div]
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) =
      2 * (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt twoPi_pos.le]
    push_cast
    rfl
  by_cases hs : ∃ k : ℤ, s = k
  · obtain ⟨k, rfl⟩ := hs
    rw [show (Real.pi : ℂ) * (k : ℂ) = (k : ℂ) * (Real.pi : ℂ) by ring, sin_int_mul_pi, mul_zero]
    rcases le_or_gt k 0 with hk | hk
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [hn, Int.cast_neg, Int.cast_natCast, Gamma_neg_nat_eq_zero, div_zero, zero_mul]
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      have h1 : (1 : ℂ) - (k : ℂ) = -(n : ℂ) := by rw [hn]; push_cast; ring
      rw [h1, Gamma_neg_nat_eq_zero, div_zero, mul_zero]
  · push Not at hs
    have hsin : sin ((Real.pi : ℂ) * s) ≠ 0 := by
      intro h0
      rw [sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      exact hs k (mul_left_cancel₀ hpi (by linear_combination -hk.symm))
    have hG1 : Gamma s ≠ 0 := Gamma_ne_zero (nonneg_int_compl_of_ne_int hs)
    have hG2 : Gamma (1 - s) ≠ 0 := Gamma_ne_zero fun n hn ↦
      hs (n + 1) (by push_cast; linear_combination -hn)
    have hrefl := Gamma_mul_Gamma_one_sub s
    calc (Real.sqrt (2 * Real.pi) : ℂ) / Gamma s *
            ((Real.sqrt (2 * Real.pi) : ℂ) / Gamma (1 - s))
        = ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ)) /
            (Gamma s * Gamma (1 - s)) := by ring
      _ = (2 * (Real.pi : ℂ)) / ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * s)) := by
            rw [hsq, hrefl]
      _ = 2 * sin ((Real.pi : ℂ) * s) := by
            have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
            field_simp [hpi, hsin]

/-- Nonvanishing of `Complex.normGammaOne` away from nonpositive integers. -/
theorem normGammaOne_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : normGammaOne s ≠ 0 := by
  rw [normGammaOne_def]
  exact div_ne_zero (Gamma_ne_zero hs) sqrt_twoPi_ne_zero

/-- Shift functional equation $\Gamma_1(s + 1) = s \Gamma_1(s)$ for $s \neq 0$. -/
theorem normGammaOne_add_one {s : ℂ} (hs : s ≠ 0) :
    normGammaOne (s + 1) = s * normGammaOne s := by
  rw [normGammaOne_def, normGammaOne_def, Gamma_add_one s hs, mul_div_assoc]

/-- Global meromorphy of `Complex.normGammaOne` on $\mathbb{C}$. -/
theorem meromorphic_normGammaOne : Meromorphic normGammaOne := by
  have heq : normGammaOne = fun s : ℂ ↦ Gamma s / (Real.sqrt (2 * Real.pi) : ℂ) :=
    funext normGammaOne_def
  rw [heq]
  exact fun s ↦ (Meromorphic.Gamma s).div (analyticAt_const.meromorphicAt)

/-! ### Complex Barnes $G$-function normalizations and global shift recurrence -/

/-- Complex normalization `AutomorphicForm.barnesG 1 = 1`. -/
@[simp, grind =]
theorem barnesG_one : AutomorphicForm.barnesG 1 = 1 := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Real.ofReal_barnesG, Real.barnesG_one,
    ofReal_one]

/-- Complex normalization `AutomorphicForm.barnesG 2 = 1`. -/
@[simp, grind =]
theorem barnesG_two : AutomorphicForm.barnesG 2 = 1 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Real.ofReal_barnesG, Real.barnesG_two,
    ofReal_one]

/-- Global complex shift functional equation $G(u + 1) = \Gamma(u) G(u)$ for every $u \neq 0$. -/
theorem barnesG_add_one {u : ℂ} (hu : u ≠ 0) :
    AutomorphicForm.barnesG (u + 1) = Gamma u * AutomorphicForm.barnesG u := by
  by_cases hneg : ∃ m : ℕ, u = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    rcases m with _ | m
    · simp at hu
    · have h1 : AutomorphicForm.barnesG (-(m : ℂ)) = 0 :=
        (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m, rfl⟩
      have h2 : AutomorphicForm.barnesG (-((m + 1 : ℕ) : ℂ)) = 0 :=
        (AutomorphicForm.barnesG_eq_zero_iff _).mpr ⟨m + 1, rfl⟩
      rw [show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring, h1, h2, mul_zero]
  · push Not at hneg
    let S : Set ℂ := {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)}
    have h1S : (1 : ℂ) ∈ S := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [one_re, neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hf_an : AnalyticOnNhd ℂ (fun z ↦ AutomorphicForm.barnesG (z + 1)) S :=
      (DifferentiableOn.analyticOnNhd
        (AutomorphicForm.differentiable_barnesG.comp
          (differentiable_id.add_const 1)).differentiableOn
        isOpen_univ).mono (Set.subset_univ _)
    have hg_an : AnalyticOnNhd ℂ (fun z ↦ Gamma z * AutomorphicForm.barnesG z) S := by
      refine AnalyticOnNhd.mul ?_ ?_
      · exact DifferentiableOn.analyticOnNhd
          (fun z hz ↦ (differentiableAt_Gamma z hz).differentiableWithinAt)
          isOpen_compl_neg_nat
      · exact (DifferentiableOn.analyticOnNhd
          AutomorphicForm.differentiable_barnesG.differentiableOn isOpen_univ).mono
          (Set.subset_univ _)
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
        AutomorphicForm.barnesG (z + 1) = Gamma z * AutomorphicForm.barnesG z := by
      have ht : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have htR : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at htR
          simpa only [Function.comp_def, ofReal_one] using
            continuous_ofReal.continuousAt.tendsto.comp htR
        · intro h1
          have hre := congrArg Complex.re h1
          simp only [ofReal_re, one_re] at hre
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      exact ht.frequently (Frequently.of_forall fun n : ℕ ↦ by
        have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
        have hreal := Real.barnesG_add_one hpos.ne'
        have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
        rw [Real.ofReal_barnesG, ofReal_add, ofReal_one, ofReal_mul, ← Gamma_ofReal,
          Real.ofReal_barnesG] at hc
        exact hc)
    exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
      isConnected_compl_neg_nat.isPreconnected h1S hfreq hneg

/-! ### Normalized double gamma and double sine functions -/

/-- The Koyama--Kurokawa normalized double gamma function:
$\Gamma_2(s) = e^{\zeta'(-1)} (2\pi)^{(s - 1) / 2} / G(s)$. -/
noncomputable def normGammaTwo (s : ℂ) : ℂ :=
  exp (deriv riemannZeta (-1 : ℂ)) *
    ((2 * (Real.pi : ℂ)) ^ ((s - 1) / 2) / AutomorphicForm.barnesG s)

/-- Definitional unfolding of `Complex.normGammaTwo`. -/
theorem normGammaTwo_def (s : ℂ) :
    normGammaTwo s =
      exp (deriv riemannZeta (-1 : ℂ)) *
        ((2 * (Real.pi : ℂ)) ^ ((s - 1) / 2) / AutomorphicForm.barnesG s) := rfl

/-- The Koyama--Kurokawa normalized double sine function:
$S_2(s) = \Gamma_2(s)^{-1} \Gamma_2(2 - s)$. -/
noncomputable def normSineTwo (s : ℂ) : ℂ :=
  (normGammaTwo s)⁻¹ * normGammaTwo (2 - s)

/-- Definitional unfolding of `Complex.normSineTwo`. -/
theorem normSineTwo_def (s : ℂ) :
    normSineTwo s = (normGammaTwo s)⁻¹ * normGammaTwo (2 - s) := rfl

/-- Value at $s = 1$: $\Gamma_2(1) = e^{\zeta'(-1)}$. -/
@[simp, grind =]
theorem normGammaTwo_one : normGammaTwo 1 = exp (deriv riemannZeta (-1 : ℂ)) := by
  rw [normGammaTwo_def, sub_self, zero_div, cpow_zero, barnesG_one, div_one, mul_one]

/-- Nonvanishing of `Complex.normGammaTwo` away from nonpositive integers. -/
theorem normGammaTwo_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : normGammaTwo s ≠ 0 := by
  rw [normGammaTwo_def]
  exact mul_ne_zero (exp_ne_zero _)
    (div_ne_zero (twoPi_cpow_ne_zero _) (barnesG_ne_zero_of_ne_neg_nat hs))

/-- Global meromorphy of `Complex.normGammaTwo` on $\mathbb{C}$. -/
theorem meromorphic_normGammaTwo : Meromorphic normGammaTwo := by
  intro s
  have heq : normGammaTwo = fun z : ℂ ↦ exp (deriv riemannZeta (-1 : ℂ)) *
      ((2 * (Real.pi : ℂ)) ^ ((z - 1) / 2) / AutomorphicForm.barnesG z) :=
    funext normGammaTwo_def
  rw [heq]
  have h1 : MeromorphicAt (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ ((z - 1) / 2)) s :=
    ((analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_twoPi_cpow.comp ((differentiable_id.sub_const 1).div_const 2)))
      s trivial).meromorphicAt
  have h2 : MeromorphicAt AutomorphicForm.barnesG s :=
    ((analyticOnNhd_univ_iff_differentiable.mpr AutomorphicForm.differentiable_barnesG)
      s trivial).meromorphicAt
  exact analyticAt_const.meromorphicAt.mul (h1.div h2)

/-- Analyticity of `Complex.normGammaTwo` away from nonpositive integers. -/
theorem analyticAt_normGammaTwo {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    AnalyticAt ℂ normGammaTwo s := by
  have heq : normGammaTwo = fun z : ℂ ↦ exp (deriv riemannZeta (-1 : ℂ)) *
      ((2 * (Real.pi : ℂ)) ^ ((z - 1) / 2) / AutomorphicForm.barnesG z) :=
    funext normGammaTwo_def
  rw [heq]
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ ((z - 1) / 2)) s :=
    (analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_twoPi_cpow.comp ((differentiable_id.sub_const 1).div_const 2))) s trivial
  have h2 : AnalyticAt ℂ AutomorphicForm.barnesG s :=
    (analyticOnNhd_univ_iff_differentiable.mpr AutomorphicForm.differentiable_barnesG) s trivial
  exact analyticAt_const.mul (h1.div h2 (barnesG_ne_zero_of_ne_neg_nat hs))

/-- Differentiability of `Complex.normGammaTwo` away from nonpositive integers. -/
theorem differentiableAt_normGammaTwo {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    DifferentiableAt ℂ normGammaTwo s :=
  (analyticAt_normGammaTwo hs).differentiableAt

/-- Shift relation $\Gamma_2(s) = \Gamma_2(s + 1) \Gamma_1(s)$ away from nonpositive integers. -/
theorem normGammaTwo_eq_mul_shift {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    normGammaTwo s = normGammaTwo (s + 1) * normGammaOne s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hGs : AutomorphicForm.barnesG s ≠ 0 := barnesG_ne_zero_of_ne_neg_nat hs
  have hGam : Gamma s ≠ 0 := Gamma_ne_zero hs
  rw [normGammaTwo_def, normGammaTwo_def, normGammaOne_def, barnesG_add_one hs0,
    show s + 1 - 1 = s by ring]
  have hpow : (2 * (Real.pi : ℂ)) ^ (s / 2) =
      (2 * (Real.pi : ℂ)) ^ ((s - 1) / 2) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [← twoPi_cpow_half, ← cpow_add _ _ twoPi_ne_zero]
    congr 1
    ring
  rw [hpow]
  field_simp [hGs, hGam, sqrt_twoPi_ne_zero]

/-- Shift functional equation $\Gamma_2(s + 1) = \Gamma_2(s) \Gamma_1(s)^{-1}$ away from
nonpositive integers. -/
theorem normGammaTwo_add_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    normGammaTwo (s + 1) = normGammaTwo s * (normGammaOne s)⁻¹ := by
  rw [normGammaTwo_eq_mul_shift hs, mul_inv_cancel_right₀ (normGammaOne_ne_zero hs)]

/-- Explicit Barnes $G$-function ratio for $S_2$:
$S_2(s) = (2\pi)^{1 - s} G(s) / G(2 - s)$ for every $s \in \mathbb{C}$.
Note that at poles where $G(s) = 0$ or $G(2 - s) = 0$, both sides equal $0$ under Mathlib's
totalized division by zero. -/
theorem normSineTwo_eq_barnesG_ratio (s : ℂ) :
    normSineTwo s =
      (2 * (Real.pi : ℂ)) ^ (1 - s) * AutomorphicForm.barnesG s /
        AutomorphicForm.barnesG (2 - s) := by
  rw [normSineTwo_def, normGammaTwo_def, normGammaTwo_def, mul_inv, inv_div]
  have hexp : (exp (deriv riemannZeta (-1 : ℂ)))⁻¹ * exp (deriv riemannZeta (-1 : ℂ)) = 1 :=
    inv_mul_cancel₀ (exp_ne_zero _)
  have hpow : (2 * (Real.pi : ℂ)) ^ ((2 - s - 1) / 2) / (2 * (Real.pi : ℂ)) ^ ((s - 1) / 2) =
      (2 * (Real.pi : ℂ)) ^ (1 - s) := by
    rw [← cpow_sub _ _ twoPi_ne_zero]
    congr 1
    ring
  calc (exp (deriv riemannZeta (-1 : ℂ)))⁻¹ *
          (AutomorphicForm.barnesG s / (2 * (Real.pi : ℂ)) ^ ((s - 1) / 2)) *
          (exp (deriv riemannZeta (-1 : ℂ)) *
            ((2 * (Real.pi : ℂ)) ^ ((2 - s - 1) / 2) / AutomorphicForm.barnesG (2 - s)))
      = ((exp (deriv riemannZeta (-1 : ℂ)))⁻¹ * exp (deriv riemannZeta (-1 : ℂ))) *
          ((2 * (Real.pi : ℂ)) ^ ((2 - s - 1) / 2) / (2 * (Real.pi : ℂ)) ^ ((s - 1) / 2)) *
          AutomorphicForm.barnesG s / AutomorphicForm.barnesG (2 - s) := by ring
    _ = (2 * (Real.pi : ℂ)) ^ (1 - s) * AutomorphicForm.barnesG s /
          AutomorphicForm.barnesG (2 - s) := by rw [hexp, hpow, one_mul]

/-- Value at $s = 1$: $S_2(1) = 1$. -/
@[simp, grind =]
theorem normSineTwo_one : normSineTwo 1 = 1 := by
  rw [normSineTwo_eq_barnesG_ratio, sub_self, cpow_zero, show (2 : ℂ) - 1 = 1 by norm_num,
    barnesG_one, one_mul, div_one]

/-- Exact concrete value $S_2(1 / 2) = \sqrt{2}$. -/
theorem normSineTwo_half : normSineTwo (1 / 2) = (Real.sqrt 2 : ℂ) := by
  rw [normSineTwo_eq_barnesG_ratio,
    show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
    show (2 : ℂ) - 1 / 2 = 1 / 2 + 1 by norm_num,
    barnesG_add_one (by norm_num : (1 / 2 : ℂ) ≠ 0),
    Gamma_one_half_eq, twoPi_cpow_half]
  have hGhalf : AutomorphicForm.barnesG (1 / 2) ≠ 0 :=
    AutomorphicForm.barnesG_ne_zero_of_re_pos (by norm_num)
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ofReal_mul]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_pow : (Real.pi : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  rw [hsqrt, hpi_pow]
  field_simp [hGhalf, hpi]

/-- Nonvanishing of $S_2(s)$ away from $\mathbb{Z} \setminus \{1\}$. -/
theorem normSineTwo_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ k ∨ k = 1) : normSineTwo s ≠ 0 := by
  rw [normSineTwo_eq_barnesG_ratio]
  exact div_ne_zero
    (mul_ne_zero (twoPi_cpow_ne_zero _) (barnesG_ne_zero_of_ne_neg_nat
      (self_ne_neg_nat_of_int_or_one hs)))
    (barnesG_ne_zero_of_ne_neg_nat (two_sub_ne_neg_nat hs))

/-- Global meromorphy of `Complex.normSineTwo` on $\mathbb{C}$. -/
theorem meromorphic_normSineTwo : Meromorphic normSineTwo := by
  intro s
  have heq : normSineTwo = fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z) *
      AutomorphicForm.barnesG z / AutomorphicForm.barnesG (2 - z) :=
    funext normSineTwo_eq_barnesG_ratio
  rw [heq]
  have h1 : MeromorphicAt (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z)) s :=
    ((analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_twoPi_cpow.comp (differentiable_const 1 |>.sub differentiable_id)))
      s trivial).meromorphicAt
  have h2 : MeromorphicAt AutomorphicForm.barnesG s :=
    ((analyticOnNhd_univ_iff_differentiable.mpr AutomorphicForm.differentiable_barnesG)
      s trivial).meromorphicAt
  have h3 : MeromorphicAt (fun z : ℂ ↦ AutomorphicForm.barnesG (2 - z)) s :=
    ((analyticOnNhd_univ_iff_differentiable.mpr
      (AutomorphicForm.differentiable_barnesG.comp
        (differentiable_const 2 |>.sub differentiable_id)))
      s trivial).meromorphicAt
  exact (h1.mul h2).div h3

/-- Differentiability of $S_2$ away from $\mathbb{Z} \setminus \{1\}$. -/
theorem differentiableAt_normSineTwo {s : ℂ} (hs : ∀ k : ℤ, s ≠ k ∨ k = 1) :
    DifferentiableAt ℂ normSineTwo s := by
  have heq : normSineTwo = fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z) *
      AutomorphicForm.barnesG z / AutomorphicForm.barnesG (2 - z) :=
    funext normSineTwo_eq_barnesG_ratio
  rw [heq]
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z)) s :=
    (differentiable_twoPi_cpow.comp (differentiable_const 1 |>.sub differentiable_id)) s
  have h2 : DifferentiableAt ℂ AutomorphicForm.barnesG s :=
    AutomorphicForm.differentiable_barnesG s
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG (2 - z)) s :=
    (AutomorphicForm.differentiable_barnesG.comp
      (differentiable_const 2 |>.sub differentiable_id)) s
  exact (h1.mul h2).div h3 (barnesG_ne_zero_of_ne_neg_nat (two_sub_ne_neg_nat hs))

/-- Reflection symmetry $S_2(s) S_2(2 - s) = 1$ away from $\mathbb{Z} \setminus \{1\}$. -/
theorem normSineTwo_mul_two_sub {s : ℂ} (hs : ∀ k : ℤ, s ≠ k ∨ k = 1) :
    normSineTwo s * normSineTwo (2 - s) = 1 := by
  have hGs : AutomorphicForm.barnesG s ≠ 0 :=
    barnesG_ne_zero_of_ne_neg_nat (self_ne_neg_nat_of_int_or_one hs)
  have hG2s : AutomorphicForm.barnesG (2 - s) ≠ 0 :=
    barnesG_ne_zero_of_ne_neg_nat (two_sub_ne_neg_nat hs)
  rw [normSineTwo_eq_barnesG_ratio, normSineTwo_eq_barnesG_ratio,
    show 2 - (2 - s) = s by ring]
  have hpow : (2 * (Real.pi : ℂ)) ^ (1 - s) * (2 * (Real.pi : ℂ)) ^ (1 - (2 - s)) = 1 := by
    rw [← cpow_add _ _ twoPi_ne_zero, show 1 - s + (1 - (2 - s)) = 0 by ring, cpow_zero]
  calc (2 * (Real.pi : ℂ)) ^ (1 - s) * AutomorphicForm.barnesG s /
          AutomorphicForm.barnesG (2 - s) *
          ((2 * (Real.pi : ℂ)) ^ (1 - (2 - s)) * AutomorphicForm.barnesG (2 - s) /
            AutomorphicForm.barnesG s)
      = ((2 * (Real.pi : ℂ)) ^ (1 - s) * (2 * (Real.pi : ℂ)) ^ (1 - (2 - s))) *
          (AutomorphicForm.barnesG s / AutomorphicForm.barnesG s) *
          (AutomorphicForm.barnesG (2 - s) / AutomorphicForm.barnesG (2 - s)) := by ring
    _ = 1 := by rw [hpow, div_self hGs, div_self hG2s, mul_one, mul_one]

/-- Exact reflection identity at $s = 3 / 2$: $S_2(3 / 2) S_2(1 / 2) = 1$. -/
theorem normSineTwo_three_halves_mul_half :
    normSineTwo (3 / 2) * normSineTwo (1 / 2) = 1 := by
  have hs : ∀ k : ℤ, (3 / 2 : ℂ) ≠ k ∨ k = 1 := fun k ↦ Or.inl fun h ↦ by
    have hre := congrArg Complex.re h
    have hre' : (3 / 2 : ℝ) = (k : ℝ) := by simpa using hre
    have h2 : (2 : ℝ) * (k : ℝ) = 3 := by linarith
    have h2z : 2 * k = 3 := by exact_mod_cast h2
    omega
  simpa only [show (2 : ℂ) - 3 / 2 = 1 / 2 by norm_num] using normSineTwo_mul_two_sub hs

/-- Shift functional equation $S_2(s + 1) = S_2(s) S_1(s)^{-1}$ for $s \notin \mathbb{Z}$. -/
theorem normSineTwo_add_one {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    normSineTwo (s + 1) = normSineTwo s * (normSineOne s)⁻¹ := by
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := nonneg_int_compl_of_ne_int hs
  have h1s_nat : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n hn ↦
    hs (n + 1) (by push_cast; linear_combination -hn)
  have h2s : 2 - (s + 1) = 1 - s := by ring
  have h2s' : (1 - s) + 1 = 2 - s := by ring
  have hne : normGammaOne (1 - s) ≠ 0 := normGammaOne_ne_zero h1s_nat
  rw [normSineTwo_def, normSineTwo_def, normSineOne_def, h2s, normGammaTwo_add_one hs_nat,
    ← h2s', normGammaTwo_add_one h1s_nat, mul_inv, mul_inv, inv_inv, inv_inv]
  field_simp [hne]

/-- Shifted multiplication identity $S_2(s) = S_2(s + 1) \cdot 2 \sin(\pi s)$ for
$s \notin \mathbb{Z}$. -/
theorem normSineTwo_eq_shift_mul {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    normSineTwo s = normSineTwo (s + 1) * (2 * sin (Real.pi * s)) := by
  have hsin : 2 * sin (Real.pi * s) ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h0 ↦ ?_
    rw [sin_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    exact hs k (mul_left_cancel₀ hpi (by linear_combination -hk.symm))
  rw [normSineTwo_add_one hs, normSineOne_eq_two_mul_sin, inv_mul_cancel_right₀ hsin]

/-- Second-shift functional equation $S_2(s + 2) = S_2(s + 1) (-2 \sin(\pi s))^{-1}$ for
$s \notin \mathbb{Z}$. -/
theorem normSineTwo_add_two {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    normSineTwo (s + 2) = normSineTwo (s + 1) * (-(2 * sin (Real.pi * s)))⁻¹ := by
  have hs1 : ∀ k : ℤ, s + 1 ≠ k := fun k hk ↦ hs (k - 1) (by push_cast; linear_combination hk)
  rw [show s + 2 = (s + 1) + 1 by ring, normSineTwo_add_one hs1, normSineOne_eq_two_mul_sin,
    show (Real.pi : ℂ) * (s + 1) = (Real.pi : ℂ) * s + Real.pi by ring, sin_add_pi, mul_neg]

/-- Double-shift quotient identity $S_2(s + 2) / S_2(s) = -((2 \sin(\pi s))^2)^{-1}$ for
$s \notin \mathbb{Z}$. -/
theorem normSineTwo_add_two_div {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    normSineTwo (s + 2) / normSineTwo s = -((2 * sin (Real.pi * s)) ^ 2)⁻¹ := by
  have hs_ne : normSineTwo s ≠ 0 := normSineTwo_ne_zero fun k ↦ Or.inl (hs k)
  rw [normSineTwo_add_two hs, normSineTwo_add_one hs, normSineOne_eq_two_mul_sin,
    mul_assoc, mul_div_cancel_left₀ _ hs_ne, inv_neg, mul_neg, ← mul_inv, ← sq]

/-! ### Logarithmic derivative and differential equation of $S_2$ -/

/-- Logarithmic derivative of $S_2$:
$S_2'(s) / S_2(s) = \pi (1 - s) \cot(\pi s)$ for $s \notin \mathbb{Z}$. -/
theorem logDeriv_normSineTwo {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    logDeriv normSineTwo s = (Real.pi : ℂ) * (1 - s) * cot ((Real.pi : ℂ) * s) := by
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := nonneg_int_compl_of_ne_int hs
  have h2s_nat : ∀ n : ℕ, 2 - s ≠ -(n : ℂ) := two_sub_ne_neg_nat fun k ↦ Or.inl (hs k)
  have h1s_nat : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n hn ↦
    hs (n + 1) (by push_cast; linear_combination -hn)
  have hGs : AutomorphicForm.barnesG s ≠ 0 := barnesG_ne_zero_of_ne_neg_nat hs_nat
  have hG2s : AutomorphicForm.barnesG (2 - s) ≠ 0 := barnesG_ne_zero_of_ne_neg_nat h2s_nat
  have h1s_ne : 1 - s ≠ 0 := by simpa using h1s_nat 0
  have heq : normSineTwo = fun z : ℂ ↦
      ((2 * (Real.pi : ℂ)) ^ (1 - z) * AutomorphicForm.barnesG z) /
        AutomorphicForm.barnesG (2 - z) := funext normSineTwo_eq_barnesG_ratio
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z)) s :=
    (differentiable_twoPi_cpow.comp (differentiable_const 1 |>.sub differentiable_id)) s
  have hd_G : DifferentiableAt ℂ AutomorphicForm.barnesG s :=
    AutomorphicForm.differentiable_barnesG s
  have hd_G2 : DifferentiableAt ℂ (fun z : ℂ ↦ AutomorphicForm.barnesG (2 - z)) s :=
    (AutomorphicForm.differentiable_barnesG.comp
      (differentiable_const 2 |>.sub differentiable_id)) s
  rw [heq, logDeriv_fun_div (f := fun z ↦ (2 * (Real.pi : ℂ)) ^ (1 - z) *
      AutomorphicForm.barnesG z) (g := fun z ↦ AutomorphicForm.barnesG (2 - z)) s
    (mul_ne_zero (twoPi_cpow_ne_zero _) hGs) hG2s (hd_pow.mul hd_G) hd_G2,
    logDeriv_fun_mul (f := fun z ↦ (2 * (Real.pi : ℂ)) ^ (1 - z))
      (g := AutomorphicForm.barnesG) s (twoPi_cpow_ne_zero _) hGs hd_pow hd_G]
  have hld_pow : logDeriv (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z)) s =
      -log (2 * (Real.pi : ℂ)) := by
    have hlin : (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (1 - z)) =
        fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ ((-1 : ℂ) * z + 1) :=
      funext fun z ↦ by congr 1; ring
    rw [hlin, logDeriv_twoPi_cpow_linear, neg_one_mul]
  have hld_G2 : logDeriv (fun z : ℂ ↦ AutomorphicForm.barnesG (2 - z)) s =
      -logDeriv AutomorphicForm.barnesG (2 - s) := by
    rw [logDeriv_fun_comp (f := AutomorphicForm.barnesG) (g := fun z : ℂ ↦ 2 - z)
      (AutomorphicForm.differentiable_barnesG (2 - s))
      (differentiableAt_const 2 |>.sub differentiableAt_fun_id)]
    have hdsub : deriv (fun z : ℂ ↦ (2 : ℂ) - z) s = -1 :=
      ((hasDerivAt_const s (2 : ℂ)).sub (hasDerivAt_id s)).deriv.trans (by ring)
    rw [hdsub, mul_neg_one]
  rw [hld_pow, hld_G2, logDeriv_barnesG_eq hs_nat, logDeriv_barnesG_eq h2s_nat,
    show 2 - s - 1 = 1 - s by ring, show 2 - s = (1 - s) + 1 by ring,
    digamma_apply_add_one (1 - s) h1s_nat, digamma_one_sub hs]
  field_simp [h1s_ne]
  ring

/-- First-order differential equation of $S_2$:
$S_2'(s) = \pi (1 - s) \cot(\pi s) S_2(s)$ for $s \notin \mathbb{Z}$. -/
theorem hasDerivAt_normSineTwo {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    HasDerivAt normSineTwo ((Real.pi : ℂ) * (1 - s) * cot ((Real.pi : ℂ) * s) * normSineTwo s)
      s := by
  have hd : DifferentiableAt ℂ normSineTwo s :=
    differentiableAt_normSineTwo fun k ↦ Or.inl (hs k)
  have hne : normSineTwo s ≠ 0 := normSineTwo_ne_zero fun k ↦ Or.inl (hs k)
  have hld := logDeriv_normSineTwo hs
  rw [logDeriv_apply] at hld
  exact hd.hasDerivAt.congr_deriv ((div_eq_iff hne).mp hld)

/-! ### Selberg phase integral and exponential double-sine identity -/

/-- The Selberg phase integral
$I(s) = (s - 1 / 2) \int_0^1 \pi (u (s - 1 / 2)) \tan(\pi u (s - 1 / 2))\,du
= \int_{1/2}^s \pi (t - 1 / 2) \tan(\pi (t - 1 / 2))\,dt$. -/
noncomputable def selbergPhaseIntegral (s : ℂ) : ℂ :=
  (s - 1 / 2) * ∫ u in (0 : ℝ)..1,
    (Real.pi : ℂ) * ((u : ℂ) * (s - 1 / 2)) * tan ((Real.pi : ℂ) * ((u : ℂ) * (s - 1 / 2)))

/-- Definitional unfolding of `Complex.selbergPhaseIntegral`. -/
theorem selbergPhaseIntegral_def (s : ℂ) :
    selbergPhaseIntegral s =
      (s - 1 / 2) * ∫ u in (0 : ℝ)..1,
        (Real.pi : ℂ) * ((u : ℂ) * (s - 1 / 2)) *
          tan ((Real.pi : ℂ) * ((u : ℂ) * (s - 1 / 2))) := rfl

/-- Normalization at the symmetry center $s = 1 / 2$: `selbergPhaseIntegral (1 / 2) = 0`. -/
theorem selbergPhaseIntegral_half : selbergPhaseIntegral (1 / 2) = 0 := by
  rw [selbergPhaseIntegral_def, sub_self, zero_mul]

private lemma cos_pi_mul_ne_zero_of_abs_re_lt_half {z : ℂ} (hz : |z.re| < 1 / 2) :
    cos ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h0
  rw [cos_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hre : Real.pi * z.re = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    have h := congrArg Complex.re hk
    simpa using h
  have hdiv : z.re = (k : ℝ) + 1 / 2 := by
    have h1 : Real.pi * z.re = Real.pi * ((k : ℝ) + 1 / 2) := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero h1
  rw [hdiv, abs_lt] at hz
  have hk0 : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk1 : (k : ℝ) < 0 := by linarith
  have hk0' : (-1 : ℤ) < k := by exact_mod_cast hk0
  have hk1' : k < (0 : ℤ) := by exact_mod_cast hk1
  omega

private lemma hasDerivAt_phaseIntegrand {z : ℂ} (hz : |z.re| < 1 / 2) :
    HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w * tan ((Real.pi : ℂ) * w))
      ((Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) +
        (Real.pi : ℂ) ^ 2 * z / cos ((Real.pi : ℂ) * z) ^ 2) z := by
  have hcos : cos ((Real.pi : ℂ) * z) ≠ 0 := cos_pi_mul_ne_zero_of_abs_re_lt_half hz
  have hlin : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
  have htan : HasDerivAt (fun w : ℂ ↦ tan ((Real.pi : ℂ) * w))
      ((1 / cos ((Real.pi : ℂ) * z) ^ 2) * (Real.pi : ℂ)) z :=
    (hasDerivAt_tan hcos).comp z hlin
  exact (hlin.mul htan).congr_deriv (by ring)

/-- Derivative of `Complex.selbergPhaseIntegral` on the open critical strip
$0 < \mathrm{Re}(s) < 1$:
$I'(s) = \pi (s - 1 / 2) \tan(\pi (s - 1 / 2))$. -/
theorem hasDerivAt_selbergPhaseIntegral {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasDerivAt selbergPhaseIntegral
      ((Real.pi : ℂ) * (s - 1 / 2) * tan ((Real.pi : ℂ) * (s - 1 / 2))) s := by
  let f : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) * z * tan ((Real.pi : ℂ) * z)
  let f' : ℂ → ℂ := fun z ↦
    (Real.pi : ℂ) * tan ((Real.pi : ℂ) * z) +
      (Real.pi : ℂ) ^ 2 * z / cos ((Real.pi : ℂ) * z) ^ 2
  set w₀ : ℂ := s - 1 / 2
  have hw₀ : |w₀.re| < 1 / 2 := by
    have hre : w₀.re = s.re - 1 / 2 := by simp [w₀]
    rw [hre, abs_lt]
    constructor <;> linarith
  set ε : ℝ := (1 / 2 - |w₀.re|) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hmem_strip : ∀ w ∈ Metric.closedBall w₀ ε, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(((u : ℂ) * w).re)| < 1 / 2 := by
    intro w hw u hu
    have hdist : |w.re - w₀.re| ≤ ε := by
      calc |w.re - w₀.re| = |(w - w₀).re| := by simp
        _ ≤ ‖w - w₀‖ := abs_re_le_norm _
        _ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hw_abs : |w.re| < 1 / 2 := by
      have := abs_sub_abs_le_abs_sub w.re w₀.re
      linarith [hε_def]
    have hre : ((u : ℂ) * w).re = u * w.re := by simp
    rw [hre, abs_mul, abs_of_nonneg hu.1]
    calc u * |w.re| ≤ 1 * |w.re| := mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)
      _ = |w.re| := one_mul _
      _ < 1 / 2 := hw_abs
  have hf_cont_pair : ContinuousOn (fun p : ℂ × ℝ ↦ f ((p.2 : ℂ) * p.1))
      (Metric.closedBall w₀ ε ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro p hp
    have hcos : cos ((Real.pi : ℂ) * ((p.2 : ℂ) * p.1)) ≠ 0 :=
      cos_pi_mul_ne_zero_of_abs_re_lt_half (hmem_strip p.1 hp.1 p.2 hp.2)
    have harg : ContinuousAt (fun q : ℂ × ℝ ↦ (q.2 : ℂ) * q.1) p :=
      (continuous_ofReal.comp continuous_snd).continuousAt.mul continuous_fst.continuousAt
    have hpi_arg : ContinuousAt (fun q : ℂ × ℝ ↦ (Real.pi : ℂ) * ((q.2 : ℂ) * q.1)) p :=
      continuousAt_const.mul harg
    have htan : ContinuousAt (fun q : ℂ × ℝ ↦ tan ((Real.pi : ℂ) * ((q.2 : ℂ) * q.1))) p :=
      ContinuousAt.comp (g := tan) (hasDerivAt_tan hcos).continuousAt hpi_arg
    exact (hpi_arg.mul htan).continuousWithinAt
  have hf'_cont_pair : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * f' ((p.2 : ℂ) * p.1))
      (Metric.closedBall w₀ ε ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro p hp
    have hcos : cos ((Real.pi : ℂ) * ((p.2 : ℂ) * p.1)) ≠ 0 :=
      cos_pi_mul_ne_zero_of_abs_re_lt_half (hmem_strip p.1 hp.1 p.2 hp.2)
    have harg : ContinuousAt (fun q : ℂ × ℝ ↦ (q.2 : ℂ) * q.1) p :=
      (continuous_ofReal.comp continuous_snd).continuousAt.mul continuous_fst.continuousAt
    have hpi_arg : ContinuousAt (fun q : ℂ × ℝ ↦ (Real.pi : ℂ) * ((q.2 : ℂ) * q.1)) p :=
      continuousAt_const.mul harg
    have htan : ContinuousAt (fun q : ℂ × ℝ ↦ tan ((Real.pi : ℂ) * ((q.2 : ℂ) * q.1))) p :=
      ContinuousAt.comp (g := tan) (hasDerivAt_tan hcos).continuousAt hpi_arg
    have hcos_cont : ContinuousAt
        (fun q : ℂ × ℝ ↦ cos ((Real.pi : ℂ) * ((q.2 : ℂ) * q.1)) ^ 2) p :=
      ((continuous_cos.comp (continuous_const.mul
        ((continuous_ofReal.comp continuous_snd).mul continuous_fst))).pow 2).continuousAt
    have hterm : ContinuousAt (fun q : ℂ × ℝ ↦ f' ((q.2 : ℂ) * q.1)) p :=
      (continuousAt_const.mul htan).add
        ((continuousAt_const.mul harg).div hcos_cont (pow_ne_zero 2 hcos))
    exact ((continuous_ofReal.comp continuous_snd).continuousAt.mul hterm).continuousWithinAt
  have hcomp_K : IsCompact (Metric.closedBall w₀ ε ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall w₀ ε).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_K.exists_bound_of_continuousOn hf'_cont_pair
  have hball_mem : Metric.ball w₀ ε ∈ 𝓝 w₀ := Metric.ball_mem_nhds w₀ hε
  have hdiff_int : HasDerivAt (fun w : ℂ ↦ ∫ u in (0 : ℝ)..1, f ((u : ℂ) * w))
      (∫ u in (0 : ℝ)..1, (u : ℂ) * f' ((u : ℂ) * w₀)) w₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u ↦ f ((u : ℂ) * w)) (F' := fun w u ↦ (u : ℂ) * f' ((u : ℂ) * w))
      (bound := fun _ ↦ M) (s := Metric.ball w₀ ε) hball_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [hball_mem] with w hw
      have hcont : ContinuousOn (fun u : ℝ ↦ f ((u : ℂ) * w)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hf_cont_pair.comp (continuousOn_const.prodMk continuousOn_id)
          fun u hu ↦ ⟨Metric.ball_subset_closedBall hw, hu⟩
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcont : ContinuousOn (fun u : ℝ ↦ f ((u : ℂ) * w₀)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hf_cont_pair.comp (continuousOn_const.prodMk continuousOn_id)
          fun u hu ↦ ⟨Metric.mem_closedBall_self hε.le, hu⟩
      exact hcont.intervalIntegrable
    · have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * f' ((u : ℂ) * w₀)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hf'_cont_pair.comp (continuousOn_const.prodMk continuousOn_id)
          fun u hu ↦ ⟨Metric.mem_closedBall_self hε.le, hu⟩
      exact (hcont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine ae_of_all _ fun u hu w hw ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact hM (w, u) ⟨Metric.ball_subset_closedBall hw, ⟨hu.1.le, hu.2⟩⟩
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun u hu w hw ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hstrip := hmem_strip w (Metric.ball_subset_closedBall hw) u ⟨hu.1.le, hu.2⟩
      have hmul : HasDerivAt (fun z : ℂ ↦ (u : ℂ) * z) (u : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (u : ℂ)
      exact ((hasDerivAt_phaseIntegrand hstrip).comp w hmul).congr_deriv (by ring)
  have hprod : HasDerivAt (fun w : ℂ ↦ w * ∫ u in (0 : ℝ)..1, f ((u : ℂ) * w))
      (1 * (∫ u in (0 : ℝ)..1, f ((u : ℂ) * w₀)) +
        w₀ * ∫ u in (0 : ℝ)..1, (u : ℂ) * f' ((u : ℂ) * w₀)) w₀ :=
    (hasDerivAt_id w₀).mul hdiff_int
  have hftc : (∫ u in (0 : ℝ)..1, f ((u : ℂ) * w₀)) +
      w₀ * (∫ u in (0 : ℝ)..1, (u : ℂ) * f' ((u : ℂ) * w₀)) = f w₀ := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ f ((u : ℂ) * w₀)) volume 0 1 := by
      have hcont : ContinuousOn (fun u : ℝ ↦ f ((u : ℂ) * w₀)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hf_cont_pair.comp (continuousOn_const.prodMk continuousOn_id)
          fun u hu ↦ ⟨Metric.mem_closedBall_self hε.le, hu⟩
      exact hcont.intervalIntegrable
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ w₀ * ((u : ℂ) * f' ((u : ℂ) * w₀))) volume 0 1 := by
      have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * f' ((u : ℂ) * w₀)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hf'_cont_pair.comp (continuousOn_const.prodMk continuousOn_id)
          fun u hu ↦ ⟨Metric.mem_closedBall_self hε.le, hu⟩
      exact hcont.intervalIntegrable.const_mul w₀
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    have hderiv_u (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f ((t : ℂ) * w₀))
          (f ((u : ℂ) * w₀) + w₀ * ((u : ℂ) * f' ((u : ℂ) * w₀))) u := by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hstrip := hmem_strip w₀ (Metric.mem_closedBall_self hε.le) u hu
      have hfu : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) * w₀)) (f' ((u : ℂ) * w₀) * w₀) u := by
        have hcomp_c : HasDerivAt (fun z : ℂ ↦ f (z * w₀)) (f' ((u : ℂ) * w₀) * w₀) (u : ℂ) := by
          have h := (hasDerivAt_phaseIntegrand hstrip).comp (u : ℂ)
            ((hasDerivAt_id' (u : ℂ)).mul_const w₀)
          simpa only [Function.comp_def, one_mul] using h
        exact hcomp_c.comp_ofReal
      exact ((ofRealCLM.hasDerivAt (x := u)).mul hfu).congr_deriv
        (by simp only [ofRealCLM_apply, ofReal_one]; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u (hi1.add hi2)
    simpa [f] using hint
  have hcomp : HasDerivAt (fun z : ℂ ↦ (z - 1 / 2) * ∫ u in (0 : ℝ)..1, f ((u : ℂ) * (z - 1 / 2)))
      (f w₀) s := by
    have hshift : HasDerivAt (fun z : ℂ ↦ z - 1 / 2) 1 s := (hasDerivAt_id s).sub_const (1 / 2)
    exact (hprod.comp s hshift).congr_deriv (by rw [mul_one, one_mul, hftc])
  have heq : selbergPhaseIntegral =
      fun z : ℂ ↦ (z - 1 / 2) * ∫ u in (0 : ℝ)..1, f ((u : ℂ) * (z - 1 / 2)) :=
    funext selbergPhaseIntegral_def
  rw [heq]
  exact hcomp

private lemma exp_neg_two_mul_selbergPhaseIntegral {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    exp (-2 * selbergPhaseIntegral s) = (normSineTwo s * normSineTwo (s + 1))⁻¹ := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
  let g : ℂ → ℂ := fun z ↦ exp (-2 * selbergPhaseIntegral z) * (normSineTwo z * normSineTwo (z + 1))
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hU_pre : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hnot_int {z : ℂ} (hz : z ∈ U) : ∀ k : ℤ, z ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [intCast_re] at hre
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith [hz.1])
    have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hz.2])
    omega
  have hnot_int1 {z : ℂ} (hz : z ∈ U) : ∀ k : ℤ, z + 1 ≠ k := fun k hk ↦
    hnot_int hz (k - 1) (by push_cast; linear_combination hk)
  have hne {z : ℂ} (hz : z ∈ U) : normSineTwo z * normSineTwo (z + 1) ≠ 0 :=
    mul_ne_zero (normSineTwo_ne_zero fun k ↦ Or.inl (hnot_int hz k))
      (normSineTwo_ne_zero fun k ↦ Or.inl (hnot_int1 hz k))
  have hg_deriv : ∀ z ∈ U, HasDerivAt g 0 z := by
    intro z hz
    have hI := hasDerivAt_selbergPhaseIntegral hz.1 hz.2
    have hE : HasDerivAt (fun w : ℂ ↦ exp (-2 * selbergPhaseIntegral w))
        (exp (-2 * selbergPhaseIntegral z) *
          (-2 * ((Real.pi : ℂ) * (z - 1 / 2) * tan ((Real.pi : ℂ) * (z - 1 / 2))))) z :=
      (hI.const_mul (-2 : ℂ)).cexp
    have hS0 := hasDerivAt_normSineTwo (hnot_int hz)
    have hS1 : HasDerivAt (fun w : ℂ ↦ normSineTwo (w + 1))
        ((Real.pi : ℂ) * (1 - (z + 1)) * cot ((Real.pi : ℂ) * (z + 1)) *
          normSineTwo (z + 1)) z := by
      have h := (hasDerivAt_normSineTwo (hnot_int1 hz)).comp z
        ((hasDerivAt_id' z).add_const (1 : ℂ))
      simpa only [Function.comp_def, mul_one] using h
    have hcot_shift : cot ((Real.pi : ℂ) * (z + 1)) = cot ((Real.pi : ℂ) * z) := by
      rw [cot, cot, show (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + Real.pi by ring,
        cos_add_pi, sin_add_pi, neg_div_neg_eq]
    have htan_cot : tan ((Real.pi : ℂ) * (z - 1 / 2)) = -cot ((Real.pi : ℂ) * z) := by
      rw [tan_eq_sin_div_cos, cot,
        show (Real.pi : ℂ) * (z - 1 / 2) = (Real.pi : ℂ) * z - (Real.pi : ℂ) / 2 by ring,
        sin_sub_pi_div_two, cos_sub_pi_div_two, neg_div]
    refine (hE.mul (hS0.mul hS1)).congr_deriv ?_
    simp only [Pi.mul_apply, hcot_shift, htan_cot]
    ring
  have hconst : g s = g (1 / 2) :=
    hU_open.is_const_of_deriv_eq_zero hU_pre
      (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hg_deriv z hz).deriv)
      ⟨h0, h1⟩ (by simp [U]; norm_num)
  have hg_half : g (1 / 2) = 1 := by
    dsimp only [g]
    rw [selbergPhaseIntegral_half, mul_zero, exp_zero, one_mul,
      show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, mul_comm, normSineTwo_three_halves_mul_half]
  rw [hg_half] at hconst
  exact eq_inv_of_mul_eq_one_left hconst

/-- Exponential Selberg phase identity in terms of `Complex.normSineTwo`:
for every $n \in \mathbb{Z}$ and $0 < \mathrm{Re}(s) < 1$,
$\exp(-2 n I(s)) = (S_2(s) S_2(s + 1))^{-n}$. -/
theorem exp_mul_selbergPhaseIntegral_eq_normSineTwo (n : ℤ) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    exp ((-2 * (n : ℂ)) * selbergPhaseIntegral s) =
      (normSineTwo s * normSineTwo (s + 1)) ^ (-n) := by
  rw [show (-2 * (n : ℂ)) * selbergPhaseIntegral s = (n : ℂ) * (-2 * selbergPhaseIntegral s) by
      ring,
    exp_intCast_mul, exp_neg_two_mul_selbergPhaseIntegral h0 h1, inv_zpow', zpow_neg]

/-- Exponential Selberg phase identity in terms of `Complex.normGammaTwo`:
for every $n \in \mathbb{Z}$ and $0 < \mathrm{Re}(s) < 1$,
$\exp(-2 n I(s)) = (\Gamma_2(s) \Gamma_2(s + 1))^n / (\Gamma_2(1 - s) \Gamma_2(2 - s))^n$. -/
theorem exp_mul_selbergPhaseIntegral_eq_normGammaTwo_ratio (n : ℤ) {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    exp ((-2 * (n : ℂ)) * selbergPhaseIntegral s) =
      (normGammaTwo s * normGammaTwo (s + 1)) ^ n /
        (normGammaTwo (1 - s) * normGammaTwo (2 - s)) ^ n := by
  rw [exp_mul_selbergPhaseIntegral_eq_normSineTwo n h0 h1, normSineTwo_def, normSineTwo_def,
    show 2 - (s + 1) = 1 - s by ring, zpow_neg, ← inv_zpow, ← div_zpow]
  congr 1
  have h1' : ((normGammaTwo s)⁻¹ * normGammaTwo (2 - s) *
      ((normGammaTwo (s + 1))⁻¹ * normGammaTwo (1 - s)))⁻¹ =
      (normGammaTwo s * normGammaTwo (s + 1)) /
        (normGammaTwo (1 - s) * normGammaTwo (2 - s)) := by
    rw [mul_inv, mul_inv, mul_inv, inv_inv, inv_inv]
    ring
  exact h1'

end Complex
