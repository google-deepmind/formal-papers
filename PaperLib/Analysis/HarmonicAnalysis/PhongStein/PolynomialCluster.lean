/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Higher-Order Van der Corput Estimates and 1D Phong--Stein Polynomial Cluster Bounds

Establishes the higher-order Van der Corput lemma (Stein, *Harmonic Analysis*, Ch. VIII, §1.2,
Prop. 2), the 1D Phong--Stein polynomial cluster oscillatory integral bound (Phong and Stein,
*Acta Math.* 179 (1997), Section 2), existence of the improper integral over $\mathbb{R}$, and
positive cubic and quadratic scaling witnesses under standard Lean axioms.

## References

* Reuben Wheeler, *Root structures of polynomials with sparse exponents*, arXiv:2204.05046
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set Filter
open scoped Topology Interval

namespace MeasureTheory

/-! ### Higher-order Van der Corput lemma -/

section HigherOrderVanDerCorput

/-- Explicit constant $c_m = 2^{m+1} - 2$ in the $m$-th order Van der Corput estimate. -/
def vdCorputConst (m : ℕ) : ℝ := (2 : ℝ) ^ (m + 1) - 2

theorem vdCorputConst_def (m : ℕ) : vdCorputConst m = (2 : ℝ) ^ (m + 1) - 2 := by
  dsimp only [vdCorputConst]

@[simp] theorem vdCorputConst_zero : vdCorputConst 0 = 0 := by simp [vdCorputConst]

@[simp] theorem vdCorputConst_one : vdCorputConst 1 = 2 := by norm_num [vdCorputConst]

theorem vdCorputConst_succ (m : ℕ) : vdCorputConst (m + 1) = 2 + 2 * vdCorputConst m := by
  simp only [vdCorputConst, pow_succ]; ring

theorem vdCorputConst_nonneg (m : ℕ) : 0 ≤ vdCorputConst m := by
  induction m with
  | zero => simp
  | succ m _ => rw [vdCorputConst_succ]; linarith

theorem vdCorputConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < vdCorputConst m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [vdCorputConst_succ]; linarith [vdCorputConst_nonneg k]

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma const_sign_of_continuousOn_abs_ge {g : ℝ → ℝ} {a b μ : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hcont : ContinuousOn g (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, μ ≤ g x) ∨ (∀ x ∈ Set.Icc a b, g x ≤ -μ) := by
  have hne : ∀ x ∈ Set.Icc a b, g x ≠ 0 := fun x hx h0 ↦ by
    have := hge x hx; rw [h0, abs_zero] at this; linarith
  have pos_of : ∀ {h : ℝ → ℝ}, ContinuousOn h (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, h x ≠ 0) → 0 < h a → ∀ x ∈ Set.Icc a b, 0 < h x := by
    intro h hc hn ha x hx; by_contra hnot
    obtain ⟨c, hcI, hc0⟩ := intermediate_value_Icc' hx.1
      (hc.mono (Set.Icc_subset_Icc_right hx.2)) (⟨not_lt.mp hnot, ha.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
    exact hn c ⟨hcI.1, hcI.2.trans hx.2⟩ hc0
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · refine Or.inr fun x hx ↦ ?_
    have hp := pos_of hcont.neg (fun y hy h0 ↦ hne y hy (neg_eq_zero.mp h0)) (neg_pos.mpr ha) x hx
    have := hge x hx; rw [abs_of_neg (neg_pos.mp hp)] at this; linarith
  · refine Or.inl fun x hx ↦ ?_
    have := hge x hx; rwa [abs_of_pos (pos_of hcont hne ha x hx)] at this

private lemma exists_mono_crossing {f : ℝ → ℝ} {u v y : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Set.Icc u v)) :
    ∃ c ∈ Set.Icc u v, (u < c → f c ≤ y) ∧ (c < v → y ≤ f c) := by
  by_cases h1 : f v ≤ y
  · exact ⟨v, ⟨huv, le_rfl⟩, fun _ ↦ h1, fun hlt ↦ (lt_irrefl v hlt).elim⟩
  · by_cases h2 : y ≤ f u
    · exact ⟨u, ⟨le_rfl, huv⟩, fun hlt ↦ (lt_irrefl u hlt).elim, fun _ ↦ h2⟩
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc huv hcont
        (⟨by linarith, by linarith⟩ : y ∈ Set.Icc (f u) (f v))
      exact ⟨c, hc, fun _ ↦ hce.le, fun _ ↦ hce.symm.le⟩

private lemma interval_split_of_deriv_ge {f f' : ℝ → ℝ} {a b μ ν : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hν : 0 ≤ ν)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hge : ∀ x ∈ Set.Icc a b, μ ≤ f' x) :
    ∃ c₁ c₂ : ℝ, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, ν ≤ |f x|) ∧ (c₂ - c₁ ≤ 2 * ν / μ) ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, ν ≤ |f x|) := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hmvt : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → μ * (y - x) ≤ f y - f x := by
    intro x hx y hy hxy; have hseg := Set.Icc_subset_Icc hx.1 hy.2
    exact (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv (hcont.mono hseg)
      (fun z hz ↦ (hf z (hseg (interior_subset hz))).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ by
        rw [(hf z (hseg (interior_subset hz))).deriv]; exact hge z (hseg (interior_subset hz)))
      x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  have hmono : MonotoneOn f (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have := hmvt x hx y hy hxy; linarith [mul_nonneg hμ.le (sub_nonneg.mpr hxy)]
  obtain ⟨c₁, hc₁, hc₁_le, hc₁_ge⟩ := exists_mono_crossing (y := -ν) hab hcont
  obtain ⟨c₂, hc₂, hc₂_le, hc₂_ge⟩ :=
    exists_mono_crossing (y := ν) hc₁.2 (hcont.mono (Set.Icc_subset_Icc_left hc₁.1))
  refine ⟨c₁, c₂, hc₁.1, hc₂.1, hc₂.2,
    fun hlt x hx ↦ le_abs'.mpr (Or.inl ((hmono ⟨hx.1, hx.2.trans hc₁.2⟩ hc₁ hx.2).trans
      (hc₁_le hlt))),
    ?_,
    fun hlt x hx ↦ le_abs'.mpr (Or.inr ((hc₂_ge hlt).trans
      (hmono ⟨hc₁.1.trans hc₂.1, hc₂.2⟩ ⟨(hc₁.1.trans hc₂.1).trans hx.1, hx.2⟩ hx.1)))⟩
  rcases hc₂.1.eq_or_lt with rfl | hlt
  · rw [sub_self]; positivity
  · have h3 := hmvt c₁ hc₁ c₂ ⟨hc₁.1.trans hc₂.1, hc₂.2⟩ hc₂.1
    exact (le_div_iff₀' hμ).mpr (h3.trans (by linarith [hc₁_ge (hlt.trans_le hc₂.2), hc₂_le hlt]))

private lemma norm_integral_exp_I_neg_phase {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((-f t : ℝ) : ℂ))‖ =
      ‖∫ t in a..b, Complex.exp (Complex.I * (f t : ℂ))‖ := by
  have heq : (∫ t in a..b, Complex.exp (Complex.I * ((-f t : ℝ) : ℂ))) =
      starRingEnd ℂ (∫ t in a..b, Complex.exp (Complex.I * (f t : ℂ))) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; simp [mul_neg]
  rw [heq, Complex.norm_conj]

/-- **Higher-order Van der Corput lemma**: for $m \ge 1$, $a \le b$, and $\mu > 0$, if
$f : \mathbb{R} \to \mathbb{R}$ is $m$-times differentiable on $[a, b]$ with continuous $m$-th
derivative satisfying $|f^{(m)}(x)| \ge \mu$ on $[a, b]$ (and $f'$ monotone or antitone when
$m = 1$), then $\|\int_a^b e^{i f(t)}\,\mathrm{d}t\| \le (2^{m+1}-2)\,\mu^{-1/m}$. -/
theorem norm_integral_exp_I_le_of_deriv_succ_ge
    {f : ℝ → ℝ} {m : ℕ} {μ a b : ℝ} (hm : 1 ≤ m) (hab : a ≤ b) (hμ : 0 < μ)
    (hdiff : ∀ j < m, ∀ x ∈ Set.Icc a b,
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x)
    (hcont : ContinuousOn (iteratedDeriv m f) (Set.Icc a b))
    (hmono1 : m = 1 →
      MonotoneOn (deriv f) (Set.Icc a b) ∨ AntitoneOn (deriv f) (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDeriv m f x|) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (f t : ℂ))‖ ≤
      vdCorputConst m * μ ^ (-(1 : ℝ) / (m : ℝ)) := by
  induction m generalizing f a b μ with
  | zero => exact absurd hm (by omega)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (deriv f x) x := fun x hx ↦ by
        simpa [iteratedDeriv_zero, iteratedDeriv_one] using hdiff 0 Nat.zero_lt_one x hx
      have hdg : ∀ x ∈ Set.Icc a b, μ ≤ |deriv f x| := fun x hx ↦ by
        simpa [iteratedDeriv_one] using hge x hx
      have hsharp := norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab hf
        (by simpa [iteratedDeriv_one] using hcont) (hmono1 rfl) fun x hx h0 ↦ by
          have := hdg x hx; rw [h0, abs_zero] at this; linarith
      have hinv : max |deriv f a|⁻¹ |deriv f b|⁻¹ ≤ μ⁻¹ :=
        max_le (inv_anti₀ hμ (hdg a ⟨le_rfl, hab⟩)) (inv_anti₀ hμ (hdg b ⟨hab, le_rfl⟩))
      calc ‖∫ t in a..b, Complex.exp (Complex.I * (f t : ℂ))‖
          ≤ 2 * max |deriv f a|⁻¹ |deriv f b|⁻¹ := hsharp
        _ ≤ 2 * μ⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two
        _ = vdCorputConst 1 * μ ^ (-(1 : ℝ) / ((0 + 1 : ℕ) : ℝ)) := by
            simp [vdCorputConst_one, Real.rpow_neg_one]
    · suffices hpos : ∀ {g : ℝ → ℝ},
          (∀ j < m + 1, ∀ x ∈ Set.Icc a b,
            HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x) →
          (∀ x ∈ Set.Icc a b, μ ≤ iteratedDeriv (m + 1) g x) →
          ‖∫ t in a..b, Complex.exp (Complex.I * (g t : ℂ))‖ ≤
            vdCorputConst (m + 1) * μ ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) by
        rcases const_sign_of_continuousOn_abs_ge hab hμ hcont hge with hp | hn
        · exact hpos hdiff hp
        · rw [← norm_integral_exp_I_neg_phase hab]
          refine hpos (fun j hj x hx ↦ ?_) (fun x hx ↦ ?_)
          · rw [show iteratedDeriv j (fun t ↦ -f t) = -iteratedDeriv j f from
              funext fun t ↦ iteratedDeriv_neg j f t,
              show iteratedDeriv (j + 1) (fun t ↦ -f t) x = -iteratedDeriv (j + 1) f x from
                iteratedDeriv_neg (j + 1) f x]
            exact (hdiff j hj x hx).neg
          · change μ ≤ iteratedDeriv (m + 1) (-f) x
            rw [iteratedDeriv_neg]; linarith [hn x hx]
      intro g hg_diff hg_pos
      let δ : ℝ := μ ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hμ _
      let ν : ℝ := μ * δ
      have hν_pos : 0 < ν := mul_pos hμ hδ_pos
      have hν_pow : ν ^ (-(1 : ℝ) / (m : ℝ)) = δ := by
        have h1 : ν = μ ^ ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          dsimp only [ν, δ]; conv_lhs => arg 1; rw [← Real.rpow_one μ]
          rw [← Real.rpow_add hμ]; congr 1; push_cast; field_simp; ring
        rw [h1, ← Real.rpow_mul hμ.le]; dsimp only [δ]; congr 1
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm0, hm1]
      obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hleft, hmid, hright⟩ :=
        interval_split_of_deriv_ge (ν := ν) hab hμ hν_pos.le (hg_diff m (Nat.lt_succ_self m)) hg_pos
      have hexp_cont : ContinuousOn (fun t ↦ Complex.exp (Complex.I * (g t : ℂ))) (Set.Icc a b) :=
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn fun x hx ↦
            (hg_diff 0 (Nat.zero_lt_succ m) x hx).continuousAt.continuousWithinAt))
      have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
          IntervalIntegrable (fun t ↦ Complex.exp (Complex.I * (g t : ℂ))) volume u v :=
        fun u v hau huv hvb ↦
          (hexp_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
      have hgm_cont : ContinuousOn (iteratedDeriv m g) (Set.Icc a b) := fun x hx ↦
        (hg_diff m (Nat.lt_succ_self m) x hx).continuousAt.continuousWithinAt
      have hgm_mono : MonotoneOn (iteratedDeriv m g) (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b) hgm_cont
          (fun x hx ↦ (hg_diff m (Nat.lt_succ_self m) x
            (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            rw [(hg_diff m (Nat.lt_succ_self m) x (interior_subset hx)).deriv]
            exact hμ.le.trans (hg_pos x (interior_subset hx)))
      have htail : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
          (u < v → ∀ x ∈ Set.Icc u v, ν ≤ |iteratedDeriv m g x|) →
          ‖∫ t in u..v, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ vdCorputConst m * δ := by
        intro u v hau huv hvb hge_uv
        rcases huv.eq_or_lt with rfl | hlt
        · simp [mul_nonneg (vdCorputConst_nonneg m) hδ_pos.le]
        · have hsub := Set.Icc_subset_Icc hau hvb; rw [← hν_pow]
          refine ih hm_pos huv hν_pos (fun j hj x hx ↦ hg_diff j (hj.trans (Nat.lt_succ_self m)) x
            (hsub hx)) (hgm_cont.mono hsub) (fun hm1 ↦ ?_) (hge_uv hlt)
          left; subst hm1; simpa [iteratedDeriv_one] using hgm_mono.mono hsub
      have h1 := htail le_rfl hac₁ (hc₁c₂.trans hc₂b) hleft
      have h3 := htail (hac₁.trans hc₁c₂) hc₂b le_rfl hright
      have h2 : ‖∫ t in c₁..c₂, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ 2 * δ := by
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
          (a := c₁) (b := c₂) (f := fun t ↦ Complex.exp (Complex.I * (g t : ℂ)))
          fun t _ ↦ by rw [norm_exp_I_ofReal]
        rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hc₁c₂)] at hbd
        exact hbd.trans (hmid.trans_eq (by dsimp only [ν]; field_simp [hμ.ne']))
      have hsplit : ∫ t in a..b, Complex.exp (Complex.I * (g t : ℂ)) =
          (∫ t in a..c₁, Complex.exp (Complex.I * (g t : ℂ))) +
          (∫ t in c₁..c₂, Complex.exp (Complex.I * (g t : ℂ))) +
          (∫ t in c₂..b, Complex.exp (Complex.I * (g t : ℂ))) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hint a c₁ le_rfl hac₁ (hc₁c₂.trans hc₂b)) (hint c₁ c₂ hac₁ hc₁c₂ hc₂b),
          intervalIntegral.integral_add_adjacent_intervals
          (hint a c₂ le_rfl (hac₁.trans hc₁c₂) hc₂b) (hint c₂ b (hac₁.trans hc₁c₂) hc₂b le_rfl)]
      calc ‖∫ t in a..b, Complex.exp (Complex.I * (g t : ℂ))‖
          ≤ ‖∫ t in a..c₁, Complex.exp (Complex.I * (g t : ℂ))‖ +
              ‖∫ t in c₁..c₂, Complex.exp (Complex.I * (g t : ℂ))‖ +
              ‖∫ t in c₂..b, Complex.exp (Complex.I * (g t : ℂ))‖ := by
            rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ vdCorputConst m * δ + 2 * δ + vdCorputConst m * δ := by linarith
        _ = vdCorputConst (m + 1) * μ ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            rw [vdCorputConst_succ]; ring

end HigherOrderVanDerCorput

/-! ### Split polynomial derivatives and Leibniz lower bound -/

section PolynomialClusterHelpers

private lemma iteratedDeriv_poly (P : ℝ[X]) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun x : ℝ ↦ P.eval x) t = (Polynomial.derivative^[m] P).eval t := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ P.derivative.eval x from
        funext fun x ↦ (P.hasDerivAt x).deriv]
    exact ih P.derivative

private lemma hasDerivAt_iteratedDeriv_poly (P : ℝ[X]) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j (fun u : ℝ ↦ P.eval u))
      (iteratedDeriv (j + 1) (fun u : ℝ ↦ P.eval u) x) x := by
  have hfun : iteratedDeriv j (fun u : ℝ ↦ P.eval u) =
      fun u ↦ (Polynomial.derivative^[j] P).eval u := funext (iteratedDeriv_poly P j)
  rw [hfun, iteratedDeriv_poly, Function.iterate_succ_apply']
  exact (Polynomial.derivative^[j] P).hasDerivAt x

private lemma deriv_iterate_C_mul (a : ℂ) (P : ℂ[X]) (m : ℕ) :
    Polynomial.derivative^[m] (C a * P) = C a * Polynomial.derivative^[m] P := by
  induction m <;> simp [Function.iterate_succ_apply', *]

private lemma deriv_iterate_X_sub_C_mul (a : ℂ) (P : ℂ[X]) (m : ℕ) :
    Polynomial.derivative^[m + 1] ((X - C a) * P) =
      (X - C a) * Polynomial.derivative^[m + 1] P +
        C ((m + 1 : ℕ) : ℂ) * Polynomial.derivative^[m] P := by
  induction m with
  | zero => simp [derivative_mul]; ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_add, derivative_mul, derivative_mul]
    simp [Function.iterate_succ_apply']; ring

private lemma deriv_iterate_prod_X_sub_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z : ι → ℂ) (m : ℕ) :
    Polynomial.derivative^[m] (∏ l ∈ s, (X - C (z l))) =
      C (m.factorial : ℂ) * ∑ T ∈ s.powersetCard m, ∏ l ∈ s \ T, (X - C (z l)) := by
  induction s using Finset.induction_on generalizing m with
  | empty => cases m <;> simp
  | @insert a s ha ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.prod_insert ha, deriv_iterate_X_sub_C_mul, ih (m + 1), ih m,
        Finset.powersetCard_succ_insert ha]
      have hdisj : Disjoint (s.powersetCard (m + 1)) ((s.powersetCard m).image (insert a)) :=
        Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
          obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
          exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a T'))
      rw [Finset.sum_union hdisj, Finset.sum_image fun T₁ hT₁ T₂ hT₂ heq ↦ by
        simpa [Finset.erase_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hT₁).1 h),
          Finset.erase_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hT₂).1 h)] using
          congrArg (fun U ↦ U.erase a) heq]
      have hsum1 : ∑ T ∈ s.powersetCard (m + 1), ∏ l ∈ insert a s \ T, (X - C (z l)) =
          (X - C (z a)) * ∑ T ∈ s.powersetCard (m + 1), ∏ l ∈ s \ T, (X - C (z l)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [Finset.insert_sdiff_of_notMem _ fun h ↦ ha ((Finset.mem_powersetCard.mp hT).1 h),
          Finset.prod_insert fun h ↦ ha (Finset.mem_sdiff.mp h).1]
      have hsum2 : ∑ T ∈ s.powersetCard m, ∏ l ∈ insert a s \ insert a T, (X - C (z l)) =
          ∑ T ∈ s.powersetCard m, ∏ l ∈ s \ T, (X - C (z l)) :=
        Finset.sum_congr rfl fun T _ ↦ by
          rw [Finset.insert_sdiff_insert, Finset.sdiff_insert,
            Finset.erase_eq_of_notMem fun h ↦ ha (Finset.sdiff_subset h)]
      rw [hsum1, hsum2, mul_add, Nat.factorial_succ, Nat.cast_mul, map_mul]; ring

private lemma poly_map_eq_C_mul_prod {Q : ℝ[X]} {k : ℕ} (hdeg : Q.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Q z) :
    Q.map (algebraMap ℝ ℂ) = C (Q.leadingCoeff : ℂ) * ∏ l : Fin k, (X - C (z l)) := by
  have hfac := hz.eq_C_mul_prod_X_sub_C (by simp [hdeg])
  rwa [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] at hfac

private lemma eval_map_ofReal (p : ℝ[X]) (t : ℝ) :
    ((p.eval t : ℝ) : ℂ) = (p.map (algebraMap ℝ ℂ)).eval (t : ℂ) := by
  rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) t).symm

private lemma tri_dist (t : ℝ) (z₁ z₂ : ℂ) : ‖z₁ - z₂‖ ≤ ‖(t : ℂ) - z₁‖ + ‖(t : ℂ) - z₂‖ := by
  have h := norm_sub_le ((t : ℂ) - z₂) ((t : ℂ) - z₁)
  rw [sub_sub_sub_cancel_left] at h; linarith

private lemma norm_prod_sub_le_of_separated {k : ℕ} (z : Fin k → ℂ)
    {A T : Finset (Fin k)} (hcard : T.card = A.card) (hne : T ≠ A)
    {t d K : ℝ} (hd : 0 ≤ d) (hK : 1 ≤ K)
    (hA : ∀ i ∈ A, ‖(t : ℂ) - z i‖ ≤ d) (hAc : ∀ l ∉ A, K * d ≤ ‖(t : ℂ) - z l‖) :
    K * ∏ l ∈ Finset.univ \ T, ‖(t : ℂ) - z l‖ ≤ ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ := by
  have hsT : Finset.univ \ T = (Finset.univ \ (A ∪ T)) ∪ (A \ T) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hsA : Finset.univ \ A = (Finset.univ \ (A ∪ T)) ∪ (T \ A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hdT : Disjoint (Finset.univ \ (A ∪ T)) (A \ T) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left T (Finset.mem_sdiff.mp h2).1)
  have hdA : Disjoint (Finset.univ \ (A ∪ T)) (T \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_right A (Finset.mem_sdiff.mp h2).1)
  rw [hsT, Finset.prod_union hdT, hsA, Finset.prod_union hdA]
  set P₀ : ℝ := ∏ l ∈ Finset.univ \ (A ∪ T), ‖(t : ℂ) - z l‖
  have hP₀ : 0 ≤ P₀ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hceq : (A \ T).card = (T \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A T
    have h2 := Finset.card_sdiff_add_card_inter T A
    rw [Finset.inter_comm] at h2; omega
  have hr : 1 ≤ (A \ T).card := by
    by_contra h0
    exact hne (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (by omega))) hcard.le).symm
  have hnum : ∏ i ∈ A \ T, ‖(t : ℂ) - z i‖ ≤ d ^ (A \ T).card :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
      hA i (Finset.mem_sdiff.mp hi).1).trans_eq (Finset.prod_const d)
  have hden : (K * d) ^ (T \ A).card ≤ ∏ l ∈ T \ A, ‖(t : ℂ) - z l‖ :=
    (Finset.prod_const (K * d)).symm.le.trans (Finset.prod_le_prod₀
      (fun _ _ ↦ mul_nonneg (zero_le_one.trans hK) hd) fun l hl ↦ hAc l (Finset.mem_sdiff.mp hl).2)
  have hpow : K * d ^ (A \ T).card ≤ (K * d) ^ (T \ A).card := by
    rw [← hceq, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (Nat.ne_of_gt hr)) (pow_nonneg hd _)
  calc K * (P₀ * ∏ i ∈ A \ T, ‖(t : ℂ) - z i‖)
      = P₀ * (K * ∏ i ∈ A \ T, ‖(t : ℂ) - z i‖) := by ring
    _ ≤ P₀ * ∏ l ∈ T \ A, ‖(t : ℂ) - z l‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hnum (zero_le_one.trans hK)).trans (hpow.trans hden)

private lemma abs_eval_deriv_iterate_poly_ge {Φ : ℝ[X]} {k : ℕ}
    (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {A : Finset (Fin k)} {m : ℕ} (hm : A.card = m)
    {t d K : ℝ} (hd : 0 ≤ d) (hK : (2 : ℝ) ^ (k + 2) ≤ K)
    (hA : ∀ i ∈ A, ‖(t : ℂ) - z i‖ ≤ d) (hAc : ∀ l ∉ A, K * d ≤ ‖(t : ℂ) - z l‖) :
    (1 / 2 : ℝ) * (m.factorial : ℝ) * |Φ.derivative.leadingCoeff| *
        ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ ≤
      |iteratedDeriv (m + 1) (fun x : ℝ ↦ Φ.eval x) t| := by
  have hfac := poly_map_eq_C_mul_prod hdeg hz
  have hit : ((iteratedDeriv (m + 1) (fun x : ℝ ↦ Φ.eval x) t : ℝ) : ℂ) =
      (Φ.derivative.leadingCoeff : ℂ) * (m.factorial : ℂ) *
        ∑ T ∈ Finset.univ.powersetCard m, ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l) := by
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ ↦ Φ.eval x) = fun x ↦ Φ.derivative.eval x from
      funext fun x ↦ (Φ.hasDerivAt x).deriv, iteratedDeriv_poly, eval_map_ofReal,
      ← Polynomial.iterate_derivative_map, hfac, deriv_iterate_C_mul, deriv_iterate_prod_X_sub_C]
    simp only [eval_mul, eval_C, ← mul_assoc]; congr 1
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, eval_prod, eval_sub, eval_X, eval_C]
  have hnorm_eq : |iteratedDeriv (m + 1) (fun x : ℝ ↦ Φ.eval x) t| =
      |Φ.derivative.leadingCoeff| * (m.factorial : ℝ) *
        ‖∑ T ∈ Finset.univ.powersetCard m, ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hit, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast]
  rw [hnorm_eq]
  have hA_mem : A ∈ Finset.univ.powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hm⟩
  have hK_ge : (1 : ℝ) ≤ K := (one_le_pow₀ one_le_two).trans hK
  have hcard_le : (((Finset.univ.powersetCard m).erase A).card : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : ((Finset.univ.powersetCard m).erase A).card ≤ k.choose m :=
      (Finset.card_erase_le).trans (by simp [Finset.card_powersetCard])
    have h2 : k.choose m ≤ 2 ^ k := by
      by_cases hmk : m ≤ k
      · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))).trans_eq (Nat.sum_range_choose k)
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    exact_mod_cast h1.trans h2
  have hfrac : (((Finset.univ.powersetCard m).erase A).card : ℝ) * K⁻¹ ≤ 1 / 2 := by
    calc (((Finset.univ.powersetCard m).erase A).card : ℝ) * K⁻¹
        ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 2))⁻¹ :=
          mul_le_mul hcard_le (inv_anti₀ (by positivity) hK) (by positivity) (by positivity)
      _ = 1 / 4 := by rw [pow_add]; field_simp; norm_num
      _ ≤ 1 / 2 := by norm_num
  have herr : ‖∑ T ∈ (Finset.univ.powersetCard m).erase A,
        ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l)‖ ≤
      (1 / 2 : ℝ) * ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ :=
    calc ‖∑ T ∈ (Finset.univ.powersetCard m).erase A, ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l)‖
        ≤ ∑ T ∈ (Finset.univ.powersetCard m).erase A, ∏ l ∈ Finset.univ \ T, ‖(t : ℂ) - z l‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ ↦ (norm_prod _ _).le)
      _ ≤ ∑ _T ∈ (Finset.univ.powersetCard m).erase A,
            K⁻¹ * ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ := Finset.sum_le_sum fun T hT ↦ by
          rw [Finset.mem_erase, Finset.mem_powersetCard] at hT
          exact (le_inv_mul_iff₀ (lt_of_lt_of_le zero_lt_one hK_ge)).mpr
            (norm_prod_sub_le_of_separated z (hT.2.2.trans hm.symm) hT.1 hd hK_ge hA hAc)
      _ = (((Finset.univ.powersetCard m).erase A).card : ℝ) * K⁻¹ *
            ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (1 / 2 : ℝ) * ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ :=
          mul_le_mul_of_nonneg_right hfrac (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hmain : (1 / 2 : ℝ) * ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ ≤
      ‖∑ T ∈ Finset.univ.powersetCard m, ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l)‖ := by
    rw [← Finset.add_sum_erase _ _ hA_mem]
    have hP := norm_add_le (∏ l ∈ Finset.univ \ A, ((t : ℂ) - z l) +
      ∑ T ∈ (Finset.univ.powersetCard m).erase A, ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l))
      (-∑ T ∈ (Finset.univ.powersetCard m).erase A, ∏ l ∈ Finset.univ \ T, ((t : ℂ) - z l))
    simp only [add_neg_cancel_right, norm_neg, norm_prod] at hP; linarith
  calc (1 / 2 : ℝ) * (m.factorial : ℝ) * |Φ.derivative.leadingCoeff| *
        ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖
      = |Φ.derivative.leadingCoeff| * (m.factorial : ℝ) *
          ((1 / 2 : ℝ) * ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖) := by ring
    _ ≤ _ := by gcongr

end PolynomialClusterHelpers

/-! ### 1D Phong--Stein polynomial cluster bound and improper integral -/

section PolynomialCluster

/-- Explicit degree-dependent constant in the 1D Phong--Stein polynomial cluster bound. -/
def phongSteinClusterConst (k : ℕ) : ℝ :=
  (4 * (k : ℝ) ^ 2 + 5 * (k : ℝ) + 2) *
    vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * ((2 : ℝ) ^ (k + 2)) ^ k) ^ k)

theorem phongSteinClusterConst_def (k : ℕ) :
    phongSteinClusterConst k =
      (4 * (k : ℝ) ^ 2 + 5 * (k : ℝ) + 2) *
        vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * ((2 : ℝ) ^ (k + 2)) ^ k) ^ k) := by
  dsimp only [phongSteinClusterConst]

theorem phongSteinClusterConst_nonneg (k : ℕ) : 0 ≤ phongSteinClusterConst k := by
  rw [phongSteinClusterConst_def]; have := vdCorputConst_nonneg k; positivity

theorem phongSteinClusterConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < phongSteinClusterConst k := by
  rw [phongSteinClusterConst_def]; have := vdCorputConst_pos hk; positivity

/-- Root-cluster radius of a leading coefficient $y_L$ and root family
$z : \mathrm{Fin}\,k \to \mathbb{C}$, defined as
$\max_j \min_{S \ni j,\, z_l \ne z_j\,(l \notin S)}
  (|y_L| \prod_{l \notin S} |z_j - z_l|)^{-1/(|S|+1)}$
when $k > 0$, and $0$ when $k = 0$. -/
def phongSteinClusterRadius {k : ℕ} (yL : ℂ) (z : Fin k → ℂ) : ℝ :=
  if hk : 0 < k then
    Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦
      (Finset.univ.filter fun S : Finset (Fin k) ↦ j ∈ S ∧ ∀ l ∉ S, z l ≠ z j).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩⟩
        fun S ↦ (‖yL‖ * ∏ l ∈ Finset.univ \ S, ‖z j - z l‖) ^ (-(1 : ℝ) / ((S.card : ℝ) + 1))
  else 0

theorem phongSteinClusterRadius_def {k : ℕ} (yL : ℂ) (z : Fin k → ℂ) :
    phongSteinClusterRadius yL z =
      if hk : 0 < k then
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦
          (Finset.univ.filter fun S : Finset (Fin k) ↦ j ∈ S ∧ ∀ l ∉ S, z l ≠ z j).inf'
            ⟨Finset.univ, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩⟩
            fun S ↦
              (‖yL‖ * ∏ l ∈ Finset.univ \ S, ‖z j - z l‖) ^ (-(1 : ℝ) / ((S.card : ℝ) + 1))
      else 0 := by
  dsimp only [phongSteinClusterRadius]

@[simp]
theorem phongSteinClusterRadius_zero (yL : ℂ) (z : Fin 0 → ℂ) :
    phongSteinClusterRadius yL z = 0 := by
  simp [phongSteinClusterRadius_def]

theorem phongSteinClusterRadius_nonneg {k : ℕ} (yL : ℂ) (z : Fin k → ℂ) :
    0 ≤ phongSteinClusterRadius yL z := by
  rw [phongSteinClusterRadius_def]; split_ifs with hk
  · refine le_trans ?_ (Finset.le_sup' (f := _) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
    exact Finset.le_inf' _ _ fun S _ ↦ Real.rpow_nonneg
      (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) _
  · exact le_rfl

/-- Positivity of `phongSteinClusterRadius` when `0 < k` and `yL ≠ 0`. -/
theorem phongSteinClusterRadius_pos {k : ℕ} (hk : 0 < k) {yL : ℂ} (hyL : yL ≠ 0)
    (z : Fin k → ℂ) : 0 < phongSteinClusterRadius yL z := by
  rw [phongSteinClusterRadius_def, dite_eq_left hk]
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := _) (Finset.mem_univ (⟨0, hk⟩ : Fin k)))
  refine (Finset.lt_inf'_iff _).mpr fun S hS ↦ Real.rpow_pos_of_pos
    (mul_pos (norm_pos_iff.mpr hyL) (Finset.prod_pos fun l hl ↦ norm_pos_iff.mpr
      (sub_ne_zero.mpr ((Finset.mem_filter.mp hS).2.2 l (Finset.mem_sdiff.mp hl).2).symm))) _

/-- Every root index $j$ admits a cluster $C \ni j$ witnessing `phongSteinClusterRadius`. -/
theorem phongSteinClusterRadius_spec {k : ℕ} (hk : 0 < k) {yL : ℂ} (hyL : yL ≠ 0)
    (z : Fin k → ℂ) (j : Fin k) :
    ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ phongSteinClusterRadius yL z ^ (C.card + 1) *
        (‖yL‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖) := by
  set M := phongSteinClusterRadius yL z
  let ℱ := Finset.univ.filter fun S : Finset (Fin k) ↦ j ∈ S ∧ ∀ l ∉ S, z l ≠ z j
  have hℱ : ℱ.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_univ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩⟩
  obtain ⟨C, hC_mem, hC_eq⟩ := Finset.exists_mem_eq_inf' hℱ fun S ↦
    (‖yL‖ * ∏ l ∈ Finset.univ \ S, ‖z j - z l‖) ^ (-(1 : ℝ) / ((S.card : ℝ) + 1))
  have hC_prop := (Finset.mem_filter.mp hC_mem).2
  set B := ‖yL‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖
  have hB : 0 < B := mul_pos (norm_pos_iff.mpr hyL) (Finset.prod_pos fun l hl ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hC_prop.2 l (Finset.mem_sdiff.mp hl).2).symm))
  have hle_M : B ^ (-(1 : ℝ) / ((C.card : ℝ) + 1)) ≤ M := by
    rw [← hC_eq]; dsimp only [M]; rw [phongSteinClusterRadius_def, dite_eq_left hk]
    exact Finset.le_sup' (fun j : Fin k ↦
      (Finset.univ.filter fun S : Finset (Fin k) ↦ j ∈ S ∧ ∀ l ∉ S, z l ≠ z j).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_univ _, fun _ h ↦ (h (Finset.mem_univ _)).elim⟩⟩
        fun S ↦ (‖yL‖ * ∏ l ∈ Finset.univ \ S, ‖z j - z l‖) ^
          (-(1 : ℝ) / ((S.card : ℝ) + 1))) (Finset.mem_univ j)
  have hexp : (0 : ℝ) < (C.card : ℝ) + 1 := by positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB.le _) hle_M hexp.le
  rw [← Real.rpow_mul hB.le, div_mul_cancel₀ _ hexp.ne', Real.rpow_neg_one,
    ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast] at hpow
  exact ⟨C, hC_prop.1, (inv_le_iff_one_le_mul₀ hB).mp hpow⟩

/-- Any positive $M$ admitting cluster witnesses for every root bounds
`phongSteinClusterRadius` above. -/
theorem phongSteinClusterRadius_le_of_bound {k : ℕ} (hk : 0 < k) (yL : ℂ) (z : Fin k → ℂ)
    {M : ℝ} (hM : 0 < M)
    (h : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) * (‖yL‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖)) :
    phongSteinClusterRadius yL z ≤ M := by
  rw [phongSteinClusterRadius_def, dite_eq_left hk]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  obtain ⟨C, hjC, hC⟩ := h j
  set B := ‖yL‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖
  have hB : 0 < B := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hM.le (C.card + 1)) hle; linarith
  have hsep : ∀ l ∉ C, z l ≠ z j := fun l hl hzl ↦ by
    have hp0 : ∏ s ∈ Finset.univ \ C, ‖z j - z s‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩) (by simp [hzl])
    simp [B, hp0] at hB
  refine Finset.inf'_le_of_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC, hsep⟩) ?_
  have hexp : (0 : ℝ) < (C.card : ℝ) + 1 := by positivity
  have hinv : B⁻¹ ≤ M ^ ((C.card : ℝ) + 1) := by
    rw [inv_le_iff_one_le_mul₀' hB, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast, mul_comm]
    simpa using hC
  calc B ^ (-(1 : ℝ) / ((C.card : ℝ) + 1))
      = (B⁻¹) ^ ((1 : ℝ) / ((C.card : ℝ) + 1)) := by
        rw [Real.inv_rpow hB.le, ← Real.rpow_neg hB.le, neg_div]
    _ ≤ (M ^ ((C.card : ℝ) + 1)) ^ ((1 : ℝ) / ((C.card : ℝ) + 1)) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hB.le) hinv (by positivity)
    _ = M := by rw [← Real.rpow_mul hM.le, mul_one_div_cancel hexp.ne', Real.rpow_one]

private noncomputable def realRootsIn (a b : ℝ) (p : ℝ[X]) : Finset ℝ :=
  p.roots.toFinset.filter fun x ↦ x ∈ Set.Icc a b

private lemma mem_realRootsIn_iff {a b x : ℝ} {p : ℝ[X]} (hp : p ≠ 0) :
    x ∈ realRootsIn a b p ↔ p.eval x = 0 ∧ x ∈ Set.Icc a b := by
  simp [realRootsIn, mem_roots hp, and_comm]

private lemma card_realRootsIn_le {a b : ℝ} {p : ℝ[X]} : (realRootsIn a b p).card ≤ p.natDegree :=
  (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))

private noncomputable def normDiffPoly (w : ℂ) (R : ℝ) : ℝ[X] :=
  (X - C w.re) ^ 2 + C (w.im ^ 2 - R ^ 2)

private lemma normDiffPoly_eval (w : ℂ) (R t : ℝ) :
    (normDiffPoly w R).eval t = ‖(t : ℂ) - w‖ ^ 2 - R ^ 2 := by
  simp only [normDiffPoly, eval_add, eval_pow, eval_sub, eval_X, eval_C]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul, neg_neg]; ring

private lemma normDiffPoly_ne_zero (w : ℂ) (R : ℝ) : normDiffPoly w R ≠ 0 := fun h ↦ by
  have h0 : (normDiffPoly w R).coeff 2 = 0 := by rw [h, coeff_zero]
  simp [normDiffPoly, sub_eq_add_neg, sq, add_mul, mul_add] at h0

private lemma normDiffPoly_natDegree_le (w : ℂ) (R : ℝ) : (normDiffPoly w R).natDegree ≤ 2 :=
  (natDegree_add_le _ _).trans
    (max_le (natDegree_pow_le.trans (by simp)) ((natDegree_C _).le.trans (by omega)))

private noncomputable def pairDistPoly (w₁ w₂ : ℂ) : ℝ[X] :=
  (X - C w₁.re) ^ 2 + C (w₁.im ^ 2) - ((X - C w₂.re) ^ 2 + C (w₂.im ^ 2))

private lemma pairDistPoly_eval (w₁ w₂ : ℂ) (t : ℝ) :
    (pairDistPoly w₁ w₂).eval t = ‖(t : ℂ) - w₁‖ ^ 2 - ‖(t : ℂ) - w₂‖ ^ 2 := by
  simp only [pairDistPoly, eval_sub, eval_add, eval_pow, eval_X, eval_C]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul, neg_neg]; ring

private lemma pairDistPoly_natDegree_le (w₁ w₂ : ℂ) : (pairDistPoly w₁ w₂).natDegree ≤ 2 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    exact (natDegree_add_le _ _).trans
      (max_le (natDegree_pow_le.trans (by simp)) ((natDegree_C _).le.trans (by omega)))

private lemma poly_nonneg_on_Icc_of_no_root {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hno : ∀ x ∈ Set.Ioo c d, p.eval x ≠ 0) (hpos : 0 < p.eval ((c + d) / 2)) :
    ∀ t ∈ Set.Icc c d, 0 ≤ p.eval t := by
  set t₀ := (c + d) / 2
  have ht₀ : t₀ ∈ Set.Ioo c d := by dsimp only [t₀]; constructor <;> linarith
  have hIoo : ∀ x ∈ Set.Ioo c d, 0 < p.eval x := fun x hx ↦ by
    by_contra hnot
    have hneg : p.eval x < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hno x hx)
    rcases le_total x t₀ with hxt | htx
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hxt p.continuous.continuousOn
        (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno w ⟨hx.1.trans_le hw.1, hw.2.trans_lt ht₀.2⟩ hw0
    · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' htx p.continuous.continuousOn
        (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno w ⟨ht₀.1.trans_le hw.1, hw.2.trans_lt hx.2⟩ hw0
  exact fun t ht ↦ (isClosed_Ici.preimage p.continuous).closure_subset_iff.mpr
    (fun x hx ↦ (hIoo x hx).le) (closure_Ioo hcd.ne ▸ ht)

private lemma poly_nonpos_on_Icc_of_no_root {p : ℝ[X]} {c d : ℝ} (hcd : c < d)
    (hno : ∀ x ∈ Set.Ioo c d, p.eval x ≠ 0) (hneg : p.eval ((c + d) / 2) < 0) :
    ∀ t ∈ Set.Icc c d, p.eval t ≤ 0 := fun t ht ↦ by
  simpa using poly_nonneg_on_Icc_of_no_root (p := -p) hcd
    (fun x hx h0 ↦ hno x hx (by simpa using h0)) (by simpa using hneg) t ht

private lemma mono_or_anti_of_deriv_ne_zero (Φ : ℝ[X]) {c d : ℝ} (hcd : c < d)
    (hno_d2 : ∀ x ∈ Set.Ioo c d, Φ.derivative.derivative.eval x ≠ 0) :
    MonotoneOn (deriv (fun u : ℝ ↦ Φ.eval u)) (Set.Icc c d) ∨
      AntitoneOn (deriv (fun u : ℝ ↦ Φ.eval u)) (Set.Icc c d) := by
  have hd_eq : deriv (fun u : ℝ ↦ Φ.eval u) = fun u ↦ Φ.derivative.eval u :=
    funext fun u ↦ (Φ.hasDerivAt u).deriv
  rw [hd_eq]
  have hc1 := Φ.derivative.continuous.continuousOn (s := Set.Icc c d)
  have hd1 : DifferentiableOn ℝ (fun u ↦ Φ.derivative.eval u) (interior (Set.Icc c d)) :=
    fun x _ ↦ Φ.derivative.differentiableAt.differentiableWithinAt
  rcases lt_or_gt_of_ne (hno_d2 ((c + d) / 2) ⟨by linarith, by linarith⟩) with hneg | hpos
  · right; exact antitoneOn_of_deriv_nonpos (convex_Icc c d) hc1 hd1 fun x hx ↦ by
      rw [Polynomial.deriv]
      exact poly_nonpos_on_Icc_of_no_root hcd hno_d2 hneg x (interior_subset hx)
  · left; exact monotoneOn_of_deriv_nonneg (convex_Icc c d) hc1 hd1 fun x hx ↦ by
      rw [Polynomial.deriv]
      exact poly_nonneg_on_Icc_of_no_root hcd hno_d2 hpos x (interior_subset hx)

private lemma normDiffPoly_le_on_Icc {w : ℂ} {R c d : ℝ} (hcd : c < d) (hR : 0 ≤ R)
    (hno : ∀ x ∈ Set.Ioo c d, (normDiffPoly w R).eval x ≠ 0)
    (hle : ‖(((c + d) / 2 : ℝ) : ℂ) - w‖ ≤ R) : ∀ t ∈ Set.Icc c d, ‖(t : ℂ) - w‖ ≤ R := by
  have hlt : ‖(((c + d) / 2 : ℝ) : ℂ) - w‖ < R := lt_of_le_of_ne hle fun heq ↦
    hno ((c + d) / 2) ⟨by linarith, by linarith⟩ (by rw [normDiffPoly_eval, heq, sub_self])
  have hneg : (normDiffPoly w R).eval ((c + d) / 2) < 0 := by
    rw [normDiffPoly_eval]
    linarith [sq_lt_sq' (by linarith [norm_nonneg ((((c + d) / 2 : ℝ) : ℂ) - w)]) hlt]
  intro t ht
  have hnp := poly_nonpos_on_Icc_of_no_root hcd hno hneg t ht
  rw [normDiffPoly_eval] at hnp; exact (sq_le_sq₀ (norm_nonneg _) hR).mp (by linarith)

private lemma normDiffPoly_ge_on_Icc {w : ℂ} {R c d : ℝ} (hcd : c < d) (hR : 0 ≤ R)
    (hno : ∀ x ∈ Set.Ioo c d, (normDiffPoly w R).eval x ≠ 0)
    (hge : R ≤ ‖(((c + d) / 2 : ℝ) : ℂ) - w‖) : ∀ t ∈ Set.Icc c d, R ≤ ‖(t : ℂ) - w‖ := by
  have hgt : R < ‖(((c + d) / 2 : ℝ) : ℂ) - w‖ := lt_of_le_of_ne hge fun heq ↦
    hno ((c + d) / 2) ⟨by linarith, by linarith⟩ (by rw [normDiffPoly_eval, ← heq, sub_self])
  have hpos : 0 < (normDiffPoly w R).eval ((c + d) / 2) := by
    rw [normDiffPoly_eval]; linarith [sq_lt_sq' (by linarith) hgt]
  intro t ht
  have hnn := poly_nonneg_on_Icc_of_no_root hcd hno hpos t ht
  rw [normDiffPoly_eval] at hnn; exact (sq_le_sq₀ hR (norm_nonneg _)).mp (by linarith)

private lemma cluster_interval_bound {Φ : ℝ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    {c d : ℝ} (hcd : c < d)
    (hno_d2 : ∀ x ∈ Set.Ioo c d, Φ.derivative.derivative.eval x ≠ 0)
    (hno_M : ∀ l : Fin k, ∀ x ∈ Set.Ioo c d, (normDiffPoly (z l) M).eval x ≠ 0)
    (hno_K : ∀ l : Fin k, ∀ i : Fin (k + 1), ∀ x ∈ Set.Ioo c d,
      (normDiffPoly (z l) (2 * ((2 : ℝ) ^ (k + 2)) ^ i.val * M)).eval x ≠ 0)
    (hno_pair : ∀ j l : Fin k, pairDistPoly (z j) (z l) ≠ 0 →
      ∀ x ∈ Set.Ioo c d, (pairDistPoly (z j) (z l)).eval x ≠ 0) :
    ‖∫ t in c..d, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖ ≤
      vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * ((2 : ℝ) ^ (k + 2)) ^ k) ^ k) * M := by
  let K : ℝ := (2 : ℝ) ^ (k + 2)
  have hK_ge8 : 8 ≤ K := (by norm_num : (8 : ℝ) = 2 ^ 3) ▸ pow_le_pow_right₀ one_le_two (by omega)
  let t₀ : ℝ := (c + d) / 2
  have ht₀ : t₀ ∈ Set.Ioo c d := by dsimp only [t₀]; exact ⟨by linarith, by linarith⟩
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin k ↦ ‖(t₀ : ℂ) - z j‖) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hj₀_Icc : ∀ l : Fin k, ∀ t ∈ Set.Icc c d, ‖(t : ℂ) - z j₀‖ ≤ ‖(t : ℂ) - z l‖ := by
    intro l t ht; by_cases hp0 : pairDistPoly (z l) (z j₀) = 0
    · have : ‖(t : ℂ) - z l‖ ^ 2 - ‖(t : ℂ) - z j₀‖ ^ 2 = 0 := by
        rw [← pairDistPoly_eval, hp0, eval_zero]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    · have hpos0 : 0 < (pairDistPoly (z l) (z j₀)).eval t₀ := by
        have hne0 := hno_pair l j₀ hp0 t₀ ht₀; rw [pairDistPoly_eval] at hne0 ⊢
        exact lt_of_le_of_ne (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
          (hj₀_min l (Finset.mem_univ l)) 2)) hne0.symm
      have hnn := poly_nonneg_on_Icc_of_no_root hcd (hno_pair l j₀ hp0) hpos0 t ht
      rw [pairDistPoly_eval] at hnn
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hvdc_ge2 : 2 ≤ vdCorputConst k := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [vdCorputConst_succ]
    linarith [vdCorputConst_nonneg r]
  have h3K1 : 1 ≤ 3 * K ^ k := by have : 1 ≤ K ^ k := one_le_pow₀ (by linarith); nlinarith
  have hdom1 : 4 * K ^ k ≤ vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) := by
    have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := le_self_pow₀ one_le_two (by omega)
    have hpowK : K ^ k ≤ (3 * K ^ k) ^ k := (by linarith [pow_nonneg (by linarith : 0 ≤ K) k] :
      K ^ k ≤ 3 * K ^ k).trans (le_self_pow₀ h3K1 (by omega))
    calc 4 * K ^ k ≤ (vdCorputConst k * (2 * (2 : ℝ) ^ k)) * (3 * K ^ k) ^ k :=
          mul_le_mul (by nlinarith) hpowK (pow_nonneg (by linarith) k) (by positivity)
      _ = vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) := by ring
  have hdom2 : (2 : ℝ) ^ (k + 1) ≤ vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) := by
    have h3Kk : 1 ≤ (3 * K ^ k) ^ k := one_le_pow₀ h3K1
    calc (2 : ℝ) ^ (k + 1) = 1 * (2 * (2 : ℝ) ^ k * 1) := by rw [pow_succ]; ring
      _ ≤ vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) := by gcongr; linarith
  by_cases hcase1 : ∀ l : Fin k, ‖(t₀ : ℂ) - z l‖ ≤ 2 * K ^ k * M
  · have hbj := normDiffPoly_le_on_Icc hcd (by positivity)
      (hno_K j₀ ⟨k, Nat.lt_succ_self k⟩) (hcase1 j₀)
    have hlen : d - c ≤ 4 * K ^ k * M := by
      have hc := (Complex.abs_re_le_norm ((c : ℂ) - z j₀)).trans (hbj c ⟨le_rfl, hcd.le⟩)
      have hd := (Complex.abs_re_le_norm ((d : ℂ) - z j₀)).trans (hbj d ⟨hcd.le, le_rfl⟩)
      simp only [Complex.sub_re, Complex.ofReal_re] at hc hd; linarith [abs_le.mp hc, abs_le.mp hd]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
      (a := c) (b := d) (f := fun t ↦ Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)))
      fun t _ ↦ by rw [norm_exp_I_ofReal]
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hcd.le)] at hbd
    exact hbd.trans (hlen.trans (mul_le_mul_of_nonneg_right hdom1 hM.le))
  · by_cases hcase2 : M ≤ ‖(t₀ : ℂ) - z j₀‖
    · have hge_M := normDiffPoly_ge_on_Icc hcd hM.le (hno_M j₀) hcase2
      obtain ⟨C, _, hC⟩ := hclust j₀
      have hfactor : ∀ t : ℝ, |Φ.derivative.eval t| =
          |Φ.derivative.leadingCoeff| * ∏ l : Fin k, ‖(t : ℂ) - z l‖ := fun t ↦ by
        have hfac := poly_map_eq_C_mul_prod hdeg hz
        have hev : ((Φ.derivative.eval t : ℝ) : ℂ) =
            (Φ.derivative.leadingCoeff : ℂ) * ∏ l : Fin k, ((t : ℂ) - z l) := by
          rw [eval_map_ofReal, hfac]; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hev, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_prod]
      have hderiv_lb : ∀ t ∈ Set.Icc c d,
          ((2 : ℝ) ^ k * M)⁻¹ ≤ |iteratedDeriv 1 (fun x : ℝ ↦ Φ.eval x) t| := fun t ht ↦ by
        rw [iteratedDeriv_one, (Φ.hasDerivAt t).deriv, hfactor t,
          ← Finset.prod_sdiff (Finset.subset_univ C), mul_comm (∏ l ∈ Finset.univ \ C, _)]
        have hprodC : M ^ C.card ≤ ∏ l ∈ C, ‖(t : ℂ) - z l‖ :=
          (Finset.prod_const M).symm.le.trans (Finset.prod_le_prod₀ (fun _ _ ↦ hM.le) fun l _ ↦
            (hge_M t ht).trans (hj₀_Icc l t ht))
        have hprodCc : (2⁻¹ : ℝ) ^ (Finset.univ \ C).card * ∏ l ∈ Finset.univ \ C, ‖z j₀ - z l‖ ≤
            ∏ l ∈ Finset.univ \ C, ‖(t : ℂ) - z l‖ := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l _ ↦ by
            linarith [tri_dist t (z j₀) (z l), hj₀_Icc l t ht]
        have hpow_half : ((2 : ℝ) ^ k)⁻¹ ≤ (2⁻¹ : ℝ) ^ (Finset.univ \ C).card := by
          rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two
            (by simpa using Finset.card_le_univ (Finset.univ \ C)))
        calc ((2 : ℝ) ^ k * M)⁻¹
            = ((2 : ℝ) ^ k)⁻¹ * M ^ C.card * (M ^ (C.card + 1))⁻¹ := by
              rw [pow_succ]; field_simp [hM.ne']
          _ ≤ ((2⁻¹ : ℝ) ^ (Finset.univ \ C).card * M ^ C.card) *
                (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ C, ‖z j₀ - z l‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hpow_half (by positivity))
                ((inv_le_iff_one_le_mul₀' (by positivity)).mpr hC) (by positivity) (by positivity)
          _ = |Φ.derivative.leadingCoeff| *
                (M ^ C.card * ((2⁻¹ : ℝ) ^ (Finset.univ \ C).card *
                  ∏ l ∈ Finset.univ \ C, ‖z j₀ - z l‖)) := by ring
          _ ≤ |Φ.derivative.leadingCoeff| *
                ((∏ l ∈ C, ‖(t : ℂ) - z l‖) * ∏ l ∈ Finset.univ \ C, ‖(t : ℂ) - z l‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hprodC hprodCc (by positivity) (by positivity))
                (abs_nonneg _)
      have hvdc := norm_integral_exp_I_le_of_deriv_succ_ge (m := 1) le_rfl hcd.le
        (by positivity : 0 < ((2 : ℝ) ^ k * M)⁻¹)
        (fun j _ x _ ↦ hasDerivAt_iteratedDeriv_poly Φ j x)
        (by
          have hfun : iteratedDeriv 1 (fun x : ℝ ↦ Φ.eval x) = fun x ↦ Φ.derivative.eval x :=
            funext fun x ↦ by rw [iteratedDeriv_one, (Φ.hasDerivAt x).deriv]
          rw [hfun]; exact Φ.derivative.continuous.continuousOn)
        (fun _ ↦ mono_or_anti_of_deriv_ne_zero Φ hcd hno_d2) hderiv_lb
      rw [vdCorputConst_one, Nat.cast_one, neg_div, div_one, Real.rpow_neg_one, inv_inv] at hvdc
      have h2k : 2 * ((2 : ℝ) ^ k * M) = (2 : ℝ) ^ (k + 1) * M := by rw [pow_succ]; ring
      exact (hvdc.trans_eq h2k).trans (mul_le_mul_of_nonneg_right hdom2 hM.le)
    · push Not at hcase1 hcase2
      obtain ⟨l₀, hl₀⟩ := hcase1; obtain ⟨C₀, hj₀C₀, hC₀⟩ := hclust j₀
      let C := C₀.filter fun s ↦ ‖z j₀ - z s‖ < M
      have hj₀C : j₀ ∈ C := Finset.mem_filter.mpr ⟨hj₀C₀, by simp [hM]⟩
      have hC_sub : C ⊆ C₀ := Finset.filter_subset _ _
      have hsdiff_eq : ∀ {U V : Finset (Fin k)},
          V ⊆ U → Finset.univ \ V = (Finset.univ \ U) ∪ (U \ V) :=
        fun {U V} hVU ↦ by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨fun hx ↦ by by_cases hxU : x ∈ U <;> tauto,
            fun hx ↦ hx.elim (fun h hc ↦ h (hVU hc)) (fun h ↦ h.2)⟩
      have hsdiff_disj : ∀ {U V : Finset (Fin k)}, Disjoint (Finset.univ \ U) (U \ V) :=
        fun {U V} ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hC_bound : 1 ≤ M ^ (C.card + 1) *
          (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ C, ‖z j₀ - z l‖) := by
        have hprod_C₀C : M ^ (C₀ \ C).card ≤ ∏ s ∈ C₀ \ C, ‖z j₀ - z s‖ :=
          (Finset.prod_const M).symm.le.trans (Finset.prod_le_prod₀ (fun _ _ ↦ hM.le) fun s hs ↦ by
            rw [Finset.mem_sdiff, Finset.mem_filter] at hs
            exact not_lt.mp fun hlt ↦ hs.2 ⟨hs.1, hlt⟩)
        have hcs : C.card + 1 + (C₀ \ C).card = C₀.card + 1 := by
          have := Finset.card_sdiff_add_card_eq_card hC_sub; omega
        calc 1 ≤ M ^ (C₀.card + 1) *
              (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ C₀, ‖z j₀ - z l‖) := hC₀
          _ = M ^ (C.card + 1) * (|Φ.derivative.leadingCoeff| *
                ((∏ l ∈ Finset.univ \ C₀, ‖z j₀ - z l‖) * M ^ (C₀ \ C).card)) := by
              rw [← hcs, pow_add]; ring
          _ ≤ _ := by rw [hsdiff_eq hC_sub, Finset.prod_union hsdiff_disj]; gcongr
      let B : ℕ → Finset (Fin k) := fun i ↦
        Finset.univ.filter fun l ↦ ‖(t₀ : ℂ) - z l‖ < 2 * K ^ i * M
      have hB_le : ∀ {p q : ℕ}, p ≤ q → B p ⊆ B q := fun {p q} hpq l hl ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        have hK1 : 1 ≤ K := by dsimp only [K]; exact one_le_pow₀ one_le_two
        have hKp := pow_le_pow_right₀ hK1 hpq; exact hl.trans_le (by gcongr)
      have hC_sub_B0 : C ⊆ B 0 := fun s hs ↦ by
        simp only [C, B, Finset.mem_filter, Finset.mem_univ, true_and, pow_zero, mul_one] at hs ⊢
        have htri := norm_sub_le_norm_sub_add_norm_sub (t₀ : ℂ) (z j₀) (z s); linarith
      have hBk_lt : (B k).card < k := by
        have hl₀_not : l₀ ∉ B k := by simp [B, hl₀.le]
        simpa using Finset.card_lt_card
          (Finset.ssubset_univ_iff.mpr fun heq ↦ hl₀_not (heq ▸ Finset.mem_univ l₀) :
            B k ⊂ Finset.univ)
      have hpig : ∃ i < k, B i = B (i + 1) := by
        by_contra hne; push Not at hne
        have hstep : ∀ i ≤ k, (B 0).card + i ≤ (B i).card := fun i hi ↦ by
          induction i with
          | zero => simp
          | succ i ihi =>
            have hlt := Finset.card_lt_card
              (ssubset_iff_subset_ne.mpr ⟨hB_le (Nat.le_add_right i 1), hne i hi⟩)
            have := ihi (Nat.le_of_succ_le hi); omega
        have hB0_pos : 1 ≤ (B 0).card := Finset.one_le_card.mpr ⟨j₀, hC_sub_B0 hj₀C⟩
        have := hstep k le_rfl; omega
      obtain ⟨i, hi_lt, hi_eq⟩ := hpig
      let A := B i; have hC_sub_A : C ⊆ A := hC_sub_B0.trans (hB_le (Nat.zero_le i))
      let m := A.card; have hm_pos : 1 ≤ m := Finset.one_le_card.mpr ⟨j₀, hC_sub_A hj₀C⟩
      have hm_lt : m < k := (Finset.card_le_card (hB_le hi_lt.le)).trans_lt hBk_lt
      let d_A : ℝ := 2 * K ^ i * M
      have hA_Icc : ∀ s ∈ A, ∀ t ∈ Set.Icc c d, ‖(t : ℂ) - z s‖ ≤ d_A := fun s hs ↦
        normDiffPoly_le_on_Icc hcd (by positivity) (hno_K s ⟨i, Nat.lt_succ_of_lt hi_lt⟩)
          (Finset.mem_filter.mp hs).2.le
      have hAc_Icc : ∀ l ∉ A, ∀ t ∈ Set.Icc c d, K * d_A ≤ ‖(t : ℂ) - z l‖ := fun l hl ↦ by
        dsimp only [A] at hl; rw [hi_eq] at hl
        have hl0 : 2 * K ^ (i + 1) * M ≤ ‖(t₀ : ℂ) - z l‖ := by simpa [B] using hl
        rw [show K * d_A = 2 * K ^ (i + 1) * M by dsimp only [d_A]; rw [pow_succ]; ring]
        exact normDiffPoly_ge_on_Icc hcd (by positivity)
          (hno_K l ⟨i + 1, Nat.succ_lt_succ hi_lt⟩) hl0
      let c_k : ℝ := (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k)⁻¹
      have hc_k_pos : 0 < c_k := by positivity
      have hc_k_inv_ge1 : 1 ≤ c_k⁻¹ := by
        dsimp only [c_k]; rw [inv_inv]
        nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k), one_le_pow₀ h3K1 (n := k)]
      let μ_m : ℝ := c_k * M ^ (-((m + 1 : ℕ) : ℝ))
      have hμ_m_pos : 0 < μ_m := by positivity
      have hderiv_lb : ∀ t ∈ Set.Icc c d,
          μ_m ≤ |iteratedDeriv (m + 1) (fun x : ℝ ↦ Φ.eval x) t| := fun t ht ↦ by
        have hleib := abs_eval_deriv_iterate_poly_ge hdeg hz rfl (by positivity : 0 ≤ d_A)
          (le_refl K) (fun s hs ↦ hA_Icc s hs t ht) (fun l hl ↦ hAc_Icc l hl t ht)
        have hm_fac : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hprod_t : ((2 : ℝ) ^ k)⁻¹ * ∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖ ≤
            ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ := by
          have hpow : ((2 : ℝ) ^ k)⁻¹ ≤ (2⁻¹ : ℝ) ^ (Finset.univ \ A).card := by
            rw [inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two
              (by simpa using Finset.card_le_univ (Finset.univ \ A)))
          calc ((2 : ℝ) ^ k)⁻¹ * ∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖
              ≤ ∏ l ∈ Finset.univ \ A, (2⁻¹ * ‖z j₀ - z l‖) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]; gcongr
            _ ≤ ∏ l ∈ Finset.univ \ A, ‖(t : ℂ) - z l‖ :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l hl ↦ by
                  have h1 := hA_Icc j₀ (hC_sub_A hj₀C) t ht
                  have h2 := hAc_Icc l (Finset.mem_sdiff.mp hl).2 t ht
                  have hdA : 0 ≤ d_A := by positivity
                  have h12 : 2 * ‖(t : ℂ) - z j₀‖ ≤ ‖(t : ℂ) - z l‖ := by nlinarith [hdA, hK_ge8]
                  linarith [tri_dist t (z j₀) (z l), norm_nonneg ((t : ℂ) - z l)]
        have hAC_bound : ∏ s ∈ A \ C, ‖z j₀ - z s‖ ≤ (3 * K ^ k * M) ^ (A \ C).card :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s hs ↦ by
            have hs_t0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
            have hKi : K ^ i ≤ K ^ k := pow_le_pow_right₀ (by linarith) hi_lt.le
            have hKk1 : 1 ≤ K ^ k := one_le_pow₀ (by linarith)
            nlinarith [tri_dist t₀ (z j₀) (z s)]).trans_eq (Finset.prod_const _)
        have hA_cluster : ((3 * K ^ k) ^ k)⁻¹ * M ^ (-((m + 1 : ℕ) : ℝ)) ≤
            |Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖ := by
          have hcard_AC : C.card + 1 + (A \ C).card = m + 1 := by
            have := Finset.card_sdiff_add_card_eq_card hC_sub_A; omega
          have h3K_pow : (3 * K ^ k) ^ (A \ C).card ≤ (3 * K ^ k) ^ k :=
            pow_le_pow_right₀ h3K1 ((Finset.card_le_card Finset.sdiff_subset).trans hm_lt.le)
          have h1_le : 1 ≤ M ^ (m + 1) * (3 * K ^ k) ^ k *
              (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖) :=
            calc 1 ≤ M ^ (C.card + 1) * (|Φ.derivative.leadingCoeff| *
                    ((∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖) * ∏ s ∈ A \ C, ‖z j₀ - z s‖)) := by
                  rw [← Finset.prod_union hsdiff_disj, ← hsdiff_eq hC_sub_A]; exact hC_bound
              _ ≤ M ^ (C.card + 1) * (|Φ.derivative.leadingCoeff| *
                    ((∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖) *
                      ((3 * K ^ k) ^ k * M ^ (A \ C).card))) := by
                  have hAC' : ∏ s ∈ A \ C, ‖z j₀ - z s‖ ≤
                      (3 * K ^ k) ^ k * M ^ (A \ C).card :=
                    hAC_bound.trans (by
                      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h3K_pow (by positivity))
                  gcongr
              _ = _ := by rw [← hcard_AC, pow_add]; ring
          rw [Real.rpow_neg hM.le, Real.rpow_natCast, ← mul_inv]
          exact (inv_le_iff_one_le_mul₀' (by positivity)).mpr (by linarith)
        calc μ_m = (1 / 2 : ℝ) * 1 * ((2 : ℝ) ^ k)⁻¹ *
                (((3 * K ^ k) ^ k)⁻¹ * M ^ (-((m + 1 : ℕ) : ℝ))) := by dsimp only [μ_m, c_k]; ring
          _ ≤ (1 / 2 : ℝ) * (m.factorial : ℝ) * ((2 : ℝ) ^ k)⁻¹ *
                (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖) := by gcongr
          _ = (1 / 2 : ℝ) * (m.factorial : ℝ) * |Φ.derivative.leadingCoeff| *
                (((2 : ℝ) ^ k)⁻¹ * ∏ l ∈ Finset.univ \ A, ‖z j₀ - z l‖) := by ring
          _ ≤ |iteratedDeriv (m + 1) (fun x : ℝ ↦ Φ.eval x) t| :=
              hleib.trans' (mul_le_mul_of_nonneg_left hprod_t (by positivity))
      have hvdc := norm_integral_exp_I_le_of_deriv_succ_ge (m := m + 1) (by omega) hcd.le hμ_m_pos
        (fun j _ x _ ↦ hasDerivAt_iteratedDeriv_poly Φ j x)
        (by
          have hfun : iteratedDeriv (m + 1) (fun x : ℝ ↦ Φ.eval x) =
              fun x ↦ (Polynomial.derivative^[m + 1] Φ).eval x :=
            funext (iteratedDeriv_poly Φ (m + 1))
          rw [hfun]; exact (Polynomial.derivative^[m + 1] Φ).continuous.continuousOn)
        (fun h1 ↦ by omega) hderiv_lb
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hck : c_k ^ (-((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤ c_k⁻¹ := by
        rw [Real.rpow_neg hc_k_pos.le, ← Real.inv_rpow hc_k_pos.le]
        exact (Real.rpow_le_rpow_of_exponent_le hc_k_inv_ge1
          (div_le_one_of_le₀ (by norm_cast; omega) hm1_pos.le)).trans_eq (Real.rpow_one _)
      have hμ_pow : μ_m ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ c_k⁻¹ * M := by
        rw [Real.mul_rpow hc_k_pos.le (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le,
          neg_div, neg_mul_neg, mul_one_div_cancel hm1_pos.ne', Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hck hM.le
      have hvdc_c : vdCorputConst (m + 1) ≤ vdCorputConst k := by
        have hpow : (2 : ℝ) ^ (m + 1 + 1) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        rw [vdCorputConst_def, vdCorputConst_def]; linarith
      calc ‖∫ t in c..d, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖
          ≤ vdCorputConst (m + 1) * μ_m ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := hvdc
        _ ≤ vdCorputConst k * (c_k⁻¹ * M) :=
            mul_le_mul hvdc_c hμ_pow (Real.rpow_nonneg hμ_m_pos.le _) (vdCorputConst_nonneg k)
        _ = vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) * M := by
            dsimp only [c_k]; rw [inv_inv]; ring

/-- **1D Phong--Stein polynomial cluster bound** (given a positive cluster witness $M$):
for any real polynomial $\Phi$ with $\deg(\Phi') = k \ge 1$ and root enumeration
$z : \mathrm{Fin}\,k \to \mathbb{C}$ of $\Phi'$, if every root $j$ admits a cluster $C \ni j$
satisfying $M^{|C|+1} |y_L| \prod_{l \notin C} |z_j - z_l| \ge 1$, then for all
$a, b \in \mathbb{R}$, $\|\int_a^b e^{i \Phi(t)}\,\mathrm{d}t\| \le C_k M$. -/
theorem norm_integral_exp_I_polynomial_le_cluster_of_bound
    {Φ : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (|Φ.derivative.leadingCoeff| * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖ ≤
      phongSteinClusterConst k * M := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, norm_neg]; exact this b a (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl | hab'
  · simp [mul_nonneg (phongSteinClusterConst_nonneg k) hM.le]
  let K : ℝ := (2 : ℝ) ^ (k + 2)
  let Pd2 : Finset ℝ :=
    if Φ.derivative.derivative = 0 then ∅ else realRootsIn a b Φ.derivative.derivative
  let PM : Finset ℝ := Finset.univ.biUnion fun l : Fin k ↦ realRootsIn a b (normDiffPoly (z l) M)
  let PK : Finset ℝ := (Finset.univ ×ˢ Finset.univ).biUnion fun p : Fin k × Fin (k + 1) ↦
    realRootsIn a b (normDiffPoly (z p.1) (2 * K ^ p.2.val * M))
  let Ppair : Finset ℝ := (Finset.univ ×ˢ Finset.univ).biUnion fun p : Fin k × Fin k ↦
    if pairDistPoly (z p.1) (z p.2) = 0 then ∅
    else realRootsIn a b (pairDistPoly (z p.1) (z p.2))
  let P : Finset ℝ := {a, b} ∪ Pd2 ∪ PM ∪ PK ∪ Ppair
  have ha_mem : a ∈ P := by simp [P]
  have hb_mem : b ∈ P := by simp [P]
  have hP_Icc : ∀ x ∈ P, x ∈ Set.Icc a b := by
    intro x hx; simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ((((rfl | rfl) | h) | h) | h) | h
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · dsimp only [Pd2] at h; split_ifs at h with h0
      · simp at h
      · exact ((mem_realRootsIn_iff h0).mp h).2
    · obtain ⟨_, _, hl⟩ := Finset.mem_biUnion.mp h
      exact ((mem_realRootsIn_iff (normDiffPoly_ne_zero _ _)).mp hl).2
    · obtain ⟨_, _, hp⟩ := Finset.mem_biUnion.mp h
      exact ((mem_realRootsIn_iff (normDiffPoly_ne_zero _ _)).mp hp).2
    · obtain ⟨_, _, hp⟩ := Finset.mem_biUnion.mp h
      split_ifs at hp with h0
      · simp at hp
      · exact ((mem_realRootsIn_iff h0).mp hp).2
  have hP_card_le : P.card ≤ 4 * k ^ 2 + 5 * k + 2 := by
    have h0 : ({a, b} : Finset ℝ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hd2 : Pd2.card ≤ k := by
      dsimp only [Pd2]; split_ifs
      · simp
      · exact card_realRootsIn_le.trans ((natDegree_derivative_le _).trans (by omega))
    have hPM : PM.card ≤ 2 * k := (Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun _ _ ↦ card_realRootsIn_le.trans (normDiffPoly_natDegree_le _ _)).trans
        (by simp [mul_comm]))
    have hPK : PK.card ≤ 2 * k ^ 2 + 2 * k := (Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun _ _ ↦ card_realRootsIn_le.trans (normDiffPoly_natDegree_le _ _)).trans
        (by simp; linarith))
    have hPpair : Ppair.card ≤ 2 * k ^ 2 := (Finset.card_biUnion_le).trans
      ((Finset.sum_le_sum fun _ _ ↦ by
        split_ifs
        · simp
        · exact card_realRootsIn_le.trans (pairDistPoly_natDegree_le _ _)).trans
        (by simp; linarith))
    calc P.card ≤ ({a, b} : Finset ℝ).card + Pd2.card + PM.card + PK.card + Ppair.card := by
          repeat first | apply le_trans (Finset.card_union_le _ _) | gcongr
      _ ≤ 4 * k ^ 2 + 5 * k + 2 := by linarith
  have hP_ge2 : 2 ≤ P.card := (Finset.card_pair hab'.ne).symm ▸ Finset.card_le_card
    (Finset.insert_subset_iff.mpr ⟨ha_mem, Finset.singleton_subset_iff.mpr hb_mem⟩)
  let n := P.card - 1; have hn_pos : 0 < P.card := by omega
  let e := P.orderEmbOfFin rfl
  let g : ℕ → ℝ := fun r ↦ if hr : r < P.card then e ⟨r, hr⟩ else b
  have hg0 : g 0 = a := by
    rw [show g 0 = e ⟨0, hn_pos⟩ from dite_eq_left hn_pos, Finset.orderEmbOfFin_zero rfl hn_pos]
    exact le_antisymm (Finset.min'_le P a ha_mem)
      (Finset.le_min' P ⟨a, ha_mem⟩ a fun x hx ↦ (hP_Icc x hx).1)
  have hgn : g n = b := by
    have hn_lt : n < P.card := by omega
    rw [show g n = e ⟨n, hn_lt⟩ from dite_eq_left hn_lt,
      show e ⟨n, hn_lt⟩ = e ⟨P.card - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ from rfl,
      Finset.orderEmbOfFin_last rfl hn_pos]
    exact le_antisymm (Finset.max'_le P ⟨b, hb_mem⟩ b fun x hx ↦ (hP_Icc x hx).2)
      (Finset.le_max' P b hb_mem)
  have hsplit : ∫ t in a..b, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)) =
      ∑ r ∈ Finset.range n,
        ∫ t in g r..g (r + 1), Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)) := by
    have hexp_int : ∀ j < n, IntervalIntegrable
        (fun t ↦ Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))) volume (g j) (g (j + 1)) :=
      fun _ _ ↦ (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Φ.continuous))).intervalIntegrable _ _
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hexp_int
    rw [hg0, hgn] at hsum; exact hsum.symm
  rw [hsplit]
  have hr_bound : ∀ r ∈ Finset.range n,
      ‖∫ t in g r..g (r + 1), Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖ ≤
        vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) * M := by
    intro r hr; have hr_lt : r < n := Finset.mem_range.mp hr
    have hr1_lt : r + 1 < P.card := by omega
    have hr_lt' : r < P.card := by omega
    have hgr_eq : g r = e ⟨r, hr_lt'⟩ := dite_eq_left hr_lt'
    have hgr1_eq : g (r + 1) = e ⟨r + 1, hr1_lt⟩ := dite_eq_left hr1_lt
    have hcd : g r < g (r + 1) := by rw [hgr_eq, hgr1_eq]; exact e.strictMono (Nat.lt_succ_self r)
    have hno_P : ∀ x ∈ Set.Ioo (g r) (g (r + 1)), x ∉ P := fun x hx hxP ↦ by
      obtain ⟨j, hj⟩ := show x ∈ Set.range e by simpa [e, Finset.range_orderEmbOfFin] using hxP
      rw [hgr_eq, hgr1_eq, ← hj] at hx
      have h1 : r < j.val := e.lt_iff_lt.mp hx.1
      have h2 : j.val < r + 1 := e.lt_iff_lt.mp hx.2; omega
    have hIoo_sub : Set.Ioo (g r) (g (r + 1)) ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self.trans
      (Set.Icc_subset_Icc
        (hP_Icc (g r) (by rw [hgr_eq]; exact Finset.orderEmbOfFin_mem _ _ _)).1
        (hP_Icc (g (r + 1)) (by rw [hgr1_eq]; exact Finset.orderEmbOfFin_mem _ _ _)).2)
    refine cluster_interval_bound hk hdeg hz hM hclust hcd ?_ ?_ ?_ ?_
    · intro x hx h0
      have hne0 : Φ.derivative.derivative ≠ 0 := fun hzd2 ↦ by
        have hd2_deg : Φ.derivative.natDegree ≤ 1 := by
          by_contra hgt; have hdeg2 := Polynomial.natDegree_derivative (p := Φ.derivative)
          rw [hzd2, natDegree_zero] at hdeg2; omega
        have hk1 : k = 1 := by omega
        subst hk1
        have hlc : Φ.derivative.leadingCoeff ≠ 0 := fun h0c ↦ by
          rw [leadingCoeff_eq_zero.mp h0c, natDegree_zero] at hdeg; omega
        have hdv : Φ.derivative.derivative = C (Φ.derivative.coeff 1) := by
          rw [eq_X_add_C_of_natDegree_le_one hd2_deg]; simp
        have hc1 : Φ.derivative.coeff 1 ≠ 0 := by simpa [leadingCoeff, hdeg] using hlc
        rw [hdv, eval_C] at h0; exact hc1 h0
      exact hno_P x hx (by simp [P, Pd2, hne0, mem_realRootsIn_iff hne0, h0, hIoo_sub hx])
    · intro l x hx h0
      refine hno_P x hx
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
        (mem_realRootsIn_iff (normDiffPoly_ne_zero _ _)).mpr ⟨h0, hIoo_sub hx⟩⟩
    · intro l i x hx h0
      refine hno_P x hx (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.mpr ⟨(l, i), Finset.mem_univ _,
        (mem_realRootsIn_iff (normDiffPoly_ne_zero _ _)).mpr ⟨h0, hIoo_sub hx⟩⟩
    · intro j l hp0 x hx h0
      refine hno_P x hx (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨(j, l), Finset.mem_univ _, by
        rw [ite_eq_right hp0]; exact (mem_realRootsIn_iff hp0).mpr ⟨h0, hIoo_sub hx⟩⟩
  calc ‖∑ r ∈ Finset.range n, ∫ t in g r..g (r + 1), Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖
      ≤ ∑ r ∈ Finset.range n,
          ‖∫ t in g r..g (r + 1), Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ (n : ℝ) * (vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) * M) :=
        (Finset.sum_le_sum hr_bound).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    _ ≤ (4 * (k : ℝ) ^ 2 + 5 * (k : ℝ) + 2) *
          (vdCorputConst k * (2 * (2 : ℝ) ^ k * (3 * K ^ k) ^ k) * M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le P.card 1).trans hP_card_le)
          (by have := vdCorputConst_nonneg k; positivity)
    _ = phongSteinClusterConst k * M := by rw [phongSteinClusterConst_def]; ring

/-- **1D Phong--Stein polynomial cluster bound**: for any real polynomial $\Phi$ with
$\deg(\Phi') = k \ge 1$ and root enumeration $z : \mathrm{Fin}\,k \to \mathbb{C}$ of $\Phi'$,
$\|\int_a^b e^{i \Phi(t)}\,\mathrm{d}t\| \le C_k R(y_L, z)$ for all $a, b \in \mathbb{R}$. -/
theorem norm_integral_exp_I_polynomial_le_cluster
    {Φ : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    (a b : ℝ) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖ ≤
      phongSteinClusterConst k *
        phongSteinClusterRadius (Φ.derivative.leadingCoeff : ℂ) z := by
  have hyL : (Φ.derivative.leadingCoeff : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; intro h0
    rw [leadingCoeff_eq_zero.mp h0, natDegree_zero] at hdeg; omega
  refine norm_integral_exp_I_polynomial_le_cluster_of_bound hk hdeg hz
    (phongSteinClusterRadius_pos hk hyL z) (fun j ↦ ?_) a b
  simpa using phongSteinClusterRadius_spec hk hyL z j

private lemma exists_right_improper_integral_exp_I_polynomial
    {P : ℝ[X]} (hdeg : 2 ≤ P.natDegree) :
    ∃ I : ℂ, Filter.Tendsto
      (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, Complex.exp (Complex.I * ((P.eval t : ℝ) : ℂ)))
      Filter.atTop (𝓝 I) := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((P.eval t : ℝ) : ℂ))
  have hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp P.continuous))).intervalIntegrable u v
  have hd1_deg : 0 < P.derivative.degree := by
    rw [← natDegree_pos_iff_degree_pos, Polynomial.natDegree_derivative (p := P)]; omega
  have hd1_ne : P.derivative ≠ 0 := fun h ↦ by simp [h] at hd1_deg
  have hd2_ne : P.derivative.derivative ≠ 0 := fun h ↦ by
    have hd1_nat := Polynomial.natDegree_derivative (p := P)
    have hdeg2 := Polynomial.natDegree_derivative (p := P.derivative)
    rw [h, natDegree_zero] at hdeg2; have hd1_eq : P.derivative.natDegree = 1 := by omega
    have hdv : P.derivative.derivative = C (P.derivative.coeff 1) := by
      rw [eq_X_add_C_of_natDegree_le_one hd1_eq.le]; simp
    have hlc : P.derivative.coeff 1 ≠ 0 := by
      simpa [leadingCoeff, hd1_eq] using leadingCoeff_ne_zero.mpr hd1_ne
    rw [hdv, C_eq_zero] at h; exact hlc h
  let R₀ : ℝ := 1 + ∑ x ∈ P.derivative.derivative.roots.toFinset, |x|
  have hR₀_d2 : ∀ t : ℝ, R₀ ≤ t → P.derivative.derivative.eval t ≠ 0 := fun t ht h0 ↦ by
    have hmem := Multiset.mem_toFinset.mpr ((mem_roots hd2_ne).mpr h0)
    have hle := Finset.single_le_sum (f := fun x : ℝ ↦ |x|) (fun _ _ ↦ abs_nonneg _) hmem
    linarith [le_abs_self t]
  have htend := P.derivative.tendsto_abv_atTop abs hd1_deg Filter.tendsto_abs_atTop_atTop
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.atTop_neBot.map _, fun ε hε ↦ ?_⟩)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (4 / ε + 1))
  let R := max R₀ M₁
  refine ⟨Metric.ball (∫ t in (0 : ℝ)..R, f t) (ε / 2), ?_,
    fun x hx y hy ↦
      (dist_triangle_right x y _).trans_lt ((add_lt_add hx hy).trans_eq (add_halves ε))⟩
  refine Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨R, fun b hb ↦ ?_⟩)
  change dist (∫ t in (0 : ℝ)..b, f t) (∫ t in (0 : ℝ)..R, f t) < ε / 2
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hf_int 0 b) (hf_int 0 R)]
  rcases hb.eq_or_lt with rfl | hRb
  · rw [intervalIntegral.integral_same, norm_zero]; positivity
  · have hmono : MonotoneOn (fun t ↦ P.derivative.eval t) (Set.Icc R b) ∨
        AntitoneOn (fun t ↦ P.derivative.eval t) (Set.Icc R b) := by
      simpa [show deriv (fun u : ℝ ↦ P.eval u) = fun u ↦ P.derivative.eval u from
        funext fun u ↦ (P.hasDerivAt u).deriv] using mono_or_anti_of_deriv_ne_zero P hRb
        fun t ht ↦ hR₀_d2 t ((le_max_left R₀ M₁).trans ht.1.le)
    have hne_d1 : ∀ t ∈ Set.Icc R b, P.derivative.eval t ≠ 0 := fun t ht h0 ↦ by
      have := hM₁ t ((le_max_right R₀ M₁).trans ht.1)
      rw [h0, abs_zero] at this; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    have hvdc := norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hRb.le
      (fun x _ ↦ P.hasDerivAt x) P.derivative.continuous.continuousOn hmono hne_d1
    have hinv_of : ∀ x, R ≤ x → |P.derivative.eval x|⁻¹ < ε / 4 := fun x hx ↦ by
      have hbig := hM₁ x ((le_max_right R₀ M₁).trans hx)
      have hpos : 0 < |P.derivative.eval x| := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
      rw [inv_lt_iff_one_lt_mul₀' hpos]
      have : (4 / ε) * (ε / 4) = 1 := by field_simp [hε.ne']
      nlinarith
    have hinv := max_lt (hinv_of R le_rfl) (hinv_of b hRb.le); linarith

/-- **Existence and cluster bound for the improper oscillatory integral**: for any real polynomial
$\Phi$ with $\deg(\Phi') = k \ge 1$ and root enumeration $z : \mathrm{Fin}\,k \to \mathbb{C}$ of
$\Phi'$, the limit $I = \lim_{a \to -\infty,\, b \to +\infty} \int_a^b e^{i \Phi(t)}\,\mathrm{d}t$
exists and satisfies $\|I\| \le C_k R(y_L, z)$. -/
theorem exists_improper_integral_exp_I_polynomial
    {Φ : ℝ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z) :
    ∃ I : ℂ,
      Filter.Tendsto
        (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)))
        (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
      ‖I‖ ≤ phongSteinClusterConst k *
        phongSteinClusterRadius (Φ.derivative.leadingCoeff : ℂ) z := by
  have hΦ_deg : 2 ≤ Φ.natDegree := by have := Polynomial.natDegree_derivative (p := Φ); omega
  obtain ⟨Ip, hIp⟩ := exists_right_improper_integral_exp_I_polynomial hΦ_deg
  have hneg_deg : 2 ≤ (Φ.comp (-X)).natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]; exact hΦ_deg
  obtain ⟨Im, hIm⟩ := exists_right_improper_integral_exp_I_polynomial hneg_deg
  have hleft : Filter.Tendsto
      (fun a : ℝ ↦ ∫ t in a..0, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)))
      Filter.atBot (𝓝 Im) :=
    (hIm.comp Filter.tendsto_neg_atBot_atTop).congr fun a ↦ by
      simpa [eval_comp] using (intervalIntegral.integral_comp_neg
        (f := fun t ↦ Complex.exp (Complex.I * ((Φ.eval (-t) : ℝ) : ℂ)))
        (a := a) (b := 0)).symm
  have hf_int : ∀ u v : ℝ, IntervalIntegrable
      (fun t ↦ Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))) volume u v := fun u v ↦
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp Φ.continuous))).intervalIntegrable u v
  have hlim : Filter.Tendsto
      (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ)))
      (Filter.atBot ×ˢ Filter.atTop) (𝓝 (Im + Ip)) :=
    ((hleft.comp Filter.tendsto_fst).add (hIp.comp Filter.tendsto_snd)).congr fun p ↦
      intervalIntegral.integral_add_adjacent_intervals (hf_int p.1 0) (hf_int 0 p.2)
  exact ⟨Im + Ip, hlim, le_of_tendsto hlim.norm (Filter.Eventually.of_forall fun p ↦
    norm_integral_exp_I_polynomial_le_cluster hk hdeg hz p.1 p.2)⟩

end PolynomialCluster

/-! ### Intended-domain positive and scaling witnesses -/

section Witnesses

/-- **Cubic-phase intended-domain witness**: for $\Phi(t) = t^3 - 3t$, $\Phi'(t) = 3(t-1)(t+1)$
has root enumeration $z = (1, -1)$, strictly positive cluster radius bounded above by $6^{-1/2}$,
and bounded oscillatory integrals on every interval $[a, b]$. -/
theorem norm_integral_exp_I_cubic_cluster_le :
    let Φ : ℝ[X] := X ^ 3 - C 3 * X
    let z : Fin 2 → ℂ := ![1, -1]
    Polynomial.IsRootEnumeration Φ.derivative z ∧
    0 < phongSteinClusterRadius (Φ.derivative.leadingCoeff : ℂ) z ∧
    phongSteinClusterRadius (Φ.derivative.leadingCoeff : ℂ) z ≤ (6 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
    (∀ a b : ℝ, ‖∫ t in a..b, Complex.exp (Complex.I * ((Φ.eval t : ℝ) : ℂ))‖ ≤
      phongSteinClusterConst 2 * phongSteinClusterRadius (Φ.derivative.leadingCoeff : ℂ) z) := by
  intro Φ z
  have hd_eq : Φ.derivative = C 3 * X ^ 2 - C 3 := by
    simp [Φ, derivative_sub, derivative_pow, derivative_mul, derivative_X, derivative_C]
  have hdeg : Φ.derivative.natDegree = 2 := by rw [hd_eq]; compute_degree!
  have hlead : Φ.derivative.leadingCoeff = 3 := by rw [leadingCoeff, hdeg, hd_eq]; simp
  have hz : Polynomial.IsRootEnumeration Φ.derivative z := by
    rw [Polynomial.isRootEnumeration_iff]
    have hmap : Φ.derivative.map (algebraMap ℝ ℂ) = C 3 * ((X - C 1) * (X - C (-1))) := by
      rw [hd_eq]; simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X]; norm_num; ring
    rw [hmap, Polynomial.roots_C_mul _ (by norm_num),
      Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp [z, Fin.univ_succ]
  have hyL : (Φ.derivative.leadingCoeff : ℂ) ≠ 0 := by rw [hlead]; norm_num
  have hpos := phongSteinClusterRadius_pos (by norm_num : 0 < 2) hyL z
  have hle :
      phongSteinClusterRadius (Φ.derivative.leadingCoeff : ℂ) z ≤ (6 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine phongSteinClusterRadius_le_of_bound (by norm_num) _ z
      (Real.rpow_pos_of_pos (by norm_num) _) fun j ↦ ⟨{j}, Finset.mem_singleton_self j, ?_⟩
    rw [Finset.card_singleton, hlead]
    have hprod : ∏ l ∈ Finset.univ \ {j}, ‖z j - z l‖ = 2 := by
      rw [show Finset.univ \ ({j} : Finset (Fin 2)) = {1 - j} from by fin_cases j <;> decide,
        Finset.prod_singleton]
      fin_cases j <;> simp only [z, Fin.isValue] <;> norm_num
    rw [hprod, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  exact ⟨hz, hpos, hle, norm_integral_exp_I_polynomial_le_cluster (by norm_num) hdeg hz⟩

/-- **Quadratic-phase scaling witness**: for any $c > 0$ and phase $f(t) = c t^2$ on
$[0, (2c)^{-1/2}]$, the second-order Van der Corput bound gives the upper estimate
$6 (2c)^{-1/2}$ while direct evaluation of the cosine real part gives the matching lower bound
$\frac{1}{2} (2c)^{-1/2}$, witnessing the exact $\mu^{-1/2}$ scaling. -/
theorem norm_integral_exp_I_sq_scaling_witness {c : ℝ} (hc : 0 < c) :
    let L : ℝ := (2 * c) ^ (-(1 / 2 : ℝ))
    (1 / 2 : ℝ) * L ≤ ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * ((c * t ^ 2 : ℝ) : ℂ))‖ ∧
    ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * ((c * t ^ 2 : ℝ) : ℂ))‖ ≤
      vdCorputConst 2 * (2 * c) ^ (-(1 : ℝ) / (2 : ℕ)) := by
  intro L; have hL_pos : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  have hL_sq : L ^ 2 = (2 * c)⁻¹ := by
    dsimp only [L]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one]
  have hre : (∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * ((c * t ^ 2 : ℝ) : ℂ))).re =
      ∫ t in (0 : ℝ)..L, Real.cos (c * t ^ 2) := by
    have hc_int : IntervalIntegrable
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((c * t ^ 2 : ℝ) : ℂ))) volume 0 L :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_pow 2))))).intervalIntegrable 0 L
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hc_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.reCLM_apply, mul_comm, Complex.exp_ofReal_mul_I_re]
  have hlow : (1 / 2 : ℝ) * L ≤
      ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * ((c * t ^ 2 : ℝ) : ℂ))‖ := by
    refine le_trans ?_ (Complex.re_le_norm _); rw [hre]
    have hcos_ge : ∀ t ∈ Set.Icc (0 : ℝ) L, (1 / 2 : ℝ) ≤ Real.cos (c * t ^ 2) := fun t ht ↦ by
      have hct : c * t ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1 ht.2 2) hc.le).trans_eq (by rw [hL_sq]; field_simp [hc.ne'])
      have hsq : (c * t ^ 2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc.le (sq_nonneg t)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := c * t ^ 2)]
    have hcont : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t ^ 2)) volume 0 L :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 L
    simpa [mul_comm] using
      intervalIntegral.integral_mono_on hL_pos.le intervalIntegrable_const hcont hcos_ge
  have hf_fun : (fun t : ℝ ↦ c * t ^ 2) = fun t : ℝ ↦ (C c * X ^ 2).eval t :=
    funext fun t ↦ by simp
  have hd2_eq : Polynomial.derivative^[2] (C c * X ^ 2) = C (2 * c) := by
    simp [Function.iterate_succ_apply', derivative_mul, derivative_pow, derivative_X, derivative_C]
    ring
  have hup := norm_integral_exp_I_le_of_deriv_succ_ge (f := fun t : ℝ ↦ c * t ^ 2)
    (m := 2) (μ := 2 * c) (a := 0) (b := L) (by norm_num) hL_pos.le (by positivity)
    (fun j _ x _ ↦ by simp_rw [hf_fun]; exact hasDerivAt_iteratedDeriv_poly (C c * X ^ 2) j x)
    (by
      simp_rw [hf_fun]
      have hfun : iteratedDeriv 2 (fun x : ℝ ↦ (C c * X ^ 2).eval x) =
          fun x ↦ (Polynomial.derivative^[2] (C c * X ^ 2)).eval x :=
        funext (iteratedDeriv_poly (C c * X ^ 2) 2)
      rw [hfun]; exact (Polynomial.derivative^[2] (C c * X ^ 2)).continuous.continuousOn)
    (fun h ↦ by omega)
    (fun x _ ↦ by
      simp_rw [hf_fun]; rw [iteratedDeriv_poly, hd2_eq, eval_C, abs_of_pos (by positivity)])
  exact ⟨hlow, hup⟩

end Witnesses

end MeasureTheory
