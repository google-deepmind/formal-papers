module

public import PaperLib.Analysis.ODE.WeightedRadialRobin.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Frobenius–Volterra–Dyson Construction of Regular Weighted Radial Solutions

This module constructs the canonical regular factor `ODE.weightedRadialShootFactor`
$y_\lambda \in C^1(\mathbb{R}) \cap C^2((0, R])$ satisfying $y_\lambda(0) = 1$ and the regular
Frobenius-transformed ODE
$$y''(r) + \left(\frac{m + 2\ell - 1}{r} + h'(r)\right) y'(r)
  + \left(\frac{\ell h'(r)}{r} + \lambda\right) y(r) = 0$$
for integer dimension $m \ge 1$, radius $R > 0$, spherical harmonic degree $\ell \in \mathbb{N}$,
spectral parameter $\lambda \in \mathbb{R}$, and weight $h \in C^1([0, R])$. Integrating twice
from $0$ produces an affine Banach contraction on $C([0, \delta])$, which extends globally via
`TauCeti.linearPropagator` with continuous joint dependence on $(\lambda, r)$.

## Main declarations

* `ODE.weightedRadialShootFactor`, `ODE.weightedRadialShootFactor_zero`,
  `ODE.deriv_weightedRadialShootFactor_zero`: canonical regular factor $y_\lambda : \mathbb{R}
  \to \mathbb{R}$ with $y_\lambda(0) = 1$ and $y_\lambda'(0) = -\ell h'(0) / (m + 2\ell - 1)$.
* `ODE.hasDerivAt_weightedRadialShootFactor`, `ODE.hasDerivAt_deriv_weightedRadialShootFactor`,
  `ODE.contDiff_one_weightedRadialShootFactor`, `ODE.contDiffOn_one_weightedRadialShootFactor`,
  `ODE.contDiffOn_two_weightedRadialShootFactor`: first-order and second-order regularity and
  exact differential equation for $y_\lambda$.
* `ODE.continuous_weightedRadialShootFactor_uncurry`,
  `ODE.continuous_deriv_weightedRadialShootFactor_uncurry`: joint continuity of $y_\lambda(r)$ and
  $y_\lambda'(r)$ in $(\lambda, r) \in \mathbb{R} \times \mathbb{R}$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ContDiff Interval NNReal

namespace ODE

/-! ### Local Frobenius–Volterra Contraction and Dyson Global Extension -/

section VolterraDyson

private lemma continuousOn_derivWithin_Icc {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    ContinuousOn (derivWithin h (Icc 0 R)) (Icc 0 R) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hR)).1 hh |>.2

private noncomputable def radialKernel (m ℓ : ℕ) (h : ℝ → ℝ) (lam R : ℝ) (y : ℝ → ℝ)
    (s : ℝ) : ℝ :=
  ((ℓ : ℝ) * s ^ (m + 2 * ℓ - 2) * Real.exp (h s) * derivWithin h (Icc 0 R) s +
    lam * s ^ (m + 2 * ℓ - 1) * Real.exp (h s)) * y s

private noncomputable def radialSlope (m ℓ : ℕ) (h : ℝ → ℝ) (lam R : ℝ) (y : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  if t ≤ 0 then -((ℓ : ℝ) * derivWithin h (Icc 0 R) 0 * y 0 / ((m : ℝ) + 2 * (ℓ : ℝ) - 1))
  else -(Real.exp (-h t) / t ^ (m + 2 * ℓ - 1)) * ∫ s in (0 : ℝ)..t, radialKernel m ℓ h lam R y s

private noncomputable def extendIcc {δ : ℝ} (hδ : 0 ≤ δ) (y : Icc (0 : ℝ) δ →ᵇ ℝ) (r : ℝ) : ℝ :=
  y (Set.projIcc 0 δ hδ r)

private lemma continuous_extendIcc {δ : ℝ} (hδ : 0 ≤ δ) (y : Icc (0 : ℝ) δ →ᵇ ℝ) :
    Continuous (extendIcc hδ y) := y.continuous.comp continuous_projIcc

private lemma extendIcc_of_mem {δ : ℝ} (hδ : 0 ≤ δ) (y : Icc (0 : ℝ) δ →ᵇ ℝ) {r : ℝ}
    (hr : r ∈ Icc 0 δ) : extendIcc hδ y r = y ⟨r, hr⟩ := by
  simp [extendIcc, Set.projIcc_of_mem hδ hr]

private lemma abs_extendIcc_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (y₁ y₂ : Icc (0 : ℝ) δ →ᵇ ℝ) (r : ℝ) :
    |extendIcc hδ y₁ r - extendIcc hδ y₂ r| ≤ ‖y₁ - y₂‖ := by
  simpa [extendIcc, Real.norm_eq_abs] using (y₁ - y₂).norm_coe_le_norm (Set.projIcc 0 δ hδ r)

private lemma continuousOn_radialKernel {m ℓ : ℕ} {h y : ℝ → ℝ} {δ R lam : ℝ}
    (hR : 0 < R) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hy : ContinuousOn y (Icc 0 δ)) :
    ContinuousOn (radialKernel m ℓ h lam R y) (Icc 0 δ) := by
  have hsub : Icc 0 δ ⊆ Icc 0 R := Icc_subset_Icc_right hδ
  have h1 : ContinuousOn (fun s ↦ Real.exp (h s)) (Icc 0 δ) :=
    Real.continuous_exp.comp_continuousOn (hh.continuousOn.mono hsub)
  have hdh : ContinuousOn (derivWithin h (Icc 0 R)) (Icc 0 δ) :=
    (continuousOn_derivWithin_Icc hR hh).mono hsub
  exact (((((continuousOn_const.mul (continuous_pow (m + 2 * ℓ - 2)).continuousOn).mul h1).mul
    hdh).add ((continuousOn_const.mul (continuous_pow (m + 2 * ℓ - 1)).continuousOn).mul h1)).mul
    hy)

private lemma radialSlope_zero {m ℓ : ℕ} {h y : ℝ → ℝ} {lam R : ℝ} :
    radialSlope m ℓ h lam R y 0 =
      -((ℓ : ℝ) * derivWithin h (Icc 0 R) 0 * y 0 / ((m : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
  simp [radialSlope]

private lemma radialSlope_of_pos {m ℓ : ℕ} {h y : ℝ → ℝ} {lam R t : ℝ} (ht : 0 < t) :
    radialSlope m ℓ h lam R y t = -(Real.exp (-h t) / t ^ (m + 2 * ℓ - 1)) *
      ∫ s in (0 : ℝ)..t, radialKernel m ℓ h lam R y s := by
  simp [radialSlope, not_le.2 ht]

private lemma radialSlope_congr {m ℓ : ℕ} {h y₁ y₂ : ℝ → ℝ} {lam R t : ℝ}
    (ht : 0 ≤ t) (hy : EqOn y₁ y₂ (Icc 0 t)) :
    radialSlope m ℓ h lam R y₁ t = radialSlope m ℓ h lam R y₂ t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [radialSlope, hy ⟨le_rfl, le_rfl⟩]
  · rw [radialSlope_of_pos ht0, radialSlope_of_pos ht0]
    refine congrArg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le ht0.le] at hs; simp only [radialKernel, hy hs]

private lemma tendsto_inv_pow_mul_integral_pow_mul {g : ℝ → ℝ} {δ : ℝ} (k : ℕ)
    (hδ : 0 < δ) (hg : ContinuousOn g (Icc 0 δ)) :
    Tendsto (fun t ↦ (t ^ (k + 1))⁻¹ * ∫ s in (0 : ℝ)..t, s ^ k * g s)
      (𝓝[Ioc 0 δ] 0) (𝓝 (g 0 / (k + 1 : ℕ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hg0 := ((hg 0 ⟨le_rfl, hδ.le⟩).mono Ioc_subset_Icc_self).eventually
    (Metric.ball_mem_nhds (g 0) (half_pos hε))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hg0)
  have hball : ∀ᶠ t in 𝓝[Ioc 0 δ] 0, t < r₀ :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.eventually (gt_mem_nhds hr₀_pos)
  filter_upwards [self_mem_nhdsWithin, hball] with t ht ht_r0
  have ht0 : 0 < t := ht.1
  have htk : t ^ (k + 1) ≠ 0 := (pow_pos ht0 _).ne'
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ k * (g s - g 0)) volume 0 t :=
    ((continuous_pow k).continuousOn.mul
      ((hg.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const)).intervalIntegrable_of_Icc
      ht0.le
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ k * g 0) volume 0 t :=
    ((continuous_pow k).continuousOn.mul continuousOn_const).intervalIntegrable_of_Icc ht0.le
  have hsplit : ∫ s in (0 : ℝ)..t, s ^ k * g s =
      (∫ s in (0 : ℝ)..t, s ^ k * (g s - g 0)) + g 0 * (t ^ (k + 1) / (k + 1 : ℕ)) := by
    have h2 : ∫ s in (0 : ℝ)..t, s ^ k * g 0 = g 0 * (t ^ (k + 1) / (k + 1 : ℕ)) := by
      rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero k),
        sub_zero, ← Nat.cast_succ]; ring
    rw [← h2, ← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s ↦ s ^ k * (g s - g 0)) (g := fun s ↦ s ^ k * (ε / 2)) ht0.le
    (Eventually.of_forall fun s hs ↦ by
      have hs_dist : dist s 0 < r₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt ht_r0
      have hgs := hr₀ hs_dist ⟨hs.1, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs.1.le _)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hgs.le) (pow_nonneg hs.1.le _))
    ((by fun_prop : Continuous fun s : ℝ ↦ s ^ k * (ε / 2)).intervalIntegrable 0 t)
  have hint_eps :
      ∫ s in (0 : ℝ)..t, s ^ k * (ε / 2) = (ε / 2) * (t ^ (k + 1) / (k + 1 : ℕ)) := by
    rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, ← Nat.cast_succ]; ring
  rw [Real.norm_eq_abs, hint_eps] at hnorm
  rw [Real.dist_eq, hsplit, mul_add,
    show (t ^ (k + 1))⁻¹ * (g 0 * (t ^ (k + 1) / ↑(k + 1))) = g 0 / ↑(k + 1) by field_simp [htk],
    add_sub_cancel_right, abs_mul, abs_inv, abs_of_pos (pow_pos ht0 _)]
  calc (t ^ (k + 1))⁻¹ * |∫ s in (0 : ℝ)..t, s ^ k * (g s - g 0)|
      ≤ (t ^ (k + 1))⁻¹ * ((ε / 2) * (t ^ (k + 1) / ↑(k + 1))) := by gcongr
    _ = (ε / 2) / ↑(k + 1) := by field_simp [htk]
    _ ≤ ε / 2 := div_le_self (half_pos hε).le (by exact_mod_cast Nat.succ_pos k)
    _ < ε := half_lt_self hε

private lemma continuousOn_radialSlope {m ℓ : ℕ} (hm : 1 ≤ m) {h y : ℝ → ℝ} {δ R lam : ℝ}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hy : ContinuousOn y (Icc 0 δ)) :
    ContinuousOn (radialSlope m ℓ h lam R y) (Icc 0 δ) := by
  have hk_cont := continuousOn_radialKernel (m := m) (ℓ := ℓ) (lam := lam) hR hδ hh hy
  have hprim :
      ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, radialKernel m ℓ h lam R y s) (Icc 0 δ) := by
    have hi := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hδ_pos.le]; exact hk_cont.integrableOn_Icc)
    simpa [uIcc_of_le hδ_pos.le] using hi
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [ContinuousWithinAt, radialSlope_zero]
    have hIcc : Icc (0 : ℝ) δ = insert 0 (Ioc 0 δ) := by
      ext x; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, h2⟩),
        fun h ↦ h.elim (fun he ↦ ⟨he.ge, he ▸ hδ_pos.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    rw [hIcc, nhdsWithin_insert, tendsto_sup]
    refine ⟨tendsto_pure_left.2 fun _ hs ↦ by simpa [radialSlope_zero] using mem_of_mem_nhds hs, ?_⟩
    have hexp_lim : Tendsto (fun s ↦ -Real.exp (-h s)) (𝓝[Ioc 0 δ] 0) (𝓝 (-Real.exp (-h 0))) :=
      ((Real.continuous_exp.comp_continuousOn
        (hh.continuousOn.mono (Icc_subset_Icc_right hδ)).neg).neg 0 ht).mono_left
        (nhdsWithin_mono _ Ioc_subset_Icc_self)
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · let g : ℝ → ℝ := fun s ↦ lam * Real.exp (h s) * y s
      have hg : ContinuousOn g (Icc 0 δ) :=
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (hh.continuousOn.mono (Icc_subset_Icc_right hδ)))).mul hy)
      have hlim_k := tendsto_inv_pow_mul_integral_pow_mul (m - 1) hδ_pos hg
      have hprod : Tendsto (radialSlope m 0 h lam R y) (𝓝[Ioc 0 δ] 0)
          (𝓝 (-Real.exp (-h 0) * (0 * (g 0 / (m - 1 + 1 : ℕ))))) := by
        refine (hexp_lim.mul
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hlim_k)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [radialSlope_of_pos hs.1, mul_zero, add_zero]
        have hker_s : ∫ u in (0 : ℝ)..s, radialKernel m 0 h lam R y u =
            ∫ u in (0 : ℝ)..s, u ^ (m - 1) * g u :=
          intervalIntegral.integral_congr fun u _ ↦ by dsimp only [radialKernel, g]; simp; ring
        rw [hker_s, pow_succ, id_eq]
        have hs0 : s ≠ 0 := hs.1.ne'
        have hsp : s ^ (m - 1) ≠ 0 := (pow_pos hs.1 _).ne'
        field_simp [hs0, hsp]
      simpa only [neg_mul, mul_zero, zero_mul, neg_zero, CharP.cast_eq_zero, zero_div] using hprod
    · let k : ℕ := m + 2 * ℓ - 2
      have hk_eq : m + 2 * ℓ - 1 = k + 1 := by omega
      let g : ℝ → ℝ := fun s ↦
        Real.exp (h s) * ((ℓ : ℝ) * derivWithin h (Icc 0 R) s + lam * s) * y s
      have hg : ContinuousOn g (Icc 0 δ) :=
        ((Real.continuous_exp.comp_continuousOn
          (hh.continuousOn.mono (Icc_subset_Icc_right hδ))).mul
          ((continuousOn_const.mul ((continuousOn_derivWithin_Icc hR hh).mono
            (Icc_subset_Icc_right hδ))).add (continuousOn_const.mul continuousOn_id))).mul hy
      have hlim_k := tendsto_inv_pow_mul_integral_pow_mul k hδ_pos hg
      have heq_val : -Real.exp (-h 0) * (g 0 / (k + 1 : ℕ)) =
          -((ℓ : ℝ) * derivWithin h (Icc 0 R) 0 * y 0 / ((m : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
        have hk_cast : ((k + 1 : ℕ) : ℝ) = (m : ℝ) + 2 * (ℓ : ℝ) - 1 := by
          rw [← hk_eq, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
        dsimp only [g]; rw [mul_zero, add_zero, hk_cast]
        have hexp0 : Real.exp (-h 0) * Real.exp (h 0) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc -Real.exp (-h 0) * (Real.exp (h 0) * ((ℓ : ℝ) * derivWithin h (Icc 0 R) 0) * y 0 /
              ((m : ℝ) + 2 * (ℓ : ℝ) - 1))
            = -(Real.exp (-h 0) * Real.exp (h 0)) *
                ((ℓ : ℝ) * derivWithin h (Icc 0 R) 0 * y 0 / ((m : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
              ring
          _ = -((ℓ : ℝ) * derivWithin h (Icc 0 R) 0 * y 0 / ((m : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
              rw [hexp0, neg_one_mul]
      rw [← heq_val]
      refine (hexp_lim.mul hlim_k).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [radialSlope_of_pos hs.1, hk_eq]
      have hker_s : ∫ u in (0 : ℝ)..s, radialKernel m ℓ h lam R y u =
          ∫ u in (0 : ℝ)..s, u ^ k * g u :=
        intervalIntegral.integral_congr fun u _ ↦ by
          dsimp only [radialKernel, g, k]
          have hpow : u ^ (m + 2 * ℓ - 1) = u ^ (m + 2 * ℓ - 2) * u := by
            rw [hk_eq, pow_succ]
          rw [hpow]; ring
      rw [hker_s, div_eq_mul_inv]; ring
  · have hcoeff : ContinuousOn (fun s ↦ -(Real.exp (-h s) / s ^ (m + 2 * ℓ - 1))) (Ioc 0 δ) :=
      ((Real.continuous_exp.comp_continuousOn
        (hh.continuousOn.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hδ))).neg).div
        (continuous_pow (m + 2 * ℓ - 1)).continuousOn fun s hs ↦ (pow_pos hs.1 _).ne').neg
    have hc_ioc := hcoeff.mul (hprim.mono Ioc_subset_Icc_self)
    have hmem : Ioc 0 δ ∈ 𝓝[Icc 0 δ] t :=
      mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, ht0, fun _ hx ↦ ⟨hx.1, hx.2.2⟩⟩
    refine ((hc_ioc t ⟨ht0, ht.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
      (radialSlope_of_pos ht0)
    filter_upwards [hmem] with s hs; exact radialSlope_of_pos hs.1

private lemma radialSlope_sub {m ℓ : ℕ} {h y₁ y₂ : ℝ → ℝ} {lam R t : ℝ} (ht : 0 ≤ t)
    (h1 : ContinuousOn y₁ (Icc 0 t)) (h2 : ContinuousOn y₂ (Icc 0 t))
    (hR : 0 < t → t ≤ R) (hh : 0 < t → ContDiffOn ℝ 1 h (Icc 0 R)) :
    radialSlope m ℓ h lam R y₁ t - radialSlope m ℓ h lam R y₂ t =
      radialSlope m ℓ h lam R (fun s ↦ y₁ s - y₂ s) t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp only [radialSlope_zero]; ring
  · rw [radialSlope_of_pos ht0, radialSlope_of_pos ht0, radialSlope_of_pos ht0]
    have hi1 := (continuousOn_radialKernel (m := m) (ℓ := ℓ) (lam := lam)
      (ht0.trans_le (hR ht0)) (hR ht0) (hh ht0) h1).intervalIntegrable_of_Icc (μ := volume) ht0.le
    have hi2 := (continuousOn_radialKernel (m := m) (ℓ := ℓ) (lam := lam)
      (ht0.trans_le (hR ht0)) (hR ht0) (hh ht0) h2).intervalIntegrable_of_Icc (μ := volume) ht0.le
    rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ by dsimp only [radialKernel]; ring)

private lemma exists_radialBounds {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    ∃ Ep Em D : ℝ, 0 < Ep ∧ 0 < Em ∧ 0 ≤ D ∧ 1 ≤ Ep * Em ∧
      ∀ s ∈ Icc 0 R, Real.exp (h s) ≤ Ep ∧ Real.exp (-h s) ≤ Em ∧
        |derivWithin h (Icc 0 R) s| ≤ D := by
  obtain ⟨s₁, _, hs₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hR.le⟩
    (Real.continuous_exp.comp_continuousOn hh.continuousOn)
  obtain ⟨s₂, _, hs₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hR.le⟩
    (Real.continuous_exp.comp_continuousOn hh.continuousOn.neg)
  obtain ⟨s₃, _, hs₃⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hR.le⟩
    (continuous_abs.comp_continuousOn (continuousOn_derivWithin_Icc hR hh))
  refine ⟨Real.exp (h s₁), Real.exp (-h s₂), |derivWithin h (Icc 0 R) s₃|,
    Real.exp_pos _, Real.exp_pos _, abs_nonneg _, ?_, fun s hs ↦ ⟨hs₁ hs, hs₂ hs, hs₃ hs⟩⟩
  calc (1 : ℝ) = Real.exp (h 0) * Real.exp (-h 0) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp (h s₁) * Real.exp (-h s₂) :=
        mul_le_mul (hs₁ ⟨le_rfl, hR.le⟩) (hs₂ ⟨le_rfl, hR.le⟩)
          (Real.exp_pos _).le (Real.exp_pos _).le

private lemma radialSlope_abs_le {m ℓ : ℕ} (hm : 1 ≤ m) {h y : ℝ → ℝ} {δ R lam Ep Em D M : ℝ}
    (hR : 0 < R) (hδ : δ ≤ R) (hEp : 0 < Ep) (hEm : 0 < Em) (hD : 0 ≤ D) (hE : 1 ≤ Ep * Em)
    (hM : 0 ≤ M) (hb : ∀ s ∈ Icc 0 R, Real.exp (h s) ≤ Ep ∧ Real.exp (-h s) ≤ Em ∧
      (ℓ ≠ 0 → |derivWithin h (Icc 0 R) s| ≤ D))
    (hy : ∀ s ∈ Icc 0 δ, |y s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    |radialSlope m ℓ h lam R y t| ≤ Em * Ep * (D + |lam| * R) * M := by
  have h1 : 1 ≤ Em * Ep := by linarith
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [radialSlope_zero, abs_neg, abs_div, abs_mul, abs_mul]
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp only [CharP.cast_eq_zero, abs_zero, zero_mul, zero_div]; positivity
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ
      have hden : (0 : ℝ) < (m : ℝ) + 2 * (ℓ : ℝ) - 1 := by linarith
      have hℓ_le : |(ℓ : ℝ)| / |(m : ℝ) + 2 * (ℓ : ℝ) - 1| ≤ 1 := by
        rw [abs_of_nonneg (Nat.cast_nonneg ℓ), abs_of_pos hden, div_le_one hden]; linarith
      calc (|(ℓ : ℝ)| * |derivWithin h (Icc 0 R) 0| * |y 0|) / |(m : ℝ) + 2 * (ℓ : ℝ) - 1|
          = (|(ℓ : ℝ)| / |(m : ℝ) + 2 * (ℓ : ℝ) - 1|) * (|derivWithin h (Icc 0 R) 0| * |y 0|) := by
            ring
        _ ≤ 1 * ((D + |lam| * R) * M) := by
            gcongr
            · exact (hb 0 ⟨le_rfl, hR.le⟩).2.2 hℓ |>.trans (le_add_of_nonneg_right (by positivity))
            · exact hy 0 ht
        _ ≤ (Em * Ep) * ((D + |lam| * R) * M) := by gcongr
        _ = Em * Ep * (D + |lam| * R) * M := by ring
  · rw [radialSlope_of_pos ht0, abs_mul, abs_neg, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht0 _)]
    let fA : ℝ → ℝ := fun s ↦ (ℓ : ℝ) * s ^ (m + 2 * ℓ - 2) * Ep * D * M
    let fB : ℝ → ℝ := fun s ↦ |lam| * s ^ (m + 2 * ℓ - 1) * Ep * M
    have hiA : IntervalIntegrable fA volume 0 t :=
      (by fun_prop : Continuous fA).intervalIntegrable _ _
    have hiB : IntervalIntegrable fB volume 0 t :=
      (by fun_prop : Continuous fB).intervalIntegrable _ _
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := radialKernel m ℓ h lam R y) (g := fun s ↦ fA s + fB s) ht0.le
      (Eventually.of_forall fun s hs ↦ by
        have hs0 : 0 ≤ s := hs.1.le
        obtain ⟨hb1, _, hb3⟩ := hb s ⟨hs0, hs.2.trans (ht.2.trans hδ)⟩
        rw [Real.norm_eq_abs, radialKernel, abs_mul]
        have h_fst : |(ℓ : ℝ) * s ^ (m + 2 * ℓ - 2) * Real.exp (h s) *
            derivWithin h (Icc 0 R) s| ≤ (ℓ : ℝ) * s ^ (m + 2 * ℓ - 2) * Ep * D := by
          rcases eq_or_ne ℓ 0 with rfl | hℓ
          · simp
          · simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ),
              abs_of_nonneg (pow_nonneg hs0 _), abs_of_pos (Real.exp_pos _)]
            have hd := hb3 hℓ; gcongr
        have h_snd : |lam * s ^ (m + 2 * ℓ - 1) * Real.exp (h s)| ≤
            |lam| * s ^ (m + 2 * ℓ - 1) * Ep := by
          simp only [abs_mul, abs_of_nonneg (pow_nonneg hs0 _), abs_of_pos (Real.exp_pos _)]
          gcongr
        calc |(ℓ : ℝ) * s ^ (m + 2 * ℓ - 2) * Real.exp (h s) * derivWithin h (Icc 0 R) s +
              lam * s ^ (m + 2 * ℓ - 1) * Real.exp (h s)| * |y s|
            ≤ ((ℓ : ℝ) * s ^ (m + 2 * ℓ - 2) * Ep * D + |lam| * s ^ (m + 2 * ℓ - 1) * Ep) * M :=
              mul_le_mul ((abs_add_le _ _).trans (add_le_add h_fst h_snd))
                (hy s ⟨hs0, hs.2.trans ht.2⟩) (abs_nonneg _) (by positivity)
          _ = fA s + fB s := by dsimp only [fA, fB]; ring) (hiA.add hiB)
    have hintA : ∫ s in (0 : ℝ)..t, fA s ≤ Ep * D * M * t ^ (m + 2 * ℓ - 1) := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · simp only [fA, CharP.cast_eq_zero, zero_mul, intervalIntegral.integral_zero]; positivity
      · have hpow1 : ∫ s in (0 : ℝ)..t, s ^ (m + 2 * ℓ - 2) =
            t ^ (m + 2 * ℓ - 1) / (m + 2 * ℓ - 1 : ℕ) := by
          rw [integral_pow, zero_pow (by omega), sub_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
            show m + 2 * ℓ - 2 + 1 = m + 2 * ℓ - 1 by omega]
        have hle1 : (ℓ : ℝ) / (m + 2 * ℓ - 1 : ℕ) ≤ 1 := (div_le_one (Nat.cast_pos.2 (by omega))).2
          (by exact_mod_cast show ℓ ≤ m + 2 * ℓ - 1 by omega)
        rw [show fA = fun s ↦ s ^ (m + 2 * ℓ - 2) * ((ℓ : ℝ) * Ep * D * M) by
            ext s; dsimp [fA]; ring, intervalIntegral.integral_mul_const, hpow1]
        calc t ^ (m + 2 * ℓ - 1) / (m + 2 * ℓ - 1 : ℕ) * ((ℓ : ℝ) * Ep * D * M)
            = ((ℓ : ℝ) / (m + 2 * ℓ - 1 : ℕ)) * (Ep * D * M * t ^ (m + 2 * ℓ - 1)) := by ring
          _ ≤ Ep * D * M * t ^ (m + 2 * ℓ - 1) := mul_le_of_le_one_left (by positivity) hle1
    have hintB : ∫ s in (0 : ℝ)..t, fB s ≤ Ep * |lam| * R * M * t ^ (m + 2 * ℓ - 1) := by
      have hpow2 : ∫ s in (0 : ℝ)..t, s ^ (m + 2 * ℓ - 1) =
          t ^ (m + 2 * ℓ) / (m + 2 * ℓ : ℕ) := by
        rw [integral_pow, zero_pow (by omega), sub_zero, ← Nat.cast_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega)]
      have hsucc : t ^ (m + 2 * ℓ) = t ^ (m + 2 * ℓ - 1) * t := by
        conv_lhs => rw [show m + 2 * ℓ = (m + 2 * ℓ - 1) + 1 by omega, pow_succ]
      have hdiv_le : t / (m + 2 * ℓ : ℕ) ≤ R :=
        (div_le_self ht0.le (by exact_mod_cast show 1 ≤ m + 2 * ℓ by omega)).trans (ht.2.trans hδ)
      rw [show fB = fun s ↦ s ^ (m + 2 * ℓ - 1) * (|lam| * Ep * M) by ext s; dsimp [fB]; ring,
        intervalIntegral.integral_mul_const, hpow2]
      calc t ^ (m + 2 * ℓ) / (m + 2 * ℓ : ℕ) * (|lam| * Ep * M)
          = (t / (m + 2 * ℓ : ℕ)) * (Ep * |lam| * M * t ^ (m + 2 * ℓ - 1)) := by rw [hsucc]; ring
        _ ≤ R * (Ep * |lam| * M * t ^ (m + 2 * ℓ - 1)) := by gcongr
        _ = Ep * |lam| * R * M * t ^ (m + 2 * ℓ - 1) := by ring
    have hint_bd : |∫ s in (0 : ℝ)..t, radialKernel m ℓ h lam R y s| ≤
        Ep * (D + |lam| * R) * M * t ^ (m + 2 * ℓ - 1) := by
      rw [intervalIntegral.integral_add hiA hiB] at hnorm
      rw [← Real.norm_eq_abs]; linarith
    have ht_pow_ne : t ^ (m + 2 * ℓ - 1) ≠ 0 := (pow_pos ht0 _).ne'
    calc Real.exp (-h t) / t ^ (m + 2 * ℓ - 1) *
          |∫ s in (0 : ℝ)..t, radialKernel m ℓ h lam R y s|
        ≤ Em / t ^ (m + 2 * ℓ - 1) * (Ep * (D + |lam| * R) * M * t ^ (m + 2 * ℓ - 1)) := by
          gcongr; exact (hb t ⟨ht0.le, ht.2.trans hδ⟩).2.1
      _ = Em * Ep * (D + |lam| * R) * M := by field_simp [ht_pow_ne]

private lemma radialSlope_sub_lam_abs_le {m ℓ : ℕ} (hm : 1 ≤ m) {h y : ℝ → ℝ}
    {δ R lam₁ lam₂ Ep Em D M : ℝ} (hR : 0 < R) (hδ : δ ≤ R) (hEp : 0 < Ep) (hEm : 0 < Em)
    (hE : 1 ≤ Ep * Em) (hM : 0 ≤ M)
    (hb : ∀ s ∈ Icc 0 R, Real.exp (h s) ≤ Ep ∧ Real.exp (-h s) ≤ Em ∧
      |derivWithin h (Icc 0 R) s| ≤ D)
    (hy_cont : ContinuousOn y (Icc 0 δ)) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hy : ∀ s ∈ Icc 0 δ, |y s| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    |radialSlope m ℓ h lam₁ R y t - radialSlope m ℓ h lam₂ R y t| ≤
      Em * Ep * R * M * |lam₁ - lam₂| := by
  have heq : radialSlope m ℓ h lam₁ R y t - radialSlope m ℓ h lam₂ R y t =
      radialSlope (m + 2 * ℓ) 0 h (lam₁ - lam₂) R y t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [radialSlope_zero]
    · rw [radialSlope_of_pos ht0, radialSlope_of_pos ht0, radialSlope_of_pos ht0,
        show m + 2 * ℓ + 2 * 0 = m + 2 * ℓ by omega]
      have hi (lam : ℝ) := ((continuousOn_radialKernel (m := m) (ℓ := ℓ) (lam := lam) hR hδ hh
        hy_cont).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht0.le
      rw [← mul_sub, ← intervalIntegral.integral_sub (hi lam₁) (hi lam₂)]
      refine congrArg _ (intervalIntegral.integral_congr fun s _ ↦ ?_)
      have hdeg : m + 2 * ℓ + 2 * 0 - 1 = m + 2 * ℓ - 1 := by omega
      simp only [radialKernel, hdeg, CharP.cast_eq_zero, zero_mul, zero_add]; ring
  rw [heq]
  have hle := radialSlope_abs_le (m := m + 2 * ℓ) (ℓ := 0) (lam := lam₁ - lam₂) (D := 0)
    (by omega) hR hδ hEp hEm le_rfl hE hM
    (fun s hs ↦ ⟨(hb s hs).1, (hb s hs).2.1, fun h0 ↦ (h0 rfl).elim⟩) hy ht
  simpa only [zero_add, show Em * Ep * (|lam₁ - lam₂| * R) * M = Em * Ep * R * M * |lam₁ - lam₂|
    by ring] using hle

private noncomputable def radialVolterraOp (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ}
    {lam R δ : ℝ} (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (y : Icc (0 : ℝ) δ →ᵇ ℝ) : Icc (0 : ℝ) δ →ᵇ ℝ :=
  let f : Icc (0 : ℝ) δ → ℝ := fun t ↦
    1 + ∫ s in (0 : ℝ)..t.val, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y) s
  have hcont : ContinuousOn (radialSlope m ℓ h lam R (extendIcc hδ_pos.le y)) (Icc 0 δ) :=
    continuousOn_radialSlope hm hR hδ_pos hδ hh (continuous_extendIcc hδ_pos.le y).continuousOn
  have hprim : ContinuousOn (fun t : ℝ ↦
      1 + ∫ s in (0 : ℝ)..t, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y) s) (Icc 0 δ) := by
    refine continuousOn_const.add ?_
    have hi := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hδ_pos.le]; exact hcont.integrableOn_Icc)
    rwa [uIcc_of_le hδ_pos.le] at hi
  BoundedContinuousFunction.mkOfCompact ⟨f, continuousOn_iff_continuous_domRestrict.1 hprim⟩

private lemma radialVolterraOp_apply {m ℓ : ℕ} (hm : 1 ≤ m) {h : ℝ → ℝ}
    {lam R δ : ℝ} (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (y : Icc (0 : ℝ) δ →ᵇ ℝ) (t : Icc (0 : ℝ) δ) :
    radialVolterraOp m ℓ hm hR hδ_pos hδ hh (lam := lam) y t =
      1 + ∫ s in (0 : ℝ)..t.val, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y) s :=
  BoundedContinuousFunction.mkOfCompact_apply _ t

private lemma contractingWith_radialVolterraOp {m ℓ : ℕ} (hm : 1 ≤ m) {h : ℝ → ℝ}
    {lam R δ Ep Em D : ℝ} (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hEp : 0 < Ep) (hEm : 0 < Em) (hD : 0 ≤ D)
    (hE : 1 ≤ Ep * Em)
    (hb : ∀ s ∈ Icc 0 R, Real.exp (h s) ≤ Ep ∧ Real.exp (-h s) ≤ Em ∧
      |derivWithin h (Icc 0 R) s| ≤ D)
    (hK : δ * (Em * Ep * (D + |lam| * R)) ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (radialVolterraOp m ℓ hm hR hδ_pos hδ hh (lam := lam)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (by norm_num)]
  intro t
  simp only [radialVolterraOp_apply, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    add_sub_add_left_eq_sub]
  have hs (y : Icc (0 : ℝ) δ →ᵇ ℝ) :=
    continuousOn_radialSlope (m := m) (ℓ := ℓ) (lam := lam) hm hR hδ_pos hδ hh
      (continuous_extendIcc hδ_pos.le y).continuousOn
  have hsub_int : (∫ s in (0 : ℝ)..t.val, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y₁) s) -
      ∫ s in (0 : ℝ)..t.val, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y₂) s =
      ∫ s in (0 : ℝ)..t.val, radialSlope m ℓ h lam R
        (fun u ↦ extendIcc hδ_pos.le y₁ u - extendIcc hδ_pos.le y₂ u) s := by
    rw [← intervalIntegral.integral_sub
      (((hs y₁).mono (Icc_subset_Icc_right t.property.2)).intervalIntegrable_of_Icc (μ :=
          volume) t.property.1)
      (((hs y₂).mono (Icc_subset_Icc_right t.property.2)).intervalIntegrable_of_Icc (μ :=
          volume) t.property.1)]
    refine intervalIntegral.integral_congr fun s hs' ↦ ?_
    rw [uIcc_of_le t.property.1] at hs'
    exact radialSlope_sub hs'.1
      ((continuous_extendIcc hδ_pos.le y₁).continuousOn.mono (Icc_subset_Icc_right hs'.2))
      ((continuous_extendIcc hδ_pos.le y₂).continuousOn.mono (Icc_subset_Icc_right hs'.2))
      (fun _ ↦ hs'.2.trans (t.property.2.trans hδ)) (fun _ ↦ hh)
  rw [hsub_int]
  have hbound : ∀ s ∈ uIoc 0 t.val,
      ‖radialSlope m ℓ h lam R (fun u ↦ extendIcc hδ_pos.le y₁ u - extendIcc hδ_pos.le y₂ u) s‖ ≤
        Em * Ep * (D + |lam| * R) * dist y₁ y₂ := fun s hs' ↦ by
    rw [uIoc_of_le t.property.1] at hs'; rw [Real.norm_eq_abs]
    refine radialSlope_abs_le hm hR hδ hEp hEm hD hE dist_nonneg
      (fun s hs ↦ ⟨(hb s hs).1, (hb s hs).2.1, fun _ ↦ (hb s hs).2.2⟩) (fun u _ ↦ ?_)
      ⟨hs'.1.le, hs'.2.trans t.property.2⟩
    simpa only [dist_eq_norm] using abs_extendIcc_sub_le hδ_pos.le y₁ y₂ u
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.property.1] at hnorm
  calc |∫ s in (0 : ℝ)..t.val, radialSlope m ℓ h lam R
        (fun u ↦ extendIcc hδ_pos.le y₁ u - extendIcc hδ_pos.le y₂ u) s|
      ≤ (Em * Ep * (D + |lam| * R) * dist y₁ y₂) * δ :=
        hnorm.trans (mul_le_mul_of_nonneg_left t.property.2 (by positivity))
    _ = δ * (Em * Ep * (D + |lam| * R)) * dist y₁ y₂ := by ring
    _ ≤ (1 / 2 : ℝ) * dist y₁ y₂ := by gcongr

private lemma continuousOn_primitive_hasDerivWithinAt {f : ℝ → ℝ} {δ t : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ)) (ht : t ∈ Icc 0 δ) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) (Icc 0 δ) t := by
  have h1 := (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hnhds : 𝓝[Ioo 0 δ] 0 = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT hδ
    exact (intervalIntegral.integral_hasDerivWithinAt_right h1
      (hnhds ▸ (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioo 0)
      (by rw [ContinuousWithinAt, ← hnhds]; exact (hf 0 ht).mono Ioo_subset_Icc_self)).mono
      Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with rfl | htδ
    · have hnhds : 𝓝[Icc 0 t] t = 𝓝[≤] t := nhdsWithin_Icc_eq_nhdsLE hδ
      exact (intervalIntegral.integral_hasDerivWithinAt_right h1
        (hnhds ▸ hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (by rw [ContinuousWithinAt, ← hnhds]; exact hf t ht)).mono Icc_subset_Iic_self
    · have hmem : Icc 0 δ ∈ 𝓝 t := Icc_mem_nhds ht0 htδ
      exact (intervalIntegral.integral_hasDerivAt_right h1
        ⟨Icc 0 δ, hmem, hf.aestronglyMeasurable measurableSet_Icc⟩
        (hf.continuousAt hmem)).hasDerivWithinAt

private lemma radialVolterra_fixedPoint_ode {m ℓ : ℕ} (hm : 1 ≤ m) {h y : ℝ → ℝ}
    {lam R δ : ℝ} (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hy_cont : ContinuousOn y (Icc 0 δ))
    (hy_eq : ∀ t ∈ Icc 0 δ, y t = 1 + ∫ s in (0 : ℝ)..t, radialSlope m ℓ h lam R y s) :
    (∀ t ∈ Icc 0 δ, HasDerivWithinAt y (radialSlope m ℓ h lam R y t) (Icc 0 δ) t) ∧
    (∀ t ∈ Ioc 0 δ,
      HasDerivWithinAt (radialSlope m ℓ h lam R y)
        (-(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / t + derivWithin h (Icc 0 R) t) *
          radialSlope m ℓ h lam R y t -
          ((ℓ : ℝ) * derivWithin h (Icc 0 R) t / t + lam) * y t) (Ioc 0 δ) t) := by
  have hslope_cont := continuousOn_radialSlope (m := m) (ℓ := ℓ) (lam := lam) hm hR hδ_pos hδ hh
    hy_cont
  refine ⟨fun t ht ↦ ((continuousOn_primitive_hasDerivWithinAt hδ_pos hslope_cont ht).const_add
    1).congr (fun x hx ↦ hy_eq x hx) (hy_eq t ht), fun t ht ↦ ?_⟩
  have hker_cont := continuousOn_radialKernel (m := m) (ℓ := ℓ) (lam := lam) hR hδ hh hy_cont
  have hI_deriv := (continuousOn_primitive_hasDerivWithinAt hδ_pos hker_cont
    (Ioc_subset_Icc_self ht)).mono Ioc_subset_Icc_self
  have hh_deriv : HasDerivWithinAt h (derivWithin h (Icc 0 R) t) (Ioc 0 δ) t :=
    (hh.differentiableOn (by norm_num) t (Icc_subset_Icc_right hδ (Ioc_subset_Icc_self ht))
      ).hasDerivWithinAt.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hδ))
  have hexp_deriv : HasDerivWithinAt (fun s ↦ Real.exp (-h s))
      (-(Real.exp (-h t) * derivWithin h (Icc 0 R) t)) (Ioc 0 δ) t :=
    hh_deriv.neg.exp.congr_deriv (by dsimp only [Pi.neg_apply]; ring)
  have hcoeff_deriv := (hexp_deriv.div ((hasDerivAt_pow (m + 2 * ℓ - 1) t).hasDerivWithinAt)
    (pow_pos ht.1 _).ne').neg
  have hev : (fun s ↦ -(Real.exp (-h s) / s ^ (m + 2 * ℓ - 1)) *
      ∫ u in (0 : ℝ)..s, radialKernel m ℓ h lam R y u) =ᶠ[𝓝[Ioc 0 δ] t]
      radialSlope m ℓ h lam R y :=
    eventually_nhdsWithin_of_forall fun s hs ↦ (radialSlope_of_pos hs.1).symm
  refine ((hcoeff_deriv.mul hI_deriv).congr_of_eventuallyEq hev.symm
    (radialSlope_of_pos ht.1)).congr_deriv ?_
  have ht_ne : t ≠ 0 := ht.1.ne'
  have hpow_ne : t ^ (m + 2 * ℓ - 1) ≠ 0 := (pow_pos ht.1 _).ne'
  have hpow_rel : ((m + 2 * ℓ - 1 : ℕ) : ℝ) * t ^ (m + 2 * ℓ - 1 - 1) =
      ((m : ℝ) + 2 * (ℓ : ℝ) - 1) / t * t ^ (m + 2 * ℓ - 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
    rcases eq_or_lt_of_le (show 1 ≤ m + 2 * ℓ from by omega) with h1 | h2
    · have h2' : (m : ℝ) + 2 * (ℓ : ℝ) = 1 := by exact_mod_cast h1.symm
      simp [show m + 2 * ℓ - 1 = 0 by omega, h2']
    · conv_rhs => rw [show m + 2 * ℓ - 1 = (m + 2 * ℓ - 1 - 1) + 1 by omega, pow_succ]
      field_simp [ht_ne]
  have hker_rel : radialKernel m ℓ h lam R y t =
      t ^ (m + 2 * ℓ - 1) * Real.exp (h t) * ((ℓ : ℝ) * derivWithin h (Icc 0 R) t / t + lam) *
        y t := by
    dsimp only [radialKernel]
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · simp only [CharP.cast_eq_zero, zero_mul, zero_div, zero_add]; ring
    · have ht_pow : t ^ (m + 2 * ℓ - 1) = t ^ (m + 2 * ℓ - 2) * t := by
        rw [show m + 2 * ℓ - 1 = (m + 2 * ℓ - 2) + 1 by omega, pow_succ]
      rw [ht_pow]; field_simp [ht_ne]
  have hexp_mul : Real.exp (-h t) * Real.exp (h t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only [Pi.neg_apply, Pi.div_apply]
  rw [radialSlope_of_pos ht.1, hpow_rel, hker_rel]
  set I := ∫ u in (0 : ℝ)..t, radialKernel m ℓ h lam R y u
  calc -((-(Real.exp (-h t) * derivWithin h (Icc 0 R) t) * t ^ (m + 2 * ℓ - 1) -
          Real.exp (-h t) * (((m : ℝ) + 2 * (ℓ : ℝ) - 1) / t * t ^ (m + 2 * ℓ - 1))) /
          (t ^ (m + 2 * ℓ - 1)) ^ 2) * I +
        -(Real.exp (-h t) / t ^ (m + 2 * ℓ - 1)) *
          (t ^ (m + 2 * ℓ - 1) * Real.exp (h t) *
            ((ℓ : ℝ) * derivWithin h (Icc 0 R) t / t + lam) * y t)
      = -(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / t + derivWithin h (Icc 0 R) t) *
          (-(Real.exp (-h t) / t ^ (m + 2 * ℓ - 1)) * I) -
          (Real.exp (-h t) * Real.exp (h t)) *
            ((ℓ : ℝ) * derivWithin h (Icc 0 R) t / t + lam) * y t := by
        field_simp [hpow_ne, ht_ne]; ring
    _ = _ := by rw [hexp_mul, one_mul]

private noncomputable def radialExtMatrix (m ℓ : ℕ) (h : ℝ → ℝ) (R δ : ℝ) (hR : 0 < R)
    (lam t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let h' := derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le t)
  let τ := max (δ / 2) t
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    ((((m : ℝ) + 2 * (ℓ : ℝ) - 1) / τ + h') •
        ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      ((ℓ : ℝ) * h' / τ + lam) •
        ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))

private lemma radialExtMatrix_apply (m ℓ : ℕ) (h : ℝ → ℝ) (R δ : ℝ) (hR : 0 < R)
    (lam t : ℝ) (p : ℝ × ℝ) :
    radialExtMatrix m ℓ h R δ hR lam t p =
      (p.2, -((((m : ℝ) + 2 * (ℓ : ℝ) - 1) / max (δ / 2) t +
        derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le t)) * p.2 +
        ((ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le t) / max (δ / 2) t + lam) *
          p.1)) := by
  ext <;> simp [radialExtMatrix]

private lemma continuous_radialExtMatrix (m ℓ : ℕ) {h : ℝ → ℝ} {R δ : ℝ} (hR : 0 < R)
    (hδ_pos : 0 < δ) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (Function.uncurry (radialExtMatrix m ℓ h R δ hR)) := by
  have hdh_cont : Continuous (fun t ↦ derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le t)) :=
    (continuousOn_derivWithin_Icc hR hh).comp_continuous
      (continuous_subtypeVal.comp continuous_projIcc) fun t ↦ (Set.projIcc 0 R hR.le t).property
  have hτ_cont : Continuous (fun t : ℝ ↦ max (δ / 2) t) := continuous_const.max continuous_id
  have hτ_ne : ∀ t : ℝ, max (δ / 2) t ≠ 0 :=
    fun t ↦ (lt_of_lt_of_le (half_pos hδ_pos) (le_max_left _ _)).ne'
  have ha : Continuous (fun q : ℝ × ℝ ↦ ((m : ℝ) + 2 * (ℓ : ℝ) - 1) / max (δ / 2) q.2 +
      derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le q.2)) :=
    (continuous_const.div (hτ_cont.comp continuous_snd) fun q ↦ hτ_ne q.2).add
      (hdh_cont.comp continuous_snd)
  have hb : Continuous (fun q : ℝ × ℝ ↦
      (ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le q.2) / max (δ / 2) q.2 + q.1) :=
    ((continuous_const.mul (hdh_cont.comp continuous_snd)).div
      (hτ_cont.comp continuous_snd) fun q ↦ hτ_ne q.2).add continuous_fst
  exact continuous_const.sub ((ha.smul continuous_const).add (hb.smul continuous_const))

attribute [irreducible] radialExtMatrix

private lemma eq_of_hasDerivWithinAt_radialExt {m ℓ : ℕ} {h : ℝ → ℝ} {R δ lam a b : ℝ}
    {P₁ P₂ : ℝ → ℝ × ℝ} (hR : 0 < R) (hδ_pos : 0 < δ) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (hab : a ≤ b)
    (hd₁ : ∀ s ∈ Icc a b,
      HasDerivWithinAt P₁ (radialExtMatrix m ℓ h R δ hR lam s (P₁ s)) (Icc a b) s)
    (hd₂ : ∀ s ∈ Icc a b,
      HasDerivWithinAt P₂ (radialExtMatrix m ℓ h R δ hR lam s (P₂ s)) (Icc a b) s)
    (ha : P₁ a = P₂ a) : ∀ r ∈ Icc a b, P₁ r = P₂ r := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_radialExtMatrix m ℓ hR hδ_pos hh).comp
      (continuous_const.prodMk continuous_id)).norm.continuousOn (s := Icc a b))
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun t ↦ P₁ t - P₂ t)
      (radialExtMatrix m ℓ h R δ hR lam s (P₁ s - P₂ s)) (Icc a b) s := fun s hs ↦ by
    rw [map_sub]; exact (hd₁ s hs).sub (hd₂ s hs)
  exact fun r hr ↦ sub_eq_zero.1 (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hd (fun s hs ↦ (radialExtMatrix m ℓ h R δ hR lam s).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (by simpa using hK s hs) (norm_nonneg _)))
    (left_mem_Icc.2 hab) (sub_eq_zero.2 ha) r hr)

private noncomputable def radialDysonExt (m ℓ : ℕ) (h : ℝ → ℝ) (R δ : ℝ) (hR : 0 < R)
    (lam : ℝ) (u₀ : ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  TauCeti.linearPropagator (radialExtMatrix m ℓ h R δ hR lam) r (δ / 2) u₀

private lemma radialDysonExt_at_mid (m ℓ : ℕ) {h : ℝ → ℝ} {R δ : ℝ} (hR : 0 < R)
    (hδ_pos : 0 < δ) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) (u₀ : ℝ × ℝ) :
    radialDysonExt m ℓ h R δ hR lam u₀ (δ / 2) = u₀ :=
  congrArg (· u₀) (TauCeti.linearPropagator_self
    ((continuous_radialExtMatrix m ℓ hR hδ_pos hh).comp (continuous_const.prodMk continuous_id))
    (δ / 2))

private lemma hasDerivAt_radialDysonExt (m ℓ : ℕ) {h : ℝ → ℝ} {R δ : ℝ} (hR : 0 < R)
    (hδ_pos : 0 < δ) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) (u₀ : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (radialDysonExt m ℓ h R δ hR lam u₀)
      (radialExtMatrix m ℓ h R δ hR lam r (radialDysonExt m ℓ h R δ hR lam u₀ r)) r :=
  TauCeti.hasDerivAt_linearPropagator_apply
    ((continuous_radialExtMatrix m ℓ hR hδ_pos hh).comp (continuous_const.prodMk continuous_id))
    (δ / 2) u₀ r

private lemma continuous_radialDysonExt (m ℓ : ℕ) {h : ℝ → ℝ} {R δ : ℝ} (hR : 0 < R)
    (hδ_pos : 0 < δ) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun q : (ℝ × (ℝ × ℝ)) × ℝ ↦ radialDysonExt m ℓ h R δ hR q.1.1 q.1.2 q.2) := by
  simp only [radialDysonExt, TauCeti.linearPropagator_def]
  have hM := continuous_radialExtMatrix m ℓ hR hδ_pos hh
  exact (((TauCeti.continuous_parametric_dysonSeriesLeft hM).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    ((TauCeti.continuous_parametric_dysonSeries
      (p := fun lam s ↦ -(radialExtMatrix m ℓ h R δ hR lam s)) hM.neg).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_const (y := δ / 2))))).clm_apply
    (continuous_snd.comp continuous_fst)

attribute [irreducible] radialDysonExt

private noncomputable def radialGluedPair (m ℓ : ℕ) (h : ℝ → ℝ) (lam R δ : ℝ)
    (hR : 0 < R) (hδ_pos : 0 < δ) (y_loc : Icc (0 : ℝ) δ →ᵇ ℝ) (r : ℝ) : ℝ × ℝ :=
  if r < 0 then (1 + r * radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) 0,
    radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) 0)
  else if r ≤ δ / 2 then (extendIcc hδ_pos.le y_loc r,
    radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) r)
  else radialDysonExt m ℓ h R δ hR lam
    (y_loc ⟨δ / 2, (half_pos hδ_pos).le, by linarith⟩,
      radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) (δ / 2)) r

private lemma radialExt_eq_local {m ℓ : ℕ} (hm : 1 ≤ m) {h : ℝ → ℝ} {lam R δ : ℝ}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (y_loc : Icc (0 : ℝ) δ →ᵇ ℝ)
    (hfix : radialVolterraOp m ℓ hm hR hδ_pos hδ hh (lam := lam) y_loc = y_loc) :
    (∀ r ∈ Icc (δ / 2) δ,
      radialDysonExt m ℓ h R δ hR lam
        (y_loc ⟨δ / 2, (half_pos hδ_pos).le, by linarith⟩,
          radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) (δ / 2)) r =
        (extendIcc hδ_pos.le y_loc r,
          radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) r)) ∧
    extendIcc hδ_pos.le y_loc 0 = 1 := by
  have hy_eq : ∀ t ∈ Icc 0 δ, extendIcc hδ_pos.le y_loc t =
      1 + ∫ s in (0 : ℝ)..t, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) s := fun t ht ↦ by
    have ht' := congrArg (fun f : Icc (0 : ℝ) δ →ᵇ ℝ ↦ f ⟨t, ht⟩) hfix.symm
    rw [radialVolterraOp_apply] at ht'; simpa only [extendIcc_of_mem hδ_pos.le y_loc ht] using ht'
  obtain ⟨hy_der, hy'_der⟩ := radialVolterra_fixedPoint_ode hm hR hδ_pos hδ hh
    (continuous_extendIcc hδ_pos.le y_loc).continuousOn hy_eq
  let u₀ : ℝ × ℝ := (y_loc ⟨δ / 2, (half_pos hδ_pos).le, by linarith⟩,
    radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) (δ / 2))
  have hp_der : ∀ r ∈ Icc (δ / 2) δ,
      HasDerivWithinAt (fun s ↦ (extendIcc hδ_pos.le y_loc s,
          radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) s))
        (radialExtMatrix m ℓ h R δ hR lam r (extendIcc hδ_pos.le y_loc r,
          radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) r)) (Icc (δ / 2) δ) r := fun r hr ↦ by
    have hr0 : r ∈ Icc 0 δ := ⟨(half_pos hδ_pos).le.trans hr.1, hr.2⟩
    have h12 : HasDerivWithinAt (fun s ↦ (extendIcc hδ_pos.le y_loc s,
          radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) s))
        (radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) r,
          -(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r + derivWithin h (Icc 0 R) r) *
            radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) r -
            ((ℓ : ℝ) * derivWithin h (Icc 0 R) r / r + lam) * extendIcc hδ_pos.le y_loc r)
        (Icc (δ / 2) δ) r :=
      ((hy_der r hr0).mono (Icc_subset_Icc_left (half_pos hδ_pos).le)).prodMk
        ((hy'_der r ⟨lt_of_lt_of_le (half_pos hδ_pos) hr.1, hr.2⟩).mono
          (Icc_subset_Ioc (half_pos hδ_pos) le_rfl))
    refine h12.congr_deriv ?_
    rw [radialExtMatrix_apply, Set.projIcc_of_mem hR.le ⟨hr0.1, hr0.2.trans hδ⟩, max_eq_right hr.1]
    exact Prod.ext rfl (by ring)
  refine ⟨eq_of_hasDerivWithinAt_radialExt hR hδ_pos hh (by linarith)
    (fun s _ ↦ (hasDerivAt_radialDysonExt m ℓ hR hδ_pos hh lam u₀ s).hasDerivWithinAt) hp_der ?_,
    by simpa using hy_eq 0 ⟨le_rfl, hδ_pos.le⟩⟩
  rw [radialDysonExt_at_mid m ℓ hR hδ_pos hh lam u₀,
    extendIcc_of_mem hδ_pos.le y_loc ⟨(half_pos hδ_pos).le, by linarith⟩]

private lemma radialGluedPair_pieces {m ℓ : ℕ} (hm : 1 ≤ m) {h : ℝ → ℝ} {lam R δ : ℝ}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (y_loc : Icc (0 : ℝ) δ →ᵇ ℝ)
    (hfix : radialVolterraOp m ℓ hm hR hδ_pos hδ hh (lam := lam) y_loc = y_loc) :
    (∀ s ≤ 0, radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc s =
      (1 + s * radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) 0,
        radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) 0)) ∧
    (∀ s ∈ Icc 0 δ, radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc s =
      (extendIcc hδ_pos.le y_loc s, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) s)) ∧
    (∀ s ≥ δ / 2, radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc s =
      radialDysonExt m ℓ h R δ hR lam
        (y_loc ⟨δ / 2, (half_pos hδ_pos).le, by linarith⟩,
          radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) (δ / 2)) s) := by
  obtain ⟨hagree, hy0⟩ := radialExt_eq_local hm hR hδ_pos hδ hh y_loc hfix
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases lt_or_eq_of_le hs with hs0 | rfl
    · simp [radialGluedPair, hs0]
    · simp [radialGluedPair, half_pos hδ_pos |>.le, hy0]
  · rcases le_or_gt s (δ / 2) with hs2 | hs2
    · simp [radialGluedPair, not_lt.2 hs.1, hs2]
    · simpa [radialGluedPair, not_lt.2 hs.1, not_le.2 hs2] using hagree s ⟨hs2.le, hs.2⟩
  · rcases eq_or_lt_of_le hs with rfl | hs0
    · simp [radialGluedPair, not_lt.2 (half_pos hδ_pos).le, radialDysonExt_at_mid m ℓ hR hδ_pos hh,
        extendIcc_of_mem hδ_pos.le y_loc ⟨(half_pos hδ_pos).le, by linarith⟩]
    · simp [radialGluedPair, not_lt.2 ((half_pos hδ_pos).trans hs0).le, not_le.2 hs0]

attribute [irreducible] radialGluedPair

private lemma radialGluedPair_eq_local {m ℓ : ℕ} (hm : 1 ≤ m) {h : ℝ → ℝ} {lam R δ : ℝ}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ : δ ≤ R) (hh : ContDiffOn ℝ 1 h (Icc 0 R))
    (y_loc : Icc (0 : ℝ) δ →ᵇ ℝ)
    (hfix : radialVolterraOp m ℓ hm hR hδ_pos hδ hh (lam := lam) y_loc = y_loc) :
    (∀ r : ℝ, HasDerivAt (fun s ↦ (radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc s).1)
      (radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc r).2 r) ∧
    (∀ r ∈ Ioi 0, HasDerivAt (fun s ↦ (radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc s).2)
      (-(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r +
          derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r)) *
        (radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc r).2 -
        ((ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r) / r + lam) *
        (radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc r).1) r) := by
  have hy_eq : ∀ t ∈ Icc 0 δ, extendIcc hδ_pos.le y_loc t =
      1 + ∫ s in (0 : ℝ)..t, radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) s := fun t ht ↦ by
    have ht' := congrArg (fun f : Icc (0 : ℝ) δ →ᵇ ℝ ↦ f ⟨t, ht⟩) hfix.symm
    rw [radialVolterraOp_apply] at ht'; simpa only [extendIcc_of_mem hδ_pos.le y_loc ht] using ht'
  obtain ⟨hy_der, hy'_der⟩ := radialVolterra_fixedPoint_ode hm hR hδ_pos hδ hh
    (continuous_extendIcc hδ_pos.le y_loc).continuousOn hy_eq
  obtain ⟨hleft, hmid, hright⟩ := radialGluedPair_pieces hm hR hδ_pos hδ hh y_loc hfix
  let u₀ : ℝ × ℝ := (y_loc ⟨δ / 2, (half_pos hδ_pos).le, by linarith⟩,
    radialSlope m ℓ h lam R (extendIcc hδ_pos.le y_loc) (δ / 2))
  have hz_der := hasDerivAt_radialDysonExt m ℓ hR hδ_pos hh lam u₀
  refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
  · rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · rw [congrArg Prod.snd (hleft r hr0.le)]
      exact (((hasDerivAt_id' r).mul_const _).const_add 1 |>.congr_deriv (by ring)
        ).congr_of_eventuallyEq (eventually_nhds_iff.2
          ⟨Iio 0, fun s hs ↦ congrArg Prod.fst (hleft s hs.le), isOpen_Iio, hr0⟩)
    · have hd_l := (((hasDerivAt_id' 0).mul_const _).const_add 1 |>.congr_deriv
        (by ring)).hasDerivWithinAt.congr (s := Iic 0)
          (fun s hs ↦ congrArg Prod.fst (hleft s hs)) (congrArg Prod.fst (hleft 0 le_rfl))
      have heq : EqOn (fun s ↦ (radialGluedPair m ℓ h lam R δ hR hδ_pos y_loc s).1)
          (extendIcc hδ_pos.le y_loc) (Icc 0 (δ / 2)) := fun s hs ↦
        congrArg Prod.fst (hmid s ⟨hs.1, hs.2.trans (by linarith)⟩)
      have hd_r := (((hy_der 0 ⟨le_rfl, hδ_pos.le⟩).mono (Icc_subset_Icc_right (by linarith))).congr
        heq (heq ⟨le_rfl, (half_pos hδ_pos).le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (half_pos hδ_pos))
      have huniv := hd_l.union hd_r; rw [Iic_union_Ici, hasDerivWithinAt_univ] at huniv
      rwa [congrArg Prod.snd (hleft 0 le_rfl)]
    · rcases lt_or_ge r δ with hrδ | hrδ
      · rw [congrArg Prod.snd (hmid r ⟨hr0.le, hrδ.le⟩)]
        exact ((hy_der r ⟨hr0.le, hrδ.le⟩).hasDerivAt (Icc_mem_nhds hr0 hrδ)).congr_of_eventuallyEq
          (eventually_nhds_iff.2 ⟨Ioo 0 δ, fun s hs ↦ congrArg Prod.fst (hmid s
            (Ioo_subset_Icc_self hs)), isOpen_Ioo, ⟨hr0, hrδ⟩⟩)
      · have hr2 : δ / 2 < r := lt_of_lt_of_le (by linarith) hrδ
        refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
          (hz_der r)).congr_of_eventuallyEq (eventually_nhds_iff.2 ⟨Ioi (δ / 2),
            fun s hs ↦ congrArg Prod.fst (hright s hs.le), isOpen_Ioi, hr2⟩)).congr_deriv ?_
        rw [hright r hr2.le, ContinuousLinearMap.coe_fst', radialExtMatrix_apply]
  · rcases lt_or_ge r δ with hrδ | hrδ
    · rw [hmid r ⟨hr.le, hrδ.le⟩, Set.projIcc_of_mem hR.le ⟨hr.le, hrδ.le.trans hδ⟩]
      exact ((hy'_der r ⟨hr, hrδ.le⟩).hasDerivAt (Ioc_mem_nhds hr hrδ)).congr_of_eventuallyEq
        (eventually_nhds_iff.2 ⟨Ioo 0 δ, fun s hs ↦ congrArg Prod.snd (hmid s
          (Ioo_subset_Icc_self hs)), isOpen_Ioo, ⟨hr, hrδ⟩⟩)
    · have hr2 : δ / 2 < r := lt_of_lt_of_le (by linarith) hrδ
      refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
        (hz_der r)).congr_of_eventuallyEq (eventually_nhds_iff.2 ⟨Ioi (δ / 2),
          fun s hs ↦ congrArg Prod.snd (hright s hs.le), isOpen_Ioi, hr2⟩)).congr_deriv ?_
      rw [hright r hr2.le, ContinuousLinearMap.coe_snd', radialExtMatrix_apply, max_eq_right hr2.le]
      ring

private lemma radialGluedPair_eq_of_step_le {m ℓ : ℕ} (hm : 1 ≤ m) {h : ℝ → ℝ}
    {lam R δ₁ δ₂ Ep Em D : ℝ} (hR : 0 < R) (hδ₁_pos : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (hEp : 0 < Ep) (hEm : 0 < Em) (hD : 0 ≤ D)
    (hE : 1 ≤ Ep * Em)
    (hb : ∀ s ∈ Icc 0 R, Real.exp (h s) ≤ Ep ∧ Real.exp (-h s) ≤ Em ∧
      |derivWithin h (Icc 0 R) s| ≤ D)
    (hK₂ : δ₂ * (Em * Ep * (D + |lam| * R)) ≤ 1 / 2)
    (y₁ : Icc (0 : ℝ) δ₁ →ᵇ ℝ) (y₂ : Icc (0 : ℝ) δ₂ →ᵇ ℝ)
    (hfix₁ : radialVolterraOp m ℓ hm hR hδ₁_pos (hδ₁₂.trans hδ₂) hh (lam := lam) y₁ = y₁)
    (hfix₂ : radialVolterraOp m ℓ hm hR (hδ₁_pos.trans_le hδ₁₂) hδ₂ hh (lam := lam) y₂ = y₂) :
    radialGluedPair m ℓ h lam R δ₁ hR hδ₁_pos y₁ =
      radialGluedPair m ℓ h lam R δ₂ hR (hδ₁_pos.trans_le hδ₁₂) y₂ := by
  have hδ₂_pos : 0 < δ₂ := hδ₁_pos.trans_le hδ₁₂
  have hδ₁ : δ₁ ≤ R := hδ₁₂.trans hδ₂
  have hc₁ := contractingWith_radialVolterraOp (ℓ := ℓ) (lam := lam) hm hR hδ₁_pos hδ₁ hh hEp hEm
    hD hE hb ((mul_le_mul_of_nonneg_right hδ₁₂ (by positivity)).trans hK₂)
  let y₂_res : Icc (0 : ℝ) δ₁ →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ y₂ ⟨t.val, t.property.1, t.property.2.trans
        hδ₁₂⟩,
      y₂.continuous.comp (continuous_id.subtype_map fun _ hx ↦ ⟨hx.1, hx.2.trans hδ₁₂⟩)⟩
  have hext_eq : EqOn (extendIcc hδ₁_pos.le y₂_res) (extendIcc hδ₂_pos.le y₂) (Icc 0 δ₁) :=
    fun s hs ↦ by
      rw [extendIcc_of_mem hδ₁_pos.le y₂_res hs,
        extendIcc_of_mem hδ₂_pos.le y₂ ⟨hs.1, hs.2.trans hδ₁₂⟩]
      exact BoundedContinuousFunction.mkOfCompact_apply _ (⟨s, hs⟩ : Icc (0 : ℝ) δ₁)
  have hres_fix :
      Function.IsFixedPt (radialVolterraOp m ℓ hm hR hδ₁_pos hδ₁ hh (lam := lam)) y₂_res := by
    ext t
    rw [radialVolterraOp_apply, BoundedContinuousFunction.mkOfCompact_apply]
    have ht' := congrArg (fun f : Icc
        (0 : ℝ) δ₂ →ᵇ ℝ ↦ f ⟨t.val, t.property.1, t.property.2.trans hδ₁₂⟩) hfix₂
    rw [radialVolterraOp_apply] at ht'
    refine (congrArg (1 + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)).trans ht'
    rw [uIcc_of_le t.property.1] at hs
    exact radialSlope_congr hs.1 (hext_eq.mono (Icc_subset_Icc_right (hs.2.trans t.property.2)))
  have hext₁₂ : EqOn (extendIcc hδ₁_pos.le y₁) (extendIcc hδ₂_pos.le y₂) (Icc 0 δ₁) := by
    rw [hc₁.fixedPoint_unique' hfix₁ hres_fix]; exact hext_eq
  obtain ⟨hleft₁, hmid₁, _⟩ := radialGluedPair_pieces hm hR hδ₁_pos hδ₁ hh y₁ hfix₁
  obtain ⟨hleft₂, hmid₂, _⟩ := radialGluedPair_pieces hm hR hδ₂_pos hδ₂ hh y₂ hfix₂
  obtain ⟨hder₁_fst, hder₁_snd⟩ := radialGluedPair_eq_local hm hR hδ₁_pos hδ₁ hh y₁ hfix₁
  obtain ⟨hder₂_fst, hder₂_snd⟩ := radialGluedPair_eq_local hm hR hδ₂_pos hδ₂ hh y₂ hfix₂
  set P₁ := radialGluedPair m ℓ h lam R δ₁ hR hδ₁_pos y₁
  set P₂ := radialGluedPair m ℓ h lam R δ₂ hR hδ₂_pos y₂
  have hder_M₁ : ∀ P : ℝ → ℝ × ℝ, (∀ r : ℝ, HasDerivAt (fun s ↦ (P s).1) (P r).2 r) →
      (∀ r ∈ Ioi 0, HasDerivAt (fun s ↦ (P s).2)
        (-(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r + derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r)) *
          (P r).2 - ((ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r) / r + lam) *
          (P r).1) r) →
      ∀ s ≥ δ₁ / 2, HasDerivAt P (radialExtMatrix m ℓ h R δ₁ hR lam s (P s)) s :=
    fun P h1 h2 s hs ↦ by
    have h12 : HasDerivAt P ((P s).2,
        -(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / s + derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le s)) *
          (P s).2 - ((ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le s) / s + lam) *
          (P s).1) s := (h1 s).prodMk (h2 s (lt_of_lt_of_le (half_pos hδ₁_pos) hs))
    refine h12.congr_deriv ?_
    rw [radialExtMatrix_apply, max_eq_right hs]; exact Prod.ext rfl (by ring)
  have hP₁_eq_P₂_le : ∀ r ≤ δ₁, P₁ r = P₂ r := fun r hr ↦ by
    rcases lt_or_ge r 0 with hr0 | hr0
    · rw [hleft₁ r hr0.le, hleft₂ r hr0.le,
        radialSlope_congr le_rfl (hext₁₂.mono (Icc_subset_Icc_right hδ₁_pos.le))]
    · rw [hmid₁ r ⟨hr0, hr⟩, hmid₂ r ⟨hr0, hr.trans hδ₁₂⟩, hext₁₂ ⟨hr0, hr⟩,
        radialSlope_congr hr0 (hext₁₂.mono (Icc_subset_Icc_right hr))]
  ext r : 1
  rcases le_or_gt r δ₁ with hr | hr
  · exact hP₁_eq_P₂_le r hr
  · have ha_le : δ₁ / 2 ≤ r := (by linarith : δ₁ / 2 < δ₁).le.trans hr.le
    exact eq_of_hasDerivWithinAt_radialExt hR hδ₁_pos hh ha_le
      (fun s hs ↦ (hder_M₁ P₁ hder₁_fst hder₁_snd s hs.1).hasDerivWithinAt)
      (fun s hs ↦ (hder_M₁ P₂ hder₂_fst hder₂_snd s hs.1).hasDerivWithinAt)
      (hP₁_eq_P₂_le (δ₁ / 2) (by linarith)) r ⟨ha_le, le_rfl⟩

private noncomputable def radialStep (h : ℝ → ℝ) (R : ℝ) (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (B : ℝ) : ℝ :=
  let Ep := (exists_radialBounds hR hh).choose
  let Em := (exists_radialBounds hR hh).choose_spec.choose
  let D := (exists_radialBounds hR hh).choose_spec.choose_spec.choose
  min R (1 / (2 * (Em * Ep * (D + max 0 B * R) + 1)))

private lemma radialStep_pos {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (B : ℝ) : 0 < radialStep h R hR hh B := by
  dsimp only [radialStep]
  obtain ⟨hEp, hEm, hD, _⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  have hmax : 0 ≤ max 0 B := le_max_left 0 B
  exact lt_min hR (by positivity)

private lemma radialStep_le {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (B : ℝ) : radialStep h R hR hh B ≤ R :=
  min_le_left _ _

private lemma radialStep_anti {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    radialStep h R hR hh B₂ ≤ radialStep h R hR hh B₁ := by
  dsimp only [radialStep]
  obtain ⟨hEp, hEm, hD, _⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  have hm1 : 0 ≤ max 0 B₁ := le_max_left 0 B₁; have hm12 := max_le_max_left 0 hB
  refine min_le_min_left R (one_div_le_one_div_of_le (by positivity) ?_); gcongr

private lemma radialStep_mul_le {h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B lam : ℝ} (hlam : |lam| ≤ B) :
    let Ep := (exists_radialBounds hR hh).choose
    let Em := (exists_radialBounds hR hh).choose_spec.choose
    let D := (exists_radialBounds hR hh).choose_spec.choose_spec.choose
    radialStep h R hR hh B * (Em * Ep * (D + |lam| * R)) ≤ 1 / 2 := by
  dsimp only [radialStep]
  set Ep := (exists_radialBounds hR hh).choose
  set Em := (exists_radialBounds hR hh).choose_spec.choose
  set D := (exists_radialBounds hR hh).choose_spec.choose_spec.choose
  obtain ⟨hEp, hEm, hD, _⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  have hlam_max : |lam| ≤ max 0 B := le_max_of_le_right hlam
  have hX : 0 < Em * Ep * (D + max 0 B * R) + 1 := by positivity
  calc min R (1 / (2 * (Em * Ep * (D + max 0 B * R) + 1))) * (Em * Ep * (D + |lam| * R))
      ≤ (1 / (2 * (Em * Ep * (D + max 0 B * R) + 1))) * (Em * Ep * (D + max 0 B * R) + 1) :=
        mul_le_mul (min_le_right _ _)
          ((by gcongr : Em * Ep * (D + |lam| * R) ≤ Em * Ep * (D + max 0 B * R)).trans
            (by linarith)) (by positivity) (by positivity)
    _ = 1 / 2 := by field_simp [hX.ne']

private lemma contractingWith_radialStep (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B lam : ℝ} (hlam : |lam| ≤ B) :
    ContractingWith (1 / 2 : ℝ≥0)
      (radialVolterraOp m ℓ hm hR (radialStep_pos hR hh B) (radialStep_le hR hh B) hh
        (lam := lam)) := by
  obtain ⟨hEp, hEm, hD, hE, hb⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  exact contractingWith_radialVolterraOp hm hR (radialStep_pos hR hh B) (radialStep_le hR hh B) hh
    hEp hEm hD hE hb (radialStep_mul_le hR hh hlam)

private noncomputable def radialFixedLoc (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (B lam : ℝ) (hlam : |lam| ≤ B) :
    Icc (0 : ℝ) (radialStep h R hR hh B) →ᵇ ℝ :=
  (contractingWith_radialStep m ℓ hm hR hh hlam).fixedPoint _

private lemma radialFixedLoc_isFixedPt (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B lam : ℝ} (hlam : |lam| ≤ B) :
    radialVolterraOp m ℓ hm hR (radialStep_pos hR hh B) (radialStep_le hR hh B) hh (lam := lam)
      (radialFixedLoc m ℓ hm hR hh B lam hlam) =
      radialFixedLoc m ℓ hm hR hh B lam hlam :=
  (contractingWith_radialStep m ℓ hm hR hh hlam).fixedPoint_isFixedPt

private noncomputable def radialFixedPair (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (B lam : ℝ) (hlam : |lam| ≤ B) (r : ℝ) :
    ℝ × ℝ :=
  radialGluedPair m ℓ h lam R (radialStep h R hR hh B) hR (radialStep_pos hR hh B)
    (radialFixedLoc m ℓ hm hR hh B lam hlam) r

private noncomputable def radialCanonicalPair (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) : ℝ × ℝ :=
  radialFixedPair m ℓ hm hR hh |lam| lam le_rfl r

private lemma radialCanonicalPair_eq_fixedPair (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B lam : ℝ} (hlam : |lam| ≤ B) :
    radialCanonicalPair m ℓ hm hR hh lam = radialFixedPair m ℓ hm hR hh B lam hlam := by
  obtain ⟨hEp, hEm, hD, hE, hb⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  exact (radialGluedPair_eq_of_step_le hm hR (radialStep_pos hR hh B) (radialStep_anti hR hh hlam)
    (radialStep_le hR hh |lam|) hh hEp hEm hD hE hb (radialStep_mul_le hR hh le_rfl)
    (radialFixedLoc m ℓ hm hR hh B lam hlam) (radialFixedLoc m ℓ hm hR hh |lam| lam le_rfl)
    (radialFixedLoc_isFixedPt m ℓ hm hR hh hlam)
    (radialFixedLoc_isFixedPt m ℓ hm hR hh le_rfl)).symm

private lemma continuous_radialFixedLoc (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B : ℝ} :
    Continuous (fun p : Icc (-B) B ↦
      radialFixedLoc m ℓ hm hR hh B p.val (abs_le.2 ⟨p.property.1, p.property.2⟩)) := by
  rw [Metric.continuous_iff]; intro p₀ ε hε
  set Ep := (exists_radialBounds hR hh).choose
  set Em := (exists_radialBounds hR hh).choose_spec.choose
  obtain ⟨hEp, hEm, _, hE, hb⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  set δ := radialStep h R hR hh B
  have hδ_pos := radialStep_pos hR hh B; have hδ_le := radialStep_le hR hh B
  let y₀ := radialFixedLoc m ℓ hm hR hh B p₀.val (abs_le.2 ⟨p₀.property.1, p₀.property.2⟩)
  let C : ℝ := 2 * δ * Em * Ep * R * ‖y₀‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC_pos, fun p hp ↦ ?_⟩
  have hp_abs : |p.val| ≤ B := abs_le.2 ⟨p.property.1, p.property.2⟩
  have hd_le := (contractingWith_radialStep m ℓ hm hR hh hp_abs).dist_le_of_fixedPoint y₀
    (radialFixedLoc_isFixedPt m ℓ hm hR hh hp_abs)
  have hT_dist : dist y₀ (radialVolterraOp m ℓ hm hR hδ_pos hδ_le hh (lam := p.val) y₀) ≤
      δ * (Em * Ep * R * ‖y₀‖ * |p₀.val - p.val|) := by
    have hy₀_fix : y₀ = radialVolterraOp m ℓ hm hR hδ_pos hδ_le hh (lam := p₀.val) y₀ :=
      (radialFixedLoc_isFixedPt m ℓ hm hR hh (abs_le.2 ⟨p₀.property.1, p₀.property.2⟩)).symm
    nth_rw 1 [hy₀_fix]
    rw [BoundedContinuousFunction.dist_le (by positivity)]; intro t
    simp only [radialVolterraOp_apply, Real.dist_eq, add_sub_add_left_eq_sub]
    have hs (lam : ℝ) := ((continuousOn_radialSlope (m := m) (ℓ := ℓ) (lam := lam) hm hR hδ_pos
      hδ_le hh (continuous_extendIcc hδ_pos.le y₀).continuousOn).mono
      (Icc_subset_Icc_right t.property.2)).intervalIntegrable_of_Icc (μ := volume) t.property.1
    rw [← intervalIntegral.integral_sub (hs p₀.val) (hs p.val)]
    have hbd : ∀ s ∈ uIoc 0 t.val,
        ‖radialSlope m ℓ h p₀.val R (extendIcc hδ_pos.le y₀) s -
          radialSlope m ℓ h p.val R (extendIcc hδ_pos.le y₀) s‖ ≤
          Em * Ep * R * ‖y₀‖ * |p₀.val - p.val| := fun s hs' ↦ by
      rw [uIoc_of_le t.property.1] at hs'; rw [Real.norm_eq_abs]
      exact radialSlope_sub_lam_abs_le (ℓ := ℓ) (lam₁ := p₀.val) (lam₂ := p.val) hm hR hδ_le hEp hEm
        hE (norm_nonneg y₀) hb (continuous_extendIcc hδ_pos.le y₀).continuousOn hh
        (fun u _ ↦ by simpa [extendIcc, Real.norm_eq_abs] using
          y₀.norm_coe_le_norm (Set.projIcc 0 δ hδ_pos.le u)) ⟨hs'.1.le, hs'.2.trans t.property.2⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.property.1] at hnorm
    exact hnorm.trans ((mul_le_mul_of_nonneg_left t.property.2 (by positivity)).trans_eq (by ring))
  have h12 : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_comm]
  calc dist y₀ (radialFixedLoc m ℓ hm hR hh B p.val hp_abs)
      ≤ (δ * (Em * Ep * R * ‖y₀‖ * |p₀.val - p.val|)) / (1 / 2) := by
        rw [h12] at hd_le; exact hd_le.trans (div_le_div_of_nonneg_right hT_dist (by norm_num))
    _ = 2 * δ * Em * Ep * R * ‖y₀‖ * dist p p₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; ring
    _ ≤ C * dist p p₀ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) dist_nonneg
    _ < C * (ε / C) := by gcongr
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma continuous_radialFixedSlope (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun q : Icc (-B) B × Icc (0 : ℝ) (radialStep h R hR hh B) ↦
      radialSlope m ℓ h q.1.val R (extendIcc (radialStep_pos hR hh B).le
        (radialFixedLoc m ℓ hm hR hh B q.1.val
            (abs_le.2 ⟨q.1.property.1, q.1.property.2⟩))) q.2.val) := by
  set Ep := (exists_radialBounds hR hh).choose
  set Em := (exists_radialBounds hR hh).choose_spec.choose
  set D := (exists_radialBounds hR hh).choose_spec.choose_spec.choose
  obtain ⟨hEp, hEm, hD, hE, hb⟩ := (exists_radialBounds hR hh).choose_spec.choose_spec.choose_spec
  set δ := radialStep h R hR hh B
  have hδ_pos : 0 < δ := radialStep_pos hR hh B
  have hδ_le : δ ≤ R := radialStep_le hR hh B
  rw [Metric.continuous_iff]
  rintro ⟨p₀, t₀⟩ ε hε
  let yF : Icc (-B) B → (Icc (0 : ℝ) δ →ᵇ ℝ) := fun p ↦
    radialFixedLoc m ℓ hm hR hh B p.val (abs_le.2 ⟨p.property.1, p.property.2⟩)
  let K₁ : ℝ := Em * Ep * (D + B * R) + 1
  let K₂ : ℝ := Em * Ep * R * ‖yF p₀‖ + 1
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.1
    (continuous_radialFixedLoc m ℓ hm hR hh).continuousAt (ε / 3 / K₁)
    (div_pos (by linarith) hK₁_pos)
  have ht_cont : Continuous (fun t : Icc (0 : ℝ) δ ↦
      radialSlope m ℓ h p₀.val R (extendIcc hδ_pos.le (yF p₀)) t.val) :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_radialSlope hm hR hδ_pos hδ_le hh
      (continuous_extendIcc hδ_pos.le (yF p₀)).continuousOn)
  obtain ⟨η₃, hη₃_pos, hη₃⟩ :=
    Metric.continuousAt_iff.1 (ht_cont.continuousAt (x := t₀)) (ε / 3) (by linarith)
  refine ⟨min η₁ (min (ε / 3 / K₂) η₃),
    lt_min hη₁_pos (lt_min (div_pos (by linarith) hK₂_pos) hη₃_pos), fun ⟨p, t⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist
  have hp_d1 : dist p p₀ < η₁ := (le_max_left _ _).trans_lt (lt_of_lt_of_le hdist (min_le_left _ _))
  have hp_d2 : dist p p₀ < ε / 3 / K₂ := (le_max_left _ _).trans_lt
    (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_d3 : dist t t₀ < η₃ := (le_max_right _ _).trans_lt
    (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
  have hp_abs : |p.val| ≤ B := abs_le.2 ⟨p.property.1, p.property.2⟩
  set S₁ := radialSlope m ℓ h p.val R (extendIcc hδ_pos.le (yF p)) t.val
  set S₂ := radialSlope m ℓ h p.val R (extendIcc hδ_pos.le (yF p₀)) t.val
  set S₃ := radialSlope m ℓ h p₀.val R (extendIcc hδ_pos.le (yF p₀)) t.val
  set S₄ := radialSlope m ℓ h p₀.val R (extendIcc hδ_pos.le (yF p₀)) t₀.val
  have hb1 : |S₁ - S₂| < ε / 3 := by
    rw [radialSlope_sub t.property.1
      ((continuous_extendIcc hδ_pos.le (yF p)).continuousOn.mono
          (Icc_subset_Icc_right t.property.2))
      ((continuous_extendIcc hδ_pos.le (yF p₀)).continuousOn.mono
          (Icc_subset_Icc_right t.property.2))
      (fun _ ↦ t.property.2.trans hδ_le) (fun _ ↦ hh)]
    have hle := radialSlope_abs_le (ℓ := ℓ) (lam := p.val) hm hR hδ_le hEp hEm hD hE dist_nonneg
      (fun s hs ↦ ⟨(hb s hs).1, (hb s hs).2.1, fun _ ↦ (hb s hs).2.2⟩)
      (y := fun u ↦ extendIcc hδ_pos.le (yF p) u - extendIcc hδ_pos.le (yF p₀) u)
      (M := dist (yF p) (yF p₀))
      (fun u _ ↦ by simpa only [dist_eq_norm] using abs_extendIcc_sub_le hδ_pos.le (yF p) (yF p₀) u)
      t.property
    calc |radialSlope m ℓ h p.val R
          (fun u ↦ extendIcc hδ_pos.le (yF p) u - extendIcc hδ_pos.le (yF p₀) u) t.val|
        ≤ K₁ * dist (yF p) (yF p₀) :=
          hle.trans ((by gcongr : Em * Ep * (D + |p.val| * R) * _ ≤ Em * Ep * (D + B * R) * _).trans
            (mul_le_mul_of_nonneg_right (by dsimp only [K₁]; linarith) dist_nonneg))
      _ < K₁ * (ε / 3 / K₁) := by gcongr; exact hη₁ hp_d1
      _ = ε / 3 := mul_div_cancel₀ _ hK₁_pos.ne'
  have hb2 : |S₂ - S₃| < ε / 3 := by
    have hle := radialSlope_sub_lam_abs_le (ℓ := ℓ) (lam₁ := p.val) (lam₂ := p₀.val) hm hR hδ_le hEp
      hEm hE (norm_nonneg (yF p₀)) hb (continuous_extendIcc hδ_pos.le (yF p₀)).continuousOn hh
      (fun u _ ↦ by simpa [extendIcc, Real.norm_eq_abs] using
        (yF p₀).norm_coe_le_norm (Set.projIcc 0 δ hδ_pos.le u)) t.property
    calc |S₂ - S₃| ≤ K₂ * dist p p₀ := by
          rw [Subtype.dist_eq, Real.dist_eq]
          exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp only [K₂]; linarith) (abs_nonneg _))
      _ < K₂ * (ε / 3 / K₂) := by gcongr
      _ = ε / 3 := mul_div_cancel₀ _ hK₂_pos.ne'
  have hb3 : |S₃ - S₄| < ε / 3 := by simpa [Real.dist_eq, S₃, S₄] using hη₃ ht_d3
  rw [Real.dist_eq]
  calc |S₁ - S₄| ≤ |S₁ - S₂| + |S₂ - S₃| + |S₃ - S₄| :=
        (abs_sub_le S₁ S₃ S₄).trans (add_le_add (abs_sub_le S₁ S₂ S₃) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma continuous_radialFixedPair (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun q : Icc (-B) B × ℝ ↦
      radialFixedPair m ℓ hm hR hh B q.1.val (abs_le.2 ⟨q.1.property.1, q.1.property.2⟩) q.2) := by
  set δ := radialStep h R hR hh B
  have hδ_pos : 0 < δ := radialStep_pos hR hh B
  have hδ_le : δ ≤ R := radialStep_le hR hh B
  let yF : Icc (-B) B → (Icc (0 : ℝ) δ →ᵇ ℝ) := fun p ↦
    radialFixedLoc m ℓ hm hR hh B p.val (abs_le.2 ⟨p.property.1, p.property.2⟩)
  have hyF_cont : Continuous yF := continuous_radialFixedLoc m ℓ hm hR hh
  have hsl_cont := continuous_radialFixedSlope m ℓ hm hR hh hB
  let F : Icc (-B) B × ℝ → ℝ × ℝ := fun q ↦
    radialFixedPair m ℓ hm hR hh B q.1.val (abs_le.2 ⟨q.1.property.1, q.1.property.2⟩) q.2
  change Continuous F
  let t_mid : Icc (0 : ℝ) δ := ⟨δ / 2, (half_pos hδ_pos).le, by linarith⟩
  let G₁ : Icc (-B) B × ℝ → ℝ × ℝ := fun q ↦
    let s₀ := radialSlope m ℓ h q.1.val R (extendIcc hδ_pos.le (yF q.1)) 0
    (1 + q.2 * s₀, s₀)
  let G₂ : Icc (-B) B × ℝ → ℝ × ℝ := fun q ↦
    let t := Set.projIcc 0 δ hδ_pos.le q.2
    (yF q.1 t, radialSlope m ℓ h q.1.val R (extendIcc hδ_pos.le (yF q.1)) t.val)
  let G₃ : Icc (-B) B × ℝ → ℝ × ℝ := fun q ↦
    radialDysonExt m ℓ h R δ hR q.1.val
      (yF q.1 t_mid, radialSlope m ℓ h q.1.val R (extendIcc hδ_pos.le (yF q.1)) t_mid.val) q.2
  have hG₁_cont : Continuous G₁ := by
    have hs₀ : Continuous (fun q : Icc (-B) B × ℝ ↦
        radialSlope m ℓ h q.1.val R (extendIcc hδ_pos.le (yF q.1))
          (⟨0, le_rfl, hδ_pos.le⟩ : Icc (0 : ℝ) δ).val) :=
      hsl_cont.comp (continuous_fst.prodMk continuous_const)
    exact (continuous_const.add (continuous_snd.mul hs₀)).prodMk hs₀
  have hG₂_cont : Continuous G₂ := by
    have hproj : Continuous (fun q : Icc (-B) B × ℝ ↦ Set.projIcc 0 δ hδ_pos.le q.2) :=
      continuous_projIcc.comp continuous_snd
    exact (continuous_eval.comp (hyF_cont.comp continuous_fst |>.prodMk hproj)).prodMk
      (hsl_cont.comp (continuous_fst.prodMk hproj))
  have hG₃_cont : Continuous G₃ :=
    (continuous_radialDysonExt m ℓ hR hδ_pos hh).comp
      (((continuous_subtypeVal.comp continuous_fst).prodMk
        (((BoundedContinuousFunction.evalCLM ℝ t_mid).continuous.comp
          (hyF_cont.comp continuous_fst)).prodMk
          (hsl_cont.comp (continuous_fst.prodMk continuous_const)))).prodMk continuous_snd)
  have hF_G₁ : ∀ q : Icc (-B) B × ℝ, q.2 ≤ 0 → F q = G₁ q := fun q hq ↦
    (radialGluedPair_pieces hm hR hδ_pos hδ_le hh (yF q.1)
      (radialFixedLoc_isFixedPt m ℓ hm hR hh (abs_le.2 ⟨q.1.property.1, q.1.property.2⟩))).1 q.2 hq
  have hF_G₂ : ∀ q : Icc (-B) B × ℝ, q.2 ∈ Icc 0 δ → F q = G₂ q := fun q hq ↦ by
    have hm := (radialGluedPair_pieces hm hR hδ_pos hδ_le hh (yF q.1)
      (radialFixedLoc_isFixedPt m ℓ hm hR hh
          (abs_le.2 ⟨q.1.property.1, q.1.property.2⟩))).2.1 q.2 hq
    dsimp only [F, radialFixedPair, G₂] at hm ⊢
    rw [hm, Set.projIcc_of_mem hδ_pos.le hq, extendIcc_of_mem hδ_pos.le (yF q.1) hq]
  have hF_G₃ : ∀ q : Icc (-B) B × ℝ, δ / 2 ≤ q.2 → F q = G₃ q := fun q hq ↦
    (radialGluedPair_pieces hm hR hδ_pos hδ_le hh (yF q.1)
      (radialFixedLoc_isFixedPt m ℓ hm hR hh
          (abs_le.2 ⟨q.1.property.1, q.1.property.2⟩))).2.2 q.2 hq
  rw [continuous_iff_continuousAt]
  intro q₀
  rcases lt_trichotomy q₀.2 0 with hr0 | hr0 | hr0
  · exact hG₁_cont.continuousAt.congr_of_eventuallyEq (eventually_nhds_iff.2
      ⟨univ ×ˢ Iio 0, fun q hq ↦ hF_G₁ q hq.2.le, isOpen_univ.prod isOpen_Iio, ⟨trivial, hr0⟩⟩)
  · have hmem : univ ×ˢ Iio δ ∈ 𝓝 q₀ :=
      (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, hr0 ▸ hδ_pos⟩
    have hunion : (univ : Set (Icc (-B) B)) ×ˢ Iio δ =
        (univ ×ˢ Iic 0) ∪ (univ ×ˢ Icc 0 δ ∩ (univ ×ˢ Iio δ)) := by
      ext q; simp only [mem_prod, mem_univ, true_and, mem_union, mem_Iio, mem_Iic, mem_inter_iff,
        mem_Icc]
      exact ⟨fun hq ↦ (le_total q.2 0).imp id fun h0 ↦ ⟨⟨h0, hq.le⟩, hq⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.trans_lt hδ_pos) fun h2 ↦ h2.2⟩
    rw [ContinuousAt, ← nhdsWithin_eq_nhds.2 hmem, hunion, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [hF_G₁ q₀ hr0.le]
      exact (hG₁_cont.continuousAt.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun q hq ↦ (hF_G₁ q hq.2).symm)
    · rw [hF_G₂ q₀ ⟨hr0.ge, hr0 ▸ hδ_pos.le⟩]
      exact (hG₂_cont.continuousAt.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun q hq ↦ (hF_G₂ q hq.1.2).symm)
  · rcases lt_or_ge q₀.2 δ with hrδ | hrδ
    · exact hG₂_cont.continuousAt.congr_of_eventuallyEq (eventually_nhds_iff.2
        ⟨univ ×ˢ Ioo 0 δ, fun q hq ↦ hF_G₂ q (Ioo_subset_Icc_self hq.2),
          isOpen_univ.prod isOpen_Ioo, ⟨trivial, ⟨hr0, hrδ⟩⟩⟩)
    · exact hG₃_cont.continuousAt.congr_of_eventuallyEq (eventually_nhds_iff.2
        ⟨univ ×ˢ Ioi (δ / 2), fun q hq ↦ hF_G₃ q hq.2.le, isOpen_univ.prod isOpen_Ioi,
          ⟨trivial, lt_of_lt_of_le (by linarith) hrδ⟩⟩)

private lemma continuous_radialCanonicalPair (m ℓ : ℕ) (hm : 1 ≤ m) {h : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun p : ℝ × ℝ ↦ radialCanonicalPair m ℓ hm hR hh p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let B : ℝ := |p₀.1| + 1
  have hB : 0 ≤ B := by positivity
  have hmem : Ioo (-B) B ×ˢ univ ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.1 (by dsimp only [B]; linarith), trivial⟩
  let g : ℝ × ℝ → Icc (-B) B × ℝ := fun p ↦ (Set.projIcc (-B) B (by linarith) p.1, p.2)
  have hcomp := (continuous_radialFixedPair m ℓ hm hR hh hB).comp
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd : Continuous g)
  refine hcomp.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with p hp
  have hp_icc : p.1 ∈ Icc (-B) B := Ioo_subset_Icc_self hp.1
  dsimp only [Function.comp_apply, g]
  rw [Set.projIcc_of_mem (by linarith) hp_icc,
    ← radialCanonicalPair_eq_fixedPair m ℓ hm hR hh (abs_le.2 ⟨hp_icc.1, hp_icc.2⟩)]

end VolterraDyson

/-! ### Canonical Regular Factor API -/

section CanonicalFactor

/-- **Canonical regular factor** `y_λ : ℝ → ℝ` for the singular weighted radial Sturm–Liouville
equation at dimension `m ≥ 1`, degree `ℓ : ℕ`, radius `R > 0`, weight `h ∈ C¹([0, R])`, and
spectral parameter `lam : ℝ`, normalized by `y_λ(0) = 1`. -/
noncomputable def weightedRadialShootFactor (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) : ℝ :=
  (radialCanonicalPair m ℓ hm hR hh lam r).1

private lemma hasDerivAt_weightedRadialShootFactor_pair (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    (∀ r : ℝ, HasDerivAt (weightedRadialShootFactor m ℓ hm hR hh lam)
      (radialCanonicalPair m ℓ hm hR hh lam r).2 r) ∧
    (∀ r ∈ Ioi 0, HasDerivAt (fun s ↦ (radialCanonicalPair m ℓ hm hR hh lam s).2)
      (-(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r +
          derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r)) *
        (radialCanonicalPair m ℓ hm hR hh lam r).2 -
        ((ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r) / r + lam) *
        weightedRadialShootFactor m ℓ hm hR hh lam r) r) :=
  radialGluedPair_eq_local hm hR (radialStep_pos hR hh |lam|) (radialStep_le hR hh |lam|) hh
    (radialFixedLoc m ℓ hm hR hh |lam| lam le_rfl)
    (radialFixedLoc_isFixedPt m ℓ hm hR hh le_rfl)

private lemma deriv_weightedRadialShootFactor_eq (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) :
    deriv (weightedRadialShootFactor m ℓ hm hR hh lam) r =
      (radialCanonicalPair m ℓ hm hR hh lam r).2 :=
  ((hasDerivAt_weightedRadialShootFactor_pair m ℓ hm hR hh lam).1 r).deriv

/-- Normalization `y_λ(0) = 1` of `ODE.weightedRadialShootFactor`. -/
@[simp, grind =]
theorem weightedRadialShootFactor_zero (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    weightedRadialShootFactor m ℓ hm hR hh lam 0 = 1 := by
  have hleft := (radialGluedPair_pieces hm hR (radialStep_pos hR hh |lam|)
    (radialStep_le hR hh |lam|) hh (radialFixedLoc m ℓ hm hR hh |lam| lam le_rfl)
    (radialFixedLoc_isFixedPt m ℓ hm hR hh le_rfl)).1 0 le_rfl
  simpa [weightedRadialShootFactor, radialCanonicalPair, radialFixedPair] using
    congrArg Prod.fst hleft

/-- Initial slope `deriv y_λ 0 = -ℓ h'(0) / (m + 2ℓ - 1)` of `ODE.weightedRadialShootFactor`. -/
@[simp, grind =]
theorem deriv_weightedRadialShootFactor_zero (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    deriv (weightedRadialShootFactor m ℓ hm hR hh lam) 0 =
      -((ℓ : ℝ) * derivWithin h (Icc 0 R) 0 / ((m : ℝ) + 2 * (ℓ : ℝ) - 1)) := by
  have hleft := (radialGluedPair_pieces hm hR (radialStep_pos hR hh |lam|)
    (radialStep_le hR hh |lam|) hh (radialFixedLoc m ℓ hm hR hh |lam| lam le_rfl)
    (radialFixedLoc_isFixedPt m ℓ hm hR hh le_rfl)).1 0 le_rfl
  have hy0 : extendIcc (radialStep_pos hR hh |lam|).le
      (radialFixedLoc m ℓ hm hR hh |lam| lam le_rfl) 0 = 1 := by
    simpa [radialCanonicalPair, radialFixedPair, radialGluedPair_pieces] using
      (radialExt_eq_local hm hR (radialStep_pos hR hh |lam|) (radialStep_le hR hh |lam|) hh
        (radialFixedLoc m ℓ hm hR hh |lam| lam le_rfl)
        (radialFixedLoc_isFixedPt m ℓ hm hR hh le_rfl)).2
  rw [deriv_weightedRadialShootFactor_eq]
  simpa [radialCanonicalPair, radialFixedPair, radialSlope_zero, hy0] using congrArg Prod.snd hleft

/-- Initial slope `deriv y_λ 0 = 0` when `ℓ = 0`. -/
@[grind =]
theorem deriv_weightedRadialShootFactor_zero_of_zero (m : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    deriv (weightedRadialShootFactor m 0 hm hR hh lam) 0 = 0 := by
  simp [deriv_weightedRadialShootFactor_zero]

/-- Global pointwise differentiability `HasDerivAt` of `ODE.weightedRadialShootFactor`. -/
theorem hasDerivAt_weightedRadialShootFactor (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam r : ℝ) :
    HasDerivAt (weightedRadialShootFactor m ℓ hm hR hh lam)
      (deriv (weightedRadialShootFactor m ℓ hm hR hh lam) r) r := by
  rw [deriv_weightedRadialShootFactor_eq]
  exact (hasDerivAt_weightedRadialShootFactor_pair m ℓ hm hR hh lam).1 r

/-- Second-order ODE satisfied on `(0, R)` by `ODE.weightedRadialShootFactor`. -/
theorem hasDerivAt_deriv_weightedRadialShootFactor (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) {r : ℝ}
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (deriv (weightedRadialShootFactor m ℓ hm hR hh lam))
      (-(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r + deriv h r) *
        deriv (weightedRadialShootFactor m ℓ hm hR hh lam) r -
        ((ℓ : ℝ) * deriv h r / r + lam) *
        weightedRadialShootFactor m ℓ hm hR hh lam r) r := by
  have hdh_eq : derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r) = deriv h r := by
    rw [Set.projIcc_of_mem hR.le (Ioo_subset_Icc_self hr)]
    exact ((hh.differentiableOn (by norm_num) r
      (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv.symm
  have hdy := deriv_weightedRadialShootFactor_eq m ℓ hm hR hh lam
  have hd2 := (hasDerivAt_weightedRadialShootFactor_pair m ℓ hm hR hh lam).2 r hr.1
  rwa [← funext hdy, hdh_eq, ← hdy r] at hd2

/-- Global `C¹(ℝ)` regularity of `ODE.weightedRadialShootFactor`. -/
theorem contDiff_one_weightedRadialShootFactor (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    ContDiff ℝ 1 (weightedRadialShootFactor m ℓ hm hR hh lam) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun r ↦ (hasDerivAt_weightedRadialShootFactor m ℓ hm hR hh lam r).differentiableAt,
    (continuous_snd.comp ((continuous_radialCanonicalPair m ℓ hm hR hh).comp
      (continuous_const.prodMk continuous_id))).congr fun r ↦
        (deriv_weightedRadialShootFactor_eq m ℓ hm hR hh lam r).symm⟩

/-- `C¹([0, R])` regularity of `ODE.weightedRadialShootFactor`. -/
theorem contDiffOn_one_weightedRadialShootFactor (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    ContDiffOn ℝ 1 (weightedRadialShootFactor m ℓ hm hR hh lam) (Icc 0 R) :=
  (contDiff_one_weightedRadialShootFactor m ℓ hm hR hh lam).contDiffOn

/-- `C²((0, R])` regularity of `ODE.weightedRadialShootFactor`. -/
theorem contDiffOn_two_weightedRadialShootFactor (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) (lam : ℝ) :
    ContDiffOn ℝ 2 (weightedRadialShootFactor m ℓ hm hR hh lam) (Ioc 0 R) := by
  obtain ⟨hd1, hd2⟩ := hasDerivAt_weightedRadialShootFactor_pair m ℓ hm hR hh lam
  set y := weightedRadialShootFactor m ℓ hm hR hh lam
  have hdy : deriv y = fun s ↦ (radialCanonicalPair m ℓ hm hR hh lam s).2 :=
    funext (deriv_weightedRadialShootFactor_eq m ℓ hm hR hh lam)
  have hdh_cont : Continuous (fun t ↦ derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le t)) :=
    (continuousOn_derivWithin_Icc hR hh).comp_continuous
      (continuous_subtypeVal.comp continuous_projIcc) fun t ↦ (Set.projIcc 0 R hR.le t).property
  have hpair_cont : Continuous (radialCanonicalPair m ℓ hm hR hh lam) :=
    (continuous_radialCanonicalPair m ℓ hm hR hh).comp (continuous_const.prodMk continuous_id)
  have hy₂_cont : ContinuousOn (fun r ↦
      -(((m : ℝ) + 2 * (ℓ : ℝ) - 1) / r + derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r)) *
        (radialCanonicalPair m ℓ hm hR hh lam r).2 -
        ((ℓ : ℝ) * derivWithin h (Icc 0 R) (Set.projIcc 0 R hR.le r) / r + lam) * y r) (Ioi 0) :=
    ((((continuousOn_const.div continuousOn_id fun r (hr : 0 < r) ↦ hr.ne').add
      hdh_cont.continuousOn).neg).mul (continuous_snd.comp hpair_cont).continuousOn).sub
      ((((continuousOn_const.mul hdh_cont.continuousOn).div continuousOn_id
        fun r (hr : 0 < r) ↦ hr.ne').add continuousOn_const).mul
        (continuous_fst.comp hpair_cont).continuousOn)
  have hc1_dy : ContDiffOn ℝ 1 (deriv y) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun r hr ↦ (hdy ▸ hd2 r hr).differentiableAt.differentiableWithinAt,
      fun hω ↦ by simp at hω, contDiffOn_zero.2 (hy₂_cont.congr fun r hr ↦ by
        rw [hdy]; exact (hd2 r hr).deriv)⟩
  have hc2_ioi : ContDiffOn ℝ 2 y (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun r _ ↦ (hd1 r).differentiableAt.differentiableWithinAt, fun hω ↦ by simp at hω,
      hc1_dy⟩
  exact hc2_ioi.mono Ioc_subset_Ioi_self

/-- Joint continuity of `(lam, r) ↦ weightedRadialShootFactor m ℓ hm hR hh lam r` on `ℝ × ℝ`. -/
theorem continuous_weightedRadialShootFactor_uncurry (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun p : ℝ × ℝ ↦ weightedRadialShootFactor m ℓ hm hR hh p.1 p.2) :=
  continuous_fst.comp (continuous_radialCanonicalPair m ℓ hm hR hh)

/-- Joint continuity of `(lam, r) ↦ deriv (weightedRadialShootFactor m ℓ hm hR hh lam) r` on
`ℝ × ℝ`. -/
theorem continuous_deriv_weightedRadialShootFactor_uncurry (m ℓ : ℕ) {h : ℝ → ℝ} {R : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hh : ContDiffOn ℝ 1 h (Icc 0 R)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (weightedRadialShootFactor m ℓ hm hR hh p.1) p.2) :=
  (continuous_snd.comp (continuous_radialCanonicalPair m ℓ hm hR hh)).congr
    fun p ↦ (deriv_weightedRadialShootFactor_eq m ℓ hm hR hh p.1 p.2).symm

end CanonicalFactor

end ODE

end
