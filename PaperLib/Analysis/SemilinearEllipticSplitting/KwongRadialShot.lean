module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Radial Shooting Family and Linearized Variation

Global well-posedness, uniqueness, Lipschitz dependence on the initial value $\alpha$, and
$C^1$ linearized variation $v = \partial_\alpha u$ for the radial elliptic ODE
$$u''(r) + \frac{n}{r} u'(r) - u(r) + |u(r)|^{q-1} u(r) = 0, \qquad u(0) = \alpha,\; u'(0) = 0$$
with $n \in \mathbb{N}$ and $q > 1$.

The shooting map is constructed on $[0, R]$ via a Banach contraction on $C([0, R], \mathbb{R})$
conjugated by $e^{-\lambda r}$ for the singular Volterra operator, globalized by monotonicity of
the Lyapunov energy $E(r) = \frac{1}{2}(u')^2 + F(u)$.

## Main declarations

* `TauCeti.kwongRadialNonlin`, `TauCeti.kwongRadialNonlinDeriv`, `TauCeti.kwongRadialPot`:
  the odd $C^1$ nonlinearity $f(t) = |t|^{q-1}t - t$, its derivative $f'(t) = q|t|^{q-1} - 1$,
  and its potential $F(t) = |t|^{q+1}/(q+1) - t^2/2$.
* `TauCeti.kwongRadialShot`, `TauCeti.kwongRadialShotDeriv`: global radial shooting solution
  $u(\cdot;\alpha)$ and its derivative $u'(\cdot;\alpha)$ on $[0, \infty)$.
* `TauCeti.kwong_radialShot_eq_of_contDiff`: uniqueness matching any $C^2$ radial solution.
* `TauCeti.kwong_radialShot_lipschitz`: local uniform Lipschitz dependence of $(u, u')$ on $\alpha$.
* `TauCeti.kwong_radialShot_exists_variation`: existence of the global linearized variation
  $(v, v') = (\partial_\alpha u, \partial_\alpha u')$.
-/

public section
noncomputable section

namespace TauCeti

open MeasureTheory Filter Metric Set Topology

section RadialShooting

/-- Odd $C^1$ radial nonlinearity $f(t) = |t|^{q-1} t - t$ ($q > 1$). -/
@[expose] def kwongRadialNonlin (q t : ℝ) : ℝ :=
  |t| ^ (q - 1) * t - t

/-- Continuous derivative $f'(t) = q |t|^{q-1} - 1$ of `kwongRadialNonlin`. -/
@[expose] def kwongRadialNonlinDeriv (q t : ℝ) : ℝ :=
  q * |t| ^ (q - 1) - 1

/-- Potential $F(t) = |t|^{q+1}/(q+1) - t^2/2$ of `kwongRadialNonlin`. -/
@[expose] def kwongRadialPot (q t : ℝ) : ℝ :=
  |t| ^ (q + 1) / (q + 1) - t ^ 2 / 2

/-- Definitional formula for `kwongRadialNonlin`. -/
theorem kwong_radialNonlin_def (q t : ℝ) : kwongRadialNonlin q t = |t| ^ (q - 1) * t - t := rfl
/-- Definitional formula for `kwongRadialNonlinDeriv`. -/
theorem kwong_radialNonlinDeriv_def (q t : ℝ) :
    kwongRadialNonlinDeriv q t = q * |t| ^ (q - 1) - 1 := rfl
/-- Definitional formula for `kwongRadialPot`. -/
theorem kwong_radialPot_def (q t : ℝ) :
    kwongRadialPot q t = |t| ^ (q + 1) / (q + 1) - t ^ 2 / 2 := rfl

lemma kwong_radialNonlin_pos {q t : ℝ} (ht : 0 < t) :
    kwongRadialNonlin q t = t ^ q - t := by
  dsimp only [kwongRadialNonlin]
  rw [abs_of_pos ht]
  have h1 : t ^ (q - 1) * t = t ^ q := by
    calc t ^ (q - 1) * t = t ^ (q - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (q - 1 + 1) := (Real.rpow_add ht _ _).symm
      _ = t ^ q := by congr 1; ring
  rw [h1]

@[simp] lemma kwong_radialNonlin_neg (q t : ℝ) :
    kwongRadialNonlin q (-t) = -kwongRadialNonlin q t := by
  dsimp only [kwongRadialNonlin]
  rw [abs_neg]; ring

lemma kwong_radialNonlin_zero {q : ℝ} (hq : 1 < q) : kwongRadialNonlin q 0 = 0 := by
  simp [kwongRadialNonlin, Real.zero_rpow (by linarith : q - 1 ≠ 0)]

lemma kwong_radialNonlin_continuous {q : ℝ} (hq : 1 < q) :
    Continuous (kwongRadialNonlin q) :=
  ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_id).sub continuous_id

lemma kwong_radialNonlinDeriv_continuous {q : ℝ} (hq : 1 < q) :
    Continuous (kwongRadialNonlinDeriv q) :=
  (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))).sub
    continuous_const

lemma kwong_radialNonlin_hasDerivAt {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (kwongRadialNonlin q) (kwongRadialNonlinDeriv q t) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ |s| ^ (q - 1) * s) (q * |t| ^ (q - 1)) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ |s| ^ (q - 1) * s) =ᶠ[𝓝 t] fun s ↦ -((-s) ^ q) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        have hns : 0 < -s := neg_pos.mpr hs
        rw [abs_of_neg hs]
        have h1 : (-s) ^ (q - 1) * (-s) = (-s) ^ q := by
          calc (-s) ^ (q - 1) * (-s) = (-s) ^ (q - 1) * (-s) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (-s) ^ (q - 1 + 1) := (Real.rpow_add hns _ _).symm
            _ = (-s) ^ q := by congr 1; ring
        linarith
      have hd : HasDerivAt (fun s : ℝ ↦ -((-s) ^ q)) (q * (-t) ^ (q - 1)) t :=
        (((hasDerivAt_id t).neg.rpow_const (p := q) (Or.inl (neg_pos.mpr ht).ne')).neg).congr_deriv
          (by simp only [Pi.neg_apply, id_eq]; ring)
      rw [abs_of_neg ht]
      exact hd.congr_of_eventuallyEq hev
    · simp only [abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0), mul_zero]
      rw [hasDerivAt_iff_tendsto]
      have hcongr : (fun s : ℝ ↦ ‖s - 0‖⁻¹ * ‖|s| ^ (q - 1) * s - |0| ^ (q - 1) * 0 -
          (s - 0) • (0 : ℝ)‖) = fun s : ℝ ↦ |s| ^ (q - 1) := funext fun s ↦ by
        simp only [sub_zero, smul_zero, mul_zero, Real.norm_eq_abs]
        by_cases hs : s = 0
        · simp [hs, Real.zero_rpow (by linarith : q - 1 ≠ 0)]
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
          field_simp [abs_ne_zero.mpr hs]
      rw [hcongr]
      have hc : Continuous (fun s : ℝ ↦ |s| ^ (q - 1)) :=
        continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
      simpa only [abs_zero, Real.zero_rpow (by linarith : q - 1 ≠ 0)] using hc.tendsto 0
    · have hev : (fun s : ℝ ↦ |s| ^ (q - 1) * s) =ᶠ[𝓝 t] fun s ↦ s ^ q := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [abs_of_pos hs]
        calc s ^ (q - 1) * s = s ^ (q - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = s ^ (q - 1 + 1) := (Real.rpow_add hs _ _).symm
          _ = s ^ q := by congr 1; ring
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
        ((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.ne')).congr_deriv
          (by simp only [id_eq]; ring)
      rw [abs_of_pos ht]
      exact hd.congr_of_eventuallyEq hev
  exact hpow.sub (hasDerivAt_id t)

lemma kwong_radialPot_hasDerivAt {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (kwongRadialPot q) (kwongRadialNonlin q t) t := by
  have hq1 : q + 1 ≠ 0 := by linarith
  have hpow : HasDerivAt (fun s : ℝ ↦ |s| ^ (q + 1) / (q + 1)) (|t| ^ (q - 1) * t) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hev : (fun s : ℝ ↦ |s| ^ (q + 1) / (q + 1)) =ᶠ[𝓝 t]
          fun s ↦ (-s) ^ (q + 1) / (q + 1) := by
        filter_upwards [Iio_mem_nhds ht] with s hs; rw [abs_of_neg hs]
      have hns : 0 < -t := neg_pos.mpr ht
      have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ (q + 1) / (q + 1)) (-((-t) ^ q)) t := by
        have h1 := ((hasDerivAt_id t).neg.rpow_const (p := q + 1) (Or.inl hns.ne')).div_const
          (q + 1)
        refine h1.congr_deriv ?_
        simp only [Pi.neg_apply, id_eq]; rw [show q + 1 - 1 = q by ring]; field_simp [hq1]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_neg ht]
      have h1 : (-t) ^ (q - 1) * (-t) = (-t) ^ q := by
        calc (-t) ^ (q - 1) * (-t) = (-t) ^ (q - 1) * (-t) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (-t) ^ (q - 1 + 1) := (Real.rpow_add hns _ _).symm
          _ = (-t) ^ q := by congr 1; ring
      linarith
    · simp only [abs_zero, mul_zero]
      rw [hasDerivAt_iff_tendsto]
      have hcongr : (fun s : ℝ ↦ ‖s - 0‖⁻¹ * ‖|s| ^ (q + 1) / (q + 1) -
          |0| ^ (q + 1) / (q + 1) - (s - 0) • (0 : ℝ)‖) =
          fun s : ℝ ↦ |s| ^ q / (q + 1) := funext fun s ↦ by
        simp only [sub_zero, smul_zero, abs_zero, Real.zero_rpow hq1, zero_div, Real.norm_eq_abs,
          abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
          abs_of_pos (show 0 < q + 1 by linarith)]
        by_cases hs : s = 0
        · simp [hs, Real.zero_rpow hq1, Real.zero_rpow (by linarith : q ≠ 0)]
        · have habs : 0 < |s| := abs_pos.mpr hs
          have h1 : |s| ^ (q + 1) = |s| ^ q * |s| := by
            rw [Real.rpow_add habs, Real.rpow_one]
          rw [h1]; field_simp [habs.ne']
      rw [hcongr]
      have hc : Continuous (fun s : ℝ ↦ |s| ^ q / (q + 1)) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).div_const _
      simpa only [abs_zero, Real.zero_rpow (by linarith : q ≠ 0), zero_div] using hc.tendsto 0
    · have hev : (fun s : ℝ ↦ |s| ^ (q + 1) / (q + 1)) =ᶠ[𝓝 t]
          fun s ↦ s ^ (q + 1) / (q + 1) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; rw [abs_of_pos hs]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ (q + 1) / (q + 1)) (t ^ q) t := by
        have h1 := ((hasDerivAt_id t).rpow_const (p := q + 1) (Or.inl ht.ne')).div_const (q + 1)
        refine h1.congr_deriv ?_
        simp only [id_eq]; rw [show q + 1 - 1 = q by ring]; field_simp [hq1]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [abs_of_pos ht]
      calc t ^ q = t ^ (q - 1 + 1) := by congr 1; ring
        _ = t ^ (q - 1) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
        _ = t ^ (q - 1) * t := by rw [Real.rpow_one]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
    (((hasDerivAt_id t).pow 2).div_const 2).congr_deriv (by simp only [id_eq]; ring)
  exact hpow.sub hsq

private lemma radialNonlin_mvt {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    ∃ ξ ∈ Icc (min a b) (max a b),
      kwongRadialNonlin q a - kwongRadialNonlin q b =
        kwongRadialNonlinDeriv q ξ * (a - b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (kwongRadialNonlin q)
      (kwongRadialNonlinDeriv q) hab (kwong_radialNonlin_continuous hq).continuousOn
      (fun s _ ↦ kwong_radialNonlin_hasDerivAt hq s)
    refine ⟨ξ, by rw [min_eq_left hab.le, max_eq_right hab.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hmv; linarith
  · exact ⟨a, by simp, by ring⟩
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (kwongRadialNonlin q)
      (kwongRadialNonlinDeriv q) hba (kwong_radialNonlin_continuous hq).continuousOn
      (fun s _ ↦ kwong_radialNonlin_hasDerivAt hq s)
    refine ⟨ξ, by rw [min_eq_right hba.le, max_eq_left hba.le]; exact ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
    rw [eq_div_iff (sub_pos.mpr hba).ne'] at hmv; linarith

/-! ### Clamped Nonlinearity and Energy Barrier -/

private def clampVal (M t : ℝ) : ℝ := max (-M) (min t M)

private lemma clampVal_continuous (M : ℝ) : Continuous (clampVal M) :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampVal_eq_self {M t : ℝ} (ht : |t| ≤ M) : clampVal M t = t := by
  have ⟨h1, h2⟩ := abs_le.mp ht
  simp [clampVal, min_eq_left h2, max_eq_right h1]

private lemma abs_clampVal_le {M t : ℝ} (hM : 0 ≤ M) : |clampVal M t| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clampVal_lip {M : ℝ} (x y : ℝ) : |clampVal M x - clampVal M y| ≤ |x - y| := by
  dsimp only [clampVal]
  have h1 : |max (-M) (min x M) - max (-M) (min y M)| ≤ |min x M - min y M| := by
    rcases le_total (-M) (min x M) with hx | hx <;> rcases le_total (-M) (min y M) with hy | hy
    · rw [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
  have h2 : |min x M - min y M| ≤ |x - y| := by
    rcases le_total x M with hx | hx <;> rcases le_total y M with hy | hy
    · rw [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]; exact abs_nonneg _
  exact h1.trans h2

private def clampNonlin (q M t : ℝ) : ℝ := kwongRadialNonlin q (clampVal M t)

private lemma clampNonlin_continuous {q : ℝ} (hq : 1 < q) (M : ℝ) :
    Continuous (clampNonlin q M) :=
  (kwong_radialNonlin_continuous hq).comp (clampVal_continuous M)

private lemma clampNonlin_lip {q M : ℝ} (hq : 1 < q) (hM : 0 ≤ M) (x y : ℝ) :
    |clampNonlin q M x - clampNonlin q M y| ≤ (q * M ^ (q - 1) + 1) * |x - y| := by
  let a : ℝ := clampVal M x
  let b : ℝ := clampVal M y
  have ha : |a| ≤ M := abs_clampVal_le hM
  have hb : |b| ≤ M := abs_clampVal_le hM
  obtain ⟨ξ, hξ, hmv⟩ := radialNonlin_mvt hq a b
  have hξM : |ξ| ≤ M := abs_le.mpr
    ⟨le_trans (le_min (abs_le.mp ha).1 (abs_le.mp hb).1) hξ.1,
     le_trans hξ.2 (max_le (abs_le.mp ha).2 (abs_le.mp hb).2)⟩
  have hbound : |kwongRadialNonlinDeriv q ξ| ≤ q * M ^ (q - 1) + 1 := by
    dsimp only [kwongRadialNonlinDeriv]
    have hpow : |ξ| ^ (q - 1) ≤ M ^ (q - 1) :=
      Real.rpow_le_rpow (abs_nonneg ξ) hξM (by linarith)
    have htri : |q * |ξ| ^ (q - 1) - 1| ≤ |q * |ξ| ^ (q - 1)| + |(-1 : ℝ)| := by
      simpa only [sub_eq_add_neg] using abs_add_le (q * |ξ| ^ (q - 1)) (-1)
    rw [abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)),
      abs_neg, abs_one] at htri
    nlinarith
  have hLnn : 0 ≤ q * M ^ (q - 1) + 1 := by
    have : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hM _
    nlinarith
  calc |clampNonlin q M x - clampNonlin q M y|
      = |kwongRadialNonlinDeriv q ξ| * |a - b| := by
        dsimp only [clampNonlin, a, b]; rw [hmv, abs_mul]
    _ ≤ (q * M ^ (q - 1) + 1) * |a - b| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    _ ≤ (q * M ^ (q - 1) + 1) * |x - y| := mul_le_mul_of_nonneg_left (clampVal_lip x y) hLnn

private def clampPot (q M t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, clampNonlin q M s

private lemma clampPot_hasDerivAt {q : ℝ} (hq : 1 < q) (M t : ℝ) :
    HasDerivAt (clampPot q M) (clampNonlin q M t) t := by
  have hc := clampNonlin_continuous hq M
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma clampPot_eq_radialPot {q M t : ℝ} (hq : 1 < q) (ht : |t| ≤ M) :
    clampPot q M t = kwongRadialPot q t := by
  have hcongr : ∫ s in (0 : ℝ)..t, clampNonlin q M s =
      ∫ s in (0 : ℝ)..t, kwongRadialNonlin q s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsM : |s| ≤ M := by
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hs
        rw [abs_of_nonneg hs.1]; exact hs.2.trans (by rwa [abs_of_nonneg h0t] at ht)
      · rw [uIcc_of_ge ht0] at hs
        rw [abs_of_nonpos hs.2]; linarith [(abs_le.mp ht).1, hs.1]
    simp [clampNonlin, clampVal_eq_self hsM]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ kwong_radialPot_hasDerivAt hq s)
    ((kwong_radialNonlin_continuous hq).intervalIntegrable 0 t)
  have h0 : kwongRadialPot q 0 = 0 := by
    simp [kwongRadialPot, Real.zero_rpow (by linarith : q + 1 ≠ 0)]
  rw [clampPot, hcongr, hftc, h0, sub_zero]

private lemma clampPot_neg {q M t : ℝ} (hq : 1 < q) (hM : 0 ≤ M) :
    clampPot q M (-t) = clampPot q M t := by
  have hodd : ∀ s : ℝ, clampNonlin q M (-s) = -clampNonlin q M s := fun s ↦ by
    have hc : clampVal M (-s) = -clampVal M s := by
      dsimp only [clampVal]
      rcases le_total s (-M) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_left (by linarith), max_eq_left h1]; ring
      · rcases le_total s M with h2 | h2
        · rw [min_eq_left (by linarith), max_eq_right (by linarith),
            min_eq_left h2, max_eq_right h1]
        · rw [min_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_right h2, max_eq_right (by linarith)]
    rw [clampNonlin, hc, kwong_radialNonlin_neg]; rfl
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r ↦ clampPot q M (-r) - clampPot q M r) 0 s := fun s ↦ by
    have h1 := ((clampPot_hasDerivAt hq M (-s)).comp s (hasDerivAt_id s).neg).sub
      (clampPot_hasDerivAt hq M s)
    refine h1.congr_deriv ?_; rw [hodd s]; ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [neg_zero, sub_self] at hconst
  exact sub_eq_zero.mp hconst

private def energyBarrier (q A : ℝ) : ℝ :=
  max (max 2 (A + 1)) (max ((q + 1) ^ (1 / (q - 1))) (√(2 * (A ^ (q + 1) / (q + 1) + 1))))

private lemma energyBarrier_ge_two (q A : ℝ) : 2 ≤ energyBarrier q A :=
  (le_max_left 2 (A + 1)).trans (le_max_left _ _)

private lemma energyBarrier_gt_of_abs_le {q A α : ℝ} (hα : |α| ≤ A) :
    |α| < energyBarrier q A :=
  lt_of_le_of_lt hα (lt_of_lt_of_le (by linarith)
    ((le_max_right 2 (A + 1)).trans (le_max_left _ _)))

private lemma energyBarrier_mono {q A B : ℝ} (hq : 1 < q) (hA : 0 ≤ A) (hAB : A ≤ B) :
    energyBarrier q A ≤ energyBarrier q B := by
  dsimp only [energyBarrier]
  refine max_le (max_le ((le_max_left _ _).trans (le_max_left _ _))
    ((show A + 1 ≤ B + 1 by linarith).trans ((le_max_right _ _).trans (le_max_left _ _))))
    (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_)
  refine le_trans (Real.sqrt_le_sqrt ?_) ((le_max_right _ _).trans (le_max_right _ _))
  have hpow : A ^ (q + 1) ≤ B ^ (q + 1) := Real.rpow_le_rpow hA hAB (by linarith)
  have hdiv : A ^ (q + 1) / (q + 1) ≤ B ^ (q + 1) / (q + 1) :=
    div_le_div_of_nonneg_right hpow (by linarith)
  linarith

private lemma radialPot_lt_energyBarrier {q A α : ℝ} (hq : 1 < q) (hA : 0 ≤ A) (hα : |α| ≤ A) :
    kwongRadialPot q α < kwongRadialPot q (energyBarrier q A) := by
  let M₀ : ℝ := energyBarrier q A
  have hM₀_ge2 : 2 ≤ M₀ := energyBarrier_ge_two q A
  have hM₀_pos : 0 < M₀ := by linarith
  have hM₀_pow : q + 1 ≤ M₀ ^ (q - 1) := by
    have hle : (q + 1) ^ (1 / (q - 1)) ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hle (by linarith : 0 ≤ q - 1)
    rwa [← Real.rpow_mul (by linarith), one_div_mul_cancel (by linarith : q - 1 ≠ 0),
      Real.rpow_one] at h1
  have hM₀_sq : 2 * (A ^ (q + 1) / (q + 1) + 1) ≤ M₀ ^ 2 := by
    have hle : √(2 * (A ^ (q + 1) / (q + 1) + 1)) ≤ M₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hnn : 0 ≤ 2 * (A ^ (q + 1) / (q + 1) + 1) := by
      have : 0 ≤ A ^ (q + 1) := Real.rpow_nonneg hA _
      positivity
    calc 2 * (A ^ (q + 1) / (q + 1) + 1)
        = (√(2 * (A ^ (q + 1) / (q + 1) + 1))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ M₀ ^ 2 := by gcongr
  have hpot_M₀ : M₀ ^ 2 / 2 ≤ kwongRadialPot q M₀ := by
    dsimp only [kwongRadialPot]
    rw [abs_of_pos hM₀_pos]
    have hsplit : M₀ ^ (q + 1) = M₀ ^ 2 * M₀ ^ (q - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_add hM₀_pos]; congr 1; ring
    rw [hsplit]
    have h2 : M₀ ^ 2 ≤ M₀ ^ 2 * M₀ ^ (q - 1) / (q + 1) := by
      rw [le_div_iff₀ (show 0 < q + 1 by linarith)]
      exact mul_le_mul_of_nonneg_left hM₀_pow (sq_nonneg M₀)
    linarith
  have hpot_α : kwongRadialPot q α ≤ A ^ (q + 1) / (q + 1) := by
    dsimp only [kwongRadialPot]
    have hdiv : |α| ^ (q + 1) / (q + 1) ≤ A ^ (q + 1) / (q + 1) :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg α) hα (by linarith)) (by linarith)
    nlinarith [sq_nonneg α]
  linarith

private lemma clampPot_ge_of_abs_ge {q M₀ M t : ℝ} (hq : 1 < q) (hM₀ : 2 ≤ M₀) (hM : M₀ ≤ M)
    (ht : M₀ ≤ |t|) : kwongRadialPot q M₀ ≤ clampPot q M t := by
  have hMpos : 0 < M := by linarith
  wlog ht0 : 0 ≤ t generalizing t
  · push Not at ht0
    rw [← clampPot_neg hq hMpos.le]
    exact this (by rwa [abs_neg]) (by linarith)
  rw [abs_of_nonneg ht0] at ht
  have hmono : MonotoneOn (kwongRadialPot q) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun s _ ↦ (kwong_radialPot_hasDerivAt hq s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (kwong_radialPot_hasDerivAt hq s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs1 : 1 < s := by simpa only [interior_Ici, mem_Ioi] using hs
    rw [(kwong_radialPot_hasDerivAt hq s).deriv, kwong_radialNonlin_pos (by linarith)]
    have hpow : s ^ (1 : ℝ) ≤ s ^ q := Real.rpow_le_rpow_of_exponent_le hs1.le hq.le
    rw [Real.rpow_one] at hpow; linarith
  by_cases htM : t ≤ M
  · rw [clampPot_eq_radialPot hq (by rwa [abs_of_nonneg ht0])]
    exact hmono (show 1 ≤ M₀ by linarith) (show 1 ≤ t by linarith) ht
  · push Not at htM
    have hadd : clampPot q M t = clampPot q M M + ∫ s in M..t, clampNonlin q M s := by
      dsimp only [clampPot]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((clampNonlin_continuous hq M).intervalIntegrable 0 M)
        ((clampNonlin_continuous hq M).intervalIntegrable M t)).symm
    have htail : 0 ≤ ∫ s in M..t, clampNonlin q M s := by
      have hnonlin_pos : 0 ≤ kwongRadialNonlin q M := by
        rw [kwong_radialNonlin_pos hMpos]
        have hpow : M ^ (1 : ℝ) ≤ M ^ q := Real.rpow_le_rpow_of_exponent_le (by linarith) hq.le
        rw [Real.rpow_one] at hpow; linarith
      have hcongr : ∫ s in M..t, clampNonlin q M s = ∫ _ in M..t, kwongRadialNonlin q M := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le htM.le] at hs
        simp [clampNonlin, clampVal, min_eq_right hs.1, max_eq_right (by linarith : -M ≤ M)]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      exact mul_nonneg (by linarith) hnonlin_pos
    rw [hadd, clampPot_eq_radialPot hq (by rw [abs_of_pos hMpos])]
    linarith [hmono (show 1 ≤ M₀ by linarith) (show 1 ≤ M by linarith) hM]

/-! ### Singular Volterra Operator and Conjugated Contraction -/

private def extIcc {R : ℝ} (hR : 0 < R) (w : C(Icc (0 : ℝ) R, ℝ)) (t : ℝ) : ℝ :=
  w ⟨max 0 (min t R), ⟨le_max_left _ _, max_le hR.le (min_le_right _ _)⟩⟩

private lemma extIcc_continuous {R : ℝ} (hR : 0 < R) (w : C(Icc (0 : ℝ) R, ℝ)) :
    Continuous (extIcc hR w) :=
  w.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

private lemma extIcc_eq {R : ℝ} (hR : 0 < R) (w : C(Icc (0 : ℝ) R, ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) R) : extIcc hR w t = w ⟨t, ht⟩ := by
  dsimp only [extIcc]
  congr 1; apply Subtype.ext; dsimp only
  rw [min_eq_left ht.2, max_eq_right ht.1]

private def volterraK (n : ℕ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then (∫ t in (0 : ℝ)..s, t ^ n * F t (u t)) / s ^ n else 0

private lemma volterraK_zero (n : ℕ) (F : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    volterraK n F u 0 = 0 := by simp [volterraK]

private lemma volterraK_of_pos {n : ℕ} {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    volterraK n F u s = (∫ t in (0 : ℝ)..s, t ^ n * F t (u t)) / s ^ n := by
  simp only [volterraK, hs, ↓reduceIte]

private lemma volterraK_congr_on {n : ℕ} {F₁ F₂ : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (heq : ∀ t ∈ Icc (0 : ℝ) s, F₁ t (u₁ t) = F₂ t (u₂ t)) :
    volterraK n F₁ u₁ s = volterraK n F₂ u₂ s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [volterraK]
  · rw [volterraK_of_pos hpos, volterraK_of_pos hpos]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hs] at ht
    rw [heq t ht]

private lemma volterraK_abs_le {n : ℕ} {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {s B : ℝ}
    (hs : 0 ≤ s) (hbd : ∀ t ∈ Icc (0 : ℝ) s, |F t (u t)| ≤ B) :
    |volterraK n F u s| ≤ B * s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [volterraK]
  · rw [volterraK_of_pos hpos, abs_div, abs_of_pos (pow_pos hpos n), div_le_iff₀ (pow_pos hpos n)]
    have hint : ‖∫ t in (0 : ℝ)..s, t ^ n * F t (u t)‖ ≤ (s ^ n * B) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hs] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le n)]
      exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 n) (hbd t ⟨ht.1.le, ht.2⟩)
        (abs_nonneg _) (pow_nonneg hs n)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpos] at hint
    linarith

private lemma volterraK_sub_abs_le {n : ℕ} {F₁ F₂ : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ} {s B : ℝ}
    (hs : 0 ≤ s)
    (h1 : Continuous (fun t ↦ t ^ n * F₁ t (u₁ t)))
    (h2 : Continuous (fun t ↦ t ^ n * F₂ t (u₂ t)))
    (hbd : ∀ t ∈ Icc (0 : ℝ) s, |F₁ t (u₁ t) - F₂ t (u₂ t)| ≤ B) :
    |volterraK n F₁ u₁ s - volterraK n F₂ u₂ s| ≤ B * s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [volterraK]
  · rw [volterraK_of_pos hpos, volterraK_of_pos hpos, ← sub_div,
      ← intervalIntegral.integral_sub (h1.intervalIntegrable 0 s) (h2.intervalIntegrable 0 s),
      abs_div, abs_of_pos (pow_pos hpos n), div_le_iff₀ (pow_pos hpos n)]
    have hint : ‖∫ t in (0 : ℝ)..s, (t ^ n * F₁ t (u₁ t) - t ^ n * F₂ t (u₂ t))‖ ≤
        (s ^ n * B) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le hs] at ht
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le n)]
      exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 n) (hbd t ⟨ht.1.le, ht.2⟩)
        (abs_nonneg _) (pow_nonneg hs n)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpos] at hint
    linarith

private lemma volterraK_continuous {n : ℕ} {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hu : Continuous u) :
    Continuous (volterraK n F u) := by
  have hFu : Continuous (fun t ↦ F t (u t)) := hF.comp (continuous_id.prodMk hu)
  have hg : Continuous (fun t ↦ t ^ n * F t (u t)) := (continuous_pow n).mul hFu
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : volterraK n F u =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      simp [volterraK, not_lt.mpr ht.le]
    exact continuousAt_const.congr hev.symm
  · obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.mpr zero_le_one) hFu.abs.continuousOn
    let B : ℝ := |F tM (u tM)| + 1
    have hB : 0 < B := by dsimp only [B]; linarith [abs_nonneg (F tM (u tM))]
    rw [ContinuousAt, volterraK_zero, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < min 1 (ε / B) := lt_min zero_lt_one (div_pos hε hB)
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
    rw [Real.dist_eq, sub_zero]
    rcases le_or_gt t 0 with ht0 | ht0
    · simp [volterraK, not_lt.mpr ht0, hε]
    · have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
      have hbd := volterraK_abs_le (n := n) (F := F) (u := u) (B := B) ht0.le fun r hr ↦
        (htM ⟨hr.1, hr.2.trans ht1⟩).trans (by dsimp only [B]; linarith)
      have htε : t < ε / B := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have hBt : B * t < ε := by rwa [lt_div_iff₀ hB, mul_comm] at htε
      exact hbd.trans_lt hBt
  · have hev : volterraK n F u =ᶠ[𝓝 s]
        fun r ↦ (∫ t in (0 : ℝ)..r, t ^ n * F t (u t)) / r ^ n := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact volterraK_of_pos hr
    have hcont_int : Continuous (fun r ↦ ∫ t in (0 : ℝ)..r, t ^ n * F t (u t)) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0
    exact ((hcont_int.continuousAt).div ((continuous_pow n).continuousAt)
      (pow_pos hs n).ne').congr hev.symm

private lemma volterraK_hasDerivAt {n : ℕ} {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hu : Continuous u) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (volterraK n F u) (F s (u s) - (n : ℝ) * volterraK n F u s / s) s := by
  have hFu : Continuous (fun t ↦ F t (u t)) := hF.comp (continuous_id.prodMk hu)
  have hg : Continuous (fun t ↦ t ^ n * F t (u t)) := (continuous_pow n).mul hFu
  have hev : volterraK n F u =ᶠ[𝓝 s]
      fun r ↦ (∫ t in (0 : ℝ)..r, t ^ n * F t (u t)) / r ^ n := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact volterraK_of_pos hr
  have hd_int : HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..r, t ^ n * F t (u t))
      (s ^ n * F s (u s)) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hd_pow : HasDerivAt (fun r : ℝ ↦ r ^ n) ((n : ℝ) * s ^ (n - 1)) s :=
    hasDerivAt_pow n s
  have hdiv := hd_int.div hd_pow (pow_pos hs n).ne'
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [volterraK_of_pos hs]
  cases n with
  | zero => simp
  | succ k =>
    have hk : s ^ (k + 1) = s ^ k * s := pow_succ s k
    simp only [Nat.add_sub_cancel]
    rw [hk]; field_simp [hs.ne', (pow_pos hs k).ne']

private lemma integral_exp_mul_le {lam s : ℝ} (hlam : 0 < lam) :
    ∫ t in (0 : ℝ)..s, Real.exp (lam * t) ≤ Real.exp (lam * s) / lam := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ Real.exp (lam * t) / lam)
    (f' := fun t ↦ Real.exp (lam * t))
    (fun t _ ↦ by
      have h := (((hasDerivAt_id t).const_mul lam).exp).div_const lam
      refine h.congr_deriv ?_; dsimp only [id_eq]; field_simp [hlam.ne'])
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 s)
  rw [hftc, mul_zero, Real.exp_zero]
  have : 0 < 1 / lam := div_pos zero_lt_one hlam
  linarith

private def volterraMap (n : ℕ) {R : ℝ} (hR : 0 < R) (α L : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (w : C(Icc (0 : ℝ) R, ℝ)) : C(Icc (0 : ℝ) R, ℝ) :=
  let lam : ℝ := L + 2
  let u : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * extIcc hR w t
  have hu : Continuous u :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (extIcc_continuous hR w)
  have hK : Continuous (volterraK n F u) := volterraK_continuous hF hu
  ⟨fun r ↦ Real.exp (-lam * r.val) * (α - ∫ s in (0 : ℝ)..r.val, volterraK n F u s),
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).mul
      (continuous_const.sub ((intervalIntegral.continuous_primitive
        (fun a b ↦ hK.intervalIntegrable a b) 0).comp continuous_subtypeVal)))⟩

private lemma volterraMap_contracting (n : ℕ) {R : ℝ} (hR : 0 < R) (α : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hFlip : ∀ t ∈ Icc (0 : ℝ) R, ∀ x y : ℝ, |F t x - F t y| ≤ L * |x - y|) :
    ContractingWith (1 / 2 : NNReal) (volterraMap n hR α L F hF) := by
  let lam : ℝ := L + 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  let D : ℝ := dist w₁ w₂
  have hD : 0 ≤ D := dist_nonneg
  rw [ContinuousMap.dist_le (by positivity)]
  intro ⟨r, hr0, hrR⟩
  let u₁ : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * extIcc hR w₁ t
  let u₂ : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * extIcc hR w₂ t
  have hu₁ : Continuous u₁ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (extIcc_continuous hR w₁)
  have hu₂ : Continuous u₂ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (extIcc_continuous hR w₂)
  have hK₁ : Continuous (volterraK n F u₁) := volterraK_continuous hF hu₁
  have hK₂ : Continuous (volterraK n F u₂) := volterraK_continuous hF hu₂
  have hg₁ : Continuous (fun t ↦ t ^ n * F t (u₁ t)) :=
    (continuous_pow n).mul (hF.comp (continuous_id.prodMk hu₁))
  have hg₂ : Continuous (fun t ↦ t ^ n * F t (u₂ t)) :=
    (continuous_pow n).mul (hF.comp (continuous_id.prodMk hu₂))
  have hK_diff : ∀ s ∈ Icc (0 : ℝ) r,
      |volterraK n F u₁ s - volterraK n F u₂ s| ≤ (L / lam) * D * Real.exp (lam * s) :=
    fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · rw [volterraK_zero, volterraK_zero, sub_self, abs_zero]; positivity
      · rw [volterraK_of_pos hspos, volterraK_of_pos hspos, ← sub_div,
          ← intervalIntegral.integral_sub (hg₁.intervalIntegrable 0 s) (hg₂.intervalIntegrable 0 s),
          abs_div, abs_of_pos (pow_pos hspos n), div_le_iff₀ (pow_pos hspos n)]
        have hmono : |∫ t in (0 : ℝ)..s, (t ^ n * F t (u₁ t) - t ^ n * F t (u₂ t))| ≤
            ∫ t in (0 : ℝ)..s, s ^ n * (L * D) * Real.exp (lam * t) := by
          calc |∫ t in (0 : ℝ)..s, (t ^ n * F t (u₁ t) - t ^ n * F t (u₂ t))|
              ≤ ∫ t in (0 : ℝ)..s, |t ^ n * F t (u₁ t) - t ^ n * F t (u₂ t)| := by
                simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
                  (f := fun t ↦ t ^ n * F t (u₁ t) - t ^ n * F t (u₂ t)) hs.1
            _ ≤ ∫ t in (0 : ℝ)..s, s ^ n * (L * D) * Real.exp (lam * t) := by
                refine intervalIntegral.integral_mono_on hs.1
                  ((hg₁.sub hg₂).abs.intervalIntegrable 0 s)
                  ((continuous_const.mul (Real.continuous_exp.comp
                    (continuous_const.mul continuous_id))).intervalIntegrable 0 s) fun t ht ↦ ?_
                have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans (hs.2.trans hrR)⟩
                rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht.1 n)]
                have hpt : |u₁ t - u₂ t| ≤ Real.exp (lam * t) * D := by
                  dsimp only [u₁, u₂]
                  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _),
                    extIcc_eq hR w₁ htR, extIcc_eq hR w₂ htR]
                  exact mul_le_mul_of_nonneg_left
                    (ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) ⟨t, htR⟩)
                    (Real.exp_pos _).le
                have hFbd : |F t (u₁ t) - F t (u₂ t)| ≤ L * (Real.exp (lam * t) * D) :=
                  (hFlip t htR _ _).trans (mul_le_mul_of_nonneg_left hpt hL)
                calc t ^ n * |F t (u₁ t) - F t (u₂ t)|
                    ≤ s ^ n * (L * (Real.exp (lam * t) * D)) :=
                      mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 n) hFbd (abs_nonneg _)
                        (pow_nonneg hs.1 n)
                  _ = s ^ n * (L * D) * Real.exp (lam * t) := by ring
        have hstep : ∫ t in (0 : ℝ)..s, s ^ n * (L * D) * Real.exp (lam * t) ≤
            s ^ n * (L * D) * (Real.exp (lam * s) / lam) := by
          rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left (integral_exp_mul_le hlam) (by positivity)
        have heq : s ^ n * (L * D) * (Real.exp (lam * s) / lam) =
            (L / lam) * D * Real.exp (lam * s) * s ^ n := by ring
        linarith
  dsimp only [volterraMap, ContinuousMap.coe_mk]
  rw [Real.dist_eq, ← mul_sub, show (α - ∫ s in (0 : ℝ)..r, volterraK n F u₁ s) -
      (α - ∫ s in (0 : ℝ)..r, volterraK n F u₂ s) =
      ∫ s in (0 : ℝ)..r, (volterraK n F u₂ s - volterraK n F u₁ s) by
    rw [intervalIntegral.integral_sub (hK₂.intervalIntegrable 0 r)
      (hK₁.intervalIntegrable 0 r)]; ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  have hint_r : |∫ s in (0 : ℝ)..r, (volterraK n F u₂ s - volterraK n F u₁ s)| ≤
      (L / lam ^ 2) * D * Real.exp (lam * r) := by
    calc |∫ s in (0 : ℝ)..r, (volterraK n F u₂ s - volterraK n F u₁ s)|
        ≤ ∫ s in (0 : ℝ)..r, |volterraK n F u₂ s - volterraK n F u₁ s| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
            (f := fun s ↦ volterraK n F u₂ s - volterraK n F u₁ s) hr0
      _ ≤ ∫ s in (0 : ℝ)..r, ((L / lam) * D) * Real.exp (lam * s) := by
          refine intervalIntegral.integral_mono_on hr0
            ((hK₂.sub hK₁).abs.intervalIntegrable 0 r)
            ((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 r) fun s hs ↦ ?_
          rw [abs_sub_comm]; exact hK_diff s hs
      _ = ((L / lam) * D) * ∫ s in (0 : ℝ)..r, Real.exp (lam * s) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ((L / lam) * D) * (Real.exp (lam * r) / lam) :=
          mul_le_mul_of_nonneg_left (integral_exp_mul_le hlam) (by positivity)
      _ = (L / lam ^ 2) * D * Real.exp (lam * r) := by field_simp [hlam.ne']
  have hcancel : Real.exp (-lam * r) * Real.exp (lam * r) = 1 := by
    rw [← Real.exp_add]; simp
  have hhalf : L / lam ^ 2 ≤ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hlam)]; dsimp only [lam]; nlinarith
  calc Real.exp (-lam * r) * |∫ s in (0 : ℝ)..r, (volterraK n F u₂ s - volterraK n F u₁ s)|
      ≤ Real.exp (-lam * r) * ((L / lam ^ 2) * D * Real.exp (lam * r)) :=
        mul_le_mul_of_nonneg_left hint_r (Real.exp_pos _).le
    _ = (L / lam ^ 2) * D * (Real.exp (-lam * r) * Real.exp (lam * r)) := by ring
    _ = (L / lam ^ 2) * D := by rw [hcancel, mul_one]
    _ ≤ (1 / 2 : ℝ) * D := mul_le_mul_of_nonneg_right hhalf hD
    _ = ((1 / 2 : NNReal) : ℝ) * D := by norm_num

private lemma volterra_exists_sol (n : ℕ) {R : ℝ} (hR : 0 < R) (α : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hFlip : ∀ t ∈ Icc (0 : ℝ) R, ∀ x y : ℝ, |F t x - F t y| ≤ L * |x - y|) :
    ∃ (u u' : ℝ → ℝ),
      Continuous u ∧ Continuous u' ∧
      u 0 = α ∧ u' 0 = 0 ∧
      (∀ r ∈ Icc (0 : ℝ) R, u r = α - ∫ s in (0 : ℝ)..r, volterraK n F u s) ∧
      (∀ r ∈ Icc (0 : ℝ) R, u' r = -volterraK n F u r) ∧
      (∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt u (u' r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt u' (-F r (u r) - (n : ℝ) * u' r / r) r) := by
  let hC := volterraMap_contracting n hR α hL F hF hFlip
  let wStar : C(Icc (0 : ℝ) R, ℝ) := hC.fixedPoint (volterraMap n hR α L F hF)
  have hfix : volterraMap n hR α L F hF wStar = wStar := hC.fixedPoint_isFixedPt
  let lam : ℝ := L + 2
  let u : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * extIcc hR wStar t
  have hu : Continuous u :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (extIcc_continuous hR wStar)
  have hK : Continuous (volterraK n F u) := volterraK_continuous hF hu
  let u' : ℝ → ℝ := fun r ↦ -volterraK n F u r
  have hu_eq : ∀ r ∈ Icc (0 : ℝ) R, u r = α - ∫ s in (0 : ℝ)..r, volterraK n F u s :=
    fun r hr ↦ by
      have h1 := congrArg (fun f : C(Icc (0 : ℝ) R, ℝ) ↦ f ⟨r, hr⟩) hfix
      dsimp only [volterraMap, ContinuousMap.coe_mk] at h1
      dsimp only [u]
      rw [extIcc_eq hR wStar hr, ← h1, ← mul_assoc, ← Real.exp_add]
      have h0 : lam * r + -(L + 2) * r = 0 := by dsimp only [lam]; ring
      rw [h0, Real.exp_zero, one_mul]
  refine ⟨u, u', hu, hK.neg, ?_, ?_, hu_eq, fun _ _ ↦ rfl, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · simpa using hu_eq 0 ⟨le_rfl, hR.le⟩
  · simp [u', volterraK]
  · have hev : u =ᶠ[𝓝 r] fun t ↦ α - ∫ s in (0 : ℝ)..t, volterraK n F u s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      exact hu_eq t ⟨ht.1.le, ht.2.le⟩
    have hd : HasDerivAt (fun t ↦ α - ∫ s in (0 : ℝ)..t, volterraK n F u s)
        (-volterraK n F u r) r :=
      (intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 0 r)
        (hK.stronglyMeasurableAtFilter _ _) hK.continuousAt).const_sub α
    exact hd.congr_of_eventuallyEq hev
  · exact ((volterraK_hasDerivAt hF hu hr.1).neg).congr_deriv (by dsimp only [u']; ring)

/-- Unified contraction stability estimate on `[0, R]` covering uniqueness, Lipschitz dependence on
`α`, and $C^1$ differentiability in `α`. -/
private lemma volterra_stability {n : ℕ} {R α₁ α₂ L δ : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (F₁ : ℝ → ℝ → ℝ) (hF₁ : Continuous (Function.uncurry F₁))
    (hFlip : ∀ t ∈ Icc (0 : ℝ) R, ∀ x y : ℝ, |F₁ t x - F₁ t y| ≤ L * |x - y|)
    {u₁ u₂ g : ℝ → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hg : Continuous g)
    (hsol₁ : ∀ r ∈ Icc (0 : ℝ) R, u₁ r = α₁ - ∫ s in (0 : ℝ)..r, volterraK n F₁ u₁ s)
    (hsol₂ : ∀ r ∈ Icc (0 : ℝ) R,
      u₂ r = α₂ - ∫ s in (0 : ℝ)..r, volterraK n (fun t _ ↦ g t) u₂ s)
    (hpert : ∀ t ∈ Icc (0 : ℝ) R, |F₁ t (u₂ t) - g t| ≤ δ) :
    (∀ r ∈ Icc (0 : ℝ) R,
      |u₁ r - u₂ r| ≤ 2 * Real.exp ((L + 2) * R) * (|α₁ - α₂| + δ * R ^ 2)) ∧
    (∀ r ∈ Icc (0 : ℝ) R,
      |volterraK n F₁ u₁ r - volterraK n (fun t _ ↦ g t) u₂ r| ≤
        R * (L * (2 * Real.exp ((L + 2) * R) * (|α₁ - α₂| + δ * R ^ 2)) + δ)) := by
  let lam : ℝ := L + 2
  have hlam : 0 < lam := by dsimp only [lam]; linarith
  let hC := volterraMap_contracting n hR α₁ hL F₁ hF₁ hFlip
  let mkW : (u : ℝ → ℝ) → Continuous u → C(Icc (0 : ℝ) R, ℝ) := fun u hu ↦
    ⟨fun r ↦ Real.exp (-lam * r.val) * u r.val,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal)).mul
        (hu.comp continuous_subtypeVal)⟩
  let w₁ := mkW u₁ hu₁
  let w₂ := mkW u₂ hu₂
  have hKeq_mk : ∀ (u : ℝ → ℝ) (hu : Continuous u) (r : ℝ), r ∈ Icc (0 : ℝ) R →
      ∀ s ∈ Icc (0 : ℝ) r,
        volterraK n F₁ (fun t ↦ Real.exp (lam * t) * extIcc hR (mkW u hu) t) s =
          volterraK n F₁ u s := fun u hu r hr s hs ↦
    volterraK_congr_on hs.1 fun t ht ↦ by
      have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans (hs.2.trans hr.2)⟩
      rw [extIcc_eq hR (mkW u hu) htR]
      dsimp only [mkW, ContinuousMap.coe_mk]
      rw [← mul_assoc, ← Real.exp_add]; simp
  have hfix₁ : Function.IsFixedPt (volterraMap n hR α₁ L F₁ hF₁) w₁ := by
    ext ⟨r, hr⟩
    dsimp only [volterraMap, w₁, mkW, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_congr fun s hs ↦
        hKeq_mk u₁ hu₁ r hr s (by rwa [uIcc_of_le hr.1] at hs), ← hsol₁ r hr]
  have hdist_Tw₂ : dist w₂ (volterraMap n hR α₁ L F₁ hF₁ w₂) ≤ |α₁ - α₂| + δ * R ^ 2 := by
    rw [ContinuousMap.dist_le (by positivity)]
    intro ⟨r, hr0, hrR⟩
    have hK₁ : Continuous (volterraK n F₁ u₂) := volterraK_continuous hF₁ hu₂
    have hK₂ : Continuous (volterraK n (fun t _ ↦ g t) u₂) :=
      volterraK_continuous (hg.comp continuous_fst) hu₂
    have hg₁ : Continuous (fun t ↦ t ^ n * F₁ t (u₂ t)) :=
      (continuous_pow n).mul (hF₁.comp (continuous_id.prodMk hu₂))
    have hg₂ : Continuous (fun t ↦ t ^ n * g t) := (continuous_pow n).mul hg
    dsimp only [volterraMap, w₂, mkW, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_congr fun s hs ↦
        hKeq_mk u₂ hu₂ r ⟨hr0, hrR⟩ s (by rwa [uIcc_of_le hr0] at hs),
      hsol₂ r ⟨hr0, hrR⟩, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-lam * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsub_eq : (α₂ - ∫ s in (0 : ℝ)..r, volterraK n (fun t _ ↦ g t) u₂ s) -
        (α₁ - ∫ s in (0 : ℝ)..r, volterraK n F₁ u₂ s) =
        (α₂ - α₁) + ∫ s in (0 : ℝ)..r,
          (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s) := by
      rw [intervalIntegral.integral_sub (hK₁.intervalIntegrable 0 r) (hK₂.intervalIntegrable 0 r)]
      ring
    rw [hsub_eq]
    have hint_bd : |∫ s in (0 : ℝ)..r,
        (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)| ≤ δ * R ^ 2 := by
      have h1 : ‖∫ s in (0 : ℝ)..r,
          (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)‖ ≤ (δ * R) * |r - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le hr0] at hs; rw [Real.norm_eq_abs]
        have hKs := volterraK_sub_abs_le (n := n) (F₁ := F₁) (F₂ := fun t _ ↦ g t)
          (u₁ := u₂) (u₂ := u₂) hs.1.le hg₁ hg₂
          fun t ht ↦ hpert t ⟨ht.1, ht.2.trans (hs.2.trans hrR)⟩
        exact hKs.trans (mul_le_mul_of_nonneg_left (hs.2.trans hrR) hδ)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr0] at h1
      calc |∫ s in (0 : ℝ)..r, (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)|
          ≤ δ * R * r := h1
        _ ≤ δ * R * R := mul_le_mul_of_nonneg_left hrR (by positivity)
        _ = δ * R ^ 2 := by ring
    have htri : |(α₂ - α₁) + ∫ s in (0 : ℝ)..r,
        (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)| ≤ |α₁ - α₂| + δ * R ^ 2 := by
      calc _ ≤ |α₂ - α₁| + |∫ s in (0 : ℝ)..r,
              (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)| := abs_add_le _ _
        _ = |α₁ - α₂| + |∫ s in (0 : ℝ)..r,
              (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)| := by rw [abs_sub_comm]
        _ ≤ |α₁ - α₂| + δ * R ^ 2 := by linarith
    calc Real.exp (-lam * r) * |(α₂ - α₁) + ∫ s in (0 : ℝ)..r,
            (volterraK n F₁ u₂ s - volterraK n (fun t _ ↦ g t) u₂ s)|
        ≤ 1 * (|α₁ - α₂| + δ * R ^ 2) := mul_le_mul hexp1 htri (abs_nonneg _) zero_le_one
      _ = |α₁ - α₂| + δ * R ^ 2 := one_mul _
  have hdist_w : dist w₂ w₁ ≤ 2 * (|α₁ - α₂| + δ * R ^ 2) := by
    have h1 := hC.dist_le_of_fixedPoint w₂ hfix₁
    have hhalf : (1 : ℝ) - ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf, div_div_eq_mul_div, div_one, mul_comm] at h1; linarith
  have hu_bd : ∀ r ∈ Icc (0 : ℝ) R,
      |u₁ r - u₂ r| ≤ 2 * Real.exp (lam * R) * (|α₁ - α₂| + δ * R ^ 2) := fun r hr ↦ by
    have hpt : dist (w₂ ⟨r, hr⟩) (w₁ ⟨r, hr⟩) ≤ 2 * (|α₁ - α₂| + δ * R ^ 2) :=
      (ContinuousMap.dist_apply_le_dist (f := w₂) (g := w₁) ⟨r, hr⟩).trans hdist_w
    dsimp only [w₁, w₂, mkW, ContinuousMap.coe_mk] at hpt
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm] at hpt
    have hcancel : Real.exp (lam * r) * Real.exp (-lam * r) = 1 := by rw [← Real.exp_add]; simp
    have hmul : |u₁ r - u₂ r| ≤ Real.exp (lam * r) * (2 * (|α₁ - α₂| + δ * R ^ 2)) := by
      calc |u₁ r - u₂ r| = Real.exp (lam * r) * (Real.exp (-lam * r) * |u₁ r - u₂ r|) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ Real.exp (lam * r) * (2 * (|α₁ - α₂| + δ * R ^ 2)) :=
            mul_le_mul_of_nonneg_left hpt (Real.exp_pos _).le
    have hexpR : Real.exp (lam * r) ≤ Real.exp (lam * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hlam.le)
    calc |u₁ r - u₂ r|
        ≤ Real.exp (lam * R) * (2 * (|α₁ - α₂| + δ * R ^ 2)) :=
          hmul.trans (mul_le_mul_of_nonneg_right hexpR (by positivity))
      _ = 2 * Real.exp (lam * R) * (|α₁ - α₂| + δ * R ^ 2) := by ring
  refine ⟨hu_bd, fun r hr ↦ ?_⟩
  have hg₁ : Continuous (fun t ↦ t ^ n * F₁ t (u₁ t)) :=
    (continuous_pow n).mul (hF₁.comp (continuous_id.prodMk hu₁))
  have hg₂ : Continuous (fun t ↦ t ^ n * g t) := (continuous_pow n).mul hg
  let B : ℝ := L * (2 * Real.exp (lam * R) * (|α₁ - α₂| + δ * R ^ 2)) + δ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hKs := volterraK_sub_abs_le (n := n) (F₁ := F₁) (F₂ := fun t _ ↦ g t)
    (u₁ := u₁) (u₂ := u₂) (B := B) hr.1 hg₁ hg₂ fun t ht ↦ by
      have htR : t ∈ Icc (0 : ℝ) R := ⟨ht.1, ht.2.trans hr.2⟩
      calc |F₁ t (u₁ t) - g t|
          = |(F₁ t (u₁ t) - F₁ t (u₂ t)) + (F₁ t (u₂ t) - g t)| := by ring_nf
        _ ≤ |F₁ t (u₁ t) - F₁ t (u₂ t)| + |F₁ t (u₂ t) - g t| := abs_add_le _ _
        _ ≤ L * |u₁ t - u₂ t| + δ := add_le_add (hFlip t htR _ _) (hpert t htR)
        _ ≤ L * (2 * Real.exp (lam * R) * (|α₁ - α₂| + δ * R ^ 2)) + δ :=
            add_le_add (mul_le_mul_of_nonneg_left (hu_bd t htR) hL) le_rfl
  calc |volterraK n F₁ u₁ r - volterraK n (fun t _ ↦ g t) u₂ r|
      ≤ B * r := hKs
    _ ≤ B * R := mul_le_mul_of_nonneg_left hr.2 hB
    _ = R * B := mul_comm _ _

/-! ### Global Shooting Solution via Lyapunov Energy Bound -/

private structure ShotSpec (n : ℕ) (q R α : ℝ) where
  u : ℝ → ℝ
  u' : ℝ → ℝ
  hu : Continuous u
  hu' : Continuous u'
  hu0 : u 0 = α
  hu'0 : u' 0 = 0
  hubd : ∀ r ∈ Icc (0 : ℝ) R, |u r| < energyBarrier q |α|
  hvol : ∀ r ∈ Icc (0 : ℝ) R,
    u r = α - ∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ kwongRadialNonlin q) u s
  hvol' : ∀ r ∈ Icc (0 : ℝ) R, u' r = -volterraK n (fun _ ↦ kwongRadialNonlin q) u r
  hdu : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt u (u' r) r
  hdu' : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt u' (-kwongRadialNonlin q (u r) - (n : ℝ) * u' r / r) r

private lemma clamped_sol_exists (n : ℕ) {q R : ℝ} (hq : 1 < q) (hR : 0 < R) (α : ℝ) :
    Nonempty (ShotSpec n q R α) := by
  let M : ℝ := energyBarrier q |α|
  have hM_ge2 : 2 ≤ M := energyBarrier_ge_two q |α|
  have hMpos : 0 < M := by linarith
  have hLnn : 0 ≤ q * M ^ (q - 1) + 1 := by
    have : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hMpos.le _
    nlinarith
  obtain ⟨u, u', hu, hu', hu0, hu'0, hvol, hvol', hdu, hdu'⟩ :=
    volterra_exists_sol n hR α hLnn (fun _ ↦ clampNonlin q M)
      ((clampNonlin_continuous hq M).comp continuous_snd)
      (fun _ _ x y ↦ clampNonlin_lip hq hMpos.le x y)
  let E : ℝ → ℝ := fun r ↦ (u' r) ^ 2 / 2 + clampPot q M (u r)
  have hE_cont : ContinuousOn E (Icc 0 R) :=
    ((hu'.pow 2).div_const 2 |>.add
      ((intervalIntegral.continuous_primitive
        (fun a b ↦ (clampNonlin_continuous hq M).intervalIntegrable a b) 0).comp hu)).continuousOn
  have hE_deriv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt E (-(n : ℝ) * (u' r) ^ 2 / r) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun s ↦ (u' s) ^ 2 / 2)
        (u' r * (-clampNonlin q M (u r) - (n : ℝ) * u' r / r)) r :=
      (((hdu' r hr).pow 2).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ clampPot q M (u s)) (clampNonlin q M (u r) * u' r) r :=
      (clampPot_hasDerivAt hq M (u r)).comp r (hdu r hr)
    exact (h1.add h2).congr_deriv (by ring)
  have hE_anti : AntitoneOn E (Icc 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 R) hE_cont
      (fun r hr ↦ (hE_deriv r (by simpa only [interior_Icc] using hr)).differentiableAt
        |>.differentiableWithinAt) fun r hr ↦ ?_
    have hr' : r ∈ Ioo (0 : ℝ) R := by simpa only [interior_Icc] using hr
    rw [(hE_deriv r hr').deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (sq_nonneg _)) hr'.1.le
  have hubd : ∀ r ∈ Icc (0 : ℝ) R, |u r| < M := fun r hr ↦ by
    by_contra hge; push Not at hge
    have hEr : E r ≤ E 0 := hE_anti ⟨le_rfl, hR.le⟩ hr hr.1
    have hE0 : E 0 = kwongRadialPot q α := by
      dsimp only [E]
      rw [hu0, hu'0, zero_pow two_ne_zero, zero_div, zero_add,
        clampPot_eq_radialPot hq (energyBarrier_gt_of_abs_le le_rfl).le]
    have hEr_ge : kwongRadialPot q M ≤ E r := by
      have h1 := clampPot_ge_of_abs_ge hq hM_ge2 le_rfl hge
      dsimp only [E]; linarith [sq_nonneg (u' r)]
    linarith [radialPot_lt_energyBarrier hq (abs_nonneg α) le_rfl]
  have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) R, clampNonlin q M (u t) = kwongRadialNonlin q (u t) :=
    fun t ht ↦ by simp [clampNonlin, clampVal_eq_self (hubd t ht).le]
  have hK_eq : ∀ s ∈ Icc (0 : ℝ) R,
      volterraK n (fun _ ↦ clampNonlin q M) u s =
        volterraK n (fun _ ↦ kwongRadialNonlin q) u s := fun s hs ↦
    volterraK_congr_on hs.1 fun t ht ↦ hclamp_eq t ⟨ht.1, ht.2.trans hs.2⟩
  refine ⟨⟨u, u', hu, hu', hu0, hu'0, hubd, fun r hr ↦ ?_, fun r hr ↦ ?_, hdu, fun r hr ↦ ?_⟩⟩
  · rw [hvol r hr]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦
      hK_eq s (by rw [uIcc_of_le hr.1] at hs; exact ⟨hs.1, hs.2.trans hr.2⟩)
  · rw [hvol' r hr, hK_eq r hr]
  · rw [← hclamp_eq r ⟨hr.1.le, hr.2.le⟩]; exact hdu' r hr

private def shotSpec (n : ℕ) {q R : ℝ} (hq : 1 < q) (hR : 0 < R) (α : ℝ) :
    ShotSpec n q R α :=
  Classical.choice (clamped_sol_exists n hq hR α)

private lemma clamped_sol_unique {n : ℕ} {q R α : ℝ} (hq : 1 < q) (hR : 0 < R)
    {u₁ u₂ : ℝ → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hsol₁ : ∀ r ∈ Icc (0 : ℝ) R,
      u₁ r = α - ∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ kwongRadialNonlin q) u₁ s)
    (hsol₂ : ∀ r ∈ Icc (0 : ℝ) R,
      u₂ r = α - ∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ kwongRadialNonlin q) u₂ s) :
    ∀ r ∈ Icc (0 : ℝ) R, u₁ r = u₂ r := by
  obtain ⟨r₁, _, hr₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMaxOn
    (nonempty_Icc.mpr hR.le) hu₁.abs.continuousOn
  obtain ⟨r₂, _, hr₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMaxOn
    (nonempty_Icc.mpr hR.le) hu₂.abs.continuousOn
  let M : ℝ := max (max |u₁ r₁| |u₂ r₂|) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLnn : 0 ≤ q * M ^ (q - 1) + 1 := by
    have : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hMpos.le _; nlinarith
  have hc₁ : ∀ r ∈ Icc (0 : ℝ) R,
      u₁ r = α - ∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ clampNonlin q M) u₁ s := fun r hr ↦ by
    rw [hsol₁ r hr]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    refine volterraK_congr_on hs.1 fun t ht ↦ ?_
    have htM : |u₁ t| ≤ M := (hr₁ ⟨ht.1, ht.2.trans (hs.2.trans hr.2)⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _))
    simp [clampNonlin, clampVal_eq_self htM]
  have hpert : ∀ t ∈ Icc (0 : ℝ) R,
      |clampNonlin q M (u₂ t) - kwongRadialNonlin q (u₂ t)| ≤ 0 := fun t ht ↦ by
    have htM : |u₂ t| ≤ M := (hr₂ ht).trans ((le_max_right _ _).trans (le_max_left _ _))
    simp [clampNonlin, clampVal_eq_self htM]
  have hstab := (volterra_stability (n := n) hR hLnn le_rfl (fun _ ↦ clampNonlin q M)
    ((clampNonlin_continuous hq M).comp continuous_snd)
    (fun _ _ x y ↦ clampNonlin_lip hq hMpos.le x y)
    hu₁ hu₂ ((kwong_radialNonlin_continuous hq).comp hu₂) hc₁ hsol₂ hpert).1
  intro r hr
  have h0 := hstab r hr
  simp only [sub_self, abs_zero, zero_mul, add_zero, mul_zero] at h0
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

private lemma shotSpec_agree {n : ℕ} {q R₁ R₂ : ℝ} (hq : 1 < q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr₁ : r ≤ R₁) (hr₂ : r ≤ R₂) :
    (shotSpec n hq hR₁ α).u r = (shotSpec n hq hR₂ α).u r ∧
    (shotSpec n hq hR₁ α).u' r = (shotSpec n hq hR₂ α).u' r := by
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  let s₁ := shotSpec n hq hR₁ α
  let s₂ := shotSpec n hq hR₂ α
  have heq : ∀ t ∈ Icc (0 : ℝ) R, s₁.u t = s₂.u t :=
    clamped_sol_unique hq hR s₁.hu s₂.hu
      (fun t ht ↦ s₁.hvol t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
      (fun t ht ↦ s₂.hvol t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩)
  have hrR : r ∈ Icc (0 : ℝ) R := ⟨hr0, le_min hr₁ hr₂⟩
  refine ⟨heq r hrR, ?_⟩
  rw [s₁.hvol' r ⟨hr0, hr₁⟩, s₂.hvol' r ⟨hr0, hr₂⟩]
  congr 1
  exact volterraK_congr_on hr0 fun t ht ↦ by rw [heq t ⟨ht.1, ht.2.trans hrR.2⟩]

/-- Global radial shooting solution $u(\cdot; \alpha)$ of
$u'' + \frac{n}{r} u' + |u|^{q-1} u - u = 0$ with $u(0) = \alpha, u'(0) = 0$. -/
def kwongRadialShot (n : ℕ) (q α r : ℝ) : ℝ :=
  if hq : 1 < q then (shotSpec n hq (lt_of_lt_of_le zero_lt_one (le_max_right r 1)) α).u r else 0

/-- Derivative $u'(\cdot; \alpha)$ of `kwongRadialShot`. -/
def kwongRadialShotDeriv (n : ℕ) (q α r : ℝ) : ℝ :=
  if hq : 1 < q then (shotSpec n hq (lt_of_lt_of_le zero_lt_one (le_max_right r 1)) α).u' r else 0

private lemma radialShot_eq_spec {n : ℕ} {q R : ℝ} (hq : 1 < q) (hR : 0 < R) (α : ℝ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    kwongRadialShot n q α r = (shotSpec n hq hR α).u r ∧
    kwongRadialShotDeriv n q α r = (shotSpec n hq hR α).u' r := by
  simp only [kwongRadialShot, kwongRadialShotDeriv, hq, ↓reduceDIte]
  exact shotSpec_agree hq _ hR α hr.1 (le_max_left r 1) hr.2

/-- Initial value `kwongRadialShot n q α 0 = α`. -/
theorem kwong_radialShot_zero {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) :
    kwongRadialShot n q α 0 = α := by
  rw [(radialShot_eq_spec hq zero_lt_one α ⟨le_rfl, zero_le_one⟩).1]
  exact (shotSpec n hq zero_lt_one α).hu0

/-- Initial slope `kwongRadialShotDeriv n q α 0 = 0`. -/
theorem kwong_radialShotDeriv_zero {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) :
    kwongRadialShotDeriv n q α 0 = 0 := by
  rw [(radialShot_eq_spec hq zero_lt_one α ⟨le_rfl, zero_le_one⟩).2]
  exact (shotSpec n hq zero_lt_one α).hu'0

/-- Continuity of `kwongRadialShot n q α` on `[0, ∞)`. -/
theorem kwong_radialShot_continuousOn {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) :
    ContinuousOn (kwongRadialShot n q α) (Ici 0) := by
  intro r hr
  let R : ℝ := r + 1
  have hR : 0 < R := by dsimp only [R]; linarith [mem_Ici.mp hr]
  refine ((shotSpec n hq hR α).hu.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
    (radialShot_eq_spec hq hR α ⟨hr, by dsimp only [R]; linarith⟩).1
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show r < R by dsimp only [R]; linarith)),
    self_mem_nhdsWithin] with t ht1 ht0
  exact (radialShot_eq_spec hq hR α ⟨ht0, ht1.le⟩).1

/-- Continuity of `kwongRadialShotDeriv n q α` on `[0, ∞)`. -/
theorem kwong_radialShotDeriv_continuousOn {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) :
    ContinuousOn (kwongRadialShotDeriv n q α) (Ici 0) := by
  intro r hr
  let R : ℝ := r + 1
  have hR : 0 < R := by dsimp only [R]; linarith [mem_Ici.mp hr]
  refine ((shotSpec n hq hR α).hu'.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
    (radialShot_eq_spec hq hR α ⟨hr, by dsimp only [R]; linarith⟩).2
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show r < R by dsimp only [R]; linarith)),
    self_mem_nhdsWithin] with t ht1 ht0
  exact (radialShot_eq_spec hq hR α ⟨ht0, ht1.le⟩).2

/-- First derivative of `kwongRadialShot` on `(0, ∞)`. -/
theorem kwong_radialShot_hasDerivAt {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (kwongRadialShot n q α) (kwongRadialShotDeriv n q α r) r := by
  let R : ℝ := r + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  have hev : kwongRadialShot n q α =ᶠ[𝓝 r] (shotSpec n hq hR α).u := by
    filter_upwards [Ioo_mem_nhds hr (show r < R by dsimp only [R]; linarith)] with t ht
    exact (radialShot_eq_spec hq hR α ⟨ht.1.le, ht.2.le⟩).1
  rw [(radialShot_eq_spec hq hR α ⟨hr.le, by dsimp only [R]; linarith⟩).2]
  exact ((shotSpec n hq hR α).hdu r ⟨hr, by dsimp only [R]; linarith⟩).congr_of_eventuallyEq hev

/-- Second-order ODE for `kwongRadialShotDeriv` on `(0, ∞)`. -/
theorem kwong_radialShotDeriv_hasDerivAt {n : ℕ} {q : ℝ} (hq : 1 < q) (α : ℝ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (kwongRadialShotDeriv n q α)
      (-kwongRadialNonlin q (kwongRadialShot n q α r) -
        (n : ℝ) * kwongRadialShotDeriv n q α r / r) r := by
  let R : ℝ := r + 1
  have hR : 0 < R := by dsimp only [R]; linarith
  have hev : kwongRadialShotDeriv n q α =ᶠ[𝓝 r] (shotSpec n hq hR α).u' := by
    filter_upwards [Ioo_mem_nhds hr (show r < R by dsimp only [R]; linarith)] with t ht
    exact (radialShot_eq_spec hq hR α ⟨ht.1.le, ht.2.le⟩).2
  have hpair := radialShot_eq_spec (n := n) hq hR α ⟨hr.le, by dsimp only [R]; linarith⟩
  rw [hpair.1, hpair.2]
  exact ((shotSpec n hq hR α).hdu' r ⟨hr, by dsimp only [R]; linarith⟩).congr_of_eventuallyEq hev

/-- Uniqueness: every $C^2$ radial solution on $[0, \infty)$ with $u'(0) = 0$ coincides with
`kwongRadialShot n q (u 0)` and its derivative coincides with `kwongRadialShotDeriv n q (u 0)`. -/
theorem kwong_radialShot_eq_of_contDiff {n : ℕ} {q : ℝ} (hq : 1 < q) {u : ℝ → ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hu_d0 : deriv u 0 = 0)
    (hu_ode : ∀ r : ℝ, 0 < r →
      deriv (deriv u) r + (n : ℝ) * deriv u r / r + kwongRadialNonlin q (u r) = 0) :
    ∀ r : ℝ, 0 ≤ r →
      u r = kwongRadialShot n q (u 0) r ∧ deriv u r = kwongRadialShotDeriv n q (u 0) r := by
  have hdu_cd : ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp hu_cd).2.2
  have hdu_eq : ∀ s : ℝ, 0 ≤ s → deriv u s = -volterraK n (fun _ ↦ kwongRadialNonlin q) u s := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hspos
    · simp [hu_d0, volterraK]
    · have hH_cont : ContinuousOn (fun t : ℝ ↦ t ^ n * deriv u t) (Icc 0 s) :=
        ((continuous_pow n).mul hdu_cd.continuous).continuousOn
      have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) s,
          HasDerivAt (fun r : ℝ ↦ r ^ n * deriv u r) (-t ^ n * kwongRadialNonlin q (u t)) t :=
        fun t ht ↦ by
          have hd1 := hasDerivAt_pow n t
          have hd2 : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
            (hdu_cd.differentiable one_ne_zero t).hasDerivAt
          refine (hd1.mul hd2).congr_deriv ?_
          have hode := hu_ode t ht.1
          cases n with
          | zero => simp at hode ⊢; linarith
          | succ k =>
            have hpow : t ^ (k + 1) = t ^ k * t := pow_succ t k
            simp only [Nat.add_sub_cancel]
            have hdiv : (k + 1 : ℝ) * deriv u t / t * t = (k + 1 : ℝ) * deriv u t :=
              div_mul_cancel₀ _ ht.1.ne'
            have hode' : deriv (deriv u) t * t + (k + 1 : ℝ) * deriv u t +
                kwongRadialNonlin q (u t) * t = 0 := by
              have hmul := congrArg (· * t) hode
              push_cast at hmul; nlinarith [hdiv]
            have hmulk := congrArg (t ^ k * ·) hode'
            rw [hpow]; push_cast; linarith
      have hint : IntervalIntegrable (fun t : ℝ ↦ -t ^ n * kwongRadialNonlin q (u t))
          volume 0 s :=
        (((continuous_pow n).neg).mul
          ((kwong_radialNonlin_continuous hq).comp hu_cd.continuous)).intervalIntegrable 0 s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hH_cont hH_deriv hint
      have h0 : (0 : ℝ) ^ n * deriv u 0 = 0 := by rw [hu_d0, mul_zero]
      rw [h0, sub_zero] at hftc
      have hneg : ∫ t in (0 : ℝ)..s, (-t ^ n * kwongRadialNonlin q (u t)) =
          -(∫ t in (0 : ℝ)..s, t ^ n * kwongRadialNonlin q (u t)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hneg] at hftc
      rw [volterraK_of_pos hspos, ← neg_div, eq_div_iff (pow_pos hspos n).ne']
      linarith
  have hu_vol : ∀ r : ℝ, 0 ≤ r →
      u r = u 0 - ∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ kwongRadialNonlin q) u s := by
    intro r hr
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      hu_cd.continuous.continuousOn
      (fun s _ ↦ (hu_cd.differentiable (by norm_num) s).hasDerivAt)
      (hdu_cd.continuous.intervalIntegrable 0 r)
    have hcongr : ∫ s in (0 : ℝ)..r, deriv u s =
        -(∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ kwongRadialNonlin q) u s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr] at hs
      exact hdu_eq s hs.1
    linarith
  intro r hr
  let R : ℝ := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  let s0 := shotSpec n hq hR (u 0)
  have heq : ∀ t ∈ Icc (0 : ℝ) R, u t = s0.u t :=
    clamped_sol_unique hq hR hu_cd.continuous s0.hu (fun t ht ↦ hu_vol t ht.1) s0.hvol
  have hpair := radialShot_eq_spec (n := n) hq hR (u 0) ⟨hr, le_max_left r 1⟩
  refine ⟨by rw [hpair.1]; exact heq r ⟨hr, le_max_left r 1⟩, ?_⟩
  rw [hpair.2, hdu_eq r hr, s0.hvol' r ⟨hr, le_max_left r 1⟩]
  congr 1
  exact volterraK_congr_on hr fun t ht ↦ by rw [heq t ⟨ht.1, ht.2.trans (le_max_left r 1)⟩]

/-- Local uniform Lipschitz continuous dependence of `(kwongRadialShot, kwongRadialShotDeriv)`
on the initial value `α`. -/
theorem kwong_radialShot_lipschitz {n : ℕ} {q : ℝ} (hq : 1 < q) (A R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ α₁ α₂ : ℝ, |α₁| ≤ A → |α₂| ≤ A → ∀ r ∈ Icc (0 : ℝ) R,
      |kwongRadialShot n q α₁ r - kwongRadialShot n q α₂ r| ≤ C * |α₁ - α₂| ∧
      |kwongRadialShotDeriv n q α₁ r - kwongRadialShotDeriv n q α₂ r| ≤ C * |α₁ - α₂| := by
  let M : ℝ := energyBarrier q A
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) (energyBarrier_ge_two q A)
  let L : ℝ := q * M ^ (q - 1) + 1
  have hLnn : 0 ≤ L := by
    have : 0 ≤ M ^ (q - 1) := Real.rpow_nonneg hMpos.le _; dsimp only [L]; nlinarith
  let C₀ : ℝ := 2 * Real.exp ((L + 2) * R)
  let C : ℝ := max C₀ (R * L * C₀ + 1)
  have hC : 0 < C := lt_of_lt_of_le (by dsimp only [C₀]; positivity) (le_max_left _ _)
  refine ⟨C, hC, fun α₁ α₂ hα₁ hα₂ ↦ ?_⟩
  let s₁ := shotSpec n hq hR α₁
  let s₂ := shotSpec n hq hR α₂
  have hM₁ : energyBarrier q |α₁| ≤ M := energyBarrier_mono hq (abs_nonneg _) hα₁
  have hM₂ : energyBarrier q |α₂| ≤ M := energyBarrier_mono hq (abs_nonneg _) hα₂
  have hK₁_eq : ∀ s ∈ Icc (0 : ℝ) R,
      volterraK n (fun _ ↦ clampNonlin q M) s₁.u s =
        volterraK n (fun _ ↦ kwongRadialNonlin q) s₁.u s := fun s hs ↦
    volterraK_congr_on hs.1 fun t ht ↦ by
      have htM : |s₁.u t| ≤ M := (s₁.hubd t ⟨ht.1, ht.2.trans hs.2⟩).le.trans hM₁
      simp [clampNonlin, clampVal_eq_self htM]
  have hc₁ : ∀ r ∈ Icc (0 : ℝ) R,
      s₁.u r = α₁ - ∫ s in (0 : ℝ)..r, volterraK n (fun _ ↦ clampNonlin q M) s₁.u s :=
    fun r hr ↦ by
      rw [s₁.hvol r hr]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      exact (hK₁_eq s ⟨hs.1, hs.2.trans hr.2⟩).symm
  have hpert : ∀ t ∈ Icc (0 : ℝ) R,
      |clampNonlin q M (s₂.u t) - kwongRadialNonlin q (s₂.u t)| ≤ 0 := fun t ht ↦ by
    have htM : |s₂.u t| ≤ M := (s₂.hubd t ht).le.trans hM₂
    simp [clampNonlin, clampVal_eq_self htM]
  have hstab := volterra_stability (n := n) hR hLnn le_rfl (fun _ ↦ clampNonlin q M)
    ((clampNonlin_continuous hq M).comp continuous_snd)
    (fun _ _ x y ↦ clampNonlin_lip hq hMpos.le x y)
    s₁.hu s₂.hu ((kwong_radialNonlin_continuous hq).comp s₂.hu) hc₁ s₂.hvol hpert
  intro r hr
  have hp₁ := radialShot_eq_spec (n := n) hq hR α₁ hr
  have hp₂ := radialShot_eq_spec (n := n) hq hR α₂ hr
  rw [hp₁.1, hp₂.1, hp₁.2, hp₂.2]
  have h1 := hstab.1 r hr
  have h2 := hstab.2 r hr
  simp only [zero_mul, add_zero] at h1 h2
  rw [hK₁_eq r hr] at h2
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ _) (abs_nonneg _))
  · rw [s₁.hvol' r hr, s₂.hvol' r hr, neg_sub_neg, abs_sub_comm]
    calc |volterraK n (fun _ ↦ kwongRadialNonlin q) s₁.u r -
            volterraK n (fun _ ↦ kwongRadialNonlin q) s₂.u r|
        ≤ R * (L * (C₀ * |α₁ - α₂|)) := h2
      _ = (R * L * C₀) * |α₁ - α₂| := by ring
      _ ≤ (R * L * C₀ + 1) * |α₁ - α₂| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ C * |α₁ - α₂| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

/-! ### Global Linearized Variation $v = \partial_\alpha u$ -/

private structure VarSpec (n : ℕ) {q R : ℝ} (hq : 1 < q) (hR : 0 < R) (α₀ : ℝ) where
  v : ℝ → ℝ
  v' : ℝ → ℝ
  hv : Continuous v
  hv' : Continuous v'
  hv0 : v 0 = 1
  hv'0 : v' 0 = 0
  hvol : ∀ r ∈ Icc (0 : ℝ) R,
    v r = 1 - ∫ s in (0 : ℝ)..r,
      volterraK n (fun t w ↦ kwongRadialNonlinDeriv q ((shotSpec n hq hR α₀).u t) * w) v s
  hvol' : ∀ r ∈ Icc (0 : ℝ) R,
    v' r = -volterraK n
      (fun t w ↦ kwongRadialNonlinDeriv q ((shotSpec n hq hR α₀).u t) * w) v r
  hdv : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt v (v' r) r
  hdv' : ∀ r ∈ Ioo (0 : ℝ) R,
    HasDerivAt v'
      (-kwongRadialNonlinDeriv q ((shotSpec n hq hR α₀).u r) * v r - (n : ℝ) * v' r / r) r

private lemma linear_var_exists (n : ℕ) {q R : ℝ} (hq : 1 < q) (hR : 0 < R) (α₀ : ℝ) :
    Nonempty (VarSpec n hq hR α₀) := by
  let a : ℝ → ℝ := fun t ↦ kwongRadialNonlinDeriv q ((shotSpec n hq hR α₀).u t)
  have ha_cont : Continuous a :=
    (kwong_radialNonlinDeriv_continuous hq).comp (shotSpec n hq hR α₀).hu
  obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMaxOn
    (nonempty_Icc.mpr hR.le) ha_cont.abs.continuousOn
  obtain ⟨v, v', hv, hv', hv0, hv'0, hvol, hvol', hdv, hdv'⟩ :=
    volterra_exists_sol n hR 1 (abs_nonneg (a tM)) (fun t w ↦ a t * w)
      ((ha_cont.comp continuous_fst).mul continuous_snd)
      fun t ht x y ↦ by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (htM ht) (abs_nonneg _)
  exact ⟨⟨v, v', hv, hv', hv0, hv'0, hvol, hvol', hdv,
    fun r hr ↦ (hdv' r hr).congr_deriv (by ring)⟩⟩

private noncomputable def varSpec (n : ℕ) {q R : ℝ} (hq : 1 < q) (hR : 0 < R) (α₀ : ℝ) :
    VarSpec n hq hR α₀ :=
  Classical.choice (linear_var_exists n hq hR α₀)

private lemma varSpec_agree {n : ℕ} {q R₁ R₂ : ℝ} (hq : 1 < q) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (α₀ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr₁ : r ≤ R₁) (hr₂ : r ≤ R₂) :
    (varSpec n hq hR₁ α₀).v r = (varSpec n hq hR₂ α₀).v r ∧
    (varSpec n hq hR₁ α₀).v' r = (varSpec n hq hR₂ α₀).v' r := by
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  let p₁ := varSpec n hq hR₁ α₀
  let p₂ := varSpec n hq hR₂ α₀
  let a : ℝ → ℝ := fun t ↦ kwongRadialNonlinDeriv q ((shotSpec n hq hR₁ α₀).u t)
  have ha_cont : Continuous a :=
    (kwong_radialNonlinDeriv_continuous hq).comp (shotSpec n hq hR₁ α₀).hu
  obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMaxOn
    (nonempty_Icc.mpr hR.le) ha_cont.abs.continuousOn
  have ha_eq : ∀ t ∈ Icc (0 : ℝ) R,
      kwongRadialNonlinDeriv q ((shotSpec n hq hR₂ α₀).u t) = a t := fun t ht ↦ by
    dsimp only [a]
    rw [(shotSpec_agree hq hR₁ hR₂ α₀ ht.1 (ht.2.trans (min_le_left _ _))
      (ht.2.trans (min_le_right _ _))).1]
  have hK₂_eq : ∀ s ∈ Icc (0 : ℝ) R,
      volterraK n (fun t w ↦ kwongRadialNonlinDeriv q ((shotSpec n hq hR₂ α₀).u t) * w) p₂.v s =
        volterraK n (fun t _ ↦ a t * p₂.v t) p₂.v s := fun s hs ↦
    volterraK_congr_on hs.1 fun t ht ↦ by rw [ha_eq t ⟨ht.1, ht.2.trans hs.2⟩]
  have hsol₂ : ∀ t ∈ Icc (0 : ℝ) R,
      p₂.v t = 1 - ∫ s in (0 : ℝ)..t, volterraK n (fun τ _ ↦ a τ * p₂.v τ) p₂.v s :=
    fun t ht ↦ by
      rw [p₂.hvol t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      exact hK₂_eq s ⟨hs.1, hs.2.trans ht.2⟩
  have hstab := volterra_stability (n := n) hR (abs_nonneg (a tM)) le_rfl (fun t w ↦ a t * w)
    ((ha_cont.comp continuous_fst).mul continuous_snd)
    (fun t ht x y ↦ by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (htM ht) (abs_nonneg _))
    p₁.hv p₂.hv (ha_cont.mul p₂.hv)
    (fun t ht ↦ p₁.hvol t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
    hsol₂ (fun _ _ ↦ by simp)
  have hrR : r ∈ Icc (0 : ℝ) R := ⟨hr0, le_min hr₁ hr₂⟩
  have h1 := hstab.1 r hrR
  have h2 := hstab.2 r hrR
  simp only [sub_self, abs_zero, zero_mul, add_zero, mul_zero] at h1 h2
  refine ⟨sub_eq_zero.mp (abs_nonpos_iff.mp h1), ?_⟩
  rw [p₁.hvol' r ⟨hr0, hr₁⟩, p₂.hvol' r ⟨hr0, hr₂⟩, hK₂_eq r hrR]
  congr 1; exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)

/-- Existence of the global linearized variation $(v, v') = (\partial_\alpha u, \partial_\alpha u')$
solving $v'' + \frac{n}{r} v' + f'(u(r; \alpha_0)) v = 0$, $v(0) = 1$, $v'(0) = 0$. -/
theorem kwong_radialShot_exists_variation {n : ℕ} {q : ℝ} (hq : 1 < q) (α₀ : ℝ) :
    ∃ (v v' : ℝ → ℝ),
      v 0 = 1 ∧ v' 0 = 0 ∧
      ContinuousOn v (Ici 0) ∧ ContinuousOn v' (Ici 0) ∧
      (∀ r : ℝ, 0 < r → HasDerivAt v (v' r) r) ∧
      (∀ r : ℝ, 0 < r →
        HasDerivAt v'
          (-kwongRadialNonlinDeriv q (kwongRadialShot n q α₀ r) * v r - (n : ℝ) * v' r / r) r) ∧
      (∀ r : ℝ, 0 ≤ r →
        HasDerivAt (fun α ↦ kwongRadialShot n q α r) (v r) α₀ ∧
        HasDerivAt (fun α ↦ kwongRadialShotDeriv n q α r) (v' r) α₀) := by
  let v : ℝ → ℝ := fun r ↦ (varSpec n hq (lt_of_lt_of_le zero_lt_one (le_max_right r 1)) α₀).v r
  let v' : ℝ → ℝ := fun r ↦ (varSpec n hq (lt_of_lt_of_le zero_lt_one (le_max_right r 1)) α₀).v' r
  have hv_eq : ∀ {R : ℝ} (hR : 0 < R) {r : ℝ}, r ∈ Icc (0 : ℝ) R →
      v r = (varSpec n hq hR α₀).v r ∧ v' r = (varSpec n hq hR α₀).v' r := fun {_} hR {_} hr ↦
    varSpec_agree hq _ hR α₀ hr.1 (le_max_left _ 1) hr.2
  refine ⟨v, v', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hv_eq zero_lt_one ⟨le_rfl, zero_le_one⟩).1]; exact (varSpec n hq zero_lt_one α₀).hv0
  · rw [(hv_eq zero_lt_one ⟨le_rfl, zero_le_one⟩).2]; exact (varSpec n hq zero_lt_one α₀).hv'0
  · intro r hr
    let R : ℝ := r + 1
    have hR : 0 < R := by dsimp only [R]; linarith [mem_Ici.mp hr]
    refine ((varSpec n hq hR α₀).hv.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
      (hv_eq hR ⟨hr, by dsimp only [R]; linarith⟩).1
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show r < R by dsimp only [R]; linarith)),
      self_mem_nhdsWithin] with t ht1 ht0
    exact (hv_eq hR ⟨ht0, ht1.le⟩).1
  · intro r hr
    let R : ℝ := r + 1
    have hR : 0 < R := by dsimp only [R]; linarith [mem_Ici.mp hr]
    refine ((varSpec n hq hR α₀).hv'.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
      (hv_eq hR ⟨hr, by dsimp only [R]; linarith⟩).2
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show r < R by dsimp only [R]; linarith)),
      self_mem_nhdsWithin] with t ht1 ht0
    exact (hv_eq hR ⟨ht0, ht1.le⟩).2
  · intro r hr
    let R : ℝ := r + 1
    have hR : 0 < R := by dsimp only [R]; linarith
    have hev : v =ᶠ[𝓝 r] (varSpec n hq hR α₀).v := by
      filter_upwards [Ioo_mem_nhds hr (show r < R by dsimp only [R]; linarith)] with t ht
      exact (hv_eq hR ⟨ht.1.le, ht.2.le⟩).1
    rw [(hv_eq hR ⟨hr.le, by dsimp only [R]; linarith⟩).2]
    exact ((varSpec n hq hR α₀).hdv r ⟨hr, by dsimp only [R]; linarith⟩).congr_of_eventuallyEq hev
  · intro r hr
    let R : ℝ := r + 1
    have hR : 0 < R := by dsimp only [R]; linarith
    have hev : v' =ᶠ[𝓝 r] (varSpec n hq hR α₀).v' := by
      filter_upwards [Ioo_mem_nhds hr (show r < R by dsimp only [R]; linarith)] with t ht
      exact (hv_eq hR ⟨ht.1.le, ht.2.le⟩).2
    have hp := hv_eq hR ⟨hr.le, by dsimp only [R]; linarith⟩
    have hu := (radialShot_eq_spec (n := n) hq hR α₀ ⟨hr.le, by dsimp only [R]; linarith⟩).1
    rw [hp.1, hp.2, hu]
    exact ((varSpec n hq hR α₀).hdv' r ⟨hr, by dsimp only [R]; linarith⟩).congr_of_eventuallyEq hev
  · intro r hr
    let R : ℝ := max r 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
    have hrR : r ∈ Icc (0 : ℝ) R := ⟨hr, le_max_left r 1⟩
    let A : ℝ := |α₀| + 1
    obtain ⟨C_lip, hC_lip, hlip⟩ := kwong_radialShot_lipschitz (n := n) hq A R hR
    let s₀ := shotSpec n hq hR α₀
    let p₀ := varSpec n hq hR α₀
    let a : ℝ → ℝ := fun t ↦ kwongRadialNonlinDeriv q (s₀.u t)
    have ha_cont : Continuous a := (kwong_radialNonlinDeriv_continuous hq).comp s₀.hu
    obtain ⟨tM, _, htM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_isMaxOn
      (nonempty_Icc.mpr hR.le) ha_cont.abs.continuousOn
    let L : ℝ := |a tM|; have hL : 0 ≤ L := abs_nonneg _
    let M : ℝ := energyBarrier q A
    have huc : UniformContinuousOn (kwongRadialNonlinDeriv q) (Icc (-M) M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (kwong_radialNonlinDeriv_continuous hq).continuousOn
    have hdiff_bound : ∀ ε > 0, ∃ η > 0, ∀ α : ℝ, α ≠ α₀ → |α - α₀| < η →
        |(kwongRadialShot n q α r - kwongRadialShot n q α₀ r) / (α - α₀) - v r| < ε ∧
        |(kwongRadialShotDeriv n q α r - kwongRadialShotDeriv n q α₀ r) /
            (α - α₀) - v' r| < ε := by
      intro ε hε
      let K1 : ℝ := 2 * Real.exp ((L + 2) * R) * R ^ 2 + 1
      let K2 : ℝ := R * (L * (2 * Real.exp ((L + 2) * R) * R ^ 2) + 1) + 1
      let Kmax : ℝ := max K1 K2
      have hKmax : 0 < Kmax := lt_of_lt_of_le (by dsimp only [K1]; positivity) (le_max_left _ _)
      let ε₁ : ℝ := ε / (2 * Kmax * C_lip); have hε₁ : 0 < ε₁ := by positivity
      obtain ⟨δu, hδu, hδu_prop⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
      let η : ℝ := min 1 (δu / C_lip)
      refine ⟨η, by positivity, fun α hne hαη ↦ ?_⟩
      have hα1 : |α - α₀| < 1 := lt_of_lt_of_le hαη (min_le_left _ _)
      have hαA : |α| ≤ A := by
        have htri : |α| ≤ |α - α₀| + |α₀| := by simpa using abs_add_le (α - α₀) α₀
        dsimp only [A]; linarith
      have hα₀A : |α₀| ≤ A := by dsimp only [A]; linarith
      let sα := shotSpec n hq hR α; let h : ℝ := α - α₀; have hh : h ≠ 0 := sub_ne_zero.mpr hne
      let w_h : ℝ → ℝ := fun t ↦ (sα.u t - s₀.u t) / h
      let g_h : ℝ → ℝ := fun t ↦
        (kwongRadialNonlin q (sα.u t) - kwongRadialNonlin q (s₀.u t)) / h
      have hw_cont : Continuous w_h := (sα.hu.sub s₀.hu).div_const h
      have hg_cont : Continuous g_h :=
        (((kwong_radialNonlin_continuous hq).comp sα.hu).sub
          ((kwong_radialNonlin_continuous hq).comp s₀.hu)).div_const h
      have hK_lin : ∀ s ∈ Icc (0 : ℝ) R, volterraK n (fun t _ ↦ g_h t) w_h s =
            (volterraK n (fun _ ↦ kwongRadialNonlin q) sα.u s -
              volterraK n (fun _ ↦ kwongRadialNonlin q) s₀.u s) / h := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hpos
        · simp [volterraK]
        · rw [volterraK_of_pos hpos, volterraK_of_pos hpos, volterraK_of_pos hpos]
          have hsub : (∫ t in (0 : ℝ)..s, t ^ n * g_h t) =
              ((∫ t in (0 : ℝ)..s, t ^ n * kwongRadialNonlin q (sα.u t)) -
                ∫ t in (0 : ℝ)..s, t ^ n * kwongRadialNonlin q (s₀.u t)) / h := by
            have hcα : Continuous (fun t ↦ t ^ n * kwongRadialNonlin q (sα.u t)) :=
              (continuous_pow n).mul ((kwong_radialNonlin_continuous hq).comp sα.hu)
            have hc₀ : Continuous (fun t ↦ t ^ n * kwongRadialNonlin q (s₀.u t)) :=
              (continuous_pow n).mul ((kwong_radialNonlin_continuous hq).comp s₀.hu)
            rw [← intervalIntegral.integral_sub (hcα.intervalIntegrable 0 s)
              (hc₀.intervalIntegrable 0 s), ← intervalIntegral.integral_div]
            exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [g_h]; ring
          rw [hsub]; ring
      have hsol_h : ∀ t ∈ Icc (0 : ℝ) R,
          w_h t = 1 - ∫ s in (0 : ℝ)..t, volterraK n (fun τ _ ↦ g_h τ) w_h s := fun t ht ↦ by
        have hFc : Continuous (Function.uncurry (fun (_ : ℝ) ↦ kwongRadialNonlin q)) :=
          (kwong_radialNonlin_continuous hq).comp continuous_snd
        have hcKα := volterraK_continuous (n := n) hFc sα.hu
        have hcK₀ := volterraK_continuous (n := n) hFc s₀.hu
        have hcongr : ∫ s in (0 : ℝ)..t, volterraK n (fun τ _ ↦ g_h τ) w_h s =
            ((∫ s in (0 : ℝ)..t, volterraK n (fun _ ↦ kwongRadialNonlin q) sα.u s) -
              ∫ s in (0 : ℝ)..t, volterraK n (fun _ ↦ kwongRadialNonlin q) s₀.u s) / h := by
          rw [← intervalIntegral.integral_sub (hcKα.intervalIntegrable 0 t)
            (hcK₀.intervalIntegrable 0 t), ← intervalIntegral.integral_div]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs; exact hK_lin s ⟨hs.1, hs.2.trans ht.2⟩
        rw [hcongr]; dsimp only [w_h]; rw [sα.hvol t ht, s₀.hvol t ht]
        dsimp only [h]; field_simp [hh]; ring
      have hpert : ∀ t ∈ Icc (0 : ℝ) R, |a t * w_h t - g_h t| ≤ ε₁ * C_lip := fun t ht ↦ by
        have hdiff_u : |sα.u t - s₀.u t| ≤ C_lip * |h| := by
          have h1 := (hlip α α₀ hαA hα₀A t ht).1
          rwa [(radialShot_eq_spec hq hR α ht).1, (radialShot_eq_spec hq hR α₀ ht).1] at h1
        have hw_bd : |w_h t| ≤ C_lip := by
          dsimp only [w_h]; rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]; exact hdiff_u
        have hdist_lt : |sα.u t - s₀.u t| < δu := by
          have h1 : |h| < δu / C_lip := lt_of_lt_of_le hαη (min_le_right _ _)
          exact hdiff_u.trans_lt (by rwa [lt_div_iff₀ hC_lip, mul_comm] at h1)
        have huαM : |sα.u t| ≤ M :=
          (sα.hubd t ht).le.trans (energyBarrier_mono hq (abs_nonneg _) hαA)
        have hu₀M : |s₀.u t| ≤ M :=
          (s₀.hubd t ht).le.trans (energyBarrier_mono hq (abs_nonneg _) hα₀A)
        obtain ⟨ξ, hξ, hmv⟩ := radialNonlin_mvt hq (sα.u t) (s₀.u t)
        have hξM : |ξ| ≤ M := abs_le.mpr
          ⟨le_trans (le_min (abs_le.mp huαM).1 (abs_le.mp hu₀M).1) hξ.1,
           le_trans hξ.2 (max_le (abs_le.mp huαM).2 (abs_le.mp hu₀M).2)⟩
        have hξ_dist : dist ξ (s₀.u t) < δu := by
          rw [Real.dist_eq]
          have hle : |ξ - s₀.u t| ≤ |sα.u t - s₀.u t| := by
            rcases le_total (sα.u t) (s₀.u t) with hle' | hle'
            · rw [min_eq_left hle', max_eq_right hle'] at hξ
              rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith)]; linarith [hξ.1]
            · rw [min_eq_right hle', max_eq_left hle'] at hξ
              rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith)]; linarith [hξ.2]
          exact hle.trans_lt hdist_lt
        have hf'_diff : |kwongRadialNonlinDeriv q ξ - a t| < ε₁ := by
          simpa only [Real.dist_eq, a] using hδu_prop ξ (abs_le.mp hξM) (s₀.u t)
            (abs_le.mp hu₀M) hξ_dist
        have hdiff_eq : a t * w_h t - g_h t = (a t - kwongRadialNonlinDeriv q ξ) * w_h t := by
          dsimp only [w_h, g_h]; rw [hmv]; ring
        rw [hdiff_eq, abs_mul, abs_sub_comm]
        exact mul_le_mul hf'_diff.le hw_bd (abs_nonneg _) hε₁.le
      have hstab := volterra_stability (n := n) hR hL (by positivity : 0 ≤ ε₁ * C_lip)
        (fun t w ↦ a t * w) ((ha_cont.comp continuous_fst).mul continuous_snd)
        (fun t ht x y ↦ by
          rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (htM ht) (abs_nonneg _))
        p₀.hv hw_cont hg_cont p₀.hvol hsol_h hpert
      have h1 := hstab.1 r hrR; have h2 := hstab.2 r hrR
      simp only [sub_self, abs_zero, zero_add] at h1 h2
      rw [show (kwongRadialShot n q α r - kwongRadialShot n q α₀ r) / (α - α₀) = w_h r by
            rw [(radialShot_eq_spec hq hR α hrR).1, (radialShot_eq_spec hq hR α₀ hrR).1],
          show (kwongRadialShotDeriv n q α r - kwongRadialShotDeriv n q α₀ r) / (α - α₀) =
              -volterraK n (fun τ _ ↦ g_h τ) w_h r by
            rw [(radialShot_eq_spec hq hR α hrR).2, (radialShot_eq_spec hq hR α₀ hrR).2,
              sα.hvol' r hrR, s₀.hvol' r hrR, hK_lin r hrR]; dsimp only [h]; ring,
          (hv_eq hR hrR).1, (hv_eq hR hrR).2, p₀.hvol' r hrR]
      have hε1_prod : Kmax * (ε₁ * C_lip) = ε / 2 := by
        dsimp only [ε₁]; field_simp [hKmax.ne', hC_lip.ne']
      refine ⟨?_, ?_⟩
      · rw [abs_sub_comm]
        have hle1 : 2 * Real.exp ((L + 2) * R) * (ε₁ * C_lip * R ^ 2) ≤ Kmax * (ε₁ * C_lip) := by
          rw [show 2 * Real.exp ((L + 2) * R) * (ε₁ * C_lip * R ^ 2) =
            (2 * Real.exp ((L + 2) * R) * R ^ 2) * (ε₁ * C_lip) by ring]
          exact mul_le_mul_of_nonneg_right ((by dsimp only [K1]; linarith :
            2 * Real.exp ((L + 2) * R) * R ^ 2 ≤ K1).trans (le_max_left _ _)) (by positivity)
        linarith
      · rw [neg_sub_neg]
        have hle2 : R * (L * (2 * Real.exp ((L + 2) * R) * (ε₁ * C_lip * R ^ 2)) + ε₁ * C_lip) ≤
            Kmax * (ε₁ * C_lip) := by
          rw [show R * (L * (2 * Real.exp ((L + 2) * R) * (ε₁ * C_lip * R ^ 2)) + ε₁ * C_lip) =
            (R * (L * (2 * Real.exp ((L + 2) * R) * R ^ 2) + 1)) * (ε₁ * C_lip) by ring]
          exact mul_le_mul_of_nonneg_right ((by dsimp only [K2]; linarith :
            R * (L * (2 * Real.exp ((L + 2) * R) * R ^ 2) + 1) ≤ K2).trans (le_max_right _ _))
            (by positivity)
        linarith
    have hslope : ∀ (f : ℝ → ℝ) (y : ℝ), (∀ ε > 0, ∃ η > 0, ∀ α : ℝ, α ≠ α₀ → |α - α₀| < η →
        |(f α - f α₀) / (α - α₀) - y| < ε) → HasDerivAt f y α₀ := fun f y hbd ↦ by
      rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨η, hη, hη_prop⟩ := hbd ε hε
      refine ⟨η, hη, fun α hne hdist ↦ ?_⟩
      rw [Real.dist_eq, slope_def_field]
      exact hη_prop α (by simpa only [mem_compl_iff, mem_singleton_iff] using hne)
        (by rwa [Real.dist_eq] at hdist)
    exact ⟨hslope _ _ fun ε hε ↦
        let ⟨η, hη, hp⟩ := hdiff_bound ε hε; ⟨η, hη, fun α hne hlt ↦ (hp α hne hlt).1⟩,
      hslope _ _ fun ε hε ↦
        let ⟨η, hη, hp⟩ := hdiff_bound ε hε; ⟨η, hη, fun α hne hlt ↦ (hp α hne hlt).2⟩⟩
end RadialShooting
end TauCeti
end
end
