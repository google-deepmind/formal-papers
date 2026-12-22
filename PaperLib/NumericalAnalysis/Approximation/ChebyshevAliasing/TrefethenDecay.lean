module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.FoxParker
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.BoutrouxCartan
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Antitone

/-!
# Almost-Everywhere AC Derivative Recurrence and Trefethen–Majidian Decay

This module develops the almost-everywhere absolutely continuous (AC) Chebyshev derivative
recurrence on $[a, b]$, Trefethen–Majidian decay bounds for exact Chebyshev coefficients
$c_j(f \circ G_{a,b})$, exact telescoping sums of the resulting rational denominators, and
combined $L^1([a, b])$ / Padé-Chebyshev coefficient-tail error bounds:

1. **Almost-everywhere AC Chebyshev derivative recurrence**: integration by parts on $[0, \pi]$
   for `AbsolutelyContinuousOnInterval` functions along $\cos \theta$, yielding
   `chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval` and the one-step decay bound
   `abs_chebyshevCosCoeff_le_of_absolutelyContinuousOnInterval`.
2. **Trefethen–Majidian decay (`chebyshevTNorm`, `coeffDecayDenom`)**: the interval seminorm
   $\|g\|_T = \int_0^\pi |g'(G_{a,b}(\cos \theta))|\,\mathrm{d}\theta$ and $k$-step iterated
   decay bound `abs_chebyshevCosCoeff_comp_affineIntervalMap_le` with exact parity-dependent
   denominators `coeffDecayDenom`.
3. **Telescoping rational tail sums (`piProd`)**: exact identities `tsum_inv_coeffDecayDenom_even`
   and `tsum_inv_coeffDecayDenom_odd` expressing $\sum_{j=\eta+1}^\infty 1 / D_k(j)$ in terms of
   `piProd`, together with `piProd_le_inv_pow` ($\Pi_{\alpha,\beta}(\eta) \le (\eta - k)^{-k}$).
4. **Combined $L^1([a, b])$ and Padé-tail bounds**:
   `integral_abs_sub_chebyshevQuadPartialSum_le_piProd_lt`,
   `integral_abs_sub_chebyshevQuadPartialSum_le_piProd_ge`,
   `sum_abs_chebyshevQuadCoeff_le_piProd_lt`, and
   `sum_abs_chebyshevQuadCoeff_le_piProd_ge` with explicit constants $(b - a)/2$ and $V_k$.

## Main declarations

* `Polynomial.Chebyshev.chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval`,
  `Polynomial.Chebyshev.abs_chebyshevCosCoeff_le_of_absolutelyContinuousOnInterval`
* `Polynomial.Chebyshev.chebyshevTNorm`, `Polynomial.Chebyshev.coeffDecayDenom`,
  `Polynomial.Chebyshev.abs_chebyshevCosCoeff_comp_affineIntervalMap_le`
* `Polynomial.Chebyshev.piProd`, `Polynomial.Chebyshev.piProd_le_inv_pow`,
  `Polynomial.Chebyshev.tsum_inv_coeffDecayDenom_even`,
  `Polynomial.Chebyshev.tsum_inv_coeffDecayDenom_odd`
* `Polynomial.Chebyshev.integral_abs_sub_chebyshevQuadPartialSum_le_piProd_lt`,
  `Polynomial.Chebyshev.integral_abs_sub_chebyshevQuadPartialSum_le_piProd_ge`,
  `Polynomial.Chebyshev.sum_abs_chebyshevQuadCoeff_le_piProd_lt`,
  `Polynomial.Chebyshev.sum_abs_chebyshevQuadCoeff_le_piProd_ge`

## References

* S. Akansha, S. Baskar, *Adaptive Pad\'e-Chebyshev Type Approximation of Piecewise Smooth
  Functions*, arXiv:2110.07173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial Real ENNReal

namespace Polynomial.Chebyshev

/-! ### 1. Almost-everywhere AC Chebyshev derivative recurrence -/

private lemma ae_hasDerivAt_comp_cos_of_ae_hasDerivAt {u u' : ℝ → ℝ}
    (hu' : ∀ᵐ x, x ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt u (u' x) x) :
    ∀ᵐ θ, θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      HasDerivAt (fun s ↦ u (Real.cos s)) (u' (Real.cos θ) * (-Real.sin θ)) θ := by
  let bad : Set ℝ := {x ∈ Set.Ioo (-1 : ℝ) 1 | ¬ HasDerivAt u (u' x) x}
  let ind : ℝ → ℝ := bad.indicator (fun _ ↦ 1)
  have hind_ae : ind =ᵐ[volume] 0 := by
    filter_upwards [hu'] with x hx
    by_cases hmem : x ∈ bad
    · exact absurd (hx hmem.1) hmem.2
    · simp [ind, hmem]
  have hind_int : IntervalIntegrable ind volume (-1) 1 :=
    (intervalIntegrable_const (c := 0)).congr_ae (hind_ae.symm.filter_mono ae_restrict_le)
  have hind_val : ∫ x in (-1 : ℝ)..1, ind x = 0 := by
    rw [intervalIntegral.integral_congr_ae (hind_ae.mono fun x hx _ ↦ hx)]; simp
  have hcos_ac : AbsolutelyContinuousOnInterval Real.cos 0 Real.pi :=
    (Real.contDiff_cos.contDiffOn : ContDiffOn ℝ 1 Real.cos (Set.uIcc 0 Real.pi)
      ).absolutelyContinuousOnInterval
  have hanti : AntitoneOn Real.cos (Set.Icc 0 Real.pi) :=
    fun _ hx _ hy hxy ↦ Real.strictAntiOn_cos.antitoneOn hx hy hxy
  have hcov := hcos_ac.integral_deriv_smul_comp_of_antitoneOn Real.pi_pos.le hanti
    (by simpa only [Real.cos_zero, Real.cos_pi] using hind_int.symm)
  simp only [Real.cos_zero, Real.cos_pi] at hcov
  rw [intervalIntegral.integral_symm (-1) 1, hind_val, neg_zero] at hcov
  have hint_sub : IntervalIntegrable (fun θ ↦ deriv Real.cos θ • ind (Real.cos θ))
      volume 0 Real.pi :=
    hcos_ac.intervalIntegrable_deriv_smul_comp_of_antitoneOn Real.pi_pos.le hanti
      (by simpa only [Real.cos_zero, Real.cos_pi] using hind_int.symm)
  have hneg_nonneg : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      0 ≤ -(deriv Real.cos θ • ind (Real.cos θ)) := fun θ hθ ↦ by
    rw [Real.deriv_cos, smul_eq_mul, neg_mul, neg_neg]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hzero_Ioc : ∫ θ in Set.Ioc (0 : ℝ) Real.pi, -(deriv Real.cos θ • ind (Real.cos θ)) = 0 := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_neg, hcov,
      neg_zero]
  have hae_Ioc := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall hneg_nonneg)) hint_sub.neg.1).mp hzero_Ioc
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae_Ioc
  filter_upwards [hae_Ioc] with θ hθ_ae hθ_Ioo
  have hzero := hθ_ae ⟨hθ_Ioo.1, hθ_Ioo.2.le⟩
  simp only [Pi.zero_apply, neg_eq_zero, Real.deriv_cos, smul_eq_mul, neg_mul] at hzero
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
  have hind0 : ind (Real.cos θ) = 0 := (mul_eq_zero.mp hzero).resolve_left hsin_pos.ne'
  have hnot_bad : Real.cos θ ∉ bad := fun hmem ↦ by
    simp only [ind, Set.indicator_of_mem hmem, one_ne_zero] at hind0
  have hcos_Ioo : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
    have h1 : Real.cos Real.pi < Real.cos θ := Real.strictAntiOn_cos
      ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_Ioo.2
    have h2 : Real.cos θ < Real.cos 0 := Real.strictAntiOn_cos
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_Ioo.1.le, hθ_Ioo.2.le⟩ hθ_Ioo.1
    rw [Real.cos_pi] at h1; rw [Real.cos_zero] at h2; exact ⟨h1, h2⟩
  have hdu : HasDerivAt u (u' (Real.cos θ)) (Real.cos θ) := by
    by_contra hnot; exact hnot_bad ⟨hcos_Ioo, hnot⟩
  exact (hdu.comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

theorem chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval {u u' : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (hu' : ∀ᵐ x, x ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt u (u' x) x)
    (hint : IntervalIntegrable (fun θ ↦ u' (Real.cos θ)) volume 0 Real.pi)
    {k : ℕ} (hk : 1 ≤ k) :
    chebyshevCosCoeff u k =
      (chebyshevCosCoeff u' (k - 1) - chebyshevCosCoeff u' (k + 1)) / (2 * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcos_ac : AbsolutelyContinuousOnInterval Real.cos 0 Real.pi :=
    (Real.contDiff_cos.contDiffOn : ContDiffOn ℝ 1 Real.cos (Set.uIcc 0 Real.pi)
      ).absolutelyContinuousOnInterval
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun θ ↦ u (Real.cos θ)) 0 Real.pi :=
    hu.comp_antitoneOn hcos_ac (fun x hx y hy hxy ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx hy
      exact Real.strictAntiOn_cos.antitoneOn hx hy hxy)
      (fun θ _ ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hcos_deriv : ∀ᵐ θ, θ ∈ Set.uIoc (0 : ℝ) Real.pi →
      HasDerivAt (fun s ↦ u (Real.cos s)) (u' (Real.cos θ) * (-Real.sin θ)) θ := by
    filter_upwards [ae_hasDerivAt_comp_cos_of_ae_hasDerivAt hu',
      volume.ae_ne (0 : ℝ), volume.ae_ne Real.pi] with θ hθ h0 hpi hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    exact hθ ⟨lt_of_le_of_ne hmem.1.le (Ne.symm h0), lt_of_le_of_ne hmem.2 hpi⟩
  have hv_ac : AbsolutelyContinuousOnInterval
      (fun θ ↦ Real.sin ((k : ℝ) * θ) / (k : ℝ)) 0 Real.pi := by
    have hcontDiff : ContDiff ℝ 1 (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) / (k : ℝ)) :=
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const (k : ℝ)
    exact (hcontDiff.contDiffOn).absolutelyContinuousOnInterval
  have hv_deriv : ∀ᵐ θ, θ ∈ Set.uIoc (0 : ℝ) Real.pi →
      HasDerivAt (fun s ↦ Real.sin ((k : ℝ) * s) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ :=
    Filter.Eventually.of_forall fun θ _ ↦ by
      have hd := ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
        (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))).div_const (k : ℝ)
      exact hd.congr_deriv (by field_simp [hk_pos.ne'])
  have hibp := hcomp_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hv_ac hcos_deriv hv_deriv
  rw [Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, mul_zero, mul_zero, sub_self,
    zero_sub] at hibp
  have htrig : ∀ θ : ℝ, -(u' (Real.cos θ) * (-Real.sin θ) * (Real.sin ((k : ℝ) * θ) / (k : ℝ))) =
      (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * Real.cos (((k - 1 : ℕ) : ℝ) * θ) -
        u' (Real.cos θ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := fun θ ↦ by
    rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
    have hc1 := Real.cos_sub ((k : ℝ) * θ) θ
    have hc2 := Real.cos_add ((k : ℝ) * θ) θ
    rw [show (k : ℝ) * θ - θ = ((k : ℝ) - 1) * θ by ring] at hc1
    rw [show (k : ℝ) * θ + θ = ((k : ℝ) + 1) * θ by ring] at hc2
    have hdiff_cos : Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ) =
        2 * Real.sin ((k : ℝ) * θ) * Real.sin θ := by rw [hc1, hc2]; ring
    calc -(u' (Real.cos θ) * (-Real.sin θ) * (Real.sin ((k : ℝ) * θ) / (k : ℝ)))
        = (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * (2 * Real.sin ((k : ℝ) * θ) * Real.sin θ)) := by
          field_simp [hk_pos.ne']
      _ = (1 / (2 * (k : ℝ))) * (u' (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ) -
          u' (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)) := by
          rw [← hdiff_cos]; ring
  have hc_int : ∀ m : ℕ, IntervalIntegrable
      (fun θ ↦ u' (Real.cos θ) * Real.cos ((m : ℝ) * θ)) volume 0 Real.pi := fun m ↦
    hint.mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  rw [chebyshevCosCoeff_def, hibp, ← intervalIntegral.integral_neg]
  simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hc_int _) (hc_int _),
    chebyshevCosCoeff_def, chebyshevCosCoeff_def]
  field_simp [Real.pi_ne_zero, hk_pos.ne']

theorem abs_chebyshevCosCoeff_le_of_absolutelyContinuousOnInterval {u u' : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (hu' : ∀ᵐ x, x ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt u (u' x) x)
    (hint : IntervalIntegrable (fun θ ↦ u' (Real.cos θ)) volume 0 Real.pi)
    {j : ℕ} (hj : 1 ≤ j) :
    |chebyshevCosCoeff u j| ≤
      (2 / (Real.pi * (j : ℝ))) * ∫ θ in (0 : ℝ)..Real.pi, |u' (Real.cos θ)| := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hrec := chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval hu hu' hint hj
  have htri : ∀ m : ℕ, |chebyshevCosCoeff u' m| ≤
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, |u' (Real.cos θ)| := fun m ↦ by
    rw [chebyshevCosCoeff_def, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans
      (intervalIntegral.integral_mono_on Real.pi_pos.le
        (hint.mul_continuousOn (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).continuousOn).abs
        hint.abs fun θ _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have htri_sum : |chebyshevCosCoeff u' (j - 1) - chebyshevCosCoeff u' (j + 1)| ≤
      (4 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, |u' (Real.cos θ)| := by
    calc |chebyshevCosCoeff u' (j - 1) - chebyshevCosCoeff u' (j + 1)|
        ≤ |chebyshevCosCoeff u' (j - 1)| + |chebyshevCosCoeff u' (j + 1)| := abs_sub _ _
      _ ≤ (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, |u' (Real.cos θ)|) +
            (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, |u' (Real.cos θ)|) :=
          add_le_add (htri _) (htri _)
      _ = (4 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, |u' (Real.cos θ)| := by ring
  rw [hrec, abs_div, abs_of_pos (by positivity : 0 < 2 * (j : ℝ))]
  refine (div_le_div_of_nonneg_right htri_sum (by positivity)).trans_eq ?_
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi0, hj_pos.ne']
  ring

/-! ### 2. Trefethen–Majidian norm and k-step Chebyshev coefficient decay -/

/-- The scaled variation/Chebyshev $T$-seminorm of a function $g : \mathbb{R} \to \mathbb{R}$ on
$[a, b]$:
$\|g\|_T = \int_0^\pi |g'(G_{a,b}(\cos \theta))|\,\mathrm{d}\theta$, where $g'$ is `deriv g`. -/
@[expose] noncomputable def chebyshevTNorm (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, |deriv g (affineIntervalMap a b (Real.cos θ))|

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevTNorm`. -/
theorem chebyshevTNorm_def (a b : ℝ) (g : ℝ → ℝ) :
    chebyshevTNorm a b g =
      ∫ θ in (0 : ℝ)..Real.pi, |deriv g (affineIntervalMap a b (Real.cos θ))| := rfl

theorem chebyshevTNorm_nonneg (a b : ℝ) (g : ℝ → ℝ) : 0 ≤ chebyshevTNorm a b g := by
  rw [chebyshevTNorm_def]
  exact intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ ↦ abs_nonneg _

theorem chebyshevTNorm_const (a b c : ℝ) : chebyshevTNorm a b (fun _ ↦ c) = 0 := by
  simp [chebyshevTNorm_def]

/-- Exact Trefethen–Majidian polynomial denominator $D_k(j)$:
* for $k = 2s$: $\prod_{i=-s}^s (j + 2i)$;
* for $k = 2s + 1$: $\prod_{i=-s}^{s+1} (j + 2i - 1)$. -/
@[expose] def coeffDecayDenom (k j : ℕ) : ℝ :=
  if k % 2 = 0 then
    let s := k / 2
    ∏ i ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ))
  else
    let s := k / 2
    ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1), ((j : ℝ) + 2 * (i : ℝ) - 1)

theorem coeffDecayDenom_even (s j : ℕ) :
    coeffDecayDenom (2 * s) j =
      ∏ i ∈ Finset.Icc (-(s : ℤ)) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ)) := by
  simp [coeffDecayDenom]

theorem coeffDecayDenom_odd (s j : ℕ) :
    coeffDecayDenom (2 * s + 1) j =
      ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1), ((j : ℝ) + 2 * (i : ℝ) - 1) := by
  simp [coeffDecayDenom, Nat.add_div]

@[simp] theorem coeffDecayDenom_zero (j : ℕ) : coeffDecayDenom 0 j = (j : ℝ) := by
  simp [coeffDecayDenom]

@[simp] theorem coeffDecayDenom_one (j : ℕ) :
    coeffDecayDenom 1 j = ((j : ℝ) - 1) * ((j : ℝ) + 1) := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, coeffDecayDenom_odd]
  simp only [Nat.cast_zero, neg_zero, zero_add]
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  rw [hIcc, Finset.prod_pair (by decide)]
  push_cast; ring

theorem coeffDecayDenom_pos {k j : ℕ} (hkj : k + 1 ≤ j) : 0 < coeffDecayDenom k j := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · rw [coeffDecayDenom_even]
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hpos : (0 : ℤ) < (j : ℤ) + 2 * i := by omega
    exact_mod_cast hpos
  · rw [coeffDecayDenom_odd]
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hpos : (0 : ℤ) < (j : ℤ) + 2 * i - 1 := by omega
    exact_mod_cast hpos

private lemma coeffDecayDenom_even_sub_one (s j : ℕ) (hj : 1 ≤ j) :
    coeffDecayDenom (2 * s + 1) j =
      coeffDecayDenom (2 * s) (j - 1) * ((j : ℝ) + 2 * (s : ℝ) + 1) := by
  rw [coeffDecayDenom_odd, coeffDecayDenom_even]
  have hsplit : Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) =
      insert ((s : ℤ) + 1) (Finset.Icc (-(s : ℤ)) (s : ℤ)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub hj, Nat.cast_one]; ring
  · push_cast; ring

private lemma coeffDecayDenom_even_add_one (s j : ℕ) :
    coeffDecayDenom (2 * s + 1) j =
      ((j : ℝ) - 2 * (s : ℝ) - 1) * coeffDecayDenom (2 * s) (j + 1) := by
  rw [coeffDecayDenom_odd, coeffDecayDenom_even]
  have hsplit : Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) =
      insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp)]
  congr 1
  · push_cast; ring
  · refine Finset.prod_nbij' (fun i ↦ i - 1) (fun i ↦ i + 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun i _ ↦ by ring) (fun i _ ↦ by ring)
      (fun i _ ↦ by push_cast; ring)

private lemma coeffDecayDenom_odd_sub_one (s j : ℕ) (hj : 1 ≤ j) :
    coeffDecayDenom (2 * (s + 1)) j =
      coeffDecayDenom (2 * s + 1) (j - 1) * ((j : ℝ) + 2 * ((s + 1 : ℕ) : ℝ)) := by
  rw [coeffDecayDenom_even, coeffDecayDenom_odd]
  have hsplit : Finset.Icc (-((s + 1 : ℕ) : ℤ)) ((s + 1 : ℕ) : ℤ) =
      insert ((s + 1 : ℕ) : ℤ) (Finset.Icc (-((s + 1 : ℕ) : ℤ)) (s : ℤ)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), mul_comm]
  congr 1
  · refine Finset.prod_nbij' (fun i ↦ i + 1) (fun i ↦ i - 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun i _ ↦ by ring) (fun i _ ↦ by ring)
      (fun i _ ↦ by rw [Nat.cast_sub hj, Nat.cast_one]; push_cast; ring)

private lemma coeffDecayDenom_odd_add_one (s j : ℕ) :
    coeffDecayDenom (2 * (s + 1)) j =
      ((j : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) * coeffDecayDenom (2 * s + 1) (j + 1) := by
  rw [coeffDecayDenom_even, coeffDecayDenom_odd]
  have hsplit : Finset.Icc (-((s + 1 : ℕ) : ℤ)) ((s + 1 : ℕ) : ℤ) =
      insert (-((s + 1 : ℕ) : ℤ)) (Finset.Icc (-(s : ℤ)) ((s + 1 : ℕ) : ℤ)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp)]
  congr 1
  · push_cast; ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast; ring

private lemma inv_coeffDecayDenom_sub_add_add (k j : ℕ) (hkj : k + 2 ≤ j) :
    (1 / coeffDecayDenom k (j - 1) + 1 / coeffDecayDenom k (j + 1)) / (2 * (j : ℝ)) =
      1 / coeffDecayDenom (k + 1) j := by
  have hj1 : 1 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hd_sub : 0 < coeffDecayDenom k (j - 1) := coeffDecayDenom_pos (by omega)
  have hd_add : 0 < coeffDecayDenom k (j + 1) := coeffDecayDenom_pos (by omega)
  have hd_succ : 0 < coeffDecayDenom (k + 1) j := coeffDecayDenom_pos hkj
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have h1 := coeffDecayDenom_even_sub_one s j hj1
    have h2 := coeffDecayDenom_even_add_one s j
    field_simp [hj_pos.ne', hd_sub.ne', hd_add.ne', hd_succ.ne']
    nlinarith [h1, h2]
  · have h1 := coeffDecayDenom_odd_sub_one s j hj1
    have h2 := coeffDecayDenom_odd_add_one s j
    rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega] at hd_succ ⊢
    field_simp [hj_pos.ne', hd_sub.ne', hd_add.ne', hd_succ.ne']
    nlinarith [h1, h2]

/-- **Trefethen–Majidian Chebyshev coefficient decay theorem**: if $a < b$, `iteratedDeriv m f` is
absolutely continuous on $[a, b]$ for all $0 \le m \le k$, and $V_k = \|f^{(k)}\|_T < \infty$ in the
integrable sense, then for every $j \ge k + 1$,
$|c_j(f \circ G_{a,b})| \le \bigl(\frac{b - a}{2}\bigr)^{k+1} \frac{2 V_k}{\pi D_k(j)}$. -/
theorem abs_chebyshevCosCoeff_comp_affineIntervalMap_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (k : ℕ) (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi)
    {j : ℕ} (hkj : k + 1 ≤ j) :
    |chebyshevCosCoeff (f ∘ affineIntervalMap a b) j| ≤
      ((b - a) / 2) ^ (k + 1) * (2 * chebyshevTNorm a b (iteratedDeriv k f)) /
        (Real.pi * coeffDecayDenom k j) := by
  have hba_pos : 0 < (b - a) / 2 := by linarith
  let V : ℝ := chebyshevTNorm a b (iteratedDeriv k f)
  let u : ℕ → ℝ → ℝ := fun r ↦ iteratedDeriv (k - r) f ∘ affineIntervalMap a b
  have hu_step : ∀ r ≤ k, ∀ m : ℕ, r + 1 ≤ m →
      |chebyshevCosCoeff (u r) m| ≤
        ((b - a) / 2) ^ (r + 1) * (2 * V) / (Real.pi * coeffDecayDenom r m) := by
    intro r hrk
    induction r with
    | zero =>
      intro m hm
      have hm1 : 1 ≤ m := hm
      have hu0_ac : AbsolutelyContinuousOnInterval (u 0) (-1) 1 := by
        simpa [u, Nat.sub_zero] using
          absolutelyContinuousOnInterval_comp_affineIntervalMap (hac k le_rfl)
      have hderiv_ae : ∀ᵐ x, x ∈ Set.Ioo a b →
          HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) x) x := by
        have hbd := (hac k le_rfl).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
        rw [Set.uIcc_of_le hab.le] at hbd
        filter_upwards [hbd] with x hx hx_mem
        exact (hx ⟨hx_mem.1.le, hx_mem.2.le⟩).hasDerivAt
      have hu0_deriv : ∀ᵐ y, y ∈ Set.Ioo (-1 : ℝ) 1 →
          HasDerivAt (u 0)
            (((b - a) / 2) * deriv (iteratedDeriv k f) (affineIntervalMap a b y)) y := by
        simpa [u, Nat.sub_zero] using ae_hasDerivAt_comp_affineIntervalMap hab hderiv_ae
      have hu0_int : IntervalIntegrable
          (fun θ ↦ ((b - a) / 2) * deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ)))
          volume 0 Real.pi := hint.const_mul _
      have hbd := abs_chebyshevCosCoeff_le_of_absolutelyContinuousOnInterval
        hu0_ac hu0_deriv hu0_int hm1
      have hint_eq : ∫ θ in (0 : ℝ)..Real.pi,
          |((b - a) / 2) * deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ))| =
          ((b - a) / 2) * V := by
        simp_rw [abs_mul, abs_of_pos hba_pos, intervalIntegral.integral_const_mul]
        rfl
      rw [hint_eq] at hbd
      refine hbd.trans_eq ?_
      rw [coeffDecayDenom_zero, zero_add, pow_one]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      field_simp [Real.pi_ne_zero, hm_pos.ne']
    | succ r ihr =>
      intro m hm
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hkr : k - (r + 1) ≤ k := by omega
      have hkr_add : k - (r + 1) + 1 = k - r := by omega
      have hur_ac : AbsolutelyContinuousOnInterval (u (r + 1)) (-1) 1 :=
        absolutelyContinuousOnInterval_comp_affineIntervalMap (hac _ hkr)
      have hderiv_ae : ∀ᵐ x, x ∈ Set.Ioo a b →
          HasDerivAt (iteratedDeriv (k - (r + 1)) f) (iteratedDeriv (k - r) f x) x := by
        have hbd := (hac _ hkr).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
        rw [Set.uIcc_of_le hab.le] at hbd
        filter_upwards [hbd] with x hx hx_mem
        rw [← hkr_add, iteratedDeriv_succ]
        exact (hx ⟨hx_mem.1.le, hx_mem.2.le⟩).hasDerivAt
      have hur_deriv : ∀ᵐ y, y ∈ Set.Ioo (-1 : ℝ) 1 →
          HasDerivAt (u (r + 1)) (((b - a) / 2) * u r y) y := by
        simpa [u, Function.comp_def] using ae_hasDerivAt_comp_affineIntervalMap hab hderiv_ae
      have hur_cont : ContinuousOn (u r) (Set.Icc (-1) 1) := by
        have hcont_ab := (hac (k - r) (by omega)).continuousOn
        rw [Set.uIcc_of_le hab.le] at hcont_ab
        exact hcont_ab.comp (continuous_affineIntervalMap a b).continuousOn
          (mapsTo_Icc_affineIntervalMap hab.le)
      have hur_int : IntervalIntegrable (fun θ ↦ ((b - a) / 2) * u r (Real.cos θ))
          volume 0 Real.pi := by
        refine (hur_cont.comp_continuous Real.continuous_cos
          fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).const_mul _ |>.intervalIntegrable
            _ _
      have hrec := chebyshevCosCoeff_eq_sub_of_absolutelyContinuousOnInterval
        hur_ac hur_deriv hur_int hm1
      have hlin : ∀ n : ℕ, chebyshevCosCoeff (fun y ↦ ((b - a) / 2) * u r y) n =
          ((b - a) / 2) * chebyshevCosCoeff (u r) n := fun n ↦ by
        simp only [chebyshevCosCoeff_def, show ∀ θ, ((b - a) / 2) * u r (Real.cos θ) *
          Real.cos ((n : ℝ) * θ) = ((b - a) / 2) * (u r (Real.cos θ) *
            Real.cos ((n : ℝ) * θ)) from fun θ ↦ by ring,
          intervalIntegral.integral_const_mul]
        ring
      rw [hlin (m - 1), hlin (m + 1)] at hrec
      have hb1 := ihr (Nat.le_of_succ_le hrk) (m - 1) (by omega)
      have hb2 := ihr (Nat.le_of_succ_le hrk) (m + 1) (by omega)
      have hinv := inv_coeffDecayDenom_sub_add_add r m hm
      have htri : |chebyshevCosCoeff (u (r + 1)) m| ≤
          ((b - a) / 2) * (|chebyshevCosCoeff (u r) (m - 1)| + |chebyshevCosCoeff (u r) (m + 1)|) /
            (2 * (m : ℝ)) := by
        rw [hrec, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ)),
          ← mul_sub, abs_mul, abs_of_pos hba_pos]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_sub _ _) hba_pos.le) (by positivity)
      refine htri.trans ?_
      have hsum_le : |chebyshevCosCoeff (u r) (m - 1)| + |chebyshevCosCoeff (u r) (m + 1)| ≤
          ((b - a) / 2) ^ (r + 1) * (2 * V) / Real.pi *
            (1 / coeffDecayDenom r (m - 1) + 1 / coeffDecayDenom r (m + 1)) := by
        refine (add_le_add hb1 hb2).trans_eq ?_; ring
      calc ((b - a) / 2) * (|chebyshevCosCoeff (u r) (m - 1)| + |chebyshevCosCoeff (u r) (m + 1)|) /
            (2 * (m : ℝ))
          ≤ ((b - a) / 2) * (((b - a) / 2) ^ (r + 1) * (2 * V) / Real.pi *
              (1 / coeffDecayDenom r (m - 1) + 1 / coeffDecayDenom r (m + 1))) /
              (2 * (m : ℝ)) := by gcongr
        _ = ((b - a) / 2) ^ (r + 2) * (2 * V) / Real.pi *
              ((1 / coeffDecayDenom r (m - 1) + 1 / coeffDecayDenom r (m + 1)) /
                (2 * (m : ℝ))) := by rw [pow_succ]; ring
        _ = ((b - a) / 2) ^ (r + 1 + 1) * (2 * V) / (Real.pi * coeffDecayDenom (r + 1) m) := by
              rw [hinv]; ring
  simpa [u, Nat.sub_self, iteratedDeriv_zero] using hu_step k le_rfl j hkj

/-! ### 3. Telescoping rational tail sums (`piProd`) -/

/-- The reciprocal shifted-arithmetic-progression denominator product
$\Pi_{\alpha,\beta}(\eta) = \bigl(\prod_{i=-s}^{s-\alpha} (\eta + 2i + \beta)\bigr)^{-1}$
appearing in the telescoping Chebyshev tail bounds with half-order parameter $s = k / 2$. -/
@[expose] noncomputable def piProd (s : ℕ) (α β : ℤ) (η : ℝ) : ℝ :=
  (∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), (η + 2 * (i : ℝ) + (β : ℝ)))⁻¹

/-- Definitional formula for `Polynomial.Chebyshev.piProd`. -/
theorem piProd_def (s : ℕ) (α β : ℤ) (η : ℝ) :
    piProd s α β η =
      (∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), (η + 2 * (i : ℝ) + (β : ℝ)))⁻¹ := rfl

theorem piProd_pos {s : ℕ} {α β : ℤ} {η : ℝ} (hpos : (0 : ℝ) < η - 2 * (s : ℝ) + (β : ℝ)) :
    0 < piProd s α β η := by
  rw [piProd_def, inv_pos]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi1 : -(s : ℤ) ≤ i := (Finset.mem_Icc.mp hi).1
  have hi1' : -(s : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  linarith

theorem piProd_le_inv_pow {s k : ℕ} {α β : ℤ} {η : ℝ}
    (hk : 1 ≤ k) (hparity : (k = 2 * s ∧ α = 1 ∧ 0 ≤ β) ∨ (k = 2 * s + 1 ∧ α = 0 ∧ -1 ≤ β))
    (hη : (k : ℝ) < η) :
    piProd s α β η ≤ 1 / (η - (k : ℝ)) ^ k := by
  have hηk_pos : 0 < η - (k : ℝ) := sub_pos.mpr hη
  have hcard : (Finset.Icc (-(s : ℤ)) ((s : ℤ) - α)).card = k := by
    rw [Int.card_Icc]
    rcases hparity with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega
  have hmem : ∀ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), η - (k : ℝ) ≤ η + 2 * (i : ℝ) + (β : ℝ) :=
    fun i hi ↦ by
      have hi1 : -(s : ℤ) ≤ i := (Finset.mem_Icc.mp hi).1
      rcases hparity with ⟨rfl, rfl, hβ⟩ | ⟨rfl, rfl, hβ⟩
      · have hle : -((2 * s : ℕ) : ℝ) ≤ 2 * (i : ℝ) + (β : ℝ) := by
          have : -(2 * (s : ℤ)) ≤ 2 * i + β := by omega
          push_cast; exact_mod_cast this
        linarith
      · have hle : -((2 * s + 1 : ℕ) : ℝ) ≤ 2 * (i : ℝ) + (β : ℝ) := by
          have : -(2 * (s : ℤ) + 1) ≤ 2 * i + β := by omega
          push_cast; exact_mod_cast this
        linarith
  have hprod : (η - (k : ℝ)) ^ k ≤ ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α),
      (η + 2 * (i : ℝ) + (β : ℝ)) := by
    calc (η - (k : ℝ)) ^ k
        = ∏ _i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), (η - (k : ℝ)) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - α), (η + 2 * (i : ℝ) + (β : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hηk_pos.le) hmem
  rw [piProd_def, one_div]
  exact inv_anti₀ (pow_pos hηk_pos k) hprod

private lemma inv_coeffDecayDenom_eq_sub_piProd_even {s : ℕ} (hs : 1 ≤ s) {j : ℕ}
    (hj : 2 * s + 1 ≤ j) :
    1 / coeffDecayDenom (2 * s) j =
      (1 / (4 * (s : ℝ))) *
        (piProd s 1 0 (j : ℝ) - piProd s 1 0 ((j : ℝ) + 2)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hjm_pos : (0 : ℝ) < (j : ℝ) - 2 * (s : ℝ) := by
    have : ((2 * s + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    push_cast at this; linarith
  have hjp_pos : (0 : ℝ) < (j : ℝ) + 2 * (s : ℝ) := by positivity
  let Pmid : ℝ := ∏ i ∈ Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) - 1), ((j : ℝ) + 2 * (i : ℝ))
  have hPmid_pos : 0 < Pmid := Finset.prod_pos fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    have hpos : (0 : ℤ) < (j : ℤ) + 2 * i := by omega
    exact_mod_cast hpos
  have hD : coeffDecayDenom (2 * s) j =
      ((j : ℝ) - 2 * (s : ℝ)) * Pmid * ((j : ℝ) + 2 * (s : ℝ)) := by
    rw [coeffDecayDenom_even]
    have hIcc1 : Finset.Icc (-(s : ℤ)) (s : ℤ) =
        insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) (s : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc (-(s : ℤ) + 1) (s : ℤ) =
        insert (s : ℤ) (Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.prod_insert (by simp), hIcc2, Finset.prod_insert (by simp)]
    push_cast; dsimp only [Pmid]; ring
  have hpi1 : (piProd s 1 0 (j : ℝ))⁻¹ = ((j : ℝ) - 2 * (s : ℝ)) * Pmid := by
    rw [piProd_def, inv_inv]
    have hIcc : Finset.Icc (-(s : ℤ)) ((s : ℤ) - 1) =
        insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    push_cast; simp only [add_zero]; dsimp only [Pmid]; ring
  have hpi2 : (piProd s 1 0 ((j : ℝ) + 2))⁻¹ = Pmid * ((j : ℝ) + 2 * (s : ℝ)) := by
    rw [piProd_def, inv_inv]
    have hprod_shift : ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - 1),
        ((j : ℝ) + 2 + 2 * (i : ℝ) + ((0 : ℤ) : ℝ)) =
        ∏ i ∈ Finset.Icc (-(s : ℤ) + 1) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ)) := by
      refine Finset.prod_nbij' (fun i ↦ i + 1) (fun i ↦ i - 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i _ ↦ by ring) (fun i _ ↦ by ring) (fun i _ ↦ by push_cast; ring)
    have hIcc2 : Finset.Icc (-(s : ℤ) + 1) (s : ℤ) =
        insert (s : ℤ) (Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hprod_shift, hIcc2, Finset.prod_insert (by simp)]
    push_cast; dsimp only [Pmid]; ring
  have h1' : piProd s 1 0 (j : ℝ) = (((j : ℝ) - 2 * (s : ℝ)) * Pmid)⁻¹ := by
    rw [← hpi1, inv_inv]
  have h2' : piProd s 1 0 ((j : ℝ) + 2) = (Pmid * ((j : ℝ) + 2 * (s : ℝ)))⁻¹ := by
    rw [← hpi2, inv_inv]
  rw [hD, h1', h2']
  field_simp [hs_pos.ne', hPmid_pos.ne', hjm_pos.ne', hjp_pos.ne']
  ring

private lemma inv_coeffDecayDenom_eq_sub_piProd_odd (s : ℕ) {j : ℕ}
    (hj : 2 * s + 2 ≤ j) :
    1 / coeffDecayDenom (2 * s + 1) j =
      (1 / (4 * (s : ℝ) + 2)) *
        (piProd s 0 (-1) (j : ℝ) - piProd s 0 (-1) ((j : ℝ) + 2)) := by
  have hjm_pos : (0 : ℝ) < (j : ℝ) - 2 * (s : ℝ) - 1 := by
    have : ((2 * s + 2 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    push_cast at this; linarith
  have hjp_pos : (0 : ℝ) < (j : ℝ) + 2 * (s : ℝ) + 1 := by positivity
  let Pmid : ℝ := ∏ i ∈ Finset.Icc (-(s : ℤ) + 1) (s : ℤ), ((j : ℝ) + 2 * (i : ℝ) - 1)
  have hPmid_pos : 0 < Pmid := Finset.prod_pos fun i hi ↦ by
    have hi' := Finset.mem_Icc.mp hi
    have hpos : (0 : ℤ) < (j : ℤ) + 2 * i - 1 := by omega
    exact_mod_cast hpos
  have hD : coeffDecayDenom (2 * s + 1) j =
      ((j : ℝ) - 2 * (s : ℝ) - 1) * Pmid * ((j : ℝ) + 2 * (s : ℝ) + 1) := by
    rw [coeffDecayDenom_odd]
    have hIcc1 : Finset.Icc (-(s : ℤ)) ((s : ℤ) + 1) =
        insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1) =
        insert ((s : ℤ) + 1) (Finset.Icc (-(s : ℤ) + 1) (s : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.prod_insert (by simp), hIcc2, Finset.prod_insert (by simp)]
    push_cast; dsimp only [Pmid]; ring
  have hpi1 : (piProd s 0 (-1) (j : ℝ))⁻¹ = ((j : ℝ) - 2 * (s : ℝ) - 1) * Pmid := by
    rw [piProd_def, inv_inv]
    have hIcc : Finset.Icc (-(s : ℤ)) ((s : ℤ) - 0) =
        insert (-(s : ℤ)) (Finset.Icc (-(s : ℤ) + 1) (s : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    push_cast; dsimp only [Pmid]; ring_nf
  have hpi2 : (piProd s 0 (-1) ((j : ℝ) + 2))⁻¹ = Pmid * ((j : ℝ) + 2 * (s : ℝ) + 1) := by
    rw [piProd_def, inv_inv]
    have hprod_shift : ∏ i ∈ Finset.Icc (-(s : ℤ)) ((s : ℤ) - 0),
        ((j : ℝ) + 2 + 2 * (i : ℝ) + ((-1 : ℤ) : ℝ)) =
        ∏ i ∈ Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1), ((j : ℝ) + 2 * (i : ℝ) - 1) := by
      refine Finset.prod_nbij' (fun i ↦ i + 1) (fun i ↦ i - 1)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
        (fun i _ ↦ by ring) (fun i _ ↦ by ring) (fun i _ ↦ by push_cast; ring)
    have hIcc2 : Finset.Icc (-(s : ℤ) + 1) ((s : ℤ) + 1) =
        insert ((s : ℤ) + 1) (Finset.Icc (-(s : ℤ) + 1) (s : ℤ)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hprod_shift, hIcc2, Finset.prod_insert (by simp)]
    push_cast; dsimp only [Pmid]; ring
  have h1' : piProd s 0 (-1) (j : ℝ) = (((j : ℝ) - 2 * (s : ℝ) - 1) * Pmid)⁻¹ := by
    rw [← hpi1, inv_inv]
  have h2' : piProd s 0 (-1) ((j : ℝ) + 2) = (Pmid * ((j : ℝ) + 2 * (s : ℝ) + 1))⁻¹ := by
    rw [← hpi2, inv_inv]
  have h4s2 : (4 * (s : ℝ) + 2) ≠ 0 := by positivity
  rw [hD, h1', h2']
  field_simp [h4s2, hPmid_pos.ne', hjm_pos.ne', hjp_pos.ne']
  ring

private lemma sum_range_sub_step_two (F : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 2), (F j - F (j + 2)) =
      F 0 + F 1 - F (N + 2) - F (N + 3) := by
  induction N with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma tendsto_piProd_atTop {s k : ℕ} {α β : ℤ}
    (hk : 1 ≤ k) (hparity : (k = 2 * s ∧ α = 1 ∧ 0 ≤ β) ∨ (k = 2 * s + 1 ∧ α = 0 ∧ -1 ≤ β)) :
    Tendsto (fun n : ℕ ↦ piProd s α β (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    have hsub : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (k : ℝ)) ^ k) atTop atTop :=
      (tendsto_pow_atTop (by omega : k ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - (k : ℝ)) ^ k) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsub
    exact h0)
  rw [Filter.Eventually, Filter.mem_atTop_sets]
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  have hn_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
  have hpos : 0 < piProd s α β (n : ℝ) := by
    refine piProd_pos ?_
    rcases hparity with ⟨rfl, rfl, hβ⟩ | ⟨rfl, rfl, hβ⟩
    · have h2 : ((2 * (s : ℤ) - β : ℤ) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 2 * (s : ℤ) - β < (n : ℤ) by omega)
      push_cast at h2 ⊢; linarith
    · have h2 : ((2 * (s : ℤ) - β : ℤ) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 2 * (s : ℤ) - β < (n : ℤ) by omega)
      push_cast at h2 ⊢; linarith
  change ‖piProd s α β (n : ℝ)‖ ≤ 1 / ((n : ℝ) - (k : ℝ)) ^ k
  rw [Real.norm_of_nonneg hpos.le]
  exact piProd_le_inv_pow hk hparity hn_lt

private lemma piProd_shift_nat (s : ℕ) (α β : ℤ) (η c : ℕ) :
    piProd s α β (((η + c : ℕ) : ℝ)) = piProd s α (β + (c : ℤ)) (η : ℝ) := by
  simp only [piProd_def, Nat.cast_add, Int.cast_add, Int.cast_natCast]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ by ring

theorem hasSum_inv_coeffDecayDenom_even {s : ℕ} (hs : 1 ≤ s) {η : ℕ} (hη : 2 * s ≤ η) :
    HasSum (fun j : ℕ ↦ 1 / coeffDecayDenom (2 * s) (j + η + 1))
      ((1 / (4 * (s : ℝ))) * (piProd s 1 1 (η : ℝ) + piProd s 1 2 (η : ℝ))) := by
  let F : ℕ → ℝ := fun j ↦ piProd s 1 0 ((j + η + 1 : ℕ) : ℝ)
  have hterm : ∀ j : ℕ, 1 / coeffDecayDenom (2 * s) (j + η + 1) =
      (1 / (4 * (s : ℝ))) * (F j - F (j + 2)) := fun j ↦ by
    dsimp only [F]
    rw [inv_coeffDecayDenom_eq_sub_piProd_even hs (by omega)]
    congr 2; push_cast; ring_nf
  have hF0 : F 0 = piProd s 1 1 (η : ℝ) := by
    dsimp only [F]; rw [zero_add, piProd_shift_nat]; ring_nf
  have hF1 : F 1 = piProd s 1 2 (η : ℝ) := by
    dsimp only [F]; rw [show 1 + η + 1 = η + 2 by omega, piProd_shift_nat]; ring_nf
  have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (F j - F (j + 2)))
      atTop (𝓝 (F 0 + F 1)) := by
    have hF_lim : Tendsto F atTop (𝓝 0) :=
      (tendsto_piProd_atTop (k := 2 * s) (by omega) (Or.inl ⟨rfl, rfl, le_rfl⟩)).comp
        (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun j hj ↦ by omega⟩)
    have hshift : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 2), (F j - F (j + 2)))
        atTop (𝓝 (F 0 + F 1)) := by
      simp_rw [sum_range_sub_step_two]
      have h1 : Tendsto (fun N : ℕ ↦ F 0 + F 1 - F (N + 2) - F (N + 3)) atTop
          (𝓝 (F 0 + F 1 - 0 - 0)) :=
        ((tendsto_const_nhds.sub (hF_lim.comp (tendsto_add_atTop_nat 2))).sub
          (hF_lim.comp (tendsto_add_atTop_nat 3)))
      simpa only [sub_zero] using h1
    rw [← tendsto_add_atTop_iff_nat 2]
    exact hshift
  have hsum : HasSum (fun j : ℕ ↦ 1 / coeffDecayDenom (2 * s) (j + η + 1))
      ((1 / (4 * (s : ℝ))) * (F 0 + F 1)) := by
    simp_rw [hterm]
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by
      have : 0 ≤ 1 / coeffDecayDenom (2 * s) (j + η + 1) :=
        one_div_nonneg.mpr (coeffDecayDenom_pos (by omega)).le
      rwa [← hterm j])]
    simp_rw [← Finset.mul_sum]
    exact tendsto_const_nhds.mul htend
  rwa [hF0, hF1] at hsum

theorem tsum_inv_coeffDecayDenom_even {s : ℕ} (hs : 1 ≤ s) {η : ℕ} (hη : 2 * s ≤ η) :
    ∑' j : ℕ, 1 / coeffDecayDenom (2 * s) (j + η + 1) =
      (1 / (4 * (s : ℝ))) * (piProd s 1 1 (η : ℝ) + piProd s 1 2 (η : ℝ)) :=
  (hasSum_inv_coeffDecayDenom_even hs hη).tsum_eq

theorem summable_inv_coeffDecayDenom_even {s : ℕ} (hs : 1 ≤ s) {η : ℕ} (hη : 2 * s ≤ η) :
    Summable (fun j : ℕ ↦ 1 / coeffDecayDenom (2 * s) (j + η + 1)) :=
  (hasSum_inv_coeffDecayDenom_even hs hη).summable

theorem hasSum_inv_coeffDecayDenom_odd (s : ℕ) {η : ℕ} (hη : 2 * s + 1 ≤ η) :
    HasSum (fun j : ℕ ↦ 1 / coeffDecayDenom (2 * s + 1) (j + η + 1))
      ((1 / (4 * (s : ℝ) + 2)) * (piProd s 0 0 (η : ℝ) + piProd s 0 1 (η : ℝ))) := by
  let F : ℕ → ℝ := fun j ↦ piProd s 0 (-1) ((j + η + 1 : ℕ) : ℝ)
  have hterm : ∀ j : ℕ, 1 / coeffDecayDenom (2 * s + 1) (j + η + 1) =
      (1 / (4 * (s : ℝ) + 2)) * (F j - F (j + 2)) := fun j ↦ by
    dsimp only [F]
    rw [inv_coeffDecayDenom_eq_sub_piProd_odd s (by omega)]
    congr 2; push_cast; ring_nf
  have hF0 : F 0 = piProd s 0 0 (η : ℝ) := by
    dsimp only [F]; rw [zero_add, piProd_shift_nat]; ring_nf
  have hF1 : F 1 = piProd s 0 1 (η : ℝ) := by
    dsimp only [F]; rw [show 1 + η + 1 = η + 2 by omega, piProd_shift_nat]; ring_nf
  have htend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (F j - F (j + 2)))
      atTop (𝓝 (F 0 + F 1)) := by
    have hF_lim : Tendsto F atTop (𝓝 0) :=
      (tendsto_piProd_atTop (k := 2 * s + 1) (by omega)
        (Or.inr ⟨rfl, rfl, le_rfl⟩)).comp
        (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun j hj ↦ by omega⟩)
    have hshift : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 2), (F j - F (j + 2)))
        atTop (𝓝 (F 0 + F 1)) := by
      simp_rw [sum_range_sub_step_two]
      have h1 : Tendsto (fun N : ℕ ↦ F 0 + F 1 - F (N + 2) - F (N + 3)) atTop
          (𝓝 (F 0 + F 1 - 0 - 0)) :=
        ((tendsto_const_nhds.sub (hF_lim.comp (tendsto_add_atTop_nat 2))).sub
          (hF_lim.comp (tendsto_add_atTop_nat 3)))
      simpa only [sub_zero] using h1
    rw [← tendsto_add_atTop_iff_nat 2]
    exact hshift
  have hsum : HasSum (fun j : ℕ ↦ 1 / coeffDecayDenom (2 * s + 1) (j + η + 1))
      ((1 / (4 * (s : ℝ) + 2)) * (F 0 + F 1)) := by
    simp_rw [hterm]
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ by
      have : 0 ≤ 1 / coeffDecayDenom (2 * s + 1) (j + η + 1) :=
        one_div_nonneg.mpr (coeffDecayDenom_pos (by omega)).le
      rwa [← hterm j])]
    simp_rw [← Finset.mul_sum]
    exact tendsto_const_nhds.mul htend
  rwa [hF0, hF1] at hsum

theorem tsum_inv_coeffDecayDenom_odd (s : ℕ) {η : ℕ} (hη : 2 * s + 1 ≤ η) :
    ∑' j : ℕ, 1 / coeffDecayDenom (2 * s + 1) (j + η + 1) =
      (1 / (4 * (s : ℝ) + 2)) * (piProd s 0 0 (η : ℝ) + piProd s 0 1 (η : ℝ)) :=
  (hasSum_inv_coeffDecayDenom_odd s hη).tsum_eq

theorem summable_inv_coeffDecayDenom_odd (s : ℕ) {η : ℕ} (hη : 2 * s + 1 ≤ η) :
    Summable (fun j : ℕ ↦ 1 / coeffDecayDenom (2 * s + 1) (j + η + 1)) :=
  (hasSum_inv_coeffDecayDenom_odd s hη).summable

theorem summable_inv_coeffDecayDenom {k : ℕ} (hk : 1 ≤ k) {η : ℕ} (hη : k ≤ η) :
    Summable (fun j : ℕ ↦ 1 / coeffDecayDenom k (j + η + 1)) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    exact summable_inv_coeffDecayDenom_even hs hη
  · exact summable_inv_coeffDecayDenom_odd s hη

theorem tsum_inv_coeffDecayDenom_eq {k : ℕ} (hk : 1 ≤ k) {η : ℕ} (hη : k ≤ η) :
    ∑' j : ℕ, 1 / coeffDecayDenom k (j + η + 1) =
      if k % 2 = 0 then
        (1 / (2 * (k : ℝ))) * (piProd (k / 2) 1 1 (η : ℝ) + piProd (k / 2) 1 2 (η : ℝ))
      else
        (1 / (2 * (k : ℝ))) * (piProd (k / 2) 0 0 (η : ℝ) + piProd (k / 2) 0 1 (η : ℝ)) := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · have hs : 1 ≤ s := by omega
    simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right s two_pos]
    rw [tsum_inv_coeffDecayDenom_even hs hη]; push_cast; ring_nf
  · simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 2), one_ne_zero,
      ↓reduceIte, show (2 * s + 1) / 2 = s by omega]
    rw [tsum_inv_coeffDecayDenom_odd s hη]; push_cast; ring_nf

/-! ### 4. Combined L^1([a, b]) and Padé-tail bounds -/

private lemma summable_abs_chebyshevCosCoeff_of_decay {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {k : ℕ} (hk : 1 ≤ k)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    Summable (fun m : ℕ ↦ |chebyshevCosCoeff (f ∘ affineIntervalMap a b) m|) := by
  rw [← summable_nat_add_iff (k + 1)]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((summable_inv_coeffDecayDenom hk le_rfl).mul_left
      (((b - a) / 2) ^ (k + 1) * (2 * chebyshevTNorm a b (iteratedDeriv k f)) / Real.pi))
  have hbd := abs_chebyshevCosCoeff_comp_affineIntervalMap_le hab k hac hint (j := j + (k + 1))
    (by omega)
  refine hbd.trans_eq ?_
  rw [show j + (k + 1) = j + k + 1 by omega]; ring

private lemma tsum_abs_chebyshevCosCoeff_tail_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {k : ℕ} (hk : 1 ≤ k)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi)
    {η : ℕ} (hη : k ≤ η) :
    ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + η + 1)| ≤
      ((b - a) / 2) ^ (k + 1) * (chebyshevTNorm a b (iteratedDeriv k f) / (Real.pi * (k : ℝ))) *
        (if k % 2 = 0 then piProd (k / 2) 1 1 (η : ℝ) + piProd (k / 2) 1 2 (η : ℝ)
         else piProd (k / 2) 0 0 (η : ℝ) + piProd (k / 2) 0 1 (η : ℝ)) := by
  have hsum_all := summable_abs_chebyshevCosCoeff_of_decay hab hk hac hint
  have hsum_tail : Summable (fun j : ℕ ↦
      |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + η + 1)|) :=
    ((summable_nat_add_iff (η + 1)).mpr hsum_all).congr fun j ↦ by simp [add_assoc]
  have hsum_rhs := (summable_inv_coeffDecayDenom hk hη).mul_left
    (((b - a) / 2) ^ (k + 1) * (2 * chebyshevTNorm a b (iteratedDeriv k f)) / Real.pi)
  have hterm : ∀ j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + η + 1)| ≤
      (((b - a) / 2) ^ (k + 1) * (2 * chebyshevTNorm a b (iteratedDeriv k f)) / Real.pi) *
        (1 / coeffDecayDenom k (j + η + 1)) := fun j ↦ by
    refine (abs_chebyshevCosCoeff_comp_affineIntervalMap_le hab k hac hint (j := j + η + 1)
      (by omega)).trans_eq ?_; ring
  refine (hsum_tail.tsum_le_tsum hterm hsum_rhs).trans_eq ?_
  rw [tsum_mul_left, tsum_inv_coeffDecayDenom_eq hk hη]
  split_ifs <;> ring

/-- **Trefethen–Majidian $L^1([a, b])$ error bound for $d < n$**:
$\int_a^b |f(x) - S_{d, n}(f \circ G_{a,b})(G_{a,b}^{-1}(x))|\,\mathrm{d}x \le
\bigl(\frac{b - a}{2}\bigr)^{k+2} \frac{4 V_k}{k \pi}
(\Pi_{\alpha,\beta}(d) + \Pi_{\alpha,\beta'}(d))$. -/
theorem integral_abs_sub_chebyshevQuadPartialSum_le_piProd_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {k n d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : d < n)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    ∫ x in a..b,
        |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)| ≤
      ((b - a) / 2) ^ (k + 2) *
        (4 * chebyshevTNorm a b (iteratedDeriv k f) / ((k : ℝ) * Real.pi)) *
        (if k % 2 = 0 then piProd (k / 2) 1 1 (d : ℝ) + piProd (k / 2) 1 2 (d : ℝ)
         else piProd (k / 2) 0 0 (d : ℝ) + piProd (k / 2) 0 1 (d : ℝ)) := by
  have hn : 1 ≤ n := by omega
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hc := (hac 0 (Nat.zero_le k)).continuousOn
    rwa [Set.uIcc_of_le hab.le, iteratedDeriv_zero] at hc
  have hsum := summable_abs_chebyshevCosCoeff_of_decay hab hk hac hint
  have hL1 := integral_abs_sub_chebyshevQuadPartialSum_le_of_lt hab hcont hsum hn hdn
  have htail := tsum_abs_chebyshevCosCoeff_tail_le hab hk hac hint hkd
  have hba : 0 < b - a := sub_pos.mpr hab
  refine hL1.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_)
  rw [pow_succ ((b - a) / 2) (k + 1)]
  split_ifs <;> ring

/-- **Trefethen–Majidian $L^1([a, b])$ error bound for $n \le d \le 2n - k - 1$**:
$\int_a^b |f(x) - S_{d, n}(f \circ G_{a,b})(G_{a,b}^{-1}(x))|\,\mathrm{d}x \le
\bigl(\frac{b - a}{2}\bigr)^{k+2} \frac{6 V_k}{k \pi}
(\Pi_{\alpha,\beta}(2n - d - 1) + \Pi_{\alpha,\beta'}(2n - d - 1))$. -/
theorem integral_abs_sub_chebyshevQuadPartialSum_le_piProd_ge {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {k n d : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (hnd : n ≤ d) (hd : d ≤ 2 * n - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv k f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    ∫ x in a..b,
        |f x - chebyshevQuadPartialSum (f ∘ affineIntervalMap a b) d n (affineIntervalInv a b x)| ≤
      ((b - a) / 2) ^ (k + 2) *
        (6 * chebyshevTNorm a b (iteratedDeriv k f) / ((k : ℝ) * Real.pi)) *
        (if k % 2 = 0 then
           piProd (k / 2) 1 0 ((2 * n - d : ℕ) : ℝ) + piProd (k / 2) 1 1 ((2 * n - d : ℕ) : ℝ)
         else
           piProd (k / 2) 0 (-1) ((2 * n - d : ℕ) : ℝ) +
             piProd (k / 2) 0 0 ((2 * n - d : ℕ) : ℝ)) := by
  have hn : 1 ≤ n := by omega
  have hdn2 : d < 2 * n := by omega
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hc := (hac 0 (Nat.zero_le k)).continuousOn
    rwa [Set.uIcc_of_le hab.le, iteratedDeriv_zero] at hc
  have hsum := summable_abs_chebyshevCosCoeff_of_decay hab hk hac hint
  have hL1 := integral_abs_sub_chebyshevQuadPartialSum_le_of_le hab hcont hsum hn hnd hdn2
  have h2nd_ge : k + 1 ≤ 2 * n - d := by omega
  have htail := tsum_abs_chebyshevCosCoeff_tail_le hab hk hac hint (η := 2 * n - d - 1) (by omega)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hshift_eq : (∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (2 * n - d))|) =
      ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (2 * n - d - 1) + 1)| := by
    refine tsum_congr fun j ↦ ?_; congr 2; omega
  rw [hshift_eq] at hL1
  have hpip_shift : ∀ α β γ : ℤ, γ = β - 1 →
      piProd (k / 2) α β (((2 * n - d - 1 : ℕ) : ℝ)) =
        piProd (k / 2) α γ ((2 * n - d : ℕ) : ℝ) := fun α β γ hγ ↦ by
    subst hγ
    simp only [piProd_def, Nat.cast_sub (by omega : 1 ≤ 2 * n - d), Nat.cast_one]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
  rw [hpip_shift 1 1 0 rfl, hpip_shift 1 2 1 rfl, hpip_shift 0 0 (-1) rfl,
    hpip_shift 0 1 0 rfl] at htail
  refine hL1.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_)
  rw [pow_succ ((b - a) / 2) (k + 1)]
  split_ifs <;> ring

/-- **Padé–Chebyshev quadrature coefficient-tail bound for $p_2 < n$**:
$\sum_{k=p_1}^{p_2} |c_{k, n}(f \circ G_{a,b})| \le
\bigl(\frac{b - a}{2}\bigr)^{r + 1} \frac{V_r}{r \pi}
(\Pi_{\alpha,\beta}(p_1 - 1) + \Pi_{\alpha,\beta'}(p_1 - 1))$. -/
theorem sum_abs_chebyshevQuadCoeff_le_piProd_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {r n p₁ p₂ : ℕ} (hr : 1 ≤ r) (hrp : r + 1 ≤ p₁) (hp2 : p₂ < n)
    (hac : ∀ m ≤ r, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv r f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff (f ∘ affineIntervalMap a b) n k| ≤
      ((b - a) / 2) ^ (r + 1) *
        (chebyshevTNorm a b (iteratedDeriv r f) / ((r : ℝ) * Real.pi)) *
        (if r % 2 = 0 then
           piProd (r / 2) 1 1 ((p₁ - 1 : ℕ) : ℝ) + piProd (r / 2) 1 2 ((p₁ - 1 : ℕ) : ℝ)
         else
           piProd (r / 2) 0 0 ((p₁ - 1 : ℕ) : ℝ) + piProd (r / 2) 0 1 ((p₁ - 1 : ℕ) : ℝ)) := by
  have hn : 1 ≤ n := by omega
  have hp₁ : 1 ≤ p₁ := by omega
  have hcont : ContinuousOn (f ∘ affineIntervalMap a b) (Set.Icc (-1) 1) := by
    have hc := (hac 0 (Nat.zero_le r)).continuousOn
    rw [Set.uIcc_of_le hab.le, iteratedDeriv_zero] at hc
    exact hc.comp (continuous_affineIntervalMap a b).continuousOn
      (mapsTo_Icc_affineIntervalMap hab.le)
  have hsum := summable_abs_chebyshevCosCoeff_of_decay hab hr hac hint
  have hq := sum_abs_chebyshevQuadCoeff_le_of_lt hcont hsum hn hp₁ hp2
  have hshift_eq : (∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + p₁)|) =
      ∑' j : ℕ, |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (p₁ - 1) + 1)| := by
    refine tsum_congr fun j ↦ ?_; congr 2; omega
  rw [hshift_eq] at hq
  have htail := tsum_abs_chebyshevCosCoeff_tail_le hab hr hac hint (η := p₁ - 1) (by omega)
  refine hq.trans (htail.trans_eq ?_)
  split_ifs <;> ring

/-- **Padé–Chebyshev quadrature coefficient-tail bound for $n \le p_2 < 2n$**:
$\sum_{k=p_1}^{p_2} |c_{k, n}(f \circ G_{a,b})| \le
2 \bigl(\frac{b - a}{2}\bigr)^{r + 1} \frac{V_r}{r \pi}
(\Pi_{\alpha,\beta}(\eta) + \Pi_{\alpha,\beta'}(\eta))$
with $\eta = \min(p_1, 2n - p_2) - 1$. -/
theorem sum_abs_chebyshevQuadCoeff_le_piProd_ge {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {r n p₁ p₂ : ℕ} (hr : 1 ≤ r) (hrp : r + 1 ≤ min p₁ (2 * n - p₂)) (hp2 : p₂ < 2 * n)
    (hac : ∀ m ≤ r, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable
      (fun θ ↦ deriv (iteratedDeriv r f) (affineIntervalMap a b (Real.cos θ)))
      volume 0 Real.pi) :
    ∑ k ∈ Finset.Icc p₁ p₂, |chebyshevQuadCoeff (f ∘ affineIntervalMap a b) n k| ≤
      2 * ((b - a) / 2) ^ (r + 1) *
        (chebyshevTNorm a b (iteratedDeriv r f) / ((r : ℝ) * Real.pi)) *
        (if r % 2 = 0 then
           piProd (r / 2) 1 1 ((min p₁ (2 * n - p₂) - 1 : ℕ) : ℝ) +
             piProd (r / 2) 1 2 ((min p₁ (2 * n - p₂) - 1 : ℕ) : ℝ)
         else
           piProd (r / 2) 0 0 ((min p₁ (2 * n - p₂) - 1 : ℕ) : ℝ) +
             piProd (r / 2) 0 1 ((min p₁ (2 * n - p₂) - 1 : ℕ) : ℝ)) := by
  have hn : 1 ≤ n := by omega
  have hm_ge : 1 ≤ min p₁ (2 * n - p₂) := by omega
  have hp₁ : 1 ≤ p₁ := le_trans hm_ge (min_le_left _ _)
  have hcont : ContinuousOn (f ∘ affineIntervalMap a b) (Set.Icc (-1) 1) := by
    have hc := (hac 0 (Nat.zero_le r)).continuousOn
    rw [Set.uIcc_of_le hab.le, iteratedDeriv_zero] at hc
    exact hc.comp (continuous_affineIntervalMap a b).continuousOn
      (mapsTo_Icc_affineIntervalMap hab.le)
  have hsum := summable_abs_chebyshevCosCoeff_of_decay hab hr hac hint
  have hq := sum_abs_chebyshevQuadCoeff_le_of_le hcont hsum hn hp₁ hp2
  have hshift_eq : (∑' j : ℕ,
      |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + min p₁ (2 * n - p₂))|) =
      ∑' j : ℕ,
        |chebyshevCosCoeff (f ∘ affineIntervalMap a b) (j + (min p₁ (2 * n - p₂) - 1) + 1)| := by
    refine tsum_congr fun j ↦ ?_; congr 2; omega
  rw [hshift_eq] at hq
  have htail := tsum_abs_chebyshevCosCoeff_tail_le hab hr hac hint
    (η := min p₁ (2 * n - p₂) - 1) (by omega)
  refine hq.trans ((mul_le_mul_of_nonneg_left htail two_pos.le).trans_eq ?_)
  split_ifs <;> ring

/-! ### 5. Concrete quadrature-aliasing evaluations -/

/-- Concrete quadrature-aliasing evaluation: for $T_2(x) = 2 x^2 - 1$ with $n = 2$ nodes,
$c_{2, 2}(T_2) = 0$. -/
theorem chebyshevQuadCoeff_T_two_two :
    chebyshevQuadCoeff (fun x ↦ (T ℝ 2).eval x) 2 2 = 0 :=
  chebyshevQuadCoeff_odd_mul_self (fun x ↦ (T ℝ 2).eval x) (k := 1) (n := 2) (by decide) (by omega)

/-- Concrete quadrature-aliasing evaluation: $c_{1, 2}(T_3) = -1$, matching the first Fox–Parker
alias $2 n - d = 4 - 1 = 3$ with sign $(-1)^1 = -1$. -/
theorem chebyshevQuadCoeff_T_three_one :
    chebyshevQuadCoeff (fun x ↦ (T ℝ 3).eval x) 2 1 = -1 := by
  have h := chebyshevQuadCoeff_eval_T (by omega : 1 ≤ 2) 3 1
  simpa using h

end Polynomial.Chebyshev

