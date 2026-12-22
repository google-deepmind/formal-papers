module

public import PaperLib.Combinatorics.Analytic.SaddlePoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Hayman $H$-Admissibility, Universal Saddle-Point Asymptotics, and Leading-Monomial Bounds

Builds Hayman's $H$-admissibility theory directly on
`PaperLib.Combinatorics.Analytic.SaddlePoint` (`PowerSeries.tiltedMean`, `PowerSeries.tiltedVar`,
`PowerSeries.HasNonnegCoeffs`, `PowerSeries.OnOpenDisc`, `PowerSeries.evalAt`,
`PowerSeries.radius`).

## References

* Konstantinos Panagiotou, Leon Ramzews, *Cluster Statistics in Expansive Combinatorial
  Structures*, arXiv:2208.00925 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal PowerSeries Topology
open Asymptotics Filter MeasureTheory

namespace PowerSeries

/-! ### Left-Approach Filter Along the Positive Real Ray -/

/-- The filter of positive real radii `r > 0` approaching `ρ : ℝ≥0∞` strictly from below:
`Filter.atTop` when `ρ = ⊤`, and `𝓝[<] R` when `ρ = ENNReal.ofReal R` with `0 < R`. -/
noncomputable def nhdsLT (ρ : ℝ≥0∞) : Filter ℝ :=
  Filter.comap ENNReal.ofReal (𝓝[<] ρ) ⊓ Filter.principal (Set.Ioi 0)

/-- Unfolding formula for `PowerSeries.nhdsLT`. -/
theorem nhdsLT_def (ρ : ℝ≥0∞) :
    nhdsLT ρ = Filter.comap ENNReal.ofReal (𝓝[<] ρ) ⊓ Filter.principal (Set.Ioi 0) :=
  (rfl)

/-- Approaching `⊤ : ℝ≥0∞` from the left along `(0, ∞)` is the filter `Filter.atTop`. -/
@[simp, grind =]
theorem nhdsLT_top : nhdsLT ⊤ = Filter.atTop := by
  apply le_antisymm
  · rw [nhdsLT_def]; intro s hs
    obtain ⟨b, hb⟩ := Filter.mem_atTop_sets.mp hs
    refine Filter.mem_inf_of_left ⟨Set.Ioo (ENNReal.ofReal b) ⊤,
      Ioo_mem_nhdsLT ENNReal.ofReal_lt_top, fun r hr ↦ hb r ?_⟩
    by_contra hnb; push Not at hnb; exact hr.1.not_ge (ENNReal.ofReal_le_ofReal hnb.le)
  · rw [nhdsLT_def, le_inf_iff]
    refine ⟨?_, Filter.le_principal_iff.mpr (Filter.eventually_gt_atTop 0)⟩
    rw [← Filter.tendsto_iff_comap, tendsto_nhdsWithin_iff]
    refine ⟨ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun x ↦ ?_,
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top⟩
    filter_upwards [Filter.eventually_gt_atTop (x : ℝ)] with r hr
    exact (ENNReal.ofReal_coe_nnreal (p := x)).symm ▸
      (ENNReal.ofReal_lt_ofReal_iff (x.coe_nonneg.trans_lt hr)).mpr hr

/-- Approaching a finite positive radius `ENNReal.ofReal R` (`0 < R`) from the left along `(0, ∞)`
coincides with the real left-neighborhood filter `𝓝[<] R`. -/
@[simp, grind =]
theorem nhdsLT_ofReal {R : ℝ} (hR : 0 < R) : nhdsLT (ENNReal.ofReal R) = 𝓝[<] R := by
  apply le_antisymm
  · rw [nhdsLT_def]; intro s hs
    obtain ⟨a, haR, has⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
    refine Filter.mem_inf_of_left ⟨Set.Ioo (ENNReal.ofReal (max a 0)) (ENNReal.ofReal R),
      Ioo_mem_nhdsLT ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (max_lt haR hR)),
      fun r hr ↦ has ⟨(le_max_left a 0).trans_lt ?_, (ENNReal.ofReal_lt_ofReal_iff hR).mp hr.2⟩⟩
    by_contra hle; push Not at hle; exact hr.1.not_ge (ENNReal.ofReal_le_ofReal hle)
  · rw [nhdsLT_def, le_inf_iff]
    refine ⟨?_, Filter.le_principal_iff.mpr
      (Filter.Eventually.mono (Ioo_mem_nhdsLT hR) fun _ h ↦ h.1)⟩
    rw [← Filter.tendsto_iff_comap, tendsto_nhdsWithin_iff]
    exact ⟨ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Filter.Eventually.mono (Ioo_mem_nhdsLT hR) fun _ hr ↦
        (ENNReal.ofReal_lt_ofReal_iff hR).mpr hr.2⟩

/-- Whenever `0 < ρ`, the left-approach filter `PowerSeries.nhdsLT ρ` is nontrivial (`NeBot`). -/
theorem nhdsLT_neBot {ρ : ℝ≥0∞} (hρ : 0 < ρ) : (nhdsLT ρ).NeBot := by
  rcases eq_or_ne ρ ⊤ with rfl | htop
  · rw [nhdsLT_top]; infer_instance
  · rw [← ENNReal.ofReal_toReal htop, nhdsLT_ofReal (ENNReal.toReal_pos hρ.ne' htop)]
    infer_instance

/-- If `ENNReal.ofReal R₀ ≤ f.radius`, then `f : ℝ⟦X⟧` lies on the open disc of radius `R₀`. -/
theorem onOpenDisc_of_ofReal_le_radius {f : ℝ⟦X⟧} {R₀ : ℝ}
    (hR : ENNReal.ofReal R₀ ≤ f.radius) : f.OnOpenDisc R₀ := by
  rw [onOpenDisc_iff]; intro r hr0 hr; apply isRestricted_of_lt_radius
  rw [Real.eNorm_eq_ofReal hr0.le]
  exact ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hr)).mpr hr).trans_le hR

/-- Along `PowerSeries.nhdsLT ρ` with `ρ ≤ f.radius`, radii `r` are eventually strictly positive
and satisfy `ENNReal.ofReal r < f.radius`. -/
theorem eventually_lt_radius_of_le {f : ℝ⟦X⟧} {ρ : ℝ≥0∞} (hρ : ρ ≤ f.radius) :
    ∀ᶠ r in nhdsLT ρ, 0 < r ∧ ENNReal.ofReal r < f.radius := by
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self (Set.Ioi 0)),
    Filter.mem_inf_of_left ⟨Set.Iio ρ, self_mem_nhdsWithin, fun _ h ↦ h⟩] with r hr0 hrl
  exact ⟨hr0, hrl.trans_le hρ⟩

private lemma eventually_exists_onOpenDisc_of_le {f : ℝ⟦X⟧} {ρ : ℝ≥0∞} (hρ : ρ ≤ f.radius) :
    ∀ᶠ r in nhdsLT ρ, 0 < r ∧ ∃ R₀ : ℝ, r < R₀ ∧ f.OnOpenDisc R₀ := by
  filter_upwards [eventually_lt_radius_of_le hρ] with r ⟨hr0, hrad⟩
  rcases eq_or_ne f.radius ⊤ with htop | hfin
  · exact ⟨hr0, r + 1, lt_add_one r, onOpenDisc_of_ofReal_le_radius (htop ▸ le_top)⟩
  · have htr : 0 < f.radius.toReal :=
      ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr hr0).trans hrad).ne' hfin
    exact ⟨hr0, f.radius.toReal,
      (ENNReal.ofReal_lt_ofReal_iff htr).mp (by rwa [ENNReal.ofReal_toReal hfin]),
      onOpenDisc_of_ofReal_le_radius (ENNReal.ofReal_toReal hfin).le⟩

/-! ### Polar Cauchy Coefficient Integral Formula -/

private lemma norm_mul_cexp_I_mul {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Complex.norm_exp_I_mul_ofReal, mul_one]

/-- Continuity of `θ ↦ f.evalAt (r * exp (i θ))` for a real power series `f` on the open disc of
radius `R₀` and any `0 ≤ r < R₀`. -/
theorem OnOpenDisc.continuous_evalAt_circle {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 ≤ r) (hr : r < R₀) :
    Continuous fun θ : ℝ ↦ f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have heq : (fun θ : ℝ ↦ f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))) = fun θ : ℝ ↦
      ∑' k : ℕ, ((coeff k f : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k := by
    ext θ; have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ < R₀ := by
      rwa [norm_mul_cexp_I_mul hr0 θ]
    simpa only [Algebra.smul_def, Complex.coe_algebraMap] using
      (hf.hasSum_evalAt hnorm).tsum_eq.symm
  rw [heq]; refine continuous_tsum (fun k ↦ by fun_prop)
    (hf.summable_norm_coeff_mul_pow (by rwa [abs_of_nonneg hr0])) fun k θ ↦ ?_
  rw [norm_mul, Complex.norm_real, norm_pow, norm_mul_cexp_I_mul hr0 θ]

private lemma intervalIntegral_cexp_sub_mul_I (k n : ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * θ)) =
      if k = n then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hkn
  · subst hkn; simp [sub_eq_add_neg, two_mul]
  · rw [integral_exp_mul_complex
      (mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hkn)) Complex.I_ne_zero)]
    let d : ℤ := (k : ℤ) - (n : ℤ)
    rw [show (((k : ℂ) - (n : ℂ)) * Complex.I * (Real.pi : ℂ)) =
      (((k : ℂ) - (n : ℂ)) * Complex.I * ((-Real.pi : ℝ) : ℂ)) +
        (d : ℂ) * (2 * Real.pi * Complex.I) by
      rw [show (d : ℂ) = (k : ℂ) - (n : ℂ) by dsimp only [d]; push_cast; rfl]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I d, mul_one, sub_self, zero_div]

/-- **Polar Cauchy coefficient integral formula (complex form)**: for `f : ℝ⟦X⟧` on the open disc
of radius `R₀`, `0 < r < R₀`, and `n : ℕ`,
`((coeff n f : ℝ) : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * π) * ∫_{-π}^{π} f(r e^{iθ}) e^{-inθ} dθ`. -/
theorem coeff_eq_polar_integral_complex {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (n : ℕ) :
    ((coeff n f : ℝ) : ℂ) = ((r : ℂ) ^ n)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ) := by
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    ((coeff k f : ℝ) : ℂ) * (r : ℂ) ^ k * Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * θ)
  have hF_sum : HasSum (fun k ↦ ∫ θ in (-Real.pi)..Real.pi, F k θ)
      (∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ ‖coeff k f‖ * r ^ k)
      (fun k ↦ (by fun_prop : Continuous fun θ : ℝ ↦ F k θ).aestronglyMeasurable)
      (fun k ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hf.summable_norm_coeff_mul_pow (by rwa [abs_of_pos hr0]))
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦ ?_)
    · dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, show ((k : ℂ) - (n : ℂ)) * Complex.I * (θ : ℂ) =
          Complex.I * (((k : ℝ) - (n : ℝ)) * θ : ℝ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    · have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ < R₀ := by
        rwa [norm_mul_cexp_I_mul hr0.le θ]
      refine ((hf.hasSum_evalAt hnorm).mul_right
        (Complex.exp (-(n : ℂ) * Complex.I * θ))).congr_fun fun k ↦ ?_
      dsimp only [F]; rw [Algebra.smul_def, Complex.coe_algebraMap, mul_pow, ←
          Complex.exp_natCast_mul]
      rw [show Complex.exp (((k : ℂ) - (n : ℂ)) * Complex.I * (θ : ℂ)) =
        Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) by rw [← Complex.exp_add]; congr 1; ring]
      ring
  have hF_eval : ∀ k : ℕ, (if k = n then ((coeff n f : ℝ) : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ)
      else 0) = ∫ θ in (-Real.pi)..Real.pi, F k θ := fun k ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_sub_mul_I]
    split_ifs with hkn
    · subst hkn; rfl
    · simp
  rw [(hF_sum.congr_fun hF_eval).unique (hasSum_ite_eq n _)]
  field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'),
    mul_ne_zero (two_ne_zero (α := ℂ)) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- **Polar Cauchy coefficient integral formula (real-part form)**: for `f : ℝ⟦X⟧` on the open
disc of radius `R₀`, `0 < r < R₀`, and `n : ℕ`,
`coeff n f = (r ^ n)⁻¹ / (2 * π) * ∫_{-π}^{π} Re(f(r e^{iθ}) e^{-inθ}) dθ`. -/
theorem coeff_eq_polar_integral {f : ℝ⟦X⟧} {R₀ r : ℝ} (hf : f.OnOpenDisc R₀)
    (hr0 : 0 < r) (hr : r < R₀) (n : ℕ) :
    coeff n f = (r ^ n)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi, (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)).re := by
  have hc := congrArg Complex.re (coeff_eq_polar_integral_complex hf hr0 hr n)
  have hcont : Continuous fun θ : ℝ ↦
      f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ) :=
    (hf.continuous_evalAt_circle hr0.le hr).mul (by fun_prop)
  have hre : (∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)).re =
      ∫ θ in (-Real.pi)..Real.pi, (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)).symm
  rwa [Complex.ofReal_re, show (((r : ℂ) ^ n)⁻¹ / (2 * Real.pi)) =
    ((((r ^ n)⁻¹ / (2 * Real.pi) : ℝ)) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, hre] at hc

/-! ### Hayman $H$-Admissibility and Witnesses -/

/-- **Hayman $H$-admissibility**: a formal real power series `f : ℝ⟦X⟧` is $H$-admissible on
radius `ρ : ℝ≥0∞` if `0 < ρ ≤ f.radius`, `f(r) > 0` eventually as `r ↗ ρ`, both Hayman cumulants
`f.tiltedMean r` and `f.tiltedVar r` diverge to `+∞`, and there exists `θ₀ : ℝ → ℝ` with
`0 < θ₀ r < π` eventually such that `f(r e^{iθ}) / (f(r) exp(iθ a(r) - θ² b(r)/2)) → 1` uniformly
for `|θ| ≤ θ₀ r` and `√(b(r)) ‖f(r e^{iθ})‖ / f(r) → 0` uniformly for `θ₀ r ≤ |θ| ≤ π`. -/
def IsHaymanAdmissible (f : ℝ⟦X⟧) (ρ : ℝ≥0∞) : Prop :=
  0 < ρ ∧ ρ ≤ f.radius ∧ (∀ᶠ r in nhdsLT ρ, 0 < f.evalAt r) ∧
    Filter.Tendsto f.tiltedMean (nhdsLT ρ) Filter.atTop ∧
    Filter.Tendsto f.tiltedVar (nhdsLT ρ) Filter.atTop ∧
    ∃ θ₀ : ℝ → ℝ, (∀ᶠ r in nhdsLT ρ, 0 < θ₀ r ∧ θ₀ r < Real.pi) ∧
      (∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
        ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
          (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (f.tiltedMean r : ℂ) -
            (θ : ℂ) ^ 2 * (f.tiltedVar r : ℂ) / 2)) - 1‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
        Real.sqrt (f.tiltedVar r) * ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
          ε * f.evalAt r)

/-- Definitional unfolding of `PowerSeries.IsHaymanAdmissible`. -/
theorem isHaymanAdmissible_def (f : ℝ⟦X⟧) (ρ : ℝ≥0∞) :
    f.IsHaymanAdmissible ρ =
      (0 < ρ ∧ ρ ≤ f.radius ∧ (∀ᶠ r in nhdsLT ρ, 0 < f.evalAt r) ∧
        Filter.Tendsto f.tiltedMean (nhdsLT ρ) Filter.atTop ∧
        Filter.Tendsto f.tiltedVar (nhdsLT ρ) Filter.atTop ∧
        ∃ θ₀ : ℝ → ℝ, (∀ᶠ r in nhdsLT ρ, 0 < θ₀ r ∧ θ₀ r < Real.pi) ∧
          (∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
            ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
              (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (f.tiltedMean r : ℂ) -
                (θ : ℂ) ^ 2 * (f.tiltedVar r : ℂ) / 2)) - 1‖ ≤ ε) ∧
          (∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
            Real.sqrt (f.tiltedVar r) * ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
              ε * f.evalAt r)) :=
  (rfl)

/-- Logical characterization of `PowerSeries.IsHaymanAdmissible`. -/
@[simp, grind =]
theorem isHaymanAdmissible_iff (f : ℝ⟦X⟧) (ρ : ℝ≥0∞) :
    f.IsHaymanAdmissible ρ ↔
      0 < ρ ∧ ρ ≤ f.radius ∧ (∀ᶠ r in nhdsLT ρ, 0 < f.evalAt r) ∧
        Filter.Tendsto f.tiltedMean (nhdsLT ρ) Filter.atTop ∧
        Filter.Tendsto f.tiltedVar (nhdsLT ρ) Filter.atTop ∧
        ∃ θ₀ : ℝ → ℝ, (∀ᶠ r in nhdsLT ρ, 0 < θ₀ r ∧ θ₀ r < Real.pi) ∧
          (∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
            ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
              (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (f.tiltedMean r : ℂ) -
                (θ : ℂ) ^ 2 * (f.tiltedVar r : ℂ) / 2)) - 1‖ ≤ ε) ∧
          (∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
            Real.sqrt (f.tiltedVar r) * ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
              ε * f.evalAt r) :=
  (Iff.rfl)

private lemma norm_cexp_hayman_phase (θ a b : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ) - (θ : ℂ) ^ 2 * (b : ℂ) / 2)‖ =
      Real.exp (-(θ ^ 2 * b / 2)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.sub_re, Complex.mul_re, sq]

/-- **Automatic arc-width scaling law**: for any Hayman $H$-admissible series `f` on radius `ρ`
and any arc-width function `θ₀` witnessing locality and off-arc decay,
`θ₀ r * √(f.tiltedVar r) → +∞` along `nhdsLT ρ`. -/
theorem IsHaymanAdmissible.tendsto_theta0_mul_sqrt_tiltedVar {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) {θ₀ : ℝ → ℝ}
    (hθ₀ : ∀ᶠ r in nhdsLT ρ, 0 < θ₀ r ∧ θ₀ r < Real.pi)
    (hloc : ∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, |θ| ≤ θ₀ r →
      ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
        (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (f.tiltedMean r : ℂ) -
          (θ : ℂ) ^ 2 * (f.tiltedVar r : ℂ) / 2)) - 1‖ ≤ ε)
    (hdec : ∀ ε > 0, ∀ᶠ r in nhdsLT ρ, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt (f.tiltedVar r) * ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ε * f.evalAt r) :
    Filter.Tendsto (fun r ↦ θ₀ r * Real.sqrt (f.tiltedVar r)) (nhdsLT ρ) Filter.atTop := by
  obtain ⟨_, _, hfpos, _, hb, _⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  rw [Filter.tendsto_atTop]; intro M
  let M₁ : ℝ := max M 1; have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right M 1)
  filter_upwards [hfpos, hθ₀, hb.eventually (Filter.eventually_ge_atTop 1),
    hloc (1 / 2) (by norm_num), hdec ((1 / 2) * Real.exp (-(M₁ ^ 2 / 2))) (by positivity)] with
    r hfr ⟨hθpos, hθpi⟩ hb1 hl hd
  have hsqrt1 : 1 ≤ Real.sqrt (f.tiltedVar r) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb1
  have habs : |θ₀ r| = θ₀ r := abs_of_pos hθpos
  have hl0 := hl (θ₀ r) habs.le; have hd0 := hd (θ₀ r) habs.ge (habs.le.trans hθpi.le)
  have htri := norm_sub_norm_le (1 : ℂ) (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * (θ₀ r))) /
    (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ r : ℂ) * (f.tiltedMean r : ℂ) -
      (θ₀ r : ℂ) ^ 2 * (f.tiltedVar r : ℂ) / 2)))
  rw [norm_one, norm_sub_rev, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfr.le,
    norm_cexp_hayman_phase] at htri
  have hq_ge : (1 / 2 : ℝ) * (f.evalAt r * Real.exp (-(θ₀ r ^ 2 * f.tiltedVar r / 2))) ≤
      ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * (θ₀ r)))‖ :=
    (le_div_iff₀ (by positivity)).mp (by linarith)
  have hchain := hq_ge.trans ((le_mul_of_one_le_left (norm_nonneg _) hsqrt1).trans hd0)
  have hexp_le : Real.exp (-(θ₀ r ^ 2 * f.tiltedVar r / 2)) ≤ Real.exp (-(M₁ ^ 2 / 2)) := by
    nlinarith [show 0 < (1 / 2 : ℝ) * f.evalAt r by positivity]
  have hsq : M₁ ^ 2 ≤ (θ₀ r * Real.sqrt (f.tiltedVar r)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (zero_le_one.trans hb1)]; linarith [Real.exp_le_exp.mp hexp_le]
  exact (le_max_left M 1).trans (by
    nlinarith [sq_nonneg (M₁ - θ₀ r * Real.sqrt (f.tiltedVar r)),
      mul_pos hθpos (zero_lt_one.trans_le hsqrt1)])

/-- Evaluating the real formal exponential series `exp ℝ` at any `z : ℂ` yields `Complex.exp z`. -/
@[simp, grind =]
theorem evalAt_exp_complex (z : ℂ) : (exp ℝ).evalAt z = Complex.exp z := by
  rw [evalAt_def, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_exp, Algebra.smul_def, Complex.coe_algebraMap]; simp [div_eq_inv_mul]

private lemma norm_cexp_I_sub_quad_le {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖Complex.exp (Complex.I * θ) - 1 - Complex.I * θ + (θ : ℂ) ^ 2 / 2‖ ≤ |θ| ^ 3 := by
  have hb := Complex.exp_bound (x := Complex.I * (θ : ℂ)) (by simpa using hθ) (n := 3) (by decide)
  have hsum : (∑ m ∈ Finset.range 3, (Complex.I * (θ : ℂ)) ^ m / m.factorial) =
      1 + Complex.I * θ - (θ : ℂ) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq]; ring
  rw [hsum, show Complex.exp (Complex.I * θ) - (1 + Complex.I * θ - (θ : ℂ) ^ 2 / 2) =
    Complex.exp (Complex.I * θ) - 1 - Complex.I * θ + (θ : ℂ) ^ 2 / 2 by ring,
    show ‖Complex.I * (θ : ℂ)‖ = |θ| by simp] at hb
  have hc : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) ≤ 1 := by norm_num [Nat.factorial]
  exact hb.trans (by nlinarith [pow_nonneg (abs_nonneg θ) 3])

private lemma one_sub_cos_ge_mul_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsin_sq : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith)) 2
  have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ]; have h2 := Real.cos_two_mul' (|θ| / 2)
    rw [show 2 * (|θ| / 2) = |θ| by ring] at h2; linarith [Real.sin_sq_add_cos_sq (|θ| / 2)]
  have heq : (2 / Real.pi ^ 2) * θ ^ 2 = 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp [Real.pi_ne_zero]
  linarith

private lemma eventually_sqrt_mul_exp_cos_sub_one_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in Filter.atTop, ∀ θ : ℝ, r ^ (-(2 / 5 : ℝ)) ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt r * Real.exp (r * Real.cos θ - r) ≤ ε := by
  let c : ℝ := 2 / Real.pi ^ 2; have hc : 0 < c := by positivity
  have htend : Filter.Tendsto (fun u : ℝ ↦ u ^ 3 * Real.exp (-c * u)) Filter.atTop (𝓝 0) := by
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (Filter.tendsto_id.const_mul_atTop hc)).const_mul (c⁻¹ ^ 3)
    rw [mul_zero] at h2
    refine h2.congr fun u ↦ ?_
    dsimp only [Function.comp_apply, id_eq]; rw [mul_pow, neg_mul]; field_simp [hc.ne']
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    (htend.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5))).eventually
      (Metric.ball_mem_nhds 0 hε)] with r hr hball θ hθ₀ hθpi
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hcos := (mul_le_mul_of_nonneg_left (show (r ^ (-(2 / 5 : ℝ))) ^ 2 ≤ θ ^ 2 by
    rw [← sq_abs θ]; exact pow_le_pow_left₀ (Real.rpow_nonneg hr0.le _) hθ₀ 2) hc.le).trans
    (one_sub_cos_ge_mul_sq hθpi)
  have hexp_le : Real.exp (r * Real.cos θ - r) ≤ Real.exp (-c * r ^ (1 / 5 : ℝ)) := by
    have hrc := mul_le_mul_of_nonneg_left hcos hr0.le
    rw [← mul_assoc, mul_comm r c, mul_assoc, show r * (r ^ (-(2 / 5 : ℝ))) ^ 2 = r ^ (1 / 5 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]; norm_num] at hrc
    exact Real.exp_le_exp.mpr (by linarith)
  have hsqrt_le : Real.sqrt r ≤ (r ^ (1 / 5 : ℝ)) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (r ^ (1 / 5 : ℝ)) 3, ← Real.rpow_mul hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hball
  rw [abs_of_pos (by positivity)] at hball
  exact (mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by positivity)).trans hball.le

/-- **Exponential Hayman witness**: the formal exponential series `exp ℝ` is Hayman $H$-admissible
with radius `⊤`. -/
theorem isHaymanAdmissible_exp : (exp ℝ).IsHaymanAdmissible ⊤ := by
  rw [isHaymanAdmissible_iff, nhdsLT_top, radius_eq_top_iff.mpr isEntire_exp_real]
  refine ⟨ENNReal.zero_lt_top, le_rfl,
    Filter.Eventually.of_forall fun r ↦ by rw [evalAt_exp_real]; exact Real.exp_pos r,
    tendsto_id.congr fun r ↦ (tiltedMean_exp_real r).symm,
    tendsto_id.congr fun r ↦ (tiltedVar_exp_real r).symm, fun r ↦ r ^ (-(2 / 5 : ℝ)), ?_, ?_, ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually
        (Iio_mem_nhds Real.pi_pos)] with r hr0 hlt
    exact ⟨Real.rpow_pos_of_pos hr0 _, hlt⟩
  · intro ε hε
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually
        (Metric.ball_mem_nhds 0 (lt_min one_half_pos (half_pos hε)))] with r hr hball θ hθ
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    rw [evalAt_exp_complex, evalAt_exp_real, tiltedMean_exp_real, tiltedVar_exp_real,
      show Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ)) / (((Real.exp r : ℝ) : ℂ) *
        Complex.exp (Complex.I * θ * (r : ℂ) - (θ : ℂ) ^ 2 * (r : ℂ) / 2)) =
        Complex.exp ((r : ℂ) * (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ +
          (θ : ℂ) ^ 2 / 2)) by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring]
    have hw_le : ‖(r : ℂ) * (Complex.exp (Complex.I * θ) - 1 - Complex.I * θ +
        (θ : ℂ) ^ 2 / 2)‖ ≤ r ^ (-(1 / 5 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        show r ^ (-(1 / 5 : ℝ)) = r * (r ^ (-(2 / 5 : ℝ))) ^ 3 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
          nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr0]; norm_num]
      exact mul_le_mul_of_nonneg_left ((norm_cexp_I_sub_quad_le (hθ.trans
        (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)))).trans
        (pow_le_pow_left₀ (abs_nonneg θ) hθ 3)) hr0.le
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hr0 _)] at hball
    have h1 := Complex.norm_exp_sub_one_le (hw_le.trans (by linarith [(lt_min_iff.mp hball).1]))
    linarith [(lt_min_iff.mp hball).2]
  · intro ε hε
    filter_upwards [eventually_sqrt_mul_exp_cos_sub_one_le hε] with r hr θ hθ₀ hθpi
    rw [evalAt_exp_complex, evalAt_exp_real, tiltedVar_exp_real,
      show ‖Complex.exp ((r : ℂ) * Complex.exp (Complex.I * θ))‖ = Real.exp (r * Real.cos θ) by
        rw [Complex.norm_exp, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]]
    have hmul := mul_le_mul_of_nonneg_right (hr θ hθ₀ hθpi) (Real.exp_pos r).le
    rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul

/-- The zero power series is never Hayman $H$-admissible on any radius `ρ : ℝ≥0∞`. -/
theorem not_isHaymanAdmissible_zero (ρ : ℝ≥0∞) : ¬(0 : ℝ⟦X⟧).IsHaymanAdmissible ρ := by
  intro h; obtain ⟨hρ, _, hpos, _⟩ := (isHaymanAdmissible_iff 0 ρ).mp h
  have : (nhdsLT ρ).NeBot := nhdsLT_neBot hρ
  obtain ⟨r, hr⟩ := hpos.exists; rw [evalAt_zero] at hr; exact lt_irrefl 0 hr

/-- The constant power series `1` is never Hayman $H$-admissible on any radius `ρ : ℝ≥0∞`. -/
theorem not_isHaymanAdmissible_one (ρ : ℝ≥0∞) : ¬(1 : ℝ⟦X⟧).IsHaymanAdmissible ρ := by
  intro h; obtain ⟨hρ, _, _, hmean, _⟩ := (isHaymanAdmissible_iff 1 ρ).mp h
  have : (nhdsLT ρ).NeBot := nhdsLT_neBot hρ
  obtain ⟨r, hr⟩ := (hmean.eventually (Filter.eventually_ge_atTop 1)).exists
  rw [tiltedMean_def, derivative_one, evalAt_zero, mul_zero, zero_div] at hr; linarith

/-- Non-vacuity witness: there exists a real formal power series that is Hayman $H$-admissible. -/
theorem exists_isHaymanAdmissible : ∃ f : ℝ⟦X⟧, ∃ ρ : ℝ≥0∞, f.IsHaymanAdmissible ρ :=
  ⟨exp ℝ, ⊤, isHaymanAdmissible_exp⟩

/-- Non-tautology witness: there exists a nontrivial real formal power series that is not Hayman
$H$-admissible on any radius. -/
theorem exists_not_isHaymanAdmissible : ∃ f : ℝ⟦X⟧, ∀ ρ : ℝ≥0∞, ¬f.IsHaymanAdmissible ρ :=
  ⟨1, not_isHaymanAdmissible_one⟩

/-! ### Hayman's Universal Saddle-Point Theorem -/

/-- **Hayman's normalized Gaussian approximation error** for `[X^n] f` at radius `r`:
`√(2π b(r)) r^n ([X^n] f) / f(r) - exp(-(a(r) - n)^2 / (2 b(r)))`, where `a = f.tiltedMean` and
`b = f.tiltedVar`. -/
noncomputable def haymanError (f : ℝ⟦X⟧) (r : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * f.tiltedVar r) * r ^ n * coeff n f / f.evalAt r -
    Real.exp (-((f.tiltedMean r - (n : ℝ)) ^ 2) / (2 * f.tiltedVar r))

/-- Definitional unfolding of `PowerSeries.haymanError`. -/
theorem haymanError_def (f : ℝ⟦X⟧) (r : ℝ) (n : ℕ) :
    f.haymanError r n =
      Real.sqrt (2 * Real.pi * f.tiltedVar r) * r ^ n * coeff n f / f.evalAt r -
        Real.exp (-((f.tiltedMean r - (n : ℝ)) ^ 2) / (2 * f.tiltedVar r)) :=
  (rfl)

/-- Exact algebraic decomposition of `[X^n] f` into its Gaussian saddle-point main term plus
`PowerSeries.haymanError` whenever `0 < r`, `0 < f.evalAt r`, and `0 < f.tiltedVar r`. -/
theorem coeff_eq_gaussian_add_error {f : ℝ⟦X⟧} {r : ℝ} (hr : 0 < r) (hfr : 0 < f.evalAt r)
    (hb : 0 < f.tiltedVar r) (n : ℕ) :
    coeff n f = f.evalAt r / Real.sqrt (2 * Real.pi * f.tiltedVar r) * (r ^ n)⁻¹ *
      (Real.exp (-((f.tiltedMean r - (n : ℝ)) ^ 2) / (2 * f.tiltedVar r)) + f.haymanError r n) := by
  rw [haymanError_def, add_sub_cancel]
  have hsqrt : Real.sqrt (2 * Real.pi * f.tiltedVar r) ≠ 0 := by positivity
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  field_simp [hfr.ne']

/-- Along `nhdsLT ρ` for a Hayman $H$-admissible series, every coefficient `[X^n] f` eventually
satisfies the exact Gaussian-plus-error identity uniformly in `n : ℕ`. -/
theorem IsHaymanAdmissible.coeff_eq_gaussian_add_error {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) :
    ∀ᶠ r in nhdsLT ρ, ∀ n : ℕ,
      coeff n f = f.evalAt r / Real.sqrt (2 * Real.pi * f.tiltedVar r) * (r ^ n)⁻¹ *
        (Real.exp (-((f.tiltedMean r - (n : ℝ)) ^ 2) / (2 * f.tiltedVar r)) +
          f.haymanError r n) := by
  obtain ⟨_, hrad, hfpos, _, hb, _⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  filter_upwards [eventually_lt_radius_of_le hrad, hfpos,
    hb.eventually (Filter.eventually_gt_atTop 0)] with r ⟨hr0, _⟩ hfr hb0 n
  exact PowerSeries.coeff_eq_gaussian_add_error hr0 hfr hb0 n

private lemma gaussian_fourier_hayman (a b : ℝ) (hb : 0 < b) (n : ℕ) :
    ((Real.sqrt b / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
      (∫ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) * (θ : ℂ) -
        ((b : ℂ) / 2) * (θ : ℂ) ^ 2)) =
      (Real.exp (-((a - (n : ℝ)) ^ 2) / (2 * b)) : ℂ) := by
  rw [show (∫ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) * (θ : ℂ) -
      ((b : ℂ) / 2) * (θ : ℂ) ^ 2)) = ∫ θ : ℝ, Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) *
        (θ : ℂ)) * Complex.exp (-((b : ℂ) / 2) * (θ : ℂ) ^ 2) by
      congr 1; ext θ; rw [← Complex.exp_add]; congr 1; ring,
    fourierIntegral_gaussian (show 0 < ((b : ℂ) / 2).re by simp [hb]) ((a : ℂ) - n)]
  have hcpow : ((Real.pi : ℂ) / ((b : ℂ) / 2)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (2 * Real.pi / b) : ℂ) := by
    rw [show ((Real.pi : ℂ) / ((b : ℂ) / 2)) = (((2 * Real.pi / b : ℝ)) : ℂ) by
      push_cast; field_simp, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; norm_num
  have hexp_eq : Complex.exp (-((a : ℂ) - (n : ℂ)) ^ 2 / (4 * ((b : ℂ) / 2))) =
      (Real.exp (-((a - (n : ℝ)) ^ 2) / (2 * b)) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hcpow, hexp_eq, ← mul_assoc, ← Complex.ofReal_mul,
    show Real.sqrt b / Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi / b) = 1 by
      rw [Real.sqrt_div (by positivity)]
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr (by positivity)).ne'],
    Complex.ofReal_one, one_mul]

private lemma tendsto_gaussian_tail_compl :
    Filter.Tendsto (fun T : ℝ ↦ ∫ u in (Set.Ioc (-T) T)ᶜ, Real.exp (-(u ^ 2 / 2)))
      Filter.atTop (𝓝 0) := by
  have hint : Integrable fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)) := by
    simpa only [show ∀ u : ℝ, -(u ^ 2 / 2) = -(1 / 2) * u ^ 2 by intro u; ring] using
      integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  have hsub := (tendsto_const_nhds (x := ∫ u : ℝ, Real.exp (-(u ^ 2 / 2)))).sub
    (intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id)
  rw [sub_self] at hsub; refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hint
  have hioc : ∫ u in (-T)..T, Real.exp (-(u ^ 2 / 2)) =
      ∫ u in Set.Ioc (-T) T, Real.exp (-(u ^ 2 / 2)) :=
    intervalIntegral.integral_of_le (by linarith)
  dsimp only [id_eq]; linarith

private lemma integral_compl_Ioc_scale {b θ₀ : ℝ} (hb : 0 < b) :
    (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, Real.exp (-(b * θ ^ 2 / 2))) = (Real.sqrt b)⁻¹ *
      ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ, Real.exp (-(u ^ 2 / 2)) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hpre : (fun θ : ℝ ↦ Real.sqrt b * θ) ⁻¹'
      (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ = (Set.Ioc (-θ₀) θ₀)ᶜ := by
    ext θ; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioc]
    constructor <;> intro h ⟨h1, h2⟩ <;> exact h ⟨by nlinarith, by nlinarith⟩
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc.compl,
    ← MeasureTheory.integral_indicator measurableSet_Ioc.compl]
  have hind : ∀ θ : ℝ, ((Set.Ioc (-θ₀) θ₀)ᶜ.indicator (fun t : ℝ ↦ Real.exp (-(b * t ^ 2 / 2)))) θ
      = ((Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ.indicator
        (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))) (Real.sqrt b * θ) := fun θ ↦ by
    by_cases hmem : θ ∈ (Set.Ioc (-θ₀) θ₀)ᶜ
    · have hmem' : Real.sqrt b * θ ∈ (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ := by
        rwa [← hpre] at hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', mul_pow, Real.sq_sqrt hb.le]
    · have hmem' : Real.sqrt b * θ ∉ (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ := by
        rwa [← hpre] at hmem
      simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  simp_rw [hind]
  rw [Measure.integral_comp_mul_left (g := (Set.Ioc (-(θ₀ * Real.sqrt b))
      (θ₀ * Real.sqrt b))ᶜ.indicator fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) (Real.sqrt b),
    abs_of_pos (inv_pos.mpr hs), smul_eq_mul]

private lemma intervalIntegral_exp_neg_sq_le {b θ₀ : ℝ} (hb : 0 < b) (hθ : 0 < θ₀) :
    (∫ θ in (-θ₀)..θ₀, Real.exp (-(b * θ ^ 2 / 2))) ≤ Real.sqrt (2 * Real.pi / b) := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hg : Integrable fun θ : ℝ ↦ Real.exp (-(b * θ ^ 2 / 2)) := by
    simpa only [show ∀ θ : ℝ, -(b * θ ^ 2 / 2) = -(b / 2) * θ ^ 2 by intro θ; ring] using
      integrable_exp_neg_mul_sq (b := b / 2) (by positivity)
  refine (MeasureTheory.setIntegral_le_integral hg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
  simpa only [show ∀ θ : ℝ, -(b * θ ^ 2 / 2) = -(b / 2) * θ ^ 2 by intro θ; ring,
    div_div_eq_mul_div, mul_comm Real.pi 2] using integral_gaussian (b / 2)

private lemma abs_haymanError_le_of_bounds {f : ℝ⟦X⟧} {R₀ r θ₀ ε : ℝ}
    (hdisc : f.OnOpenDisc R₀) (hr0 : 0 < r) (hrR₀ : r < R₀) (hfr : 0 < f.evalAt r)
    (hb0 : 0 < f.tiltedVar r) (hθpos : 0 < θ₀) (hθpi : θ₀ < Real.pi) (hε : 0 < ε)
    (hl : ∀ θ : ℝ, |θ| ≤ θ₀ →
      ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
        (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (f.tiltedMean r : ℂ) -
          (θ : ℂ) ^ 2 * (f.tiltedVar r : ℂ) / 2)) - 1‖ ≤ ε / 3)
    (hd : ∀ θ : ℝ, θ₀ ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt (f.tiltedVar r) * ‖f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
        ε / (3 * Real.sqrt (2 * Real.pi)) * f.evalAt r)
    (htail : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt (f.tiltedVar r)))
        (θ₀ * Real.sqrt (f.tiltedVar r)))ᶜ, Real.exp (-(u ^ 2 / 2)) ≤ ε / 3) (n : ℕ) :
    |f.haymanError r n| ≤ ε := by
  set a : ℝ := f.tiltedMean r; set b : ℝ := f.tiltedVar r
  set c_r : ℝ := Real.sqrt b / Real.sqrt (2 * Real.pi); have hc_pos : 0 < c_r := by positivity
  let H : ℝ → ℂ := fun θ ↦ (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
    ((f.evalAt r : ℝ) : ℂ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)
  let G : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * ((a : ℂ) - (n : ℂ)) * (θ : ℂ) - ((b : ℂ) / 2) * (θ : ℂ) ^ 2)
  have hH_cont : Continuous H :=
    ((hdisc.continuous_evalAt_circle hr0.le hrR₀).div_const _).mul (by fun_prop)
  have hG_cont : Continuous G := by fun_prop
  have hG_int : Integrable G :=
    (integrable_cexp_quadratic (show 0 < ((b : ℂ) / 2).re by simp [hb0])
      (Complex.I * ((a : ℂ) - (n : ℂ))) 0).congr
      (ae_of_all _ fun θ ↦ by dsimp only [G]; congr 1; ring)
  have hG_norm : ∀ θ : ℝ, ‖G θ‖ = Real.exp (-(b * θ ^ 2 / 2)) := fun θ ↦ by
    dsimp only [G]; rw [Complex.norm_exp]; congr 1; simp [Complex.sub_re, Complex.mul_re, sq]; ring
  have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
  have hsq2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hmain_eq : (f.haymanError r n : ℂ) =
      (c_r : ℂ) * ((∫ θ in (-Real.pi)..Real.pi, H θ) - ∫ θ : ℝ, G θ) := by
    have hterm1 : ((Real.sqrt (2 * Real.pi * b) * r ^ n * coeff n f / f.evalAt r : ℝ) : ℂ) =
        (c_r : ℂ) * ∫ θ in (-Real.pi)..Real.pi, H θ := by
      push_cast; rw [coeff_eq_polar_integral_complex hdisc hr0 hrR₀ n]
      rw [show (∫ θ in (-Real.pi)..Real.pi, H θ) = (((f.evalAt r : ℝ) : ℂ))⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (-(n : ℂ) * Complex.I * θ) by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; dsimp only [H]; ring,
        ← show (Real.sqrt (2 * Real.pi * b) : ℂ) / (2 * Real.pi : ℂ) = (c_r : ℂ) by
          exact_mod_cast show Real.sqrt (2 * Real.pi * b) / (2 * Real.pi) = c_r by
            dsimp only [c_r]; rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
            field_simp; linarith]
      set I_int : ℂ := ∫ θ in (-Real.pi)..Real.pi,
        f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) * Complex.exp (-(n : ℂ) * Complex.I * θ)
      field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr0.ne'),
        Complex.ofReal_ne_zero.mpr hfr.ne']
    have hterm2 : (c_r : ℂ) * ∫ θ : ℝ, G θ = (Real.exp (-((a - (n : ℝ)) ^ 2) / (2 * b)) : ℂ) :=
      gaussian_fourier_hayman a b hb0 n
    rw [haymanError_def, Complex.ofReal_sub, hterm1, ← hterm2, mul_sub]
  have hdiff_split : (∫ θ in (-Real.pi)..Real.pi, H θ) - (∫ θ : ℝ, G θ) =
      (∫ θ in (-θ₀)..θ₀, (H θ - G θ)) + (∫ θ in (-Real.pi)..(-θ₀), H θ) +
        (∫ θ in θ₀..Real.pi, H θ) - (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hH_cont.intervalIntegrable (μ := volume) (-Real.pi) θ₀)
        (hH_cont.intervalIntegrable (μ := volume) θ₀ Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hH_cont.intervalIntegrable (μ := volume) (-Real.pi) (-θ₀))
        (hH_cont.intervalIntegrable (μ := volume) (-θ₀) θ₀),
      show (∫ θ : ℝ, G θ) = (∫ θ in (-θ₀)..θ₀, G θ) + ∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact (MeasureTheory.integral_add_compl measurableSet_Ioc hG_int).symm,
      intervalIntegral.integral_sub (hH_cont.intervalIntegrable _ _)
        (hG_cont.intervalIntegrable _ _)]; ring
  have hB1 : c_r * ‖∫ θ in (-θ₀)..θ₀, (H θ - G θ)‖ ≤ ε / 3 := by
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (f := fun θ ↦ H θ - G θ)
      (by linarith : -θ₀ ≤ θ₀) (ae_of_all _ fun θ hθ ↦ by
        rw [show H θ - G θ = (f.evalAt ((r : ℂ) * Complex.exp (Complex.I * θ)) /
            (((f.evalAt r : ℝ) : ℂ) * Complex.exp (Complex.I * θ * (a : ℂ) -
              (θ : ℂ) ^ 2 * (b : ℂ) / 2)) - 1) * G θ by
          rw [sub_mul, one_mul, show G θ = Complex.exp (Complex.I * (θ : ℂ) * (a : ℂ) -
            (θ : ℂ) ^ 2 * (b : ℂ) / 2) * Complex.exp (-(n : ℂ) * Complex.I * (θ : ℂ)) by
            dsimp only [G]; rw [← Complex.exp_add]; congr 1; ring]
          dsimp only [H]; field_simp [Complex.exp_ne_zero _, Complex.ofReal_ne_zero.mpr hfr.ne'],
          norm_mul, hG_norm]
        exact mul_le_mul_of_nonneg_right (hl θ (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)) (Real.exp_pos _).le)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        (ε / 3) * Real.exp (-(b * θ ^ 2 / 2))).intervalIntegrable (μ := volume) _ _)
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    have hcmul : c_r * Real.sqrt (2 * Real.pi / b) = 1 := by
      dsimp only [c_r]; rw [Real.sqrt_div (by positivity)]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hnorm_le hc_pos.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (intervalIntegral_exp_neg_sq_le hb0 hθpos) (by positivity : 0 ≤ ε / 3)) hc_pos.le]
  have hB2 : c_r * (‖∫ θ in (-Real.pi)..(-θ₀), H θ‖ + ‖∫ θ in θ₀..Real.pi, H θ‖) ≤ ε / 3 := by
    have hseg : ∀ u v : ℝ, u ≤ v → v - u ≤ Real.pi →
        (∀ θ ∈ Set.Ioc u v, θ₀ ≤ |θ| ∧ |θ| ≤ Real.pi) →
        ‖∫ θ in u..v, H θ‖ ≤ (ε / (3 * Real.sqrt (2 * Real.pi)) / Real.sqrt b) * Real.pi :=
      fun u v huv hlen hmem ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ by
        rw [Set.uIoc_of_le huv] at hθ; obtain ⟨h1, h2⟩ := hmem θ hθ
        dsimp only [H]; rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hfr.le,
          show -(n : ℂ) * Complex.I * (θ : ℂ) = Complex.I * (-(n : ℝ) * θ : ℝ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, mul_one, div_le_iff₀ hfr, div_mul_eq_mul_div,
          le_div_iff₀ (Real.sqrt_pos.mpr hb0)]; linarith [hd θ h1 h2]).trans
        (mul_le_mul_of_nonneg_left (by rwa [abs_of_nonneg (sub_nonneg.mpr huv)]) (by positivity))
    have hleft := hseg (-Real.pi) (-θ₀) (by linarith) (by linarith) fun θ hθ ↦
      ⟨by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2],
        abs_le.mpr ⟨hθ.1.le, by linarith [hθ.2, hθpos]⟩⟩
    have hright := hseg θ₀ Real.pi hθpi.le (by linarith) fun θ hθ ↦
      ⟨by rw [abs_of_pos (hθpos.trans hθ.1)]; exact hθ.1.le,
        abs_le.mpr ⟨by linarith [hθ.1, hθpos], hθ.2⟩⟩
    have hcalc : c_r * (2 * ((ε / (3 * Real.sqrt (2 * Real.pi)) / Real.sqrt b) * Real.pi)) =
        ε / 3 := by dsimp only [c_r]; field_simp; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hleft hright) hc_pos.le]
  have hB3 : c_r * ‖∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ‖ ≤ ε / 3 := by
    have h2 := mul_le_mul_of_nonneg_left (show ‖∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ‖ ≤
      (Real.sqrt b)⁻¹ * ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ,
        Real.exp (-(u ^ 2 / 2)) by
      rw [← integral_compl_Ioc_scale hb0]
      simpa only [hG_norm] using MeasureTheory.norm_integral_le_integral_norm G) hc_pos.le
    rw [show c_r * ((Real.sqrt b)⁻¹ * ∫ u in (Set.Ioc (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ,
      Real.exp (-(u ^ 2 / 2))) = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (Set.Ioc
        (-(θ₀ * Real.sqrt b)) (θ₀ * Real.sqrt b))ᶜ, Real.exp (-(u ^ 2 / 2)) by
      dsimp only [c_r]; field_simp] at h2; exact h2.trans htail
  rw [show |f.haymanError r n| = ‖(f.haymanError r n : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs],
    hmain_eq, hdiff_split, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  nlinarith [norm_sub_le ((∫ θ in (-θ₀)..θ₀, (H θ - G θ)) + (∫ θ in (-Real.pi)..(-θ₀), H θ) +
      (∫ θ in θ₀..Real.pi, H θ)) (∫ θ in (Set.Ioc (-θ₀) θ₀)ᶜ, G θ),
    norm_add_le ((∫ θ in (-θ₀)..θ₀, (H θ - G θ)) + (∫ θ in (-Real.pi)..(-θ₀), H θ))
      (∫ θ in θ₀..Real.pi, H θ),
    norm_add_le (∫ θ in (-θ₀)..θ₀, (H θ - G θ)) (∫ θ in (-Real.pi)..(-θ₀), H θ)]

/-- **Hayman's Universal Saddle-Point Theorem**: for every Hayman $H$-admissible power series `f`
on radius `ρ`, `f.haymanError r n → 0` as `r ↗ ρ` along `nhdsLT ρ`, **uniformly over all
`n : ℕ`** (including `n = 0`). -/
theorem IsHaymanAdmissible.eventually_abs_haymanError_le {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in nhdsLT ρ, ∀ n : ℕ, |f.haymanError r n| ≤ ε := by
  obtain ⟨_, hrad, hfpos, _, hb, θ₀, hθ₀, hloc, hdec⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  have htail_lim : Filter.Tendsto (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ u in (Set.Ioc (-(θ₀ r * Real.sqrt (f.tiltedVar r)))
        (θ₀ r * Real.sqrt (f.tiltedVar r)))ᶜ, Real.exp (-(u ^ 2 / 2))) (nhdsLT ρ) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_gaussian_tail_compl.comp
      (hf.tendsto_theta0_mul_sqrt_tiltedVar hθ₀ hloc hdec)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  filter_upwards [eventually_exists_onOpenDisc_of_le hrad, hfpos,
    hb.eventually (Filter.eventually_gt_atTop 0), hθ₀, hloc (ε / 3) (by positivity),
    hdec (ε / (3 * Real.sqrt (2 * Real.pi))) (by positivity),
    htail_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))] with
    r ⟨hr0, R₀, hrR₀, hdisc⟩ hfr hb0 ⟨hθpos, hθpi⟩ hl hd htail n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioc.compl
      fun _ _ ↦ (Real.exp_pos _).le))] at htail
  exact abs_haymanError_le_of_bounds hdisc hr0 hrR₀ hfr hb0 hθpos hθpi hε hl hd htail.le n

/-- Along `nhdsLT ρ` for a Hayman $H$-admissible series, the error range
`Set.range (fun n ↦ |f.haymanError r n|)` is eventually bounded above (guarding `⨆ n`). -/
theorem IsHaymanAdmissible.eventually_bddAbove_range_abs_haymanError {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) :
    ∀ᶠ r in nhdsLT ρ, BddAbove (Set.range fun n : ℕ ↦ |f.haymanError r n|) :=
  (hf.eventually_abs_haymanError_le zero_lt_one).mono fun _ hr ↦ ⟨1, Set.forall_mem_range.mpr hr⟩

/-- **Supremum convergence of Hayman's error**: for a Hayman $H$-admissible series `f` on radius
`ρ`, `⨆ n : ℕ, |f.haymanError r n| → 0` as `r ↗ ρ` along `nhdsLT ρ`. -/
theorem IsHaymanAdmissible.tendsto_iSup_abs_haymanError {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) :
    Filter.Tendsto (fun r ↦ ⨆ n : ℕ, |f.haymanError r n|) (nhdsLT ρ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hf.eventually_abs_haymanError_le (half_pos hε)] with r hr
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ |f.haymanError r n|) :=
    ⟨ε / 2, Set.forall_mem_range.mpr hr⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_ciSup_of_le hbdd 0 (abs_nonneg _))]
  exact (ciSup_le hr).trans_lt (half_lt_self hε)

/-! ### Near-Saddle Asymptotic Corollaries -/

private lemma exp_neg_sq_div_le_one (x : ℝ) {b : ℝ} (hb : 0 < b) :
    Real.exp (-(x ^ 2) / (2 * b)) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private lemma tendsto_exp_neg_sq_div_two {a b : ℕ → ℝ}
    (hsq : Tendsto (fun n : ℕ ↦ (a n - (n : ℝ)) ^ 2 / b n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((a n - (n : ℝ)) ^ 2) / (2 * b n))) atTop (𝓝 1) := by
  have h := hsq.neg.div_const 2; rw [neg_zero, zero_div] at h
  simpa only [Function.comp_def, Real.exp_zero] using
    (Real.continuous_exp.tendsto 0).comp (h.congr fun _ ↦ by ring)

/-- **Near-saddle coefficient equivalence**: if `f` is Hayman $H$-admissible on radius `ρ` and
`r : ℕ → ℝ` approaches `ρ` along `nhdsLT ρ` with
`(f.tiltedMean (r n) - n)² / f.tiltedVar (r n) → 0`, then
`[X^n] f ~ f(r n) / √(2π f.tiltedVar (r n)) * (r n ^ n)⁻¹` as `n → ∞`. -/
theorem IsHaymanAdmissible.isEquivalent_coeff_of_tendsto_sq_div {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhdsLT ρ))
    (hsq : Filter.Tendsto (fun n : ℕ ↦ (f.tiltedMean (r n) - (n : ℝ)) ^ 2 / f.tiltedVar (r n))
      Filter.atTop (𝓝 0)) :
    (fun n : ℕ ↦ coeff n f) ~[Filter.atTop]
      fun n : ℕ ↦ f.evalAt (r n) / Real.sqrt (2 * Real.pi * f.tiltedVar (r n)) * (r n ^ n)⁻¹ := by
  obtain ⟨_, hrad, hfpos, _, hb, _⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  have herr_tend : Filter.Tendsto (fun n : ℕ ↦ f.haymanError (r n) n) Filter.atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ (hr.eventually
      (hf.eventually_abs_haymanError_le (half_pos hε))).mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero]; exact (hn n).trans_lt (half_lt_self hε)
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine ((add_zero (1 : ℝ)) ▸ (tendsto_exp_neg_sq_div_two hsq).add herr_tend).congr' ?_
  filter_upwards [hr.eventually (eventually_lt_radius_of_le hrad), hr.eventually hfpos,
    hr.eventually (hb.eventually (Filter.eventually_gt_atTop 0)),
    hr.eventually hf.coeff_eq_gaussian_add_error] with n ⟨hr0, _⟩ hfr hb0 heq
  have hpos : 0 < f.evalAt (r n) / Real.sqrt (2 * Real.pi * f.tiltedVar (r n)) * (r n ^ n)⁻¹ := by
    positivity
  simp only [Pi.div_apply, heq n, mul_div_cancel_left₀ _ hpos.ne']

/-- **Uniform Gaussian coefficient-ratio approximation**: under the near-saddle hypotheses, for
every `ε > 0`, eventually for all `n` and all `k ≤ n`,
`|coeff (n - k) f / (r n ^ k * coeff n f) - exp(-((a(r n) - (n - k))²) / (2 b(r n)))| ≤ ε`. -/
theorem IsHaymanAdmissible.eventually_abs_coeff_sub_div_sub_exp_le {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhdsLT ρ))
    (hsq : Filter.Tendsto (fun n : ℕ ↦ (f.tiltedMean (r n) - (n : ℝ)) ^ 2 / f.tiltedVar (r n))
      Filter.atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k ≤ n,
      |coeff (n - k) f / (r n ^ k * coeff n f) -
        Real.exp (-((f.tiltedMean (r n) - ((n - k : ℕ) : ℝ)) ^ 2) /
          (2 * f.tiltedVar (r n)))| ≤ ε := by
  obtain ⟨_, hrad, hfpos, _, hb, _⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  let δ : ℝ := min (1 / 4) (ε / 6); have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [hr.eventually (eventually_lt_radius_of_le hrad), hr.eventually hfpos,
    hr.eventually (hb.eventually (Filter.eventually_gt_atTop 0)),
    hr.eventually hf.coeff_eq_gaussian_add_error,
    hr.eventually (hf.eventually_abs_haymanError_le hδ),
    (tendsto_exp_neg_sq_div_two hsq).eventually (Metric.ball_mem_nhds 1 hδ)] with
    n ⟨hr0, _⟩ hfr hb0 heq herr hE1 k hk
  set C_n : ℝ := f.evalAt (r n) / Real.sqrt (2 * Real.pi * f.tiltedVar (r n))
  set E_k : ℝ := Real.exp (-((f.tiltedMean (r n) - ((n - k : ℕ) : ℝ)) ^ 2) /
    (2 * f.tiltedVar (r n)))
  set D_n : ℝ := Real.exp (-((f.tiltedMean (r n) - (n : ℝ)) ^ 2) /
    (2 * f.tiltedVar (r n))) + f.haymanError (r n) n
  have hD_sub : |1 - D_n| ≤ 2 * δ := by
    rw [Real.dist_eq] at hE1; have h1 := abs_le.mp hE1.le; have h2 := abs_le.mp (herr n)
    dsimp only [D_n]; rw [abs_le]; constructor <;> linarith
  have hD_ge : (1 / 2 : ℝ) ≤ D_n := by linarith [(abs_le.mp hD_sub).2, min_le_left (1 / 4) (ε / 6)]
  have hD_pos : 0 < D_n := by linarith
  have hratio : coeff (n - k) f / (r n ^ k * coeff n f) =
      (E_k + f.haymanError (r n) (n - k)) / D_n := by
    rw [heq (n - k), heq n]
    have hrpow : r n ^ k * (r n ^ n)⁻¹ = (r n ^ (n - k))⁻¹ := by
      rw [show r n ^ n = r n ^ k * r n ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hk],
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hr0.ne'), one_mul]
    change C_n * (r n ^ (n - k))⁻¹ * (E_k + f.haymanError (r n) (n - k)) /
        (r n ^ k * (C_n * (r n ^ n)⁻¹ * D_n)) = _
    rw [show r n ^ k * (C_n * (r n ^ n)⁻¹ * D_n) = C_n * (r n ^ (n - k))⁻¹ * D_n by
      rw [← hrpow]; ring, mul_div_mul_left _ _
      (mul_ne_zero (by positivity : C_n ≠ 0) (inv_ne_zero (pow_ne_zero (n - k) hr0.ne')))]
  have hEk_le : |E_k| ≤ 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact exp_neg_sq_div_le_one _ hb0
  rw [hratio, show (E_k + f.haymanError (r n) (n - k)) / D_n - E_k =
    (f.haymanError (r n) (n - k) + E_k * (1 - D_n)) / D_n by field_simp; ring,
    abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  have htri := abs_add_le (f.haymanError (r n) (n - k)) (E_k * (1 - D_n)); rw [abs_mul] at htri
  have hmul : |E_k| * |1 - D_n| ≤ 1 * (2 * δ) := mul_le_mul hEk_le hD_sub (abs_nonneg _) zero_le_one
  nlinarith [herr (n - k), min_le_right (1 / 4 : ℝ) (ε / 6)]

/-- **Uniform upper bound on shifted coefficients**: under the near-saddle hypotheses, for every
`ε > 0`, eventually for all `n` and all `k ≤ n`,
`coeff (n - k) f ≤ (1 + ε) * r n ^ k * coeff n f`. -/
theorem IsHaymanAdmissible.eventually_coeff_sub_le_mul_pow {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhdsLT ρ))
    (hsq : Filter.Tendsto (fun n : ℕ ↦ (f.tiltedMean (r n) - (n : ℝ)) ^ 2 / f.tiltedVar (r n))
      Filter.atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k ≤ n, coeff (n - k) f ≤ (1 + ε) * r n ^ k * coeff n f := by
  obtain ⟨_, hrad, hfpos, _, hb, _⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [hr.eventually (eventually_lt_radius_of_le hrad), hr.eventually hfpos,
    hr.eventually (hb.eventually (Filter.eventually_gt_atTop 0)),
    hr.eventually hf.coeff_eq_gaussian_add_error,
    hr.eventually (hf.eventually_abs_haymanError_le hq),
    (tendsto_exp_neg_sq_div_two hsq).eventually (Metric.ball_mem_nhds 1 hq),
    hf.eventually_abs_coeff_sub_div_sub_exp_le hr hsq hε] with
    n ⟨hr0, _⟩ hfr hb0 heq herr hE1 hrat k hk
  have hcn : 0 < coeff n f := by
    rw [heq n]; rw [Real.dist_eq] at hE1
    exact mul_pos (by positivity) (by linarith [(abs_le.mp hE1.le).1, (abs_le.mp (herr n)).1])
  have hdiv_le : coeff (n - k) f / (r n ^ k * coeff n f) ≤ 1 + ε := by
    linarith [(abs_le.mp (hrat k hk)).2,
      exp_neg_sq_div_le_one (f.tiltedMean (r n) - (n - k : ℕ)) hb0]
  rw [div_le_iff₀ (mul_pos (pow_pos hr0 k) hcn)] at hdiv_le; linarith

/-- **Uniform lower and upper bound on near-saddle coefficient ratios**: under the near-saddle
hypotheses, for any `δ ≥ 0` and `ε > 0`, eventually for all `n` and all `k ≤ n` satisfying
`(f.tiltedMean (r n) - (n - k))² / f.tiltedVar (r n) ≤ δ`,
`|coeff (n - k) f / (r n ^ k * coeff n f) - 1| ≤ δ / 2 + ε`. -/
theorem IsHaymanAdmissible.eventually_abs_coeff_sub_div_sub_le {f : ℝ⟦X⟧} {ρ : ℝ≥0∞}
    (hf : f.IsHaymanAdmissible ρ) {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhdsLT ρ))
    (hsq : Filter.Tendsto (fun n : ℕ ↦ (f.tiltedMean (r n) - (n : ℝ)) ^ 2 / f.tiltedVar (r n))
      Filter.atTop (𝓝 0)) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ k ≤ n,
      (f.tiltedMean (r n) - ((n - k : ℕ) : ℝ)) ^ 2 / f.tiltedVar (r n) ≤ δ →
      |coeff (n - k) f / (r n ^ k * coeff n f) - 1| ≤ δ / 2 + ε := by
  obtain ⟨_, _, _, _, hb, _⟩ := (isHaymanAdmissible_iff f ρ).mp hf
  filter_upwards [hr.eventually (hb.eventually (Filter.eventually_gt_atTop 0)),
    hf.eventually_abs_coeff_sub_div_sub_exp_le hr hsq hε] with n hb0 hrat k hk hbound
  set E_k : ℝ := Real.exp (-((f.tiltedMean (r n) - ((n - k : ℕ) : ℝ)) ^ 2) /
    (2 * f.tiltedVar (r n)))
  have hEk_le1 : E_k ≤ 1 := exp_neg_sq_div_le_one _ hb0
  have hEk_ge : 1 - δ / 2 ≤ E_k :=
    (by linarith [Real.add_one_le_exp (-δ / 2)] : 1 - δ / 2 ≤ Real.exp (-δ / 2)).trans
      (Real.exp_le_exp.mpr (by
        rw [neg_div, neg_div, show ((f.tiltedMean (r n) - ((n - k : ℕ) : ℝ)) ^ 2) /
          (2 * f.tiltedVar (r n)) = ((f.tiltedMean (r n) - ((n - k : ℕ) : ℝ)) ^ 2 /
            f.tiltedVar (r n)) / 2 by ring]; linarith))
  have h1 : |E_k - 1| ≤ δ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri := abs_add_le (coeff (n - k) f / (r n ^ k * coeff n f) - E_k) (E_k - 1)
  rw [sub_add_sub_cancel] at htri; linarith [hrat k hk]

/-! ### Leading-Monomial Ratio Bounds -/

/-- **Leading-monomial bounds on compact subintervals**: if `f : ℝ⟦X⟧` has nonnegative
coefficients, vanishes below index `m`, satisfies `0 < coeff m f`, and has convergence radius
`≥ ENNReal.ofReal ρ` (`0 < ρ`), then for every `0 < ε < 1` there exists `A > 0` such that
`coeff m f * z^m ≤ f.evalAt z ≤ coeff m f * z^m * (1 + A * z)` on `[0, (1 - ε) ρ]`, and
`1 ≤ f.evalAt z / (coeff m f * z^m) ≤ 1 + A * z` on `(0, (1 - ε) ρ]`. -/
theorem exists_leading_monomial_bounds {f : ℝ⟦X⟧} [HasNonnegCoeffs f] {m : ℕ}
    (hzero : ∀ k < m, coeff k f = 0) (hm : 0 < coeff m f) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hρrad : ENNReal.ofReal ρ ≤ f.radius) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ A > 0,
      (∀ z ∈ Set.Icc 0 ((1 - ε) * ρ),
        coeff m f * z ^ m ≤ f.evalAt z ∧ f.evalAt z ≤ coeff m f * z ^ m * (1 + A * z)) ∧
      (∀ z ∈ Set.Ioc 0 ((1 - ε) * ρ),
        1 ≤ f.evalAt z / (coeff m f * z ^ m) ∧ f.evalAt z / (coeff m f * z ^ m) ≤ 1 + A * z) := by
  have hf : f.OnOpenDisc ρ := onOpenDisc_of_ofReal_le_radius hρrad
  set R : ℝ := (1 - ε) * ρ
  have hR_pos : 0 < R := mul_pos (sub_pos.mpr hε₁) hρ; have hR_lt : R < ρ := by nlinarith
  have hsum_R : Summable fun k : ℕ ↦ coeff k f * R ^ k := by
    simpa only [smul_eq_mul] using
      (hf.hasSum_evalAt (by rwa [Real.norm_of_nonneg hR_pos.le] : ‖R‖ < ρ)).summable
  have hsum_tail : Summable fun j : ℕ ↦ coeff (j + (m + 1)) f * R ^ j := by
    refine (((summable_nat_add_iff (m + 1)).mpr hsum_R).mul_left (R ^ (m + 1))⁻¹).congr fun j ↦ ?_
    rw [pow_add]; field_simp [pow_ne_zero (m + 1) hR_pos.ne']; ring
  let S : ℝ := ∑' j : ℕ, coeff (j + (m + 1)) f * R ^ j
  have hS_nonneg : 0 ≤ S :=
    tsum_nonneg fun j ↦ mul_nonneg (coeff_nonneg f _) (pow_nonneg hR_pos.le j)
  let A : ℝ := S / coeff m f + 1
  have hIcc : ∀ z ∈ Set.Icc 0 R,
      coeff m f * z ^ m ≤ f.evalAt z ∧ f.evalAt z ≤ coeff m f * z ^ m * (1 + A * z) := by
    intro z ⟨hz0, hzR⟩; refine ⟨coeff_mul_pow_le_evalAt hf hz0 (hzR.trans_lt hR_lt) m, ?_⟩
    have hsum_z : HasSum (fun k : ℕ ↦ coeff k f * z ^ k) (f.evalAt z) := by
      simpa only [smul_eq_mul] using hf.hasSum_evalAt
        (by rw [Real.norm_of_nonneg hz0]; exact hzR.trans_lt hR_lt : ‖z‖ < ρ)
    rw [← hsum_z.tsum_eq, ← hsum_z.summable.sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.mp hk), zero_mul], zero_add]
    have htail_le : (∑' j : ℕ, coeff (j + (m + 1)) f * z ^ (j + (m + 1))) ≤ z ^ m * z * S := by
      rw [show z ^ m * z * S = ∑' j : ℕ, z ^ m * z * (coeff (j + (m + 1)) f * R ^ j) from
        tsum_mul_left.symm]
      refine ((summable_nat_add_iff (m + 1)).mpr hsum_z.summable).tsum_le_tsum (fun j ↦ ?_)
        (hsum_tail.mul_left (z ^ m * z))
      rw [show coeff (j + (m + 1)) f * z ^ (j + (m + 1)) =
        z ^ m * z * (coeff (j + (m + 1)) f * z ^ j) by rw [pow_add, pow_succ]; ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzR j) (coeff_nonneg f _)) (by positivity)
    have hSA : S ≤ coeff m f * A := by
      dsimp only [A]; rw [mul_add, mul_div_cancel₀ _ hm.ne']; linarith
    linarith [mul_le_mul_of_nonneg_left hSA (by positivity : 0 ≤ z ^ m * z)]
  refine ⟨A, by positivity, hIcc, fun z ⟨hz0, hzR⟩ ↦ ?_⟩
  have hbase : 0 < coeff m f * z ^ m := mul_pos hm (pow_pos hz0 m)
  obtain ⟨hlo, hhi⟩ := hIcc z ⟨hz0.le, hzR⟩
  exact ⟨(one_le_div hbase).mpr hlo, (div_le_iff₀ hbase).mpr (by linarith)⟩

/-- **Leading-monomial ratio bounds for nonvanishing constant term (`m = 0`)**: if `f : ℝ⟦X⟧` has
nonnegative coefficients, `0 < coeff 0 f`, and `ENNReal.ofReal ρ ≤ f.radius` (`0 < ρ`), then for
every `0 < ε < 1` there exists `A > 0` such that `1 ≤ f.evalAt z / coeff 0 f ≤ 1 + A * z` on the
entire closed interval `Set.Icc 0 ((1 - ε) * ρ)`. -/
theorem exists_leading_monomial_ratio_Icc_zero {f : ℝ⟦X⟧} [HasNonnegCoeffs f]
    (h0 : 0 < coeff 0 f) {ρ ε : ℝ} (hρ : 0 < ρ) (hρrad : ENNReal.ofReal ρ ≤ f.radius)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ A > 0, ∀ z ∈ Set.Icc 0 ((1 - ε) * ρ),
      1 ≤ f.evalAt z / coeff 0 f ∧ f.evalAt z / coeff 0 f ≤ 1 + A * z := by
  obtain ⟨A, hA, hIcc, _⟩ := exists_leading_monomial_bounds (m := 0)
    (fun k hk ↦ absurd hk (Nat.not_lt_zero k)) h0 hρ hρrad hε₀ hε₁
  refine ⟨A, hA, fun z hz ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hIcc z hz; simp only [pow_zero, mul_one] at hlo hhi
  exact ⟨(one_le_div h0).mpr hlo, (div_le_iff₀ h0).mpr (by linarith)⟩

/-! ### Sequence-Indexed Saddle-Point Asymptotics and Exponential Analytic Reduction -/

section SeqSaddle
variable {f : ℕ → ℝ⟦X⟧} {R₀ r θ₀ : ℕ → ℝ} (hdisc : ∀ᶠ n in atTop, (f n).OnOpenDisc (R₀ n))
  (hr0 : ∀ᶠ n in atTop, 0 < r n) (hrR₀ : ∀ᶠ n in atTop, r n < R₀ n)
  (hfr : ∀ᶠ n in atTop, 0 < (f n).evalAt (r n)) (hb0 : ∀ᶠ n in atTop, 0 < (f n).tiltedVar (r n))
  (hθpos : ∀ᶠ n in atTop, 0 < θ₀ n) (hθpi : ∀ᶠ n in atTop, θ₀ n < Real.pi)
  (hscale : Tendsto (fun n ↦ θ₀ n * Real.sqrt ((f n).tiltedVar (r n))) atTop atTop)
  (hloc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ, |θ| ≤ θ₀ n →
    ‖(f n).evalAt ((r n : ℂ) * Complex.exp (Complex.I * θ)) /
      ((((f n).evalAt (r n) : ℝ) : ℂ) * Complex.exp (Complex.I * θ *
        ((f n).tiltedMean (r n) : ℂ) - (θ : ℂ) ^ 2 * ((f n).tiltedVar (r n) : ℂ) / 2)) - 1‖ ≤ ε)
  (hdec : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ, θ₀ n ≤ |θ| → |θ| ≤ Real.pi →
    Real.sqrt ((f n).tiltedVar (r n)) *
      ‖(f n).evalAt ((r n : ℂ) * Complex.exp (Complex.I * θ))‖ ≤ ε * (f n).evalAt (r n))
include hdisc hr0 hrR₀ hfr hb0 hθpos hθpi hscale hloc hdec

/-- **Sequence-indexed Hayman error convergence**: if `f n` on discs `R₀ n` satisfies uniform
major-arc Gaussian approximation, minor-arc decay, and `θ₀ n * √((f n).tiltedVar (r n)) → ∞`,
then `(f n).haymanError (r n) (k n) → 0` for any index sequence `k : ℕ → ℕ`. -/
theorem tendsto_haymanError_seq_of_bounds {k : ℕ → ℕ} :
    Tendsto (fun n ↦ (f n).haymanError (r n) (k n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have htail := (tendsto_gaussian_tail_compl.comp hscale).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at htail
  filter_upwards [hdisc, hr0, hrR₀, hfr, hb0, hθpos, hθpi, hloc ((ε / 2) / 3) (by positivity),
    hdec ((ε / 2) / (3 * Real.sqrt (2 * Real.pi))) (by positivity),
    htail.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < (ε / 2) / 3))] with
    n hdn hrn hrRn hfn hbn hθpn hθin hln hdn' htn
  rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioc.compl fun _ _ ↦ (Real.exp_pos _).le))] at htn
  rw [Real.dist_eq, sub_zero]
  exact (abs_haymanError_le_of_bounds hdn hrn hrRn hfn hbn hθpn hθin (half_pos hε)
    hln hdn' htn.le (k n)).trans_lt (half_lt_self hε)

/-- **Sequence-indexed saddle-point coefficient equivalence**: under the sequence-indexed Hayman
major-arc, minor-arc, and scaling hypotheses plus `((f n).tiltedMean (r n) - n)² / b n → 0`,
`coeff n (f n) ~ (f n).evalAt (r n) / √(2π (f n).tiltedVar (r n)) * (r n ^ n)⁻¹`. -/
theorem isEquivalent_coeff_seq_of_bounds
    (hsq : Tendsto (fun n : ℕ ↦ ((f n).tiltedMean (r n) - (n : ℝ)) ^ 2 / (f n).tiltedVar (r n))
      atTop (𝓝 0)) :
    (fun n : ℕ ↦ coeff n (f n)) ~[atTop] fun n : ℕ ↦
      (f n).evalAt (r n) / Real.sqrt (2 * Real.pi * (f n).tiltedVar (r n)) * (r n ^ n)⁻¹ := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(((f n).tiltedMean (r n) - (n : ℝ)) ^ 2) /
      (2 * (f n).tiltedVar (r n)))) atTop (𝓝 1) := by
    have h := hsq.neg.div_const 2; rw [neg_zero, zero_div] at h
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp (h.congr fun _ ↦ by ring)
  refine isEquivalent_of_tendsto_one (((add_zero (1 : ℝ)) ▸ hexp.add
    (tendsto_haymanError_seq_of_bounds hdisc hr0 hrR₀ hfr hb0 hθpos hθpi hscale hloc hdec
      (k := id))).congr' ?_)
  filter_upwards [hr0, hfr, hb0] with n hrn hfn hbn
  simp only [Pi.div_apply, id_eq, coeff_eq_gaussian_add_error hrn hfn hbn n,
    mul_div_cancel_left₀ _ (by positivity : (f n).evalAt (r n) /
      Real.sqrt (2 * Real.pi * (f n).tiltedVar (r n)) * (r n ^ n)⁻¹ ≠ 0)]
end SeqSaddle

private lemma hasDerivAt_re_ofReal_comp {g : ℂ → ℂ} {x : ℝ} (hg : DifferentiableAt ℂ g x) :
    HasDerivAt (fun t : ℝ ↦ (g t).re) (deriv g x).re x := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt.comp_ofReal)

private lemma mem_ball_ofReal {R₀ x : ℝ} (hx : |x| < R₀) : (x : ℂ) ∈ Metric.ball (0 : ℂ) R₀ := by
  rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]

private lemma mem_ball_mul_cexp {R₀ r : ℝ} (hr0 : 0 ≤ r) (hr : r < R₀) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * θ) ∈ Metric.ball (0 : ℂ) R₀ := by
  rwa [Metric.mem_ball, dist_zero_right, norm_mul_cexp_I_mul hr0 θ]

/-- If `φ : ℂ → ℂ` is analytic on `Metric.ball 0 R₀` and real-valued on `Set.Ioo (-R₀) R₀`, then
every `iteratedDeriv k φ` is real-valued on `Set.Ioo (-R₀) R₀`. -/
theorem im_iteratedDeriv_ofReal_eq_zero {φ : ℂ → ℂ} {R₀ : ℝ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R₀))
    (him : ∀ x ∈ Set.Ioo (-R₀) R₀, (φ x).im = 0) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-R₀) R₀) : (iteratedDeriv k φ x).im = 0 := by
  induction k generalizing x with
  | zero => simpa only [iteratedDeriv_zero] using him x hx
  | succ k ih =>
    have hdiff : DifferentiableAt ℂ (iteratedDeriv k φ) (x : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hφ.iterated_deriv k (x : ℂ) (mem_ball_ofReal (abs_lt.mpr hx))).differentiableAt
    rw [iteratedDeriv_succ]
    exact (by simpa only [Function.comp_def, Complex.imCLM_apply] using
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt.comp_ofReal) :
      HasDerivAt (fun t : ℝ ↦ (iteratedDeriv k φ t).im) _ x).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦ ih ht))

/-- If `f.evalAt (r : ℂ) = Complex.exp (φ r)` and `(φ r).im = 0`, then
`f.evalAt r = Real.exp (φ r).re`. -/
theorem evalAt_eq_exp_of_exp_eq {f : ℝ⟦X⟧} {φ : ℂ → ℂ} {r : ℝ}
    (hfeq : f.evalAt (r : ℂ) = Complex.exp (φ r)) (him : (φ r).im = 0) :
    f.evalAt r = Real.exp (φ r).re := by
  have h := congrArg Complex.re hfeq
  rwa [evalAt_complex_ofReal, Complex.ofReal_re, Complex.exp_re, him, Real.cos_zero, mul_one] at h

section ExpAnalyticCumulants
variable {f : ℝ⟦X⟧} {φ : ℂ → ℂ} {R₀ : ℝ} (hf : f.OnOpenDisc R₀)
  (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R₀))
  (hfeq : ∀ z ∈ Metric.ball (0 : ℂ) R₀, f.evalAt z = Complex.exp (φ z))
  (him : ∀ t ∈ Set.Ioo (-R₀) R₀, (φ t).im = 0)
include hf hφ hfeq him

private lemma evalAt_derivative_eq_of_exp_analytic {x : ℝ} (hx : |x| < R₀) :
    (d⁄dX f).evalAt x = Real.exp (φ x).re * (deriv φ x).re :=
  (hf.hasDerivAt_evalAt hx).unique
    ((hasDerivAt_re_ofReal_comp (hφ x (mem_ball_ofReal hx)).differentiableAt).exp
      |>.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2)
        fun t ht ↦ evalAt_eq_exp_of_exp_eq (hfeq t (mem_ball_ofReal (abs_lt.mpr ht))) (him t ht)))

/-- **Tilted mean of an exponential-analytic series**: if `f.evalAt z = Complex.exp (φ z)` on
`Metric.ball 0 R₀` with `φ` analytic and real-valued on `Set.Ioo (-R₀) R₀`, then
`f.tiltedMean r = r * (deriv φ r).re` for every `|r| < R₀`. -/
theorem tiltedMean_eq_of_exp_analytic {r : ℝ} (hr : |r| < R₀) :
    f.tiltedMean r = r * (deriv φ r).re := by
  rw [tiltedMean_def, evalAt_derivative_eq_of_exp_analytic hf hφ hfeq him hr,
    evalAt_eq_exp_of_exp_eq (hfeq r (mem_ball_ofReal hr)) (him r (abs_lt.mp hr))]
  field_simp [(Real.exp_pos _).ne']

/-- **Tilted variance of an exponential-analytic series**: if `f.evalAt z = Complex.exp (φ z)` on
`Metric.ball 0 R₀` with `φ` analytic and real-valued on `Set.Ioo (-R₀) R₀`, then
`f.tiltedVar r = r * (deriv φ r).re + r ^ 2 * (deriv (deriv φ) r).re` for every `|r| < R₀`. -/
theorem tiltedVar_eq_of_exp_analytic {r : ℝ} (hr : |r| < R₀) :
    f.tiltedVar r = r * (deriv φ r).re + r ^ 2 * (deriv (deriv φ) r).re := by
  have hd := (hasDerivAt_re_ofReal_comp (hφ r (mem_ball_ofReal hr)).differentiableAt).exp.mul
    (hasDerivAt_re_ofReal_comp (hφ.deriv r (mem_ball_ofReal hr)).differentiableAt)
  rw [tiltedVar_def, tiltedMean_eq_of_exp_analytic hf hφ hfeq him hr,
    (hf.derivative.hasDerivAt_evalAt hr).unique (hd.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (abs_lt.mp hr).1 (abs_lt.mp hr).2) fun _ ht ↦
        evalAt_derivative_eq_of_exp_analytic hf hφ hfeq him (abs_lt.mpr ht))),
    evalAt_derivative_eq_of_exp_analytic hf hφ hfeq him hr,
    evalAt_eq_exp_of_exp_eq (hfeq r (mem_ball_ofReal hr)) (him r (abs_lt.mp hr))]
  field_simp [(Real.exp_pos _).ne']; ring

end ExpAnalyticCumulants

private lemma circle_derivs {φ : ℂ → ℂ} {R₀ r : ℝ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R₀)) (hr0 : 0 ≤ r) (hr : r < R₀) :
    let z : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp (Complex.I * t)
    let ψ : ℝ → ℂ := fun t ↦ φ (z t)
    (∀ t, HasDerivAt ψ (Complex.I * z t * deriv φ (z t)) t) ∧
    (∀ t, HasDerivAt (deriv ψ) (-(z t * deriv φ (z t)) - z t ^ 2 * deriv (deriv φ) (z t)) t) ∧
    (∀ t, HasDerivAt (iteratedDeriv 2 ψ) (-Complex.I * (z t * deriv φ (z t) +
      3 * z t ^ 2 * deriv (deriv φ) (z t) + z t ^ 3 * iteratedDeriv 3 φ (z t))) t) := by
  intro z ψ
  have hzC : ∀ w : ℂ, HasDerivAt (fun s : ℂ ↦ (r : ℂ) * Complex.exp (Complex.I * s))
      (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * w))) w := fun w ↦ by
    simpa only [Function.comp_def, mul_one, mul_comm, mul_left_comm, mul_assoc] using
      ((Complex.hasDerivAt_exp (Complex.I * w)).comp w
        ((hasDerivAt_id' w).const_mul Complex.I)).const_mul (r : ℂ)
  have hcomp : ∀ {g : ℂ → ℂ}, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) R₀) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (z s)) (Complex.I * z t * deriv g (z t)) t :=
    fun {g} hg t ↦ (by simpa only [Function.comp_def, mul_comm] using
      (hg _ (mem_ball_mul_cexp hr0 hr t)).differentiableAt.hasDerivAt.comp (t : ℂ) (hzC t) :
      HasDerivAt (fun w : ℂ ↦ g ((r : ℂ) * Complex.exp (Complex.I * w))) _ (t : ℂ)).comp_ofReal
  have h2 : ∀ t, HasDerivAt (deriv ψ)
      (-(z t * deriv φ (z t)) - z t ^ 2 * deriv (deriv φ) (z t)) t := fun t ↦ by
    rw [show deriv ψ = fun s ↦ Complex.I * z s * deriv φ (z s) from
      funext fun s ↦ (hcomp hφ s).deriv]
    convert (((hzC t).comp_ofReal.const_mul Complex.I).mul (hcomp hφ.deriv t)) using 1
    linear_combination -(z t * deriv φ (z t) + z t ^ 2 * deriv (deriv φ) (z t)) * Complex.I_sq
  refine ⟨hcomp hφ, h2, fun t ↦ ?_⟩
  rw [show iteratedDeriv 2 ψ = fun s ↦ -(z s * deriv φ (z s)) - z s ^ 2 * deriv (deriv φ) (z s)
    from funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h2 s).deriv]
  convert (((hzC t).comp_ofReal.mul (hcomp hφ.deriv t)).neg.sub
    (((hzC t).comp_ofReal.pow 2).mul (hcomp hφ.deriv.deriv t))) using 1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Pi.pow_apply, Nat.cast_ofNat]; ring

/-- **Third-derivative bound along a circle**: for `φ : ℂ → ℂ` analytic on `Metric.ball 0 R₀` and
`0 ≤ r < R₀`, at `z = r * exp (i θ)`, `‖iteratedDeriv 3 (fun t ↦ φ (r * exp (i t))) θ‖ ≤
r * ‖deriv φ z‖ + 3 * r² * ‖deriv (deriv φ) z‖ + r³ * ‖iteratedDeriv 3 φ z‖`. -/
theorem norm_iteratedDeriv_three_comp_circle_le {φ : ℂ → ℂ} {R₀ r : ℝ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : ℂ) R₀)) (hr0 : 0 ≤ r) (hr : r < R₀) (θ : ℝ) :
    ‖iteratedDeriv 3 (fun t : ℝ ↦ φ ((r : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤
      r * ‖deriv φ ((r : ℂ) * Complex.exp (Complex.I * θ))‖ +
        3 * r ^ 2 * ‖deriv (deriv φ) ((r : ℂ) * Complex.exp (Complex.I * θ))‖ +
        r ^ 3 * ‖iteratedDeriv 3 φ ((r : ℂ) * Complex.exp (Complex.I * θ))‖ := by
  rw [iteratedDeriv_succ, ((circle_derivs hφ hr0 hr).2.2 θ).deriv, norm_mul, norm_neg,
    Complex.norm_I, one_mul]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq ?_
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma norm_sub_quad_taylor_le {g : ℝ → ℂ} {θ₀ M θ : ℝ} (hg1 : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) (hg3 : Differentiable ℝ (iteratedDeriv 2 g))
    (hθ : |θ| ≤ θ₀) (hM : ∀ t ∈ Set.Icc (-θ₀) θ₀, ‖iteratedDeriv 3 g t‖ ≤ M) :
    ‖g θ - (g 0 + (θ : ℂ) * deriv g 0 +
      ((θ : ℂ) ^ 2 / 2) * iteratedDeriv 2 g 0)‖ ≤ M * |θ| ^ 3 := by
  let F : ℝ → ℂ := fun t ↦
    g t + ((θ : ℂ) - t) * deriv g t + (((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 2 g t
  have hF : ∀ t, HasDerivAt F ((((θ : ℂ) - t) ^ 2 / 2) * iteratedDeriv 3 g t) t := fun t ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ (θ : ℂ) - u) (-1) t := by
      simpa only [zero_sub, Complex.ofReal_one] using
        (hasDerivAt_const t (θ : ℂ)).fun_sub (hasDerivAt_id' t).ofReal_comp
    convert ((hg1 t).hasDerivAt.fun_add (hsub.mul (hg2 t).hasDerivAt)).fun_add
      (((hsub.fun_pow 2).div_const 2).mul (hg3 t).hasDerivAt) using 1
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.cast_ofNat]; ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 ⟨neg_nonpos.mpr ((abs_nonneg θ).trans hθ), (abs_nonneg θ).trans hθ⟩)
  have hmvt := (convex_Icc (min 0 θ) (max 0 θ)).norm_image_sub_le_of_norm_deriv_le
    (C := M * |θ| ^ 2) (fun t _ ↦ (hF t).differentiableAt) (fun t ht ↦ by
      rw [(hF t).deriv, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have ht1 : |θ - t| ≤ |θ| := by
        rcases le_total 0 θ with h | h
        · simp only [min_eq_left h, max_eq_right h] at ht
          rw [abs_of_nonneg h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        · simp only [min_eq_right h, max_eq_left h] at ht
          rw [abs_of_nonpos h, abs_le]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      have ht2 : t ∈ Set.Icc (-θ₀) θ₀ := Set.Icc_subset_Icc
        (le_min (by linarith [abs_nonneg θ]) (by linarith [neg_abs_le θ]))
        (max_le (by linarith [abs_nonneg θ]) (by linarith [le_abs_self θ])) ht
      have h1 := mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht1 2)
        zero_le_two) (hM t ht2) (norm_nonneg _) (by positivity)
      nlinarith [sq_nonneg |θ|])
    ⟨min_le_left 0 θ, le_max_left 0 θ⟩ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
  simp only [F, sub_self, Complex.ofReal_zero, sub_zero, zero_pow two_ne_zero, zero_div, zero_mul,
    add_zero, Real.norm_eq_abs] at hmvt
  rwa [mul_assoc, ← pow_succ] at hmvt

/-- **Exponential analytic sequence saddle-point theorem**: if `f n` equals `Complex.exp (φ n z)`
on `Metric.ball 0 (R₀ n)` with `φ n` analytic and real-valued on `Set.Ioo (-R₀ n) (R₀ n)`, and
`a n = r n * (deriv (φ n) (r n)).re`, `b n = a n + r n ^ 2 * (deriv (deriv (φ n)) (r n)).re`
satisfy `0 < b n`, `(a n - n)² / b n → 0`, `θ₀ n * √(b n) → ∞`, `θ₀ n ^ 3 * M₃ n → 0`, and uniform
minor-arc decay, then `coeff n (f n) ~ Real.exp (φ n (r n)).re / √(2π b n) * (r n ^ n)⁻¹`. -/
theorem isEquivalent_coeff_seq_of_exp_analytic {f : ℕ → ℝ⟦X⟧} {φ : ℕ → ℂ → ℂ}
    {R₀ r θ₀ M₃ : ℕ → ℝ} (hdisc : ∀ᶠ n in atTop, (f n).OnOpenDisc (R₀ n))
    (hr0 : ∀ᶠ n in atTop, 0 < r n) (hrR₀ : ∀ᶠ n in atTop, r n < R₀ n)
    (hθpos : ∀ᶠ n in atTop, 0 < θ₀ n) (hθpi : ∀ᶠ n in atTop, θ₀ n < Real.pi)
    (hφ : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (φ n) (Metric.ball (0 : ℂ) (R₀ n)))
    (hfeq : ∀ᶠ n in atTop, ∀ z ∈ Metric.ball (0 : ℂ) (R₀ n), (f n).evalAt z = Complex.exp (φ n z))
    (him : ∀ᶠ n in atTop, ∀ x ∈ Set.Ioo (-R₀ n) (R₀ n), (φ n x).im = 0)
    (hb0 : ∀ᶠ n in atTop,
      0 < r n * (deriv (φ n) (r n)).re + r n ^ 2 * (deriv (deriv (φ n)) (r n)).re)
    (hsq : Tendsto (fun n : ℕ ↦ (r n * (deriv (φ n) (r n)).re - (n : ℝ)) ^ 2 /
      (r n * (deriv (φ n) (r n)).re + r n ^ 2 * (deriv (deriv (φ n)) (r n)).re)) atTop (𝓝 0))
    (hscale : Tendsto (fun n : ℕ ↦ θ₀ n * Real.sqrt (r n * (deriv (φ n) (r n)).re +
      r n ^ 2 * (deriv (deriv (φ n)) (r n)).re)) atTop atTop)
    (hM₃ : ∀ᶠ n in atTop, ∀ θ ∈ Set.Icc (-θ₀ n) (θ₀ n),
      ‖iteratedDeriv 3 (fun t : ℝ ↦ φ n ((r n : ℂ) * Complex.exp (Complex.I * t))) θ‖ ≤ M₃ n)
    (hM₃_tend : Tendsto (fun n : ℕ ↦ θ₀ n ^ 3 * M₃ n) atTop (𝓝 0))
    (hdec : ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ : ℝ, θ₀ n ≤ |θ| → |θ| ≤ Real.pi →
      Real.sqrt (r n * (deriv (φ n) (r n)).re + r n ^ 2 * (deriv (deriv (φ n)) (r n)).re) *
        Real.exp ((φ n ((r n : ℂ) * Complex.exp (Complex.I * θ))).re - (φ n (r n)).re) ≤ ε) :
    (fun n : ℕ ↦ coeff n (f n)) ~[atTop] fun n : ℕ ↦
      Real.exp (φ n (r n)).re / Real.sqrt (2 * Real.pi * (r n * (deriv (φ n) (r n)).re +
        r n ^ 2 * (deriv (deriv (φ n)) (r n)).re)) * (r n ^ n)⁻¹ := by
  have hev_cum : ∀ᶠ n in atTop, (f n).evalAt (r n) = Real.exp (φ n (r n)).re ∧
      (f n).tiltedMean (r n) = r n * (deriv (φ n) (r n)).re ∧ (f n).tiltedVar (r n) =
        r n * (deriv (φ n) (r n)).re + r n ^ 2 * (deriv (deriv (φ n)) (r n)).re := by
    filter_upwards [hdisc, hr0, hrR₀, hφ, hfeq, him] with n hdn hrn hrRn hφn hfn himn
    have hrabs : |r n| < R₀ n := by rwa [abs_of_pos hrn]
    exact ⟨evalAt_eq_exp_of_exp_eq (hfn _ (mem_ball_ofReal hrabs)) (himn _ (abs_lt.mp hrabs)),
      tiltedMean_eq_of_exp_analytic hdn hφn hfn himn hrabs,
      tiltedVar_eq_of_exp_analytic hdn hφn hfn himn hrabs⟩
  refine (isEquivalent_coeff_seq_of_bounds hdisc hr0 hrR₀
    (hev_cum.mono fun _ ⟨h1, _, _⟩ ↦ h1 ▸ Real.exp_pos _)
    (by filter_upwards [hev_cum, hb0] with n ⟨_, _, h3⟩ h; rwa [h3]) hθpos hθpi
    (hscale.congr' (hev_cum.mono fun _ ⟨_, _, h3⟩ ↦ by dsimp only; rw [h3])) ?_ ?_
    (hsq.congr' (hev_cum.mono fun _ ⟨_, h2, h3⟩ ↦ by dsimp only; rw [h2, h3]))).trans
    (EventuallyEq.isEquivalent (hev_cum.mono fun _ ⟨h1, _, h3⟩ ↦ by dsimp only; rw [h1, h3]))
  · intro ε hε
    filter_upwards [hr0, hrR₀, hθpos, hφ, hfeq, him, hev_cum, hM₃,
      hM₃_tend.eventually (Metric.ball_mem_nhds 0 (lt_min one_pos (half_pos hε)))] with
      n hrn hrRn hθpn hφn hfn himn ⟨hfe, hme, hve⟩ hM3n hball θ hθ
    have himk : ∀ k : ℕ, ((iteratedDeriv k (φ n) (r n)).re : ℂ) = iteratedDeriv k (φ n) (r n) :=
      fun k ↦ Complex.ext rfl (by simpa only [Complex.ofReal_im] using
        (im_iteratedDeriv_ofReal_eq_zero hφn himn k ⟨by linarith, hrRn⟩).symm)
    obtain ⟨hd1, hd2, hd3⟩ := circle_derivs hφn hrn.le hrRn
    set ψ : ℝ → ℂ := fun t ↦ φ n ((r n : ℂ) * Complex.exp (Complex.I * t))
    have hrem := norm_sub_quad_taylor_le (fun t ↦ (hd1 t).differentiableAt)
      (fun t ↦ (hd2 t).differentiableAt) (fun t ↦ (hd3 t).differentiableAt) hθ hM3n
    rw [show (f n).evalAt ((r n : ℂ) * Complex.exp (Complex.I * θ)) /
        ((((f n).evalAt (r n) : ℝ) : ℂ) * Complex.exp (Complex.I * θ *
          ((f n).tiltedMean (r n) : ℂ) - (θ : ℂ) ^ 2 * ((f n).tiltedVar (r n) : ℂ) / 2)) =
        Complex.exp (ψ θ - (ψ 0 + (θ : ℂ) * deriv ψ 0 +
          ((θ : ℂ) ^ 2 / 2) * iteratedDeriv 2 ψ 0)) by
      rw [hfn _ (mem_ball_mul_cexp hrn.le hrRn θ), hfe, Complex.ofReal_exp,
        show ((φ n (r n)).re : ℂ) = φ n (r n) by simpa only [iteratedDeriv_zero] using himk 0,
        hme, hve, show ψ 0 = φ n (r n) by simp [ψ], (hd1 0).deriv, iteratedDeriv_succ,
        iteratedDeriv_one, (hd2 0).deriv, ← Complex.exp_add, ← Complex.exp_sub]; congr 1
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_pow,
        show ((deriv (φ n) (r n)).re : ℂ) = deriv (φ n) (r n) by
          simpa only [iteratedDeriv_one] using himk 1,
        show ((deriv (deriv (φ n)) (r n)).re : ℂ) = deriv (deriv (φ n)) (r n) by
          simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using himk 2]; ring]
    have hM0 : 0 ≤ M₃ n := (norm_nonneg _).trans (hM3n 0 ⟨neg_nonpos.mpr hθpn.le, hθpn.le⟩)
    have hrem_le : M₃ n * |θ| ^ 3 ≤ θ₀ n ^ 3 * M₃ n := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg θ) hθ 3) hM0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθpn.le 3) hM0)] at hball
    exact (Complex.norm_exp_sub_one_le ((hrem.trans hrem_le).trans
      (lt_min_iff.mp hball).1.le)).trans (by linarith [hrem.trans hrem_le, (lt_min_iff.mp hball).2])
  · intro ε hε
    filter_upwards [hr0, hrR₀, hfeq, hev_cum, hdec ε hε] with
      n hrn hrRn hfn ⟨hfe, _, hve⟩ hd θ h1 h2
    rw [hve, hfe, hfn _ (mem_ball_mul_cexp hrn.le hrRn θ), Complex.norm_exp]
    have hmul := mul_le_mul_of_nonneg_right (hd θ h1 h2) (Real.exp_pos (φ n (r n)).re).le
    rwa [mul_assoc, ← Real.exp_add, sub_add_cancel] at hmul

/-- **Nontrivial witness for `isEquivalent_coeff_seq_of_exp_analytic`**: applying the theorem to
`f n = exp ℝ`, `φ n z = z`, and `r n = n + 1` gives the shifted Stirling asymptotic for
`coeff n (exp ℝ)`. -/
theorem isEquivalent_coeff_exp_of_exp_analytic :
    (fun n : ℕ ↦ coeff n (exp ℝ)) ~[atTop] fun n : ℕ ↦
      Real.exp ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi * ((n : ℝ) + 1)) * (((n : ℝ) + 1) ^ n)⁻¹ := by
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hrp : ∀ n, 0 < r n := fun _ ↦ by dsimp only [r]; positivity
  have hd1 : deriv (fun w : ℂ ↦ w) = fun _ ↦ 1 := deriv_id''
  have hba : ∀ n, r n * (deriv (fun w : ℂ ↦ w) (r n)).re = r n ∧
      r n * (deriv (fun w : ℂ ↦ w) (r n)).re +
        r n ^ 2 * (deriv (deriv (fun w : ℂ ↦ w)) (r n)).re = r n := fun _ ↦ by simp [hd1]
  have hr_tend : Tendsto r atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  simpa only [(hba _).2, Complex.ofReal_re, r] using isEquivalent_coeff_seq_of_exp_analytic
    (f := fun _ ↦ exp ℝ) (φ := fun _ z ↦ z) (R₀ := fun n ↦ r n + 1) (r := r)
    (θ₀ := fun n ↦ r n ^ (-(2 / 5 : ℝ))) (M₃ := r)
    (Eventually.of_forall fun _ ↦ onOpenDisc_of_ofReal_le_radius (by
      rw [radius_eq_top_iff.mpr isEntire_exp_real]; exact le_top))
    (Eventually.of_forall hrp) (Eventually.of_forall fun _ ↦ lt_add_one _)
    (Eventually.of_forall fun n ↦ Real.rpow_pos_of_pos (hrp n) _)
    (Eventually.of_forall fun n ↦ (Real.rpow_le_one_of_one_le_of_nonpos
      (by dsimp only [r]; linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)).trans_lt
      (by linarith [Real.two_le_pi]))
    (Eventually.of_forall fun _ ↦ analyticOnNhd_id)
    (Eventually.of_forall fun _ z _ ↦ evalAt_exp_complex z)
    (Eventually.of_forall fun _ x _ ↦ Complex.ofReal_im x)
    (Eventually.of_forall fun n ↦ (hba n).2.symm ▸ hrp n)
    ((tendsto_inv_atTop_zero.comp hr_tend).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [(hba n).2, (hba n).1]; dsimp only [r]; ring_nf)
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hr_tend).congr fun n ↦ by
      simp only [Function.comp_apply, (hba n).2, Real.sqrt_eq_rpow]
      rw [← Real.rpow_add (hrp n)]; norm_num)
    (Eventually.of_forall fun n θ _ ↦ by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero, hd1, deriv_const', deriv_const,
        norm_one, norm_zero, mul_one, mul_zero, add_zero] using
        norm_iteratedDeriv_three_comp_circle_le (φ := fun z ↦ z) (R₀ := r n + 1)
          (r := r n) analyticOnNhd_id (hrp n).le (lt_add_one _) θ)
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hr_tend).congr fun n ↦ by
      rw [show (r n ^ (-(2 / 5 : ℝ))) ^ 3 * r n = r n ^ (-(2 / 5 : ℝ) * 3) * r n ^ (1 : ℝ) by
        rw [Real.rpow_mul (hrp n).le, Real.rpow_one]; norm_cast, ← Real.rpow_add (hrp n)]; norm_num)
    (fun ε hε ↦ (hr_tend.eventually (eventually_sqrt_mul_exp_cos_sub_one_le hε)).mono fun n hn θ
        hθ₀ hθpi ↦ by
      rw [(hba n).2, Complex.ofReal_re,
        show ((r n : ℂ) * Complex.exp (Complex.I * θ)).re = r n * Real.cos θ by
          rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
          simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]]
      exact hn θ hθ₀ hθpi)

end PowerSeries
