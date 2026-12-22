module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Fournier–Guillin Two-Regime Tail Calibration and Almost-Sure Empirical Rates

This module formalizes the general-dimension Fournier–Guillin two-regime concentration tail bound,
its closed-form confidence-radius inverse across small- and large-deviation regimes, the first
Borel–Cantelli deduction of eventual empirical $1$-Wasserstein ball containment and almost-sure
convergence on infinite i.i.d. product spaces, and sharpness of the prefactor condition $c > 1$:

1. **Two-regime tail bound**: `fournierGuillinTailBound`, regime evaluation lemmas, nonnegativity,
   positivity, and antitonicity in both radius $\varepsilon \ge 0$ and sample size
   $K \in \mathbb{N}$.
2. **Confidence-radius calibration and exact inversion**: `fournierGuillinCalibrationRadius`,
   regime evaluation lemmas, positivity, exact identity
   `fournierGuillinTailBound_calibrationRadius_eq`, and asymptotic vanishing
   `tendsto_fournierGuillinCalibrationRadius_zero`.
3. **Borel–Cantelli almost-sure empirical convergence**: on the infinite i.i.d. product space
   $(\mathbb{N} \to X, \bigotimes_{n \in \mathbb{N}} \mu)$, summable significance schedules
   $\beta_K \in (0, 1)$ yield eventual empirical $W_1$-ball containment
   (`ae_eventually_wassersteinEDist_empirical_le_calibrationRadius`) and almost-sure empirical
   $W_1$ convergence (`ae_tendsto_toReal_wassersteinEDist_empirical_zero`).
4. **Concrete two-regime witness and prefactor sharpness**: explicit evaluation at
   $(p, a, c, q, \beta) = (3, 2, 2, 1, 1/2)$ across $K = 1, 2$, and proof that $c > 1$ is
   necessary for any non-degenerate two-point law at $K = 1$
   (`one_lt_of_fournierGuillin_twoPoint`).

## Main declarations

- `MeasureTheory.fournierGuillinTailBound`, `MeasureTheory.fournierGuillinTailBound_of_le_one`,
  `MeasureTheory.fournierGuillinTailBound_of_one_lt`,
  `MeasureTheory.fournierGuillinTailBound_nonneg`,
  `MeasureTheory.fournierGuillinTailBound_pos`,
  `MeasureTheory.fournierGuillinTailBound_le_of_eps_le`,
  `MeasureTheory.antitoneOn_fournierGuillinTailBound_eps`,
  `MeasureTheory.fournierGuillinTailBound_le_of_sample_le`,
  `MeasureTheory.antitone_fournierGuillinTailBound_sample`.
- `MeasureTheory.fournierGuillinCalibrationRadius`,
  `MeasureTheory.fournierGuillinCalibrationRadius_of_le`,
  `MeasureTheory.fournierGuillinCalibrationRadius_of_lt`,
  `MeasureTheory.fournierGuillinCalibrationRadius_nonneg`,
  `MeasureTheory.fournierGuillinCalibrationRadius_pos`,
  `MeasureTheory.fournierGuillinTailBound_calibrationRadius_eq`,
  `MeasureTheory.tendsto_fournierGuillinCalibrationRadius_zero`,
  `MeasureTheory.tendsto_fournierGuillinCalibrationRadius_const_zero`.
- `MeasureTheory.ae_eventually_wassersteinEDist_empirical_le_calibrationRadius`,
  `MeasureTheory.ae_tendsto_toReal_wassersteinEDist_empirical_zero`.
- `MeasureTheory.fournierGuillinCalibration_witness`,
  `MeasureTheory.one_lt_of_fournierGuillin_twoPoint`.

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### General-Dimension Fournier–Guillin Two-Regime Tail Bound -/

section TailBound

/-- General-dimension Fournier–Guillin two-regime upper bound on empirical $1$-Wasserstein
deviations: sub-Gaussian/multiscale exponent $\max(p, 2)$ for $\varepsilon \le 1$ and moment-tail
exponent $a$ for $\varepsilon > 1$. -/
noncomputable def fournierGuillinTailBound (c q : ℝ) (p : ℕ) (a : ℝ) (K : ℕ) (ε : ℝ) : ℝ :=
  if ε ≤ 1 then c * Real.exp (-q * (K : ℝ) * ε ^ max p 2)
  else c * Real.exp (-q * (K : ℝ) * ε ^ a)

/-- Definitional unfolding of `fournierGuillinTailBound`. -/
theorem fournierGuillinTailBound_def (c q : ℝ) (p : ℕ) (a : ℝ) (K : ℕ) (ε : ℝ) :
    fournierGuillinTailBound c q p a K ε =
      if ε ≤ 1 then c * Real.exp (-q * (K : ℝ) * ε ^ max p 2)
      else c * Real.exp (-q * (K : ℝ) * ε ^ a) :=
  rfl

/-- Evaluation of `fournierGuillinTailBound` in the small-deviation regime $\varepsilon \le 1$. -/
@[simp, grind =]
theorem fournierGuillinTailBound_of_le_one {c q : ℝ} {p : ℕ} {a : ℝ} {K : ℕ} {ε : ℝ}
    (hε : ε ≤ 1) :
    fournierGuillinTailBound c q p a K ε = c * Real.exp (-q * (K : ℝ) * ε ^ max p 2) :=
  ite_eq_left hε

/-- Evaluation of `fournierGuillinTailBound` in the large-deviation regime $1 < \varepsilon$. -/
@[simp, grind =]
theorem fournierGuillinTailBound_of_one_lt {c q : ℝ} {p : ℕ} {a : ℝ} {K : ℕ} {ε : ℝ}
    (hε : 1 < ε) :
    fournierGuillinTailBound c q p a K ε = c * Real.exp (-q * (K : ℝ) * ε ^ a) :=
  ite_eq_right (not_le_of_gt hε)

/-- `fournierGuillinTailBound` is nonnegative whenever $0 \le c$. -/
theorem fournierGuillinTailBound_nonneg {c q : ℝ} {p : ℕ} {a : ℝ} {K : ℕ} {ε : ℝ}
    (hc : 0 ≤ c) :
    0 ≤ fournierGuillinTailBound c q p a K ε := by
  by_cases hε : ε ≤ 1
  · rw [fournierGuillinTailBound_of_le_one hε]
    exact mul_nonneg hc (Real.exp_pos _).le
  · rw [fournierGuillinTailBound_of_one_lt (lt_of_not_ge hε)]
    exact mul_nonneg hc (Real.exp_pos _).le

/-- `fournierGuillinTailBound` is strictly positive whenever $0 < c$. -/
theorem fournierGuillinTailBound_pos {c q : ℝ} {p : ℕ} {a : ℝ} {K : ℕ} {ε : ℝ}
    (hc : 0 < c) :
    0 < fournierGuillinTailBound c q p a K ε := by
  by_cases hε : ε ≤ 1
  · rw [fournierGuillinTailBound_of_le_one hε]
    exact mul_pos hc (Real.exp_pos _)
  · rw [fournierGuillinTailBound_of_one_lt (lt_of_not_ge hε)]
    exact mul_pos hc (Real.exp_pos _)

/-- For $0 \le c$, $0 \le q$, and $0 < a$, `fournierGuillinTailBound` is nonincreasing in the
deviation threshold $\varepsilon$ on $[0, \infty)$. -/
theorem fournierGuillinTailBound_le_of_eps_le {c q : ℝ} {p : ℕ} {a : ℝ} {K : ℕ} {ε₁ ε₂ : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (ha : 0 < a) (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    fournierGuillinTailBound c q p a K ε₂ ≤ fournierGuillinTailBound c q p a K ε₁ := by
  have hqK : 0 ≤ q * (K : ℝ) := mul_nonneg hq (Nat.cast_nonneg K)
  have hmono {u v : ℝ} (huv : u ≤ v) :
      c * Real.exp (-q * (K : ℝ) * v) ≤ c * Real.exp (-q * (K : ℝ) * u) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc
    have hmul : (q * (K : ℝ)) * u ≤ (q * (K : ℝ)) * v := mul_le_mul_of_nonneg_left huv hqK
    linarith
  by_cases h₂ : ε₂ ≤ 1
  · rw [fournierGuillinTailBound_of_le_one h₂, fournierGuillinTailBound_of_le_one (h₁₂.trans h₂)]
    exact hmono (pow_le_pow_left₀ hε₁ h₁₂ _)
  · have h₂' : 1 < ε₂ := lt_of_not_ge h₂
    rw [fournierGuillinTailBound_of_one_lt h₂']
    by_cases h₁ : ε₁ ≤ 1
    · rw [fournierGuillinTailBound_of_le_one h₁]
      have hleft : ε₁ ^ max p 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ hε₁ h₁ (max p 2)
      have hright : 1 ≤ ε₂ ^ a := Real.one_le_rpow h₂'.le ha.le
      exact hmono (hleft.trans hright)
    · rw [fournierGuillinTailBound_of_one_lt (lt_of_not_ge h₁)]
      exact hmono (Real.rpow_le_rpow hε₁ h₁₂ ha.le)

/-- Bundled `AntitoneOn` monotonicity of `fournierGuillinTailBound` on $[0, \infty)$. -/
theorem antitoneOn_fournierGuillinTailBound_eps {c q : ℝ} (p : ℕ) {a : ℝ} (K : ℕ)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (ha : 0 < a) :
    AntitoneOn (fournierGuillinTailBound c q p a K) (Set.Ici 0) :=
  fun _ h₁ _ _ h₁₂ ↦ fournierGuillinTailBound_le_of_eps_le hc hq ha h₁ h₁₂

/-- For $0 \le c$, $0 \le q$, and $0 \le \varepsilon$, `fournierGuillinTailBound` is nonincreasing
in the sample size $K$. -/
theorem fournierGuillinTailBound_le_of_sample_le {c q : ℝ} {p : ℕ} {a : ℝ} {K₁ K₂ : ℕ} {ε : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hK : K₁ ≤ K₂) :
    fournierGuillinTailBound c q p a K₂ ε ≤ fournierGuillinTailBound c q p a K₁ ε := by
  have hK' : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.2 hK
  have hmono {w : ℝ} (hw : 0 ≤ w) :
      c * Real.exp (-q * (K₂ : ℝ) * w) ≤ c * Real.exp (-q * (K₁ : ℝ) * w) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc
    have hmul : (K₁ : ℝ) * (q * w) ≤ (K₂ : ℝ) * (q * w) :=
      mul_le_mul_of_nonneg_right hK' (mul_nonneg hq hw)
    linarith
  by_cases hε₁ : ε ≤ 1
  · rw [fournierGuillinTailBound_of_le_one hε₁, fournierGuillinTailBound_of_le_one hε₁]
    exact hmono (pow_nonneg hε _)
  · have hε₁' : 1 < ε := lt_of_not_ge hε₁
    rw [fournierGuillinTailBound_of_one_lt hε₁', fournierGuillinTailBound_of_one_lt hε₁']
    exact hmono (Real.rpow_nonneg hε _)

/-- Bundled `Antitone` monotonicity of `fournierGuillinTailBound` with respect to $K \in
\mathbb{N}$. -/
theorem antitone_fournierGuillinTailBound_sample {c q : ℝ} (p : ℕ) (a : ℝ) {ε : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hε : 0 ≤ ε) :
    Antitone fun K : ℕ ↦ fournierGuillinTailBound c q p a K ε :=
  fun _ _ hK ↦ fournierGuillinTailBound_le_of_sample_le hc hq hε hK

end TailBound

/-! ### Confidence-Radius Calibration and Exact Two-Regime Inversion -/

section CalibrationRadius

/-- Closed-form Fournier–Guillin confidence radius calibrating `fournierGuillinTailBound` to
significance level $\beta$: uses exponent $1 / \max(p, 2)$ in the large-sample regime
$\log(c / \beta) / q \le K$ and $1 / a$ in the small-sample regime $K < \log(c / \beta) / q$. -/
noncomputable def fournierGuillinCalibrationRadius (c q : ℝ) (p : ℕ) (a β : ℝ) (K : ℕ) : ℝ :=
  if Real.log (c / β) / q ≤ (K : ℝ) then
    (Real.log (c / β) / (q * (K : ℝ))) ^ ((1 : ℝ) / (max p 2 : ℕ))
  else
    (Real.log (c / β) / (q * (K : ℝ))) ^ (1 / a)

/-- Definitional unfolding of `fournierGuillinCalibrationRadius`. -/
theorem fournierGuillinCalibrationRadius_def (c q : ℝ) (p : ℕ) (a β : ℝ) (K : ℕ) :
    fournierGuillinCalibrationRadius c q p a β K =
      if Real.log (c / β) / q ≤ (K : ℝ) then
        (Real.log (c / β) / (q * (K : ℝ))) ^ ((1 : ℝ) / (max p 2 : ℕ))
      else
        (Real.log (c / β) / (q * (K : ℝ))) ^ (1 / a) :=
  rfl

/-- Evaluation of `fournierGuillinCalibrationRadius` in the large-sample regime
$\log(c / \beta) / q \le K$. -/
@[simp, grind =]
theorem fournierGuillinCalibrationRadius_of_le {c q : ℝ} {p : ℕ} {a β : ℝ} {K : ℕ}
    (hK : Real.log (c / β) / q ≤ (K : ℝ)) :
    fournierGuillinCalibrationRadius c q p a β K =
      (Real.log (c / β) / (q * (K : ℝ))) ^ ((1 : ℝ) / (max p 2 : ℕ)) :=
  ite_eq_left hK

/-- Evaluation of `fournierGuillinCalibrationRadius` in the small-sample regime
$K < \log(c / \beta) / q$. -/
@[simp, grind =]
theorem fournierGuillinCalibrationRadius_of_lt {c q : ℝ} {p : ℕ} {a β : ℝ} {K : ℕ}
    (hK : (K : ℝ) < Real.log (c / β) / q) :
    fournierGuillinCalibrationRadius c q p a β K =
      (Real.log (c / β) / (q * (K : ℝ))) ^ (1 / a) :=
  ite_eq_right (not_le_of_gt hK)

/-- `fournierGuillinCalibrationRadius` is nonnegative whenever $0 < \beta \le c$ and $0 \le q$. -/
theorem fournierGuillinCalibrationRadius_nonneg {c q : ℝ} {p : ℕ} {a β : ℝ} {K : ℕ}
    (hβ : 0 < β) (hβc : β ≤ c) (hq : 0 ≤ q) :
    0 ≤ fournierGuillinCalibrationRadius c q p a β K := by
  have hlog : 0 ≤ Real.log (c / β) := Real.log_nonneg ((one_le_div hβ).2 hβc)
  have hbase : 0 ≤ Real.log (c / β) / (q * (K : ℝ)) := div_nonneg hlog (by positivity)
  by_cases hK : Real.log (c / β) / q ≤ (K : ℝ)
  · rw [fournierGuillinCalibrationRadius_of_le hK]
    exact Real.rpow_nonneg hbase _
  · rw [fournierGuillinCalibrationRadius_of_lt (lt_of_not_ge hK)]
    exact Real.rpow_nonneg hbase _

/-- `fournierGuillinCalibrationRadius` is strictly positive whenever $0 < \beta < c$, $0 < q$,
and $0 < K$. -/
theorem fournierGuillinCalibrationRadius_pos {c q : ℝ} {p : ℕ} {a β : ℝ} {K : ℕ}
    (hβ : 0 < β) (hβc : β < c) (hq : 0 < q) (hK : 0 < K) :
    0 < fournierGuillinCalibrationRadius c q p a β K := by
  have hlog : 0 < Real.log (c / β) := Real.log_pos ((one_lt_div hβ).2 hβc)
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hbase : 0 < Real.log (c / β) / (q * (K : ℝ)) := div_pos hlog (mul_pos hq hK')
  by_cases hreg : Real.log (c / β) / q ≤ (K : ℝ)
  · rw [fournierGuillinCalibrationRadius_of_le hreg]
    exact Real.rpow_pos_of_pos hbase _
  · rw [fournierGuillinCalibrationRadius_of_lt (lt_of_not_ge hreg)]
    exact Real.rpow_pos_of_pos hbase _

/-- **Exact two-regime Fournier–Guillin inversion.** For $0 < \beta \le c$, $0 < q$, $0 < a$, and
$0 < K$, evaluating `fournierGuillinTailBound` at `fournierGuillinCalibrationRadius` recovers
$\beta$ identically in both regimes. -/
theorem fournierGuillinTailBound_calibrationRadius_eq {c q : ℝ} {p : ℕ} {a β : ℝ} {K : ℕ}
    (hβ : 0 < β) (hβc : β ≤ c) (hq : 0 < q) (ha : 0 < a) (hK : 0 < K) :
    fournierGuillinTailBound c q p a K (fournierGuillinCalibrationRadius c q p a β K) = β := by
  have hc : 0 < c := hβ.trans_le hβc
  have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hqK : 0 < q * (K : ℝ) := mul_pos hq hK'
  set L : ℝ := Real.log (c / β) with hL_def
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hβ).2 hβc)
  have hexp : c * Real.exp (-L) = β := by
    rw [Real.exp_neg, hL_def, Real.exp_log (div_pos hc hβ), inv_div]
    field_simp [hc.ne']
  have harg : -q * (K : ℝ) * (L / (q * (K : ℝ))) = -L := by
    field_simp [hq.ne', hK'.ne']
  have hmax_pos : (0 : ℝ) < (max p 2 : ℕ) := by
    have h2 : 2 ≤ max p 2 := le_max_right p 2
    exact_mod_cast ( Nat.zero_lt_two.trans_le h2 )
  by_cases hreg : L / q ≤ (K : ℝ)
  · have hr_eq := fournierGuillinCalibrationRadius_of_le (p := p) (a := a) hreg
    have hx0 : 0 ≤ L / (q * (K : ℝ)) := div_nonneg hL_nonneg hqK.le
    have hx1 : L / (q * (K : ℝ)) ≤ 1 :=
      (div_le_one hqK).2 (((div_le_iff₀ hq).1 hreg).trans_eq (mul_comm _ _))
    have hr1 : fournierGuillinCalibrationRadius c q p a β K ≤ 1 :=
      hr_eq ▸ Real.rpow_le_one hx0 hx1 (by positivity)
    rw [fournierGuillinTailBound_of_le_one hr1, hr_eq]
    have hpow : ((L / (q * (K : ℝ))) ^ ((1 : ℝ) / (max p 2 : ℕ))) ^ max p 2 =
        L / (q * (K : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, one_div_mul_cancel hmax_pos.ne',
        Real.rpow_one]
    rw [hpow, harg, hexp]
  · have hreg' : (K : ℝ) < L / q := lt_of_not_ge hreg
    have hr_eq := fournierGuillinCalibrationRadius_of_lt (p := p) (a := a) hreg'
    have hx1 : 1 < L / (q * (K : ℝ)) :=
      (one_lt_div hqK).2 (by linarith [(lt_div_iff₀ hq).1 hreg'])
    have hr1 : 1 < fournierGuillinCalibrationRadius c q p a β K :=
      hr_eq ▸ Real.one_lt_rpow hx1 (one_div_pos.2 ha)
    rw [fournierGuillinTailBound_of_one_lt hr1, hr_eq,
      ← Real.rpow_mul (zero_le_one.trans hx1.le), one_div_mul_cancel ha.ne', Real.rpow_one,
      harg, hexp]

/-- **Asymptotic vanishing of the calibrated confidence radius.** Whenever $0 < q$ and
$\log(c / \beta_K) / K \to 0$ as $K \to \infty$, the calibrated radius
`fournierGuillinCalibrationRadius c q p a (β K) K` converges to $0$. -/
theorem tendsto_fournierGuillinCalibrationRadius_zero {c q : ℝ} {p : ℕ} {a : ℝ} {β : ℕ → ℝ}
    (hq : 0 < q) (hlog : Tendsto (fun K : ℕ ↦ Real.log (c / β K) / (K : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ fournierGuillinCalibrationRadius c q p a (β K) K) atTop (𝓝 0) := by
  set u : ℕ → ℝ := fun K ↦ Real.log (c / β K) / (q * (K : ℝ))
  have hu_eq : u = fun K : ℕ ↦ q⁻¹ * (Real.log (c / β K) / (K : ℝ)) := by
    ext K
    simp only [u]
    ring
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [hu_eq]
    simpa using hlog.const_mul q⁻¹
  have hev : (fun K : ℕ ↦ fournierGuillinCalibrationRadius c q p a (β K) K) =ᶠ[atTop]
      fun K : ℕ ↦ (u K) ^ ((1 : ℝ) / (max p 2 : ℕ)) := by
    filter_upwards [eventually_gt_atTop 0, hu.eventually (gt_mem_nhds zero_lt_one)] with K hK0 huK
    have hK' : (0 : ℝ) < K := Nat.cast_pos.2 hK0
    have hqK : 0 < q * (K : ℝ) := mul_pos hq hK'
    have hlt : Real.log (c / β K) < q * (K : ℝ) := by
      have := (div_lt_one hqK).1 huK
      linarith
    have hle : Real.log (c / β K) / q ≤ (K : ℝ) :=
      ((div_lt_iff₀ hq).2 (by linarith)).le
    exact fournierGuillinCalibrationRadius_of_le hle
  rw [tendsto_congr' hev]
  have hexp_pos : 0 < (1 : ℝ) / (max p 2 : ℕ) := by
    have h2 : 2 ≤ max p 2 := le_max_right p 2
    have hm : (0 : ℝ) < (max p 2 : ℕ) := by exact_mod_cast (Nat.zero_lt_two.trans_le h2)
    positivity
  have hcont : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / (max p 2 : ℕ)) :=
    Real.continuous_rpow_const hexp_pos.le
  have hlim : Tendsto (fun K : ℕ ↦ (u K) ^ ((1 : ℝ) / (max p 2 : ℕ)))
      atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / (max p 2 : ℕ)))) :=
    (hcont.tendsto 0).comp hu
  rwa [Real.zero_rpow hexp_pos.ne'] at hlim

/-- Specialization of `tendsto_fournierGuillinCalibrationRadius_zero` to a constant confidence
level $\beta$. -/
theorem tendsto_fournierGuillinCalibrationRadius_const_zero {c q : ℝ} (p : ℕ) (a β : ℝ)
    (hq : 0 < q) :
    Tendsto (fun K : ℕ ↦ fournierGuillinCalibrationRadius c q p a β K) atTop (𝓝 0) :=
  tendsto_fournierGuillinCalibrationRadius_zero hq
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end CalibrationRadius

/-! ### Borel–Cantelli Almost-Sure Empirical Convergence on Infinite Product Spaces -/

section BorelCantelli

variable {X : Type*} [MeasurableSpace X]

private lemma infinitePi_preimage_prefix_le (μ : Measure X) [IsProbabilityMeasure μ] (K : ℕ)
    (A : Set (Fin K → X)) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) ((fun (ω : ℕ → X) (k : Fin K) ↦ ω k) ⁻¹' A) ≤
      (Measure.pi fun _ : Fin K ↦ μ) A := by
  let π : (ℕ → X) → (Fin K → X) := fun ω k ↦ ω k
  have hmp : MeasurePreserving π (Measure.infinitePi fun _ : ℕ ↦ μ)
      (Measure.pi fun _ : Fin K ↦ μ) :=
    ⟨by fun_prop, (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)⟩
  calc (Measure.infinitePi fun _ : ℕ ↦ μ) (π ⁻¹' A)
      ≤ (Measure.infinitePi fun _ : ℕ ↦ μ)
          (π ⁻¹' toMeasurable (Measure.pi fun _ : Fin K ↦ μ) A) :=
        measure_mono (Set.preimage_mono (subset_toMeasurable _ A))
    _ = (Measure.pi fun _ : Fin K ↦ μ) (toMeasurable (Measure.pi fun _ : Fin K ↦ μ) A) :=
        hmp.measure_preimage (measurableSet_toMeasurable _ A).nullMeasurableSet
    _ = (Measure.pi fun _ : Fin K ↦ μ) A := measure_toMeasurable A

variable [PseudoMetricSpace X]

/-- **Borel–Cantelli eventual empirical Wasserstein ball containment.** Under the infinite i.i.d.
product law `Measure.infinitePi (fun _ : ℕ ↦ μ)`, if `μ` satisfies the Fournier–Guillin empirical
$W_1$ tail bound with $c > 1$, $q > 0$, $a > 0$ and $\beta : \mathbb{N} \to \mathbb{R}$ is summable
with $0 < \beta_K < 1$ for all $K \ge 1$, then almost surely $\mu$ lies in the empirical $W_1$-ball
of radius `fournierGuillinCalibrationRadius c q p a (β (K + 1)) (K + 1)` for all sufficiently large
$K$. -/
theorem ae_eventually_wassersteinEDist_empirical_le_calibrationRadius
    {μ : Measure X} [IsProbabilityMeasure μ] {c q : ℝ} {p : ℕ} {a : ℝ}
    (hc : 1 < c) (hq : 0 < q) (ha : 0 < a)
    (htail : ∀ (K : ℕ) [NeZero K] {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin K ↦ μ).real
        {ω | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
        fournierGuillinTailBound c q p a K ε)
    {β : ℕ → ℝ} (hβ : ∀ K ≥ 1, 0 < β K ∧ β K < 1) (hβ_sum : Summable β) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), ∀ᶠ K : ℕ in atTop,
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (K + 1) ↦ ω k)) ≤
        ENNReal.ofReal (fournierGuillinCalibrationRadius c q p a (β (K + 1)) (K + 1)) := by
  set r : ℕ → ℝ := fun K ↦ fournierGuillinCalibrationRadius c q p a (β (K + 1)) (K + 1)
  let bad : ℕ → Set (ℕ → X) := fun K ↦
    {ω | ENNReal.ofReal (r K) < TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (K + 1) ↦ ω k))}
  have hbound (K : ℕ) :
      (Measure.infinitePi fun _ : ℕ ↦ μ) (bad K) ≤ ENNReal.ofReal (β (K + 1)) := by
    obtain ⟨hβ_pos, hβ_lt⟩ := hβ (K + 1) (Nat.le_add_left 1 K)
    have hβc : β (K + 1) < c := hβ_lt.trans hc
    have hr_pos : 0 < r K :=
      fournierGuillinCalibrationRadius_pos hβ_pos hβc hq (Nat.succ_pos K)
    let A : Set (Fin (K + 1) → X) :=
      {x | ENNReal.ofReal (r K) <
        TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype x)}
    have hpre : (Measure.infinitePi fun _ : ℕ ↦ μ) (bad K) ≤
        (Measure.pi fun _ : Fin (K + 1) ↦ μ) A :=
      infinitePi_preimage_prefix_le μ (K + 1) A
    have hreal_eq : ENNReal.ofReal ((Measure.pi fun _ : Fin (K + 1) ↦ μ).real A) =
        (Measure.pi fun _ : Fin (K + 1) ↦ μ) A :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    have htailK : (Measure.pi fun _ : Fin (K + 1) ↦ μ).real A ≤ β (K + 1) :=
      (htail (K + 1) hr_pos).trans_eq
        (fournierGuillinTailBound_calibrationRadius_eq hβ_pos hβc.le hq ha (Nat.succ_pos K))
    exact hpre.trans (hreal_eq ▸ ENNReal.ofReal_le_ofReal htailK)
  have hsum_shift : Summable (fun K : ℕ ↦ β (K + 1)) := (summable_nat_add_iff 1).2 hβ_sum
  have hnonneg : ∀ K : ℕ, 0 ≤ β (K + 1) := fun K ↦ (hβ (K + 1) (Nat.le_add_left 1 K)).1.le
  have htsum_ne_top : ∑' K : ℕ, (Measure.infinitePi fun _ : ℕ ↦ μ) (bad K) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_shift]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  exact hω.mono fun K hK ↦ not_lt.1 hK

/-- **Almost-sure empirical $1$-Wasserstein convergence from calibrated Fournier–Guillin bounds.**
Under the hypotheses of `ae_eventually_wassersteinEDist_empirical_le_calibrationRadius`, if the
calibrated radii converge to $0$ as $K \to \infty$, then almost surely the empirical
$1$-Wasserstein error converges to $0$. -/
theorem ae_tendsto_toReal_wassersteinEDist_empirical_zero
    {μ : Measure X} [IsProbabilityMeasure μ] {c q : ℝ} {p : ℕ} {a : ℝ}
    (hc : 1 < c) (hq : 0 < q) (ha : 0 < a)
    (htail : ∀ (K : ℕ) [NeZero K] {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin K ↦ μ).real
        {ω | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
        fournierGuillinTailBound c q p a K ε)
    {β : ℕ → ℝ} (hβ : ∀ K ≥ 1, 0 < β K ∧ β K < 1) (hβ_sum : Summable β)
    (hrad : Tendsto (fun K : ℕ ↦ fournierGuillinCalibrationRadius c q p a (β K) K) atTop (𝓝 0)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun K : ℕ ↦ (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (K + 1) ↦ ω k))).toReal)
        atTop (𝓝 0) := by
  have hrad_shift : Tendsto
      (fun K : ℕ ↦ fournierGuillinCalibrationRadius c q p a (β (K + 1)) (K + 1)) atTop (𝓝 0) :=
    hrad.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ae_eventually_wassersteinEDist_empirical_le_calibrationRadius
    hc hq ha htail hβ hβ_sum] with ω hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrad_shift
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  refine hω.mono fun K hK ↦ ?_
  obtain ⟨hβ_pos, hβ_lt⟩ := hβ (K + 1) (Nat.le_add_left 1 K)
  have hr_nonneg : 0 ≤ fournierGuillinCalibrationRadius c q p a (β (K + 1)) (K + 1) :=
    fournierGuillinCalibrationRadius_nonneg hβ_pos (hβ_lt.trans hc).le hq.le
  exact ENNReal.toReal_le_of_le_ofReal hr_nonneg hK

end BorelCantelli

/-! ### Concrete Witnesses and Sharpness of the Prefactor Condition $c > 1$ -/

section Witnesses

/-- Concrete witness at $(p, a, c, q, \beta) = (3, 2, 2, 1, 1/2)$: sample size $K = 1$ activates
the small-sample exponent $1 / a = 1 / 2$, sample size $K = 2$ activates the large-sample exponent
$1 / \max(3, 2) = 1 / 3$, and both calibrate `fournierGuillinTailBound` identically to $1 / 2$. -/
theorem fournierGuillinCalibration_witness :
    fournierGuillinCalibrationRadius 2 1 3 2 (1 / 2) 1 = (Real.log 4) ^ ((1 : ℝ) / 2) ∧
      fournierGuillinCalibrationRadius 2 1 3 2 (1 / 2) 2 = (Real.log 4 / 2) ^ ((1 : ℝ) / 3) ∧
      fournierGuillinTailBound 2 1 3 2 1 (fournierGuillinCalibrationRadius 2 1 3 2 (1 / 2) 1) =
        1 / 2 ∧
      fournierGuillinTailBound 2 1 3 2 2 (fournierGuillinCalibrationRadius 2 1 3 2 (1 / 2) 2) =
        1 / 2 := by
  have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
  have hexp1_lt_4 : Real.exp 1 < 4 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      linarith
    have hquarter : (1 / 4 : ℝ) < Real.exp (-1) := by
      have hsq : (1 / 2 : ℝ) * (1 / 2) < Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_self_lt_mul_self (by positivity) hhalf
      rw [← Real.exp_add] at hsq
      norm_num at hsq ⊢
      exact hsq
    rw [Real.exp_neg] at hquarter
    exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).1 (by simpa using hquarter)
  have hlog4_gt_1 : (1 : ℝ) < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp1_lt_4
  have hlog4_le_2 : Real.log 4 ≤ 2 := by
    refine (Real.log_le_iff_le_exp (by norm_num)).2 ?_
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by
      nlinarith
    rw [← Real.exp_add] at h4
    norm_num at h4 ⊢
    exact h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlt : ((1 : ℕ) : ℝ) < Real.log (2 / (1 / 2)) / 1 := by
      rw [hdiv]
      simpa using hlog4_gt_1
    rw [fournierGuillinCalibrationRadius_of_lt hlt, hdiv]
    norm_num
  · have hle : Real.log (2 / (1 / 2)) / 1 ≤ ((2 : ℕ) : ℝ) := by
      rw [hdiv]
      simpa using hlog4_le_2
    rw [fournierGuillinCalibrationRadius_of_le hle, hdiv]
    norm_num
  · exact fournierGuillinTailBound_calibrationRadius_eq
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) Nat.one_pos
  · exact fournierGuillinTailBound_calibrationRadius_eq
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) Nat.zero_lt_two

/-- **Necessity of $1 < c$ in the Fournier–Guillin tail bound.** If $(c, q)$ with $0 < q$ satisfies
the empirical $W_1$ tail bound at sample size $K = 1$ for all $\varepsilon > 0$ on the symmetric
two-point law $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_r$ ($r > 0$) on $\mathbb{R}$, then strictly
$1 < c$. -/
theorem one_lt_of_fournierGuillin_twoPoint {c q : ℝ} {p : ℕ} {a r : ℝ} (hr : 0 < r) (hq : 0 < q)
    (htail : ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin 1 ↦
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac r)).real
        {ω | ENNReal.ofReal ε < TauCeti.wassersteinEDist 1
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac r)
          (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
        fournierGuillinTailBound c q p a 1 ε) :
    1 < c := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac r
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  set ε : ℝ := min (r / 4) 1
  have hε_pos : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  have hε_lt_half : ε < r / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hevent : {ω : Fin 1 → ℝ | ENNReal.ofReal ε <
      TauCeti.wassersteinEDist 1 μ (TauCeti.Probability.empiricalMeasureOfFintype ω)} =
      Set.univ := by
    ext ω
    simp only [Set.mem_univ, iff_true]
    change ENNReal.ofReal ε < _
    have hemp : (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure ℝ) =
        Measure.dirac (ω 0) := by
      rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_one]
      simp
    rw [hemp, TauCeti.wassersteinEDist_dirac_right measurable_edist 1 μ (ω 0)]
    have hmeas_d : Measurable fun x : ℝ ↦ edist x (ω 0) :=
      measurable_edist.comp (measurable_id.prodMk measurable_const)
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_d.aestronglyMeasurable]
    simp only [eNorm_eq_self, μ, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ hmeas_d, smul_eq_mul, ← mul_add]
    have htri : ENNReal.ofReal r ≤ edist (0 : ℝ) (ω 0) + edist r (ω 0) := by
      have hed : edist (0 : ℝ) r = ENNReal.ofReal r := by
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs, abs_of_pos hr]
      rw [← hed, edist_comm r (ω 0)]
      exact edist_triangle 0 (ω 0) r
    have hhalf_eq : ENNReal.ofReal (r / 2) = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal r := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
        one_div]
    have hlt : ENNReal.ofReal ε < ENNReal.ofReal (r / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hε_lt_half
    refine hlt.trans_le (hhalf_eq.trans_le ?_)
    gcongr
  have h1_le : 1 ≤ fournierGuillinTailBound c q p a 1 ε := by
    have h := htail hε_pos
    change (Measure.pi fun _ : Fin 1 ↦ μ).real _ ≤ _ at h
    rw [hevent, probReal_univ] at h
    exact h
  rw [fournierGuillinTailBound_of_le_one hε_le_one] at h1_le
  have hexp_pos : 0 < Real.exp (-q * ((1 : ℕ) : ℝ) * ε ^ max p 2) := Real.exp_pos _
  have hc_pos : 0 < c := by
    by_contra hc_le
    have hle0 : c * Real.exp (-q * ((1 : ℕ) : ℝ) * ε ^ max p 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc_le) hexp_pos.le
    linarith
  have hexp_lt_one : Real.exp (-q * ((1 : ℕ) : ℝ) * ε ^ max p 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpow_pos : 0 < ε ^ max p 2 := pow_pos hε_pos _
    have hprod_pos : 0 < q * ((1 : ℕ) : ℝ) * ε ^ max p 2 := by positivity
    linarith
  have hlt_c : c * Real.exp (-q * ((1 : ℕ) : ℝ) * ε ^ max p 2) < c := by
    simpa using mul_lt_mul_of_pos_left hexp_lt_one hc_pos
  linarith

end Witnesses

end MeasureTheory
