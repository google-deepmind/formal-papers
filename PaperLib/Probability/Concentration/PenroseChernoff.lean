module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Penrose's Entropy Rate, Binomial Tail Bounds, and Borel--Cantelli Power Scaling

Develops Penrose's relative-entropy rate `penroseH`, the binomial Cramér rate `binomialRate`,
Penrose-form binomial Chernoff bounds, inverse Cramér--Binomial roots `binomialUpperRoot` and
`binomialLowerRoot`, stretched-exponential summability, and `EReal` Borel--Cantelli bridges:

- **Rates & bridge**: `binomialRate a = a * log a - a + 1 = bennettRate (a - 1)`, monotonicity on
  `[0, 1]` and `[1, ∞)`, limits `1` at `0⁺` and `+∞` at `+∞`, `(0, 1)` obstruction for `c ≥ 1`;
  `penroseH t = (1 / t) * log t + 1 / t - 1`, `penroseHInfty = -1`,
  `penroseH (1 / a) = -binomialRate a`, `(μ / k) ^ k * exp (k - μ) = exp (μ * penroseH (μ / k))`.
- **Binomial Chernoff tails**: upper (`n * p ≤ k`, `0 < k`) and lower (`0 < k ≤ n * p`) bounds in
  power--exponential and `penroseH` forms for `HasLaw X Bin(n, p) P` and `Bin(n, p)`, plus the
  `k = 0` boundary `exp (-p * n)`.
- **Roots & Borel--Cantelli scaling**: `binomialUpperRoot` (`[0, ∞)`), `binomialLowerRoot`
  (`[0, 1)`), `Summable (exp (-c * n ^ δ))`, `EReal` `liminf`/`limsup` bridges, and witnesses.

## Main declarations

- `ProbabilityTheory.binomialRate`, `ProbabilityTheory.penroseH`,
  `ProbabilityTheory.penroseHInfty`, `ProbabilityTheory.binomialRate_eq_bennettRate`,
  `ProbabilityTheory.strictAntiOn_binomialRate_Ioc`,
  `ProbabilityTheory.strictMonoOn_binomialRate_Ici`,
  `ProbabilityTheory.not_exists_binomialRate_eq_of_Ioo_of_one_le`, `ProbabilityTheory.penroseH_inv`,
  `ProbabilityTheory.penroseH_div_eq_neg_binomialRate_div`,
  `ProbabilityTheory.strictMonoOn_penroseH_Ioo`, `ProbabilityTheory.strictAntiOn_penroseH_Ioi`,
  `ProbabilityTheory.tendsto_penroseH_atTop`,
  `ProbabilityTheory.div_rpow_mul_exp_sub_eq_exp_mul_penroseH`,
  `ProbabilityTheory.div_pow_mul_exp_sub_eq_exp_mul_penroseH`,
  `ProbabilityTheory.HasLaw.measureReal_ge_le_rpow_mul_exp_of_binomial`,
  `ProbabilityTheory.HasLaw.measureReal_ge_le_exp_mul_penroseH_of_binomial`,
  `ProbabilityTheory.HasLaw.measureReal_le_le_rpow_mul_exp_of_binomial`,
  `ProbabilityTheory.HasLaw.measureReal_le_le_exp_mul_penroseH_of_binomial`,
  `ProbabilityTheory.HasLaw.measureReal_le_zero_le_exp_of_binomial`,
  `ProbabilityTheory.binomial_real_ge_le_rpow_mul_exp`,
  `ProbabilityTheory.binomial_real_le_le_rpow_mul_exp`, `ProbabilityTheory.binomialUpperRoot`,
  `ProbabilityTheory.binomialLowerRoot`, `ProbabilityTheory.strictMonoOn_binomialUpperRoot`,
  `ProbabilityTheory.strictAntiOn_binomialLowerRoot`,
  `ProbabilityTheory.tendsto_binomialLowerRoot_nhdsWithin_one`,
  `ProbabilityTheory.summable_exp_neg_mul_rpow`,
  `ProbabilityTheory.ae_le_liminf_div_of_summable_measureReal_le`,
  `ProbabilityTheory.ae_limsup_div_le_of_summable_measureReal_ge`,
  `ProbabilityTheory.HasLaw.ae_limsup_div_le_binomialUpperRoot_of_rpow`,
  `ProbabilityTheory.HasLaw.ae_le_liminf_div_binomialLowerRoot_of_rpow`,
  `ProbabilityTheory.exists_nontrivial_penrose_chernoff_witness`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### Binomial rate function and Penrose entropy rate -/

section RateDefinitions

/-- Binomial Cramér rate `binomialRate a = a * Real.log a - a + 1` (`= bennettRate (a - 1)`). -/
noncomputable def binomialRate (a : ℝ) : ℝ := a * Real.log a - a + 1

/-- Definitional unfolding of `binomialRate`. -/
theorem binomialRate_def (a : ℝ) : binomialRate a = a * Real.log a - a + 1 := rfl

/-- `binomialRate` takes the continuous boundary value `1` at `0`. -/
@[simp, grind =]
theorem binomialRate_zero : binomialRate 0 = 1 := by simp [binomialRate_def]

/-- `binomialRate` vanishes at `1`. -/
@[simp, grind =]
theorem binomialRate_one : binomialRate 1 = 0 := by simp [binomialRate_def]

/-- `binomialRate a` agrees with `bennettRate (a - 1)` for every `a : ℝ`. -/
theorem binomialRate_eq_bennettRate (a : ℝ) : binomialRate a = bennettRate (a - 1) := by
  rw [binomialRate_def, bennettRate_def, show 1 + (a - 1) = a by ring]; ring

/-- Penrose's relative-entropy rate `penroseH t = (1 / t) * Real.log t + 1 / t - 1`. -/
noncomputable def penroseH (t : ℝ) : ℝ := (1 / t) * Real.log t + 1 / t - 1

/-- Definitional unfolding of `penroseH`. -/
theorem penroseH_def (t : ℝ) : penroseH t = (1 / t) * Real.log t + 1 / t - 1 := rfl

/-- `penroseH` vanishes at `1`. -/
@[simp, grind =]
theorem penroseH_one : penroseH 1 = 0 := by simp [penroseH_def]

/-- Asymptotic limit `penroseHInfty = -1` of `penroseH t` as `t → ∞`. -/
noncomputable def penroseHInfty : ℝ := -1

/-- Definitional evaluation of `penroseHInfty`. -/
@[simp, grind =]
theorem penroseHInfty_eq : penroseHInfty = -1 := rfl

/-- Inversion identity: for `0 < a`, `penroseH (1 / a) = -binomialRate a`. -/
theorem penroseH_inv {a : ℝ} (ha : 0 < a) : penroseH (1 / a) = -binomialRate a := by
  rw [penroseH_def, binomialRate_def, one_div_one_div, Real.log_div one_ne_zero ha.ne',
    Real.log_one, zero_sub]; ring

/-- Reciprocal form of `penroseH_inv`: for `0 < t`, `penroseH t = -binomialRate (1 / t)`. -/
theorem penroseH_eq_neg_binomialRate_inv {t : ℝ} (ht : 0 < t) :
    penroseH t = -binomialRate (1 / t) := by
  simpa only [one_div_one_div] using penroseH_inv (one_div_pos.mpr ht)

/-- Ratio form: for `0 < x` and `0 < y`, `penroseH (x / y) = -binomialRate (y / x)`. -/
theorem penroseH_div_eq_neg_binomialRate_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    penroseH (x / y) = -binomialRate (y / x) := by
  rw [← one_div_div y x, penroseH_inv (div_pos hy hx)]

end RateDefinitions

/-! ### Analytic properties and power--exponential algebraic bridges -/

section AnalyticProperties

/-- `binomialRate` is continuous on all of `ℝ`, including at `0`. -/
theorem continuous_binomialRate : Continuous binomialRate := by
  rw [show binomialRate = fun a : ℝ ↦ a * Real.log a - a + 1 from rfl]
  exact (Real.continuous_mul_log.sub continuous_id).add continuous_const

/-- `binomialRate a` is nonnegative for every `a ≥ 0`. -/
theorem binomialRate_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ binomialRate a := by
  rw [binomialRate_def]; linarith [Real.self_sub_one_le_mul_log ha]

/-- `binomialRate a` is strictly positive for every `a ≥ 0` with `a ≠ 1`. -/
theorem binomialRate_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≠ 1) : 0 < binomialRate a := by
  rw [binomialRate_def]; linarith [Real.self_sub_one_lt_mul_log ha0 ha1]

/-- For `a ≥ 0`, `binomialRate a = 0` holds if and only if `a = 1`. -/
theorem binomialRate_eq_zero_iff {a : ℝ} (ha : 0 ≤ a) : binomialRate a = 0 ↔ a = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (binomialRate_pos ha hne).ne' h,
    fun h ↦ h ▸ binomialRate_one⟩

private lemma hasDerivAt_binomialRate {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt binomialRate (Real.log a) a := by
  rw [show binomialRate = fun x : ℝ ↦ x * Real.log x - x + 1 from rfl]
  have h := ((Real.hasDerivAt_mul_log ha).sub (hasDerivAt_id a)).add_const (1 : ℝ)
  rwa [show Real.log a + 1 - 1 = Real.log a by ring] at h

/-- `binomialRate` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_binomialRate_Icc : StrictAntiOn binomialRate (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_binomialRate.continuousOn ?_
  rw [interior_Icc]; intro x hx
  rw [(hasDerivAt_binomialRate hx.1.ne').deriv]; exact Real.log_neg hx.1 hx.2

/-- `binomialRate` is strictly antitone on `(0, 1]`. -/
theorem strictAntiOn_binomialRate_Ioc : StrictAntiOn binomialRate (Set.Ioc (0 : ℝ) 1) :=
  strictAntiOn_binomialRate_Icc.mono Set.Ioc_subset_Icc_self

/-- `binomialRate` is strictly monotone on `[1, ∞)`. -/
theorem strictMonoOn_binomialRate_Ici : StrictMonoOn binomialRate (Set.Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuous_binomialRate.continuousOn ?_
  rw [interior_Ici]; intro x hx
  rw [(hasDerivAt_binomialRate (zero_lt_one.trans hx).ne').deriv]; exact Real.log_pos hx

/-- Right-hand limit of `binomialRate` at `0⁺` equals `1`. -/
theorem tendsto_binomialRate_nhdsGT_zero : Tendsto binomialRate (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [binomialRate_zero] using
    (continuous_binomialRate.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- `binomialRate a → +∞` as `a → +∞`. -/
theorem tendsto_binomialRate_atTop : Tendsto binomialRate atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (max M 1)]
    with x hx_log hx_ge
  have hmul : x ≤ x * (Real.log x - 1) := by nlinarith [le_max_right M 1]
  rw [binomialRate_def]; linarith [le_max_left M 1]

/-- For every `c ≥ 1`, there is no `a ∈ (0, 1)` satisfying `binomialRate a = c`. -/
theorem not_exists_binomialRate_eq_of_Ioo_of_one_le {c : ℝ} (hc : 1 ≤ c) :
    ¬ ∃ a ∈ Set.Ioo (0 : ℝ) 1, binomialRate a = c := by
  rintro ⟨a, ha, rfl⟩
  have hlt := strictAntiOn_binomialRate_Icc (Set.left_mem_Icc.mpr zero_le_one)
    ⟨ha.1.le, ha.2.le⟩ ha.1
  rw [binomialRate_zero] at hlt; linarith

/-- For every `t > 0`, `penroseH t ≤ 0`. -/
theorem penroseH_nonpos_of_pos {t : ℝ} (ht : 0 < t) : penroseH t ≤ 0 := by
  rw [penroseH_eq_neg_binomialRate_inv ht, neg_nonpos]
  exact binomialRate_nonneg (one_div_pos.mpr ht).le

/-- For every `t > 0` with `t ≠ 1`, `penroseH t < 0`. -/
theorem penroseH_neg_of_pos_of_ne_one {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) : penroseH t < 0 := by
  rw [penroseH_eq_neg_binomialRate_inv ht, neg_lt_zero]
  exact binomialRate_pos (one_div_pos.mpr ht).le (by rw [one_div, inv_ne_one]; exact ht1)

/-- For `t > 0`, `penroseH t = 0` holds if and only if `t = 1`. -/
theorem penroseH_eq_zero_iff {t : ℝ} (ht : 0 < t) : penroseH t = 0 ↔ t = 1 := by
  rw [penroseH_eq_neg_binomialRate_inv ht, neg_eq_zero,
    binomialRate_eq_zero_iff (one_div_pos.mpr ht).le, one_div, inv_eq_one]

/-- For every `t ≥ 1`, `-1 < penroseH t`. -/
theorem neg_one_lt_penroseH_of_one_le {t : ℝ} (ht : 1 ≤ t) : -1 < penroseH t := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  rw [penroseH_eq_neg_binomialRate_inv ht_pos]
  have hlt := strictAntiOn_binomialRate_Icc (Set.left_mem_Icc.mpr zero_le_one)
    ⟨(one_div_pos.mpr ht_pos).le, (div_le_one ht_pos).mpr ht⟩ (one_div_pos.mpr ht_pos)
  rw [binomialRate_zero] at hlt; linarith

/-- `penroseH` is strictly monotone on `(0, 1]`. -/
theorem strictMonoOn_penroseH_Ioc : StrictMonoOn penroseH (Set.Ioc (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [penroseH_eq_neg_binomialRate_inv ht₁.1, penroseH_eq_neg_binomialRate_inv ht₂.1,
    neg_lt_neg_iff]
  exact strictMonoOn_binomialRate_Ici (one_le_one_div ht₂.1 ht₂.2)
    (one_le_one_div ht₁.1 ht₁.2) (one_div_lt_one_div_of_lt ht₁.1 hlt)

/-- `penroseH` is strictly monotone on `(0, 1)`. -/
theorem strictMonoOn_penroseH_Ioo : StrictMonoOn penroseH (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_penroseH_Ioc.mono Set.Ioo_subset_Ioc_self

/-- `penroseH` is strictly antitone on `[1, ∞)`. -/
theorem strictAntiOn_penroseH_Ici : StrictAntiOn penroseH (Set.Ici (1 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁
  have ht₂_pos : 0 < t₂ := zero_lt_one.trans_le ht₂
  rw [penroseH_eq_neg_binomialRate_inv ht₁_pos, penroseH_eq_neg_binomialRate_inv ht₂_pos,
    neg_lt_neg_iff]
  exact strictAntiOn_binomialRate_Ioc
    ⟨one_div_pos.mpr ht₂_pos, (div_le_one ht₂_pos).mpr ht₂⟩
    ⟨one_div_pos.mpr ht₁_pos, (div_le_one ht₁_pos).mpr ht₁⟩
    (one_div_lt_one_div_of_lt ht₁_pos hlt)

/-- `penroseH` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_penroseH_Ioi : StrictAntiOn penroseH (Set.Ioi (1 : ℝ)) :=
  strictAntiOn_penroseH_Ici.mono Set.Ioi_subset_Ici_self

/-- `penroseH t → penroseHInfty = -1` as `t → +∞`. -/
theorem tendsto_penroseH_atTop : Tendsto penroseH atTop (𝓝 penroseHInfty) := by
  have hlim : Tendsto (fun t : ℝ ↦ -binomialRate (1 / t)) atTop (𝓝 (-binomialRate 0)) :=
    continuous_binomialRate.continuousAt.neg.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)
  rw [binomialRate_zero, ← penroseHInfty_eq] at hlim
  exact hlim.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (penroseH_eq_neg_binomialRate_inv ht).symm)

/-- For `0 < μ` and `0 < k`, `(μ / k) ^ k * exp (k - μ) = exp (μ * penroseH (μ / k))`. -/
theorem div_rpow_mul_exp_sub_eq_exp_mul_penroseH {μ k : ℝ} (hμ : 0 < μ) (hk : 0 < k) :
    (μ / k) ^ k * Real.exp (k - μ) = Real.exp (μ * penroseH (μ / k)) := by
  rw [Real.rpow_def_of_pos (div_pos hμ hk), ← Real.exp_add]
  congr 1; rw [penroseH_def]; field_simp [hμ.ne', hk.ne']; ring

/-- Natural-number power version of `div_rpow_mul_exp_sub_eq_exp_mul_penroseH`. -/
theorem div_pow_mul_exp_sub_eq_exp_mul_penroseH {μ : ℝ} {k : ℕ} (hμ : 0 < μ) (hk : 0 < k) :
    (μ / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - μ) =
      Real.exp (μ * penroseH (μ / (k : ℝ))) := by
  simpa only [Real.rpow_natCast] using
    div_rpow_mul_exp_sub_eq_exp_mul_penroseH hμ (Nat.cast_pos.mpr hk)

end AnalyticProperties

/-! ### Penrose binomial Chernoff tail bounds -/

section PenroseBinomialTails

section HasLawBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
  {n : ℕ} {p : unitInterval}

private lemma measureReal_ge_le_exp_neg_binomialRate_of_hasLaw_binomial {k : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) (hn : 0 < n)
    (hnk : (n : ℝ) * (p : ℝ) ≤ k) :
    P.real {ω | k ≤ (X ω : ℝ)} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) * binomialRate (k / ((n : ℝ) * (p : ℝ)))) := by
  have hμ_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hn) hp
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  set δ : ℝ := k / μ - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_div hμ_pos).mpr hnk)
  have hthresh : (1 + δ) * ((p : ℝ) * n) = k := by
    rw [mul_comm (p : ℝ) (n : ℝ)]; dsimp only [δ]
    rw [add_sub_cancel]; exact div_mul_cancel₀ k hμ_pos.ne'
  have hrate : -((p : ℝ) * n) * bennettRate δ = -μ * binomialRate (k / μ) := by
    rw [binomialRate_eq_bennettRate, mul_comm (p : ℝ) (n : ℝ)]
  rw [show {ω | k ≤ (X ω : ℝ)} = {ω | (1 + δ) * ((p : ℝ) * n) ≤ (X ω : ℝ)} by rw [hthresh],
    ← hrate]
  exact measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hX hδ

private lemma measureReal_le_le_exp_neg_binomialRate_of_hasLaw_binomial {k : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hμ_pos : 0 < (n : ℝ) * (p : ℝ))
    (hk : 0 < k) (hkn : k ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | (X ω : ℝ) ≤ k} ≤
      Real.exp (-((n : ℝ) * (p : ℝ)) * binomialRate (k / ((n : ℝ) * (p : ℝ)))) := by
  set μ : ℝ := (n : ℝ) * (p : ℝ)
  set δ : ℝ := 1 - k / μ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr ((div_le_one hμ_pos).mpr hkn)
  have hδ1 : δ < 1 := sub_lt_self 1 (div_pos hk hμ_pos)
  have hthresh : (1 - δ) * ((p : ℝ) * n) = k := by
    rw [mul_comm (p : ℝ) (n : ℝ)]; dsimp only [δ]
    rw [sub_sub_cancel]; exact div_mul_cancel₀ k hμ_pos.ne'
  have hrate : -((p : ℝ) * n) * bennettRate (-δ) = -μ * binomialRate (k / μ) := by
    rw [binomialRate_eq_bennettRate, mul_comm (p : ℝ) (n : ℝ),
      show -δ = k / μ - 1 by dsimp only [δ]; ring]
  rw [show {ω | (X ω : ℝ) ≤ k} = {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * n)} by rw [hthresh],
    ← hrate]
  exact measureReal_le_one_sub_mul_le_exp_bennettRate_of_hasLaw_binomial hX hδ0 hδ1

private lemma measureReal_ge_zero_of_zero_trials {k : ℝ}
    (hX : HasLaw X Bin(0, p) P) (hk : 0 < k) : P.real {ω | k ≤ (X ω : ℝ)} = 0 := by
  have hnull : P {ω | k ≤ (X ω : ℝ)} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 (ae_le_of_hasLaw_binomial hX))
    simp only [Set.mem_ofPred_eq, nonpos_iff_eq_zero] at hω ⊢
    exact (Nat.cast_pos.mp (hk.trans_le hω)).ne'
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

private lemma binomial_mean_pos_of_pos_le {k : ℝ} (hp : 0 < (p : ℝ)) (hk : 0 < k)
    (hkn : k ≤ (n : ℝ) * (p : ℝ)) : 0 < (n : ℝ) * (p : ℝ) := by
  have hn : 0 < n := by
    by_contra hn0; rw [Nat.eq_zero_of_not_pos hn0, Nat.cast_zero, zero_mul] at hkn; linarith
  exact mul_pos (Nat.cast_pos.mpr hn) hp

/-- **Penrose upper-tail binomial Chernoff bound** in power--exponential form for
`HasLaw X Bin(n, p) P` with `0 < (p : ℝ)`, `(n : ℝ) * (p : ℝ) ≤ k`, and `0 < k`. -/
theorem HasLaw.measureReal_ge_le_rpow_mul_exp_of_binomial {k : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ k) (hk : 0 < k) :
    P.real {ω | k ≤ (X ω : ℝ)} ≤
      (((n : ℝ) * (p : ℝ)) / k) ^ k * Real.exp (k - (n : ℝ) * (p : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; rw [measureReal_ge_zero_of_zero_trials hX hk]; positivity
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hμ_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hn_pos) hp
    refine (measureReal_ge_le_exp_neg_binomialRate_of_hasLaw_binomial hX hp hn_pos hnk).trans_eq ?_
    rw [div_rpow_mul_exp_sub_eq_exp_mul_penroseH hμ_pos hk,
      penroseH_div_eq_neg_binomialRate_div hμ_pos hk]; ring_nf

/-- **Penrose upper-tail binomial Chernoff bound** (`penroseH` form) for `HasLaw X Bin(n, p) P`
with `0 < (p : ℝ)`, `(n : ℝ) * (p : ℝ) ≤ k`, and `0 < k`. -/
theorem HasLaw.measureReal_ge_le_exp_mul_penroseH_of_binomial {k : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ k) (hk : 0 < k) :
    P.real {ω | k ≤ (X ω : ℝ)} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / k)) := by
  by_cases hn : n = 0
  · subst hn; rw [measureReal_ge_zero_of_zero_trials hX hk]; exact (Real.exp_pos _).le
  · have hμ_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hp
    exact (hX.measureReal_ge_le_rpow_mul_exp_of_binomial hp hnk hk).trans_eq
      (div_rpow_mul_exp_sub_eq_exp_mul_penroseH hμ_pos hk)

/-- Natural-number threshold version of `HasLaw.measureReal_ge_le_rpow_mul_exp_of_binomial`. -/
theorem HasLaw.measureReal_ge_nat_le_pow_mul_exp_of_binomial {k : ℕ} (hX : HasLaw X Bin(n, p) P)
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ (k : ℝ)) (hk : 0 < k) :
    P.real {ω | k ≤ X ω} ≤
      (((n : ℝ) * (p : ℝ)) / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - (n : ℝ) * (p : ℝ)) := by
  rw [show {ω | k ≤ X ω} = {ω | (k : ℝ) ≤ (X ω : ℝ)} from
    by ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_le], ← Real.rpow_natCast]
  exact hX.measureReal_ge_le_rpow_mul_exp_of_binomial hp hnk (Nat.cast_pos.mpr hk)

/-- Natural-number threshold version of `HasLaw.measureReal_ge_le_exp_mul_penroseH_of_binomial`. -/
theorem HasLaw.measureReal_ge_nat_le_exp_mul_penroseH_of_binomial {k : ℕ}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ (k : ℝ))
    (hk : 0 < k) :
    P.real {ω | k ≤ X ω} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / (k : ℝ))) := by
  rw [show {ω | k ≤ X ω} = {ω | (k : ℝ) ≤ (X ω : ℝ)} from
    by ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_le]]
  exact hX.measureReal_ge_le_exp_mul_penroseH_of_binomial hp hnk (Nat.cast_pos.mpr hk)

/-- **Penrose lower-tail binomial Chernoff bound** in power--exponential form for
`HasLaw X Bin(n, p) P` with `0 < (p : ℝ)` and `0 < k ≤ (n : ℝ) * (p : ℝ)`. -/
theorem HasLaw.measureReal_le_le_rpow_mul_exp_of_binomial {k : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : k ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | (X ω : ℝ) ≤ k} ≤
      (((n : ℝ) * (p : ℝ)) / k) ^ k * Real.exp (k - (n : ℝ) * (p : ℝ)) := by
  have hμ_pos : 0 < (n : ℝ) * (p : ℝ) := binomial_mean_pos_of_pos_le hp hk hkn
  refine (measureReal_le_le_exp_neg_binomialRate_of_hasLaw_binomial hX hμ_pos hk hkn).trans_eq ?_
  rw [div_rpow_mul_exp_sub_eq_exp_mul_penroseH hμ_pos hk,
    penroseH_div_eq_neg_binomialRate_div hμ_pos hk]; ring_nf

/-- **Penrose lower-tail binomial Chernoff bound** (`penroseH` form) for `HasLaw X Bin(n, p) P`
with `0 < (p : ℝ)` and `0 < k ≤ (n : ℝ) * (p : ℝ)`. -/
theorem HasLaw.measureReal_le_le_exp_mul_penroseH_of_binomial {k : ℝ} (hX : HasLaw X Bin(n, p) P)
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : k ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | (X ω : ℝ) ≤ k} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / k)) :=
  (hX.measureReal_le_le_rpow_mul_exp_of_binomial hp hk hkn).trans_eq
    (div_rpow_mul_exp_sub_eq_exp_mul_penroseH (binomial_mean_pos_of_pos_le hp hk hkn) hk)

/-- Natural-number threshold version of `HasLaw.measureReal_le_le_rpow_mul_exp_of_binomial`. -/
theorem HasLaw.measureReal_le_nat_le_pow_mul_exp_of_binomial {k : ℕ} (hX : HasLaw X Bin(n, p) P)
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : (k : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | X ω ≤ k} ≤
      (((n : ℝ) * (p : ℝ)) / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - (n : ℝ) * (p : ℝ)) := by
  rw [show {ω | X ω ≤ k} = {ω | (X ω : ℝ) ≤ (k : ℝ)} from
    by ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_le], ← Real.rpow_natCast]
  exact hX.measureReal_le_le_rpow_mul_exp_of_binomial hp (Nat.cast_pos.mpr hk) hkn

/-- Natural-number threshold version of `HasLaw.measureReal_le_le_exp_mul_penroseH_of_binomial`. -/
theorem HasLaw.measureReal_le_nat_le_exp_mul_penroseH_of_binomial {k : ℕ}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) (hk : 0 < k)
    (hkn : (k : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    P.real {ω | X ω ≤ k} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / (k : ℝ))) := by
  rw [show {ω | X ω ≤ k} = {ω | (X ω : ℝ) ≤ (k : ℝ)} from
    by ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_le]]
  exact hX.measureReal_le_le_exp_mul_penroseH_of_binomial hp (Nat.cast_pos.mpr hk) hkn

/-- Zero-count boundary bound: `P.real {ω | X ω = 0} ≤ exp (-(p : ℝ) * n)`. -/
theorem HasLaw.measureReal_eq_zero_le_exp_of_binomial (hX : HasLaw X Bin(n, p) P) :
    P.real {ω | X ω = 0} ≤ Real.exp (-(p : ℝ) * n) := by
  rw [hX.measureReal_eq (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0),
    show (Bin(n, p) : Measure ℕ).real {k : ℕ | k = 0} = (1 - (p : ℝ)) ^ n from
      binomial_real_zero n p]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one p))
    (Real.one_sub_le_exp_neg (p : ℝ)) n).trans_eq ?_
  rw [← exp_natCast_mul]; congr 1; ring

/-- Real nonpositivity zero-count boundary bound for `HasLaw X Bin(n, p) P`. -/
theorem HasLaw.measureReal_le_zero_le_exp_of_binomial (hX : HasLaw X Bin(n, p) P) :
    P.real {ω | (X ω : ℝ) ≤ 0} ≤ Real.exp (-(p : ℝ) * n) := by
  rw [show {ω | (X ω : ℝ) ≤ 0} = {ω | X ω = 0} from
    by ext ω; simp only [Set.mem_ofPred_eq, Nat.cast_nonpos]]
  exact hX.measureReal_eq_zero_le_exp_of_binomial

end HasLawBounds

/-- Penrose upper-tail binomial Chernoff bound on `Bin(n, p)` in power--exponential form. -/
theorem binomial_real_ge_le_rpow_mul_exp (n : ℕ) {p : unitInterval} {k : ℝ}
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ k) (hk : 0 < k) :
    Bin(n, p).real {j : ℕ | k ≤ (j : ℝ)} ≤
      (((n : ℝ) * (p : ℝ)) / k) ^ k * Real.exp (k - (n : ℝ) * (p : ℝ)) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_ge_le_rpow_mul_exp_of_binomial hp hnk hk

/-- Penrose upper-tail binomial Chernoff bound on `Bin(n, p)` in `penroseH` form. -/
theorem binomial_real_ge_le_exp_mul_penroseH (n : ℕ) {p : unitInterval} {k : ℝ}
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ k) (hk : 0 < k) :
    Bin(n, p).real {j : ℕ | k ≤ (j : ℝ)} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / k)) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_ge_le_exp_mul_penroseH_of_binomial hp hnk hk

/-- Natural-number upper-tail bound on `Bin(n, p)` in power--exponential form. -/
theorem binomial_real_ge_nat_le_pow_mul_exp (n k : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ (k : ℝ)) (hk : 0 < k) :
    Bin(n, p).real {j : ℕ | k ≤ j} ≤
      (((n : ℝ) * (p : ℝ)) / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - (n : ℝ) * (p : ℝ)) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_ge_nat_le_pow_mul_exp_of_binomial hp hnk hk

/-- Natural-number upper-tail bound on `Bin(n, p)` in `penroseH` form. -/
theorem binomial_real_ge_nat_le_exp_mul_penroseH (n k : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hnk : (n : ℝ) * (p : ℝ) ≤ (k : ℝ)) (hk : 0 < k) :
    Bin(n, p).real {j : ℕ | k ≤ j} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / (k : ℝ))) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_ge_nat_le_exp_mul_penroseH_of_binomial hp hnk hk

/-- Penrose lower-tail binomial Chernoff bound on `Bin(n, p)` in power--exponential form. -/
theorem binomial_real_le_le_rpow_mul_exp (n : ℕ) {p : unitInterval} {k : ℝ}
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : k ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {j : ℕ | (j : ℝ) ≤ k} ≤
      (((n : ℝ) * (p : ℝ)) / k) ^ k * Real.exp (k - (n : ℝ) * (p : ℝ)) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_le_le_rpow_mul_exp_of_binomial hp hk hkn

/-- Penrose lower-tail binomial Chernoff bound on `Bin(n, p)` in `penroseH` form. -/
theorem binomial_real_le_le_exp_mul_penroseH (n : ℕ) {p : unitInterval} {k : ℝ}
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : k ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {j : ℕ | (j : ℝ) ≤ k} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / k)) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_le_le_exp_mul_penroseH_of_binomial hp hk hkn

/-- Natural-number lower-tail bound on `Bin(n, p)` in power--exponential form. -/
theorem binomial_real_le_nat_le_pow_mul_exp (n k : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : (k : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {j : ℕ | j ≤ k} ≤
      (((n : ℝ) * (p : ℝ)) / (k : ℝ)) ^ k * Real.exp ((k : ℝ) - (n : ℝ) * (p : ℝ)) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_le_nat_le_pow_mul_exp_of_binomial hp hk hkn

/-- Natural-number lower-tail bound on `Bin(n, p)` in `penroseH` form. -/
theorem binomial_real_le_nat_le_exp_mul_penroseH (n k : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hk : 0 < k) (hkn : (k : ℝ) ≤ (n : ℝ) * (p : ℝ)) :
    Bin(n, p).real {j : ℕ | j ≤ k} ≤
      Real.exp (((n : ℝ) * (p : ℝ)) * penroseH (((n : ℝ) * (p : ℝ)) / (k : ℝ))) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_le_nat_le_exp_mul_penroseH_of_binomial hp hk hkn

/-- Direct zero-count boundary bound on `Bin(n, p)`: `≤ exp (-(p : ℝ) * n)`. -/
theorem binomial_real_zero_le_exp (n : ℕ) (p : unitInterval) :
    Bin(n, p).real ({0} : Set ℕ) ≤ Real.exp (-(p : ℝ) * n) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_eq_zero_le_exp_of_binomial

/-- Direct nonpositivity zero-count boundary bound on `Bin(n, p)`: `≤ exp (-(p : ℝ) * n)`. -/
theorem binomial_real_le_zero_le_exp (n : ℕ) (p : unitInterval) :
    Bin(n, p).real {k : ℕ | (k : ℝ) ≤ 0} ≤ Real.exp (-(p : ℝ) * n) :=
  (HasLaw.id (μ := Bin(n, p))).measureReal_le_zero_le_exp_of_binomial

end PenroseBinomialTails

/-! ### Inverse Cramér--Binomial roots -/

section InverseRoots

/-- Upper inverse Cramér--Binomial root `binomialUpperRoot c`: for `c ≥ 0`, the unique
`a ∈ [1, ∞)` satisfying `binomialRate a = c`. -/
noncomputable def binomialUpperRoot (c : ℝ) : ℝ := sInf {a : ℝ | 1 ≤ a ∧ c ≤ binomialRate a}

/-- Definitional unfolding of `binomialUpperRoot`. -/
theorem binomialUpperRoot_def (c : ℝ) :
    binomialUpperRoot c = sInf {a : ℝ | 1 ≤ a ∧ c ≤ binomialRate a} := rfl

private lemma exists_mem_Ici_binomialRate_eq {c : ℝ} (hc : 0 ≤ c) :
    ∃ a ∈ Set.Ici (1 : ℝ), binomialRate a = c := by
  obtain ⟨b, hbc, hb1⟩ :=
    ((tendsto_binomialRate_atTop.eventually_ge_atTop c).and (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hb1 continuous_binomialRate.continuousOn
    (by rw [binomialRate_one]; exact ⟨hc, hbc⟩)
  exact ⟨a, ha_mem.1, ha_eq⟩

/-- Uniqueness characterization of `binomialUpperRoot`: if `1 ≤ a` and `binomialRate a = c`, then
`binomialUpperRoot c = a`. -/
theorem binomialUpperRoot_eq_of_eq {a c : ℝ} (ha : 1 ≤ a) (hac : binomialRate a = c) :
    binomialUpperRoot c = a := by
  have hset : {x : ℝ | 1 ≤ x ∧ c ≤ binomialRate x} = Set.Ici a := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hx1, hcx⟩ ↦ ?_, fun hax ↦ ⟨ha.trans hax, ?_⟩⟩
    · by_contra! hxa; linarith [strictMonoOn_binomialRate_Ici hx1 ha hxa]
    · rw [← hac]; exact strictMonoOn_binomialRate_Ici.monotoneOn ha (ha.trans hax) hax
  rw [binomialUpperRoot_def, hset, csInf_Ici]

/-- `binomialUpperRoot (binomialRate a) = a` for every `a ≥ 1`. -/
theorem binomialUpperRoot_binomialRate {a : ℝ} (ha : 1 ≤ a) :
    binomialUpperRoot (binomialRate a) = a :=
  binomialUpperRoot_eq_of_eq ha rfl

/-- `binomialUpperRoot` takes the value `1` at `0`. -/
@[simp, grind =]
theorem binomialUpperRoot_zero : binomialUpperRoot 0 = 1 :=
  binomialUpperRoot_eq_of_eq le_rfl binomialRate_one

/-- For every `c ≥ 0`, `1 ≤ binomialUpperRoot c`. -/
theorem one_le_binomialUpperRoot {c : ℝ} (hc : 0 ≤ c) : 1 ≤ binomialUpperRoot c := by
  obtain ⟨a, ha1, rfl⟩ := exists_mem_Ici_binomialRate_eq hc
  rwa [binomialUpperRoot_binomialRate ha1]

/-- For every `c ≥ 0`, `binomialRate (binomialUpperRoot c) = c`. -/
@[simp, grind =]
theorem binomialRate_binomialUpperRoot {c : ℝ} (hc : 0 ≤ c) :
    binomialRate (binomialUpperRoot c) = c := by
  obtain ⟨a, ha1, rfl⟩ := exists_mem_Ici_binomialRate_eq hc
  rw [binomialUpperRoot_binomialRate ha1]

/-- Equivalence characterization of `binomialUpperRoot`: for `c ≥ 0` and `a ≥ 1`,
`binomialUpperRoot c = a ↔ binomialRate a = c`. -/
theorem binomialUpperRoot_eq_iff {a c : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ a) :
    binomialUpperRoot c = a ↔ binomialRate a = c :=
  ⟨fun h ↦ h ▸ binomialRate_binomialUpperRoot hc, binomialUpperRoot_eq_of_eq ha⟩

/-- For every `c > 0`, `1 < binomialUpperRoot c`. -/
theorem one_lt_binomialUpperRoot {c : ℝ} (hc : 0 < c) : 1 < binomialUpperRoot c := by
  refine lt_of_le_of_ne (one_le_binomialUpperRoot hc.le) (fun h ↦ ?_)
  have h0 := binomialRate_binomialUpperRoot hc.le
  rw [← h, binomialRate_one] at h0; linarith

/-- For every `c ≥ 0`, `penroseH (1 / binomialUpperRoot c) = -c`. -/
theorem penroseH_inv_binomialUpperRoot {c : ℝ} (hc : 0 ≤ c) :
    penroseH (1 / binomialUpperRoot c) = -c := by
  rw [penroseH_inv (zero_lt_one.trans_le (one_le_binomialUpperRoot hc)),
    binomialRate_binomialUpperRoot hc]

/-- `binomialUpperRoot` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_binomialUpperRoot : StrictMonoOn binomialUpperRoot (Set.Ici (0 : ℝ)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  by_contra! hle
  have hmono := strictMonoOn_binomialRate_Ici.monotoneOn
    (one_le_binomialUpperRoot hc₂) (one_le_binomialUpperRoot hc₁) hle
  rw [binomialRate_binomialUpperRoot hc₂, binomialRate_binomialUpperRoot hc₁] at hmono; linarith

/-- As `c → +∞`, `binomialUpperRoot c → +∞`. -/
theorem tendsto_binomialUpperRoot_atTop : Tendsto binomialUpperRoot atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set b : ℝ := max M 1
  have hb1 : 1 ≤ b := le_max_right M 1
  refine ⟨binomialRate b, fun c hc ↦ ?_⟩
  have hrb : 0 ≤ binomialRate b := binomialRate_nonneg (zero_le_one.trans hb1)
  have hle : b ≤ binomialUpperRoot c := by
    rw [← binomialUpperRoot_binomialRate hb1]
    exact strictMonoOn_binomialUpperRoot.monotoneOn hrb (hrb.trans hc) hc
  exact (le_max_left M 1).trans hle

/-- Lower inverse Cramér--Binomial root `binomialLowerRoot c`: for `c ∈ [0, 1)`, the unique
`a ∈ (0, 1]` satisfying `binomialRate a = c`. -/
noncomputable def binomialLowerRoot (c : ℝ) : ℝ :=
  sInf {a : ℝ | a ∈ Set.Ioc (0 : ℝ) 1 ∧ binomialRate a ≤ c}

/-- Definitional unfolding of `binomialLowerRoot`. -/
theorem binomialLowerRoot_def (c : ℝ) :
    binomialLowerRoot c = sInf {a : ℝ | a ∈ Set.Ioc (0 : ℝ) 1 ∧ binomialRate a ≤ c} := rfl

private lemma exists_mem_Ioc_binomialRate_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ a ∈ Set.Ioc (0 : ℝ) 1, binomialRate a = c := by
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' zero_le_one
    continuous_binomialRate.continuousOn
    (by rw [binomialRate_one, binomialRate_zero]; exact ⟨hc0, hc1.le⟩)
  have ha0 : a ≠ 0 := by rintro rfl; rw [binomialRate_zero] at ha_eq; linarith
  exact ⟨a, ⟨lt_of_le_of_ne ha_mem.1 ha0.symm, ha_mem.2⟩, ha_eq⟩

/-- Uniqueness characterization of `binomialLowerRoot`: if `a ∈ (0, 1]` and `binomialRate a = c`,
then `binomialLowerRoot c = a`. -/
theorem binomialLowerRoot_eq_of_eq {a c : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1)
    (hac : binomialRate a = c) : binomialLowerRoot c = a := by
  have hset : {x : ℝ | x ∈ Set.Ioc (0 : ℝ) 1 ∧ binomialRate x ≤ c} = Set.Icc a 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
    refine ⟨fun ⟨⟨hx0, hx1⟩, hxc⟩ ↦ ⟨?_, hx1⟩,
      fun ⟨hax, hx1⟩ ↦ ⟨⟨ha.1.trans_le hax, hx1⟩, ?_⟩⟩
    · by_contra! hxa; linarith [strictAntiOn_binomialRate_Ioc ⟨hx0, hx1⟩ ha hxa]
    · rw [← hac]; exact strictAntiOn_binomialRate_Ioc.antitoneOn ha ⟨ha.1.trans_le hax, hx1⟩ hax
  rw [binomialLowerRoot_def, hset, csInf_Icc ha.2]

/-- `binomialLowerRoot (binomialRate a) = a` for every `a ∈ (0, 1]`. -/
theorem binomialLowerRoot_binomialRate {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    binomialLowerRoot (binomialRate a) = a :=
  binomialLowerRoot_eq_of_eq ha rfl

/-- `binomialLowerRoot` takes the value `1` at `0`. -/
@[simp, grind =]
theorem binomialLowerRoot_zero : binomialLowerRoot 0 = 1 :=
  binomialLowerRoot_eq_of_eq ⟨zero_lt_one, le_rfl⟩ binomialRate_one

/-- For every `c ∈ [0, 1)`, `0 < binomialLowerRoot c`. -/
theorem binomialLowerRoot_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) : 0 < binomialLowerRoot c := by
  obtain ⟨a, ha_mem, rfl⟩ := exists_mem_Ioc_binomialRate_eq hc0 hc1
  rw [binomialLowerRoot_binomialRate ha_mem]; exact ha_mem.1

/-- For every `c ∈ [0, 1)`, `binomialLowerRoot c ≤ 1`. -/
theorem binomialLowerRoot_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    binomialLowerRoot c ≤ 1 := by
  obtain ⟨a, ha_mem, rfl⟩ := exists_mem_Ioc_binomialRate_eq hc0 hc1
  rw [binomialLowerRoot_binomialRate ha_mem]; exact ha_mem.2

/-- For every `c ∈ [0, 1)`, `binomialRate (binomialLowerRoot c) = c`. -/
@[simp, grind =]
theorem binomialRate_binomialLowerRoot {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    binomialRate (binomialLowerRoot c) = c := by
  obtain ⟨a, ha_mem, rfl⟩ := exists_mem_Ioc_binomialRate_eq hc0 hc1
  rw [binomialLowerRoot_binomialRate ha_mem]

/-- Equivalence characterization of `binomialLowerRoot`: for `c ∈ [0, 1)` and `a ∈ (0, 1]`,
`binomialLowerRoot c = a ↔ binomialRate a = c`. -/
theorem binomialLowerRoot_eq_iff {a c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) : binomialLowerRoot c = a ↔ binomialRate a = c :=
  ⟨fun h ↦ h ▸ binomialRate_binomialLowerRoot hc0 hc1, binomialLowerRoot_eq_of_eq ha⟩

/-- For every `c ∈ (0, 1)`, `binomialLowerRoot c < 1`. -/
theorem binomialLowerRoot_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    binomialLowerRoot c < 1 := by
  refine lt_of_le_of_ne (binomialLowerRoot_le_one hc0.le hc1) (fun h ↦ ?_)
  have h0 := binomialRate_binomialLowerRoot hc0.le hc1
  rw [h, binomialRate_one] at h0; linarith

/-- For every `c ∈ [0, 1)`, `penroseH (1 / binomialLowerRoot c) = -c`. -/
theorem penroseH_inv_binomialLowerRoot {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    penroseH (1 / binomialLowerRoot c) = -c := by
  rw [penroseH_inv (binomialLowerRoot_pos hc0 hc1), binomialRate_binomialLowerRoot hc0 hc1]

/-- `binomialLowerRoot` is strictly antitone on `[0, 1)`. -/
theorem strictAntiOn_binomialLowerRoot : StrictAntiOn binomialLowerRoot (Set.Ico (0 : ℝ) 1) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  by_contra! hle
  have hanti := strictAntiOn_binomialRate_Ioc.antitoneOn
    ⟨binomialLowerRoot_pos hc₁.1 hc₁.2, binomialLowerRoot_le_one hc₁.1 hc₁.2⟩
    ⟨binomialLowerRoot_pos hc₂.1 hc₂.2, binomialLowerRoot_le_one hc₂.1 hc₂.2⟩ hle
  rw [binomialRate_binomialLowerRoot hc₁.1 hc₁.2,
    binomialRate_binomialLowerRoot hc₂.1 hc₂.2] at hanti; linarith

/-- As `c → 1⁻`, `binomialLowerRoot c → 0`. -/
theorem tendsto_binomialLowerRoot_nhdsWithin_one :
    Tendsto binomialLowerRoot (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ₀ : ℝ := min (ε / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε) (by norm_num)
  have hδ₀_lt : δ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set d : ℝ := binomialRate δ₀
  have hd_pos : 0 < d := binomialRate_pos hδ₀_pos.le hδ₀_lt.ne
  have hd_lt : d < 1 := by
    simpa only [binomialRate_zero] using strictAntiOn_binomialRate_Icc
      (Set.left_mem_Icc.mpr zero_le_one) ⟨hδ₀_pos.le, hδ₀_lt.le⟩ hδ₀_pos
  filter_upwards [Ioo_mem_nhdsLT hd_lt] with c hc
  have hc0 : 0 ≤ c := (hd_pos.trans hc.1).le
  have hroot_d : binomialLowerRoot d = δ₀ :=
    binomialLowerRoot_eq_of_eq ⟨hδ₀_pos, hδ₀_lt.le⟩ rfl
  have hroot_lt : binomialLowerRoot c < δ₀ :=
    (strictAntiOn_binomialLowerRoot ⟨hd_pos.le, hd_lt⟩ ⟨hc0, hc.2⟩ hc.1).trans_eq hroot_d
  rw [Real.dist_eq, sub_zero, abs_of_pos (binomialLowerRoot_pos hc0 hc.2)]
  exact (hroot_lt.trans_le (min_le_left _ _)).trans (half_lt_self hε)

end InverseRoots

/-! ### Stretched-exponential summability, Borel--Cantelli bridges, and witnesses -/

section SummabilityAndBorelCantelli

/-- **Stretched-exponential summability**: for all `c > 0` and `δ > 0`, the series
`∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ δ)` converges. -/
theorem summable_exp_neg_mul_rpow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ δ)) := by
  have ho := (isLittleO_exp_neg_mul_rpow_atTop hc (-2 / δ)).comp_tendsto
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop)
  have heq : (fun n : ℕ ↦ ((n : ℝ) ^ δ) ^ (-2 / δ)) =ᶠ[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) :=
    Eventually.of_forall fun n ↦ by
      dsimp only; rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ (-2 : ℝ) hδ.ne']
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num))
    ((ho.isBigO.congr_right fun _ ↦ rfl).trans heq.isBigO)

/-- **Extended-real `liminf` Borel--Cantelli scaling bridge**: on a finite measure space `(Ω, P)`,
if `0 < g n` eventually as `n → ∞` and `∑' n, P.real {ω | f n ω ≤ a * g n}` converges, then
`(a : EReal) ≤ liminf (fun n ↦ ((f n ω / g n : ℝ) : EReal)) atTop` `P`-a.e. -/
theorem ae_le_liminf_div_of_summable_measureReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} {g : ℕ → ℝ} {a : ℝ} (hg : ∀ᶠ n in atTop, 0 < g n)
    (hsum : Summable (fun n ↦ P.real {ω | f n ω ≤ a * g n})) :
    ∀ᵐ ω ∂P, (a : EReal) ≤ liminf (fun n ↦ ((f n ω / g n : ℝ) : EReal)) atTop := by
  filter_upwards [ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal _).mpr hsum)] with ω hω
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hω, hg] with n hn hgn
  simp only [not_le] at hn
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hgn).mpr hn.le)

/-- **Extended-real `limsup` Borel--Cantelli scaling bridge**: on a finite measure space `(Ω, P)`,
if `0 < g n` eventually as `n → ∞` and `∑' n, P.real {ω | a * g n ≤ f n ω}` converges, then
`limsup (fun n ↦ ((f n ω / g n : ℝ) : EReal)) atTop ≤ (a : EReal)` `P`-a.e. -/
theorem ae_limsup_div_le_of_summable_measureReal_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℕ → Ω → ℝ} {g : ℕ → ℝ} {a : ℝ} (hg : ∀ᶠ n in atTop, 0 < g n)
    (hsum : Summable (fun n ↦ P.real {ω | a * g n ≤ f n ω})) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ ((f n ω / g n : ℝ) : EReal)) atTop ≤ (a : EReal) := by
  filter_upwards [ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal _).mpr hsum)] with ω hω
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hω, hg] with n hn hgn
  simp only [not_le] at hn
  exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hgn).mpr hn.le)

private lemma eventually_mean_pos_of_rpow {N : ℕ → ℕ} {p : ℕ → unitInterval} {c δ : ℝ}
    (hc : 0 < c) (hmean : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ δ ≤ (N n : ℝ) * (p n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, 0 < (N n : ℝ) * (p n : ℝ) := by
  filter_upwards [hmean, eventually_gt_atTop 0] with n hn hn0
  exact (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) δ)).trans_le hn

/-- **Binomial upper-tail stretched-exponential Borel--Cantelli scaling**: if `X n ~ Bin(N n, p n)`
with `(N n : ℝ) * (p n : ℝ) ≥ c * n ^ δ` eventually (`c, δ > 0`), then for every `γ > 0`,
`limsup_{n → ∞} (X n ω / ((N n : ℝ) * (p n : ℝ))) ≤ binomialUpperRoot γ` in `EReal` `P`-a.e. -/
theorem HasLaw.ae_limsup_div_le_binomialUpperRoot_of_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℕ} {N : ℕ → ℕ} {p : ℕ → unitInterval} {c δ γ : ℝ}
    (hX : ∀ n, HasLaw (X n) Bin(N n, p n) P)
    (hc : 0 < c) (hδ : 0 < δ) (hγ : 0 < γ)
    (hmean : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ δ ≤ (N n : ℝ) * (p n : ℝ)) :
    ∀ᵐ ω ∂P, limsup (fun n ↦ (((X n ω : ℝ) / ((N n : ℝ) * (p n : ℝ)) : ℝ) : EReal)) atTop ≤
      (binomialUpperRoot γ : EReal) := by
  set a : ℝ := binomialUpperRoot γ
  have ha1 : 1 ≤ a := one_le_binomialUpperRoot hγ.le
  have hg := eventually_mean_pos_of_rpow hc hmean
  have hle : ∀ᶠ n : ℕ in atTop,
      ‖P.real {ω | a * ((N n : ℝ) * (p n : ℝ)) ≤ (X n ω : ℝ)}‖ ≤
        Real.exp (-(c * γ) * (n : ℝ) ^ δ) := by
    filter_upwards [hmean, hg] with n hn hμ_pos
    set μ : ℝ := (N n : ℝ) * (p n : ℝ)
    have hpn : 0 < (p n : ℝ) := pos_of_mul_pos_right hμ_pos (Nat.cast_nonneg (N n))
    have hbound := (hX n).measureReal_ge_le_exp_mul_penroseH_of_binomial hpn
      (le_mul_of_one_le_left hμ_pos.le ha1) (mul_pos (zero_lt_one.trans_le ha1) hμ_pos)
    rw [show μ / (a * μ) = 1 / a by field_simp [hμ_pos.ne'],
      penroseH_inv_binomialUpperRoot hγ.le] at hbound
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hbound.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hn hγ.le]))
  exact ae_limsup_div_le_of_summable_measureReal_ge hg
    ((summable_exp_neg_mul_rpow (mul_pos hc hγ) hδ).of_norm_bounded_eventually_nat hle)

/-- **Binomial lower-tail stretched-exponential Borel--Cantelli scaling**: if `X n ~ Bin(N n, p n)`
with `(N n : ℝ) * (p n : ℝ) ≥ c * n ^ δ` eventually (`c, δ > 0`), then for every `γ ∈ (0, 1)`,
`binomialLowerRoot γ ≤ liminf_{n → ∞} (X n ω / ((N n : ℝ) * (p n : ℝ)))` in `EReal` `P`-a.e. -/
theorem HasLaw.ae_le_liminf_div_binomialLowerRoot_of_rpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℕ} {N : ℕ → ℕ} {p : ℕ → unitInterval} {c δ γ : ℝ}
    (hX : ∀ n, HasLaw (X n) Bin(N n, p n) P)
    (hc : 0 < c) (hδ : 0 < δ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hmean : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ δ ≤ (N n : ℝ) * (p n : ℝ)) :
    ∀ᵐ ω ∂P, (binomialLowerRoot γ : EReal) ≤
      liminf (fun n ↦ (((X n ω : ℝ) / ((N n : ℝ) * (p n : ℝ)) : ℝ) : EReal)) atTop := by
  set a : ℝ := binomialLowerRoot γ
  have ha_pos : 0 < a := binomialLowerRoot_pos hγ0.le hγ1
  have ha1 : a ≤ 1 := binomialLowerRoot_le_one hγ0.le hγ1
  have hg := eventually_mean_pos_of_rpow hc hmean
  have hle : ∀ᶠ n : ℕ in atTop,
      ‖P.real {ω | (X n ω : ℝ) ≤ a * ((N n : ℝ) * (p n : ℝ))}‖ ≤
        Real.exp (-(c * γ) * (n : ℝ) ^ δ) := by
    filter_upwards [hmean, hg] with n hn hμ_pos
    set μ : ℝ := (N n : ℝ) * (p n : ℝ)
    have hpn : 0 < (p n : ℝ) := pos_of_mul_pos_right hμ_pos (Nat.cast_nonneg (N n))
    have hbound := (hX n).measureReal_le_le_exp_mul_penroseH_of_binomial hpn
      (mul_pos ha_pos hμ_pos) (mul_le_of_le_one_left hμ_pos.le ha1)
    rw [show μ / (a * μ) = 1 / a by field_simp [hμ_pos.ne'],
      penroseH_inv_binomialLowerRoot hγ0.le hγ1] at hbound
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hbound.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hn hγ0.le]))
  exact ae_le_liminf_div_of_summable_measureReal_le hg
    ((summable_exp_neg_mul_rpow (mul_pos hc hγ0) hδ).of_norm_bounded_eventually_nat hle)

/-- **Non-vacuity and strict separation witness**: on `[Nontrivial ℝ]` and `[Nontrivial ℕ]`,
exhibits `binomialUpperRoot (1 / 2) > 1`, `binomialLowerRoot (1 / 2) ∈ (0, 1)`, strict Penrose
Chernoff separation on `Bin(2, 1 / 2)` for both tails and `k = 0`, and summability at
`δ = 1 / 2`. -/
theorem exists_nontrivial_penrose_chernoff_witness :
    ∃ p : unitInterval, Nontrivial ℝ ∧ Nontrivial ℕ ∧
      1 < binomialUpperRoot (1 / 2) ∧ binomialRate (binomialUpperRoot (1 / 2)) = 1 / 2 ∧
      binomialLowerRoot (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 ∧
      binomialRate (binomialLowerRoot (1 / 2)) = 1 / 2 ∧
      0 < (p : ℝ) ∧ (2 : ℝ) * (p : ℝ) = 1 ∧
      Bin(2, p).real {j : ℕ | (2 : ℝ) ≤ (j : ℝ)} = 1 / 4 ∧
      1 / 4 < ((2 : ℝ) * (p : ℝ) / 2) ^ (2 : ℝ) * Real.exp (2 - (2 : ℝ) * (p : ℝ)) ∧
      Real.exp (((2 : ℝ) * (p : ℝ)) * penroseH (((2 : ℝ) * (p : ℝ)) / 2)) < 1 ∧
      Bin(2, p).real {j : ℕ | (j : ℝ) ≤ 1 / 2} = 1 / 4 ∧
      1 / 4 < ((2 : ℝ) * (p : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) *
        Real.exp (1 / 2 - (2 : ℝ) * (p : ℝ)) ∧
      Real.exp (((2 : ℝ) * (p : ℝ)) * penroseH (((2 : ℝ) * (p : ℝ)) / (1 / 2))) < 1 ∧
      Bin(2, p).real ({0} : Set ℕ) = 1 / 4 ∧ 1 / 4 < Real.exp (-(p : ℝ) * 2) ∧
      Summable (fun n : ℕ ↦ Real.exp (-(1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_pos : 0 < (p : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hmean : (2 : ℝ) * (p : ℝ) = 1 := by change (2 : ℝ) * (1 / 2) = 1; norm_num
  have hup_val : Bin(2, p).real {j : ℕ | (2 : ℝ) ≤ (j : ℝ)} = 1 / 4 := by
    have hcongr : ({j : ℕ | (2 : ℝ) ≤ (j : ℝ)} : Set ℕ) =ᵐ[Bin(2, p)] ({2} : Set ℕ) := by
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(2, p)))] with j hj
      dsimp only [id_eq] at hj
      refine ⟨fun hge ↦ ?_, fun h ↦ ?_⟩
      · have hj2 : 2 ≤ j := Nat.cast_le.mp hge
        simp only [Set.mem_singleton_iff]; omega
      · simp only [Set.mem_singleton_iff] at h; subst h; norm_num
    rw [measureReal_congr hcongr, binomial_real_self]; change (1 / 2 : ℝ) ^ 2 = 1 / 4; norm_num
  have hlow_val : Bin(2, p).real {j : ℕ | (j : ℝ) ≤ 1 / 2} = 1 / 4 := by
    have hset : ({j : ℕ | (j : ℝ) ≤ 1 / 2} : Set ℕ) = {0} := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hle ↦ by_contra fun hne ↦ by
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith, fun h ↦ by subst h; norm_num⟩
    rw [hset, binomial_real_zero]; change (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4; norm_num
  have hzero_val : Bin(2, p).real ({0} : Set ℕ) = 1 / 4 := by
    rw [binomial_real_zero]; change (1 - (1 / 2 : ℝ)) ^ 2 = 1 / 4; norm_num
  have hup_sep :
      (1 / 4 : ℝ) < ((2 : ℝ) * (p : ℝ) / 2) ^ (2 : ℝ) * Real.exp (2 - (2 : ℝ) * (p : ℝ)) := by
    rw [hmean, show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num, show (2 - 1 : ℝ) = 1 by norm_num]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlow_sep : (1 / 4 : ℝ) <
      ((2 : ℝ) * (p : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) * Real.exp (1 / 2 - (2 : ℝ) * (p : ℝ)) := by
    rw [hmean, div_rpow_mul_exp_sub_eq_exp_mul_penroseH one_pos (by norm_num), one_mul,
      show (1 / (1 / 2 : ℝ)) = 2 by norm_num, penroseH_def]
    have hlt : -1 / 2 < 1 / 2 * Real.log 2 + 1 / 2 - 1 := by
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    exact (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] :
      (1 / 4 : ℝ) < Real.exp (-1 / 2 : ℝ)).trans (Real.exp_lt_exp.mpr hlt)
  have hzero_sep : (1 / 4 : ℝ) < Real.exp (-(p : ℝ) * 2) := by
    rw [show -(p : ℝ) * 2 = -1 by change -(1 / 2 : ℝ) * 2 = -1; norm_num]
    have hsq := sq_lt_sq' (by linarith [Real.exp_pos (-1 / 2 : ℝ)])
      (by linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)] :
        (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ))
    rw [← exp_natCast_mul] at hsq; norm_num at hsq; exact hsq
  exact ⟨p, inferInstance, inferInstance,
    one_lt_binomialUpperRoot (by norm_num), binomialRate_binomialUpperRoot (by norm_num),
    ⟨binomialLowerRoot_pos (by norm_num) (by norm_num),
      binomialLowerRoot_lt_one (by norm_num) (by norm_num)⟩,
    binomialRate_binomialLowerRoot (by norm_num) (by norm_num),
    hp_pos, hmean, hup_val, hup_sep,
    by rw [hmean, one_mul, Real.exp_lt_one_iff]
       exact penroseH_neg_of_pos_of_ne_one (by norm_num) (by norm_num),
    hlow_val, hlow_sep,
    by rw [hmean, one_mul, Real.exp_lt_one_iff]
       exact penroseH_neg_of_pos_of_ne_one (by norm_num) (by norm_num),
    hzero_val, hzero_sep, summable_exp_neg_mul_rpow one_pos (by norm_num)⟩

end SummabilityAndBorelCantelli

end ProbabilityTheory
