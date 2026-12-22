module

public import PaperLib.Probability.MarkovProcess.StrongStationaryTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.ProductMeasure

/-!
# Mixing Times, Aldous–Diaconis Cut-off, Coupon Collector Tails, and Optimal Random Times

Reusable mixing-time, cut-off, coupon-collector, and optimal random-time infrastructure built on
`PaperLib.Probability.MarkovProcess.StrongStationaryTime` and
`PaperLib.Probability.ProbabilityMassFunction.Basic`:

1. **Mixing times and Aldous–Diaconis cut-off**: `profileMixingTime`, `stdMixingTime`, `HasCutoff`,
   asymptotic equivalence $\tau_n(\varepsilon) / t_n \to 1$, window criterion, and non-cut-off
   obstruction.
2. **Peres product condition necessity**: under cut-off and $c_0 \lambda_n^k \le d_n(k)$ with
   $c_0 > 0$, both $t_n (1 - \lambda_n) \to \infty$ and $\tau_n(\varepsilon) (1 - \lambda_n) \to
   \infty$.
3. **Coupon collector tails and cut-off**: `uncoveredEvent`, union and exponential upper bounds,
   second-moment/Chebyshev lower bound, convergence to $1$, and cut-off at $n \log n$.
4. **Optimal strong stationary and coupling times**: finite-state separation formula and existence
   of sharp strong stationary times and optimal coupling times for antitone profiles.
5. **Nontrivial witnesses**: step-profile cut-off, exponential-decay non-cut-off, and $n = 2$
   coupon-collector witnesses.

## Main declarations

`profileMixingTime`, `stdMixingTime`, `HasCutoff`, `HasCutoff.tendsto_profileMixingTime_div`,
`HasCutoff.tendsto_stdMixingTime_div`, `hasCutoff_of_window`, `not_exists_hasCutoff_of_antitone`,
`HasCutoff.tendsto_mul_one_sub_atTop`, `HasCutoff.tendsto_profileMixingTime_mul_one_sub_atTop`,
`uncoveredEvent`, `card_uncovered_div_le`, `card_uncovered_div_le_exp`,
`uniformOn_real_uncoveredEvent_le_exp`, `card_surjective_div_mul_le_one`,
`card_surjective_div_le_inv`, `one_sub_inv_le_uniformOn_real_uncoveredEvent`,
`tendsto_uniformOn_real_uncoveredEvent_one`, `hasCutoff_uncoveredEvent`,
`separationDiscrepancy_isProbDist_eq_sup'`, `exists_sharpStrongStationaryTime_of_antitone`,
`exists_optimalCouplingTime_of_antitone`, `hasCutoff_stepProfile`,
`not_exists_hasCutoff_expDecay`, `uniformOn_real_uncoveredEvent_two_two` (in `ProbabilityTheory`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### Mixing Times and the Aldous–Diaconis Cut-off Phenomenon -/

section MixingTimeAndCutoff

/-- The **profile $\varepsilon$-mixing time** $\inf \{k \in \mathbb{N} \mid d(k) \le \varepsilon\}$
for a discrepancy profile $d : \mathbb{N} \to \mathbb{R}$ (defaulting to $0$ via `Nat.sInf`). -/
noncomputable def profileMixingTime (d : ℕ → ℝ) (ε : ℝ) : ℕ := sInf {k : ℕ | d k ≤ ε}

/-- Unfolding formula for `ProbabilityTheory.profileMixingTime`. -/
theorem profileMixingTime_def (d : ℕ → ℝ) (ε : ℝ) :
    profileMixingTime d ε = sInf {k : ℕ | d k ≤ ε} := rfl

/-- If $d(k) \le \varepsilon$, then $\tau(\varepsilon) \le k$. -/
theorem profileMixingTime_le_of_le {d : ℕ → ℝ} {ε : ℝ} {k : ℕ} (hk : d k ≤ ε) :
    profileMixingTime d ε ≤ k := Nat.sInf_le hk

/-- If $\{k \mid d(k) \le \varepsilon\}$ is nonempty, then $d(\tau(\varepsilon)) \le \varepsilon$.
-/
theorem apply_profileMixingTime_le {d : ℕ → ℝ} {ε : ℝ} (h : ∃ k, d k ≤ ε) :
    d (profileMixingTime d ε) ≤ ε := Nat.sInf_mem (show {k : ℕ | d k ≤ ε}.Nonempty from h)

/-- Every step strictly before the mixing time satisfies $\varepsilon < d(k)$. -/
theorem lt_of_lt_profileMixingTime {d : ℕ → ℝ} {ε : ℝ} {k : ℕ} (hk : k < profileMixingTime d ε) :
    ε < d k := by
  by_contra hle; exact (not_le_of_gt hk) (profileMixingTime_le_of_le (le_of_not_gt hle))

/-- For antitone $d$ attaining $\varepsilon$, $\varepsilon < d(k) \implies k < \tau(\varepsilon)$.
-/
theorem lt_profileMixingTime_of_lt {d : ℕ → ℝ} {ε : ℝ} {k : ℕ} (hd : Antitone d)
    (h : ∃ m, d m ≤ ε) (hk : ε < d k) : k < profileMixingTime d ε := by
  by_contra hle
  exact (not_le_of_gt hk) ((hd (le_of_not_gt hle)).trans (apply_profileMixingTime_le h))

/-- For antitone $d$ attaining $\varepsilon$,
$\tau(\varepsilon) \le k \iff d(k) \le \varepsilon$. -/
theorem profileMixingTime_le_iff {d : ℕ → ℝ} {ε : ℝ} {k : ℕ} (hd : Antitone d)
    (h : ∃ m, d m ≤ ε) : profileMixingTime d ε ≤ k ↔ d k ≤ ε :=
  ⟨fun hle ↦ (hd hle).trans (apply_profileMixingTime_le h), profileMixingTime_le_of_le⟩

/-- The mixing time is antitone in $\varepsilon$ whenever the smaller threshold is attained. -/
theorem profileMixingTime_antitone_eps {d : ℕ → ℝ} {ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂)
    (h1 : ∃ k, d k ≤ ε₁) : profileMixingTime d ε₂ ≤ profileMixingTime d ε₁ :=
  profileMixingTime_le_of_le ((apply_profileMixingTime_le h1).trans h12)

/-- The **standard mixing time** at threshold $(2 e)^{-1}$. -/
noncomputable def stdMixingTime (d : ℕ → ℝ) : ℕ := profileMixingTime d (1 / (2 * Real.exp 1))

/-- Unfolding formula for `ProbabilityTheory.stdMixingTime`. -/
theorem stdMixingTime_def (d : ℕ → ℝ) :
    stdMixingTime d = profileMixingTime d (1 / (2 * Real.exp 1)) := rfl

/-- **Aldous–Diaconis cut-off phenomenon**: $d_n : \mathbb{N} \to \mathbb{R}$ exhibits cut-off at
scale $t_n \to \infty$ if $d_n(\lfloor (1 + \varepsilon) t_n \rfloor) \to 0$ and
$d_n(\lfloor (1 - \varepsilon) t_n \rfloor) \to 1$ for every $\varepsilon \in (0, 1)$. -/
def HasCutoff (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : Prop :=
  Tendsto t atTop atTop ∧
    (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0)) ∧
    (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1))

/-- Unfolding formula for `ProbabilityTheory.HasCutoff`. -/
theorem hasCutoff_def (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ) :
    HasCutoff d t =
      (Tendsto t atTop atTop ∧
        (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0)) ∧
        (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1))) := rfl

/-- Defining characterization of `ProbabilityTheory.HasCutoff`. -/
@[simp, grind =]
theorem hasCutoff_iff {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} :
    HasCutoff d t ↔
      Tendsto t atTop atTop ∧
        (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0)) ∧
        (∀ ε, 0 < ε → ε < 1 → Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1)) := Iff.rfl

/-- Under `HasCutoff d t`, the cut-off scale diverges: $t_n \to \infty$. -/
theorem HasCutoff.tendsto_atTop {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} (h : HasCutoff d t) :
    Tendsto t atTop atTop := h.1

/-- Under `HasCutoff d t`, $d_n(\lfloor (1 + \varepsilon) t_n \rfloor) \to 0$ for
$\varepsilon \in (0, 1)$. -/
theorem HasCutoff.tendsto_upper {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} (h : HasCutoff d t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ d n ⌊(1 + ε) * t n⌋₊) atTop (𝓝 0) := h.2.1 ε hε0 hε1

/-- Under `HasCutoff d t`, $d_n(\lfloor (1 - \varepsilon) t_n \rfloor) \to 1$ for
$\varepsilon \in (0, 1)$. -/
theorem HasCutoff.tendsto_lower {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ} (h : HasCutoff d t)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ d n ⌊(1 - ε) * t n⌋₊) atTop (𝓝 1) := h.2.2 ε hε0 hε1

/-- **Asymptotic equivalence of mixing times under cut-off**: if `HasCutoff d t` holds and each
$d_n$ is antitone, then $\tau_n(\varepsilon) / t_n \to 1$ for every $\varepsilon \in (0, 1)$. -/
theorem HasCutoff.tendsto_profileMixingTime_div {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hc : HasCutoff d t) (hd : ∀ n, Antitone (d n)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (profileMixingTime (d n) ε : ℝ) / t n) atTop (𝓝 1) := by
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη0 : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_lt : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hc.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
    (((hc.tendsto_upper hη0 hη1).eventually (Iio_mem_nhds hε0)).and
      ((hc.tendsto_lower hη0 hη1).eventually (Ioi_mem_nhds hε1))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨htn, hdn_up, hdn_lo⟩ := hN n hn
  have hupper : (profileMixingTime (d n) ε : ℝ) / t n ≤ 1 + η := (div_le_iff₀ htn).mpr
    ((Nat.cast_le.mpr (profileMixingTime_le_of_le hdn_up.le)).trans (Nat.floor_le (by positivity)))
  have hlt := lt_profileMixingTime_of_lt (hd n) ⟨⌊(1 + η) * t n⌋₊, hdn_up.le⟩ hdn_lo
  have hlower : 1 - η < (profileMixingTime (d n) ε : ℝ) / t n := (lt_div_iff₀ htn).mpr
    ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hlt))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Under cut-off of antitone profiles, $\tau_{\mathrm{std}}(d_n) / t_n \to 1$. -/
theorem HasCutoff.tendsto_stdMixingTime_div {d : ℕ → ℕ → ℝ} {t : ℕ → ℝ}
    (hc : HasCutoff d t) (hd : ∀ n, Antitone (d n)) :
    Tendsto (fun n ↦ (stdMixingTime (d n) : ℝ) / t n) atTop (𝓝 1) := by
  have hexp_gt : (1 : ℝ) < Real.exp 1 := by simp
  simpa only [stdMixingTime_def] using hc.tendsto_profileMixingTime_div hd (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith))

/-- **Window-based cut-off criterion**: if $t_n \to \infty$, $w_n / t_n \to 0$, each $d_n$ is
antitone in $[0, 1]$, and at window offsets $\lfloor t_n \pm c w_n \rfloor$ the discrepancies are
asymptotically bounded by $f_{\mathrm{hi}}(c) \to 0$ and $f_{\mathrm{lo}}(c) \to 1$, then
`HasCutoff d t` holds. -/
theorem hasCutoff_of_window {d : ℕ → ℕ → ℝ} {t w : ℕ → ℝ} {f_hi f_lo : ℝ → ℝ}
    (ht : Tendsto t atTop atTop) (hwt : Tendsto (fun n ↦ w n / t n) atTop (𝓝 0))
    (hd : ∀ n, Antitone (d n)) (hd_bounds : ∀ n k, 0 ≤ d n k ∧ d n k ≤ 1)
    (hhi : ∀ c > 0, ∀ᶠ n in atTop, d n ⌊t n + c * w n⌋₊ ≤ f_hi c)
    (hf_hi : Tendsto f_hi atTop (𝓝 0))
    (hlo : ∀ c > 0, ∀ᶠ n in atTop, f_lo c ≤ d n ⌊t n - c * w n⌋₊)
    (hf_lo : Tendsto f_lo atTop (𝓝 1)) : HasCutoff d t := by
  have hcmul : ∀ {c ε : ℝ}, 0 < c → 0 < ε → ∀ᶠ n in atTop, c * w n < ε * t n := fun hc hε ↦ by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hwt.eventually (Iio_mem_nhds (div_pos hε hc))] with n htn hwn
    have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ htn).mp hwn) hc
    rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h1
  refine ⟨ht, fun ε hε0 _ ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_,
    fun ε hε0 _ ↦ Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  · obtain ⟨c, hc_pos, hfc⟩ :=
      ((eventually_gt_atTop 0).and (hf_hi.eventually (Iio_mem_nhds hδ))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hcmul hc_pos hε0).and (hhi c hc_pos))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hmul, hdn⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_bounds n _).1]
    exact ((hd n (Nat.floor_mono (show t n + c * w n ≤ (1 + ε) * t n by linarith))).trans
      hdn).trans_lt hfc
  · obtain ⟨c, hc_pos, hfc⟩ := ((eventually_gt_atTop 0).and
      (hf_lo.eventually (Ioi_mem_nhds (show 1 - δ < 1 by linarith)))).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hcmul hc_pos hε0).and (hlo c hc_pos))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hmul, hdn⟩ := hN n hn
    have hval : 1 - δ < d n ⌊(1 - ε) * t n⌋₊ := hfc.trans_le (hdn.trans (hd n (Nat.floor_mono
      (show (1 - ε) * t n ≤ t n - c * w n by linarith))))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [(hd_bounds n ⌊(1 - ε) * t n⌋₊).2]⟩

/-- **Non-cut-off obstruction**: if each $d_n$ is antitone and along a positive scale $s_n > 0$ we
eventually have $d_n(\lfloor c_1 s_n \rfloor) \le \beta < 1$ and
$0 < \alpha \le d_n(\lfloor c_2 s_n \rfloor)$ for some $0 < c_1 < c_2$, then $d_n$ exhibits no
cut-off at any scale $t_n$. -/
theorem not_exists_hasCutoff_of_antitone {d : ℕ → ℕ → ℝ} {s : ℕ → ℝ} {α β c₁ c₂ : ℝ}
    (hd : ∀ n, Antitone (d n)) (hα : 0 < α) (hβ : β < 1) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hs : ∀ᶠ n in atTop, 0 < s n)
    (hupper : ∀ᶠ n in atTop, d n ⌊c₁ * s n⌋₊ ≤ β)
    (hlower : ∀ᶠ n in atTop, α ≤ d n ⌊c₂ * s n⌋₊) : ¬ ∃ t, HasCutoff d t := by
  rintro ⟨t, hc⟩
  set η : ℝ := (c₂ - c₁) / (2 * (c₁ + c₂)) with hη_def
  have hsum_pos : 0 < c₁ + c₂ := by linarith
  have hη0 : 0 < η := div_pos (sub_pos.mpr hc₁₂) (by positivity)
  have hη1 : η < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hev := hs.and ((hc.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
    (hupper.and (hlower.and (((hc.tendsto_lower hη0 hη1).eventually (Ioi_mem_nhds hβ)).and
      ((hc.tendsto_upper hη0 hη1).eventually (Iio_mem_nhds hα))))))
  obtain ⟨n, hsn, htn, hd_up, hd_lo, ht_lo, ht_up⟩ := hev.exists
  have hlt1 : ⌊(1 - η) * t n⌋₊ < ⌊c₁ * s n⌋₊ := by
    by_contra hge; linarith [hd n (le_of_not_gt hge)]
  have hlt2 : ⌊c₂ * s n⌋₊ < ⌊(1 + η) * t n⌋₊ := by
    by_contra hge; linarith [hd n (le_of_not_gt hge)]
  have hreal1 : (1 - η) * t n < c₁ * s n := (Nat.lt_floor_add_one _).trans_le
    ((by exact_mod_cast Nat.succ_le_of_lt hlt1 : (⌊(1 - η) * t n⌋₊ : ℝ) + 1 ≤ _).trans
      (Nat.floor_le (by positivity)))
  have hreal2 : c₂ * s n < (1 + η) * t n := (Nat.lt_floor_add_one _).trans_le
    ((by exact_mod_cast Nat.succ_le_of_lt hlt2 : (⌊c₂ * s n⌋₊ : ℝ) + 1 ≤ _).trans
      (Nat.floor_le (by positivity)))
  have h1 := mul_lt_mul_of_pos_left hreal2 (sub_pos.mpr hη1)
  have h2 := mul_lt_mul_of_pos_left hreal1 (by linarith : 0 < 1 + η)
  have hident : (1 - η) * c₂ - (1 + η) * c₁ = (c₂ - c₁) / 2 := by
    rw [hη_def]; field_simp [hsum_pos.ne']; ring
  nlinarith

end MixingTimeAndCutoff

/-! ### Peres Product Condition Necessity -/

section PeresProductCondition

private lemma exp_neg_le_one_sub {x u : ℝ} (hx : x ≤ 1) (hu : 1 ≤ (1 - x) * (1 + u)) :
    Real.exp (-u) ≤ 1 - x := by
  have h3 : 1 ≤ Real.exp u * (1 - x) := by
    rw [mul_comm]
    exact hu.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (by linarith))
  simpa only [← Real.exp_neg] using (inv_le_iff_one_le_mul₀' (Real.exp_pos u)).mpr h3

/-- **Peres product condition at the cut-off scale**: if `HasCutoff d t` holds and
$c_0 \lambda_n^k \le d_n(k)$ with $c_0 > 0$, then $t_n (1 - \lambda_n) \to \infty$. -/
theorem HasCutoff.tendsto_mul_one_sub_atTop {d : ℕ → ℕ → ℝ} {t lam : ℕ → ℝ} {c₀ : ℝ}
    (hc : HasCutoff d t) (hc₀ : 0 < c₀) (hbound : ∀ n k, c₀ * (lam n) ^ k ≤ d n k) :
    Tendsto (fun n ↦ t n * (1 - lam n)) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hc.tendsto_atTop.eventually (eventually_ge_atTop (2 * M))).and
      ((hc.tendsto_upper (ε := 1 / 2) (by norm_num) (by norm_num)).eventually
        (Iio_mem_nhds (show 0 < c₀ * Real.exp (-3 * M) by positivity))))
  refine ⟨N, fun n hn ↦ (le_max_left B 1).trans ?_⟩
  obtain ⟨htn, hdn⟩ := hN n hn
  set k : ℕ := ⌊(1 + (1 / 2 : ℝ)) * t n⌋₊
  set x : ℝ := 1 - lam n
  by_cases hhalf : 1 / 2 ≤ x
  · nlinarith
  · push Not at hhalf
    by_cases hxpos : 0 < x
    · have hlam_ge : Real.exp (-(2 * x)) ≤ lam n := by
        simpa only [x, sub_sub_cancel] using
          exp_neg_le_one_sub (x := x) (u := 2 * x) (by linarith) (by nlinarith)
      have hpow : Real.exp ((k : ℝ) * -(2 * x)) ≤ (lam n) ^ k := by
        rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le hlam_ge k
      have hk_le : (k : ℝ) ≤ (3 / 2 : ℝ) * t n := (Nat.floor_le (by linarith)).trans_eq (by ring)
      have hlt : c₀ * Real.exp (-3 * t n * x) < c₀ * Real.exp (-3 * M) :=
        ((mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by nlinarith)).trans hpow) hc₀.le).trans
          (hbound n k)).trans_lt hdn
      linarith [Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hlt hc₀.le)]
    · push Not at hxpos
      have h1 : c₀ ≤ d n k := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1 ≤ lam n)) hc₀.le).trans
            (hbound n k)
      nlinarith [Real.exp_lt_one_iff.mpr (show -3 * M < 0 by linarith)]

/-- **Peres product condition necessity**: if antitone profiles $d_n$ exhibit cut-off and satisfy
$c_0 \lambda_n^k \le d_n(k)$ with $c_0 > 0$, then $\tau_n(\varepsilon) (1 - \lambda_n) \to \infty$
for every $\varepsilon \in (0, 1)$. -/
theorem HasCutoff.tendsto_profileMixingTime_mul_one_sub_atTop {d : ℕ → ℕ → ℝ} {t lam : ℕ → ℝ}
    {c₀ ε : ℝ} (hc : HasCutoff d t) (hd : ∀ n, Antitone (d n)) (hc₀ : 0 < c₀)
    (hbound : ∀ n k, c₀ * (lam n) ^ k ≤ d n k) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n ↦ (profileMixingTime (d n) ε : ℝ) * (1 - lam n)) atTop atTop := by
  refine (Tendsto.pos_mul_atTop zero_lt_one (hc.tendsto_profileMixingTime_div hd hε0 hε1)
    (hc.tendsto_mul_one_sub_atTop hc₀ hbound)).congr' ?_
  filter_upwards [hc.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n htn
  field_simp [htn.ne']

end PeresProductCondition

/-! ### Coupon Collector Tail Upper and Lower Bounds -/

section CouponCollectorTails

/-- The **uncovered-coupon event** after $k$ draws from $\mathrm{Fin}\,n$: non-surjective maps
$\omega : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$. -/
def uncoveredEvent (n k : ℕ) : Set (Fin k → Fin n) := {ω | ¬ Function.Surjective ω}

/-- Unfolding formula for `ProbabilityTheory.uncoveredEvent`. -/
theorem uncoveredEvent_def (n k : ℕ) :
    uncoveredEvent n k = {ω : Fin k → Fin n | ¬ Function.Surjective ω} := rfl

/-- Membership characterization for `ProbabilityTheory.uncoveredEvent`. -/
@[simp, grind =]
theorem mem_uncoveredEvent_iff {n k : ℕ} {ω : Fin k → Fin n} :
    ω ∈ uncoveredEvent n k ↔ ¬ Function.Surjective ω := Iff.rfl

/-- Exact counting formula for the uniform probability of `uncoveredEvent n k`. -/
theorem uniformOn_real_uncoveredEvent (n k : ℕ) :
    (uniformOn (Set.univ : Set (Fin k → Fin n))).real (uncoveredEvent n k) =
      ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) /
        ((n : ℝ) ^ k) := by
  classical
  rw [measureReal_def, uniformOn_univ, Measure.count_apply_finite _ (Set.toFinite _),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow]
  congr 3; ext ω; simp

private lemma card_miss_single (n k : ℕ) (j : Fin n) :
    (Finset.univ.filter (fun ω : Fin k → Fin n ↦ ∀ t : Fin k, ω t ≠ j)).card = (n - 1) ^ k := by
  have h : Finset.univ.filter (fun ω : Fin k → Fin n ↦ ∀ t : Fin k, ω t ≠ j) =
      Fintype.piFinset (fun _ : Fin k ↦ Finset.univ.erase j) := by ext ω; simp
  rw [h, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]

private lemma card_miss_pair (n k : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter (fun ω : Fin k → Fin n ↦
        (∀ t : Fin k, ω t ≠ i) ∧ (∀ t : Fin k, ω t ≠ j))).card = (n - 2) ^ k := by
  have h : Finset.univ.filter (fun ω : Fin k → Fin n ↦
        (∀ t : Fin k, ω t ≠ i) ∧ (∀ t : Fin k, ω t ≠ j)) =
      Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ.erase i).erase j) := by
    ext ω; simp [and_comm, forall_and]
  rw [h, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- **Coupon-collector union bound**: for $n \ge 1$ and $k \in \mathbb{N}$, the fraction of
non-surjective maps $\mathrm{Fin}\,k \to \mathrm{Fin}\,n$ is at most $n (1 - 1 / n)^k$. -/
theorem card_uncovered_div_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) /
        ((n : ℝ) ^ k) ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k := by
  classical
  let A : Fin n → Finset (Fin k → Fin n) :=
    fun j ↦ Finset.univ.filter (fun ω : Fin k → Fin n ↦ ∀ t : Fin k, ω t ≠ j)
  have hsub : Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω) ⊆
      Finset.univ.biUnion A := fun ω hω ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Surjective, not_forall,
      not_exists] at hω
    obtain ⟨j, hj⟩ := hω; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [A, hj]⟩
  have hcard : (Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card ≤
      n * (n - 1) ^ k :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (by
      simp [A, card_miss_single n k]))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : ((Finset.univ.filter (fun ω : Fin k → Fin n ↦
      ¬ Function.Surjective ω)).card : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) ^ k := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one] using
      (Nat.cast_le (α := ℝ).mpr hcard)
  exact (div_le_div_of_nonneg_right hcast (by positivity)).trans_eq
    (by rw [mul_div_assoc, ← div_pow]; congr 2; field_simp [hn_pos.ne'])

/-- **Coupon-collector exponential tail bound (counting form)**: if $n \ge 1$ and
$k \ge n \log n + c n$, then the fraction of non-surjective maps is at most $e^{-c}$. -/
theorem card_uncovered_div_le_exp {n k : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (hk : (n : ℝ) * Real.log n + c * (n : ℝ) ≤ (k : ℝ)) :
    ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) /
        ((n : ℝ) ^ k) ≤ Real.exp (-c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1sub : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hn))
  have hpow : (1 - 1 / (n : ℝ)) ^ k ≤ Real.exp (-(k : ℝ) / (n : ℝ)) := by
    have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-1 / (n : ℝ)) := by
      simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (n : ℝ)))
    exact (pow_le_pow_left₀ h1sub h1 k).trans_eq (by rw [← Real.exp_natCast_mul]; congr 1; ring)
  calc
    ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) /
        ((n : ℝ) ^ k) ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k := card_uncovered_div_le hn k
    _ ≤ Real.exp (Real.log n) * Real.exp (-(k : ℝ) / (n : ℝ)) := by
      rw [Real.exp_log hn_pos]; exact mul_le_mul_of_nonneg_left hpow hn_pos.le
    _ = Real.exp (Real.log n - (k : ℝ) / (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-c) := Real.exp_le_exp.mpr
      (by linarith [(le_div_iff₀ hn_pos).mpr (by linarith : (Real.log n + c) * (n : ℝ) ≤ (k : ℝ))])

/-- **Coupon-collector exponential tail bound (uniform probability form)**: if $n \ge 1$ and
$k \ge n \log n + c n$, then $\mathbb{P}(\mathrm{uncoveredEvent}(n, k)) \le e^{-c}$. -/
theorem uniformOn_real_uncoveredEvent_le_exp {n k : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (hk : (n : ℝ) * Real.log n + c * (n : ℝ) ≤ (k : ℝ)) :
    (uniformOn (Set.univ : Set (Fin k → Fin n))).real (uncoveredEvent n k) ≤ Real.exp (-c) :=
  (uniformOn_real_uncoveredEvent n k).trans_le (card_uncovered_div_le_exp hn hk)

private def missCount (n k : ℕ) (ω : Fin k → Fin n) : ℝ :=
  ∑ j : Fin n, if ∀ t : Fin k, ω t ≠ j then (1 : ℝ) else 0

private lemma sum_missCount {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ ω : Fin k → Fin n, missCount n k ω) = (n : ℝ) * ((n : ℝ) - 1) ^ k := by
  unfold missCount; rw [Finset.sum_comm]
  simp [Finset.sum_boole, card_miss_single n k, Nat.cast_sub hn]

private lemma sum_missCount_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ ω : Fin k → Fin n, missCount n k ω ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) ^ k + (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ k := by
  have hexp : ∀ ω : Fin k → Fin n, missCount n k ω ^ 2 = ∑ i : Fin n, ∑ j : Fin n,
      if (∀ t : Fin k, ω t ≠ i) ∧ (∀ t : Fin k, ω t ≠ j) then (1 : ℝ) else 0 := fun ω ↦ by
    unfold missCount; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (∑ ω : Fin k → Fin n, ∑ j : Fin n,
        if (∀ t : Fin k, ω t ≠ i) ∧ (∀ t : Fin k, ω t ≠ j) then (1 : ℝ) else 0) =
      ((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ k := fun i ↦ by
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [Finset.sum_boole, card_miss_single n k i, Nat.cast_sub hn]
    · rcases eq_or_lt_of_le hn with rfl | hn2
      · have he : (Finset.univ : Finset (Fin 1)).erase i = ∅ := by
          ext j; simp [Subsingleton.elim j i]
        rw [he]; simp
      · have hn2' : 2 ≤ n := hn2
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)).erase i,
            (∑ ω : Fin k → Fin n,
              if (∀ t : Fin k, ω t ≠ i) ∧ (∀ t : Fin k, ω t ≠ j) then (1 : ℝ) else 0) =
            ((n : ℝ) - 2) ^ k := fun j hj ↦ by
          rw [Finset.sum_boole, card_miss_pair n k (Finset.ne_of_mem_erase hj).symm,
            Nat.cast_pow, Nat.cast_sub hn2', Nat.cast_ofNat]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  simp_rw [hinner]; simp; ring

/-- **Second-moment / Chebyshev coupon-collector bound (division-free form)**: for $n \ge 1$,
$k \in \mathbb{N}$, and $\mu = n (1 - 1 / n)^k$, the surjective fraction times $\mu$ is at most
$1$. -/
theorem card_surjective_div_mul_le_one {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (((Finset.univ.filter (fun ω : Fin k → Fin n ↦ Function.Surjective ω)).card : ℝ) /
        ((n : ℝ) ^ k)) * ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ k) ≤ 1 := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  set μ : ℝ := (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k
  have hμ_nonneg : 0 ≤ μ := mul_nonneg hn_pos.le
    (pow_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hn))) k)
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · rw [← hμ0, mul_zero]; exact zero_le_one
  have h1sub : (1 - 1 / (n : ℝ)) ^ k = ((n : ℝ) - 1) ^ k / (n : ℝ) ^ k := by
    rw [← div_pow]; congr 1; field_simp [hn_pos.ne']
  have hZ1 : (∑ ω : Fin k → Fin n, missCount n k ω) = (n : ℝ) ^ k * μ := by
    rw [sum_missCount hn k]; dsimp [μ]; rw [h1sub]; field_simp [hnk_pos.ne']
  have hcov : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ k ≤ (n : ℝ) ^ k * μ ^ 2 := by
    have hμ_sq : (n : ℝ) ^ k * μ ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ (2 * k) / (n : ℝ) ^ k := by
      dsimp [μ]; rw [h1sub, mul_pow, div_pow, ← pow_mul, mul_comm k 2]; field_simp [hnk_pos.ne']
    rw [hμ_sq, le_div_iff₀ hnk_pos]
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hpow : (n : ℝ) ^ k * ((n : ℝ) - 2) ^ k ≤ ((n : ℝ) - 1) ^ (2 * k) := by
        rw [← mul_pow, pow_mul]; exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) k
      exact (by ring : _ = ((n : ℝ) * ((n : ℝ) - 1)) * ((n : ℝ) ^ k * ((n : ℝ) - 2) ^ k)).trans_le
        (mul_le_mul (by nlinarith) hpow (by positivity) (by positivity))
  have hvar : ∑ ω : Fin k → Fin n, (missCount n k ω - μ) ^ 2 ≤ (n : ℝ) ^ k * μ := by
    have hexp : ∑ ω : Fin k → Fin n, (missCount n k ω - μ) ^ 2 =
        (∑ ω, missCount n k ω ^ 2) - 2 * μ * (∑ ω, missCount n k ω) + (n : ℝ) ^ k * μ ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        show ∀ ω, 2 * missCount n k ω * μ = 2 * μ * missCount n k ω from fun _ ↦ by ring,
        ← Finset.mul_sum]
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]
    rw [hexp, sum_missCount_sq hn k, hZ1]; linarith [sum_missCount hn k]
  have hcheb : ((Finset.univ.filter (fun ω : Fin k → Fin n ↦
      Function.Surjective ω)).card : ℝ) * μ ^ 2 ≤
      ∑ ω : Fin k → Fin n, (missCount n k ω - μ) ^ 2 := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter
      (fun ω : Fin k → Fin n ↦ Function.Surjective ω)) (f := fun ω ↦ (missCount n k ω - μ) ^ 2)
      (fun _ ↦ sq_nonneg _)
    have hzero : ∀ ω ∈ Finset.univ.filter (fun ω : Fin k → Fin n ↦ Function.Surjective ω),
        (missCount n k ω - μ) ^ 2 = μ ^ 2 := fun ω hω ↦ by
      have hZ0 : missCount n k ω = 0 := Finset.sum_eq_zero fun j _ ↦ by
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hω).2 j
        exact ite_eq_right fun hall ↦ absurd ht (hall t)
      rw [hZ0, zero_sub, neg_sq]
    rwa [Finset.sum_congr rfl hzero, Finset.sum_const, nsmul_eq_mul] at hsub
  have hle := hcheb.trans hvar
  rw [div_mul_eq_mul_div, div_le_one hnk_pos]; nlinarith

/-- **Second-moment / Chebyshev coupon-collector bound**: for $n \ge 2$ and $k \in \mathbb{N}$,
the fraction of surjective maps $\mathrm{Fin}\,k \to \mathrm{Fin}\,n$ is at most
$(n (1 - 1 / n)^k)^{-1}$. -/
theorem card_surjective_div_le_inv {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ Function.Surjective ω)).card : ℝ) /
        ((n : ℝ) ^ k) ≤ 1 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1sub_pos : 0 < 1 - 1 / (n : ℝ) :=
    sub_pos.mpr ((div_lt_one hn_pos).mpr (by exact_mod_cast hn))
  rw [le_div_iff₀ (mul_pos hn_pos (pow_pos h1sub_pos k))]
  exact card_surjective_div_mul_le_one (by omega) k

/-- **Coupon-collector uncovered lower bound**: for $n \ge 2$ and $k \in \mathbb{N}$,
$1 - (n (1 - 1 / n)^k)^{-1} \le \mathbb{P}(\mathrm{uncoveredEvent}(n, k))$. -/
theorem one_sub_inv_le_uniformOn_real_uncoveredEvent {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    1 - 1 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ k) ≤
      (uniformOn (Set.univ : Set (Fin k → Fin n))).real (uncoveredEvent n k) := by
  classical
  rw [uniformOn_real_uncoveredEvent]
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by positivity) k
  have hsum : (Finset.univ.filter (fun ω : Fin k → Fin n ↦ Function.Surjective ω)).card +
      (Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card = n ^ k := by
    simpa [Fintype.card_pi, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k → Fin n)))
        (p := Function.Surjective)
  have hcast : ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ Function.Surjective ω)).card : ℝ) +
      ((Finset.univ.filter (fun ω : Fin k → Fin n ↦ ¬ Function.Surjective ω)).card : ℝ) =
      (n : ℝ) ^ k := by exact_mod_cast hsum
  have hcomp : ((Finset.univ.filter (fun ω : Fin k → Fin n ↦
        ¬ Function.Surjective ω)).card : ℝ) / ((n : ℝ) ^ k) =
      1 - ((Finset.univ.filter (fun ω : Fin k → Fin n ↦
        Function.Surjective ω)).card : ℝ) / ((n : ℝ) ^ k) := by field_simp [hnk_pos.ne']; linarith
  rw [hcomp]; linarith [card_surjective_div_le_inv hn k]

private lemma exp_le_expected_uncovered {n k : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ c)
    (hk : (k : ℝ) ≤ (n : ℝ) * Real.log n - c * (n : ℝ)) :
    Real.exp (c - 2) ≤ (n : ℝ) * (1 - 1 / (n : ℝ)) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set x : ℝ := 1 / (n : ℝ)
  have hx1 : x ≤ 1 / 2 := (one_div_le_one_div hn_pos zero_lt_two).mpr (by exact_mod_cast hn)
  have h1sub : Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x :=
    exp_neg_le_one_sub (by linarith) (by nlinarith)
  have hpow : Real.exp ((k : ℝ) * -(x + 2 * x ^ 2)) ≤ (1 - x) ^ k := by
    rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le h1sub k
  have hk_le_log : (k : ℝ) ≤ (n : ℝ) * Real.log n := by nlinarith
  have hkx : (k : ℝ) * x ≤ Real.log n - c := by
    dsimp [x]; rw [mul_one_div, div_le_iff₀ hn_pos]; linarith
  have hkx2 : 2 * ((k : ℝ) * x ^ 2) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hk_le_log (show 0 ≤ x ^ 2 by positivity)
    have h2 : (n : ℝ) * Real.log n * x ^ 2 = Real.log n / (n : ℝ) := by
      dsimp [x]; field_simp [hn_pos.ne']
    linarith [(div_le_one hn_pos).mpr ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))]
  calc
    Real.exp (c - 2) ≤ Real.exp (Real.log n + (k : ℝ) * -(x + 2 * x ^ 2)) :=
      Real.exp_le_exp.mpr (by
        have : (k : ℝ) * -(x + 2 * x ^ 2) = -((k : ℝ) * x) - 2 * ((k : ℝ) * x ^ 2) := by ring
        linarith)
    _ = (n : ℝ) * Real.exp ((k : ℝ) * -(x + 2 * x ^ 2)) := by rw [Real.exp_add, Real.exp_log hn_pos]
    _ ≤ (n : ℝ) * (1 - x) ^ k := mul_le_mul_of_nonneg_left hpow hn_pos.le

/-- **Coupon-collector asymptotic lower tail**: if $c_n \to \infty$ and eventually
$k_n \le n \log n - c_n n$, then $\mathbb{P}(\mathrm{uncoveredEvent}(n, k_n)) \to 1$. -/
theorem tendsto_uniformOn_real_uncoveredEvent_one {k : ℕ → ℕ} {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop)
    (hk : ∀ᶠ n in atTop, (k n : ℝ) ≤ (n : ℝ) * Real.log n - c n * (n : ℝ)) :
    Tendsto (fun n ↦ (uniformOn (Set.univ : Set (Fin (k n) → Fin n))).real
      (uncoveredEvent n (k n))) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n ↦ c n - 2) atTop atTop := by
    simpa only [sub_eq_add_neg] using hc.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
  have hlow_lim : Tendsto (fun n ↦ 1 - Real.exp (-(c n - 2))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using
      tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsub)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hc.eventually (eventually_ge_atTop 0), hk] with
      n hn hc0 hkn
    have hinv : 1 / ((n : ℝ) * (1 - 1 / (n : ℝ)) ^ k n) ≤ Real.exp (-(c n - 2)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (exp_le_expected_uncovered hn hc0 hkn)
    linarith [one_sub_inv_le_uniformOn_real_uncoveredEvent hn (k n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin (k n) → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩; simp

/-- **Coupon-collector cut-off theorem**: $d_n(k) = \mathbb{P}(\mathrm{uncoveredEvent}(n, k))$
exhibits Aldous–Diaconis cut-off at $t_n = n \log n$. -/
theorem hasCutoff_uncoveredEvent :
    HasCutoff
      (fun n k ↦ (uniformOn (Set.univ : Set (Fin k → Fin n))).real (uncoveredEvent n k))
      (fun n ↦ (n : ℝ) * Real.log n) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog, fun ε hε0 _ ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · have hc : Tendsto (fun n : ℕ ↦ ε * Real.log (n : ℝ) - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (hlog.const_mul_atTop hε0).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hc)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact uniformOn_real_uncoveredEvent_le_exp hn
      (by linarith [Nat.lt_floor_add_one ((1 + ε) * ((n : ℝ) * Real.log n))])
  · refine tendsto_uniformOn_real_uncoveredEvent_one (hlog.const_mul_atTop hε0) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    exact (Nat.floor_le (by positivity)).trans_eq (by ring)

end CouponCollectorTails

/-! ### Optimal Strong Stationary Times and Optimal Coupling Times -/

section OptimalRandomTimes

/-- On a linearly ordered time index, a sharp inclusive strong stationary time attains
$\mathfrak{s}(P.\mathrm{map}(X_t), \nu) = P_{\mathbb{R}}(t < \tau)$. -/
theorem separationDiscrepancy_eq_prob_gt_of_isSharpStrongStationaryTime
    {Ω T E : Type*} [MeasurableSpace Ω] [LinearOrder T] [MeasurableSpace E]
    {P : Measure Ω} {X : T → Ω → E} {ν : Measure E} {τ : Ω → WithTop T}
    (hτ : IsSharpStrongStationaryTime P X ν τ) (t : T) :
    separationDiscrepancy (P.map (X t)) ν = P.real {ω | (t : WithTop T) < τ ω} := by
  convert hτ.2 t using 2; ext ω; simp

/-- **Finite-state separation formula**: for a probability distribution $p$ and strictly positive
target $\pi$ on a finite nonempty measurable space $S$ with measurable singletons,
$\mathfrak{s}(p, \pi) = \max_{x \in S} (1 - p(x) / \pi(x))$. -/
theorem separationDiscrepancy_isProbDist_eq_sup' {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {p π : S → ℝ}
    (hp : IsProbDist p) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    separationDiscrepancy hp.toPMF.toMeasure hπ.toPMF.toMeasure =
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ 1 - p x / π x) := by
  set s : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ 1 - p x / π x)
  have hs_le1 : s ≤ 1 := Finset.sup'_le _ _ fun x _ ↦ by
    linarith [div_nonneg (hp.nonneg x) (hπ_pos x).le]
  refine le_antisymm ?_ ?_
  · refine separationDiscrepancy_le_of_le_smul hp.toPMF.toMeasure hπ.toPMF.toMeasure hs_le1 ?_
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    rw [smul_apply, smul_eq_mul, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, hp.toPMF_apply, hπ.toPMF_apply,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hs_le1)]
      apply ENNReal.ofReal_le_ofReal
      have hmul := mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun y ↦ 1 - p y / π y) (Finset.mem_univ x)) (hπ_pos x).le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (hπ_pos x).ne'] at hmul; linarith
    · simp [hx]
  · refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hπx_ne : hπ.toPMF.toMeasure {x} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), hπ.toPMF_apply]
      exact (ENNReal.ofReal_pos.mpr (hπ_pos x)).ne'
    simpa [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      hp.toPMF_apply, hπ.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x),
      ENNReal.toReal_ofReal (hπ.nonneg x)] using
      one_sub_div_le_separationDiscrepancy hp.toPMF.toMeasure hπ.toPMF.toMeasure
        (measurableSet_singleton x) hπx_ne

private noncomputable def antitoneTailWeights (s : ℕ → ℝ) : WithTop ℕ → ℝ≥0∞
  | (0 : ℕ) => ENNReal.ofReal (1 - s 0)
  | ((m + 1 : ℕ) : WithTop ℕ) => ENNReal.ofReal (s m - s (m + 1))
  | ⊤ => ENNReal.ofReal (⨅ k, s k)

private lemma sum_range_antitoneTailWeights {s : ℕ → ℝ} (hs : Antitone s)
    (hs1 : ∀ k, s k ≤ 1) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), antitoneTailWeights s (m : WithTop ℕ) =
      ENNReal.ofReal (1 - s k) := by
  induction k with
  | zero => simp [antitoneTailWeights]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    change ENNReal.ofReal (1 - s k) + ENNReal.ofReal (s k - s (k + 1)) = _
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hs1 k)) (sub_nonneg.mpr (hs (Nat.le_succ k)))]
    congr 1; ring

private noncomputable def antitoneTailPMF {s : ℕ → ℝ} (hs : Antitone s)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1) : PMF (WithTop ℕ) :=
  ⟨antitoneTailWeights s, by
    have hbdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hs0 k⟩
    have hinf0 : 0 ≤ ⨅ k, s k := le_ciInf hs0
    have hinf1 : ⨅ k, s k ≤ 1 := (ciInf_le hbdd 0).trans (hs1 0)
    have hnat_t : Tendsto (fun n ↦ ∑ m ∈ Finset.range n, antitoneTailWeights s (m : WithTop ℕ))
        atTop (𝓝 (ENNReal.ofReal (1 - ⨅ k, s k))) := (tendsto_add_atTop_iff_nat 1).mp <| by
      simp_rw [sum_range_antitoneTailWeights hs hs1]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_atTop_ciInf hs hbdd))
    have htop : HasSum (fun _ : Unit ↦ antitoneTailWeights s ⊤) (ENNReal.ofReal (⨅ k, s k)) := by
      simp [antitoneTailWeights]
    have hsum : HasSum (antitoneTailWeights s ∘ (Equiv.optionEquivSumPUnit.{0} ℕ).symm)
        (ENNReal.ofReal (1 - ⨅ k, s k) + ENNReal.ofReal (⨅ k, s k)) :=
      ((ENNReal.hasSum_iff_tendsto_nat _).mpr hnat_t).sum htop
    have hadd : ENNReal.ofReal (1 - ⨅ k, s k) + ENNReal.ofReal (⨅ k, s k) = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hinf1) hinf0, sub_add_cancel, ENNReal.ofReal_one]
    rw [hadd] at hsum; exact (Equiv.optionEquivSumPUnit.{0} ℕ).symm.hasSum_iff.mp hsum⟩

private lemma antitoneTailPMF_toMeasure_Iic {s : ℕ → ℝ} (hs : Antitone s)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1) (k : ℕ) :
    (antitoneTailPMF hs hs0 hs1).toMeasure {t : WithTop ℕ | t ≤ (k : WithTop ℕ)} =
      ENNReal.ofReal (1 - s k) := by
  let Sk : Finset (WithTop ℕ) := (Finset.range (k + 1)).image WithTop.some
  have hset : ({t : WithTop ℕ | t ≤ (k : WithTop ℕ)} : Set (WithTop ℕ)) = (Sk : Set _) := by
    ext t; cases t with
    | top => simp [Sk]
    | coe m =>
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Sk]
      refine ⟨fun h ↦ ⟨m, Nat.lt_succ_of_le (WithTop.coe_le_coe.mp h), rfl⟩,
        fun ⟨a, ha, h⟩ ↦ WithTop.coe_le_coe.mpr ?_⟩
      cases WithTop.coe_injective h; exact Nat.le_of_lt_succ ha
  rw [hset, PMF.toMeasure_apply_finset, Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_injective h)]
  exact sum_range_antitoneTailWeights hs hs1 k

private lemma antitoneTailPMF_toMeasure_Ioi {s : ℕ → ℝ} (hs : Antitone s)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1) (k : ℕ) :
    (antitoneTailPMF hs hs0 hs1).toMeasure {t : WithTop ℕ | (k : WithTop ℕ) < t} =
      ENNReal.ofReal (s k) := by
  have hcompl : ({t : WithTop ℕ | (k : WithTop ℕ) < t} : Set (WithTop ℕ)) =
      (Set.Iic (k : WithTop ℕ))ᶜ := by ext t; simp
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ]
  change 1 - (antitoneTailPMF hs hs0 hs1).toMeasure {t : WithTop ℕ | t ≤ (k : WithTop ℕ)} = _
  rw [antitoneTailPMF_toMeasure_Iic hs hs0 hs1 k, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (hs1 k))]
  congr 1; ring

private lemma prod_infinitePi_tail_real {Z : Type*} [MeasurableSpace Z] {s : ℕ → ℝ}
    (hs : Antitone s) (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1)
    (ν : ℕ → Measure Z) [∀ k, IsProbabilityMeasure (ν k)] (k : ℕ) :
    ((antitoneTailPMF hs hs0 hs1).toMeasure.prod (Measure.infinitePi ν)).real
      {ω : WithTop ℕ × (ℕ → Z) | (k : WithTop ℕ) < ω.1} = s k := by
  have hset : {ω : WithTop ℕ × (ℕ → Z) | (k : WithTop ℕ) < ω.1} =
      {t : WithTop ℕ | (k : WithTop ℕ) < t} ×ˢ Set.univ := by ext ⟨t, u⟩; simp
  rw [hset, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
    antitoneTailPMF_toMeasure_Ioi hs hs0 hs1 k, ENNReal.toReal_ofReal (hs0 k)]

private lemma prod_infinitePi_piecewise_inter_le {Z S : Type*} [MeasurableSpace Z]
    [MeasurableSpace S] (μT : Measure (WithTop ℕ)) (ν : ℕ → Measure Z)
    [∀ k, IsProbabilityMeasure (ν k)] (k : ℕ) {f₁ f₂ : Z → S} (hf₁ : Measurable f₁)
    {A : Set S} (hA : MeasurableSet A) :
    (μT.prod (Measure.infinitePi ν))
        ({ω : WithTop ℕ × (ℕ → Z) | ω.1 ≤ (k : WithTop ℕ)} ∩
          (fun ω ↦ if ω.1 ≤ (k : WithTop ℕ) then f₁ (ω.2 k) else f₂ (ω.2 k)) ⁻¹' A) =
      μT {t : WithTop ℕ | t ≤ (k : WithTop ℕ)} * ((ν k).map f₁) A := by
  have hset : {ω : WithTop ℕ × (ℕ → Z) | ω.1 ≤ (k : WithTop ℕ)} ∩
      (fun ω ↦ if ω.1 ≤ (k : WithTop ℕ) then f₁ (ω.2 k) else f₂ (ω.2 k)) ⁻¹' A =
      {t : WithTop ℕ | t ≤ (k : WithTop ℕ)} ×ˢ ((f₁ ∘ Function.eval k) ⁻¹' A) := by
    ext ⟨t, u⟩; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Function.comp_apply, Function.eval]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by simpa [ht] using h⟩, fun ⟨ht, h⟩ ↦ ⟨ht, by simpa [ht] using h⟩⟩
  rw [hset, Measure.prod_prod, ← Measure.map_apply (hf₁.comp (measurable_pi_apply k)) hA,
    ← Measure.map_map hf₁ (measurable_pi_apply k), Measure.infinitePi_map_eval ν k]

private lemma prod_infinitePi_piecewise_map_isProbDist {Z S : Type*} [MeasurableSpace Z]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {s : ℕ → ℝ} (hs : Antitone s)
    (hs0 : ∀ k, 0 ≤ s k) (hs1 : ∀ k, s k ≤ 1) (ν : ℕ → Measure Z)
    [∀ k, IsProbabilityMeasure (ν k)] (k : ℕ) {f₁ f₂ : Z → S} (hf₁ : Measurable f₁)
    (hf₂ : Measurable f₂) {p q r : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hr : IsProbDist r) (hm₁ : (ν k).map f₁ = hq.toPMF.toMeasure)
    (hm₂ : (ν k).map f₂ = hr.toPMF.toMeasure)
    (hmix : ∀ x, p x = (1 - s k) * q x + s k * r x) :
    ((antitoneTailPMF hs hs0 hs1).toMeasure.prod (Measure.infinitePi ν)).map
      (fun ω : WithTop ℕ × (ℕ → Z) ↦
        if ω.1 ≤ (k : WithTop ℕ) then f₁ (ω.2 k) else f₂ (ω.2 k)) = hp.toPMF.toMeasure := by
  ext A hA
  let μT := (antitoneTailPMF hs hs0 hs1).toMeasure
  let Zk : WithTop ℕ × (ℕ → Z) → S :=
    fun ω ↦ if ω.1 ≤ (k : WithTop ℕ) then f₁ (ω.2 k) else f₂ (ω.2 k)
  have hT : MeasurableSet {ω : WithTop ℕ × (ℕ → Z) | ω.1 ≤ (k : WithTop ℕ)} :=
    measurableSet_le measurable_fst measurable_const
  have hZ : Measurable Zk := Measurable.ite hT
    (hf₁.comp ((measurable_pi_apply k).comp measurable_snd))
    (hf₂.comp ((measurable_pi_apply k).comp measurable_snd))
  rw [Measure.map_apply hZ hA]
  have hsplit := measure_inter_add_sdiff (Zk ⁻¹' A) hT (μ := μT.prod (Measure.infinitePi ν))
  rw [Set.inter_comm (Zk ⁻¹' A), Set.sdiff_eq, Set.inter_comm (Zk ⁻¹' A)] at hsplit
  have hset2 : {ω : WithTop ℕ × (ℕ → Z) | ω.1 ≤ (k : WithTop ℕ)}ᶜ ∩ Zk ⁻¹' A =
      {t : WithTop ℕ | (k : WithTop ℕ) < t} ×ˢ ((f₂ ∘ Function.eval k) ⁻¹' A) := by
    ext ⟨t, u⟩; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.mem_prod, not_le, Function.comp_apply, Function.eval, Zk]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by simpa [not_le_of_gt ht] using h⟩,
      fun ⟨ht, h⟩ ↦ ⟨ht, by simpa [not_le_of_gt ht] using h⟩⟩
  rw [← hsplit, prod_infinitePi_piecewise_inter_le μT ν k hf₁ hA, hset2, Measure.prod_prod,
    ← Measure.map_apply (hf₂.comp (measurable_pi_apply k)) hA,
    ← Measure.map_map hf₂ (measurable_pi_apply k), Measure.infinitePi_map_eval ν k, hm₁, hm₂,
    antitoneTailPMF_toMeasure_Iic hs hs0 hs1 k, antitoneTailPMF_toMeasure_Ioi hs hs0 hs1 k,
    PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, hp.toPMF_apply, hq.toPMF_apply, hr.toPMF_apply,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr (hs1 k)), ← ENNReal.ofReal_mul (hs0 k),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr (hs1 k)) (hq.nonneg x))
        (mul_nonneg (hs0 k) (hr.nonneg x)), ← hmix x]
  · simp [hx]

/-- **Aldous–Diaconis / Diaconis–Fill optimal strong stationary time existence**: given finite-state
probability distributions $p_k$ and a strictly positive target $\pi$ with antitone separation
$s_k = \max_x (1 - p_k(x) / \pi(x))$, there exists a probability space $(\Omega, P)$, a process
$X : \mathbb{N} \to \Omega \to S$ with $P.\mathrm{map}(X_k) = p_k$, and a sharp strong stationary
time $T : \Omega \to \mathrm{WithTop}\,\mathbb{N}$ for $X$ with target law $\pi$. -/
theorem exists_sharpStrongStationaryTime_of_antitone.{u} {S : Type u} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {p : ℕ → S → ℝ}
    (hp : ∀ k, IsProbDist (p k)) {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hs : Antitone (fun k ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ 1 - p k x / π x))) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → S) (T : Ω → WithTop ℕ),
        (∀ k, P.map (X k) = (hp k).toPMF.toMeasure) ∧
        IsSharpStrongStationaryTime P X hπ.toPMF.toMeasure T := by
  classical
  let s : ℕ → ℝ := fun k ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ 1 - p k x / π x)
  have hsep : ∀ k, separationDiscrepancy (hp k).toPMF.toMeasure hπ.toPMF.toMeasure = s k :=
    fun k ↦ separationDiscrepancy_isProbDist_eq_sup' (hp k) hπ hπ_pos
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ hsep k ▸ separationDiscrepancy_nonneg _ _
  have hs1 : ∀ k, s k ≤ 1 := fun k ↦ hsep k ▸ separationDiscrepancy_le_one _ _
  let q : ℕ → S → ℝ := fun k x ↦ if s k = 0 then π x else (p k x - (1 - s k) * π x) / s k
  have hq : ∀ k, IsProbDist (q k) := fun k ↦ by
    by_cases hsk : s k = 0
    · simpa [q, hsk] using hπ
    · have hsk_pos : 0 < s k := lt_of_le_of_ne (hs0 k) (Ne.symm hsk)
      refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
      · simp only [q, hsk, ↓reduceIte]
        have hmul := mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun y ↦ 1 - p k y / π y) (Finset.mem_univ x)) (hπ_pos x).le
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (hπ_pos x).ne'] at hmul
        exact div_nonneg (by linarith) hsk_pos.le
      · simp only [q, hsk, ↓reduceIte, ← Finset.sum_div, Finset.sum_sub_distrib,
          ← Finset.mul_sum, (hp k).sum_eq_one, hπ.sum_eq_one, mul_one, sub_sub_cancel,
          div_self hsk_pos.ne']
  have hmix : ∀ k x, p k x = (1 - s k) * π x + s k * q k x := fun k x ↦ by
    by_cases hsk : s k = 0
    · have hm := (separationDiscrepancy_eq_zero_iff _ _).mp ((hsep k).trans hsk)
      have hpx : p k x = π x := by
        simpa [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
          (hp k).toPMF_apply, hπ.toPMF_apply, ENNReal.toReal_ofReal ((hp k).nonneg x),
          ENNReal.toReal_ofReal (hπ.nonneg x)] using congr_arg (fun m : Measure S ↦ m.real {x}) hm
      simp [q, hsk, hpx]
    · simp only [q, hsk, ↓reduceIte]; field_simp [hsk]; ring
  let μT := (antitoneTailPMF hs hs0 hs1).toMeasure
  let ν : ℕ → Measure (S × S) := fun k ↦ (hq k).toPMF.toMeasure.prod hπ.toPMF.toMeasure
  let P := μT.prod (Measure.infinitePi ν)
  let X : ℕ → WithTop ℕ × (ℕ → S × S) → S :=
    fun k ω ↦ if ω.1 ≤ (k : WithTop ℕ) then (ω.2 k).2 else (ω.2 k).1
  have hT_meas : ∀ k : ℕ, MeasurableSet {ω : WithTop ℕ × (ℕ → S × S) | ω.1 ≤ (k : WithTop ℕ)} :=
    fun k ↦ measurableSet_le measurable_fst measurable_const
  have hmap : ∀ k, P.map (X k) = (hp k).toPMF.toMeasure := fun k ↦
    prod_infinitePi_piecewise_map_isProbDist hs hs0 hs1 ν k measurable_snd measurable_fst (hp k) hπ
      (hq k) (by simp [ν]) (by simp [ν]) (hmix k)
  refine ⟨WithTop ℕ × (ℕ → S × S), inferInstance, P, inferInstance, X, Prod.fst, hmap,
    ⟨hT_meas, fun k ↦ Measurable.ite (hT_meas k)
      (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)),
      fun k A hA ↦ by
        have hTset : {ω : WithTop ℕ × (ℕ → S × S) | Prod.fst ω ≤ (k : WithTop ℕ)} =
            {t : WithTop ℕ | t ≤ (k : WithTop ℕ)} ×ˢ Set.univ := by ext ⟨t, u⟩; simp
        refine (prod_infinitePi_piecewise_inter_le μT ν k (f₂ := Prod.fst) measurable_snd hA).trans
          ?_
        simp [P, ν, hTset]⟩,
    fun k ↦ ?_⟩
  rw [hmap k, hsep k]; dsimp only [s]; rw [← prod_infinitePi_tail_real hs hs0 hs1 ν k]
  congr 1; ext ω; simp

private lemma isProbDist_overlap_residual {S : Type*} [Fintype S] {a b : S → ℝ}
    (ha : IsProbDist a) (hb : IsProbDist b) {d : ℝ} (hd0 : 0 ≤ d)
    (hmin : ∑ x, min (a x) (b x) = 1 - d) :
    IsProbDist (fun x ↦ if d = 0 then b x else (a x - min (a x) (b x)) / d) := by
  by_cases hd : d = 0
  · simpa [hd] using hb
  · have hpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · simp only [hd, ↓reduceIte]; exact div_nonneg (sub_nonneg.mpr (min_le_left _ _)) hpos.le
    · simp only [hd, ↓reduceIte, ← Finset.sum_div, Finset.sum_sub_distrib,
        ha.sum_eq_one, hmin, sub_sub_cancel, div_self hpos.ne']

private lemma overlap_mix_identity {a b c d : ℝ} (h0 : d = 0 → a = b)
    (h1 : d = 1 → min a b = 0) :
    a = (1 - d) * (if d = 1 then c else min a b / (1 - d)) +
      d * (if d = 0 then c else (a - min a b) / d) := by
  by_cases hd0 : d = 0
  · simp [hd0, h0 hd0]
  · by_cases hd1 : d = 1
    · simp [hd1, h1 hd1]
    · simp only [hd0, hd1, ↓reduceIte]
      have h1ne : 1 - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd1)
      field_simp [hd0, h1ne]; ring

/-- **Griffeath–Pitman optimal coupling time existence**: given finite-state probability
distributions $p_k$ and target $\pi$ with antitone total-variation profile
$d_k = \frac{1}{2} \sum_x |p_k(x) - \pi(x)|$, there exists a probability space $(\Omega, P)$,
measurable processes $X, Y : \mathbb{N} \to \Omega \to S$, and a coupling time
$T : \Omega \to \mathrm{WithTop}\,\mathbb{N}$ such that $X_k \sim p_k$, $Y_k \sim \pi$,
$T(\omega) \le k \implies X_k(\omega) = Y_k(\omega)$, and $d_k = P_{\mathbb{R}}(k < T)$. -/
theorem exists_optimalCouplingTime_of_antitone.{u} {S : Type u} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {p : ℕ → S → ℝ}
    (hp : ∀ k, IsProbDist (p k)) {π : S → ℝ} (hπ : IsProbDist π)
    (hd : Antitone (fun k ↦ (1 / 2 : ℝ) * ∑ x, |p k x - π x|)) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → S) (T : Ω → WithTop ℕ),
        (∀ k, Measurable (X k)) ∧ (∀ k, Measurable (Y k)) ∧
        (∀ k, P.map (X k) = (hp k).toPMF.toMeasure) ∧
        (∀ k, P.map (Y k) = hπ.toPMF.toMeasure) ∧
        (∀ (k : ℕ) ω, T ω ≤ (k : WithTop ℕ) → X k ω = Y k ω) ∧
        (∀ k, (1 / 2 : ℝ) * ∑ x, |p k x - π x| = P.real {ω | (k : WithTop ℕ) < T ω}) := by
  classical
  let d : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * ∑ x, |p k x - π x|
  have hmin_sum : ∀ k, ∑ x, min (p k x) (π x) = 1 - d k := fun k ↦ by
    have hpt : ∀ x, 2 * min (p k x) (π x) + |p k x - π x| = p k x + π x := fun x ↦ by
      rcases le_total (p k x) (π x) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    have hsum : 2 * (∑ x, min (p k x) (π x)) + ∑ x, |p k x - π x| = 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ ↦ hpt x,
        Finset.sum_add_distrib, (hp k).sum_eq_one, hπ.sum_eq_one]; norm_num
    dsimp [d]; linarith
  have hd0 : ∀ k, 0 ≤ d k := fun k ↦
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hd1 : ∀ k, d k ≤ 1 := fun k ↦ by
    linarith [hmin_sum k, Finset.sum_nonneg (s := Finset.univ)
      fun x _ ↦ le_min ((hp k).nonneg x) (hπ.nonneg x)]
  let ρ : ℕ → S → ℝ := fun k x ↦ if d k = 1 then π x else min (p k x) (π x) / (1 - d k)
  let r₁ : ℕ → S → ℝ := fun k x ↦ if d k = 0 then π x else (p k x - min (p k x) (π x)) / d k
  let r₂ : ℕ → S → ℝ := fun k x ↦ if d k = 0 then π x else (π x - min (p k x) (π x)) / d k
  have hρ : ∀ k, IsProbDist (ρ k) := fun k ↦ by
    by_cases hdk : d k = 1
    · simpa [ρ, hdk] using hπ
    · have hpos : 0 < 1 - d k := sub_pos.mpr (lt_of_le_of_ne (hd1 k) hdk)
      refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
      · simp only [ρ, hdk, ↓reduceIte]
        exact div_nonneg (le_min ((hp k).nonneg x) (hπ.nonneg x)) hpos.le
      · simp only [ρ, hdk, ↓reduceIte, ← Finset.sum_div, hmin_sum k, div_self hpos.ne']
  have hr₁ : ∀ k, IsProbDist (r₁ k) := fun k ↦
    isProbDist_overlap_residual (hp k) hπ (hd0 k) (hmin_sum k)
  have hr₂ : ∀ k, IsProbDist (r₂ k) := fun k ↦ by
    have hres := isProbDist_overlap_residual hπ (hp k) (hd0 k)
      (by simpa only [min_comm] using hmin_sum k)
    by_cases hdk : d k = 0
    · simpa [r₂, hdk] using hπ
    · simpa only [r₂, hdk, ↓reduceIte, min_comm] using hres
  have hmin0 : ∀ k, d k = 1 → ∀ x, min (p k x) (π x) = 0 := fun k hdk x ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      le_min ((hp k).nonneg y) (hπ.nonneg y)).mp (by linarith [hmin_sum k]) x (Finset.mem_univ x)
  have hpeq0 : ∀ k, d k = 0 → ∀ x, p k x = π x := fun k hdk x ↦
    sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
      (show ∑ y, |p k y - π y| = 0 by dsimp [d] at hdk; linarith) x (Finset.mem_univ x)))
  let ν : ℕ → Measure (S × S × S) := fun k ↦
    (hρ k).toPMF.toMeasure.prod ((hr₁ k).toPMF.toMeasure.prod (hr₂ k).toPMF.toMeasure)
  let P := (antitoneTailPMF hd hd0 hd1).toMeasure.prod (Measure.infinitePi ν)
  let X : ℕ → WithTop ℕ × (ℕ → S × S × S) → S :=
    fun k ω ↦ if ω.1 ≤ (k : WithTop ℕ) then (ω.2 k).1 else (Prod.fst ∘ Prod.snd) (ω.2 k)
  let Y : ℕ → WithTop ℕ × (ℕ → S × S × S) → S :=
    fun k ω ↦ if ω.1 ≤ (k : WithTop ℕ) then (ω.2 k).1 else (Prod.snd ∘ Prod.snd) (ω.2 k)
  have hT_meas : ∀ k : ℕ,
      MeasurableSet {ω : WithTop ℕ × (ℕ → S × S × S) | ω.1 ≤ (k : WithTop ℕ)} :=
    fun k ↦ measurableSet_le measurable_fst measurable_const
  refine ⟨WithTop ℕ × (ℕ → S × S × S), inferInstance, P, inferInstance, X, Y, Prod.fst,
    fun k ↦ Measurable.ite (hT_meas k)
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
      ((measurable_fst.comp measurable_snd).comp ((measurable_pi_apply k).comp measurable_snd)),
    fun k ↦ Measurable.ite (hT_meas k)
      (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd))
      ((measurable_snd.comp measurable_snd).comp ((measurable_pi_apply k).comp measurable_snd)),
    fun k ↦ prod_infinitePi_piecewise_map_isProbDist hd hd0 hd1 ν k measurable_fst
      (measurable_fst.comp measurable_snd) (hp k) (hρ k) (hr₁ k) (by simp [ν])
      (by rw [← Measure.map_map measurable_fst measurable_snd]; simp [ν])
      (fun x ↦ overlap_mix_identity (fun h ↦ hpeq0 k h x) (fun h ↦ hmin0 k h x)),
    fun k ↦ prod_infinitePi_piecewise_map_isProbDist hd hd0 hd1 ν k measurable_fst
      (measurable_snd.comp measurable_snd) hπ (hρ k) (hr₂ k) (by simp [ν])
      (by rw [← Measure.map_map measurable_snd measurable_snd]; simp [ν])
      (fun x ↦ by
        simpa only [min_comm (π x)] using
          overlap_mix_identity (a := π x) (b := p k x) (c := π x) (d := d k)
            (fun h ↦ (hpeq0 k h x).symm) (fun h ↦ by rw [min_comm]; exact hmin0 k h x)),
    fun k ω hle ↦ by simp [X, Y, hle],
    fun k ↦ (prod_infinitePi_tail_real hd hd0 hd1 ν k).symm⟩

end OptimalRandomTimes

/-! ### Nontrivial Cut-off, Non-Cut-off, and Coupon-Collector Witnesses -/

section Witnesses

/-- For $d_n(k) = \mathbf{1}_{k < n}$ and $\varepsilon \in [0, 1)$, the mixing time equals $n$. -/
theorem profileMixingTime_stepProfile (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    profileMixingTime (fun k ↦ if k < n then (1 : ℝ) else 0) ε = n := by
  refine le_antisymm (profileMixingTime_le_of_le (by simp [hε0])) ?_
  by_contra hlt
  have h := apply_profileMixingTime_le (d := fun k ↦ if k < n then (1 : ℝ) else 0) (ε := ε)
    ⟨n, by simp [hε0]⟩
  simp only [lt_of_not_ge hlt, ↓reduceIte] at h; linarith

/-- **Step-profile cut-off witness**: $d_n(k) = \mathbf{1}_{k < n}$ has cut-off at $t_n = n$. -/
theorem hasCutoff_stepProfile :
    HasCutoff (fun n k ↦ if k < n then (1 : ℝ) else 0) (fun n ↦ (n : ℝ)) := by
  refine ⟨tendsto_natCast_atTop_atTop, fun ε hε0 _ ↦ tendsto_const_nhds.congr' ?_,
    fun ε hε0 hε1 ↦ tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (Nat.ceil (1 / ε) + 1)] with n _
    have hge : n ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ :=
      Nat.le_floor (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    simp [not_lt.mpr hge]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlt_r : (⌊(1 - ε) * (n : ℝ)⌋₊ : ℝ) < (n : ℝ) :=
      (Nat.floor_le (by nlinarith : 0 ≤ (1 - ε) * (n : ℝ))).trans_lt (by nlinarith)
    simp [show ⌊(1 - ε) * (n : ℝ)⌋₊ < n by exact_mod_cast hlt_r]

/-- Nontrivial positive witness: there exist antitone profiles satisfying `HasCutoff`. -/
theorem exists_hasCutoff_antitone :
    ∃ (d : ℕ → ℕ → ℝ) (t : ℕ → ℝ), (∀ n, Antitone (d n)) ∧ HasCutoff d t := by
  refine ⟨fun n k ↦ if k < n then (1 : ℝ) else 0, fun n ↦ (n : ℝ), fun n a b hab ↦ ?_,
    hasCutoff_stepProfile⟩
  change (if b < n then (1 : ℝ) else 0) ≤ if a < n then (1 : ℝ) else 0
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private lemma antitone_expDecay (n : ℕ) :
    Antitone (fun k : ℕ ↦ Real.exp (-((k : ℝ) / ((n : ℝ) + 1)))) := fun a b hab ↦
  Real.exp_le_exp.mpr (by
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith [div_le_div_of_nonneg_right hab' (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)])

/-- **Exponential-decay non-cut-off witness**: $d_n(k) = \exp(-k / (n + 1))$ exhibits no cut-off
at any scale $t_n$. -/
theorem not_exists_hasCutoff_expDecay :
    ¬ ∃ t, HasCutoff (fun n k ↦ Real.exp (-((k : ℝ) / ((n : ℝ) + 1)))) t := by
  refine not_exists_hasCutoff_of_antitone (s := fun n ↦ (n : ℝ) + 1)
    (α := Real.exp (-2)) (β := Real.exp (-1)) (c₁ := 1) (c₂ := 2) antitone_expDecay
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num)) zero_lt_one one_lt_two
    (Eventually.of_forall fun n ↦ by positivity) (Eventually.of_forall fun n ↦ ?_)
    (Eventually.of_forall fun n ↦ ?_)
  · have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show ⌊(1 : ℝ) * ((n : ℝ) + 1)⌋₊ = n + 1 by
      rw [one_mul, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast],
      Nat.cast_add, Nat.cast_one, div_self hne]
  · have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show ⌊(2 : ℝ) * ((n : ℝ) + 1)⌋₊ = 2 * (n + 1) by
      rw [show (2 : ℝ) * ((n : ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast],
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ hne]

/-- Nontrivial negative witness: there exist antitone profiles exhibiting no cut-off. -/
theorem exists_not_exists_hasCutoff_antitone :
    ∃ d : ℕ → ℕ → ℝ, (∀ n, Antitone (d n)) ∧ ¬ ∃ t, HasCutoff d t :=
  ⟨fun n k ↦ Real.exp (-((k : ℝ) / ((n : ℝ) + 1))), antitone_expDecay,
    not_exists_hasCutoff_expDecay⟩

/-- **Coupon-collector $n = 2$ counting witness**: for $k \ge 1$, exactly two maps
$\mathrm{Fin}\,k \to \mathrm{Fin}\,2$ (the two constant maps) fail to be surjective. -/
theorem card_uncovered_two {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun ω : Fin k → Fin 2 ↦ ¬ Function.Surjective ω)).card = 2 := by
  let c₀ : Fin k → Fin 2 := fun _ ↦ 0
  let c₁ : Fin k → Fin 2 := fun _ ↦ 1
  have hne : c₀ ≠ c₁ := fun h ↦ by have := congr_fun h ⟨0, hk⟩; simp [c₀, c₁] at this
  have hset : Finset.univ.filter (fun ω : Fin k → Fin 2 ↦ ¬ Function.Surjective ω) =
      {c₀, c₁} := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hns ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := not_forall.mp hns; push Not at hy
      fin_cases y
      · right; ext i; have hi := hy i
        match h : ω i with | ⟨0, _⟩ => exact absurd h hi | ⟨1, _⟩ => rfl
      · left; ext i; have hi := hy i
        match h : ω i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact absurd h hi
    · rintro (rfl | rfl) hsurj
      · obtain ⟨i, hi⟩ := hsurj 1; simp [c₀] at hi
      · obtain ⟨i, hi⟩ := hsurj 0; simp [c₁] at hi
  rw [hset, Finset.card_pair hne]

/-- **Coupon-collector $n = 2$ exact tail formula**: for $k \ge 1$,
$\mathbb{P}(\mathrm{uncoveredEvent}(2, k)) = 2 / 2^k$. -/
theorem uniformOn_real_uncoveredEvent_two {k : ℕ} (hk : 1 ≤ k) :
    (uniformOn (Set.univ : Set (Fin k → Fin 2))).real (uncoveredEvent 2 k) = 2 / (2 : ℝ) ^ k := by
  rw [uniformOn_real_uncoveredEvent, card_uncovered_two hk]; norm_num

/-- **Coupon-collector $n = 2, k = 2$ witness**: $\mathbb{P}(\mathrm{uncoveredEvent}(2, 2)) = 1/2$,
demonstrating strict membership in $(0, 1)$ and sharpness of the union bound $n(1 - 1/n)^k$. -/
theorem uniformOn_real_uncoveredEvent_two_two :
    (uniformOn (Set.univ : Set (Fin 2 → Fin 2))).real (uncoveredEvent 2 2) = 1 / 2 := by
  rw [uniformOn_real_uncoveredEvent_two (by decide)]; norm_num

end Witnesses

end ProbabilityTheory
