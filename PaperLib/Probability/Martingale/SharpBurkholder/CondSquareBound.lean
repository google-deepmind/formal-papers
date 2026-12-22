module

public import PaperLib.Probability.Martingale.SharpBurkholder.Inequality
public import PaperLib.Probability.Martingale.SteinDualDoob

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Conditional Square-Function Comparison and Bourgain–Rosenthal–Schechtman $L^p$ Bounds

This module combines the sharp two-sided Burkholder square-function inequalities
(`PaperLib.Probability.Martingale.SharpBurkholder.Inequality`) with Stein's dual Doob inequality
(`PaperLib.Probability.Martingale.SteinDualDoob`) and $L^p$–$L^q$ duality to establish the
Bourgain–Rosenthal–Schechtman $(p^* - 1)^2 (p^* / 2)^{3 / 2}$ norm estimates for conditionally
square-dominated martingale difference sequences and self-adjoint conditional martingale
projections:

1. **Stein dual Doob square-function comparison ($p \ge 2$)**: if $g_k^2 \le \mathbb{E}[d_k^2 \mid
   \mathcal{G}_k]$ a.e. for some filtration $\mathcal{G}$, then
   $\|S_N(g)\|_{L^p} \le (p / 2)^{1 / 2} \|S_N(d)\|_{L^p}$.
2. **Conditional square-dominated martingale difference bounds ($p \ge 2$)**: if $d$ and $g$ are
   $\mathcal{F}$-martingale difference sequences with $g_k^2$ dominated by conditional second
   moments of $d_k$, then
   $\|\sum_{k < N} g_k\|_{L^p} \le (p - 1)^2 (p / 2)^{3 / 2} \|\sum_{k < N} d_k\|_{L^p}$, and in
   particular $\le (p - 1)^2 (p / 2)^{3 / 2} \|f\|_{L^p}$ when $d_k$ are the Doob martingale
   differences of $f \in L^p(\mu)$.
3. **Self-adjoint conditional martingale projection bound ($1 < p < \infty$)**: for any adapted
   sequence $(r_k)_{k < N}$ bounded pointwise by $1$ with $\mathbb{E}[r_k \mid \mathcal{F}_{k - 1}]
   = 0$ ($k \ge 1$) and any nested sub-filtration $\mathcal{G}_0 \le \mathcal{F}_0$,
   $\mathcal{G}_k \le \mathcal{F}_{k - 1}$ ($k \ge 1$), the self-adjoint operator
   $P f = \sum_{k < N} \mathbb{E}[f r_k \mid \mathcal{G}_k] r_k$ satisfies
   $\|P f\|_{L^p} \le (p^* - 1)^2 (p^* / 2)^{3 / 2} \|f\|_{L^p}$ across the entire reflexive range
   $1 < p < \infty$.

## Main declarations

* `MeasureTheory.memLp_of_sq_le_condExp_sq`.
* `MeasureTheory.eLpNorm_squareFunction_le_of_sq_le_condExp`.
* `MeasureTheory.eLpNorm_sum_le_brs_of_sq_le_filtration_condExp`,
  `MeasureTheory.eLpNorm_sum_le_brs_of_sq_le_condExp`,
  `MeasureTheory.eLpNorm_sum_le_brs_of_condExp_diff`.
* `MeasureTheory.eLpNorm_sum_condExp_mul_le_brs`.

## References

* Konstantinos Konstantos, Pavlos Motakis, *Orthogonal factors of operators on the Rosenthal
  X_{p,w} spaces and the Bourgain-Rosenthal-Schechtman R_ω^p space*, arXiv:2401.09583 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory

namespace MeasureTheory

section Helpers

private lemma integrable_rpow_of_memLp' {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ := by
  have h1 := hf.norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le, memLp_one_iff_integrable] at h1
  simpa only [Real.norm_eq_abs] using h1

private lemma integral_abs_rpow_eq_eLpNorm_toReal_rpow' {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ ω, |f ω| ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp.le] at h1
  have hlint : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
    have hc : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ p) ∂μ = ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hc, h1, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, hlint,
    ENNReal.toReal_rpow]

private lemma eLpNorm_le_of_integral_abs_rpow_le' {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hint : ∫ ω, |f ω| ^ p ∂μ ≤ C ^ p * ∫ ω, |g ω| ^ p ∂μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) μ := by
  rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow' hp hf,
    integral_abs_rpow_eq_eLpNorm_toReal_rpow' hp hg,
    ← Real.mul_rpow hC ENNReal.toReal_nonneg] at hint
  have htoReal := (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg
    (mul_nonneg hC ENNReal.toReal_nonneg) hp).mp hint
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal htoReal

private lemma memLp_sq_half_of_memLp {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ} {d : Ω → ℝ} (hd : MemLp d (ENNReal.ofReal p) μ) :
    MemLp (fun ω ↦ d ω ^ 2) (ENNReal.ofReal (p / 2)) μ := by
  have h := hd.norm_rpow_div (q := ENNReal.ofReal 2)
    (Or.inr (ENNReal.ofReal_pos.mpr two_pos).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal zero_le_two, ← ENNReal.ofReal_div_of_pos two_pos] at h
  exact h.ae_eq (ae_of_all _ fun ω ↦ by
    dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])

private lemma condExp_sq_le_condExp_sq {Ω : Type*} {m m0 : MeasurableSpace Ω} (hm : m ≤ m0)
    {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℝ} (hh : MemLp h 2 μ) :
    (fun ω ↦ μ[h | m] ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ h ω ^ 2 | m] := by
  set c : Ω → ℝ := μ[h | m]
  have hsq_eq : ∀ u : Ω → ℝ, (fun ω ↦ u ω ^ 2) = u * u := fun u ↦ by ext ω; simp [sq]
  have hh_int : Integrable h μ := hh.integrable one_le_two
  have hc_lp : MemLp c 2 μ := hh.condExp one_le_two
  have hh2_int : Integrable (fun ω ↦ h ω ^ 2) μ := by rw [hsq_eq]; exact hh.integrable_mul hh
  have hc2_int : Integrable (fun ω ↦ c ω ^ 2) μ := by rw [hsq_eq]; exact hc_lp.integrable_mul hc_lp
  have hch_int : Integrable (c * h) μ := hc_lp.integrable_mul hh
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ (h ω - c ω) ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
  have hpull : μ[c * h | m] =ᵐ[μ] fun ω ↦ c ω ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hch_int
      hh_int] with ω hω
    simpa only [Pi.mul_apply, c, sq] using hω
  have hself : μ[fun ω ↦ c ω ^ 2 | m] = fun ω ↦ c ω ^ 2 := by
    have hsm : StronglyMeasurable[m] (fun ω ↦ c ω ^ 2) := by
      rw [show (fun ω ↦ c ω ^ 2) = c ^ 2 by ext ω; simp]
      exact stronglyMeasurable_condExp.pow 2
    exact condExp_of_stronglyMeasurable hm hsm hc2_int
  have hexp : (fun ω ↦ (h ω - c ω) ^ 2) =
      ((fun ω ↦ h ω ^ 2) - fun ω ↦ 2 * (c * h) ω) + fun ω ↦ c ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  have hlin1 := condExp_add (hh2_int.sub (hch_int.const_mul 2)) hc2_int m
  have hlin2 := condExp_sub hh2_int (hch_int.const_mul 2) m
  have hlin3 : μ[fun ω ↦ 2 * (c * h) ω | m] =ᵐ[μ] fun ω ↦ 2 * μ[c * h | m] ω :=
    condExp_smul (2 : ℝ) (c * h) m
  filter_upwards [hnn, hlin1, hlin2, hlin3, hpull] with ω h0 ha hs hm2 hp
  rw [hexp] at h0
  simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply] at h0 ha hs
  rw [hself] at ha
  linarith

end Helpers

section SquareAndBRS

/-- If $p \ge 2$, $d \in L^p(\mu)$, $g$ is a.e. strongly measurable, and
$g^2 \le \mathbb{E}_\mu[d^2 \mid m]$ a.e., then $g \in L^p(\mu)$. -/
theorem memLp_of_sq_le_condExp_sq {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ} (hp : 2 ≤ p) {d g : Ω → ℝ} (hd : MemLp d (ENNReal.ofReal p) μ)
    (hg_meas : AEStronglyMeasurable g μ)
    (hsq : (fun ω ↦ g ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d ω ^ 2 | m]) :
    MemLp g (ENNReal.ofReal p) μ := by
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hce := (memLp_sq_half_of_memLp hd).condExp (m := m) hp_enn
  have hdom := hce.norm_rpow_div (q := ENNReal.ofReal (1 / 2))
    (Or.inr (ENNReal.ofReal_pos.mpr (by norm_num)).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num),
    show p / 2 / (1 / 2) = p by ring] at hdom
  refine hdom.mono' hg_meas (hsq.mono fun ω hω ↦ ?_)
  dsimp only at hω ⊢
  have hle : g ω ^ 2 ≤ ‖μ[fun ω' ↦ d ω' ^ 2 | m] ω‖ := hω.trans (le_abs_self _)
  calc ‖g ω‖ = (|g ω| ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [Real.norm_eq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num
    _ = (g ω ^ 2) ^ (1 / 2 : ℝ) := by rw [sq_abs]
    _ ≤ ‖μ[fun ω' ↦ d ω' ^ 2 | m] ω‖ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hle (by norm_num)

/-- **Stein dual Doob square-function comparison ($p \ge 2$)**: on a finite measure space with any
filtration $\mathcal{G}$, if $d_k \in L^p(\mu)$ and $g_k^2 \le \mathbb{E}_\mu[d_k^2 \mid
\mathcal{G}_k]$ a.e. for all $k < N$, then
$\|(\sum_{k < N} g_k^2)^{1 / 2}\|_{L^p} \le (p / 2)^{1 / 2} \|(\sum_{k < N} d_k^2)^{1 / 2}\|_{L^p}$.
-/
theorem eLpNorm_squareFunction_le_of_sq_le_condExp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {d g : ℕ → Ω → ℝ}
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hg_meas : ∀ k < N, AEStronglyMeasurable (g k) μ)
    (hg_sq : ∀ k < N, (fun ω ↦ g k ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d k ω ^ 2 | 𝒢 k]) :
    eLpNorm (fun ω ↦ (∑ k ∈ Finset.range N, g k ω ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) *
        eLpNorm (fun ω ↦ (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hr1 : 1 ≤ p / 2 := by linarith
  have hg_lp : ∀ k < N, MemLp (g k) (ENNReal.ofReal p) μ := fun k hk ↦
    memLp_of_sq_le_condExp_sq hp (hd_lp k hk) (hg_meas k hk) (hg_sq k hk)
  have hSg_lp := memLp_squareFunction_of_memLp hg_lp
  have hSd_lp := memLp_squareFunction_of_memLp hd_lp
  refine eLpNorm_le_of_integral_abs_rpow_le' hp0 (Real.rpow_nonneg (by linarith) _)
    hSg_lp hSd_lp ?_
  have hrew : ∀ (h : ℕ → Ω → ℝ) (ω : Ω),
      |((∑ k ∈ Finset.range N, h k ω ^ 2) ^ (1 / 2 : ℝ))| ^ p =
        (∑ k ∈ Finset.range N, h k ω ^ 2) ^ (p / 2) := fun h ω ↦ by
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, h k ω ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn]
    congr 1; ring
  simp_rw [hrew]
  have hSd_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (p / 2)) μ :=
    (integrable_rpow_of_memLp' hp0 hSd_lp).congr (ae_of_all _ fun ω ↦ hrew d ω)
  have hSg_int : Integrable (fun ω ↦ (∑ k ∈ Finset.range N, g k ω ^ 2) ^ (p / 2)) μ :=
    (integrable_rpow_of_memLp' hp0 hSg_lp).congr (ae_of_all _ fun ω ↦ hrew g ω)
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1
  have hce_sum_lp : MemLp (fun ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ d k ω' ^ 2 | 𝒢 k] ω)
      (ENNReal.ofReal (p / 2)) μ :=
    memLp_finsetSum (Finset.range N) fun k hk ↦
      (memLp_sq_half_of_memLp (hd_lp k (mem_range.mp hk))).condExp hp_enn
  have hce_nn : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N, 0 ≤ μ[fun ω' ↦ d k ω' ^ 2 | 𝒢 k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦
      condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hce_int : Integrable
      (fun ω ↦ (∑ k ∈ Finset.range N, μ[fun ω' ↦ d k ω' ^ 2 | 𝒢 k] ω) ^ (p / 2)) μ :=
    (integrable_rpow_of_memLp' (by linarith) hce_sum_lp).congr
      (hce_nn.mono fun ω hω ↦ by
        dsimp only; rw [abs_of_nonneg (Finset.sum_nonneg hω)])
  have hall_sq : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range N,
      g k ω ^ 2 ≤ μ[fun ω' ↦ d k ω' ^ 2 | 𝒢 k] ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hg_sq k (mem_range.mp hk)
  have hmono : ∫ ω, (∑ k ∈ Finset.range N, g k ω ^ 2) ^ (p / 2) ∂μ ≤
      ∫ ω, (∑ k ∈ Finset.range N, μ[fun ω' ↦ d k ω' ^ 2 | 𝒢 k] ω) ^ (p / 2) ∂μ :=
    integral_mono_ae hSg_int hce_int (hall_sq.mono fun ω hω ↦
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_le_sum hω) (by linarith))
  have hstein := integral_sum_condExp_rpow_le (ℱ := 𝒢) (X := fun k ω ↦ d k ω ^ 2) hr1 N
    (fun k hk ↦ (hd_lp k hk).aestronglyMeasurable.pow 2)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _) hSd_int
  rw [← Real.rpow_mul (by linarith), show 1 / 2 * p = p / 2 by ring]
  exact hmono.trans hstein

/-- **Bourgain–Rosenthal–Schechtman $(p - 1)^2 (p / 2)^{3 / 2}$ inequality ($p \ge 2$, general
aux-filtration form)**: if $d, g$ are finite $\mathcal{F}$-martingale difference sequences on a
finite measure space with $d_k \in L^p(\mu)$ and $g_k^2 \le \mathbb{E}_\mu[d_k^2 \mid
\mathcal{G}_k]$ a.e. for some filtration $\mathcal{G}$, then
$\|\sum_{k < N} g_k\|_{L^p} \le (p - 1)^2 (p / 2)^{3 / 2} \|\sum_{k < N} d_k\|_{L^p}$. -/
theorem eLpNorm_sum_le_brs_of_sq_le_filtration_condExp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {d g : ℕ → Ω → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hg_meas : ∀ k < N, StronglyMeasurable[ℱ k] (g k))
    (hg_diff : ∀ k, 0 < k → k < N → μ[g k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hg_sq : ∀ k < N, (fun ω ↦ g k ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d k ω ^ 2 | 𝒢 k]) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, g k ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ)) *
        eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ := by
  have hg_am : ∀ k < N, AEStronglyMeasurable (g k) μ := fun k hk ↦
    ((hg_meas k hk).mono (ℱ.le k)).aestronglyMeasurable
  have hg_lp : ∀ k < N, MemLp (g k) (ENNReal.ofReal p) μ := fun k hk ↦
    memLp_of_sq_le_condExp_sq hp (hd_lp k hk) (hg_am k hk) (hg_sq k hk)
  have hc1 : 0 ≤ (p - 1) * (p / 2) := by nlinarith
  have hc2 : 0 ≤ (p / 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc3 : 0 ≤ p - 1 := by linarith
  have hprod : ((p - 1) * (p / 2)) * (p / 2) ^ (1 / 2 : ℝ) * (p - 1) =
      (p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ) := by
    have hp2_pos : 0 < p / 2 := by linarith
    have hrpow : (p / 2) * (p / 2) ^ (1 / 2 : ℝ) = (p / 2) ^ (3 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp2_pos, Real.rpow_one]
    calc ((p - 1) * (p / 2)) * (p / 2) ^ (1 / 2 : ℝ) * (p - 1)
        = (p - 1) ^ 2 * ((p / 2) * (p / 2) ^ (1 / 2 : ℝ)) := by ring
      _ = (p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ) := by rw [hrpow]
  have hstep1 := eLpNorm_sum_le_burkholder_squareFunction hp hg_meas hg_lp hg_diff
  have hstep2 := eLpNorm_squareFunction_le_of_sq_le_condExp hp hd_lp hg_am hg_sq
  have hstep3 := eLpNorm_squareFunction_le_burkholder hp hd_meas hd_lp hd_diff
  calc eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, g k ω) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal ((p - 1) * (p / 2)) *
          eLpNorm (fun ω ↦ (∑ k ∈ Finset.range N, g k ω ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) μ := hstep1
    _ ≤ ENNReal.ofReal ((p - 1) * (p / 2)) *
          (ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) *
            eLpNorm (fun ω ↦ (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))
              (ENNReal.ofReal p) μ) := by gcongr
    _ ≤ ENNReal.ofReal ((p - 1) * (p / 2)) *
          (ENNReal.ofReal ((p / 2) ^ (1 / 2 : ℝ)) *
            (ENNReal.ofReal (p - 1) *
              eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ)) := by gcongr
    _ = ENNReal.ofReal ((p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ)) *
          eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc1,
          ← ENNReal.ofReal_mul (mul_nonneg hc1 hc2), hprod]

/-- **Bourgain–Rosenthal–Schechtman $(p - 1)^2 (p / 2)^{3 / 2}$ inequality ($p \ge 2$)**: if $d, g$
are finite $\mathcal{F}$-martingale difference sequences on a finite measure space with
$d_k \in L^p(\mu)$, $g_0^2 \le d_0^2$ a.e. (when $N > 0$), and
$g_k^2 \le \mathbb{E}_\mu[d_k^2 \mid \mathcal{F}_{k - 1}]$ a.e. for $0 < k < N$, then
$\|\sum_{k < N} g_k\|_{L^p} \le (p - 1)^2 (p / 2)^{3 / 2} \|\sum_{k < N} d_k\|_{L^p}$. -/
theorem eLpNorm_sum_le_brs_of_sq_le_condExp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {d g : ℕ → Ω → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hg_meas : ∀ k < N, StronglyMeasurable[ℱ k] (g k))
    (hg_diff : ∀ k, 0 < k → k < N → μ[g k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hg0_sq : 0 < N → (fun ω ↦ g 0 ω ^ 2) ≤ᵐ[μ] fun ω ↦ d 0 ω ^ 2)
    (hg_sq : ∀ k, 0 < k → k < N →
      (fun ω ↦ g k ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d k ω ^ 2 | ℱ (k - 1)]) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, g k ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ)) *
        eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ := by
  let 𝒢 : Filtration ℕ m0 :=
    { seq := fun k ↦ if k = 0 then ℱ 0 else ℱ (k - 1)
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs <;>
          [exact le_rfl; exact ℱ.mono (Nat.zero_le _); omega;
            exact ℱ.mono (Nat.sub_le_sub_right hij 1)]
      le' := fun k ↦ by split_ifs <;> exact ℱ.le _ }
  refine eLpNorm_sum_le_brs_of_sq_le_filtration_condExp (𝒢 := 𝒢) hp hd_meas hd_lp hd_diff
    hg_meas hg_diff fun k hk ↦ ?_
  rcases k with _ | k'
  · change (fun ω ↦ g 0 ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d 0 ω ^ 2 | ℱ 0]
    have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hd0_int : Integrable (fun ω ↦ d 0 ω ^ 2) μ :=
      (memLp_sq_half_of_memLp (hd_lp 0 hk)).integrable hp_enn
    have hd0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ d 0 ω ^ 2) := by
      rw [show (fun ω ↦ d 0 ω ^ 2) = d 0 ^ 2 by ext ω; simp]
      exact (hd_meas 0 hk).pow 2
    rw [condExp_of_stronglyMeasurable (ℱ.le 0) hd0_sm hd0_int]
    exact hg0_sq hk
  · change (fun ω ↦ g (k' + 1) ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d (k' + 1) ω ^ 2 | ℱ k']
    exact hg_sq (k' + 1) (Nat.succ_pos k') hk

private lemma doob_diff_hypotheses {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 1 ≤ p)
    {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) (M : ℕ) :
    let d : ℕ → Ω → ℝ := fun k ω ↦
      if k = 0 then μ[f | ℱ 0] ω else μ[f | ℱ k] ω - μ[f | ℱ (k - 1)] ω
    (∀ k < M + 1, StronglyMeasurable[ℱ k] (d k)) ∧
    (∀ k < M + 1, MemLp (d k) (ENNReal.ofReal p) μ) ∧
    (∀ k, 0 < k → k < M + 1 → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
    (∀ ω, ∑ k ∈ Finset.range (M + 1), d k ω = μ[f | ℱ M] ω) := by
  intro d
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine ⟨fun k _ ↦ ?_, fun k _ ↦ ?_, fun k hk0 _ ↦ ?_, fun ω ↦ ?_⟩
  · rcases k with _ | k'
    · simpa [d] using (stronglyMeasurable_condExp (m := ℱ 0) (μ := μ) (f := f))
    · rw [show d (k' + 1) = fun ω ↦ μ[f | ℱ (k' + 1)] ω - μ[f | ℱ k'] ω by ext ω; simp [d]]
      exact stronglyMeasurable_condExp.sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k')))
  · rcases k with _ | k'
    · simpa [d] using hf.condExp (m := ℱ 0) hp_enn
    · rw [show d (k' + 1) = fun ω ↦ μ[f | ℱ (k' + 1)] ω - μ[f | ℱ k'] ω by ext ω; simp [d]]
      exact (hf.condExp hp_enn).sub (hf.condExp hp_enn)
  · rcases k with _ | k'
    · omega
    · rw [show d (k' + 1) = μ[f | ℱ (k' + 1)] - μ[f | ℱ k'] by ext ω; simp [d],
        Nat.add_sub_cancel]
      have hself : μ[μ[f | ℱ k'] | ℱ k'] = μ[f | ℱ k'] :=
        condExp_of_stronglyMeasurable (ℱ.le k') stronglyMeasurable_condExp integrable_condExp
      filter_upwards [condExp_sub (f := μ[f | ℱ (k' + 1)]) (g := μ[f | ℱ k'])
          integrable_condExp integrable_condExp (ℱ k'),
        condExp_condExp_of_le (f := f) (ℱ.mono (Nat.le_succ k')) (ℱ.le (k' + 1))] with ω h1 h2
      rw [hself] at h1; simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢; rw [h1, h2, sub_self]
  · have htel : ∀ n, ∑ k ∈ Finset.range (n + 1), d k ω = μ[f | ℱ n] ω := fun n ↦ by
      induction n with
      | zero => simp [d]
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp [d]
    exact htel M

/-- **Bourgain–Rosenthal–Schechtman $(p - 1)^2 (p / 2)^{3 / 2}$ inequality for Doob differences of
$f \in L^p(\mu)$ ($p \ge 2$)**: if $g$ is an $\mathcal{F}$-martingale difference sequence with
$g_0^2 \le (\mathbb{E}_\mu[f \mid \mathcal{F}_0])^2$ a.e. and
$g_k^2 \le \mathbb{E}_\mu[(\mathbb{E}_\mu[f \mid \mathcal{F}_k] -
\mathbb{E}_\mu[f \mid \mathcal{F}_{k - 1}])^2 \mid \mathcal{F}_{k - 1}]$ a.e. for $0 < k < N$, then
$\|\sum_{k < N} g_k\|_{L^p} \le (p - 1)^2 (p / 2)^{3 / 2} \|f\|_{L^p}$. -/
theorem eLpNorm_sum_le_brs_of_condExp_diff {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) {g : ℕ → Ω → ℝ}
    (hg_meas : ∀ k < N, StronglyMeasurable[ℱ k] (g k))
    (hg_diff : ∀ k, 0 < k → k < N → μ[g k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hg0_sq : 0 < N → (fun ω ↦ g 0 ω ^ 2) ≤ᵐ[μ] fun ω ↦ μ[f | ℱ 0] ω ^ 2)
    (hg_sq : ∀ k, 0 < k → k < N →
      (fun ω ↦ g k ω ^ 2) ≤ᵐ[μ]
        μ[fun ω ↦ (μ[f | ℱ k] ω - μ[f | ℱ (k - 1)] ω) ^ 2 | ℱ (k - 1)]) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, g k ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  rcases N with _ | M
  · simp
  · obtain ⟨hd_m, hd_lp, hd_diff, hsum⟩ := doob_diff_hypotheses (by linarith) hf M
    set d : ℕ → Ω → ℝ := fun k ω ↦
      if k = 0 then μ[f | ℱ 0] ω else μ[f | ℱ k] ω - μ[f | ℱ (k - 1)] ω
    have hbrs := eLpNorm_sum_le_brs_of_sq_le_condExp hp hd_m hd_lp hd_diff hg_meas hg_diff
      (fun hk ↦ by simpa [d] using hg0_sq hk)
      (fun k hk0 hk ↦ by
        rcases k with _ | k'; · omega
        simpa [d] using hg_sq (k' + 1) hk0 hk)
    rw [show (fun ω ↦ ∑ k ∈ Finset.range (M + 1), d k ω) = μ[f | ℱ M] from funext hsum] at hbrs
    have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hbrs.trans (by gcongr; exact eLpNorm_condExp_le_eLpNorm f hp_enn)

private lemma eLpNorm_sum_condExp_mul_le_brs_of_two_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} (h𝒢0 : 0 < N → 𝒢 0 ≤ ℱ 0)
    (h𝒢 : ∀ k, 0 < k → k < N → 𝒢 k ≤ ℱ (k - 1))
    {r : ℕ → Ω → ℝ}
    (hr_meas : ∀ k < N, StronglyMeasurable[ℱ k] (r k))
    (hr_bdd : ∀ k < N, ∀ ω, |r k ω| ≤ 1)
    (hr_diff : ∀ k, 0 < k → k < N → μ[r k | ℱ (k - 1)] =ᵐ[μ] 0)
    {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p - 1) ^ 2 * (p / 2) ^ (3 / 2 : ℝ)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  rcases N with _ | M
  · simp
  · have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hf_int : Integrable f μ := hf.integrable hp_enn
    obtain ⟨hd_m, hd_lp, hd_diff, hsum⟩ := doob_diff_hypotheses (by linarith) hf M
    set d : ℕ → Ω → ℝ := fun k ω ↦
      if k = 0 then μ[f | ℱ 0] ω else μ[f | ℱ k] ω - μ[f | ℱ (k - 1)] ω
    set g : ℕ → Ω → ℝ := fun k ω ↦ μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω
    have h𝒢_le_ℱ : ∀ k < M + 1, 𝒢 k ≤ ℱ k := fun k hk ↦ by
      rcases k with _ | k'
      · exact h𝒢0 hk
      · exact (h𝒢 (k' + 1) (Nat.succ_pos k') hk).trans (ℱ.mono (Nat.le_succ k'))
    have hmul_lp : ∀ {q : ℝ≥0∞} {u : Ω → ℝ}, MemLp u q μ → ∀ k < M + 1,
        MemLp (fun ω ↦ u ω * r k ω) q μ := fun {q u} hu k hk ↦
      hu.abs.mono'
        (hu.aestronglyMeasurable.mul ((hr_meas k hk).mono (ℱ.le k)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          change |u ω * r k ω| ≤ |u ω|; rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hr_bdd k hk ω))
    have hr_int : ∀ k < M + 1, Integrable (r k) μ := fun k hk ↦
      Integrable.of_bound ((hr_meas k hk).mono (ℱ.le k)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hr_bdd k hk ω)
    have hg_meas : ∀ k < M + 1, StronglyMeasurable[ℱ k] (g k) := fun k hk ↦
      (stronglyMeasurable_condExp.mono (h𝒢_le_ℱ k hk)).mul (hr_meas k hk)
    have hmul_eq : ∀ (u v : Ω → ℝ), (fun ω ↦ u ω * v ω) = u * v := fun _ _ ↦ by ext ω; simp
    have hsq_eq : ∀ u : Ω → ℝ, (fun ω ↦ u ω ^ 2) = u * u := fun u ↦ by ext ω; simp [sq]
    have hg_diff : ∀ k, 0 < k → k < M + 1 → μ[g k | ℱ (k - 1)] =ᵐ[μ] 0 := fun k hk0 hk ↦ by
      have hg_eq : g k = μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] * r k := by ext ω; simp [g]
      have hg_int : Integrable (μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] * r k) μ := by
        rw [← hmul_eq]
        exact (hmul_lp ((hmul_lp hf k hk).condExp hp_enn) k hk).integrable hp_enn
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_condExp.mono (h𝒢 k hk0 hk)) hg_int (hr_int k hk)
      rw [hg_eq]
      filter_upwards [hpull, hr_diff k hk0 hk] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have hg_sq : ∀ k < M + 1, (fun ω ↦ g k ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ d k ω ^ 2 | 𝒢 k] :=
      fun k hk ↦ by
        have hfr_int : Integrable (f * r k) μ := by
          rw [← hmul_eq]; exact (hmul_lp hf k hk).integrable hp_enn
        have hp_fk := condExp_mul_of_stronglyMeasurable_right (m := ℱ k) (hr_meas k hk)
          hfr_int hf_int
        have htw1 := (condExp_condExp_of_le (h𝒢_le_ℱ k hk) (ℱ.le k) (f := f * r k)).symm.trans
          (condExp_congr_ae hp_fk)
        have hce_eq : μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] =ᵐ[μ]
            μ[fun ω' ↦ d k ω' * r k ω' | 𝒢 k] := by
          rw [hmul_eq, hmul_eq]
          rcases k with _ | k'
          · have hd0 : d 0 = μ[f | ℱ 0] := by ext ω; simp [d]
            rwa [hd0]
          · have hce_prev_r : Integrable (μ[f | ℱ k'] * r (k' + 1)) μ := by
              rw [← hmul_eq]; exact (hmul_lp (hf.condExp hp_enn) (k' + 1) hk).integrable hp_enn
            have hp_prev := condExp_mul_of_stronglyMeasurable_left (m := ℱ k')
              stronglyMeasurable_condExp hce_prev_r (hr_int (k' + 1) hk)
            have hp_prev0 : μ[μ[f | ℱ k'] * r (k' + 1) | ℱ k'] =ᵐ[μ] 0 := by
              have hrd := hr_diff (k' + 1) (Nat.succ_pos k') hk
              rw [Nat.add_sub_cancel] at hrd
              filter_upwards [hp_prev, hrd] with ω h1 h2
              simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
            have htw2 : μ[μ[f | ℱ k'] * r (k' + 1) | 𝒢 (k' + 1)] =ᵐ[μ] 0 :=
              (condExp_condExp_of_le (h𝒢 (k' + 1) (Nat.succ_pos k') hk) (ℱ.le k')).symm.trans
                ((condExp_congr_ae hp_prev0).trans (EventuallyEq.of_eq condExp_zero))
            have hce_fkr : Integrable (μ[f | ℱ (k' + 1)] * r (k' + 1)) μ := by
              rw [← hmul_eq]; exact (hmul_lp (hf.condExp hp_enn) (k' + 1) hk).integrable hp_enn
            have hsub_eq : d (k' + 1) * r (k' + 1) =
                μ[f | ℱ (k' + 1)] * r (k' + 1) - μ[f | ℱ k'] * r (k' + 1) := by
              ext ω'; simp only [d, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
                Pi.sub_apply, Pi.mul_apply]; ring
            rw [hsub_eq]
            filter_upwards [htw1, condExp_sub hce_fkr hce_prev_r (𝒢 (k' + 1)), htw2]
              with ω h1 h2 h3
            simp only [Pi.sub_apply, Pi.zero_apply] at h2 h3
            linarith
        have hd_l2 : MemLp (d k) 2 μ := (hd_lp k hk).mono_exponent (by
          simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp)
        have hdr_l2 : MemLp (fun ω ↦ d k ω * r k ω) 2 μ := hmul_lp hd_l2 k hk
        have hjens := condExp_sq_le_condExp_sq (𝒢.le k) hdr_l2
        have hdr2_int : Integrable (fun ω ↦ (d k ω * r k ω) ^ 2) μ := by
          rw [hsq_eq]; exact hdr_l2.integrable_mul hdr_l2
        have hd2_int : Integrable (fun ω ↦ d k ω ^ 2) μ := by
          rw [hsq_eq]; exact hd_l2.integrable_mul hd_l2
        have hmono := condExp_mono (m := 𝒢 k) hdr2_int hd2_int
          (ae_of_all _ fun ω ↦ by
            change (d k ω * r k ω) ^ 2 ≤ d k ω ^ 2; rw [mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _)
              (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr_bdd k hk ω) 2))
        filter_upwards [hce_eq, hjens, hmono] with ω heq hj hm
        dsimp [g] at heq hj hm ⊢
        have hr2 : r k ω ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr_bdd k hk ω) 2
        calc (μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω) ^ 2
            = μ[fun ω' ↦ d k ω' * r k ω' | 𝒢 k] ω ^ 2 * r k ω ^ 2 := by rw [heq, mul_pow]
          _ ≤ μ[fun ω' ↦ d k ω' * r k ω' | 𝒢 k] ω ^ 2 :=
              mul_le_of_le_one_right (sq_nonneg _) hr2
          _ ≤ μ[fun ω' ↦ d k ω' ^ 2 | 𝒢 k] ω := hj.trans hm
    have hbrs := eLpNorm_sum_le_brs_of_sq_le_filtration_condExp (𝒢 := 𝒢) hp hd_m hd_lp hd_diff
      hg_meas hg_diff hg_sq
    rw [show (fun ω ↦ ∑ k ∈ Finset.range (M + 1), d k ω) = μ[f | ℱ M] from funext hsum] at hbrs
    exact hbrs.trans (by gcongr; exact eLpNorm_condExp_le_eLpNorm f hp_enn)

private lemma measurable_real_sign' : Measurable Real.sign := by
  change Measurable (fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0)
  exact Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet measurable_const
    (Measurable.ite (isOpen_lt continuous_const continuous_id).measurableSet measurable_const
      measurable_const)

/-- **Bourgain–Rosenthal–Schechtman $(p^* - 1)^2 (p^* / 2)^{3 / 2}$ inequality for self-adjoint
conditional martingale projections ($1 < p < \infty$)**: for any adapted sequence $(r_k)_{k < N}$
bounded pointwise by $1$ with $\mathbb{E}_\mu[r_k \mid \mathcal{F}_{k - 1}] = 0$ ($k \ge 1$) and
any nested sub-filtration $\mathcal{G}$ with $\mathcal{G}_0 \le \mathcal{F}_0$ and
$\mathcal{G}_k \le \mathcal{F}_{k - 1}$ ($k \ge 1$), every $f \in L^p(\mu)$ satisfies
$\|\sum_{k < N} \mathbb{E}_\mu[f r_k \mid \mathcal{G}_k] r_k\|_{L^p} \le
(p^* - 1)^2 (p^* / 2)^{3 / 2} \|f\|_{L^p}$. -/
theorem eLpNorm_sum_condExp_mul_le_brs {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ 𝒢 : Filtration ℕ m0} {p : ℝ} (hp : 1 < p)
    {N : ℕ} (h𝒢0 : 0 < N → 𝒢 0 ≤ ℱ 0)
    (h𝒢 : ∀ k, 0 < k → k < N → 𝒢 k ≤ ℱ (k - 1))
    {r : ℕ → Ω → ℝ}
    (hr_meas : ∀ k < N, StronglyMeasurable[ℱ k] (r k))
    (hr_bdd : ∀ k < N, ∀ ω, |r k ω| ≤ 1)
    (hr_diff : ∀ k, 0 < k → k < N → μ[r k | ℱ (k - 1)] =ᵐ[μ] 0)
    {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal
        ((burkholderPStar p - 1) ^ 2 * (burkholderPStar p / 2) ^ (3 / 2 : ℝ)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  rcases le_total 2 p with hp2 | hp2
  · rw [burkholderPStar_eq_self_of_two_le hp2]
    exact eLpNorm_sum_condExp_mul_le_brs_of_two_le hp2 h𝒢0 h𝒢 hr_meas hr_bdd hr_diff hf
  · have hp0 : 0 < p := by linarith
    have hpm1 : 0 < p - 1 := by linarith
    set q : ℝ := p / (p - 1)
    have hq2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ hpm1]; linarith
    have hps_eq : burkholderPStar p = q := burkholderPStar_eq_div_of_le_two hp hp2
    rw [hps_eq]
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
    have _ : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
    have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    have hq_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    set P : (Ω → ℝ) → Ω → ℝ :=
      fun φ ω ↦ ∑ k ∈ Finset.range N, μ[fun ω' ↦ φ ω' * r k ω' | 𝒢 k] ω * r k ω
    have hmul_lp : ∀ {s : ℝ≥0∞} {φ : Ω → ℝ}, MemLp φ s μ → ∀ k < N,
        MemLp (fun ω ↦ φ ω * r k ω) s μ := fun {s φ} hφ k hk ↦
      hφ.abs.mono'
        (hφ.aestronglyMeasurable.mul ((hr_meas k hk).mono (ℱ.le k)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          change |φ ω * r k ω| ≤ |φ ω|; rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hr_bdd k hk ω))
    have hP_lp : ∀ {s : ℝ≥0∞} (hs : 1 ≤ s) {φ : Ω → ℝ}, MemLp φ s μ → MemLp (P φ) s μ :=
      fun {s} hs {φ} hφ ↦ memLp_finsetSum (Finset.range N) fun k hk ↦
        hmul_lp ((hmul_lp hφ k (mem_range.mp hk)).condExp hs) k (mem_range.mp hk)
    have hPf_lp : MemLp (P f) (ENNReal.ofReal p) μ := hP_lp hp_enn hf
    set u : Ω → ℝ := fun ω ↦ Real.sign (P f ω) * |P f ω| ^ (p - 1)
    have hu_meas : AEStronglyMeasurable u μ :=
      ((measurable_real_sign'.mul (continuous_abs.measurable.pow_const (p - 1))).comp_aemeasurable
        hPf_lp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hu_dom : MemLp (fun ω ↦ |P f ω| ^ (p - 1)) (ENNReal.ofReal q) μ := by
      have h := hPf_lp.abs.norm_rpow_div (q := ENNReal.ofReal (p - 1))
        (Or.inr (ENNReal.ofReal_pos.mpr hpm1).ne') ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hpm1.le, ← ENNReal.ofReal_div_of_pos hpm1] at h
      exact h.ae_eq (ae_of_all _ fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, Pi.abs_apply, abs_abs])
    have hu_lq : MemLp u (ENNReal.ofReal q) μ :=
      hu_dom.mono' hu_meas (ae_of_all _ fun ω ↦ by
        dsimp only [u]; rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hsgn : |Real.sign (P f ω)| ≤ 1 := by
          rcases Real.sign_apply_eq (P f ω) with h | h | h <;> simp [h]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) hsgn)
    have hPu_lq : MemLp (P u) (ENNReal.ofReal q) μ := hP_lp hq_enn hu_lq
    have hsymm : ∫ ω, P f ω * u ω ∂μ = ∫ ω, f ω * P u ω ∂μ := by
      have hterm : ∀ k < N,
          ∫ ω, (μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω) * u ω ∂μ =
            ∫ ω, f ω * (μ[fun ω' ↦ u ω' * r k ω' | 𝒢 k] ω * r k ω) ∂μ := fun k hk ↦ by
        set fr := fun ω' ↦ f ω' * r k ω'
        set ur := fun ω' ↦ u ω' * r k ω'
        have hfr_lp := hmul_lp hf k hk
        have hur_lq := hmul_lp hu_lq k hk
        have hA_lp := hfr_lp.condExp (m := 𝒢 k) hp_enn
        have hB_lq := hur_lq.condExp (m := 𝒢 k) hq_enn
        have hAur_int : Integrable (μ[fr | 𝒢 k] * ur) μ := hA_lp.integrable_mul hur_lq
        have hBfr_int : Integrable (μ[ur | 𝒢 k] * fr) μ :=
          (hfr_lp.integrable_mul hB_lq).congr (ae_of_all _ fun ω ↦ mul_comm _ _)
        have hpull1 := condExp_mul_of_stronglyMeasurable_left (m := 𝒢 k)
          stronglyMeasurable_condExp hAur_int (hur_lq.integrable hq_enn)
        have hpull2 := condExp_mul_of_stronglyMeasurable_left (m := 𝒢 k)
          stronglyMeasurable_condExp hBfr_int (hfr_lp.integrable hp_enn)
        have hlhs : ∫ ω, (μ[fr | 𝒢 k] ω * r k ω) * u ω ∂μ =
            ∫ ω, μ[fr | 𝒢 k] ω * μ[ur | 𝒢 k] ω ∂μ := by
          rw [show (fun ω ↦ (μ[fr | 𝒢 k] ω * r k ω) * u ω) = μ[fr | 𝒢 k] * ur by
            ext ω; dsimp [ur]; ring, ← integral_condExp (𝒢.le k)]
          exact integral_congr_ae hpull1
        have hrhs : ∫ ω, f ω * (μ[ur | 𝒢 k] ω * r k ω) ∂μ =
            ∫ ω, μ[fr | 𝒢 k] ω * μ[ur | 𝒢 k] ω ∂μ := by
          rw [show (fun ω ↦ f ω * (μ[ur | 𝒢 k] ω * r k ω)) = μ[ur | 𝒢 k] * fr by
            ext ω; dsimp [fr]; ring, ← integral_condExp (𝒢.le k)]
          exact (integral_congr_ae hpull2).trans
            (integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _))
        exact hlhs.trans hrhs.symm
      have hintL : ∀ k ∈ Finset.range N,
          Integrable (fun ω ↦ (μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω) * u ω) μ :=
        fun k hk ↦ (hmul_lp ((hmul_lp hf k (mem_range.mp hk)).condExp hp_enn) k
          (mem_range.mp hk)).integrable_mul hu_lq
      have hintR : ∀ k ∈ Finset.range N,
          Integrable (fun ω ↦ f ω * (μ[fun ω' ↦ u ω' * r k ω' | 𝒢 k] ω * r k ω)) μ :=
        fun k hk ↦ hf.integrable_mul (hmul_lp ((hmul_lp hu_lq k
          (mem_range.mp hk)).condExp hq_enn) k (mem_range.mp hk))
      rw [show (fun ω ↦ P f ω * u ω) =
            fun ω ↦ ∑ k ∈ Finset.range N,
              (μ[fun ω' ↦ f ω' * r k ω' | 𝒢 k] ω * r k ω) * u ω by
            ext ω; dsimp [P]; rw [Finset.sum_mul],
          show (fun ω ↦ f ω * P u ω) =
            fun ω ↦ ∑ k ∈ Finset.range N,
              f ω * (μ[fun ω' ↦ u ω' * r k ω' | 𝒢 k] ω * r k ω) by
            ext ω; dsimp [P]; rw [Finset.mul_sum],
          integral_finsetSum _ hintL, integral_finsetSum _ hintR]
      exact Finset.sum_congr rfl fun k hk ↦ hterm k (mem_range.mp hk)
    have hPfu_eq : ∀ ω, P f ω * u ω = |P f ω| ^ p := fun ω ↦ by
      dsimp [u]
      by_cases h0 : P f ω = 0
      · simp [h0, Real.zero_rpow hp0.ne']
      · have hsgn : P f ω * Real.sign (P f ω) = |P f ω| := by
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
          · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
        rw [← mul_assoc, hsgn]
        conv_rhs => rw [show p = 1 + (p - 1) by ring]
        rw [Real.rpow_add (abs_pos.mpr h0), Real.rpow_one]
    have hu_q_eq : ∀ ω, |u ω| ^ q = |P f ω| ^ p := fun ω ↦ by
      dsimp [u]
      by_cases h0 : P f ω = 0
      · simp [h0, Real.zero_rpow (by linarith : q ≠ 0), Real.zero_rpow hp0.ne']
      · have hsgn : |Real.sign (P f ω)| = 1 := by
          rcases Real.sign_apply_eq_of_ne_zero (P f ω) h0 with h | h <;> simp [h]
        rw [abs_mul, hsgn, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _), show (p - 1) * q = p by dsimp [q]; field_simp [hpm1.ne']]
    set Cq : ℝ := (q - 1) ^ 2 * (q / 2) ^ (3 / 2 : ℝ)
    have hCq_nn : 0 ≤ Cq := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)
    have hPu_bound := eLpNorm_sum_condExp_mul_le_brs_of_two_le hq2 h𝒢0 h𝒢 hr_meas hr_bdd
      hr_diff hu_lq
    have hPu_toReal : (eLpNorm (P u) (ENNReal.ofReal q) μ).toReal ≤
        Cq * (eLpNorm u (ENNReal.ofReal q) μ).toReal := by
      have hfin : ENNReal.ofReal Cq * eLpNorm u (ENNReal.ofReal q) μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_lq.eLpNorm_ne_top
      have h1 := ENNReal.toReal_mono hfin hPu_bound
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCq_nn] at h1
    set A : ℝ := (eLpNorm (P f) (ENNReal.ofReal p) μ).toReal
    set B : ℝ := (eLpNorm f (ENNReal.ofReal p) μ).toReal
    have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
    have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
    have hu_norm : (eLpNorm u (ENNReal.ofReal q) μ).toReal = A ^ (p - 1) := by
      have h1 := integral_abs_rpow_eq_eLpNorm_toReal_rpow' (by linarith : 0 < q) hu_lq
      simp_rw [hu_q_eq] at h1
      rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow' hp0 hPf_lp] at h1
      have h2 := congrArg (fun x : ℝ ↦ x ^ (1 / q)) h1.symm
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel (by linarith : q ≠ 0),
        Real.rpow_one, ← Real.rpow_mul hA_nn,
        show p * (1 / q) = p - 1 by dsimp [q]; field_simp [hp0.ne', hpm1.ne']] at h2
    have hfabs_lp : MemLp (fun ω ↦ |f ω|) (ENNReal.ofReal p) μ :=
      hf.abs.ae_eq (ae_of_all _ fun _ ↦ rfl)
    have hPu_abs_lq : MemLp (fun ω ↦ |P u ω|) (ENNReal.ofReal q) μ :=
      hPu_lq.abs.ae_eq (ae_of_all _ fun _ ↦ rfl)
    have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun ω ↦ abs_nonneg (f ω)) (ae_of_all _ fun ω ↦ abs_nonneg (P u ω))
      hfabs_lp hPu_abs_lq
    rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow' hp0 hf,
      integral_abs_rpow_eq_eLpNorm_toReal_rpow' (by linarith : 0 < q) hPu_lq,
      ← Real.rpow_mul hB_nn, mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel (by linarith : q ≠ 0),
      Real.rpow_one] at hhol
    have hAp_le : A ^ p ≤ B * (Cq * A ^ (p - 1)) := by
      calc A ^ p = ∫ ω, |P f ω| ^ p ∂μ :=
              (integral_abs_rpow_eq_eLpNorm_toReal_rpow' hp0 hPf_lp).symm
        _ = ∫ ω, P f ω * u ω ∂μ := by simp_rw [hPfu_eq]
        _ = ∫ ω, f ω * P u ω ∂μ := hsymm
        _ ≤ ∫ ω, |f ω| * |P u ω| ∂μ :=
            integral_mono (hf.integrable_mul hPu_lq) (hfabs_lp.integrable_mul hPu_abs_lq)
              fun ω ↦ by rw [← abs_mul]; exact le_abs_self _
        _ ≤ B * (eLpNorm (P u) (ENNReal.ofReal q) μ).toReal := hhol
        _ ≤ B * (Cq * A ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left (hu_norm ▸ hPu_toReal) hB_nn
    have hA_le : A ≤ Cq * B := by
      rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
      · rw [← hA0]; exact mul_nonneg hCq_nn hB_nn
      · have hsplit : A ^ p = A * A ^ (p - 1) := by
          conv_lhs => rw [show p = 1 + (p - 1) by ring]
          rw [Real.rpow_add hA_pos, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos hA_pos (p - 1)]
    rw [← ENNReal.ofReal_toReal hPf_lp.eLpNorm_ne_top,
      ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_mul hCq_nn]
    exact ENNReal.ofReal_le_ofReal hA_le

end SquareAndBRS

end MeasureTheory

end
