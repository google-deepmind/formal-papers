module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import PaperLib.Probability.Martingale.SharpBurkholder.Bellman
public import PaperLib.Probability.Martingale.Transform.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Sharp Burkholder $(p^* - 1)$ Martingale-Transform and Square-Function Inequalities

This module applies Burkholder's Bellman function
(`PaperLib.Probability.Martingale.SharpBurkholder.Bellman`)
to establish the sharp $L^p$ martingale-transform inequalities for all $1 < p < \infty$, together
with the interpolated Khintchine upper bound and two-sided square-function
Burkholder–Davis–Gundy inequalities for $p \ge 2$:

1. **Sharp Burkholder martingale-transform inequality**: for any finite measure space, filtration,
   finite $L^p$-martingale difference sequence $d_0, \dots, d_{N-1}$ (with arbitrary $d_0$), and
   predictable or deterministic multipliers bounded pointwise by $c \ge 0$, we prove
   $\|\sum_{k < N} v_k d_k\|_{L^p} \le (p^* - 1) c \|\sum_{k < N} d_k\|_{L^p}$ for all $p > 1$,
   together with `MeasureTheory.Martingale` / `MeasureTheory.martingaleTransform` corollaries.
2. **Khintchine upper bound and two-sided square-function BDG ($p \ge 2$)**: interpolating the
   sharp even-moment Khintchine inequality gives
   `MeasureTheory.rademacherMoment_le_half_mul_sqrt_sum_sq`, whence Rademacher averaging yields
   `MeasureTheory.eLpNorm_squareFunction_le_burkholder` and
   `MeasureTheory.eLpNorm_sum_le_burkholder_squareFunction`.
3. **Nontrivial witness**: `MeasureTheory.exists_nontrivial_sharp_burkholder_witness` on `Bool`
   under $\mathrm{Ber}(2 / 3)$ at $p = 4$.

## Main declarations

* `MeasureTheory.integral_abs_sum_mul_rpow_le_burkholder_of_predictable`,
  `MeasureTheory.integral_abs_sum_mul_rpow_le_burkholder`,
  `MeasureTheory.eLpNorm_sum_mul_le_burkholder`,
  `MeasureTheory.Martingale.integral_abs_add_martingaleTransform_rpow_le_burkholder`,
  `MeasureTheory.Martingale.eLpNorm_add_martingaleTransform_le_burkholder`,
  `MeasureTheory.Martingale.integral_abs_martingaleTransform_rpow_le_burkholder`,
  `MeasureTheory.Martingale.eLpNorm_martingaleTransform_le_burkholder`.
* `MeasureTheory.rademacherMoment_le_half_mul_sqrt_sum_sq`,
  `MeasureTheory.memLp_squareFunction_of_memLp`,
  `MeasureTheory.eLpNorm_squareFunction_le_burkholder`,
  `MeasureTheory.eLpNorm_sum_le_burkholder_squareFunction`.
* `MeasureTheory.exists_nontrivial_sharp_burkholder_witness`.

## References

* Konstantinos Konstantos, Pavlos Motakis, *Orthogonal factors of operators on the Rosenthal
  X_{p,w} spaces and the Bourgain-Rosenthal-Schechtman R_ω^p space*, arXiv:2401.09583 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace MeasureTheory

section MartingaleTransformInequality

private lemma integrable_rpow_of_memLp {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ := by
  have h1 := hf.norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le, memLp_one_iff_integrable] at h1
  simpa only [Real.norm_eq_abs] using h1

private lemma integrable_burkholderLpBellman_of_memLp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ} (hp : 1 < p) {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ burkholderLpBellman p (X ω) (Y ω)) μ := by
  have hdom : Integrable (fun ω ↦ burkholderAlpha p * (burkholderPStar p - 1) *
      (|X ω| + |Y ω|) ^ p) μ := by
    have hi := integrable_rpow_of_memLp (by linarith : 0 < p) (hX.abs.add hY.abs)
    have heq : (fun ω ↦ |(|X| + |Y|) ω| ^ p) = fun ω ↦ (|X ω| + |Y ω|) ^ p := by
      ext ω; simp only [Pi.add_apply, Pi.abs_apply]
      rw [abs_of_nonneg (by positivity : 0 ≤ |X ω| + |Y ω|)]
    rw [heq] at hi; exact hi.const_mul _
  refine hdom.mono' ((measurable_burkholderLpBellman hp).comp_aemeasurable
    (hX.aestronglyMeasurable.aemeasurable.prodMk
      hY.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_burkholderLpBellman_le hp (X ω) (Y ω))

private lemma integral_abs_rpow_eq_eLpNorm_toReal_rpow {Ω : Type*} {m0 : MeasurableSpace Ω}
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

private lemma eLpNorm_le_of_integral_abs_rpow_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hint : ∫ ω, |f ω| ^ p ∂μ ≤ C ^ p * ∫ ω, |g ω| ^ p ∂μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) μ := by
  rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow hp hf,
    integral_abs_rpow_eq_eLpNorm_toReal_rpow hp hg,
    ← Real.mul_rpow hC ENNReal.toReal_nonneg] at hint
  have htoReal := (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg
    (mul_nonneg hC ENNReal.toReal_nonneg) hp).mp hint
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hg.eLpNorm_ne_top,
    ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal htoReal

private lemma integral_burkholderLpBellman_step {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 1 < p) {k : ℕ}
    {X Y d v : Ω → ℝ} (hX_m : StronglyMeasurable[ℱ k] X) (hY_m : StronglyMeasurable[ℱ k] Y)
    (hv_m : StronglyMeasurable[ℱ k] v) (hv_bdd : ∀ ω, |v ω| ≤ 1)
    (hX_lp : MemLp X (ENNReal.ofReal p) μ) (hY_lp : MemLp Y (ENNReal.ofReal p) μ)
    (hd_lp : MemLp d (ENNReal.ofReal p) μ) (hd_diff : μ[d | ℱ k] =ᵐ[μ] 0) :
    ∫ ω, burkholderLpBellman p (X ω + d ω) (Y ω + v ω * d ω) ∂μ ≤
      ∫ ω, burkholderLpBellman p (X ω) (Y ω) ∂μ := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp).symm.ennrealOfReal
  have hvd_lp : MemLp (fun ω ↦ v ω * d ω) (ENNReal.ofReal p) μ :=
    hd_lp.abs.mono' ((hv_m.mono (ℱ.le k)).aestronglyMeasurable.mul hd_lp.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        change |v ω * d ω| ≤ |d ω|; rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hv_bdd ω))
  have hu_int := integrable_burkholderLpBellman_of_memLp hp hX_lp hY_lp
  have hu_next_int :=
    integrable_burkholderLpBellman_of_memLp hp (hX_lp.add hd_lp) (hY_lp.add hvd_lp)
  set W : Ω → ℝ := fun ω ↦ burkholderGradX p (X ω) (Y ω) + v ω * burkholderGradY p (X ω) (Y ω)
  have hW_m : StronglyMeasurable[ℱ k] W :=
    ((measurable_burkholderGradX p).comp
      (hX_m.measurable.prodMk hY_m.measurable)).stronglyMeasurable.add
      (hv_m.mul ((measurable_burkholderGradY p).comp
        (hX_m.measurable.prodMk hY_m.measurable)).stronglyMeasurable)
  have hW_lq : MemLp W (ENNReal.ofReal (p / (p - 1))) μ := by
    set C := 2 * (burkholderAlpha p * p * (burkholderPStar p - 1))
    have hpow_lp : MemLp (fun ω ↦ (|X ω| + |Y ω|) ^ (p - 1))
        (ENNReal.ofReal (p / (p - 1))) μ := by
      have h := (hX_lp.abs.add hY_lp.abs).norm_rpow_div (q := ENNReal.ofReal (p - 1))
        (Or.inl (ENNReal.ofReal_pos.mpr hp0).ne') ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hpm1.le, ← ENNReal.ofReal_div_of_pos hpm1] at h
      have heq : (fun ω ↦ ‖(|X| + |Y|) ω‖ ^ (p - 1)) = fun ω ↦ (|X ω| + |Y ω|) ^ (p - 1) := by
        ext ω; simp only [Pi.add_apply, Pi.abs_apply, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ |X ω| + |Y ω|)]
      rwa [heq] at h
    refine (hpow_lp.const_mul C).mono' (hW_m.mono (ℱ.le k)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    change |W ω| ≤ C * (|X ω| + |Y ω|) ^ (p - 1)
    calc |W ω| ≤ |burkholderGradX p (X ω) (Y ω)| + |v ω| * |burkholderGradY p (X ω) (Y ω)| := by
            rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |burkholderGradX p (X ω) (Y ω)| + 1 * |burkholderGradY p (X ω) (Y ω)| := by
            gcongr; exact hv_bdd ω
      _ ≤ burkholderAlpha p * p * (burkholderPStar p - 1) * (|X ω| + |Y ω|) ^ (p - 1) +
            1 * (burkholderAlpha p * p * (burkholderPStar p - 1) * (|X ω| + |Y ω|) ^ (p - 1)) := by
            gcongr
            · exact abs_burkholderGradX_le hp _ _
            · exact abs_burkholderGradY_le hp _ _
      _ = C * (|X ω| + |Y ω|) ^ (p - 1) := by dsimp [C]; ring
  have hWd_int : Integrable (fun ω ↦ W ω * d ω) μ := hW_lq.integrable_mul hd_lp
  have hd_int : Integrable d μ :=
    hd_lp.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hWd_zero : ∫ ω, W ω * d ω ∂μ = 0 := by
    have hce0 : μ[W * d | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hW_m hWd_int hd_int, hd_diff]
        with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    change ∫ ω, (W * d) ω ∂μ = 0; rw [← integral_condExp (ℱ.le k), integral_congr_ae hce0]; simp
  have hpt : ∀ ω, burkholderLpBellman p (X ω + d ω) (Y ω + v ω * d ω) ≤
      burkholderLpBellman p (X ω) (Y ω) + W ω * d ω := fun ω ↦ by
    have hed : |v ω * d ω| ≤ |d ω| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hv_bdd ω)
    have hzz := burkholderLpBellman_add_le hp (x := X ω) (y := Y ω) (d := d ω) (e := v ω * d ω) hed
    dsimp [W]; linarith
  calc ∫ ω, burkholderLpBellman p (X ω + d ω) (Y ω + v ω * d ω) ∂μ
      ≤ ∫ ω, (burkholderLpBellman p (X ω) (Y ω) + W ω * d ω) ∂μ :=
        integral_mono hu_next_int (hu_int.add hWd_int) hpt
    _ = ∫ ω, burkholderLpBellman p (X ω) (Y ω) ∂μ + ∫ ω, W ω * d ω ∂μ := integral_add hu_int hWd_int
    _ = ∫ ω, burkholderLpBellman p (X ω) (Y ω) ∂μ := by rw [hWd_zero, add_zero]

/-- **Sharp Burkholder $(p^* - 1)$ inequality for predictable martingale transforms**: for any
$p > 1$, any finite measure space $(\Omega, \mathcal{F}, \mu)$ with filtration $\mathcal{F}$, any
finite $L^p$-martingale difference sequence $d_0, \dots, d_{N-1}$ (with arbitrary initial term
$d_0$), and any predictable multipliers $v_k$ bounded pointwise by $c \ge 0$,
$\int |\sum_{k < N} v_k d_k|^p \, d\mu \le ((p^* - 1) c)^p \int |\sum_{k < N} d_k|^p \, d\mu$. -/
theorem integral_abs_sum_mul_rpow_le_burkholder_of_predictable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    {N : ℕ} {d v : ℕ → Ω → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hv0_meas : 0 < N → StronglyMeasurable[ℱ 0] (v 0))
    (hv_meas : ∀ k, 0 < k → k < N → StronglyMeasurable[ℱ (k - 1)] (v k))
    (hv_bdd : ∀ k < N, ∀ ω, |v k ω| ≤ c) :
    ∫ ω, |∑ k ∈ Finset.range N, v k ω * d k ω| ^ p ∂μ ≤
      ((burkholderPStar p - 1) * c) ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have hzero : ∀ ω, ∑ k ∈ Finset.range N, v k ω * d k ω = 0 := fun ω ↦
      Finset.sum_eq_zero fun k hk ↦ by
        rw [abs_eq_zero.mp (le_antisymm (hv_bdd k (mem_range.mp hk) ω) (abs_nonneg _)), zero_mul]
    simp [hzero, Real.zero_rpow hp0.ne']
  · set w : ℕ → Ω → ℝ := fun k ω ↦ v k ω / c
    have hw_bdd : ∀ k < N, ∀ ω, |w k ω| ≤ 1 := fun k hk ω ↦ by
      dsimp [w]; rw [abs_div, abs_of_pos hcpos, div_le_one hcpos]; exact hv_bdd k hk ω
    have hw_meas_pred : ∀ k, 0 < k → k < N → StronglyMeasurable[ℱ (k - 1)] (w k) :=
      fun k hk0 hkN ↦ (hv_meas k hk0 hkN).div stronglyMeasurable_const
    have hw_meas : ∀ k < N, StronglyMeasurable[ℱ k] (w k) := fun k hk ↦ by
      rcases k with _ | k'
      · exact (hv0_meas hk).div stronglyMeasurable_const
      · exact (hw_meas_pred (k' + 1) (Nat.succ_pos k') hk).mono (ℱ.mono (Nat.le_succ k'))
    have hunit :
        ∫ ω, |∑ k ∈ Finset.range N, w k ω * d k ω| ^ p ∂μ ≤
          (burkholderPStar p - 1) ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ := by
      rcases N with _ | M
      · simp [Real.zero_rpow hp0.ne']
      · set X : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), d k ω
        set Y : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (n + 1), w k ω * d k ω
        have hX_m : ∀ n ≤ M, StronglyMeasurable[ℱ n] (X n) := fun n hn ↦ by
          rw [show X n = ∑ k ∈ Finset.range (n + 1), d k by ext ω; simp [X]]
          exact Finset.stronglyMeasurable_sum _ fun k hk ↦
            (hd_meas k (Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hn))).mono
              (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hk)))
        have hY_m : ∀ n ≤ M, StronglyMeasurable[ℱ n] (Y n) := fun n hn ↦ by
          rw [show Y n = ∑ k ∈ Finset.range (n + 1), (fun ω ↦ w k ω * d k ω) by ext ω; simp [Y]]
          exact Finset.stronglyMeasurable_sum _ fun k hk ↦
            let hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
            ((hw_meas k (Nat.lt_succ_of_le (hkn.trans hn))).mul
              (hd_meas k (Nat.lt_succ_of_le (hkn.trans hn)))).mono (ℱ.mono hkn)
        have hX_lp : ∀ n ≤ M, MemLp (X n) (ENNReal.ofReal p) μ := fun n hn ↦
          memLp_finsetSum (Finset.range (n + 1)) fun k hk ↦
            hd_lp k (Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hn))
        have hY_lp : ∀ n ≤ M, MemLp (Y n) (ENNReal.ofReal p) μ := fun n hn ↦
          memLp_finsetSum (Finset.range (n + 1)) fun k hk ↦ by
            have hklt : k < M + 1 :=
              Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hn)
            refine (hd_lp k hklt).abs.mono'
              (((hw_meas k hklt).mono (ℱ.le k)).aestronglyMeasurable.mul
                (hd_lp k hklt).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
                  change |w k ω * d k ω| ≤ |d k ω|; rw [abs_mul]
                  exact mul_le_of_le_one_left (abs_nonneg _) (hw_bdd k hklt ω))
        have hind : ∀ n ≤ M, ∫ ω, burkholderLpBellman p (X n ω) (Y n ω) ∂μ ≤ 0 := fun n ↦ by
          induction n with
          | zero =>
            intro _; refine integral_nonpos fun ω ↦ burkholderLpBellman_nonpos_of_abs_le hp ?_
            change |∑ k ∈ Finset.range 1, w k ω * d k ω| ≤
              (burkholderPStar p - 1) * |∑ k ∈ Finset.range 1, d k ω|
            rw [Finset.sum_range_one, Finset.sum_range_one, abs_mul]
            exact mul_le_mul
              (hw_bdd 0 (Nat.succ_pos M) ω |>.trans (one_le_burkholderPStar_sub_one hp))
              le_rfl (abs_nonneg _) (by linarith [one_le_burkholderPStar_sub_one hp])
          | succ n ih =>
            intro hn; have hnle : n ≤ M := Nat.le_of_succ_le hn
            have hstep := integral_burkholderLpBellman_step (μ := μ) (ℱ := ℱ) hp (k := n)
              (hX_m n hnle) (hY_m n hnle)
              (hw_meas_pred (n + 1) (Nat.succ_pos n) (Nat.lt_succ_of_le hn))
              (hw_bdd (n + 1) (Nat.lt_succ_of_le hn)) (hX_lp n hnle) (hY_lp n hnle)
              (hd_lp (n + 1) (Nat.lt_succ_of_le hn))
              (hd_diff (n + 1) (Nat.succ_pos n) (Nat.lt_succ_of_le hn))
            simp_rw [show ∀ ω, X (n + 1) ω = X n ω + d (n + 1) ω from fun ω ↦ by
                dsimp [X]; rw [Finset.sum_range_succ],
              show ∀ ω, Y (n + 1) ω = Y n ω + w (n + 1) ω * d (n + 1) ω from fun ω ↦ by
                dsimp [Y]; rw [Finset.sum_range_succ]]
            exact hstep.trans (ih hnle)
        have hXM_int := integrable_rpow_of_memLp hp0 (hX_lp M le_rfl)
        have hYM_int := integrable_rpow_of_memLp hp0 (hY_lp M le_rfl)
        have hmaj : ∫ ω, (|Y M ω| ^ p - (burkholderPStar p - 1) ^ p * |X M ω| ^ p) ∂μ ≤
            ∫ ω, burkholderLpBellman p (X M ω) (Y M ω) ∂μ :=
          integral_mono (hYM_int.sub (hXM_int.const_mul _))
            (integrable_burkholderLpBellman_of_memLp hp (hX_lp M le_rfl) (hY_lp M le_rfl))
            (fun ω ↦ abs_rpow_sub_le_burkholderLpBellman hp (X M ω) (Y M ω))
        rw [integral_sub hYM_int (hXM_int.const_mul _), integral_const_mul] at hmaj
        have hM_nonpos := hind M le_rfl
        change ∫ ω, |Y M ω| ^ p ∂μ ≤ (burkholderPStar p - 1) ^ p * ∫ ω, |X M ω| ^ p ∂μ
        linarith
    have hscale : (fun ω ↦ |∑ k ∈ Finset.range N, v k ω * d k ω| ^ p) =
        fun ω ↦ c ^ p * |∑ k ∈ Finset.range N, w k ω * d k ω| ^ p := by
      ext ω
      have hsum : ∑ k ∈ Finset.range N, v k ω * d k ω =
          c * ∑ k ∈ Finset.range N, w k ω * d k ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; field_simp [hcpos.ne']
      rw [hsum, abs_mul, abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _)]
    rw [hscale, integral_const_mul,
      Real.mul_rpow (by linarith [one_le_burkholderPStar_sub_one hp]) hcpos.le]
    calc c ^ p * ∫ ω, |∑ k ∈ Finset.range N, w k ω * d k ω| ^ p ∂μ
        ≤ c ^ p * ((burkholderPStar p - 1) ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ) :=
          mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hcpos.le p)
      _ = (burkholderPStar p - 1) ^ p * c ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ := by ring

/-- **Sharp Burkholder $(p^* - 1)$ inequality for deterministic martingale transforms** ($p$-th
moment form). -/
theorem integral_abs_sum_mul_rpow_le_burkholder {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    {N : ℕ} {d : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hv_bdd : ∀ k < N, |v k| ≤ c) :
    ∫ ω, |∑ k ∈ Finset.range N, v k * d k ω| ^ p ∂μ ≤
      ((burkholderPStar p - 1) * c) ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ :=
  integral_abs_sum_mul_rpow_le_burkholder_of_predictable hp hc hd_meas hd_lp hd_diff
    (fun _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun k hk _ ↦ hv_bdd k hk)

/-- **Sharp Burkholder $(p^* - 1)$ inequality for deterministic martingale transforms** (`eLpNorm`
form). -/
theorem eLpNorm_sum_mul_le_burkholder {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c)
    {N : ℕ} {d : ℕ → Ω → ℝ} {v : ℕ → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0)
    (hv_bdd : ∀ k < N, |v k| ≤ c) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, v k * d k ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((burkholderPStar p - 1) * c) *
        eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ :=
  eLpNorm_le_of_integral_abs_rpow_le (by linarith)
    (mul_nonneg (by linarith [one_le_burkholderPStar_sub_one hp]) hc)
    (memLp_finsetSum (Finset.range N) fun k hk ↦ (hd_lp k (mem_range.mp hk)).const_mul (v k))
    (memLp_finsetSum (Finset.range N) fun k hk ↦ hd_lp k (mem_range.mp hk))
    (integral_abs_sum_mul_rpow_le_burkholder hp hc hd_meas hd_lp hd_diff hv_bdd)

private lemma martingale_diff_hypotheses {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 1 < p)
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {N : ℕ} (hMN : MemLp (M N) (ENNReal.ofReal p) μ) :
    let d : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then M 0 ω else M k ω - M (k - 1) ω
    (∀ k < N + 1, StronglyMeasurable[ℱ k] (d k)) ∧
    (∀ k < N + 1, MemLp (d k) (ENNReal.ofReal p) μ) ∧
    (∀ k, 0 < k → k < N + 1 → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
    (∀ ω, ∑ k ∈ Finset.range (N + 1), d k ω = M N ω) := by
  intro d
  have hMk_lp : ∀ k ≤ N, MemLp (M k) (ENNReal.ofReal p) μ := fun k hk ↦
    (hMN.condExp (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)).ae_eq
      (hM.condExp_ae_eq hk)
  refine ⟨fun k _ ↦ ?_, fun k hk ↦ ?_, fun k hk0 _ ↦ ?_, fun ω ↦ ?_⟩
  · rcases k with _ | k'
    · simpa [d] using hM.stronglyMeasurable 0
    · rw [show d (k' + 1) = fun ω ↦ M (k' + 1) ω - M k' ω by ext ω; simp [d]]
      exact (hM.stronglyMeasurable (k' + 1)).sub
        ((hM.stronglyMeasurable k').mono (ℱ.mono (Nat.le_succ k')))
  · have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
    rcases k with _ | k'
    · simpa [d] using hMk_lp 0 (Nat.zero_le N)
    · rw [show d (k' + 1) = fun ω ↦ M (k' + 1) ω - M k' ω by ext ω; simp [d]]
      exact (hMk_lp (k' + 1) hkN).sub (hMk_lp k' (Nat.le_of_succ_le hkN))
  · rcases k with _ | k'
    · omega
    · rw [show d (k' + 1) = M (k' + 1) - M k' by ext ω; simp [d], Nat.add_sub_cancel]
      have hce_self : μ[M k' | ℱ k'] = M k' :=
        condExp_of_stronglyMeasurable (ℱ.le k') (hM.stronglyMeasurable k') (hM.integrable k')
      filter_upwards [condExp_sub (hM.integrable (k' + 1)) (hM.integrable k') (ℱ k'),
        hM.condExp_ae_eq (Nat.le_succ k')] with ω h1 h2
      rw [hce_self] at h1; simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢; rw [h1, h2, sub_self]
  · have htel : ∀ n, ∑ k ∈ Finset.range (n + 1), d k ω = M n ω := fun n ↦ by
      induction n with
      | zero => simp [d]
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp [d]
    exact htel N

/-- **Sharp Burkholder $(p^* - 1)$ inequality for a real martingale** with deterministic
multipliers $v_0, \dots, v_N$ ($p$-th moment form). -/
theorem Martingale.integral_abs_add_martingaleTransform_rpow_le_burkholder {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) {N : ℕ}
    (hMN : MemLp (M N) (ENNReal.ofReal p) μ) {v : ℕ → ℝ} (hv : ∀ k ≤ N, |v k| ≤ c) :
    ∫ ω, |v 0 * M 0 ω + MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N ω| ^ p ∂μ ≤
      ((burkholderPStar p - 1) * c) ^ p * ∫ ω, |M N ω| ^ p ∂μ := by
  obtain ⟨hd_m, hd_lp, hd_diff, hsum⟩ := martingale_diff_hypotheses hp hM hMN
  set d : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then M 0 ω else M k ω - M (k - 1) ω
  have htr : ∀ ω, ∑ k ∈ Finset.range (N + 1), v k * d k ω =
      v 0 * M 0 ω + MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N ω := fun ω ↦ by
    rw [Finset.sum_range_succ', MeasureTheory.martingaleTransform_def]; simp [d, add_comm]
  simpa only [htr, hsum] using integral_abs_sum_mul_rpow_le_burkholder hp hc (N := N + 1)
    (d := d) (v := v) hd_m hd_lp hd_diff (fun k hk ↦ hv k (Nat.lt_succ_iff.mp hk))

/-- **Sharp Burkholder $(p^* - 1)$ inequality for a real martingale** with deterministic
multipliers $v_0, \dots, v_N$ (`eLpNorm` form). -/
theorem Martingale.eLpNorm_add_martingaleTransform_le_burkholder {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) {N : ℕ}
    (hMN : MemLp (M N) (ENNReal.ofReal p) μ) {v : ℕ → ℝ} (hv : ∀ k ≤ N, |v k| ≤ c) :
    eLpNorm (fun ω ↦ v 0 * M 0 ω + MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N ω)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((burkholderPStar p - 1) * c) * eLpNorm (M N) (ENNReal.ofReal p) μ := by
  obtain ⟨hd_m, hd_lp, hd_diff, hsum⟩ := martingale_diff_hypotheses hp hM hMN
  set d : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then M 0 ω else M k ω - M (k - 1) ω
  have htr : (fun ω ↦ ∑ k ∈ Finset.range (N + 1), v k * d k ω) =
      fun ω ↦ v 0 * M 0 ω + MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N ω := by
    ext ω; rw [Finset.sum_range_succ', MeasureTheory.martingaleTransform_def]; simp [d, add_comm]
  have hsum' : (fun ω ↦ ∑ k ∈ Finset.range (N + 1), d k ω) = M N := funext hsum
  simpa only [htr, hsum'] using eLpNorm_sum_mul_le_burkholder hp hc (N := N + 1)
    (d := d) (v := v) hd_m hd_lp hd_diff (fun k hk ↦ hv k (Nat.lt_succ_iff.mp hk))

/-- **Sharp Burkholder $(p^* - 1)$ inequality for `martingaleTransform`** with deterministic
multipliers ($p$-th moment form). -/
theorem Martingale.integral_abs_martingaleTransform_rpow_le_burkholder {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) {N : ℕ}
    (hMN : MemLp (M N) (ENNReal.ofReal p) μ) {v : ℕ → ℝ} (hv : ∀ k ≤ N, |v k| ≤ c) :
    ∫ ω, |MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N ω| ^ p ∂μ ≤
      ((burkholderPStar p - 1) * c) ^ p * ∫ ω, |M N ω| ^ p ∂μ := by
  set w : ℕ → ℝ := fun k ↦ if k = 0 then 0 else v k
  have heq : ∀ ω, w 0 * M 0 ω + MeasureTheory.martingaleTransform (fun k _ ↦ w k) M N ω =
      MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N ω := fun ω ↦ by
    rw [MeasureTheory.martingaleTransform_def, MeasureTheory.martingaleTransform_def]
    simp only [w, ite_true, zero_mul, zero_add]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  simpa only [heq] using
    hM.integral_abs_add_martingaleTransform_rpow_le_burkholder hp hc hMN (v := w)
      (fun k hk ↦ by dsimp [w]; split_ifs <;> [simpa using hc; exact hv k hk])

/-- **Sharp Burkholder $(p^* - 1)$ inequality for `martingaleTransform`** with deterministic
multipliers (`eLpNorm` form). -/
theorem Martingale.eLpNorm_martingaleTransform_le_burkholder {Ω : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) {N : ℕ}
    (hMN : MemLp (M N) (ENNReal.ofReal p) μ) {v : ℕ → ℝ} (hv : ∀ k ≤ N, |v k| ≤ c) :
    eLpNorm (MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((burkholderPStar p - 1) * c) * eLpNorm (M N) (ENNReal.ofReal p) μ := by
  set w : ℕ → ℝ := fun k ↦ if k = 0 then 0 else v k
  have heq : (fun ω ↦ w 0 * M 0 ω + MeasureTheory.martingaleTransform (fun k _ ↦ w k) M N ω) =
      MeasureTheory.martingaleTransform (fun k _ ↦ v k) M N := by
    ext ω; rw [MeasureTheory.martingaleTransform_def, MeasureTheory.martingaleTransform_def]
    simp only [w, ite_true, zero_mul, zero_add]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  simpa only [heq] using hM.eLpNorm_add_martingaleTransform_le_burkholder hp hc hMN (v := w)
    (fun k hk ↦ by dsimp [w]; split_ifs <;> [simpa using hc; exact hv k hk])

end MartingaleTransformInequality

section KhintchineAndSquareFunctionBDG

private lemma oddDoubleFactorial_le_pow_self (m : ℕ) :
    TauCeti.oddDoubleFactorial m ≤ (m : ℝ) ^ m := by
  rcases m with _ | m'
  · simp
  · set m := m' + 1
    have hsq : TauCeti.oddDoubleFactorial m ^ 2 ≤ ((m : ℝ) ^ m) ^ 2 := by
      have hprod : TauCeti.oddDoubleFactorial m ^ 2 =
          ∏ j ∈ Finset.range m, ((2 * (j : ℝ) + 1) * (2 * ((m - 1 - j : ℕ) : ℝ) + 1)) := by
        rw [sq, TauCeti.oddDoubleFactorial_def, Finset.prod_mul_distrib]; congr 1
        refine Finset.prod_bij (fun j _ ↦ m - 1 - j)
          (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
          (fun b hb ↦ ⟨m - 1 - b, by rw [Finset.mem_range] at hb ⊢; omega,
            by rw [Finset.mem_range] at hb; omega⟩)
          (fun j hj ↦ by
            have hjlt := Finset.mem_range.mp hj
            rw [show m - 1 - (m - 1 - j) = j by omega])
      rw [hprod, ← pow_mul, mul_comm m 2, pow_mul]
      have hle : ∏ j ∈ Finset.range m, ((2 * (j : ℝ) + 1) * (2 * ((m - 1 - j : ℕ) : ℝ) + 1)) ≤
          ∏ _j ∈ Finset.range m, ((m : ℝ) ^ 2) :=
        Finset.prod_le_prod₀
          (f := fun (j : ℕ) ↦ (2 * (j : ℝ) + 1) * (2 * ((m - 1 - j : ℕ) : ℝ) + 1))
          (g := fun _ ↦ (m : ℝ) ^ 2) (fun _ _ ↦ by positivity) fun j hj ↦ by
            have hjlt := Finset.mem_range.mp hj
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast; nlinarith [sq_nonneg ((m : ℝ) - 1 - 2 * (j : ℝ))]
      simpa using hle
    exact (sq_le_sq₀ (TauCeti.oddDoubleFactorial_pos m).le (by positivity)).mp hsq

private lemma expect_rpow_mul_rpow_le {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (𝔼 a, f a ^ (1 - θ) * g a ^ θ) ≤ (𝔼 a, f a) ^ (1 - θ) * (𝔼 a, g a) ^ θ := by
  set A := 𝔼 a, f a; set B := 𝔼 a, g a
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hA0 : 0 ≤ A := Finset.expect_nonneg fun a _ ↦ hf a
  have hB0 : 0 ≤ B := Finset.expect_nonneg fun a _ ↦ hg a
  rcases eq_or_lt_of_le hA0 with hA | hA
  · have hf0 : ∀ a, f a = 0 := fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hf b).mp
      ((div_eq_zero_iff.mp (by rw [← Fintype.expect_eq_sum_div_card]; exact hA.symm)).resolve_right
        hcard_pos.ne') a (mem_univ a)
    have h0 : (𝔼 a : α, f a ^ (1 - θ) * g a ^ θ) = 0 := by
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_zero (fun a _ ↦ by
        simp [hf0 a, Real.zero_rpow (by linarith : 1 - θ ≠ 0)]), zero_div]
    rw [h0]; exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  · rcases eq_or_lt_of_le hB0 with hB | hB
    · have hg0 : ∀ a, g a = 0 := fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hg b).mp
        ((div_eq_zero_iff.mp
          (by rw [← Fintype.expect_eq_sum_div_card]; exact hB.symm)).resolve_right
          hcard_pos.ne') a (mem_univ a)
      have h0 : (𝔼 a : α, f a ^ (1 - θ) * g a ^ θ) = 0 := by
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_eq_zero (fun a _ ↦ by
          simp [hg0 a, Real.zero_rpow hθ0.ne']), zero_div]
      rw [h0]; exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
    · have havg : (𝔼 a, (f a / A) ^ (1 - θ) * (g a / B) ^ θ) ≤
          𝔼 a, ((1 - θ) * (f a / A) + θ * (g a / B)) :=
        Finset.expect_le_expect fun a _ ↦ Real.geom_mean_le_arith_mean2_weighted (by linarith)
          hθ0.le (div_nonneg (hf a) hA.le) (div_nonneg (hg a) hB.le) (by ring)
      have hrhs : (𝔼 a, ((1 - θ) * (f a / A) + θ * (g a / B))) = 1 := by
        rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
          ← Finset.expect_div, ← Finset.expect_div]
        change (1 - θ) * (A / A) + θ * (B / B) = 1; rw [div_self hA.ne', div_self hB.ne']; ring
      have hlhs : (𝔼 a, (f a / A) ^ (1 - θ) * (g a / B) ^ θ) =
          (𝔼 a, f a ^ (1 - θ) * g a ^ θ) / (A ^ (1 - θ) * B ^ θ) := by
        rw [Finset.expect_div]
        exact Finset.expect_congr rfl fun a _ ↦ by
          rw [Real.div_rpow (hf a) hA.le, Real.div_rpow (hg a) hB.le, div_mul_div_comm]
      rwa [hlhs, hrhs, div_le_one (mul_pos (Real.rpow_pos_of_pos hA _)
        (Real.rpow_pos_of_pos hB _))] at havg

/-- **Interpolated Khintchine upper bound for $p \ge 2$**: for every finite real family
$a : \iota \to \mathbb{R}$ and every real exponent $p \ge 2$,
`TauCeti.rademacherMomentKhintchine p a ≤ (p / 2) * (∑ i, a i ^ 2) ^ (1 / 2 : ℝ)`. -/
theorem rademacherMoment_le_half_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 2 ≤ p) (a : ι → ℝ) :
    TauCeti.rademacherMomentKhintchine p a ≤ (p / 2) * (∑ i, a i ^ 2) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  set S : ℝ := (∑ i, a i ^ 2) ^ (1 / 2 : ℝ)
  have hS0 : 0 ≤ S := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hnorm_eq : ‖WithLp.toLp 2 a‖ = S := by
    have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ i, a i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) (WithLp.toLp 2 a)
    have hSsq : S ^ 2 = ∑ i, a i ^ 2 := by
      dsimp [S]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) hS0).mp (hsq.trans hSsq.symm)
  set m : ℕ := Nat.floor (p / 2)
  have hm_ge : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : p / 2 < 1 := Nat.floor_eq_zero.mp h0; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge
  set θ : ℝ := p / 2 - m
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hθ1 : θ < 1 := by dsimp [θ]; linarith [Nat.lt_floor_add_one (p / 2)]
  have hpow_le : (TauCeti.oddDoubleFactorial m : ℝ) ≤ (m : ℝ) ^ (2 * m) :=
    (oddDoubleFactorial_le_pow_self m).trans (pow_le_pow_right₀ hm_ge1 (by omega))
  have hstep_le : (TauCeti.oddDoubleFactorial (m + 1) : ℝ) ≤ ((m : ℝ) + 1) ^ (2 * m) := by
    rw [TauCeti.oddDoubleFactorial_succ]
    have hbern : (3 : ℝ) ≤ (1 + (m : ℝ)⁻¹) ^ (2 * m) := by
      have h := one_add_mul_le_pow (by linarith [inv_nonneg.mpr hm_pos.le] : (-2 : ℝ) ≤ (m : ℝ)⁻¹)
        (2 * m)
      have h3 : 1 + (2 * m : ℕ) * (m : ℝ)⁻¹ = 3 := by push_cast; field_simp [hm_pos.ne']; ring
      linarith
    have h3m : 3 * (m : ℝ) ^ (2 * m) ≤ ((m : ℝ) + 1) ^ (2 * m) := by
      have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg hm_pos.le (2 * m))
      rwa [← mul_pow,
        show (1 + (m : ℝ)⁻¹) * (m : ℝ) = (m : ℝ) + 1 by field_simp [hm_pos.ne']] at hmul
    have h2m1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) ^ m := by
      linarith [show (m : ℝ) ≤ (m : ℝ) ^ m by simpa using pow_le_pow_right₀ hm_ge1 hm_ge]
    calc TauCeti.oddDoubleFactorial m * (2 * (m : ℝ) + 1)
        ≤ (m : ℝ) ^ m * (3 * (m : ℝ) ^ m) :=
          mul_le_mul (oddDoubleFactorial_le_pow_self m) h2m1 (by positivity) (by positivity)
      _ = 3 * (m : ℝ) ^ (2 * m) := by rw [two_mul, pow_add]; ring
      _ ≤ ((m : ℝ) + 1) ^ (2 * m) := h3m
  have hmoment_2m : ∀ k : ℕ,
      (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (2 * k)) ≤ TauCeti.oddDoubleFactorial k * S ^ (2 * k) :=
    fun k ↦ by simpa only [hnorm_eq] using TauCeti.expect_abs_sum_units_smul_pow_two_mul_le k a
  have hexp_le : (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ p) ≤ (p / 2) ^ p * S ^ p := by
    rcases eq_or_lt_of_le hθ0 with hθeq | hθpos
    · have hp2m_nat : p = ((2 * m : ℕ) : ℝ) := by push_cast; dsimp [θ] at hθeq; linarith
      have hlhs : (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ p) = 𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (2 * m) :=
        Finset.expect_congr rfl fun _ _ ↦ by rw [hp2m_nat, Real.rpow_natCast]
      rw [hlhs, show S ^ p = S ^ (2 * m) by rw [hp2m_nat, Real.rpow_natCast],
        show (p / 2) ^ p = (m : ℝ) ^ (2 * m) by
          rw [show p / 2 = (m : ℝ) by dsimp [θ] at hθeq; linarith, hp2m_nat, Real.rpow_natCast]]
      exact (hmoment_2m m).trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
    · have hsplit : ∀ ε : ι → ℤˣ, |∑ i, ε i • a i| ^ p =
          (|∑ i, ε i • a i| ^ (2 * m)) ^ (1 - θ) *
            (|∑ i, ε i • a i| ^ (2 * (m + 1))) ^ θ := fun ε ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add' (abs_nonneg _)]
        · congr 1; push_cast; dsimp [θ]; ring
        · push_cast; nlinarith
      simp_rw [hsplit]
      have hhol := expect_rpow_mul_rpow_le (f := fun ε : ι → ℤˣ ↦ |∑ i, ε i • a i| ^ (2 * m))
        (g := fun ε : ι → ℤˣ ↦ |∑ i, ε i • a i| ^ (2 * (m + 1)))
        (fun _ ↦ by positivity) (fun _ ↦ by positivity) hθpos hθ1
      have h1 := Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ by positivity)
        ((hmoment_2m m).trans (mul_le_mul_of_nonneg_right hpow_le (by positivity)))
        (by linarith : 0 ≤ 1 - θ)
      have h2 := Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ by positivity)
        ((hmoment_2m (m + 1)).trans (mul_le_mul_of_nonneg_right hstep_le (by positivity))) hθpos.le
      have hamgm : (m : ℝ) ^ (1 - θ) * ((m : ℝ) + 1) ^ θ ≤ p / 2 :=
        (Real.geom_mean_le_arith_mean2_weighted (by linarith) hθpos.le hm_pos.le
          (by positivity) (by ring)).trans_eq (by dsimp [θ]; ring)
      have hcoeff : ((m : ℝ) ^ (2 * m)) ^ (1 - θ) * (((m : ℝ) + 1) ^ (2 * m)) ^ θ ≤
          (p / 2) ^ p := by
        rw [show ((m : ℝ) ^ (2 * m)) ^ (1 - θ) = ((m : ℝ) ^ (1 - θ)) ^ (2 * m) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_comm,
                Real.rpow_mul hm_pos.le, Real.rpow_natCast],
            show (((m : ℝ) + 1) ^ (2 * m)) ^ θ = (((m : ℝ) + 1) ^ θ) ^ (2 * m) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
                Real.rpow_mul (by positivity), Real.rpow_natCast], ← mul_pow]
        calc ((m : ℝ) ^ (1 - θ) * ((m : ℝ) + 1) ^ θ) ^ (2 * m)
            ≤ (p / 2) ^ (2 * m) := pow_le_pow_left₀ (by positivity) hamgm (2 * m)
          _ = (p / 2) ^ ((2 * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
          _ ≤ (p / 2) ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith)
              (by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ p / 2)])
      have hSfac : (S ^ (2 * m)) ^ (1 - θ) * (S ^ (2 * (m + 1))) ^ θ = S ^ p := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hS0, ← Real.rpow_mul hS0,
          ← Real.rpow_add' hS0]
        · congr 1; push_cast; dsimp [θ]; ring
        · push_cast; nlinarith
      calc (𝔼 ε : ι → ℤˣ, (|∑ i, ε i • a i| ^ (2 * m)) ^ (1 - θ) *
              (|∑ i, ε i • a i| ^ (2 * (m + 1))) ^ θ)
          ≤ ((m : ℝ) ^ (2 * m) * S ^ (2 * m)) ^ (1 - θ) *
              (((m : ℝ) + 1) ^ (2 * m) * S ^ (2 * (m + 1))) ^ θ :=
            hhol.trans (mul_le_mul h1 h2
              (Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ by positivity) _)
              (Real.rpow_nonneg (by positivity) _))
        _ = (((m : ℝ) ^ (2 * m)) ^ (1 - θ) * (((m : ℝ) + 1) ^ (2 * m)) ^ θ) *
              ((S ^ (2 * m)) ^ (1 - θ) * (S ^ (2 * (m + 1))) ^ θ) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ (p / 2) ^ p * S ^ p := by
            rw [hSfac]; exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hS0 p)
  refine (Real.rpow_le_rpow_iff (TauCeti.rademacherMoment_nonneg_khintchine p a)
    (mul_nonneg (by linarith) hS0) hp0).mp ?_
  rw [TauCeti.rademacherMoment_rpow_khintchine hp0.ne', Real.mul_rpow (by linarith) hS0]
  simpa only [Real.norm_eq_abs] using hexp_le

/-- If each $d_k$ ($k < N$) belongs to $L^p(\mu)$, then the discrete square function
$(\sum_{k < N} d_k^2)^{1/2}$ also belongs to $L^p(\mu)$. -/
theorem memLp_squareFunction_of_memLp {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ} {N : ℕ} {d : ℕ → Ω → ℝ}
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ) :
    MemLp (fun ω ↦ (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) μ := by
  have hdom := memLp_finsetSum (Finset.range N) fun k hk ↦ (hd_lp k (mem_range.mp hk)).abs
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range N, d k ω ^ 2) μ := by
    rw [show (fun ω ↦ ∑ k ∈ Finset.range N, d k ω ^ 2) =
        ∑ k ∈ Finset.range N, (fun ω ↦ d k ω ^ 2) by ext ω; simp]
    exact Finset.aestronglyMeasurable_sum _ fun k hk ↦
      (hd_lp k (mem_range.mp hk)).aestronglyMeasurable.pow 2
  refine hdom.mono' (hsum_meas.aemeasurable.pow_const (1 / 2 : ℝ)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ ∑ k ∈ Finset.range N, d k ω ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, |d k ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn _)]
  have hsq : ∑ k ∈ Finset.range N, d k ω ^ 2 ≤ (∑ k ∈ Finset.range N, |d k ω|) ^ 2 := by
    rw [Finset.sum_congr rfl fun k _ ↦ (sq_abs (d k ω)).symm, sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (d j ω)) hk) (abs_nonneg _)
  calc (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ)
      ≤ ((∑ k ∈ Finset.range N, |d k ω|) ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hnn hsq (by norm_num)
    _ = ∑ k ∈ Finset.range N, |d k ω| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nn]; norm_num

private lemma integrable_rademacher_expect {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ} (hp : 0 < p) {N : ℕ} {d : ℕ → Ω → ℝ}
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ) :
    (∀ ε : Fin N → ℤˣ, Integrable (fun ω ↦ |∑ k : Fin N, ε k • d k.val ω| ^ p) μ) ∧
    Integrable (fun ω ↦ 𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) μ ∧
    (𝔼 ε : Fin N → ℤˣ, ∫ ω, |∑ k : Fin N, ε k • d k.val ω| ^ p ∂μ) =
      ∫ ω, (𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) ∂μ := by
  have hint : ∀ ε : Fin N → ℤˣ, Integrable (fun ω ↦ |∑ k : Fin N, ε k • d k.val ω| ^ p) μ :=
    fun ε ↦ integrable_rpow_of_memLp hp <| memLp_finsetSum Finset.univ fun k _ ↦ by
      have heq : (fun ω ↦ ε k • d k.val ω) = fun ω ↦ ((ε k : ℤ) : ℝ) * d k.val ω := by
        ext ω; simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]; exact (hd_lp k.val k.isLt).const_mul _
  refine ⟨hint, ?_, ?_⟩
  · simp only [Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum Finset.univ fun ε _ ↦ hint ε).div_const _
  · simp only [Fintype.expect_eq_sum_div_card]
    rw [integral_div, integral_finsetSum _ fun ε _ ↦ hint ε]

/-- **Lower Burkholder–Davis–Gundy square-function inequality ($p \ge 2$)** with explicit constant
$p - 1$: $\|(\sum_{k < N} d_k^2)^{1/2}\|_{L^p} \le (p - 1) \|\sum_{k < N} d_k\|_{L^p}$. -/
theorem eLpNorm_squareFunction_le_burkholder {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {d : ℕ → Ω → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0) :
    eLpNorm (fun ω ↦ (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p - 1) *
        eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hS_lp := memLp_squareFunction_of_memLp hd_lp
  have hM_lp := memLp_finsetSum (Finset.range N) fun k hk ↦ hd_lp k (mem_range.mp hk)
  obtain ⟨_, hint_exp, hswap⟩ := integrable_rademacher_expect hp0 hd_lp
  refine eLpNorm_le_of_integral_abs_rpow_le hp0 (by linarith) hS_lp hM_lp ?_
  have hsign_bound : ∀ ε : Fin N → ℤˣ,
      ∫ ω, |∑ k : Fin N, ε k • d k.val ω| ^ p ∂μ ≤
        (p - 1) ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ := fun ε ↦ by
    set v : ℕ → ℝ := fun k ↦ if h : k < N then ((ε ⟨k, h⟩ : ℤ) : ℝ) else 0
    have hburk := integral_abs_sum_mul_rpow_le_burkholder hp1 zero_le_one hd_meas hd_lp hd_diff
      (v := v) fun k hk ↦ by
        dsimp [v]; rw [dite_eq_left hk]
        rcases Int.units_eq_one_or (ε ⟨k, hk⟩) with h | h <;> simp [h]
    rw [burkholderPStar_eq_self_of_two_le hp, mul_one] at hburk
    have hsum_eq : ∀ ω, ∑ k : Fin N, ε k • d k.val ω = ∑ k ∈ Finset.range N, v k * d k ω :=
      fun ω ↦ by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [v, k.isLt, Units.smul_def, zsmul_eq_mul]
    simpa only [hsum_eq] using hburk
  have havg : ∫ ω, (𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) ∂μ ≤
      (p - 1) ^ p * ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ := by
    rw [← hswap]
    exact (Finset.expect_le_expect fun ε _ ↦ hsign_bound ε).trans_eq
      (Finset.expect_const univ_nonempty _)
  have hpt : ∀ ω, |((∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))| ^ p ≤
      𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p := fun ω ↦ by
    set a : Fin N → ℝ := fun k ↦ d k.val ω
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, d k ω ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
    have hR2 : (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ) =
        TauCeti.rademacherMomentKhintchine 2 a := by
      rw [TauCeti.rademacherMoment_two_eq_rademacherSecondMoment,
        TauCeti.rademacherSecondMoment_def, Real.sqrt_eq_rpow]
      congr 1
      have h2 := TauCeti.expect_norm_sum_units_smul_sq ℝ a
      simp only [Real.norm_eq_abs, sq_abs] at h2 ⊢
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ d k ω ^ 2) N, ← h2]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _)
      (hR2.trans_le (TauCeti.rademacherMoment_mono two_pos hp a)) hp0.le
    rw [TauCeti.rademacherMoment_rpow_khintchine hp0.ne'] at hpow
    simpa only [Real.norm_eq_abs, a] using hpow
  exact (integral_mono (integrable_rpow_of_memLp hp0 hS_lp) hint_exp hpt).trans havg

/-- **Upper Burkholder–Davis–Gundy square-function inequality ($p \ge 2$)** with explicit constant
$(p - 1)(p / 2)$:
$\|\sum_{k < N} d_k\|_{L^p} \le (p - 1)(p / 2) \|(\sum_{k < N} d_k^2)^{1/2}\|_{L^p}$. -/
theorem eLpNorm_sum_le_burkholder_squareFunction {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {p : ℝ} (hp : 2 ≤ p)
    {N : ℕ} {d : ℕ → Ω → ℝ}
    (hd_meas : ∀ k < N, StronglyMeasurable[ℱ k] (d k))
    (hd_lp : ∀ k < N, MemLp (d k) (ENNReal.ofReal p) μ)
    (hd_diff : ∀ k, 0 < k → k < N → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, d k ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((p - 1) * (p / 2)) *
        eLpNorm (fun ω ↦ (∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) μ := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hS_lp := memLp_squareFunction_of_memLp hd_lp
  have hM_lp := memLp_finsetSum (Finset.range N) fun k hk ↦ hd_lp k (mem_range.mp hk)
  obtain ⟨_, hint_exp, hswap⟩ := integrable_rademacher_expect hp0 hd_lp
  refine eLpNorm_le_of_integral_abs_rpow_le hp0 (by nlinarith) hM_lp hS_lp ?_
  have hsign_bound : ∀ ε : Fin N → ℤˣ,
      ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ ≤
        (p - 1) ^ p * ∫ ω, |∑ k : Fin N, ε k • d k.val ω| ^ p ∂μ := fun ε ↦ by
    set v : ℕ → ℝ := fun k ↦ if h : k < N then ((ε ⟨k, h⟩ : ℤ) : ℝ) else 0
    set d' : ℕ → Ω → ℝ := fun k ω ↦ v k * d k ω
    have hv_sq : ∀ k < N, v k * v k = 1 := fun k hk ↦ by
      dsimp [v]; rw [dite_eq_left hk]
      rcases Int.units_eq_one_or (ε ⟨k, hk⟩) with h | h <;> simp [h]
    have hd'_diff : ∀ k, 0 < k → k < N → μ[d' k | ℱ (k - 1)] =ᵐ[μ] 0 := fun k hk0 hkN ↦ by
      rw [show d' k = v k • d k by ext ω; simp [d', smul_eq_mul]]
      refine (condExp_smul (v k) (d k) (ℱ (k - 1))).trans ?_
      filter_upwards [hd_diff k hk0 hkN] with ω hω
      simp only [Pi.smul_apply, Pi.zero_apply] at hω ⊢; rw [hω, smul_zero]
    have hburk := integral_abs_sum_mul_rpow_le_burkholder hp1 zero_le_one
      (fun k hk ↦ (hd_meas k hk).const_mul (v k)) (fun k hk ↦ (hd_lp k hk).const_mul (v k))
      hd'_diff (v := v) fun k hk ↦ by
        dsimp [v]; rw [dite_eq_left hk]
        rcases Int.units_eq_one_or (ε ⟨k, hk⟩) with h | h <;> simp [h]
    rw [burkholderPStar_eq_self_of_two_le hp, mul_one] at hburk
    have hlhs : ∀ ω, ∑ k ∈ Finset.range N, v k * (v k * d k ω) = ∑ k ∈ Finset.range N, d k ω :=
      fun ω ↦ Finset.sum_congr rfl fun k hk ↦ by
        rw [← mul_assoc, hv_sq k (mem_range.mp hk), one_mul]
    have hrhs : ∀ ω, ∑ k ∈ Finset.range N, v k * d k ω = ∑ k : Fin N, ε k • d k.val ω := fun ω ↦ by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [v, k.isLt, Units.smul_def, zsmul_eq_mul]
    have hburk' : ∫ ω, |∑ k ∈ Finset.range N, v k * (v k * d k ω)| ^ p ∂μ ≤
        (p - 1) ^ p * ∫ ω, |∑ k ∈ Finset.range N, v k * d k ω| ^ p ∂μ := hburk
    simpa only [hlhs, hrhs] using hburk'
  have havg : ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ ≤
      (p - 1) ^ p * ∫ ω, (𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) ∂μ := by
    rw [← hswap]
    calc ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ
        = 𝔼 _ε : Fin N → ℤˣ, ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ :=
          (Finset.expect_const Finset.univ_nonempty _).symm
      _ ≤ 𝔼 ε : Fin N → ℤˣ, ((p - 1) ^ p * ∫ ω, |∑ k : Fin N, ε k • d k.val ω| ^ p ∂μ) :=
          Finset.expect_le_expect fun ε _ ↦ hsign_bound ε
      _ = (p - 1) ^ p * 𝔼 ε : Fin N → ℤˣ, ∫ ω, |∑ k : Fin N, ε k • d k.val ω| ^ p ∂μ := by
          rw [← Finset.mul_expect]
  have hpt : ∀ ω, (𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) ≤
      (p / 2) ^ p * |((∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))| ^ p := fun ω ↦ by
    set a : Fin N → ℝ := fun k ↦ d k.val ω
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, d k ω ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
    have hkh := rademacherMoment_le_half_mul_sqrt_sum_sq hp a
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ d k ω ^ 2) N] at hkh
    have hpow := Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg_khintchine p a) hkh hp0.le
    rw [TauCeti.rademacherMoment_rpow_khintchine hp0.ne',
      Real.mul_rpow (by linarith) (Real.rpow_nonneg hnn _)] at hpow
    simpa only [Real.norm_eq_abs, a] using hpow
  have hint_le : ∫ ω, (𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) ∂μ ≤
      (p / 2) ^ p * ∫ ω, |((∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))| ^ p ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hint_exp ((integrable_rpow_of_memLp hp0 hS_lp).const_mul _) hpt
  rw [Real.mul_rpow (by linarith) (by linarith)]
  calc ∫ ω, |∑ k ∈ Finset.range N, d k ω| ^ p ∂μ
      ≤ (p - 1) ^ p * ∫ ω, (𝔼 ε : Fin N → ℤˣ, |∑ k : Fin N, ε k • d k.val ω| ^ p) ∂μ := havg
    _ ≤ (p - 1) ^ p *
          ((p / 2) ^ p * ∫ ω, |((∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))| ^ p ∂μ) :=
        mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg (by linarith) p)
    _ = (p - 1) ^ p * (p / 2) ^ p *
          ∫ ω, |((∑ k ∈ Finset.range N, d k ω ^ 2) ^ (1 / 2 : ℝ))| ^ p ∂μ := by ring

end KhintchineAndSquareFunctionBDG

section Witness

/-- Nontrivial two-term martingale-difference witness on `Bool` under $\mathrm{Ber}(2 / 3)$ at
$p = 4$: with $d_0 \equiv 1$, $d_1(\mathrm{true}) = 1 / 2$, $d_1(\mathrm{false}) = -1$, and
multipliers $v_0 = 1, v_1 = -1$, all hypotheses of the sharp Burkholder and BDG theorems hold,
the transformed $L^4$ norm strictly exceeds the original $L^4$ norm, and the sharp Burkholder
bound and square-function positivity hold non-vacuously. -/
theorem exists_nontrivial_sharp_burkholder_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (d : ℕ → Bool → ℝ) (v : ℕ → ℝ),
      IsProbabilityMeasure μ ∧ (∀ k < 2, StronglyMeasurable[ℱ k] (d k)) ∧
      (∀ k < 2, MemLp (d k) (ENNReal.ofReal 4) μ) ∧
      (∀ k, 0 < k → k < 2 → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0) ∧ (∀ k < 2, |v k| ≤ 1) ∧
      0 < ∫ ω, |∑ k ∈ Finset.range 2, d k ω| ^ (4 : ℝ) ∂μ ∧
      ∫ ω, |∑ k ∈ Finset.range 2, d k ω| ^ (4 : ℝ) ∂μ <
        ∫ ω, |∑ k ∈ Finset.range 2, v k * d k ω| ^ (4 : ℝ) ∂μ ∧
      ∫ ω, |∑ k ∈ Finset.range 2, v k * d k ω| ^ (4 : ℝ) ∂μ ≤
        ((burkholderPStar 4 - 1) * 1) ^ (4 : ℝ) *
          ∫ ω, |∑ k ∈ Finset.range 2, d k ω| ^ (4 : ℝ) ∂μ ∧
      0 < eLpNorm (fun ω ↦ (∑ k ∈ Finset.range 2, d k ω ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal 4) μ := by
  let q : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by constructor <;> norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false q
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs <;> [exact le_rfl; exact bot_le; omega; exact le_rfl]
      le' := fun n ↦ by split_ifs <;> [exact bot_le; exact le_top] }
  let d : ℕ → Bool → ℝ := fun k b ↦ if k = 0 then 1 else if b then 1 / 2 else -1
  let v : ℕ → ℝ := fun k ↦ if k = 0 then 1 else -1
  have hd_meas : ∀ k < 2, StronglyMeasurable[ℱ k] (d k) := fun k _ ↦ by
    rcases k with _ | _
    · exact stronglyMeasurable_const
    · change StronglyMeasurable[(⊤ : MeasurableSpace Bool)] _
      let : MeasurableSpace Bool := ⊤; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hd_lp : ∀ k < 2, MemLp (d k) (ENNReal.ofReal 4) μ := fun k _ ↦
    MemLp.of_bound (Measurable.aestronglyMeasurable fun _ _ ↦ trivial) 1
      (ae_of_all _ fun b ↦ by rcases k with _ | _ <;> cases b <;> simp [d]; norm_num)
  have hd_diff : ∀ k, 0 < k → k < 2 → μ[d k | ℱ (k - 1)] =ᵐ[μ] 0 := fun k hk0 hk2 ↦ by
    have hk1 : k = 1 := by omega
    subst hk1; change μ[d 1 | (⊥ : MeasurableSpace Bool)] =ᵐ[μ] 0
    have hint0 : ∫ b, d 1 b ∂μ = 0 := by
      dsimp [μ, q, d]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
    refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le
      (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _) (fun _ _ _ ↦ integrableOn_zero)
      (fun s hs _ ↦ by
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · rw [setIntegral_univ, setIntegral_univ, integral_zero, hint0])
      stronglyMeasurable_const.aestronglyMeasurable).symm
  have hv_bdd : ∀ k < 2, |v k| ≤ 1 := fun k _ ↦ by rcases k with _ | _ <;> simp [v]
  have hX_int : ∫ ω, |∑ k ∈ Finset.range 2, d k ω| ^ (4 : ℝ) ∂μ = 27 / 8 := by
    have hpt : ∀ b : Bool, |∑ k ∈ Finset.range 2, d k b| ^ (4 : ℝ) = if b then 81 / 16 else 0 :=
      fun b ↦ by cases b <;> simp [Finset.sum_range_succ, d]; norm_num
    simp_rw [hpt]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [q]
  have hY_int : ∫ ω, |∑ k ∈ Finset.range 2, v k * d k ω| ^ (4 : ℝ) ∂μ = 129 / 24 := by
    have hpt : ∀ b : Bool, |∑ k ∈ Finset.range 2, v k * d k b| ^ (4 : ℝ) =
        if b then 1 / 16 else 16 := fun b ↦ by
      cases b <;> simp [Finset.sum_range_succ, d, v] <;> norm_num
    simp_rw [hpt]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [q]
  have hS_pos : 0 < eLpNorm (fun ω ↦ (∑ k ∈ Finset.range 2, d k ω ^ 2) ^ (1 / 2 : ℝ))
      (ENNReal.ofReal 4) μ := by
    have hS_int : ∫ ω, |(∑ k ∈ Finset.range 2, d k ω ^ 2) ^ (1 / 2 : ℝ)| ^ (4 : ℝ) ∂μ = 19 / 8 := by
      have hpt : ∀ b : Bool, |(∑ k ∈ Finset.range 2, d k b ^ 2) ^ (1 / 2 : ℝ)| ^ (4 : ℝ) =
          if b then 25 / 16 else 4 := fun b ↦ by
        cases b <;>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, d,
            ite_true, one_ne_zero, ite_false, Bool.false_eq_true] <;>
          rw [abs_of_nonneg (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num)] <;>
          norm_num
      simp_rw [hpt]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num [q]
    rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow (by norm_num)
      (memLp_squareFunction_of_memLp (p := 4) hd_lp)] at hS_int
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, ENNReal.toReal_zero, Real.zero_rpow (by norm_num)] at hS_int; norm_num at hS_int
  refine ⟨μ, ℱ, d, v, inferInstance, hd_meas, hd_lp, hd_diff, hv_bdd,
    by rw [hX_int]; norm_num, by rw [hX_int, hY_int]; norm_num,
    integral_abs_sum_mul_rpow_le_burkholder (by norm_num) zero_le_one hd_meas hd_lp hd_diff hv_bdd,
    hS_pos⟩

end Witness

end MeasureTheory

end
