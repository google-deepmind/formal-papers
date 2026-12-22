module

public import PaperLib.Analysis.SturmLiouville.FundamentalSolutions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Goursat and Povzner–Levitan Transmutation Kernels

Construction, continuity, boundary values, and $L^2(-x, x)$ slice square-integrability of the
Goursat transmutation kernel $H(\xi, \eta)$, the Povzner–Levitan transmutation kernel
$K(x, t) = H((x + t) / 2, (x - t) / 2)$, and its spatial derivative kernel $\Gamma(x, t)$ for
regular Sturm–Liouville equations $-y'' + q(x) y = \rho^2 y$ with real-valued $q \in L^2(0, L)$.

## Main declarations

* `SturmLiouville.goursatPicard`, `SturmLiouville.goursatKernel`,
  `SturmLiouville.povznerLevitanKernel`, `SturmLiouville.povznerLevitanDerivKernel`.
* `SturmLiouville.abs_goursatPicard_le`, `SturmLiouville.abs_goursatKernel_le`,
  `SturmLiouville.continuousOn_goursatKernel`, `SturmLiouville.goursatKernel_eq`,
  `SturmLiouville.povznerLevitanKernel_diag`, `SturmLiouville.povznerLevitanKernel_antiDiag`,
  `SturmLiouville.continuousOn_povznerLevitanKernel`.
* `SturmLiouville.memLp_povznerLevitanKernel_slice`,
  `SturmLiouville.memLp_povznerLevitanDerivKernel_slice`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

/-- The $m$-th Neumann–Picard iterate $H_m(\xi, \eta)$ for the Goursat transmutation integral
equation on $\{(\xi, \eta) : \xi \ge 0,\; \eta \ge 0,\; \xi + \eta \le L\}$. -/
def goursatPicard (q : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, ξ, _ => (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..ξ, q u
  | m + 1, ξ, η =>
      ∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q m α β

@[simp] lemma goursatPicard_zero (q : ℝ → ℝ) (ξ η : ℝ) :
    goursatPicard q 0 ξ η = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..ξ, q u := rfl

@[simp] lemma goursatPicard_succ (q : ℝ → ℝ) (m : ℕ) (ξ η : ℝ) :
    goursatPicard q (m + 1) ξ η =
      ∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q m α β := rfl

/-- The Goursat transmutation kernel $H(\xi, \eta) = \sum_{m=0}^\infty H_m(\xi, \eta)$. -/
def goursatKernel (q : ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  ∑' m : ℕ, goursatPicard q m ξ η

lemma goursatKernel_def (q : ℝ → ℝ) (ξ η : ℝ) :
    goursatKernel q ξ η = ∑' m : ℕ, goursatPicard q m ξ η := rfl

/-- The Povzner–Levitan transmutation kernel
$K(x, t) = H\bigl(\frac{x + t}{2}, \frac{x - t}{2}\bigr)$ on $\{(x, t) : 0 \le x \le L,\;
|t| \le x\}$. -/
def povznerLevitanKernel (q : ℝ → ℝ) (x t : ℝ) : ℝ :=
  goursatKernel q ((x + t) / 2) ((x - t) / 2)

lemma povznerLevitanKernel_def (q : ℝ → ℝ) (x t : ℝ) :
    povznerLevitanKernel q x t = goursatKernel q ((x + t) / 2) ((x - t) / 2) := rfl

/-- The Povzner–Levitan spatial derivative kernel $\Gamma(x, t)$ defined by
$\Gamma(x, t) = \frac{1}{4} q(\frac{x+t}{2}) + \frac{1}{2}\int_0^{(x-t)/2}
q(\frac{x+t}{2}+\beta) H(\frac{x+t}{2}, \beta)\,d\beta + \frac{1}{2}\int_0^{(x+t)/2}
q(\alpha + \frac{x-t}{2}) H(\alpha, \frac{x-t}{2})\,d\alpha$. -/
def povznerLevitanDerivKernel (q : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * q ((x + t) / 2) +
    (1 / 2 : ℝ) * (∫ β in (0 : ℝ)..((x - t) / 2),
      q ((x + t) / 2 + β) * goursatKernel q ((x + t) / 2) β) +
    (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..((x + t) / 2),
      q (α + (x - t) / 2) * goursatKernel q α ((x - t) / 2))

lemma povznerLevitanDerivKernel_def (q : ℝ → ℝ) (x t : ℝ) :
    povznerLevitanDerivKernel q x t =
      (1 / 4 : ℝ) * q ((x + t) / 2) +
        (1 / 2 : ℝ) * (∫ β in (0 : ℝ)..((x - t) / 2),
          q ((x + t) / 2 + β) * goursatKernel q ((x + t) / 2) β) +
        (1 / 2 : ℝ) * (∫ α in (0 : ℝ)..((x + t) / 2),
          q (α + (x - t) / 2) * goursatKernel q α ((x - t) / 2)) := rfl

/-! ### Private $L^1$ integrability, product Fubini helpers, and Picard estimates -/

private abbrev charTriangle (L : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ L}

private lemma integrableOn_Icc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Icc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Icc_iff_integrableOn_Ioo]

private lemma intervalIntegrable_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable q volume a b := by
  have hIcc : IntegrableOn q (Icc 0 L) volume := integrableOn_Icc_of_memLp_two hq
  rw [intervalIntegrable_iff]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

private lemma intervalIntegrable_q_shift_left {q : ℝ → ℝ} {L α a b : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    (ha : α + a ∈ Icc 0 L) (hb : α + b ∈ Icc 0 L) :
    IntervalIntegrable (fun β : ℝ ↦ q (α + β)) volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ q (u + α)) volume a b := by
    have h0 := (intervalIntegrable_q hq (by simpa [add_comm] using ha)
      (by simpa [add_comm] using hb)).comp_add_right α
    simpa only [add_sub_cancel_left] using h0
  exact h1.congr_ae (Filter.Eventually.of_forall fun β ↦ by dsimp only; rw [add_comm])

private lemma integral_abs_q_shift_left_le {q : ℝ → ℝ} {L α a b : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    (hab : a ≤ b) (ha : α + a ∈ Icc 0 L) (hb : α + b ∈ Icc 0 L) :
    (∫ β in a..b, |q (α + β)|) ≤ ∫ u in (0 : ℝ)..L, |q u| := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hshift : (∫ β in a..b, |q (α + β)|) = ∫ u in (α + a)..(α + b), |q u| := by
    have h1 := intervalIntegral.integral_comp_add_right (fun u ↦ |q u|) (a := a) (b := b) α
    rw [add_comm α a, add_comm α b, ← h1]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [add_comm]
  rw [hshift]
  exact intervalIntegral.integral_mono_interval ha.1 (by linarith) hb.2
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (intervalIntegrable_q hq h0L hLL).norm

private lemma hasSum_real_pow_div_factorial (R : ℝ) :
    HasSum (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).congr_fun fun m ↦ ?_
  rfl

private lemma aestronglyMeasurable_q_ind_add {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (s₁ s₂ : Set ℝ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Icc 0 L).indicator q (p.1 + p.2))
      ((volume.restrict s₁).prod (volume.restrict s₂)) := by
  have hq_meas : AEStronglyMeasurable ((Icc 0 L).indicator q) volume :=
    ((integrableOn_Icc_of_memLp_two hq).integrable_indicator measurableSet_Icc).aestronglyMeasurable
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((volume.restrict s₁).prod (volume.restrict s₂)) volume := by
    refine ⟨(measurable_fst.add measurable_snd).aemeasurable, fun s hs0 ↦ ?_⟩
    set S := toMeasurable volume s
    have hSm : MeasurableSet S := measurableSet_toMeasurable volume s
    have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
    refine measure_mono_null (subset_toMeasurable volume s) ?_
    have hm_add : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
    rw [Measure.map_apply hm_add hSm, Measure.prod_apply (hm_add hSm)]
    have hslice : ∀ α : ℝ,
        (volume.restrict s₂) (Prod.mk α ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' S)) = 0 := by
      intro α
      have hpre : (Prod.mk α ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' S)) =
          (fun β ↦ β + α) ⁻¹' S := by
        ext β; simp [add_comm]
      rw [hpre]
      have htrans : volume ((fun β ↦ β + α) ⁻¹' S) = volume S :=
        (measurePreserving_add_right volume α).measure_preimage hSm.nullMeasurableSet
      have hle : (volume.restrict s₂) ((fun β ↦ β + α) ⁻¹' S) ≤
          volume ((fun β ↦ β + α) ⁻¹' S) := Measure.restrict_le_self _
      exact nonpos_iff_eq_zero.mp (hle.trans_eq (htrans.trans hS0))
    simp [hslice]
  exact hq_meas.comp_quasiMeasurePreserving hqmp

private lemma integrable_q_mul_kernel_rect {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    {H : ℝ → ℝ → ℝ} (hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (charTriangle L))
    {C : ℝ} (hC_nn : 0 ≤ C) (hH_bound : ∀ p ∈ charTriangle L, |H p.1 p.2| ≤ C)
    {a₁ b₁ a₂ b₂ : ℝ}
    (hrect : ∀ α ∈ Ioc a₁ b₁, ∀ β ∈ Ioc a₂ b₂, (α, β) ∈ charTriangle L) :
    Integrable (fun p : ℝ × ℝ ↦ q (p.1 + p.2) * H p.1 p.2)
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
  let μ : Measure ℝ := volume.restrict (Ioc a₁ b₁)
  let ν : Measure ℝ := volume.restrict (Ioc a₂ b₂)
  have hfin_μ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hfin_ν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let q₀ : ℝ → ℝ := (Icc 0 L).indicator q
  have hq₀_int : Integrable q₀ volume :=
    (integrableOn_Icc_of_memLp_two hq).integrable_indicator measurableSet_Icc
  have hq₀_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2)) (μ.prod ν) :=
    aestronglyMeasurable_q_ind_add hq (Ioc a₁ b₁) (Ioc a₂ b₂)
  have hH_prod : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) :=
    hH_cont.mono fun p hp ↦ hrect p.1 hp.1 p.2 hp.2
  have hH_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H p.1 p.2) (μ.prod ν) := by
    rw [Measure.prod_restrict]
    exact hH_prod.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖q₀ (p.1 + p.2)‖ * C) (μ.prod ν) := by
    rw [integrable_prod_iff (hq₀_prod.norm.mul_const C)]
    refine ⟨Filter.Eventually.of_forall fun α ↦
      ((hq₀_int.comp_add_left α).norm.mul_const C).restrict, ?_⟩
    have hconst_bound : ∀ α ∈ Ioc a₁ b₁,
        (∫ β, ‖‖q₀ (α + β)‖ * C‖ ∂ν) ≤ (∫ u, ‖q₀ u‖) * C := by
      intro α _
      rw [integral_congr_ae (Filter.Eventually.of_forall fun β ↦
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hC_nn))]
      rw [integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ hC_nn
      have h1 : (∫ β, ‖q₀ (α + β)‖ ∂ν) ≤ ∫ β, ‖q₀ (α + β)‖ :=
        setIntegral_le_integral (hq₀_int.comp_add_left α).norm
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      have h2 : (∫ β, ‖q₀ (α + β)‖) = ∫ u, ‖q₀ u‖ := by
        simpa [add_comm] using integral_add_right_eq_self (fun u ↦ ‖q₀ u‖) α
      exact h1.trans_eq h2
    refine Integrable.mono' (integrable_const ((∫ u, ‖q₀ u‖) * C)) ?_ ?_
    · exact (hq₀_prod.norm.mul_const C).norm.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hconst_bound α hα
  have hprod_q₀ : Integrable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * H p.1 p.2) (μ.prod ν) := by
    refine hdom.mono' (hq₀_prod.mul hH_meas) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hH_bound p (hrect p.1 hp.1 p.2 hp.2)) (norm_nonneg _)
  refine hprod_q₀.congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  have hmem := hrect p.1 hp.1 p.2 hp.2
  have hsum_mem : p.1 + p.2 ∈ Icc 0 L := ⟨by linarith [hmem.1, hmem.2.1], hmem.2.2⟩
  simp [q₀, hsum_mem]

private lemma goursatPicard_continuous_and_bound {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ goursatPicard q m p.1 p.2) (charTriangle L) ∧
    ∀ {ξ η : ℝ}, 0 ≤ ξ → 0 ≤ η → ξ + η ≤ L →
      |goursatPicard q m ξ η| ≤
        (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..L, |q u|) *
          (((∫ u in (0 : ℝ)..L, |q u|) * ξ) ^ m / (m.factorial : ℝ)) := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hq_int : IntervalIntegrable q volume 0 L := intervalIntegrable_q hq h0L hLL
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hac := hq_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      have hcont_int : ContinuousOn (fun ξ : ℝ ↦ ∫ u in (0 : ℝ)..ξ, q u) (Icc 0 L) := by
        rw [← uIcc_of_le hL.le]; exact hac.continuousOn
      have hfst : MapsTo Prod.fst (charTriangle L) (Icc 0 L) :=
        fun p hp ↦ ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩
      refine ContinuousOn.congr
        ((continuousOn_const (c := (1 / 2 : ℝ))).mul (hcont_int.comp continuousOn_fst hfst)) ?_
      intro p _
      simp [goursatPicard_zero]
    · intro ξ η hξ hη hξη
      have hξL : ξ ≤ L := by linarith
      rw [goursatPicard_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |∫ u in (0 : ℝ)..ξ, q u|
          ≤ ∫ u in (0 : ℝ)..ξ, |q u| := intervalIntegral.abs_integral_le_integral_abs hξ
        _ ≤ M₁ := intervalIntegral.integral_mono_interval le_rfl hξ hξL
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hq_int.norm
  | succ m ih =>
    rcases ih with ⟨hm_cont, hm_bound⟩
    let C_m : ℝ := (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ))
    have hCm_nn : 0 ≤ C_m := by dsimp [C_m]; positivity
    have hm_unif : ∀ p ∈ charTriangle L, |goursatPicard q m p.1 p.2| ≤ C_m := by
      intro p hp
      have hp1L : p.1 ≤ L := by linarith [hp.2.1, hp.2.2]
      have hM₁p : 0 ≤ M₁ * p.1 := mul_nonneg hM₁_nn hp.1
      calc |goursatPicard q m p.1 p.2|
          ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * p.1) ^ m / (m.factorial : ℝ)) :=
            hm_bound hp.1 hp.2.1 hp.2.2
        _ ≤ C_m := by dsimp [C_m]; gcongr
    have h_inner_int_β : ∀ {α a b : ℝ}, 0 ≤ α → 0 ≤ a → a ≤ b → α + b ≤ L →
        IntervalIntegrable (fun β ↦ q (α + β) * goursatPicard q m α β) volume a b := by
      intro α a b hα ha hab hαb
      have haL : α + a ∈ Icc 0 L := ⟨by linarith, by linarith⟩
      have hbL : α + b ∈ Icc 0 L := ⟨by linarith, hαb⟩
      refine (intervalIntegrable_q_shift_left hq haL hbL).mul_continuousOn ?_
      refine hm_cont.comp (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ?_
      rw [uIcc_of_le hab] at hβ
      dsimp only [id_eq]
      exact ⟨hα, ha.trans hβ.1, by linarith [hβ.2]⟩
    have h_inner_bound : ∀ {α a b : ℝ}, 0 ≤ α → 0 ≤ a → a ≤ b → α + b ≤ L →
        |∫ β in a..b, q (α + β) * goursatPicard q m α β| ≤ M₁ * C_m := by
      intro α a b hα ha hab hαb
      have haL : α + a ∈ Icc 0 L := ⟨by linarith, by linarith⟩
      have hbL : α + b ∈ Icc 0 L := ⟨by linarith, hαb⟩
      have hq_β := intervalIntegrable_q_shift_left hq haL hbL
      have hint_β := h_inner_int_β hα ha hab hαb
      calc |∫ β in a..b, q (α + β) * goursatPicard q m α β|
          ≤ ∫ β in a..b, |q (α + β) * goursatPicard q m α β| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ β in a..b, |q (α + β)| * C_m := by
            refine intervalIntegral.integral_mono_on hab hint_β.abs (hq_β.norm.mul_const C_m) ?_
            intro β hβ
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (hm_unif (α, β) ⟨hα, ha.trans hβ.1, by linarith [hβ.2]⟩) (abs_nonneg _)
        _ = (∫ β in a..b, |q (α + β)|) * C_m := intervalIntegral.integral_mul_const _ _
        _ ≤ M₁ * C_m :=
            mul_le_mul_of_nonneg_right
              (integral_abs_q_shift_left_le hL hq hab haL hbL) hCm_nn
    have h_outer_int : ∀ {ξ a b : ℝ}, 0 ≤ ξ → 0 ≤ a → a ≤ b → ξ + b ≤ L →
        IntervalIntegrable (fun α ↦ ∫ β in a..b, q (α + β) * goursatPicard q m α β) volume 0 ξ := by
      intro ξ a b hξ ha hab hξb
      have hprod := integrable_q_mul_kernel_rect (a₁ := 0) (b₁ := ξ) (a₂ := a) (b₂ := b)
        hq hm_cont hCm_nn hm_unif
        fun α hα β hβ ↦ ⟨hα.1.le, ha.trans hβ.1.le, by linarith [hα.2, hβ.2]⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξ]
      refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun α ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le hab]
    refine ⟨?_, ?_⟩
    · rw [Metric.continuousOn_iff]
      intro p₁ hp₁ ε hε
      rcases p₁ with ⟨ξ₁, η₁⟩
      rcases hp₁ with ⟨hξ₁, hη₁, hξη₁⟩
      dsimp only at hξ₁ hη₁ hξη₁
      let K_lip : ℝ := 2 * (M₁ * C_m) + 1
      have hK_pos : 0 < K_lip := by dsimp [K_lip]; positivity
      refine ⟨ε / K_lip, div_pos hε hK_pos, fun p₂ hp₂ hdist ↦ ?_⟩
      rcases p₂ with ⟨ξ₂, η₂⟩
      rcases hp₂ with ⟨hξ₂, hη₂, hξη₂⟩
      dsimp only at hξ₂ hη₂ hξη₂ ⊢
      let ξ₀ : ℝ := min ξ₁ ξ₂
      have hξ₀_nn : 0 ≤ ξ₀ := le_min hξ₁ hξ₂
      have hξ₀_le₁ : ξ₀ ≤ ξ₁ := min_le_left _ _
      have hξ₀_le₂ : ξ₀ ≤ ξ₂ := min_le_right _ _
      have hξ₀η₁ : ξ₀ + η₁ ≤ L := by linarith
      have hξ₀η₂ : ξ₀ + η₂ ≤ L := by linarith
      have hdiff1 : |goursatPicard q (m + 1) ξ₂ η₂ - goursatPicard q (m + 1) ξ₀ η₂| ≤
          M₁ * C_m * (ξ₂ - ξ₀) := by
        simp only [goursatPicard_succ]
        rw [intervalIntegral.integral_interval_sub_left (a := 0) (b := ξ₂) (c := ξ₀)
          (h_outer_int hξ₂ le_rfl hη₂ hξη₂) (h_outer_int hξ₀_nn le_rfl hη₂ hξ₀η₂)]
        calc |∫ α in ξ₀..ξ₂, ∫ β in (0 : ℝ)..η₂, q (α + β) * goursatPicard q m α β|
            ≤ ∫ α in ξ₀..ξ₂, |∫ β in (0 : ℝ)..η₂, q (α + β) * goursatPicard q m α β| :=
              intervalIntegral.abs_integral_le_integral_abs hξ₀_le₂
          _ ≤ ∫ _ in ξ₀..ξ₂, M₁ * C_m := by
              refine intervalIntegral.integral_mono_on hξ₀_le₂
                ((h_outer_int hξ₂ le_rfl hη₂ hξη₂).mono_set
                  (uIcc_subset_uIcc (mem_uIcc_of_le hξ₀_nn hξ₀_le₂) right_mem_uIcc)).abs
                intervalIntegrable_const fun α hα ↦ ?_
              exact h_inner_bound (hξ₀_nn.trans hα.1) le_rfl hη₂ (by linarith [hα.2])
          _ = M₁ * C_m * (ξ₂ - ξ₀) := by
              simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hdiff2 : |goursatPicard q (m + 1) ξ₁ η₁ - goursatPicard q (m + 1) ξ₀ η₁| ≤
          M₁ * C_m * (ξ₁ - ξ₀) := by
        simp only [goursatPicard_succ]
        rw [intervalIntegral.integral_interval_sub_left (a := 0) (b := ξ₁) (c := ξ₀)
          (h_outer_int hξ₁ le_rfl hη₁ hξη₁) (h_outer_int hξ₀_nn le_rfl hη₁ hξ₀η₁)]
        calc |∫ α in ξ₀..ξ₁, ∫ β in (0 : ℝ)..η₁, q (α + β) * goursatPicard q m α β|
            ≤ ∫ α in ξ₀..ξ₁, |∫ β in (0 : ℝ)..η₁, q (α + β) * goursatPicard q m α β| :=
              intervalIntegral.abs_integral_le_integral_abs hξ₀_le₁
          _ ≤ ∫ _ in ξ₀..ξ₁, M₁ * C_m := by
              refine intervalIntegral.integral_mono_on hξ₀_le₁
                ((h_outer_int hξ₁ le_rfl hη₁ hξη₁).mono_set
                  (uIcc_subset_uIcc (mem_uIcc_of_le hξ₀_nn hξ₀_le₁) right_mem_uIcc)).abs
                intervalIntegrable_const fun α hα ↦ ?_
              exact h_inner_bound (hξ₀_nn.trans hα.1) le_rfl hη₁ (by linarith [hα.2])
          _ = M₁ * C_m * (ξ₁ - ξ₀) := by
              simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hdiff3_aux : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → ξ₀ + b ≤ L →
          |goursatPicard q (m + 1) ξ₀ b - goursatPicard q (m + 1) ξ₀ a| ≤
            M₁ * C_m * (b - a) := by
        intro a b ha hab hξ₀b
        simp only [goursatPicard_succ]
        rw [← intervalIntegral.integral_sub
          (h_outer_int hξ₀_nn le_rfl (ha.trans hab) hξ₀b)
          (h_outer_int hξ₀_nn le_rfl ha (by linarith))]
        have hcongr : (∫ α in (0 : ℝ)..ξ₀,
            ((∫ β in (0 : ℝ)..b, q (α + β) * goursatPicard q m α β) -
              ∫ β in (0 : ℝ)..a, q (α + β) * goursatPicard q m α β)) =
            ∫ α in (0 : ℝ)..ξ₀, ∫ β in a..b, q (α + β) * goursatPicard q m α β := by
          refine intervalIntegral.integral_congr fun α hα ↦ ?_
          rw [uIcc_of_le hξ₀_nn] at hα
          exact intervalIntegral.integral_interval_sub_left (a := 0) (b := b) (c := a)
            (h_inner_int_β hα.1 le_rfl (ha.trans hab) (by linarith [hα.2]))
            (h_inner_int_β hα.1 le_rfl ha (by linarith [hα.2]))
        rw [hcongr]
        have hprod := integrable_q_mul_kernel_rect (a₁ := 0) (b₁ := ξ₀) (a₂ := a) (b₂ := b)
          hq hm_cont hCm_nn hm_unif
          fun α hα β hβ ↦ ⟨hα.1.le, ha.trans hβ.1.le, by linarith [hα.2, hβ.2]⟩
        rw [intervalIntegral.integral_of_le hξ₀_nn]
        have hswap : (∫ α in Ioc 0 ξ₀, ∫ β in a..b, q (α + β) * goursatPicard q m α β) =
            ∫ β in Ioc a b, ∫ α in (0 : ℝ)..ξ₀, q (α + β) * goursatPicard q m α β := by
          have hs := MeasureTheory.integral_integral_swap
            (f := fun α β ↦ q (α + β) * goursatPicard q m α β) hprod
          simpa only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hξ₀_nn]
            using hs
        rw [hswap, ← intervalIntegral.integral_of_le hab]
        calc |∫ β in a..b, ∫ α in (0 : ℝ)..ξ₀, q (α + β) * goursatPicard q m α β|
            ≤ ∫ β in a..b, |∫ α in (0 : ℝ)..ξ₀, q (α + β) * goursatPicard q m α β| :=
              intervalIntegral.abs_integral_le_integral_abs hab
          _ ≤ ∫ _ in a..b, M₁ * C_m := by
              have hint_β : IntervalIntegrable
                  (fun β ↦ ∫ α in (0 : ℝ)..ξ₀, q (α + β) * goursatPicard q m α β) volume a b := by
                rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
                refine hprod.integral_prod_right.congr (Filter.Eventually.of_forall fun β ↦ ?_)
                dsimp only
                rw [intervalIntegral.integral_of_le hξ₀_nn]
              refine intervalIntegral.integral_mono_on hab hint_β.abs intervalIntegrable_const
                fun β hβ ↦ ?_
              have hcongr_comm : (∫ α in (0 : ℝ)..ξ₀, q (α + β) * goursatPicard q m α β) =
                  ∫ α in (0 : ℝ)..ξ₀, q (β + α) * goursatPicard q m α β :=
                intervalIntegral.integral_congr fun α _ ↦ by rw [add_comm α β]
              rw [hcongr_comm]
              have hβL : β + 0 ∈ Icc 0 L := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
              have hβξ₀ : β + ξ₀ ∈ Icc 0 L := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
              have hint_α : IntervalIntegrable
                  (fun α ↦ q (β + α) * goursatPicard q m α β) volume 0 ξ₀ := by
                refine (intervalIntegrable_q_shift_left hq hβL hβξ₀).mul_continuousOn ?_
                refine hm_cont.comp (continuousOn_id.prodMk continuousOn_const) fun α hα ↦ ?_
                rw [uIcc_of_le hξ₀_nn] at hα
                dsimp only [id_eq]
                exact ⟨hα.1, ha.trans hβ.1, by linarith [hα.2, hβ.2]⟩
              calc |∫ α in (0 : ℝ)..ξ₀, q (β + α) * goursatPicard q m α β|
                  ≤ ∫ α in (0 : ℝ)..ξ₀, |q (β + α) * goursatPicard q m α β| :=
                    intervalIntegral.abs_integral_le_integral_abs hξ₀_nn
                _ ≤ ∫ α in (0 : ℝ)..ξ₀, |q (β + α)| * C_m := by
                    refine intervalIntegral.integral_mono_on hξ₀_nn hint_α.abs
                      ((intervalIntegrable_q_shift_left hq hβL hβξ₀).norm.mul_const C_m)
                      fun α hα ↦ ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      (hm_unif (α, β) ⟨hα.1, ha.trans hβ.1, by linarith [hα.2, hβ.2]⟩)
                      (abs_nonneg _)
                _ = (∫ α in (0 : ℝ)..ξ₀, |q (β + α)|) * C_m :=
                    intervalIntegral.integral_mul_const _ _
                _ ≤ M₁ * C_m :=
                    mul_le_mul_of_nonneg_right
                      (integral_abs_q_shift_left_le hL hq hξ₀_nn hβL hβξ₀) hCm_nn
          _ = M₁ * C_m * (b - a) := by
              simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hdiff3 : |goursatPicard q (m + 1) ξ₀ η₂ - goursatPicard q (m + 1) ξ₀ η₁| ≤
          M₁ * C_m * |η₂ - η₁| := by
        rcases le_total η₁ η₂ with hη₁₂ | hη₂₁
        · rw [abs_of_nonneg (sub_nonneg.mpr hη₁₂)]
          exact hdiff3_aux hη₁ hη₁₂ hξ₀η₂
        · rw [abs_sub_comm (goursatPicard q (m + 1) ξ₀ η₂),
            abs_of_nonpos (sub_nonpos.mpr hη₂₁), neg_sub]
          exact hdiff3_aux hη₂ hη₂₁ hξ₀η₁
      have hξ_sum : (ξ₂ - ξ₀) + (ξ₁ - ξ₀) = |ξ₂ - ξ₁| := by
        dsimp [ξ₀]
        rcases le_total ξ₁ ξ₂ with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]
      have hξ_dist : |ξ₂ - ξ₁| ≤ dist (ξ₂, η₂) (ξ₁, η₁) :=
        (Real.dist_eq ξ₂ ξ₁).symm.trans_le (le_max_left _ _)
      have hη_dist : |η₂ - η₁| ≤ dist (ξ₂, η₂) (ξ₁, η₁) :=
        (Real.dist_eq η₂ η₁).symm.trans_le (le_max_right _ _)
      have htri : dist (goursatPicard q (m + 1) ξ₂ η₂) (goursatPicard q (m + 1) ξ₁ η₁) ≤
          2 * (M₁ * C_m) * dist (ξ₂, η₂) (ξ₁, η₁) := by
        rw [Real.dist_eq]
        have hdecomp : goursatPicard q (m + 1) ξ₂ η₂ - goursatPicard q (m + 1) ξ₁ η₁ =
            (goursatPicard q (m + 1) ξ₂ η₂ - goursatPicard q (m + 1) ξ₀ η₂) -
              (goursatPicard q (m + 1) ξ₁ η₁ - goursatPicard q (m + 1) ξ₀ η₁) +
              (goursatPicard q (m + 1) ξ₀ η₂ - goursatPicard q (m + 1) ξ₀ η₁) := by ring
        calc |goursatPicard q (m + 1) ξ₂ η₂ - goursatPicard q (m + 1) ξ₁ η₁|
            ≤ |goursatPicard q (m + 1) ξ₂ η₂ - goursatPicard q (m + 1) ξ₀ η₂| +
                |goursatPicard q (m + 1) ξ₁ η₁ - goursatPicard q (m + 1) ξ₀ η₁| +
                |goursatPicard q (m + 1) ξ₀ η₂ - goursatPicard q (m + 1) ξ₀ η₁| := by
              rw [hdecomp]
              exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
          _ ≤ M₁ * C_m * (ξ₂ - ξ₀) + M₁ * C_m * (ξ₁ - ξ₀) + M₁ * C_m * |η₂ - η₁| :=
              add_le_add (add_le_add hdiff1 hdiff2) hdiff3
          _ = M₁ * C_m * (|ξ₂ - ξ₁| + |η₂ - η₁|) := by
              linear_combination M₁ * C_m * hξ_sum
          _ ≤ M₁ * C_m * (dist (ξ₂, η₂) (ξ₁, η₁) + dist (ξ₂, η₂) (ξ₁, η₁)) := by
              gcongr
          _ = 2 * (M₁ * C_m) * dist (ξ₂, η₂) (ξ₁, η₁) := by ring
      calc dist (goursatPicard q (m + 1) ξ₂ η₂) (goursatPicard q (m + 1) ξ₁ η₁)
          ≤ 2 * (M₁ * C_m) * dist (ξ₂, η₂) (ξ₁, η₁) := htri
        _ ≤ K_lip * dist (ξ₂, η₂) (ξ₁, η₁) := by
            gcongr; dsimp [K_lip]; linarith
        _ < K_lip * (ε / K_lip) := mul_lt_mul_of_pos_left hdist hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    · intro ξ η hξ hη hξη
      rw [goursatPicard_succ]
      have hξL : ξ ≤ L := by linarith
      have hint_α := h_outer_int hξ le_rfl hη hξη
      have h_inner_m : ∀ α ∈ Icc 0 ξ,
          |∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q m α β| ≤
            M₁ * ((1 / 2 : ℝ) * M₁ * ((M₁ * α) ^ m / (m.factorial : ℝ))) := by
        intro α hα
        have hαL : α + 0 ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
        have hαηL : α + η ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
        have hq_β := intervalIntegrable_q_shift_left hq hαL hαηL
        have hint_β := h_inner_int_β hα.1 le_rfl hη (by linarith [hα.2])
        let B_α : ℝ := (1 / 2 : ℝ) * M₁ * ((M₁ * α) ^ m / (m.factorial : ℝ))
        have hB_nn : 0 ≤ B_α := by
          dsimp [B_α]
          exact mul_nonneg (mul_nonneg (by norm_num) hM₁_nn)
            (div_nonneg (pow_nonneg (mul_nonneg hM₁_nn hα.1) _) (Nat.cast_nonneg _))
        calc |∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q m α β|
            ≤ ∫ β in (0 : ℝ)..η, |q (α + β) * goursatPicard q m α β| :=
              intervalIntegral.abs_integral_le_integral_abs hη
          _ ≤ ∫ β in (0 : ℝ)..η, |q (α + β)| * B_α := by
              refine intervalIntegral.integral_mono_on hη hint_β.abs (hq_β.norm.mul_const B_α)
                fun β hβ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (hm_bound hα.1 hβ.1 (by linarith [hα.2, hβ.2])) (abs_nonneg _)
          _ = (∫ β in (0 : ℝ)..η, |q (α + β)|) * B_α := intervalIntegral.integral_mul_const _ _
          _ ≤ M₁ * B_α :=
              mul_le_mul_of_nonneg_right
                (integral_abs_q_shift_left_le hL hq hη hαL hαηL) hB_nn
      have hpow_int : IntervalIntegrable
          (fun α : ℝ ↦ M₁ * ((1 / 2 : ℝ) * M₁ * ((M₁ * α) ^ m / (m.factorial : ℝ))))
          volume 0 ξ :=
        (((((continuous_id.const_mul M₁).pow m).div_const _).const_mul _).const_mul
          _).intervalIntegrable 0 ξ
      have hcongr_pow : (∫ α in (0 : ℝ)..ξ,
          M₁ * ((1 / 2 : ℝ) * M₁ * ((M₁ * α) ^ m / (m.factorial : ℝ)))) =
          ∫ α in (0 : ℝ)..ξ,
            ((1 / 2 : ℝ) * M₁ * (M₁ ^ (m + 1) / (m.factorial : ℝ))) * α ^ m := by
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        rw [mul_pow, pow_succ]; ring
      calc |∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q m α β|
          ≤ ∫ α in (0 : ℝ)..ξ, |∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q m α β| :=
            intervalIntegral.abs_integral_le_integral_abs hξ
        _ ≤ ∫ α in (0 : ℝ)..ξ, M₁ * ((1 / 2 : ℝ) * M₁ * ((M₁ * α) ^ m / (m.factorial : ℝ))) :=
            intervalIntegral.integral_mono_on hξ hint_α.abs hpow_int h_inner_m
        _ = (1 / 2 : ℝ) * M₁ * (M₁ ^ (m + 1) / (m.factorial : ℝ)) * ∫ α in (0 : ℝ)..ξ, α ^ m := by
            rw [hcongr_pow, intervalIntegral.integral_const_mul]
        _ = (1 / 2 : ℝ) * M₁ * (M₁ ^ (m + 1) / (m.factorial : ℝ)) *
              (ξ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
            rw [integral_pow]; simp
        _ = (1 / 2 : ℝ) * M₁ * ((M₁ * ξ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
            rw [Nat.factorial_succ, mul_pow]; push_cast; field_simp

/-- Factorial bound on the $m$-th Goursat Neumann–Picard iterate on
$\{(\xi, \eta) : 0 \le \xi,\; 0 \le \eta,\; \xi + \eta \le L\}$. -/
theorem abs_goursatPicard_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (m : ℕ)
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) (hξη : ξ + η ≤ L) :
    |goursatPicard q m ξ η| ≤
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..L, |q u|) *
        (((∫ u in (0 : ℝ)..L, |q u|) * ξ) ^ m / (m.factorial : ℝ)) :=
  (goursatPicard_continuous_and_bound hL hq m).2 hξ hη hξη

/-- Uniform exponential bound on the Goursat transmutation kernel $H(\xi, \eta)$ on
$\{(\xi, \eta) : 0 \le \xi,\; 0 \le \eta,\; \xi + \eta \le L\}$. -/
theorem abs_goursatKernel_le {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) (hξη : ξ + η ≤ L) :
    |goursatKernel q ξ η| ≤
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..L, |q u|) *
        Real.exp ((∫ u in (0 : ℝ)..L, |q u|) * L) := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  have hξL : ξ ≤ L := by linarith
  have hsum : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)))
      ((1 / 2 : ℝ) * M₁ * Real.exp (M₁ * L)) :=
    (hasSum_real_pow_div_factorial (M₁ * L)).mul_left ((1 / 2 : ℝ) * M₁)
  have hterm : ∀ m : ℕ, |goursatPicard q m ξ η| ≤
      (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) := fun m ↦ by
    have hM₁ξ : 0 ≤ M₁ * ξ := mul_nonneg hM₁_nn hξ
    calc |goursatPicard q m ξ η|
        ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * ξ) ^ m / (m.factorial : ℝ)) :=
          abs_goursatPicard_le hL hq m hξ hη hξη
      _ ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) := by gcongr
  have hsum_abs : Summable (fun m : ℕ ↦ ‖goursatPicard q m ξ η‖) :=
    hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [goursatKernel_def]
  exact (norm_tsum_le_tsum_norm hsum_abs).trans
    ((hsum_abs.tsum_le_tsum hterm hsum.summable).trans_eq hsum.tsum_eq)

private lemma tendstoUniformlyOn_goursatPicard {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range N, goursatPicard q m p.1 p.2)
      (fun p : ℝ × ℝ ↦ goursatKernel q p.1 p.2) atTop (charTriangle L) := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  have hsum : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ))) :=
    ((hasSum_real_pow_div_factorial (M₁ * L)).mul_left ((1 / 2 : ℝ) * M₁)).summable
  have hterm : ∀ m : ℕ, ∀ p ∈ charTriangle L,
      ‖goursatPicard q m p.1 p.2‖ ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) := by
    intro m p hp
    have hp1L : p.1 ≤ L := by linarith [hp.2.1, hp.2.2]
    have hM₁p : 0 ≤ M₁ * p.1 := mul_nonneg hM₁_nn hp.1
    rw [Real.norm_eq_abs]
    calc |goursatPicard q m p.1 p.2|
        ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * p.1) ^ m / (m.factorial : ℝ)) :=
          abs_goursatPicard_le hL hq m hp.1 hp.2.1 hp.2.2
      _ ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) := by gcongr
  have hu_finset := tendstoUniformlyOn_tsum hsum hterm
  rw [Metric.tendstoUniformlyOn_iff] at hu_finset ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hu_finset ε hε)
  rw [eventually_atTop]
  obtain ⟨N₀, hN₀⟩ := Finset.exists_nat_subset_range s₀
  refine ⟨N₀, fun N hN p hp ↦ ?_⟩
  simpa [goursatKernel_def] using hs₀ (Finset.range N) (hN₀.trans (Finset.range_mono hN)) p hp

/-- Continuity of the Goursat transmutation kernel $H(\xi, \eta)$ on
$\{(\xi, \eta) : 0 \le \xi,\; 0 \le \eta,\; \xi + \eta \le L\}$. -/
theorem continuousOn_goursatKernel {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernel q p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ L} := by
  have hcont_fin : ∀ N : ℕ,
      ContinuousOn (fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range N, goursatPicard q m p.1 p.2)
        (charTriangle L) := by
    intro N
    induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      have hrew : (fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range (N + 1), goursatPicard q m p.1 p.2) =
          fun p : ℝ × ℝ ↦ (∑ m ∈ Finset.range N, goursatPicard q m p.1 p.2) +
            goursatPicard q N p.1 p.2 := by
        ext p; exact Finset.sum_range_succ _ N
      rw [hrew]
      exact ih.add (goursatPicard_continuous_and_bound hL hq N).1
  exact (tendstoUniformlyOn_goursatPicard hL hq).continuousOn
    (Filter.Eventually.of_forall hcont_fin).frequently

/-- Goursat Volterra integral equation
$H(\xi, \eta) = \frac{1}{2}\int_0^\xi q(u)\,du +
\int_0^\xi\int_0^\eta q(\alpha+\beta) H(\alpha,\beta)\,d\beta\,d\alpha$. -/
theorem goursatKernel_eq {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η) (hξη : ξ + η ≤ L) :
    goursatKernel q ξ η =
      (1 / 2 : ℝ) * (∫ u in (0 : ℝ)..ξ, q u) +
        ∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatKernel q α β := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  let C_H : ℝ := (1 / 2 : ℝ) * M₁ * Real.exp (M₁ * L)
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  have hsum_u : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ))) :=
    ((hasSum_real_pow_div_factorial (M₁ * L)).mul_left ((1 / 2 : ℝ) * M₁)).summable
  have hterm_le : ∀ m : ℕ, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ L →
      |goursatPicard q m α β| ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) := by
    intro m α β hα hβ hαβ
    have hαL : α ≤ L := by linarith
    have hM₁α : 0 ≤ M₁ * α := mul_nonneg hM₁_nn hα
    calc |goursatPicard q m α β|
        ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * α) ^ m / (m.factorial : ℝ)) :=
          abs_goursatPicard_le hL hq m hα hβ hαβ
      _ ≤ (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) := by gcongr
  have hsummable_ξη : Summable (fun m : ℕ ↦ goursatPicard q m ξ η) :=
    (hsum_u.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ hterm_le m ξ η hξ hη hξη).of_abs
  rw [goursatKernel_def, hsummable_ξη.tsum_eq_zero_add, goursatPicard_zero]
  congr 1
  have hunif := tendstoUniformlyOn_goursatPicard hL hq
  have hcont_fin : ∀ N : ℕ,
      ContinuousOn (fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range N, goursatPicard q m p.1 p.2)
        (charTriangle L) := by
    intro N
    induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      have hrew : (fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range (N + 1), goursatPicard q m p.1 p.2) =
          fun p : ℝ × ℝ ↦ (∑ m ∈ Finset.range N, goursatPicard q m p.1 p.2) +
            goursatPicard q N p.1 p.2 := by
        ext p; exact Finset.sum_range_succ _ N
      rw [hrew]; exact ih.add (goursatPicard_continuous_and_bound hL hq N).1
  have hpart_le : ∀ N : ℕ, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ L →
      |∑ m ∈ Finset.range N, goursatPicard q m α β| ≤ C_H := by
    intro N α β hα hβ hαβ
    calc |∑ m ∈ Finset.range N, goursatPicard q m α β|
        ≤ ∑ m ∈ Finset.range N, |goursatPicard q m α β| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ)) :=
          Finset.sum_le_sum fun m _ ↦ hterm_le m α β hα hβ hαβ
      _ ≤ C_H :=
          (hsum_u.sum_le_tsum (Finset.range N) (fun m _ ↦ by positivity)).trans_eq
            (((hasSum_real_pow_div_factorial (M₁ * L)).mul_left ((1 / 2 : ℝ) * M₁)).tsum_eq)
  have hinner_tendsto : ∀ α ∈ Ioc 0 ξ,
      Tendsto (fun N : ℕ ↦
          ∫ β in (0 : ℝ)..η, q (α + β) * ∑ m ∈ Finset.range N, goursatPicard q m α β)
        atTop (nhds (∫ β in (0 : ℝ)..η, q (α + β) * goursatKernel q α β)) := by
    intro α hα
    have hαL : α + 0 ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hαηL : α + η ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hq_β := intervalIntegrable_q_shift_left hq hαL hαηL
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun β ↦ |q (α + β)| * C_H) ?_ ?_ (hq_β.norm.mul_const C_H) ?_
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      have hcont_β : ContinuousOn (fun β ↦ ∑ m ∈ Finset.range N, goursatPicard q m α β)
          (Icc 0 η) := by
        refine (hcont_fin N).comp (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ?_
        dsimp only [id_eq]
        exact ⟨hα.1.le, hβ.1, by linarith [hα.2, hβ.2]⟩
      rw [uIoc_of_le hη]
      exact (hq_β.mul_continuousOn (hcont_β.mono (by rw [uIcc_of_le hη]))).1.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      filter_upwards with β hβ
      rw [uIoc_of_le hη] at hβ
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (hpart_le N α β hα.1.le hβ.1.le (by linarith [hα.2, hβ.2])) (abs_nonneg _)
    · filter_upwards with β hβ
      rw [uIoc_of_le hη] at hβ
      exact tendsto_const_nhds.mul
        (hunif.tendsto_at (x := (α, β)) ⟨hα.1.le, hβ.1.le, by linarith [hα.2, hβ.2]⟩)
  have houter_tendsto :
      Tendsto (fun N : ℕ ↦
          ∫ α in (0 : ℝ)..ξ,
            ∫ β in (0 : ℝ)..η, q (α + β) * ∑ m ∈ Finset.range N, goursatPicard q m α β)
        atTop (nhds (∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatKernel q α β)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ M₁ * C_H) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      have hprod := integrable_q_mul_kernel_rect (a₁ := 0) (b₁ := ξ) (a₂ := 0) (b₂ := η)
        (H := fun α β ↦ ∑ m ∈ Finset.range N, goursatPicard q m α β)
        hq (hcont_fin N) hCH_nn (fun p hp ↦ hpart_le N p.1 p.2 hp.1 hp.2.1 hp.2.2)
        fun α hα β hβ ↦ ⟨hα.1.le, hβ.1.le, by linarith [hα.2, hβ.2]⟩
      have hint_α : IntervalIntegrable
          (fun α ↦ ∫ β in (0 : ℝ)..η, q (α + β) * ∑ m ∈ Finset.range N, goursatPicard q m α β)
          volume 0 ξ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξ]
        refine hprod.integral_prod_left.congr (Filter.Eventually.of_forall fun α ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hη]
      rw [uIoc_of_le hξ]
      exact hint_α.1.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      filter_upwards with α hα
      rw [uIoc_of_le hξ] at hα
      rw [Real.norm_eq_abs]
      have hαL : α + 0 ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hαηL : α + η ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hq_β := intervalIntegrable_q_shift_left hq hαL hαηL
      have hcont_β : ContinuousOn (fun β ↦ ∑ m ∈ Finset.range N, goursatPicard q m α β)
          (Icc 0 η) := by
        refine (hcont_fin N).comp (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ?_
        dsimp only [id_eq]
        exact ⟨hα.1.le, hβ.1, by linarith [hα.2, hβ.2]⟩
      have hint_β := hq_β.mul_continuousOn (hcont_β.mono (by rw [uIcc_of_le hη]))
      calc |∫ β in (0 : ℝ)..η, q (α + β) * ∑ m ∈ Finset.range N, goursatPicard q m α β|
          ≤ ∫ β in (0 : ℝ)..η, |q (α + β) * ∑ m ∈ Finset.range N, goursatPicard q m α β| :=
            intervalIntegral.abs_integral_le_integral_abs hη
        _ ≤ ∫ β in (0 : ℝ)..η, |q (α + β)| * C_H := by
            refine intervalIntegral.integral_mono_on hη hint_β.abs (hq_β.norm.mul_const C_H)
              fun β hβ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (hpart_le N α β hα.1.le hβ.1 (by linarith [hα.2, hβ.2])) (abs_nonneg _)
        _ = (∫ β in (0 : ℝ)..η, |q (α + β)|) * C_H := intervalIntegral.integral_mul_const _ _
        _ ≤ M₁ * C_H :=
            mul_le_mul_of_nonneg_right
              (integral_abs_q_shift_left_le hL hq hη hαL hαηL) hCH_nn
    · filter_upwards with α hα
      rw [uIoc_of_le hξ] at hα
      exact hinner_tendsto α hα
  have houter_sum :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, goursatPicard q (m + 1) ξ η)
        atTop (nhds (∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatKernel q α β)) := by
    refine houter_tendsto.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, goursatPicard_succ]
      have hprod_sum := integrable_q_mul_kernel_rect (a₁ := 0) (b₁ := ξ) (a₂ := 0) (b₂ := η)
        (H := fun α β ↦ ∑ m ∈ Finset.range N, goursatPicard q m α β)
        hq (hcont_fin N) hCH_nn (fun p hp ↦ hpart_le N p.1 p.2 hp.1 hp.2.1 hp.2.2)
        fun α hα β hβ ↦ ⟨hα.1.le, hβ.1.le, by linarith [hα.2, hβ.2]⟩
      have hprod_N := integrable_q_mul_kernel_rect (a₁ := 0) (b₁ := ξ) (a₂ := 0) (b₂ := η)
        (H := fun α β ↦ goursatPicard q N α β)
        hq (goursatPicard_continuous_and_bound hL hq N).1 hCH_nn
        (fun p hp ↦ by
          have h1 := hterm_le N p.1 p.2 hp.1 hp.2.1 hp.2.2
          exact h1.trans ((hsum_u.le_tsum N fun m _ ↦ by positivity).trans_eq
            (((hasSum_real_pow_div_factorial (M₁ * L)).mul_left ((1 / 2 : ℝ) * M₁)).tsum_eq)))
        fun α hα β hβ ↦ ⟨hα.1.le, hβ.1.le, by linarith [hα.2, hβ.2]⟩
      have hint1 : IntervalIntegrable
          (fun α ↦ ∫ β in (0 : ℝ)..η, q (α + β) * ∑ m ∈ Finset.range N, goursatPicard q m α β)
          volume 0 ξ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξ]
        refine hprod_sum.integral_prod_left.congr (Filter.Eventually.of_forall fun α ↦ ?_)
        dsimp only; rw [intervalIntegral.integral_of_le hη]
      have hint2 : IntervalIntegrable
          (fun α ↦ ∫ β in (0 : ℝ)..η, q (α + β) * goursatPicard q N α β) volume 0 ξ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hξ]
        refine hprod_N.integral_prod_left.congr (Filter.Eventually.of_forall fun α ↦ ?_)
        dsimp only; rw [intervalIntegral.integral_of_le hη]
      rw [← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le hξ] at hα
      have hαL : α + 0 ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hαηL : α + η ∈ Icc 0 L := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hq_β := intervalIntegrable_q_shift_left hq hαL hαηL
      have hcont_β1 : ContinuousOn (fun β ↦ ∑ m ∈ Finset.range N, goursatPicard q m α β)
          (Icc 0 η) := by
        refine (hcont_fin N).comp (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ?_
        dsimp only [id_eq]; exact ⟨hα.1, hβ.1, by linarith [hα.2, hβ.2]⟩
      have hcont_β2 : ContinuousOn (fun β ↦ goursatPicard q N α β) (Icc 0 η) := by
        refine (goursatPicard_continuous_and_bound hL hq N).1.comp
          (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ?_
        dsimp only [id_eq]; exact ⟨hα.1, hβ.1, by linarith [hα.2, hβ.2]⟩
      have hb1 := hq_β.mul_continuousOn (hcont_β1.mono (by rw [uIcc_of_le hη]))
      have hb2 := hq_β.mul_continuousOn (hcont_β2.mono (by rw [uIcc_of_le hη]))
      rw [← intervalIntegral.integral_add hb1 hb2]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      rw [Finset.sum_range_succ]; ring
  have hhas : HasSum (fun m : ℕ ↦ goursatPicard q (m + 1) ξ η)
      (∫ α in (0 : ℝ)..ξ, ∫ β in (0 : ℝ)..η, q (α + β) * goursatKernel q α β) :=
    (hasSum_iff_tendsto_nat_of_summable_norm
      (hsummable_ξη.norm.comp_injective (add_left_injective 1))).mpr houter_sum
  exact hhas.tsum_eq

/-- Diagonal boundary identity $K(x, x) = \frac{1}{2}\int_0^x q(u)\,du$. -/
theorem povznerLevitanKernel_diag (q : ℝ → ℝ) (x : ℝ) :
    povznerLevitanKernel q x x = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u := by
  have hzero : ∀ m : ℕ, goursatPicard q (m + 1) ((x + x) / 2) ((x - x) / 2) = 0 := fun m ↦ by
    simp [goursatPicard_succ]
  rw [povznerLevitanKernel_def, goursatKernel_def, Summable.tsum_eq_zero_add]
  · simp [goursatPicard_zero]
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    cases m with
    | zero => simp at hm
    | succ m => exact hzero m

/-- Anti-diagonal boundary identity $K(x, -x) = 0$. -/
theorem povznerLevitanKernel_antiDiag (q : ℝ → ℝ) (x : ℝ) :
    povznerLevitanKernel q x (-x) = 0 := by
  have hzero : ∀ m : ℕ, goursatPicard q m 0 x = 0 := fun m ↦ by
    cases m <;> simp [goursatPicard_zero, goursatPicard_succ]
  rw [povznerLevitanKernel_def, goursatKernel_def]
  have h1 : (x + -x) / 2 = 0 := by ring
  have h2 : (x - -x) / 2 = x := by ring
  rw [h1, h2]
  simp [hzero]

/-- Continuity of the Povzner–Levitan transmutation kernel $K(x, t)$ on
$\Delta(L) = \{(x, t) : x \in [0, L],\; t \in [-x, x]\}$. -/
theorem continuousOn_povznerLevitanKernel {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ povznerLevitanKernel q p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc (-p.1) p.1} := by
  refine (continuousOn_goursatKernel hL hq).comp
    (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)).continuousOn fun p hp ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  exact ⟨by linarith [hp.2.1], by linarith [hp.2.2], by linarith [hp.1.2]⟩

/-- Square-integrability of the spatial slice $t \mapsto K(x, t)$ on $(-x, x)$ for
$x \in (0, L]$. -/
theorem memLp_povznerLevitanKernel_slice {q : ℝ → ℝ} {L x : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (hx : x ∈ Ioc 0 L) :
    MemLp (fun t ↦ povznerLevitanKernel q x t) 2 (volume.restrict (Ioo (-x) x)) := by
  have hcont : ContinuousOn (fun t ↦ povznerLevitanKernel q x t) (Icc (-x) x) := by
    refine (continuousOn_povznerLevitanKernel hL hq).comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ?_
    dsimp only [id_eq]
    exact ⟨⟨hx.1.le, hx.2⟩, ht⟩
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-x) x)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

/-- Square-integrability of the spatial slice $t \mapsto \Gamma(x, t)$ on $(-x, x)$ for
$x \in (0, L]$. -/
theorem memLp_povznerLevitanDerivKernel_slice {q : ℝ → ℝ} {L x : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (hx : x ∈ Ioc 0 L) :
    MemLp (fun t ↦ povznerLevitanDerivKernel q x t) 2 (volume.restrict (Ioo (-x) x)) := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  let C_H : ℝ := (1 / 2 : ℝ) * M₁ * Real.exp (M₁ * L)
  have hCH_nn : 0 ≤ C_H := by dsimp [C_H]; positivity
  let μ : Measure ℝ := volume.restrict (Ioo (-x) x)
  let ν : Measure ℝ := volume.restrict (Ioc 0 x)
  have hfin_μ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hfin_ν : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let q₀ : ℝ → ℝ := (Icc 0 L).indicator q
  have hq₀_meas : AEStronglyMeasurable q₀ volume :=
    ((integrableOn_Icc_of_memLp_two hq).integrable_indicator measurableSet_Icc).aestronglyMeasurable
  -- Term 1: `(1 / 4) * q ((x + t) / 2)` via affine change of variables
  have hterm1 : MemLp (fun t ↦ (1 / 4 : ℝ) * q ((x + t) / 2)) 2 μ := by
    have hqx : MemLp q 2 (volume.restrict (Ioo 0 x)) :=
      hq.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2) le_rfl)
    have hq_ind : MemLp ((Ioo 0 x).indicator q) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hqx
    have hq_shift : MemLp (fun u ↦ (Ioo 0 x).indicator q (u + x / 2)) 2 volume :=
      hq_ind.comp_measurePreserving (measurePreserving_add_right volume (x / 2))
    have hmp_half : MeasurePreserving (fun t : ℝ ↦ (1 / 2 : ℝ) * t) volume
        ((ENNReal.ofReal |(1 / 2 : ℝ)|⁻¹) • volume) :=
      ⟨measurable_const.mul measurable_id,
        by simpa [abs_inv] using Real.map_volume_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0)⟩
    have hq_scale : MemLp (fun t ↦ (Ioo 0 x).indicator q ((1 / 2 : ℝ) * t + x / 2)) 2 volume :=
      (hq_shift.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp_half
    refine ((hq_scale.restrict (Ioo (-x) x)).const_mul (1 / 4 : ℝ)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hmem : (1 / 2 : ℝ) * t + x / 2 ∈ Ioo 0 x := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have harg : (1 / 2 : ℝ) * t + x / 2 = (x + t) / 2 := by ring
    rw [indicator_of_mem hmem, harg]
  -- Term 2: `(1 / 2) * ∫ β in 0..((x - t) / 2), q ((x + t) / 2 + β) * goursatKernel q ...`
  have hterm2 : MemLp (fun t ↦
      (1 / 2 : ℝ) * ∫ β in (0 : ℝ)..((x - t) / 2),
        q ((x + t) / 2 + β) * goursatKernel q ((x + t) / 2) β) 2 μ := by
    let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (-x) x ∧ p.2 ∈ Ioc 0 x ∧ p.2 ≤ (x - p.1) / 2}
    have hS₂_meas : MeasurableSet S₂ := by
      have heq : S₂ = (Ioo (-x) x ×ˢ Ioc 0 x) ∩ {p : ℝ × ℝ | p.2 ≤ (x - p.1) / 2} := by
        ext p; simp [S₂, and_assoc]
      rw [heq]
      exact ((measurableSet_Ioo (a := -x) (b := x)).prod
        (measurableSet_Ioc (a := 0) (b := x))).inter
        (measurableSet_le measurable_snd
          (((measurable_const (a := x)).sub measurable_fst).div_const 2))
    let F₂ : ℝ × ℝ → ℝ := S₂.indicator fun p ↦
      q₀ ((x + p.1) / 2 + p.2) * goursatKernel q ((x + p.1) / 2) p.2
    have hF₂_meas : AEStronglyMeasurable F₂ (μ.prod ν) := by
      have hqmp2 : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (x + p.1) / 2 + p.2)
          (μ.prod ν) volume := by
        have hm2 : Measurable (fun p : ℝ × ℝ ↦ (x + p.1) / 2 + p.2) :=
          ((measurable_const.add measurable_fst).div_const 2).add measurable_snd
        refine ⟨hm2.aemeasurable, fun s hs0 ↦ ?_⟩
        set S := toMeasurable volume s
        have hSm : MeasurableSet S := measurableSet_toMeasurable volume s
        have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
        refine measure_mono_null (subset_toMeasurable volume s) ?_
        rw [Measure.map_apply hm2 hSm, Measure.prod_apply (hm2 hSm)]
        have hslice : ∀ t : ℝ,
            ν (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ (x + p.1) / 2 + p.2) ⁻¹' S)) = 0 := by
          intro t
          have hpre : (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ (x + p.1) / 2 + p.2) ⁻¹' S)) =
              (fun β ↦ β + (x + t) / 2) ⁻¹' S := by
            ext β; simp [add_comm]
          rw [hpre]
          have htrans : volume ((fun β ↦ β + (x + t) / 2) ⁻¹' S) = volume S :=
            (measurePreserving_add_right volume ((x + t) / 2)).measure_preimage
              hSm.nullMeasurableSet
          exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (htrans.trans hS0))
        simp [hslice]
      have hH2_cont : ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernel q ((x + p.1) / 2) p.2) S₂ := by
        refine (continuousOn_goursatKernel hL hq).comp
          (((continuous_const.add continuous_fst).div_const 2).prodMk continuous_snd).continuousOn
          fun p hp ↦ ?_
        simp only [Pi.add_apply]
        exact ⟨by linarith [hp.1.1], hp.2.1.1.le, by linarith [hp.2.2, hx.2]⟩
      exact (aestronglyMeasurable_indicator_iff hS₂_meas).mpr
        (((hq₀_meas.comp_quasiMeasurePreserving hqmp2).restrict).mul
          (hH2_cont.aestronglyMeasurable hS₂_meas))
    refine MemLp.of_bound ?_ ((1 / 2 : ℝ) * (M₁ * C_H)) ?_
    · refine (hF₂_meas.integral_prod_right'.const_mul (1 / 2 : ℝ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hη_nn : 0 ≤ (x - t) / 2 := by linarith [ht.2]
      have hη_le : (x - t) / 2 ≤ x := by linarith [ht.1]
      rw [intervalIntegral.integral_of_le hη_nn, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
      simp only [F₂, S₂, indicator_apply, mem_ofPred_eq, mem_Ioc, q₀, mem_Icc]
      by_cases hβ0 : 0 < β
      · by_cases hβη : β ≤ (x - t) / 2
        · have hsum_mem : 0 ≤ (x + t) / 2 + β ∧ (x + t) / 2 + β ≤ L :=
            ⟨by linarith [ht.1], by linarith [hx.2]⟩
          simp [ht, hβ0, hβη, hβη.trans hη_le, hsum_mem]
        · simp [ht, hβ0, hβη]
      · simp [hβ0]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hη_nn : 0 ≤ (x - t) / 2 := by linarith [ht.2]
      have hξ_nn : 0 ≤ (x + t) / 2 := by linarith [ht.1]
      have hξη : (x + t) / 2 + (x - t) / 2 ≤ L := by linarith [hx.2]
      have hξL : (x + t) / 2 + 0 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
      have hξηL : (x + t) / 2 + (x - t) / 2 ∈ Icc 0 L := ⟨by linarith, hξη⟩
      have hq_β := intervalIntegrable_q_shift_left hq hξL hξηL
      have hH_β : ContinuousOn (fun β ↦ goursatKernel q ((x + t) / 2) β)
          (Icc 0 ((x - t) / 2)) := by
        refine (continuousOn_goursatKernel hL hq).comp
          (continuousOn_const.prodMk continuousOn_id) fun β hβ ↦ ?_
        dsimp only [id_eq]
        exact ⟨hξ_nn, hβ.1, by linarith [hβ.2, hξη]⟩
      have hint_β := hq_β.mul_continuousOn (hH_β.mono (by rw [uIcc_of_le hη_nn]))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |∫ β in (0 : ℝ)..((x - t) / 2),
              q ((x + t) / 2 + β) * goursatKernel q ((x + t) / 2) β|
          ≤ ∫ β in (0 : ℝ)..((x - t) / 2),
              |q ((x + t) / 2 + β) * goursatKernel q ((x + t) / 2) β| :=
            intervalIntegral.abs_integral_le_integral_abs hη_nn
        _ ≤ ∫ β in (0 : ℝ)..((x - t) / 2), |q ((x + t) / 2 + β)| * C_H := by
            refine intervalIntegral.integral_mono_on hη_nn hint_β.abs (hq_β.norm.mul_const C_H)
              fun β hβ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_goursatKernel_le hL hq hξ_nn hβ.1 (by linarith [hβ.2, hξη])) (abs_nonneg _)
        _ = (∫ β in (0 : ℝ)..((x - t) / 2), |q ((x + t) / 2 + β)|) * C_H :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ M₁ * C_H :=
            mul_le_mul_of_nonneg_right
              (integral_abs_q_shift_left_le hL hq hη_nn hξL hξηL) hCH_nn
  -- Term 3: `(1 / 2) * ∫ α in 0..((x + t) / 2), q (α + (x - t) / 2) * goursatKernel q α ...`
  have hterm3 : MemLp (fun t ↦
      (1 / 2 : ℝ) * ∫ α in (0 : ℝ)..((x + t) / 2),
        q (α + (x - t) / 2) * goursatKernel q α ((x - t) / 2)) 2 μ := by
    let S₃ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (-x) x ∧ p.2 ∈ Ioc 0 x ∧ p.2 ≤ (x + p.1) / 2}
    have hS₃_meas : MeasurableSet S₃ := by
      have heq : S₃ = (Ioo (-x) x ×ˢ Ioc 0 x) ∩ {p : ℝ × ℝ | p.2 ≤ (x + p.1) / 2} := by
        ext p; simp [S₃, and_assoc]
      rw [heq]
      exact ((measurableSet_Ioo (a := -x) (b := x)).prod
        (measurableSet_Ioc (a := 0) (b := x))).inter
        (measurableSet_le measurable_snd
          (((measurable_const (a := x)).add measurable_fst).div_const 2))
    let F₃ : ℝ × ℝ → ℝ := S₃.indicator fun p ↦
      q₀ (p.2 + (x - p.1) / 2) * goursatKernel q p.2 ((x - p.1) / 2)
    have hF₃_meas : AEStronglyMeasurable F₃ (μ.prod ν) := by
      have hqmp3 : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 + (x - p.1) / 2)
          (μ.prod ν) volume := by
        have hm3 : Measurable (fun p : ℝ × ℝ ↦ p.2 + (x - p.1) / 2) :=
          measurable_snd.add ((measurable_const.sub measurable_fst).div_const 2)
        refine ⟨hm3.aemeasurable, fun s hs0 ↦ ?_⟩
        set S := toMeasurable volume s
        have hSm : MeasurableSet S := measurableSet_toMeasurable volume s
        have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
        refine measure_mono_null (subset_toMeasurable volume s) ?_
        rw [Measure.map_apply hm3 hSm, Measure.prod_apply (hm3 hSm)]
        have hslice : ∀ t : ℝ,
            ν (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ p.2 + (x - p.1) / 2) ⁻¹' S)) = 0 := by
          intro t
          have hpre : (Prod.mk t ⁻¹' ((fun p : ℝ × ℝ ↦ p.2 + (x - p.1) / 2) ⁻¹' S)) =
              (fun α ↦ α + (x - t) / 2) ⁻¹' S := by
            ext α; simp
          rw [hpre]
          have htrans : volume ((fun α ↦ α + (x - t) / 2) ⁻¹' S) = volume S :=
            (measurePreserving_add_right volume ((x - t) / 2)).measure_preimage
              hSm.nullMeasurableSet
          exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (htrans.trans hS0))
        simp [hslice]
      have hH3_cont : ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernel q p.2 ((x - p.1) / 2)) S₃ := by
        refine (continuousOn_goursatKernel hL hq).comp
          (continuous_snd.prodMk ((continuous_const.sub continuous_fst).div_const 2)).continuousOn
          fun p hp ↦ ?_
        simp only [Pi.sub_apply]
        exact ⟨hp.2.1.1.le, by linarith [hp.1.2], by linarith [hp.2.2, hx.2]⟩
      exact (aestronglyMeasurable_indicator_iff hS₃_meas).mpr
        (((hq₀_meas.comp_quasiMeasurePreserving hqmp3).restrict).mul
          (hH3_cont.aestronglyMeasurable hS₃_meas))
    refine MemLp.of_bound ?_ ((1 / 2 : ℝ) * (M₁ * C_H)) ?_
    · refine (hF₃_meas.integral_prod_right'.const_mul (1 / 2 : ℝ)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hξ_nn : 0 ≤ (x + t) / 2 := by linarith [ht.1]
      have hξ_le : (x + t) / 2 ≤ x := by linarith [ht.2]
      rw [intervalIntegral.integral_of_le hξ_nn, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
      simp only [F₃, S₃, indicator_apply, mem_ofPred_eq, mem_Ioc, q₀, mem_Icc]
      by_cases hα0 : 0 < α
      · by_cases hαξ : α ≤ (x + t) / 2
        · have hsum_mem : 0 ≤ α + (x - t) / 2 ∧ α + (x - t) / 2 ≤ L :=
            ⟨by linarith [ht.2], by linarith [hx.2]⟩
          simp [ht, hα0, hαξ, hαξ.trans hξ_le, hsum_mem]
        · simp [ht, hα0, hαξ]
      · simp [hα0]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hη_nn : 0 ≤ (x - t) / 2 := by linarith [ht.2]
      have hξ_nn : 0 ≤ (x + t) / 2 := by linarith [ht.1]
      have hξη : (x + t) / 2 + (x - t) / 2 ≤ L := by linarith [hx.2]
      have hηL : (x - t) / 2 + 0 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
      have hξηL : (x - t) / 2 + (x + t) / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
      have hq_α : IntervalIntegrable (fun α ↦ q (α + (x - t) / 2)) volume 0 ((x + t) / 2) :=
        (intervalIntegrable_q_shift_left hq hηL hξηL).congr_ae
          (Filter.Eventually.of_forall fun α ↦ by dsimp only; rw [add_comm])
      have hH_α : ContinuousOn (fun α ↦ goursatKernel q α ((x - t) / 2))
          (Icc 0 ((x + t) / 2)) := by
        refine (continuousOn_goursatKernel hL hq).comp
          (continuousOn_id.prodMk continuousOn_const) fun α hα ↦ ?_
        dsimp only [id_eq]
        exact ⟨hα.1, hη_nn, by linarith [hα.2, hξη]⟩
      have hint_α := hq_α.mul_continuousOn (hH_α.mono (by rw [uIcc_of_le hξ_nn]))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |∫ α in (0 : ℝ)..((x + t) / 2),
              q (α + (x - t) / 2) * goursatKernel q α ((x - t) / 2)|
          ≤ ∫ α in (0 : ℝ)..((x + t) / 2),
              |q (α + (x - t) / 2) * goursatKernel q α ((x - t) / 2)| :=
            intervalIntegral.abs_integral_le_integral_abs hξ_nn
        _ ≤ ∫ α in (0 : ℝ)..((x + t) / 2), |q (α + (x - t) / 2)| * C_H := by
            refine intervalIntegral.integral_mono_on hξ_nn hint_α.abs (hq_α.norm.mul_const C_H)
              fun α hα ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_goursatKernel_le hL hq hα.1 hη_nn (by linarith [hα.2, hξη])) (abs_nonneg _)
        _ = (∫ α in (0 : ℝ)..((x + t) / 2), |q (α + (x - t) / 2)|) * C_H :=
            intervalIntegral.integral_mul_const _ _
        _ ≤ M₁ * C_H := by
            have hcomm : (∫ α in (0 : ℝ)..((x + t) / 2), |q (α + (x - t) / 2)|) =
                ∫ α in (0 : ℝ)..((x + t) / 2), |q ((x - t) / 2 + α)| :=
              intervalIntegral.integral_congr fun α _ ↦ by rw [add_comm]
            rw [hcomm]
            exact mul_le_mul_of_nonneg_right
              (integral_abs_q_shift_left_le hL hq hξ_nn hηL hξηL) hCH_nn
  exact ((hterm1.add hterm2).add hterm3).ae_eq
    (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, povznerLevitanDerivKernel_def])

end SturmLiouville
