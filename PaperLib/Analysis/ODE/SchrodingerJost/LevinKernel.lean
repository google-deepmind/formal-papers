/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SchrodingerJost.FaddeevPotential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Levin Transformation Kernels for 1D Schrödinger Operators

Right and left Levin transformation kernels `ODE.levinKernelRight` (`A⁺(x, t)`) and
`ODE.levinKernelLeft` (`A⁻(x, t)`) for Faddeev–Marchenko potentials `Q ∈ L_{1,1}(ℝ)`, constructed
via the characteristic Goursat–Volterra Neumann series under standard Lean axioms.

## Main declarations

- `ODE.levinKernelRight`, `ODE.levinKernelLeft`, `ODE.levinKernelLeft_def`, diagonal formulas
  `ODE.levinKernelRight_same`, `ODE.levinKernelLeft_same`, zero-potential and conjugation
  symmetries.
- Pointwise exponential tail bounds, joint continuity, Goursat–Volterra integral equation
  `ODE.IsFaddeevPotential.levinKernelRight_eq_goursat`, ray `L¹`/`L²` bounds and integrability, and
  boundary-ray absolute continuity `ODE.exists_integrableOn_deriv_levinKernelRight_shift`,
  `ODE.exists_integrableOn_deriv_levinKernelLeft_shift`.

## References

* Vladislav V. Kravchenko, *Spectral parameter power series for Zakharov-Shabat direct and
  inverse scattering problems*, arXiv:2505.02169 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Metric Set Topology

private lemma continuousAt_setIntegral_Ioi_of_dom {X E : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p₀ : X} {a : X → ℝ} {F : X → ℝ → E} {bound : ℝ → ℝ} (ha : ContinuousAt a p₀)
    (hmeas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (F p) (volume.restrict (Ioi (a p))))
    (hbound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ s ∂volume, a p < s → ‖F p s‖ ≤ bound s)
    (hbn : ∀ᵐ s ∂volume, 0 ≤ bound s) (hint : Integrable bound volume)
    (hpt : ∀ᵐ s ∂volume, a p₀ < s → ContinuousAt (fun p ↦ F p s) p₀) :
    ContinuousAt (fun p ↦ ∫ s in Ioi (a p), F p s) p₀ := by
  have hrew : (fun p ↦ ∫ s in Ioi (a p), F p s) = fun p ↦ ∫ s, (Ioi (a p)).indicator (F p) s :=
    funext fun _ ↦ (integral_indicator measurableSet_Ioi).symm
  rw [hrew]; refine continuousAt_of_dominated ?_ ?_ hint ?_
  · filter_upwards [hmeas] with p hp
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hp
  · filter_upwards [hbound] with p hp
    filter_upwards [hp, hbn] with s hs h0
    by_cases hlt : a p < s
    · simpa [hlt] using hs hlt
    · simpa [hlt] using h0
  · filter_upwards [hpt, compl_mem_ae_iff.mpr (measure_singleton (a p₀))] with s hs hne
    rcases Ne.lt_or_gt hne with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : X ↦ (0 : E)) p₀).congr ?_
      filter_upwards [ha.preimage_mem_nhds (Ioi_mem_nhds hlt)] with p hp
      simp [not_lt.mpr (mem_Ioi.mp hp).le]
    · refine (hs hgt).congr ?_
      filter_upwards [ha.preimage_mem_nhds (Iio_mem_nhds hgt)] with p hp; simp [mem_Iio.mp hp]

private lemma continuous_setIntegral_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f volume) : Continuous (fun x : ℝ ↦ ∫ s in Ioi x, f s) :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_setIntegral_Ioi_of_dom continuousAt_id
    (Filter.Eventually.of_forall fun _ ↦ hf.aestronglyMeasurable.restrict)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ le_rfl)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm
    (Filter.Eventually.of_forall fun _ _ ↦ continuousAt_const)

private lemma hasDerivAt_pow_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    ∀ n : ℕ, HasDerivAt (fun t ↦ f t ^ n) ((n : ℝ) * f x ^ (n - 1) * f') x
  | 0 => by simpa using hasDerivAt_const x (1 : ℝ)
  | n + 1 => by
    refine (((hasDerivAt_pow_real hf n).mul hf).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ (pow_succ (f t) n).symm)).congr_deriv ?_
    rcases n with _ | k; · simp
    · simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ (f x) k]; ring

private noncomputable def levinCharIter (Q : ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0, ξ, _ => (1 / 2 : ℂ) * ∫ s in Ioi ξ, Q s
  | m + 1, ξ, η =>
      ∫ u in Ioc (0 : ℝ) η, ∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u

private lemma levinCharIter_zero_pot : ∀ (m : ℕ) (ξ η : ℝ), levinCharIter 0 m ξ η = 0
  | 0, _, _ => by simp [levinCharIter]
  | m + 1, _, _ => by simp [levinCharIter, levinCharIter_zero_pot m]

private lemma levinCharIter_star (Q : ℝ → ℂ) : ∀ (m : ℕ) (ξ η : ℝ),
    levinCharIter (fun s ↦ Star.star (Q s)) m ξ η = Star.star (levinCharIter Q m ξ η)
  | 0, ξ, _ => by
    simp only [levinCharIter]
    change (1 / 2 : ℂ) * ∫ s in Ioi ξ, (starRingEnd ℂ) (Q s) =
      (starRingEnd ℂ) ((1 / 2 : ℂ) * ∫ s in Ioi ξ, Q s)
    rw [integral_conj, map_mul]; congr 1; simp [Complex.conj_ofNat]
  | m + 1, ξ, η => by
    simp only [levinCharIter]
    have hinner : ∀ u : ℝ, (∫ w in Ioi (ξ - u), Star.star (Q w) *
        levinCharIter (fun s ↦ Star.star (Q s)) m (w + u) u) =
        (starRingEnd ℂ) (∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u) := fun u ↦ by
      rw [← integral_conj]; exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        rw [levinCharIter_star Q m (w + u) u]; simp
    rw [setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hinner u, integral_conj]; rfl

private lemma levinCharStep_props {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) {m : ℕ}
    (hcont_m : Continuous (fun p : ℝ × ℝ ↦ levinCharIter Q m p.1 p.2))
    (hbdd_m : ∀ ξ η : ℝ, 0 ≤ η → ‖levinCharIter Q m ξ η‖ ≤
      (1 / 2) * faddeevTailRight Q ξ * faddeevMomentRight Q (ξ - η) ^ m / (m.factorial : ℝ)) :
    (∀ ξ u : ℝ, 0 ≤ u →
      IntegrableOn (fun w ↦ Q w * levinCharIter Q m (w + u) u) (Ioi (ξ - u)) volume ∧
      ‖∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u‖ ≤
        ((1 / 2) * faddeevTailRight Q ξ / (m.factorial : ℝ)) *
          (faddeevTailRight Q (ξ - u) * faddeevMomentRight Q (ξ - u) ^ m)) ∧
    (∀ ξ₀ u₀ : ℝ, 0 < u₀ → ContinuousAt (fun p : ℝ × ℝ ↦
      ∫ w in Ioi (p.1 - p.2), Q w * levinCharIter Q m (w + p.2) p.2) (ξ₀, u₀)) ∧
    (∀ ξ η : ℝ, 0 ≤ η →
      IntegrableOn (fun u ↦ ∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u)
        (Ioc 0 η) volume ∧
      (∫ u in Ioc (0 : ℝ) η, ‖∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u‖) ≤
        (1 / 2) * faddeevTailRight Q ξ * faddeevMomentRight Q (ξ - η) ^ (m + 1) /
          ((m + 1).factorial : ℝ)) := by
  let ψ : ℝ → ℝ → ℂ := fun ξ u ↦ ∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u
  have hpt_maj : ∀ (R₁ R₂ u w : ℝ), 0 ≤ u → R₁ ≤ w + u → R₂ ≤ w →
      ‖Q w * levinCharIter Q m (w + u) u‖ ≤
        ((1 / 2) * faddeevTailRight Q R₁ * faddeevMomentRight Q R₂ ^ m /
          (m.factorial : ℝ)) * ‖Q w‖ := fun R₁ R₂ u w hu hR₁ hR₂ ↦ by
    rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := hQ.antitone_faddeevTailRight hR₁
    have h2 : faddeevMomentRight Q ((w + u) - u) ≤ faddeevMomentRight Q R₂ := by
      rw [add_sub_cancel_right]; exact hQ.antitone_faddeevMomentRight hR₂
    have := faddeevTailRight_nonneg Q R₁; have := faddeevMomentRight_nonneg Q ((w + u) - u)
    exact (hbdd_m (w + u) u hu).trans (by gcongr)
  have hψ_int_bdd : ∀ ξ u : ℝ, 0 ≤ u →
      IntegrableOn (fun w ↦ Q w * levinCharIter Q m (w + u) u) (Ioi (ξ - u)) volume ∧
      ‖ψ ξ u‖ ≤ ((1 / 2) * faddeevTailRight Q ξ / (m.factorial : ℝ)) *
        (faddeevTailRight Q (ξ - u) * faddeevMomentRight Q (ξ - u) ^ m) := fun ξ u hu ↦ by
    let C : ℝ :=
      (1 / 2) * faddeevTailRight Q ξ * faddeevMomentRight Q (ξ - u) ^ m / (m.factorial : ℝ)
    have hcw : Continuous (fun w : ℝ ↦ levinCharIter Q m (w + u) u) :=
      hcont_m.comp ((continuous_id.add continuous_const).prodMk continuous_const)
    have hint_w : IntegrableOn (fun w ↦ Q w * levinCharIter Q m (w + u) u) (Ioi (ξ - u)) volume :=
      (hQ.integrable_norm.integrableOn.const_mul C).mono'
        (hQ.integrable.aestronglyMeasurable.restrict.mul hcw.aestronglyMeasurable.restrict)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
            exact hpt_maj ξ (ξ - u) u w hu (by linarith [mem_Ioi.mp hw]) (mem_Ioi.mp hw).le)
    refine ⟨hint_w, (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on hint_w.norm (hQ.integrable_norm.integrableOn.const_mul C)
        measurableSet_Ioi fun w hw ↦
          hpt_maj ξ (ξ - u) u w hu (by linarith [mem_Ioi.mp hw]) (mem_Ioi.mp hw).le).trans_eq ?_⟩
    rw [integral_const_mul, ← faddeevTailRight_apply]; dsimp [C]; ring
  have hψ_cont : ∀ ξ₀ u₀ : ℝ, 0 < u₀ → ContinuousAt (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (ξ₀, u₀) := by
    intro ξ₀ u₀ hu₀
    let R : ℝ := ξ₀ - u₀ - 2
    let M : ℝ := (1 / 2) * faddeevTailRight Q R * faddeevMomentRight Q R ^ m / (m.factorial : ℝ)
    refine continuousAt_setIntegral_Ioi_of_dom
      (continuous_fst.sub continuous_snd).continuousAt ?_ ?_
      (Filter.Eventually.of_forall fun w ↦ by
        positivity [faddeevTailRight_nonneg Q R, faddeevMomentRight_nonneg Q R])
      (hQ.integrable_norm.const_mul M) ?_
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      exact hQ.integrable.aestronglyMeasurable.restrict.mul
        ((hcont_m.comp ((continuous_id.add continuous_const).prodMk
          continuous_const)).aestronglyMeasurable.restrict)
    · filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds ξ₀ zero_lt_one)
        (Metric.ball_mem_nhds u₀ (lt_min zero_lt_one hu₀))] with p ⟨hp1, hp2⟩
      rw [Metric.mem_ball, Real.dist_eq] at hp1 hp2
      have hu_nn : 0 ≤ p.2 := by linarith [(abs_lt.mp hp2).1, min_le_right 1 u₀]
      have hR_le : R ≤ p.1 - p.2 := by
        dsimp [R]; linarith [(abs_lt.mp hp1).1, (abs_lt.mp hp2).2, min_le_left 1 u₀]
      exact Filter.Eventually.of_forall fun w hw ↦
        hpt_maj R R p.2 w hu_nn (by linarith) (by linarith)
    · refine Filter.Eventually.of_forall fun w _ ↦ ?_
      exact (continuous_const.mul (hcont_m.comp ((continuous_const.add
        continuous_snd).prodMk continuous_snd))).continuousAt
  refine ⟨hψ_int_bdd, hψ_cont, fun ξ η hη ↦ ?_⟩
  let A : ℝ := (1 / 2) * faddeevTailRight Q ξ / (m.factorial : ℝ)
  have hA_nn : 0 ≤ A := by positivity [faddeevTailRight_nonneg Q ξ]
  have hcont_ψ : ContinuousOn (fun u : ℝ ↦ ψ ξ u) (Ioc 0 η) := fun u hu ↦
    (ContinuousAt.comp (x := u) (hψ_cont ξ u hu.1)
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  let g : ℝ → ℝ := fun u ↦ faddeevTailRight Q (ξ - u) * faddeevMomentRight Q (ξ - u) ^ m
  have hg_cont : Continuous g :=
    (hQ.continuous_faddeevTailRight.comp (continuous_const.sub continuous_id)).mul
      ((hQ.continuous_faddeevMomentRight.comp (continuous_const.sub continuous_id)).pow m)
  have hg_int : IntegrableOn g (Ioc 0 η) volume :=
    (hg_cont.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hψ_int : IntegrableOn (ψ ξ) (Ioc 0 η) volume := (hg_int.const_mul A).mono'
    (hcont_ψ.aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (hψ_int_bdd ξ u hu.1.le).2)
  let G : ℝ → ℝ := fun u ↦ faddeevMomentRight Q (ξ - u) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
  have hG_deriv : ∀ u ∈ uIcc 0 η, HasDerivAt G (g u) u := fun u _ ↦ by
    have h1 := ((hQ.hasDerivAt_faddeevMomentRight (ξ - u)).comp u
      ((hasDerivAt_id u).const_sub ξ)).congr_deriv (show -faddeevTailRight Q (ξ - u) * -1 =
        faddeevTailRight Q (ξ - u) by ring)
    refine ((hasDerivAt_pow_real h1 (m + 1)).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv ?_
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; dsimp [g]; field_simp [hne]
  have hFTC : ∫ u in Ioc (0 : ℝ) η, g u = G η - G 0 := by
    rw [← intervalIntegral.integral_of_le hη]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable 0 η)
  have hG0_nn : 0 ≤ G 0 := by dsimp [G]; positivity [faddeevMomentRight_nonneg Q (ξ - 0)]
  refine ⟨hψ_int, (setIntegral_mono_on hψ_int.norm (hg_int.const_mul A) measurableSet_Ioc
    fun u hu ↦ (hψ_int_bdd ξ u hu.1.le).2).trans <| (by rw [integral_const_mul, hFTC] :
      (∫ u in Ioc (0 : ℝ) η, A * g u) = A * (G η - G 0)).trans_le <|
      (mul_le_mul_of_nonneg_left (by linarith : G η - G 0 ≤ G η) hA_nn).trans_eq ?_⟩
  dsimp [A, G]; rw [Nat.factorial_succ, Nat.cast_mul]; ring

private lemma continuous_and_norm_levinCharIter {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    ∀ m : ℕ, Continuous (fun p : ℝ × ℝ ↦ levinCharIter Q m p.1 p.2) ∧
      ∀ ξ η : ℝ, 0 ≤ η → ‖levinCharIter Q m ξ η‖ ≤
        (1 / 2) * faddeevTailRight Q ξ * faddeevMomentRight Q (ξ - η) ^ m / (m.factorial : ℝ)
  | 0 => ⟨continuous_const.mul ((continuous_setIntegral_Ioi hQ.integrable).comp continuous_fst),
    fun ξ _ _ ↦ by
      simp only [levinCharIter, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) from by norm_num, faddeevTailRight_apply]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)⟩
  | m + 1 => by
    obtain ⟨hcont_m, hbdd_m⟩ := continuous_and_norm_levinCharIter hQ m
    obtain ⟨hψ_int_bdd, hψ_cont, hψ_Ioc⟩ := levinCharStep_props hQ hcont_m hbdd_m
    let ψ : ℝ → ℝ → ℂ := fun ξ u ↦ ∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u
    refine ⟨?_, fun ξ η hη ↦ (norm_integral_le_integral_norm _).trans (hψ_Ioc ξ η hη).2⟩
    rw [continuous_iff_continuousAt]; rintro ⟨ξ₀, η₀⟩
    rw [show (fun p : ℝ × ℝ ↦ levinCharIter Q (m + 1) p.1 p.2) = fun p : ℝ × ℝ ↦
      ∫ u : ℝ, (Ioc 0 p.2).indicator (fun u ↦ ψ p.1 u) u from funext fun _ ↦
        by simp [levinCharIter, ψ, integral_indicator measurableSet_Ioc]]
    let U₀ : ℝ := |η₀| + 1; let R₁ : ℝ := ξ₀ - 1 - U₀
    let K : ℝ := ((1 / 2) * faddeevTailRight Q (ξ₀ - 1) / (m.factorial : ℝ)) *
      (faddeevTailRight Q R₁ * faddeevMomentRight Q R₁ ^ m)
    have hK_nn : 0 ≤ K := by
      positivity [faddeevTailRight_nonneg Q (ξ₀ - 1), faddeevTailRight_nonneg Q R₁,
        faddeevMomentRight_nonneg Q R₁]
    refine continuousAt_of_dominated ?_ ?_ ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (s := Ioc 0 U₀) (μ := volume) (C := K)
        (hs := measure_Ioc_lt_top.ne))) ?_
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      have hcont_on : ContinuousOn (fun u : ℝ ↦ ψ p.1 u) (Ioi 0) := fun u hu ↦
        (ContinuousAt.comp (x := u) (hψ_cont p.1 u hu)
          (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
      exact (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        ((hcont_on.aestronglyMeasurable measurableSet_Ioi).mono_set Ioc_subset_Ioi_self)
    · filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds ξ₀ zero_lt_one)
        (Metric.ball_mem_nhds η₀ zero_lt_one)] with p ⟨hp1, hp2⟩
      rw [Metric.mem_ball, Real.dist_eq] at hp1 hp2
      refine Filter.Eventually.of_forall fun u ↦ ?_
      by_cases hu : u ∈ Ioc 0 p.2
      · have huU : u ∈ Ioc 0 U₀ :=
          ⟨hu.1, hu.2.trans (by dsimp [U₀]; linarith [(abs_lt.mp hp2).2, le_abs_self η₀])⟩
        simp only [hu, indicator_of_mem, huU]
        have hR_le : R₁ ≤ p.1 - u := by dsimp [R₁]; linarith [(abs_lt.mp hp1).1, huU.2]
        have h1 := hQ.antitone_faddeevTailRight (show ξ₀ - 1 ≤ p.1 by linarith [(abs_lt.mp hp1).1])
        have h2 := hQ.antitone_faddeevTailRight hR_le
        have h3 := hQ.antitone_faddeevMomentRight hR_le
        have := faddeevTailRight_nonneg Q (ξ₀ - 1); have := faddeevTailRight_nonneg Q R₁
        have := faddeevMomentRight_nonneg Q (p.1 - u); have := faddeevTailRight_nonneg Q (p.1 - u)
        exact (hψ_int_bdd p.1 u hu.1.le).2.trans (by dsimp [K]; gcongr)
      · simp only [hu, not_false_eq_true, indicator_of_notMem, norm_zero]
        by_cases huU : u ∈ Ioc 0 U₀ <;> simp [huU, hK_nn]
    · filter_upwards [compl_mem_ae_iff.mpr
        (measure_union_null (measure_singleton 0) (measure_singleton η₀))] with u hu
      have huη : u ≠ η₀ := fun h ↦ hu (by simp [h])
      by_cases hpos : 0 < u
      · rcases Ne.lt_or_gt huη with hlt | hgt
        · refine (ContinuousAt.comp (x := (ξ₀, η₀)) (hψ_cont ξ₀ u hpos)
            (continuous_fst.prodMk continuous_const).continuousAt).congr ?_
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hlt)]
            with p hp
          simp [ψ, hpos, (mem_Ioi.mp hp).le]
        · refine (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (ξ₀, η₀)).congr ?_
          filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hgt)]
            with p hp
          simp [not_le.mpr (mem_Iio.mp hp)]
      · exact (continuousAt_const : ContinuousAt (fun _ : ℝ × ℝ ↦ (0 : ℂ)) (ξ₀, η₀)).congr
          (Filter.Eventually.of_forall fun p ↦ by simp [hpos])

private lemma summable_levinCharIter {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) (ξ : ℝ) {η : ℝ}
    (hη : 0 ≤ η) : Summable (fun m : ℕ ↦ levinCharIter Q m ξ η) :=
  Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (faddeevMomentRight Q (ξ - η))).mul_left
      ((1 / 2) * faddeevTailRight Q ξ)) fun m ↦ by
        simpa [mul_div_assoc] using (continuous_and_norm_levinCharIter hQ m).2 ξ η hη

private lemma tsum_pow_div_factorial_eq_exp (r : ℝ) :
    (∑' m : ℕ, r ^ m / (m.factorial : ℝ)) = Real.exp r := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The **right Levin transformation kernel** `A⁺(x, t)` for `x ≤ t` (and `0` for `t < x`),
defined via the characteristic Goursat–Volterra Neumann series. -/
noncomputable def levinKernelRight (Q : ℝ → ℂ) (x t : ℝ) : ℂ :=
  if x ≤ t then ∑' m : ℕ, levinCharIter Q m ((x + t) / 2) ((t - x) / 2) else 0

private lemma levinKernelRight_of_le (Q : ℝ → ℂ) {x t : ℝ} (h : x ≤ t) :
    levinKernelRight Q x t = ∑' m : ℕ, levinCharIter Q m ((x + t) / 2) ((t - x) / 2) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- The **left Levin transformation kernel** `A⁻(x, t) = A⁺_{Q(-·)}(-x, -t)` for `t ≤ x`. -/
noncomputable def levinKernelLeft (Q : ℝ → ℂ) (x t : ℝ) : ℂ :=
  levinKernelRight (fun s ↦ Q (-s)) (-x) (-t)

/-- Definitional reflection formula for `ODE.levinKernelLeft`. -/
theorem levinKernelLeft_def (Q : ℝ → ℂ) (x t : ℝ) :
    levinKernelLeft Q x t = levinKernelRight (fun s ↦ Q (-s)) (-x) (-t) := by rfl

@[simp, grind =] theorem levinKernelRight_of_gt (Q : ℝ → ℂ) {x t : ℝ} (h : t < x) :
    levinKernelRight Q x t = 0 := ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr h)

@[simp, grind =] theorem levinKernelLeft_of_lt (Q : ℝ → ℂ) {x t : ℝ} (h : x < t) :
    levinKernelLeft Q x t = 0 := by
  rw [levinKernelLeft_def, levinKernelRight_of_gt _ (neg_lt_neg h)]

/-- Diagonal value `A⁺(x, x) = (1 / 2) ∫_{x}^{∞} Q(s) ds`. -/
@[simp, grind =] theorem levinKernelRight_same (Q : ℝ → ℂ) (x : ℝ) :
    levinKernelRight Q x x = (1 / 2 : ℂ) * ∫ s in Ioi x, Q s := by
  rw [levinKernelRight_of_le Q le_rfl, sub_self, zero_div, add_self_div_two, tsum_eq_single 0]
  · rfl
  · intro m hm; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; simp [levinCharIter]

/-- Diagonal value `A⁻(x, x) = (1 / 2) ∫_{-∞}^{x} Q(s) ds`. -/
@[simp, grind =] theorem levinKernelLeft_same (Q : ℝ → ℂ) (x : ℝ) :
    levinKernelLeft Q x x = (1 / 2 : ℂ) * ∫ s in Iio x, Q s := by
  rw [levinKernelLeft_def, levinKernelRight_same, integral_comp_neg_Ioi, neg_neg,
    integral_Iic_eq_integral_Iio]

/-- Evaluation of `ODE.levinKernelRight` on `Q = 0`. -/
@[simp] theorem levinKernelRight_zero (x t : ℝ) : levinKernelRight 0 x t = 0 := by
  change (if x ≤ t then _ else 0) = 0; split_ifs <;> simp [levinCharIter_zero_pot]

/-- Evaluation of `ODE.levinKernelLeft` on `Q = 0`. -/
@[simp] theorem levinKernelLeft_zero (x t : ℝ) : levinKernelLeft 0 x t = 0 :=
  levinKernelLeft_def 0 x t ▸ levinKernelRight_zero (-x) (-t)

/-- Complex conjugation symmetry of `ODE.levinKernelRight`. -/
theorem levinKernelRight_star (Q : ℝ → ℂ) (x t : ℝ) :
    levinKernelRight (fun s ↦ Star.star (Q s)) x t = Star.star (levinKernelRight Q x t) := by
  change (if x ≤ t then _ else 0) = (starRingEnd ℂ) (if x ≤ t then _ else 0)
  split_ifs with h
  · simp_rw [levinCharIter_star]; exact (Complex.conj_tsum _).symm
  · simp

/-- Complex conjugation symmetry of `ODE.levinKernelLeft`. -/
theorem levinKernelLeft_star (Q : ℝ → ℂ) (x t : ℝ) :
    levinKernelLeft (fun s ↦ Star.star (Q s)) x t = Star.star (levinKernelLeft Q x t) := by
  rw [levinKernelLeft_def, levinKernelLeft_def, ← levinKernelRight_star]

/-- Exponentially weighted tail bound on `ODE.levinKernelRight` for `x ≤ t`. -/
theorem IsFaddeevPotential.norm_levinKernelRight_le {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {x t : ℝ} (hxt : x ≤ t) : ‖levinKernelRight Q x t‖ ≤
      (1 / 2) * faddeevTailRight Q ((x + t) / 2) * Real.exp (faddeevMomentRight Q x) := by
  have hη : 0 ≤ (t - x) / 2 := by linarith
  have hsub : (x + t) / 2 - (t - x) / 2 = x := by ring
  rw [levinKernelRight_of_le Q hxt]
  have hsum := (summable_levinCharIter hQ ((x + t) / 2) hη).norm
  have hmaj : Summable (fun m : ℕ ↦ (1 / 2) * faddeevTailRight Q ((x + t) / 2) *
      (faddeevMomentRight Q x ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial _).mul_left _
  exact ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (fun m ↦ by
    simpa [hsub, mul_div_assoc] using
      (continuous_and_norm_levinCharIter hQ m).2 ((x + t) / 2) ((t - x) / 2) hη)
    hmaj)).trans_eq (by rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp])

/-- Pointwise bound on `ODE.levinKernelLeft` for `t ≤ x`. -/
theorem IsFaddeevPotential.norm_levinKernelLeft_le {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {x t : ℝ} (htx : t ≤ x) : ‖levinKernelLeft Q x t‖ ≤
      (1 / 2) * faddeevTailRight (fun s ↦ Q (-s)) (-(x + t) / 2) *
        Real.exp (faddeevMomentRight (fun s ↦ Q (-s)) (-x)) := by
  rw [levinKernelLeft_def]
  simpa [show (-x + -t) / 2 = -(x + t) / 2 from by ring] using
    hQ.comp_neg.norm_levinKernelRight_le (neg_le_neg htx)

/-- Joint continuity of `ODE.levinKernelRight Q` on `{p : ℝ × ℝ | p.1 ≤ p.2}`. -/
theorem IsFaddeevPotential.continuousOn_levinKernelRight {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    ContinuousOn (fun p : ℝ × ℝ ↦ levinKernelRight Q p.1 p.2) {p | p.1 ≤ p.2} := by
  rintro ⟨x₀, t₀⟩ hx₀
  let R : ℝ := x₀ - 1
  have hcontS : ContinuousOn (fun p : ℝ × ℝ ↦
      ∑' m : ℕ, levinCharIter Q m ((p.1 + p.2) / 2) ((p.2 - p.1) / 2))
      {p | R ≤ p.1 ∧ p.1 ≤ p.2} := by
    refine continuousOn_tsum (fun m ↦ ((continuous_and_norm_levinCharIter hQ m).1.comp
      (((continuous_fst.add continuous_snd).div_const 2).prodMk
        ((continuous_snd.sub continuous_fst).div_const 2))).continuousOn)
      ((Real.summable_pow_div_factorial (faddeevMomentRight Q R)).mul_left
        ((1 / 2) * faddeevTailRight Q R)) fun m p ⟨hRp, hpt⟩ ↦ ?_
    have hη : 0 ≤ (p.2 - p.1) / 2 := by linarith
    have hsub : (p.1 + p.2) / 2 - (p.2 - p.1) / 2 = p.1 := by ring
    have h1 := hQ.antitone_faddeevTailRight (show R ≤ (p.1 + p.2) / 2 from by linarith)
    have h2 := hQ.antitone_faddeevMomentRight hRp
    have := faddeevTailRight_nonneg Q R; have := faddeevMomentRight_nonneg Q p.1
    exact ((continuous_and_norm_levinCharIter hQ m).2 _ _ hη).trans
      (by rw [hsub, ← mul_div_assoc]; gcongr)
  exact ((hcontS (x₀, t₀) ⟨by dsimp [R]; linarith, hx₀⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi R ×ˢ univ, prod_mem_nhds (Ioi_mem_nhds (by dsimp [R]; linarith)) univ_mem,
        fun _ ⟨⟨hR, _⟩, hle⟩ ↦ ⟨(mem_Ioi.mp hR).le, hle⟩⟩)).congr
    (fun _ hp ↦ levinKernelRight_of_le Q hp) (levinKernelRight_of_le Q hx₀)

/-- Joint continuity of `ODE.levinKernelLeft Q` on `{p : ℝ × ℝ | p.2 ≤ p.1}`. -/
theorem IsFaddeevPotential.continuousOn_levinKernelLeft {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q) :
    ContinuousOn (fun p : ℝ × ℝ ↦ levinKernelLeft Q p.1 p.2) {p | p.2 ≤ p.1} :=
  hQ.comp_neg.continuousOn_levinKernelRight.comp
    ((continuous_neg.comp continuous_fst).prodMk (continuous_neg.comp continuous_snd)).continuousOn
    fun _ (hp : _ ≤ _) ↦ neg_le_neg hp

private lemma integrableOn_mul_levinKernelRight_shift {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun w : ℝ ↦ Q w * levinKernelRight Q w (w + v)) (Ioi x) volume := by
  let C : ℝ := (1 / 2) * faddeevTailRight Q x * Real.exp (faddeevMomentRight Q x)
  have hcw : Continuous (fun w : ℝ ↦ levinKernelRight Q w (w + v)) := continuousOn_univ.mp <|
    hQ.continuousOn_levinKernelRight.comp
      (continuous_id.prodMk (continuous_id.add continuous_const)).continuousOn
      fun w _ ↦ show w ≤ w + v by linarith
  refine (hQ.integrable_norm.integrableOn.const_mul C).mono'
    (hQ.integrable.aestronglyMeasurable.restrict.mul hcw.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := hQ.antitone_faddeevTailRight
    (show x ≤ (w + (w + v)) / 2 from by linarith [mem_Ioi.mp hw])
  have h2 := Real.exp_le_exp.mpr (hQ.antitone_faddeevMomentRight (mem_Ioi.mp hw).le)
  have := faddeevTailRight_nonneg Q ((w + (w + v)) / 2); have := faddeevTailRight_nonneg Q x
  exact (hQ.norm_levinKernelRight_le (by linarith)).trans (by dsimp [C]; gcongr)

/-- **Characteristic Goursat–Volterra integral equation** for `ODE.levinKernelRight` (`0 ≤ η`). -/
theorem IsFaddeevPotential.levinKernelRight_goursat {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (ξ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    levinKernelRight Q (ξ - η) (ξ + η) = (1 / 2 : ℂ) * (∫ s in Ioi ξ, Q s) +
      ∫ u in (0 : ℝ)..η, ∫ w in Ioi (ξ - u), Q w * levinKernelRight Q w (w + 2 * u) := by
  rw [levinKernelRight_of_le Q (by linarith), show ((ξ - η) + (ξ + η)) / 2 = ξ from by ring,
    show ((ξ + η) - (ξ - η)) / 2 = η from by ring,
    (summable_levinCharIter hQ ξ hη).tsum_eq_zero_add]
  congr 1; rw [intervalIntegral.integral_of_le hη]
  have hstep := fun m ↦ levinCharStep_props hQ (continuous_and_norm_levinCharIter hQ m).1
    (continuous_and_norm_levinCharIter hQ m).2
  let F : ℕ → ℝ → ℂ := fun m u ↦ ∫ w in Ioi (ξ - u), Q w * levinCharIter Q m (w + u) u
  have hF_sum : Summable (fun m : ℕ ↦ ∫ u in Ioc (0 : ℝ) η, ‖F m u‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      (fun m ↦ by simpa [mul_div_assoc] using (hstep m).2.2 ξ η hη |>.2)
      (((Real.summable_pow_div_factorial (faddeevMomentRight Q (ξ - η))).mul_left
        ((1 / 2) * faddeevTailRight Q ξ)).comp_injective Nat.succ_injective)
  rw [show (fun m : ℕ ↦ levinCharIter Q (m + 1) ξ η) =
      fun m : ℕ ↦ ∫ u in Ioc (0 : ℝ) η, F m u from rfl,
    integral_tsum_of_summable_integral_norm (fun m ↦ (hstep m).2.2 ξ η hη |>.1) hF_sum]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hw_sum : Summable (fun m : ℕ ↦ ∫ w in Ioi (ξ - u), ‖Q w * levinCharIter Q m (w + u) u‖) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((Real.summable_pow_div_factorial (faddeevMomentRight Q (ξ - u))).mul_left
        ((1 / 2) * faddeevTailRight Q ξ * faddeevTailRight Q (ξ - u)))
    let Cm : ℝ :=
      (1 / 2) * faddeevTailRight Q ξ * faddeevMomentRight Q (ξ - u) ^ m / (m.factorial : ℝ)
    refine (setIntegral_mono_on ((hstep m).1 ξ u hu.1.le).1.norm
      (hQ.integrable_norm.integrableOn.const_mul Cm) measurableSet_Ioi fun w hw ↦ ?_).trans_eq ?_
    · rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hQ.antitone_faddeevTailRight (show ξ ≤ w + u from by linarith [mem_Ioi.mp hw])
      have h2 : faddeevMomentRight Q ((w + u) - u) ≤ faddeevMomentRight Q (ξ - u) := by
        rw [add_sub_cancel_right]; exact hQ.antitone_faddeevMomentRight (mem_Ioi.mp hw).le
      have := faddeevTailRight_nonneg Q ξ; have := faddeevMomentRight_nonneg Q ((w + u) - u)
      exact ((continuous_and_norm_levinCharIter hQ m).2 (w + u) u hu.1.le).trans
        (by dsimp [Cm]; gcongr)
    · rw [integral_const_mul, ← faddeevTailRight_apply]; dsimp [Cm]; ring
  rw [integral_tsum_of_summable_integral_norm (fun m ↦ ((hstep m).1 ξ u hu.1.le).1) hw_sum]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [tsum_mul_left, levinKernelRight_of_le Q (show w ≤ w + 2 * u by linarith [hu.1]),
    show (w + (w + 2 * u)) / 2 = w + u from by ring, show (w + 2 * u - w) / 2 = u from by ring]

/-- **Goursat–Volterra integral equation** for `ODE.levinKernelRight Q x t` (`x ≤ t`). -/
theorem IsFaddeevPotential.levinKernelRight_eq_goursat {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    {x t : ℝ} (hxt : x ≤ t) :
    levinKernelRight Q x t = (1 / 2 : ℂ) * (∫ s in Ioi ((x + t) / 2), Q s) +
      ∫ u in (0 : ℝ)..((t - x) / 2),
        ∫ w in Ioi ((x + t) / 2 - u), Q w * levinKernelRight Q w (w + 2 * u) := by
  simpa [show (x + t) / 2 - (t - x) / 2 = x from by ring,
    show (x + t) / 2 + (t - x) / 2 = t from by ring] using
    hQ.levinKernelRight_goursat ((x + t) / 2) (η := (t - x) / 2) (by linarith)

/-- Ray `L¹(x, ∞)` integrability of `t ↦ levinKernelRight Q x t` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.integrableOn_levinKernelRight_Ioi {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) (x : ℝ) : IntegrableOn (levinKernelRight Q x) (Ioi x) volume := by
  have hcont : ContinuousOn (levinKernelRight Q x) (Ioi x) :=
    hQ.continuousOn_levinKernelRight.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ (mem_Ioi.mp ht).le
  refine ((hQ.integrableOn_half_tail_avg_Ioi x).1.mul_const
    (Real.exp (faddeevMomentRight Q x))).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hQ.norm_levinKernelRight_le (mem_Ioi.mp ht).le

/-- Integral `L¹(x, ∞)` norm bound `∫_{x}^{∞} ‖A⁺(x, t)‖ dt ≤ σ₁(x) exp(σ₁(x))`. -/
theorem IsFaddeevPotential.setIntegral_norm_levinKernelRight_Ioi_le {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) (x : ℝ) : (∫ t in Ioi x, ‖levinKernelRight Q x t‖) ≤
      faddeevMomentRight Q x * Real.exp (faddeevMomentRight Q x) := by
  obtain ⟨hint, hval⟩ := hQ.integrableOn_half_tail_avg_Ioi x
  exact (setIntegral_mono_on (hQ.integrableOn_levinKernelRight_Ioi x).norm (hint.mul_const _)
    measurableSet_Ioi fun _ ht ↦ hQ.norm_levinKernelRight_le (mem_Ioi.mp ht).le).trans_eq
    (by rw [integral_mul_const, hval])

/-- Ray `L²(x, ∞)` membership of `t ↦ levinKernelRight Q x t` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.memLp_two_levinKernelRight_Ioi {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : MemLp (levinKernelRight Q x) 2 (volume.restrict (Ioi x)) := by
  have hint := hQ.integrableOn_levinKernelRight_Ioi x
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  let B : ℝ := (1 / 2) * faddeevTailRight Q x * Real.exp (faddeevMomentRight Q x)
  refine (hint.norm.const_mul B).mono' (hint.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  have h1 := hQ.antitone_faddeevTailRight (show x ≤ (x + t) / 2 from by linarith [mem_Ioi.mp ht])
  exact mul_le_mul_of_nonneg_right ((hQ.norm_levinKernelRight_le (mem_Ioi.mp ht).le).trans
    (by dsimp [B]; gcongr)) (norm_nonneg _)

/-- Ray `L¹(-∞, x)` integrability of `t ↦ levinKernelLeft Q x t` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.integrableOn_levinKernelLeft_Iio {Q : ℝ → ℂ}
    (hQ : IsFaddeevPotential Q) (x : ℝ) : IntegrableOn (levinKernelLeft Q x) (Iio x) volume :=
  (((integrable_indicator_iff measurableSet_Ioi).mpr
    (hQ.comp_neg.integrableOn_levinKernelRight_Ioi (-x))).comp_neg.integrableOn).congr_fun
    (fun _ ht ↦ by simp [neg_lt_neg (mem_Iio.mp ht), levinKernelLeft_def]) measurableSet_Iio

/-- Ray `L²(-∞, x)` membership of `t ↦ levinKernelLeft Q x t` for `Q ∈ L_{1,1}(ℝ)`. -/
theorem IsFaddeevPotential.memLp_two_levinKernelLeft_Iio {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : MemLp (levinKernelLeft Q x) 2 (volume.restrict (Iio x)) := by
  have hint := hQ.integrableOn_levinKernelLeft_Iio x
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  let B : ℝ := (1 / 2) * faddeevTailRight (fun s ↦ Q (-s)) (-x) *
    Real.exp (faddeevMomentRight (fun s ↦ Q (-s)) (-x))
  refine (hint.norm.const_mul B).mono' (hint.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  have h1 := hQ.comp_neg.antitone_faddeevTailRight
    (show -x ≤ -(x + t) / 2 from by linarith [mem_Iio.mp ht])
  exact mul_le_mul_of_nonneg_right ((hQ.norm_levinKernelLeft_le (mem_Iio.mp ht).le).trans
    (by dsimp [B]; gcongr)) (norm_nonneg _)

/-- **Boundary-ray absolute continuity of `ODE.levinKernelRight`**: for every `x : ℝ` and
`Q ∈ L_{1,1}(ℝ)`, there exists `g ∈ L¹(0, ∞)` such that
`levinKernelRight Q x (x + b) - levinKernelRight Q x x = ∫ u in 0..b, g u` for all `0 ≤ b`. -/
theorem exists_integrableOn_deriv_levinKernelRight_shift {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : ∃ g : ℝ → ℂ, IntegrableOn g (Ioi (0 : ℝ)) volume ∧
      ∀ b : ℝ, 0 ≤ b →
        levinKernelRight Q x (x + b) - levinKernelRight Q x x = ∫ v in (0 : ℝ)..b, g v := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ x < p.2}
  let Φ : ℝ × ℝ → ℂ := S.indicator fun p ↦ Q p.2 * levinKernelRight Q p.2 (p.2 + 2 * p.1)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hopen : IsOpen S :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    have hA_cont : ContinuousOn (fun p : ℝ × ℝ ↦ levinKernelRight Q p.2 (p.2 + 2 * p.1)) S :=
      hQ.continuousOn_levinKernelRight.comp (continuous_snd.prodMk
        (continuous_snd.add (continuous_const.mul continuous_fst))).continuousOn
        fun p hp ↦ show p.2 ≤ p.2 + 2 * p.1 by linarith [hp.1]
    have hΦ_meas : AEStronglyMeasurable Φ (volume.prod volume) :=
      (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
        ((hQ.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).restrict.mul
          (hA_cont.aestronglyMeasurable hopen.measurableSet))
    let f_u : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun u ↦
      (1 / 2) * Real.exp (faddeevMomentRight Q x) * faddeevTailRight Q (x + u)
    have hfu_int : Integrable f_u volume := (integrable_indicator_iff measurableSet_Ioi).mpr <|
      ((((integrable_indicator_iff measurableSet_Ioi).mpr
        (hQ.integrableOn_faddeevTailRight_Ioi x)).comp_add_left x).integrableOn.congr_fun
        (fun u hu ↦ by simp [show x < x + u by linarith [mem_Ioi.mp hu]])
        measurableSet_Ioi).const_mul _
    have hq_ind : Integrable ((Ioi x).indicator fun w : ℝ ↦ ‖Q w‖) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hQ.integrable_norm.integrableOn
    refine (hfu_int.mul_prod hq_ind).mono' hΦ_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp only [Φ, hp, indicator_of_mem, f_u, mem_Ioi.mpr hp.1, mem_Ioi.mpr hp.2, norm_mul]
      rw [mul_comm ‖Q p.2‖]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := hQ.antitone_faddeevTailRight
        (show x + p.1 ≤ (p.2 + (p.2 + 2 * p.1)) / 2 from by linarith [hp.2])
      have h2 := Real.exp_le_exp.mpr (hQ.antitone_faddeevMomentRight hp.2.le)
      have := faddeevTailRight_nonneg Q ((p.2 + (p.2 + 2 * p.1)) / 2)
      have := faddeevTailRight_nonneg Q (x + p.1)
      exact (hQ.norm_levinKernelRight_le (by linarith [hp.1])).trans <|
        (show (1 / 2) * faddeevTailRight Q ((p.2 + (p.2 + 2 * p.1)) / 2) *
            Real.exp (faddeevMomentRight Q p.2) ≤
          (1 / 2) * faddeevTailRight Q (x + p.1) * Real.exp (faddeevMomentRight Q x) by gcongr)
          |>.trans_eq (by ring)
    · simp only [Φ, hp, not_false_eq_true, indicator_of_notMem, norm_zero]
      have hfu_nn : 0 ≤ f_u p.1 := by
        by_cases h1 : 0 < p.1
        · simp only [f_u, mem_Ioi.mpr h1, indicator_of_mem]
          positivity [faddeevTailRight_nonneg Q (x + p.1)]
        · simp [f_u, h1]
      exact mul_nonneg hfu_nn (by by_cases h2 : x < p.2 <;> simp [h2])
  have hΦ_row : ∀ {u : ℝ}, 0 < u →
      (∫ w : ℝ, Φ (u, w)) = ∫ w in Ioi x, Q w * levinKernelRight Q w (w + 2 * u) := fun hu ↦ by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      by_cases hw : x < w <;> simp [Φ, S, hu, hw])
  let S_equiv : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.1, p.2 + (x - p.1)), invFun := fun p ↦ (p.1, p.2 - (x - p.1))
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      continuous_toFun :=
        continuous_fst.prodMk (continuous_snd.add (continuous_const.sub continuous_fst))
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.sub (continuous_const.sub continuous_fst)) }
  have hS_mp : MeasurePreserving S_equiv (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id volume)
      (by fun_prop : Measurable (Function.uncurry fun u z : ℝ ↦ z + (x - u)))
      (Filter.Eventually.of_forall fun u ↦ map_add_right_eq_self volume (x - u))
  let Ψ : ℝ × ℝ → ℂ := Φ ∘ S_equiv
  have hΨ_int : Integrable Ψ (volume.prod volume) :=
    (hS_mp.integrable_comp_emb S_equiv.measurableEmbedding).mpr hΦ_int
  let h₁ : ℝ → ℂ := fun u ↦ -(1 / 2 : ℂ) * Q (x + u)
  let h₂ : ℝ → ℂ := fun u ↦ ∫ w : ℝ, Φ (u, w)
  let h₃ : ℝ → ℂ := fun z ↦ -∫ u : ℝ, Ψ (u, z)
  have hh₁_int : Integrable h₁ volume := (hQ.integrable.comp_add_left x).const_mul _
  have hh₂_int : Integrable h₂ volume := hΦ_int.integral_prod_left
  have hh₃_int : Integrable h₃ volume := hΨ_int.integral_prod_right.neg
  let h : ℝ → ℂ := fun u ↦ h₁ u + h₂ u + h₃ u
  refine ⟨fun v ↦ (1 / 2 : ℂ) * h ((1 / 2) * v),
    (((hh₁_int.add hh₂_int).add hh₃_int).comp_mul_left'
      (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul _ |>.integrableOn, fun b hb ↦ ?_⟩
  have hη : 0 ≤ b / 2 := by linarith
  have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := b) (f := h)
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  simp only [mul_zero, show (1 / 2 : ℝ) * b = b / 2 from by ring, Complex.real_smul,
    show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 from by norm_num, Complex.ofReal_ofNat] at hcomp
  rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc,
    show (1 / 2 : ℂ) * 2 = 1 from by norm_num, one_mul,
    intervalIntegral.integral_add (hh₁_int.intervalIntegrable.add hh₂_int.intervalIntegrable)
      hh₃_int.intervalIntegrable,
    intervalIntegral.integral_add hh₁_int.intervalIntegrable hh₂_int.intervalIntegrable]
  have hI₁ : ∫ u in (0 : ℝ)..(b / 2), h₁ u =
      (1 / 2 : ℂ) * (∫ s in Ioi (x + b / 2), Q s) - (1 / 2 : ℂ) * ∫ s in Ioi x, Q s := by
    have htr := intervalIntegral.integral_comp_add_left (a := 0) (b := b / 2) Q x
    rw [add_zero] at htr
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (s := Ioc x (x + b / 2)) (t := Ioi (x + b / 2))
      hQ.integrable.integrableOn hQ.integrable.integrableOn
    rw [Ioc_union_Ioi_eq_Ioi (by linarith)] at hsplit
    simp only [h₁, intervalIntegral.integral_const_mul, htr,
      intervalIntegral.integral_of_le (by linarith : x ≤ x + b / 2)]
    rw [hsplit]; ring
  have hI₂ : ∫ u in (0 : ℝ)..(b / 2), h₂ u =
      ∫ u in (0 : ℝ)..(b / 2), ∫ w in Ioi x, Q w * levinKernelRight Q w (w + 2 * u) := by
    rw [intervalIntegral.integral_of_le hη, intervalIntegral.integral_of_le hη]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ hΦ_row hu.1
  let Ψ_cut : ℝ × ℝ → ℂ := (univ ×ˢ Ioc 0 (b / 2)).indicator Ψ
  have hΨ_cut_int : Integrable Ψ_cut (volume.prod volume) :=
    hΨ_int.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
  have hΨ_fiber : ∀ u ∈ Ioc 0 (b / 2), (∫ z : ℝ, Ψ_cut (u, z)) =
      ∫ w in Ioc x (x + b / 2 - u), Q w * levinKernelRight Q w (w + 2 * u) := fun u hu ↦ by
    have hz_eq : (fun z : ℝ ↦ Ψ_cut (u, z)) = fun z : ℝ ↦ (Ioc x (x + b / 2 - u)).indicator
        (fun w ↦ Q w * levinKernelRight Q w (w + 2 * u)) (z + (x - u)) := by
      ext z; by_cases hz : z ∈ Ioc 0 (b / 2)
      · have hiff : (0 < u ∧ x < z + (x - u)) ↔ z + (x - u) ∈ Ioc x (x + b / 2 - u) := by
          simp only [mem_Ioc]
          exact ⟨fun ⟨_, hxz⟩ ↦ ⟨hxz, by linarith [hz.2]⟩, fun ⟨hxz, _⟩ ↦ ⟨hu.1, hxz⟩⟩
        by_cases hcond : 0 < u ∧ x < z + (x - u)
        · simp [Ψ_cut, Ψ, Φ, S, S_equiv, hz, hcond.1, hcond.2, (hiff.mp hcond).2]
        · have hnm : z + (x - u) ∉ Ioc x (x + b / 2 - u) := fun hm ↦ hcond (hiff.mpr hm)
          simp [Ψ_cut, Ψ, Φ, S, S_equiv, hz, hcond, hnm]
      · have hnm : z + (x - u) ∉ Ioc x (x + b / 2 - u) := by
          simp only [mem_Ioc, not_and, not_le] at hz ⊢
          intro hxz; linarith [hz (by linarith [hu.1] : 0 < z)]
        simp [Ψ_cut, hz, hnm]
    rw [hz_eq, integral_add_right_eq_self, integral_indicator measurableSet_Ioc]
  have hI₃ : ∫ z in (0 : ℝ)..(b / 2), h₃ z = -∫ u in (0 : ℝ)..(b / 2),
      ∫ w in Ioc x (x + b / 2 - u), Q w * levinKernelRight Q w (w + 2 * u) := by
    change ∫ z in (0 : ℝ)..(b / 2), -∫ u : ℝ, Ψ (u, z) = _
    rw [intervalIntegral.integral_neg, neg_inj, intervalIntegral.integral_of_le hη,
      intervalIntegral.integral_of_le hη]
    have hfub := (integral_prod_symm Ψ_cut hΨ_cut_int).symm.trans (integral_prod Ψ_cut hΨ_cut_int)
    have hL : (∫ z : ℝ, ∫ u : ℝ, Ψ_cut (u, z)) = ∫ z in Ioc 0 (b / 2), ∫ u : ℝ, Ψ (u, z) := by
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ Ioc 0 (b / 2) <;> simp [Ψ_cut, hz])
    have hR : (∫ u : ℝ, ∫ z : ℝ, Ψ_cut (u, z)) = ∫ u in Ioc 0 (b / 2),
        ∫ w in Ioc x (x + b / 2 - u), Q w * levinKernelRight Q w (w + 2 * u) := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioc 0 (b / 2)
      · simp [hu, hΨ_fiber u hu]
      · simp only [hu, not_false_eq_true, indicator_of_notMem]
        have hzero : (fun z : ℝ ↦ Ψ_cut (u, z)) = 0 := funext fun z ↦ by
          by_cases hz : z ∈ Ioc 0 (b / 2)
          · simp [Ψ_cut, Ψ, Φ, S, S_equiv, hz,
              show ¬(0 < u ∧ x < z + (x - u)) from fun ⟨hu0, _⟩ ↦ hu ⟨hu0, by linarith [hz.2]⟩]
          · simp [Ψ_cut, hz]
        simp [hzero]
    rw [hL, hR] at hfub; exact hfub
  rw [hI₁, hI₂, hI₃, hQ.levinKernelRight_eq_goursat (by linarith : x ≤ x + b),
    levinKernelRight_same, show (x + (x + b)) / 2 = x + b / 2 from by ring,
    show (x + b - x) / 2 = b / 2 from by ring]
  have hsplit_goursat : (∫ u in (0 : ℝ)..(b / 2),
      ∫ w in Ioi (x + b / 2 - u), Q w * levinKernelRight Q w (w + 2 * u)) =
      (∫ u in (0 : ℝ)..(b / 2), ∫ w in Ioi x, Q w * levinKernelRight Q w (w + 2 * u)) -
      ∫ u in (0 : ℝ)..(b / 2),
        ∫ w in Ioc x (x + b / 2 - u), Q w * levinKernelRight Q w (w + 2 * u) := by
    simp only [intervalIntegral.integral_of_le hη]
    have hint_big : IntegrableOn (fun u ↦ ∫ w in Ioi x, Q w * levinKernelRight Q w (w + 2 * u))
        (Ioc 0 (b / 2)) volume :=
      hh₂_int.integrableOn.congr_fun (fun _ hu ↦ hΦ_row hu.1) measurableSet_Ioc
    have hint_small : IntegrableOn (fun u ↦
        ∫ w in Ioc x (x + b / 2 - u), Q w * levinKernelRight Q w (w + 2 * u))
        (Ioc 0 (b / 2)) volume :=
      hΨ_cut_int.integral_prod_left.integrableOn.congr_fun hΨ_fiber measurableSet_Ioc
    rw [← integral_sub hint_big hint_small]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hqw := integrableOn_mul_levinKernelRight_shift hQ x (by linarith [hu.1] : 0 ≤ 2 * u)
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (s := Ioc x (x + b / 2 - u)) (t := Ioi (x + b / 2 - u))
      (hqw.mono_set Ioc_subset_Ioi_self) (hqw.mono_set (Ioi_subset_Ioi (by linarith [hu.2])))
    rw [Ioc_union_Ioi_eq_Ioi (by linarith [hu.2])] at hsplit; rw [hsplit]; ring
  rw [hsplit_goursat]; ring

/-- **Boundary-ray absolute continuity of `ODE.levinKernelLeft`**: for every `x : ℝ` and
`Q ∈ L_{1,1}(ℝ)`, there exists `g ∈ L¹(0, ∞)` such that
`levinKernelLeft Q x (x - b) - levinKernelLeft Q x x = ∫ u in 0..b, g u` for all `0 ≤ b`. -/
theorem exists_integrableOn_deriv_levinKernelLeft_shift {Q : ℝ → ℂ} (hQ : IsFaddeevPotential Q)
    (x : ℝ) : ∃ g : ℝ → ℂ, IntegrableOn g (Ioi (0 : ℝ)) volume ∧
      ∀ b : ℝ, 0 ≤ b →
        levinKernelLeft Q x (x - b) - levinKernelLeft Q x x = ∫ v in (0 : ℝ)..b, g v := by
  obtain ⟨g, hg_int, hg_eq⟩ := exists_integrableOn_deriv_levinKernelRight_shift hQ.comp_neg (-x)
  refine ⟨g, hg_int, fun b hb ↦ ?_⟩
  rw [levinKernelLeft_def, levinKernelLeft_def, show -(x - b) = -x + b from by ring, hg_eq b hb]

end ODE
