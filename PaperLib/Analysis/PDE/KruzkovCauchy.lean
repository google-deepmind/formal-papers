module

public import PaperLib.Analysis.PDE.ScalarConservationCauchy

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovCompactness
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovContraction
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovExistence
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Kružkov Boundary Entropy Bridge and Initial-Layer Ramp Trace

Establishes the global Kružkov-to-boundary-entropy bridge and the vanishing initial-layer ramp
trace theorem on $(0, \infty) \times \mathbb{R}$ for
`ScalarConservation.IsBoundaryEntropySolution` under locally Lipschitz scalar fluxes $f :
\mathbb{R} \to \mathbb{R}$ and bounded initial data $u_0 \in L^\infty(\mathbb{R})$, proved under
standard Lean axioms.

## Main declarations

* `ScalarConservation.isBoundaryEntropySolution_of_isKruzkovEntropySolution1D`: bridges global
  1D Kružkov solutions (`TauCeti.PDE.IsKruzkovEntropySolution1D`) to boundary entropy solutions.
* `ScalarConservation.IsBoundaryEntropySolution.tendsto_ramp_init_trace`: vanishing initial-layer
  ramp trace $\lim_{\varepsilon \to 0^+} \varepsilon^{-1} \iint \alpha'(t/\varepsilon) \psi(x)
  |u(t, x) - u_0(x)|\,dt\,dx = 0$.

## References

* Fabio Ancona, Mohamed Bentaibi, Francesco Rossi, *On the continuum limit of the
  Follow-the-Leader model and its stability*, arXiv:2403.11526 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ScalarConservation

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Preliminary Bounds, Mollifiers, and Kružkov Bridge -/

section TraceAndBridges

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 g := hg.of_le (by simp)

private lemma deriv_snd_eq_fderiv_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using
      ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

private lemma continuous_deriv_t_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
    fun p ↦ fderiv ℝ φ p (1, 0) from funext (deriv_fst_eq_fderiv h1)]; fun_prop

private lemma continuous_deriv_x_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
    fun p ↦ fderiv ℝ φ p (0, 1) from funext (deriv_snd_eq_fderiv_real h1)]; fun_prop

private lemma integrable_of_bdd_on_set {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Set X} (hKm : MeasurableSet K) (hK : μ K < (∞ : ℝ≥0∞)) {C : ℝ} {g : X → ℝ}
    (hg : AEStronglyMeasurable g μ) (hb : ∀ x ∈ K, |g x| ≤ C) (hout : ∀ x ∉ K, g x = 0) :
    Integrable g μ := by
  refine ((integrableOn_const (C := max C 0) hK.ne).integrable_indicator hKm).mono' hg
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact (hb x hx).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx, hout x hx, norm_zero]

private lemma measure_restrict_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s K : Set X} (hK : μ K < (∞ : ℝ≥0∞)) : (μ.restrict s) K < (∞ : ℝ≥0∞) :=
  lt_of_le_of_lt (Measure.restrict_apply_le s K) hK

private lemma measure_prod_lt_top {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {A : Set X} {B : Set Y}
    (hA : μ A < (∞ : ℝ≥0∞)) (hB : ν B < (∞ : ℝ≥0∞)) :
    (μ.prod ν) (A ×ˢ B) < (∞ : ℝ≥0∞) := by
  rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hA hB

private lemma ae_abs_le_toReal_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hg : MemLp g ∞ μ) :
    ∀ᵐ x ∂μ, |g x| ≤ (eLpNorm g ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  have h1 : ‖g x‖ₑ ≤ eLpNorm g ∞ μ := by rwa [eLpNorm_exponent_top hg.aestronglyMeasurable]
  simpa [Real.norm_eq_abs, toReal_eNorm] using ENNReal.toReal_mono hg.eLpNorm_lt_top.ne h1

private lemma exists_lipschitzOnWith_Icc {f : ℝ → ℝ} (hf : LocallyLipschitz f) (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) :=
  hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc

private lemma clampIcc_lipschitzWith {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc (-B) B)) :
    LipschitzWith L (fun r : ℝ ↦ f (max (-B) (min B r))) := by
  have hcl : LipschitzWith 1 (fun r : ℝ ↦ max (-B) (min B r)) :=
    (LipschitzWith.id.const_min B).const_max (-B)
  have hmaps : MapsTo (fun r : ℝ ↦ max (-B) (min B r)) univ (Icc (-B) B) :=
    fun _ _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  simpa only [mul_one, lipschitzOnWith_univ, Function.comp_def] using
    hf.comp hcl.lipschitzOnWith hmaps

private lemma lipschitzWith_kruzkovFlux_pair {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc) :
    LipschitzWith (2 * L) (fun ab : ℝ × ℝ ↦ TauCeti.PDE.kruzkovFlux fc ab.2 ab.1) := by
  have hlip : ∀ x z, |fc x - fc z| ≤ (L : ℝ) * |x - z| :=
    fun x z ↦ by simpa [Real.dist_eq] using hfc.dist_le_mul x z
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq]
  have h1 := TauCeti.PDE.abs_kruzkovFlux_sub_le hlip p.2 p.1 q.1
  have h2 : |TauCeti.PDE.kruzkovFlux fc p.2 q.1 - TauCeti.PDE.kruzkovFlux fc q.2 q.1| ≤
      (L : ℝ) * |p.2 - q.2| := by
    rw [TauCeti.PDE.kruzkovFlux_comm fc p.2 q.1, TauCeti.PDE.kruzkovFlux_comm fc q.2 q.1]
    exact TauCeti.PDE.abs_kruzkovFlux_sub_le hlip q.1 p.2 q.2
  have hd1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  push_cast
  linarith [abs_sub_le (TauCeti.PDE.kruzkovFlux fc p.2 p.1)
    (TauCeti.PDE.kruzkovFlux fc p.2 q.1) (TauCeti.PDE.kruzkovFlux fc q.2 q.1),
    mul_le_mul_of_nonneg_left hd1 (NNReal.coe_nonneg L),
    mul_le_mul_of_nonneg_left hd2 (NNReal.coe_nonneg L)]

private lemma abs_kruzkovFlux_le_of_lip {fc : ℝ → ℝ} {L : ℝ≥0} (hfc : LipschitzWith L fc)
    (k u : ℝ) : |TauCeti.PDE.kruzkovFlux fc k u| ≤ (L : ℝ) * |u - k| := by
  have h := TauCeti.PDE.abs_kruzkovFlux_sub_le
    (fun x z ↦ by simpa [Real.dist_eq] using hfc.dist_le_mul x z) k u k
  rwa [TauCeti.PDE.kruzkovFlux_self, sub_zero] at h

private lemma integral_scaled_ramp_deriv_Ioi {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), ε⁻¹ * deriv α ((t - a) / ε) = 1 := by
  have hα1_cd : ContDiff ℝ 1 α := contDiff_one_of_infty hα_cd
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ α ((s - a) / ε))
      (ε⁻¹ * deriv α ((t - a) / ε)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (s - a) / ε) (1 / ε) t :=
      ((hasDerivAt_id t).sub_const a).div_const ε
    simpa only [Function.comp_def, one_div, mul_comm] using
      (hα1_cd.differentiable one_ne_zero ((t - a) / ε)).hasDerivAt.comp t h1
  have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ ε⁻¹ * deriv α ((t - a) / ε)) =
      (Ioc a (a + ε)).indicator (fun t ↦ ε⁻¹ * deriv α ((t - a) / ε)) := by
    ext t
    by_cases hmem : t ∈ Ioc a (a + ε)
    · rw [indicator_of_mem (lt_of_le_of_lt ha hmem.1), indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht0]
        have hnot : (t - a) / ε ∉ tsupport (deriv α) := fun hm ↦ by
          have hoo := hα_ts hm
          rw [mem_Ioo, lt_div_iff₀ hε, div_lt_iff₀ hε] at hoo
          exact hmem ⟨by linarith, by linarith⟩
        simp [eq_zero_of_notMem_tsupport hnot]
      · rw [indicator_of_notMem ht0]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + ε),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
      (Continuous.intervalIntegrable (by
        have hd := hα1_cd.continuous_deriv le_rfl; fun_prop) a (a + ε))]
  rw [show (a + ε - a) / ε = 1 by field_simp; ring, show (a - a) / ε = 0 by simp,
    hα1 1 le_rfl, hα0 0 le_rfl, sub_zero]

private lemma exists_unit_mollifier_1d_bounds :
    ∃ (ρ₀ : ℝ → ℝ) (Mρ : ℝ), ContDiff ℝ ∞ ρ₀ ∧ HasCompactSupport ρ₀ ∧ (∀ z, 0 ≤ ρ₀ z) ∧
      (∀ z, 1 < |z| → ρ₀ z = 0) ∧ (∀ z, 1 < |z| → deriv ρ₀ z = 0) ∧
      (∫ z : ℝ, ρ₀ z = 1) ∧ 0 < Mρ ∧ (∀ z, |ρ₀ z| ≤ Mρ ∧ |deriv ρ₀ z| ≤ Mρ) := by
  obtain ⟨ρ₀, hcd, hcs, hnn, hts, hint1⟩ := exists_unit_mollifier (E := ℝ) zero_lt_one
  have hcd1 : ContDiff ℝ 1 ρ₀ := contDiff_one_of_infty hcd
  obtain ⟨M₀, hM₀⟩ := hcs.isCompact.exists_bound_of_continuousOn
    (hcd.continuous.abs.add (hcd1.continuous_deriv le_rfl).abs).continuousOn
  let Mρ : ℝ := max M₀ 0 + 1
  have hMρ_pos : 0 < Mρ := by dsimp only [Mρ]; positivity
  have hout : ∀ z, 1 < |z| → z ∉ tsupport ρ₀ := fun z hz hm ↦ by
    have hb := hts hm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb; linarith
  refine ⟨ρ₀, Mρ, hcd, hcs, hnn, fun z hz ↦ eq_zero_of_notMem_tsupport (hout z hz),
    fun z hz ↦ deriv_eq_zero_of_notMem_tsupport (hout z hz), hint1, hMρ_pos, fun z ↦ ?_⟩
  by_cases hz : z ∈ tsupport ρ₀
  · have hb := hM₀ z hz
    rw [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      at hb
    dsimp only [Mρ]
    exact ⟨by linarith [abs_nonneg (deriv ρ₀ z), le_max_left M₀ 0],
      by linarith [abs_nonneg (ρ₀ z), le_max_left M₀ 0]⟩
  · rw [eq_zero_of_notMem_tsupport hz, deriv_eq_zero_of_notMem_tsupport hz, abs_zero]
    exact ⟨hMρ_pos.le, hMρ_pos.le⟩

/-- Every global one-dimensional Kružkov entropy solution (`TauCeti.PDE.IsKruzkovEntropySolution1D`)
with continuous flux $f$ and bounded initial datum $u_0 \in L^\infty(\mathbb{R})$ is a global
boundary Kružkov entropy solution (`IsBoundaryEntropySolution`). -/
theorem isBoundaryEntropySolution_of_isKruzkovEntropySolution1D {f : ℝ → ℝ} (hf : Continuous f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : TauCeti.PDE.IsKruzkovEntropySolution1D f u₀ u) :
    IsBoundaryEntropySolution f u₀ u := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  rw [isBoundaryEntropySolution_iff]
  refine ⟨hu.memLp_top, hu₀.locallyIntegrable le_top,
    hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux, fun k φ hφ ↦ ?_⟩
  have hφs := hφ.isSpacetimeTest
  have hφ1 : ContDiff ℝ 1 φ := contDiff_one_of_infty hφs.contDiff
  obtain ⟨Rφ, hRφ⟩ := hφs.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max Rφ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hφ_out : ∀ t x, R < |x| → φ (t, x) = 0 := fun t x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := hRφ hm
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hb
      dsimp only [R] at hx; linarith [(le_max_right |t| |x|).trans hb, le_max_left Rφ 0]
  obtain ⟨α, hα_cd, hα_d_nn, hα0, hα1, hα_01, hα_ts⟩ := exists_smooth_ramp
  have hα1_cd : ContDiff ℝ 1 α := contDiff_one_of_infty hα_cd
  let B : ℝ := max |(eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal|
    |(eLpNorm u₀ ∞ volume).toReal|
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hub : ∀ᵐ p ∂volume.restrict D, |u p.1 p.2| ≤ B :=
    (ae_abs_le_toReal_eLpNorm hu.memLp_top).mono fun p hp ↦
      (hp.trans (le_abs_self _)).trans (le_max_left _ _)
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hf.continuousOn
  have hfu_b : ∀ᵐ p ∂volume.restrict D, |f (u p.1 p.2)| ≤ max Mf 0 :=
    hub.mono fun p hp ↦ by
      have h1 : |f (u p.1 p.2)| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf _ (abs_le.mp hp)
      exact h1.trans (le_max_left _ _)
  have hdt_int := (integrable_deriv_t_smoothCompactTest hφs.isSmoothCompactTestOn_univ).integrableOn
    (s := D)
  have hdx_int := (integrable_deriv_x_smoothCompactTest hφs.isSmoothCompactTestOn_univ).integrableOn
    (s := D)
  have hu_m := hu.memLp_top.aestronglyMeasurable
  have hk_cont : Continuous (TauCeti.PDE.kruzkovFlux f k) := by
    have heq : TauCeti.PDE.kruzkovFlux f k =
        fun v ↦ (f (max v k) - f k) + (f (max k v) - f v) := funext fun v ↦ by
      rw [TauCeti.PDE.kruzkovFlux_apply]
      rcases le_total k v with h | h
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, max_eq_left h, max_eq_right h]; ring
      · by_cases hkv : k ≤ v
        · simp [le_antisymm h hkv]
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hkv, max_eq_right h, max_eq_left h]; ring
    rw [heq]
    exact ((hf.comp (continuous_id.max continuous_const)).sub continuous_const).add
      ((hf.comp (continuous_const.max continuous_id)).sub hf)
  have hmain_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ |u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
          deriv (fun y ↦ φ (p.1, y)) p.2) D volume := by
    have hm1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ |u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1)
        (volume.restrict D) :=
      ((hu_m.sub aestronglyMeasurable_const).norm).mul hdt_int.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
          deriv (fun y ↦ φ (p.1, y)) p.2) (volume.restrict D) := by
      simp_rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
      exact (hk_cont.comp_aestronglyMeasurable hu_m).mul hdx_int.aestronglyMeasurable
    refine ((hdt_int.norm.const_mul (B + |k|)).mono hm1 ?_).add
      ((hdx_int.norm.const_mul (max Mf 0 + |f k|)).mono hm2 ?_)
    · filter_upwards [hub] with p hp
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
        Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hp le_rfl)) (norm_nonneg _)
    · filter_upwards [hfu_b] with p hp
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux,
        TauCeti.PDE.kruzkovFlux_apply]
      split_ifs <;> exact (abs_sub _ _).trans (by linarith [hp, abs_nonneg (f k)])
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  let χ : ℕ → ℝ → ℝ := fun n t ↦ α ((t - ε n) / ε n)
  have hχ_cd : ∀ n, ContDiff ℝ ∞ (χ n) := fun n ↦
    hα_cd.comp ((contDiff_id.sub contDiff_const).div_const (ε n))
  have hχ_deriv : ∀ n t, deriv (χ n) t = (ε n)⁻¹ * deriv α ((t - ε n) / ε n) := fun n t ↦ by
    have h1 : HasDerivAt (fun s ↦ (s - ε n) / ε n) (1 / ε n) t :=
      ((hasDerivAt_id t).sub_const (ε n)).div_const (ε n)
    simpa only [Function.comp_def, one_div, mul_comm] using
      ((hα1_cd.differentiable one_ne_zero _).hasDerivAt.comp t h1).deriv
  let A_seq : ℕ → ℝ := fun n ↦ ∫ p in D, χ n p.1 *
    (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) * deriv (fun y ↦ φ (p.1, y)) p.2)
  let B_seq : ℕ → ℝ := fun n ↦ ∫ p in D, deriv (χ n) p.1 * (|u p.1 p.2 - k| * φ p)
  have hB_int_all : ∀ n, IntegrableOn
      (fun p : ℝ × ℝ ↦ deriv (χ n) p.1 * (|u p.1 p.2 - k| * φ p)) D volume := fun n ↦ by
    have hcd1 := contDiff_one_of_infty (hχ_cd n)
    obtain ⟨Md, hMd⟩ := hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (((hcd1.continuous_deriv le_rfl).comp continuous_fst).mul
        hφs.contDiff.continuous).continuousOn
    refine Integrable.mono'
      (((integrableOn_const (C := (B + |k|) * max Md 0)
          hφs.hasCompactSupport.isCompact.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport φ).measurableSet).integrableOn)
      (((hcd1.continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul
        (((hu_m.sub aestronglyMeasurable_const).norm).mul
          hφs.contDiff.continuous.aestronglyMeasurable)) ?_
    filter_upwards [hub] with p hp
    by_cases hpt : p ∈ tsupport φ
    · rw [indicator_of_mem hpt]
      have h10 : |deriv (χ n) p.1 * φ p| ≤ Md := by simpa [Real.norm_eq_abs] using hMd p hpt
      have h1 : |deriv (χ n) p.1 * φ p| ≤ max Md 0 := h10.trans (le_max_left _ _)
      have h2 : |u p.1 p.2 - k| ≤ B + |k| := (abs_sub _ _).trans (add_le_add hp le_rfl)
      rw [Real.norm_eq_abs, show deriv (χ n) p.1 * (|u p.1 p.2 - k| * φ p) =
        |u p.1 p.2 - k| * (deriv (χ n) p.1 * φ p) by ring, abs_mul, abs_abs]
      exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    · rw [indicator_of_notMem hpt, eq_zero_of_notMem_tsupport hpt]; simp
  have hineq_n : ∀ n, 0 ≤ A_seq n + B_seq n := fun n ↦ by
    let φn : ℝ × ℝ → ℝ := fun p ↦ χ n p.1 * φ p
    have hφn_test : IsNonnegSmoothCompactTestOn D φn := by
      refine ⟨⟨((hχ_cd n).comp contDiff_fst).mul hφs.contDiff,
        HasCompactSupport.of_support_subset_isCompact hφs.hasCompactSupport.isCompact
          fun p hp ↦ subset_tsupport φ fun h0 ↦ hp (by simp [φn, h0]), fun p hp ↦ ?_⟩,
        fun p ↦ mul_nonneg (hα_01 _).1 (hφ.nonneg p)⟩
      have hsub : tsupport φn ⊆ Icc (ε n) (2 * ε n + max Rφ 0 + 1) ×ˢ univ :=
        closure_minimal (fun q hq ↦ by
          have hne : χ n q.1 ≠ 0 := fun h0 ↦ hq (by simp [φn, h0])
          have hgt : 0 < (q.1 - ε n) / ε n := by
            by_contra hle; exact hne (hα0 _ (not_lt.mp hle))
          rw [div_pos_iff_of_pos_right (hε_pos n)] at hgt
          have hφq := hRφ (subset_tsupport φ fun h0 ↦ hq (by dsimp only [φn]; rw [h0, mul_zero]))
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hφq
          have hqt : q.1 ≤ Rφ := (le_abs_self _).trans ((le_max_left _ _).trans hφq)
          exact ⟨⟨by linarith, by linarith [le_max_left Rφ 0, hε_pos n]⟩, trivial⟩)
          (isClosed_Icc.prod isClosed_univ)
      exact ⟨lt_of_lt_of_le (hε_pos n) (hsub hp).1.1, trivial⟩
    have hent := hu.satisfiesKruzkovEntropy1DOn.entropy_ineq k hφn_test
    have hdt_φn : ∀ p : ℝ × ℝ, deriv (fun s ↦ φn (s, p.2)) p.1 =
        deriv (χ n) p.1 * φ p + χ n p.1 * deriv (fun s ↦ φ (s, p.2)) p.1 := fun p ↦
      ((((contDiff_one_of_infty (hχ_cd n)).differentiable one_ne_zero p.1).hasDerivAt).mul
        (((hφ1.comp (contDiff_id.prodMk contDiff_const)).differentiable
          one_ne_zero p.1).hasDerivAt)).deriv
    have hdx_φn : ∀ p : ℝ × ℝ, deriv (fun y ↦ φn (p.1, y)) p.2 =
        χ n p.1 * deriv (fun y ↦ φ (p.1, y)) p.2 := fun p ↦
      (((hφ1.comp (contDiff_const.prodMk contDiff_id)).differentiable
        one_ne_zero p.2).hasDerivAt.const_mul (χ n p.1)).deriv
    have hA_int : IntegrableOn (fun p : ℝ × ℝ ↦ χ n p.1 *
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
            deriv (fun y ↦ φ (p.1, y)) p.2)) D volume := by
      refine hmain_int.norm.mono
        (((hχ_cd n).continuous.comp continuous_fst).aestronglyMeasurable.mul
          hmain_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hα_01 _).1, Real.norm_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα_01 _).2
    have hrew : ∫ p in D,
        (|Function.uncurry u p - k| * deriv (fun s ↦ φn (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux f k (Function.uncurry u p) *
            deriv (fun w ↦ φn (p.1, w)) p.2) = A_seq n + B_seq n := by
      dsimp only [A_seq, B_seq]
      rw [← integral_add hA_int (hB_int_all n)]
      refine setIntegral_congr_fun hD_meas fun p _ ↦ ?_
      dsimp only [Function.uncurry]
      rw [hdt_φn p, hdx_φn p, ← TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]; ring
    rwa [hrew] at hent
  have hA_lim : Tendsto A_seq atTop (𝓝 (∫ p in D,
      (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (u p.1 p.2 - k) * (f (u p.1 p.2) - f k) *
          deriv (fun y ↦ φ (p.1, y)) p.2))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (((hχ_cd n).continuous.comp continuous_fst).aestronglyMeasurable.mul
        hmain_int.aestronglyMeasurable)) hmain_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hα_01 _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hα_01 _).2) ?_
    filter_upwards [ae_restrict_mem hD_meas] with p hp
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / p.1)
    have hev : ∀ᶠ n : ℕ in atTop, χ n p.1 = 1 := eventually_atTop.mpr ⟨N, fun n hn ↦ hα1 _ <| by
      change 1 ≤ (p.1 - ε n) / ε n
      rw [le_div_iff₀ (hε_pos n), one_mul]
      have hlt : 2 * ε n < p.1 := by
        dsimp only [ε]
        rw [show 2 * ((n : ℝ) + 2)⁻¹ = 2 / ((n : ℝ) + 2) by ring,
          div_lt_iff₀ (by positivity), mul_comm p.1, ← div_lt_iff₀ hp.1]
        exact hN.trans_le (by exact_mod_cast (Nat.le_add_right n 2).trans' hn)
      linarith⟩
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by dsimp only; rw [hn, one_mul])
  have hB_lim : Tendsto B_seq atTop (𝓝 (∫ x : ℝ, |u₀ x - k| * φ (0, x))) := by
    let Kx : Set ℝ := Icc (-R) R
    have hKx_comp : IsCompact Kx := isCompact_Icc
    obtain ⟨Mφ, hMφ⟩ := hφs.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      hφs.contDiff.continuous.continuousOn
    let Cφ : ℝ := max Mφ 0 + 1
    have hCφ_pos : 0 < Cφ := by positivity
    have hφ_uc := hφs.hasCompactSupport.uniformContinuous_of_continuous hφs.contDiff.continuous
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ_φ, hδ_φ_pos, hδ_φ⟩ := Metric.uniformContinuous_iff.mp hφ_uc
      (η / (3 * ((B + |k| + 1) * (2 * R + 1)))) (div_pos hη (by positivity))
    have hmem_l1 : {t : ℝ | eLpNorm (fun x ↦ u t x - u 0 x) 1 (volume.restrict Kx) <
        ENNReal.ofReal (η / (3 * Cφ))} ∈ 𝓝[Ici 0] (0 : ℝ) :=
      (hu.tendsto_l1 hKx_comp (t₀ := 0) le_rfl).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (div_pos hη (by positivity))))
    rw [Metric.mem_nhdsWithin_iff] at hmem_l1
    obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := hmem_l1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_lim (min (δ_φ / 3) (δ_u / 3))
      (lt_min (by positivity) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hε_small := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hε_small
    have h2ε_φ : 2 * ε n < δ_φ := by linarith [hε_small.trans_le (min_le_left _ _)]
    have h2ε_u : 2 * ε n < δ_u := by linarith [hε_small.trans_le (min_le_right _ _)]
    have hB_fub : B_seq n = ∫ t in Ioi (0 : ℝ),
        deriv (χ n) t * ∫ x : ℝ, |u t x - k| * φ (t, x) := by
      dsimp only [B_seq, D]
      rw [setIntegral_Ioi_prod_univ_eq_iterated_tx (hB_int_all n)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        integral_const_mul (deriv (χ n) t) (fun x ↦ |u t x - k| * φ (t, x))
    let I0 : ℝ := ∫ x : ℝ, |u₀ x - k| * φ (0, x)
    have hχ_int1 : ∫ t in Ioi (0 : ℝ), deriv (χ n) t = 1 := by
      simp_rw [hχ_deriv n]
      exact integral_scaled_ramp_deriv_Ioi hα_cd hα0 hα1 hα_ts (hε_pos n).le (hε_pos n)
    have hχ_nn_d : ∀ t, 0 ≤ deriv (χ n) t := fun t ↦ by
      rw [hχ_deriv n]; exact mul_nonneg (inv_nonneg.mpr (hε_pos n).le) (hα_d_nn _)
    have hχ_supp_d : ∀ t ∉ Ioo (ε n) (2 * ε n), deriv (χ n) t = 0 := fun t ht ↦ by
      rw [hχ_deriv n]
      have hnot : (t - ε n) / ε n ∉ tsupport (deriv α) := fun hm ↦ by
        have hoo := hα_ts hm
        rw [mem_Ioo, lt_div_iff₀ (hε_pos n), div_lt_iff₀ (hε_pos n)] at hoo
        exact ht ⟨by linarith, by linarith⟩
      simp [eq_zero_of_notMem_tsupport hnot]
    have hχ_intOn : IntegrableOn (deriv (χ n)) (Ioi (0 : ℝ)) volume := by
      have hcd1 := contDiff_one_of_infty (hχ_cd n)
      refine (Continuous.integrable_of_hasCompactSupport (hcd1.continuous_deriv le_rfl) ?_
        ).integrableOn
      exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := ε n) (b := 2 * ε n))
        fun t ht ↦ Classical.byContradiction fun hni ↦
          ht (hχ_supp_d t fun hoo ↦ hni ⟨hoo.1.le, hoo.2.le⟩)
    have hslice_err : ∀ t ∈ Ioo (ε n) (2 * ε n),
        |(∫ x : ℝ, |u t x - k| * φ (t, x)) - I0| ≤ 2 * (η / 3) := fun t ht ↦ by
      have ht_nn : 0 ≤ t := by linarith [ht.1, hε_pos n]
      have hI0_u0 : I0 = ∫ x in Kx, |u 0 x - k| * φ (0, x) := by
        have h1 : I0 = ∫ x : ℝ, |u 0 x - k| * φ (0, x) :=
          integral_congr_ae (hu.ae_eq_zero.symm.mono fun x hx ↦ by dsimp only; rw [hx])
        rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx; simp [hφ_out 0 x (not_le.mp fun hle ↦ hx (abs_le.mp hle))]
      have hIt_Kx : (∫ x : ℝ, |u t x - k| * φ (t, x)) = ∫ x in Kx, |u t x - k| * φ (t, x) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro x hx; simp [hφ_out t x (not_le.mp fun hle ↦ hx (abs_le.mp hle))]
      rw [hIt_Kx, hI0_u0]
      have hi_ut := (hu.locallyIntegrable ht_nn).integrableOn_isCompact hKx_comp
      have hi_u0 := (hu.locallyIntegrable le_rfl).integrableOn_isCompact hKx_comp
      have hi_ut_k : IntegrableOn (fun x ↦ |u t x - k|) Kx volume :=
        (hi_ut.sub (integrableOn_const hKx_comp.measure_lt_top.ne)).abs
      have hi_u0_k : IntegrableOn (fun x ↦ |u 0 x - k|) Kx volume :=
        (hi_u0.sub (integrableOn_const hKx_comp.measure_lt_top.ne)).abs
      have hi1 : IntegrableOn (fun x ↦ |u t x - k| * φ (t, x)) Kx volume := hi_ut_k.mul_continuousOn
        (hφs.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hKx_comp
      have hi2 : IntegrableOn (fun x ↦ |u 0 x - k| * φ (t, x)) Kx volume := hi_u0_k.mul_continuousOn
        (hφs.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hKx_comp
      have hi3 : IntegrableOn (fun x ↦ |u 0 x - k| * φ (0, x)) Kx volume := hi_u0_k.mul_continuousOn
        (hφs.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hKx_comp
      have ha : IntegrableOn (fun x ↦ |(|u t x - k| - |u 0 x - k|) * φ (t, x)|) Kx volume := by
        have hbase : IntegrableOn (fun x ↦ (|u t x - k| - |u 0 x - k|) * φ (t, x)) Kx volume :=
          (hi1.sub hi2).congr_fun (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
        exact hbase.abs
      have hb : IntegrableOn (fun x ↦ |u 0 x - k| * |φ (t, x) - φ (0, x)|) Kx volume :=
        hi_u0_k.mul_continuousOn (continuous_abs.comp
          ((hφs.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).sub
            (hφs.contDiff.continuous.comp (continuous_const.prodMk continuous_id)))).continuousOn
          hKx_comp
      rw [← integral_sub hi1 hi3]
      have htri : |(∫ x in Kx, (|u t x - k| * φ (t, x) - |u 0 x - k| * φ (0, x)))| ≤
          (∫ x in Kx, |(|u t x - k| - |u 0 x - k|) * φ (t, x)|) +
            ∫ x in Kx, |u 0 x - k| * |φ (t, x) - φ (0, x)| := by
        rw [← integral_add ha hb]
        refine abs_integral_le_integral_abs.trans (setIntegral_mono (hi1.sub hi3).abs (ha.add hb)
          fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        calc |(|u t x - k| * φ (t, x) - |u 0 x - k| * φ (0, x))|
            = |(|u t x - k| - |u 0 x - k|) * φ (t, x) +
                |u 0 x - k| * (φ (t, x) - φ (0, x))| := by ring_nf
          _ ≤ |(|u t x - k| - |u 0 x - k|) * φ (t, x)| +
                |(|u 0 x - k| * (φ (t, x) - φ (0, x)))| := abs_add_le _ _
          _ = _ := by rw [abs_mul |u 0 x - k|, abs_abs]
      have hp1 : ∫ x in Kx, |(|u t x - k| - |u 0 x - k|) * φ (t, x)| ≤ η / 3 := by
        have heLp := hδ_u ⟨Metric.mem_ball.mpr (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_nn]; linarith [ht.2]), ht_nn⟩
        have hsub_int : IntegrableOn (fun x ↦ u t x - u 0 x) Kx volume := hi_ut.sub hi_u0
        have hl1_lt : ∫ x in Kx, |u t x - u 0 x| < η / (3 * Cφ) := by
          dsimp only [Set.mem_ofPred_eq] at heLp
          rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int] at heLp
          simpa [Real.norm_eq_abs] using
            (ENNReal.ofReal_lt_ofReal_iff (div_pos hη (by positivity))).mp heLp
        have hφ_b : ∀ x, |φ (t, x)| ≤ Cφ := fun x ↦ by
          by_cases hm : (t, x) ∈ tsupport φ
          · have h1 : |φ (t, x)| ≤ Mφ := by simpa [Real.norm_eq_abs] using hMφ (t, x) hm
            dsimp only [Cφ]; linarith [le_max_left Mφ 0]
          · rw [eq_zero_of_notMem_tsupport hm, abs_zero]; exact hCφ_pos.le
        calc ∫ x in Kx, |(|u t x - k| - |u 0 x - k|) * φ (t, x)|
            ≤ ∫ x in Kx, Cφ * |u t x - u 0 x| := by
              refine setIntegral_mono ha (hsub_int.abs.const_mul Cφ) fun x ↦ ?_
              rw [abs_mul, mul_comm]
              exact mul_le_mul (hφ_b x)
                ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by ring_nf)) (abs_nonneg _) hCφ_pos.le
          _ = Cφ * ∫ x in Kx, |u t x - u 0 x| := integral_const_mul _ _
          _ ≤ Cφ * (η / (3 * Cφ)) := mul_le_mul_of_nonneg_left hl1_lt.le hCφ_pos.le
          _ = η / 3 := by field_simp
      have hp2 : ∫ x in Kx, |u 0 x - k| * |φ (t, x) - φ (0, x)| ≤ η / 3 := by
        let eps_φ : ℝ := η / (3 * ((B + |k| + 1) * (2 * R + 1)))
        have hφ_diff : ∀ x, |φ (t, x) - φ (0, x)| ≤ eps_φ := fun x ↦ by
          have hd := hδ_φ (a := (t, x)) (b := (0, x)) (by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht_nn]
            exact max_lt (by linarith [ht.2]) hδ_φ_pos)
          rw [Real.dist_eq] at hd; exact hd.le
        have hu0_ae_b : ∀ᵐ x ∂volume.restrict Kx, |u 0 x - k| ≤ B + |k| := by
          filter_upwards [ae_restrict_of_ae hu.ae_eq_zero,
            ae_restrict_of_ae (ae_abs_le_toReal_eLpNorm hu₀)] with x hx0 hxb
          rw [hx0]
          exact (abs_sub _ _).trans
            (add_le_add ((hxb.trans (le_abs_self _)).trans (le_max_right _ _)) le_rfl)
        calc ∫ x in Kx, |u 0 x - k| * |φ (t, x) - φ (0, x)|
            ≤ ∫ _x in Kx, (B + |k|) * eps_φ := by
              refine integral_mono_ae hb (integrableOn_const hKx_comp.measure_lt_top.ne) ?_
              filter_upwards [hu0_ae_b] with x hxb
              exact mul_le_mul hxb (hφ_diff x) (abs_nonneg _) (by positivity)
          _ = ((2 * R) * (B + |k|)) * eps_φ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                show R - -R = 2 * R by ring, ENNReal.toReal_ofReal (by positivity)]; ring
          _ ≤ ((B + |k| + 1) * (2 * R + 1)) * eps_φ := by
              have hfac : (2 * R) * (B + |k|) ≤ (B + |k| + 1) * (2 * R + 1) := by
                nlinarith [hB_nn, abs_nonneg k, hR_pos]
              exact mul_le_mul_of_nonneg_right hfac (by dsimp only [eps_φ]; positivity)
          _ = η / 3 := by
              dsimp only [eps_φ]
              have hne : (B + |k| + 1) * (2 * R + 1) ≠ 0 := by positivity
              field_simp [hne]
      linarith
    change dist (B_seq n) I0 < η
    rw [Real.dist_eq, hB_fub]
    have hI0_int : I0 = ∫ t in Ioi (0 : ℝ), deriv (χ n) t * I0 := by
      rw [integral_mul_const, hχ_int1, one_mul]
    have hslice_int : IntegrableOn
        (fun t : ℝ ↦ deriv (χ n) t * ∫ x : ℝ, |u t x - k| * φ (t, x)) (Ioi (0 : ℝ)) volume := by
      have hB_prod : Integrable (fun p : ℝ × ℝ ↦ deriv (χ n) p.1 * (|u p.1 p.2 - k| * φ p))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have h1 := hB_int_all n
        change Integrable _ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) at h1
        rwa [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h1
      exact hB_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun t ↦
        integral_const_mul (deriv (χ n) t) _)
    rw [show (∫ t in Ioi (0 : ℝ), deriv (χ n) t * ∫ x : ℝ, |u t x - k| * φ (t, x)) - I0 =
      (∫ t in Ioi (0 : ℝ), deriv (χ n) t * ∫ x : ℝ, |u t x - k| * φ (t, x)) -
        ∫ t in Ioi (0 : ℝ), deriv (χ n) t * I0 by rw [← hI0_int],
      ← integral_sub hslice_int (hχ_intOn.mul_const I0)]
    have hle : |(∫ t in Ioi (0 : ℝ),
          (deriv (χ n) t * (∫ x : ℝ, |u t x - k| * φ (t, x)) - deriv (χ n) t * I0))| ≤
        2 * (η / 3) := by
      calc |(∫ t in Ioi (0 : ℝ), _)|
          ≤ ∫ t in Ioi (0 : ℝ), |deriv (χ n) t * (∫ x : ℝ, |u t x - k| * φ (t, x)) -
              deriv (χ n) t * I0| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioi (0 : ℝ), deriv (χ n) t * (2 * (η / 3)) :=
            setIntegral_mono_on (hslice_int.sub (hχ_intOn.mul_const I0)).abs
              (hχ_intOn.mul_const _) measurableSet_Ioi fun t _ ↦ by
                by_cases ht : t ∈ Ioo (ε n) (2 * ε n)
                · rw [← mul_sub, abs_mul, abs_of_nonneg (hχ_nn_d t)]
                  exact mul_le_mul_of_nonneg_left (hslice_err t ht) (hχ_nn_d t)
                · simp [hχ_supp_d t ht]
        _ = 2 * (η / 3) := by rw [integral_mul_const, hχ_int1, one_mul]
    linarith
  exact ge_of_tendsto (hA_lim.add hB_lim) (Filter.Eventually.of_forall hineq_n)

end TraceAndBridges

/-! ### Section 2: Measurable Bounded Representatives and Initial-Layer Ramp Trace -/

section RampInitTrace

private lemma integrableOn_mul_of_ae_bdd_compactSupport {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {s : Set X} {C : ℝ} (hC : 0 ≤ C) {g φ : X → ℝ}
    (hg : AEStronglyMeasurable g (μ.restrict s)) (hgb : ∀ᵐ x ∂μ.restrict s, |g x| ≤ C)
    (hφ : Continuous φ) (hcs : HasCompactSupport φ) :
    IntegrableOn (fun x ↦ g x * φ x) s μ := by
  obtain ⟨M, hM⟩ := hcs.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.mono'
    (((integrableOn_const (C := C * max M 0)
        hcs.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport φ).measurableSet).integrableOn)
    (hg.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [hgb] with x hx
  by_cases hxt : x ∈ tsupport φ
  · rw [indicator_of_mem hxt, Real.norm_eq_abs, abs_mul]
    have h1 : |φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hxt
    exact mul_le_mul hx (h1.trans (le_max_left _ _)) (abs_nonneg _) hC
  · rw [indicator_of_notMem hxt, eq_zero_of_notMem_tsupport hxt, mul_zero, norm_zero]

private lemma exists_measurable_bdd_boundaryRep {f u₀ : ℝ → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ} (hu : IsBoundaryEntropySolution f u₀ u) :
    ∃ (B : ℝ) (u₀' : ℝ → ℝ) (u' : ℝ → ℝ → ℝ),
      0 ≤ B ∧ Measurable u₀' ∧ Measurable (Function.uncurry u') ∧
      (∀ x, |u₀' x| ≤ B) ∧ (∀ t x, |u' t x| ≤ B) ∧
      u₀ =ᵐ[volume] u₀' ∧
      Function.uncurry u =ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ univ)] Function.uncurry u' ∧
      IsBoundaryEntropySolution f u₀' u' := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let B : ℝ := max |(eLpNorm (Function.uncurry u) ∞ (volume.restrict D)).toReal|
    |(eLpNorm u₀ ∞ volume).toReal|
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  let u₀_raw : ℝ → ℝ := hu₀.aestronglyMeasurable.mk u₀
  let u_raw : ℝ × ℝ → ℝ := hu.memLp_top.aestronglyMeasurable.mk (Function.uncurry u)
  let u₀' : ℝ → ℝ := fun x ↦ max (-B) (min B (u₀_raw x))
  let u' : ℝ → ℝ → ℝ := fun t x ↦ max (-B) (min B (u_raw (t, x)))
  have hu₀'_m : Measurable u₀' := measurable_const.sup
    (measurable_const.inf hu₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have hu'_m : Measurable (Function.uncurry u') := measurable_const.sup
    (measurable_const.inf hu.memLp_top.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have hu₀'_b : ∀ x, |u₀' x| ≤ B := fun _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu'_b : ∀ t x, |u' t x| ≤ B := fun _ _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu₀_ae : u₀ =ᵐ[volume] u₀' := by
    filter_upwards [hu₀.aestronglyMeasurable.ae_eq_mk, ae_abs_le_toReal_eLpNorm hu₀] with x hmk hb
    have hb' : |u₀_raw x| ≤ B := (hmk ▸ hb).trans ((le_abs_self _).trans (le_max_right _ _))
    dsimp only [u₀']; rw [min_eq_right (abs_le.mp hb').2, max_eq_right (abs_le.mp hb').1]; exact hmk
  have hu_ae : Function.uncurry u =ᵐ[volume.restrict D] Function.uncurry u' := by
    filter_upwards [hu.memLp_top.aestronglyMeasurable.ae_eq_mk,
      ae_abs_le_toReal_eLpNorm hu.memLp_top] with p hmk hb
    have hb' : |u_raw p| ≤ B := (hmk ▸ hb).trans ((le_abs_self _).trans (le_max_left _ _))
    change Function.uncurry u p = max (-B) (min B (u_raw p))
    rw [min_eq_right (abs_le.mp hb').2, max_eq_right (abs_le.mp hb').1]; exact hmk
  exact ⟨B, u₀', u', hB, hu₀'_m, hu'_m, hu₀'_b, hu'_b, hu₀_ae, hu_ae, hu.congr_ae hu₀_ae hu_ae⟩

private lemma ramp_trace_const_bound {fc u₀' : ℝ → ℝ} {L_B : ℝ≥0} (hfc_lip : LipschitzWith L_B fc)
    {B : ℝ} (_hB : 0 ≤ B) (_hu₀'_m : Measurable u₀') (_hu₀'_b : ∀ x, |u₀' x| ≤ B)
    {u' : ℝ → ℝ → ℝ} (hu'_m : Measurable (Function.uncurry u')) (hu'_b : ∀ t x, |u' t x| ≤ B)
    (hfc_sol : IsBoundaryEntropySolution fc u₀' u')
    {α : ℝ → ℝ} (hα_cd : ContDiff ℝ ∞ α) (_hα_d_nn : ∀ s, 0 ≤ deriv α s)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1) (hα_01 : ∀ s, 0 ≤ α s ∧ α s ≤ 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1)
    {θ : ℝ → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ) (hθ_nn : ∀ x, 0 ≤ θ x)
    (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ p in Ioi (0 : ℝ) ×ˢ univ, (ε⁻¹ * deriv α (p.1 / ε)) * θ p.2 * |u' p.1 p.2 - k| ≤
        C * ε + ∫ x : ℝ, θ x * |u₀' x - k| := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  have hα1_cd : ContDiff ℝ 1 α := contDiff_one_of_infty hα_cd
  have hθ1_cd : ContDiff ℝ 1 θ := contDiff_one_of_infty hθ_cd
  obtain ⟨Rθ₀, hRθ₀⟩ := hθ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let Rθ : ℝ := max Rθ₀ 0 + 1
  have hRθ_pos : 0 < Rθ := by dsimp only [Rθ]; positivity
  have hθ_not_ts : ∀ x, Rθ < |x| → x ∉ tsupport θ := fun x hx hm ↦ by
    have hb := hRθ₀ hm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    dsimp only [Rθ] at hx; linarith [le_max_left Rθ₀ 0]
  obtain ⟨Md₀, hMd₀⟩ := (isCompact_Icc (a := -Rθ) (b := Rθ)).exists_bound_of_continuousOn
    (hθ1_cd.continuous_deriv le_rfl).abs.continuousOn
  let Md : ℝ := max Md₀ 0 + 1
  have hMd_pos : 0 < Md := by dsimp only [Md]; positivity
  have hdθ_bdd : ∀ x, |deriv θ x| ≤ Md := fun x ↦ by
    by_cases hx : |x| ≤ Rθ
    · have hb : |deriv θ x| ≤ Md₀ := by simpa [Real.norm_eq_abs] using hMd₀ x (abs_le.mp hx)
      dsimp only [Md]; linarith [le_max_left Md₀ 0]
    · rw [deriv_eq_zero_of_notMem_tsupport (hθ_not_ts x (not_le.mp hx)), abs_zero]
      exact hMd_pos.le
  let C : ℝ := (2 * Rθ) * ((L_B : ℝ) * (B + |k|) + 1) * Md
  refine ⟨C, by dsimp only [C]; positivity, fun ε hε_pos hε_half ↦ ?_⟩
  let b_t : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let τ_t : ℝ → ℝ := fun t ↦ b_t t * (1 - α (t / ε))
  let w_t : ℝ → ℝ := fun t ↦ ε⁻¹ * deriv α (t / ε)
  have hτ_cd : ContDiff ℝ ∞ τ_t :=
    b_t.contDiff.mul (contDiff_const.sub (hα_cd.comp (contDiff_id.div_const ε)))
  have hw_cd : ContDiff ℝ ∞ w_t :=
    contDiff_const.mul ((contDiff_infty_iff_deriv.mp hα_cd).2.comp (contDiff_id.div_const ε))
  have hτ_nn : ∀ t, 0 ≤ τ_t t := fun _ ↦ mul_nonneg b_t.nonneg (sub_nonneg.mpr (hα_01 _).2)
  have hτ_out : ∀ t ≥ ε, τ_t t = 0 := fun t ht ↦ by
    dsimp only [τ_t]; rw [hα1 (t / ε) ((one_le_div hε_pos).mpr ht), sub_self, mul_zero]
  have hw_supp : ∀ t ∉ Ioo (0 : ℝ) ε, w_t t = 0 := fun t ht ↦ by
    dsimp only [w_t]
    have hnot : t / ε ∉ tsupport (deriv α) := fun hm ↦ by
      have hoo := hα_ts hm
      rw [mem_Ioo, lt_div_iff₀ hε_pos, div_lt_iff₀ hε_pos] at hoo
      exact ht ⟨by linarith, by linarith⟩
    rw [eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hτ_deriv : ∀ t > 0, deriv τ_t t = -w_t t := fun t ht ↦ by
    by_cases ht1 : t < 1
    · have hev : τ_t =ᶠ[𝓝 t] fun s ↦ 1 - α (s / ε) := by
        filter_upwards [Ioo_mem_nhds (by linarith : -1 < t) ht1] with s hs
        dsimp only [τ_t]
        rw [b_t.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          exact abs_le.mpr ⟨hs.1.le, hs.2.le⟩), one_mul]
      rw [hev.deriv_eq]
      have hc : HasDerivAt (fun s : ℝ ↦ s / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
      have ha : HasDerivAt (fun s : ℝ ↦ α (s / ε)) (deriv α (t / ε) * (1 / ε)) t :=
        (hα1_cd.differentiable one_ne_zero (t / ε)).hasDerivAt.comp t hc
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - α (s / ε)) (-w_t t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ha using 1
        dsimp only [w_t]; ring
      exact hd1.deriv
    · have hev : τ_t =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (by linarith [not_lt.mp ht1] : ε < t)] with s hs
        exact hτ_out s hs.le
      rw [hev.deriv_eq, deriv_const, hw_supp t (fun hoo ↦ by linarith [hoo.2, not_lt.mp ht1]),
        neg_zero]
  let φ : ℝ × ℝ → ℝ := fun p ↦ τ_t p.1 * θ p.2
  have hφ_test : IsNonnegSpacetimeTest φ := by
    rw [isNonnegSpacetimeTest_iff, isSpacetimeTest_iff]
    refine ⟨⟨(hτ_cd.comp contDiff_fst).mul (hθ_cd.comp contDiff_snd),
      HasCompactSupport.of_support_subset_isCompact
        (b_t.hasCompactSupport.isCompact.prod hθ_cs.isCompact) fun p hp ↦
          ⟨subset_tsupport (b_t : ℝ → ℝ) fun h0 ↦ hp (by simp [φ, τ_t, h0]),
            subset_tsupport θ fun h0 ↦ hp (by simp [φ, h0])⟩⟩,
      fun p ↦ mul_nonneg (hτ_nn _) (hθ_nn _)⟩
  have hent := hfc_sol.entropy_ineq k hφ_test
  have hdt_φ : ∀ p ∈ D, deriv (fun s ↦ φ (s, p.2)) p.1 = -w_t p.1 * θ p.2 := fun p hp ↦ by
    rw [(((contDiff_one_of_infty hτ_cd).differentiable one_ne_zero p.1).hasDerivAt.mul_const
      (θ p.2)).deriv, hτ_deriv p.1 hp.1]
  have hdx_φ : ∀ p : ℝ × ℝ, deriv (fun z ↦ φ (p.1, z)) p.2 = τ_t p.1 * deriv θ p.2 := fun p ↦
    (((hθ1_cd.differentiable one_ne_zero p.2).hasDerivAt).const_mul (τ_t p.1)).deriv
  have hwθ_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ w_t p.1 * θ p.2) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := 0) (b := ε)).prod hθ_cs.isCompact) fun p hp ↦
        ⟨Classical.byContradiction fun ht ↦ hp (by
          dsimp only; rw [hw_supp p.1 (fun hoo ↦ ht ⟨hoo.1.le, hoo.2.le⟩), zero_mul]),
          subset_tsupport θ fun h0 ↦ hp (by dsimp only; rw [h0, mul_zero])⟩
  have hi_dt : IntegrableOn (fun p : ℝ × ℝ ↦ -(w_t p.1 * θ p.2 * |u' p.1 p.2 - k|)) D volume :=
    (integrableOn_mul_of_ae_bdd_compactSupport (s := D) (C := B + |k|) (by positivity)
      (g := fun p : ℝ × ℝ ↦ |u' p.1 p.2 - k|)
      ((continuous_abs.measurable.comp (hu'_m.sub measurable_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hu'_b p.1 p.2) le_rfl))
      (((hw_cd.continuous.comp continuous_fst).mul (hθ_cd.continuous.comp continuous_snd)).neg)
      hwθ_cs.neg).congr_fun (fun p _ ↦ by
        change |u' p.1 p.2 - k| * (-(w_t p.1 * θ p.2)) = -(w_t p.1 * θ p.2 * |u' p.1 p.2 - k|)
        ring) hD_meas
  have hτdθ_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ τ_t p.1 * deriv θ p.2) :=
    HasCompactSupport.of_support_subset_isCompact
      (b_t.hasCompactSupport.isCompact.prod (isCompact_Icc (a := -Rθ) (b := Rθ))) fun p hp ↦
        ⟨subset_tsupport (b_t : ℝ → ℝ) fun h0 ↦ hp (by simp [τ_t, h0]),
          abs_le.mp (not_lt.mp fun hx ↦ hp (by
            dsimp only; rw [deriv_eq_zero_of_notMem_tsupport (hθ_not_ts p.2 hx), mul_zero]))⟩
  have hk_m : Measurable (fun p : ℝ × ℝ ↦
      Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k)) := by
    simp_rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
    exact ((lipschitzWith_kruzkovFlux_pair hfc_lip).continuous.measurable.comp
      (hu'_m.prodMk measurable_const))
  have hi_dx : IntegrableOn
      (fun p : ℝ × ℝ ↦ Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
        (τ_t p.1 * deriv θ p.2)) D volume :=
    integrableOn_mul_of_ae_bdd_compactSupport (s := D) (C := (L_B : ℝ) * (B + |k|))
      (by positivity) hk_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
        exact (abs_kruzkovFlux_le_of_lip hfc_lip k (u' p.1 p.2)).trans
          (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hu'_b p.1 p.2) le_rfl))
            (NNReal.coe_nonneg _)))
      ((hτ_cd.continuous.comp continuous_fst).mul
        ((hθ1_cd.continuous_deriv le_rfl).comp continuous_snd)) hτdθ_cs
  have hrew_D : (∫ p in D, (|u' p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
        deriv (fun z ↦ φ (p.1, z)) p.2)) =
      -(∫ p in D, w_t p.1 * θ p.2 * |u' p.1 p.2 - k|) +
        ∫ p in D, Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
          (τ_t p.1 * deriv θ p.2) := by
    rw [← integral_neg, ← integral_add hi_dt hi_dx]
    refine setIntegral_congr_fun hD_meas fun p hp ↦ ?_
    rw [hdt_φ p hp, hdx_φ p]; ring
  have hrew_0 : (∫ x : ℝ, |u₀' x - k| * φ (0, x)) = ∫ x : ℝ, θ x * |u₀' x - k| := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change |u₀' x - k| * (τ_t 0 * θ x) = θ x * |u₀' x - k|
    dsimp only [τ_t]
    rw [b_t.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one),
      zero_div, hα0 0 le_rfl, sub_zero, mul_one, one_mul, mul_comm]
  rw [hrew_D, hrew_0] at hent
  -- Bound spatial flux integral on K_sp := Ioc 0 ε ×ˢ Icc (-Rθ) Rθ
  let K_sp : Set (ℝ × ℝ) := Ioc (0 : ℝ) ε ×ˢ Icc (-Rθ) Rθ
  have hdx_le : ∫ p in D, Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
      (τ_t p.1 * deriv θ p.2) ≤ C * ε := by
    have hrestr : (∫ p in D, Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
          (τ_t p.1 * deriv θ p.2)) =
        ∫ p in K_sp, Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
          (τ_t p.1 * deriv θ p.2) := by
      have hK_meas : MeasurableSet K_sp := measurableSet_Ioc.prod measurableSet_Icc
      rw [← integral_indicator hD_meas, ← integral_indicator hK_meas]
      congr 1; ext p
      by_cases hpK : p ∈ K_sp
      · have hpD : p ∈ D := ⟨hpK.1.1, trivial⟩
        rw [indicator_of_mem hpD, indicator_of_mem hpK]
      · rw [indicator_of_notMem hpK]
        by_cases hpD : p ∈ D
        · rw [indicator_of_mem hpD]
          by_cases ht : p.1 ≤ ε
          · have hx : Rθ < |p.2| := not_le.mp fun hx ↦ hpK ⟨⟨hpD.1, ht⟩, abs_le.mp hx⟩
            rw [deriv_eq_zero_of_notMem_tsupport (hθ_not_ts p.2 hx)]; ring
          · rw [hτ_out p.1 (not_le.mp ht).le]; ring
        · rw [indicator_of_notMem hpD]
    rw [hrestr]
    let C_pt : ℝ := ((L_B : ℝ) * (B + |k|) + 1) * Md
    have hle : ‖∫ p in K_sp, Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k) *
        (τ_t p.1 * deriv θ p.2)‖ ≤ C_pt * volume.real K_sp :=
      norm_setIntegral_le_of_norm_le_const (C := C_pt)
        (by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top)
        (fun (p : ℝ × ℝ) _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul (τ_t p.1)]
          have hk_b : |Real.sign (u' p.1 p.2 - k) * (fc (u' p.1 p.2) - fc k)| ≤
              (L_B : ℝ) * (B + |k|) + 1 := by
            rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
            have h1 := abs_kruzkovFlux_le_of_lip hfc_lip k (u' p.1 p.2)
            have h2 : (L_B : ℝ) * |u' p.1 p.2 - k| ≤ (L_B : ℝ) * (B + |k|) :=
              mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hu'_b p.1 p.2) le_rfl))
                (NNReal.coe_nonneg _)
            linarith
          have hτ_b : |τ_t p.1| ≤ 1 := by
            rw [abs_of_nonneg (hτ_nn p.1)]
            exact (mul_le_of_le_one_left (sub_nonneg.mpr (hα_01 _).2) b_t.le_one).trans
              (by linarith [(hα_01 (p.1 / ε)).1])
          refine (mul_le_mul hk_b (mul_le_mul hτ_b (hdθ_bdd p.2) (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)).trans_eq ?_
          dsimp only [C_pt]; ring)
    have hvol : (volume K_sp).toReal = ε * (2 * Rθ) := by
      dsimp only [K_sp]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc,
        sub_zero, show Rθ - -Rθ = 2 * Rθ by ring, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hε_pos.le, ENNReal.toReal_ofReal (by positivity)]
    rw [Real.norm_eq_abs, Measure.real, hvol] at hle
    exact (le_abs_self _).trans (hle.trans_eq (by dsimp only [C, C_pt]; ring))
  linarith

/-- **Vanishing initial-layer ramp trace** for global boundary Kružkov entropy solutions: for any
locally Lipschitz flux $f$, bounded initial datum $u_0 \in L^\infty(\mathbb{R})$, non-negative
test profile $\psi \in C_c^\infty(\mathbb{R})$, and smooth ramp $\alpha \in C^\infty(\mathbb{R})$
with $\alpha|_{(-\infty, 0]} = 0$, $\alpha|_{[1, \infty)} = 1$, $\alpha' \ge 0$, and
$\mathrm{supp}(\alpha') \subseteq (0, 1)$,
$$\lim_{\varepsilon \to 0^+} \iint_{(0, \infty) \times \mathbb{R}}
  \varepsilon^{-1} \alpha'(t / \varepsilon) \psi(x) |u(t, x) - u_0(x)|\,dt\,dx = 0.$$ -/
theorem IsBoundaryEntropySolution.tendsto_ramp_init_trace {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : ℝ → ℝ → ℝ}
    (hu : IsBoundaryEntropySolution f u₀ u) {ψ α : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hα_cd : ContDiff ℝ ∞ α) (hα_d_nn : ∀ s, 0 ≤ deriv α s)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s ≥ 1, α s = 1)
    (hα_ts : tsupport (deriv α) ⊆ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (ε⁻¹ * deriv α (p.1 / ε)) * ψ p.2 * |u p.1 p.2 - u₀ p.2|) (𝓝[>] 0) (𝓝 0) := by
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  have hD_meas : MeasurableSet D := measurableSet_Ioi.prod MeasurableSet.univ
  obtain ⟨B, u₀', u', hB, hu₀'_m, hu'_m, hu₀'_b, hu'_b, hu₀_ae, hu_ae, hu'_sol⟩ :=
    exists_measurable_bdd_boundaryRep hu₀ hu
  obtain ⟨L_B, hLip_B⟩ := exists_lipschitzOnWith_Icc hf (-B) B
  let fc : ℝ → ℝ := fun r ↦ f (max (-B) (min B r))
  have hfc_lip : LipschitzWith L_B fc := clampIcc_lipschitzWith hB hLip_B
  have hfc_sol : IsBoundaryEntropySolution fc u₀' u' :=
    (isBoundaryEntropySolution_congr_flux_of_ae_mem_Icc (by linarith : -B ≤ B)
      hf.continuous.continuousOn
      (fun r hr ↦ by dsimp only [fc]; rw [min_eq_right hr.2, max_eq_right hr.1])
      (Filter.Eventually.of_forall fun p ↦ abs_le.mp (hu'_b p.1 p.2))
      (Filter.Eventually.of_forall fun x ↦ abs_le.mp (hu₀'_b x))).mp hu'_sol
  have hα_01 : ∀ s, 0 ≤ α s ∧ α s ≤ 1 := by
    have hm : Monotone α := monotone_of_deriv_nonneg
      ((contDiff_one_of_infty hα_cd).differentiable one_ne_zero) hα_d_nn
    intro s; rcases le_total s 0 with h0 | h0
    · rw [hα0 s h0]; exact ⟨le_rfl, zero_le_one⟩
    · rcases le_total s 1 with h1 | h1
      · exact ⟨hα0 0 le_rfl ▸ hm h0, hα1 1 le_rfl ▸ hm h1⟩
      · rw [hα1 s h1]; exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨Rψ₀, hRψ₀⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let Rψ : ℝ := max Rψ₀ 0 + 1
  have hRψ_pos : 0 < Rψ := by dsimp only [Rψ]; positivity
  have hψ_out : ∀ x, Rψ < |x| → ψ x = 0 := fun x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb := hRψ₀ hm
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      dsimp only [Rψ] at hx; linarith [le_max_left Rψ₀ 0]
  obtain ⟨Mψ₀, hMψ₀⟩ := hψ_cs.isCompact.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  let Mψ : ℝ := max Mψ₀ 0 + 1
  have hMψ_pos : 0 < Mψ := by dsimp only [Mψ]; positivity
  have hψ_bdd : ∀ x, |ψ x| ≤ Mψ := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · have hb : |ψ x| ≤ Mψ₀ := by simpa [Real.norm_eq_abs] using hMψ₀ x hx
      dsimp only [Mψ]; linarith [le_max_left Mψ₀ 0]
    · rw [eq_zero_of_notMem_tsupport hx, abs_zero]; exact hMψ_pos.le
  have hψ_int : Integrable ψ volume := hψ_cd.continuous.integrable_of_hasCompactSupport hψ_cs
  have hcongr : (fun ε : ℝ ↦ ∫ p in D, (ε⁻¹ * deriv α (p.1 / ε)) * ψ p.2 * |u p.1 p.2 - u₀ p.2|) =
      fun ε ↦ ∫ p in D, (ε⁻¹ * deriv α (p.1 / ε)) * ψ p.2 * |u' p.1 p.2 - u₀' p.2| := by
    ext ε
    have hu₀_prod : (fun p : ℝ × ℝ ↦ u₀ p.2) =ᵐ[volume.restrict D] fun p ↦ u₀' p.2 := by
      have hq : (fun p : ℝ × ℝ ↦ u₀ p.2) =ᵐ[volume] fun p ↦ u₀' p.2 := by
        rw [Measure.volume_eq_prod]
        exact (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae_eq_comp hu₀_ae
      exact ae_restrict_of_ae hq
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, hu₀_prod] with p hp1 hp2
    change _ * |Function.uncurry u p - u₀ p.2| = _ * |Function.uncurry u' p - u₀' p.2|
    rw [hp1, hp2]
  change Tendsto (fun ε : ℝ ↦ ∫ p in D, _) (𝓝[>] 0) (𝓝 0)
  rw [hcongr]
  let u₀_tr : ℝ → ℝ := (Icc (-Rψ) Rψ).indicator u₀'
  have hu₀_tr_int : Integrable u₀_tr volume :=
    integrable_of_bdd_on_set measurableSet_Icc measure_Icc_lt_top
      (hu₀'_m.indicator measurableSet_Icc).aestronglyMeasurable
      (fun x hx ↦ by dsimp only [u₀_tr]; rw [indicator_of_mem hx]; exact hu₀'_b x)
      (fun x hx ↦ indicator_of_notMem hx _)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  -- Step 1: Approximate u₀' on [-Rψ, Rψ] in L^1 by continuous compactly supported g
  obtain ⟨g, hg_cs, hg_l1, hg_cont, hg_int⟩ :=
    hu₀_tr_int.exists_hasCompactSupport_integral_sub_le (div_pos hη (by positivity : 0 < 8 * Mψ))
  have hψ_ug_int : Integrable (fun x : ℝ ↦ ψ x * |u₀' x - g x|) volume := by
    obtain ⟨Mg, hMg⟩ := hg_cs.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
    refine integrable_of_bdd_on_set measurableSet_Icc (measure_Icc_lt_top (a := -Rψ) (b := Rψ))
      ((hψ_cd.continuous.measurable.mul
        (continuous_abs.measurable.comp (hu₀'_m.sub hg_cont.measurable))).aestronglyMeasurable)
      (C := Mψ * (B + max Mg 0))
      (fun x _ ↦ by
        rw [abs_mul, abs_abs]
        have hgb : |g x| ≤ max Mg 0 := by
          by_cases hxg : x ∈ tsupport g
          · exact (by simpa [Real.norm_eq_abs] using hMg x hxg : |g x| ≤ Mg).trans (le_max_left _ _)
          · rw [eq_zero_of_notMem_tsupport hxg, abs_zero]; exact le_max_right _ _
        exact mul_le_mul (hψ_bdd x) ((abs_sub _ _).trans (add_le_add (hu₀'_b x) hgb))
          (abs_nonneg _) hMψ_pos.le)
      fun x hx ↦ by rw [hψ_out x (not_le.mp fun hle ↦ hx (abs_le.mp hle)), zero_mul]
  have hψ_ug_le : ∫ x : ℝ, ψ x * |u₀' x - g x| ≤ η / 8 := by
    calc ∫ x : ℝ, ψ x * |u₀' x - g x|
        ≤ ∫ x : ℝ, Mψ * ‖u₀_tr x - g x‖ := by
          refine integral_mono hψ_ug_int ((hu₀_tr_int.sub hg_int).norm.const_mul Mψ) fun x ↦ ?_
          by_cases hx : |x| ≤ Rψ
          · dsimp only [u₀_tr]; rw [indicator_of_mem (abs_le.mp hx), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hψ_bdd x)) (abs_nonneg _)
          · rw [hψ_out x (not_le.mp hx), zero_mul]; exact mul_nonneg hMψ_pos.le (norm_nonneg _)
      _ = Mψ * ∫ x : ℝ, ‖u₀_tr x - g x‖ := integral_const_mul _ _
      _ ≤ Mψ * (η / (8 * Mψ)) := mul_le_mul_of_nonneg_left hg_l1 hMψ_pos.le
      _ = η / 8 := by field_simp
  -- Step 2: Smooth partition of unity ψ = ∑_{j ∈ S} ψ_j adapted to uniform continuity of g
  let eps_g : ℝ := η / (8 * (Mψ * (2 * Rψ) + 1))
  have heps_g_pos : 0 < eps_g := by dsimp only [eps_g]; positivity
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ :=
    Metric.uniformContinuous_iff.mp (hg_cs.uniformContinuous_of_continuous hg_cont) eps_g heps_g_pos
  let h : ℝ := min (δ_g / 2) 1
  have hh_pos : 0 < h := lt_min (half_pos hδ_g_pos) zero_lt_one
  have hh_lt : h < δ_g := (min_le_left _ _).trans_lt (half_lt_self hδ_g_pos)
  let N : ℕ := ⌈(Rψ + 2) / h⌉₊ + 1
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let b : ContDiffBump (0 : ℝ) := ⟨h / 2, h, half_pos hh_pos, half_lt_self hh_pos⟩
  let b_out : ContDiffBump (0 : ℝ) := ⟨Rψ + 1, Rψ + 2, by positivity, by linarith⟩
  let D_sum : ℝ → ℝ := fun x ↦ (1 - b_out x) + ∑ j ∈ S, b (x - (j : ℝ) * h)
  have hD_cd : ContDiff ℝ ∞ D_sum :=
    (contDiff_const.sub b_out.contDiff).add
      (ContDiff.sum fun j _ ↦ b.contDiff.comp (contDiff_id.sub contDiff_const))
  have hD_ge1 : ∀ x : ℝ, 1 ≤ D_sum x := fun x ↦ by
    dsimp only [D_sum]
    by_cases hx : |x| ≤ Rψ + 2
    · let j₀ : ℤ := ⌊x / h + 1 / 2⌋
      have hj₀_lo : (j₀ : ℝ) ≤ x / h + 1 / 2 := Int.floor_le _
      have hj₀_hi : x / h + 1 / 2 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hj₀_S : j₀ ∈ S := by
        rw [Finset.mem_Icc]
        have hceil : (Rψ + 2) / h ≤ (⌈(Rψ + 2) / h⌉₊ : ℝ) := Nat.le_ceil _
        have hx_div : |x / h| ≤ (⌈(Rψ + 2) / h⌉₊ : ℝ) := by
          rw [abs_div, abs_of_pos hh_pos]
          exact (div_le_div_of_nonneg_right hx hh_pos.le).trans hceil
        have h1 : (-(N : ℤ) : ℝ) - 1 < (j₀ : ℝ) := by
          dsimp only [N]; push_cast
          linarith [(abs_le.mp hx_div).1, hj₀_hi]
        have h2 : (j₀ : ℝ) < ((N : ℤ) : ℝ) + 1 := by
          dsimp only [N]; push_cast
          linarith [(abs_le.mp hx_div).2, hj₀_lo]
        exact ⟨Int.le_of_lt_add_one (by exact_mod_cast (by linarith : (-(N : ℤ) : ℝ) < j₀ + 1)),
          Int.le_of_lt_add_one (by exact_mod_cast h2)⟩
      have hb1 : b (x - (j₀ : ℝ) * h) = 1 :=
        b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
          have hlo : -(h / 2) ≤ x - (j₀ : ℝ) * h := by
            have := mul_le_mul_of_nonneg_right hj₀_lo hh_pos.le
            rw [add_mul, div_mul_cancel₀ _ hh_pos.ne'] at this; linarith
          have hhi : x - (j₀ : ℝ) * h ≤ h / 2 := by
            have := mul_lt_mul_of_pos_right hj₀_hi hh_pos
            rw [add_mul, add_mul, div_mul_cancel₀ _ hh_pos.ne', one_mul] at this; linarith
          exact abs_le.mpr ⟨hlo, hhi⟩)
      have hsum_ge1 : 1 ≤ ∑ j ∈ S, b (x - (j : ℝ) * h) :=
        hb1 ▸ Finset.single_le_sum (f := fun j : ℤ ↦ b (x - (j : ℝ) * h))
          (fun _ _ ↦ b.nonneg) hj₀_S
      linarith [b_out.le_one (x := x)]
    · have hbout0 : b_out x = 0 := b_out.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]; linarith [not_le.mp hx])
      have hsum_nn : 0 ≤ ∑ j ∈ S, b (x - (j : ℝ) * h) := Finset.sum_nonneg fun _ _ ↦ b.nonneg
      linarith
  let ψ_j : ℤ → ℝ → ℝ := fun j x ↦ ψ x * b (x - (j : ℝ) * h) / D_sum x
  have hψj_cd : ∀ j, ContDiff ℝ ∞ (ψ_j j) := fun j ↦
    (hψ_cd.mul (b.contDiff.comp (contDiff_id.sub contDiff_const))).div hD_cd
      fun x ↦ by linarith [hD_ge1 x]
  have hψj_cs : ∀ j, HasCompactSupport (ψ_j j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun x hx ↦
      subset_tsupport ψ fun h0 ↦ hx (by simp [ψ_j, h0])
  have hψj_nn : ∀ j x, 0 ≤ ψ_j j x := fun j x ↦
    div_nonneg (mul_nonneg (hψ_nn x) b.nonneg) (by linarith [hD_ge1 x])
  have hψj_sum : ∀ x, ∑ j ∈ S, ψ_j j x = ψ x := fun x ↦ by
    by_cases hx : |x| ≤ Rψ
    · have hbout1 : b_out x = 1 := b_out.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith)
      have hD_eq : D_sum x = ∑ j ∈ S, b (x - (j : ℝ) * h) := by
        dsimp only [D_sum]; rw [hbout1, sub_self, zero_add]
      dsimp only [ψ_j]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, ← hD_eq]
      exact mul_inv_cancel_right₀ (by linarith [hD_ge1 x]) (ψ x)
    · rw [hψ_out x (not_le.mp hx)]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [ψ_j, hψ_out x (not_le.mp hx)]
  have hψj_g_diff : ∀ j x, ψ_j j x * |g x - g ((j : ℝ) * h)| ≤ ψ_j j x * eps_g := fun j x ↦ by
    by_cases hdist : |x - (j : ℝ) * h| ≤ h
    · refine mul_le_mul_of_nonneg_left ?_ (hψj_nn j x)
      have hd : |g x - g ((j : ℝ) * h)| < eps_g := by
        simpa [Real.dist_eq] using hδ_g (a := x) (b := (j : ℝ) * h)
          (by rw [Real.dist_eq]; linarith)
      exact hd.le
    · have hb0 : b (x - (j : ℝ) * h) = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]; linarith [not_le.mp hdist])
      simp [ψ_j, hb0]
  -- Step 3: Apply ramp_trace_const_bound to each j ∈ S
  have hex_C : ∀ j : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ p in D, (ε⁻¹ * deriv α (p.1 / ε)) * ψ_j j p.2 * |u' p.1 p.2 - g ((j : ℝ) * h)| ≤
        C * ε + ∫ x : ℝ, ψ_j j x * |u₀' x - g ((j : ℝ) * h)| :=
    fun j ↦ ramp_trace_const_bound hfc_lip hB hu₀'_m hu₀'_b hu'_m hu'_b hfc_sol
      hα_cd hα_d_nn hα0 hα1 hα_01 hα_ts (hψj_cd j) (hψj_cs j) (hψj_nn j) (g ((j : ℝ) * h))
  let C_j : ℤ → ℝ := fun j ↦ Classical.choose (hex_C j)
  have hCj_spec : ∀ j, 0 ≤ C_j j ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∫ p in D, (ε⁻¹ * deriv α (p.1 / ε)) * ψ_j j p.2 * |u' p.1 p.2 - g ((j : ℝ) * h)| ≤
        C_j j * ε + ∫ x : ℝ, ψ_j j x * |u₀' x - g ((j : ℝ) * h)| :=
    fun j ↦ Classical.choose_spec (hex_C j)
  let C_tot : ℝ := (∑ j ∈ S, C_j j) + 1
  have hC_tot_pos : 0 < C_tot := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ ↦ (hCj_spec j).1) zero_lt_one
  refine ⟨min (1 / 2) (η / (4 * C_tot)), lt_min (by positivity) (div_pos hη (by positivity)),
    fun ε hε_in hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := hε_in
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hε_half : ε < 1 / 2 := hε_dist.trans_le (min_le_left _ _)
  have hε_lt_C : ε < η / (4 * C_tot) := hε_dist.trans_le (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hε_pos.le) (hα_d_nn _)) (hψ_nn _)) (abs_nonneg _))]
  let w_t : ℝ → ℝ := fun t ↦ ε⁻¹ * deriv α (t / ε)
  have hw_cd : ContDiff ℝ ∞ w_t := contDiff_const.mul
    ((contDiff_infty_iff_deriv.mp hα_cd).2.comp (contDiff_id.div_const ε))
  have hw_nn : ∀ t, 0 ≤ w_t t := fun _ ↦ mul_nonneg (inv_nonneg.mpr hε_pos.le) (hα_d_nn _)
  have hw_supp : ∀ t ∉ Ioo (0 : ℝ) ε, w_t t = 0 := fun t ht ↦ by
    dsimp only [w_t]
    have hnot : t / ε ∉ tsupport (deriv α) := fun hm ↦ by
      have hoo := hα_ts hm
      rw [mem_Ioo, lt_div_iff₀ hε_pos, div_lt_iff₀ hε_pos] at hoo
      exact ht ⟨by linarith, by linarith⟩
    rw [eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hw_intOn : IntegrableOn w_t (Ioi (0 : ℝ)) volume :=
    (Continuous.integrable_of_hasCompactSupport hw_cd.continuous
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := ε)) fun t ht ↦
        Classical.byContradiction fun hni ↦
          ht (hw_supp t fun hoo ↦ hni ⟨hoo.1.le, hoo.2.le⟩))).integrableOn
  have hw_int1 : ∫ t in Ioi (0 : ℝ), w_t t = 1 := by
    simpa only [w_t, sub_zero] using
      integral_scaled_ramp_deriv_Ioi hα_cd hα0 hα1 hα_ts le_rfl hε_pos
  -- Helper: ∫_D w_t(t) * h_x(x) = ∫_ℝ h_x(x)
  have hprod_wt : ∀ h_x : ℝ → ℝ, Integrable h_x volume →
      IntegrableOn (fun p : ℝ × ℝ ↦ w_t p.1 * h_x p.2) D volume ∧
        ∫ p in D, w_t p.1 * h_x p.2 = ∫ x : ℝ, h_x x := fun h_x hhx ↦ by
    have hp : IntegrableOn (fun p : ℝ × ℝ ↦ w_t p.1 * h_x p.2) D volume := by
      change Integrable _ (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      exact hw_intOn.mul_prod hhx
    refine ⟨hp, ?_⟩
    rw [setIntegral_Ioi_prod_univ_eq_iterated_tx hp]
    simp_rw [integral_const_mul]; rw [integral_mul_const, hw_int1, one_mul]
  -- Bound each j-piece and sum over S
  have hj_int_u : ∀ j, IntegrableOn
      (fun p : ℝ × ℝ ↦ w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - u₀' p.2|) D volume := fun j ↦ by
    have hcs : HasCompactSupport (fun p : ℝ × ℝ ↦ w_t p.1 * ψ_j j p.2) :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := 0) (b := ε)).prod (hψj_cs j).isCompact) fun p hp ↦
          ⟨Classical.byContradiction fun ht ↦ hp (by
            dsimp only; rw [hw_supp p.1 (fun hoo ↦ ht ⟨hoo.1.le, hoo.2.le⟩), zero_mul]),
            subset_tsupport (ψ_j j) fun h0 ↦ hp (by dsimp only; rw [h0, mul_zero])⟩
    exact (integrableOn_mul_of_ae_bdd_compactSupport (s := D) (C := 2 * B) (by positivity)
      (g := fun p : ℝ × ℝ ↦ |u' p.1 p.2 - u₀' p.2|)
      ((continuous_abs.measurable.comp
        (hu'_m.sub (hu₀'_m.comp measurable_snd))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [hu'_b p.1 p.2, hu₀'_b p.2]))
      ((hw_cd.continuous.comp continuous_fst).mul ((hψj_cd j).continuous.comp continuous_snd))
      hcs).congr_fun (fun _ _ ↦ mul_comm _ _) hD_meas
  have hj_int_k : ∀ j, IntegrableOn
      (fun p : ℝ × ℝ ↦ w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - g ((j : ℝ) * h)|) D volume := fun j ↦ by
    have hcs : HasCompactSupport (fun p : ℝ × ℝ ↦ w_t p.1 * ψ_j j p.2) :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := 0) (b := ε)).prod (hψj_cs j).isCompact) fun p hp ↦
          ⟨Classical.byContradiction fun ht ↦ hp (by
            dsimp only; rw [hw_supp p.1 (fun hoo ↦ ht ⟨hoo.1.le, hoo.2.le⟩), zero_mul]),
            subset_tsupport (ψ_j j) fun h0 ↦ hp (by dsimp only; rw [h0, mul_zero])⟩
    exact (integrableOn_mul_of_ae_bdd_compactSupport (s := D) (C := B + |g ((j : ℝ) * h)|)
      (by positivity) (g := fun p : ℝ × ℝ ↦ |u' p.1 p.2 - g ((j : ℝ) * h)|)
      ((continuous_abs.measurable.comp (hu'_m.sub measurable_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hu'_b p.1 p.2) le_rfl))
      ((hw_cd.continuous.comp continuous_fst).mul ((hψj_cd j).continuous.comp continuous_snd))
      hcs).congr_fun (fun _ _ ↦ mul_comm _ _) hD_meas
  have hj_x_gk : ∀ j, Integrable (fun x : ℝ ↦ ψ_j j x * |g x - g ((j : ℝ) * h)|) volume := fun j ↦
    (((hψj_cd j).continuous.mul (continuous_abs.comp (hg_cont.sub continuous_const))
      ).integrable_of_hasCompactSupport ((hψj_cs j).mul_right))
  have hj_x_ug : ∀ j, Integrable (fun x : ℝ ↦ ψ_j j x * |u₀' x - g x|) volume := fun j ↦
    hψ_ug_int.mono' (((hψj_cd j).continuous.measurable.mul
      (continuous_abs.measurable.comp (hu₀'_m.sub hg_cont.measurable))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hψj_nn j x)]
        have hle : ψ_j j x ≤ ψ x := by
          dsimp only [ψ_j]
          exact div_le_of_le_mul₀ (by linarith [hD_ge1 x]) (hψ_nn x)
            (calc ψ x * b (x - (j : ℝ) * h) ≤ ψ x * 1 :=
                  mul_le_mul_of_nonneg_left b.le_one (hψ_nn x)
              _ ≤ ψ x * D_sum x := mul_le_mul_of_nonneg_left (hD_ge1 x) (hψ_nn x))
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _))
  have hj_x_uk : ∀ j, Integrable (fun x : ℝ ↦ ψ_j j x * |u₀' x - g ((j : ℝ) * h)|) volume := fun j ↦
    ((hj_x_ug j).add (hj_x_gk j)).mono'
      (((hψj_cd j).continuous.measurable.mul
        (continuous_abs.measurable.comp (hu₀'_m.sub measurable_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hψj_nn j x), ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub_le (u₀' x) (g x) (g ((j : ℝ) * h))) (hψj_nn j x))
  have hj_bound : ∀ j ∈ S,
      ∫ p in D, w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - u₀' p.2| ≤
        C_j j * ε + 2 * (∫ x : ℝ, ψ_j j x * eps_g) +
          2 * ∫ x : ℝ, ψ_j j x * |u₀' x - g x| := fun j _ ↦ by
    obtain ⟨hi_gk_D, heq_gk_D⟩ := hprod_wt _ (hj_x_gk j)
    obtain ⟨hi_ug_D, heq_ug_D⟩ := hprod_wt _ (hj_x_ug j)
    have htri_D : ∫ p in D, w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - u₀' p.2| ≤
        (∫ p in D, w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - g ((j : ℝ) * h)|) +
          (∫ x : ℝ, ψ_j j x * |g x - g ((j : ℝ) * h)|) +
          ∫ x : ℝ, ψ_j j x * |u₀' x - g x| := by
      have hi12 : IntegrableOn (fun p : ℝ × ℝ ↦
          w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - g ((j : ℝ) * h)| +
            w_t p.1 * (ψ_j j p.2 * |g p.2 - g ((j : ℝ) * h)|)) D volume := (hj_int_k j).add hi_gk_D
      rw [← heq_gk_D, ← heq_ug_D, ← integral_add (hj_int_k j) hi_gk_D,
        ← integral_add hi12 hi_ug_D]
      refine integral_mono (hj_int_u j) (hi12.add hi_ug_D) fun p ↦ ?_
      dsimp only [Pi.add_apply]
      have ht1 := abs_sub_le (u' p.1 p.2) (g ((j : ℝ) * h)) (u₀' p.2)
      have ht2 := abs_sub_le (g ((j : ℝ) * h)) (g p.2) (u₀' p.2)
      rw [abs_sub_comm (g ((j : ℝ) * h)) (g p.2), abs_sub_comm (g p.2) (u₀' p.2)] at ht2
      have hfac : 0 ≤ w_t p.1 * ψ_j j p.2 := mul_nonneg (hw_nn _) (hψj_nn j _)
      nlinarith [mul_le_mul_of_nonneg_left (ht1.trans (add_le_add le_rfl ht2)) hfac]
    have htri_0 : ∫ x : ℝ, ψ_j j x * |u₀' x - g ((j : ℝ) * h)| ≤
        (∫ x : ℝ, ψ_j j x * |u₀' x - g x|) + ∫ x : ℝ, ψ_j j x * |g x - g ((j : ℝ) * h)| := by
      rw [← integral_add (hj_x_ug j) (hj_x_gk j)]
      refine integral_mono (hj_x_uk j) ((hj_x_ug j).add (hj_x_gk j)) fun x ↦ ?_
      dsimp only [Pi.add_apply]
      nlinarith [mul_le_mul_of_nonneg_left (abs_sub_le (u₀' x) (g x) (g ((j : ℝ) * h)))
        (hψj_nn j x)]
    have hgk_le : ∫ x : ℝ, ψ_j j x * |g x - g ((j : ℝ) * h)| ≤ ∫ x : ℝ, ψ_j j x * eps_g :=
      integral_mono (hj_x_gk j)
        (((hψj_cd j).continuous.integrable_of_hasCompactSupport (hψj_cs j)).mul_const eps_g)
        (hψj_g_diff j)
    linarith [(hCj_spec j).2 ε hε_pos hε_half]
  -- Sum over j ∈ S
  have hlhs_sum : (∫ p in D, w_t p.1 * ψ p.2 * |u' p.1 p.2 - u₀' p.2|) =
      ∑ j ∈ S, ∫ p in D, w_t p.1 * ψ_j j p.2 * |u' p.1 p.2 - u₀' p.2| := by
    rw [← integral_finsetSum S fun j _ ↦ hj_int_u j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hψj_sum p.2]
  have hsum_eps_g : (∑ j ∈ S, ∫ x : ℝ, ψ_j j x * eps_g) = (∫ x : ℝ, ψ x) * eps_g := by
    rw [← integral_finsetSum S fun j _ ↦
      ((hψj_cd j).continuous.integrable_of_hasCompactSupport (hψj_cs j)).mul_const eps_g,
      ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, hψj_sum x]
  have hsum_ug : (∑ j ∈ S, ∫ x : ℝ, ψ_j j x * |u₀' x - g x|) = ∫ x : ℝ, ψ x * |u₀' x - g x| := by
    rw [← integral_finsetSum S fun j _ ↦ hj_x_ug j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, hψj_sum x]
  have hψ_int_le : ∫ x : ℝ, ψ x ≤ Mψ * (2 * Rψ) := by
    have hrestr : ∫ x : ℝ, ψ x = ∫ x in Icc (-Rψ) Rψ, ψ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        hψ_out x (not_le.mp fun hle ↦ hx (mem_Icc.mpr (abs_le.mp hle)))]
    rw [hrestr]
    have hle := norm_setIntegral_le_of_norm_le_const (C := Mψ) (measure_Icc_lt_top (μ := volume))
      (fun (x : ℝ) (_ : x ∈ Icc (-Rψ) Rψ) ↦ by rw [Real.norm_eq_abs]; exact hψ_bdd x)
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Icc, show Rψ - -Rψ = 2 * Rψ by ring,
      ENNReal.toReal_ofReal (by positivity)] at hle
    exact (le_abs_self _).trans hle
  have heps_g_term : (∫ x : ℝ, ψ x) * eps_g ≤ η / 8 := by
    calc (∫ x : ℝ, ψ x) * eps_g
        ≤ (Mψ * (2 * Rψ) + 1) * eps_g :=
          mul_le_mul_of_nonneg_right (by linarith) heps_g_pos.le
      _ = η / 8 := by
          dsimp only [eps_g]
          have hne : Mψ * (2 * Rψ) + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hsum_ineq := Finset.sum_le_sum hj_bound
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_ineq
  rw [← hlhs_sum, hsum_eps_g, hsum_ug] at hsum_ineq
  have hC_term : (∑ j ∈ S, C_j j) * ε < η / 4 := by
    calc (∑ j ∈ S, C_j j) * ε
        ≤ C_tot * ε := mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) hε_pos.le
      _ < C_tot * (η / (4 * C_tot)) := mul_lt_mul_of_pos_left hε_lt_C hC_tot_pos
      _ = η / 4 := by field_simp
  change ∫ p in D, w_t p.1 * ψ p.2 * |u' p.1 p.2 - u₀' p.2| < η
  linarith

end RampInitTrace

end ScalarConservation
