module

public import PaperLib.Analysis.ODE.LiouvilleGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.Liouville.Green
public import TauCeti.Analysis.ODE.Liouville.Transformation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Module

/-!
# Exponential Liouville–Green Theory and Power-Coordinate Liouville Pullbacks

This module develops exponential normal-form Liouville–Green (Wentzel–Kramers–Brillouin) theory
and normalized Liouville pullbacks along algebraic power coordinates under standard Lean axioms.
For `W'' - κ² W = η W` over `[RCLike 𝕜]` on `[ξ₀, ∞)` (`κ > 0`, `η` continuous and integrable),
Banach contractions construct recessive and dominant `C²` solutions `W_-, W_+` on `[ξ₁, ∞)` with
Wronskian `2 * (κ : 𝕜)`, explicit `L¹`-tail bounds, unique basis representation, sub-exponential
selection, and fast-decay vanishing on `[ξ₀, ∞)`. Composing `ODE.lgTransform` and
`ODE.lgPotential` with the closed-form power coordinate `ODE.lgPowerCoord` and phase
`ODE.lgPowerPhase` yields explicit Schwarzian potentials and `L¹` integrability of the transformed
perturbation for power-potential equations `w'' ± c² |x|^α w = g w` (`c > 0`, `α > -2`).

## Main declarations

* `ODE.lgExpRecessiveOp`, `ODE.lgExpDominantOp`, `ODE.contractingWith_lgExpRecessiveOp`,
  `ODE.contractingWith_lgExpDominantOp`, `ODE.exists_lgExp_recessive`, `ODE.exists_lgExp_dominant`,
  `ODE.exists_lgExp_fundamental_basis`, `ODE.exists_lgExp_recessive_multiple_of_subexp`,
  `ODE.eq_zero_of_lgExp_fast_decay`: exponential normal-form Liouville–Green theory.
* `ODE.lgTransform`, `ODE.lgPotential`, `ODE.deriv_deriv_lgTransform_of_normalized`,
  `ODE.lgPowerPhase`, `ODE.lgPowerCoord`, `ODE.schwarzian_lgPowerCoord`,
  `ODE.integrableOn_lgPotential_lgPowerCoord`: Liouville pullback and algebraic power coordinate.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace ODE

section PrivateHelpers

private lemma tail_integral_eq_sub_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a x : ℝ} (hf : IntegrableOn f (Ioi a)) (hx : a ≤ x) :
    ∫ s in Ioi x, f s = (∫ s in Ioi a, f s) - ∫ s in a..x, f s := by
  have hdisj : Disjoint (Ioc a x) (Ioi x) :=
    disjoint_left.mpr fun _ hs₁ hs₂ ↦ not_lt_of_ge hs₁.2 hs₂
  have hsplit : ∫ s in Ioi a, f s = (∫ s in Ioc a x, f s) + ∫ s in Ioi x, f s := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union hdisj measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx))]
  rw [intervalIntegral.integral_of_le hx, hsplit, add_sub_cancel_left]

private lemma tendsto_tail_integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (hf : IntegrableOn f (Ioi a)) :
    Tendsto (fun x ↦ ∫ s in Ioi x, f s) atTop (𝓝 0) := by
  have hsub : Tendsto (fun x ↦ (∫ s in Ioi a, f s) - ∫ s in a..x, f s) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ s in Ioi a, f s)).sub
      (intervalIntegral_tendsto_integral_Ioi a hf tendsto_id)
  exact hsub.congr' (by filter_upwards [eventually_ge_atTop a] with x hx
                        exact (tail_integral_eq_sub_intervalIntegral hf hx).symm)

private lemma exists_tail_norm_integral_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a ε : ℝ} (hf : IntegrableOn f (Ici a)) (hε : 0 < ε) :
    ∃ x₁ ≥ a, ∫ s in Ioi x₁, ‖f s‖ ≤ ε := by
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp
    (tendsto_tail_integral_zero (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hf).norm) ε hε
  refine ⟨max a R, le_max_left a R, ?_⟩
  have hlt := hR (max a R) (le_max_right a R)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)] at hlt
  exact hlt.le

private lemma norm_setIntegral_Ioi_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {g : ℝ → ℝ} {x : ℝ}
    (hg : IntegrableOn g (Ioi x)) (hle : ∀ s > x, ‖f s‖ ≤ g s) :
    ‖∫ s in Ioi x, f s‖ ≤ ∫ s in Ioi x, g s :=
  norm_integral_le_of_norm_le hg
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hle s hs)

private lemma hasDerivAt_exp_const_mul (c ξ : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * ξ)) ξ :=
  ((Real.hasDerivAt_exp (c * ξ)).comp ξ
    (by simpa using (hasDerivAt_id ξ).const_mul c)).congr_deriv (by ring)

private lemma contDiff_two_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf''_cont : Continuous f'') : ContDiff ℝ 2 f := by
  have hdf : deriv f = f' := funext fun x ↦ (hf x).deriv
  have hdf' : deriv f' = f'' := funext fun x ↦ (hf' x).deriv
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hdf]
  exact ⟨fun x ↦ (hf x).differentiableAt, by simp,
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf' x).differentiableAt, hdf' ▸ hf''_cont⟩⟩

private lemma contDiff_two_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 2 f) (ξ : ℝ) :
    HasDerivAt f (deriv f ξ) ξ ∧ HasDerivAt (deriv f) (deriv (deriv f) ξ) ξ := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hf
  exact ⟨(hf.1 ξ).hasDerivAt, (hf.2.2.differentiable one_ne_zero ξ).hasDerivAt⟩

private lemma hasDerivAt_norm_sq_rclike {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {f' : 𝕜} {ξ : ℝ}
    (hf : HasDerivAt f f' ξ) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2)
      (2 * (RCLike.re (f ξ) * RCLike.re f' + RCLike.im (f ξ) * RCLike.im f')) ξ := by
  rw [show (fun t ↦ ‖f t‖ ^ 2) = fun t ↦ RCLike.re (f t) * RCLike.re (f t) +
    RCLike.im (f t) * RCLike.im (f t) from funext fun _ ↦ RCLike.norm_sq_eq_def]
  refine ((((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ξ hf).mul
    ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ξ hf)).add
    (((RCLike.imCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ξ hf).mul
    ((RCLike.imCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ξ hf))).congr_deriv ?_
  simp only [Function.comp_apply, RCLike.reCLM_apply, RCLike.imCLM_apply]; ring

private lemma abs_re_im_inner_le_norm_mul {𝕜 : Type*} [RCLike 𝕜] (z w : 𝕜) :
    |RCLike.re z * RCLike.re w + RCLike.im z * RCLike.im w| ≤ ‖z‖ * ‖w‖ := by
  rw [show RCLike.re z * RCLike.re w + RCLike.im z * RCLike.im w = RCLike.re (starRingEnd 𝕜 z * w)
    by simp [RCLike.mul_re, RCLike.conj_re, RCLike.conj_im]]
  exact (RCLike.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])

private lemma backward_lyapunov_zero {E₀ dE φ : ℝ → ℝ} {ξ₀ ξ₁ : ℝ} (hξ₁ : ξ₀ ≤ ξ₁)
    (hE_nn : ∀ ξ ≥ ξ₀, 0 ≤ E₀ ξ) (hφ_cont : ContinuousOn φ (Ici ξ₀))
    (hE_deriv : ∀ ξ ≥ ξ₀, HasDerivAt E₀ (dE ξ) ξ)
    (hdE_le : ∀ ε > 0, ∀ ξ ≥ ξ₀, |dE ξ| ≤ φ ξ * (E₀ ξ + ε)) (hE₁ : E₀ ξ₁ = 0) :
    ∀ ξ ∈ Icc ξ₀ ξ₁, E₀ ξ = 0 := by
  let φe : ℝ → ℝ := fun s ↦ φ (max s ξ₀)
  have hφe_cont : Continuous φe :=
    hφ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s ξ₀
  let Φ : ℝ → ℝ := fun ξ ↦ ∫ s in ξ₀..ξ, φe s
  have hΦ_deriv : ∀ ξ ≥ ξ₀, HasDerivWithinAt Φ (φ ξ) (Ici ξ₀) ξ := fun ξ hξ ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right (hφe_cont.intervalIntegrable ξ₀ ξ)
      hφe_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hφe_cont.continuousAt
    rw [show φ ξ = φe ξ by dsimp only [φe]; rw [max_eq_left hξ]]; exact hd.hasDerivWithinAt
  intro ξ hξ_mem
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (hE_nn ξ hξ_mem.1); rw [zero_add]
  let ε : ℝ := η * Real.exp (Φ ξ - Φ ξ₁)
  have hε : 0 < ε := mul_pos hη (Real.exp_pos _)
  let g : ℝ → ℝ := fun t ↦ (E₀ t + ε) * Real.exp (Φ t)
  have hg_d : ∀ t ∈ Ici ξ₀,
      HasDerivWithinAt g ((dE t + φ t * (E₀ t + ε)) * Real.exp (Φ t)) (Ici ξ₀) t :=
    fun t ht ↦ (((hE_deriv t ht).add_const ε).hasDerivWithinAt.mul
      (hΦ_deriv t ht).exp).congr_deriv (by ring)
  have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ξ₀)
    (fun t ht ↦ (hg_d t ht).continuousWithinAt)
    (fun t ht ↦ (hg_d t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ mul_nonneg
      (by linarith [(abs_le.mp (hdE_le ε hε t (interior_subset ht))).1]) (Real.exp_pos _).le)
    hξ_mem.1 hξ₁ hξ_mem.2
  dsimp only [g] at hle; rw [hE₁, zero_add] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-Φ ξ)).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  have hrhs : ε * Real.exp (Φ ξ₁) * Real.exp (-Φ ξ) = η := by
    dsimp only [ε]; rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show Φ ξ - Φ ξ₁ + (Φ ξ₁ + -Φ ξ) = 0 by ring, Real.exp_zero, mul_one]
  linarith

private lemma eq_const_on_Ici_of_hasDerivAt_zero {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {ξ₁ : ℝ}
    (hf : ∀ ξ ≥ ξ₁, HasDerivAt f 0 ξ) : ∀ ξ ≥ ξ₁, f ξ = f ξ₁ := by
  have hreal : ∀ g : ℝ → ℝ, (∀ ξ ∈ Ici ξ₁, HasDerivWithinAt g 0 (Ici ξ₁) ξ) →
      ∀ ξ ≥ ξ₁, g ξ = g ξ₁ := fun g hg ξ hξ ↦
    le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici ξ₁)
        (fun t ht ↦ (hg t ht).continuousWithinAt)
        (fun t ht ↦ (hg t (interior_subset ht)).mono interior_subset)
        (fun _ _ ↦ le_rfl) self_mem_Ici hξ hξ)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici ξ₁)
        (fun t ht ↦ (hg t ht).continuousWithinAt)
        (fun t ht ↦ (hg t (interior_subset ht)).mono interior_subset)
        (fun _ _ ↦ le_rfl) self_mem_Ici hξ hξ)
  intro ξ hξ; refine RCLike.ext ?_ ?_
  · exact hreal (fun t ↦ RCLike.re (f t)) (fun t ht ↦ by
      have hd : HasDerivAt (fun s ↦ RCLike.re (f s)) (RCLike.re (0 : 𝕜)) t :=
        (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
      rw [map_zero] at hd; exact hd.hasDerivWithinAt) ξ hξ
  · exact hreal (fun t ↦ RCLike.im (f t)) (fun t ht ↦ by
      have hd : HasDerivAt (fun s ↦ RCLike.im (f s)) (RCLike.im (0 : 𝕜)) t :=
        (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
      rw [map_zero] at hd; exact hd.hasDerivWithinAt) ξ hξ

private noncomputable def extProd {𝕜 : Type*} [RCLike 𝕜] (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (w : Ici ξ₁ →ᵇ 𝕜) (s : ℝ) : 𝕜 :=
  η (max s ξ₁) * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩

private lemma extProd_cont {𝕜 : Type*} [RCLike 𝕜] {ξ₁ : ℝ} {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (w : Ici ξ₁ →ᵇ 𝕜) : Continuous (extProd ξ₁ η w) :=
  (hη_cont.comp_continuous (continuous_id.max continuous_const)
    fun s ↦ mem_Ici.mpr (le_max_right s ξ₁)).mul
    (w.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
      fun s ↦ mem_Ici.mpr (le_max_right s ξ₁)))

private noncomputable def tailPrim {𝕜 : Type*} [RCLike 𝕜] (ξ₁ : ℝ) (k : ℝ → ℝ) (η : ℝ → 𝕜)
    (w : Ici ξ₁ →ᵇ 𝕜) (ξ : ℝ) : 𝕜 :=
  (∫ s in Ioi ξ₁, k s • extProd ξ₁ η w s) - ∫ s in ξ₁..ξ, k s • extProd ξ₁ η w s

private lemma tailPrim_props {𝕜 : Type*} [RCLike 𝕜] {ξ₁ B : ℝ} (k : ℝ → ℝ)
    (hk_cont : Continuous k) (hB_nn : 0 ≤ B) (hk_bdd : ∀ s ≥ ξ₁, |k s| ≤ B)
    {η : ℝ → 𝕜} (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (w : Ici ξ₁ →ᵇ 𝕜) :
    IntegrableOn (fun s ↦ k s • extProd ξ₁ η w s) (Ioi ξ₁) ∧
    (∀ ξ : ℝ, HasDerivAt (tailPrim ξ₁ k η w) (-(k ξ • extProd ξ₁ η w ξ)) ξ) ∧
    Continuous (tailPrim ξ₁ k η w) ∧
    (∀ ξ ≥ ξ₁, tailPrim ξ₁ k η w ξ =
      ∫ s in Ioi ξ, k s • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) ∧
    Tendsto (tailPrim ξ₁ k η w) atTop (𝓝 0) := by
  have hF_cont : Continuous (fun s ↦ k s • extProd ξ₁ η w s) :=
    hk_cont.smul (extProd_cont hη_cont w)
  have hF_int : IntegrableOn (fun s ↦ k s • extProd ξ₁ η w s) (Ioi ξ₁) := by
    refine ((Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm.const_mul
      (B * ‖w‖)).mono' (hF_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp only [extProd]; rw [congrArg η (max_eq_left hs.out.le), norm_smul, Real.norm_eq_abs,
      norm_mul]
    calc |k s| * (‖η s‖ * ‖w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
        ≤ B * (‖η s‖ * ‖w‖) := by gcongr; exacts [hk_bdd s hs.out.le, w.norm_coe_le_norm _]
      _ = B * ‖w‖ * ‖η s‖ := by ring
  have hd : ∀ ξ : ℝ, HasDerivAt (tailPrim ξ₁ k η w) (-(k ξ • extProd ξ₁ η w ξ)) ξ := fun ξ ↦ by
    unfold tailPrim
    exact ((intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable ξ₁ ξ)
      hF_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hF_cont.continuousAt).const_sub
      (∫ s in Ioi ξ₁, k s • extProd ξ₁ η w s)).congr_deriv (by simp)
  have heq : ∀ ξ ≥ ξ₁, tailPrim ξ₁ k η w ξ =
      ∫ s in Ioi ξ, k s • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) := fun ξ hξ ↦ by
    dsimp only [tailPrim]; rw [← tail_integral_eq_sub_intervalIntegral hF_int hξ]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [extProd]; rw [congrArg η (max_eq_left (hξ.trans hs.out.le))]
  exact ⟨hF_int, hd, continuous_iff_continuousAt.mpr fun ξ ↦ (hd ξ).continuousAt, heq,
    (tendsto_tail_integral_zero hF_int).congr' (by
      filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ
      exact tail_integral_eq_sub_intervalIntegral hF_int hξ)⟩

private lemma tailPrim_one {𝕜 : Type*} [RCLike 𝕜] {ξ₁ : ℝ} {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁)) (w : Ici ξ₁ →ᵇ 𝕜) :
    IntegrableOn (fun s ↦ (1 : ℝ) • extProd ξ₁ η w s) (Ioi ξ₁) ∧
    (∀ ξ : ℝ, HasDerivAt (tailPrim ξ₁ (fun _ ↦ 1) η w) (-((1 : ℝ) • extProd ξ₁ η w ξ)) ξ) ∧
    Continuous (tailPrim ξ₁ (fun _ ↦ 1) η w) ∧
    (∀ ξ ≥ ξ₁, tailPrim ξ₁ (fun _ ↦ 1) η w ξ =
      ∫ s in Ioi ξ, (1 : ℝ) • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) ∧
    Tendsto (tailPrim ξ₁ (fun _ ↦ 1) η w) atTop (𝓝 0) :=
  tailPrim_props (fun _ ↦ 1) continuous_const zero_le_one (fun _ _ ↦ by simp) hη_cont hη_int w

private lemma tailPrim_exp {𝕜 : Type*} [RCLike 𝕜] {κ ξ₁ : ℝ} (hκ : 0 < κ) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁)) (w : Ici ξ₁ →ᵇ 𝕜) :
    IntegrableOn (fun s ↦ Real.exp (-2 * κ * s) • extProd ξ₁ η w s) (Ioi ξ₁) ∧
    (∀ ξ : ℝ, HasDerivAt (tailPrim ξ₁ (fun s ↦ Real.exp (-2 * κ * s)) η w)
      (-(Real.exp (-2 * κ * ξ) • extProd ξ₁ η w ξ)) ξ) ∧
    Continuous (tailPrim ξ₁ (fun s ↦ Real.exp (-2 * κ * s)) η w) ∧
    (∀ ξ ≥ ξ₁, tailPrim ξ₁ (fun s ↦ Real.exp (-2 * κ * s)) η w ξ =
      ∫ s in Ioi ξ, Real.exp (-2 * κ * s) •
        (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) ∧
    Tendsto (tailPrim ξ₁ (fun s ↦ Real.exp (-2 * κ * s)) η w) atTop (𝓝 0) :=
  tailPrim_props (fun s ↦ Real.exp (-2 * κ * s))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (Real.exp_pos (-2 * κ * ξ₁)).le
    (fun s hs ↦ by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith))
    hη_cont hη_int w

private noncomputable def recKernel {𝕜 : Type*} [RCLike 𝕜] (κ ξ₁ : ℝ) (η : ℝ → 𝕜)
    (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) : 𝕜 :=
  ∫ s in Ioi x.val, ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
    (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)

private lemma recKernel_props {𝕜 : Type*} [RCLike 𝕜] {κ ξ₁ : ℝ} (hκ : 0 < κ) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁)) :
    (∀ w (x : Ici ξ₁), recKernel κ ξ₁ η w x = (2 * κ)⁻¹ • tailPrim ξ₁ (fun _ ↦ 1) η w x.val -
      ((2 * κ)⁻¹ * Real.exp (2 * κ * x.val)) • tailPrim ξ₁ (fun s ↦ Real.exp
          (-2 * κ * s)) η w x.val) ∧
    (∀ w, Continuous (recKernel κ ξ₁ η w)) ∧
    (∀ w (x : Ici ξ₁), ‖recKernel κ ξ₁ η w x‖ ≤ (2 * κ)⁻¹ * ‖w‖ * ∫ s in Ioi x.val, ‖η s‖) ∧
    (∀ u v (x : Ici ξ₁), recKernel κ ξ₁ η u x - recKernel κ ξ₁ η v x =
      recKernel κ ξ₁ η (u - v) x) := by
  have hη_norm : IntegrableOn (fun a ↦ ‖η a‖) (Ioi ξ₁) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hker_le : ∀ (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁), ∀ s > x.val,
      ‖((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
        (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)‖ ≤
      ((2 * κ)⁻¹ * ‖w‖) * ‖η s‖ := fun w x s hs ↦ by
    have hexp : Real.exp (-2 * κ * (s - x.val)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [norm_smul, Real.norm_eq_abs, norm_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hexp))]
    calc (2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val))) *
          (‖η s‖ * ‖w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
        ≤ (2 * κ)⁻¹ * 1 * (‖η s‖ * ‖w‖) := by
          gcongr; exacts [by linarith [Real.exp_pos (-2 * κ * (s - x.val))], w.norm_coe_le_norm _]
      _ = ((2 * κ)⁻¹ * ‖w‖) * ‖η s‖ := by ring
  have hint : ∀ (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁), IntegrableOn
      (fun s ↦ ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
        (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) (Ioi x.val) := fun w x ↦ by
    have hc : ContinuousOn
        (fun s ↦ ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
          (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) (Ioi x.val) :=
      (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn.smul
        ((hη_cont.mono (Ioi_subset_Ici x.property)).mul
          (w.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
            fun s ↦ mem_Ici.mpr (le_max_right s ξ₁))).continuousOn)
    refine ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul ((2 * κ)⁻¹ * ‖w‖)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hker_le w x s hs
  have hdecomp : ∀ (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁),
      recKernel κ ξ₁ η w x = (2 * κ)⁻¹ • tailPrim ξ₁ (fun _ ↦ 1) η w x.val -
        ((2 * κ)⁻¹ * Real.exp (2 * κ * x.val)) •
          tailPrim ξ₁ (fun s ↦ Real.exp (-2 * κ * s)) η w x.val := fun w x ↦ by
    have h1 := tailPrim_one hη_cont hη_int w; have h2 := tailPrim_exp hκ hη_cont hη_int w
    have hi1 : IntegrableOn (fun s ↦ (2 * κ)⁻¹ • ((1 : ℝ) •
        (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩))) (Ioi x.val) :=
      IntegrableOn.congr_fun ((h1.1.mono_set (Ioi_subset_Ioi x.property)).smul (2 * κ)⁻¹)
        (fun s hs ↦ by simp only [extProd, Pi.smul_apply, max_eq_left (x.property.trans hs.out.le)])
        measurableSet_Ioi
    have hi2 : IntegrableOn (fun s ↦ ((2 * κ)⁻¹ * Real.exp (2 * κ * x.val)) •
        (Real.exp (-2 * κ * s) • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)))
        (Ioi x.val) :=
      IntegrableOn.congr_fun
        ((h2.1.mono_set (Ioi_subset_Ioi x.property)).smul ((2 * κ)⁻¹ * Real.exp (2 * κ * x.val)))
        (fun s hs ↦ by simp only [extProd, Pi.smul_apply, max_eq_left (x.property.trans hs.out.le)])
        measurableSet_Ioi
    dsimp only [recKernel]
    rw [h1.2.2.2.1 x.val x.property, h2.2.2.2.1 x.val x.property, ← integral_smul, ← integral_smul,
      ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [show -2 * κ * (s - x.val) = 2 * κ * x.val + (-2 * κ * s) by ring, Real.exp_add]; module
  refine ⟨hdecomp, fun w ↦ ?_, fun w x ↦ ?_, fun u v x ↦ ?_⟩
  · rw [funext (hdecomp w)]
    exact (continuous_const.smul ((tailPrim_one hη_cont hη_int w).2.2.1.comp
      continuous_subtypeVal)).sub ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_subtypeVal))).smul
        ((tailPrim_exp hκ hη_cont hη_int w).2.2.1.comp continuous_subtypeVal))
  · exact (norm_setIntegral_Ioi_le_of_norm_le
      ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul ((2 * κ)⁻¹ * ‖w‖))
      (hker_le w x)).trans_eq (integral_const_mul _ _)
  · dsimp only [recKernel]; rw [← integral_sub (hint u x) (hint v x)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub, smul_sub]

private noncomputable def domKernel {𝕜 : Type*} [RCLike 𝕜] (κ ξ₁ : ℝ) (η : ℝ → 𝕜)
    (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) : 𝕜 :=
  (2 * κ)⁻¹ • (∫ s in Ioi x.val, η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) +
    (2 * κ)⁻¹ • (∫ s in ξ₁..x.val,
      Real.exp (-2 * κ * (x.val - s)) • (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩))

private lemma domKernel_props {𝕜 : Type*} [RCLike 𝕜] {κ ξ₁ : ℝ} (hκ : 0 < κ) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁)) :
    (∀ w (x : Ici ξ₁), domKernel κ ξ₁ η w x = (2 * κ)⁻¹ • tailPrim ξ₁ (fun _ ↦ 1) η w x.val +
      ((2 * κ)⁻¹ * Real.exp (-2 * κ * x.val)) •
        ∫ s in ξ₁..x.val, Real.exp (2 * κ * s) • extProd ξ₁ η w s) ∧
    (∀ w, Continuous (domKernel κ ξ₁ η w)) ∧
    (∀ w (x : Ici ξ₁), ‖domKernel κ ξ₁ η w x‖ ≤ (2 * κ)⁻¹ * ‖w‖ * ∫ s in Ioi ξ₁, ‖η s‖) ∧
    (∀ u v (x : Ici ξ₁), domKernel κ ξ₁ η u x - domKernel κ ξ₁ η v x =
      domKernel κ ξ₁ η (u - v) x) := by
  have hη_norm : IntegrableOn (fun a ↦ ‖η a‖) (Ioi ξ₁) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  have hint_tail : ∀ (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁),
      IntegrableOn (fun s ↦ η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) (Ioi x.val) :=
    fun w x ↦ by
      have hc := (hη_cont.mono (Ioi_subset_Ici x.property)).mul
        (w.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
          fun s ↦ mem_Ici.mpr (le_max_right s ξ₁))).continuousOn
      refine ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul ‖w‖).mono'
        (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [norm_mul, mul_comm]; gcongr; exact w.norm_coe_le_norm _
  have hint_mid : ∀ (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁), IntervalIntegrable
      (fun s ↦ Real.exp (-2 * κ * (x.val - s)) •
        (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) volume ξ₁ x.val := fun w x ↦ by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le x.property]
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.smul
      ((hη_cont.mono Icc_subset_Ici_self).mul
        (w.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const)
          fun s ↦ mem_Ici.mpr (le_max_right s ξ₁))).continuousOn)
  have hdecomp : ∀ (w : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁),
      domKernel κ ξ₁ η w x = (2 * κ)⁻¹ • tailPrim ξ₁ (fun _ ↦ 1) η w x.val +
        ((2 * κ)⁻¹ * Real.exp (-2 * κ * x.val)) •
          ∫ s in ξ₁..x.val, Real.exp (2 * κ * s) • extProd ξ₁ η w s := fun w x ↦ by
    have h1 := (tailPrim_one hη_cont hη_int w).2.2.2.1 x.val x.property
    have hm : (∫ s in ξ₁..x.val, Real.exp (-2 * κ * (x.val - s)) •
          (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) =
        Real.exp (-2 * κ * x.val) • ∫ s in ξ₁..x.val, Real.exp (2 * κ * s) • extProd ξ₁ η w s := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le x.property] at hs; dsimp only [extProd]
      rw [congrArg η (max_eq_left hs.1), smul_smul, ← Real.exp_add]; congr 2; ring
    dsimp only [domKernel]; rw [h1, hm, smul_smul]; simp [one_smul]
  refine ⟨hdecomp, fun w ↦ ?_, fun w x ↦ ?_, fun u v x ↦ ?_⟩
  · have hG_cont : Continuous (fun s ↦ Real.exp (2 * κ * s) • extProd ξ₁ η w s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (extProd_cont hη_cont w)
    have hc2 : Continuous fun y : ℝ ↦ ∫ s in ξ₁..y, Real.exp (2 * κ * s) • extProd ξ₁ η w s :=
      continuous_iff_continuousAt.mpr fun y ↦
        (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable ξ₁ y)
          hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hG_cont.continuousAt).continuousAt
    rw [funext (hdecomp w)]
    exact (continuous_const.smul ((tailPrim_one hη_cont hη_int w).2.2.1.comp
      continuous_subtypeVal)).add ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_subtypeVal))).smul (hc2.comp continuous_subtypeVal))
  · have hb1 : ‖∫ s in Ioi x.val, η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖ ≤
        ∫ s in Ioi x.val, ‖w‖ * ‖η s‖ :=
      norm_setIntegral_Ioi_le_of_norm_le
        ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul ‖w‖) fun s _ ↦ by
          rw [norm_mul, mul_comm]; gcongr; exact w.norm_coe_le_norm _
    have hb2 : ‖∫ s in ξ₁..x.val, Real.exp (-2 * κ * (x.val - s)) •
          (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)‖ ≤
        ∫ s in Ioc ξ₁ x.val, ‖w‖ * ‖η s‖ := by
      rw [intervalIntegral.integral_of_le x.property]
      refine norm_integral_le_of_norm_le ((hη_norm.mono_set Ioc_subset_Ioi_self).const_mul ‖w‖) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, Real.norm_eq_abs, norm_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-2 * κ * (x.val - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      calc Real.exp (-2 * κ * (x.val - s)) *
            (‖η s‖ * ‖w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
          ≤ 1 * (‖η s‖ * ‖w‖) := by gcongr; exact w.norm_coe_le_norm _
        _ = ‖w‖ * ‖η s‖ := by ring
    have hdisj : Disjoint (Ioc ξ₁ x.val) (Ioi x.val) :=
      disjoint_left.mpr fun _ hs₁ hs₂ ↦ not_lt_of_ge hs₁.2 hs₂
    have hsplit : (∫ s in Ioc ξ₁ x.val, ‖w‖ * ‖η s‖) + (∫ s in Ioi x.val, ‖w‖ * ‖η s‖) =
        ‖w‖ * ∫ s in Ioi ξ₁, ‖η s‖ := by
      rw [← setIntegral_union hdisj measurableSet_Ioi
        ((hη_norm.mono_set Ioc_subset_Ioi_self).const_mul ‖w‖)
        ((hη_norm.mono_set (Ioi_subset_Ioi x.property)).const_mul ‖w‖),
        Ioc_union_Ioi_eq_Ioi x.property, integral_const_mul]
    dsimp only [domKernel]; rw [← smul_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * κ))]
    calc (2 * κ)⁻¹ * ‖(∫ s in Ioi x.val, η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) +
          (∫ s in ξ₁..x.val, Real.exp (-2 * κ * (x.val - s)) •
            (η s * w ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩))‖
        ≤ (2 * κ)⁻¹ * ((∫ s in Ioc ξ₁ x.val, ‖w‖ * ‖η s‖) + ∫ s in Ioi x.val, ‖w‖ * ‖η s‖) := by
          gcongr; exact (norm_add_le _ _).trans (by linarith)
      _ = (2 * κ)⁻¹ * ‖w‖ * ∫ s in Ioi ξ₁, ‖η s‖ := by rw [hsplit]; ring
  · dsimp only [domKernel]
    have hsub1 : (∫ s in Ioi x.val, η s * (u - v) ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) =
        (∫ s in Ioi x.val, η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) -
          ∫ s in Ioi x.val, η s * v ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩ := by
      rw [← integral_sub (hint_tail u x) (hint_tail v x)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub]
    have hsub2 : (∫ s in ξ₁..x.val, Real.exp (-2 * κ * (x.val - s)) •
          (η s * (u - v) ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) =
        (∫ s in ξ₁..x.val, Real.exp (-2 * κ * (x.val - s)) •
          (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) -
        ∫ s in ξ₁..x.val, Real.exp (-2 * κ * (x.val - s)) •
          (η s * v ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) := by
      rw [← intervalIntegral.integral_sub (hint_mid u x) (hint_mid v x)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub, smul_sub]
    rw [hsub1, hsub2]; module

end PrivateHelpers

/-! ### 1. Exponential Normal-Form Liouville–Green Theory -/

section ExponentialNormalForm

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Recessive Volterra integral operator on `Ici ξ₁ →ᵇ 𝕜` for `W'' - κ² W = η W` (`κ > 0`). -/
noncomputable def lgExpRecessiveOp (κ : ℝ) (hκ : 0 < κ) (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) : Ici ξ₁ →ᵇ 𝕜 :=
  have hk := recKernel_props hκ hη_cont hη_int
  have hη_norm : IntegrableOn (fun a ↦ ‖η a‖) (Ioi ξ₁) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (1 : 𝕜) + recKernel κ ξ₁ η u x)
    (continuous_const.add (hk.2.1 u)) (1 + (2 * κ)⁻¹ * ‖u‖ * ∫ s in Ioi ξ₁, ‖η s‖)
    (fun x ↦ (norm_add_le _ _).trans (add_le_add (by simp) ((hk.2.2.1 u x).trans
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set hη_norm (.of_forall fun _ ↦ norm_nonneg _)
        (Ioi_subset_Ioi x.property).eventuallySubset) (by positivity)))))

/-- Pointwise defining formula for `ODE.lgExpRecessiveOp`. -/
theorem lgExpRecessiveOp_def (κ : ℝ) (hκ : 0 < κ) (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) :
    lgExpRecessiveOp κ hκ ξ₁ η hη_cont hη_int u x = (1 : 𝕜) +
      ∫ s in Ioi x.val, ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
        (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) := by
  unfold lgExpRecessiveOp recKernel; simp

@[simp, grind =]
theorem lgExpRecessiveOp_apply (κ : ℝ) (hκ : 0 < κ) (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) :
    lgExpRecessiveOp κ hκ ξ₁ η hη_cont hη_int u x = (1 : 𝕜) +
      ∫ s in Ioi x.val, ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
        (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) :=
  lgExpRecessiveOp_def κ hκ ξ₁ η hη_cont hη_int u x

/-- Dominant Volterra–Fredholm operator on `Ici ξ₁ →ᵇ 𝕜` for `W'' - κ² W = η W` (`κ > 0`). -/
noncomputable def lgExpDominantOp (κ : ℝ) (hκ : 0 < κ) (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) : Ici ξ₁ →ᵇ 𝕜 :=
  have hk := domKernel_props hκ hη_cont hη_int
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ (1 : 𝕜) - domKernel κ ξ₁ η u x)
    (continuous_const.sub (hk.2.1 u)) (1 + (2 * κ)⁻¹ * ‖u‖ * ∫ s in Ioi ξ₁, ‖η s‖)
    (fun x ↦ (norm_sub_le _ _).trans (by simpa using hk.2.2.1 u x))

/-- Pointwise defining formula for `ODE.lgExpDominantOp`. -/
theorem lgExpDominantOp_def (κ : ℝ) (hκ : 0 < κ) (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) :
    lgExpDominantOp κ hκ ξ₁ η hη_cont hη_int u x = (1 : 𝕜) -
      (2 * κ)⁻¹ • (∫ s in Ioi x.val, η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) -
      (2 * κ)⁻¹ • (∫ s in ξ₁..x.val,
        Real.exp (-2 * κ * (x.val -
            s)) • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) := by
  unfold lgExpDominantOp domKernel; simp [sub_sub]

@[simp, grind =]
theorem lgExpDominantOp_apply (κ : ℝ) (hκ : 0 < κ) (ξ₁ : ℝ) (η : ℝ → 𝕜)
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (u : Ici ξ₁ →ᵇ 𝕜) (x : Ici ξ₁) :
    lgExpDominantOp κ hκ ξ₁ η hη_cont hη_int u x = (1 : 𝕜) -
      (2 * κ)⁻¹ • (∫ s in Ioi x.val, η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) -
      (2 * κ)⁻¹ • (∫ s in ξ₁..x.val,
        Real.exp (-2 * κ * (x.val - s)) • (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) :=
  lgExpDominantOp_def κ hκ ξ₁ η hη_cont hη_int u x

/-- Banach contraction of `ODE.lgExpRecessiveOp` with Lipschitz constant `1 / 8`. -/
theorem contractingWith_lgExpRecessiveOp {κ ξ₁ : ℝ} (hκ : 0 < κ) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4) :
    ContractingWith (1 / 8 : ℝ≥0) (lgExpRecessiveOp κ hκ ξ₁ η hη_cont hη_int) := by
  have hk := recKernel_props hκ hη_cont hη_int
  have hη_norm : IntegrableOn (fun a ↦ ‖η a‖) (Ioi ξ₁) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]; intro x
  rw [dist_eq_norm, lgExpRecessiveOp_apply, lgExpRecessiveOp_apply, add_sub_add_left_eq_sub,
    show (∫ s in Ioi x.val, ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
        (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) -
      (∫ s in Ioi x.val, ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - x.val)))) •
        (η s * v ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) =
      recKernel κ ξ₁ η u x - recKernel κ ξ₁ η v x from rfl, hk.2.2.2 u v x]
  have h8 : (2 * κ)⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ ↑(1 / 8 : ℝ≥0) := by
    push_cast
    calc (2 * κ)⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ = 1 / 2 * (κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖) := by
          field_simp [hκ.ne']
      _ ≤ 1 / 2 * (1 / 4) := by gcongr
      _ = 1 / 8 := by norm_num
  refine (hk.2.2.1 (u - v) x).trans ?_; rw [← dist_eq_norm]
  calc (2 * κ)⁻¹ * dist u v * ∫ s in Ioi x.val, ‖η s‖
      ≤ (2 * κ)⁻¹ * dist u v * ∫ s in Ioi ξ₁, ‖η s‖ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hη_norm
          (.of_forall fun _ ↦ norm_nonneg _) (Ioi_subset_Ioi x.property).eventuallySubset)
              (by positivity)
    _ = ((2 * κ)⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖) * dist u v := by ring
    _ ≤ ↑(1 / 8 : ℝ≥0) * dist u v := by gcongr

/-- **Recessive exponential normal-form Liouville–Green solution** with explicit `L¹`-tail
bounds. -/
theorem exists_lgExp_recessive {κ ξ₀ ξ₁ : ℝ} (hκ : 0 < κ) (hξ₁ : ξ₀ ≤ ξ₁) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4) :
    ∃ W : ℝ → 𝕜, ∃ C ≥ 0, ContDiff ℝ 2 W ∧
      (∀ ξ ≥ ξ₁, deriv (deriv W) ξ - (κ ^ 2) • W ξ = η ξ * W ξ) ∧
      (∀ ξ ≥ ξ₁, ‖Real.exp (κ * ξ) • W ξ - 1‖ ≤ C * ∫ s in Ioi ξ, ‖η s‖) ∧
      (∀ ξ ≥ ξ₁, ‖Real.exp (κ * ξ) • deriv W ξ - (-(κ : 𝕜))‖ ≤
        (κ * C) * ∫ s in Ioi ξ, ‖η s‖) ∧
      Tendsto (fun ξ ↦ Real.exp (κ * ξ) • W ξ) atTop (𝓝 1) ∧
      Tendsto (fun ξ ↦ Real.exp (κ * ξ) • deriv W ξ) atTop (𝓝 (-(κ : 𝕜))) := by
  have hη_cont₁ := hη_cont.mono (Ici_subset_Ici.mpr hξ₁)
  have hη_int₁ := hη_int.mono_set (Ici_subset_Ici.mpr hξ₁)
  have hcontr := contractingWith_lgExpRecessiveOp hκ hη_cont₁ hη_int₁ hsmall
  let u : Ici ξ₁ →ᵇ 𝕜 := ContractingWith.fixedPoint _ hcontr
  have hu_fix : lgExpRecessiveOp κ hκ ξ₁ η hη_cont₁ hη_int₁ u = u := hcontr.fixedPoint_isFixedPt
  have hJ₀ := tailPrim_one hη_cont₁ hη_int₁ u; have hJ₂ := tailPrim_exp hκ hη_cont₁ hη_int₁ u
  let J₀ := tailPrim ξ₁ (fun _ ↦ 1) η u
  let J₂ := tailPrim ξ₁ (fun s ↦ Real.exp (-2 * κ * s)) η u
  let W : ℝ → 𝕜 := fun ξ ↦
    Real.exp (-κ * ξ) • ((1 : 𝕜) + (2 * κ)⁻¹ • J₀ ξ) - ((2 * κ)⁻¹ * Real.exp (κ * ξ)) • J₂ ξ
  let W' : ℝ → 𝕜 := fun ξ ↦
    (-κ * Real.exp (-κ * ξ)) • ((1 : 𝕜) + (2 * κ)⁻¹ • J₀ ξ) -
      ((1 / 2 : ℝ) * Real.exp (κ * ξ)) • J₂ ξ
  let W'' : ℝ → 𝕜 := fun ξ ↦ (κ ^ 2) • W ξ + Real.exp (-κ * ξ) • extProd ξ₁ η u ξ
  have h1J : ∀ ξ : ℝ, HasDerivAt (fun t ↦ (1 : 𝕜) + (2 * κ)⁻¹ • J₀ t)
      (-((2 * κ)⁻¹ • extProd ξ₁ η u ξ)) ξ := fun ξ ↦
    (((hJ₀.2.1 ξ).const_smul (2 * κ)⁻¹).const_add (1 : 𝕜)).congr_deriv (by module)
  have hW_d : ∀ ξ : ℝ, HasDerivAt W (W' ξ) ξ := fun ξ ↦ by
    refine (((hasDerivAt_exp_const_mul (-κ) ξ).smul (h1J ξ)).sub
      (((hasDerivAt_exp_const_mul κ ξ).const_mul (2 * κ)⁻¹).smul (hJ₂.2.1 ξ))).congr_deriv ?_
    dsimp only [W', Function.comp_apply]
    rw [show -2 * κ * ξ = -κ * ξ - κ * ξ by ring, Real.exp_sub]
    (match_scalars <;> field_simp [hκ.ne', (Real.exp_pos (κ * ξ)).ne']); ring
  have hW'_d : ∀ ξ : ℝ, HasDerivAt W' (W'' ξ) ξ := fun ξ ↦ by
    refine ((((hasDerivAt_exp_const_mul (-κ) ξ).const_mul (-κ)).smul (h1J ξ)).sub
      (((hasDerivAt_exp_const_mul κ ξ).const_mul (1 / 2 : ℝ)).smul (hJ₂.2.1 ξ))).congr_deriv ?_
    dsimp only [W'', W, Function.comp_apply]
    rw [show -2 * κ * ξ = -κ * ξ - κ * ξ by ring, Real.exp_sub]
    (match_scalars <;> field_simp [hκ.ne', (Real.exp_pos (κ * ξ)).ne']); ring
  have hW_c2 : ContDiff ℝ 2 W := contDiff_two_of_hasDerivAt hW_d hW'_d
    ((continuous_const.smul (continuous_iff_continuousAt.mpr fun ξ ↦ (hW_d ξ).continuousAt)).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (extProd_cont hη_cont₁ u)))
  have hexp_W_eq_u : ∀ (ξ : ℝ) (hξ : ξ ≥ ξ₁),
      Real.exp (κ * ξ) • W ξ = u ⟨ξ, mem_Ici.mpr hξ⟩ := fun ξ hξ ↦ by
    rw [← congrArg (fun f : Ici ξ₁ →ᵇ 𝕜 ↦ f ⟨ξ, mem_Ici.mpr hξ⟩) hu_fix, lgExpRecessiveOp_apply,
      show (∫ s in Ioi (⟨ξ, mem_Ici.mpr hξ⟩ : Ici ξ₁).val,
        ((2 * κ)⁻¹ * (1 - Real.exp (-2 * κ * (s - (⟨ξ, mem_Ici.mpr hξ⟩ : Ici ξ₁).val)))) •
          (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) =
        recKernel κ ξ₁ η u ⟨ξ, mem_Ici.mpr hξ⟩ from rfl,
      (recKernel_props hκ hη_cont₁ hη_int₁).1 u ⟨ξ, mem_Ici.mpr hξ⟩]
    dsimp only [W, J₀, J₂]
    have h1 : Real.exp (κ * ξ) * Real.exp (-κ * ξ) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (κ * ξ) * ((2 * κ)⁻¹ * Real.exp (κ * ξ)) =
        (2 * κ)⁻¹ * Real.exp (2 * κ * ξ) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [smul_sub, smul_smul, h1, one_smul, smul_smul, h2, add_sub_assoc]
  have hderiv_W : deriv W = W' := funext fun ξ ↦ (hW_d ξ).deriv
  have hode : ∀ ξ ≥ ξ₁, deriv (deriv W) ξ - (κ ^ 2) • W ξ = η ξ * W ξ := fun ξ hξ ↦ by
    rw [hderiv_W, (hW'_d ξ).deriv]; dsimp only [W'', extProd]
    have hu_eq : Real.exp (-κ * ξ) • u ⟨max ξ ξ₁, mem_Ici.mpr (le_max_right ξ ξ₁)⟩ = W ξ := by
      rw [show (⟨max ξ ξ₁, mem_Ici.mpr (le_max_right ξ ξ₁)⟩ : Ici ξ₁) = ⟨ξ, mem_Ici.mpr hξ⟩ from
        Subtype.ext (max_eq_left hξ), ← hexp_W_eq_u ξ hξ, smul_smul, ← Real.exp_add]; simp
    rw [congrArg η (max_eq_left hξ), mul_comm (η ξ), ← smul_mul_assoc, hu_eq,
      mul_comm (W ξ), add_sub_cancel_left]
  have hη_norm : IntegrableOn (fun a ↦ ‖η a‖) (Ioi ξ₀) :=
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int).norm
  let C : ℝ := κ⁻¹ * ‖u‖
  have hbW : ∀ ξ ≥ ξ₁, ‖Real.exp (κ * ξ) • W ξ - 1‖ ≤ C * ∫ s in Ioi ξ, ‖η s‖ := fun ξ hξ ↦ by
    rw [hexp_W_eq_u ξ hξ, ← congrArg (fun f : Ici ξ₁ →ᵇ 𝕜 ↦ f ⟨ξ, mem_Ici.mpr hξ⟩) hu_fix,
      lgExpRecessiveOp_apply, add_sub_cancel_left]
    refine ((recKernel_props hκ hη_cont₁ hη_int₁).2.2.1 u ⟨ξ, mem_Ici.mpr hξ⟩).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inv_anti₀ hκ (by linarith)) (norm_nonneg u))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
  have hbW' : ∀ ξ ≥ ξ₁, ‖Real.exp (κ * ξ) • deriv W ξ - (-(κ : 𝕜))‖ ≤
      (κ * C) * ∫ s in Ioi ξ, ‖η s‖ := fun ξ hξ ↦ by
    rw [hderiv_W]
    have hrew : Real.exp (κ * ξ) • W' ξ - (-(κ : 𝕜)) =
        -((1 / 2 : ℝ) • J₀ ξ) - (1 / 2 : ℝ) • (Real.exp (2 * κ * ξ) • J₂ ξ) := by
      rw [show (-(κ : 𝕜)) = (-κ) • (1 : 𝕜) by rw [Algebra.smul_def, mul_one, map_neg]]
      dsimp only [W']
      have h1 : Real.exp (κ * ξ) * (-κ * Real.exp (-κ * ξ)) = -κ := by
        rw [mul_left_comm, ← Real.exp_add]; simp
      have h2 : Real.exp (κ * ξ) * (1 / 2 * Real.exp (κ * ξ)) = 1 / 2 * Real.exp (2 * κ * ξ) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [smul_sub, smul_smul, h1, smul_smul, h2, ← mul_smul]
      (match_scalars <;> field_simp [hκ.ne']); ring
    have hJ₀_le : ‖J₀ ξ‖ ≤ ‖u‖ * ∫ s in Ioi ξ, ‖η s‖ := by
      dsimp only [J₀]; rw [hJ₀.2.2.2.1 ξ hξ]
      refine (norm_setIntegral_Ioi_le_of_norm_le
        ((hη_norm.mono_set (Ioi_subset_Ioi (hξ₁.trans hξ))).const_mul ‖u‖) fun s _ ↦ ?_).trans_eq
        (integral_const_mul ‖u‖ _)
      rw [one_smul, norm_mul, mul_comm]; gcongr; exact u.norm_coe_le_norm _
    have hJ₂_le : ‖Real.exp (2 * κ * ξ) • J₂ ξ‖ ≤ ‖u‖ * ∫ s in Ioi ξ, ‖η s‖ := by
      dsimp only [J₂]; rw [hJ₂.2.2.2.1 ξ hξ, ← integral_smul]
      refine (norm_setIntegral_Ioi_le_of_norm_le
        ((hη_norm.mono_set (Ioi_subset_Ioi (hξ₁.trans hξ))).const_mul ‖u‖) fun s hs ↦ ?_).trans_eq
        (integral_const_mul ‖u‖ _)
      rw [smul_smul, ← Real.exp_add, norm_smul, Real.norm_eq_abs, norm_mul,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (2 * κ * ξ + -2 * κ * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs])
      calc Real.exp (2 * κ * ξ + -2 * κ * s) *
            (‖η s‖ * ‖u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
          ≤ 1 * (‖η s‖ * ‖u‖) := by gcongr; exact u.norm_coe_le_norm _
        _ = ‖u‖ * ‖η s‖ := by ring
    have htri := norm_sub_le (-((1 / 2 : ℝ) • J₀ ξ)) ((1 / 2 : ℝ) • (Real.exp (2 * κ * ξ) • J₂ ξ))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs] at htri; norm_num at htri
    rw [hrew, show κ * C = ‖u‖ by dsimp only [C]; field_simp [hκ.ne']]; linarith
  have htail0 := tendsto_tail_integral_zero hη_norm
  refine ⟨W, C, by positivity, hW_c2, hode, hbW, hbW', ?_, ?_⟩
  · have h0 : Tendsto (fun ξ ↦ Real.exp (κ * ξ) • W ξ - 1) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ; exact hbW ξ hξ)
        (by simpa using htail0.const_mul C)
    simpa using h0.add (tendsto_const_nhds (x := (1 : 𝕜)))
  · have h0 : Tendsto (fun ξ ↦ Real.exp (κ * ξ) • deriv W ξ - (-(κ : 𝕜))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ; exact hbW' ξ hξ)
        (by simpa using htail0.const_mul (κ * C))
    simpa using h0.add (tendsto_const_nhds (x := -(κ : 𝕜)))

/-- Banach contraction of `ODE.lgExpDominantOp` with Lipschitz constant `1 / 8`. -/
theorem contractingWith_lgExpDominantOp {κ ξ₁ : ℝ} (hκ : 0 < κ) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₁)) (hη_int : IntegrableOn η (Ici ξ₁))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4) :
    ContractingWith (1 / 8 : ℝ≥0) (lgExpDominantOp κ hκ ξ₁ η hη_cont hη_int) := by
  have hk := domKernel_props hκ hη_cont hη_int
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [BoundedContinuousFunction.dist_le (by positivity)]; intro x
  have hsub : lgExpDominantOp κ hκ ξ₁ η hη_cont hη_int u x -
      lgExpDominantOp κ hκ ξ₁ η hη_cont hη_int v x =
      -(domKernel κ ξ₁ η u x - domKernel κ ξ₁ η v x) := by
    rw [lgExpDominantOp_apply, lgExpDominantOp_apply]; dsimp only [domKernel]; abel
  rw [dist_eq_norm, hsub, norm_neg, hk.2.2.2 u v x]
  have h8 : (2 * κ)⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ ↑(1 / 8 : ℝ≥0) := by
    push_cast
    calc (2 * κ)⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ = 1 / 2 * (κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖) := by
          field_simp [hκ.ne']
      _ ≤ 1 / 2 * (1 / 4) := by gcongr
      _ = 1 / 8 := by norm_num
  refine (hk.2.2.1 (u - v) x).trans ?_; rw [← dist_eq_norm, mul_right_comm]; gcongr

/-- **Dominant exponential normal-form Liouville–Green solution** on `[ξ₁, ∞)`. -/
theorem exists_lgExp_dominant {κ ξ₀ ξ₁ : ℝ} (hκ : 0 < κ) (hξ₁ : ξ₀ ≤ ξ₁) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4) :
    ∃ W : ℝ → 𝕜, ContDiff ℝ 2 W ∧
      (∀ ξ ≥ ξ₁, deriv (deriv W) ξ - (κ ^ 2) • W ξ = η ξ * W ξ) ∧
      Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • W ξ) atTop (𝓝 1) ∧
      Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • deriv W ξ) atTop (𝓝 (κ : 𝕜)) := by
  have hη_cont₁ := hη_cont.mono (Ici_subset_Ici.mpr hξ₁)
  have hη_int₁ := hη_int.mono_set (Ici_subset_Ici.mpr hξ₁)
  have hcontr := contractingWith_lgExpDominantOp hκ hη_cont₁ hη_int₁ hsmall
  let u : Ici ξ₁ →ᵇ 𝕜 := ContractingWith.fixedPoint _ hcontr
  have hu_fix : lgExpDominantOp κ hκ ξ₁ η hη_cont₁ hη_int₁ u = u := hcontr.fixedPoint_isFixedPt
  have hK₀ := tailPrim_one hη_cont₁ hη_int₁ u
  let G₂ : ℝ → 𝕜 := fun s ↦ Real.exp (2 * κ * s) • extProd ξ₁ η u s
  have hG₂_cont : Continuous G₂ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (extProd_cont hη_cont₁ u)
  let K₀ := tailPrim ξ₁ (fun _ ↦ 1) η u; let K₂ : ℝ → 𝕜 := fun ξ ↦ ∫ s in ξ₁..ξ, G₂ s
  have hK₂_d : ∀ ξ : ℝ, HasDerivAt K₂ (G₂ ξ) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hG₂_cont.intervalIntegrable ξ₁ ξ)
      hG₂_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hG₂_cont.continuousAt
  let W : ℝ → 𝕜 := fun ξ ↦
    Real.exp (κ * ξ) • ((1 : 𝕜) - (2 * κ)⁻¹ • K₀ ξ) - ((2 * κ)⁻¹ * Real.exp (-κ * ξ)) • K₂ ξ
  let W' : ℝ → 𝕜 := fun ξ ↦
    (κ * Real.exp (κ * ξ)) • ((1 : 𝕜) - (2 * κ)⁻¹ • K₀ ξ) +
      ((1 / 2 : ℝ) * Real.exp (-κ * ξ)) • K₂ ξ
  let W'' : ℝ → 𝕜 := fun ξ ↦ (κ ^ 2) • W ξ + Real.exp (κ * ξ) • extProd ξ₁ η u ξ
  have h1K : ∀ ξ : ℝ, HasDerivAt (fun t ↦ (1 : 𝕜) - (2 * κ)⁻¹ • K₀ t)
      ((2 * κ)⁻¹ • ((1 : ℝ) • extProd ξ₁ η u ξ)) ξ := fun ξ ↦
    (((hK₀.2.1 ξ).const_smul (2 * κ)⁻¹).const_sub (1 : 𝕜)).congr_deriv (by module)
  have hW_d : ∀ ξ : ℝ, HasDerivAt W (W' ξ) ξ := fun ξ ↦ by
    refine (((hasDerivAt_exp_const_mul κ ξ).smul (h1K ξ)).sub
      (((hasDerivAt_exp_const_mul (-κ) ξ).const_mul (2 * κ)⁻¹).smul (hK₂_d ξ))).congr_deriv ?_
    dsimp only [W', G₂, Function.comp_apply]
    rw [show 2 * κ * ξ = κ * ξ - (-κ * ξ) by ring, Real.exp_sub]
    (match_scalars <;> field_simp [hκ.ne', (Real.exp_pos (-κ * ξ)).ne']); ring
  have hW'_d : ∀ ξ : ℝ, HasDerivAt W' (W'' ξ) ξ := fun ξ ↦ by
    refine ((((hasDerivAt_exp_const_mul κ ξ).const_mul κ).smul (h1K ξ)).add
      (((hasDerivAt_exp_const_mul (-κ) ξ).const_mul (1 / 2 : ℝ)).smul (hK₂_d ξ))).congr_deriv ?_
    dsimp only [W'', W, G₂, Function.comp_apply]
    rw [show 2 * κ * ξ = κ * ξ - (-κ * ξ) by ring, Real.exp_sub]
    (match_scalars <;> field_simp [hκ.ne', (Real.exp_pos (-κ * ξ)).ne']); ring
  have hW_c2 : ContDiff ℝ 2 W := contDiff_two_of_hasDerivAt hW_d hW'_d
    ((continuous_const.smul (continuous_iff_continuousAt.mpr fun ξ ↦ (hW_d ξ).continuousAt)).add
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (extProd_cont hη_cont₁ u)))
  have hexp_W_eq_u : ∀ (ξ : ℝ) (hξ : ξ ≥ ξ₁),
      Real.exp (-κ * ξ) • W ξ = u ⟨ξ, mem_Ici.mpr hξ⟩ := fun ξ hξ ↦ by
    rw [← congrArg (fun f : Ici ξ₁ →ᵇ 𝕜 ↦ f ⟨ξ, mem_Ici.mpr hξ⟩) hu_fix, lgExpDominantOp_apply,
      sub_sub, show (2 * κ)⁻¹ • (∫ s in Ioi (⟨ξ, mem_Ici.mpr hξ⟩ : Ici ξ₁).val,
          η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩) +
        (2 * κ)⁻¹ • (∫ s in ξ₁..(⟨ξ, mem_Ici.mpr hξ⟩ : Ici ξ₁).val,
          Real.exp (-2 * κ * ((⟨ξ, mem_Ici.mpr hξ⟩ : Ici ξ₁).val - s)) •
            (η s * u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩)) =
        domKernel κ ξ₁ η u ⟨ξ, mem_Ici.mpr hξ⟩ from rfl,
      (domKernel_props hκ hη_cont₁ hη_int₁).1 u ⟨ξ, mem_Ici.mpr hξ⟩]
    dsimp only [W, K₀, K₂, G₂]
    have h1 : Real.exp (-κ * ξ) * Real.exp (κ * ξ) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-κ * ξ) * ((2 * κ)⁻¹ * Real.exp (-κ * ξ)) =
        (2 * κ)⁻¹ * Real.exp (-2 * κ * ξ) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [smul_sub, smul_smul, h1, one_smul, smul_smul, h2, sub_sub]
  have hderiv_W : deriv W = W' := funext fun ξ ↦ (hW_d ξ).deriv
  have hode : ∀ ξ ≥ ξ₁, deriv (deriv W) ξ - (κ ^ 2) • W ξ = η ξ * W ξ := fun ξ hξ ↦ by
    rw [hderiv_W, (hW'_d ξ).deriv]; dsimp only [W'', extProd]
    have hu_eq : Real.exp (κ * ξ) • u ⟨max ξ ξ₁, mem_Ici.mpr (le_max_right ξ ξ₁)⟩ = W ξ := by
      rw [show (⟨max ξ ξ₁, mem_Ici.mpr (le_max_right ξ ξ₁)⟩ : Ici ξ₁) = ⟨ξ, mem_Ici.mpr hξ⟩ from
        Subtype.ext (max_eq_left hξ), ← hexp_W_eq_u ξ hξ, smul_smul, ← Real.exp_add]; simp
    rw [congrArg η (max_eq_left hξ), mul_comm (η ξ), ← smul_mul_assoc, hu_eq,
      mul_comm (W ξ), add_sub_cancel_left]
  have hK₂_lim : Tendsto (fun ξ ↦ Real.exp (-2 * κ * ξ) • K₂ ξ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hη_norm : IntegrableOn (fun a ↦ ‖η a‖) (Ioi ξ₁) :=
      (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hη_int₁).norm
    let M : ℝ := ‖u‖ + 1; have hM : 0 < M := by positivity
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (tendsto_tail_integral_zero hη_norm)
      (ε / (2 * M)) (div_pos hε (by positivity))
    let R : ℝ := max ξ₁ R₁; have hR_ge : ξ₁ ≤ R := le_max_left ξ₁ R₁
    have htail_R : M * ∫ s in Ioi R, ‖η s‖ < ε / 2 := by
      have hlt := hR₁ R (le_max_right ξ₁ R₁)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)] at hlt
      calc M * ∫ s in Ioi R, ‖η s‖ < M * (ε / (2 * M)) := by gcongr
        _ = ε / 2 := by field_simp [hM.ne']
    have hexp_zero : Tendsto
        (fun ξ ↦ Real.exp (-2 * κ * ξ) * ‖∫ s in ξ₁..R, G₂ s‖) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * κ < 0))).mul_const
        ‖∫ s in ξ₁..R, G₂ s‖
    obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp hexp_zero (ε / 2) (half_pos hε)
    refine ⟨max R R₂, fun ξ hξ ↦ ?_⟩
    have hξ_R : R ≤ ξ := (le_max_left R R₂).trans hξ
    rw [dist_zero_right]; dsimp only [K₂]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hG₂_cont.intervalIntegrable ξ₁ R) (hG₂_cont.intervalIntegrable R ξ), smul_add]
    have hp1 : ‖Real.exp (-2 * κ * ξ) • ∫ s in ξ₁..R, G₂ s‖ < ε / 2 := by
      have hlt := hR₂ ξ ((le_max_right R R₂).trans hξ)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hp2 : ‖Real.exp (-2 * κ * ξ) • ∫ s in R..ξ, G₂ s‖ < ε / 2 := by
      rw [← intervalIntegral.integral_smul, intervalIntegral.integral_of_le hξ_R]
      have hle : ‖∫ s in Ioc R ξ, Real.exp (-2 * κ * ξ) • G₂ s‖ ≤ ∫ s in Ioc R ξ, M * ‖η s‖ := by
        refine norm_integral_le_of_norm_le
          ((hη_norm.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hR_ge))).const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp only [G₂, extProd]
        rw [congrArg η (max_eq_left (hR_ge.trans hs.1.le)), smul_smul, ← Real.exp_add,
          norm_smul, Real.norm_eq_abs, norm_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-2 * κ * ξ + 2 * κ * s) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        calc Real.exp (-2 * κ * ξ + 2 * κ * s) *
              (‖η s‖ * ‖u ⟨max s ξ₁, mem_Ici.mpr (le_max_right s ξ₁)⟩‖)
            ≤ 1 * (‖η s‖ * M) := by
              gcongr; exact (u.norm_coe_le_norm _).trans (by dsimp only [M]; linarith)
          _ = M * ‖η s‖ := by ring
      refine (hle.trans ?_).trans_lt htail_R; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (hη_norm.mono_set (Ioi_subset_Ioi hR_ge))
          (.of_forall fun _ ↦ norm_nonneg _) Ioc_subset_Ioi_self.eventuallySubset) hM.le
    exact (norm_add_le _ _).trans_lt (by linarith)
  refine ⟨W, hW_c2, hode, ?_, ?_⟩
  · have hrew : (fun ξ ↦ Real.exp (-κ * ξ) • W ξ) =
        fun ξ ↦ ((1 : 𝕜) - (2 * κ)⁻¹ • K₀ ξ) - (2 * κ)⁻¹ • (Real.exp (-2 * κ * ξ) • K₂ ξ) := by
      funext ξ; dsimp only [W]
      have h1 : Real.exp (-κ * ξ) * Real.exp (κ * ξ) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-κ * ξ) * ((2 * κ)⁻¹ * Real.exp (-κ * ξ)) =
          (2 * κ)⁻¹ * Real.exp (-2 * κ * ξ) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [smul_sub, smul_smul, h1, one_smul, smul_smul, h2, mul_smul]
    rw [hrew]; simpa using ((tendsto_const_nhds (x := (1 : 𝕜))).sub
      (hK₀.2.2.2.2.const_smul (2 * κ)⁻¹)).sub (hK₂_lim.const_smul (2 * κ)⁻¹)
  · rw [hderiv_W, show (κ : 𝕜) = κ • (1 : 𝕜) by rw [Algebra.smul_def, mul_one]]
    have hrew : (fun ξ ↦ Real.exp (-κ * ξ) • W' ξ) =
        fun ξ ↦ κ • ((1 : 𝕜) - (2 * κ)⁻¹ • K₀ ξ) +
          (1 / 2 : ℝ) • (Real.exp (-2 * κ * ξ) • K₂ ξ) := by
      funext ξ; dsimp only [W']
      have h1 : Real.exp (-κ * ξ) * (κ * Real.exp (κ * ξ)) = κ := by
        rw [mul_left_comm, ← Real.exp_add]; simp
      have h2 : Real.exp (-κ * ξ) * (1 / 2 * Real.exp (-κ * ξ)) =
          1 / 2 * Real.exp (-2 * κ * ξ) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [smul_add, smul_smul, h1, smul_smul, h2, mul_smul]
    rw [hrew]; simpa using (((tendsto_const_nhds (x := (1 : 𝕜))).sub
      (hK₀.2.2.2.2.const_smul (2 * κ)⁻¹)).const_smul κ).add (hK₂_lim.const_smul (1 / 2 : ℝ))

/-- **Fundamental basis and Wronskian** `2 * (κ : 𝕜)` for `W'' - κ² W = η W` on `[ξ₁, ∞)`. -/
theorem exists_lgExp_fundamental_basis {κ ξ₀ ξ₁ : ℝ} (hκ : 0 < κ) (hξ₁ : ξ₀ ≤ ξ₁) {η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4) :
    ∃ W_neg W_pos : ℝ → 𝕜, ContDiff ℝ 2 W_neg ∧ ContDiff ℝ 2 W_pos ∧
      (∀ ξ ≥ ξ₁, deriv (deriv W_neg) ξ - (κ ^ 2) • W_neg ξ = η ξ * W_neg ξ) ∧
      (∀ ξ ≥ ξ₁, deriv (deriv W_pos) ξ - (κ ^ 2) • W_pos ξ = η ξ * W_pos ξ) ∧
      Tendsto (fun ξ ↦ Real.exp (κ * ξ) • W_neg ξ) atTop (𝓝 1) ∧
      Tendsto (fun ξ ↦ Real.exp (κ * ξ) • deriv W_neg ξ) atTop (𝓝 (-(κ : 𝕜))) ∧
      Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • W_pos ξ) atTop (𝓝 1) ∧
      Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • deriv W_pos ξ) atTop (𝓝 (κ : 𝕜)) ∧
      (∀ ξ ≥ ξ₁, W_neg ξ * deriv W_pos ξ - deriv W_neg ξ * W_pos ξ = 2 * (κ : 𝕜)) ∧
      (∀ W W' : ℝ → 𝕜,
        (∀ ξ ≥ ξ₁, HasDerivAt W (W' ξ) ξ) →
        (∀ ξ ≥ ξ₁, HasDerivAt W' ((κ ^ 2) • W ξ + η ξ * W ξ) ξ) →
        ∃! b : 𝕜 × 𝕜, ∀ ξ ≥ ξ₁,
          W ξ = b.1 * W_neg ξ + b.2 * W_pos ξ ∧
            W' ξ = b.1 * deriv W_neg ξ + b.2 * deriv W_pos ξ) := by
  obtain ⟨Wn, _, _, hWn_c2, hWn_ode, _, _, hWn_lim, hWn'_lim⟩ :=
    exists_lgExp_recessive hκ hξ₁ hη_cont hη_int hsmall
  obtain ⟨Wp, hWp_c2, hWp_ode, hWp_lim, hWp'_lim⟩ :=
    exists_lgExp_dominant hκ hξ₁ hη_cont hη_int hsmall
  have hwr_zero : ∀ U U' V V' : ℝ → 𝕜,
      (∀ ξ ≥ ξ₁, HasDerivAt U (U' ξ) ξ) → (∀ ξ ≥ ξ₁, HasDerivAt U' ((κ ^ 2) • U ξ + η ξ * U ξ) ξ) →
      (∀ ξ ≥ ξ₁, HasDerivAt V (V' ξ) ξ) → (∀ ξ ≥ ξ₁, HasDerivAt V' ((κ ^ 2) • V ξ + η ξ * V ξ) ξ) →
      ∀ ξ ≥ ξ₁, U ξ * V' ξ - U' ξ * V ξ = U ξ₁ * V' ξ₁ - U' ξ₁ * V ξ₁ :=
    fun U U' V V' hU hU' hV hV' ↦ eq_const_on_Ici_of_hasDerivAt_zero fun ξ hξ ↦ by
      refine (((hU ξ hξ).mul (hV' ξ hξ)).sub ((hU' ξ hξ).mul (hV ξ hξ))).congr_deriv ?_
      simp only [Algebra.smul_def]; ring
  have hWn_d : ∀ ξ ≥ ξ₁, HasDerivAt Wn (deriv Wn ξ) ξ :=
    fun ξ _ ↦ (contDiff_two_hasDerivAt hWn_c2 ξ).1
  have hWn'_d : ∀ ξ ≥ ξ₁, HasDerivAt (deriv Wn) ((κ ^ 2) • Wn ξ + η ξ * Wn ξ) ξ := fun ξ hξ ↦ by
    have hd := (contDiff_two_hasDerivAt hWn_c2 ξ).2
    rwa [show deriv (deriv Wn) ξ = (κ ^ 2) • Wn ξ + η ξ * Wn ξ by
      rw [← hWn_ode ξ hξ, add_comm, sub_add_cancel]] at hd
  have hWp_d : ∀ ξ ≥ ξ₁, HasDerivAt Wp (deriv Wp ξ) ξ :=
    fun ξ _ ↦ (contDiff_two_hasDerivAt hWp_c2 ξ).1
  have hWp'_d : ∀ ξ ≥ ξ₁, HasDerivAt (deriv Wp) ((κ ^ 2) • Wp ξ + η ξ * Wp ξ) ξ := fun ξ hξ ↦ by
    have hd := (contDiff_two_hasDerivAt hWp_c2 ξ).2
    rwa [show deriv (deriv Wp) ξ = (κ ^ 2) • Wp ξ + η ξ * Wp ξ by
      rw [← hWp_ode ξ hξ, add_comm, sub_add_cancel]] at hd
  have hWron : ∀ ξ ≥ ξ₁, Wn ξ * deriv Wp ξ - deriv Wn ξ * Wp ξ = 2 * (κ : 𝕜) := by
    have hconst := hwr_zero Wn (deriv Wn) Wp (deriv Wp) hWn_d hWn'_d hWp_d hWp'_d
    have hlim : Tendsto (fun ξ ↦ Wn ξ * deriv Wp ξ - deriv Wn ξ * Wp ξ) atTop
        (𝓝 (2 * (κ : 𝕜))) := by
      have hrew : (fun ξ ↦ Wn ξ * deriv Wp ξ - deriv Wn ξ * Wp ξ) =
          fun ξ ↦ (Real.exp (κ * ξ) • Wn ξ) * (Real.exp (-κ * ξ) • deriv Wp ξ) -
            (Real.exp (κ * ξ) • deriv Wn ξ) * (Real.exp (-κ * ξ) • Wp ξ) := by
        funext ξ; have h1 : Real.exp (κ * ξ) * Real.exp (-κ * ξ) = 1 := by rw [← Real.exp_add]; simp
        simp only [Algebra.smul_def]
        calc Wn ξ * deriv Wp ξ - deriv Wn ξ * Wp ξ
            = algebraMap ℝ 𝕜 (Real.exp (κ * ξ) * Real.exp (-κ * ξ)) * (Wn ξ * deriv Wp ξ) -
                algebraMap ℝ 𝕜 (Real.exp (κ * ξ) * Real.exp (-κ * ξ)) * (deriv Wn ξ * Wp ξ) := by
              rw [h1, map_one, one_mul, one_mul]
          _ = _ := by rw [map_mul]; ring
      rw [hrew, show (2 * (κ : 𝕜)) = (1 : 𝕜) * (κ : 𝕜) - (-(κ : 𝕜)) * 1 by ring]
      exact (hWn_lim.mul hWp'_lim).sub (hWn'_lim.mul hWp_lim)
    have hc_lim := (tendsto_const_nhds (x := Wn ξ₁ * deriv Wp ξ₁ - deriv Wn ξ₁ * Wp ξ₁)).congr'
      (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ; exact (hconst ξ hξ).symm)
    intro ξ hξ; rw [hconst ξ hξ, tendsto_nhds_unique hc_lim hlim]
  refine ⟨Wn, Wp, hWn_c2, hWp_c2, hWn_ode, hWp_ode, hWn_lim, hWn'_lim, hWp_lim, hWp'_lim,
    hWron, fun W W' hW hW' ↦ ?_⟩
  have h2κ_ne : (2 * (κ : 𝕜)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hκ.ne')
  let b₁ : 𝕜 := (2 * (κ : 𝕜))⁻¹ * (W ξ₁ * deriv Wp ξ₁ - W' ξ₁ * Wp ξ₁)
  let b₂ : 𝕜 := (2 * (κ : 𝕜))⁻¹ * (Wn ξ₁ * W' ξ₁ - deriv Wn ξ₁ * W ξ₁)
  have hb₁_eq : ∀ ξ ≥ ξ₁, (2 * (κ : 𝕜))⁻¹ * (W ξ * deriv Wp ξ - W' ξ * Wp ξ) = b₁ :=
    fun ξ hξ ↦ by dsimp only [b₁]; rw [hwr_zero W W' Wp (deriv Wp) hW hW' hWp_d hWp'_d ξ hξ]
  have hb₂_eq : ∀ ξ ≥ ξ₁, (2 * (κ : 𝕜))⁻¹ * (Wn ξ * W' ξ - deriv Wn ξ * W ξ) = b₂ :=
    fun ξ hξ ↦ by dsimp only [b₂]; rw [hwr_zero Wn (deriv Wn) W W' hWn_d hWn'_d hW hW' ξ hξ]
  refine ⟨(b₁, b₂), fun ξ hξ ↦ ?_, fun c hc ↦ ?_⟩
  · have hw := hWron ξ hξ; refine ⟨?_, ?_⟩ <;> rw [← hb₁_eq ξ hξ, ← hb₂_eq ξ hξ]
    · calc W ξ = (2 * (κ : 𝕜))⁻¹ * ((Wn ξ * deriv Wp ξ - deriv Wn ξ * Wp ξ) * W ξ) := by
              rw [hw, inv_mul_cancel_left₀ h2κ_ne]
        _ = _ := by ring
    · calc W' ξ = (2 * (κ : 𝕜))⁻¹ * ((Wn ξ * deriv Wp ξ - deriv Wn ξ * Wp ξ) * W' ξ) := by
              rw [hw, inv_mul_cancel_left₀ h2κ_ne]
        _ = _ := by ring
  · obtain ⟨hW_ξ₁, hW'_ξ₁⟩ := hc ξ₁ le_rfl; have hw₁ := hWron ξ₁ le_rfl
    ext <;> dsimp only [b₁, b₂] <;> rw [hW_ξ₁, hW'_ξ₁]
    · calc c.1 = (2 * (κ : 𝕜))⁻¹ * ((Wn ξ₁ * deriv Wp ξ₁ - deriv Wn ξ₁ * Wp ξ₁) * c.1) := by
              rw [hw₁, inv_mul_cancel_left₀ h2κ_ne]
        _ = _ := by ring
    · calc c.2 = (2 * (κ : 𝕜))⁻¹ * ((Wn ξ₁ * deriv Wp ξ₁ - deriv Wn ξ₁ * Wp ξ₁) * c.2) := by
              rw [hw₁, inv_mul_cancel_left₀ h2κ_ne]
        _ = _ := by ring

/-- **Sub-exponential recessive selection** for `W'' - κ² W = η W` on `[ξ₁, ∞)`. -/
theorem exists_lgExp_recessive_multiple_of_subexp {κ ξ₀ ξ₁ : ℝ} (hκ : 0 < κ) (hξ₁ : ξ₀ ≤ ξ₁)
    {W W' η : ℝ → 𝕜} (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4)
    (hW : ∀ ξ ≥ ξ₁, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₁, HasDerivAt W' ((κ ^ 2) • W ξ + η ξ * W ξ) ξ)
    (hsub : Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • W ξ) atTop (𝓝 0)) :
    ∃ b₁ : 𝕜,
      Tendsto (fun ξ ↦ Real.exp (κ * ξ) • W ξ) atTop (𝓝 b₁) ∧
      Tendsto (fun ξ ↦ Real.exp (κ * ξ) • W' ξ) atTop (𝓝 (-(κ • b₁))) ∧
      (b₁ = 0 → ∀ ξ ≥ ξ₁, W ξ = 0 ∧ W' ξ = 0) := by
  obtain ⟨Wn, Wp, _, _, _, _, hWn_lim, hWn'_lim, hWp_lim, _, _, hbasis⟩ :=
    exists_lgExp_fundamental_basis hκ hξ₁ hη_cont hη_int hsmall
  obtain ⟨⟨b₁, b₂⟩, hb, _⟩ := hbasis W W' hW hW'
  have hWn_sub : Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • Wn ξ) atTop (𝓝 0) := by
    have hrew : (fun ξ ↦ Real.exp (-κ * ξ) • Wn ξ) =
        fun ξ ↦ Real.exp (-2 * κ * ξ) • (Real.exp (κ * ξ) • Wn ξ) := by
      funext ξ; rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [hrew]; simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * κ < 0))).smul hWn_lim
  have hb₂_lim : Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • W ξ) atTop (𝓝 b₂) := by
    have hcomb := ((tendsto_const_nhds (x := b₁)).mul hWn_sub).add
      ((tendsto_const_nhds (x := b₂)).mul hWp_lim)
    rw [mul_zero, mul_one, zero_add] at hcomb
    exact hcomb.congr' (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ
                           rw [(hb ξ hξ).1, smul_add, mul_smul_comm, mul_smul_comm])
  have hb₂0 : b₂ = 0 := tendsto_nhds_unique hb₂_lim hsub
  refine ⟨b₁, ?_, ?_, fun hb₁0 ξ hξ ↦ ?_⟩
  · have h1 := (tendsto_const_nhds (x := b₁)).mul hWn_lim; rw [mul_one] at h1
    exact h1.congr' (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ
                        rw [(hb ξ hξ).1, hb₂0, zero_mul, add_zero, mul_smul_comm])
  · have h1 := (tendsto_const_nhds (x := b₁)).mul hWn'_lim
    rw [show b₁ * -(κ : 𝕜) = -(κ • b₁) by rw [Algebra.smul_def]; ring] at h1
    exact h1.congr' (by filter_upwards [eventually_ge_atTop ξ₁] with ξ hξ
                        rw [(hb ξ hξ).2, hb₂0, zero_mul, add_zero, mul_smul_comm])
  · obtain ⟨h1, h2⟩ := hb ξ hξ; rw [hb₁0, hb₂0] at h1 h2; simp [h1, h2]

/-- **Fast-decay vanishing theorem**: if `e^{κ ξ} W(ξ) → 0` as `ξ → +∞`, then `W = 0` and
`W' = 0` on all of `[ξ₀, ∞)`. -/
theorem eq_zero_of_lgExp_fast_decay {κ ξ₀ : ℝ} (hκ : 0 < κ) {W W' η : ℝ → 𝕜}
    (hη_cont : ContinuousOn η (Ici ξ₀)) (hη_int : IntegrableOn η (Ici ξ₀))
    (hW : ∀ ξ ≥ ξ₀, HasDerivAt W (W' ξ) ξ)
    (hW' : ∀ ξ ≥ ξ₀, HasDerivAt W' ((κ ^ 2) • W ξ + η ξ * W ξ) ξ)
    (hfast : Tendsto (fun ξ ↦ Real.exp (κ * ξ) • W ξ) atTop (𝓝 0)) :
    ∀ ξ ≥ ξ₀, W ξ = 0 ∧ W' ξ = 0 := by
  obtain ⟨ξ₁, hξ₁_ge, htail⟩ :=
    exists_tail_norm_integral_le hη_int (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hκ)
  have hsmall : κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ 1 / 4 := by
    calc κ⁻¹ * ∫ s in Ioi ξ₁, ‖η s‖ ≤ κ⁻¹ * (1 / 4 * κ) := by gcongr
      _ = 1 / 4 := by field_simp [hκ.ne']
  have hsub : Tendsto (fun ξ ↦ Real.exp (-κ * ξ) • W ξ) atTop (𝓝 0) := by
    have hrew : (fun ξ ↦ Real.exp (-κ * ξ) • W ξ) =
        fun ξ ↦ Real.exp (-2 * κ * ξ) • (Real.exp (κ * ξ) • W ξ) := by
      funext ξ; rw [smul_smul, ← Real.exp_add]; congr 2; ring
    rw [hrew]; simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * κ < 0))).smul hfast
  obtain ⟨b₁, hb₁_lim, _, hzero_tail⟩ := exists_lgExp_recessive_multiple_of_subexp hκ hξ₁_ge
    hη_cont hη_int hsmall (fun ξ hξ ↦ hW ξ (hξ₁_ge.trans hξ))
    (fun ξ hξ ↦ hW' ξ (hξ₁_ge.trans hξ)) hsub
  have htail0 := hzero_tail (tendsto_nhds_unique hb₁_lim hfast)
  let E₀ : ℝ → ℝ := fun ξ ↦ ‖W ξ‖ ^ 2 + κ⁻¹ ^ 2 * ‖W' ξ‖ ^ 2
  let dE : ℝ → ℝ := fun ξ ↦
    2 * (RCLike.re (W ξ) * RCLike.re (W' ξ) + RCLike.im (W ξ) * RCLike.im (W' ξ)) +
      κ⁻¹ ^ 2 * (2 * (RCLike.re (W' ξ) * RCLike.re ((κ ^ 2) • W ξ + η ξ * W ξ) +
        RCLike.im (W' ξ) * RCLike.im ((κ ^ 2) • W ξ + η ξ * W ξ)))
  let φ : ℝ → ℝ := fun ξ ↦ 2 * κ + κ⁻¹ * ‖η ξ‖
  have hE_deriv : ∀ ξ ≥ ξ₀, HasDerivAt E₀ (dE ξ) ξ := fun ξ hξ ↦
    (hasDerivAt_norm_sq_rclike (hW ξ hξ)).add
      ((hasDerivAt_norm_sq_rclike (hW' ξ hξ)).const_mul (κ⁻¹ ^ 2))
  have hdE_le : ∀ ε > 0, ∀ ξ ≥ ξ₀, |dE ξ| ≤ φ ξ * (E₀ ξ + ε) := fun ε hε ξ _ ↦ by
    have hre_im : RCLike.re (W' ξ) * RCLike.re ((κ ^ 2) • W ξ + η ξ * W ξ) +
        RCLike.im (W' ξ) * RCLike.im ((κ ^ 2) • W ξ + η ξ * W ξ) =
        κ ^ 2 * (RCLike.re (W ξ) * RCLike.re (W' ξ) + RCLike.im (W ξ) * RCLike.im (W' ξ)) +
          (RCLike.re (W' ξ) * RCLike.re (η ξ * W ξ) +
            RCLike.im (W' ξ) * RCLike.im (η ξ * W ξ)) := by
      simp only [map_add, RCLike.smul_re, RCLike.smul_im]; ring
    have hdE_eq : dE ξ =
        4 * (RCLike.re (W ξ) * RCLike.re (W' ξ) + RCLike.im (W ξ) * RCLike.im (W' ξ)) +
          2 * κ⁻¹ ^ 2 * (RCLike.re (W' ξ) * RCLike.re (η ξ * W ξ) +
            RCLike.im (W' ξ) * RCLike.im (η ξ * W ξ)) := by
      dsimp only [dE]; rw [hre_im]; field_simp [hκ.ne']; ring
    have hamgm : 2 * ‖W ξ‖ * (κ⁻¹ * ‖W' ξ‖) ≤ E₀ ξ := by
      dsimp only [E₀]; nlinarith [sq_nonneg (‖W ξ‖ - κ⁻¹ * ‖W' ξ‖)]
    have hb1 : |4 * (RCLike.re (W ξ) * RCLike.re (W' ξ) +
        RCLike.im (W ξ) * RCLike.im (W' ξ))| ≤ 2 * κ * E₀ ξ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      calc 4 * |RCLike.re (W ξ) * RCLike.re (W' ξ) + RCLike.im (W ξ) * RCLike.im (W' ξ)|
          ≤ 4 * (‖W ξ‖ * ‖W' ξ‖) := by gcongr; exact abs_re_im_inner_le_norm_mul _ _
        _ = 2 * κ * (2 * ‖W ξ‖ * (κ⁻¹ * ‖W' ξ‖)) := by field_simp [hκ.ne']; ring
        _ ≤ 2 * κ * E₀ ξ := by gcongr
    have hb2 : |2 * κ⁻¹ ^ 2 * (RCLike.re (W' ξ) * RCLike.re (η ξ * W ξ) +
        RCLike.im (W' ξ) * RCLike.im (η ξ * W ξ))| ≤ κ⁻¹ * ‖η ξ‖ * E₀ ξ := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * κ⁻¹ ^ 2)]
      calc 2 * κ⁻¹ ^ 2 * |RCLike.re (W' ξ) * RCLike.re (η ξ * W ξ) +
            RCLike.im (W' ξ) * RCLike.im (η ξ * W ξ)|
          ≤ 2 * κ⁻¹ ^ 2 * (‖W' ξ‖ * ‖η ξ * W ξ‖) := by
            gcongr; exact abs_re_im_inner_le_norm_mul _ _
        _ = κ⁻¹ * ‖η ξ‖ * (2 * ‖W ξ‖ * (κ⁻¹ * ‖W' ξ‖)) := by rw [norm_mul]; ring
        _ ≤ κ⁻¹ * ‖η ξ‖ * E₀ ξ := by gcongr
    rw [hdE_eq]; refine (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans ?_)
    rw [show 2 * κ * E₀ ξ + κ⁻¹ * ‖η ξ‖ * E₀ ξ = φ ξ * E₀ ξ by dsimp only [φ]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [φ]; positivity)
  have hE₁ : E₀ ξ₁ = 0 := by
    obtain ⟨h1, h2⟩ := htail0 ξ₁ le_rfl; dsimp only [E₀]; simp [h1, h2]
  have hback := backward_lyapunov_zero hξ₁_ge (fun ξ _ ↦ by dsimp only [E₀]; positivity)
    (continuousOn_const.add (continuousOn_const.mul hη_cont.norm)) hE_deriv hdE_le hE₁
  intro ξ hξ
  rcases le_or_gt ξ ξ₁ with hle | hgt
  · have h0 := hback ξ ⟨hξ, hle⟩; dsimp only [E₀] at h0
    have h1 : ‖W ξ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖W ξ‖, mul_nonneg (sq_nonneg κ⁻¹) (sq_nonneg ‖W' ξ‖)]
    have h2 : κ⁻¹ ^ 2 * ‖W' ξ‖ ^ 2 = 0 := by linarith
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (inv_ne_zero hκ.ne'))))⟩
  · exact htail0 ξ hgt.le

end ExponentialNormalForm

/-! ### 2. Variable-Coefficient Liouville Pullbacks and Power-Potential WKB -/

section LiouvillePullbackAndPowerWKB

private lemma deriv_deriv_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {u : ℝ → E} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x) : deriv (deriv (T ∘ u)) x = T (deriv (deriv u) x) := by
  have hu' : ContDiffAt ℝ 1 (deriv u) x := hu.derivWithin (by norm_num)
  have hev : deriv (T ∘ u) =ᶠ[𝓝 x] T ∘ deriv u := by
    filter_upwards [hu.eventually (by norm_num)] with t ht
    exact (T.hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [hev.deriv_eq]
  exact (T.hasFDerivAt.comp_hasDerivAt x (hu'.differentiableAt one_ne_zero).hasDerivAt).deriv

private lemma deriv_deriv_add_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t ↦ f t + g t)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have hf' : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin (by norm_num)
  have hg' : ContDiffAt ℝ 1 (deriv g) x := hg.derivWithin (by norm_num)
  have hev : deriv (fun t ↦ f t + g t) =ᶠ[𝓝 x] fun t ↦ deriv f t + deriv g t := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with t hft hgt
    exact ((hft.differentiableAt (by norm_num)).hasDerivAt.add
      (hgt.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [hev.deriv_eq]
  exact ((hf'.differentiableAt one_ne_zero).hasDerivAt.add
    (hg'.differentiableAt one_ne_zero).hasDerivAt).deriv

/-- `𝕜`-valued normalized Liouville rescaling `W(ξ) = (√(z'(ξ)))⁻¹ • w(z(ξ))`. -/
@[expose] noncomputable def lgTransform {𝕜 : Type*} [SMul ℝ 𝕜] (z : ℝ → ℝ) (w : ℝ → 𝕜)
    (ξ : ℝ) : 𝕜 :=
  (Real.sqrt (deriv z ξ))⁻¹ • w (z ξ)

/-- Unapplied defining formula for `ODE.lgTransform`. -/
theorem lgTransform_def {𝕜 : Type*} [SMul ℝ 𝕜] (z : ℝ → ℝ) (w : ℝ → 𝕜) :
    lgTransform z w = fun ξ ↦ (Real.sqrt (deriv z ξ))⁻¹ • w (z ξ) := rfl

@[simp, grind =]
theorem lgTransform_apply {𝕜 : Type*} [SMul ℝ 𝕜] (z : ℝ → ℝ) (w : ℝ → 𝕜) (ξ : ℝ) :
    lgTransform z w ξ = (Real.sqrt (deriv z ξ))⁻¹ • w (z ξ) := rfl

/-- Over `ℝ`, `ODE.lgTransform` coincides with `TauCeti.liouvilleTransform`. -/
theorem lgTransform_real_eq_liouvilleTransform (z w : ℝ → ℝ) (ξ : ℝ) :
    lgTransform z w ξ = TauCeti.liouvilleTransform z w ξ := by
  rw [lgTransform_apply, TauCeti.liouvilleTransform_apply, smul_eq_mul, div_eq_inv_mul]

/-- Perturbation potential `ψ_{z, g}(ξ) = (z'(ξ))² • g(z(ξ)) + 3(z'')²/(4(z')²) - z'''/(2z')`. -/
@[expose] noncomputable def lgPotential {𝕜 : Type*} [RCLike 𝕜] (z : ℝ → ℝ) (g : ℝ → 𝕜)
    (ξ : ℝ) : 𝕜 :=
  (deriv z ξ) ^ 2 • g (z ξ) + algebraMap ℝ 𝕜
    (3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
      deriv (deriv (deriv z)) ξ / (2 * deriv z ξ))

/-- Unapplied defining formula for `ODE.lgPotential`. -/
theorem lgPotential_def {𝕜 : Type*} [RCLike 𝕜] (z : ℝ → ℝ) (g : ℝ → 𝕜) :
    lgPotential z g = fun ξ ↦ (deriv z ξ) ^ 2 • g (z ξ) + algebraMap ℝ 𝕜
      (3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
        deriv (deriv (deriv z)) ξ / (2 * deriv z ξ)) := rfl

@[simp, grind =]
theorem lgPotential_apply {𝕜 : Type*} [RCLike 𝕜] (z : ℝ → ℝ) (g : ℝ → 𝕜) (ξ : ℝ) :
    lgPotential z g ξ = (deriv z ξ) ^ 2 • g (z ξ) + algebraMap ℝ 𝕜
      (3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
        deriv (deriv (deriv z)) ξ / (2 * deriv z ξ)) := rfl

/-- Smoothness of `ODE.lgTransform` over `[RCLike 𝕜]`. -/
theorem contDiffAt_lgTransform {𝕜 : Type*} [RCLike 𝕜] (z : ℝ → ℝ) (w : ℝ → 𝕜) {n : ℕ∞ω} {ξ : ℝ}
    (hz : ContDiffAt ℝ (n + 1) z ξ) (hw : ContDiffAt ℝ n w (z ξ)) (hpos : 0 < deriv z ξ) :
    ContDiffAt ℝ n (lgTransform z w) ξ := by
  have hz' : ContDiffAt ℝ n (deriv z) ξ := hz.derivWithin le_rfl
  exact ((hz'.sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne').smul
    (hw.comp ξ (hz.of_le le_self_add))

/-- **Normalized Liouville differential identity** over `[RCLike 𝕜]`. -/
theorem deriv_deriv_lgTransform_of_normalized {𝕜 : Type*} [RCLike 𝕜] (z f : ℝ → ℝ)
    (w g : ℝ → 𝕜) (s : ℝ) {ξ : ℝ} (hz : ContDiffAt ℝ 3 z ξ) (hw : ContDiffAt ℝ 2 w (z ξ))
    (hpos : 0 < deriv z ξ) (hnorm : (deriv z ξ) ^ 2 * f (z ξ) = 1)
    (heq : deriv (deriv w) (z ξ) = (s * f (z ξ)) • w (z ξ) + g (z ξ) * w (z ξ)) :
    deriv (deriv (lgTransform z w)) ξ =
      s • lgTransform z w ξ + lgPotential z g ξ * lgTransform z w ξ := by
  let L₁ : ℝ →L[ℝ] 𝕜 := (1 : ℝ →L[ℝ] ℝ).smulRight (1 : 𝕜)
  let L₂ : ℝ →L[ℝ] 𝕜 := (1 : ℝ →L[ℝ] ℝ).smulRight RCLike.I
  let u₁ : ℝ → ℝ := TauCeti.liouvilleTransform z (RCLike.reCLM ∘ w)
  let u₂ : ℝ → ℝ := TauCeti.liouvilleTransform z (RCLike.imCLM ∘ w)
  have hre_im : ∀ v : 𝕜, L₁ (RCLike.reCLM v) + L₂ (RCLike.imCLM v) = v := fun v ↦ by
    simp [L₁, L₂, Algebra.smul_def, RCLike.algebraMap_eq_ofReal, RCLike.re_add_im]
  have hlg_eq : lgTransform z w = fun t ↦ (L₁ ∘ u₁) t + (L₂ ∘ u₂) t := by
    funext t; dsimp only [lgTransform, u₁, u₂, Function.comp_apply]
    rw [TauCeti.liouvilleTransform_apply, TauCeti.liouvilleTransform_apply, div_eq_inv_mul,
      div_eq_inv_mul, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul, ← smul_add]
    exact congrArg ((Real.sqrt (deriv z t))⁻¹ • ·) (hre_im (w (z t))).symm
  have hw₁ : ContDiffAt ℝ 2 (RCLike.reCLM ∘ w) (z ξ) :=
    RCLike.reCLM.contDiff.contDiffAt.comp (z ξ) hw
  have hw₂ : ContDiffAt ℝ 2 (RCLike.imCLM ∘ w) (z ξ) :=
    RCLike.imCLM.contDiff.contDiffAt.comp (z ξ) hw
  have hu₁ : ContDiffAt ℝ 2 u₁ ξ := TauCeti.contDiffAt_liouvilleTransform z _ hz hw₁ hpos
  have hu₂ : ContDiffAt ℝ 2 u₂ ξ := TauCeti.contDiffAt_liouvilleTransform z _ hz hw₂ hpos
  have hd_sum : deriv (deriv (lgTransform z w)) ξ =
      L₁ (deriv (deriv u₁) ξ) + L₂ (deriv (deriv u₂) ξ) := by
    rw [hlg_eq, deriv_deriv_add_of_contDiffAt (L₁.contDiff.contDiffAt.comp ξ hu₁)
      (L₂.contDiff.contDiffAt.comp ξ hu₂)]
    exact congrArg₂ (· + ·) (deriv_deriv_clm_comp L₁ hu₁) (deriv_deriv_clm_comp L₂ hu₂)
  rw [hd_sum, TauCeti.deriv_deriv_liouvilleTransform z _ hz hw₁ hpos,
    TauCeti.deriv_deriv_liouvilleTransform z _ hz hw₂ hpos,
    deriv_deriv_clm_comp RCLike.reCLM hw, deriv_deriv_clm_comp RCLike.imCLM hw]
  let S : ℝ := 3 * (deriv (deriv z) ξ) ^ 2 / (4 * (deriv z ξ) ^ 2) -
    deriv (deriv (deriv z)) ξ / (2 * deriv z ξ)
  have hlin : ∀ a b₁ b₂ : ℝ, L₁ (a * b₁) + L₂ (a * b₂) = a • (L₁ b₁ + L₂ b₂) := fun a b₁ b₂ ↦ by
    rw [← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul, ← smul_add]
  have hcomb : L₁ ((deriv z ξ) ^ 2 * RCLike.reCLM (deriv (deriv w) (z ξ)) / Real.sqrt (deriv z ξ) +
        S * u₁ ξ) +
      L₂ ((deriv z ξ) ^ 2 * RCLike.imCLM (deriv (deriv w) (z ξ)) / Real.sqrt (deriv z ξ) +
        S * u₂ ξ) =
      ((deriv z ξ) ^ 2 / Real.sqrt (deriv z ξ)) • deriv (deriv w) (z ξ) +
        S • lgTransform z w ξ := by
    rw [map_add, map_add, add_add_add_comm, mul_div_right_comm, mul_div_right_comm,
      hlin ((deriv z ξ) ^ 2 / Real.sqrt (deriv z ξ)), hre_im, hlin S]
    exact congrArg₂ (· + ·) rfl (congrArg (S • ·) (congrFun hlg_eq ξ).symm)
  change L₁ ((deriv z ξ) ^ 2 * RCLike.reCLM (deriv (deriv w) (z ξ)) / Real.sqrt (deriv z ξ) +
        S * u₁ ξ) +
      L₂ ((deriv z ξ) ^ 2 * RCLike.imCLM (deriv (deriv w) (z ξ)) / Real.sqrt (deriv z ξ) +
        S * u₂ ξ) = _
  rw [hcomb, heq, lgPotential_apply, lgTransform_apply]
  have h1 : ((deriv z ξ) ^ 2 / Real.sqrt (deriv z ξ)) * (s * f (z ξ)) =
      s * (Real.sqrt (deriv z ξ))⁻¹ := by
    calc ((deriv z ξ) ^ 2 / Real.sqrt (deriv z ξ)) * (s * f (z ξ))
        = s * ((deriv z ξ) ^ 2 * f (z ξ)) * (Real.sqrt (deriv z ξ))⁻¹ := by ring
      _ = s * (Real.sqrt (deriv z ξ))⁻¹ := by rw [hnorm, mul_one]
  rw [smul_add, smul_smul, h1, div_eq_mul_inv]
  simp only [Algebra.smul_def, map_mul, S]; ring

/-- Closed-form algebraic WKB phase `Ξ(x) = (2c / (α + 2)) x^{(α + 2)/2}` for `c > 0`, `α > -2`. -/
@[expose] noncomputable def lgPowerPhase (c α x : ℝ) : ℝ :=
  (2 * c / (α + 2)) * x ^ ((α + 2) / 2)

/-- Unapplied defining formula for `ODE.lgPowerPhase`. -/
theorem lgPowerPhase_def (c α : ℝ) :
    lgPowerPhase c α = fun x ↦ (2 * c / (α + 2)) * x ^ ((α + 2) / 2) := rfl

@[simp, grind =]
theorem lgPowerPhase_apply (c α x : ℝ) :
    lgPowerPhase c α x = (2 * c / (α + 2)) * x ^ ((α + 2) / 2) := rfl

/-- Closed-form inverse Liouville power coordinate `z(ξ) = (((α + 2) / (2c)) ξ)^{2 / (α + 2)}`. -/
@[expose] noncomputable def lgPowerCoord (c α ξ : ℝ) : ℝ :=
  ((α + 2) / (2 * c) * ξ) ^ (2 / (α + 2))

/-- Unapplied defining formula for `ODE.lgPowerCoord`. -/
theorem lgPowerCoord_def (c α : ℝ) :
    lgPowerCoord c α = fun ξ ↦ ((α + 2) / (2 * c) * ξ) ^ (2 / (α + 2)) := rfl

@[simp, grind =]
theorem lgPowerCoord_apply (c α ξ : ℝ) :
    lgPowerCoord c α ξ = ((α + 2) / (2 * c) * ξ) ^ (2 / (α + 2)) := rfl

/-- Positivity of `ODE.lgPowerPhase` on `(0, ∞)`. -/
theorem lgPowerPhase_pos {c α x : ℝ} (hc : 0 < c) (hα : -2 < α) (hx : 0 < x) :
    0 < lgPowerPhase c α x := by
  have : 0 < α + 2 := by linarith
  rw [lgPowerPhase_apply]; positivity

/-- Positivity of `ODE.lgPowerCoord` on `(0, ∞)`. -/
theorem lgPowerCoord_pos {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    0 < lgPowerCoord c α ξ := by
  have : 0 < α + 2 := by linarith
  rw [lgPowerCoord_apply]; positivity

/-- Left-inverse identity `z(Ξ(x)) = x` on `(0, ∞)`. -/
theorem lgPowerCoord_lgPowerPhase {c α x : ℝ} (hc : 0 < c) (hα : -2 < α) (hx : 0 < x) :
    lgPowerCoord c α (lgPowerPhase c α x) = x := by
  have : α + 2 ≠ 0 := by linarith
  rw [lgPowerCoord_apply, lgPowerPhase_apply,
    show (α + 2) / (2 * c) * (2 * c / (α + 2) * x ^ ((α + 2) / 2)) = x ^ ((α + 2) / 2) by
      field_simp [hc.ne'],
    ← Real.rpow_mul hx.le, show (α + 2) / 2 * (2 / (α + 2)) = 1 by field_simp, Real.rpow_one]

/-- Right-inverse identity `Ξ(z(ξ)) = ξ` on `(0, ∞)`. -/
theorem lgPowerPhase_lgPowerCoord {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    lgPowerPhase c α (lgPowerCoord c α ξ) = ξ := by
  have hα2 : 0 < α + 2 := by linarith
  rw [lgPowerPhase_apply, lgPowerCoord_apply, ← Real.rpow_mul (by positivity),
    show 2 / (α + 2) * ((α + 2) / 2) = 1 by field_simp [hα2.ne'], Real.rpow_one]
  field_simp [hc.ne', hα2.ne']

/-- Divergence `Ξ(x) → +∞` as `x → +∞`. -/
theorem tendsto_lgPowerPhase_atTop {c α : ℝ} (hc : 0 < c) (hα : -2 < α) :
    Tendsto (lgPowerPhase c α) atTop atTop := by
  have hα2 : 0 < α + 2 := by linarith
  exact (tendsto_rpow_atTop (div_pos hα2 two_pos)).const_mul_atTop (by positivity)

/-- Divergence `z(ξ) → +∞` as `ξ → +∞`. -/
theorem tendsto_lgPowerCoord_atTop {c α : ℝ} (hc : 0 < c) (hα : -2 < α) :
    Tendsto (lgPowerCoord c α) atTop atTop := by
  have hα2 : 0 < α + 2 := by linarith
  exact (tendsto_rpow_atTop (div_pos two_pos hα2)).comp
    (tendsto_id.const_mul_atTop (div_pos hα2 (by positivity)))

/-- Smoothness of `ODE.lgPowerCoord` of arbitrary order on `(0, ∞)`. -/
theorem contDiffAt_lgPowerCoord {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) (n : ℕ∞ω) :
    ContDiffAt ℝ n (lgPowerCoord c α) ξ := by
  have hα2 : 0 < α + 2 := by linarith
  exact (Real.contDiffAt_rpow_const_of_ne
    (mul_pos (div_pos hα2 (by positivity)) hξ).ne').comp ξ (contDiffAt_const.mul contDiffAt_id)

/-- Derivative `Ξ'(x) = c x^{α/2}` of `ODE.lgPowerPhase` on `(0, ∞)`. -/
theorem hasDerivAt_lgPowerPhase {c α x : ℝ} (hc : 0 < c) (hα : -2 < α) (hx : 0 < x) :
    HasDerivAt (lgPowerPhase c α) (c * x ^ (α / 2)) x := by
  have : α + 2 ≠ 0 := by linarith
  refine ((Real.hasDerivAt_rpow_const (p := (α + 2) / 2) (Or.inl hx.ne')).const_mul
    (2 * c / (α + 2))).congr_deriv ?_
  rw [show (α + 2) / 2 - 1 = α / 2 by ring]; field_simp [hc.ne']

private lemma lgPowerCoord_iterated_derivs {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    let A : ℝ := (α + 2) / (2 * c)
    let q : ℝ := 2 / (α + 2)
    let K : ℝ := A ^ q * q
    deriv (lgPowerCoord c α) ξ = K * ξ ^ (q - 1) ∧
    deriv (deriv (lgPowerCoord c α)) ξ = K * (q - 1) * ξ ^ (q - 2) ∧
    deriv (deriv (deriv (lgPowerCoord c α))) ξ = K * (q - 1) * (q - 2) * ξ ^ (q - 3) := by
  intro A q K
  have hα2 : 0 < α + 2 := by linarith
  have hA : 0 < A := by dsimp only [A]; positivity
  have hd : ∀ (C p t : ℝ), 0 < t →
      HasDerivAt (fun s ↦ C * s ^ p) (C * p * t ^ (p - 1)) t := fun C p t ht ↦
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul C).congr_deriv (by ring)
  have hev0 : ∀ t > 0, lgPowerCoord c α =ᶠ[𝓝 t] fun s ↦ A ^ q * s ^ q := fun t ht ↦ by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    dsimp only [lgPowerCoord, A, q]; exact Real.mul_rpow hA.le hs.out.le
  have hev1 : ∀ t > 0, deriv (lgPowerCoord c α) =ᶠ[𝓝 t] fun s ↦ K * s ^ (q - 1) := fun t ht ↦ by
    filter_upwards [Ioi_mem_nhds ht] with s hs; rw [(hev0 s hs).deriv_eq, (hd _ q s hs).deriv]
  have hev2 : deriv (deriv (lgPowerCoord c α)) =ᶠ[𝓝 ξ] fun s ↦ K * (q - 1) * s ^ (q - 2) := by
    filter_upwards [Ioi_mem_nhds hξ] with s hs
    rw [(hev1 s hs).deriv_eq, (hd K (q - 1) s hs).deriv, show q - 1 - 1 = q - 2 by ring]
  exact ⟨by rw [(hev0 ξ hξ).deriv_eq, (hd _ q ξ hξ).deriv],
    by rw [(hev1 ξ hξ).deriv_eq, (hd K (q - 1) ξ hξ).deriv, show q - 1 - 1 = q - 2 by ring],
    by rw [hev2.deriv_eq, (hd (K * (q - 1)) (q - 2) ξ hξ).deriv, show q - 2 - 1 = q - 3 by ring]⟩

/-- First derivative `z'(ξ) = c⁻¹ z(ξ)^{-α/2}` of `ODE.lgPowerCoord` on `(0, ∞)`. -/
theorem deriv_lgPowerCoord {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    deriv (lgPowerCoord c α) ξ = c⁻¹ * (lgPowerCoord c α ξ) ^ (-α / 2) := by
  have hα2 : 0 < α + 2 := by linarith
  let A : ℝ := (α + 2) / (2 * c)
  let q : ℝ := 2 / (α + 2)
  have hA : 0 < A := by dsimp only [A]; positivity
  rw [(lgPowerCoord_iterated_derivs hc hα hξ).1]
  have hAq : A * q = c⁻¹ := by dsimp only [A, q]; field_simp [hc.ne', hα2.ne']
  have hK : A ^ q * q = c⁻¹ * A ^ (q - 1) := by
    calc A ^ q * q = A ^ (q - 1 + 1) * q := by ring_nf
      _ = A ^ (q - 1) * A ^ (1 : ℝ) * q := by rw [Real.rpow_add hA]
      _ = (A * q) * A ^ (q - 1) := by rw [Real.rpow_one]; ring
      _ = c⁻¹ * A ^ (q - 1) := by rw [hAq]
  have hqm1 : q - 1 = q * (-α / 2) := by dsimp only [q]; field_simp [hα2.ne']; ring
  calc A ^ q * q * ξ ^ (q - 1)
      = c⁻¹ * (A ^ (q - 1) * ξ ^ (q - 1)) := by rw [hK]; ring
    _ = c⁻¹ * (A * ξ) ^ (q - 1) := by rw [Real.mul_rpow hA.le hξ.le]
    _ = c⁻¹ * ((A * ξ) ^ q) ^ (-α / 2) := by rw [hqm1, Real.rpow_mul (by positivity)]
    _ = c⁻¹ * (lgPowerCoord c α ξ) ^ (-α / 2) := rfl

/-- Strict positivity `z'(ξ) > 0` of `ODE.lgPowerCoord` on `(0, ∞)`. -/
theorem deriv_lgPowerCoord_pos {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    0 < deriv (lgPowerCoord c α) ξ := by
  rw [deriv_lgPowerCoord hc hα hξ]
  exact mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos (lgPowerCoord_pos hc hα hξ) _)

/-- Eikonal normalization `(z'(ξ))² (c² z(ξ)^α) = 1` on `(0, ∞)`. -/
theorem deriv_sq_mul_power_lgPowerCoord {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    (deriv (lgPowerCoord c α) ξ) ^ 2 * (c ^ 2 * (lgPowerCoord c α ξ) ^ α) = 1 := by
  have hz_pos := lgPowerCoord_pos hc hα hξ
  rw [deriv_lgPowerCoord hc hα hξ, mul_pow]
  have hsq : ((lgPowerCoord c α ξ) ^ (-α / 2)) ^ 2 = (lgPowerCoord c α ξ) ^ (-α) := by
    rw [← Real.rpow_natCast ((lgPowerCoord c α ξ) ^ (-α / 2)) 2, ← Real.rpow_mul hz_pos.le]
    congr 1; norm_num
  have hexp : (lgPowerCoord c α ξ) ^ (-α) * (lgPowerCoord c α ξ) ^ α = 1 := by
    rw [← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero]
  rw [hsq]; calc c⁻¹ ^ 2 * (lgPowerCoord c α ξ) ^ (-α) * (c ^ 2 * (lgPowerCoord c α ξ) ^ α)
      = (c⁻¹ ^ 2 * c ^ 2) * ((lgPowerCoord c α ξ) ^ (-α) * (lgPowerCoord c α ξ) ^ α) := by ring
    _ = 1 := by rw [hexp, mul_one]; field_simp [hc.ne']

/-- Explicit Schwarzian potential `-α(α + 4) / (4(α + 2)² ξ²)` of `ODE.lgPowerCoord` on `(0, ∞)`. -/
theorem schwarzian_lgPowerCoord {c α ξ : ℝ} (hc : 0 < c) (hα : -2 < α) (hξ : 0 < ξ) :
    3 * (deriv (deriv (lgPowerCoord c α)) ξ) ^ 2 / (4 * (deriv (lgPowerCoord c α) ξ) ^ 2) -
      deriv (deriv (deriv (lgPowerCoord c α))) ξ / (2 * deriv (lgPowerCoord c α) ξ) =
      -α * (α + 4) / (4 * (α + 2) ^ 2 * ξ ^ 2) := by
  have hα2 : 0 < α + 2 := by linarith
  obtain ⟨hd1, hd2, hd3⟩ := lgPowerCoord_iterated_derivs hc hα hξ
  let A : ℝ := (α + 2) / (2 * c)
  let q : ℝ := 2 / (α + 2)
  let K : ℝ := A ^ q * q
  have hK : K ≠ 0 := by
    have hA : 0 < A := by dsimp only [A]; positivity
    have hq : 0 < q := by dsimp only [q]; positivity
    exact (mul_pos (Real.rpow_pos_of_pos hA _) hq).ne'
  have hrp : ξ ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
  have hp2 : ξ ^ (q - 2) = ξ ^ (q - 1) / ξ := by
    rw [show q - 2 = (q - 1) - 1 by ring, Real.rpow_sub hξ, Real.rpow_one]
  have hp3 : ξ ^ (q - 3) = ξ ^ (q - 1) / ξ ^ 2 := by
    rw [show q - 3 = (q - 1) - 2 by ring, Real.rpow_sub hξ, Real.rpow_two]
  rw [hd1, hd2, hd3]; change 3 * (K * (q - 1) * ξ ^ (q - 2)) ^ 2 / (4 * (K * ξ ^ (q - 1)) ^ 2) -
    K * (q - 1) * (q - 2) * ξ ^ (q - 3) / (2 * (K * ξ ^ (q - 1))) = _
  rw [hp2, hp3]; dsimp only [q]; field_simp [hK, hrp, hξ.ne', hα2.ne']; ring

/-- Continuity and Lebesgue integrability of `lgPotential (lgPowerCoord c α) g` on `[Ξ(x₀), ∞)`. -/
theorem integrableOn_lgPotential_lgPowerCoord {𝕜 : Type*} [RCLike 𝕜] {c α x₀ : ℝ}
    (hc : 0 < c) (hα : -2 < α) (hx₀ : 0 < x₀) {g : ℝ → 𝕜}
    (hg_cont : ContinuousOn g (Ici x₀))
    (hg_int : IntegrableOn (fun x ↦ x ^ (-α / 2) * ‖g x‖) (Ici x₀)) :
    ContinuousOn (lgPotential (lgPowerCoord c α) g) (Ici (lgPowerPhase c α x₀)) ∧
      IntegrableOn (lgPotential (lgPowerCoord c α) g) (Ici (lgPowerPhase c α x₀)) := by
  let ξ₀ : ℝ := lgPowerPhase c α x₀
  have hξ₀ : 0 < ξ₀ := lgPowerPhase_pos hc hα hx₀
  let z := lgPowerCoord c α
  have hz_mono : ∀ ξ ≥ ξ₀, x₀ ≤ z ξ := fun ξ hξ ↦ by
    have hα2 : 0 < α + 2 := by linarith
    rw [← lgPowerCoord_lgPowerPhase hc hα hx₀]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left hξ (by positivity)) (by positivity)
  have h_eq_on : ∀ ξ ≥ ξ₀, lgPotential z g ξ =
      (deriv z ξ) ^ 2 • g (z ξ) +
        algebraMap ℝ 𝕜 (-α * (α + 4) / (4 * (α + 2) ^ 2) * ξ ^ (-2 : ℝ)) := fun ξ hξ ↦ by
    have hξ_pos : 0 < ξ := hξ₀.trans_le hξ
    rw [lgPotential_apply, schwarzian_lgPowerCoord hc hα hξ_pos]
    congr 2; rw [Real.rpow_neg hξ_pos.le, Real.rpow_two]; field_simp [hξ_pos.ne']
  have hz_cont : ContinuousOn z (Ici ξ₀) := fun ξ hξ ↦
    (contDiffAt_lgPowerCoord hc hα (hξ₀.trans_le hξ) 1).continuousAt.continuousWithinAt
  have hdz_cont : ContinuousOn (deriv z) (Ici ξ₀) := by
    refine ContinuousOn.congr (f := fun ξ ↦ c⁻¹ * (z ξ) ^ (-α / 2)) ?_
      fun ξ hξ ↦ deriv_lgPowerCoord hc hα (hξ₀.trans_le hξ)
    exact continuousOn_const.mul (hz_cont.rpow_const fun ξ hξ ↦
      Or.inl (lgPowerCoord_pos hc hα (hξ₀.trans_le hξ)).ne')
  have h1_cont : ContinuousOn (fun ξ ↦ (deriv z ξ) ^ 2 • g (z ξ)) (Ici ξ₀) :=
    (hdz_cont.pow 2).smul (hg_cont.comp hz_cont fun ξ hξ ↦ hz_mono ξ hξ)
  have h2_cont : ContinuousOn
      (fun ξ ↦ algebraMap ℝ 𝕜 (-α * (α + 4) / (4 * (α + 2) ^ 2) * ξ ^ (-2 : ℝ))) (Ici ξ₀) := by
    have hc_r : ContinuousOn (fun ξ : ℝ ↦ (-α * (α + 4) / (4 * (α + 2) ^ 2)) * ξ ^ (-2 : ℝ))
        (Ici ξ₀) :=
      continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun ξ hξ ↦ Or.inl (hξ₀.trans_le hξ).ne')
    exact ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).continuous.comp_continuousOn hc_r).congr fun ξ _ ↦ by
      simp only [Function.comp_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofRealCLM_apply]
  have hψ_cont : ContinuousOn (lgPotential z g) (Ici ξ₀) :=
    (h1_cont.add h2_cont).congr fun ξ hξ ↦ h_eq_on ξ hξ
  have h2_int : IntegrableOn
      (fun ξ ↦ algebraMap ℝ 𝕜 (-α * (α + 4) / (4 * (α + 2) ^ 2) * ξ ^ (-2 : ℝ))) (Ici ξ₀) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hr : IntegrableOn (fun ξ : ℝ ↦ (-α * (α + 4) / (4 * (α + 2) ^ 2)) * ξ ^ (-2 : ℝ))
        (Ioi ξ₀) := (integrableOn_Ioi_rpow_of_lt (by norm_num) hξ₀).const_mul _
    have hc_int : IntegrableOn ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) ∘
        fun ξ : ℝ ↦ (-α * (α + 4) / (4 * (α + 2) ^ 2)) * ξ ^ (-2 : ℝ)) (Ioi ξ₀) :=
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integrable_comp hr
    exact hc_int.congr_fun (fun ξ _ ↦ by
      simp only [Function.comp_apply, RCLike.algebraMap_eq_ofReal, RCLike.ofRealCLM_apply])
      measurableSet_Ioi
  have h1_int : IntegrableOn (fun ξ ↦ (deriv z ξ) ^ 2 • g (z ξ)) (Ici ξ₀) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    let ke : ℝ → ℝ := fun x ↦ (max x x₀) ^ (-α / 2) * ‖g (max x x₀)‖
    have hke_cont : Continuous ke :=
      ((continuous_id.max continuous_const).rpow_const
        fun x ↦ Or.inl (hx₀.trans_le (le_max_right x x₀)).ne').mul
        (hg_cont.norm.comp_continuous (continuous_id.max continuous_const)
          fun x ↦ le_max_right x x₀)
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (c⁻¹ * ∫ x in Ici x₀, x ^ (-α / 2) * ‖g x‖) ξ₀
      (fun R ↦ ((h1_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self)
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop ξ₀] with R hR
    dsimp only [id_eq]
    have hrew : (∫ ξ in ξ₀..R, ‖(deriv z ξ) ^ 2 • g (z ξ)‖) =
        c⁻¹ * ∫ ξ in ξ₀..R, (ke ∘ z) ξ * deriv z ξ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hR] at hξ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq,
        deriv_lgPowerCoord hc hα (hξ₀.trans_le hξ.1)]
      dsimp only [ke, Function.comp_apply, z]; rw [max_eq_left (hz_mono ξ hξ.1)]; ring
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (f := z) (f' := deriv z) (g := ke) (a := ξ₀) (b := R)
      (fun ξ hξ ↦ by
        rw [uIcc_of_le hR] at hξ
        exact ((contDiffAt_lgPowerCoord hc hα (hξ₀.trans_le hξ.1) 1).differentiableAt
          one_ne_zero).hasDerivAt)
      (by rw [uIcc_of_le hR]; exact hdz_cont.mono Icc_subset_Ici_self) hke_cont
    rw [hrew, hsub, show z ξ₀ = x₀ from lgPowerCoord_lgPowerPhase hc hα hx₀,
      intervalIntegral.integral_of_le (hz_mono R hR)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hc).le
    have hke_eq : ∫ x in Ioc x₀ (z R), ke x =
        ∫ x in Ioc x₀ (z R), x ^ (-α / 2) * ‖g x‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        dsimp only [ke]; rw [max_eq_left hx.1.le]
    rw [hke_eq]
    exact setIntegral_mono_set hg_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
          exact mul_nonneg (Real.rpow_nonneg (hx₀.le.trans hx) _) (norm_nonneg _))
      (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self).eventuallySubset
  exact ⟨hψ_cont, (h1_int.add h2_int).congr_fun (fun ξ hξ ↦ (h_eq_on ξ hξ).symm) measurableSet_Ici⟩

end LiouvillePullbackAndPowerWKB
end ODE
