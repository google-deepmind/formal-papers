module

public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Dynamics.Melnikov.SaddleDecay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Perturbation Energy Coupling, Forward Energy Balance, and Tail Integral Differentiation

This module establishes the improper-integral splitting tools, `C²` regularity and quadratic
double-difference estimates for the Hamiltonian perturbation coupling `dH(x)(g(t, x))`, the exact
anchor-subtracted forward energy balance identity along `[0, T]` and `[T, ∞)`, and the integration-
by-parts derivative estimate for the semi-infinite tail energy integral with zero `|log ε|` loss.

## Main declarations

* `Dynamics.melnikovCoupling`, `Dynamics.melnikovCouplingDeriv`: the perturbation energy coupling
  `dH(x)(g(t, x))` and its joint Fréchet derivative on `ℝ × (ℝ × ℝ)`.
* `Dynamics.melnikovCoupling_double_diff_le`: quadratic `O((‖y - p₀‖ + ‖w - w₀‖) * ‖w‖)` double-
  difference estimate eliminating `T`-growth on the tail `[T, ∞)`.
* `Dynamics.integrable_and_hasDerivAt_halfMelnikov_Ici`: convergence and `t₀`-differentiability of
  the unperturbed forward half-Melnikov integral on `Ici 0`.
* `Dynamics.forward_energy_balance`: exact anchor-subtracted Hamiltonian energy balance identity.
* `Dynamics.tail_integral_deriv_est`: sharp `O(ε)` derivative bound for the tail energy integral via
  Leibniz differentiation and integration by parts.

## References

* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Dynamics

/-! ### 1. Improper Integral, Translation, Negation, and FTC Helpers -/

section IntegralAndFTCHelpers

private lemma integral_Icc_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T) {f f' : ℝ → ℝ}
    (hf'_cont : ContinuousOn f' (Icc 0 T))
    (hderiv : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s) :
    (∫ s in (0 : ℝ)..T, f' s) = f T - f 0 := by
  have hcont : ContinuousOn f (Icc 0 T) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  have hint : IntervalIntegrable f' volume 0 T := hf'_cont.intervalIntegrable_of_Icc hT
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont (fun s hs ↦ ?_) hint
  exact (hderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Exponentially bounded continuous functions on `[0, ∞)` are integrable with integral bounded by
`B / α`. -/
theorem integrableOn_Ici_of_abs_le_exp {α B : ℝ} (hα : 0 < α) (_hB : 0 ≤ B)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hbd : ∀ σ : ℝ, 0 ≤ σ → |f σ| ≤ B * Real.exp (-α * σ)) :
    IntegrableOn f (Ici 0) ∧ |∫ σ in Ici (0 : ℝ), f σ| ≤ B / α := by
  have hdom_ioi : IntegrableOn (fun σ : ℝ ↦ B * Real.exp (-α * σ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hα) 0).const_mul B
  have hdom : IntegrableOn (fun σ : ℝ ↦ B * Real.exp (-α * σ)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 hdom_ioi
  have hint : IntegrableOn f (Ici 0) := by
    refine hdom.mono' (hf_cont.aestronglyMeasurable measurableSet_Ici)
      ((ae_restrict_mem measurableSet_Ici).mono fun σ hσ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hbd σ hσ
  refine ⟨hint, ?_⟩
  have hval : (∫ σ in Ici (0 : ℝ), B * Real.exp (-α * σ)) = B / α := by
    rw [integral_Ici_eq_integral_Ioi]
    let F : ℝ → ℝ := fun σ ↦ -(B / α) * Real.exp (-α * σ)
    have hF_deriv : ∀ σ ∈ Ici (0 : ℝ), HasDerivAt F (B * Real.exp (-α * σ)) σ := by
      intro σ _
      have hd := (((hasDerivAt_id σ).const_mul (-α)).exp).const_mul (-(B / α))
      refine hd.congr_deriv ?_
      dsimp only [id]
      rw [mul_one]
      field_simp [hα.ne']
    have hF_tend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun σ : ℝ ↦ Real.exp (-α * σ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hα tendsto_id)
      simpa only [F, mul_zero] using h1.const_mul (-(B / α))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hdom_ioi hF_tend]
    simp [F]
  rw [← Real.norm_eq_abs]
  calc ‖∫ σ in Ici (0 : ℝ), f σ‖
      ≤ ∫ σ in Ici (0 : ℝ), B * Real.exp (-α * σ) := by
        refine norm_integral_le_of_norm_le hdom
          ((ae_restrict_mem measurableSet_Ici).mono fun σ hσ ↦ ?_)
        rw [Real.norm_eq_abs]
        exact hbd σ hσ
    _ = B / α := hval

private lemma tendsto_zero_of_abs_le_exp {α B : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hbd : ∀ σ : ℝ, 0 ≤ σ → |f σ| ≤ B * Real.exp (-α * σ)) :
    Tendsto f atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have hlim : Tendsto (fun σ : ℝ ↦ B * Real.exp (-α * σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ ↦ Real.exp (-α * σ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hα tendsto_id)
    simpa only [mul_zero] using h1.const_mul B
  refine squeeze_zero_norm' ((eventually_ge_atTop (0 : ℝ)).mono fun σ hσ ↦ ?_) hlim
  rw [norm_norm, Real.norm_eq_abs]
  exact hbd σ hσ

private lemma integral_Ici_of_hasDerivWithinAt_tendsto_zero {f f' : ℝ → ℝ}
    (hderiv : ∀ σ ∈ Ici (0 : ℝ), HasDerivWithinAt f (f' σ) (Ici 0) σ)
    (hf'int : IntegrableOn f' (Ici 0)) (htend : Tendsto f atTop (𝓝 0)) :
    (∫ σ in Ici (0 : ℝ), f' σ) = -f 0 := by
  rw [integral_Ici_eq_integral_Ioi]
  have hcont : ContinuousWithinAt f (Ici 0) 0 := (hderiv 0 self_mem_Ici).continuousWithinAt
  have hd_ioi : ∀ σ ∈ Ioi (0 : ℝ), HasDerivAt f (f' σ) σ :=
    fun σ hσ ↦ (hderiv σ hσ.out.le).hasDerivAt (Ici_mem_nhds hσ)
  have hint_ioi : IntegrableOn f' (Ioi 0) := (integrableOn_Ici_iff_integrableOn_Ioi).1 hf'int
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd_ioi hint_ioi htend, zero_sub]

/-- Splitting an improper integral on `[0, ∞)` at horizon `T ≥ 0` into `[0, T]` plus a shifted
`[0, ∞)` tail. -/
theorem setIntegral_Ici_split_at {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ici 0)) :
    IntegrableOn (fun σ ↦ f (T + σ)) (Ici 0) ∧
      (∫ s in Ici (0 : ℝ), f s) =
        (∫ s in (0 : ℝ)..T, f s) + ∫ σ in Ici (0 : ℝ), f (T + σ) := by
  have hfT : IntegrableOn f (Ici T) := hf.mono_set (Ici_subset_Ici.2 hT)
  have hA : MeasurableEmbedding fun σ : ℝ ↦ T + σ :=
    (Homeomorph.addLeft T).isClosedEmbedding.measurableEmbedding
  have hpre : (fun σ : ℝ ↦ T + σ) ⁻¹' Ici T = Ici 0 := by
    ext σ
    simp only [mem_preimage, mem_Ici]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have hint_shift : IntegrableOn (fun σ ↦ f (T + σ)) (Ici 0) := by
    have hmap := hfT
    rw [← map_add_left_eq_self (volume : Measure ℝ) T, hA.integrableOn_map_iff] at hmap
    simpa only [Function.comp_def, hpre] using hmap
  have heq_shift : (∫ σ in Ici (0 : ℝ), f (T + σ)) = ∫ s in Ici T, f s := by
    have hm := MeasurableEmbedding.setIntegral_map (μ := volume) hA f (Ici T)
    rw [map_add_left_eq_self (volume : Measure ℝ) T, hpre] at hm
    exact hm.symm
  refine ⟨hint_shift, ?_⟩
  rw [heq_shift]
  have hsub := intervalIntegral.integral_Ici_sub_Ici' hf hfT
  linarith

/-- Decomposition of a whole-line integral into reflected and forward improper integrals on
`[0, ∞)`. -/
theorem integrable_and_integral_split_zero {f : ℝ → ℝ}
    (h_neg : IntegrableOn (fun s ↦ f (-s)) (Ici 0)) (h_pos : IntegrableOn f (Ici 0)) :
    Integrable f ∧
      (∫ t : ℝ, f t) = (∫ s in Ici (0 : ℝ), f (-s)) + ∫ s in Ici (0 : ℝ), f s := by
  have h_ioi : IntegrableOn f (Ioi 0) := (integrableOn_Ici_iff_integrableOn_Ioi).1 h_pos
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic 0 = Ici 0 := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Ici, neg_nonpos]
  have h_iic : IntegrableOn f (Iic 0) := by
    have hm : MeasurableEmbedding fun x : ℝ ↦ -x :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff]
    simpa only [Function.comp_def, hpre] using h_neg
  have h_univ : IntegrableOn f univ := by
    rw [← Iic_union_Ioi]
    exact h_iic.union h_ioi
  refine ⟨integrableOn_univ.1 h_univ, ?_⟩
  have hsum := intervalIntegral.integral_Iic_add_Ioi h_iic h_ioi
  have hneg_eq : (∫ s in Ici (0 : ℝ), f (-s)) = ∫ t in Iic (0 : ℝ), f t := by
    rw [integral_Ici_eq_integral_Ioi, integral_comp_neg_Ioi, neg_zero]
  rw [hneg_eq, integral_Ici_eq_integral_Ioi, hsum]

end IntegralAndFTCHelpers

/-! ### 2. Perturbation Energy Coupling `F(t, x) = dH(x)(g(t, x))` and `C²` Bounds -/

section MelnikovCouplingBounds

/-- Perturbation energy coupling `(t, x) ↦ dH(x)(g(t, x))`. -/
noncomputable def melnikovCoupling (H : ℝ × ℝ → ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℝ :=
  fderiv ℝ H p.2 (Function.uncurry g p)

/-- Pointwise evaluation of `Dynamics.melnikovCoupling`. -/
@[simp]
theorem melnikovCoupling_apply (H : ℝ × ℝ → ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (t : ℝ) (x : ℝ × ℝ) :
    melnikovCoupling H g (t, x) = fderiv ℝ H x (g t x) := rfl

/-- Joint Fréchet derivative operator of `Dynamics.melnikovCoupling`. -/
noncomputable def melnikovCouplingDeriv (H : ℝ × ℝ → ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (p : ℝ × (ℝ × ℝ)) : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
  (fderiv ℝ H p.2).comp (fderiv ℝ (Function.uncurry g) p) +
    ((fderiv ℝ (fderiv ℝ H) p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).flip
      (Function.uncurry g p)

/-- Pointwise evaluation of `Dynamics.melnikovCouplingDeriv`. -/
@[simp]
theorem melnikovCouplingDeriv_apply (H : ℝ × ℝ → ℝ) (g : ℝ → (ℝ × ℝ) → ℝ × ℝ)
    (t : ℝ) (x : ℝ × ℝ) (dt : ℝ) (dx : ℝ × ℝ) :
    melnikovCouplingDeriv H g (t, x) (dt, dx) =
      fderiv ℝ H x (fderiv ℝ (Function.uncurry g) (t, x) (dt, dx)) +
        fderiv ℝ (fderiv ℝ H) x dx (g t x) := rfl

/-- Joint Fréchet differentiability of `Dynamics.melnikovCoupling` on `Set.univ ×ˢ V`. -/
theorem hasFDerivAt_melnikovCoupling {H : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hH : ContDiffOn ℝ 3 H V)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {p : ℝ × (ℝ × ℝ)} (hp : p.2 ∈ V) :
    HasFDerivAt (melnikovCoupling H g) (melnikovCouplingDeriv H g p) p := by
  have hdH_c2 : ContDiffOn ℝ 2 (fderiv ℝ H) V := hH.fderiv_of_isOpen hV_open (by norm_num)
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have hp_uv : p ∈ (Set.univ : Set ℝ) ×ˢ V := ⟨trivial, hp⟩
  have hc : HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ H q.2)
      ((fderiv ℝ (fderiv ℝ H) p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    (((hdH_c2.differentiableOn (by norm_num) p.2 hp).differentiableAt
      (hV_open.mem_nhds hp)).hasFDerivAt).comp p
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hu : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) p) p :=
    ((hg_smooth.differentiableOn (by norm_num) p hp_uv).differentiableAt
      (hUV_open.mem_nhds hp_uv)).hasFDerivAt
  exact hc.clm_apply hu

/-- Continuity of `Dynamics.melnikovCoupling` on `Set.univ ×ˢ V`. -/
theorem continuousOn_melnikovCoupling {H : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hH : ContDiffOn ℝ 3 H V)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V)) :
    ContinuousOn (melnikovCoupling H g) (Set.univ ×ˢ V) := by
  have hdH_c2 : ContDiffOn ℝ 2 (fderiv ℝ H) V := hH.fderiv_of_isOpen hV_open (by norm_num)
  have hc : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ H p.2) (Set.univ ×ˢ V) :=
    hdH_c2.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  exact hc.clm_apply hg_smooth.continuousOn

/-- Continuity of `Dynamics.melnikovCouplingDeriv` on `Set.univ ×ˢ V`. -/
theorem continuousOn_melnikovCouplingDeriv {H : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hH : ContDiffOn ℝ 3 H V)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V)) :
    ContinuousOn (melnikovCouplingDeriv H g) (Set.univ ×ˢ V) := by
  have hdH_c2 : ContDiffOn ℝ 2 (fderiv ℝ H) V := hH.fderiv_of_isOpen hV_open (by norm_num)
  have hd2H_c1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ H)) V :=
    hdH_c2.fderiv_of_isOpen hV_open (by norm_num)
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have hdg_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry g)) (Set.univ ×ˢ V) :=
    hg_smooth.fderiv_of_isOpen hUV_open (by norm_num)
  have hc1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ H p.2) (Set.univ ×ˢ V) :=
    hdH_c2.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  have hc2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (fderiv ℝ H) p.2) (Set.univ ×ˢ V) :=
    hd2H_c1.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  let compOp := ContinuousLinearMap.compSL (ℝ × (ℝ × ℝ)) (ℝ × ℝ) ℝ
    (RingHom.id ℝ) (RingHom.id ℝ)
  have hterm1 : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) ↦ (fderiv ℝ H p.2).comp (fderiv ℝ (Function.uncurry g) p))
      (Set.univ ×ˢ V) :=
    (compOp.continuous.comp_continuousOn hc1).clm_apply hdg_c1.continuousOn
  let preSnd := (ContinuousLinearMap.compSL (ℝ × (ℝ × ℝ)) (ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] ℝ)
    (RingHom.id ℝ) (RingHom.id ℝ)).flip (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let flipOp := ContinuousLinearMap.flipₗᵢ' (ℝ × (ℝ × ℝ)) (ℝ × ℝ) ℝ
    (RingHom.id ℝ) (RingHom.id ℝ)
  have hterm2 : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ) ↦
        ((fderiv ℝ (fderiv ℝ H) p.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).flip
          (Function.uncurry g p))
      (Set.univ ×ˢ V) :=
    (flipOp.continuous.comp_continuousOn (preSnd.continuous.comp_continuousOn hc2)).clm_apply
      hg_smooth.continuousOn
  exact hterm1.add hterm2

/-- Uniform pointwise value and derivative bounds for `Dynamics.melnikovCoupling` on `U`. -/
theorem melnikovCoupling_pointwise_bounds
    {H : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ} {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (t : ℝ) {x : ℝ × ℝ} (hx : x ∈ U) :
    |melnikovCoupling H g (t, x)| ≤ ‖fderiv ℝ H x‖ * M_g ∧
      |melnikovCoupling H g (t, x)| ≤ M_H * M_g ∧
      ‖melnikovCouplingDeriv H g (t, x)‖ ≤ 2 * M_H * M_g ∧
      |melnikovCouplingDeriv H g (t, x) (1, 0)| ≤ ‖fderiv ℝ H x‖ * M_g := by
  have hx_cl : x ∈ closure U := subset_closure hx
  have h0 : |melnikovCoupling H g (t, x)| ≤ ‖fderiv ℝ H x‖ * M_g := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ H x).le_opNorm (g t x)).trans
      (mul_le_mul_of_nonneg_left (hg_bd t x hx) (norm_nonneg _))
  have h1 : |melnikovCoupling H g (t, x)| ≤ M_H * M_g :=
    h0.trans (mul_le_mul_of_nonneg_right (hMH_d1 x hx_cl) hMg)
  have h2 : ‖melnikovCouplingDeriv H g (t, x)‖ ≤ 2 * M_H * M_g := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dp ↦ ?_
    rcases dp with ⟨dt, dx⟩
    rw [melnikovCouplingDeriv_apply]
    have hdx_le : ‖dx‖ ≤ ‖(dt, dx)‖ := le_max_right _ _
    have ht1 : ‖fderiv ℝ H x (fderiv ℝ (Function.uncurry g) (t, x) (dt, dx))‖ ≤
        M_H * M_g * ‖(dt, dx)‖ := by
      have ha : ‖fderiv ℝ (Function.uncurry g) (t, x) (dt, dx)‖ ≤ M_g * ‖(dt, dx)‖ :=
        ((fderiv ℝ (Function.uncurry g) (t, x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hg_d1 t x hx) (norm_nonneg _))
      calc ‖fderiv ℝ H x (fderiv ℝ (Function.uncurry g) (t, x) (dt, dx))‖
          ≤ ‖fderiv ℝ H x‖ * ‖fderiv ℝ (Function.uncurry g) (t, x) (dt, dx)‖ :=
            (fderiv ℝ H x).le_opNorm _
        _ ≤ M_H * (M_g * ‖(dt, dx)‖) :=
            mul_le_mul (hMH_d1 x hx_cl) ha (norm_nonneg _) hMH_pos.le
        _ = M_H * M_g * ‖(dt, dx)‖ := by ring
    have ht2 : ‖fderiv ℝ (fderiv ℝ H) x dx (g t x)‖ ≤ M_H * M_g * ‖(dt, dx)‖ := by
      have hb : ‖fderiv ℝ (fderiv ℝ H) x dx‖ ≤ M_H * ‖(dt, dx)‖ :=
        ((fderiv ℝ (fderiv ℝ H) x).le_opNorm dx).trans
          (mul_le_mul (hMH_d2 x hx_cl) hdx_le (norm_nonneg _) hMH_pos.le)
      calc ‖fderiv ℝ (fderiv ℝ H) x dx (g t x)‖
          ≤ ‖fderiv ℝ (fderiv ℝ H) x dx‖ * ‖g t x‖ := (fderiv ℝ (fderiv ℝ H) x dx).le_opNorm (g t x)
        _ ≤ (M_H * ‖(dt, dx)‖) * M_g :=
            mul_le_mul hb (hg_bd t x hx) (norm_nonneg _)
              (mul_nonneg hMH_pos.le (norm_nonneg _))
        _ = M_H * M_g * ‖(dt, dx)‖ := by ring
    exact ((norm_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring)
  have h3 : |melnikovCouplingDeriv H g (t, x) (1, 0)| ≤ ‖fderiv ℝ H x‖ * M_g := by
    rw [melnikovCouplingDeriv_apply, map_zero, zero_apply, add_zero,
      ← Real.norm_eq_abs]
    have h10 : ‖((1 : ℝ), (0 : ℝ × ℝ))‖ ≤ 1 := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_one, norm_zero]
      exact max_le le_rfl zero_le_one
    have ha : ‖fderiv ℝ (Function.uncurry g) (t, x) (1, 0)‖ ≤ M_g :=
      (((fderiv ℝ (Function.uncurry g) (t, x)).le_opNorm _).trans
        (mul_le_mul (hg_d1 t x hx) h10 (norm_nonneg _) hMg)).trans_eq (mul_one M_g)
    exact ((fderiv ℝ H x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  exact ⟨h0, h1, h2, h3⟩

/-- Local Lipschitz bounds for `Dynamics.melnikovCoupling` and its derivative on convex balls
in `U`. -/
theorem melnikovCoupling_lipschitz_bounds
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (_hH : ContDiffOn ℝ 3 H V)
    {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hMH_lip1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lip2 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {q : ℝ × ℝ} {r : ℝ} (hball : closedBall q r ⊆ U)
    {t₁ t₂ : ℝ} {x₁ x₂ : ℝ × ℝ} (hx₁ : x₁ ∈ closedBall q r) (hx₂ : x₂ ∈ closedBall q r) :
    |melnikovCoupling H g (t₁, x₁) - melnikovCoupling H g (t₂, x₂)| ≤
        2 * M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) ∧
      ‖melnikovCouplingDeriv H g (t₁, x₁) - melnikovCouplingDeriv H g (t₂, x₂)‖ ≤
        4 * M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) := by
  have hglip := uncurry_perturbation_lipschitz_bounds hV_open hUV hg_smooth hMg hg_d1 hg_d2
    hball (t₁ := t₁) (t₂ := t₂) hx₁ hx₂
  have hx₁_U : x₁ ∈ U := hball hx₁
  have hx₂_U : x₂ ∈ U := hball hx₂
  have hx₂_cl : x₂ ∈ closure U := subset_closure hx₂_U
  have hd_nn : 0 ≤ |t₁ - t₂| + ‖x₁ - x₂‖ := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have hx_le_d : ‖x₁ - x₂‖ ≤ |t₁ - t₂| + ‖x₁ - x₂‖ := le_add_of_nonneg_left (abs_nonneg _)
  constructor
  · have hid : melnikovCoupling H g (t₁, x₁) - melnikovCoupling H g (t₂, x₂) =
        (fderiv ℝ H x₁ - fderiv ℝ H x₂) (g t₁ x₁) +
          fderiv ℝ H x₂ (g t₁ x₁ - g t₂ x₂) := by
      dsimp only [melnikovCoupling, Function.uncurry]
      rw [sub_apply, map_sub]
      ring
    rw [hid, ← Real.norm_eq_abs]
    have ha : ‖(fderiv ℝ H x₁ - fderiv ℝ H x₂) (g t₁ x₁)‖ ≤
        M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) := by
      have h1 := ((fderiv ℝ H x₁ - fderiv ℝ H x₂).le_opNorm _).trans
        (mul_le_mul (hMH_lip1 q r hball x₁ hx₁ x₂ hx₂) (hg_bd t₁ x₁ hx₁_U)
          (norm_nonneg _) (mul_nonneg hMH_pos.le (norm_nonneg _)))
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_le_d hMH_pos.le) hMg).trans_eq (by ring))
    have hb : ‖fderiv ℝ H x₂ (g t₁ x₁ - g t₂ x₂)‖ ≤
        M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) :=
      (((fderiv ℝ H x₂).le_opNorm _).trans
        (mul_le_mul (hMH_d1 x₂ hx₂_cl) hglip.1 (norm_nonneg _) hMH_pos.le)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dp ↦ ?_
    rcases dp with ⟨dt, dx⟩
    have hdx_le : ‖dx‖ ≤ ‖(dt, dx)‖ := le_max_right _ _
    have hid : (melnikovCouplingDeriv H g (t₁, x₁) - melnikovCouplingDeriv H g (t₂, x₂))
        (dt, dx) =
        ((fderiv ℝ H x₁ - fderiv ℝ H x₂) (fderiv ℝ (Function.uncurry g) (t₁, x₁) (dt, dx)) +
          fderiv ℝ H x₂ ((fderiv ℝ (Function.uncurry g) (t₁, x₁) -
            fderiv ℝ (Function.uncurry g) (t₂, x₂)) (dt, dx))) +
        (((fderiv ℝ (fderiv ℝ H) x₁ - fderiv ℝ (fderiv ℝ H) x₂) dx) (g t₁ x₁) +
          (fderiv ℝ (fderiv ℝ H) x₂ dx) (g t₁ x₁ - g t₂ x₂)) := by
      rw [sub_apply, melnikovCouplingDeriv_apply, melnikovCouplingDeriv_apply]
      simp only [sub_apply, map_sub]
      ring
    rw [hid]
    have ht1 : ‖(fderiv ℝ H x₁ - fderiv ℝ H x₂)
        (fderiv ℝ (Function.uncurry g) (t₁, x₁) (dt, dx))‖ ≤
        M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) * ‖(dt, dx)‖ := by
      have hg1 : ‖fderiv ℝ (Function.uncurry g) (t₁, x₁) (dt, dx)‖ ≤ M_g * ‖(dt, dx)‖ :=
        ((fderiv ℝ (Function.uncurry g) (t₁, x₁)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hg_d1 t₁ x₁ hx₁_U) (norm_nonneg _))
      have h1 := ((fderiv ℝ H x₁ - fderiv ℝ H x₂).le_opNorm _).trans
        (mul_le_mul (hMH_lip1 q r hball x₁ hx₁ x₂ hx₂) hg1
          (norm_nonneg _) (mul_nonneg hMH_pos.le (norm_nonneg _)))
      exact h1.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_le_d hMH_pos.le)
        (mul_nonneg hMg (norm_nonneg _))).trans_eq (by ring))
    have ht2 : ‖fderiv ℝ H x₂ ((fderiv ℝ (Function.uncurry g) (t₁, x₁) -
        fderiv ℝ (Function.uncurry g) (t₂, x₂)) (dt, dx))‖ ≤
        M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) * ‖(dt, dx)‖ := by
      have hg2 : ‖(fderiv ℝ (Function.uncurry g) (t₁, x₁) -
          fderiv ℝ (Function.uncurry g) (t₂, x₂)) (dt, dx)‖ ≤
          M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) * ‖(dt, dx)‖ :=
        ((fderiv ℝ (Function.uncurry g) (t₁, x₁) -
          fderiv ℝ (Function.uncurry g) (t₂, x₂)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hglip.2 (norm_nonneg _))
      exact (((fderiv ℝ H x₂).le_opNorm _).trans
        (mul_le_mul (hMH_d1 x₂ hx₂_cl) hg2 (norm_nonneg _) hMH_pos.le)).trans_eq (by ring)
    have ht3 : ‖((fderiv ℝ (fderiv ℝ H) x₁ - fderiv ℝ (fderiv ℝ H) x₂) dx) (g t₁ x₁)‖ ≤
        M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) * ‖(dt, dx)‖ := by
      have hh1 : ‖(fderiv ℝ (fderiv ℝ H) x₁ - fderiv ℝ (fderiv ℝ H) x₂) dx‖ ≤
          M_H * (|t₁ - t₂| + ‖x₁ - x₂‖) * ‖(dt, dx)‖ := by
        have hlip := hMH_lip2 q r hball x₁ hx₁ x₂ hx₂
        exact ((fderiv ℝ (fderiv ℝ H) x₁ - fderiv ℝ (fderiv ℝ H) x₂).le_opNorm dx).trans
          (mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hx_le_d hMH_pos.le)) hdx_le
            (norm_nonneg _) (mul_nonneg hMH_pos.le hd_nn))
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hh1 (hg_bd t₁ x₁ hx₁_U) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hMH_pos.le hd_nn) (norm_nonneg _)))).trans_eq (by ring)
    have ht4 : ‖(fderiv ℝ (fderiv ℝ H) x₂ dx) (g t₁ x₁ - g t₂ x₂)‖ ≤
        M_H * M_g * (|t₁ - t₂| + ‖x₁ - x₂‖) * ‖(dt, dx)‖ := by
      have hh2 : ‖fderiv ℝ (fderiv ℝ H) x₂ dx‖ ≤ M_H * ‖(dt, dx)‖ :=
        ((fderiv ℝ (fderiv ℝ H) x₂).le_opNorm dx).trans
          (mul_le_mul (hMH_d2 x₂ hx₂_cl) hdx_le (norm_nonneg _) hMH_pos.le)
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hh2 hglip.1 (norm_nonneg _)
          (mul_nonneg hMH_pos.le (norm_nonneg _)))).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ht1 ht2))
      ((norm_add_le _ _).trans (add_le_add ht3 ht4)))).trans_eq (by ring)

/-- Bilinear mean-value double-difference bound for `Dynamics.melnikovCoupling` around `p₀`. -/
theorem melnikovCoupling_double_diff_le
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hfd_p₀ : fderiv ℝ H p₀ = 0)
    {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hMH_lip1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lip2 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    (t : ℝ) {γ w w₀ : ℝ × ℝ}
    (hγ : ‖γ - p₀‖ ≤ δ₀ / 2) (hw : ‖w‖ ≤ δ₀ / 4) (hw₀ : ‖w₀‖ ≤ δ₀ / 4) :
    |(melnikovCoupling H g (t, γ + w) - melnikovCoupling H g (t, γ)) -
        melnikovCoupling H g (t, p₀ + w₀)| ≤
      4 * M_H * M_g * ‖w‖ * ‖γ - p₀‖ + 2 * M_H * M_g * ‖w - w₀‖ := by
  have hy_in : ∀ y ∈ closedBall p₀ (δ₀ / 2), y ∈ closedBall p₀ δ₀ ∧ y + w ∈ closedBall p₀ δ₀ := by
    intro y hy
    have hy_n : ‖y - p₀‖ ≤ δ₀ / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    refine ⟨closedBall_subset_closedBall (by linarith) hy, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y + w - p₀‖ = ‖(y - p₀) + w‖ := by
          congr 1
          abel
      _ ≤ ‖y - p₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ δ₀ / 2 + δ₀ / 4 := add_le_add hy_n hw
      _ ≤ δ₀ := by linarith
  have hFp₀ : melnikovCoupling H g (t, p₀) = 0 := by
    dsimp only [melnikovCoupling]
    rw [hfd_p₀, zero_apply]
  have hmv := (convex_closedBall p₀ (δ₀ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y : ℝ × ℝ ↦ melnikovCoupling H g (t, y + w) - melnikovCoupling H g (t, y))
    (f' := fun y ↦ (melnikovCouplingDeriv H g (t, y + w) -
      melnikovCouplingDeriv H g (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
    (C := 4 * M_H * M_g * ‖w‖)
    (fun y hy ↦ by
      have h1 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (t, y + w)) (hUV (subset_closure (hp₀_mem (hy_in y hy).2)))).comp y
        ((hasFDerivAt_prodMk_right (𝕜 := ℝ) t (y + w)).comp y ((hasFDerivAt_id y).add_const w))
      have h2 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (t, y)) (hUV (subset_closure (hp₀_mem (hy_in y hy).1)))).comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)
      refine (h1.sub h2).hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun dy ↦ ?_)
      simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        ContinuousLinearMap.id_apply])
    (fun y hy ↦ by
      have hlip := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
        hMH_lip1 hMH_lip2 hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
        (t₁ := t) (t₂ := t) (hy_in y hy).2 (hy_in y hy).1).2
      rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hlip
      exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (ℝ × ℝ))
          (norm_nonneg _))).trans (by simpa only [mul_one] using hlip))
    (mem_closedBall_self (half_pos hδ₀).le)
    (by rwa [mem_closedBall, dist_eq_norm])
  rw [hFp₀, sub_zero, Real.norm_eq_abs] at hmv
  have hp₀w_in : p₀ + w ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw.trans (by linarith)
  have hp₀w₀_in : p₀ + w₀ ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw₀.trans (by linarith)
  have hstep2 := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
    hMH_lip1 hMH_lip2 hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
    (t₁ := t) (t₂ := t) hp₀w_in hp₀w₀_in).1
  rw [sub_self, abs_zero, zero_add, add_sub_add_left_eq_sub] at hstep2
  have hid : (melnikovCoupling H g (t, γ + w) - melnikovCoupling H g (t, γ)) -
      melnikovCoupling H g (t, p₀ + w₀) =
      ((melnikovCoupling H g (t, γ + w) - melnikovCoupling H g (t, γ)) -
        melnikovCoupling H g (t, p₀ + w)) +
      (melnikovCoupling H g (t, p₀ + w) - melnikovCoupling H g (t, p₀ + w₀)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hmv hstep2)

/-- Integrability and `t₀`-differentiation under the integral sign for the forward half-Melnikov
integral on `[0, ∞)`. -/
theorem integrable_and_hasDerivAt_halfMelnikov_Ici
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    (hu_cont : Continuous u_h)
    {M_H C_hom α : ℝ} (hMH_pos : 0 < M_H) (hChom_pos : 0 < C_hom) (hα : 0 < α)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hhom_dH : ∀ t : ℝ, ‖fderiv ℝ H (u_h t)‖ ≤ C_hom * Real.exp (-α * |t|))
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g) :
    (∀ τ : ℝ, IntegrableOn (fun s ↦ melnikovCoupling H g (s + τ, u_h s)) (Ici 0)) ∧
      (∀ t₀ : ℝ, HasDerivAt (fun τ ↦ ∫ s in Ici (0 : ℝ), melnikovCoupling H g (s + τ, u_h s))
        (∫ s in Ici (0 : ℝ), melnikovCouplingDeriv H g (s + t₀, u_h s) (1, 0)) t₀) := by
  have hu_U : ∀ s : ℝ, u_h s ∈ U := fun s ↦ hu_mem s (mem_closedBall_self hδ₀.le)
  have hu_V : ∀ s : ℝ, u_h s ∈ V := fun s ↦ hUV (subset_closure (hu_U s))
  have hF_c := continuousOn_melnikovCoupling hV_open hH hg_smooth
  have hDF_c := continuousOn_melnikovCouplingDeriv hV_open hH hg_smooth
  have hF_cont : ∀ τ : ℝ, Continuous (fun s : ℝ ↦ melnikovCoupling H g (s + τ, u_h s)) := by
    intro τ
    exact hF_c.comp_continuous ((continuous_id.add continuous_const).prodMk hu_cont)
      (fun s ↦ ⟨trivial, hu_V s⟩)
  have hDF_cont : ∀ τ : ℝ,
      Continuous (fun s : ℝ ↦ melnikovCouplingDeriv H g (s + τ, u_h s) (1, 0)) := by
    intro τ
    exact (hDF_c.comp_continuous ((continuous_id.add continuous_const).prodMk hu_cont)
      (fun s ↦ ⟨trivial, hu_V s⟩)).clm_apply continuous_const
  have hint_val : ∀ τ : ℝ, IntegrableOn (fun s ↦ melnikovCoupling H g (s + τ, u_h s)) (Ici 0) := by
    intro τ
    refine (integrableOn_Ici_of_abs_le_exp hα (mul_nonneg hChom_pos.le hMg)
      (hF_cont τ).continuousOn fun s hs ↦ ?_).1
    have hb := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (s + τ) (hu_U s)).1
    have hd := hhom_dH s
    rw [abs_of_nonneg hs] at hd
    exact (hb.trans (mul_le_mul_of_nonneg_right hd hMg)).trans_eq (by ring)
  refine ⟨hint_val, fun t₀ ↦ ?_⟩
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ (C_hom * M_g) * Real.exp (-α * s)) (Ici 0) :=
    (integrableOn_Ici_of_abs_le_exp hα (mul_nonneg hChom_pos.le hMg)
      ((Real.continuous_exp.comp (continuous_id.const_mul (-α))).const_mul
        (C_hom * M_g)).continuousOn
      fun s _ ↦ by
        dsimp only [Function.comp_def, id_eq]
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hChom_pos.le hMg) (Real.exp_pos _).le)]).1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ s ↦ melnikovCoupling H g (s + τ, u_h s))
    (F' := fun τ s ↦ melnikovCouplingDeriv H g (s + τ, u_h s) (1, 0))
    (μ := volume.restrict (Ici 0)) (s := univ) univ_mem
    (Eventually.of_forall fun τ ↦ (hF_cont τ).aestronglyMeasurable)
    (hint_val t₀)
    (hDF_cont t₀).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ici).mono fun s hs τ _ ↦ ?_)
    hdom_int
    ((ae_restrict_mem measurableSet_Ici).mono fun s _ τ _ ↦ ?_)).2
  · rw [Real.norm_eq_abs]
    have hb := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (s + τ) (hu_U s)).2.2.2
    have hd := hhom_dH s
    rw [abs_of_nonneg hs] at hd
    exact (hb.trans (mul_le_mul_of_nonneg_right hd hMg)).trans_eq (by ring)
  · have hp : HasDerivAt (fun τ' : ℝ ↦ (s + τ', u_h s)) (1, 0) τ :=
      ((hasDerivAt_id τ).const_add s).prodMk (hasDerivAt_const τ (u_h s))
    exact (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
      (p := (s + τ, u_h s)) (hu_V s)).comp_hasDerivAt τ hp

end MelnikovCouplingBounds

/-! ### 3. Forward Half-Melnikov Energy and `t₀`-Derivative Expansion -/

section ForwardHalfMelnikov

private lemma norm_tail_dot_coupling_sub_le
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hX_p₀ : TauCeti.stdSymplecticForm.hamiltonianVectorField H p₀ = 0)
    {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hMH_lipH1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipH2 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipX0 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H x -
        TauCeti.stdSymplecticForm.hamiltonianVectorField H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipX1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) x -
        fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) y‖ ≤ M_H * ‖x - y‖)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) {γ w w₀ : ℝ × ℝ}
    (hγ : ‖γ - p₀‖ ≤ δ₀ / 2) (hw : ‖w‖ ≤ δ₀ / 4) (hw₀ : ‖w₀‖ ≤ δ₀ / 4) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    let dot_w := (X_H (γ + w) - X_H γ) + ε • (g t (γ + w) - g t γ)
    |melnikovCouplingDeriv H g (t, γ + w) (0, dot_w) -
        melnikovCouplingDeriv H g (t, p₀ + w₀) (0, X_H (p₀ + w₀))| ≤
      2 * M_H * M_g * (M_H * ‖w‖ * ‖γ - p₀‖ + M_H * ‖w - w₀‖ + ε * M_g * ‖w‖) +
        4 * M_H * M_g * (‖γ - p₀‖ + ‖w - w₀‖) * ‖X_H (p₀ + w₀)‖ := by
  intro X_H dot_w
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  have hy_in : ∀ y ∈ closedBall p₀ (δ₀ / 2), y ∈ closedBall p₀ δ₀ ∧ y + w ∈ closedBall p₀ δ₀ := by
    intro y hy
    have hy_n : ‖y - p₀‖ ≤ δ₀ / 2 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    refine ⟨closedBall_subset_closedBall (by linarith) hy, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y + w - p₀‖ = ‖(y - p₀) + w‖ := by
          congr 1
          abel
      _ ≤ ‖y - p₀‖ + ‖w‖ := norm_add_le _ _
      _ ≤ δ₀ / 2 + δ₀ / 4 := add_le_add hy_n hw
      _ ≤ δ₀ := by linarith
  have hmv_X := (convex_closedBall p₀ (δ₀ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y : ℝ × ℝ ↦ X_H (y + w) - X_H y)
    (f' := fun y ↦ fderiv ℝ X_H (y + w) - fderiv ℝ X_H y)
    (C := M_H * ‖w‖)
    (fun y hy ↦ by
      have h1V : y + w ∈ V := hUV (subset_closure (hp₀_mem (hy_in y hy).2))
      have h2V : y ∈ V := hUV (subset_closure (hp₀_mem (hy_in y hy).1))
      have hd1 := (((hX_c2.differentiableOn (by norm_num) _ h1V).differentiableAt
        (hV_open.mem_nhds h1V)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const w)).congr_fderiv
        (ContinuousLinearMap.comp_id _)
      have hd2 := ((hX_c2.differentiableOn (by norm_num) _ h2V).differentiableAt
        (hV_open.mem_nhds h2V)).hasFDerivAt
      exact (hd1.sub hd2).hasFDerivWithinAt)
    (fun y hy ↦ by
      have hl := hMH_lipX1 p₀ δ₀ hp₀_mem _ (hy_in y hy).2 _ (hy_in y hy).1
      rwa [add_sub_cancel_left] at hl)
    (mem_closedBall_self (half_pos hδ₀).le)
    (by rwa [mem_closedBall, dist_eq_norm])
  dsimp only [X_H] at hX_p₀ hmv_X ⊢
  rw [hX_p₀, sub_zero] at hmv_X
  have hp₀w_in : p₀ + w ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw.trans (by linarith)
  have hp₀w₀_in : p₀ + w₀ ∈ closedBall p₀ δ₀ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hw₀.trans (by linarith)
  have hγ_half : γ ∈ closedBall p₀ (δ₀ / 2) := by rwa [mem_closedBall, dist_eq_norm]
  have hγw_in : γ + w ∈ closedBall p₀ δ₀ := (hy_in γ hγ_half).2
  have hγ_in : γ ∈ closedBall p₀ δ₀ := (hy_in γ hγ_half).1
  have hX_pw := hMH_lipX0 p₀ δ₀ hp₀_mem _ hp₀w_in _ hp₀w₀_in
  rw [add_sub_add_left_eq_sub] at hX_pw
  have hg_lip := (uncurry_perturbation_lipschitz_bounds hV_open hUV hg_smooth hMg hg_d1 hg_d2
    hp₀_mem (t₁ := t) (t₂ := t) hγw_in hγ_in).1
  rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hg_lip
  have hdot_bd : ‖dot_w - X_H (p₀ + w₀)‖ ≤
      M_H * ‖w‖ * ‖γ - p₀‖ + M_H * ‖w - w₀‖ + ε * M_g * ‖w‖ := by
    have hid : dot_w - X_H (p₀ + w₀) =
        ((X_H (γ + w) - X_H γ) - X_H (p₀ + w)) +
          (X_H (p₀ + w) - X_H (p₀ + w₀)) +
          ε • (g t (γ + w) - g t γ) := by
      dsimp only [dot_w]
      abel
    rw [hid]
    have hg_sm : ‖ε • (g t (γ + w) - g t γ)‖ ≤ ε * M_g * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hε]
      exact (mul_le_mul_of_nonneg_left hg_lip hε).trans_eq (by ring)
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hmv_X hX_pw))
      hg_sm)
  have hDF_norm := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
    t (hp₀_mem hγw_in)).2.2.1
  have hDF_lip := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
    hMH_lipH1 hMH_lipH2 hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
    (t₁ := t) (t₂ := t) hγw_in hp₀w₀_in).2
  rw [sub_self, abs_zero, zero_add] at hDF_lip
  have hx_dist : ‖(γ + w) - (p₀ + w₀)‖ ≤ ‖γ - p₀‖ + ‖w - w₀‖ := by
    calc ‖(γ + w) - (p₀ + w₀)‖ = ‖(γ - p₀) + (w - w₀)‖ := by
          congr 1
          abel
      _ ≤ ‖γ - p₀‖ + ‖w - w₀‖ := norm_add_le _ _
  have hid_main : melnikovCouplingDeriv H g (t, γ + w) (0, dot_w) -
      melnikovCouplingDeriv H g (t, p₀ + w₀) (0, X_H (p₀ + w₀)) =
      melnikovCouplingDeriv H g (t, γ + w) ((0, dot_w) - (0, X_H (p₀ + w₀))) +
        (melnikovCouplingDeriv H g (t, γ + w) - melnikovCouplingDeriv H g (t, p₀ + w₀))
          (0, X_H (p₀ + w₀)) := by
    rw [map_sub, sub_apply]
    ring
  rw [hid_main, ← Real.norm_eq_abs]
  have h0_norm : ∀ v : ℝ × ℝ, ‖((0 : ℝ), v)‖ = ‖v‖ := fun v ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_eq_right (norm_nonneg v)]
  have hsub_0 : ((0 : ℝ), dot_w) - (0, X_H (p₀ + w₀)) = (0, dot_w - X_H (p₀ + w₀)) :=
    Prod.ext (by simp) rfl
  rw [hsub_0]
  have ht1 : ‖melnikovCouplingDeriv H g (t, γ + w) (0, dot_w - X_H (p₀ + w₀))‖ ≤
      2 * M_H * M_g * (M_H * ‖w‖ * ‖γ - p₀‖ + M_H * ‖w - w₀‖ + ε * M_g * ‖w‖) := by
    have h0_bd : ‖((0 : ℝ), dot_w - X_H (p₀ + w₀))‖ ≤
        M_H * ‖w‖ * ‖γ - p₀‖ + M_H * ‖w - w₀‖ + ε * M_g * ‖w‖ := by
      rw [h0_norm]
      exact hdot_bd
    exact ((melnikovCouplingDeriv H g (t, γ + w)).le_opNorm _).trans
      (mul_le_mul hDF_norm h0_bd (norm_nonneg _) (by positivity))
  have ht2 : ‖(melnikovCouplingDeriv H g (t, γ + w) - melnikovCouplingDeriv H g (t, p₀ + w₀))
      (0, X_H (p₀ + w₀))‖ ≤
      4 * M_H * M_g * (‖γ - p₀‖ + ‖w - w₀‖) * ‖X_H (p₀ + w₀)‖ := by
    have hlip2 : ‖melnikovCouplingDeriv H g (t, γ + w) -
        melnikovCouplingDeriv H g (t, p₀ + w₀)‖ ≤
        4 * M_H * M_g * (‖γ - p₀‖ + ‖w - w₀‖) :=
      hDF_lip.trans (mul_le_mul_of_nonneg_left hx_dist (by positivity))
    have h1 := ((melnikovCouplingDeriv H g (t, γ + w) -
        melnikovCouplingDeriv H g (t, p₀ + w₀)).le_opNorm (0, X_H (p₀ + w₀))).trans
      (mul_le_mul_of_nonneg_right hlip2 (norm_nonneg _))
    rwa [h0_norm] at h1
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Exact anchor-subtracted forward Hamiltonian energy balance across `[0, T]` and `[T, ∞)`. -/
theorem forward_energy_balance
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {M_H : ℝ} (hMH_pos : 0 < M_H)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hMH_lip0 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      |H x - H y| ≤ M_H * ‖x - y‖)
    (hMH_lip1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lip2 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖)
    {p₀ : ℝ × ℝ} {δ₀ : ℝ} (_hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {ε T α C_s : ℝ} (_hε : 0 < ε) (hT : 0 < T) (hα : 0 < α) (hCs : 0 < C_s)
    {γ φ w : ℝ → ℝ × ℝ} {τ : ℝ}
    (hγ_sol : ∀ t : ℝ,
      HasDerivAt γ (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)) t)
    (hγ_half : ∀ t : ℝ, ‖γ t - p₀‖ ≤ δ₀ / 2)
    (hmatch : φ T = γ (T + τ) + w 0)
    (hφ_U : ∀ s ∈ Icc 0 T, φ s ∈ U)
    (hφ_ode : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ
      (TauCeti.stdSymplecticForm.hamiltonianVectorField H (φ s) + ε • g (s + τ) (φ s))
      (Icc 0 T) s)
    (hw_exp : ∀ σ ≥ 0, ‖w σ‖ ≤ C_s * Real.exp (-α * σ))
    (hw_δ : ∀ σ ≥ 0, ‖w σ‖ ≤ δ₀ / 4)
    (hw_ode : ∀ σ ≥ 0, HasDerivWithinAt (fun σ' ↦ γ (T + τ + σ') + w σ')
      (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ (T + τ + σ) + w σ) +
        ε • g (T + τ + σ) (γ (T + τ + σ) + w σ))
      (Ici 0) σ) :
    H (φ 0) - H (γ τ) =
      -ε * ((∫ s in (0 : ℝ)..T,
          (melnikovCoupling H g (s + τ, φ s) - melnikovCoupling H g (s + τ, γ (s + τ)))) +
        ∫ σ in Ici (0 : ℝ),
          (melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w σ) -
            melnikovCoupling H g (T + τ + σ, γ (T + τ + σ)))) := by
  have hH_diff : ∀ x ∈ V, HasFDerivAt H (fderiv ℝ H x) x := fun x hx ↦
    ((hH.differentiableOn (by norm_num) x hx).differentiableAt (hV_open.mem_nhds hx)).hasFDerivAt
  have hγ_ball : ∀ t : ℝ, γ t ∈ closedBall p₀ δ₀ := fun t ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hγ_half t).trans (by linarith)
  have hγ_V : ∀ t : ℝ, γ t ∈ V := fun t ↦ hUV (subset_closure (hp₀_mem (hγ_ball t)))
  have hγw_ball : ∀ σ ≥ 0, γ (T + τ + σ) + w σ ∈ closedBall p₀ δ₀ := fun σ hσ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖γ (T + τ + σ) + w σ - p₀‖ = ‖(γ (T + τ + σ) - p₀) + w σ‖ := by
          congr 1
          abel
      _ ≤ ‖γ (T + τ + σ) - p₀‖ + ‖w σ‖ := norm_add_le _ _
      _ ≤ δ₀ / 2 + δ₀ / 4 := add_le_add (hγ_half _) (hw_δ σ hσ)
      _ ≤ δ₀ := by linarith
  have hγw_V : ∀ σ ≥ 0, γ (T + τ + σ) + w σ ∈ V :=
    fun σ hσ ↦ hUV (subset_closure (hp₀_mem (hγw_ball σ hσ)))
  have hF_c := continuousOn_melnikovCoupling hV_open hH hg_smooth
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ_sol t).continuousAt
  -- Finite interval `[0, T]`
  have hφ_cont : ContinuousOn φ (Icc 0 T) := fun s hs ↦ (hφ_ode s hs).continuousWithinAt
  have hfin_cont : ContinuousOn
      (fun s : ℝ ↦ ε * (melnikovCoupling H g (s + τ, φ s) -
        melnikovCoupling H g (s + τ, γ (s + τ)))) (Icc 0 T) := by
    have hc1 : ContinuousOn (fun s : ℝ ↦ melnikovCoupling H g (s + τ, φ s)) (Icc 0 T) :=
      hF_c.comp ((continuousOn_id.add continuousOn_const).prodMk hφ_cont)
        (fun s hs ↦ ⟨trivial, hUV (subset_closure (hφ_U s hs))⟩)
    have hc2 : ContinuousOn (fun s : ℝ ↦ melnikovCoupling H g (s + τ, γ (s + τ))) (Icc 0 T) :=
      (hF_c.comp_continuous ((continuous_id.add continuous_const).prodMk
        (hγ_cont.comp (continuous_id.add continuous_const)))
        (fun s ↦ ⟨trivial, hγ_V (s + τ)⟩)).continuousOn
    exact continuousOn_const.mul (hc1.sub hc2)
  have hfin_deriv : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ H (φ r) - H (γ (r + τ)))
        (ε * (melnikovCoupling H g (s + τ, φ s) - melnikovCoupling H g (s + τ, γ (s + τ))))
        (Icc 0 T) s := by
    intro s hs
    have hd1 := ((hH_diff (φ s) (hUV (subset_closure (hφ_U s hs)))).comp_hasDerivWithinAt s
      (hφ_ode s hs)).congr_deriv (by
        rw [map_add, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, zero_add,
          map_smul, smul_eq_mul, ← melnikovCoupling_apply])
    have hd2 := (((hH_diff (γ (s + τ)) (hγ_V (s + τ))).comp_hasDerivAt s
      ((hγ_sol (s + τ)).comp_add_const s τ)).congr_deriv (by
        rw [map_add, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, zero_add,
          map_smul, smul_eq_mul, ← melnikovCoupling_apply])).hasDerivWithinAt (s := Icc 0 T)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hfin_ftc := integral_Icc_of_hasDerivWithinAt hT.le hfin_cont hfin_deriv
  rw [zero_add, intervalIntegral.integral_const_mul] at hfin_ftc
  -- Infinite tail `[0, +∞)`
  have hγw_cont : ContinuousOn (fun σ : ℝ ↦ γ (T + τ + σ) + w σ) (Ici 0) :=
    fun σ hσ ↦ (hw_ode σ hσ).continuousWithinAt
  let g_tl : ℝ → ℝ := fun σ ↦
    melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w σ) -
      melnikovCoupling H g (T + τ + σ, γ (T + τ + σ))
  have htl_cont : ContinuousOn g_tl (Ici 0) := by
    have hc1 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w σ)) (Ici 0) :=
      hF_c.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_cont)
        (fun σ hσ ↦ ⟨trivial, hγw_V σ hσ⟩)
    have hc2 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ (T + τ + σ))) (Ici 0) :=
      (hF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
        (hγ_cont.comp (continuous_const.add continuous_id)))
        (fun σ ↦ ⟨trivial, hγ_V (T + τ + σ)⟩)).continuousOn
    exact hc1.sub hc2
  have htl_int : IntegrableOn (fun σ ↦ ε * g_tl σ) (Ici 0) := by
    refine ((integrableOn_Ici_of_abs_le_exp hα
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs.le)
      htl_cont fun σ hσ ↦ ?_).1).const_mul ε
    have hl := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
      hMH_lip1 hMH_lip2 hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
      (t₁ := T + τ + σ) (t₂ := T + τ + σ) (hγw_ball σ hσ) (hγ_ball (T + τ + σ))).1
    rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hl
    exact (hl.trans (mul_le_mul_of_nonneg_left (hw_exp σ hσ) (by positivity))).trans_eq (by ring)
  have htl_deriv : ∀ σ ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun σ' ↦ H (γ (T + τ + σ') + w σ') - H (γ (T + τ + σ')))
        (ε * g_tl σ) (Ici 0) σ := by
    intro σ hσ
    have hd1 := ((hH_diff _ (hγw_V σ hσ)).comp_hasDerivWithinAt σ (hw_ode σ hσ)).congr_deriv (by
      rw [map_add, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, zero_add,
        map_smul, smul_eq_mul, ← melnikovCoupling_apply])
    have hd2 := (((hH_diff _ (hγ_V (T + τ + σ))).comp_hasDerivAt σ
      ((hγ_sol (T + τ + σ)).comp_const_add (T + τ) σ)).congr_deriv (by
        rw [map_add, TauCeti.SymplecticForm.fderiv_apply_hamiltonianVectorField, zero_add,
          map_smul, smul_eq_mul, ← melnikovCoupling_apply])).hasDerivWithinAt (s := Ici 0)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [g_tl]
    ring
  have htl_tend : Tendsto (fun σ' ↦ H (γ (T + τ + σ') + w σ') - H (γ (T + τ + σ')))
      atTop (𝓝 0) := by
    refine tendsto_zero_of_abs_le_exp hα (B := M_H * C_s) fun σ hσ ↦ ?_
    have hl := hMH_lip0 p₀ δ₀ hp₀_mem _ (hγw_ball σ hσ) _ (hγ_ball (T + τ + σ))
    rw [add_sub_cancel_left] at hl
    exact (hl.trans (mul_le_mul_of_nonneg_left (hw_exp σ hσ) hMH_pos.le)).trans_eq (by ring)
  have htl_ftc := integral_Ici_of_hasDerivWithinAt_tendsto_zero htl_deriv htl_int htl_tend
  rw [add_zero, ← hmatch, integral_const_mul] at htl_ftc
  linarith

/-- Sharp `O(ε)` derivative bound for the anchor-subtracted tail energy integral on `[0, ∞)`. -/
theorem tail_integral_deriv_est
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hX_p₀ : TauCeti.stdSymplecticForm.hamiltonianVectorField H p₀ = 0)
    (_hfd_p₀ : fderiv ℝ H p₀ = 0)
    (hu_sol : ∀ t : ℝ,
      HasDerivAt u_h (TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h t)) t)
    {M_H C_hom α : ℝ} (hMH_pos : 0 < M_H) (hChom_pos : 0 < C_hom)
    (hMH_d1 : ∀ x ∈ closure U, ‖fderiv ℝ H x‖ ≤ M_H)
    (hMH_d2 : ∀ x ∈ closure U, ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H)
    (hMH_lipH1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipH2 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipX0 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H x -
        TauCeti.stdSymplecticForm.hamiltonianVectorField H y‖ ≤ M_H * ‖x - y‖)
    (hMH_lipX1 : ∀ q r, closedBall q r ⊆ U → ∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
      ‖fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) x -
        fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) y‖ ≤ M_H * ‖x - y‖)
    (hhom_X : ∀ t : ℝ,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H (u_h t)‖ ≤
        C_hom * Real.exp (-α * |t|))
    (hhom_dH : ∀ t : ℝ, ‖fderiv ℝ H (u_h t)‖ ≤ C_hom * Real.exp (-α * |t|))
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bd : ∀ t : ℝ, ∀ u ∈ U, ‖g t u‖ ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {ε T C_γ C_s : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 < T) (hα : 0 < α)
    (hCγ : 0 < C_γ) (hCs : 0 < C_s)
    {γ : ℝ → ℝ × ℝ} {w v_tail : ℝ → ℝ → ℝ × ℝ}
    (hγ_sol : ∀ t : ℝ,
      HasDerivAt γ (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)) t)
    (hγ_bd : ∀ t : ℝ, ‖γ t - p₀‖ ≤ C_γ * ε)
    (hγ_half : ∀ t : ℝ, ‖γ t - p₀‖ ≤ δ₀ / 2)
    (hγ_d1 : ∀ t : ℝ,
      ‖TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)‖ ≤ C_γ * ε)
    (hγ_d2_cont : Continuous
      (fun t : ℝ ↦ TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ t) + ε • g t (γ t)))
    (hw_props : ∀ τ : ℝ, ∀ σ ≥ 0,
      ‖w τ σ‖ ≤ C_s * Real.exp (-α * σ) ∧
      ‖w τ σ‖ ≤ δ₀ / 4 ∧
      ‖w τ σ - (u_h (T + σ) - p₀)‖ ≤ C_s * ε * Real.exp (-α * σ) ∧
      ‖u_h (T + σ) - p₀‖ ≤ C_s * Real.exp (-α * σ) ∧
      ‖u_h (T + σ) - p₀‖ ≤ δ₀ / 4 ∧
      HasDerivWithinAt (fun σ' ↦ γ (T + τ + σ') + w τ σ')
        (TauCeti.stdSymplecticForm.hamiltonianVectorField H (γ (T + τ + σ) + w τ σ) +
          ε • g (T + τ + σ) (γ (T + τ + σ) + w τ σ))
        (Ici 0) σ)
    (hv_cont : ∀ τ : ℝ, Continuous (v_tail τ))
    (hv_deriv : ∀ τ : ℝ, ∀ σ ≥ 0, HasDerivAt (fun τ' ↦ w τ' σ) (v_tail τ σ) τ)
    (hv_bd : ∀ τ : ℝ, ∀ σ ≥ 0, ‖v_tail τ σ‖ ≤ C_s * ε * Real.exp (-α * σ))
    (t₀ : ℝ) :
    ∃ D_tl : ℝ,
      HasDerivAt (fun τ ↦ ∫ σ in Ici (0 : ℝ),
        ((melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w τ σ) -
          melnikovCoupling H g (T + τ + σ, γ (T + τ + σ))) -
          melnikovCoupling H g (T + τ + σ, u_h (T + σ)))) D_tl t₀ ∧
      |D_tl| ≤
        |(melnikovCoupling H g (T + t₀, γ (T + t₀) + w t₀ 0) -
          melnikovCoupling H g (T + t₀, γ (T + t₀))) -
          melnikovCoupling H g (T + t₀, u_h T)| +
        ((2 * M_H * M_g * C_s +
          2 * M_H * M_g * (M_H * C_s * C_γ + M_H * C_s + M_g * C_s) +
          4 * M_H * M_g * (C_γ + C_s) * C_hom) / α) * ε := by
  let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
  let v_γ : ℝ → ℝ × ℝ := fun t ↦ X_H (γ t) + ε • g t (γ t)
  let h_tl : ℝ → ℝ → ℝ := fun τ σ ↦
    (melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w τ σ) -
      melnikovCoupling H g (T + τ + σ, γ (T + τ + σ))) -
      melnikovCoupling H g (T + τ + σ, u_h (T + σ))
  let q_τ : ℝ → ℝ → ℝ := fun τ σ ↦
    (melnikovCouplingDeriv H g (T + τ + σ, γ (T + τ + σ) + w τ σ) -
      melnikovCouplingDeriv H g (T + τ + σ, γ (T + τ + σ)))
        (1, v_γ (T + τ + σ)) +
      melnikovCouplingDeriv H g (T + τ + σ, γ (T + τ + σ) + w τ σ) (0, v_tail τ σ) -
      melnikovCouplingDeriv H g (T + τ + σ, u_h (T + σ)) (1, 0)
  have hγ_ball : ∀ t : ℝ, γ t ∈ closedBall p₀ δ₀ := fun t ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hγ_half t).trans (by linarith)
  have hγ_V : ∀ t : ℝ, γ t ∈ V := fun t ↦ hUV (subset_closure (hp₀_mem (hγ_ball t)))
  have hγw_ball : ∀ τ : ℝ, ∀ σ ≥ 0, γ (T + τ + σ) + w τ σ ∈ closedBall p₀ δ₀ := fun τ σ hσ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖γ (T + τ + σ) + w τ σ - p₀‖ = ‖(γ (T + τ + σ) - p₀) + w τ σ‖ := by
          congr 1
          abel
      _ ≤ ‖γ (T + τ + σ) - p₀‖ + ‖w τ σ‖ := norm_add_le _ _
      _ ≤ δ₀ / 2 + δ₀ / 4 := add_le_add (hγ_half _) (hw_props τ σ hσ).2.1
      _ ≤ δ₀ := by linarith
  have hγw_V : ∀ τ : ℝ, ∀ σ ≥ 0, γ (T + τ + σ) + w τ σ ∈ V :=
    fun τ σ hσ ↦ hUV (subset_closure (hp₀_mem (hγw_ball τ σ hσ)))
  have huh_ball : ∀ σ ≥ 0, u_h (T + σ) ∈ closedBall p₀ δ₀ := fun σ hσ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (hw_props 0 σ hσ).2.2.2.2.1.trans (by linarith)
  have huh_V : ∀ σ ≥ 0, u_h (T + σ) ∈ V :=
    fun σ hσ ↦ hUV (subset_closure (hp₀_mem (huh_ball σ hσ)))
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ_sol t).continuousAt
  have huh_cont : Continuous u_h := continuous_iff_continuousAt.2 fun t ↦ (hu_sol t).continuousAt
  have hF_c := continuousOn_melnikovCoupling hV_open hH hg_smooth
  have hDF_c := continuousOn_melnikovCouplingDeriv hV_open hH hg_smooth
  have h_tl_cont : ∀ τ : ℝ, ContinuousOn (h_tl τ) (Ici 0) := by
    intro τ
    have hγw_c : ContinuousOn (fun σ : ℝ ↦ γ (T + τ + σ) + w τ σ) (Ici 0) :=
      fun σ hσ ↦ (hw_props τ σ hσ).2.2.2.2.2.continuousWithinAt
    have hc1 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w τ σ)) (Ici 0) :=
      hF_c.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_c)
        (fun σ hσ ↦ ⟨trivial, hγw_V τ σ hσ⟩)
    have hc2 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, γ (T + τ + σ))) (Ici 0) :=
      (hF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
        (hγ_cont.comp (continuous_const.add continuous_id)))
        (fun σ ↦ ⟨trivial, hγ_V (T + τ + σ)⟩)).continuousOn
    have hc3 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCoupling H g (T + τ + σ, u_h (T + σ))) (Ici 0) :=
      hF_c.comp ((continuousOn_const.add continuousOn_id).prodMk
        (huh_cont.comp (continuous_const.add continuous_id)).continuousOn)
        (fun σ hσ ↦ ⟨trivial, huh_V σ hσ⟩)
    exact (hc1.sub hc2).sub hc3
  have h_tl_abs : ∀ τ : ℝ, ∀ σ ≥ 0,
      |h_tl τ σ| ≤ (2 * M_H * M_g * C_s + C_hom * M_g) * Real.exp (-α * σ) := by
    intro τ σ hσ
    have hl1 := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
      hMH_lipH1 hMH_lipH2 hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
      (t₁ := T + τ + σ) (t₂ := T + τ + σ) (hγw_ball τ σ hσ) (hγ_ball (T + τ + σ))).1
    rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hl1
    have hb1 : |melnikovCoupling H g (T + τ + σ, γ (T + τ + σ) + w τ σ) -
        melnikovCoupling H g (T + τ + σ, γ (T + τ + σ))| ≤
        2 * M_H * M_g * C_s * Real.exp (-α * σ) :=
      (hl1.trans (mul_le_mul_of_nonneg_left (hw_props τ σ hσ).1 (by positivity))).trans_eq (by ring)
    have hb2_raw := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (T + τ + σ) (hp₀_mem (huh_ball σ hσ))).1
    have hdH_u := hhom_dH (T + σ)
    rw [abs_of_nonneg (by linarith)] at hdH_u
    have hexp_T : Real.exp (-α * (T + σ)) ≤ Real.exp (-α * σ) :=
      Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left (by linarith : σ ≤ T + σ) (neg_nonpos.2 hα.le))
    have hb2 : |melnikovCoupling H g (T + τ + σ, u_h (T + σ))| ≤
        C_hom * M_g * Real.exp (-α * σ) :=
      (hb2_raw.trans (mul_le_mul_of_nonneg_right
        (hdH_u.trans (mul_le_mul_of_nonneg_left hexp_T hChom_pos.le)) hMg)).trans_eq (by ring)
    exact ((abs_sub _ _).trans (add_le_add hb1 hb2)).trans_eq (by ring)
  have hq_τ_cont : ContinuousOn (q_τ t₀) (Ici 0) := by
    have hγw_c : ContinuousOn (fun σ : ℝ ↦ γ (T + t₀ + σ) + w t₀ σ) (Ici 0) :=
      fun σ hσ ↦ (hw_props t₀ σ hσ).2.2.2.2.2.continuousWithinAt
    have hd1 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ)) (Ici 0) :=
      hDF_c.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_c)
        (fun σ hσ ↦ ⟨trivial, hγw_V t₀ σ hσ⟩)
    have hd2 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ))) (Ici 0) :=
      (hDF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
        (hγ_cont.comp (continuous_const.add continuous_id)))
        (fun σ ↦ ⟨trivial, hγ_V (T + t₀ + σ)⟩)).continuousOn
    have hd3 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCouplingDeriv H g (T + t₀ + σ, u_h (T + σ))) (Ici 0) :=
      hDF_c.comp ((continuousOn_const.add continuousOn_id).prodMk
        (huh_cont.comp (continuous_const.add continuous_id)).continuousOn)
        (fun σ hσ ↦ ⟨trivial, huh_V σ hσ⟩)
    have hvγ_c : ContinuousOn (fun σ : ℝ ↦ ((1 : ℝ), v_γ (T + t₀ + σ))) (Ici 0) :=
      (continuous_const.prodMk (hγ_d2_cont.comp (continuous_const.add continuous_id))).continuousOn
    have hvt_c : ContinuousOn (fun σ : ℝ ↦ ((0 : ℝ), v_tail t₀ σ)) (Ici 0) :=
      (continuous_const.prodMk (hv_cont t₀)).continuousOn
    exact (((hd1.sub hd2).clm_apply hvγ_c).add (hd1.clm_apply hvt_c)).sub
      (hd3.clm_apply continuousOn_const)
  let K_dom : ℝ := 4 * M_H * M_g * C_s * (1 + C_γ) + 2 * M_H * M_g * C_s + C_hom * M_g
  have hKdom_nn : 0 ≤ K_dom :=
    add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMH_pos.le) hMg) hCs.le)
        (add_nonneg zero_le_one hCγ.le))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs.le))
      (mul_nonneg hChom_pos.le hMg)
  have hq_τ_dom : ∀ τ : ℝ, ∀ σ ≥ 0, |q_τ τ σ| ≤ K_dom * Real.exp (-α * σ) := by
    intro τ σ hσ
    have hl := (melnikovCoupling_lipschitz_bounds hV_open hUV hH hMH_pos hMH_d1 hMH_d2
      hMH_lipH1 hMH_lipH2 hg_smooth hMg hg_bd hg_d1 hg_d2 hp₀_mem
      (t₁ := T + τ + σ) (t₂ := T + τ + σ) (hγw_ball τ σ hσ) (hγ_ball (T + τ + σ))).2
    rw [sub_self, abs_zero, zero_add, add_sub_cancel_left] at hl
    have hvγ_n : ‖((1 : ℝ), v_γ (T + τ + σ))‖ ≤ 1 + C_γ := by
      rw [Prod.norm_def, Real.norm_eq_abs, abs_one]
      have h1 : ‖v_γ (T + τ + σ)‖ ≤ C_γ :=
        (hγ_d1 (T + τ + σ)).trans ((mul_le_mul_of_nonneg_left hε1 hCγ.le).trans_eq (mul_one _))
      exact max_le (by linarith) (h1.trans (by linarith))
    have ht1 : |(melnikovCouplingDeriv H g (T + τ + σ, γ (T + τ + σ) + w τ σ) -
        melnikovCouplingDeriv H g (T + τ + σ, γ (T + τ + σ))) (1, v_γ (T + τ + σ))| ≤
        4 * M_H * M_g * C_s * (1 + C_γ) * Real.exp (-α * σ) := by
      rw [← Real.norm_eq_abs]
      have h1 := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left (hw_props τ σ hσ).1 (by positivity)))
          hvγ_n (norm_nonneg _) (by positivity))
      exact h1.trans_eq (by ring)
    have hDF_n := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (T + τ + σ) (hp₀_mem (hγw_ball τ σ hσ))).2.2.1
    have ht2 : |melnikovCouplingDeriv H g (T + τ + σ, γ (T + τ + σ) + w τ σ) (0, v_tail τ σ)| ≤
        2 * M_H * M_g * C_s * Real.exp (-α * σ) := by
      rw [← Real.norm_eq_abs]
      have hvt1 : ‖((0 : ℝ), v_tail τ σ)‖ ≤ C_s * Real.exp (-α * σ) := by
        rw [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_eq_right (norm_nonneg _)]
        exact (hv_bd τ σ hσ).trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hε1 hCs.le).trans_eq (mul_one _)) (Real.exp_pos _).le)
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hDF_n hvt1 (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have hb3_raw := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (T + τ + σ) (hp₀_mem (huh_ball σ hσ))).2.2.2
    have hdH_u := hhom_dH (T + σ)
    rw [abs_of_nonneg (by linarith)] at hdH_u
    have hexp_T : Real.exp (-α * (T + σ)) ≤ Real.exp (-α * σ) :=
      Real.exp_le_exp.2
        (mul_le_mul_of_nonpos_left (by linarith : σ ≤ T + σ) (neg_nonpos.2 hα.le))
    have ht3 : |melnikovCouplingDeriv H g (T + τ + σ, u_h (T + σ)) (1, 0)| ≤
        C_hom * M_g * Real.exp (-α * σ) :=
      (hb3_raw.trans (mul_le_mul_of_nonneg_right
        (hdH_u.trans (mul_le_mul_of_nonneg_left hexp_T hChom_pos.le)) hMg)).trans_eq (by ring)
    exact (((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      ht3)).trans_eq (by ring))
  have hdom_int : IntegrableOn (fun σ : ℝ ↦ K_dom * Real.exp (-α * σ)) (Ici 0) :=
    (integrableOn_Ici_of_abs_le_exp hα hKdom_nn
      ((Real.continuous_exp.comp (continuous_id.const_mul (-α))).const_mul K_dom).continuousOn
      fun _ _ ↦ by
        dsimp only [Function.comp_def, id_eq]
        rw [abs_of_nonneg (mul_nonneg hKdom_nn (Real.exp_pos _).le)]).1
  have hhtl_int : IntegrableOn (h_tl t₀) (Ici 0) :=
    (integrableOn_Ici_of_abs_le_exp hα
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs.le)
        (mul_nonneg hChom_pos.le hMg))
      (h_tl_cont t₀) (h_tl_abs t₀)).1
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := h_tl) (F' := q_τ)
    (μ := volume.restrict (Ici 0)) (s := univ) univ_mem
    (Eventually.of_forall fun τ ↦ (h_tl_cont τ).aestronglyMeasurable measurableSet_Ici)
    hhtl_int
    (hq_τ_cont.aestronglyMeasurable measurableSet_Ici)
    ((ae_restrict_mem measurableSet_Ici).mono fun σ hσ τ _ ↦ by
      rw [Real.norm_eq_abs]
      exact hq_τ_dom τ σ hσ)
    hdom_int
    ((ae_restrict_mem measurableSet_Ici).mono fun σ hσ τ _ ↦ by
      have ht_d : HasDerivAt (fun τ' : ℝ ↦ T + τ' + σ) 1 τ := by
        simpa only [id_eq, zero_add, add_zero] using ((hasDerivAt_id τ).const_add T).add_const σ
      have hγ_d : HasDerivAt (fun τ' : ℝ ↦ γ (T + τ' + σ)) (v_γ (T + τ + σ)) τ := by
        simpa only [Function.comp_def, one_smul] using (hγ_sol (T + τ + σ)).scomp τ ht_d
      have hd1 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (T + τ + σ, γ (T + τ + σ) + w τ σ))
        (hγw_V τ σ hσ)).comp_hasDerivAt τ (ht_d.prodMk (hγ_d.add (hv_deriv τ σ hσ)))
      have hd2 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (T + τ + σ, γ (T + τ + σ)))
        (hγ_V (T + τ + σ))).comp_hasDerivAt τ (ht_d.prodMk hγ_d)
      have hd3 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
        (p := (T + τ + σ, u_h (T + σ)))
        (huh_V σ hσ)).comp_hasDerivAt
        τ (ht_d.prodMk (hasDerivAt_const τ (u_h (T + σ))))
      refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
      have hsplit1 : ((1 : ℝ), v_γ (T + τ + σ) + v_tail τ σ) =
          (1, v_γ (T + τ + σ)) + (0, v_tail τ σ) := Prod.ext (by simp) rfl
      rw [hsplit1, map_add]
      dsimp only [q_τ]
      rw [sub_apply]
      ring)
  refine ⟨∫ σ in Ici (0 : ℝ), q_τ t₀ σ, hparam.2, ?_⟩
  -- Compare `q_τ t₀ σ` with the `σ`-derivative `q_σ σ` of `h_tl t₀`
  let dot_w : ℝ → ℝ × ℝ := fun σ ↦
    (X_H (γ (T + t₀ + σ) + w t₀ σ) - X_H (γ (T + t₀ + σ))) +
      ε • (g (T + t₀ + σ) (γ (T + t₀ + σ) + w t₀ σ) - g (T + t₀ + σ) (γ (T + t₀ + σ)))
  let q_σ : ℝ → ℝ := fun σ ↦
    (melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ) -
      melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ)))
        (1, v_γ (T + t₀ + σ)) +
      melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ) (0, dot_w σ) -
      melnikovCouplingDeriv H g (T + t₀ + σ, u_h (T + σ)) (1, X_H (u_h (T + σ)))
  have h_tl_σ_deriv : ∀ σ ∈ Ici (0 : ℝ), HasDerivWithinAt (h_tl t₀) (q_σ σ) (Ici 0) σ := by
    intro σ hσ
    have ht_d : HasDerivWithinAt (fun σ' : ℝ ↦ T + t₀ + σ') 1 (Ici 0) σ := by
      simpa only [id_eq, zero_add] using ((hasDerivAt_id σ).const_add (T + t₀)).hasDerivWithinAt
    have hγ_d : HasDerivWithinAt (fun σ' : ℝ ↦ γ (T + t₀ + σ')) (v_γ (T + t₀ + σ)) (Ici 0) σ :=
      ((hγ_sol (T + t₀ + σ)).comp_const_add (T + t₀) σ).hasDerivWithinAt
    have hd1 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
      (p := (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ))
      (hγw_V t₀ σ hσ)).comp_hasDerivWithinAt σ
      (ht_d.prodMk (hw_props t₀ σ hσ).2.2.2.2.2)
    have hd2 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
      (p := (T + t₀ + σ, γ (T + t₀ + σ)))
      (hγ_V (T + t₀ + σ))).comp_hasDerivWithinAt σ (ht_d.prodMk hγ_d)
    have huh_d : HasDerivWithinAt (fun σ' : ℝ ↦ u_h (T + σ')) (X_H (u_h (T + σ))) (Ici 0) σ :=
      ((hu_sol (T + σ)).comp_const_add T σ).hasDerivWithinAt
    have hd3 := (hasFDerivAt_melnikovCoupling hV_open hH hg_smooth
      (p := (T + t₀ + σ, u_h (T + σ)))
      (huh_V σ hσ)).comp_hasDerivWithinAt σ (ht_d.prodMk huh_d)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    have hsp : ((1 : ℝ), X_H (γ (T + t₀ + σ) + w t₀ σ) +
        ε • g (T + t₀ + σ) (γ (T + t₀ + σ) + w t₀ σ)) =
        (1, v_γ (T + t₀ + σ)) + (0, dot_w σ) := by
      refine Prod.ext (by simp) ?_
      simp only [v_γ, dot_w, Prod.snd_add, smul_sub]
      abel
    rw [hsp, map_add]
    dsimp only [q_σ]
    rw [sub_apply]
    ring
  let rem : ℝ → ℝ := fun σ ↦ q_τ t₀ σ - q_σ σ
  have hrem_eq : ∀ σ : ℝ, rem σ =
      melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ) (0, v_tail t₀ σ) -
        (melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ) (0, dot_w σ) -
          melnikovCouplingDeriv H g (T + t₀ + σ, u_h (T + σ)) (0, X_H (u_h (T + σ)))) := by
    intro σ
    have hsp_u : ((1 : ℝ), X_H (u_h (T + σ))) = (1, 0) + (0, X_H (u_h (T + σ))) :=
      Prod.ext (by simp) (by simp)
    dsimp only [rem, q_τ, q_σ]
    rw [hsp_u, map_add]
    ring
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  have hq_σ_cont : ContinuousOn q_σ (Ici 0) := by
    have hγw_c : ContinuousOn (fun σ : ℝ ↦ γ (T + t₀ + σ) + w t₀ σ) (Ici 0) :=
      fun σ hσ ↦ (hw_props t₀ σ hσ).2.2.2.2.2.continuousWithinAt
    have hd1 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ)) (Ici 0) :=
      hDF_c.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_c)
        (fun σ hσ ↦ ⟨trivial, hγw_V t₀ σ hσ⟩)
    have hd2 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ))) (Ici 0) :=
      (hDF_c.comp_continuous ((continuous_const.add continuous_id).prodMk
        (hγ_cont.comp (continuous_const.add continuous_id)))
        (fun σ ↦ ⟨trivial, hγ_V (T + t₀ + σ)⟩)).continuousOn
    have hd3 : ContinuousOn
        (fun σ : ℝ ↦ melnikovCouplingDeriv H g (T + t₀ + σ, u_h (T + σ))) (Ici 0) :=
      hDF_c.comp ((continuousOn_const.add continuousOn_id).prodMk
        (huh_cont.comp (continuous_const.add continuous_id)).continuousOn)
        (fun σ hσ ↦ ⟨trivial, huh_V σ hσ⟩)
    have hvγ_c : ContinuousOn (fun σ : ℝ ↦ ((1 : ℝ), v_γ (T + t₀ + σ))) (Ici 0) :=
      (continuous_const.prodMk (hγ_d2_cont.comp (continuous_const.add continuous_id))).continuousOn
    have hdot_c : ContinuousOn (fun σ : ℝ ↦ ((0 : ℝ), dot_w σ)) (Ici 0) := by
      have hx1 : ContinuousOn (fun σ : ℝ ↦ X_H (γ (T + t₀ + σ) + w t₀ σ)) (Ici 0) :=
        hX_c2.continuousOn.comp hγw_c (fun σ hσ ↦ hγw_V t₀ σ hσ)
      have hx0 : ContinuousOn (fun σ : ℝ ↦ X_H (γ (T + t₀ + σ))) (Ici 0) :=
        (hX_c2.continuousOn.comp_continuous (hγ_cont.comp (continuous_const.add continuous_id))
          (fun σ ↦ hγ_V (T + t₀ + σ))).continuousOn
      have hg1 : ContinuousOn
          (fun σ : ℝ ↦ g (T + t₀ + σ) (γ (T + t₀ + σ) + w t₀ σ)) (Ici 0) :=
        hg_smooth.continuousOn.comp ((continuousOn_const.add continuousOn_id).prodMk hγw_c)
          (fun σ hσ ↦ ⟨trivial, hγw_V t₀ σ hσ⟩)
      have hg0 : ContinuousOn (fun σ : ℝ ↦ g (T + t₀ + σ) (γ (T + t₀ + σ))) (Ici 0) :=
        (hg_smooth.continuousOn.comp_continuous ((continuous_const.add continuous_id).prodMk
          (hγ_cont.comp (continuous_const.add continuous_id)))
          (fun σ ↦ ⟨trivial, hγ_V (T + t₀ + σ)⟩)).continuousOn
      exact continuousOn_const.prodMk ((hx1.sub hx0).add ((hg1.sub hg0).const_smul ε))
    have hXu_c : ContinuousOn (fun σ : ℝ ↦ ((1 : ℝ), X_H (u_h (T + σ)))) (Ici 0) :=
      continuousOn_const.prodMk (hX_c2.continuousOn.comp
        (huh_cont.comp (continuous_const.add continuous_id)).continuousOn
        (fun σ hσ ↦ huh_V σ hσ))
    exact (((hd1.sub hd2).clm_apply hvγ_c).add (hd1.clm_apply hdot_c)).sub (hd3.clm_apply hXu_c)
  let K_rem : ℝ := 2 * M_H * M_g * C_s +
    2 * M_H * M_g * (M_H * C_s * C_γ + M_H * C_s + M_g * C_s) +
    4 * M_H * M_g * (C_γ + C_s) * C_hom
  have hKrem_nn : 0 ≤ K_rem :=
    add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg) hCs.le)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg)
        (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hMH_pos.le hCs.le) hCγ.le)
          (mul_nonneg hMH_pos.le hCs.le)) (mul_nonneg hMg hCs.le))))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMH_pos.le) hMg)
        (add_nonneg hCγ.le hCs.le)) hChom_pos.le)
  have hrem_bd : ∀ σ ≥ 0, |rem σ| ≤ (K_rem * ε) * Real.exp (-α * σ) := by
    intro σ hσ
    rw [hrem_eq σ]
    have hDF_n := (melnikovCoupling_pointwise_bounds hMH_pos hMH_d1 hMH_d2 hMg hg_bd hg_d1
      (T + t₀ + σ) (hp₀_mem (hγw_ball t₀ σ hσ))).2.2.1
    have ht1 : |melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ)
        (0, v_tail t₀ σ)| ≤ 2 * M_H * M_g * C_s * ε * Real.exp (-α * σ) := by
      rw [← Real.norm_eq_abs]
      have hvt_n : ‖((0 : ℝ), v_tail t₀ σ)‖ ≤ C_s * ε * Real.exp (-α * σ) := by
        rw [Prod.norm_def, Real.norm_eq_abs, abs_zero, max_eq_right (norm_nonneg _)]
        exact hv_bd t₀ σ hσ
      exact ((melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ)).le_opNorm _).trans
        ((mul_le_mul hDF_n hvt_n (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hdot_raw := norm_tail_dot_coupling_sub_le hV_open hUV hH hδ₀ hp₀_mem hX_p₀
      hMH_pos hMH_d1 hMH_d2 hMH_lipH1 hMH_lipH2 hMH_lipX0 hMH_lipX1
      hg_smooth hMg hg_bd hg_d1 hg_d2 hε.le (T + t₀ + σ)
      (hγ_half (T + t₀ + σ)) (hw_props t₀ σ hσ).2.1 (hw_props t₀ σ hσ).2.2.2.2.1
    have hp₀_add : p₀ + (u_h (T + σ) - p₀) = u_h (T + σ) := add_sub_cancel _ _
    rw [hp₀_add] at hdot_raw
    have hexp1 : Real.exp (-α * σ) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hσ)
    have h_partA : M_H * ‖w t₀ σ‖ * ‖γ (T + t₀ + σ) - p₀‖ +
        M_H * ‖w t₀ σ - (u_h (T + σ) - p₀)‖ + ε * M_g * ‖w t₀ σ‖ ≤
        (M_H * C_s * C_γ + M_H * C_s + M_g * C_s) * ε * Real.exp (-α * σ) := by
      have ha1 : M_H * ‖w t₀ σ‖ * ‖γ (T + t₀ + σ) - p₀‖ ≤
          M_H * C_s * C_γ * ε * Real.exp (-α * σ) := by
        calc M_H * ‖w t₀ σ‖ * ‖γ (T + t₀ + σ) - p₀‖
            ≤ M_H * (C_s * Real.exp (-α * σ)) * (C_γ * ε) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hw_props t₀ σ hσ).1 hMH_pos.le)
                (hγ_bd _) (norm_nonneg _) (by positivity)
          _ = M_H * C_s * C_γ * ε * Real.exp (-α * σ) := by ring
      have ha2 : M_H * ‖w t₀ σ - (u_h (T + σ) - p₀)‖ ≤
          M_H * C_s * ε * Real.exp (-α * σ) :=
        (mul_le_mul_of_nonneg_left (hw_props t₀ σ hσ).2.2.1 hMH_pos.le).trans_eq (by ring)
      have ha3 : ε * M_g * ‖w t₀ σ‖ ≤ M_g * C_s * ε * Real.exp (-α * σ) :=
        (mul_le_mul_of_nonneg_left (hw_props t₀ σ hσ).1
          (mul_nonneg hε.le hMg)).trans_eq (by ring)
      exact (add_le_add (add_le_add ha1 ha2) ha3).trans_eq (by ring)
    have h_partB : (‖γ (T + t₀ + σ) - p₀‖ + ‖w t₀ σ - (u_h (T + σ) - p₀)‖) *
        ‖X_H (u_h (T + σ))‖ ≤ (C_γ + C_s) * C_hom * ε * Real.exp (-α * σ) := by
      have hb1 : ‖γ (T + t₀ + σ) - p₀‖ + ‖w t₀ σ - (u_h (T + σ) - p₀)‖ ≤
          (C_γ + C_s) * ε := by
        have hw_c : ‖w t₀ σ - (u_h (T + σ) - p₀)‖ ≤ C_s * ε :=
          ((hw_props t₀ σ hσ).2.2.1.trans
            (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hCs.le hε.le))).trans_eq (mul_one _)
        exact (add_le_add (hγ_bd _) hw_c).trans_eq (by ring)
      have hb2 : ‖X_H (u_h (T + σ))‖ ≤ C_hom * Real.exp (-α * σ) := by
        have hx := hhom_X (T + σ)
        rw [abs_of_nonneg (by linarith)] at hx
        exact hx.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2
            (mul_le_mul_of_nonpos_left (by linarith : σ ≤ T + σ) (neg_nonpos.2 hα.le)))
          hChom_pos.le)
      exact (mul_le_mul hb1 hb2 (norm_nonneg _)
        (mul_nonneg (add_nonneg hCγ.le hCs.le) hε.le)).trans_eq (by ring)
    have ht2 : |melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ) (0, dot_w σ) -
        melnikovCouplingDeriv H g (T + t₀ + σ, u_h (T + σ)) (0, X_H (u_h (T + σ)))| ≤
        (2 * M_H * M_g * (M_H * C_s * C_γ + M_H * C_s + M_g * C_s) +
          4 * M_H * M_g * (C_γ + C_s) * C_hom) * ε * Real.exp (-α * σ) := by
      calc |melnikovCouplingDeriv H g (T + t₀ + σ, γ (T + t₀ + σ) + w t₀ σ) (0, dot_w σ) -
              melnikovCouplingDeriv H g (T + t₀ + σ, u_h (T + σ)) (0, X_H (u_h (T + σ)))|
          ≤ 2 * M_H * M_g * ((M_H * C_s * C_γ + M_H * C_s + M_g * C_s) * ε * Real.exp (-α * σ)) +
              4 * M_H * M_g * ((C_γ + C_s) * C_hom * ε * Real.exp (-α * σ)) :=
            (hdot_raw.trans_eq (by
              dsimp only [X_H]
              ring)).trans (add_le_add
              (mul_le_mul_of_nonneg_left h_partA
                (mul_nonneg (mul_nonneg zero_le_two hMH_pos.le) hMg))
              (mul_le_mul_of_nonneg_left h_partB
                (mul_nonneg (mul_nonneg (by norm_num) hMH_pos.le) hMg)))
        _ = (2 * M_H * M_g * (M_H * C_s * C_γ + M_H * C_s + M_g * C_s) +
              4 * M_H * M_g * (C_γ + C_s) * C_hom) * ε * Real.exp (-α * σ) := by ring
    refine ((abs_sub _ _).trans (add_le_add ht1 ht2)).trans_eq ?_
    dsimp only [K_rem]
    ring
  obtain ⟨hrem_int, hrem_int_bd⟩ := integrableOn_Ici_of_abs_le_exp (f := rem) hα
    (mul_nonneg hKrem_nn hε.le) (hq_τ_cont.sub hq_σ_cont) hrem_bd
  have hq_σ_int : IntegrableOn q_σ (Ici 0) := by
    have heq : q_σ = fun σ ↦ q_τ t₀ σ - rem σ := by
      funext σ
      dsimp only [rem]
      ring
    rw [heq]
    exact hparam.1.sub hrem_int
  have hhtl_tend : Tendsto (h_tl t₀) atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_exp hα (h_tl_abs t₀)
  have hq_σ_val := integral_Ici_of_hasDerivWithinAt_tendsto_zero h_tl_σ_deriv hq_σ_int hhtl_tend
  have hq_τ_split : (∫ σ in Ici (0 : ℝ), q_τ t₀ σ) =
      -h_tl t₀ 0 + ∫ σ in Ici (0 : ℝ), rem σ := by
    have heq : ∀ σ, q_τ t₀ σ = q_σ σ + rem σ := fun σ ↦ by
      dsimp only [rem]
      ring
    simp_rw [heq]
    rw [integral_add hq_σ_int hrem_int, hq_σ_val]
  rw [hq_τ_split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  dsimp only [h_tl]
  rw [add_zero, add_zero]
  refine add_le_add le_rfl (hrem_int_bd.trans_eq ?_)
  dsimp only [K_rem]
  ring

end ForwardHalfMelnikov


end Dynamics
