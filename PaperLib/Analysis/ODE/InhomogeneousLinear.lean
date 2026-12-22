/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Inhomogeneous Linear Carathéodory ODEs, Duhamel Formula, and Strongly Integrable Propagators

Develops the variation-of-constants (Duhamel) representation and Coppel--Lozinskii norm bounds
for inhomogeneous $L^1$-Carathéodory linear systems $z'(t) = A(t) z(t) + g(t)$ on real Banach
spaces, both for operator-norm $L^1$ generators (`ODE.l1LinearPropagator`) and for **strongly
integrable** bounded linear generators (`ODE.strongLinearPropagator`) requiring only pointwise
strong measurability $t \mapsto A(t) x$ together with an integrable operator-norm dominating
weight $k \in L^1$, without operator-norm measurability of $A$.

## Main declarations

* `ODE.IsStronglyIntegrableLinearOn`, `ODE.isStronglyIntegrableLinearOn_def`,
  `ODE.isStronglyIntegrableLinearOn_iff`,
  `ODE.isStronglyIntegrableLinearOn_of_aestronglyMeasurable`,
  `ODE.IsStronglyIntegrableLinearOn.mono`, `ODE.IsStronglyIntegrableLinearOn.reverse`,
  `ODE.IsStronglyIntegrableLinearOn.isCaratheodoryLipschitzOn_apply`,
  `ODE.IsStronglyIntegrableLinearOn.isCaratheodoryLipschitzOn`.
* `ODE.strongLinearPropagator`, `ODE.strongLinearPropagator_self`,
  `ODE.strongLinearPropagator_apply_eq_add_intervalIntegral`,
  `ODE.strongLinearPropagator_apply_eq_add_intervalIntegral_of_le`,
  `ODE.continuousOn_strongLinearPropagator_apply`,
  `ODE.continuousOn_strongLinearPropagator_right_apply`,
  `ODE.continuousOn_strongLinearPropagator_prod_apply`,
  `ODE.absolutelyContinuousOnInterval_strongLinearPropagator_apply`,
  `ODE.ae_hasDerivAt_strongLinearPropagator_apply`,
  `ODE.eq_strongLinearPropagator_apply`,
  `ODE.eq_strongLinearPropagator_apply_of_ae_hasDerivAt`,
  `ODE.strongLinearPropagator_comp`, `ODE.strongLinearPropagator_comp_swap`,
  `ODE.isUnit_strongLinearPropagator`,
  `ODE.norm_strongLinearPropagator_le_exp_integral_bound`,
  `ODE.l1LinearPropagator_eq_strongLinearPropagator`.
* `ODE.norm_le_mul_exp_integral_of_logNorm_le`,
  `ODE.norm_strongLinearPropagator_le_exp_integral`.
* `ODE.eq_strongLinearPropagator_add_intervalIntegral`,
  `ODE.eq_strongLinearPropagator_add_intervalIntegral_of_ae_hasDerivAt`,
  `ODE.norm_strongLinearPropagator_duhamel_le`,
  `ODE.norm_strongLinearPropagator_duhamel_le_of_ae_hasDerivAt`.
* `ODE.l1LinearPropagator_duhamel`,
  `ODE.l1LinearPropagator_duhamel_of_eq_add_intervalIntegral`,
  `ODE.norm_l1LinearPropagator_duhamel_le`,
  `ODE.norm_l1LinearPropagator_duhamel_le_of_eq_add_intervalIntegral`.
* `ODE.l1LinearPropagator_duhamel_neg_id_one`,
  `ODE.strongLinearPropagator_indicator_duhamel`,
  `ODE.isStronglyIntegrableLinearOn_lpSingle_not_aestronglyMeasurable`.

## References

* Yacov Satin, Rostislav Razumchik, Alexander Zeifman, Ivan Kovalev, *Upper bound on the rate of
  convergence and truncation bound for nonhomogeneous birth and death processes on
  $\mathbb{Z}$*, arXiv:2110.02191 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ODE

section Helpers

private lemma measurePreserving_sub_left_restrict_Icc (a b : ℝ) :
    MeasurePreserving (fun s ↦ a + b - s)
      (volume.restrict (Icc a b)) (volume.restrict (Icc a b)) := by
  have hpre : (fun s ↦ a + b - s) ⁻¹' Icc a b = Icc a b := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)).restrict_preimage
    (s := Icc a b) measurableSet_Icc
  rwa [hpre] at hmp

private lemma mapsTo_sub_left_Icc (a b : ℝ) : MapsTo (fun r ↦ a + b - r) (Icc a b) (Icc a b) :=
  fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Icc a b)) (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
    IntervalIntegrable g volume c d :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr (hg.mono_set (Icc_subset_Icc hc.1 hd.2))

private lemma intervalIntegrable_of_integrableOn_Icc_any {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b c d : ℝ} (hg : IntegrableOn g (Icc a b))
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) : IntervalIntegrable g volume c d := by
  rcases le_total c d with hcd | hdc
  · exact intervalIntegrable_of_integrableOn_Icc hg hc hd hcd
  · exact (intervalIntegrable_of_integrableOn_Icc hg hd hc hdc).symm

private lemma aestronglyMeasurable_clm_apply {Ω E F : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Ω → E →L[ℝ] F} {φ : Ω → E}
    (hT : ∀ x : E, AEStronglyMeasurable (fun ω ↦ T ω x) μ)
    (hφ : AEStronglyMeasurable φ μ) : AEStronglyMeasurable (fun ω ↦ T ω (φ ω)) μ := by
  have hstep (s : SimpleFunc Ω E) : AEStronglyMeasurable (fun ω ↦ T ω (s ω)) μ := by
    have heq : (fun ω ↦ T ω (s ω)) = fun ω ↦
        ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun ω ↦ T ω y) ω := by
      ext ω; exact Eq.symm ((Finset.sum_eq_single (s ω)
        (fun y _ hy ↦ by simp [Set.indicator_of_notMem, Ne.symm hy])
        (fun hnot ↦ absurd (s.mem_range_self ω) hnot)).trans (by simp))
    rw [heq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun y _ ↦
      (hT y).indicator (s.measurableSet_fiber y)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ hstep (hφ.stronglyMeasurable_mk.approx n)) ?_
  filter_upwards [hφ.ae_eq_mk] with ω hω
  rw [hω]
  exact (T ω).continuous.continuousAt.tendsto.comp (hφ.stronglyMeasurable_mk.tendsto_approx ω)

end Helpers

/-! ### Strongly integrable linear generators -/

section StronglyIntegrable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear time-dependent operator family `A : ℝ → E →L[ℝ] E` is **strongly integrable** on
`[a, b]` with dominating weight `k : ℝ → ℝ` if `a ≤ b`, `k ∈ L¹([a, b])` is a.e. nonnegative,
every orbit map `t ↦ A t x` is a.e. strongly measurable on `[a, b]`, and `‖A t‖ ≤ k t` a.e.
on `[a, b]`. Unlike `AEStronglyMeasurable A`, this requires no operator-norm measurability. -/
def IsStronglyIntegrableLinearOn (A : ℝ → E →L[ℝ] E) (a b : ℝ) (k : ℝ → ℝ) : Prop :=
  a ≤ b ∧ IntegrableOn k (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) ∧
    (∀ x : E, AEStronglyMeasurable (fun t ↦ A t x) (volume.restrict (Icc a b))) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ k t)

/-- Definitional unfolding of `ODE.IsStronglyIntegrableLinearOn`. -/
theorem isStronglyIntegrableLinearOn_def (A : ℝ → E →L[ℝ] E) (a b : ℝ) (k : ℝ → ℝ) :
    IsStronglyIntegrableLinearOn A a b k =
      (a ≤ b ∧ IntegrableOn k (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) ∧
        (∀ x : E, AEStronglyMeasurable (fun t ↦ A t x) (volume.restrict (Icc a b))) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ k t)) := by rfl

/-- Characterization of `ODE.IsStronglyIntegrableLinearOn`. -/
theorem isStronglyIntegrableLinearOn_iff (A : ℝ → E →L[ℝ] E) (a b : ℝ) (k : ℝ → ℝ) :
    IsStronglyIntegrableLinearOn A a b k ↔
      a ≤ b ∧ IntegrableOn k (Icc a b) ∧ (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t) ∧
        (∀ x : E, AEStronglyMeasurable (fun t ↦ A t x) (volume.restrict (Icc a b))) ∧
        (∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ k t) := Iff.rfl

section Accessors
variable {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}

/-- Endpoint order `a ≤ b` from `ODE.IsStronglyIntegrableLinearOn`. -/
theorem IsStronglyIntegrableLinearOn.le (hA : IsStronglyIntegrableLinearOn A a b k) : a ≤ b :=
  hA.1

/-- Integrability of the dominating weight `k` on `[a, b]`. -/
theorem IsStronglyIntegrableLinearOn.integrableOn_bound
    (hA : IsStronglyIntegrableLinearOn A a b k) : IntegrableOn k (Icc a b) := hA.2.1

/-- Almost-everywhere nonnegativity of the dominating weight `k` on `[a, b]`. -/
theorem IsStronglyIntegrableLinearOn.ae_nonneg (hA : IsStronglyIntegrableLinearOn A a b k) :
    ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t := hA.2.2.1

/-- Pointwise strong measurability of `t ↦ A t x` on `[a, b]`. -/
theorem IsStronglyIntegrableLinearOn.aestronglyMeasurable_apply
    (hA : IsStronglyIntegrableLinearOn A a b k) (x : E) :
    AEStronglyMeasurable (fun t ↦ A t x) (volume.restrict (Icc a b)) := hA.2.2.2.1 x

/-- Almost-everywhere operator-norm bound `‖A t‖ ≤ k t` on `[a, b]`. -/
theorem IsStronglyIntegrableLinearOn.ae_opNorm_le
    (hA : IsStronglyIntegrableLinearOn A a b k) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ‖A t‖ ≤ k t := hA.2.2.2.2

/-- Restriction of `ODE.IsStronglyIntegrableLinearOn` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsStronglyIntegrableLinearOn.mono (hA : IsStronglyIntegrableLinearOn A a b k)
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) :
    IsStronglyIntegrableLinearOn A c d k :=
  ⟨hcd, hA.integrableOn_bound.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hA.ae_nonneg,
    fun x ↦ (hA.aestronglyMeasurable_apply x).mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hA.ae_opNorm_le⟩

/-- Time-reversal invariance of `ODE.IsStronglyIntegrableLinearOn`. -/
theorem IsStronglyIntegrableLinearOn.reverse (hA : IsStronglyIntegrableLinearOn A a b k) :
    IsStronglyIntegrableLinearOn (fun s ↦ -A (a + b - s)) a b (fun s ↦ k (a + b - s)) := by
  have hmp := measurePreserving_sub_left_restrict_Icc a b
  refine ⟨hA.le, hmp.integrable_comp_of_integrable hA.integrableOn_bound,
    hmp.quasiMeasurePreserving.ae hA.ae_nonneg,
    fun x ↦ ((hA.aestronglyMeasurable_apply x).comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).neg, ?_⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hA.ae_opNorm_le] with s hs
  simpa only [norm_neg] using hs

/-- An affine vector field `(t, x) ↦ A t x + g t` with `A` strongly integrable and
`g ∈ L¹([a, b], E)` is $L^1$-Carathéodory-Lipschitz on `[a, b]` with weight `k`. -/
theorem IsStronglyIntegrableLinearOn.isCaratheodoryLipschitzOn_apply
    (hA : IsStronglyIntegrableLinearOn A a b k) {g : ℝ → E} (hg : IntegrableOn g (Icc a b)) :
    IsCaratheodoryLipschitzOn (fun t x ↦ A t x + g t) a b k := by
  refine ⟨hA.le, hA.integrableOn_bound, hA.ae_nonneg,
    fun x ↦ (hA.aestronglyMeasurable_apply x).add hg.aestronglyMeasurable,
    by simpa only [map_zero, zero_add] using hg, ?_⟩
  filter_upwards [hA.ae_opNorm_le] with t ht x y
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact ((A t).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Homogeneous vector field `(t, x) ↦ A t x` is $L^1$-Carathéodory-Lipschitz with weight `k`. -/
theorem IsStronglyIntegrableLinearOn.isCaratheodoryLipschitzOn
    (hA : IsStronglyIntegrableLinearOn A a b k) :
    IsCaratheodoryLipschitzOn (fun t x ↦ A t x) a b k := by
  simpa only [add_zero] using hA.isCaratheodoryLipschitzOn_apply (integrableOn_zero (μ := volume))

end Accessors

/-- Every operator-norm $L^1$ family on `[a, b]` is strongly integrable with weight `‖A ·‖`. -/
theorem isStronglyIntegrableLinearOn_of_aestronglyMeasurable {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b)) :
    IsStronglyIntegrableLinearOn A a b (fun t ↦ ‖A t‖) :=
  ⟨hab, hAnorm, Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun x ↦ (ContinuousLinearMap.apply ℝ E x).continuous.comp_aestronglyMeasurable hA,
    Eventually.of_forall fun _ ↦ le_rfl⟩

end StronglyIntegrable

/-! ### Strongly integrable two-time linear propagator -/

section StrongLinearPropagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma linear_forwardSol_add {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) (x y : E) :
    ∀ r ∈ Icc a b, hA.isCaratheodoryLipschitzOn.forwardSol (x + y) r =
      hA.isCaratheodoryLipschitzOn.forwardSol x r +
        hA.isCaratheodoryLipschitzOn.forwardSol y r := by
  let hf := hA.isCaratheodoryLipschitzOn
  let z : ℝ → E := fun r ↦ hf.forwardSol x r + hf.forwardSol y r
  have hz_cont := (hf.continuousOn_forwardSol x).add (hf.continuousOn_forwardSol y)
  have hx_int := hf.integrableOn_comp (hf.continuousOn_forwardSol x)
  have hy_int := hf.integrableOn_comp (hf.continuousOn_forwardSol y)
  have hz_eq : ∀ r ∈ Icc a b, z r = (x + y) + ∫ τ in a..r, A τ (z τ) := fun r hr ↦ by
    have hix := intervalIntegrable_of_integrableOn_Icc hx_int (left_mem_Icc.mpr hA.le) hr hr.1
    have hiy := intervalIntegrable_of_integrableOn_Icc hy_int (left_mem_Icc.mpr hA.le) hr hr.1
    dsimp only [z]
    rw [hf.forwardSol_eq_add_intervalIntegral x r hr,
      hf.forwardSol_eq_add_intervalIntegral y r hr]
    simp_rw [map_add]; rw [intervalIntegral.integral_add hix hiy]; abel
  intro r hr
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz_eq hr).symm

private lemma linear_forwardSol_smul {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) (c : ℝ) (x : E) :
    ∀ r ∈ Icc a b, hA.isCaratheodoryLipschitzOn.forwardSol (c • x) r =
      c • hA.isCaratheodoryLipschitzOn.forwardSol x r := by
  let hf := hA.isCaratheodoryLipschitzOn
  let z : ℝ → E := fun r ↦ c • hf.forwardSol x r
  have hz_cont : ContinuousOn z (Icc a b) :=
    continuousOn_const.smul (hf.continuousOn_forwardSol x)
  have hz_eq : ∀ r ∈ Icc a b, z r = c • x + ∫ τ in a..r, A τ (z τ) := fun r hr ↦ by
    dsimp only [z]
    rw [hf.forwardSol_eq_add_intervalIntegral x r hr]
    simp_rw [map_smul]; rw [intervalIntegral.integral_smul, smul_add]
  intro r hr
  exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz_eq hr).symm

private lemma linear_forwardSol_norm_le {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) (x : E) :
    ∀ r ∈ Icc a b, ‖hA.isCaratheodoryLipschitzOn.forwardSol x r‖ ≤
      Real.exp (∫ τ in a..b, k τ) * ‖x‖ := by
  let hf := hA.isCaratheodoryLipschitzOn
  have hzero_int : IntegrableOn (fun τ ↦ A τ (0 : E)) (Icc a b) := by
    simpa only [map_zero] using integrableOn_zero
  have hbd := norm_sub_le_of_eq_add_intervalIntegral hf (hf.continuousOn_forwardSol x)
    continuousOn_const hzero_int
    (fun r hr ↦ by rw [hf.forwardSol_initial]; exact hf.forwardSol_eq_add_intervalIntegral x r hr)
    (fun r _ ↦ by simp)
  intro r hr
  have h1 := hbd r hr
  simp only [hf.forwardSol_initial, sub_zero, sub_self, norm_zero, intervalIntegral.integral_zero,
    add_zero] at h1
  have hmono : (∫ τ in a..r, k τ) ≤ ∫ τ in a..b, k τ :=
    intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hA.ae_nonneg)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hA.le).mpr hA.integrableOn_bound)
  exact h1.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmono)
    (norm_nonneg _)).trans_eq (mul_comm _ _))

private noncomputable def strongForwardCLM {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) (r : ℝ) (hr : r ∈ Icc a b) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ hA.isCaratheodoryLipschitzOn.forwardSol x r
      map_add' := fun x y ↦ linear_forwardSol_add hA x y r hr
      map_smul' := fun c x ↦ linear_forwardSol_smul hA c x r hr }
    (Real.exp (∫ τ in a..b, k τ))
    fun x ↦ linear_forwardSol_norm_le hA x r hr

private lemma strongForwardCLM_apply {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) {r : ℝ} (hr : r ∈ Icc a b) (x : E) :
    strongForwardCLM hA r hr x = hA.isCaratheodoryLipschitzOn.forwardSol x r := by rfl

private noncomputable def strongBackwardCLM {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) (r : ℝ) (hr : r ∈ Icc a b) : E →L[ℝ] E :=
  strongForwardCLM hA.reverse (a + b - r) (mapsTo_sub_left_Icc a b hr)

private lemma strongBackwardCLM_apply {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) {r : ℝ} (hr : r ∈ Icc a b) (x : E) :
    strongBackwardCLM hA r hr x = hA.isCaratheodoryLipschitzOn.backwardSol x r := by
  let hf_rev := hA.reverse.isCaratheodoryLipschitzOn
  let p : ℝ → E := fun τ ↦ hf_rev.forwardSol x (a + b - τ)
  have hp_cont : ContinuousOn p (Icc a b) :=
    (hf_rev.continuousOn_forwardSol x).comp
      (continuous_const.sub continuous_id).continuousOn (mapsTo_sub_left_Icc a b)
  have hp_eq : ∀ τ ∈ Icc a b, p τ = x - ∫ s in τ..b, A s (p s) := fun τ hτ ↦ by
    have hfwd := hf_rev.forwardSol_eq_add_intervalIntegral x (a + b - τ)
      (mapsTo_sub_left_Icc a b hτ)
    have hcomp : (∫ s in a..(a + b - τ), (-A (a + b - s)) (hf_rev.forwardSol x s)) =
        -∫ u in τ..b, A u (p u) := by
      simp_rw [neg_apply]
      rw [intervalIntegral.integral_neg]; congr 1
      simpa only [p, sub_sub_cancel, add_sub_cancel_left] using
        intervalIntegral.integral_comp_sub_left
          (fun u ↦ A u (hf_rev.forwardSol x (a + b - u))) (a + b) (a := a) (b := a + b - τ)
    change hf_rev.forwardSol x (a + b - τ) = _
    rw [hfwd, hcomp, sub_eq_add_neg]
  exact hA.isCaratheodoryLipschitzOn.eqOn_backwardSol_of_eq_sub_intervalIntegral hp_cont hp_eq hr

/-- The **two-time strongly integrable linear propagator** `ODE.strongLinearPropagator A t s`
in `E →L[ℝ] E`, constructed from the unique Carathéodory orbit solutions of `x' = A(t) x`
under only pointwise strong measurability `∀ x, AEStronglyMeasurable (fun t ↦ A t x)` and an
integrable operator-norm dominating weight `k` on `uIcc s t` (defaulting to `1` outside
strong integrability). -/
noncomputable def strongLinearPropagator (A : ℝ → E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E := by
  classical
  exact
    if h : ∃ k, IsStronglyIntegrableLinearOn A (min s t) (max s t) k then
      if hst : s < t then
        strongForwardCLM h.choose_spec t ⟨min_le_right s t, le_max_right s t⟩
      else if hts : t < s then
        strongBackwardCLM h.choose_spec t ⟨min_le_right s t, le_max_right s t⟩
      else 1
    else 1

@[simp, grind =]
theorem strongLinearPropagator_self (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    strongLinearPropagator A t t = 1 := by
  simp [strongLinearPropagator]

private lemma strongLinearPropagator_eq_sol_on_Icc {A : ℝ → E →L[ℝ] E} {a b : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) :
    (∀ r ∈ Icc a b, ∀ x : E, strongLinearPropagator A r a x =
      hA.isCaratheodoryLipschitzOn.forwardSol x r) ∧
    (∀ r ∈ Icc a b, ∀ x : E, strongLinearPropagator A r b x =
      hA.isCaratheodoryLipschitzOn.backwardSol x r) := by
  let hf := hA.isCaratheodoryLipschitzOn
  refine ⟨fun r hr x ↦ ?_, fun r hr x ↦ ?_⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | har
    · rw [strongLinearPropagator_self, one_apply_eq_self, hf.forwardSol_initial]
    · have hsub : Icc (min a r) (max a r) ⊆ Icc a b := by
        rw [min_eq_left har.le, max_eq_right har.le]; exact Icc_subset_Icc_right hr.2
      have hex : ∃ k', IsStronglyIntegrableLinearOn A (min a r) (max a r) k' :=
        ⟨k, hA.mono min_le_max hsub⟩
      have hp : strongLinearPropagator A r a x =
          hex.choose_spec.isCaratheodoryLipschitzOn.forwardSol x r := by
        dsimp only [strongLinearPropagator]
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true har)]
        rfl
      refine hp.trans
        (hex.choose_spec.isCaratheodoryLipschitzOn.eqOn_forwardSol_of_eq_add_intervalIntegral
          ((hf.continuousOn_forwardSol x).mono hsub)
          (fun τ hτ ↦ by
            rw [min_eq_left har.le]; exact hf.forwardSol_eq_add_intervalIntegral x τ (hsub hτ))
          ⟨min_le_right a r, le_max_right a r⟩).symm
  · rcases eq_or_lt_of_le hr.2 with rfl | hrb
    · rw [strongLinearPropagator_self, one_apply_eq_self, hf.backwardSol_terminal]
    · have hsub : Icc (min b r) (max b r) ⊆ Icc a b := by
        rw [min_eq_right hrb.le, max_eq_left hrb.le]; exact Icc_subset_Icc_left hr.1
      have hex : ∃ k', IsStronglyIntegrableLinearOn A (min b r) (max b r) k' :=
        ⟨k, hA.mono min_le_max hsub⟩
      have hp : strongLinearPropagator A r b x =
          hex.choose_spec.isCaratheodoryLipschitzOn.backwardSol x r := by
        dsimp only [strongLinearPropagator]
        rw [dite_eq_left_of_eq_true (eq_true hex),
          dite_eq_right_of_eq_false (eq_false (not_lt.mpr hrb.le)),
          dite_eq_left_of_eq_true (eq_true hrb)]
        exact strongBackwardCLM_apply _ _ _
      refine hp.trans
        (hex.choose_spec.isCaratheodoryLipschitzOn.eqOn_backwardSol_of_eq_sub_intervalIntegral
          ((hf.continuousOn_backwardSol x).mono hsub)
          (fun τ hτ ↦ by
            rw [max_eq_left hrb.le]; exact hf.backwardSol_eq_sub_intervalIntegral x τ (hsub hτ))
          ⟨min_le_right b r, le_max_right b r⟩).symm

private lemma continuousOn_and_integral_strongLinearPropagator_Icc {A : ℝ → E →L[ℝ] E}
    {a b s : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (hs : s ∈ Icc a b)
    (x : E) :
    ContinuousOn (fun r ↦ strongLinearPropagator A r s x) (Icc a b) ∧
      ∀ r ∈ Icc a b, strongLinearPropagator A r s x =
        x + ∫ τ in s..r, A τ (strongLinearPropagator A τ s x) := by
  have hA_L := hA.mono hs.1 (Icc_subset_Icc_right hs.2)
  have hA_R := hA.mono hs.2 (Icc_subset_Icc_left hs.1)
  let hf_L := hA_L.isCaratheodoryLipschitzOn
  let hf_R := hA_R.isCaratheodoryLipschitzOn
  have heq_L := (strongLinearPropagator_eq_sol_on_Icc hA_L).2
  have heq_R := (strongLinearPropagator_eq_sol_on_Icc hA_R).1
  refine ⟨by rw [(Icc_union_Icc_eq_Icc hs.1 hs.2).symm]
             exact ((hf_L.continuousOn_backwardSol x).congr
               fun r hr ↦ heq_L r hr x).union_of_isClosed
               ((hf_R.continuousOn_forwardSol x).congr fun r hr ↦ heq_R r hr x)
               isClosed_Icc isClosed_Icc,
    fun r hr ↦ ?_⟩
  rcases le_total s r with hsr | hrs
  · rw [heq_R r ⟨hsr, hr.2⟩ x, hf_R.forwardSol_eq_add_intervalIntegral x r ⟨hsr, hr.2⟩]
    congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hsr] at hτ; rw [heq_R τ ⟨hτ.1.le, hτ.2.trans hr.2⟩ x])
  · rw [heq_L r ⟨hr.1, hrs⟩ x, hf_L.backwardSol_eq_sub_intervalIntegral x r ⟨hr.1, hrs⟩,
      intervalIntegral.integral_symm r s, sub_eq_add_neg]
    congr 2
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le hrs] at hτ; rw [heq_L τ ⟨hr.1.trans hτ.1.le, hτ.2⟩ x])

private lemma strongLinearPropagator_ac_and_deriv_Icc {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (hs : s ∈ Icc a b) (x : E) :
    AbsolutelyContinuousOnInterval (fun r ↦ strongLinearPropagator A r s x) a b ∧
      ∀ᵐ r ∂volume.restrict (Icc a b),
        HasDerivAt (fun τ ↦ strongLinearPropagator A τ s x)
          (A r (strongLinearPropagator A r s x)) r := by
  obtain ⟨hcont, hint_eq⟩ := continuousOn_and_integral_strongLinearPropagator_Icc hA hs x
  have hAz_int := hA.isCaratheodoryLipschitzOn.integrableOn_comp hcont
  refine (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hA.le
    hAz_int).mpr fun r hr ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc_any hAz_int (left_mem_Icc.mpr hA.le) hs)
    (intervalIntegrable_of_integrableOn_Icc_any hAz_int hs hr)
  rw [hint_eq r hr, hint_eq a (left_mem_Icc.mpr hA.le), ← hadj,
    intervalIntegral.integral_symm s a]
  abel

/-- **Volterra integral equation for `ODE.strongLinearPropagator` orbits on `[a, b]`.** -/
theorem strongLinearPropagator_apply_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (hs : s ∈ Icc a b) (x : E) :
    ∀ r ∈ Icc a b, strongLinearPropagator A r s x =
      x + ∫ τ in s..r, A τ (strongLinearPropagator A τ s x) :=
  (continuousOn_and_integral_strongLinearPropagator_Icc hA hs x).2

/-- **Forward Volterra integral equation** for `ODE.strongLinearPropagator` on `[s, t]`. -/
theorem strongLinearPropagator_apply_eq_add_intervalIntegral_of_le {A : ℝ → E →L[ℝ] E}
    {s t : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A s t k) (x : E) :
    strongLinearPropagator A t s x =
      x + ∫ τ in s..t, A τ (strongLinearPropagator A τ s x) :=
  strongLinearPropagator_apply_eq_add_intervalIntegral hA (left_mem_Icc.mpr hA.le) x t
    (right_mem_Icc.mpr hA.le)

/-- **Continuity in the target time** `r ↦ ODE.strongLinearPropagator A r s x` on `[a, b]`. -/
theorem continuousOn_strongLinearPropagator_apply {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (hs : s ∈ Icc a b) (x : E) :
    ContinuousOn (fun r ↦ strongLinearPropagator A r s x) (Icc a b) :=
  (continuousOn_and_integral_strongLinearPropagator_Icc hA hs x).1

/-- **Absolute continuity** of `r ↦ ODE.strongLinearPropagator A r s x` on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_strongLinearPropagator_apply {A : ℝ → E →L[ℝ] E}
    {a b s : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (hs : s ∈ Icc a b)
    (x : E) :
    AbsolutelyContinuousOnInterval (fun r ↦ strongLinearPropagator A r s x) a b :=
  (strongLinearPropagator_ac_and_deriv_Icc hA hs x).1

/-- **Almost-everywhere ODE** for `r ↦ ODE.strongLinearPropagator A r s x` on `[a, b]`. -/
theorem ae_hasDerivAt_strongLinearPropagator_apply {A : ℝ → E →L[ℝ] E} {a b s : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (hs : s ∈ Icc a b) (x : E) :
    ∀ᵐ r ∂volume.restrict (Icc a b),
      HasDerivAt (fun τ ↦ strongLinearPropagator A τ s x)
        (A r (strongLinearPropagator A r s x)) r :=
  (strongLinearPropagator_ac_and_deriv_Icc hA hs x).2

/-- **Fundamental solution representation (integral form)** for `ODE.strongLinearPropagator`
on `uIcc s t`. -/
theorem eq_strongLinearPropagator_apply {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {s t : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A (min s t) (max s t) k)
    (hz_cont : ContinuousOn z (uIcc s t))
    (hz_int : ∀ r ∈ uIcc s t, z r = z s + ∫ τ in s..r, A τ (z τ)) :
    z t = strongLinearPropagator A t s (z s) := by
  have hw_cont := continuousOn_strongLinearPropagator_apply hA left_mem_uIcc (z s)
  have hw_int := strongLinearPropagator_apply_eq_add_intervalIntegral hA left_mem_uIcc (z s)
  rcases le_total s t with hst | hts
  · have hA_st : IsStronglyIntegrableLinearOn A s t k := by
      simpa only [min_eq_left hst, max_eq_right hst] using hA
    rw [uIcc_of_le hst] at hz_cont hz_int
    rw [min_eq_left hst, max_eq_right hst] at hw_cont hw_int
    let hf := hA_st.isCaratheodoryLipschitzOn
    exact (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont hz_int ⟨hst, le_rfl⟩).trans
      (hf.eqOn_forwardSol_of_eq_add_intervalIntegral hw_cont hw_int ⟨hst, le_rfl⟩).symm
  · have hA_ts : IsStronglyIntegrableLinearOn A t s k := by
      simpa only [min_eq_right hts, max_eq_left hts] using hA
    rw [uIcc_of_ge hts] at hz_cont hz_int
    rw [min_eq_right hts, max_eq_left hts] at hw_cont hw_int
    let hf := hA_ts.isCaratheodoryLipschitzOn
    have hflip : ∀ {y : ℝ → E}, (∀ r ∈ Icc t s, y r = z s + ∫ τ in s..r, A τ (y τ)) →
        ∀ r ∈ Icc t s, y r = z s - ∫ τ in r..s, A τ (y τ) := fun hy r hr ↦ by
      rw [hy r hr, intervalIntegral.integral_symm r s, sub_eq_add_neg]
    exact (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := z s) hz_cont
      (hflip hz_int) ⟨le_rfl, hts⟩).trans
      (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := z s) hw_cont
        (hflip hw_int) ⟨le_rfl, hts⟩).symm

/-- **Fundamental solution representation (AC + a.e. derivative form)** for
`ODE.strongLinearPropagator` on `uIcc s t`. -/
theorem eq_strongLinearPropagator_apply_of_ae_hasDerivAt {A : ℝ → E →L[ℝ] E} {z : ℝ → E}
    {s t : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A (min s t) (max s t) k)
    (hz_ac : AbsolutelyContinuousOnInterval z s t)
    (hz_deriv : ∀ᵐ τ ∂volume.restrict (uIcc s t), HasDerivAt z (A τ (z τ)) τ) :
    z t = strongLinearPropagator A t s (z s) := by
  have hz_cont := hz_ac.continuousOn
  have hAz_int := hA.isCaratheodoryLipschitzOn.integrableOn_comp hz_cont
  refine eq_strongLinearPropagator_apply hA hz_cont ?_
  rcases le_total s t with hst | hts
  · rw [uIcc_of_le hst] at hz_deriv ⊢
    exact (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hst
      (by simpa only [min_eq_left hst, max_eq_right hst] using hAz_int)).mp ⟨hz_ac, hz_deriv⟩
  · rw [uIcc_of_ge hts] at hz_deriv ⊢
    have hback :=
      (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right hts
        (by simpa only [min_eq_right hts, max_eq_left hts] using hAz_int)).mp
          ⟨hz_ac.mono (by rw [uIcc_comm]), hz_deriv⟩
    intro r hr; rw [hback r hr, intervalIntegral.integral_symm s r]; abel

/-- **Cocycle (Chapman--Kolmogorov) identity** for `ODE.strongLinearPropagator` on `[a, b]`. -/
theorem strongLinearPropagator_comp {A : ℝ → E →L[ℝ] E} {a b r s t : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k)
    (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    strongLinearPropagator A t s ∘L strongLinearPropagator A s r =
      strongLinearPropagator A t r := by
  ext x
  have hsub : Icc (min s t) (max s t) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hcont := continuousOn_strongLinearPropagator_apply hA hr x
  have hint := strongLinearPropagator_apply_eq_add_intervalIntegral hA hr x
  have hAz_int := hA.isCaratheodoryLipschitzOn.integrableOn_comp hcont
  refine (eq_strongLinearPropagator_apply (hA.mono min_le_max hsub) (hcont.mono hsub)
    fun τ hτ ↦ ?_).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc_any hAz_int hr hs)
    (intervalIntegrable_of_integrableOn_Icc_any hAz_int hs (hsub hτ))
  rw [hint τ (hsub hτ), hint s hs, ← hadj]; abel

/-- **Time-reversal inverse** for `ODE.strongLinearPropagator`. -/
theorem strongLinearPropagator_comp_swap {A : ℝ → E →L[ℝ] E} {s t : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A (min s t) (max s t) k) :
    strongLinearPropagator A s t ∘L strongLinearPropagator A t s = 1 := by
  simpa only [strongLinearPropagator_self] using
    strongLinearPropagator_comp hA left_mem_uIcc right_mem_uIcc left_mem_uIcc

/-- Every strongly integrable propagator `ODE.strongLinearPropagator A t s` is an invertible
unit in `E →L[ℝ] E`. -/
theorem isUnit_strongLinearPropagator {A : ℝ → E →L[ℝ] E} {s t : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A (min s t) (max s t) k) :
    IsUnit (strongLinearPropagator A t s) :=
  ⟨⟨strongLinearPropagator A t s, strongLinearPropagator A s t,
    strongLinearPropagator_comp_swap (by simpa only [min_comm, max_comm] using hA),
    strongLinearPropagator_comp_swap hA⟩, rfl⟩

end StrongLinearPropagator

/-! ### Logarithmic-norm bounds without operator-norm measurability -/

section LogNormDominated

private lemma mul_exp_le_of_ae_deriv_le {v q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv_ac : AbsolutelyContinuousOnInterval v a b) (hq : IntervalIntegrable q volume a b)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a b), DifferentiableAt ℝ v s → deriv v s + q s * v s ≤ 0)
    {t : ℝ} (ht : t ∈ Icc a b) : v t * Real.exp (∫ s in a..t, q s) ≤ v a := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, q τ
  let Φ : ℝ → ℝ := fun r ↦ v r * Real.exp (K r)
  have hv_t := hv_ac.mono hsub
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ a t := hv_t.mul
    (((hq.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt).mono hsub)
  have hd_np : ∀ᵐ s ∂volume.restrict (Icc a t), deriv Φ s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd, hv_t.ae_differentiableAt,
      hq.ae_hasDerivAt_integral] with s hsd hsv hsK hst
    have hsb : s ∈ Icc a b := ⟨hst.1, hst.2.trans ht.2⟩
    have hsv_d := hsv (uIcc_of_le ht.1 ▸ hst)
    have hdΦ : HasDerivAt Φ ((deriv v s + q s * v s) * Real.exp (K s)) s :=
      (hsv_d.hasDerivAt.mul
        (hsK (uIcc_of_le hab ▸ hsb) a left_mem_uIcc).exp).congr_deriv (by ring)
    rw [hdΦ.deriv]; exact mul_nonpos_of_nonpos_of_nonneg (hsd hsb hsv_d) (Real.exp_nonneg _)
  have hint_le : Φ t - Φ a ≤ 0 := by
    rw [← hΦ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := a) (b := t)]
    exact intervalIntegral.integral_mono_ae_restrict ht.1 hΦ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_np
  linarith [show Φ a = v a by simp [Φ, K]]

/-- **Dominated Coppel--Lozinskii norm estimate** for linear Carathéodory ODEs without
requiring measurability of `t ↦ (A t).logNorm`: if `z` is AC on `[a, b]` with
`HasDerivAt z (A t (z t)) t` a.e. on `[a, b]` and `(A t).logNorm ≤ q t` a.e. for an
interval-integrable dominating scalar function `q`, then
`‖z t‖ ≤ ‖z a‖ * Real.exp (∫ s in a..t, q s)` on `[a, b]`. -/
theorem norm_le_mul_exp_integral_of_logNorm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {q : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hq : IntervalIntegrable q volume a b)
    (hlog : ∀ᵐ t ∂volume.restrict (Icc a b), (A t).logNorm ≤ q t)
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t)) t) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ ‖z a‖ * Real.exp (∫ s in a..t, q s) := by
  intro t ht
  have hhd : ∀ᵐ s ∂volume.restrict (Icc a b),
      DifferentiableAt ℝ (fun r ↦ ‖z r‖) s →
        deriv (fun r ↦ ‖z r‖) s + (-q s) * ‖z s‖ ≤ 0 := by
    filter_upwards [hz_deriv, hlog] with s hsz hslog hsu
    have h1 := (deriv_norm_comp_bounds hsz hsu).2.trans
      (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm (A s) (z s))
    linarith [mul_le_mul_of_nonneg_right hslog (norm_nonneg (z s))]
  have h1 := mul_exp_le_of_ae_deriv_le hab
    (lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hz_ac) hq.neg hhd ht
  simp only [Function.comp_apply, Pi.neg_apply, intervalIntegral.integral_neg] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (∫ s in a..t, q s))
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2

/-- **Dominated logarithmic-norm bound** for `ODE.strongLinearPropagator` on `[s, t]`
without operator-norm or logarithmic-norm measurability:
`‖strongLinearPropagator A t s‖ ≤ Real.exp (∫ τ in s..t, q τ)`. -/
theorem norm_strongLinearPropagator_le_exp_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : ℝ → E →L[ℝ] E} {s t : ℝ} {k q : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A s t k) (hq : IntervalIntegrable q volume s t)
    (hlog : ∀ᵐ τ ∂volume.restrict (Icc s t), (A τ).logNorm ≤ q τ) :
    ‖strongLinearPropagator A t s‖ ≤ Real.exp (∫ τ in s..t, q τ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  have hbd := norm_le_mul_exp_integral_of_logNorm_le hA.le hq hlog
    (absolutelyContinuousOnInterval_strongLinearPropagator_apply hA (left_mem_Icc.mpr hA.le) x)
    (ae_hasDerivAt_strongLinearPropagator_apply hA (left_mem_Icc.mpr hA.le) x)
    t (right_mem_Icc.mpr hA.le)
  simpa only [strongLinearPropagator_self, one_apply_eq_self, mul_comm ‖x‖] using hbd

end LogNormDominated

section StrongLinearPropagatorBoundsAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Dominating-weight exponential bound**
`‖strongLinearPropagator A t s‖ ≤ exp (∫_{uIcc s t} k)` for all `s, t ∈ [a, b]`. -/
theorem norm_strongLinearPropagator_le_exp_integral_bound {A : ℝ → E →L[ℝ] E} {a b s t : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖strongLinearPropagator A t s‖ ≤ Real.exp (∫ τ in uIcc s t, k τ) := by
  have hsub : Icc (min s t) (max s t) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have hA_st := hA.mono min_le_max hsub
  have hint_eq : (∫ τ in min s t..max s t, k τ) = ∫ τ in uIcc s t, k τ := by
    rw [intervalIntegral.integral_of_le min_le_max, ← integral_Icc_eq_integral_Ioc]; rfl
  rcases le_total s t with hst | hts
  · have hA_f : IsStronglyIntegrableLinearOn A s t k := by
      simpa only [min_eq_left hst, max_eq_right hst] using hA_st
    rw [← hint_eq, min_eq_left hst, max_eq_right hst]
    exact norm_strongLinearPropagator_le_exp_integral hA_f
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hA_f.integrableOn_bound)
      (hA_f.ae_opNorm_le.mono fun _ hτ ↦ (ContinuousLinearMap.logNorm_le_norm _).trans hτ)
  · have hA_b : IsStronglyIntegrableLinearOn A t s k := by
      simpa only [min_eq_right hts, max_eq_left hts] using hA_st
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
    have hzero_int : IntegrableOn (fun τ ↦ A τ (0 : E)) (Icc t s) := by
      simpa only [map_zero] using integrableOn_zero
    have hbd := norm_sub_le_of_eq_sub_intervalIntegral hA_b.isCaratheodoryLipschitzOn
      (continuousOn_strongLinearPropagator_apply hA_b (right_mem_Icc.mpr hts) x)
      continuousOn_const hzero_int
      (fun r hr ↦ by
        rw [strongLinearPropagator_self, one_apply_eq_self,
          strongLinearPropagator_apply_eq_add_intervalIntegral hA_b
            (right_mem_Icc.mpr hts) x r hr,
          intervalIntegral.integral_symm r s, sub_eq_add_neg])
      (fun r _ ↦ by simp) t (left_mem_Icc.mpr hts)
    simp only [strongLinearPropagator_self, one_apply_eq_self, sub_zero, sub_self, norm_zero,
      intervalIntegral.integral_zero, add_zero] at hbd
    rw [min_eq_right hts, max_eq_left hts] at hint_eq
    rw [← hint_eq]; exact hbd.trans_eq (mul_comm _ _)

private lemma norm_strongLinearPropagator_le_exp_Icc {A : ℝ → E →L[ℝ] E} {a b s t : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖strongLinearPropagator A t s‖ ≤ Real.exp (∫ τ in a..b, k τ) := by
  have hsub : uIcc s t ⊆ Icc a b :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  refine (norm_strongLinearPropagator_le_exp_integral_bound hA hs ht).trans
    (Real.exp_le_exp.mpr ?_)
  rw [intervalIntegral.integral_of_le hA.le, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set hA.integrableOn_bound hA.ae_nonneg hsub.eventuallySubset

private lemma norm_strongLinearPropagator_sub_left_le {A : ℝ → E →L[ℝ] E} {a b r₁ r₂ s : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hr₁ : r₁ ∈ Icc a b) (hr₂ : r₂ ∈ Icc a b) (hs : s ∈ Icc a b) (x : E) :
    ‖strongLinearPropagator A r₁ s x - strongLinearPropagator A r₂ s x‖ ≤
      Real.exp (∫ τ in a..b, k τ) * ‖x‖ * |(∫ τ in a..r₁, k τ) - ∫ τ in a..r₂, k τ| := by
  set C := Real.exp (∫ τ in a..b, k τ)
  have hcont := continuousOn_strongLinearPropagator_apply hA hs x
  have hint := strongLinearPropagator_apply_eq_add_intervalIntegral hA hs x
  have hAz_int := hA.isCaratheodoryLipschitzOn.integrableOn_comp hcont
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc_any hAz_int hs hr₂)
    (intervalIntegrable_of_integrableOn_Icc_any hAz_int hr₂ hr₁)
  have hdiff : strongLinearPropagator A r₁ s x - strongLinearPropagator A r₂ s x =
      ∫ τ in r₂..r₁, A τ (strongLinearPropagator A τ s x) := by
    rw [hint r₁ hr₁, hint r₂ hr₂, ← hadj]; abel
  have hK_adj : (∫ τ in r₂..r₁, k τ) = (∫ τ in a..r₁, k τ) - ∫ τ in a..r₂, k τ := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc_any hA.integrableOn_bound
        (left_mem_Icc.mpr hA.le) hr₂)
      (intervalIntegrable_of_integrableOn_Icc_any hA.integrableOn_bound hr₂ hr₁)]
  have hle_of_le : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖∫ τ in u..v, A τ (strongLinearPropagator A τ s x)‖ ≤ C * ‖x‖ * (∫ τ in u..v, k τ) := by
    intro u v hu hv huv
    have hpt : ∀ᵐ τ, τ ∈ Ioc u v → ‖A τ (strongLinearPropagator A τ s x)‖ ≤ C * ‖x‖ * k τ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hA.ae_opNorm_le] with τ hτ hmem
      have hτ_ab : τ ∈ Icc a b := ⟨hu.1.trans hmem.1.le, hmem.2.trans hv.2⟩
      exact ((A τ).le_opNorm _).trans ((mul_le_mul (hτ hτ_ab)
        (((strongLinearPropagator A τ s).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_strongLinearPropagator_le_exp_Icc hA hs hτ_ab)
            (norm_nonneg _)))
        (norm_nonneg _) ((norm_nonneg _).trans (hτ hτ_ab))).trans_eq (by ring))
    exact (intervalIntegral.norm_integral_le_of_norm_le huv hpt
      ((intervalIntegrable_of_integrableOn_Icc hA.integrableOn_bound hu hv huv).const_mul
        _)).trans_eq (intervalIntegral.integral_const_mul _ _)
  rw [hdiff]
  rcases le_total r₂ r₁ with hle | hle
  · refine (hle_of_le hr₂ hr₁ hle).trans ?_
    rw [hK_adj]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  · rw [intervalIntegral.integral_symm r₁ r₂, norm_neg]
    refine (hle_of_le hr₁ hr₂ hle).trans ?_
    rw [intervalIntegral.integral_symm r₂ r₁, hK_adj, ← abs_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

/-- **Joint continuity** of `(t, s) ↦ ODE.strongLinearPropagator A t s x` on `[a, b] × [a, b]`. -/
theorem continuousOn_strongLinearPropagator_prod_apply {A : ℝ → E →L[ℝ] E} {a b : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (x : E) :
    ContinuousOn (fun p : ℝ × ℝ ↦ strongLinearPropagator A p.1 p.2 x) (Icc a b ×ˢ Icc a b) := by
  let K : ℝ → ℝ := fun r ↦ ∫ τ in a..r, k τ
  have hK_cont : ContinuousOn K (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hA.le ▸ hA.integrableOn_bound)
    rwa [uIcc_of_le hA.le] at h
  set C := Real.exp (∫ τ in a..b, k τ)
  intro p₀ hp₀
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (g := fun p : ℝ × ℝ ↦ C * ‖x‖ * |K p.1 - K p₀.1| + C ^ 2 * ‖x‖ * |K p.2 - K p₀.2|)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have hcomp : strongLinearPropagator A p₀.1 p.2 x - strongLinearPropagator A p₀.1 p₀.2 x =
        strongLinearPropagator A p₀.1 p.2 (x - strongLinearPropagator A p.2 p₀.2 x) := by
      have hc := congrArg (fun L : E →L[ℝ] E ↦ L x)
        (strongLinearPropagator_comp hA hp₀.2 hp.2 hp₀.1)
      dsimp only [ContinuousLinearMap.comp_apply] at hc; rw [map_sub, hc]
    have h_right_sub := norm_strongLinearPropagator_sub_left_le hA hp.2 hp₀.2 hp₀.2 x
    rw [strongLinearPropagator_self, one_apply_eq_self, norm_sub_rev] at h_right_sub
    have h_right : ‖strongLinearPropagator A p₀.1 p.2 x -
        strongLinearPropagator A p₀.1 p₀.2 x‖ ≤ C ^ 2 * ‖x‖ * |K p.2 - K p₀.2| := by
      rw [hcomp]
      exact ((strongLinearPropagator A p₀.1 p.2).le_opNorm _).trans ((mul_le_mul
        (norm_strongLinearPropagator_le_exp_Icc hA hp.2 hp₀.1) h_right_sub
        (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (strongLinearPropagator A p₀.1 p.2 x) _).trans
      (add_le_add (norm_strongLinearPropagator_sub_left_le hA hp.1 hp₀.1 hp.2 x) h_right)
  · have ht1 : Tendsto (fun p : ℝ × ℝ ↦ |K p.1 - K p₀.1|) (𝓝[Icc a b ×ˢ Icc a b] p₀) (𝓝 0) :=
      by simpa only [Function.comp_apply, sub_self, abs_zero] using
        (((hK_cont.comp continuousOn_fst fun (p : ℝ × ℝ) (h : p ∈ Icc a b ×ˢ Icc a b) ↦ h.1)
          p₀ hp₀).sub_const (K p₀.1)).abs
    have ht2 : Tendsto (fun p : ℝ × ℝ ↦ |K p.2 - K p₀.2|) (𝓝[Icc a b ×ˢ Icc a b] p₀) (𝓝 0) :=
      by simpa only [Function.comp_apply, sub_self, abs_zero] using
        (((hK_cont.comp continuousOn_snd fun (p : ℝ × ℝ) (h : p ∈ Icc a b ×ˢ Icc a b) ↦ h.2)
          p₀ hp₀).sub_const (K p₀.2)).abs
    simpa only [mul_zero, add_zero] using
      (ht1.const_mul (C * ‖x‖)).add (ht2.const_mul (C ^ 2 * ‖x‖))

/-- **Continuity in the initial time** `s ↦ ODE.strongLinearPropagator A t s x` on `[a, b]`. -/
theorem continuousOn_strongLinearPropagator_right_apply {A : ℝ → E →L[ℝ] E} {a b t : ℝ}
    {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k) (ht : t ∈ Icc a b) (x : E) :
    ContinuousOn (fun s ↦ strongLinearPropagator A t s x) (Icc a b) :=
  (continuousOn_strongLinearPropagator_prod_apply hA x).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩

/-- Coincidence of `ODE.l1LinearPropagator` and `ODE.strongLinearPropagator` whenever `A` is
operator-norm $L^1$ on `uIcc s t`. -/
theorem l1LinearPropagator_eq_strongLinearPropagator {A : ℝ → E →L[ℝ] E} {s t : ℝ}
    (hA : AEStronglyMeasurable A (volume.restrict (uIcc s t)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (uIcc s t)) :
    l1LinearPropagator A t s = strongLinearPropagator A t s := by
  have hu : uIcc s t = Icc (min s t) (max s t) := rfl
  have hA' : IsStronglyIntegrableLinearOn A (min s t) (max s t) (fun τ ↦ ‖A τ‖) :=
    isStronglyIntegrableLinearOn_of_aestronglyMeasurable min_le_max (hu ▸ hA) (hu ▸ hAnorm)
  ext x
  let ev : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E x
  have h_ac := absolutelyContinuousOnInterval_l1LinearPropagator min_le_max
    (hu ▸ hA) (hu ▸ hAnorm) (hu ▸ left_mem_uIcc)
  have h_cont_icc : ContinuousOn (fun r ↦ l1LinearPropagator A r s) (Icc (min s t) (max s t)) :=
    uIcc_of_le (a := min s t) (b := max s t) min_le_max ▸ h_ac.continuousOn
  have h_cont : ContinuousOn (fun r ↦ l1LinearPropagator A r s x) (uIcc s t) :=
    ev.continuous.comp_continuousOn (hu.symm ▸ h_cont_icc)
  have h_int : ∀ r ∈ uIcc s t, l1LinearPropagator A r s x =
      x + ∫ τ in s..r, A τ (l1LinearPropagator A τ s x) := fun r hr ↦ by
    have hU := l1LinearPropagator_eq_one_add_intervalIntegral hA hAnorm r hr
    have h_op_int : IntegrableOn (fun τ ↦ A τ ∘L l1LinearPropagator A τ s) (uIcc s t) := by
      have hcompL : AEStronglyMeasurable (fun τ ↦ A τ ∘L l1LinearPropagator A τ s)
          (volume.restrict (uIcc s t)) :=
        (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_aestronglyMeasurable₂ hA
          (hu.symm ▸ h_cont_icc.aestronglyMeasurable measurableSet_Icc)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h_cont_icc
      refine (hAnorm.mul_const (max M 0)).mono' hcompL ?_
      filter_upwards [ae_restrict_mem (hu.symm ▸ measurableSet_Icc)] with τ hτ
      exact ((A τ).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        ((hM τ (hu ▸ hτ)).trans (le_max_left M 0)) (norm_nonneg _))
    have h_iv := intervalIntegrable_of_integrableOn_Icc_any (hu ▸ h_op_int)
      (hu ▸ left_mem_uIcc) (hu ▸ hr)
    have h1 := congrArg ev hU
    rwa [map_add, ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply,
      one_apply_eq_self, ← ev.intervalIntegral_comp_comm h_iv] at h1
  have heq := eq_strongLinearPropagator_apply hA' h_cont fun r hr ↦ by
    simpa only [l1LinearPropagator_self, one_apply_eq_self] using h_int r hr
  simpa only [l1LinearPropagator_self, one_apply_eq_self] using heq

end StrongLinearPropagatorBoundsAndContinuity

/-! ### Duhamel (variation-of-constants) formulas and norm estimates -/

section Duhamel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integrableOn_strongLinearPropagator_apply_forcing {A : ℝ → E →L[ℝ] E}
    {g : ℝ → E} {a b u : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) (hu : u ∈ Icc a b) :
    IntegrableOn (fun τ ↦ strongLinearPropagator A u τ (g τ)) (Icc a b) := by
  set C := Real.exp (∫ τ in a..b, k τ)
  have hmeas : AEStronglyMeasurable (fun τ ↦ strongLinearPropagator A u τ (g τ))
      (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_clm_apply
      (fun x ↦ (continuousOn_strongLinearPropagator_right_apply hA hu x).aestronglyMeasurable
        measurableSet_Icc)
      hg.aestronglyMeasurable
  refine (hg.norm.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  exact ((strongLinearPropagator A u τ).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_strongLinearPropagator_le_exp_Icc hA hτ hu) (norm_nonneg _))

private lemma integrableOn_prod_generator_strongLinearPropagator_forcing {A : ℝ → E →L[ℝ] E}
    {g : ℝ → E} {a b : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ A p.1 (strongLinearPropagator A p.1 p.2 (g p.2)))
      (Icc a b ×ˢ Icc a b) := by
  set C := Real.exp (∫ τ in a..b, k τ)
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ strongLinearPropagator A p.1 p.2 (g p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc a b))) := by
    refine aestronglyMeasurable_clm_apply (fun x ↦ ?_) hg.aestronglyMeasurable.comp_snd
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (continuousOn_strongLinearPropagator_prod_apply hA x).aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc)
  have hfull_meas := aestronglyMeasurable_clm_apply
    (fun x ↦ (hA.aestronglyMeasurable_apply x).comp_fst) hprod_meas
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  refine ((hA.integrableOn_bound.const_mul C).mul_prod hg.norm).mono' hfull_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA.ae_opNorm_le,
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)]
    with p hp_op hp1 hp2
  exact ((A p.1).le_opNorm _).trans ((mul_le_mul hp_op
    (((strongLinearPropagator A p.1 p.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_strongLinearPropagator_le_exp_Icc hA hp2 hp1)
        (norm_nonneg _)))
    (norm_nonneg _) ((norm_nonneg _).trans hp_op)).trans_eq (by ring))

private lemma duhamel_fubini_swap {A : ℝ → E →L[ℝ] E} {g : ℝ → E} {a b s r : ℝ} {k : ℝ → ℝ}
    (hA : IsStronglyIntegrableLinearOn A a b k) (hg : IntegrableOn g (Icc a b))
    (hs : s ∈ Icc a b) (hr : r ∈ Icc a b) (hsr : s ≤ r) :
    (∫ u in s..r, ∫ τ in s..u, A u (strongLinearPropagator A u τ (g τ))) =
      ∫ τ in s..r, ∫ u in τ..r, A u (strongLinearPropagator A u τ (g τ)) := by
  let H : ℝ → ℝ → E := fun u τ ↦ A u (strongLinearPropagator A u τ (g τ))
  let F : ℝ → ℝ → E := fun u τ ↦ if τ ≤ u then H u τ else 0
  have hsr_Icc : uIoc s r ⊆ Icc a b := by
    rw [uIoc_of_le hsr]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 hr.2)
  have hH_prod : IntegrableOn H.uncurry (uIoc s r ×ˢ uIoc s r) :=
    (integrableOn_prod_generator_strongLinearPropagator_forcing hA hg).mono_set
      (Set.prod_mono hsr_Icc hsr_Icc)
  have hF_prod : IntegrableOn F.uncurry (uIoc s r ×ˢ uIoc s r) := by
    have heq : F.uncurry = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator H.uncurry := by
      ext ⟨u, τ⟩; simp [F, Set.indicator]
    rw [heq]; exact hH_prod.indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH_iv_prod : Integrable H.uncurry
      ((volume.restrict (Ioc s r)).prod (volume.restrict (Ioc s r))) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      uIoc_of_le hsr] using hH_prod
  have hlhs : (∫ u in s..r, ∫ τ in s..r, F u τ) = ∫ u in s..r, ∫ τ in s..u, H u τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hH_iv_prod.prod_right_ae]
      with u hu_int hu_mem
    rw [uIoc_of_le hsr] at hu_mem
    have hu_iv : IntervalIntegrable (fun τ ↦ F u τ) volume s r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr).mpr
        (IntegrableOn.congr_fun ((hu_int hu_mem).indicator (measurableSet_Iic (a := u)))
          (fun τ _ ↦ by simp [F, Set.indicator]) measurableSet_Ioc)
    have hu_uIcc : u ∈ uIcc s r := uIoc_subset_uIcc (uIoc_of_le hsr ▸ hu_mem)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hu_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc hu_uIcc))
      (hu_iv.mono_set (uIcc_subset_uIcc hu_uIcc right_mem_uIcc))
    have h1 : (∫ τ in s..u, F u τ) = ∫ τ in s..u, H u τ :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le hu_mem.1.le] at hτ; simp [F, hτ.2])
    have h2 : (∫ τ in u..r, F u τ) = 0 := by
      rw [← intervalIntegral.integral_zero (a := u) (b := r)]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le hu_mem.2] at hτ; simp [F, not_le.mpr hτ.1])
    rw [← hadj, h1, h2, add_zero]
  have hrhs : (∫ τ in s..r, ∫ u in s..r, F u τ) = ∫ τ in s..r, ∫ u in τ..r, H u τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hH_iv_prod.prod_left_ae]
      with τ hτ_int hτ_mem
    rw [uIoc_of_le hsr] at hτ_mem
    have hτ_iv : IntervalIntegrable (fun u ↦ F u τ) volume s r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsr).mpr
        (IntegrableOn.congr_fun ((hτ_int hτ_mem).indicator (measurableSet_Ici (a := τ)))
          (fun u _ ↦ by simp [F, Set.indicator]) measurableSet_Ioc)
    have hτ_uIcc : τ ∈ uIcc s r := uIoc_subset_uIcc (uIoc_of_le hsr ▸ hτ_mem)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hτ_iv.mono_set (uIcc_subset_uIcc left_mem_uIcc hτ_uIcc))
      (hτ_iv.mono_set (uIcc_subset_uIcc hτ_uIcc right_mem_uIcc))
    have hne : ∀ᵐ u : ℝ, u ≠ τ := ae_iff.mpr (by simp)
    have h1 : (∫ u in s..τ, F u τ) = 0 := by
      rw [← intervalIntegral.integral_zero (a := s) (b := τ)]
      exact intervalIntegral.integral_congr_ae (hne.mono fun u hu hmem ↦ by
        rw [uIoc_of_le hτ_mem.1.le] at hmem
        simp [F, not_le.mpr (lt_of_le_of_ne hmem.2 hu)])
    have h2 : (∫ u in τ..r, F u τ) = ∫ u in τ..r, H u τ :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hτ_mem.2] at hu; simp [F, hu.1.le])
    rw [← hadj, h1, h2, zero_add]
  exact hlhs.symm.trans
    ((MeasureTheory.intervalIntegral_intervalIntegral_swap hF_prod).trans hrhs)

private lemma eq_strongLinearPropagator_add_intervalIntegral_of_le {A : ℝ → E →L[ℝ] E}
    {g z : ℝ → E} {a b s : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) (hs : s ∈ Icc a b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_int : ∀ r ∈ Icc a b, z r = z s + ∫ τ in s..r, (A τ (z τ) + g τ)) :
    ∀ t ∈ Icc s b, z t = strongLinearPropagator A t s (z s) +
      ∫ τ in s..t, strongLinearPropagator A t τ (g τ) := by
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc_left hs.1
  let hA_sb := hA.mono hs.2 hsub
  let hf_sb := hA_sb.isCaratheodoryLipschitzOn_apply (hg.mono_set hsub)
  let y : ℝ → E := fun u ↦ z s + ∫ τ in s..u, strongLinearPropagator A s τ (g τ)
  have hy_int := integrableOn_strongLinearPropagator_apply_forcing hA hg hs
  have hy_cont : ContinuousOn y (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hA.le ▸ hy_int)
    rw [uIcc_of_le hA.le] at hp
    refine continuousOn_const.add
      ((hp.sub (continuousOn_const (c := ∫ τ in a..s,
        strongLinearPropagator A s τ (g τ)))).congr fun u hu ↦ ?_)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc_any hy_int (left_mem_Icc.mpr hA.le) hs)
      (intervalIntegrable_of_integrableOn_Icc_any hy_int hs hu)
    exact eq_sub_of_add_eq' h1
  let w : ℝ → E := fun u ↦ strongLinearPropagator A u s (y u)
  have hw_eq : ∀ u ∈ Icc a b, w u = strongLinearPropagator A u s (z s) +
      ∫ τ in s..u, strongLinearPropagator A u τ (g τ) := fun u hu ↦ by
    have h_iv := intervalIntegrable_of_integrableOn_Icc_any hy_int hs hu
    dsimp only [w, y]
    rw [map_add, ← (strongLinearPropagator A u s).intervalIntegral_comp_comm h_iv]
    congr 1
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      have hτ_ab : τ ∈ Icc a b := uIcc_of_le hA.le ▸
        (uIcc_subset_uIcc (uIcc_of_le hA.le ▸ hs) (uIcc_of_le hA.le ▸ hu))
          (uIoc_subset_uIcc hτ)
      exact congrArg (fun L : E →L[ℝ] E ↦ L (g τ))
        (strongLinearPropagator_comp hA hτ_ab hs hu))
  have hw_cont : ContinuousOn w (Icc s b) := by
    set C := Real.exp (∫ τ in a..b, k τ)
    intro u₀ hu₀
    have hu₀_ab : u₀ ∈ Icc a b := hsub hu₀
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (g := fun u ↦ C * ‖y u - y u₀‖ +
        ‖strongLinearPropagator A u s (y u₀) - strongLinearPropagator A u₀ s (y u₀)‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 : ‖w u - w u₀‖ ≤ ‖strongLinearPropagator A u s (y u - y u₀)‖ +
          ‖strongLinearPropagator A u s (y u₀) - strongLinearPropagator A u₀ s (y u₀)‖ := by
        simpa only [w, map_sub] using norm_sub_le_norm_sub_add_norm_sub _
          (strongLinearPropagator A u s (y u₀)) _
      exact h1.trans (add_le_add (((strongLinearPropagator A u s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          (norm_strongLinearPropagator_le_exp_Icc hA hs (hsub hu)) (norm_nonneg _))) le_rfl)
    · have hy_t : Tendsto (fun u ↦ C * ‖y u - y u₀‖) (𝓝[Icc s b] u₀) (𝓝 0) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (((hy_cont u₀ hu₀_ab).mono_left (nhdsWithin_mono _ hsub)).sub_const
            (y u₀)).norm.const_mul C
      have hU_t : Tendsto (fun u ↦ ‖strongLinearPropagator A u s (y u₀) -
          strongLinearPropagator A u₀ s (y u₀)‖) (𝓝[Icc s b] u₀) (𝓝 0) := by
        have hc := ((continuousOn_strongLinearPropagator_apply hA hs (y u₀) u₀ hu₀_ab).mono_left
          (nhdsWithin_mono _ hsub)).sub_const (strongLinearPropagator A u₀ s (y u₀))
        simpa only [sub_self, norm_zero] using hc.norm
      simpa only [add_zero] using hy_t.add hU_t
  have hw_int : ∀ r ∈ Icc s b, w r = z s + ∫ u in s..r, (A u (w u) + g u) := fun r hr ↦ by
    have hr_ab : r ∈ Icc a b := hsub hr
    have hsr_sub : uIcc s r ⊆ uIcc s b := by
      rw [uIcc_of_le hr.1, uIcc_of_le hs.2]; exact Icc_subset_Icc_right hr.2
    have hAw_iv := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
      (hA_sb.isCaratheodoryLipschitzOn.integrableOn_comp hw_cont)).mono_set hsr_sub
    have hAU_iv := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
      (hA_sb.isCaratheodoryLipschitzOn.integrableOn_comp
        ((continuousOn_strongLinearPropagator_apply hA hs (z s)).mono hsub))).mono_set hsr_sub
    have hg_iv := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
      (hg.mono_set hsub)).mono_set hsr_sub
    have hAw_split : ∀ u ∈ Icc s r, A u (w u) = A u (strongLinearPropagator A u s (z s)) +
        ∫ τ in s..u, A u (strongLinearPropagator A u τ (g τ)) := fun u hu ↦ by
      have hu_ab : u ∈ Icc a b := hsub ⟨hu.1, hu.2.trans hr.2⟩
      have hu_iv := intervalIntegrable_of_integrableOn_Icc
        (integrableOn_strongLinearPropagator_apply_forcing hA hg hu_ab) hs hu_ab hu.1
      rw [hw_eq u hu_ab, map_add, ← (A u).intervalIntegral_comp_comm hu_iv]
    have hdiff_iv : IntervalIntegrable
        (fun u ↦ ∫ τ in s..u, A u (strongLinearPropagator A u τ (g τ))) volume s r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mp
          (hAw_iv.sub hAU_iv)) (fun u hu ↦ by
            rw [hAw_split u (Ioc_subset_Icc_self hu)]; abel) measurableSet_Ioc)
    have hAU_r : (∫ u in s..r, A u (strongLinearPropagator A u s (z s))) =
        strongLinearPropagator A r s (z s) - z s := by
      rw [strongLinearPropagator_apply_eq_add_intervalIntegral hA hs (z s) r hr_ab]; abel
    have hUr_iv := intervalIntegrable_of_integrableOn_Icc
      (integrableOn_strongLinearPropagator_apply_forcing hA hg hr_ab) hs hr_ab hr.1
    have hinner_iv : IntervalIntegrable
        (fun τ ↦ ∫ u in τ..r, A u (strongLinearPropagator A u τ (g τ))) volume s r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mp
          (hUr_iv.sub hg_iv)) (fun τ hτ ↦ by
            have hτ_sr := Ioc_subset_Icc_self hτ
            rw [strongLinearPropagator_apply_eq_add_intervalIntegral hA
              (hsub ⟨hτ_sr.1, hτ_sr.2.trans hr.2⟩) (g τ) r hr_ab]; abel) measurableSet_Ioc)
    have h_sum2 : (∫ u in s..r, A u (w u)) =
        (∫ u in s..r, A u (strongLinearPropagator A u s (z s))) +
          ∫ u in s..r, ∫ τ in s..u, A u (strongLinearPropagator A u τ (g τ)) := by
      rw [← intervalIntegral.integral_add hAU_iv hdiff_iv]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦
        hAw_split u (Ioc_subset_Icc_self (uIoc_of_le hr.1 ▸ hu)))
    have h_sum3 : (∫ τ in s..r, g τ) +
        (∫ τ in s..r, ∫ u in τ..r, A u (strongLinearPropagator A u τ (g τ))) =
        ∫ τ in s..r, strongLinearPropagator A r τ (g τ) := by
      rw [← intervalIntegral.integral_add hg_iv hinner_iv]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        have hτ_sr := Ioc_subset_Icc_self (uIoc_of_le hr.1 ▸ hτ)
        exact (strongLinearPropagator_apply_eq_add_intervalIntegral hA
          (hsub ⟨hτ_sr.1, hτ_sr.2.trans hr.2⟩) (g τ) r hr_ab).symm)
    rw [hw_eq r hr_ab, intervalIntegral.integral_add hAw_iv hg_iv, h_sum2, hAU_r,
      duhamel_fubini_swap hA hg hs hr_ab hr.1, ← h_sum3]
    abel
  have h_eq_sol := (hf_sb.eqOn_forwardSol_of_eq_add_intervalIntegral (hz_cont.mono hsub)
    (fun r hr ↦ hz_int r (hsub hr))).trans
    (hf_sb.eqOn_forwardSol_of_eq_add_intervalIntegral hw_cont hw_int).symm
  exact fun t ht ↦ (h_eq_sol ht).trans (hw_eq t (hsub ht))

/-- **Duhamel (variation-of-constants) formula for `ODE.strongLinearPropagator` (integral form).**
If `A` is strongly integrable on `[a, b]` with weight `k`, `g ∈ L¹([a, b], E)`, `s ∈ [a, b]`,
and `z` is continuous on `[a, b]` solving `z r = z s + ∫ τ in s..r, (A τ (z τ) + g τ)`,
then for every `t ∈ [a, b]`,
`z t = strongLinearPropagator A t s (z s) + ∫ τ in s..t, strongLinearPropagator A t τ (g τ)`. -/
theorem eq_strongLinearPropagator_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {g z : ℝ → E}
    {a b s : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) (hs : s ∈ Icc a b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_int : ∀ r ∈ Icc a b, z r = z s + ∫ τ in s..r, (A τ (z τ) + g τ)) :
    ∀ t ∈ Icc a b, z t = strongLinearPropagator A t s (z s) +
      ∫ τ in s..t, strongLinearPropagator A t τ (g τ) := by
  intro t ht
  rcases le_total s t with hst | hts
  · exact eq_strongLinearPropagator_add_intervalIntegral_of_le hA hg hs hz_cont hz_int t
      ⟨hst, ht.2⟩
  · have h_fwd := eq_strongLinearPropagator_add_intervalIntegral_of_le hA hg ht hz_cont
      (fun r hr ↦ by
        have hAzg := (hA.isCaratheodoryLipschitzOn_apply hg).integrableOn_comp hz_cont
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc_any hAzg hs ht)
          (intervalIntegrable_of_integrableOn_Icc_any hAzg ht hr)
        rw [hz_int r hr, hz_int t ht, ← hadj]; abel)
      s ⟨hts, hs.2⟩
    have hU := congrArg (strongLinearPropagator A t s) h_fwd
    have h_iv := intervalIntegrable_of_integrableOn_Icc
      (integrableOn_strongLinearPropagator_apply_forcing hA hg hs) ht hs hts
    rw [map_add, ← (strongLinearPropagator A t s).intervalIntegral_comp_comm h_iv] at hU
    have hcomp1 := congrArg (fun L : E →L[ℝ] E ↦ L (z t))
      (strongLinearPropagator_comp hA ht hs ht)
    dsimp only [ContinuousLinearMap.comp_apply] at hcomp1
    rw [strongLinearPropagator_self, one_apply_eq_self] at hcomp1
    have hcomp2 : (∫ τ in t..s, strongLinearPropagator A t s
        (strongLinearPropagator A s τ (g τ))) =
        ∫ τ in t..s, strongLinearPropagator A t τ (g τ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
        have hτ_ab : τ ∈ Icc a b := ⟨ht.1.trans (uIoc_of_le hts ▸ hτ).1.le,
          (uIoc_of_le hts ▸ hτ).2.trans hs.2⟩
        exact congrArg (fun L : E →L[ℝ] E ↦ L (g τ))
          (strongLinearPropagator_comp hA hτ_ab hs ht))
    rw [hcomp1, hcomp2] at hU
    rw [intervalIntegral.integral_symm t s]
    exact (eq_sub_of_add_eq hU.symm).trans (sub_eq_add_neg _ _)

/-- **Duhamel (variation-of-constants) formula for `ODE.strongLinearPropagator`
(AC + a.e. derivative form).** -/
theorem eq_strongLinearPropagator_add_intervalIntegral_of_ae_hasDerivAt {A : ℝ → E →L[ℝ] E}
    {g z : ℝ → E} {a b s : ℝ} {k : ℝ → ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) (hs : s ∈ Icc a b)
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ τ ∂volume.restrict (Icc a b), HasDerivAt z (A τ (z τ) + g τ) τ) :
    ∀ t ∈ Icc a b, z t = strongLinearPropagator A t s (z s) +
      ∫ τ in s..t, strongLinearPropagator A t τ (g τ) := by
  have hz_cont : ContinuousOn z (Icc a b) := uIcc_of_le hA.le ▸ hz_ac.continuousOn
  have hAzg := (hA.isCaratheodoryLipschitzOn_apply hg).integrableOn_comp hz_cont
  have hz_a := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hA.le
    hAzg).mp ⟨hz_ac, hz_deriv⟩
  refine eq_strongLinearPropagator_add_intervalIntegral hA hg hs hz_cont fun r hr ↦ ?_
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc_any hAzg (left_mem_Icc.mpr hA.le) hs)
    (intervalIntegrable_of_integrableOn_Icc_any hAzg hs hr)
  rw [hz_a r hr, hz_a s hs, ← hadj]; abel

/-- **Duhamel logarithmic-norm estimate for `ODE.strongLinearPropagator`** (integral form)
without operator-norm or logarithmic-norm measurability. -/
theorem norm_strongLinearPropagator_duhamel_le {A : ℝ → E →L[ℝ] E} {g z : ℝ → E}
    {k q : ℝ → ℝ} {a b s t : ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) (hq : IntervalIntegrable q volume a b)
    (hlog : ∀ᵐ τ ∂volume.restrict (Icc a b), (A τ).logNorm ≤ q τ)
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_int : ∀ r ∈ Icc a b, z r = z s + ∫ τ in s..r, (A τ (z τ) + g τ))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖z t‖ ≤ ‖z s‖ * Real.exp (∫ τ in s..t, q τ) +
      ∫ τ in s..t, Real.exp (∫ ξ in τ..t, q ξ) * ‖g τ‖ := by
  rw [eq_strongLinearPropagator_add_intervalIntegral hA hg hs hz_cont hz_int t ht]
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hq_st : IntervalIntegrable q volume s t :=
    hq.mono_set (by rwa [uIcc_of_le hst, uIcc_of_le hA.le])
  have hU0 : ‖strongLinearPropagator A t s (z s)‖ ≤ ‖z s‖ * Real.exp (∫ τ in s..t, q τ) :=
    ((strongLinearPropagator A t s).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (norm_strongLinearPropagator_le_exp_integral (hA.mono hst hsub) hq_st
        (ae_restrict_of_ae_restrict_of_subset hsub hlog))
      (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hQ_cont : ContinuousOn (fun τ ↦ Real.exp (∫ ξ in τ..t, q ξ)) (Icc s t) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hA.le ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le hA.le).mp hq)
    rw [uIcc_of_le hA.le] at hp
    refine Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := ∫ ξ in a..t, q ξ)).sub (hp.mono hsub)).congr fun τ hτ ↦ ?_)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hq.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hA.le ▸ hsub hτ)))
      (hq.mono_set (uIcc_subset_uIcc (uIcc_of_le hA.le ▸ hsub hτ) (uIcc_of_le hA.le ▸ ht)))
    exact eq_sub_of_add_eq' h1
  have hdom_iv : IntervalIntegrable (fun τ ↦ Real.exp (∫ ξ in τ..t, q ξ) * ‖g τ‖) volume s t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr (by
      simpa only [mul_comm] using integrableOn_mul_continuousOn (hg.mono_set hsub).norm hQ_cont)
  have hpt : ∀ᵐ τ, τ ∈ Ioc s t →
      ‖strongLinearPropagator A t τ (g τ)‖ ≤ Real.exp (∫ ξ in τ..t, q ξ) * ‖g τ‖ :=
    Eventually.of_forall fun τ hτ ↦ by
      have hsub_τ : Icc τ t ⊆ Icc a b := Icc_subset_Icc (hs.1.trans hτ.1.le) ht.2
      exact ((strongLinearPropagator A t τ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (norm_strongLinearPropagator_le_exp_integral (hA.mono hτ.2 hsub_τ)
          (hq.mono_set (by rwa [uIcc_of_le hτ.2, uIcc_of_le hA.le]))
          (ae_restrict_of_ae_restrict_of_subset hsub_τ hlog)) (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add hU0
    (intervalIntegral.norm_integral_le_of_norm_le hst hpt hdom_iv))

/-- **Duhamel logarithmic-norm estimate for `ODE.strongLinearPropagator`**
(AC + a.e. derivative form). -/
theorem norm_strongLinearPropagator_duhamel_le_of_ae_hasDerivAt {A : ℝ → E →L[ℝ] E} {g z : ℝ → E}
    {k q : ℝ → ℝ} {a b s t : ℝ} (hA : IsStronglyIntegrableLinearOn A a b k)
    (hg : IntegrableOn g (Icc a b)) (hq : IntervalIntegrable q volume a b)
    (hlog : ∀ᵐ τ ∂volume.restrict (Icc a b), (A τ).logNorm ≤ q τ)
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ τ ∂volume.restrict (Icc a b), HasDerivAt z (A τ (z τ) + g τ) τ)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖z t‖ ≤ ‖z s‖ * Real.exp (∫ τ in s..t, q τ) +
      ∫ τ in s..t, Real.exp (∫ ξ in τ..t, q ξ) * ‖g τ‖ := by
  have hz_cont : ContinuousOn z (Icc a b) := uIcc_of_le hA.le ▸ hz_ac.continuousOn
  have hAzg := (hA.isCaratheodoryLipschitzOn_apply hg).integrableOn_comp hz_cont
  have hz_a := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hA.le
    hAzg).mp ⟨hz_ac, hz_deriv⟩
  refine norm_strongLinearPropagator_duhamel_le hA hg hq hlog hz_cont (fun r hr ↦ ?_) hs ht hst
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc_any hAzg (left_mem_Icc.mpr hA.le) hs)
    (intervalIntegrable_of_integrableOn_Icc_any hAzg hs hr)
  rw [hz_a r hr, hz_a s hs, ← hadj]; abel

/-- **Duhamel (variation-of-constants) formula for `ODE.l1LinearPropagator`**
(AC + a.e. derivative form). -/
theorem l1LinearPropagator_duhamel {A : ℝ → E →L[ℝ] E} {g z : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t) + g t) t) :
    ∀ t ∈ Icc a b, z t = l1LinearPropagator A t a (z a) +
      ∫ τ in a..t, l1LinearPropagator A t τ (g τ) := by
  have hAs := isStronglyIntegrableLinearOn_of_aestronglyMeasurable hab hA hAnorm
  intro t ht
  have hduh := eq_strongLinearPropagator_add_intervalIntegral_of_ae_hasDerivAt hAs hg
    (left_mem_Icc.mpr hab) hz_ac hz_deriv t ht
  have hl_at : l1LinearPropagator A t a = strongLinearPropagator A t a :=
    l1LinearPropagator_eq_strongLinearPropagator
      (hA.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
      (hAnorm.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2))
  have hl_int : (∫ τ in a..t, l1LinearPropagator A t τ (g τ)) =
      ∫ τ in a..t, strongLinearPropagator A t τ (g τ) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht.1] at hτ
      have hsub : uIcc τ t ⊆ Icc a b := by
        rw [uIcc_of_le hτ.2]; exact Icc_subset_Icc hτ.1.le ht.2
      rw [l1LinearPropagator_eq_strongLinearPropagator (hA.mono_set hsub) (hAnorm.mono_set hsub)])
  rw [hl_at, hl_int]; exact hduh

/-- **Duhamel (variation-of-constants) formula for `ODE.l1LinearPropagator`** (integral form). -/
theorem l1LinearPropagator_duhamel_of_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E} {g z : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_int : ∀ t ∈ Icc a b, z t = z a + ∫ τ in a..t, (A τ (z τ) + g τ)) :
    ∀ t ∈ Icc a b, z t = l1LinearPropagator A t a (z a) +
      ∫ τ in a..t, l1LinearPropagator A t τ (g τ) := by
  have h_ac_deriv := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab ((isCaratheodoryLipschitzOn_linear hab hA hAnorm hg).integrableOn_comp hz_cont)).mpr
      hz_int
  exact l1LinearPropagator_duhamel hab hA hAnorm hg h_ac_deriv.1 h_ac_deriv.2

/-- **Duhamel Coppel--Lozinskii norm bound for `ODE.l1LinearPropagator`**
(AC + a.e. derivative form). -/
theorem norm_l1LinearPropagator_duhamel_le {A : ℝ → E →L[ℝ] E} {g z : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hz_ac : AbsolutelyContinuousOnInterval z a b)
    (hz_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt z (A t (z t) + g t) t) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ ‖z a‖ * Real.exp (∫ τ in a..t, (A τ).logNorm) +
      ∫ τ in a..t, Real.exp (∫ ξ in τ..t, (A ξ).logNorm) * ‖g τ‖ := fun t ht ↦
  norm_strongLinearPropagator_duhamel_le_of_ae_hasDerivAt
    (isStronglyIntegrableLinearOn_of_aestronglyMeasurable hab hA hAnorm) hg
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integrableOn_logNorm hA hAnorm))
    (Eventually.of_forall fun _ ↦ le_rfl) hz_ac hz_deriv (left_mem_Icc.mpr hab) ht ht.1

/-- **Duhamel Coppel--Lozinskii norm bound for `ODE.l1LinearPropagator`** (integral form). -/
theorem norm_l1LinearPropagator_duhamel_le_of_eq_add_intervalIntegral {A : ℝ → E →L[ℝ] E}
    {g z : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (hz_cont : ContinuousOn z (Icc a b))
    (hz_int : ∀ t ∈ Icc a b, z t = z a + ∫ τ in a..t, (A τ (z τ) + g τ)) :
    ∀ t ∈ Icc a b, ‖z t‖ ≤ ‖z a‖ * Real.exp (∫ τ in a..t, (A τ).logNorm) +
      ∫ τ in a..t, Real.exp (∫ ξ in τ..t, (A ξ).logNorm) * ‖g τ‖ := by
  have h_ac_deriv := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab ((isCaratheodoryLipschitzOn_linear hab hA hAnorm hg).integrableOn_comp hz_cont)).mpr
      hz_int
  exact norm_l1LinearPropagator_duhamel_le hab hA hAnorm hg h_ac_deriv.1 h_ac_deriv.2

end Duhamel

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- **Concrete scalar inhomogeneous Duhamel witness**: for `z'(t) = -z(t) + 1` on `[0, T]`,
`ODE.l1LinearPropagator_duhamel` evaluates `z t = exp (-t) * z₀ + (1 - exp (-t))` and
`ODE.norm_l1LinearPropagator_duhamel_le` bounds `|z t|` by `|z₀| * exp (-t) + (1 - exp (-t))`. -/
theorem l1LinearPropagator_duhamel_neg_id_one {T : ℝ} (hT : 0 ≤ T) (z₀ : ℝ) :
    let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ -(1 : ℝ →L[ℝ] ℝ)
    let g : ℝ → ℝ := fun _ ↦ 1
    let z : ℝ → ℝ := fun t ↦ 1 + (z₀ - 1) * Real.exp (-t)
    ∀ t ∈ Icc 0 T,
      z t = l1LinearPropagator A t 0 (z 0) + ∫ τ in (0 : ℝ)..t, l1LinearPropagator A t τ (g τ) ∧
      z t = Real.exp (-t) * z₀ + (1 - Real.exp (-t)) ∧
      ‖z t‖ ≤ ‖z₀‖ * Real.exp (-t) + (1 - Real.exp (-t)) := by
  intro A g z t ht
  have hz_deriv : ∀ r : ℝ, HasDerivAt z (A r (z r) + g r) r := fun r ↦
    ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_const r (z₀ - 1)).mul
      (hasDerivAt_neg r).exp)).congr_deriv (by simp [A, g, z])
  have hz_ac : AbsolutelyContinuousOnInterval z 0 T :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.neg.comp_of_contDiffAt
      (φ := fun u ↦ 1 + (z₀ - 1) * Real.exp u)
      fun _ _ ↦ (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).contDiffAt).congr
      fun _ _ ↦ rfl
  have hA_meas : AEStronglyMeasurable A (volume.restrict (Icc 0 T)) := aestronglyMeasurable_const
  have hg_int : IntegrableOn g (Icc 0 T) :=
    integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)
  have hA_norm : IntegrableOn (fun τ ↦ ‖A τ‖) (Icc 0 T) := by
    simpa only [A, norm_neg, norm_one] using hg_int
  have hlog : ∀ τ : ℝ, (A τ).logNorm = -1 := fun _ ↦ by
    simpa [A] using ContinuousLinearMap.logNorm_smul_one (E := ℝ) (-1)
  have hint_g : (∫ τ in (0 : ℝ)..t, Real.exp (∫ ξ in τ..t, (A ξ).logNorm) * ‖g τ‖) =
      1 - Real.exp (-t) := by
    rw [show (∫ τ in (0 : ℝ)..t, Real.exp (∫ ξ in τ..t, (A ξ).logNorm) * ‖g τ‖) =
        ∫ τ in (0 : ℝ)..t, Real.exp (τ - t) from intervalIntegral.integral_congr_ae
        (Eventually.of_forall fun τ _ ↦ by simp [hlog, g, intervalIntegral.integral_const])]
    simpa [sub_zero, zero_sub, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ Real.exp (τ - t))
      (fun τ _ ↦ (((hasDerivAt_id τ).sub_const t).exp).congr_deriv (by simp))
      ((by fun_prop : Continuous fun τ : ℝ ↦ Real.exp (τ - t)).intervalIntegrable 0 t)
  have hnorm := norm_l1LinearPropagator_duhamel_le hT hA_meas hA_norm hg_int hz_ac
    (Eventually.of_forall hz_deriv) t ht
  rw [show (∫ τ in (0 : ℝ)..t, (A τ).logNorm) = -t by
        simp [hlog, intervalIntegral.integral_const],
    hint_g, show z 0 = z₀ by simp [z]] at hnorm
  exact ⟨l1LinearPropagator_duhamel hT hA_meas hA_norm hg_int hz_ac
    (Eventually.of_forall hz_deriv) t ht, by dsimp only [z]; ring, hnorm⟩

/-- **Discontinuous piecewise-indicator Duhamel witness**: for `A(t) = -1_{(1,2]}(t) · 1` and
`g(t) = 1_{[0,1]}(t)` on `[0, 2]` with `z(0) = 0`,
`ODE.eq_strongLinearPropagator_add_intervalIntegral` and
`ODE.norm_strongLinearPropagator_duhamel_le` attain the exact terminal value `exp (-1)`. -/
theorem strongLinearPropagator_indicator_duhamel :
    let χ₁ : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    let χ₂ : ℝ → ℝ := (Ioc (1 : ℝ) 2).indicator (fun _ ↦ 1)
    let A : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (-χ₂ t) • (1 : ℝ →L[ℝ] ℝ)
    let z : ℝ → ℝ := fun t ↦ if t ≤ 1 then t else Real.exp (1 - t)
    z 2 = strongLinearPropagator A 2 0 (z 0) +
        ∫ τ in (0 : ℝ)..2, strongLinearPropagator A 2 τ (χ₁ τ) ∧
      z 2 = Real.exp (-1) ∧
      ‖z 2‖ ≤ ‖z 0‖ * Real.exp (∫ τ in (0 : ℝ)..2, (-χ₂ τ)) +
        ∫ τ in (0 : ℝ)..2, Real.exp (∫ ξ in τ..2, (-χ₂ ξ)) * ‖χ₁ τ‖ := by
  intro χ₁ χ₂ A z
  have h02 : (0 : ℝ) ≤ 2 := by norm_num
  have hc := integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Icc (0 : ℝ) 2)
    (hs := measure_Icc_lt_top.ne)
  have hχ₁_int : IntegrableOn χ₁ (Icc 0 2) := hc.indicator measurableSet_Icc
  have hχ₂_int : IntegrableOn χ₂ (Icc 0 2) := hc.indicator measurableSet_Ioc
  have hA_strong : IsStronglyIntegrableLinearOn A 0 2 (fun _ ↦ 1) := by
    refine ⟨h02, hc, Eventually.of_forall fun _ ↦ zero_le_one,
      fun _ ↦ (((measurable_const.indicator measurableSet_Ioc).neg).mul
        measurable_const).aestronglyMeasurable, Eventually.of_forall fun t ↦ ?_⟩
    rw [show A t = (-χ₂ t) • (1 : ℝ →L[ℝ] ℝ) from rfl, norm_smul, Real.norm_eq_abs, abs_neg,
      norm_one, mul_one]
    by_cases ht : t ∈ Ioc (1 : ℝ) 2 <;> simp [χ₂, ht]
  have hz_cont : ContinuousOn z (Icc 0 2) := by
    have hL : ContinuousOn z (Icc 0 1) := continuousOn_id.congr fun t ht ↦ by simp [z, ht.2]
    have hR : ContinuousOn z (Icc 1 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (1 - t)).continuousOn.congr fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | h1t
        · simp [z]
        · simp [z, not_le.mpr h1t]
    simpa [Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)] using
      hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  have hz_int : ∀ r ∈ Icc (0 : ℝ) 2, z r = z 0 + ∫ τ in (0 : ℝ)..r, (A τ (z τ) + χ₁ τ) := by
    intro r hr
    rw [show z 0 = 0 by simp [z], zero_add]
    have hcongr_01 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ τ, τ ∈ uIoc 0 t → A τ (z τ) + χ₁ τ = 1 :=
      fun t ht ↦ Eventually.of_forall fun τ hτ ↦ by
        rw [uIoc_of_le ht.1] at hτ
        have hτ1 : τ ≤ 1 := hτ.2.trans ht.2
        simp [A, χ₁, χ₂, not_lt.mpr hτ1, Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hτ.1.le, hτ1⟩)]
    rcases le_or_gt r 1 with hr1 | hr1
    · dsimp only [z]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h,
        intervalIntegral.integral_congr_ae (hcongr_01 r ⟨hr.1, hr1⟩)]; simp
    · have h_all := (hA_strong.isCaratheodoryLipschitzOn_apply hχ₁_int).integrableOn_comp hz_cont
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrableOn_Icc h_all ⟨le_rfl, h02⟩ ⟨zero_le_one, by norm_num⟩
          zero_le_one)
        (intervalIntegrable_of_integrableOn_Icc h_all ⟨zero_le_one, by norm_num⟩ hr hr1.le)
      have h01 : (∫ τ in (0 : ℝ)..1, (A τ (z τ) + χ₁ τ)) = 1 := by
        rw [intervalIntegral.integral_congr_ae (hcongr_01 1 ⟨zero_le_one, le_rfl⟩)]; simp
      have h1r : (∫ τ in (1 : ℝ)..r, (A τ (z τ) + χ₁ τ)) = Real.exp (1 - r) - 1 := by
        rw [show (∫ τ in (1 : ℝ)..r, (A τ (z τ) + χ₁ τ)) = ∫ τ in (1 : ℝ)..r, -Real.exp (1 - τ)
          from intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ by
            rw [uIoc_of_le hr1.le] at hτ
            simp [A, χ₁, χ₂, z, hτ.1, hτ.2.trans hr.2, not_le.mpr hτ.1])]
        simpa [sub_self, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun τ ↦ Real.exp (1 - τ)) (f' := fun τ ↦ -Real.exp (1 - τ))
          (fun τ _ ↦ (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).exp).congr_deriv
            (by simp))
          ((by fun_prop : Continuous fun τ : ℝ ↦ -Real.exp (1 - τ)).intervalIntegrable 1 r)
      dsimp only [z]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr1), ← hadj, h01, h1r]; ring
  exact ⟨eq_strongLinearPropagator_add_intervalIntegral hA_strong hχ₁_int
      (left_mem_Icc.mpr h02) hz_cont hz_int 2 (right_mem_Icc.mpr h02),
    by norm_num [z],
    norm_strongLinearPropagator_duhamel_le hA_strong hχ₁_int
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h02).mpr hχ₂_int.neg)
      (Eventually.of_forall fun τ ↦ by
        simpa [A] using le_of_eq (ContinuousLinearMap.logNorm_smul_one (E := ℝ) (-χ₂ τ)))
      hz_cont hz_int (left_mem_Icc.mpr h02) (right_mem_Icc.mpr h02) h02⟩

/-- **Non-norm-measurable strongly integrable separation witness**: on `ℓ¹(ℝ)`, the coordinate
projection family `P t x := lp.single 1 t (x t)` is strongly integrable on `[0, 1]` with
weight `1`, is NOT operator-norm `AEStronglyMeasurable` on `[0, 1]`, and generates the identity
propagator `strongLinearPropagator P t 0 = 1` for all `t ∈ [0, 1]`. -/
theorem isStronglyIntegrableLinearOn_lpSingle_not_aestronglyMeasurable :
    let E := lp (fun _ : ℝ ↦ ℝ) 1
    let P : ℝ → E →L[ℝ] E := fun t ↦
      LinearMap.mkContinuous
        { toFun := fun x ↦ lp.single 1 t (x t)
          map_add' := fun x y ↦ by
            dsimp only [E] at x y; rw [FunLike.coe_add, Pi.add_apply, lp.single_add]
          map_smul' := fun c x ↦ by
            dsimp only [E] at x; rw [FunLike.coe_smul, Pi.smul_apply, lp.single_smul]; rfl }
        1
        fun x ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [one_mul, lp.norm_single (E := fun _ : ℝ ↦ ℝ) zero_lt_one]
          exact lp.norm_apply_le_norm (p := 1) one_ne_zero x t
    IsStronglyIntegrableLinearOn P 0 1 (fun _ ↦ 1) ∧
      ¬ AEStronglyMeasurable P (volume.restrict (Icc 0 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, strongLinearPropagator P t 0 = 1 := by
  intro E P
  have hP_null : ∀ x : E, (fun τ ↦ P τ x) =ᵐ[volume] 0 := fun x ↦ by
    have hsupp : ({τ : ℝ | x τ ≠ 0}).Countable := by
      simpa [Function.support] using (lp.memℓp x).summable (by norm_num) |>.countable_support
    filter_upwards [ae_iff.mpr (by simpa [Function.support] using hsupp.measure_zero volume)]
      with τ hτ; simp [P, hτ]
  have hP_strong : IsStronglyIntegrableLinearOn P 0 1 (fun _ ↦ 1) :=
    ⟨zero_le_one, integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ zero_le_one,
      fun x ↦ aestronglyMeasurable_zero.congr (ae_restrict_of_ae (hP_null x).symm),
      Eventually.of_forall fun t ↦ LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  have hP_not : ¬ AEStronglyMeasurable P (volume.restrict (Icc 0 1)) := by
    intro hmeas
    let Q := hmeas.mk P
    let S : Set ℝ := Icc 0 1 ∩ {t : ℝ | P t = Q t}
    obtain ⟨D, hDc, hDd⟩ := hmeas.stronglyMeasurable_mk.isSeparable_range.mono
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht.2.symm⟩ : P '' S ⊆ range Q)
    have hdist : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 ≤ dist (P t₁) (P t₂) := by
      intro t₁ _ t₂ _ hne
      let e₁ : E := lp.single 1 t₁ 1
      have he₁ : ‖e₁‖ = 1 := by simp [e₁, lp.norm_single zero_lt_one]
      have hPe₁ : P t₁ e₁ = e₁ := by simp [P, e₁, E]
      have hPe₂ : P t₂ e₁ = 0 := by simp [P, e₁, E, hne.symm]
      exact (show (1 : ℝ) = ‖(P t₁ - P t₂) e₁‖ by simp [hPe₁, hPe₂, he₁]).trans_le
        (((P t₁ - P t₂).le_opNorm e₁).trans_eq (by rw [he₁, mul_one, dist_eq_norm]))
    have hchoose : ∀ t : S, ∃ d ∈ D, dist (P t) d < 1 / 2 := fun t ↦
      Metric.mem_closure_iff.mp (hDd ⟨t, t.property, rfl⟩) (1 / 2) (by norm_num)
    let φ : S → D := fun t ↦ ⟨(hchoose t).choose, (hchoose t).choose_spec.1⟩
    have hinj : Injective φ := fun t₁ t₂ hφ ↦ by
      by_contra hne
      have hd1 := (hchoose t₁).choose_spec.2
      have hd2 := (hchoose t₂).choose_spec.2
      have hdeq : (hchoose t₁).choose = (hchoose t₂).choose := congrArg Subtype.val hφ
      rw [← hdeq] at hd2
      have h1 := hdist t₁ t₁.property t₂ t₂.property (Subtype.coe_ne_coe.mpr hne)
      linarith [dist_triangle_right (P ↑t₁) (P ↑t₂) (hchoose ↑t₁).choose]
    have hS_cnt : S.Countable := have := hDc.to_subtype; hinj.countable
    have hN_vol : volume (Icc (0 : ℝ) 1 \ S) = 0 := by
      have hc : volume.restrict (Icc (0 : ℝ) 1) {t : ℝ | P t ≠ Q t} = 0 := hmeas.ae_eq_mk
      rw [Measure.restrict_apply' measurableSet_Icc] at hc
      convert hc using 2; ext t; simp [S, Set.mem_sdiff, mem_inter_iff, and_comm]
    have hIcc_vol : volume (Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun t ht ↦ by by_cases hts : t ∈ S <;> simp [hts, ht])
        (measure_union_null (hS_cnt.measure_zero volume) hN_vol)
    simp [Real.volume_Icc] at hIcc_vol
  refine ⟨hP_strong, hP_not, fun t ht ↦ ?_⟩
  ext1 x
  have h_eq := eq_strongLinearPropagator_apply (z := fun _ ↦ x) (s := 0) (t := t)
    (hP_strong.mono min_le_max (Icc_subset_Icc (le_min le_rfl ht.1) (max_le zero_le_one ht.2)))
    continuousOn_const fun r _ ↦ by
      rw [intervalIntegral.integral_congr_ae ((hP_null x).mono fun τ hτ _ ↦ hτ)]; simp
  simpa using h_eq.symm

end Witnesses

end ODE
