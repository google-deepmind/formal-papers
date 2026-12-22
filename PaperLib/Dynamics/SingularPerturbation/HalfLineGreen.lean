module

public import PaperLib.Dynamics.SingularPerturbation.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.HeineCantor
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.ODE.LyapunovPerron.Basic
public import TauCeti.Analysis.ODE.LyapunovPerron.Linear

import PaperLib.Dynamics.CenterManifoldReduction.Attraction
import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Weighted Half-Line Green Kernels and Fast Spectral Decay Bounds

Banach-space building blocks on `ℝ≥0 →ᵇ X` and finite-dimensional spectral semigroup estimates for
forward half-line invariant manifolds and singular-perturbation foliations: exponential
weight-shift contractions, bilinear pointwise continuous-linear-map evaluation, $C^k$ regularity
of compactly supported weighted superposition operators, shifted half-line homogeneous and
Lyapunov--Perron Green operators, spectral intertwining vanishing, subspace Duhamel--Grönwall
bounds, and uniform fast exponential decay over compact slow base sets.

## Main declarations

* `Dynamics.decayShiftCLM`, `Dynamics.bcfApplyCLM`: weight-shift contraction
  $(S_\nu u)(t) = e^{-\nu t} u(t)$ and bilinear evaluation $(\Phi, w) \mapsto (t \mapsto
  \Phi(t)(w(t)))$ on `ℝ≥0 →ᵇ ·`.
* `Dynamics.compWeighted`, `Dynamics.continuous_compWeighted`,
  `Dynamics.hasFDerivAt_compWeighted`, `Dynamics.contDiff_compWeighted`: weighted superposition
  $u \mapsto (t \mapsto e^{-\delta t} g(e^{\eta t} u(t)))$ for compactly supported $g$ and its
  $C^k$ smoothness when $(k + 1)\eta < \delta$.
* `Dynamics.shiftLinearGen`, `Dynamics.halfHomCLM`, `Dynamics.norm_exp_shiftLinearGen_proj_le`,
  `Dynamics.norm_exp_shiftLinearGen_sub_proj_le`,
  `Dynamics.decayShiftCLM_lyapunovPerronIntegralCLM`: shifted linear generator $A_0 - \eta I$,
  bounded half-line homogeneous operator, shifted exponential dichotomy bounds, and scale-shift
  intertwining for `ContinuousLinearMap.lyapunovPerronIntegralCLM`.
* `Dynamics.eq_zero_of_intertwining_spectral`, `Dynamics.norm_le_mul_exp_on_subspace`,
  `Dynamics.exists_uniform_fast_decay_pair`: spectral Sylvester-intertwining vanishing, subspace
  exponential Grönwall bound, and uniform fast exponential contraction over compact $K_s$.
* `Dynamics.exists_nontrivial_halfHomCLM`, `Dynamics.not_exists_uniform_forward_bound_id_smul`:
  positive and negative `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Dynamics

open Asymptotics Filter MeasureTheory Metric NormedSpace Polynomial Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### Section 1: Weight shifts, bilinear evaluation, and $C^k$ weighted superposition -/

section WeightedSuperposition

/-- Exponential decay-shift continuous linear operator $(S_\nu u)(t) = e^{-\nu t} u(t)$ on
`ℝ≥0 →ᵇ X` for $\nu \ge 0$. -/
noncomputable def decayShiftCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ℝ} (hν : 0 ≤ ν) : (ℝ≥0 →ᵇ X) →L[ℝ] (ℝ≥0 →ᵇ X) :=
  let Fmap : (ℝ≥0 →ᵇ X) →ₗ[ℝ] (ℝ≥0 →ᵇ X) :=
    { toFun := fun u ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ≥0 ↦ Real.exp (-ν * (t : ℝ)) • u t)
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul u.continuous)
        ‖u‖ (fun t ↦ by
          have hexp1 : Real.exp (-ν * (t : ℝ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact (mul_le_mul hexp1 (u.norm_coe_le_norm t) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul _))
      map_add' := fun u₁ u₂ ↦ BoundedContinuousFunction.ext fun t ↦ smul_add _ (u₁ t) (u₂ t)
      map_smul' := fun c u ↦ BoundedContinuousFunction.ext fun t ↦ smul_comm _ c (u t) }
  Fmap.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun t ↦ ?_
    change ‖Real.exp (-ν * (t : ℝ)) • u t‖ ≤ ‖u‖
    have hexp1 : Real.exp (-ν * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul hexp1 (u.norm_coe_le_norm t) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)

/-- Pointwise evaluation of `Dynamics.decayShiftCLM`. -/
@[simp]
theorem decayShiftCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ℝ} (hν : 0 ≤ ν) (u : ℝ≥0 →ᵇ X) (t : ℝ≥0) :
    decayShiftCLM hν u t = Real.exp (-ν * (t : ℝ)) • u t := rfl

/-- Contractive norm bound $\|S_\nu u\| \le \|u\|$ for `Dynamics.decayShiftCLM`. -/
lemma norm_decayShiftCLM_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : ℝ} (hν : 0 ≤ ν) (u : ℝ≥0 →ᵇ X) : ‖decayShiftCLM hν u‖ ≤ ‖u‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg u)).mpr fun t ↦ ?_
  have hexp1 : Real.exp (-ν * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
  rw [decayShiftCLM_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul hexp1 (u.norm_coe_le_norm t) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Semigroup composition law for `Dynamics.decayShiftCLM` across $\eta_1 \le \eta_2 \le \eta_3$. -/
lemma decayShiftCLM_sub_trans {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η₁ η₂ η₃ : ℝ} (h₁₂ : η₁ ≤ η₂) (h₂₃ : η₂ ≤ η₃) (u : ℝ≥0 →ᵇ X) :
    decayShiftCLM (sub_nonneg.mpr h₂₃) (decayShiftCLM (sub_nonneg.mpr h₁₂) u) =
      decayShiftCLM (sub_nonneg.mpr (h₁₂.trans h₂₃)) u :=
  BoundedContinuousFunction.ext fun t ↦ by
    rw [decayShiftCLM_apply, decayShiftCLM_apply, decayShiftCLM_apply, smul_smul, ← Real.exp_add]
    congr 2
    ring

/-- Bilinear continuous linear operator $(\Phi, w) \mapsto (t \mapsto \Phi(t)(w(t)))$ on bounded
continuous functions on $\mathbb{R}_{\ge 0}$. -/
noncomputable def bcfApplyCLM.{u} {Z Y : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (ℝ≥0 →ᵇ (Z →L[ℝ] Y)) →L[ℝ] (ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Y) :=
  let Bmap : (ℝ≥0 →ᵇ (Z →L[ℝ] Y)) →ₗ[ℝ] ((ℝ≥0 →ᵇ Z) →L[ℝ] (ℝ≥0 →ᵇ Y)) :=
    { toFun := fun Φ ↦
        let Fmap : (ℝ≥0 →ᵇ Z) →ₗ[ℝ] (ℝ≥0 →ᵇ Y) :=
          { toFun := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroup
              (fun t : ℝ≥0 ↦ Φ t (w t)) (Φ.continuous.clm_apply w.continuous) (‖Φ‖ * ‖w‖)
              (fun t ↦ ((Φ t).le_opNorm (w t)).trans (mul_le_mul (Φ.norm_coe_le_norm t)
                (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg Φ)))
            map_add' := fun w₁ w₂ ↦
              BoundedContinuousFunction.ext fun t ↦ map_add (Φ t) (w₁ t) (w₂ t)
            map_smul' := fun c w ↦ BoundedContinuousFunction.ext fun t ↦ map_smul (Φ t) c (w t) }
        Fmap.mkContinuous ‖Φ‖ fun w ↦ (BoundedContinuousFunction.norm_le
          (mul_nonneg (norm_nonneg Φ) (norm_nonneg w))).mpr fun t ↦ ((Φ t).le_opNorm (w t)).trans
          (mul_le_mul (Φ.norm_coe_le_norm t) (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg Φ))
      map_add' := fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ BoundedContinuousFunction.ext fun _ ↦ rfl }
  Bmap.mkContinuous (1 : ℝ) fun Φ ↦ by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun w ↦ ?_
    exact (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg Φ) (norm_nonneg w))).mpr
      fun t ↦ ((Φ t).le_opNorm (w t)).trans (mul_le_mul (Φ.norm_coe_le_norm t)
        (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg Φ))

/-- Pointwise evaluation of `Dynamics.bcfApplyCLM`. -/
@[simp]
theorem bcfApplyCLM_apply.{u} {Z Y : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Φ : ℝ≥0 →ᵇ (Z →L[ℝ] Y)) (w : ℝ≥0 →ᵇ Z)
    (t : ℝ≥0) : bcfApplyCLM Φ w t = Φ t (w t) := rfl

/-- Submultiplicative norm bound $\|\mathrm{bcfApplyCLM}(\Phi)(w)\| \le \|\Phi\| \|w\|$. -/
lemma norm_bcfApplyCLM_apply_le.{u} {Z Y : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Φ : ℝ≥0 →ᵇ (Z →L[ℝ] Y)) (w : ℝ≥0 →ᵇ Z) :
    ‖bcfApplyCLM Φ w‖ ≤ ‖Φ‖ * ‖w‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg Φ) (norm_nonneg w))).mpr fun t ↦
    ((Φ t).le_opNorm (w t)).trans (mul_le_mul (Φ.norm_coe_le_norm t)
      (w.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg Φ))

/-- Weighted half-line superposition operator
$(u \mapsto (t \mapsto e^{-\delta t} g(e^{\eta t} u(t))))$ on `ℝ≥0 →ᵇ Z` for continuous compactly
supported $g \colon Z \to Y$ and $\delta \ge 0$. -/
noncomputable def compWeighted {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (η : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {g : Z → Y}
    (hg : Continuous g) (hg_cpt : HasCompactSupport g) (u : ℝ≥0 →ᵇ Z) : ℝ≥0 →ᵇ Y :=
  let M : ℝ := (hg.bounded_above_of_compact_support hg_cpt).choose
  have hM : ∀ z : Z, ‖g z‖ ≤ M := (hg.bounded_above_of_compact_support hg_cpt).choose_spec
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ≥0 ↦ Real.exp (-δ * (t : ℝ)) • g (Real.exp (η * (t : ℝ)) • u t))
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
      (hg.comp ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
        u.continuous)))
    (max 0 M) fun t ↦ by
      have hexp1 : Real.exp (-δ * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul hexp1 ((hM _).trans (le_max_right 0 M))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Pointwise evaluation of `Dynamics.compWeighted`. -/
@[simp]
theorem compWeighted_apply {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (η : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {g : Z → Y}
    (hg : Continuous g) (hg_cpt : HasCompactSupport g) (u : ℝ≥0 →ᵇ Z) (t : ℝ≥0) :
    compWeighted η hδ hg hg_cpt u t =
      Real.exp (-δ * (t : ℝ)) • g (Real.exp (η * (t : ℝ)) • u t) := rfl

private lemma exists_exp_tail_cutoff {c C ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ C * Real.exp (-c * T) < ε := by
  have hlim : Tendsto (fun T : ℝ ↦ C * Real.exp (-c * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ C * Real.exp (-(c * T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul C
    exact h1.congr fun T ↦ by rw [neg_mul]
  exact ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (Iio_mem_nhds hε))).exists

/-- Continuity of `Dynamics.compWeighted` whenever $\eta \ge 0$ and $\delta > 0$. -/
theorem continuous_compWeighted {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 < δ) {g : Z → Y}
    (hg : Continuous g) (hg_cpt : HasCompactSupport g) :
    Continuous (compWeighted η hδ.le hg hg_cpt) := by
  have hug : UniformContinuous g := hg_cpt.uniformContinuous_of_continuous hg
  obtain ⟨M₀, hM₀⟩ := hg.bounded_above_of_compact_support hg_cpt
  let M : ℝ := max 1 M₀
  have hM_bd (z : Z) : ‖g z‖ ≤ M := (hM₀ z).trans (le_max_right 1 M₀)
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp hug (ε / 2) (half_pos hε)
  obtain ⟨T, hT_pos, hT_bd⟩ := exists_exp_tail_cutoff (C := 2 * M) hδ (half_pos hε)
  refine ⟨ρ * Real.exp (-η * T), by positivity, fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun t ↦ ?_)
    (half_lt_self hε)
  change ‖Real.exp (-δ * (t : ℝ)) • g (Real.exp (η * (t : ℝ)) • u t) -
    Real.exp (-δ * (t : ℝ)) • g (Real.exp (η * (t : ℝ)) • u₀ t)‖ ≤ ε / 2
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  by_cases ht : (t : ℝ) ≤ T
  · have hdist : dist (Real.exp (η * (t : ℝ)) • u t) (Real.exp (η * (t : ℝ)) • u₀ t) < ρ := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp_le : Real.exp (η * (t : ℝ)) ≤ Real.exp (η * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hη)
      calc Real.exp (η * (t : ℝ)) * ‖u t - u₀ t‖
          ≤ Real.exp (η * T) * ‖u - u₀‖ :=
            mul_le_mul hexp_le ((u - u₀).norm_coe_le_norm t) (norm_nonneg _) (Real.exp_nonneg _)
        _ < Real.exp (η * T) * (ρ * Real.exp (-η * T)) :=
            mul_lt_mul_of_pos_left hu (Real.exp_pos _)
        _ = ρ := by
            rw [mul_left_comm, ← Real.exp_add]
            ring_nf
            simp
    have hexp1 : Real.exp (-δ * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    have hgt : ‖g (Real.exp (η * (t : ℝ)) • u t) - g (Real.exp (η * (t : ℝ)) • u₀ t)‖ ≤ ε / 2 :=
      dist_eq_norm (g (Real.exp (η * (t : ℝ)) • u t)) (g (Real.exp (η * (t : ℝ)) • u₀ t)) ▸
        (hρ hdist).le
    exact (mul_le_mul hexp1 hgt (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · push Not at ht
    have h2M : ‖g (Real.exp (η * (t : ℝ)) • u t) - g (Real.exp (η * (t : ℝ)) • u₀ t)‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans
        (by linarith [hM_bd (Real.exp (η * (t : ℝ)) • u t), hM_bd (Real.exp (η * (t : ℝ)) • u₀ t)])
    have hexpT : Real.exp (-δ * (t : ℝ)) ≤ Real.exp (-δ * T) := Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-δ * (t : ℝ)) *
            ‖g (Real.exp (η * (t : ℝ)) • u t) - g (Real.exp (η * (t : ℝ)) • u₀ t)‖
        ≤ Real.exp (-δ * T) * (2 * M) :=
          mul_le_mul hexpT h2M (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ε / 2 := by linarith

/-- Fréchet differentiability of `Dynamics.compWeighted` when $0 < \eta < \delta$ and
$g \in C^1_c(Z, Y)$. -/
theorem hasFDerivAt_compWeighted.{u} {Z Y : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {η δ : ℝ} (hη : 0 < η) (hηδ : η < δ)
    {g : Z → Y} (hg : ContDiff ℝ 1 g) (hg_cpt : HasCompactSupport g) (u₀ : ℝ≥0 →ᵇ Z) :
    HasFDerivAt (compWeighted η (hη.trans hηδ).le hg.continuous hg_cpt)
      (bcfApplyCLM
        (compWeighted η (sub_pos.mpr hηδ).le (hg.continuous_fderiv one_ne_zero) (hg_cpt.fderiv ℝ)
          u₀)) u₀ := by
  let g' : Z → Z →L[ℝ] Y := fderiv ℝ g
  have hg'_cont : Continuous g' := hg.continuous_fderiv one_ne_zero
  have hg'_cpt : HasCompactSupport g' := hg_cpt.fderiv ℝ
  have hug' : UniformContinuous g' := hg'_cpt.uniformContinuous_of_continuous hg'_cont
  obtain ⟨M₀, hM₀⟩ := hg'_cont.bounded_above_of_compact_support hg'_cpt
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_max_of_lt_left one_pos
  have hM_bd (z : Z) : ‖g' z‖ ≤ M := (hM₀ z).trans (le_max_right 1 M₀)
  have hgap : 0 < δ - η := sub_pos.mpr hηδ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp hug' (ε / 2) (half_pos hε)
  obtain ⟨T, hT_pos, hT_bd⟩ := exists_exp_tail_cutoff (C := 2 * M) hgap hε
  refine Metric.eventually_nhds_iff.mpr ⟨ρ * Real.exp (-η * T), by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg h))).mpr fun t ↦ ?_
  let z₀ : Z := Real.exp (η * (t : ℝ)) • u₀ t
  let dz : Z := Real.exp (η * (t : ℝ)) • h t
  have hdz : ‖dz‖ ≤ Real.exp (η * (t : ℝ)) * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) (Real.exp_nonneg _)
  have hexp_split : Real.exp (-δ * (t : ℝ)) * Real.exp (η * (t : ℝ)) =
      Real.exp (-(δ - η) * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hterm_eq : (compWeighted η (hη.trans hηδ).le hg.continuous hg_cpt (u₀ + h) -
      compWeighted η (hη.trans hηδ).le hg.continuous hg_cpt u₀ -
      bcfApplyCLM (compWeighted η hgap.le hg'_cont hg'_cpt u₀) h) t =
      Real.exp (-δ * (t : ℝ)) • (g (z₀ + dz) - g z₀ - g' z₀ dz) := by
    rw [sub_apply, sub_apply, compWeighted_apply, compWeighted_apply, bcfApplyCLM_apply,
      compWeighted_apply, add_apply]
    have hlin : (Real.exp (-(δ - η) * (t : ℝ)) • g' z₀) (h t) =
        Real.exp (-δ * (t : ℝ)) • g' z₀ dz := by
      dsimp only [dz]
      rw [smul_apply, ← hexp_split, mul_smul, map_smul]
    dsimp only [z₀, dz]
    rw [smul_add, hlin, ← smul_sub, ← smul_sub]
  rw [hterm_eq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  by_cases ht : (t : ℝ) ≤ T
  · have hdz_lt : ‖dz‖ < ρ := by
      have hexp_le : Real.exp (η * (t : ℝ)) ≤ Real.exp (η * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hη.le)
      calc ‖dz‖ ≤ Real.exp (η * (t : ℝ)) * ‖h‖ := hdz
        _ < Real.exp (η * T) * (ρ * Real.exp (-η * T)) :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg h))
              (mul_lt_mul_of_pos_left hh (Real.exp_pos _))
        _ = ρ := by
            rw [mul_left_comm, ← Real.exp_add]
            ring_nf
            simp
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (s := closedBall z₀ (ρ / 2 + ‖dz‖ / 2)) (x := z₀) (y := z₀ + dz)
      (fun w _ ↦ hg.differentiable one_ne_zero w)
      (fun w hw ↦ by
        rw [Metric.mem_closedBall] at hw
        exact dist_eq_norm (g' w) (g' z₀) ▸ (hρ (by linarith : dist w z₀ < ρ)).le)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
      (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        linarith)
    rw [add_sub_cancel_left] at hmvt
    have hexp1 : Real.exp (-(δ - η) * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    calc Real.exp (-δ * (t : ℝ)) * ‖g (z₀ + dz) - g z₀ - g' z₀ dz‖
        ≤ Real.exp (-δ * (t : ℝ)) * ((ε / 2) * (Real.exp (η * (t : ℝ)) * ‖h‖)) :=
          mul_le_mul_of_nonneg_left
            (hmvt.trans (mul_le_mul_of_nonneg_left hdz (by positivity))) (Real.exp_nonneg _)
      _ = Real.exp (-(δ - η) * (t : ℝ)) * ((ε / 2) * ‖h‖) := by
          linear_combination ((ε / 2) * ‖h‖) * hexp_split
      _ ≤ 1 * (ε * ‖h‖) := mul_le_mul hexp1 (by nlinarith [norm_nonneg h])
          (by positivity) zero_le_one
      _ = ε * ‖h‖ := one_mul _
  · push Not at ht
    have h1 : ‖g (z₀ + dz) - g z₀‖ ≤ M * ‖dz‖ := by
      have hmvt_g := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (x := z₀) (y := z₀ + dz)
        (fun w _ ↦ hg.differentiable one_ne_zero w) (fun w _ ↦ hM_bd w)
        convex_univ (mem_univ _) (mem_univ _)
      rwa [add_sub_cancel_left] at hmvt_g
    have h2 : ‖g' z₀ dz‖ ≤ M * ‖dz‖ :=
      ((g' z₀).le_opNorm dz).trans (mul_le_mul_of_nonneg_right (hM_bd _) (norm_nonneg _))
    have hrem : ‖g (z₀ + dz) - g z₀ - g' z₀ dz‖ ≤ 2 * M * ‖dz‖ :=
      (norm_sub_le _ _).trans (by linarith)
    have hexpT : Real.exp (-(δ - η) * (t : ℝ)) ≤ Real.exp (-(δ - η) * T) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-δ * (t : ℝ)) * ‖g (z₀ + dz) - g z₀ - g' z₀ dz‖
        ≤ Real.exp (-δ * (t : ℝ)) * (2 * M * (Real.exp (η * (t : ℝ)) * ‖h‖)) :=
          mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_left hdz (by positivity)))
            (Real.exp_nonneg _)
      _ = (2 * M * Real.exp (-(δ - η) * (t : ℝ))) * ‖h‖ := by
          linear_combination (2 * M * ‖h‖) * hexp_split
      _ ≤ (2 * M * Real.exp (-(δ - η) * T)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexpT (by positivity)) (norm_nonneg h)
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hT_bd.le (norm_nonneg h)

/-- $C^k$ smoothness of `Dynamics.compWeighted` whenever $0 < \eta$, $(k + 1)\eta < \delta$, and
$g \in C^k_c(Z, Y)$. -/
theorem contDiff_compWeighted.{u} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    ∀ (k : ℕ) {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {η δ : ℝ} (_hη : 0 < η) (hδ : 0 ≤ δ) (_hηδ : ((k + 1 : ℕ) : ℝ) * η < δ)
      {g : Z → Y} (hg : ContDiff ℝ (k : WithTop ℕ∞) g) (hg_cpt : HasCompactSupport g),
      ContDiff ℝ (k : WithTop ℕ∞) (compWeighted η hδ hg.continuous hg_cpt)
  | 0, Y, _, _, η, δ, hη, _, hηδ, g, hg, hg_cpt => by
      have hδ_pos : 0 < δ := by
        push_cast at hηδ
        linarith
      exact contDiff_zero.mpr (continuous_compWeighted hη.le hδ_pos hg.continuous hg_cpt)
  | k + 1, Y, _, _, η, δ, hη, hδ, hηδ, g, hg, hg_cpt => by
      have hηδ1 : η < δ := by
        have hle : (1 : ℝ) * η ≤ ((k + 1 + 1 : ℕ) : ℝ) * η :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1)) hη.le
        linarith
      have hδ' : ((k + 1 : ℕ) : ℝ) * η < δ - η := by
        push_cast at hηδ ⊢
        linarith
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos k)
      have hg' : ContDiff ℝ (k : WithTop ℕ∞) (fderiv ℝ g) := by
        have hg_eq : ContDiff ℝ ((k : WithTop ℕ∞) + 1) g := by exact_mod_cast hg
        exact (contDiff_succ_iff_fderiv.mp hg_eq).2.2
      have hg'_cpt : HasCompactSupport (fderiv ℝ g) := hg_cpt.fderiv ℝ
      have hih := contDiff_compWeighted k hη (sub_pos.mpr hηδ1).le hδ' hg' hg'_cpt
      have hfd (u₀ : ℝ≥0 →ᵇ Z) := hasFDerivAt_compWeighted hη hηδ1 hg1 hg_cpt u₀
      change ContDiff ℝ ((k : WithTop ℕ∞) + 1) (compWeighted η hδ hg.continuous hg_cpt)
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun u₀ ↦ (hfd u₀).differentiableAt, fun hω ↦ by simp at hω, ?_⟩
      have hfderiv_eq : fderiv ℝ (compWeighted η hδ hg.continuous hg_cpt) =
          fun u₀ ↦ bcfApplyCLM (compWeighted η (sub_pos.mpr hηδ1).le hg'.continuous hg'_cpt u₀) :=
        funext fun u₀ ↦ (hfd u₀).fderiv
      rw [hfderiv_eq]
      exact bcfApplyCLM.contDiff.comp hih

/-- Little-$o$ estimate for bilinear evaluation of a Fréchet-differentiable operator family
against a merely continuous curve family at a basepoint $\xi_0$. -/
lemma isLittleO_bcfApplyCLM_sub.{u} {Z Y : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : Z → (ℝ≥0 →ᵇ (Z →L[ℝ] Y))} {DΦ : Z →L[ℝ] (ℝ≥0 →ᵇ (Z →L[ℝ] Y))}
    {w : Z → (ℝ≥0 →ᵇ Z)} {ξ₀ : Z}
    (hΦ : HasFDerivAt Φ DΦ ξ₀) (hw : ContinuousAt w ξ₀) :
    (fun ζ : Z ↦ bcfApplyCLM (Φ (ξ₀ + ζ) - Φ ξ₀) (w (ξ₀ + ζ)) -
      bcfApplyCLM (DΦ ζ) (w ξ₀)) =o[𝓝 0] (id : Z → Z) := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  let Mw : ℝ := ‖w ξ₀‖ + 1
  let MD : ℝ := ‖DΦ‖ + 1
  have hMw_pos : 0 < Mw := by positivity
  have hMD_pos : 0 < MD := by positivity
  have hw0 : Tendsto (fun ζ : Z ↦ w (ξ₀ + ζ)) (𝓝 0) (𝓝 (w ξ₀)) := by
    have hcont_add : Continuous (fun ζ : Z ↦ ξ₀ + ζ) := continuous_const.add continuous_id
    have hc0 : ContinuousAt (fun ζ : Z ↦ ξ₀ + ζ) 0 := hcont_add.continuousAt
    have hw' : ContinuousAt w (ξ₀ + 0) := by rwa [add_zero]
    simpa only [Function.comp_def, add_zero] using (hw'.comp hc0).tendsto
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hw0 (min 1 (ε / (2 * MD))) (lt_min one_pos (by positivity)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hΦ)
      (div_pos hε (mul_pos two_pos hMw_pos)))
  refine Metric.eventually_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ζ hζ ↦ ?_⟩
  have hζ₁ := hδ₁ (lt_of_lt_of_le hζ (min_le_left _ _))
  have hζ₂ := hδ₂ (lt_of_lt_of_le hζ (min_le_right _ _))
  rw [dist_eq_norm] at hζ₁
  have hw_diff_1 : ‖w (ξ₀ + ζ) - w ξ₀‖ < 1 := lt_of_lt_of_le hζ₁ (min_le_left _ _)
  have hw_diff_ε : ‖w (ξ₀ + ζ) - w ξ₀‖ ≤ ε / (2 * MD) := (lt_of_lt_of_le hζ₁ (min_le_right _ _)).le
  have hw_bd : ‖w (ξ₀ + ζ)‖ ≤ Mw := by
    have htr := norm_sub_norm_le (w (ξ₀ + ζ)) (w ξ₀)
    dsimp only [Mw]
    linarith
  have hD_bd : ‖DΦ ζ‖ ≤ MD * ‖ζ‖ :=
    (DΦ.le_opNorm ζ).trans (mul_le_mul_of_nonneg_right (by
      dsimp only [MD]
      linarith) (norm_nonneg ζ))
  have hsplit : bcfApplyCLM (Φ (ξ₀ + ζ) - Φ ξ₀) (w (ξ₀ + ζ)) - bcfApplyCLM (DΦ ζ) (w ξ₀) =
      bcfApplyCLM (Φ (ξ₀ + ζ) - Φ ξ₀ - DΦ ζ) (w (ξ₀ + ζ)) +
        bcfApplyCLM (DΦ ζ) (w (ξ₀ + ζ) - w ξ₀) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hsplit, id_eq]
  have hp1 : ‖bcfApplyCLM (Φ (ξ₀ + ζ) - Φ ξ₀ - DΦ ζ) (w (ξ₀ + ζ))‖ ≤ (ε / 2) * ‖ζ‖ := by
    calc ‖bcfApplyCLM (Φ (ξ₀ + ζ) - Φ ξ₀ - DΦ ζ) (w (ξ₀ + ζ))‖
        ≤ ‖Φ (ξ₀ + ζ) - Φ ξ₀ - DΦ ζ‖ * ‖w (ξ₀ + ζ)‖ := norm_bcfApplyCLM_apply_le _ _
      _ ≤ (ε / (2 * Mw) * ‖ζ‖) * Mw := mul_le_mul hζ₂ hw_bd (norm_nonneg _) (by positivity)
      _ = (ε / 2) * ‖ζ‖ := by field_simp [hMw_pos.ne']
  have hp2 : ‖bcfApplyCLM (DΦ ζ) (w (ξ₀ + ζ) - w ξ₀)‖ ≤ (ε / 2) * ‖ζ‖ := by
    calc ‖bcfApplyCLM (DΦ ζ) (w (ξ₀ + ζ) - w ξ₀)‖
        ≤ ‖DΦ ζ‖ * ‖w (ξ₀ + ζ) - w ξ₀‖ := norm_bcfApplyCLM_apply_le _ _
      _ ≤ (MD * ‖ζ‖) * (ε / (2 * MD)) := mul_le_mul hD_bd hw_diff_ε (norm_nonneg _) (by positivity)
      _ = (ε / 2) * ‖ζ‖ := by field_simp [hMD_pos.ne']
  exact (norm_add_le _ _).trans (by linarith)

end WeightedSuperposition

/-! ### Section 2: Shifted linear generator and half-line homogeneous / Green operators -/

section ShiftedGreenOperators

/-- Shifted linear generator $A_0 - \eta\,\mathrm{id}_Z$ governing weighted curves
$u(t) = e^{-\eta t} z(t)$. -/
noncomputable def shiftLinearGen {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A₀ : Z →L[ℝ] Z) (η : ℝ) : Z →L[ℝ] Z :=
  A₀ - η • 1

/-- Definitional expansion of `Dynamics.shiftLinearGen`. -/
lemma shiftLinearGen_def {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A₀ : Z →L[ℝ] Z) (η : ℝ) : shiftLinearGen A₀ η = A₀ - η • 1 := rfl

/-- Pointwise evaluation of `Dynamics.shiftLinearGen`. -/
@[simp]
lemma shiftLinearGen_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A₀ : Z →L[ℝ] Z) (η : ℝ) (z : Z) : shiftLinearGen A₀ η z = A₀ z - η • z := by
  simp [shiftLinearGen_def, sub_apply, smul_apply]

/-- Any operator commuting with $A_0$ commutes with `Dynamics.shiftLinearGen`. -/
lemma commute_shiftLinearGen {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A₀ P_Z : Z →L[ℝ] Z} (hcomm : Commute A₀ P_Z) (η : ℝ) :
    Commute (shiftLinearGen A₀ η) P_Z :=
  hcomm.sub_left ((Commute.one_left P_Z).smul_left η)

/-- Scalar exponential factorization $e^{t(A_0 - \eta I)} z = e^{-\eta t} e^{t A_0} z$. -/
lemma exp_shiftLinearGen_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (A₀ : Z →L[ℝ] Z) (η t : ℝ) (z : Z) :
    NormedSpace.exp (t • shiftLinearGen A₀ η) z =
      Real.exp (-η * t) • NormedSpace.exp (t • A₀) z := by
  let A : Z →L[ℝ] Z := shiftLinearGen A₀ η
  let φ : ℝ → Z := fun r ↦ Real.exp (-η * r) • NormedSpace.exp (r • A₀) z
  let ψ : ℝ → Z := fun r ↦ NormedSpace.exp (r • (-A)) (φ r)
  have hd (r : ℝ) : HasDerivAt ψ 0 r := by
    have hexp_s : HasDerivAt (fun u : ℝ ↦ Real.exp (-η * u)) (Real.exp (-η * r) * (-η)) r :=
      ((Real.hasDerivAt_exp (-η * r)).comp r ((hasDerivAt_id r).const_mul (-η))).congr_deriv
        (by ring)
    have hd1 : HasDerivAt (fun u ↦ NormedSpace.exp (u • A₀) z)
        (A₀ (NormedSpace.exp (r • A₀) z)) r :=
      ((hasDerivAt_exp_smul_const' A₀ r).clm_apply (hasDerivAt_const r z)).congr_deriv
        (by rw [map_zero, add_zero, mul_apply_eq_comp])
    have hdφ : HasDerivAt φ (A (φ r)) r := (hexp_s.smul hd1).congr_deriv (by
      change Real.exp (-η * r) • A₀ (NormedSpace.exp (r • A₀) z) +
          (Real.exp (-η * r) * (-η)) • NormedSpace.exp (r • A₀) z =
        A₀ (Real.exp (-η * r) • NormedSpace.exp (r • A₀) z) -
          η • (Real.exp (-η * r) • NormedSpace.exp (r • A₀) z)
      rw [map_smul, ← mul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      ring)
    exact ((hasDerivAt_exp_smul_const (-A) r).clm_apply hdφ).congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t 0
  have h0 : ψ 0 = z := by simp [ψ, φ]
  rw [h0] at hconst
  have hinv : NormedSpace.exp (t • A) (ψ t) = φ t := by
    simp only [ψ, smul_neg, ← neg_smul, ← ContinuousLinearMap.exp_add_smul_apply,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  change NormedSpace.exp (t • A) z = φ t
  rw [← hconst, hinv]

/-- Homogeneous forward half-line operator $\xi \mapsto (t \mapsto e^{t(A_0 - \eta I)} P_Z \xi)$
into `ℝ≥0 →ᵇ Z`. -/
noncomputable def halfHomCLM {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (A₀ P_Z : Z →L[ℝ] Z) {K₀ : ℝ≥0}
    (hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖)
    {η : ℝ} (hη : 0 < η) : Z →L[ℝ] (ℝ≥0 →ᵇ Z) :=
  let hbd (ξ : Z) (t : ℝ≥0) :
      ‖NormedSpace.exp ((t : ℝ) • shiftLinearGen A₀ η) (P_Z ξ)‖ ≤ K₀ * ‖ξ‖ := by
    have hexp1 : Real.exp (-η * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    rw [exp_shiftLinearGen_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul hexp1 (hsZ t t.coe_nonneg ξ) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  let Fmap : Z →ₗ[ℝ] (ℝ≥0 →ᵇ Z) :=
    { toFun := fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : ℝ≥0 ↦ NormedSpace.exp ((t : ℝ) • shiftLinearGen A₀ η) (P_Z ξ))
        (((differentiable_exp_smul_const ℝ (shiftLinearGen A₀ η)).continuous.comp
          NNReal.continuous_coe).clm_apply continuous_const)
        (K₀ * ‖ξ‖) (hbd ξ)
      map_add' := fun ξ₁ ξ₂ ↦ BoundedContinuousFunction.ext fun t ↦ by
        change NormedSpace.exp ((t : ℝ) • shiftLinearGen A₀ η) (P_Z (ξ₁ + ξ₂)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun c ξ ↦ BoundedContinuousFunction.ext fun t ↦ by
        change NormedSpace.exp ((t : ℝ) • shiftLinearGen A₀ η) (P_Z (c • ξ)) = _
        rw [map_smul, map_smul]
        rfl }
  Fmap.mkContinuous (K₀ : ℝ) fun ξ ↦
    (BoundedContinuousFunction.norm_le (mul_nonneg K₀.coe_nonneg (norm_nonneg ξ))).mpr (hbd ξ)

/-- Pointwise evaluation of `Dynamics.halfHomCLM`. -/
@[simp]
lemma halfHomCLM_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (A₀ P_Z : Z →L[ℝ] Z) {K₀ : ℝ≥0}
    (hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖)
    {η : ℝ} (hη : 0 < η) (ξ : Z) (t : ℝ≥0) :
    halfHomCLM A₀ P_Z hsZ hη ξ t = NormedSpace.exp ((t : ℝ) • shiftLinearGen A₀ η) (P_Z ξ) := rfl

/-- Operator norm bound $\|\mathrm{halfHomCLM}\| \le K_0$. -/
lemma norm_halfHomCLM_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (A₀ P_Z : Z →L[ℝ] Z) {K₀ : ℝ≥0}
    (hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖)
    {η : ℝ} (hη : 0 < η) : ‖halfHomCLM A₀ P_Z hsZ hη‖ ≤ K₀ := by
  dsimp only [halfHomCLM]
  exact LinearMap.mkContinuous_norm_le _ K₀.coe_nonneg _

/-- Scale-shift intertwining identity for `Dynamics.halfHomCLM`. -/
lemma decayShiftCLM_halfHomCLM {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (A₀ P_Z : Z →L[ℝ] Z) {K₀ : ℝ≥0}
    (hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (ξ : Z) :
    decayShiftCLM (sub_nonneg.mpr hη₁₂) (halfHomCLM A₀ P_Z hsZ hη₁ ξ) =
      halfHomCLM A₀ P_Z hsZ (hη₁.trans_le hη₁₂) ξ :=
  BoundedContinuousFunction.ext fun t ↦ by
    rw [decayShiftCLM_apply, halfHomCLM_apply, halfHomCLM_apply, exp_shiftLinearGen_apply,
      exp_shiftLinearGen_apply, smul_smul, ← Real.exp_add]
    congr 2
    ring

/-- Forward exponential decay bound for `Dynamics.shiftLinearGen` on $\mathrm{ran}(P_Z)$ under a
uniform forward bound on $A_0$. -/
lemma norm_exp_shiftLinearGen_proj_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {A₀ P_Z : Z →L[ℝ] Z} {K₀ : ℝ≥0}
    (hsZ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z, ‖NormedSpace.exp (t • A₀) (P_Z z)‖ ≤ K₀ * ‖z‖)
    {η : ℝ} (hη : 0 < η) (t : ℝ) (ht : 0 ≤ t) (z : Z) :
    ‖NormedSpace.exp (t • shiftLinearGen A₀ η) (P_Z z)‖ ≤
      K₀ * Real.exp (-(η.toNNReal : ℝ) * t) * ‖z‖ := by
  rw [exp_shiftLinearGen_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.coe_toNNReal η hη.le]
  calc Real.exp (-η * t) * ‖NormedSpace.exp (t • A₀) (P_Z z)‖
      ≤ Real.exp (-η * t) * (K₀ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hsZ t ht z) (Real.exp_nonneg _)
    _ = K₀ * Real.exp (-η * t) * ‖z‖ := by ring

/-- Backward exponential decay bound for `Dynamics.shiftLinearGen` on $\mathrm{ran}(I - P_Z)$ when
$0 < \eta \le \alpha_0 / 2$. -/
lemma norm_exp_shiftLinearGen_sub_proj_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {A₀ P_Z : Z →L[ℝ] Z} {K₀ α₀ : ℝ≥0}
    (huZ : ∀ t : ℝ, t ≤ 0 → ∀ z : Z,
      ‖NormedSpace.exp (t • A₀) (z - P_Z z)‖ ≤ K₀ * Real.exp (α₀ * t) * ‖z‖)
    {η : ℝ} (hη : 0 < η) (hηα : η ≤ (α₀ : ℝ) / 2) (t : ℝ) (ht : t ≤ 0) (z : Z) :
    ‖NormedSpace.exp (t • shiftLinearGen A₀ η) (z - P_Z z)‖ ≤
      K₀ * Real.exp ((η.toNNReal : ℝ) * t) * ‖z‖ := by
  rw [exp_shiftLinearGen_apply, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.coe_toNNReal η hη.le]
  have hexp_le : Real.exp (-η * t) * Real.exp ((α₀ : ℝ) * t) ≤ Real.exp (η * t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-η * t) * ‖NormedSpace.exp (t • A₀) (z - P_Z z)‖
      ≤ Real.exp (-η * t) * (K₀ * Real.exp (α₀ * t) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (huZ t ht z) (Real.exp_nonneg _)
    _ = K₀ * (Real.exp (-η * t) * Real.exp ((α₀ : ℝ) * t)) * ‖z‖ := by ring
    _ ≤ K₀ * Real.exp (η * t) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le K₀.coe_nonneg)
          (norm_nonneg z)

/-- Scale-shift intertwining identity for `ContinuousLinearMap.lyapunovPerronIntegralCLM` with
`Dynamics.shiftLinearGen`. -/
lemma decayShiftCLM_lyapunovPerronIntegralCLM {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (A₀ P_Z : Z →L[ℝ] Z) {K₁ K₂ α₁ α₂ : ℝ≥0} {η₁ η₂ : ℝ} (hη₁₂ : η₁ ≤ η₂)
    (hs₁ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z,
      ‖NormedSpace.exp (t • shiftLinearGen A₀ η₁) (P_Z z)‖ ≤ K₁ * Real.exp (-α₁ * t) * ‖z‖)
    (hu₁ : ∀ t : ℝ, t ≤ 0 → ∀ z : Z,
      ‖NormedSpace.exp (t • shiftLinearGen A₀ η₁) (z - P_Z z)‖ ≤ K₁ * Real.exp (α₁ * t) * ‖z‖)
    (hα₁ : 0 < α₁)
    (hs₂ : ∀ t : ℝ, 0 ≤ t → ∀ z : Z,
      ‖NormedSpace.exp (t • shiftLinearGen A₀ η₂) (P_Z z)‖ ≤ K₂ * Real.exp (-α₂ * t) * ‖z‖)
    (hu₂ : ∀ t : ℝ, t ≤ 0 → ∀ z : Z,
      ‖NormedSpace.exp (t • shiftLinearGen A₀ η₂) (z - P_Z z)‖ ≤ K₂ * Real.exp (α₂ * t) * ‖z‖)
    (hα₂ : 0 < α₂) (F : ℝ≥0 →ᵇ Z) :
    decayShiftCLM (sub_nonneg.mpr hη₁₂)
        (ContinuousLinearMap.lyapunovPerronIntegralCLM (shiftLinearGen A₀ η₁) P_Z hs₁ hu₁ hα₁ F) =
      ContinuousLinearMap.lyapunovPerronIntegralCLM (shiftLinearGen A₀ η₂) P_Z hs₂ hu₂ hα₂
        (decayShiftCLM (sub_nonneg.mpr hη₁₂) F) :=
  BoundedContinuousFunction.ext fun t ↦ by
    rw [decayShiftCLM_apply, ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
      ContinuousLinearMap.lyapunovPerronIntegralCLM_apply,
      ContinuousLinearMap.lyapunovPerronIntegral_def,
      ContinuousLinearMap.lyapunovPerronIntegral_def, smul_sub,
      ← intervalIntegral.integral_smul, ← MeasureTheory.integral_smul]
    have hker (s : ℝ) (hs_nn : 0 ≤ s) (v : Z) :
        Real.exp (-(η₂ - η₁) * (t : ℝ)) • NormedSpace.exp (((t : ℝ) - s) • shiftLinearGen A₀ η₁) v =
          NormedSpace.exp (((t : ℝ) - s) • shiftLinearGen A₀ η₂)
            (Real.exp (-(η₂ - η₁) * (s.toNNReal : ℝ)) • v) := by
      rw [Real.coe_toNNReal s hs_nn, map_smul, exp_shiftLinearGen_apply, exp_shiftLinearGen_apply,
        smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    congr 1
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      rw [hker s hs.1 (P_Z (F s.toNNReal)), ← map_smul P_Z, ← decayShiftCLM_apply]
    · refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hker s (t.coe_nonneg.trans hs.le) (F s.toNNReal - P_Z (F s.toNNReal)), smul_sub,
        ← map_smul P_Z, ← decayShiftCLM_apply]

/-- **Positive `[Nontrivial]` witness**: on any nontrivial complete real normed space $Z$,
`Dynamics.halfHomCLM` with $A_0 = 0$, $P_Z = I$, and $\eta = 1$ is nonzero with norm $\le 1$. -/
theorem exists_nontrivial_halfHomCLM
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z] :
    ∃ H : Z →L[ℝ] (ℝ≥0 →ᵇ Z), ‖H‖ ≤ 1 ∧ ∃ z : Z, H z 0 ≠ 0 := by
  have hsZ (t : ℝ) (_ : 0 ≤ t) (z : Z) :
      ‖NormedSpace.exp (t • (0 : Z →L[ℝ] Z)) ((1 : Z →L[ℝ] Z) z)‖ ≤ (1 : ℝ≥0) * ‖z‖ := by
    simp
  let H := halfHomCLM (0 : Z →L[ℝ] Z) (1 : Z →L[ℝ] Z) hsZ one_pos
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  refine ⟨H, by simpa using norm_halfHomCLM_le (0 : Z →L[ℝ] Z) (1 : Z →L[ℝ] Z) hsZ one_pos, z, ?_⟩
  simpa [H] using hz

/-- **Negative `[Nontrivial]` witness**: on any nontrivial complete real normed space $Z$, the
expanding operator $A_0 = I$ violates the uniform forward semigroup bound on $[0, \infty)$. -/
theorem not_exists_uniform_forward_bound_id_smul
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z] :
    ¬∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : Z,
      ‖NormedSpace.exp (t • (1 : Z →L[ℝ] Z)) z‖ ≤ K₀ * ‖z‖ := by
  rintro ⟨K₀, hK₀, hbd⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsh := exp_shiftLinearGen_apply (0 : Z →L[ℝ] Z) (-1) K₀ z
  simp only [shiftLinearGen_def, neg_smul, sub_neg_eq_add, zero_add, one_smul, smul_zero,
    NormedSpace.exp_zero, one_apply_eq_self, neg_neg] at hsh
  have hle := hbd K₀ (zero_le_one.trans hK₀) z
  rw [hsh, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
  have hgt : K₀ < Real.exp K₀ := by linarith [Real.add_one_le_exp K₀]
  exact (mul_lt_mul_of_pos_right hgt hz_pos).not_ge hle

end ShiftedGreenOperators

/-! ### Section 3: Spectral splitting projections, intertwining, and compact uniform fast decay -/

section SpectralAndCompactDecay

variable {Ef : Type*} [NormedAddCommGroup Ef] [NormedSpace ℝ Ef] [FiniteDimensional ℝ Ef]

/-- Complementary projection resolution of the identity $P_{S,T} v + P_{T,S} v = v$. -/
lemma projOfIsCompl_add_symm {S T : Submodule ℝ Ef} (hc : IsCompl S T) (v : Ef) :
    projOfIsCompl hc v + projOfIsCompl hc.symm v = v := by
  have htop : v ∈ S ⊔ T := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  rw [map_add, map_add, projOfIsCompl_apply_of_mem_left hc hs,
    projOfIsCompl_apply_of_mem_right hc ht, projOfIsCompl_apply_of_mem_right hc.symm hs,
    projOfIsCompl_apply_of_mem_left hc.symm ht, add_zero, zero_add]

/-- Idempotency $P_{S,T}^2 = P_{S,T}$ of `Dynamics.projOfIsCompl`. -/
lemma isIdempotentElem_projOfIsCompl {S T : Submodule ℝ Ef} (hc : IsCompl S T) :
    IsIdempotentElem (projOfIsCompl hc) := by
  ext v
  exact projOfIsCompl_apply_of_mem_left hc (projOfIsCompl_mem hc v)

/-- Any operator leaving both $S$ and $T$ invariant commutes with `Dynamics.projOfIsCompl`. -/
lemma commute_projOfIsCompl_of_invariant (L : Ef →L[ℝ] Ef) {S T : Submodule ℝ Ef}
    (hc : IsCompl S T) (hS : ∀ w ∈ S, L w ∈ S) (hT : ∀ w ∈ T, L w ∈ T) :
    Commute L (projOfIsCompl hc) := by
  ext v
  have htop : v ∈ S ⊔ T := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
  change L (projOfIsCompl hc (s + t)) = projOfIsCompl hc (L (s + t))
  rw [map_add (projOfIsCompl hc), projOfIsCompl_apply_of_mem_left hc hs,
    projOfIsCompl_apply_of_mem_right hc ht, add_zero, map_add L, map_add (projOfIsCompl hc),
    projOfIsCompl_apply_of_mem_left hc (hS s hs), projOfIsCompl_apply_of_mem_right hc (hT t ht),
    add_zero]

private lemma mem_complexifiedSpectrum_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (z : ℂ) :
    z ∈ complexifiedSpectrum (-L) ↔ -z ∈ complexifiedSpectrum L := by
  simp only [mem_complexifiedSpectrum_iff, LinearMap.baseChange_neg, spectrum.mem_iff]
  constructor
  · intro hz hu_unit
    apply hz
    have heq : algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z - -L.baseChange ℂ =
        -(algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (-z) - L.baseChange ℂ) := by
      rw [map_neg]
      abel
    rw [heq]
    exact hu_unit.neg
  · intro hnz hu_unit
    apply hnz
    have heq : algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) (-z) - L.baseChange ℂ =
        -(algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ V)) z - -L.baseChange ℂ) := by
      rw [map_neg]
      abel
    rw [heq]
    exact hu_unit.neg

omit [FiniteDimensional ℝ Ef] in
/-- Negation reverses positive-real-part spectral invariance into negative-real-part invariance. -/
lemma neg_isInvariantSpectralSubspace_lt_zero (L : Ef →L[ℝ] Ef) {U : Submodule ℝ Ef}
    (hu_inv : IsInvariantSpectralSubspace L.toLinearMap U {z : ℂ | 0 < z.re}) :
    IsInvariantSpectralSubspace (-L).toLinearMap U {z : ℂ | z.re < 0} := by
  obtain ⟨hU, hspecU⟩ := hu_inv
  refine ⟨fun w hw ↦ neg_mem (hU w hw), fun z hz ↦ ?_⟩
  have hneg_eq : (-L).toLinearMap.restrict (fun w hw ↦ neg_mem (hU w hw)) =
      -(L.toLinearMap.restrict hU) := by
    ext ⟨w, hw⟩
    rfl
  rw [hneg_eq, mem_complexifiedSpectrum_neg_iff] at hz
  simpa using hspecU (-z) hz

omit [FiniteDimensional ℝ Ef] in
/-- Negation reverses negative-real-part spectral invariance into positive-real-part invariance. -/
lemma neg_isInvariantSpectralSubspace_gt_zero (L : Ef →L[ℝ] Ef) {S : Submodule ℝ Ef}
    (hs_inv : IsInvariantSpectralSubspace L.toLinearMap S {z : ℂ | z.re < 0}) :
    IsInvariantSpectralSubspace (-L).toLinearMap S {z : ℂ | 0 < z.re} := by
  obtain ⟨hS, hspecS⟩ := hs_inv
  refine ⟨fun w hw ↦ neg_mem (hS w hw), fun z hz ↦ ?_⟩
  have hneg_eq : (-L).toLinearMap.restrict (fun w hw ↦ neg_mem (hS w hw)) =
      -(L.toLinearMap.restrict hS) := by
    ext ⟨w, hw⟩
    rfl
  rw [hneg_eq, mem_complexifiedSpectrum_neg_iff] at hz
  simpa using hspecS (-z) hz

private lemma exists_block_op_of_mapsTo (L : Ef →L[ℝ] Ef) {S : Submodule ℝ Ef}
    (hS : ∀ w ∈ S, L w ∈ S) :
    ∃ (T : Submodule ℝ Ef) (hc : IsCompl S T) (B : Ef →L[ℝ] Ef),
      (∀ w ∈ S, B w = L w) ∧ (∀ w ∈ T, B w = -w) ∧ Commute B (projOfIsCompl hc) ∧
      (∀ t : ℝ, ∀ w ∈ S,
        NormedSpace.exp (t • B) w = NormedSpace.exp (t • L) w ∧
          NormedSpace.exp (t • L) w ∈ S) := by
  obtain ⟨T, hc⟩ := S.exists_isCompl
  let P : Ef →L[ℝ] Ef := projOfIsCompl hc
  let B : Ef →L[ℝ] Ef := L * P - (1 - P)
  have hBs (w : Ef) (hw : w ∈ S) : B w = L w := by
    change L (P w) - ((1 : Ef →L[ℝ] Ef) w - P w) = L w
    rw [one_apply_eq_self, projOfIsCompl_apply_of_mem_left hc hw, sub_self, sub_zero]
  have hBt (w : Ef) (hw : w ∈ T) : B w = -w := by
    change L (P w) - ((1 : Ef →L[ℝ] Ef) w - P w) = -w
    rw [one_apply_eq_self, projOfIsCompl_apply_of_mem_right hc hw, map_zero, sub_zero, zero_sub]
  have hcomm : Commute B P := by
    ext v
    have htop : v ∈ S ⊔ T := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
    change B (P (s + t)) = P (B (s + t))
    rw [map_add P, projOfIsCompl_apply_of_mem_left hc hs, projOfIsCompl_apply_of_mem_right hc ht,
      add_zero, hBs s hs, map_add B, hBs s hs, hBt t ht, map_add P,
      projOfIsCompl_apply_of_mem_left hc (hS s hs), map_neg,
      projOfIsCompl_apply_of_mem_right hc ht, neg_zero, add_zero]
  refine ⟨T, hc, B, hBs, hBt, hcomm, fun t w hw ↦ ?_⟩
  have hPw (r : ℝ) : P (NormedSpace.exp (r • B) w) = NormedSpace.exp (r • B) w := by
    rw [← mul_apply_eq_comp, ((hcomm.symm.smul_right r).exp_right).eq, mul_apply_eq_comp,
      projOfIsCompl_apply_of_mem_left hc hw]
  let ψ : ℝ → Ef := fun r ↦ NormedSpace.exp (r • (-L)) (NormedSpace.exp (r • B) w)
  have hd (r : ℝ) : HasDerivAt ψ 0 r := by
    have hBw : B (NormedSpace.exp (r • B) w) = L (NormedSpace.exp (r • B) w) := by
      change L (P _) - ((1 : Ef →L[ℝ] Ef) _ - P _) = L _
      rw [one_apply_eq_self, hPw r, sub_self, sub_zero]
    have hdB : HasDerivAt (fun u ↦ NormedSpace.exp (u • B) w)
        (L (NormedSpace.exp (r • B) w)) r :=
      ((hasDerivAt_exp_smul_const' B r).clm_apply (hasDerivAt_const r w)).congr_deriv
        (by rw [map_zero, add_zero, mul_apply_eq_comp, hBw])
    exact ((hasDerivAt_exp_smul_const (-L) r).clm_apply hdB).congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t 0
  have h0 : ψ 0 = w := by simp [ψ]
  rw [h0] at hconst
  have hinv : NormedSpace.exp (t • L) (ψ t) = NormedSpace.exp (t • B) w := by
    simp only [ψ, smul_neg, ← neg_smul, ← ContinuousLinearMap.exp_add_smul_apply,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hexp_eq : NormedSpace.exp (t • B) w = NormedSpace.exp (t • L) w := by
    rw [← hinv, hconst]
  exact ⟨hexp_eq, hexp_eq ▸ hPw t ▸ projOfIsCompl_mem hc _⟩

private lemma exists_exp_decay_on_invariant_subspace (L : Ef →L[ℝ] Ef) {S : Submodule ℝ Ef}
    (hs_inv : IsInvariantSpectralSubspace L.toLinearMap S {z : ℂ | z.re < 0}) :
    ∃ K α : ℝ, 1 ≤ K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ∀ w ∈ S, ‖NormedSpace.exp (t • L) w‖ ≤ K * Real.exp (-α * t) * ‖w‖ := by
  obtain ⟨hS, hspec⟩ := hs_inv
  obtain ⟨T, hc, B, hBs, hBt, _, hexp_S⟩ := exists_block_op_of_mapsTo L hS
  let LS : Module.End ℝ S := L.toLinearMap.restrict hS
  have haeval_S (p : ℝ[X]) (x : S) : aeval B p (x : Ef) = ((aeval LS p x : S) : Ef) := by
    refine Polynomial.induction_on p (fun a x ↦ ?_) (fun p₁ p₂ hp₁ hp₂ x ↦ ?_) (fun n a ih x ↦ ?_)
      x
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp only [map_add, add_apply, LinearMap.add_apply, Submodule.coe_add, hp₁ x, hp₂ x]
    · have hmul : C a * X ^ (n + 1) = (C a * X ^ n) * X := by ring
      rw [hmul, map_mul (aeval B) (C a * X ^ n) X, mul_apply_eq_comp, aeval_X,
        map_mul (aeval LS) (C a * X ^ n) X, mul_apply_eq_comp, aeval_X, ← ih (LS x)]
      exact congrArg (aeval B (C a * X ^ n)) (hBs x.val x.property)
  let q : ℝ[X] := LS.charpoly * (X + 1)
  have hq : aeval B q = 0 := by
    ext v
    have htop : v ∈ S ⊔ T := hc.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp htop
    have hqs : (aeval B q) s = 0 := by
      have hcomm_q : q = (X + 1) * LS.charpoly := mul_comm _ _
      rw [hcomm_q, Polynomial.aeval_mul, mul_apply_eq_comp, haeval_S LS.charpoly ⟨s, hs⟩,
        LinearMap.aeval_self_charpoly LS, LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero]
    have hqt : (aeval B q) t = 0 := by
      rw [Polynomial.aeval_mul, mul_apply_eq_comp]
      have ht0 : (aeval B (X + 1 : ℝ[X])) t = 0 := by
        rw [map_add, aeval_X, map_one, add_apply, one_apply_eq_self, hBt t ht, neg_add_cancel]
      rw [ht0, map_zero]
    change (aeval B q) (s + t) = 0
    rw [map_add, hqs, hqt, add_zero]
  have hroots : ∀ z : ℂ, aeval z q = 0 → z.re < 0 := by
    intro z hz
    rw [Polynomial.aeval_mul, mul_eq_zero] at hz
    rcases hz with hzS | hz1
    · exact hspec z ((mem_complexifiedSpectrum_iff_aeval_charpoly LS z).mpr hzS)
    · have hz_eq : z = -1 := eq_neg_iff_add_eq_zero.mpr (by simpa using hz1)
      rw [hz_eq]
      norm_num
  obtain ⟨K₀, α, _, hα, hbd⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hq hroots
  refine ⟨max 1 K₀, α, le_max_left 1 K₀, hα, fun t ht w hw ↦ ?_⟩
  rw [← (hexp_S t w hw).1]
  calc ‖NormedSpace.exp (t • B) w‖
      ≤ ‖NormedSpace.exp (t • B)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K₀ * Real.exp (-α * t) * ‖w‖ := mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg w)
    _ ≤ max 1 K₀ * Real.exp (-α * t) * ‖w‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 K₀) (Real.exp_nonneg _)) (norm_nonneg w)

/-- Sylvester spectral intertwining vanishing: if $D_0 \colon E_f \to U$ intertwines $L_0$ on $S$,
where $\mathrm{Re}\,\sigma_{\mathbb{C}}(L_0|_S) < 0$ and
$\mathrm{Re}\,\sigma_{\mathbb{C}}(L_0|_U) > 0$, then $D_0|_S = 0$. -/
theorem eq_zero_of_intertwining_spectral {L₀ D₀ : Ef →L[ℝ] Ef} {S U : Submodule ℝ Ef}
    (hs_inv : IsInvariantSpectralSubspace L₀.toLinearMap S {z : ℂ | z.re < 0})
    (hu_inv : IsInvariantSpectralSubspace L₀.toLinearMap U {z : ℂ | 0 < z.re})
    (hrange : ∀ w : Ef, D₀ w ∈ U) (hinter : ∀ w ∈ S, L₀ (D₀ w) = D₀ (L₀ w))
    {v : Ef} (hv : v ∈ S) : D₀ v = 0 := by
  obtain ⟨K₁, α₁, hK₁, _, hs_bd⟩ := exists_exp_decay_on_invariant_subspace L₀ hs_inv
  obtain ⟨K₂, α₂, _, hα₂, hu_bd⟩ := exists_exp_decay_on_invariant_subspace (-L₀)
    (neg_isInvariantSpectralSubspace_lt_zero L₀ hu_inv)
  obtain ⟨_, _, _, _, _, _, hexp_S⟩ := exists_block_op_of_mapsTo L₀ hs_inv.1
  let ψ : ℝ → Ef := fun t ↦ NormedSpace.exp (t • (-L₀)) (D₀ (NormedSpace.exp (t • L₀) v))
  have hd (t : ℝ) : HasDerivAt ψ 0 t := by
    have hd_in : HasDerivAt (fun r ↦ NormedSpace.exp (r • L₀) v)
        (L₀ (NormedSpace.exp (t • L₀) v)) t :=
      ((hasDerivAt_exp_smul_const' L₀ t).clm_apply (hasDerivAt_const t v)).congr_deriv
        (by rw [map_zero, add_zero, mul_apply_eq_comp])
    have hd_D : HasDerivAt (fun r ↦ D₀ (NormedSpace.exp (r • L₀) v))
        (L₀ (D₀ (NormedSpace.exp (t • L₀) v))) t :=
      (D₀.hasFDerivAt.comp_hasDerivAt t hd_in).congr_deriv (hinter _ (hexp_S t v hv).2).symm
    exact ((hasDerivAt_exp_smul_const (-L₀) t).clm_apply hd_D).congr_deriv (by simp)
  have hconst (t : ℝ) : D₀ v = ψ t := by
    have hc := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
      (fun r ↦ (hd r).deriv) 0 t
    simpa [ψ] using hc
  let C : ℝ := K₂ * (‖D₀‖ * (K₁ * ‖v‖))
  have hC_nn : 0 ≤ C := by positivity
  have hbd (t : ℝ) (ht : 0 ≤ t) : ‖D₀ v‖ ≤ C * Real.exp (-α₂ * t) := by
    rw [hconst t]
    have hexp1 : Real.exp (-α₁ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : ‖D₀ (NormedSpace.exp (t • L₀) v)‖ ≤ ‖D₀‖ * (K₁ * ‖v‖) := by
      calc ‖D₀ (NormedSpace.exp (t • L₀) v)‖
          ≤ ‖D₀‖ * ‖NormedSpace.exp (t • L₀) v‖ := D₀.le_opNorm _
        _ ≤ ‖D₀‖ * (K₁ * Real.exp (-α₁ * t) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (hs_bd t ht v hv) (norm_nonneg _)
        _ ≤ ‖D₀‖ * (K₁ * 1 * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp1 (zero_le_one.trans hK₁)) (norm_nonneg v))
              (norm_nonneg _)
        _ = ‖D₀‖ * (K₁ * ‖v‖) := by ring
    calc ‖ψ t‖ ≤ K₂ * Real.exp (-α₂ * t) * ‖D₀ (NormedSpace.exp (t • L₀) v)‖ :=
          hu_bd t ht _ (hrange _)
      _ ≤ K₂ * Real.exp (-α₂ * t) * (‖D₀‖ * (K₁ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C * Real.exp (-α₂ * t) := by ring
  by_contra hne
  have hv_pos : 0 < ‖D₀ v‖ := norm_pos_iff.mpr hne
  let T : ℝ := (C + 1) / (α₂ * ‖D₀ v‖)
  have hT_pos : 0 < T := by positivity
  have hle := hbd T hT_pos.le
  have hexp_pos : 0 < Real.exp (α₂ * T) := Real.exp_pos _
  have hprod : Real.exp (-α₂ * T) * Real.exp (α₂ * T) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hle' : ‖D₀ v‖ * Real.exp (α₂ * T) ≤ C := by
    calc ‖D₀ v‖ * Real.exp (α₂ * T)
        ≤ (C * Real.exp (-α₂ * T)) * Real.exp (α₂ * T) :=
          mul_le_mul_of_nonneg_right hle hexp_pos.le
      _ = C := by linear_combination C * hprod
  have hgt : C < ‖D₀ v‖ * Real.exp (α₂ * T) := by
    have h1 : α₂ * T * ‖D₀ v‖ = C + 1 := by
      dsimp only [T]
      field_simp [hα₂.ne', hv_pos.ne']
    have h2 : 1 + α₂ * T ≤ Real.exp (α₂ * T) := by linarith [Real.add_one_le_exp (α₂ * T)]
    nlinarith
  linarith

/-- Finite-horizon Duhamel--Grönwall exponential bound on a subspace $S \le E_f$. -/
theorem norm_le_mul_exp_on_subspace {Ah : Ef →L[ℝ] Ef} {S : Submodule ℝ Ef}
    {w g : ℝ → Ef} {T Kh α M : ℝ} (hKh : 0 ≤ Kh) (hM : 0 ≤ M)
    (hAh : ∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ S, ‖NormedSpace.exp (τ • Ah) v‖ ≤ Kh * Real.exp (-α * τ) * ‖v‖)
    (hw : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (Ah (w t) + g t) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, ‖g t‖ ≤ M * ‖w t‖)
    (hw0 : w 0 ∈ S) (hgS : ∀ t ∈ Icc 0 T, g t ∈ S) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖w t‖ ≤ Kh * Real.exp (-(α - Kh * M) * t) * ‖w 0‖ := by
  have hw_cont : ContinuousOn w (Icc 0 T) := fun s hs ↦ (hw s hs).continuousWithinAt
  let φ : ℝ → ℝ := fun s ↦ Real.exp (α * s) * ‖w s‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hw_cont.norm
  have hgron_hyp (r : ℝ) (hr : r ∈ Icc 0 T) :
      φ r ≤ Kh * ‖w 0‖ + (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
    have hφ_int : IntervalIntegrable φ volume 0 r :=
      (hφ_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hfirst : ‖NormedSpace.exp (r • Ah) (w 0)‖ ≤ Kh * Real.exp (-α * r) * ‖w 0‖ :=
      hAh r hr.1 (w 0) hw0
    have hsec : ‖∫ s in (0 : ℝ)..r, NormedSpace.exp ((r - s) • Ah) (g s)‖ ≤
        Real.exp (-α * r) * (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun s hs ↦ ?_) (hφ_int.const_mul _)
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
      calc ‖NormedSpace.exp ((r - s) • Ah) (g s)‖
          ≤ Kh * Real.exp (-α * (r - s)) * ‖g s‖ :=
            hAh (r - s) (sub_nonneg.2 hs.2) (g s) (hgS s hs_Icc)
        _ ≤ (Kh * Real.exp (-α * (r - s))) * (M * ‖w s‖) :=
            mul_le_mul_of_nonneg_left (hg s hs_Icc) (by positivity)
        _ = Real.exp (-α * r) * (Kh * M) * φ s := by
            have hexp : Real.exp (-α * (r - s)) = Real.exp (-α * r) * Real.exp (α * s) := by
              rw [← Real.exp_add]
              congr 1
              ring
            dsimp only [φ]
            rw [hexp]
            ring
    have hwr : ‖w r‖ ≤ Kh * Real.exp (-α * r) * ‖w 0‖ +
        Real.exp (-α * r) * (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
      rw [eq_exp_smul_add_integral_of_hasDerivWithinAt hw hg hr]
      exact (norm_add_le _ _).trans (add_le_add hfirst hsec)
    have hcancel : Real.exp (α * r) * Real.exp (-α * r) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    calc φ r = Real.exp (α * r) * ‖w r‖ := rfl
      _ ≤ Real.exp (α * r) * (Kh * Real.exp (-α * r) * ‖w 0‖ +
            Real.exp (-α * r) * (Kh * M) * ∫ s in (0 : ℝ)..r, φ s) :=
          mul_le_mul_of_nonneg_left hwr (Real.exp_pos (α * r)).le
      _ = Kh * ‖w 0‖ + (Kh * M) * ∫ s in (0 : ℝ)..r, φ s := by
          linear_combination (Kh * ‖w 0‖ + (Kh * M) * ∫ s in (0 : ℝ)..r, φ s) * hcancel
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc
    (mul_nonneg hKh hM) (ae_restrict_of_forall_mem measurableSet_Icc hgron_hyp) ht (hgron_hyp t ht)
  rw [sub_zero] at hgron
  have hcancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hexp : Real.exp (-α * t) * Real.exp (Kh * M * t) = Real.exp (-(α - Kh * M) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖w t‖ = (Real.exp (-α * t) * Real.exp (α * t)) * ‖w t‖ := by rw [hcancel, one_mul]
    _ = Real.exp (-α * t) * φ t := by
        dsimp only [φ]
        ring
    _ ≤ Real.exp (-α * t) * (Kh * ‖w 0‖ * Real.exp (Kh * M * t)) :=
        mul_le_mul_of_nonneg_left hgron (Real.exp_pos (-α * t)).le
    _ = Kh * Real.exp (-(α - Kh * M) * t) * ‖w 0‖ := by
        rw [← hexp]
        ring

private lemma norm_exp_le_of_perturbed_dichotomy {A B P : Ef →L[ℝ] Ef} {K α : ℝ≥0}
    (hP : IsIdempotentElem P) (hAP : Commute A P) (hK : 1 ≤ (K : ℝ)) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : Ef,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : Ef,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hBA : ‖B - A‖ ≤ (α : ℝ) / (8 * (K : ℝ)))
    {S : Submodule ℝ Ef} (hs_inv : IsInvariantSpectralSubspace B.toLinearMap S {z : ℂ | z.re < 0})
    {t : ℝ} (ht : 0 ≤ t) {w : Ef} (hw : w ∈ S) :
    ‖NormedSpace.exp (t • B) w‖ ≤ (2 * (K : ℝ)) * Real.exp (-((α : ℝ) / 2) * t) * ‖w‖ := by
  obtain ⟨Kb, αb, _, _, hbd_B⟩ := exists_exp_decay_on_invariant_subspace B hs_inv
  let N : Ef →L[ℝ] Ef := B - A
  let ε : ℝ≥0 := ‖N‖₊
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  have hKR : (0 : ℝ) < K := zero_lt_one.trans_le hK
  have hgap : 2 * (K : ℝ) * (ε : ℝ) ≤ (α : ℝ) / 4 := by
    calc 2 * (K : ℝ) * (ε : ℝ)
        ≤ 2 * (K : ℝ) * ((α : ℝ) / (8 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hBA (by positivity)
      _ = (α : ℝ) / 4 := by
          field_simp [hKR.ne']
          ring
  have hβα : 2 * (K : ℝ) * (ε : ℝ) < (α : ℝ) - (α : ℝ) / 2 := by linarith
  let y : ℝ → Ef := fun τ ↦ NormedSpace.exp (τ • B) w
  have hy_ode : IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0) := by
    intro τ _
    refine ((hasDerivAt_exp_smul_const' B τ).clm_apply
      (hasDerivAt_const τ w)).hasDerivWithinAt.congr_deriv ?_
    rw [map_zero, add_zero]
    change B (y τ) = A (y τ) + (B (y τ) - A (y τ))
    abel
  have hy_bdd : ∀ τ ∈ Ici (0 : ℝ), ‖y τ‖ ≤ Kb * ‖w‖ := by
    intro τ hτ
    have hexp1 : Real.exp (-αb * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hτ])
    calc ‖NormedSpace.exp (τ • B) w‖
        ≤ Kb * Real.exp (-αb * τ) * ‖w‖ := hbd_B τ hτ w hw
      _ ≤ Kb * 1 * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp1 (by linarith [norm_nonneg (y 0), hbd_B 0 le_rfl w hw]))
            (norm_nonneg w)
      _ = Kb * ‖w‖ := by ring
  have hmain := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded hs hu N.lipschitzWith
    (map_zero N) hP hAP (half_pos hαR).le hβα hy_ode hy_bdd ht
  have hy0 : y 0 = w := by simp [y]
  rw [hy0] at hmain
  have hden : 1 / 2 ≤ 1 - 2 * (K : ℝ) * (ε : ℝ) / ((α : ℝ) - (α : ℝ) / 2) := by
    rw [show (α : ℝ) - (α : ℝ) / 2 = (α : ℝ) / 2 by ring]
    have hdiv : 2 * (K : ℝ) * (ε : ℝ) / ((α : ℝ) / 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (half_pos hαR)]
      linarith
    linarith
  have hcoef : (K : ℝ) / (1 - 2 * (K : ℝ) * (ε : ℝ) / ((α : ℝ) - (α : ℝ) / 2)) ≤
      2 * (K : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)) (norm_nonneg w))

omit [FiniteDimensional ℝ Ef] in
private lemma continuousOn_fastJacobian {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es} {I : Set ℝ} {h0 : Es → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hf : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContinuousOn h0 Us) (hh0_mem : ∀ y ∈ Us, h0 y ∈ Uf) :
    ContinuousOn (fun y : Es ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)) Us := by
  let F : Ef × Es × ℝ → Ef := fun q ↦ f q.1 q.2.1 q.2.2
  have hΩ : IsOpen (Uf ×ˢ Us ×ˢ I) := hUf.prod (hUs.prod hI)
  have hDF : ContinuousOn (fderiv ℝ F) (Uf ×ˢ Us ×ˢ I) := fun q hq ↦
    ((hf.contDiffAt (hΩ.mem_nhds hq)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  let emb : Es → Ef × Es × ℝ := fun y ↦ (h0 y, y, 0)
  have hemb_cont : ContinuousOn emb Us :=
    hh0.prodMk (continuousOn_id.prodMk continuousOn_const)
  have hemb_maps : MapsTo emb Us (Uf ×ˢ Us ×ˢ I) := fun y hy ↦ ⟨hh0_mem y hy, hy, h0I⟩
  let inlEf : Ef →L[ℝ] Ef × Es × ℝ := ContinuousLinearMap.inl ℝ Ef (Es × ℝ)
  let post : ((Ef × Es × ℝ) →L[ℝ] Ef) →L[ℝ] (Ef →L[ℝ] Ef) :=
    (ContinuousLinearMap.compL ℝ Ef (Ef × Es × ℝ) Ef).flip inlEf
  refine (post.continuous.comp_continuousOn (hDF.comp hemb_cont hemb_maps)).congr fun y hy ↦ ?_
  have hF_diff : DifferentiableAt ℝ F (emb y) :=
    (hf.contDiffAt (hΩ.mem_nhds (hemb_maps hy))).differentiableAt one_ne_zero
  have hinl : HasFDerivAt (fun x : Ef ↦ (x, y, (0 : ℝ))) inlEf (h0 y) :=
    (hasFDerivAt_id (𝕜 := ℝ) (h0 y)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (y, (0 : ℝ)) (h0 y))
  exact (hF_diff.hasFDerivAt.comp (h0 y) hinl).fderiv

private lemma exists_uniform_fast_decay_single {Es : Type*} [NormedAddCommGroup Es]
    [NormedSpace ℝ Es] {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ}
    {h0 : Es → Ef} (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContinuousOn h0 Us) (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ K_unif α_unif : ℝ, 1 ≤ K_unif ∧ 0 < α_unif ∧
      ∀ y₀ ∈ Ks, ∀ {S : Submodule ℝ Ef},
        IsInvariantSpectralSubspace (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap S
          {z : ℂ | z.re < 0} →
        ∀ t : ℝ, 0 ≤ t → ∀ w ∈ S,
          ‖NormedSpace.exp (t • fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)) w‖ ≤
            K_unif * Real.exp (-α_unif * t) * ‖w‖ := by
  have hnh_iff := isNormallyHyperbolicFast_iff.mp hnh
  have hcrit_iff := isSlowFastCriticalManifold_iff.mp hnh_iff.1
  let L : Es → Ef →L[ℝ] Ef := fun y ↦ fderiv ℝ (fun x ↦ f x y 0) (h0 y)
  have hL_cont : ContinuousOn L Us :=
    continuousOn_fastJacobian hUf hUs hI h0I hf hh0 hcrit_iff.2.2.1
  have hlocal : ∀ y : Es, ∃ δ Ky αy : ℝ, 0 < δ ∧ 1 ≤ Ky ∧ 0 < αy ∧
      (y ∈ Ks → ∀ y₀ ∈ ball y δ, ∀ {S : Submodule ℝ Ef},
        IsInvariantSpectralSubspace (L y₀).toLinearMap S {z : ℂ | z.re < 0} →
        ∀ t : ℝ, 0 ≤ t → ∀ w ∈ S,
          ‖NormedSpace.exp (t • L y₀) w‖ ≤ Ky * Real.exp (-αy * t) * ‖w‖) := by
    intro y
    by_cases hyK : y ∈ Ks
    · have hyU : y ∈ Us := hKs_sub hyK
      have hroots : ∀ z : ℂ, aeval z (L y).toLinearMap.charpoly = 0 → z.re ≠ 0 := fun z hz ↦
        (hnh_iff.2 y hyU).2 z ((mem_complexifiedSpectrum_iff_aeval_charpoly _ z).mpr hz)
      obtain ⟨P, hP, hLP, K₀, α, _, hα, hs, hu⟩ :=
        (L y).exists_projection_exponential_bounds_of_charpoly hroots
      let K : ℝ≥0 := max 1 K₀
      have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast le_max_left 1 K₀
      have hs' (t : ℝ) (ht : 0 ≤ t) (v : Ef) :
          ‖NormedSpace.exp (t • L y) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ :=
        (hs t ht v).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 K₀) (Real.exp_nonneg _))
          (norm_nonneg v))
      have hu' (t : ℝ) (ht : t ≤ 0) (v : Ef) :
          ‖NormedSpace.exp (t • L y) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖ :=
        (hu t ht v).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 K₀) (Real.exp_nonneg _))
          (norm_nonneg v))
      have hε_pos : 0 < (α : ℝ) / (8 * (K : ℝ)) := by
        have hαR : (0 : ℝ) < α := by exact_mod_cast hα
        have hKR : (0 : ℝ) < K := zero_lt_one.trans_le hK1
        positivity
      obtain ⟨δ₁, hδ₁, _⟩ := Metric.isOpen_iff.mp hUs y hyU
      obtain ⟨δ₂, hδ₂, hballL⟩ :=
        Metric.continuousAt_iff.mp ((hL_cont y hyU).continuousAt (hUs.mem_nhds hyU)) _ hε_pos
      refine ⟨min δ₁ δ₂, 2 * (K : ℝ), (α : ℝ) / 2, lt_min hδ₁ hδ₂, by linarith,
        half_pos (by exact_mod_cast hα), fun _ y₀ hy₀ _ hs_inv t ht w hw ↦ ?_⟩
      have hy₀2 : dist y₀ y < δ₂ := lt_of_lt_of_le (Metric.mem_ball.mp hy₀) (min_le_right _ _)
      exact norm_exp_le_of_perturbed_dichotomy hP hLP hK1 hα hs' hu'
        (dist_eq_norm (L y₀) (L y) ▸ (hballL hy₀2).le) hs_inv ht hw
    · exact ⟨1, 1, 1, one_pos, le_rfl, one_pos, fun h ↦ False.elim (hyK h)⟩
  choose δ Ky αy hδ hKy hαy hball using hlocal
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKs_comp.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball (x := y) (ε := δ y))
    (fun y hy ↦ mem_biUnion hy (mem_ball_self (hδ y)))
  classical
  let sf := hs_fin.toFinset
  by_cases hne : sf.Nonempty
  · let K_unif := sf.sup' hne Ky
    let α_unif := sf.inf' hne αy
    have hK_ge1 : 1 ≤ K_unif := by
      obtain ⟨c, hc⟩ := hne
      exact (hKy c).trans (Finset.le_sup' Ky hc)
    refine ⟨K_unif, α_unif, hK_ge1, (Finset.lt_inf'_iff hne).mpr fun c _ ↦ hαy c,
      fun y₀ hy₀ _ hs_inv t ht w hw ↦ ?_⟩
    obtain ⟨c, hcs, hy₀c⟩ := mem_iUnion₂.mp (hs_cov hy₀)
    have hcsf : c ∈ sf := hs_fin.mem_toFinset.mpr hcs
    have hKc : Ky c ≤ K_unif := Finset.le_sup' Ky hcsf
    have hαc : α_unif ≤ αy c := Finset.inf'_le αy hcsf
    refine (hball c (hs_sub hcs) y₀ hy₀c hs_inv t ht w hw).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hKc (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_nonneg _) (zero_le_one.trans hK_ge1)) (norm_nonneg w)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 1, le_rfl, one_pos, fun y₀ hy₀ ↦ False.elim ?_⟩
    obtain ⟨c, hcs, _⟩ := mem_iUnion₂.mp (hs_cov hy₀)
    have hcsf : c ∈ sf := hs_fin.mem_toFinset.mpr hcs
    simp [hne] at hcsf

omit [FiniteDimensional ℝ Ef] in
/-- Block-diagonal product semigroup identity $e^{t(L \oplus 0)}(z_1, z_2) = (e^{t L} z_1, z_2)$. -/
lemma exp_inl_comp_fst [CompleteSpace Ef] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [CompleteSpace Q] (L : Ef →L[ℝ] Ef) (t : ℝ) (z : Ef × Q) :
    NormedSpace.exp (t • ((ContinuousLinearMap.inl ℝ Ef Q).comp
      (L.comp (ContinuousLinearMap.fst ℝ Ef Q)))) z =
      (NormedSpace.exp (t • L) z.1, z.2) := by
  let A : (Ef × Q) →L[ℝ] (Ef × Q) :=
    (ContinuousLinearMap.inl ℝ Ef Q).comp (L.comp (ContinuousLinearMap.fst ℝ Ef Q))
  let φ : ℝ → Ef × Q := fun r ↦ (NormedSpace.exp (r • L) z.1, z.2)
  let ψ : ℝ → Ef × Q := fun r ↦ NormedSpace.exp (r • (-A)) (φ r)
  have hd (r : ℝ) : HasDerivAt ψ 0 r := by
    have hd1 : HasDerivAt (fun u ↦ NormedSpace.exp (u • L) z.1)
        (L (NormedSpace.exp (r • L) z.1)) r :=
      ((hasDerivAt_exp_smul_const' L r).clm_apply (hasDerivAt_const r z.1)).congr_deriv
        (by rw [map_zero, add_zero, mul_apply_eq_comp])
    have hdφ : HasDerivAt φ (A (φ r)) r := hd1.prodMk (hasDerivAt_const r z.2)
    exact ((hasDerivAt_exp_smul_const (-A) r).clm_apply hdφ).congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t 0
  have h0 : ψ 0 = z := by simp [ψ, φ]
  rw [h0] at hconst
  have hinv : NormedSpace.exp (t • A) (ψ t) = φ t := by
    simp only [ψ, smul_neg, ← neg_smul, ← ContinuousLinearMap.exp_add_smul_apply,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  change NormedSpace.exp (t • A) z = φ t
  rw [← hconst, hinv]

omit [FiniteDimensional ℝ Ef] in
/-- Time-reversal invariance of `Dynamics.IsNormallyHyperbolicFast` under $f \mapsto -f$. -/
lemma neg_isNormallyHyperbolicFast {Es : Type*} [TopologicalSpace Es]
    {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us : Set Es} {h0 : Es → Ef}
    (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    IsNormallyHyperbolicFast (-f) Uf Us h0 := by
  obtain ⟨hcrit, hspec⟩ := isNormallyHyperbolicFast_iff.mp hnh
  obtain ⟨hUf, hUs, hh0_Uf, hf0⟩ := isSlowFastCriticalManifold_iff.mp hcrit
  rw [isNormallyHyperbolicFast_iff, isSlowFastCriticalManifold_iff]
  refine ⟨⟨hUf, hUs, hh0_Uf, fun y hy ↦ ?_⟩, fun y hy ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
  · change -f (h0 y) y 0 = 0
    rw [hf0 y hy, neg_zero]
  · exact (hspec y hy).1.neg
  · have hfd : fderiv ℝ (fun x ↦ (-f) x y 0) (h0 y) = -fderiv ℝ (fun x ↦ f x y 0) (h0 y) :=
      ((hspec y hy).1.hasFDerivAt.neg).fderiv
    rw [hfd, ContinuousLinearMap.toLinearMap_neg, mem_complexifiedSpectrum_neg_iff] at hz
    have hnz := (hspec y hy).2 (-z) hz
    simpa using hnz

omit [FiniteDimensional ℝ Ef] in
/-- Time-reversal invariance of `Dynamics.IsPersistingSlowManifold` under
$(f, g) \mapsto (-f, -g)$. -/
lemma neg_isPersistingSlowManifold {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef} {r : ℕ}
    {Vs : Set Es} {ε₀ C₀ : ℝ} {h : Es → ℝ → Ef}
    (hpers : IsPersistingSlowManifold f g Uf Us Ks I h0 r Vs ε₀ C₀ h) :
    IsPersistingSlowManifold (-f) (-g) Uf Us Ks I h0 r Vs ε₀ C₀ h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hres, h11⟩ := isPersistingSlowManifold_iff.mp hpers
  rw [isPersistingSlowManifold_iff]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun y hy ε hε ↦ ?_, h11⟩
  rw [invarianceResidualPDE_apply]
  change ε • fderiv ℝ (fun y' ↦ h y' ε) y (-g (h y ε) y ε) - -f (h y ε) y ε = 0
  have h0 := hres y hy ε hε
  rw [invarianceResidualPDE_apply] at h0
  rw [map_neg, smul_neg, sub_neg_eq_add, neg_add_eq_zero]
  exact sub_eq_zero.mp h0

/-- Uniform forward and backward exponential decay constants $(K_{\mathrm{unif}},
\alpha_{\mathrm{unif}})$ over a compact base subset $K_s \subseteq U_s$ for all fast spectral
splittings of a normally hyperbolic critical manifold. -/
theorem exists_uniform_fast_decay_pair {Es : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {Uf : Set Ef} {Us Ks : Set Es} {I : Set ℝ} {h0 : Es → Ef}
    (hUf : IsOpen Uf) (hUs : IsOpen Us) (hI : IsOpen I) (h0I : (0 : ℝ) ∈ I)
    (hKs_comp : IsCompact Ks) (hKs_sub : Ks ⊆ Us)
    (hf : ContDiffOn ℝ 1 (fun q : Ef × Es × ℝ ↦ f q.1 q.2.1 q.2.2) (Uf ×ˢ Us ×ˢ I))
    (hh0 : ContinuousOn h0 Us) (hnh : IsNormallyHyperbolicFast f Uf Us h0) :
    ∃ K_unif α_unif : ℝ, 1 ≤ K_unif ∧ 0 < α_unif ∧
      ∀ y₀ ∈ Ks, ∀ {Es_s Es_u : Submodule ℝ Ef},
        IsInvariantSpectralSubspace
          (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_s {z : ℂ | z.re < 0} →
        IsInvariantSpectralSubspace
          (fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | 0 < z.re} →
        (∀ t : ℝ, 0 ≤ t → ∀ w ∈ Es_s,
          ‖NormedSpace.exp (t • fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀)) w‖ ≤
            K_unif * Real.exp (-α_unif * t) * ‖w‖) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ w ∈ Es_u,
          ‖NormedSpace.exp (t • (-fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀))) w‖ ≤
            K_unif * Real.exp (-α_unif * t) * ‖w‖) := by
  obtain ⟨K₁, α₁, hK₁, hα₁, hdec₁⟩ := exists_uniform_fast_decay_single hUf hUs hI h0I hKs_comp
    hKs_sub hf hh0 hnh
  obtain ⟨K₂, α₂, hK₂, hα₂, hdec₂⟩ := exists_uniform_fast_decay_single hUf hUs hI h0I hKs_comp
    hKs_sub hf.neg hh0 (neg_isNormallyHyperbolicFast hnh)
  let K_unif : ℝ := max K₁ K₂
  let α_unif : ℝ := min α₁ α₂
  have hK_unif : 1 ≤ K_unif := hK₁.trans (le_max_left K₁ K₂)
  have hα_unif : 0 < α_unif := lt_min hα₁ hα₂
  refine ⟨K_unif, α_unif, hK_unif, hα_unif, fun y₀ hy₀ {Es_s Es_u} hs_inv hu_inv ↦ ?_⟩
  have hy₀_Us : y₀ ∈ Us := hKs_sub hy₀
  have hL_neg_eq : fderiv ℝ (fun x ↦ (-f) x y₀ 0) (h0 y₀) =
      -fderiv ℝ (fun x ↦ f x y₀ 0) (h0 y₀) :=
    (((isNormallyHyperbolicFast_iff.mp hnh).2 y₀ hy₀_Us).1.hasFDerivAt.neg).fderiv
  refine ⟨fun t ht w hw ↦ ?_, fun t ht w hw ↦ ?_⟩
  · refine (hdec₁ y₀ hy₀ hs_inv t ht w hw).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left K₁ K₂)
        (Real.exp_le_exp.mpr (by nlinarith [min_le_left α₁ α₂]))
        (Real.exp_nonneg _) (zero_le_one.trans hK_unif))
      (norm_nonneg w)
  · have hu_inv_neg : IsInvariantSpectralSubspace
        (fderiv ℝ (fun x ↦ (-f) x y₀ 0) (h0 y₀)).toLinearMap Es_u {z : ℂ | z.re < 0} := by
      rw [hL_neg_eq]
      exact neg_isInvariantSpectralSubspace_lt_zero _ hu_inv
    rw [← hL_neg_eq]
    refine (hdec₂ y₀ hy₀ hu_inv_neg t ht w hw).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right K₁ K₂)
        (Real.exp_le_exp.mpr (by nlinarith [min_le_right α₁ α₂]))
        (Real.exp_nonneg _) (zero_le_one.trans hK_unif))
      (norm_nonneg w)

end SpectralAndCompactDecay

/-- Complexified spectrum of any linear endomorphism on the trivial submodule $\bot$ is empty. -/
lemma not_mem_complexifiedSpectrum_bot {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : (⊥ : Submodule ℝ V) →ₗ[ℝ] (⊥ : Submodule ℝ V)) (z : ℂ) :
    z ∉ complexifiedSpectrum L := by
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  intro hnot
  apply hnot
  have hsub : Subsingleton (TensorProduct ℝ ℂ (⊥ : Submodule ℝ V)) :=
    ⟨fun x y ↦ by
      have h0 (u : TensorProduct ℝ ℂ (⊥ : Submodule ℝ V)) : u = 0 := by
        induction u using TensorProduct.inductionOn with
        | tmul r w =>
            rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [h0 x, h0 y]⟩
  have hend : Subsingleton (Module.End ℂ (TensorProduct ℝ ℂ (⊥ : Submodule ℝ V))) :=
    ⟨fun A B ↦ LinearMap.ext fun u ↦ Subsingleton.elim (A u) (B u)⟩
  rw [Subsingleton.elim
    (algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ (⊥ : Submodule ℝ V))) z - L.baseChange ℂ) 1]
  exact isUnit_one

end Dynamics
