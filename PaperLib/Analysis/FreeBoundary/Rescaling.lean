/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.MeasureTheory.Function.Campanato

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Perturbed Dirichlet Energies and Ball Rescaling in Sobolev Space

Defines perturbed Dirichlet energies
$$\mathcal{F}_\delta(v, \Omega) =
  \int_\Omega \left(\|\nabla v(x)\|^2 + \delta F(x, v(x))\right) dx$$
and their local minimizers in $W^{1,2}(\Omega)$, together with affine rescaling of functions in
$W^{1,2}(B_1(0))$ across subballs $B_r(x_0) \subseteq B_1(0)$ on the canonical open unit ball
`TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin d))` and invariance of the perturbed Dirichlet
minimizer property under rescaling.

## Main declarations

All declarations are in the `PDE` namespace:

* `perturbedDirichletEnergy`, `perturbedDirichletEnergy_def`, `perturbedDirichletEnergy_zero`,
  `perturbedDirichletEnergy_eq_norm_gradient_sq_add`,
  `integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq`: perturbed Dirichlet energy functional on
  `W1p volume Omega 2` and finiteness under quadratic growth $0 \le F(x, z) \le K(1 + z^2)$.
* `IsPerturbedDirichletMinimizer`, `isPerturbedDirichletMinimizer_def`,
  `isPerturbedDirichletMinimizer_iff`, `IsPerturbedDirichletMinimizer.le_of_sub_mem`,
  `IsPerturbedDirichletMinimizer.le_of_add_mem`: local minimizers in `W1p volume Omega 2`.
* `rescaledUnitBallW1p`, `rescaledUnitBallW1p_zero`, `value_rescaledUnitBallW1p_ae`,
  `gradient_rescaledUnitBallW1p_ae`, `tendsto_setAverage_closedBall_rescaledUnitBallW1p`,
  `preciseRepresentative_rescaledUnitBallW1p_of_tendsto`,
  `preciseRepresentative_rescaledUnitBallW1p_ae`, `setAverage_ball_add_smul`,
  `ae_restrict_ball_add_smul`, `isPerturbedDirichletMinimizer_rescaledUnitBallW1p`,
  `isPerturbedDirichletMinimizer_rescaledUnitBallW1p_of_bound`: affine change-of-variables and
  minimizer invariance on subballs `ball x₀ r ⊆ ball 0 1` of
  `TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin d))`.

## References

* Kunyi (Mark) Ma, *A Short Proof of Optimal Regularity for minimizers of the Alt-Phillips
  Problem*, arXiv:2607.08685 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
  TauCeti.MeasureTheory TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

/-! ### Perturbed Dirichlet energy -/

section Energy

/-- The perturbed Dirichlet energy functional
`∫ x in Ω, (‖∇ u x‖ ^ 2 + δ * F x (u x))` for `u ∈ W^{1,2}(Ω)`. -/
@[expose] def perturbedDirichletEnergy {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (δ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) : ℝ :=
  ∫ x in Omega, (‖W1p.gradient u x‖ ^ 2 + δ * F x (W1p.value u x))

/-- Unfolding lemma for `PDE.perturbedDirichletEnergy`. -/
theorem perturbedDirichletEnergy_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (δ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    perturbedDirichletEnergy F δ Omega u =
      ∫ x in Omega, (‖W1p.gradient u x‖ ^ 2 + δ * F x (W1p.value u x)) := rfl

/-- When the perturbation term is integrable on `Ω`, `perturbedDirichletEnergy` splits into the
squared `L²` gradient norm plus `δ` times the potential integral. -/
theorem perturbedDirichletEnergy_eq_norm_gradient_sq_add {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (δ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2)
    (hu : IntegrableOn (fun x => F x (W1p.value u x)) Omega volume) :
    perturbedDirichletEnergy F δ Omega u =
      ‖W1p.gradient u‖ ^ 2 + δ * ∫ x in Omega, F x (W1p.value u x) := by
  have hgrad : IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ 2) Omega volume :=
    (Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero
  rw [perturbedDirichletEnergy_def, integral_add hgrad (hu.const_mul δ), integral_const_mul,
    ← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient u)]

/-- At zero coupling `δ = 0`, `perturbedDirichletEnergy` reduces to the squared `L²` gradient
norm `‖W1p.gradient u‖ ^ 2`. -/
@[simp] theorem perturbedDirichletEnergy_zero {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    perturbedDirichletEnergy F 0 Omega u = ‖W1p.gradient u‖ ^ 2 := by
  simp [perturbedDirichletEnergy_def, ← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient u)]

/-- Under a nonnegative quadratic growth bound `0 ≤ F x z ≤ K * (1 + z ^ 2)` on a finite-measure
open domain `Ω`, the composition `x ↦ F x (W1p.value u x)` is integrable on `Ω` for every
`u ∈ W^{1,2}(Ω)`. -/
theorem integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    (u : W1p volume Omega 2) :
    IntegrableOn (fun x => F x (W1p.value u x)) Omega volume := by
  have hK : 0 ≤ K := by
    have h0 := (hF_bd 0 0).1.trans (hF_bd 0 0).2; norm_num at h0; exact h0
  have hmeas : AEStronglyMeasurable (fun x => F x (W1p.value u x)) (volume.restrict Omega) :=
    (hF_meas.comp
      (measurable_id.prodMk (Lp.stronglyMeasurable (W1p.value u)).measurable)).aestronglyMeasurable
  have hdom : IntegrableOn (fun x => K * (1 + (W1p.value u x) ^ 2)) Omega volume :=
    ((integrableOn_const hOmega).add (Lp.memLp (W1p.value u)).integrable_sq).const_mul K
  refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (hF_bd x _).1]; exact (hF_bd x _).2

/-- A Sobolev function `u ∈ W^{1,2}(Ω)` is a **minimizer of the perturbed Dirichlet energy**
`perturbedDirichletEnergy F δ Ω` if
`perturbedDirichletEnergy F δ Ω u ≤ perturbedDirichletEnergy F δ Ω v` for every competitor
`v ∈ W^{1,2}(Ω)` sharing its boundary values (`v - u ∈ W^{1,2}_0(Ω)`). -/
@[expose] def IsPerturbedDirichletMinimizer {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (δ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) : Prop :=
  ∀ v : W1p volume Omega 2, v - u ∈ w1p0Submodule volume Omega 2 →
    perturbedDirichletEnergy F δ Omega u ≤ perturbedDirichletEnergy F δ Omega v

/-- Unfolding lemma for `PDE.IsPerturbedDirichletMinimizer`. -/
theorem isPerturbedDirichletMinimizer_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (δ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    IsPerturbedDirichletMinimizer F δ Omega u ↔
      ∀ v : W1p volume Omega 2, v - u ∈ w1p0Submodule volume Omega 2 →
        perturbedDirichletEnergy F δ Omega u ≤ perturbedDirichletEnergy F δ Omega v := Iff.rfl

/-- Characterization of `IsPerturbedDirichletMinimizer` in terms of additive `W^{1,2}_0(Ω)`
perturbations `u + φ`. -/
theorem isPerturbedDirichletMinimizer_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (δ : ℝ)
    (Omega : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p volume Omega 2) :
    IsPerturbedDirichletMinimizer F δ Omega u ↔
      ∀ φ ∈ w1p0Submodule volume Omega 2,
        perturbedDirichletEnergy F δ Omega u ≤ perturbedDirichletEnergy F δ Omega (u + φ) := by
  refine ⟨fun hu φ hφ => hu (u + φ) (by simpa using hφ), fun hu v hv => ?_⟩
  have h := hu (v - u) hv; simpa only [add_sub_cancel] using h

/-- Energy comparison against a competitor `v` with `v - u ∈ W^{1,2}_0(Ω)`. -/
theorem IsPerturbedDirichletMinimizer.le_of_sub_mem {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {δ : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {u : W1p volume Omega 2}
    (hu : IsPerturbedDirichletMinimizer F δ Omega u) {v : W1p volume Omega 2}
    (hv : v - u ∈ w1p0Submodule volume Omega 2) :
    perturbedDirichletEnergy F δ Omega u ≤ perturbedDirichletEnergy F δ Omega v := hu v hv

/-- Energy comparison against an additive perturbation `u + φ` with `φ ∈ W^{1,2}_0(Ω)`. -/
theorem IsPerturbedDirichletMinimizer.le_of_add_mem {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {δ : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {u : W1p volume Omega 2}
    (hu : IsPerturbedDirichletMinimizer F δ Omega u) {φ : W1p volume Omega 2}
    (hφ : φ ∈ w1p0Submodule volume Omega 2) :
    perturbedDirichletEnergy F δ Omega u ≤ perturbedDirichletEnergy F δ Omega (u + φ) :=
  (isPerturbedDirichletMinimizer_iff F δ Omega u).1 hu φ hφ

end Energy

/-! ### Private affine geometry and measure-rescaling helpers -/

section AffineHelpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma volume_unitBallOpens_ne_top (d : ℕ) :
    volume (unitBallOpens (Euc d) : Set (Euc d)) ≠ ⊤ := by
  rw [coe_unitBallOpens]
  exact measure_ball_lt_top.ne

private lemma isFiniteMeasure_restrict_unitBallOpens (d : ℕ) :
    IsFiniteMeasure (volume.restrict (unitBallOpens (Euc d) : Set (Euc d))) :=
  isFiniteMeasure_restrict.2 (volume_unitBallOpens_ne_top d)

private lemma mapsTo_unitBall_of_dist_add_le {d : ℕ} {x₀ : Euc d} {r : ℝ}
    (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1) :
    MapsTo (fun y : Euc d => x₀ + r • y)
      (unitBallOpens (Euc d)) (unitBallOpens (Euc d)) := by
  intro y hy; rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right] at hy ⊢
  calc ‖x₀ + r • y‖ ≤ ‖x₀‖ + ‖r • y‖ := norm_add_le _ _
    _ = dist x₀ 0 + r * ‖y‖ := by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    _ < dist x₀ 0 + r * 1 := by gcongr
    _ ≤ 1 := by linarith

private lemma openBall_le_unitBall_of_dist_add_le {d : ℕ} {x₀ : Euc d} {r : ℝ}
    (hball : dist x₀ 0 + r ≤ 1) :
    (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (Euc d)) ≤ unitBallOpens (Euc d) := by
  intro z hz
  rw [← SetLike.mem_coe, Opens.coe_mk, Metric.mem_ball] at hz
  rw [← SetLike.mem_coe, coe_unitBallOpens, Metric.mem_ball]
  calc dist z 0 ≤ dist z x₀ + dist x₀ 0 := dist_triangle z x₀ 0
    _ < r + dist x₀ 0 := by gcongr
    _ ≤ 1 := by linarith

private lemma fderiv_add_smul {d : ℕ} (x₀ : Euc d) (r : ℝ) (y : Euc d) :
    fderiv ℝ (fun z : Euc d => x₀ + r • z) y = r • ContinuousLinearMap.id ℝ (Euc d) := by
  have h : HasFDerivAt (fun z : Euc d => x₀ + r • z)
      (0 + r • ContinuousLinearMap.id ℝ (Euc d)) y :=
    (hasFDerivAt_const x₀ y).add ((hasFDerivAt_id y).const_smul r)
  rw [zero_add] at h; exact h.fderiv

private lemma norm_fderiv_add_smul_le {d : ℕ} (x₀ : Euc d) {r : ℝ} (hr : 0 < r) (y : Euc d) :
    ‖fderiv ℝ (fun z : Euc d => x₀ + r • z) y‖ ≤ r := by
  rw [fderiv_add_smul, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))

private lemma abs_det_fderiv_add_smul {d : ℕ} (x₀ : Euc d) {r : ℝ} (hr : 0 < r) (y : Euc d) :
    r ^ d ≤ |(fderiv ℝ (fun z : Euc d => x₀ + r • z) y).det| := by
  rw [fderiv_add_smul, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    show (ContinuousLinearMap.id ℝ (Euc d) : Euc d →ₗ[ℝ] Euc d) = LinearMap.id from rfl,
    LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr d)]

private lemma norm_inv_smul_neg_add_sub {d : ℕ} (x₀ y z : Euc d)
    {r : ℝ} (hr : 0 < r) : ‖r⁻¹ • (-x₀ + z) - y‖ = r⁻¹ * ‖z - (x₀ + r • y)‖ := by
  rw [← inv_smul_smul₀ hr.ne' y, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_smul_smul₀ hr.ne']
  congr 1
  rw [sub_add_eq_sub_sub, add_comm (-x₀) z, ← sub_eq_add_neg]

private lemma image_add_smul_ball {d : ℕ} (x₀ y : Euc d) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (fun z => x₀ + r • z) '' Metric.ball y s = Metric.ball (x₀ + r • y) (r * s) := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩; rw [Metric.mem_ball] at hw ⊢
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]; exact mul_lt_mul_of_pos_left hw hr
  · intro hz
    refine ⟨r⁻¹ • (-x₀ + z), ?_, by dsimp only; rw [smul_inv_smul₀ hr.ne', add_neg_cancel_left]⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_inv_smul_neg_add_sub x₀ y z hr, inv_mul_lt_iff₀ hr]
    simpa [dist_eq_norm] using hz

private lemma image_add_smul_closedBall {d : ℕ} (x₀ y : Euc d) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (fun z => x₀ + r • z) '' Metric.closedBall y s = Metric.closedBall (x₀ + r • y) (r * s) := by
  ext z; refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩; rw [Metric.mem_closedBall] at hw ⊢
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hw hr.le
  · intro hz
    refine ⟨r⁻¹ • (-x₀ + z), ?_, by dsimp only; rw [smul_inv_smul₀ hr.ne', add_neg_cancel_left]⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_inv_smul_neg_add_sub x₀ y z hr,
      inv_mul_le_iff₀ hr]
    simpa [dist_eq_norm] using hz

private lemma w1p_value_add {d : ℕ} (a b : W1p volume (unitBallOpens (Euc d)) 2) :
    W1p.value (a + b) = W1p.value a + W1p.value b :=
  map_add _ a b

private lemma w1p_value_smul {d : ℕ} (c : ℝ) (a : W1p volume (unitBallOpens (Euc d)) 2) :
    W1p.value (c • a) = c • W1p.value a :=
  map_smul _ c a

private lemma w1p_gradient_smul {d : ℕ} (c : ℝ) (a : W1p volume (unitBallOpens (Euc d)) 2) :
    W1p.gradient (c • a) = c • W1p.gradient a :=
  map_smul _ c a

private def addSmulHomeomorph {d : ℕ} (x₀ : Euc d) {r : ℝ} (hr : 0 < r) : Euc d ≃ₜ Euc d :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x₀)

private lemma measurePreserving_addSmulHomeomorph {d : ℕ} (x₀ : Euc d) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (addSmulHomeomorph x₀ hr).toMeasurableEquiv
      (ENNReal.ofReal (r ^ d) • volume) volume := by
  refine ⟨(addSmulHomeomorph x₀ hr).toMeasurableEquiv.measurable, ?_⟩
  have hcomp : ((addSmulHomeomorph x₀ hr).toMeasurableEquiv : Euc d → Euc d) =
      (fun y => x₀ + y) ∘ (fun y => r • y) := rfl
  have hmap : Measure.map ((addSmulHomeomorph x₀ hr).toMeasurableEquiv : Euc d → Euc d) volume =
      ENNReal.ofReal (r ^ d)⁻¹ • volume := by
    rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul r),
      Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.2 (pow_pos hr d)),
      Measure.map_smul _ (measurable_const_add x₀).aemeasurable, map_add_left_eq_self]
  rw [Measure.map_smul _ (addSmulHomeomorph x₀ hr).toMeasurableEquiv.measurable.aemeasurable,
    hmap, smul_smul, ← ENNReal.ofReal_mul (pow_pos hr d).le,
    mul_inv_cancel₀ (pow_pos hr d).ne', ENNReal.ofReal_one, one_smul]

private lemma setIntegral_image_add_smul {d : ℕ} (x₀ : Euc d) {r : ℝ}
    (hr : 0 < r) (s : Set (Euc d)) (g : Euc d → ℝ) :
    ∫ x in (fun y => x₀ + r • y) '' s, g x ∂volume = r ^ d * ∫ y in s, g (x₀ + r • y) ∂volume := by
  let e := (addSmulHomeomorph x₀ hr).toMeasurableEquiv
  rw [show (fun y => x₀ + r • y) '' s = e '' s from rfl,
    ← (measurePreserving_addSmulHomeomorph x₀ hr).setIntegral_preimage_emb
      e.measurableEmbedding g (e '' s),
    Set.preimage_image_eq s e.injective, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_pos hr d).le, smul_eq_mul]; rfl

private lemma integrableOn_image_add_smul_iff {d : ℕ} (x₀ : Euc d) {r : ℝ}
    (hr : 0 < r) (s : Set (Euc d)) (g : Euc d → ℝ) :
    IntegrableOn g ((fun y => x₀ + r • y) '' s) volume ↔
      IntegrableOn (fun y => g (x₀ + r • y)) s volume := by
  let e := (addSmulHomeomorph x₀ hr).toMeasurableEquiv
  have h := ((measurePreserving_addSmulHomeomorph x₀ hr).integrableOn_comp_preimage
    e.measurableEmbedding (s := e '' s) (f := g)).symm
  dsimp only [IntegrableOn] at h ⊢
  rw [Set.preimage_image_eq s e.injective, Measure.restrict_smul] at h
  exact h.trans (integrable_smul_measure
    (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne' ENNReal.ofReal_ne_top)

private lemma ae_restrict_comp_add_smul {d : ℕ} {F : Type*} (x₀ : Euc d)
    {r : ℝ} (hr : 0 < r) {s : Set (Euc d)} {g₁ g₂ : Euc d → F}
    (h : g₁ =ᵐ[volume.restrict ((fun y => x₀ + r • y) '' s)] g₂) :
    (fun y => g₁ (x₀ + r • y)) =ᵐ[volume.restrict s] (fun y => g₂ (x₀ + r • y)) := by
  let e := (addSmulHomeomorph x₀ hr).toMeasurableEquiv
  have hmp := (measurePreserving_addSmulHomeomorph x₀ hr).restrict_preimage_emb
    e.measurableEmbedding (e '' s)
  rw [Set.preimage_image_eq s e.injective] at hmp
  have h1 := hmp.quasiMeasurePreserving.ae_eq_comp h
  rw [Measure.restrict_smul, Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul,
    mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.2 (pow_pos hr d)).ne'] at h1
  exact ae_iff.2 h1

/-- Change of variables for Euclidean ball averages under `z ↦ x₀ + r • z` (`r, s > 0`). -/
theorem setAverage_ball_add_smul {d : ℕ} (x₀ y : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) {s : ℝ} (hs : 0 < s) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ⨍ z in Metric.ball y s, g (x₀ + r • z) ∂volume =
      ⨍ x in Metric.ball (x₀ + r • y) (r * s), g x ∂volume := by
  rw [← image_add_smul_ball x₀ y hr s, setAverage_eq, setAverage_eq,
    setIntegral_image_add_smul x₀ hr (Metric.ball y s) g, image_add_smul_ball x₀ y hr s,
    Measure.addHaar_real_ball_of_pos volume (x₀ + r • y) (mul_pos hr hs),
    Measure.addHaar_real_ball_of_pos volume y hs, finrank_euclideanSpace_fin,
    mul_pow, smul_eq_mul, smul_eq_mul]; field_simp [pow_pos hr d]

/-- Pulling back `=ᵐ` from `Metric.ball (x₀ + r • y) (r * s)` to `Metric.ball y s` under
`z ↦ x₀ + r • z` (`r > 0`). -/
theorem ae_restrict_ball_add_smul {d : ℕ} {F : Type*} (x₀ y : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (s : ℝ) {g₁ g₂ : EuclideanSpace ℝ (Fin d) → F}
    (h : g₁ =ᵐ[volume.restrict (Metric.ball (x₀ + r • y) (r * s))] g₂) :
    (fun z => g₁ (x₀ + r • z)) =ᵐ[volume.restrict (Metric.ball y s)]
      (fun z => g₂ (x₀ + r • z)) := by
  rw [← image_add_smul_ball x₀ y hr s] at h
  exact ae_restrict_comp_add_smul x₀ hr h

private lemma setAverage_closedBall_comp_add_smul {d : ℕ} (x₀ y : Euc d)
    {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) (g : Euc d → ℝ) :
    ⨍ z in Metric.closedBall y s, g (x₀ + r • z) ∂volume =
      ⨍ x in Metric.closedBall (x₀ + r • y) (r * s), g x ∂volume := by
  rw [← image_add_smul_closedBall x₀ y hr s, setAverage_eq, setAverage_eq,
    setIntegral_image_add_smul x₀ hr (Metric.closedBall y s) g, image_add_smul_closedBall x₀ y hr s,
    Measure.addHaar_real_closedBall volume (x₀ + r • y) (mul_pos hr hs).le,
    Measure.addHaar_real_closedBall volume y hs.le, finrank_euclideanSpace_fin,
    mul_pow, smul_eq_mul, smul_eq_mul]; field_simp [pow_pos hr d]

end AffineHelpers

/-! ### Affine change of variables and rescaling on `unitBallOpens` -/

section Rescaling

private def affinePullbackUnitBallW1p {d : ℕ} (u : W1p volume (unitBallOpens (Euc d)) 2)
    (x₀ : Euc d) (r : ℝ) (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1) :
    W1p volume (unitBallOpens (Euc d)) 2 :=
  W1p.compL (fun y : Euc d => x₀ + r • y) (by norm_num)
    ((differentiable_const x₀).add (differentiable_id.const_smul r)).differentiableOn
    ((add_right_injective x₀).comp (smul_right_injective _ hr.ne')).injOn
    (mapsTo_unitBall_of_dist_add_le hr hball) (fun y _ => norm_fderiv_add_smul_le x₀ hr y)
    (pow_pos hr d) (fun y _ => (abs_det_fderiv_add_smul x₀ hr y).ge) u

private lemma value_affinePullbackUnitBallW1p_ae {d : ℕ} (u : W1p volume (unitBallOpens (Euc d)) 2)
    (x₀ : Euc d) (r : ℝ) (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1) :
    W1p.value (affinePullbackUnitBallW1p u x₀ r hr hball)
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => W1p.value u (x₀ + r • y) :=
  W1p.value_compL_ae (fun y : Euc d => x₀ + r • y) (by norm_num)
    ((differentiable_const x₀).add (differentiable_id.const_smul r)).differentiableOn
    ((add_right_injective x₀).comp (smul_right_injective _ hr.ne')).injOn
    (mapsTo_unitBall_of_dist_add_le hr hball) (fun y _ => norm_fderiv_add_smul_le x₀ hr y)
    (pow_pos hr d) (fun y _ => (abs_det_fderiv_add_smul x₀ hr y).ge) u

private lemma gradient_affinePullbackUnitBallW1p_ae {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2) (x₀ : Euc d) (r : ℝ) (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) :
    W1p.gradient (affinePullbackUnitBallW1p u x₀ r hr hball)
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => r • W1p.gradient u (x₀ + r • y) := by
  refine (W1p.gradient_compL_ae (fun y : Euc d => x₀ + r • y) (by norm_num)
    ((differentiable_const x₀).add (differentiable_id.const_smul r)).differentiableOn
    ((add_right_injective x₀).comp (smul_right_injective _ hr.ne')).injOn
    (mapsTo_unitBall_of_dist_add_le hr hball) (fun y _ => norm_fderiv_add_smul_le x₀ hr y)
    (pow_pos hr d) (fun y _ => (abs_det_fderiv_add_smul x₀ hr y).ge) u).mono fun y hy => ?_
  dsimp only [affinePullbackUnitBallW1p] at hy ⊢
  rw [hy, fderiv_add_smul, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
    ContinuousLinearMap.id_apply]

/-- Rescale `u ∈ W^{1,2}(B_1)` from `ball x₀ r ⊆ ball 0 1` to `B_1` via
`y ↦ σ * (u (x₀ + r • y) - p)`. -/
def rescaledUnitBallW1p {d : ℕ} (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1)
    (σ p : ℝ) : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2 :=
  have := isFiniteMeasure_restrict_unitBallOpens d
  σ • (affinePullbackUnitBallW1p u x₀ r hr hball -
    W1p.const (Omega := unitBallOpens (Euc d)) p)

/-- At zero amplitude scale `σ = 0`, `rescaledUnitBallW1p` vanishes in `W^{1,2}(B_1)`. -/
@[simp] theorem rescaledUnitBallW1p_zero {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1)
    (p : ℝ) :
    rescaledUnitBallW1p u x₀ r hr hball 0 p = 0 :=
  zero_smul ℝ _

/-- Almost-everywhere value formula for `PDE.rescaledUnitBallW1p`. -/
theorem value_rescaledUnitBallW1p_ae {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1)
    (σ p : ℝ) :
    W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p)
      =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
      fun y => σ * (W1p.value u (x₀ + r • y) - p) := by
  have := isFiniteMeasure_restrict_unitBallOpens d
  let uComp := affinePullbackUnitBallW1p u x₀ r hr hball
  change W1p.value (σ • (uComp - W1p.const (Omega := unitBallOpens (Euc d)) p)) =ᵐ[
    volume.restrict (unitBallOpens (Euc d))] _
  rw [map_smul, map_sub, W1p.value_const]
  filter_upwards [Lp.coeFn_smul σ (W1p.value uComp -
      Lp.const 2 (volume.restrict (unitBallOpens (Euc d) : Set (Euc d))) p),
    Lp.coeFn_sub (W1p.value uComp)
      (Lp.const 2 (volume.restrict (unitBallOpens (Euc d) : Set (Euc d))) p),
    value_affinePullbackUnitBallW1p_ae u x₀ r hr hball,
    Lp.coeFn_const 2 (volume.restrict (unitBallOpens (Euc d) : Set (Euc d))) p]
    with y hsmul hsub hcomp hconst
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hcomp, hconst, Function.const_apply, smul_eq_mul]

/-- Almost-everywhere weak-gradient formula for `PDE.rescaledUnitBallW1p`. -/
theorem gradient_rescaledUnitBallW1p_ae {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1)
    (σ p : ℝ) :
    W1p.gradient (rescaledUnitBallW1p u x₀ r hr hball σ p)
      =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
      fun y => (σ * r) • W1p.gradient u (x₀ + r • y) := by
  have := isFiniteMeasure_restrict_unitBallOpens d
  let uComp := affinePullbackUnitBallW1p u x₀ r hr hball
  change W1p.gradient (σ • (uComp - W1p.const (Omega := unitBallOpens (Euc d)) p)) =ᵐ[
    volume.restrict (unitBallOpens (Euc d))] _
  rw [map_smul, map_sub, W1p.gradient_const, sub_zero]
  filter_upwards [Lp.coeFn_smul σ (W1p.gradient uComp),
    gradient_affinePullbackUnitBallW1p_ae u x₀ r hr hball] with y hsmul hcomp
  rw [hsmul, Pi.smul_apply, hcomp, smul_smul]

/-- Convergence of closed-ball averages at `y ∈ ball 0 1` for `rescaledUnitBallW1p` from
convergence at `x₀ + r • y`. -/
theorem tendsto_setAverage_closedBall_rescaledUnitBallW1p {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) (σ p : ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.ball 0 1) {v : ℝ}
    (hv : Tendsto (fun s => ⨍ z in Metric.closedBall (x₀ + r • y) s, W1p.value u z ∂volume)
      (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun ε => ⨍ z in Metric.closedBall y ε,
      W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p) z ∂volume) (𝓝[>] 0)
      (𝓝 (σ * (v - p))) := by
  rw [Metric.mem_ball, dist_zero_right] at hy
  have := isFiniteMeasure_restrict_unitBallOpens d
  have hu_int : IntegrableOn (W1p.value u) (unitBallOpens (Euc d)) volume :=
    (Lp.memLp (W1p.value u)).integrable one_le_two
  have hev : (fun ε => ⨍ z in Metric.closedBall y ε,
      W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p) z ∂volume) =ᶠ[𝓝[>] 0]
      fun ε => σ *
        ((⨍ x in Metric.closedBall (x₀ + r • y) (r * ε), W1p.value u x ∂volume) - p) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 hy))] with ε hε
    have hsub1 : Metric.closedBall y ε ⊆ (unitBallOpens (Euc d) : Set (Euc d)) := by
      intro z hz; rw [Metric.mem_closedBall] at hz
      rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ dist z y + ‖y‖ := by
        simpa only [dist_zero_right] using dist_triangle z y 0
      linarith [hε.2]
    have hsub2 : Metric.closedBall (x₀ + r • y) (r * ε) ⊆
        (unitBallOpens (Euc d) : Set (Euc d)) := by
      rw [← image_add_smul_closedBall x₀ y hr ε]
      exact (mapsTo_unitBall_of_dist_add_le hr hball).mono_left hsub1 |>.image_subset
    have hint_u := (integrableOn_image_add_smul_iff x₀ hr (Metric.closedBall y ε) (W1p.value u)).1
      (by rw [image_add_smul_closedBall x₀ y hr ε]; exact hu_int.mono_set hsub2)
    rw [average_congr (ae_restrict_of_ae_restrict_of_subset hsub1
      (value_rescaledUnitBallW1p_ae u x₀ hr hball σ p))]
    simp_rw [← smul_eq_mul (a := σ)]
    rw [average_const_smul,
      setAverage_fun_sub hint_u (integrableOn_const measure_closedBall_lt_top.ne),
      setAverage_const (measure_closedBall_pos volume y hε.1).ne' measure_closedBall_lt_top.ne,
      smul_eq_mul, setAverage_closedBall_comp_add_smul x₀ y hr hε.1 (W1p.value u), smul_eq_mul]
  have hcont : Continuous (fun ε : ℝ => r * ε) := continuous_const.mul continuous_id
  have hmul0 : Tendsto (fun ε : ℝ => r * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hmul : Tendsto (fun ε : ℝ => r * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmul0
      (eventually_nhdsWithin_of_forall fun _ hε => mul_pos hr hε)
  exact ((hv.comp hmul).sub_const p |>.const_mul σ).congr' hev.symm

/-- Precise representative transformation at Lebesgue points `y ∈ ball 0 1` under
`rescaledUnitBallW1p`. -/
theorem preciseRepresentative_rescaledUnitBallW1p_of_tendsto {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) (σ p : ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.ball 0 1)
    (hv : ∃ v : ℝ, Tendsto (fun s => ⨍ z in Metric.closedBall (x₀ + r • y) s,
      W1p.value u z ∂volume) (𝓝[>] 0) (𝓝 v)) :
    preciseRepresentative volume (W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p)) y =
      σ * (preciseRepresentative volume (W1p.value u) (x₀ + r • y) - p) := by
  obtain ⟨v, hv⟩ := hv
  rw [preciseRepresentative_eq_of_tendsto hv, preciseRepresentative_eq_of_tendsto
    (tendsto_setAverage_closedBall_rescaledUnitBallW1p u x₀ hr hball σ p hy hv)]

/-- Almost-everywhere precise representative transformation on
`unitBallOpens (EuclideanSpace ℝ (Fin d))` under `rescaledUnitBallW1p`. -/
theorem preciseRepresentative_rescaledUnitBallW1p_ae {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) (σ p : ℝ) :
    (fun y => preciseRepresentative volume (W1p.value (rescaledUnitBallW1p u x₀ r hr hball σ p)) y)
      =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
      fun y => σ * (preciseRepresentative volume (W1p.value u) (x₀ + r • y) - p) := by
  set w := rescaledUnitBallW1p u x₀ r hr hball σ p
  set B : Opens (Euc d) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hu_on : (W1p.value u : Euc d → ℝ) =ᵐ[volume.restrict B]
      preciseRepresentative volume (W1p.value u) :=
    ae_restrict_of_ae_restrict_of_subset (openBall_le_unitBall_of_dist_add_le hball)
      (W1p.ae_eq_preciseRepresentative u)
  have himg : (fun y : Euc d => x₀ + r • y) '' Metric.ball 0 1 = Metric.ball x₀ r := by
    simpa using image_add_smul_ball x₀ 0 hr 1
  rw [show (B : Set (Euc d)) = Metric.ball x₀ r from Opens.coe_mk, ← himg] at hu_on
  have hu_ae := ae_restrict_comp_add_smul x₀ hr hu_on
  rw [← coe_unitBallOpens (Euc d)] at hu_ae
  filter_upwards [(W1p.ae_eq_preciseRepresentative w).symm,
    value_rescaledUnitBallW1p_ae u x₀ hr hball σ p, hu_ae] with y h1 h2 h3; rw [h1, h2, h3]

private lemma perturbedDirichletEnergy_le_of_eq_outside {d : ℕ}
    {F₁ F₂ : Euc d → ℝ → ℝ} {δ₁ δ₂ : ℝ}
    {x₀ : Euc d} {r : ℝ} (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) {σ : ℝ} (hσ : 0 < σ) (p : ℝ)
    {u v₁ w v₂ : W1p volume (unitBallOpens (Euc d)) 2}
    (hu_int : IntegrableOn (fun x => δ₁ * F₁ x (W1p.value u x)) (unitBallOpens (Euc d)) volume)
    (hv₂_int : IntegrableOn (fun x => δ₂ * F₂ x (W1p.value v₂ x)) (unitBallOpens (Euc d)) volume)
    (hscale : ∀ x z, δ₂ * F₂ x z = σ ^ 2 * r ^ 2 * δ₁ * F₁ (x₀ + r • x) (σ⁻¹ * z + p))
    (hu_val_pull : (fun y => W1p.value u (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => σ⁻¹ * W1p.value w y + p)
    (hu_grad_pull : (fun y => W1p.gradient u (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => (σ * r)⁻¹ • W1p.gradient w y)
    (hv₁_val_pull : (fun y => W1p.value v₁ (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => σ⁻¹ * W1p.value v₂ y + p)
    (hv₁_grad_pull : (fun y => W1p.gradient v₁ (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => (σ * r)⁻¹ • W1p.gradient v₂ y)
    (hoff_val : ∀ᵐ z ∂volume.restrict (unitBallOpens (Euc d)),
      z ∉ ((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (Euc d)) : Set _) →
        W1p.value v₁ z = W1p.value u z)
    (hoff_grad : ∀ᵐ z ∂volume.restrict (unitBallOpens (Euc d)),
      z ∉ ((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (Euc d)) : Set _) →
        W1p.gradient v₁ z = W1p.gradient u z)
    (henergy : perturbedDirichletEnergy F₁ δ₁ (unitBallOpens (Euc d)) u ≤
      perturbedDirichletEnergy F₁ δ₁ (unitBallOpens (Euc d)) v₁) :
    perturbedDirichletEnergy F₂ δ₂ (unitBallOpens (Euc d)) w ≤
      perturbedDirichletEnergy F₂ δ₂ (unitBallOpens (Euc d)) v₂ := by
  set B : Opens (Euc d) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hsub : B ≤ unitBallOpens (Euc d) := openBall_le_unitBall_of_dist_add_le hball
  have hB_img : (fun y => x₀ + r • y) '' (unitBallOpens (Euc d) : Set (Euc d)) =
      (B : Set (Euc d)) := by
    rw [coe_unitBallOpens, show (B : Set (Euc d)) = Metric.ball x₀ r from Opens.coe_mk]
    simpa using image_add_smul_ball x₀ 0 hr 1
  set D : Set (Euc d) := (unitBallOpens (Euc d) : Set _) \ (B : Set _)
  have hD_meas : MeasurableSet D :=
    (unitBallOpens (Euc d)).isOpen.measurableSet.diff B.isOpen.measurableSet
  have hv₁_off : (fun z => δ₁ * F₁ z (W1p.value v₁ z)) =ᵐ[volume.restrict D]
      fun z => δ₁ * F₁ z (W1p.value u z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hoff_val,
      ae_restrict_mem hD_meas] with z hz hzD
    rw [hz hzD.2]
  have hv₁_int : IntegrableOn (fun z => δ₁ * F₁ z (W1p.value v₁ z))
      (unitBallOpens (Euc d)) volume := by
    have hv₁_on : IntegrableOn (fun z => δ₁ * F₁ z (W1p.value v₁ z)) B volume := by
      rw [← hB_img, integrableOn_image_add_smul_iff x₀ hr, IntegrableOn]
      refine Integrable.congr (hv₂_int.const_mul (σ ^ 2 * r ^ 2)⁻¹) ?_
      filter_upwards [hv₁_val_pull] with y hy
      rw [hy, hscale y (W1p.value v₂ y)]; field_simp [hσ.ne', hr.ne']
    have hunion := hv₁_on.union ((hu_int.mono_set sdiff_subset).congr hv₁_off.symm)
    rwa [Set.union_sdiff_cancel hsub] at hunion
  have hEu_int : IntegrableOn
      (fun x => ‖W1p.gradient u x‖ ^ 2 + δ₁ * F₁ x (W1p.value u x))
      (unitBallOpens (Euc d)) volume :=
    (Lp.memLp (W1p.gradient u)).integrable_norm_pow two_ne_zero |>.add hu_int
  have hEv₁_int : IntegrableOn
      (fun x => ‖W1p.gradient v₁ x‖ ^ 2 + δ₁ * F₁ x (W1p.value v₁ x))
      (unitBallOpens (Euc d)) volume :=
    (Lp.memLp (W1p.gradient v₁)).integrable_norm_pow two_ne_zero |>.add hv₁_int
  have hD_eq : ∫ z in D, (‖W1p.gradient v₁ z‖ ^ 2 + δ₁ * F₁ z (W1p.value v₁ z)) =
      ∫ z in D, (‖W1p.gradient u z‖ ^ 2 + δ₁ * F₁ z (W1p.value u z)) := by
    refine integral_congr_ae ?_
    have hg_off : (fun z => ‖W1p.gradient v₁ z‖ ^ 2) =ᵐ[volume.restrict D]
        fun z => ‖W1p.gradient u z‖ ^ 2 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset hoff_grad,
        ae_restrict_mem hD_meas] with z hz hzD
      rw [hz hzD.2]
    filter_upwards [hv₁_off, hg_off] with z hval hgrad; rw [hval, hgrad]
  have hsplit_u : perturbedDirichletEnergy F₁ δ₁ (unitBallOpens (Euc d)) u =
      (∫ z in B, (‖W1p.gradient u z‖ ^ 2 + δ₁ * F₁ z (W1p.value u z))) +
      ∫ z in D, (‖W1p.gradient u z‖ ^ 2 + δ₁ * F₁ z (W1p.value u z)) := by
    have hunion := setIntegral_union disjoint_sdiff_self_right hD_meas
      (hEu_int.mono_set hsub) (hEu_int.mono_set sdiff_subset)
    rw [Set.union_sdiff_cancel hsub] at hunion
    rw [perturbedDirichletEnergy_def, hunion]
  have hsplit_v₁ : perturbedDirichletEnergy F₁ δ₁ (unitBallOpens (Euc d)) v₁ =
      (∫ z in B, (‖W1p.gradient v₁ z‖ ^ 2 + δ₁ * F₁ z (W1p.value v₁ z))) +
      ∫ z in D, (‖W1p.gradient v₁ z‖ ^ 2 + δ₁ * F₁ z (W1p.value v₁ z)) := by
    have hunion := setIntegral_union disjoint_sdiff_self_right hD_meas
      (hEv₁_int.mono_set hsub) (hEv₁_int.mono_set sdiff_subset)
    rw [Set.union_sdiff_cancel hsub] at hunion
    rw [perturbedDirichletEnergy_def, hunion]
  have hB_le : ∫ z in B, (‖W1p.gradient u z‖ ^ 2 + δ₁ * F₁ z (W1p.value u z)) ≤
      ∫ z in B, (‖W1p.gradient v₁ z‖ ^ 2 + δ₁ * F₁ z (W1p.value v₁ z)) := by
    linarith [henergy, hsplit_u, hsplit_v₁, hD_eq]
  have hscale_int : ∀ a b : W1p volume (unitBallOpens (Euc d)) 2,
      ((fun y => W1p.value a (x₀ + r • y)) =ᵐ[volume.restrict (unitBallOpens (Euc d))]
        fun y => σ⁻¹ * W1p.value b y + p) →
      ((fun y => W1p.gradient a (x₀ + r • y)) =ᵐ[volume.restrict (unitBallOpens (Euc d))]
        fun y => (σ * r)⁻¹ • W1p.gradient b y) →
      ∫ z in B, (‖W1p.gradient a z‖ ^ 2 + δ₁ * F₁ z (W1p.value a z)) =
        (r ^ d * (σ ^ 2 * r ^ 2)⁻¹) * perturbedDirichletEnergy F₂ δ₂ (unitBallOpens (Euc d)) b := by
    intro a b hva hga
    rw [← hB_img, setIntegral_image_add_smul x₀ hr, perturbedDirichletEnergy_def, mul_assoc]
    rw [← integral_const_mul (σ ^ 2 * r ^ 2)⁻¹]
    refine congr_arg (r ^ d * ·) (integral_congr_ae ?_)
    filter_upwards [hva, hga] with y hy_val hy_grad
    rw [hy_val, hy_grad, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (mul_pos hσ hr).le),
      mul_pow, inv_pow, mul_pow, hscale y (W1p.value b y)]
    field_simp [hσ.ne', hr.ne']
  rw [hscale_int u w hu_val_pull hu_grad_pull, hscale_int v₁ v₂ hv₁_val_pull hv₁_grad_pull] at hB_le
  exact le_of_mul_le_mul_left hB_le (by positivity)

private lemma exists_pushforward_w1p0Submodule_unitBall {d : ℕ}
    {x₀ : Euc d} {r : ℝ} (hr : 0 < r) (hball : dist x₀ 0 + r ≤ 1)
    (φ : W1p volume (unitBallOpens (Euc d)) 2)
    (hφ : φ ∈ w1p0Submodule volume (unitBallOpens (Euc d)) 2) :
    ∃ ψ ∈ w1p0Submodule volume (unitBallOpens (Euc d)) 2,
      (∀ᵐ z ∂volume.restrict (unitBallOpens (Euc d)),
        z ∉ ((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (Euc d)) : Set _) →
          W1p.value ψ z = 0) ∧
      (∀ᵐ z ∂volume.restrict (unitBallOpens (Euc d)),
        z ∉ ((⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (Euc d)) : Set _) →
          W1p.gradient ψ z = 0) ∧
      ((fun y => W1p.value ψ (x₀ + r • y)) =ᵐ[volume.restrict (unitBallOpens (Euc d))]
        W1p.value φ) ∧
      ((fun y => W1p.gradient ψ (x₀ + r • y)) =ᵐ[volume.restrict (unitBallOpens (Euc d))]
        fun y => r⁻¹ • W1p.gradient φ y) := by
  set B : Opens (Euc d) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hsub : B ≤ unitBallOpens (Euc d) := openBall_le_unitBall_of_dist_add_le hball
  let Ψ : Euc d → Euc d := fun z => r⁻¹ • (z - x₀)
  have hΨ_diff : DifferentiableOn ℝ Ψ B :=
    ((differentiable_id.sub_const x₀).const_smul r⁻¹).differentiableOn
  have hΨ_inj : InjOn Ψ B := fun z₁ _ z₂ _ (hz : r⁻¹ • (z₁ - x₀) = r⁻¹ • (z₂ - x₀)) =>
    sub_left_injective (smul_right_injective _ (inv_ne_zero hr.ne') hz)
  have hΨ_maps : MapsTo Ψ B (unitBallOpens (Euc d)) := fun z hz => by
    rw [show (B : Set (Euc d)) = Metric.ball x₀ r from Opens.coe_mk, Metric.mem_ball] at hz
    rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm, inv_mul_lt_iff₀ hr]; linarith
  have hΨ_fderiv : ∀ z, fderiv ℝ Ψ z = r⁻¹ • ContinuousLinearMap.id ℝ (Euc d) := fun z =>
    (((hasFDerivAt_id z).sub_const x₀).const_smul r⁻¹ :
      HasFDerivAt (fun w : Euc d => r⁻¹ • (w - x₀))
        (r⁻¹ • ContinuousLinearMap.id ℝ (Euc d)) z).fderiv
  have hΨ_L : ∀ z ∈ (B : Set (Euc d)), ‖fderiv ℝ Ψ z‖ ≤ r⁻¹ := fun z _ => by
    rw [hΨ_fderiv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
  have hΨ_det : ∀ z ∈ (B : Set (Euc d)), r⁻¹ ^ d ≤ |(fderiv ℝ Ψ z).det| :=
    fun z _ => by
      rw [hΨ_fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        show (ContinuousLinearMap.id ℝ (Euc d) : Euc d →ₗ[ℝ] Euc d) = LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos (inv_pos.2 hr) d)]
  obtain ⟨φB, hφB_eq⟩ : ∃ x : W1p volume B 2,
      W1p.compL Ψ (by norm_num) hΨ_diff hΨ_inj hΨ_maps hΨ_L (pow_pos (inv_pos.2 hr) d) hΨ_det φ =
        x := ⟨_, rfl⟩
  have hφB : φB ∈ w1p0Submodule volume B 2 := by
    rw [← hφB_eq]
    exact W1p.compL_mem_w1p0Submodule_of_leftInvOn Ψ (by norm_num) hΨ_diff hΨ_inj hΨ_maps hΨ_L
      (pow_pos (inv_pos.2 hr) d) hΨ_det (Ψ := fun y => x₀ + r • y)
      (continuous_const.add (continuous_id.const_smul r)).continuousOn
      (fun y hy => by
        dsimp only
        rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right] at hy
        rw [show (B : Set (Euc d)) = Metric.ball x₀ r from Opens.coe_mk,
          Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr hy)
      (fun z _ => by dsimp only [Ψ]; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]) hφ
  obtain ⟨ψ, hψ_eq⟩ : ∃ x : W1p volume (unitBallOpens (Euc d)) 2,
      (W1p0.extendByZeroL hsub ⟨φB, hφB⟩ : W1p volume (unitBallOpens (Euc d)) 2) = x := ⟨_, rfl⟩
  have hB_img : (fun y => x₀ + r • y) '' (unitBallOpens (Euc d) : Set (Euc d)) =
      (B : Set (Euc d)) := by
    rw [coe_unitBallOpens, show (B : Set (Euc d)) = Metric.ball x₀ r from Opens.coe_mk]
    simpa using image_add_smul_ball x₀ 0 hr 1
  refine ⟨ψ, by rw [← hψ_eq]; exact (W1p0.extendByZeroL hsub ⟨φB, hφB⟩).property, ?_, ?_, ?_, ?_⟩
  · have h := ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ B.isOpen.measurableSet.nullMeasurableSet hsub
      (W1p.value φB)
    rwa [← W1p0.value_extendByZeroL hsub ⟨φB, hφB⟩, hψ_eq] at h
  · have h := ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ B.isOpen.measurableSet.nullMeasurableSet hsub
      (W1p.gradient φB)
    rwa [← W1p0.gradient_extendByZeroL hsub ⟨φB, hφB⟩, hψ_eq] at h
  · have h := coeFn_extendByZeroLpₗᵢ_restrict ℝ B.isOpen.measurableSet.nullMeasurableSet hsub
      (W1p.value φB)
    rw [← W1p0.value_extendByZeroL hsub ⟨φB, hφB⟩, hψ_eq, ← hφB_eq] at h
    have hon := h.trans (W1p.value_compL_ae Ψ (by norm_num) hΨ_diff hΨ_inj hΨ_maps hΨ_L
      (pow_pos (inv_pos.2 hr) d) hΨ_det φ)
    rw [← hB_img] at hon
    exact (ae_restrict_comp_add_smul x₀ hr hon).mono fun y hy => by
      dsimp only [Ψ] at hy; rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne'] at hy
  · have h := coeFn_extendByZeroLpₗᵢ_restrict ℝ B.isOpen.measurableSet.nullMeasurableSet hsub
      (W1p.gradient φB)
    rw [← W1p0.gradient_extendByZeroL hsub ⟨φB, hφB⟩, hψ_eq, ← hφB_eq] at h
    have hon : ∀ᵐ z ∂volume.restrict B, W1p.gradient ψ z = r⁻¹ • W1p.gradient φ (Ψ z) := by
      refine h.trans ((W1p.gradient_compL_ae Ψ (by norm_num) hΨ_diff hΨ_inj hΨ_maps hΨ_L
        (pow_pos (inv_pos.2 hr) d) hΨ_det φ).mono fun z hz => ?_)
      rw [hz]; dsimp only
      rw [hΨ_fderiv, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
        ContinuousLinearMap.id_apply]
    rw [← hB_img] at hon
    exact (ae_restrict_comp_add_smul x₀ hr hon).mono fun y hy => by
      dsimp only [Ψ] at hy; rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne'] at hy

/-- Minimizer invariance under affine rescaling `y ↦ σ * (u (x₀ + r • y) - p)` on
`unitBallOpens (EuclideanSpace ℝ (Fin d))`. -/
theorem isPerturbedDirichletMinimizer_rescaledUnitBallW1p {d : ℕ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) {σ : ℝ} (hσ : 0 < σ) (p : ℝ)
    {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {δ₁ δ₂ : ℝ}
    (hu_int : IntegrableOn (fun x => δ₁ * F₁ x (W1p.value u x))
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) volume)
    (hw_int : ∀ v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2,
      v - rescaledUnitBallW1p u x₀ r hr hball σ p ∈
        w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2 →
      IntegrableOn (fun x => δ₂ * F₂ x (W1p.value v x))
        (unitBallOpens (EuclideanSpace ℝ (Fin d))) volume)
    (hscale : ∀ x z, δ₂ * F₂ x z = σ ^ 2 * r ^ 2 * δ₁ * F₁ (x₀ + r • x) (σ⁻¹ * z + p))
    (hmin : IsPerturbedDirichletMinimizer F₁ δ₁ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u) :
    IsPerturbedDirichletMinimizer F₂ δ₂ (unitBallOpens (EuclideanSpace ℝ (Fin d)))
      (rescaledUnitBallW1p u x₀ r hr hball σ p) := by
  set w := rescaledUnitBallW1p u x₀ r hr hball σ p
  rw [isPerturbedDirichletMinimizer_iff]; intro φ hφ
  set v₂ := w + φ
  have hv₂_sub : v₂ - w ∈ w1p0Submodule volume (unitBallOpens (Euc d)) 2 := by
    change w + φ - w ∈ _; rw [add_sub_cancel_left]; exact hφ
  obtain ⟨ψ, hψ_mem, hψ_val_off, hψ_grad_off, hψ_val_pull, hψ_grad_pull⟩ :=
    exists_pushforward_w1p0Submodule_unitBall hr hball φ hφ
  set v₁ : W1p volume (unitBallOpens (Euc d)) 2 := u + σ⁻¹ • ψ
  have henergy := hmin v₁ (by
    change u + σ⁻¹ • ψ - u ∈ w1p0Submodule volume (unitBallOpens (Euc d)) 2
    rw [add_sub_cancel_left]; exact Submodule.smul_mem _ σ⁻¹ hψ_mem)
  set B : Opens (Euc d) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hsub : B ≤ unitBallOpens (Euc d) := openBall_le_unitBall_of_dist_add_le hball
  have hB_img : (fun y => x₀ + r • y) '' (unitBallOpens (Euc d) : Set (Euc d)) =
      (B : Set (Euc d)) := by
    rw [coe_unitBallOpens, show (B : Set (Euc d)) = Metric.ball x₀ r from Opens.coe_mk]
    simpa using image_add_smul_ball x₀ 0 hr 1
  have hv₁_val_ae : W1p.value v₁ =ᵐ[volume.restrict (unitBallOpens (Euc d))]
      fun z => W1p.value u z + σ⁻¹ * W1p.value ψ z := by
    dsimp only [v₁]
    rw [w1p_value_add, w1p_value_smul]
    filter_upwards [Lp.coeFn_add (W1p.value u) (σ⁻¹ • W1p.value ψ),
      Lp.coeFn_smul σ⁻¹ (W1p.value ψ)] with z ha hsz
    rw [ha, Pi.add_apply, hsz, Pi.smul_apply, smul_eq_mul]
  have hv₁_grad_ae : W1p.gradient v₁ =ᵐ[volume.restrict (unitBallOpens (Euc d))]
      fun z => W1p.gradient u z + σ⁻¹ • W1p.gradient ψ z := by
    dsimp only [v₁]
    rw [map_add, w1p_gradient_smul]
    filter_upwards [Lp.coeFn_add (W1p.gradient u) (σ⁻¹ • W1p.gradient ψ),
      Lp.coeFn_smul σ⁻¹ (W1p.gradient ψ)] with z ha hsz
    rw [ha, Pi.add_apply, hsz, Pi.smul_apply]
  have hv₂_val : W1p.value v₂ =ᵐ[volume.restrict (unitBallOpens (Euc d))]
      fun y => W1p.value w y + W1p.value φ y := by
    dsimp only [v₂]
    rw [w1p_value_add]
    exact (Lp.coeFn_add (W1p.value w) (W1p.value φ)).mono fun y hy => by rw [hy, Pi.add_apply]
  have hv₂_grad : W1p.gradient v₂ =ᵐ[volume.restrict (unitBallOpens (Euc d))]
      fun y => W1p.gradient w y + W1p.gradient φ y := by
    dsimp only [v₂]
    rw [map_add]
    exact (Lp.coeFn_add (W1p.gradient w) (W1p.gradient φ)).mono fun y hy => by rw [hy, Pi.add_apply]
  have hu_val_pull : (fun y => W1p.value u (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => σ⁻¹ * W1p.value w y + p :=
    (value_rescaledUnitBallW1p_ae u x₀ hr hball σ p).mono fun y hyw => by
      dsimp only; rw [hyw]; field_simp [hσ.ne']; ring
  have hu_grad_pull : (fun y => W1p.gradient u (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => (σ * r)⁻¹ • W1p.gradient w y :=
    (gradient_rescaledUnitBallW1p_ae u x₀ hr hball σ p).mono fun y hyw => by
      dsimp only; rw [hyw, smul_smul, inv_mul_cancel₀ (mul_pos hσ hr).ne', one_smul]
  have hv₁_val_pull : (fun y => W1p.value v₁ (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => σ⁻¹ * W1p.value v₂ y + p := by
    have h1_on := ae_restrict_of_ae_restrict_of_subset hsub hv₁_val_ae
    rw [← hB_img] at h1_on
    filter_upwards [ae_restrict_comp_add_smul x₀ hr h1_on, hψ_val_pull, hu_val_pull, hv₂_val]
      with y hy1 hy2 hyu hyv₂; rw [hy1, hy2, hyu, hyv₂]; ring
  have hv₁_grad_pull : (fun y => W1p.gradient v₁ (x₀ + r • y))
      =ᵐ[volume.restrict (unitBallOpens (Euc d))] fun y => (σ * r)⁻¹ • W1p.gradient v₂ y := by
    have h1_on := ae_restrict_of_ae_restrict_of_subset hsub hv₁_grad_ae
    rw [← hB_img] at h1_on
    filter_upwards [ae_restrict_comp_add_smul x₀ hr h1_on, hψ_grad_pull, hu_grad_pull, hv₂_grad]
      with y hy1 hy2 hyu hyv₂; rw [hy1, hy2, hyu, smul_smul, ← mul_inv, hyv₂, smul_add]
  refine perturbedDirichletEnergy_le_of_eq_outside hr hball hσ p hu_int (hw_int v₂ hv₂_sub) hscale
    hu_val_pull hu_grad_pull hv₁_val_pull hv₁_grad_pull ?_ ?_ henergy
  · filter_upwards [hv₁_val_ae, hψ_val_off] with z h1 h2 hzB
    rw [h1, h2 hzB, mul_zero, add_zero]
  · filter_upwards [hv₁_grad_ae, hψ_grad_off] with z h1 h2 hzB
    rw [h1, h2 hzB, smul_zero, add_zero]

/-- Minimizer invariance under affine rescaling `y ↦ σ * (u (x₀ + r • y) - p)` when both
`F₁` and `F₂` are measurable with nonnegative quadratic growth. -/
theorem isPerturbedDirichletMinimizer_rescaledUnitBallW1p_of_bound {d : ℕ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : dist x₀ 0 + r ≤ 1) {σ : ℝ} (hσ : 0 < σ) (p : ℝ)
    {F₁ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {δ₁ δ₂ K₁ K₂ : ℝ}
    (hF₁_meas : Measurable (Function.uncurry F₁))
    (hF₁_bd : ∀ x z, 0 ≤ F₁ x z ∧ F₁ x z ≤ K₁ * (1 + z ^ 2))
    (hF₂_meas : Measurable (Function.uncurry F₂))
    (hF₂_bd : ∀ x z, 0 ≤ F₂ x z ∧ F₂ x z ≤ K₂ * (1 + z ^ 2))
    (hscale : ∀ x z, δ₂ * F₂ x z = σ ^ 2 * r ^ 2 * δ₁ * F₁ (x₀ + r • x) (σ⁻¹ * z + p))
    (hmin : IsPerturbedDirichletMinimizer F₁ δ₁ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u) :
    IsPerturbedDirichletMinimizer F₂ δ₂ (unitBallOpens (EuclideanSpace ℝ (Fin d)))
      (rescaledUnitBallW1p u x₀ r hr hball σ p) :=
  isPerturbedDirichletMinimizer_rescaledUnitBallW1p hr hball hσ p
    ((integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq
      (volume_unitBallOpens_ne_top d) hF₁_meas hF₁_bd u).const_mul δ₁)
    (fun v _ => (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq
      (volume_unitBallOpens_ne_top d) hF₂_meas hF₂_bd v).const_mul δ₂)
    hscale hmin

end Rescaling

end PDE
