/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.Variational.MoreauDecomposition
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import PaperLib.Optimization.FirstOrder.BallSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Randomized Ball Smoothing, Two-Point Estimators, and Robinson–Atenas Transport

Analytic infrastructure for zeroth-order nonsmooth optimization:

1. **Robinson–Atenas transport** on any real Hilbert space `H`: every approximate `ν`-subgradient
   `G ∈ ∂_ν g(x)` of an l.s.c. convex `g : H → ℝ` transports, for any `r > 0`, to a unique exact
   subgradient `G - r⁻¹ • v ∈ ∂g(x + r • v)` with `‖v‖ ≤ √ν`, yielding weakly convex/concave
   approximate-subgradient transport bounds.
2. **Randomized ball smoothing & two-point gradient estimator** on any finite-dimensional real
   inner product space `E`: `ballSmoothedFun ε g` preserves Lipschitz constants and weak
   convexity/concavity, approximates `g` within `ε * M`, and in every dimension `m ≥ 1` has
   `(√m * M / ε)`-Lipschitz Fréchet gradient `𝔼_{u ~ Unif(S(0, 1))} [twoPointEstimator g ε x u]`
   with second moment `≤ 9 * m * M ^ 2 ≤ 16 * √(2 * π) * m * M ^ 2`.
3. **One-dimensional sphere-smoothing counterexample**: `sphereSmoothedFun 1 |·|` equals
   `x ↦ (|x + 1| + |x - 1|) / 2` and is not differentiable at `x = 1`.

## References

* Wenjie Li, Mohamad Assaad, *Distributed Zeroth-Order Stochastic Optimization in Time-varying
  Networks*, arXiv:2105.12597 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti TauCeti.Probability
  TopologicalSpace Topology
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace NonsmoothOptimization

/-! ### 1. Robinson–Atenas Transport and Weakly Convex/Concave Transport -/

section RobinsonAtenas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma lowerSemicontinuous_coe_ereal {f : H → ℝ} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun z ↦ (f z : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
  induction y with
  | bot => convert isOpen_univ; ext z; simp [EReal.bot_lt_coe]
  | top => convert isOpen_empty; ext z; simp
  | coe r => convert (lowerSemicontinuous_iff_isOpen_preimage.1 hf) r; ext z; simp

/-- Subgradients of `z ↦ f z + (ρ / 2) * ‖z‖ ^ 2` as global quadratic minorants of `f`. -/
theorem mem_subdifferential_add_half_norm_sq_iff {f : H → ℝ} {ρ : ℝ} {y w : H} :
    w + ρ • y ∈ subdifferential (innerₗ H)
        (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y ↔
      ∀ z : H, f y + ⟪w, z - y⟫ - (ρ / 2) * ‖z - y‖ ^ 2 ≤ f z := by
  rw [mem_subdifferential_coe_iff]; refine forall_congr' fun z ↦ ?_
  have hq : ‖z‖ ^ 2 - ‖y‖ ^ 2 = 2 * ⟪y, z - y⟫ + ‖z - y‖ ^ 2 := by
    rw [show ‖z‖ ^ 2 = ‖y + (z - y)‖ ^ 2 by rw [add_sub_cancel], norm_add_sq_real]; ring
  have hq' : (ρ / 2) * (‖z‖ ^ 2 - ‖y‖ ^ 2) = ρ * ⟪y, z - y⟫ + (ρ / 2) * ‖z - y‖ ^ 2 := by
    rw [hq]; ring
  rw [innerₗ_apply_apply, inner_add_right, real_inner_smul_right,
    real_inner_comm w (z - y), real_inner_comm y (z - y)]
  constructor <;> intro h <;> linarith

/-- Subgradients of `z ↦ (ρ / 2) * ‖z‖ ^ 2 - f z` as global quadratic majorants of `f`. -/
theorem mem_subdifferential_half_norm_sq_sub_iff {f : H → ℝ} {ρ : ℝ} {y w : H} :
    ρ • y - w ∈ subdifferential (innerₗ H)
        (fun z ↦ (((ρ / 2) * ‖z‖ ^ 2 - f z : ℝ) : EReal)) y ↔
      ∀ z : H, f z ≤ f y + ⟪w, z - y⟫ + (ρ / 2) * ‖z - y‖ ^ 2 := by
  have hsub := mem_subdifferential_add_half_norm_sq_iff (f := -f) (ρ := ρ) (y := y) (w := -w)
  rw [show (fun z : H ↦ (((-f) z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ (((ρ / 2) * ‖z‖ ^ 2 - f z : ℝ) : EReal) by ext z; simp [sub_eq_add_neg, add_comm],
    show -w + ρ • y = ρ • y - w by abel] at hsub
  rw [hsub]; refine forall_congr' fun z ↦ ?_
  simp only [Pi.neg_apply, inner_neg_left]; constructor <;> intro h <;> linarith

/-- **Robinson–Atenas subdifferential transport**. For l.s.c. convex `g : H → ℝ`, `r > 0`, and
`G ∈ ∂_ν g(x)`, there is a unique `v : H` with `G - r⁻¹ • v ∈ ∂g(x + r • v)`, and every such `v`
satisfies `‖v‖ ≤ √ν`. -/
theorem robinson_atenas_transport [CompleteSpace H] {g : H → ℝ}
    (hg_conv : ConvexOn ℝ univ g) (hg_lsc : LowerSemicontinuous g)
    {r ν : ℝ} (hr : 0 < r) {x G : H}
    (hG : G ∈ epsSubdifferential (innerₗ H) (fun z ↦ (g z : EReal)) ν x) :
    (∃! v : H, G - r⁻¹ • v ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) (x + r • v)) ∧
      ∀ v : H, G - r⁻¹ • v ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) (x + r • v) →
        ‖v‖ ≤ Real.sqrt ν := by
  let φ : H → EReal := fun z ↦ (g z : EReal) + ((innerₗ H z (-G) + 0 : ℝ) : EReal)
  have hφ_eq : φ = fun z ↦ ((g z + (innerₗ H z (-G) + 0) : ℝ) : EReal) := by
    ext z; simp [φ, EReal.coe_add]
  have hφ_prop : IsProper φ := by rw [hφ_eq]; exact isProper_coe _
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
    (convex_epigraph_add_affine_iff (innerₗ H) (f := fun z ↦ (g z : EReal)) (-G) 0).2 <| by
      simpa using (convexOn_iff_convex_epigraph_ite (Ω := univ) (u := g)).1 hg_conv
  have hφ_lsc : LowerSemicontinuous φ := by
    rw [hφ_eq]
    exact lowerSemicontinuous_coe_ereal (hg_lsc.add (show Continuous (fun z : H ↦
      innerₗ H z (-G) + 0) by
      simpa [innerₗ_apply_apply] using continuous_id.inner continuous_const).lowerSemicontinuous)
  let τ : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 (sq_pos_of_pos hr)
  have hres_iff (v : H) : x + r • v ∈ moreauYosidaResolvent φ τ x ↔
      G - r⁻¹ • v ∈ subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) (x + r • v) := by
    rw [mem_moreauYosidaResolvent_iff_mem_subdifferential hφ_prop hφ_conv hτ,
      show ((τ : ℝ)⁻¹ • (x - (x + r • v))) = -(r⁻¹ • v) by
        change (r ^ 2)⁻¹ • _ = _; rw [sub_add_cancel_left, smul_neg, smul_smul]; congr 1
        field_simp [hr.ne']]
    simpa [φ, sub_neg_eq_add, add_comm, sub_eq_add_neg] using
      mem_subdifferential_add_affine_iff (innerₗ H) (f := fun z ↦ (g z : EReal))
        (x := x + r • v) (y := -(r⁻¹ • v)) (-G) 0
  refine ⟨?_, fun v hv ↦ ?_⟩
  · obtain ⟨p, hp, huniq⟩ := existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ x
    refine ⟨r⁻¹ • (p - x), (hres_iff _).1 (by rwa [smul_inv_smul₀ hr.ne', add_sub_cancel]),
      fun v hv ↦ ?_⟩
    rw [← eq_sub_of_add_eq' (huniq (x + r • v) ((hres_iff v).2 hv)), inv_smul_smul₀ hr.ne']
  · have h1 := (mem_subdifferential_coe_iff (innerₗ H) g).1 hv x
    have h2 := (mem_epsSubdifferential_coe_iff (innerₗ H) g).1 hG (x + r • v)
    simp only [innerₗ_apply_apply, sub_add_cancel_left, add_sub_cancel_left] at h1 h2
    have h1' : ⟪-(r • v), G - r⁻¹ • v⟫ = -r * ⟪v, G⟫ + ‖v‖ ^ 2 := by
      rw [inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hr.ne']; ring
    rw [h1'] at h1; rw [real_inner_smul_left] at h2
    exact (Real.sqrt_sq (norm_nonneg v)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- **Approximate subgradient transport for weakly convex functions.** For l.s.c. `ρ`-weakly
convex `f : H → ℝ` (`0 ≤ ρ`), `r > 0`, and `G + ρ • x ∈ ∂_ν (f + (ρ / 2) ‖·‖ ^ 2)(x)`, there
exist `y, w : H` with `‖y - x‖ ≤ r * √ν`, `‖w‖ ≤ ‖G‖ + (ρ * r + r⁻¹) * √ν`, and `w` a
`(-ρ)`-proximal subgradient of `f` at `y`. -/
theorem approx_subgradient_transport_weaklyConvex [CompleteSpace H] {f : H → ℝ} {ρ r ν : ℝ}
    (hρ : 0 ≤ ρ) (hr : 0 < r) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : ConvexOn ℝ univ (fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2)) {x G : H}
    (hG : G + ρ • x ∈ epsSubdifferential (innerₗ H)
      (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) ν x) :
    ∃ y w : H,
      (w + ρ • y ∈ subdifferential (innerₗ H)
        (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y) ∧
      (∀ z : H, f y + ⟪w, z - y⟫ - (ρ / 2) * ‖z - y‖ ^ 2 ≤ f z) ∧
      ‖y - x‖ ≤ r * Real.sqrt ν ∧ ‖w‖ ≤ ‖G‖ + (ρ * r + r⁻¹) * Real.sqrt ν := by
  obtain ⟨⟨v, hv, -⟩, hv_norm⟩ := robinson_atenas_transport hf_wc
    (hf_lsc.add (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous) hr hG
  have hv_le := hv_norm v hv
  have hw_mem : G - (ρ * r + r⁻¹) • v + ρ • (x + r • v) ∈ subdifferential (innerₗ H)
      (fun z ↦ ((f z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) (x + r • v) := by
    rwa [show G - (ρ * r + r⁻¹) • v + ρ • (x + r • v) = (G + ρ • x) - r⁻¹ • v by
      rw [smul_add, add_smul, smul_smul]; abel]
  refine ⟨x + r • v, G - (ρ * r + r⁻¹) • v, hw_mem,
    (mem_subdifferential_add_half_norm_sq_iff (f := f) (ρ := ρ)).1 hw_mem, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]; gcongr
  · calc ‖G - (ρ * r + r⁻¹) • v‖ ≤ ‖G‖ + ‖(ρ * r + r⁻¹) • v‖ := norm_sub_le G _
      _ = ‖G‖ + (ρ * r + r⁻¹) * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖G‖ + (ρ * r + r⁻¹) * Real.sqrt ν := by gcongr

/-- **Approximate subgradient transport for weakly concave functions.** Dual of
`approx_subgradient_transport_weaklyConvex` for u.s.c. `ρ`-weakly concave `f : H → ℝ`. -/
theorem approx_subgradient_transport_weaklyConcave [CompleteSpace H] {f : H → ℝ} {ρ r ν : ℝ}
    (hρ : 0 ≤ ρ) (hr : 0 < r) (hf_usc : UpperSemicontinuous f)
    (hf_wc : ConvexOn ℝ univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - f z)) {x G : H}
    (hG : ρ • x - G ∈ epsSubdifferential (innerₗ H)
      (fun z ↦ (((ρ / 2) * ‖z‖ ^ 2 - f z : ℝ) : EReal)) ν x) :
    ∃ y w : H,
      (ρ • y - w ∈ subdifferential (innerₗ H)
        (fun z ↦ (((ρ / 2) * ‖z‖ ^ 2 - f z : ℝ) : EReal)) y) ∧
      (∀ z : H, f z ≤ f y + ⟪w, z - y⟫ + (ρ / 2) * ‖z - y‖ ^ 2) ∧
      ‖y - x‖ ≤ r * Real.sqrt ν ∧ ‖w‖ ≤ ‖G‖ + (ρ * r + r⁻¹) * Real.sqrt ν := by
  have hfun : (fun z : H ↦ (-f) z + (ρ / 2) * ‖z‖ ^ 2) = fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - f z := by
    ext z; simp [sub_eq_add_neg, add_comm]
  have hG' : (-G) + ρ • x ∈ epsSubdifferential (innerₗ H)
      (fun z ↦ (((-f) z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) ν x := by
    simpa [hfun, sub_eq_add_neg, add_comm] using hG
  obtain ⟨y, w', -, hw'_quad, hy_norm, hw'_norm⟩ :=
    approx_subgradient_transport_weaklyConvex hρ hr hf_usc.neg (by rwa [hfun]) hG'
  have hquad : ∀ z : H, f z ≤ f y + ⟪-w', z - y⟫ + (ρ / 2) * ‖z - y‖ ^ 2 := fun z ↦ by
    have hz := hw'_quad z; simp only [Pi.neg_apply, inner_neg_left] at hz ⊢; linarith
  exact ⟨y, -w', (mem_subdifferential_half_norm_sq_sub_iff (f := f) (ρ := ρ)).2 hquad,
    hquad, hy_norm, by simpa [norm_neg] using hw'_norm⟩

end RobinsonAtenas

/-! ### 2. Randomized Ball Smoothing, Sphere Smoothing, and Basic Properties -/

section BasicSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Randomized ball smoothing `ballSmoothedFun ε g x = 𝔼_{u ~ Unif(B(0, 1))} [g (x + ε • u)]`,
defined via `PaperLib.Optimization.ballSmooth`. -/
def ballSmoothedFun (ε : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  PaperLib.Optimization.ballSmooth ε g x

/-- Unfolding formula for `ballSmoothedFun`. -/
theorem ballSmoothedFun_def (ε : ℝ) (g : E → ℝ) (x : E) :
    ballSmoothedFun ε g x = ∫ u, g (x + ε • u) ∂uniformBallMeasure (0 : E) 1 :=
  PaperLib.Optimization.ballSmooth_def ε g x

/-- Randomized sphere smoothing
`sphereSmoothedFun ε g x = 𝔼_{u ~ Unif(S(0, 1))} [g (x + ε • u)]`. -/
def sphereSmoothedFun (ε : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  ∫ u : sphere (0 : E) 1, g (x + ε • (u : E)) ∂uniformSphereMeasure E

/-- Unfolding formula for `sphereSmoothedFun`. -/
theorem sphereSmoothedFun_def (ε : ℝ) (g : E → ℝ) (x : E) :
    sphereSmoothedFun ε g x =
      ∫ u : sphere (0 : E) 1, g (x + ε • (u : E)) ∂uniformSphereMeasure E := (rfl)

/-- Symmetric two-point zeroth-order gradient estimator
`((finrank ℝ E : ℝ) / (2 * ε)) • ((g (x + ε • u) - g (x - ε • u)) • u)`. -/
def twoPointEstimator (g : E → ℝ) (ε : ℝ) (x u : E) : E :=
  ((finrank ℝ E : ℝ) / (2 * ε)) • ((g (x + ε • u) - g (x - ε • u)) • u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding formula for `twoPointEstimator`. -/
theorem twoPointEstimator_def (g : E → ℝ) (ε : ℝ) (x u : E) :
    twoPointEstimator g ε x u =
      ((finrank ℝ E : ℝ) / (2 * ε)) • ((g (x + ε • u) - g (x - ε • u)) • u) := (rfl)

private lemma isProbBall : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
  isProbabilityMeasure_uniformBallMeasure zero_le_one

/-- Ball smoothing at radius `0` returns `g x`. -/
@[simp]
theorem ballSmoothedFun_zero_radius (g : E → ℝ) (x : E) : ballSmoothedFun 0 g x = g x :=
  PaperLib.Optimization.ballSmooth_zero g x

/-- Ball smoothing preserves constant functions. -/
@[simp]
theorem ballSmoothedFun_const (ε c : ℝ) (x : E) : ballSmoothedFun ε (fun _ ↦ c) x = c :=
  PaperLib.Optimization.ballSmooth_const ε c x

/-- Ball smoothing commutes with negation. -/
@[simp]
theorem ballSmoothedFun_neg (ε : ℝ) (g : E → ℝ) (x : E) :
    ballSmoothedFun ε (-g) x = -ballSmoothedFun ε g x :=
  PaperLib.Optimization.ballSmooth_neg ε g x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symmetric two-point estimator is even in its direction vector `u`. -/
@[simp]
theorem twoPointEstimator_neg_dir (g : E → ℝ) (ε : ℝ) (x u : E) :
    twoPointEstimator g ε x (-u) = twoPointEstimator g ε x u := by
  simp only [twoPointEstimator_def, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [← smul_neg, ← neg_smul, neg_sub]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symmetric two-point estimator commutes with negation of the objective. -/
@[simp]
theorem twoPointEstimator_neg_fun (g : E → ℝ) (ε : ℝ) (x u : E) :
    twoPointEstimator (-g) ε x u = -twoPointEstimator g ε x u := by
  simp only [twoPointEstimator_def, Pi.neg_apply]
  rw [show -g (x + ε • u) - -g (x - ε • u) = -(g (x + ε • u) - g (x - ε • u)) by ring,
    neg_smul, smul_neg]

/-- Ball smoothing preserves continuous affine functions `z ↦ ⟪a, z⟫ + c`. -/
theorem ballSmoothedFun_affine (ε : ℝ) (a : E) (c : ℝ) (x : E) :
    ballSmoothedFun ε (fun z ↦ ⟪a, z⟫ + c) x = ⟪a, x⟫ + c := by
  have := isProbBall (E := E)
  have hid : Integrable (fun u : E ↦ u) (uniformBallMeasure (0 : E) 1) :=
    (memLp_id_uniformBallMeasure (0 : E) 1 1).integrable le_rfl
  have h1 : Integrable (fun u : E ↦ ⟪a, ε • u⟫) (uniformBallMeasure (0 : E) 1) := by
    simpa only [real_inner_smul_right] using ((hid.inner_const a).const_mul ε).congr
      (Eventually.of_forall fun u ↦ by rw [real_inner_comm])
  rw [ballSmoothedFun_def,
    show (fun u : E ↦ ⟪a, x + ε • u⟫ + c) = fun u ↦ (⟪a, x⟫ + c) + ⟪a, ε • u⟫ by
      ext u; rw [inner_add_right]; ring,
    integral_add (integrable_const _) h1, integral_const, probReal_univ, one_smul]
  simp_rw [real_inner_smul_right]
  rw [integral_const_mul, integral_inner hid, integral_id_uniformBallMeasure 0 zero_le_one,
    inner_zero_right, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_ball_shift (ε : ℝ) (x : E) : Continuous (fun u : E ↦ x + ε • u) :=
  continuous_const.add (continuous_const.smul continuous_id)

private lemma integrable_ball_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : Continuous f) : Integrable f (uniformBallMeasure (0 : E) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C <| by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu; exact hC u hu

private lemma integrable_ball_shift {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) (ε : ℝ) (x : E) :
    Integrable (fun u : E ↦ f (x + ε • u)) (uniformBallMeasure (0 : E) 1) :=
  integrable_ball_of_continuous (hf.comp (continuous_ball_shift ε x))

/-- **Uniform approximation bound for ball smoothing.** If `g` is `M`-Lipschitz and `0 ≤ ε`, then
`|ballSmoothedFun ε g x - g x| ≤ ε * M` for every `x : E`. -/
theorem abs_ballSmoothedFun_sub_le {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {ε : ℝ} (hε : 0 ≤ ε) (x : E) : |ballSmoothedFun ε g x - g x| ≤ ε * (M : ℝ) := by
  have := isProbBall (E := E)
  rw [ballSmoothedFun_def, ← Real.norm_eq_abs,
    show g x = ∫ _ : E, g x ∂uniformBallMeasure (0 : E) 1 by simp,
    ← integral_sub (integrable_ball_shift hg.continuous ε x) (integrable_const (g x)),
    ← show (∫ _ : E, (ε * (M : ℝ)) ∂uniformBallMeasure (0 : E) 1) = ε * (M : ℝ) by simp]
  refine norm_integral_le_of_norm_le (integrable_const _) ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  calc ‖g (x + ε • u) - g x‖ ≤ (M : ℝ) * dist (x + ε • u) x := by
        simpa [dist_eq_norm] using hg.dist_le_mul (x + ε • u) x
    _ = (M : ℝ) * (ε * ‖u‖) := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
    _ ≤ (M : ℝ) * (ε * 1) := by gcongr
    _ = ε * (M : ℝ) := by ring

/-- **Lipschitz preservation under ball smoothing.** If `g` is `M`-Lipschitz, then
`ballSmoothedFun ε g` is `M`-Lipschitz for every `ε : ℝ`. -/
theorem lipschitzWith_ballSmoothedFun {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) (ε : ℝ) :
    LipschitzWith M (ballSmoothedFun ε g) := by
  have := isProbBall (E := E)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [ballSmoothedFun_def, ballSmoothedFun_def, dist_eq_norm,
    ← integral_sub (integrable_ball_shift hg.continuous ε x)
      (integrable_ball_shift hg.continuous ε y),
    ← show (∫ _ : E, ((M : ℝ) * dist x y) ∂uniformBallMeasure (0 : E) 1) =
      (M : ℝ) * dist x y by simp]
  refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun u ↦ ?_)
  simpa [dist_eq_norm] using hg.dist_le_mul (x + ε • u) (y + ε • u)

/-- **Weak convexity preservation under ball smoothing.** If `g` is continuous and
`z ↦ g z + (ρ / 2) * ‖z‖ ^ 2` is convex, then `z ↦ ballSmoothedFun ε g z + (ρ / 2) * ‖z‖ ^ 2`
is convex. -/
theorem convexOn_ballSmoothedFun_add_half_norm_sq {g : E → ℝ} (hg : Continuous g) {ρ : ℝ}
    (hconv : ConvexOn ℝ univ (fun z ↦ g z + (ρ / 2) * ‖z‖ ^ 2)) (ε : ℝ) :
    ConvexOn ℝ univ (fun z ↦ ballSmoothedFun ε g z + (ρ / 2) * ‖z‖ ^ 2) := by
  have := isProbBall (E := E)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, ballSmoothedFun_def]
  set C := (ρ / 2) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2)
  have hpt (u : E) :
      g ((a • x + b • y) + ε • u) ≤ (a * g (x + ε • u) + b * g (y + ε • u)) + C := by
    have hc := hconv.2 (mem_univ (x + ε • u)) (mem_univ (y + ε • u)) ha hb hab
    rw [show a • (x + ε • u) + b • (y + ε • u) = (a • x + b • y) + ε • u by
      calc _ = (a • x + b • y) + (a + b) • (ε • u) := by rw [smul_add, smul_add, add_smul]; abel
        _ = _ := by rw [hab, one_smul]] at hc
    simp only [smul_eq_mul] at hc
    have hquad : ‖(a • x + b • y) + ε • u‖ ^ 2 - a * ‖x + ε • u‖ ^ 2 - b * ‖y + ε • u‖ ^ 2 =
        ‖a • x + b • y‖ ^ 2 - a * ‖x‖ ^ 2 - b * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real (a • x + b • y) (ε • u), norm_add_sq_real x (ε • u),
        norm_add_sq_real y (ε • u), inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linear_combination -‖ε • u‖ ^ 2 * hab
    have hquad' : (ρ / 2) * (‖(a • x + b • y) + ε • u‖ ^ 2 - a * ‖x + ε • u‖ ^ 2 -
        b * ‖y + ε • u‖ ^ 2) = -C := by rw [hquad]; dsimp only [C]; ring
    linarith
  have h1 := (integrable_ball_shift hg ε x).const_mul a
  have h2 := (integrable_ball_shift hg ε y).const_mul b
  have h12 : Integrable (fun u : E ↦ a * g (x + ε • u) + b * g (y + ε • u))
      (uniformBallMeasure (0 : E) 1) := h1.add h2
  have hint := integral_mono (integrable_ball_shift hg ε (a • x + b • y))
    (h12.add (integrable_const C)) hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add h12 (integrable_const C), integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  dsimp only [C] at hint; linarith

/-- **Weak concavity preservation under ball smoothing.** Dual of
`convexOn_ballSmoothedFun_add_half_norm_sq`. -/
theorem convexOn_half_norm_sq_sub_ballSmoothedFun {g : E → ℝ} (hg : Continuous g) {ρ : ℝ}
    (hconv : ConvexOn ℝ univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - g z)) (ε : ℝ) :
    ConvexOn ℝ univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - ballSmoothedFun ε g z) := by
  have hconv' : ConvexOn ℝ univ (fun z ↦ (-g) z + (ρ / 2) * ‖z‖ ^ 2) := by
    convert hconv using 1; ext z; simp [sub_eq_add_neg, add_comm]
  convert convexOn_ballSmoothedFun_add_half_norm_sq hg.neg hconv' ε using 1
  ext z; simp [ballSmoothedFun_neg, sub_eq_add_neg, add_comm]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma subgradient_le_of_convexOn_hasGradientAt {h : E → ℝ} {G x : E}
    (hconv : ConvexOn ℝ univ h) (hgrad : HasGradientAt h G x) (y : E) :
    h x + ⟪G, y - x⟫ ≤ h y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hderiv : HasDerivAt (fun t : ℝ ↦ h (x + t • (y - x))) ⟪G, y - x⟫ 0 := by
    have hf : HasFDerivAt h (InnerProductSpace.toDual ℝ E G) (x + (0 : ℝ) • (y - x)) := by
      simpa using hgrad.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hf.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (x + t • (y - x)) - h x)) (𝓝[>] 0) (𝓝 ⟪G, y - x⟫) :=
    by simpa [slope_def_field, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (h (x + t • (y - x)) - h x) ≤ h y - h x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by module] at hc
    simp only [smul_eq_mul] at hc; rw [inv_mul_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto htend hle]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasGradientAt_half_norm_sq (ρ : ℝ) (x : E) :
    HasGradientAt (fun z : E ↦ (ρ / 2) * ‖z‖ ^ 2) (ρ • x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ball_mem_nhds (0 : E) (by positivity : 0 < c / (|ρ / 2| + 1))] with h hh
  have hnorm : ‖h‖ < c / (|ρ / 2| + 1) := by simpa [dist_zero_right] using hh
  rw [show (ρ / 2) * ‖x + h‖ ^ 2 - (ρ / 2) * ‖x‖ ^ 2 - ⟪ρ • x, h⟫ = (ρ / 2) * ‖h‖ ^ 2 by
      rw [norm_add_sq_real, real_inner_smul_left]; ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  have h1 : |ρ / 2| * ‖h‖ ≤ c := by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < |ρ / 2| + 1)).1 hnorm, norm_nonneg h]
  calc |ρ / 2| * (‖h‖ * ‖h‖) = (|ρ / 2| * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by gcongr

/-- **Ball-smoothing gradient is a `(2 * ε * M)`-subgradient (weakly convex case).** If `g` is
`M`-Lipschitz, `0 ≤ ε`, `z ↦ g z + (ρ / 2) * ‖z‖ ^ 2` is convex, and `ballSmoothedFun ε g` has
gradient `G` at `x`, then `G + ρ • x ∈ ∂_{2 ε M} (g + (ρ / 2) ‖·‖ ^ 2)(x)`. -/
theorem add_smul_mem_epsSubdifferential_of_hasGradientAt_ballSmoothedFun {g : E → ℝ} {M : ℝ≥0}
    (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε)
    (hconv : ConvexOn ℝ univ (fun z ↦ g z + (ρ / 2) * ‖z‖ ^ 2)) {x G : E}
    (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    G + ρ • x ∈ epsSubdifferential (innerₗ E)
      (fun z ↦ ((g z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) (2 * ε * (M : ℝ)) x := by
  rw [mem_epsSubdifferential_coe_iff]; intro y
  have hs_grad : HasGradientAt (fun z ↦ ballSmoothedFun ε g z + (ρ / 2) * ‖z‖ ^ 2)
      (G + ρ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hgrad.hasFDerivAt.add (hasGradientAt_half_norm_sq ρ x).hasFDerivAt
  have hle := subgradient_le_of_convexOn_hasGradientAt
    (convexOn_ballSmoothedFun_add_half_norm_sq hg.continuous hconv ε) hs_grad y
  have hx := (abs_le.1 (abs_ballSmoothedFun_sub_le hg hε x)).1
  have hy := (abs_le.1 (abs_ballSmoothedFun_sub_le hg hε y)).2
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

/-- **Ball-smoothing gradient is a `(2 * ε * M)`-subgradient (weakly concave case).** Dual of
`add_smul_mem_epsSubdifferential_of_hasGradientAt_ballSmoothedFun`. -/
theorem smul_sub_mem_epsSubdifferential_of_hasGradientAt_ballSmoothedFun {g : E → ℝ} {M : ℝ≥0}
    (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε)
    (hconv : ConvexOn ℝ univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - g z)) {x G : E}
    (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    ρ • x - G ∈ epsSubdifferential (innerₗ E)
      (fun z ↦ (((ρ / 2) * ‖z‖ ^ 2 - g z : ℝ) : EReal)) (2 * ε * (M : ℝ)) x := by
  have hg' : LipschitzWith M (-g) := LipschitzWith.of_dist_le_mul fun a b ↦ by
    have h := hg.dist_le_mul a b
    rw [dist_eq_norm, dist_eq_norm, Pi.neg_apply, Pi.neg_apply,
      show -g a - -g b = -(g a - g b) by ring, norm_neg]; rwa [dist_eq_norm, dist_eq_norm] at h
  have hconv' : ConvexOn ℝ univ (fun z ↦ (-g) z + (ρ / 2) * ‖z‖ ^ 2) := by
    convert hconv using 1; ext z; simp [sub_eq_add_neg, add_comm]
  have hgrad' : HasGradientAt (ballSmoothedFun ε (-g)) (-G) x := by
    rw [show ballSmoothedFun ε (-g) = -ballSmoothedFun ε g from funext (ballSmoothedFun_neg ε g),
      hasGradientAt_iff_hasFDerivAt, map_neg]; exact hgrad.hasFDerivAt.neg
  have hres := add_smul_mem_epsSubdifferential_of_hasGradientAt_ballSmoothedFun hg' hε hconv' hgrad'
  rwa [show (fun z : E ↦ (((-g) z + (ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z ↦ (((ρ / 2) * ‖z‖ ^ 2 - g z : ℝ) : EReal) by ext z; simp [sub_eq_add_neg, add_comm],
    show -G + ρ • x = ρ • x - G by abel] at hres

/-- **Transport from ball-smoothing gradient to an exact proximal subgradient (weakly convex
case).** Specializes Robinson–Atenas transport at `r = 1`, `ν = 2 * ε * M`. -/
theorem approx_subgradient_transport_ballSmoothedFun_weaklyConvex {g : E → ℝ} {M : ℝ≥0}
    (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hconv : ConvexOn ℝ univ (fun z ↦ g z + (ρ / 2) * ‖z‖ ^ 2)) {x G : E}
    (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    ∃ y w : E,
      (∀ z : E, g y + ⟪w, z - y⟫ - (ρ / 2) * ‖z - y‖ ^ 2 ≤ g z) ∧
      ‖y - x‖ ≤ Real.sqrt (2 * ε * (M : ℝ)) ∧
      ‖w‖ ≤ ‖G‖ + (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ)) ∧
      ‖w‖ ^ 2 ≤ 2 * ‖G‖ ^ 2 + 4 * (ρ + 1) ^ 2 * ε * (M : ℝ) := by
  obtain ⟨y, w, -, hquad, hy, hw⟩ := approx_subgradient_transport_weaklyConvex hρ one_pos
    hg.continuous.lowerSemicontinuous hconv
    (add_smul_mem_epsSubdifferential_of_hasGradientAt_ballSmoothedFun hg hε hconv hgrad)
  rw [one_mul] at hy; rw [mul_one, inv_one] at hw
  refine ⟨y, w, hquad, hy, hw, ?_⟩
  have hsq : Real.sqrt (2 * ε * (M : ℝ)) ^ 2 = 2 * ε * (M : ℝ) := Real.sq_sqrt (by positivity)
  have h1 : ‖w‖ ^ 2 ≤ (‖G‖ + (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ))) ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg G, Real.sqrt_nonneg (2 * ε * (M : ℝ))]
  nlinarith [sq_nonneg (‖G‖ - (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ)))]

/-- **Transport from ball-smoothing gradient to an exact proximal supergradient (weakly concave
case).** Specializes Robinson–Atenas transport at `r = 1`, `ν = 2 * ε * M`. -/
theorem approx_subgradient_transport_ballSmoothedFun_weaklyConcave {g : E → ℝ} {M : ℝ≥0}
    (hg : LipschitzWith M g) {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hconv : ConvexOn ℝ univ (fun z ↦ (ρ / 2) * ‖z‖ ^ 2 - g z)) {x G : E}
    (hgrad : HasGradientAt (ballSmoothedFun ε g) G x) :
    ∃ y w : E,
      (∀ z : E, g z ≤ g y + ⟪w, z - y⟫ + (ρ / 2) * ‖z - y‖ ^ 2) ∧
      ‖y - x‖ ≤ Real.sqrt (2 * ε * (M : ℝ)) ∧
      ‖w‖ ≤ ‖G‖ + (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ)) ∧
      ‖w‖ ^ 2 ≤ 2 * ‖G‖ ^ 2 + 4 * (ρ + 1) ^ 2 * ε * (M : ℝ) := by
  obtain ⟨y, w, -, hquad, hy, hw⟩ := approx_subgradient_transport_weaklyConcave hρ one_pos
    hg.continuous.upperSemicontinuous hconv
    (smul_sub_mem_epsSubdifferential_of_hasGradientAt_ballSmoothedFun hg hε hconv hgrad)
  rw [one_mul] at hy; rw [mul_one, inv_one] at hw
  refine ⟨y, w, hquad, hy, hw, ?_⟩
  have hsq : Real.sqrt (2 * ε * (M : ℝ)) ^ 2 = 2 * ε * (M : ℝ) := Real.sq_sqrt (by positivity)
  have h1 : ‖w‖ ^ 2 ≤ (‖G‖ + (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ))) ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg G, Real.sqrt_nonneg (2 * ε * (M : ℝ))]
  nlinarith [sq_nonneg (‖G‖ - (ρ + 1) * Real.sqrt (2 * ε * (M : ℝ)))]

end BasicSmoothing

/-! ### 3. Unconditional Differentiability, Unbiasedness, and Gradient Lipschitz Constant -/

section GradientAndUnbiasedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_sphere_shift (ε : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ x + ε • (u : E)) :=
  continuous_const.add (continuous_const.smul continuous_subtypeVal)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_twoPointEstimator {g : E → ℝ} (hg : Continuous g) (ε : ℝ) (x : E) :
    Continuous (fun u : sphere (0 : E) 1 ↦ twoPointEstimator g ε x (u : E)) := by
  simp only [twoPointEstimator_def]
  exact continuous_const.smul (((hg.comp (continuous_sphere_shift ε x)).sub
    (hg.comp (continuous_const.sub (continuous_const.smul continuous_subtypeVal)))).smul
      continuous_subtypeVal)

private lemma integrable_sphere_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : E) 1 → F} (hf : Continuous f) : Integrable f (uniformSphereMeasure E) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun u ↦ hC u trivial)

/-- For continuous `g`, `u ↦ twoPointEstimator g ε x u` is integrable on the unit sphere. -/
theorem integrable_twoPointEstimator {g : E → ℝ} (hg : Continuous g) (ε : ℝ) (x : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ twoPointEstimator g ε x (u : E))
      (uniformSphereMeasure E) :=
  integrable_sphere_of_continuous (continuous_twoPointEstimator hg ε x)

/-- For continuous `g`, `u ↦ ‖twoPointEstimator g ε x u‖ ^ 2` is integrable on the unit sphere. -/
theorem integrable_norm_twoPointEstimator_sq {g : E → ℝ} (hg : Continuous g) (ε : ℝ) (x : E) :
    Integrable (fun u : sphere (0 : E) 1 ↦ ‖twoPointEstimator g ε x (u : E)‖ ^ 2)
      (uniformSphereMeasure E) :=
  integrable_sphere_of_continuous (((continuous_twoPointEstimator hg ε x).norm).pow 2)

/-- **Sharp `√m * M / ε` Lipschitz constant of the expected two-point gradient.** On any
finite-dimensional real inner product space `E` of dimension `m ≥ 1`, for `M`-Lipschitz `g` and
`0 < ε`, `x ↦ 𝔼_{u ~ Unif(S(0, 1))} [twoPointEstimator g ε x u]` is `(√m * M / ε)`-Lipschitz. -/
theorem lipschitzWith_integral_twoPointEstimator (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨Real.sqrt (finrank ℝ E) * (M : ℝ) / ε, by positivity⟩
      (fun x : E ↦ ∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E)
        ∂uniformSphereMeasure E) := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set m : ℝ := (finrank ℝ E : ℝ); have hm_pos : 0 < m := Nat.cast_pos.2 (by omega)
  set μS := uniformSphereMeasure E
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  set v : E := (∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂μS) -
    ∫ u : sphere (0 : E) 1, twoPointEstimator g ε y (u : E) ∂μS
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hv : ‖v‖ = 0
  · change ‖v‖ ≤ _; rw [hv]; exact mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have hint_sub := (integrable_twoPointEstimator hg.continuous ε x).sub
    (integrable_twoPointEstimator hg.continuous ε y)
  have hinner_eq : ‖v‖ ^ 2 = ∫ u : sphere (0 : E) 1,
      ⟪v, twoPointEstimator g ε x (u : E) - twoPointEstimator g ε y (u : E)⟫ ∂μS :=
    calc ‖v‖ ^ 2 = ⟪v, v⟫ := (real_inner_self_eq_norm_sq v).symm
      _ = ⟪v, ∫ u : sphere (0 : E) 1,
            (twoPointEstimator g ε x (u : E) - twoPointEstimator g ε y (u : E)) ∂μS⟫ :=
          congrArg (inner ℝ v) (integral_sub (integrable_twoPointEstimator hg.continuous ε x)
            (integrable_twoPointEstimator hg.continuous ε y)).symm
      _ = _ := (integral_inner (𝕜 := ℝ) hint_sub v).symm
  have hpt_le (u : sphere (0 : E) 1) :
      ⟪v, twoPointEstimator g ε x (u : E) - twoPointEstimator g ε y (u : E)⟫ ≤
        (m * (M : ℝ) / ε * ‖x - y‖) * |⟪v, (u : E)⟫| := by
    rw [show twoPointEstimator g ε x (u : E) - twoPointEstimator g ε y (u : E) =
        (m / (2 * ε) * ((g (x + ε • (u : E)) - g (y + ε • (u : E))) -
          (g (x - ε • (u : E)) - g (y - ε • (u : E))))) • (u : E) by
        simp only [twoPointEstimator_def, smul_smul, ← sub_smul]; congr 1; ring,
      real_inner_smul_right]
    have h1' : |g (x + ε • (u : E)) - g (y + ε • (u : E))| ≤ (M : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hg.dist_le_mul (x + ε • (u : E)) (y + ε • (u : E))
    have h2' : |g (x - ε • (u : E)) - g (y - ε • (u : E))| ≤ (M : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hg.dist_le_mul (x - ε • (u : E)) (y - ε • (u : E))
    calc _ ≤ |_| := le_abs_self _
      _ = (m / (2 * ε)) * |(g (x + ε • (u : E)) - g (y + ε • (u : E))) -
            (g (x - ε • (u : E)) - g (y - ε • (u : E)))| * |⟪v, (u : E)⟫| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < m / (2 * ε))]
      _ ≤ (m / (2 * ε)) * (2 * ((M : ℝ) * ‖x - y‖)) * |⟪v, (u : E)⟫| := by
          gcongr; exact (abs_sub _ _).trans (by linarith)
      _ = (m * (M : ℝ) / ε * ‖x - y‖) * |⟪v, (u : E)⟫| := by ring
  have hI_int : Integrable (fun u : sphere (0 : E) 1 ↦ |⟪v, (u : E)⟫|) μS :=
    integrable_sphere_of_continuous
      (continuous_abs.comp (continuous_const.inner continuous_subtypeVal))
  have hI_sq : Integrable (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫ ^ 2) μS :=
    integrable_sphere_of_continuous ((continuous_const.inner continuous_subtypeVal).pow 2)
  have hcs : ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫| ∂μS ≤ ‖v‖ / Real.sqrt m := by
    set c := ∫ u : sphere (0 : E) 1, |⟪v, (u : E)⟫| ∂μS
    have h0 : 0 ≤ ∫ u : sphere (0 : E) 1, (|⟪v, (u : E)⟫| - c) ^ 2 ∂μS :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h2c : Integrable (fun u : sphere (0 : E) 1 ↦ 2 * c * |⟪v, (u : E)⟫|) μS :=
      hI_int.const_mul (2 * c)
    have hdiff_i : Integrable (fun u : sphere (0 : E) 1 ↦
        ⟪v, (u : E)⟫ ^ 2 - 2 * c * |⟪v, (u : E)⟫|) μS := hI_sq.sub h2c
    rw [show (fun u : sphere (0 : E) 1 ↦ (|⟪v, (u : E)⟫| - c) ^ 2) = fun u : sphere (0 : E) 1 ↦
          (⟪v, (u : E)⟫ ^ 2 - 2 * c * |⟪v, (u : E)⟫|) + c ^ 2 by ext u; rw [sub_sq, sq_abs]; ring,
      integral_add hdiff_i (integrable_const _), integral_sub hI_sq h2c,
      integral_const_mul, integral_const, probReal_univ, one_smul] at h0
    have hmom : ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ^ 2 ∂μS = ‖v‖ ^ 2 / m := by
      simpa only [sq, real_inner_self_eq_norm_sq] using
        integral_inner_mul_inner_uniformSphereMeasure (E := E) v v
    rw [hmom] at h0
    have hc_sq : c ^ 2 ≤ (‖v‖ / Real.sqrt m) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hm_pos.le]; linarith
    exact (le_abs_self c).trans <| (Real.sqrt_sq_eq_abs c).symm.trans_le <|
      (Real.sqrt_le_sqrt hc_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hstep : ‖v‖ ^ 2 ≤ (m * (M : ℝ) / ε * ‖x - y‖) * (‖v‖ / Real.sqrt m) := by
    have hmono := integral_mono (hint_sub.const_inner v)
      (hI_int.const_mul (m * (M : ℝ) / ε * ‖x - y‖)) hpt_le
    rw [← hinner_eq, integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  have hsqrt_id : m / Real.sqrt m = Real.sqrt m := by
    rw [div_eq_iff (Real.sqrt_pos.2 hm_pos).ne', Real.mul_self_sqrt hm_pos.le]
  have hmul : ‖v‖ * ‖v‖ ≤ (Real.sqrt m * (M : ℝ) / ε * ‖x - y‖) * ‖v‖ := by
    have : (m * (M : ℝ) / ε * ‖x - y‖) * (‖v‖ / Real.sqrt m) =
        (Real.sqrt m * (M : ℝ) / ε * ‖x - y‖) * ‖v‖ := by
      calc _ = (m / Real.sqrt m * (M : ℝ) / ε * ‖x - y‖) * ‖v‖ := by ring
        _ = (Real.sqrt m * (M : ℝ) / ε * ‖x - y‖) * ‖v‖ := by rw [hsqrt_id]
    linarith [sq ‖v‖]
  exact le_of_mul_le_mul_right hmul hv_pos

omit [MeasurableSpace E] [BorelSpace E] in
private lemma trace_smulRight_eq (L : E →L[ℝ] ℝ) (v : E) :
    LinearMap.trace ℝ E ((L.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) = L v := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner ((L.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) b]
  simp_rw [show ∀ i : Fin (finrank ℝ E),
      ⟪b i, ((L.smulRight v : E →L[ℝ] E) : E →ₗ[ℝ] E) (b i)⟫ = L (⟪b i, v⟫ • b i) from
    fun i ↦ by simp [real_inner_smul_right, mul_comm], ← map_sum, b.sum_repr' v]

private lemma setIntegral_sphere_hausdorff_eq_uniformSphere (h1 : 1 ≤ finrank ℝ E)
    (f : E → ℝ) (hf : Continuous f) :
    ∫ u in sphere (0 : E) 1, f u ∂μHE[finrank ℝ E - 1] =
      ((finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1)) *
        ∫ u : sphere (0 : E) 1, f (u : E) ∂uniformSphereMeasure E := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  rw [euclideanHausdorffMeasure_restrict_sphere,
    integral_map measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable,
    uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul]
  have hmass : ((volume : Measure E).toSphere univ).toReal =
      (finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) := by
    rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def]
  have hpos : 0 < ((volume : Measure E).toSphere univ).toReal := by
    rw [hmass]
    exact mul_pos (Nat.cast_pos.2 (by omega))
      (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne)
  rw [ENNReal.toReal_inv, ← mul_assoc, ← hmass, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma hasGradientAt_ballSmoothedFun_of_contDiff (h1 : 1 ≤ finrank ℝ E)
    {h : E → ℝ} (hh : ContDiff ℝ 1 h) {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasGradientAt (ballSmoothedFun ε h)
      (∫ u : sphere (0 : E) 1, twoPointEstimator h ε x (u : E) ∂uniformSphereMeasure E) x := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have := isProbBall (E := E)
  set μB := uniformBallMeasure (0 : E) 1; set μS := uniformSphereMeasure E
  set volB : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x (ε + 1)).exists_bound_of_continuousOn
    (hh.continuous_fderiv one_ne_zero).continuousOn
  have hF_deriv : HasFDerivAt (ballSmoothedFun ε h) (∫ u, fderiv ℝ h (x + ε • u) ∂μB) x := by
    rw [show ballSmoothedFun ε h = fun z ↦ ∫ u, h (z + ε • u) ∂μB from
      funext (ballSmoothedFun_def ε h)]
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μB)
      (F := fun z u ↦ h (z + ε • u)) (F' := fun z u ↦ fderiv ℝ h (z + ε • u)) (x₀ := x)
      (s := ball x 1) (bound := fun _ ↦ max B 0)
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      (Eventually.of_forall fun z ↦ (hh.continuous.comp
        (continuous_ball_shift ε z)).aestronglyMeasurable)
      (integrable_ball_shift hh.continuous ε x)
      ((hh.continuous_fderiv one_ne_zero).comp (continuous_ball_shift ε x)).aestronglyMeasurable
      (by
        filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu z hz
        have hmem : z + ε • u ∈ closedBall x (ε + 1) := by
          rw [mem_closedBall, dist_eq_norm, show z + ε • u - x = (z - x) + ε • u by abel]
          have hz1 : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using hz
          have hu1 : ‖u‖ ≤ 1 := by simpa using hu
          calc ‖(z - x) + ε • u‖ ≤ ‖z - x‖ + ε * ‖u‖ := by
                simpa [norm_smul, Real.norm_of_nonneg hε.le] using norm_add_le (z - x) (ε • u)
            _ ≤ ε + 1 := by linarith [mul_le_mul_of_nonneg_left hu1 hε.le]
        exact (hB (z + ε • u) hmem).trans (le_max_left B 0))
      (integrable_const _) (Eventually.of_forall fun u z _ ↦ by
        simpa [Function.comp_def] using (hh.differentiable one_ne_zero (z + ε • u)).hasFDerivAt.comp
          z ((hasFDerivAt_id z).add_const (ε • u)))
  have hdir (v : E) : (∫ u, fderiv ℝ h (x + ε • u) ∂μB) v =
      ⟪∫ u : sphere (0 : E) 1, twoPointEstimator h ε x (u : E) ∂μS, v⟫ := by
    rw [ContinuousLinearMap.integral_apply (integrable_ball_shift (hh.continuous_fderiv
      one_ne_zero) ε x) v, uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
    let θ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
    let φ : E → E := fun u ↦ (θ u * h (x + ε • u)) • v
    have hper : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (ball (0 : E) 1) :=
      HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
        rw [perimeter_ball one_pos]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
          ENNReal.ofReal_ne_top) measure_ball_lt_top.ne
    have hφ_diff : ContDiff ℝ 1 φ := ((θ.contDiff (n := 1)).mul
      (hh.comp (contDiff_const.add (contDiff_const.smul contDiff_id)))).smul contDiff_const
    have hGG := hper.integral_trace_fderiv_eq_integral_inner_outerNormal hφ_diff
      (θ.hasCompactSupport.mul_right).smul_right (subset_univ _)
    rw [reducedBoundary_ball (c := (0 : E)) one_pos] at hGG
    have hlhs : ∫ u in ball (0 : E) 1, LinearMap.trace ℝ E (fderiv ℝ φ u : E →ₗ[ℝ] E) =
        ε * ∫ u in ball (0 : E) 1, fderiv ℝ h (x + ε • u) v := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
      have hloc : φ =ᶠ[𝓝 u] fun w ↦ h (x + ε • w) • v := by
        filter_upwards [isOpen_ball.mem_nhds hu] with w hw
        simp [φ, θ.one_of_mem_closedBall (ball_subset_closedBall hw)]
      have hcomp : HasFDerivAt (fun w : E ↦ h (x + ε • w)) (ε • fderiv ℝ h (x + ε • u)) u := by
        simpa [Function.comp_def] using (hh.differentiable one_ne_zero (x + ε • u)).hasFDerivAt.comp
          u (((hasFDerivAt_id u).const_smul ε).const_add x)
      rw [hloc.fderiv_eq, (hcomp.smul_const v).fderiv, trace_smulRight_eq]; simp
    have hrhs_congr : EqOn (fun u : E ↦ ⟪φ u, outerNormal volume (⊤ : Opens E) (ball (0 : E) 1) u⟫)
        (fun u : E ↦ h (x + ε • u) * ⟪v, u⟫) (sphere (0 : E) 1) := fun u hu ↦ by
      dsimp only; rw [outerNormal_ball (c := (0 : E)) one_pos hu]
      simp [φ, θ.one_of_mem_closedBall (sphere_subset_closedBall hu), real_inner_smul_left]
    have hrhs : ∫ u in sphere (0 : E) 1,
        ⟪φ u, outerNormal volume (⊤ : Opens E) (ball (0 : E) 1) u⟫ ∂μHE[finrank ℝ E - 1] =
        ((finrank ℝ E : ℝ) * volB) *
          ∫ u : sphere (0 : E) 1, h (x + ε • (u : E)) * ⟪v, (u : E)⟫ ∂μS :=
      (setIntegral_congr_fun isClosed_sphere.measurableSet hrhs_congr).trans <|
        setIntegral_sphere_hausdorff_eq_uniformSphere h1 (fun u : E ↦ h (x + ε • u) * ⟪v, u⟫)
          ((hh.continuous.comp (continuous_ball_shift ε x)).mul
            (continuous_const.inner continuous_id))
    have hball_eq := hlhs.symm.trans (hGG.trans hrhs)
    have hvol_pos : 0 < volB :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
    have hstep1 : volB⁻¹ * ∫ u in ball (0 : E) 1, fderiv ℝ h (x + ε • u) v =
        ((finrank ℝ E : ℝ) / ε) *
          ∫ u : sphere (0 : E) 1, h (x + ε • (u : E)) * ⟪v, (u : E)⟫ ∂μS := by
      field_simp [hvol_pos.ne', hε.ne'] at hball_eq ⊢; linarith
    have hsp_cont (s : ℝ) : Continuous (fun u : sphere (0 : E) 1 ↦
        h (x + s • (u : E)) * ⟪v, (u : E)⟫) :=
      (hh.continuous.comp (continuous_sphere_shift s x)).mul
        (continuous_const.inner continuous_subtypeVal)
    have hsymm : ∫ u : sphere (0 : E) 1, h (x + ε • (u : E)) * ⟪v, (u : E)⟫ ∂μS =
        - ∫ u : sphere (0 : E) 1, h (x - ε • (u : E)) * ⟪v, (u : E)⟫ ∂μS := by
      let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
      let negS : sphere (0 : E) 1 → sphere (0 : E) 1 :=
        Subtype.map negE fun u hu ↦ by simpa using hu
      have hmap := integral_map (μ := μS) (φ := negS)
        (negE.continuous.measurable.subtype_map _).aemeasurable
        (f := fun u : sphere (0 : E) 1 ↦ h (x + ε • (u : E)) * ⟪v, (u : E)⟫)
        (hsp_cont ε).aestronglyMeasurable
      rw [negE.map_uniformSphereMeasure] at hmap; rw [hmap, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hcoe : ((negS u : sphere (0 : E) 1) : E) = -(u : E) := rfl
      dsimp only; rw [hcoe, smul_neg, ← sub_eq_add_neg, inner_neg_right, mul_neg]
    have havg : ∫ u : sphere (0 : E) 1, h (x + ε • (u : E)) * ⟪v, (u : E)⟫ ∂μS =
        (1 / 2 : ℝ) * ∫ u : sphere (0 : E) 1,
          (h (x + ε • (u : E)) - h (x - ε • (u : E))) * ⟪v, (u : E)⟫ ∂μS := by
      have hm : Integrable (fun u : sphere (0 : E) 1 ↦ h (x - ε • (u : E)) * ⟪v, (u : E)⟫) μS := by
        simpa [sub_eq_add_neg, neg_smul] using integrable_sphere_of_continuous (hsp_cont (-ε))
      rw [show (fun u : sphere (0 : E) 1 ↦ (h (x + ε • (u : E)) - h (x - ε • (u : E))) *
          ⟪v, (u : E)⟫) = fun u : sphere (0 : E) 1 ↦ h (x + ε • (u : E)) * ⟪v, (u : E)⟫ -
            h (x - ε • (u : E)) * ⟪v, (u : E)⟫ by ext u; ring,
        integral_sub (integrable_sphere_of_continuous (hsp_cont ε)) hm]; linarith
    rw [hstep1, havg, ← mul_assoc, ← integral_const_mul, real_inner_comm,
      ← integral_inner (integrable_twoPointEstimator hh.continuous ε x)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [twoPointEstimator_def, real_inner_smul_right]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hF_deriv.congr_fderiv <| ContinuousLinearMap.ext fun v ↦ by
    simpa [InnerProductSpace.toDual_apply_apply] using hdir v

/-- **Unconditional all-dimension differentiability and unbiasedness of ball smoothing**. On any
finite-dimensional real inner product space `E` with `1 ≤ finrank ℝ E`, for every `M`-Lipschitz
`g : E → ℝ` and `0 < ε`, `ballSmoothedFun ε g` is Fréchet differentiable at every `x : E` with
gradient `𝔼_{u ~ Unif(S(0, 1))} [twoPointEstimator g ε x u]`. -/
theorem hasGradientAt_ballSmoothedFun (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasGradientAt (ballSmoothedFun ε g)
      (∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂uniformSphereMeasure E) x := by
  classical
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have := isProbBall (E := E)
  set μS := uniformSphereMeasure E; set m : ℝ := (finrank ℝ E : ℝ)
  set G : (E → ℝ) → E → E := fun f z ↦ ∫ u : sphere (0 : E) 1, twoPointEstimator f ε z (u : E) ∂μS
  set L : ℝ := Real.sqrt m * (M : ℝ) / ε; have hL_nonneg : 0 ≤ L := by positivity
  choose hn hn_smooth hn_lip hn_dist using fun n : ℕ ↦
    hg.exists_contDiff_lipschitzWith_dist_lt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have hline_cont {f : E → ℝ} (hf : LipschitzWith M f) (v : E) :
      Continuous (fun t : ℝ ↦ ⟪G f (x + t • v), v⟫) :=
    ((lipschitzWith_integral_twoPointEstimator h1 hf hε).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hftc (v : E) : ballSmoothedFun ε g (x + v) - ballSmoothedFun ε g x =
      ∫ t in (0 : ℝ)..1, ⟪G g (x + t • v), v⟫ := by
    have hftc_n (n : ℕ) : ballSmoothedFun ε (hn n) (x + v) - ballSmoothedFun ε (hn n) x =
        ∫ t in (0 : ℝ)..1, ⟪G (hn n) (x + t • v), v⟫ := by
      have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
          HasDerivAt (fun s : ℝ ↦ ballSmoothedFun ε (hn n) (x + s • v))
            ⟪G (hn n) (x + t • v), v⟫ t := by
        have hgrad := hasGradientAt_ballSmoothedFun_of_contDiff h1
          ((hn_smooth n).of_le (by simp)) hε (x + t • v)
        have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add x
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          hgrad.hasFDerivAt.comp_hasDerivAt t hline
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hline_cont (hn_lip n) v).intervalIntegrable 0 1)).symm
    have hval_lim (z : E) :
        Tendsto (fun n : ℕ ↦ ballSmoothedFun ε (hn n) z) atTop (𝓝 (ballSmoothedFun ε g z)) := by
      rw [Metric.tendsto_nhds]; intro δ hδ
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hδ)]
        with n hnδ
      rw [dist_eq_norm, ballSmoothedFun_def, ballSmoothedFun_def,
        ← integral_sub (integrable_ball_shift (hn_smooth n).continuous ε z)
          (integrable_ball_shift hg.continuous ε z)]
      refine (norm_integral_le_of_norm_le (integrable_const (1 / ((n : ℝ) + 1)))
        (Eventually.of_forall fun u ↦ by
          simpa [dist_eq_norm] using (hn_dist n (z + ε • u)).le)).trans_lt (by simpa using hnδ)
    have hG_bound (n : ℕ) (z : E) : ‖G (hn n) z - G g z‖ ≤ m / ε * (1 / ((n : ℝ) + 1)) := by
      dsimp only [G]
      rw [← integral_sub (integrable_twoPointEstimator (hn_smooth n).continuous ε z)
        (integrable_twoPointEstimator hg.continuous ε z),
        ← show (∫ _ : sphere (0 : E) 1, (m / ε * (1 / ((n : ℝ) + 1))) ∂μS) =
          m / ε * (1 / ((n : ℝ) + 1)) by simp]
      refine norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun u ↦ ?_)
      rw [show twoPointEstimator (hn n) ε z (u : E) - twoPointEstimator g ε z (u : E) =
          (m / (2 * ε) * ((hn n (z + ε • (u : E)) - g (z + ε • (u : E))) -
            (hn n (z - ε • (u : E)) - g (z - ε • (u : E))))) • (u : E) by
          simp only [twoPointEstimator_def, smul_smul, ← sub_smul]; congr 1; ring,
        norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ m / (2 * ε))]
      have h1' : |hn n (z + ε • (u : E)) - g (z + ε • (u : E))| ≤ 1 / ((n : ℝ) + 1) := by
        simpa [dist_eq_norm] using (hn_dist n (z + ε • (u : E))).le
      have h2' : |hn n (z - ε • (u : E)) - g (z - ε • (u : E))| ≤ 1 / ((n : ℝ) + 1) := by
        simpa [dist_eq_norm] using (hn_dist n (z - ε • (u : E))).le
      calc _ ≤ m / (2 * ε) * (2 * (1 / ((n : ℝ) + 1))) := by
            gcongr; exact (abs_sub _ _).trans (by linarith)
        _ = m / ε * (1 / ((n : ℝ) + 1)) := by ring
    have hint_lim : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, ⟪G (hn n) (x + t • v), v⟫) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, ⟪G g (x + t • v), v⟫)) := by
      rw [Metric.tendsto_nhds]; intro δ hδ
      have htend0 : Tendsto (fun n : ℕ ↦ (m / ε * (1 / ((n : ℝ) + 1))) * ‖v‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).mul_const ‖v‖
      filter_upwards [htend0.eventually (Iio_mem_nhds hδ)] with n hnδ
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        ((hline_cont (hn_lip n) v).intervalIntegrable 0 1)
        ((hline_cont hg v).intervalIntegrable 0 1)]
      have hle : ‖∫ t in (0 : ℝ)..1, (⟪G (hn n) (x + t • v), v⟫ - ⟪G g (x + t • v), v⟫)‖ ≤
          (m / ε * (1 / ((n : ℝ) + 1))) * ‖v‖ * |1 - (0 : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
          rw [← inner_sub_left, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hG_bound n (x + t • v)) (norm_nonneg v))
      exact (by simpa using hle : _ ≤ _).trans_lt hnδ
    exact tendsto_nhds_unique ((hval_lim (x + v)).sub (hval_lim x))
      (hint_lim.congr fun n ↦ (hftc_n n).symm)
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [ball_mem_nhds (0 : E) (by positivity : 0 < c / (L + 1))] with v hv
  have hv_lt : ‖v‖ < c / (L + 1) := by simpa [dist_zero_right] using hv
  have hLipG := lipschitzWith_integral_twoPointEstimator h1 hg hε
  have hrem : ‖ballSmoothedFun ε g (x + v) - ballSmoothedFun ε g x - ⟪G g x, v⟫‖ ≤ L * ‖v‖ ^ 2 := by
    rw [hftc v, show ⟪G g x, v⟫ = ∫ _ in (0 : ℝ)..1, ⟪G g x, v⟫ by simp,
      ← intervalIntegral.integral_sub ((hline_cont hg v).intervalIntegrable 0 1)
        intervalIntegrable_const]
    have hbound : ‖∫ t in (0 : ℝ)..1, (⟪G g (x + t • v), v⟫ - ⟪G g x, v⟫)‖ ≤
        (L * ‖v‖ ^ 2) * |1 - (0 : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht; rw [← inner_sub_left, Real.norm_eq_abs]
        have hstep : ‖G g (x + t • v) - G g x‖ ≤ L * (t * ‖v‖) := by
          have h0 := hLipG.dist_le_mul (x + t • v) x
          rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.1.le] at h0
        calc |⟪G g (x + t • v) - G g x, v⟫| ≤ ‖G g (x + t • v) - G g x‖ * ‖v‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (L * (1 * ‖v‖)) * ‖v‖ := by
              have ht1 : t ≤ 1 := ht.2
              exact mul_le_mul_of_nonneg_right (hstep.trans (by gcongr)) (norm_nonneg v)
          _ = L * ‖v‖ ^ 2 := by ring
    simpa using hbound
  have hL_lt : L * ‖v‖ ≤ c := by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < L + 1)).1 hv_lt, norm_nonneg v]
  calc _ ≤ L * ‖v‖ ^ 2 := hrem
    _ = (L * ‖v‖) * ‖v‖ := by ring
    _ ≤ c * ‖v‖ := by gcongr

/-- Explicit formula for `gradient (ballSmoothedFun ε g) x` as the uniform spherical expectation
of `twoPointEstimator g ε x`. -/
theorem gradient_ballSmoothedFun (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    gradient (ballSmoothedFun ε g) x =
      ∫ u : sphere (0 : E) 1, twoPointEstimator g ε x (u : E) ∂uniformSphereMeasure E :=
  (hasGradientAt_ballSmoothedFun h1 hg hε x).gradient

end GradientAndUnbiasedness

/-! ### 4. Second-Moment Bound for the Two-Point Gradient Estimator -/

section SecondMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_mul_normalize_sub_le (z₁ z₂ : E) (hz₁ : z₁ ≠ 0) :
    ‖z₂‖ * ‖NormedSpace.normalize z₁ - NormedSpace.normalize z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
  have h1 : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.2 hz₁
  have hid : ‖z₂‖ • (NormedSpace.normalize z₁ - NormedSpace.normalize z₂) =
      ((‖z₂‖ - ‖z₁‖) / ‖z₁‖) • z₁ + (z₁ - z₂) := by
    rw [smul_sub, NormedSpace.norm_smul_normalize,
      show ‖z₂‖ • NormedSpace.normalize z₁ = ((‖z₂‖ - ‖z₁‖) / ‖z₁‖) • z₁ + z₁ by
        rw [show ‖z₂‖ • NormedSpace.normalize z₁ = (‖z₂‖ / ‖z₁‖) • z₁ by
          simp [NormedSpace.normalize, smul_smul, div_eq_mul_inv],
          show ‖z₂‖ / ‖z₁‖ = (‖z₂‖ - ‖z₁‖) / ‖z₁‖ + 1 by field_simp [h1]; ring,
          add_smul, one_smul]]
    abel
  calc _ = ‖‖z₂‖ • (NormedSpace.normalize z₁ - NormedSpace.normalize z₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z₂)]
    _ ≤ ‖((‖z₂‖ - ‖z₁‖) / ‖z₁‖) • z₁‖ + ‖z₁ - z₂‖ := by rw [hid]; exact norm_add_le _ _
    _ = |‖z₂‖ - ‖z₁‖| + ‖z₁ - z₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (norm_pos_iff.2 hz₁),
          div_mul_cancel₀ _ h1]
    _ ≤ ‖z₂ - z₁‖ + ‖z₁ - z₂‖ := by gcongr; exact abs_norm_sub_norm_le z₂ z₁
    _ = 2 * ‖z₁ - z₂‖ := by rw [norm_sub_rev z₂ z₁]; ring

/-- **Unconditional all-dimension second-moment bound for the two-point estimator** (sharp
constant `9`). On any finite-dimensional real inner product space `E` of dimension `m ≥ 1`, for
every `M`-Lipschitz `g : E → ℝ`, `0 < ε`, and `x : E`,
`𝔼_{u ~ Unif(S(0, 1))} ‖twoPointEstimator g ε x u‖ ^ 2 ≤ 9 * m * M ^ 2`. -/
theorem integral_norm_twoPointEstimator_sq_le (h1 : 1 ≤ finrank ℝ E)
    {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖twoPointEstimator g ε x (u : E)‖ ^ 2 ∂uniformSphereMeasure E ≤
      9 * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set m : ℝ := (finrank ℝ E : ℝ); have hm_pos : 0 < m := Nat.cast_pos.2 (by omega)
  set μS := uniformSphereMeasure E
  let F : E → ℝ := fun z ↦
    ‖z‖ * (g (x + ε • NormedSpace.normalize z) - g (x - ε • NormedSpace.normalize z))
  have hdiff_bound (z : E) :
      |g (x + ε • NormedSpace.normalize z) - g (x - ε • NormedSpace.normalize z)| ≤
        2 * ε * (M : ℝ) := by
    have hlip := hg.dist_le_mul (x + ε • NormedSpace.normalize z) (x - ε • NormedSpace.normalize z)
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
      show (x + ε • NormedSpace.normalize z) - (x - ε • NormedSpace.normalize z) =
        (2 * ε) • NormedSpace.normalize z by module,
      norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ε)] at hlip
    have hnorm_le : ‖NormedSpace.normalize z‖ ≤ 1 := by
      by_cases hz : z = 0
      · simp [hz]
      · rw [NormedSpace.norm_normalize hz]
    exact hlip.trans <| by calc _ ≤ (M : ℝ) * (2 * ε * 1) := by gcongr
      _ = 2 * ε * (M : ℝ) := by ring
  have hF_bound (z : E) : |F z| ≤ (2 * ε * (M : ℝ)) * ‖z‖ := by
    dsimp only [F]; rw [abs_mul, abs_of_nonneg (norm_nonneg z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hdiff_bound z) (norm_nonneg z)
  let KF : ℝ≥0 := ⟨6 * ε * (M : ℝ), by positivity⟩
  have hF_lip : LipschitzWith KF F := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    change |F z₁ - F z₂| ≤ (6 * ε * (M : ℝ)) * ‖z₁ - z₂‖
    have hεM : 0 ≤ ε * (M : ℝ) := by positivity
    by_cases hz₁ : z₁ = 0
    · subst hz₁; rw [show F 0 = 0 by simp [F], zero_sub, abs_neg, zero_sub, norm_neg]
      exact (hF_bound z₂).trans (by nlinarith [norm_nonneg z₂])
    set u₁ := NormedSpace.normalize z₁; set u₂ := NormedSpace.normalize z₂
    have h2_pm (s : ℝ) (hs : |s| = ε) :
        |g (x + s • u₁) - g (x + s • u₂)| ≤ (M : ℝ) * (ε * ‖u₁ - u₂‖) := by
      have hlip := hg.dist_le_mul (x + s • u₁) (x + s • u₂)
      rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs,
        show (x + s • u₁) - (x + s • u₂) = s • (u₁ - u₂) by module,
        norm_smul, Real.norm_eq_abs, hs] at hlip
    have h2_plus := h2_pm ε (abs_of_pos hε)
    have h2_minus : |g (x - ε • u₁) - g (x - ε • u₂)| ≤ (M : ℝ) * (ε * ‖u₁ - u₂‖) := by
      simpa [sub_eq_add_neg, neg_smul] using h2_pm (-ε) (by rw [abs_neg, abs_of_pos hε])
    have h2_term : |(g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))| ≤
        2 * ε * (M : ℝ) * ‖u₁ - u₂‖ := (abs_sub _ _).trans (by linarith)
    have hnu := norm_mul_normalize_sub_le z₁ z₂ hz₁
    rw [show F z₁ - F z₂ = (‖z₁‖ - ‖z₂‖) * (g (x + ε • u₁) - g (x - ε • u₁)) +
        ‖z₂‖ * ((g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))) by
      dsimp only [F, u₁, u₂]; ring]
    calc _ ≤ |‖z₁‖ - ‖z₂‖| * |g (x + ε • u₁) - g (x - ε • u₁)| +
            ‖z₂‖ * |(g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))| := by
          simpa [abs_mul, abs_of_nonneg (norm_nonneg z₂)] using abs_add_le
            ((‖z₁‖ - ‖z₂‖) * (g (x + ε • u₁) - g (x - ε • u₁)))
            (‖z₂‖ * ((g (x + ε • u₁) - g (x + ε • u₂)) - (g (x - ε • u₁) - g (x - ε • u₂))))
      _ ≤ ‖z₁ - z₂‖ * (2 * ε * (M : ℝ)) + ‖z₂‖ * (2 * ε * (M : ℝ) * ‖u₁ - u₂‖) := by
          gcongr
          · exact abs_norm_sub_norm_le z₁ z₂
          · exact hdiff_bound z₁
      _ = 2 * ε * (M : ℝ) * ‖z₁ - z₂‖ + 2 * ε * (M : ℝ) * (‖z₂‖ * ‖u₁ - u₂‖) := by ring
      _ ≤ 2 * ε * (M : ℝ) * ‖z₁ - z₂‖ + 2 * ε * (M : ℝ) * (2 * ‖z₁ - z₂‖) := by gcongr
      _ = (6 * ε * (M : ℝ)) * ‖z₁ - z₂‖ := by ring
  have hF_odd : Function.Odd F := fun z ↦ by
    dsimp only [F]
    rw [norm_neg, NormedSpace.normalize_neg, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]; ring
  have hF_Lp : MemLp F 2 (stdGaussian E) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian E)).norm.const_mul (2 * ε * (M : ℝ))).mono'
      hF_lip.continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg
          (by positivity : 0 ≤ 2 * ε * (M : ℝ) * ‖z‖)] using hF_bound z)
  have hpoinc : ∫ z, F z ^ 2 ∂stdGaussian E ≤ 36 * ε ^ 2 * (M : ℝ) ^ 2 := by
    have hv := (poincareInequality_stdGaussian E).variance_le_of_lipschitzWith
      zero_le_one hF_lip hF_Lp
    have hmean : ∫ z, F z ∂stdGaussian E = 0 := by
      simpa [integral_id_stdGaussian] using
        IsGaussian.integral_comp_sub_eq_zero_of_odd (stdGaussian E) hF_odd
    rw [variance_eq_sub hF_Lp, hmean] at hv
    simp only [Pi.pow_apply, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at hv
    have hrhs : (KF : ℝ) ^ 2 = 36 * ε ^ 2 * (M : ℝ) ^ 2 := by
      change (6 * ε * (M : ℝ)) ^ 2 = _; ring
    linarith
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e : sphere (0 : E) 1 :=
    ⟨NormedSpace.normalize v₀, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hv₀)⟩
  have hpolar : ∫ z, F z ^ 2 ∂stdGaussian E =
      m * ∫ u : sphere (0 : E) 1, (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 2 ∂μS := by
    have := isProbabilityMeasure_chiMeasure hm_pos.le one_pos
    let ψ : sphere (0 : E) 1 → ℝ := fun u ↦ (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 2
    have hψ_cont : Continuous ψ := ((hg.continuous.comp (continuous_sphere_shift ε x)).sub
      (hg.continuous.comp (continuous_const.sub
        (continuous_const.smul continuous_subtypeVal)))).pow 2
    have hdecomp (z : E) : F z ^ 2 = ψ (sphereDirection e z) * ‖z‖ ^ 2 := by
      by_cases hz : z = 0
      · simp [F, hz]
      · simp [F, ψ, coe_sphereDirection_of_ne_zero e hz]; ring
    rw [integral_congr_ae (Eventually.of_forall hdecomp)]
    have hmap := (integral_map (μ := stdGaussian E)
      (φ := fun z : E ↦ (sphereDirection e z, ‖z‖))
      ((measurable_sphereDirection e).prodMk measurable_norm).aemeasurable
      (f := fun p : sphere (0 : E) 1 × ℝ ↦ ψ p.1 * p.2 ^ 2)
      (by
        rw [stdGaussian_map_sphereDirection_prod_norm e]
        exact ((hψ_cont.comp continuous_fst).mul (continuous_snd.pow 2)).aestronglyMeasurable)).symm
    rw [hmap, stdGaussian_map_sphereDirection_prod_norm e, integral_prod_mul ψ (fun r : ℝ ↦ r ^ 2),
      integral_sq_chiMeasure hm_pos.le one_pos, one_pow, one_mul, mul_comm]
  simp_rw [show ∀ u : sphere (0 : E) 1, ‖twoPointEstimator g ε x (u : E)‖ ^ 2 =
      (m ^ 2 / (4 * ε ^ 2)) * (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 2 from fun u ↦ by
    simp only [twoPointEstimator_def, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring]
  rw [integral_const_mul]
  have hdiv : m * ∫ u : sphere (0 : E) 1, (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 2 ∂μS ≤
      36 * ε ^ 2 * (M : ℝ) ^ 2 := by rwa [← hpolar]
  calc _ = (m / (4 * ε ^ 2)) * (m * ∫ u : sphere (0 : E) 1,
          (g (x + ε • (u : E)) - g (x - ε • (u : E))) ^ 2 ∂μS) := by ring
    _ ≤ (m / (4 * ε ^ 2)) * (36 * ε ^ 2 * (M : ℝ) ^ 2) := by gcongr
    _ = 9 * m * (M : ℝ) ^ 2 := by field_simp [hε.ne']; ring

/-- Corollary weakening the sharp `9 * m * M ^ 2` second-moment bound to the classical
`16 * √(2 * π) * m * M ^ 2` spherical two-point estimator bound. -/
theorem integral_norm_twoPointEstimator_sq_le_sixteen_sqrt_two_pi
    (h1 : 1 ≤ finrank ℝ E) {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    ∫ u : sphere (0 : E) 1, ‖twoPointEstimator g ε x (u : E)‖ ^ 2 ∂uniformSphereMeasure E ≤
      16 * Real.sqrt (2 * Real.pi) * (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 := by
  have h9 : (9 : ℝ) ≤ 16 * Real.sqrt (2 * Real.pi) := by
    have hsq : (9 : ℝ) ^ 2 ≤ (16 * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_gt_three]
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  exact (integral_norm_twoPointEstimator_sq_le h1 hg hε x).trans <| by
    have hm : (0 : ℝ) ≤ (finrank ℝ E : ℝ) * (M : ℝ) ^ 2 := by positivity
    nlinarith

end SecondMoment

/-! ### 5. Sphere-Smoothing Non-Differentiability Counterexample and Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Explicit formula for unit-radius sphere smoothing of `|·|` on `ℝ`:
`sphereSmoothedFun 1 abs x = (|x + 1| + |x - 1|) / 2`. -/
theorem sphereSmoothedFun_one_abs_eq (x : ℝ) :
    sphereSmoothedFun 1 (fun t : ℝ ↦ |t|) x = (|x + 1| + |x - 1|) / 2 := by
  rw [sphereSmoothedFun_def]
  have hmap := integral_map (μ := uniformSphereMeasure ℝ) (f := fun u : ℝ ↦ |x + u|)
    measurable_subtypeVal.aemeasurable
    (continuous_abs.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  rw [map_coe_uniformSphereMeasure_real] at hmap
  have h1 : ∫ u : sphere (0 : ℝ) 1, |x + (1 : ℝ) • (u : ℝ)| ∂uniformSphereMeasure ℝ =
      ∫ u : ℝ, |x + u| ∂rademacherMeasure := by simpa only [one_smul] using hmap.symm
  rw [h1, integral_rademacherMeasure]; simp only [smul_eq_mul, ← sub_eq_add_neg]; ring

/-- **One-dimensional sphere smoothing fails to smooth `|·|`.** The unit-sphere average
`sphereSmoothedFun 1 (fun t : ℝ ↦ |t|)` is not differentiable at `x = 1`. -/
theorem not_differentiableAt_sphereSmoothedFun_one_abs_one :
    ¬ DifferentiableAt ℝ (sphereSmoothedFun 1 (fun t : ℝ ↦ |t|)) 1 := by
  intro hd
  rw [show sphereSmoothedFun 1 (fun t : ℝ ↦ |t|) = fun x : ℝ ↦ (|x + 1| + |x - 1|) / 2 from
    funext sphereSmoothedFun_one_abs_eq] at hd
  set f : ℝ → ℝ := fun x ↦ (|x + 1| + |x - 1|) / 2
  have hright : HasDerivWithinAt f 1 (Ioi (1 : ℝ)) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr (fun x hx ↦ by
      have hx1 : 1 < x := hx
      simp only [f, id_eq, abs_of_pos (by linarith : 0 < x + 1),
        abs_of_pos (by linarith : 0 < x - 1)]; ring) (by simp [f]; norm_num)
  have hleft : HasDerivWithinAt f 0 (Iio (1 : ℝ)) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq (by
      filter_upwards [inter_mem_nhdsWithin (Iio (1 : ℝ))
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
      have hx1 : x < 1 := hx.1; have hx0 : 0 < x := hx.2
      simp only [f, abs_of_pos (by linarith : 0 < x + 1), abs_of_neg (by linarith : x - 1 < 0)]
      ring) (by simp [f]; norm_num)
  have h1 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1)).symm.trans
    (hright.derivWithin (uniqueDiffWithinAt_Ioi 1))
  have h0 := (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1)).symm.trans
    (hleft.derivWithin (uniqueDiffWithinAt_Iio 1))
  linarith

/- Non-vacuity witness on every nontrivial finite-dimensional real inner product space `E`:
there exist a `1`-Lipschitz convex function `g : E → ℝ` and a unit vector `v₀ : E` such that
`ballSmoothedFun ε g = g` and `HasGradientAt (ballSmoothedFun ε g) v₀ 0`. -/
example {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {ε : ℝ} :
    ∃ (g : E → ℝ) (v₀ : E),
      LipschitzWith 1 g ∧ ConvexOn ℝ univ g ∧ ‖v₀‖ = 1 ∧
        ballSmoothedFun ε g = g ∧ HasGradientAt (ballSmoothedFun ε g) v₀ 0 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v₀ : E := NormedSpace.normalize u; have hv₀ : ‖v₀‖ = 1 := NormedSpace.norm_normalize hu
  let g : E → ℝ := fun z ↦ ⟪v₀, z⟫
  have hsm : ballSmoothedFun ε g = g := by ext x; simpa [g] using ballSmoothedFun_affine ε v₀ 0 x
  refine ⟨g, v₀, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g, dist_eq_norm, Real.norm_eq_abs, ← inner_sub_right, NNReal.coe_one, one_mul]
      simpa [hv₀] using abs_real_inner_le_norm v₀ (x - y),
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [g, inner_add_right, real_inner_smul_right]⟩,
    hv₀, hsm, ?_⟩
  rw [hsm, hasGradientAt_iff_hasFDerivAt]
  have hL := (InnerProductSpace.toDual ℝ E v₀).hasFDerivAt (x := (0 : E))
  rwa [show (⇑(InnerProductSpace.toDual ℝ E v₀) : E → ℝ) = g from
    funext fun _ ↦ InnerProductSpace.toDual_apply_apply] at hL

end CounterexampleAndWitness

end NonsmoothOptimization
