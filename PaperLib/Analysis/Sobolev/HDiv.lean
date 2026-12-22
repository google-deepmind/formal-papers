module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hilbert Divergence Spaces `H(div, Ω)` and `H_0(div, Ω)`

On an open subset `Ω` of a finite-dimensional real inner product space `E` with Borel σ-algebra and
additive Haar measure `mu`, this module constructs the Hilbert divergence space
`SobolevDiv.HDiv mu Ω` ($\boldsymbol{H}(\mathrm{div}, \Omega; \mu)$) and its
vanishing-normal-trace closed subspace `SobolevDiv.HDiv0 mu Ω`
($\boldsymbol{H}_0(\mathrm{div}, \Omega; \mu)$), following Girault–Raviart (*Finite Element
Methods for Navier–Stokes Equations*, Ch. I, §2) and Monk (*Finite Element Methods for Maxwell's
Equations*, §3.5).

## Main declarations

* `SobolevDiv.HDivJet`, `SobolevDiv.hDivTestPairingL`, `SobolevDiv.hDivSubmodule`,
  `SobolevDiv.HDiv`, `SobolevDiv.isClosed_hDivSubmodule`, `SobolevDiv.HDiv.inclL`,
  `SobolevDiv.HDiv.fieldL`, `SobolevDiv.HDiv.field`, `SobolevDiv.HDiv.divL`, `SobolevDiv.HDiv.div`,
  `SobolevDiv.HDiv.inner_eq`, `SobolevDiv.HDiv.norm_sq_eq`, `SobolevDiv.HDiv.norm_eq_sqrt`,
  `SobolevDiv.HDiv.green_w1p0`, `SobolevDiv.HDiv.setIntegral_green_w1p0`,
  `SobolevDiv.HDiv.ext_field`, `SobolevDiv.HDiv.mkOfTest`, `SobolevDiv.HDiv.const`,
  `SobolevDiv.hDivBoundaryPairingL`, `SobolevDiv.hDiv0Submodule`, `SobolevDiv.HDiv0`,
  `SobolevDiv.isClosed_hDiv0Submodule`, `SobolevDiv.HDiv0.inclL`, `SobolevDiv.HDiv0.fieldL`,
  `SobolevDiv.HDiv0.divL`, `SobolevDiv.HDiv0.green_w1p`, `SobolevDiv.HDiv0.setIntegral_green_w1p`,
  `SobolevDiv.HDiv0.integral_div_eq_zero`, `SobolevDiv.HDiv0.div_mem_l2ZeroMeanSubmodule`,
  `SobolevDiv.HDiv0.div_eq_zero_iff_forall_w1p`,
  `SobolevDiv.HDiv0.div_eq_zero_iff_forall_l2ZeroMean`,
  `SobolevDiv.HDiv0.forall_inner_div_w1p_eq_zero_iff_l2ZeroMean`,
  `SobolevDiv.denseRange_restrictL_ofTestFunctionₗ_top_of_affineIsometryEquiv`,
  `SobolevDiv.HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_isLipschitzDomainWith`,
  `SobolevDiv.HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_affineIsometryEquiv`,
  `SobolevDiv.HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_euclideanSplitEquiv`,
  `SobolevDiv.HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_convex`,
  `SobolevDiv.sobolevH1VecToHDivL`, `SobolevDiv.sobolevH10VecToHDiv0L`,
  `SobolevDiv.HDiv.const_not_mem_hDiv0Submodule`, `SobolevDiv.hDiv0Submodule_lt_top`,
  `SobolevDiv.exists_sobolevH10VecToHDiv0L_norm_div_pos`,
  `SobolevDiv.hDiv_witnesses_planarUnitSquare`, `SobolevDiv.hDiv_witnesses_planarUnitBall`

## References

* Xiaorong Wang, Xiaodi Zhang, *Decoupled, linear, unconditionally energy stable and
  charge-conservative finite element method for a inductionless magnetohydrodynamic phase-field
  model*, arXiv:2201.13167 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SobolevDiv

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Ambient Hilbert Jet and the Space `HDiv mu Ω` -/

section AmbientJet
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- The ambient Hilbert direct-sum jet space `L²(Ω, μ; E) ⊕₂ L²(Ω, μ; ℝ)`. -/
abbrev HDivJet (mu : Measure E) (Ω : Opens E) :=
  WithLp 2 (Lp E 2 (mu.restrict (Ω : Set E)) × Lp ℝ 2 (mu.restrict (Ω : Set E)))

private lemma l2_real_inner_eq_setIntegral {mu : Measure E} {Ω : Opens E}
    (f g : Lp ℝ 2 (mu.restrict (Ω : Set E))) : ⟪f, g⟫_ℝ = ∫ x in (Ω : Set E), f x * g x ∂mu := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma l2_vec_inner_eq_setIntegral [InnerProductSpace ℝ E] {mu : Measure E} {Ω : Opens E}
    (F G : Lp E 2 (mu.restrict (Ω : Set E))) :
    ⟪F, G⟫_ℝ = ∫ x in (Ω : Set E), ⟪F x, G x⟫_ℝ ∂mu := by rw [L2.inner_def]
end AmbientJet

section HDivSpace
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

omit [FiniteDimensional ℝ E] in
private lemma w1p_test_lineDeriv_eq_zero (u : W1p mu Ω 2) (φ : 𝓓(Ω, ℝ)) (v : E) :
    (∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x v * W1p.value u x ∂mu) +
      ∫ x in (Ω : Set E), φ x * ⟪v, W1p.gradient u x⟫_ℝ ∂mu = 0 := by
  have hld : MemLp (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) 2 (mu.restrict (Ω : Set E)) := by
    have hm := memLp_testFunction (mu := mu) 2 (TestFunction.lineDerivCLM ℝ v φ)
    rwa [show ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : E → ℝ) =
      fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v from
        funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top] at hm
  have h1 : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v * W1p.value u x)
      (mu.restrict (Ω : Set E)) := hld.integrable_mul (Lp.memLp (W1p.value u))
  have h2 : Integrable (fun x ↦ φ x * ⟪v, W1p.gradient u x⟫_ℝ) (mu.restrict (Ω : Set E)) :=
    (memLp_testFunction (mu := mu) 2 φ).integrable_mul ((Lp.memLp (W1p.gradient u)).const_inner v)
  rw [← integral_add h1 h2]
  simpa only [W1p.value_coe, W1p.gradient_coe, Sobolev1JetLp.candidateWeakFDeriv_apply] using
    (mem_w1pSubmodule_iff (u : Sobolev1JetLp mu Ω 2)).mp u.property φ v

/-- Continuous linear interior divergence test pairing `HDivJet mu Ω →L[ℝ] ℝ` sending `z = (F, g)`
to `⟪F, ∇φ⟫_{L²(Ω)} + ⟪g, φ⟫_{L²(Ω)}`. -/
def hDivTestPairingL (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) :
    HDivJet mu Ω →L[ℝ] ℝ :=
  ((innerSL ℝ (E := Lp E 2 (mu.restrict (Ω : Set E)))).flip
    (W1p.gradient (W1p.ofTestFunctionₗ mu Ω 2 φ))).comp
      (WithLp.fstL 2 ℝ (Lp E 2 (mu.restrict (Ω : Set E))) (Lp ℝ 2 (mu.restrict (Ω : Set E)))) +
  ((innerSL ℝ (E := Lp ℝ 2 (mu.restrict (Ω : Set E)))).flip
    (W1p.value (W1p.ofTestFunctionₗ mu Ω 2 φ))).comp
      (WithLp.sndL 2 ℝ (Lp E 2 (mu.restrict (Ω : Set E))) (Lp ℝ 2 (mu.restrict (Ω : Set E))))

@[simp, grind =] theorem hDivTestPairingL_apply (φ : 𝓓(Ω, ℝ)) (z : HDivJet mu Ω) :
    hDivTestPairingL mu Ω φ z =
      ⟪z.fst, W1p.gradient (W1p.ofTestFunctionₗ mu Ω 2 φ)⟫_ℝ +
        ⟪z.snd, W1p.value (W1p.ofTestFunctionₗ mu Ω 2 φ)⟫_ℝ := by rfl

/-- Submodule of `HDivJet mu Ω` cut out by `hDivTestPairingL mu Ω φ` over all `φ : 𝓓(Ω, ℝ)`. -/
def hDivSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) :
    Submodule ℝ (HDivJet mu Ω) :=
  ⨅ φ : 𝓓(Ω, ℝ), LinearMap.ker (hDivTestPairingL mu Ω φ).toLinearMap

/-- Definitional unfolding of `hDivSubmodule`. -/
theorem hDivSubmodule_def (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) :
    hDivSubmodule mu Ω =
      ⨅ φ : 𝓓(Ω, ℝ), LinearMap.ker (hDivTestPairingL mu Ω φ).toLinearMap := by rfl

@[simp, grind =] theorem mem_hDivSubmodule_iff {z : HDivJet mu Ω} :
    z ∈ hDivSubmodule mu Ω ↔ ∀ φ : 𝓓(Ω, ℝ),
      ⟪z.fst, W1p.gradient (W1p.ofTestFunctionₗ mu Ω 2 φ)⟫_ℝ +
        ⟪z.snd, W1p.value (W1p.ofTestFunctionₗ mu Ω 2 φ)⟫_ℝ = 0 := by simp [hDivSubmodule_def]

/-- `hDivSubmodule mu Ω` is a closed linear subspace of `HDivJet mu Ω`. -/
theorem isClosed_hDivSubmodule : IsClosed (hDivSubmodule mu Ω : Set (HDivJet mu Ω)) := by
  have h : (hDivSubmodule mu Ω : Set (HDivJet mu Ω)) =
      ⋂ φ : 𝓓(Ω, ℝ), (hDivTestPairingL mu Ω φ) ⁻¹' {0} := by ext z; simp
  rw [h]; exact isClosed_iInter fun φ ↦ isClosed_singleton.preimage (hDivTestPairingL mu Ω φ).cont

/-- The Hilbert divergence space `H(div, Ω; μ)` of `L²` vector fields with `L²` weak divergence. -/
abbrev HDiv (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) := ↥(hDivSubmodule mu Ω)

/-- `HDiv mu Ω` is complete under the graph norm inherited from `HDivJet mu Ω`. -/
instance : CompleteSpace (HDiv mu Ω) := isClosed_hDivSubmodule.completeSpace_coe

/-- The canonical isometric inclusion `HDiv mu Ω →L[ℝ] HDivJet mu Ω`. -/
def HDiv.inclL : HDiv mu Ω →L[ℝ] HDivJet mu Ω := (hDivSubmodule mu Ω).subtypeL

@[simp, grind =] theorem HDiv.inclL_apply (J : HDiv mu Ω) : HDiv.inclL J = (J : HDivJet mu Ω) := by
  rfl

/-- Continuous linear vector-field projection `HDiv mu Ω →L[ℝ] Lp E 2 (mu.restrict Ω)`. -/
def HDiv.fieldL : HDiv mu Ω →L[ℝ] Lp E 2 (mu.restrict (Ω : Set E)) :=
  (WithLp.fstL 2 ℝ (Lp E 2 (mu.restrict (Ω : Set E)))
    (Lp ℝ 2 (mu.restrict (Ω : Set E)))).comp (hDivSubmodule mu Ω).subtypeL

/-- The `L²(Ω; E)` vector-field component of `J ∈ HDiv mu Ω`. -/
abbrev HDiv.field (J : HDiv mu Ω) : Lp E 2 (mu.restrict (Ω : Set E)) := HDiv.fieldL J

/-- Continuous linear weak-divergence projection `HDiv mu Ω →L[ℝ] Lp ℝ 2 (mu.restrict Ω)`. -/
def HDiv.divL : HDiv mu Ω →L[ℝ] Lp ℝ 2 (mu.restrict (Ω : Set E)) :=
  (WithLp.sndL 2 ℝ (Lp E 2 (mu.restrict (Ω : Set E)))
    (Lp ℝ 2 (mu.restrict (Ω : Set E)))).comp (hDivSubmodule mu Ω).subtypeL

/-- The `L²(Ω; ℝ)` weak divergence of `J ∈ HDiv mu Ω`. -/
abbrev HDiv.div (J : HDiv mu Ω) : Lp ℝ 2 (mu.restrict (Ω : Set E)) := HDiv.divL J

@[simp, grind =] theorem HDiv.coe_fst (J : HDiv mu Ω) : (J : HDivJet mu Ω).fst = HDiv.field J := by
  rfl

@[simp, grind =] theorem HDiv.coe_snd (J : HDiv mu Ω) : (J : HDivJet mu Ω).snd = HDiv.div J := by
  rfl

/-- Hilbert inner product decomposition on `HDiv mu Ω`. -/
theorem HDiv.inner_eq (J K : HDiv mu Ω) :
    ⟪J, K⟫_ℝ = ⟪HDiv.field J, HDiv.field K⟫_ℝ + ⟪HDiv.div J, HDiv.div K⟫_ℝ := by
  change ⟪(J : HDivJet mu Ω), (K : HDivJet mu Ω)⟫_ℝ = _; rw [WithLp.prod_inner_apply]; rfl

/-- Squared graph norm `‖J‖² = ‖field J‖² + ‖div J‖²` on `HDiv mu Ω`. -/
theorem HDiv.norm_sq_eq (J : HDiv mu Ω) : ‖J‖ ^ 2 = ‖HDiv.field J‖ ^ 2 + ‖HDiv.div J‖ ^ 2 := by
  change ‖(J : HDivJet mu Ω)‖ ^ 2 = _; rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Graph norm `‖J‖ = √(‖field J‖² + ‖div J‖²)` on `HDiv mu Ω`. -/
theorem HDiv.norm_eq_sqrt (J : HDiv mu Ω) :
    ‖J‖ = Real.sqrt (‖HDiv.field J‖ ^ 2 + ‖HDiv.div J‖ ^ 2) := by
  rw [← HDiv.norm_sq_eq, Real.sqrt_sq (norm_nonneg J)]

/-- The `L²` norm of `HDiv.field J` is bounded by `‖J‖`. -/
theorem HDiv.norm_field_le (J : HDiv mu Ω) : ‖HDiv.field J‖ ≤ ‖J‖ :=
  le_of_sq_le_sq (by rw [HDiv.norm_sq_eq]; linarith [sq_nonneg ‖HDiv.div J‖]) (norm_nonneg J)

/-- The `L²` norm of `HDiv.div J` is bounded by `‖J‖`. -/
theorem HDiv.norm_div_le (J : HDiv mu Ω) : ‖HDiv.div J‖ ≤ ‖J‖ :=
  le_of_sq_le_sq (by rw [HDiv.norm_sq_eq]; linarith [sq_nonneg ‖HDiv.field J‖]) (norm_nonneg J)

/-- **Homogeneous Green formula on `W^{1,2}_0(Ω)`**: every `J ∈ HDiv mu Ω` and `u ∈ W1p0 mu Ω 2`
satisfy `⟪HDiv.field J, ∇u⟫_{L²} + ⟪HDiv.div J, u⟫_{L²} = 0`. -/
theorem HDiv.green_w1p0 (J : HDiv mu Ω) (u : W1p0 mu Ω 2) :
    ⟪HDiv.field J, W1p.gradient (u : W1p mu Ω 2)⟫_ℝ + ⟪HDiv.div J, W1p0.valueL u⟫_ℝ = 0 := by
  let Λ : W1p mu Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (HDiv.field J)).comp W1p.gradient + (innerSL ℝ (HDiv.div J)).comp W1p.value
  simpa [Λ] using w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage Λ.continuous)
    (fun φ ↦ by simpa [Λ] using (mem_hDivSubmodule_iff.mp J.property) φ) u.property

/-- Bochner set-integral form of `HDiv.green_w1p0`. -/
theorem HDiv.setIntegral_green_w1p0 (J : HDiv mu Ω) (u : W1p0 mu Ω 2) :
    ∫ x in (Ω : Set E), ⟪HDiv.field J x, W1p.gradient (u : W1p mu Ω 2) x⟫_ℝ ∂mu =
      -∫ x in (Ω : Set E), HDiv.div J x * W1p.value (u : W1p mu Ω 2) x ∂mu := by
  have h := HDiv.green_w1p0 J u
  rw [W1p0.valueL_apply, l2_vec_inner_eq_setIntegral, l2_real_inner_eq_setIntegral] at h; linarith

/-- **Uniqueness of the weak divergence**: elements of `HDiv mu Ω` with equal `L²` fields coincide.
-/
@[ext] theorem HDiv.ext_field {J₁ J₂ : HDiv mu Ω} (h : HDiv.field J₁ = HDiv.field J₂) :
    J₁ = J₂ := by
  suffices hdiv : HDiv.div J₁ = HDiv.div J₂ from
    Subtype.ext ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective (Prod.ext h hdiv))
  rw [← sub_eq_zero]
  let d : Lp ℝ 2 (mu.restrict (Ω : Set E)) := HDiv.div J₁ - HDiv.div J₂
  have horth : ∀ u : W1p0 mu Ω 2, (innerSL ℝ d) (W1p0.valueL u) = 0 := fun u ↦ by
    change ⟪HDiv.div J₁ - HDiv.div J₂, W1p0.valueL u⟫_ℝ = 0; rw [inner_sub_left]
    have h1 := HDiv.green_w1p0 J₁ u; have h2 := HDiv.green_w1p0 J₂ u; rw [h] at h1; linarith
  exact inner_self_eq_zero.mp <| congrFun
    ((W1p0.denseRange_valueL_two (mu := mu) (Omega := Ω)).equalizer
      (innerSL ℝ d).continuous continuous_const (funext horth)) d

/-- Construct an element of `HDiv mu Ω` from `F ∈ L²(Ω; E)` and `g ∈ L²(Ω; ℝ)` satisfying
distributional integration by parts against all `φ ∈ 𝓓(Ω, ℝ)`. -/
def HDiv.mkOfTest (F : Lp E 2 (mu.restrict (Ω : Set E))) (g : Lp ℝ 2 (mu.restrict (Ω : Set E)))
    (h : ∀ φ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set E), ⟪F x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂mu) +
        ∫ x in (Ω : Set E), g x * φ x ∂mu = 0) : HDiv mu Ω :=
  ⟨WithLp.toLp 2 (F, g), mem_hDivSubmodule_iff.mpr fun φ ↦ by
    rw [WithLp.toLp_fst, WithLp.toLp_snd, l2_vec_inner_eq_setIntegral,
      l2_real_inner_eq_setIntegral, W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ,
      integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := mu) 2 φ).mono
        fun x hx ↦ congrArg (⟪F x, ·⟫_ℝ) hx),
      integral_congr_ae ((testFunctionLp_apply_ae (mu := mu) 2 φ).mono
        fun x hx ↦ congrArg (g x * ·) hx)]
    exact h φ⟩

@[simp, grind =] theorem HDiv.field_mkOfTest (F : Lp E 2 (mu.restrict (Ω : Set E)))
    (g : Lp ℝ 2 (mu.restrict (Ω : Set E))) (h) : HDiv.field (HDiv.mkOfTest F g h) = F := by rfl

@[simp, grind =] theorem HDiv.div_mkOfTest (F : Lp E 2 (mu.restrict (Ω : Set E)))
    (g : Lp ℝ 2 (mu.restrict (Ω : Set E))) (h) : HDiv.div (HDiv.mkOfTest F g h) = g := by rfl

section ConstField
variable [IsFiniteMeasure (mu.restrict (Ω : Set E))]

/-- On a finite-measure open set `Ω`, the constant vector `v ∈ E` defines an element of `HDiv mu Ω`
with zero weak divergence. -/
def HDiv.const (v : E) : HDiv mu Ω :=
  ⟨WithLp.toLp 2 (Lp.const 2 (mu.restrict (Ω : Set E)) v, 0), mem_hDivSubmodule_iff.mpr fun φ ↦ by
    rw [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_left, add_zero, l2_vec_inner_eq_setIntegral,
      W1p.gradient_ofTestFunctionₗ]
    have h0 := w1p_test_lineDeriv_eq_zero (W1p.const 1 : W1p mu Ω 2) φ v
    have h1 : (∫ x in (Ω : Set E),
        ⟪Lp.const 2 (mu.restrict (Ω : Set E)) v x,
          gradientTestFunctionLp (mu := mu) 2 φ x⟫_ℝ ∂mu) =
        ∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x v *
          W1p.value (W1p.const 1 : W1p mu Ω 2) x ∂mu := by
      rw [W1p.value_const]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (mu.restrict (Ω : Set E)) v,
        gradientTestFunctionLp_apply_ae (mu := mu) 2 φ,
        Lp.coeFn_const 2 (mu.restrict (Ω : Set E)) (1 : ℝ)] with x hcv hg hc1
      have hdiff : DifferentiableAt ℝ (φ : E → ℝ) x := φ.contDiff.differentiable (by simp) x
      change ⟪Lp.const 2 (mu.restrict (Ω : Set E)) v x,
        gradientTestFunctionLp (mu := mu) 2 φ x⟫_ℝ = _
      simp only [hcv, hg, hc1, Function.const_apply, mul_one, hdiff.lineDeriv_eq_fderiv,
        ← inner_gradient_left, real_inner_comm]
    have h2 : (∫ x in (Ω : Set E),
        φ x * ⟪v, W1p.gradient (W1p.const 1 : W1p mu Ω 2) x⟫_ℝ ∂mu) = 0 := by
      rw [W1p.gradient_const]; refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero E 2 (mu.restrict (Ω : Set E))] with x hx
      change φ x * ⟪v, (0 : Lp E 2 (mu.restrict (Ω : Set E))) x⟫_ℝ = 0
      rw [hx, Pi.zero_apply, inner_zero_right, mul_zero]
    rw [h2, add_zero] at h0; exact h1.trans h0⟩

@[simp, grind =] theorem HDiv.field_const (v : E) :
    HDiv.field (HDiv.const (mu := mu) (Ω := Ω) v) =
      Lp.const 2 (mu.restrict (Ω : Set E)) v := by rfl

@[simp, grind =] theorem HDiv.div_const (v : E) :
    HDiv.div (HDiv.const (mu := mu) (Ω := Ω) v) = 0 := by rfl

/-- On a nonempty finite-measure open set `Ω`, any nonzero constant vector `v` has strictly
positive `L²` field norm. -/
theorem HDiv.norm_field_const_pos (hne : (Ω : Set E).Nonempty) {v : E} (hv : v ≠ 0) :
    0 < ‖HDiv.field (HDiv.const (mu := mu) (Ω := Ω) v)‖ := by
  rw [HDiv.field_const]
  have hsq : 0 < ‖Lp.const 2 (mu.restrict (Ω : Set E)) v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun x ↦ ‖Lp.const 2 (mu.restrict (Ω : Set E)) v x‖ ^ 2) =ᵐ[
        mu.restrict (Ω : Set E)] fun _ ↦ ‖v‖ ^ 2 :=
      (Lp.coeFn_const 2 (mu.restrict (Ω : Set E)) v).mono fun x hx ↦ by
        simp only [hx, Function.const_apply]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul]
    have hlt : mu (Ω : Set E) < ⊤ := by simpa using measure_lt_top (mu.restrict (Ω : Set E)) univ
    exact mul_pos (ENNReal.toReal_pos (Ω.isOpen.measure_pos mu hne).ne' hlt.ne)
      (sq_pos_of_pos (norm_pos_iff.mpr hv))
  nlinarith [norm_nonneg (Lp.const 2 (mu.restrict (Ω : Set E)) v)]
end ConstField
end HDivSpace

/-! ### 2. Vanishing-Normal-Trace Hilbert Subspace `HDiv0 mu Ω` -/

section HDiv0Space
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- Continuous linear boundary Green pairing `HDiv mu Ω →L[ℝ] ℝ` against `u ∈ W^{1,2}(Ω)`, sending
`J` to `⟪HDiv.field J, ∇u⟫_{L²} + ⟪HDiv.div J, u⟫_{L²}`. -/
def hDivBoundaryPairingL (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E)
    (u : W1p mu Ω 2) : HDiv mu Ω →L[ℝ] ℝ :=
  ((innerSL ℝ (E := Lp E 2 (mu.restrict (Ω : Set E)))).flip (W1p.gradient u)).comp HDiv.fieldL +
    ((innerSL ℝ (E := Lp ℝ 2 (mu.restrict (Ω : Set E)))).flip (W1p.value u)).comp HDiv.divL

@[simp, grind =] theorem hDivBoundaryPairingL_apply (u : W1p mu Ω 2) (J : HDiv mu Ω) :
    hDivBoundaryPairingL mu Ω u J =
      ⟪HDiv.field J, W1p.gradient u⟫_ℝ + ⟪HDiv.div J, W1p.value u⟫_ℝ := by rfl

/-- Homogeneous-normal-trace submodule `H_0(div, Ω; μ) ⊆ H(div, Ω; μ)` cut out by
`hDivBoundaryPairingL mu Ω u` over all `u ∈ W^{1,2}(Ω, μ)`. -/
def hDiv0Submodule (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) :
    Submodule ℝ (HDiv mu Ω) :=
  ⨅ u : W1p mu Ω 2, LinearMap.ker (hDivBoundaryPairingL mu Ω u).toLinearMap

/-- Definitional unfolding of `hDiv0Submodule`. -/
theorem hDiv0Submodule_def (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) :
    hDiv0Submodule mu Ω =
      ⨅ u : W1p mu Ω 2, LinearMap.ker (hDivBoundaryPairingL mu Ω u).toLinearMap := by rfl

@[simp, grind =] theorem mem_hDiv0Submodule_iff {J : HDiv mu Ω} :
    J ∈ hDiv0Submodule mu Ω ↔
      ∀ u : W1p mu Ω 2, ⟪HDiv.field J, W1p.gradient u⟫_ℝ + ⟪HDiv.div J, W1p.value u⟫_ℝ = 0 := by
  simp [hDiv0Submodule_def]

/-- `hDiv0Submodule mu Ω` is a closed linear subspace of `HDiv mu Ω`. -/
theorem isClosed_hDiv0Submodule : IsClosed (hDiv0Submodule mu Ω : Set (HDiv mu Ω)) := by
  have h : (hDiv0Submodule mu Ω : Set (HDiv mu Ω)) =
      ⋂ u : W1p mu Ω 2, (hDivBoundaryPairingL mu Ω u) ⁻¹' {0} := by ext J; simp
  rw [h]; exact isClosed_iInter fun u ↦ isClosed_singleton.preimage
      (hDivBoundaryPairingL mu Ω u).cont

/-- The vanishing-normal-trace Hilbert divergence space `H_0(div, Ω; μ)`. -/
abbrev HDiv0 (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Opens E) := ↥(hDiv0Submodule mu Ω)

/-- `HDiv0 mu Ω` is a complete Hilbert space. -/
instance : CompleteSpace (HDiv0 mu Ω) := isClosed_hDiv0Submodule.completeSpace_coe

/-- The canonical isometric inclusion `HDiv0 mu Ω →L[ℝ] HDiv mu Ω`. -/
def HDiv0.inclL : HDiv0 mu Ω →L[ℝ] HDiv mu Ω := (hDiv0Submodule mu Ω).subtypeL

@[simp, grind =] theorem HDiv0.inclL_apply (J : HDiv0 mu Ω) : HDiv0.inclL J = (J : HDiv mu Ω) := by
  rfl

/-- `HDiv0.inclL` preserves the Hilbert inner product. -/
theorem HDiv0.inner_inclL (J K : HDiv0 mu Ω) : ⟪HDiv0.inclL J, HDiv0.inclL K⟫_ℝ = ⟪J, K⟫_ℝ := by
  rfl

/-- `HDiv0.inclL` is a linear isometry (`‖HDiv0.inclL J‖ = ‖J‖`). -/
theorem HDiv0.norm_inclL (J : HDiv0 mu Ω) : ‖HDiv0.inclL J‖ = ‖J‖ := by rfl

/-- Continuous linear vector-field projection `HDiv0 mu Ω →L[ℝ] Lp E 2 (mu.restrict Ω)`. -/
def HDiv0.fieldL : HDiv0 mu Ω →L[ℝ] Lp E 2 (mu.restrict (Ω : Set E)) :=
  HDiv.fieldL.comp HDiv0.inclL

/-- The `L²(Ω; E)` vector-field component of `J ∈ HDiv0 mu Ω`. -/
abbrev HDiv0.field (J : HDiv0 mu Ω) : Lp E 2 (mu.restrict (Ω : Set E)) := HDiv0.fieldL J

/-- Continuous linear weak-divergence projection `HDiv0 mu Ω →L[ℝ] Lp ℝ 2 (mu.restrict Ω)`. -/
def HDiv0.divL : HDiv0 mu Ω →L[ℝ] Lp ℝ 2 (mu.restrict (Ω : Set E)) := HDiv.divL.comp HDiv0.inclL

/-- The `L²(Ω; ℝ)` weak divergence of `J ∈ HDiv0 mu Ω`. -/
abbrev HDiv0.div (J : HDiv0 mu Ω) : Lp ℝ 2 (mu.restrict (Ω : Set E)) := HDiv0.divL J

@[simp, grind =] theorem HDiv0.field_coe (J : HDiv0 mu Ω) :
    HDiv.field (J : HDiv mu Ω) = HDiv0.field J := by rfl

@[simp, grind =] theorem HDiv0.div_coe (J : HDiv0 mu Ω) :
    HDiv.div (J : HDiv mu Ω) = HDiv0.div J := by rfl

/-- Hilbert inner product decomposition on `HDiv0 mu Ω`. -/
theorem HDiv0.inner_eq (J K : HDiv0 mu Ω) :
    ⟪J, K⟫_ℝ = ⟪HDiv0.field J, HDiv0.field K⟫_ℝ + ⟪HDiv0.div J, HDiv0.div K⟫_ℝ :=
  HDiv.inner_eq (J : HDiv mu Ω) (K : HDiv mu Ω)

/-- Squared graph norm `‖J‖² = ‖field J‖² + ‖div J‖²` on `HDiv0 mu Ω`. -/
theorem HDiv0.norm_sq_eq (J : HDiv0 mu Ω) : ‖J‖ ^ 2 = ‖HDiv0.field J‖ ^ 2 + ‖HDiv0.div J‖ ^ 2 :=
  HDiv.norm_sq_eq (J : HDiv mu Ω)

/-- Graph norm `‖J‖ = √(‖field J‖² + ‖div J‖²)` on `HDiv0 mu Ω`. -/
theorem HDiv0.norm_eq_sqrt (J : HDiv0 mu Ω) :
    ‖J‖ = Real.sqrt (‖HDiv0.field J‖ ^ 2 + ‖HDiv0.div J‖ ^ 2) := HDiv.norm_eq_sqrt (J : HDiv mu Ω)

/-- The `L²` norm of `HDiv0.field J` is bounded by `‖J‖`. -/
theorem HDiv0.norm_field_le (J : HDiv0 mu Ω) : ‖HDiv0.field J‖ ≤ ‖J‖ :=
  HDiv.norm_field_le (J : HDiv mu Ω)

/-- The `L²` norm of `HDiv0.div J` is bounded by `‖J‖`. -/
theorem HDiv0.norm_div_le (J : HDiv0 mu Ω) : ‖HDiv0.div J‖ ≤ ‖J‖ :=
  HDiv.norm_div_le (J : HDiv mu Ω)

/-- Elements of `HDiv0 mu Ω` are uniquely determined by their `L²` vector-field projection. -/
@[ext] theorem HDiv0.ext_field {J₁ J₂ : HDiv0 mu Ω} (h : HDiv0.field J₁ = HDiv0.field J₂) :
    J₁ = J₂ := Subtype.ext (HDiv.ext_field h)

/-- **Full Green formula on `W^{1,2}(Ω)`**: every `J ∈ HDiv0 mu Ω` and `u ∈ W1p mu Ω 2` satisfy
`⟪HDiv0.field J, ∇u⟫_{L²} + ⟪HDiv0.div J, u⟫_{L²} = 0`. -/
theorem HDiv0.green_w1p (J : HDiv0 mu Ω) (u : W1p mu Ω 2) :
    ⟪HDiv0.field J, W1p.gradient u⟫_ℝ + ⟪HDiv0.div J, W1p.value u⟫_ℝ = 0 :=
  (mem_hDiv0Submodule_iff.mp J.property) u

/-- Bochner set-integral form of `HDiv0.green_w1p`. -/
theorem HDiv0.setIntegral_green_w1p (J : HDiv0 mu Ω) (u : W1p mu Ω 2) :
    ∫ x in (Ω : Set E), ⟪HDiv0.field J x, W1p.gradient u x⟫_ℝ ∂mu =
      -∫ x in (Ω : Set E), HDiv0.div J x * W1p.value u x ∂mu := by
  have h := HDiv0.green_w1p J u
  rw [l2_vec_inner_eq_setIntegral, l2_real_inner_eq_setIntegral] at h; linarith

/-- On any finite-measure open set `Ω`, the weak divergence of `J ∈ HDiv0 mu Ω` has zero integral
over `Ω` (tested against `1 ∈ W^{1,2}(Ω)`). -/
theorem HDiv0.integral_div_eq_zero [IsFiniteMeasure (mu.restrict (Ω : Set E))]
    (J : HDiv0 mu Ω) : ∫ x in (Ω : Set E), HDiv0.div J x ∂mu = 0 := by
  have h := HDiv0.green_w1p J (W1p.const 1 : W1p mu Ω 2)
  rw [W1p.gradient_const, inner_zero_right, zero_add, W1p.value_const,
    l2_real_inner_eq_setIntegral] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [Lp.coeFn_const 2 (mu.restrict (Ω : Set E)) (1 : ℝ)] with x hx
  simp only [hx, Function.const_apply, mul_one]

/-- `HDiv0.div J = 0` iff `HDiv0.div J` is `L²`-orthogonal to `W1p.value χ` for all
`χ ∈ W1p mu Ω 2`. -/
theorem HDiv0.div_eq_zero_iff_forall_w1p (J : HDiv0 mu Ω) :
    HDiv0.div J = 0 ↔ ∀ χ : W1p mu Ω 2, ⟪HDiv0.div J, W1p.value χ⟫_ℝ = 0 := by
  refine ⟨fun h χ ↦ by rw [h, inner_zero_left], fun h ↦ inner_self_eq_zero.mp <| congrFun
    ((W1p0.denseRange_valueL_two (mu := mu) (Omega := Ω)).equalizer
      (innerSL ℝ (HDiv0.div J)).continuous continuous_const
      (funext fun u ↦ by simpa using h (u : W1p mu Ω 2))) (HDiv0.div J)⟩

/-- On any nonempty bounded open subset `Ω ⊆ E`, no nonzero constant vector field `v ∈ E` belongs
to `hDiv0Submodule mu Ω`, witnessed by testing against `⟪v, ·⟫ ∈ W^{1,2}(Ω)`. -/
theorem HDiv.const_not_mem_hDiv0Submodule (hne : (Ω : Set E).Nonempty) (hb : IsBounded (Ω : Set E))
    [IsFiniteMeasure (mu.restrict (Ω : Set E))] {v : E} (hv : v ≠ 0) :
    HDiv.const (mu := mu) (Ω := Ω) v ∉ hDiv0Submodule mu Ω := by
  intro hmem
  obtain ⟨u, -, hgrad⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := mu) (Omega := Ω) (p := 2) hb (InnerProductSpace.toDual ℝ E v)
  have hpair := (mem_hDiv0Submodule_iff.mp hmem) u
  rw [HDiv.field_const, HDiv.div_const, inner_zero_left, add_zero,
    l2_vec_inner_eq_setIntegral] at hpair
  have hae : (fun x ↦ ⟪Lp.const 2 (mu.restrict (Ω : Set E)) v x, W1p.gradient u x⟫_ℝ) =ᵐ[
      mu.restrict (Ω : Set E)] fun _ ↦ ‖v‖ ^ 2 := by
    filter_upwards [Lp.coeFn_const 2 (mu.restrict (Ω : Set E)) v, hgrad] with x hx1 hx2
    simp only [hx1, hx2, Function.const_apply, LinearIsometryEquiv.symm_apply_apply,
      real_inner_self_eq_norm_sq]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul] at hpair
  have hlt : mu (Ω : Set E) < ⊤ := by simpa using measure_lt_top (mu.restrict (Ω : Set E)) univ
  exact (mul_pos (ENNReal.toReal_pos (Ω.isOpen.measure_pos mu hne).ne' hlt.ne)
    (sq_pos_of_pos (norm_pos_iff.mpr hv))).ne' hpair
end HDiv0Space

section HDiv0ZeroMean
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a finite-measure open set `Ω ⊆ ℝ^d`, `HDiv0.div J` lies in `l2ZeroMeanSubmodule Ω`. -/
theorem HDiv0.div_mem_l2ZeroMeanSubmodule
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (J : HDiv0 volume Ω) :
    HDiv0.div J ∈ TauCeti.PDE.l2ZeroMeanSubmodule Ω :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  (TauCeti.PDE.mem_l2ZeroMeanSubmodule_iff_of_measure_lt_top hfin _).mpr
    (HDiv0.integral_div_eq_zero J)

/-- `HDiv0.div J = 0` iff `HDiv0.div J` is orthogonal to every `θ ∈ l2ZeroMeanSubmodule Ω`. -/
theorem HDiv0.div_eq_zero_iff_forall_l2ZeroMean
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (J : HDiv0 volume Ω) :
    HDiv0.div J = 0 ↔ ∀ θ : TauCeti.PDE.l2ZeroMeanSubmodule Ω,
      ⟪HDiv0.div J, (θ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ = 0 :=
  ⟨fun h _ ↦ by rw [h, inner_zero_left], fun h ↦
    inner_self_eq_zero.mp (h ⟨HDiv0.div J, HDiv0.div_mem_l2ZeroMeanSubmodule hfin J⟩)⟩

/-- **Zero-mean test-space equivalence** between `W^{1,2}(Ω)` and `L²_0(Ω)` on `HDiv0.div J`. -/
theorem HDiv0.forall_inner_div_w1p_eq_zero_iff_l2ZeroMean
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (J : HDiv0 volume Ω) :
    (∀ χ : W1p volume Ω 2, ⟪HDiv0.div J, W1p.value χ⟫_ℝ = 0) ↔
      ∀ θ : TauCeti.PDE.l2ZeroMeanSubmodule Ω,
        ⟪HDiv0.div J, (θ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ = 0 :=
  (HDiv0.div_eq_zero_iff_forall_w1p J).symm.trans (HDiv0.div_eq_zero_iff_forall_l2ZeroMean hfin J)
end HDiv0ZeroMean

/-! ### 3. Smooth Whole-Space Test Characterization on Bounded Lipschitz Domains -/

section SmoothTopTest
section General
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

private lemma hDivBoundaryPairingL_restrictL_ofTestFunctionₗ_top
    (J : HDiv mu Ω) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    hDivBoundaryPairingL mu Ω (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ 2 φ)) J =
      (∫ x in (Ω : Set E), ⟪HDiv.field J x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂mu) +
        ∫ x in (Ω : Set E), HDiv.div J x * φ x ∂mu := by
  rw [hDivBoundaryPairingL_apply, l2_vec_inner_eq_setIntegral, l2_real_inner_eq_setIntegral]
  have hgrad_ae : W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ 2 φ)) =ᵐ[
      mu.restrict (Ω : Set E)] _root_.gradient (φ : E → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (mu := mu) (p := 2) φ))
  have hval_ae := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := 2) (le_top : Ω ≤ ⊤) φ
  exact congrArg₂ (· + ·)
    (integral_congr_ae (hgrad_ae.mono fun x hx ↦ congrArg (⟪HDiv.field J x, ·⟫_ℝ) hx))
    (integral_congr_ae (hval_ae.mono fun x hx ↦ congrArg (HDiv.div J x * ·) hx))

private lemma mem_hDiv0Submodule_iff_of_denseRange
    (hdense : DenseRange fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ 2 φ)) (J : HDiv mu Ω) :
    J ∈ hDiv0Submodule mu Ω ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      (∫ x in (Ω : Set E), ⟪HDiv.field J x, _root_.gradient (φ : E → ℝ) x⟫_ℝ ∂mu) +
        ∫ x in (Ω : Set E), HDiv.div J x * φ x ∂mu = 0 := by
  refine ⟨fun hJ φ ↦ ?_, fun htop ↦ mem_hDiv0Submodule_iff.mpr ?_⟩
  · rw [← hDivBoundaryPairingL_restrictL_ofTestFunctionₗ_top]
    exact (mem_hDiv0Submodule_iff.mp hJ) _
  · let Λ : W1p mu Ω 2 →L[ℝ] ℝ :=
      (innerSL ℝ (HDiv.field J)).comp W1p.gradient + (innerSL ℝ (HDiv.div J)).comp W1p.value
    have hΛ : ∀ u : W1p mu Ω 2, Λ u = hDivBoundaryPairingL mu Ω u J := fun _ ↦ rfl
    have hEq := hdense.equalizer Λ.continuous continuous_const <| funext fun φ ↦ by
      dsimp only [Function.comp_apply]
      rw [hΛ, hDivBoundaryPairingL_restrictL_ofTestFunctionₗ_top]; exact htop φ
    exact fun u ↦ (hΛ u).symm.trans (congrFun hEq u)
end General

section Transport
variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace F] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F]

/-- **Density of smooth whole-space restrictions via affine isometry**: if `Ω ⊆ E` is bounded and
`e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × F)` maps `Ω` onto an `L`-Lipschitz domain, then restrictions to `Ω` of
`𝓓(⊤, ℝ)` are dense in `W^{1,p}(Ω)` for every `1 ≤ p < ∞`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_affineIsometryEquiv
    {Ω : Opens E} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × F)) (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set E)) :
    DenseRange fun φ : 𝓓((⊤ : Opens E), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  let Ω' : Opens (WithLp 2 (ℝ × F)) := ⟨e '' (Ω : Set E), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩpre : (Ω : Set E) = e ⁻¹' (Ω' : Set (WithLp 2 (ℝ × F))) :=
    (e.injective.preimage_image _).symm
  have hΩ'pre : (Ω' : Set (WithLp 2 (ℝ × F))) = e.symm ⁻¹' (Ω : Set E) :=
    e.toEquiv.image_eq_preimage_symm _
  have hdense' := W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := Ω') (p := p) hp hΩ
    (e.lipschitzWith.isBounded_image hb)
  have hsurj : Function.Surjective (W1p.compAffineIsometryEquivL (p := p) e hΩpre) := fun u ↦
    ⟨W1p.compAffineIsometryEquivL (p := p) e.symm hΩ'pre u, by
      simpa using W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL e.symm hΩ'pre hΩpre u⟩
  refine (hsurj.denseRange.comp hdense'
    (W1p.compAffineIsometryEquivL (p := p) e hΩpre).continuous).mono ?_
  rintro _ ⟨ψ, rfl⟩
  have he_eq : (e : E → WithLp 2 (ℝ × F)) = fun x ↦ e.linearIsometryEquiv x + e 0 :=
    funext fun x ↦ by simpa using e.map_vadd 0 x
  have he_cont : ContDiff ℝ ∞ (e : E → WithLp 2 (ℝ × F)) := by
    rw [he_eq]; exact e.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
  have hK := e.toHomeomorph.isProperMap.isCompact_preimage ψ.hasCompactSupport.isCompact
  let φ : 𝓓((⊤ : Opens E), ℝ) := TestFunction.mk (fun x ↦ ψ (e x)) (ψ.contDiff.comp he_cont)
    (hK.of_isClosed_subset isClosed_closure (tsupport_comp_subset_preimage ψ e.continuous))
    (subset_univ _)
  refine ⟨φ, W1p.ext_value (Lp.ext ?_)⟩
  have he_mp : MeasurePreserving (e : E → WithLp 2 (ℝ × F)) volume volume := by
    rw [he_eq]
    exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving
  have hmp : MeasurePreserving e (volume.restrict (Ω : Set E))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × F)))) := by
    simpa only [← hΩpre] using he_mp.restrict_preimage Ω'.isOpen.measurableSet
  filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) (le_top : Ω ≤ ⊤) φ,
    W1p.value_compAffineIsometryEquivL_ae (p := p) e hΩpre
      (W1p.restrictL (le_top : Ω' ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)),
    hmp.quasiMeasurePreserving.ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) (le_top : Ω' ≤ ⊤) ψ)] with x hx1 hx2 hx3
  exact hx1.trans (hx3.symm.trans hx2.symm)

/-- **Smooth whole-space test criterion on bounded Lipschitz domains in `WithLp 2 (ℝ × F)`**. -/
theorem HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × F))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × F))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × F)))) (J : HDiv volume Ω) :
    J ∈ hDiv0Submodule volume Ω ↔ ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × F))), ℝ),
      (∫ x in (Ω : Set (WithLp 2 (ℝ × F))),
          ⟪HDiv.field J x, _root_.gradient (φ : WithLp 2 (ℝ × F) → ℝ) x⟫_ℝ) +
        ∫ x in (Ω : Set (WithLp 2 (ℝ × F))), HDiv.div J x * φ x = 0 :=
  mem_hDiv0Submodule_iff_of_denseRange
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) (by simp) hΩ hb) J

/-- Transported smooth whole-space test criterion along `e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × F)`. -/
theorem HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_affineIsometryEquiv
    {Ω : Opens E} {L : ℝ≥0} (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × F))
    (hΩ : (e '' (Ω : Set E)).IsLipschitzDomainWith L) (hb : IsBounded (Ω : Set E))
    (J : HDiv volume Ω) :
    J ∈ hDiv0Submodule volume Ω ↔ ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      (∫ x in (Ω : Set E), ⟪HDiv.field J x, _root_.gradient (φ : E → ℝ) x⟫_ℝ) +
        ∫ x in (Ω : Set E), HDiv.div J x * φ x = 0 :=
  mem_hDiv0Submodule_iff_of_denseRange
    (denseRange_restrictL_ofTestFunctionₗ_top_of_affineIsometryEquiv (p := 2) (by simp)
      e hΩ hb) J
end Transport

/-- **Smooth whole-space test criterion on bounded Lipschitz domains in `ℝ^d` (`0 < d`)**. -/
theorem HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_euclideanSplitEquiv
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))} {L : ℝ≥0}
    (hΩ : (TauCeti.PDE.euclideanSplitEquiv hd ''
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (J : HDiv volume Ω) :
    J ∈ hDiv0Submodule volume Ω ↔ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪HDiv.field J x, _root_.gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), HDiv.div J x * φ x = 0 :=
  HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_affineIsometryEquiv
    (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv hΩ hb J

/-- **Smooth whole-space test criterion on bounded open convex domains in `ℝ^d` (`0 < d`)**. -/
theorem HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_convex
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (J : HDiv volume Ω) :
    J ∈ hDiv0Submodule volume Ω ↔ ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪HDiv.field J x, _root_.gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), HDiv.div J x * φ x = 0 :=
  let ⟨_, hL⟩ := hconv.exists_isLipschitzDomainWith_image_of_isBounded Ω.isOpen hb
    (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_euclideanSplitEquiv hd hL hb J
end SmoothTopTest
/-! ### 4. Canonical Bridges from `SobolevH1Vec` and `SobolevH10Vec` -/
section VectorBridges
variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private abbrev coordLiftL (i : Fin d) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).compLpL 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

private def sobolevH1VecFieldL :
    SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d,
    (coordLiftL i).comp (W1p.value.comp (PiLp.proj 2 (fun _ : Fin d ↦ W1p volume Ω 2) i))

private lemma sobolevH1VecFieldL_eq_sum (u : SobolevH1Vec Ω) :
    sobolevH1VecFieldL u = ∑ i : Fin d, coordLiftL i (W1p.value (u i)) := by
  rw [sobolevH1VecFieldL, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]

private lemma sum_smul_euclideanSingle_eq_toLp (c : Fin d → ℝ) :
    (∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ)) = WithLp.toLp 2 c := by
  apply WithLp.ofLp_injective 2; ext j
  have hsum : ∀ s : Finset (Fin d),
      (∑ i ∈ s, c i • EuclideanSpace.single i (1 : ℝ)).ofLp j =
        ∑ i ∈ s, if j = i then c i else 0 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, WithLp.ofLp_add, Pi.add_apply, ih, Finset.sum_insert ha]
      simp [EuclideanSpace.single]
  rw [hsum Finset.univ, Finset.sum_ite_eq Finset.univ j]; simp

private lemma sobolevH1VecFieldL_apply_ae (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevH1VecFieldL u x = WithLp.toLp 2 (fun i ↦ W1p.value (u i) x) := by
  rw [sobolevH1VecFieldL_eq_sum]
  have hsum := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
    fun i ↦ coordLiftL i (W1p.value (u i))
  have hcoord : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      coordLiftL i (W1p.value (u i)) x =
        W1p.value (u i) x • EuclideanSpace.single i (1 : ℝ) := fun i ↦ by
    filter_upwards [(((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (W1p.value (u i)))] with x hx
    simpa [coordLiftL] using hx
  filter_upwards [hsum, ae_all_iff.2 hcoord] with x hx1 hx2
  change (∑ i : Fin d, coordLiftL i (W1p.value (u i))) x = _
  rw [hx1, Finset.sum_congr rfl fun i _ ↦ hx2 i, sum_smul_euclideanSingle_eq_toLp]

private lemma norm_sobolevH1VecFieldL_sq_eq (u : SobolevH1Vec Ω) :
    ‖sobolevH1VecFieldL u‖ ^ 2 = ‖sobolevH1VecValueL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq, norm_sobolevH1VecValueL_sq_eq]
  have hterm (i : Fin d) := (W1p.integral_value_sq_eq_norm_value_sq (u i)).symm
  have hint (i : Fin d) : Integrable (fun x ↦ (W1p.value (u i) x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.value (u i))).norm.integrable_sq).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  simp_rw [hterm]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine integral_congr_ae ((sobolevH1VecFieldL_apply_ae u).mono fun x hx ↦ ?_)
  change ‖sobolevH1VecFieldL u x‖ ^ 2 = ∑ i : Fin d, (W1p.value (u i) x) ^ 2
  rw [hx, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma inner_coordLiftL_gradient_eq (i : Fin d) (v w : W1p volume Ω 2) :
    ⟪coordLiftL i (W1p.value v), W1p.gradient w⟫_ℝ = ⟪w1pPartialDerivL i w, W1p.value v⟫_ℝ := by
  rw [l2_vec_inner_eq_setIntegral, l2_real_inner_eq_setIntegral]; refine integral_congr_ae ?_
  filter_upwards [(((ContinuousLinearMap.id ℝ ℝ).smulRight
    (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (W1p.value v)),
    w1pPartialDerivL_apply_ae i w] with x hx1 hx2
  change ⟪coordLiftL i (W1p.value v) x, W1p.gradient w x⟫_ℝ = w1pPartialDerivL i w x * W1p.value v x
  rw [hx1, hx2, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    RCLike.conj_to_real, real_inner_comm, mul_comm]

private lemma inner_w1pPartialDerivL_ofTestFunction_add (i : Fin d) (u : W1p volume Ω 2)
    (φ : 𝓓(Ω, ℝ)) :
    ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value u⟫_ℝ +
      ⟪w1pPartialDerivL i u, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ = 0 := by
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have h1 : ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value u⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x e_i * W1p.value u x := by
    rw [l2_real_inner_eq_setIntegral]; refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae i (W1p.ofTestFunctionₗ volume Ω 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
    have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      φ.contDiff.differentiable (by simp) x
    change w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ) x * W1p.value u x = _
    rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2, inner_gradient_left, ← hdiff.lineDeriv_eq_fderiv]
  have h2 : ⟪w1pPartialDerivL i u, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), φ x * ⟪e_i, W1p.gradient u x⟫_ℝ := by
    rw [l2_real_inner_eq_setIntegral, W1p.value_ofTestFunctionₗ]; refine integral_congr_ae ?_
    filter_upwards [w1pPartialDerivL_apply_ae i u, testFunctionLp_apply_ae (mu := volume) 2 φ]
      with x hx1 hx2
    change w1pPartialDerivL i u x * testFunctionLp 2 φ x = _
    rw [hx1, hx2, real_inner_comm, mul_comm]
  rw [h1, h2]; exact w1p_test_lineDeriv_eq_zero u φ e_i

private lemma sobolevH1VecJet_mem_hDivSubmodule (u : SobolevH1Vec Ω) :
    WithLp.toLp 2 (sobolevH1VecFieldL u, sobolevDivL u) ∈ hDivSubmodule volume Ω := by
  rw [mem_hDivSubmodule_iff]; intro φ
  rw [WithLp.toLp_fst, WithLp.toLp_snd, sobolevH1VecFieldL_eq_sum, sobolevDivL_apply,
    sum_inner, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [inner_coordLiftL_gradient_eq]; exact inner_w1pPartialDerivL_ofTestFunction_add i (u i) φ

/-- **Canonical continuous linear embedding `H¹(Ω; ℝ^d) →L[ℝ] H(div, Ω)`** on any open set
`Ω ⊆ ℝ^d`. -/
def sobolevH1VecToHDivL : SobolevH1Vec Ω →L[ℝ] HDiv volume Ω :=
  ContinuousLinearMap.codRestrict
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      (sobolevH1VecFieldL.prod sobolevDivL))
    (hDivSubmodule volume Ω) sobolevH1VecJet_mem_hDivSubmodule

private lemma field_sobolevH1VecToHDivL (u : SobolevH1Vec Ω) :
    HDiv.field (sobolevH1VecToHDivL u) = sobolevH1VecFieldL u := rfl

@[simp, grind =] theorem div_sobolevH1VecToHDivL (u : SobolevH1Vec Ω) :
    HDiv.div (sobolevH1VecToHDivL u) = sobolevDivL u := by rfl

/-- Almost everywhere on `Ω`, `HDiv.field (sobolevH1VecToHDivL u)` equals
`x ↦ WithLp.toLp 2 (fun i ↦ W1p.value (u i) x)`. -/
theorem field_sobolevH1VecToHDivL_ae (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      HDiv.field (sobolevH1VecToHDivL u) x = WithLp.toLp 2 (fun i ↦ W1p.value (u i) x) :=
  sobolevH1VecFieldL_apply_ae u

/-- Quantitative operator bound `‖sobolevH1VecToHDivL u‖ ≤ √(1 + d) * ‖u‖`. -/
theorem norm_sobolevH1VecToHDivL_le (u : SobolevH1Vec Ω) :
    ‖sobolevH1VecToHDivL u‖ ≤ Real.sqrt (1 + d) * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  rw [HDiv.norm_sq_eq, field_sobolevH1VecToHDivL, div_sobolevH1VecToHDivL,
    norm_sobolevH1VecFieldL_sq_eq, mul_pow, Real.sq_sqrt (by positivity), norm_sobolevH1Vec_sq_eq]
  have hdiv : ‖sobolevDivL u‖ ^ 2 ≤ (d : ℝ) * ‖sobolevGradL u‖ ^ 2 :=
    (norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevSymmStrainL_le_norm_sobolevGradL u) 2)
        (Nat.cast_nonneg d))
  nlinarith [sq_nonneg ‖sobolevH1VecValueL u‖, sq_nonneg ‖sobolevGradL u‖]

/-- Constant `H¹` vector fields map to `HDiv.const` under `sobolevH1VecToHDivL`. -/
theorem sobolevH1VecToHDivL_constW1pVec
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (v : EuclideanSpace ℝ (Fin d)) :
    sobolevH1VecToHDivL (constW1pVec hfin v) =
      @HDiv.const _ _ _ _ _ _ volume _ Ω ⟨by simpa using hfin⟩ v := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hfin⟩
  apply HDiv.ext_field; apply Lp.ext
  filter_upwards [field_sobolevH1VecToHDivL_ae (constW1pVec hfin v),
    ae_all_iff.2 fun i : Fin d ↦ value_constW1p_ae hfin (v i),
    Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) v] with x hx1 hx2 hx3
  rw [HDiv.field_const, hx1, hx3]; ext i
  simpa only [constW1pVec_apply, Function.const_apply] using hx2 i

private lemma w1p0_partialDeriv_green (i : Fin d) (v : W1p0 volume Ω 2) (w : W1p volume Ω 2) :
    ⟪coordLiftL i (W1p.value (v : W1p volume Ω 2)), W1p.gradient w⟫_ℝ +
      ⟪w1pPartialDerivL i (v : W1p volume Ω 2), W1p.value w⟫_ℝ = 0 := by
  let Φ : W1p volume Ω 2 →L[ℝ] ℝ :=
    ((innerSL ℝ (E := Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).flip (W1p.gradient w)).comp
        ((coordLiftL i).comp W1p.value) +
    ((innerSL ℝ (E := Lp ℝ 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).flip (W1p.value w)).comp
        (w1pPartialDerivL i)
  have hmem : (v : W1p volume Ω 2) ∈ Φ ⁻¹' {0} :=
    w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage Φ.continuous)
      (fun φ ↦ by
        change ⟪coordLiftL i (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)), W1p.gradient w⟫_ℝ +
          ⟪w1pPartialDerivL i (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value w⟫_ℝ = 0
        rw [inner_coordLiftL_gradient_eq, add_comm]
        exact inner_w1pPartialDerivL_ofTestFunction_add i w φ) v.property
  exact hmem

private lemma sobolevH10Vec_mem_hDiv0Submodule (u : SobolevH10Vec Ω) :
    sobolevH1VecToHDivL (sobolevH10VecInclL u) ∈ hDiv0Submodule volume Ω := by
  rw [mem_hDiv0Submodule_iff, field_sobolevH1VecToHDivL, div_sobolevH1VecToHDivL]; intro w
  have h1 : ⟪sobolevH1VecFieldL (sobolevH10VecInclL u), W1p.gradient w⟫_ℝ =
      ∑ i : Fin d, ⟪coordLiftL i (W1p.value (u i : W1p volume Ω 2)), W1p.gradient w⟫_ℝ :=
    (congrArg (⟪·, W1p.gradient w⟫_ℝ) ((sobolevH1VecFieldL_eq_sum _).trans <|
      Finset.sum_congr rfl fun i _ ↦
        congrArg (fun z ↦ coordLiftL i (W1p.value z)) (sobolevH10VecInclL_apply u i))).trans
      (sum_inner Finset.univ _ (W1p.gradient w))
  have h2 : ⟪sobolevDivL (sobolevH10VecInclL u), W1p.value w⟫_ℝ =
      ∑ i : Fin d, ⟪w1pPartialDerivL i (u i : W1p volume Ω 2), W1p.value w⟫_ℝ :=
    (congrArg (⟪·, W1p.value w⟫_ℝ) ((sobolevDivL_apply _).trans <|
      Finset.sum_congr rfl fun i _ ↦
        congrArg (w1pPartialDerivL i) (sobolevH10VecInclL_apply u i))).trans
      (sum_inner Finset.univ _ (W1p.value w))
  exact (congrArg₂ (· + ·) h1 h2).trans <|
    Finset.sum_add_distrib.symm.trans
      (Finset.sum_eq_zero fun i _ ↦ w1p0_partialDeriv_green i (u i) w)

/-- **Canonical continuous linear embedding `H¹_0(Ω; ℝ^d) →L[ℝ] H_0(div, Ω)`** on any open set
`Ω ⊆ ℝ^d` without boundary regularity assumptions. -/
def sobolevH10VecToHDiv0L : SobolevH10Vec Ω →L[ℝ] HDiv0 volume Ω :=
  ContinuousLinearMap.codRestrict (sobolevH1VecToHDivL.comp sobolevH10VecInclL)
    (hDiv0Submodule volume Ω) sobolevH10Vec_mem_hDiv0Submodule

@[simp, grind =] theorem coe_sobolevH10VecToHDiv0L (u : SobolevH10Vec Ω) :
    (sobolevH10VecToHDiv0L u : HDiv volume Ω) = sobolevH1VecToHDivL (sobolevH10VecInclL u) := by
  rfl

/-- `HDiv0.inclL` intertwines `sobolevH10VecToHDiv0L` and `sobolevH1VecToHDivL`. -/
theorem inclL_sobolevH10VecToHDiv0L (u : SobolevH10Vec Ω) :
    HDiv0.inclL (sobolevH10VecToHDiv0L u) = sobolevH1VecToHDivL (sobolevH10VecInclL u) := by rfl

@[simp, grind =] theorem div_sobolevH10VecToHDiv0L (u : SobolevH10Vec Ω) :
    HDiv0.div (sobolevH10VecToHDiv0L u) = sobolevDivH10L u := by rw [sobolevDivH10L_apply]; rfl

/-- Almost everywhere on `Ω`, `HDiv0.field (sobolevH10VecToHDiv0L u)` equals
`x ↦ WithLp.toLp 2 (fun i ↦ W1p.value (u i : W1p volume Ω 2) x)`. -/
theorem field_sobolevH10VecToHDiv0L_ae (u : SobolevH10Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      HDiv0.field (sobolevH10VecToHDiv0L u) x =
        WithLp.toLp 2 (fun i ↦ W1p.value (u i : W1p volume Ω 2) x) := by
  filter_upwards [field_sobolevH1VecToHDivL_ae (sobolevH10VecInclL u)] with x hx
  change HDiv.field (sobolevH1VecToHDivL (sobolevH10VecInclL u)) x = _
  rw [hx]; ext i; simp only [sobolevH10VecInclL_apply]
end VectorBridges

/-! ### 5. Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- On any nonempty bounded open domain `Ω ⊆ ℝ^d` (`0 < d`), the constant first-coordinate unit
field `e_0` defines an element of `HDiv volume Ω` with `div = 0` and `0 < ‖field‖` that does not
belong to `hDiv0Submodule volume Ω`. -/
theorem constUnitField_not_mem_hDiv0Submodule
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let J := sobolevH1VecToHDivL (constW1pVec hb.measure_lt_top
      (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)))
    HDiv.div J = 0 ∧ 0 < ‖HDiv.field J‖ ∧ J ∉ hDiv0Submodule volume Ω := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by simpa using hb.measure_lt_top⟩
  have he0 : (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h0; simp at this
  dsimp only; rw [sobolevH1VecToHDivL_constW1pVec]
  exact ⟨HDiv.div_const _, HDiv.norm_field_const_pos hne he0,
    HDiv.const_not_mem_hDiv0Submodule hne hb he0⟩

/-- **Strict inclusion `H_0(div, Ω) ⊊ H(div, Ω)`** on any nonempty bounded open `Ω ⊆ ℝ^d` (`0 < d`).
-/
theorem hDiv0Submodule_lt_top {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    hDiv0Submodule volume Ω < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦
    (constUnitField_not_mem_hDiv0Submodule hd hne hb).2.2 (htop ▸ Submodule.mem_top)

/-- On any nonempty open domain `Ω ⊆ ℝ^d` (`0 < d`), there exists `u ∈ SobolevH10Vec Ω` whose
image in `HDiv0 volume Ω` has strictly positive weak-divergence norm. -/
theorem exists_sobolevH10VecToHDiv0L_norm_div_pos
    {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ u : SobolevH10Vec Ω, 0 < ‖HDiv0.div (sobolevH10VecToHDiv0L u)‖ := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨R, hRpos, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let r : ℝ := R / 3; have hr : 0 < r := by positivity
  let B : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  let φ : 𝓓(Ω, ℝ) := ⟨B, B.contDiff, B.hasCompactSupport, B.tsupport_eq.symm ▸
    (closedBall_subset_ball (by linarith [show r = R / 3 from rfl])).trans hball⟩
  let i₀ : Fin d := ⟨0, hd⟩
  let w₀ : W1p0 volume Ω 2 := ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let u : SobolevH10Vec Ω := WithLp.toLp 2 (fun i : Fin d ↦ if i = i₀ then w₀ else 0)
  refine ⟨u, norm_pos_iff.mpr fun hdiv0 ↦ ?_⟩
  rw [div_sobolevH10VecToHDiv0L, sobolevDivH10L_apply, sobolevDivL_apply] at hdiv0
  have hsum : (∑ i : Fin d, w1pPartialDerivL i (sobolevH10VecInclL u i)) =
      w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
    have hterm : ∀ i : Fin d, w1pPartialDerivL i (sobolevH10VecInclL u i) =
        if i = i₀ then w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 φ) else 0 := fun i ↦ by
      rw [sobolevH10VecInclL_apply]; by_cases hi : i = i₀ <;> simp [u, w₀, hi]
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ i₀, Finset.mem_univ, ite_true]
  rw [hsum] at hdiv0
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let df : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪_root_.gradient (φ : _ → ℝ) x, e₀⟫_ℝ
  have hdf_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), df x = 0 := by
    filter_upwards [w1pPartialDerivL_apply_ae i₀ (W1p.ofTestFunctionₗ volume Ω 2 φ),
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx2 hx0
    rw [W1p.gradient_ofTestFunctionₗ] at hx1
    have hx_val : w1pPartialDerivL i₀ (W1p.ofTestFunctionₗ volume Ω 2 φ) x = 0 := by
      rw [hdiv0]; exact hx0
    dsimp only [df]; rw [← hx2, ← hx1, hx_val]
  have hdf_sub : {x : EuclideanSpace ℝ (Fin d) | df x ≠ 0} ⊆ (Ω : Set _) := fun x hx ↦
    by_contra fun hxΩ ↦ hx <| by
      have hg0 := Function.notMem_support.mp fun h ↦ hxΩ (support_gradient_testFunction_subset φ h)
      dsimp only [df]; rw [hg0, inner_zero_left]
  have hmeas0 : volume {x : EuclideanSpace ℝ (Fin d) | df x ≠ 0} = 0 := by
    have h := ae_iff.mp hdf_ae
    rwa [Measure.restrict_apply' Ω.isOpen.measurableSet, inter_eq_self_of_subset_left hdf_sub] at h
  have hempty := (isOpen_ne_fun ((continuous_gradient_testFunction φ).inner continuous_const)
    continuous_const).measure_eq_zero_iff volume |>.mp hmeas0
  have hdf_all : ∀ x, df x = 0 := fun x ↦ not_not.mp fun hx ↦ hempty.subset hx
  let γ : ℝ → ℝ := fun t ↦ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ + t • e₀)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ 0 t := fun t ↦ by
    have hlin : HasFDerivAt (fun s : ℝ ↦ x₀ + s • e₀)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e₀) t :=
      ((hasFDerivAt_id t).smul_const e₀).const_add x₀
    have hφd := (φ.contDiff.differentiable (by simp) (x₀ + t • e₀)).hasFDerivAt
    have h0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ + t • e₀) e₀ = 0 :=
      inner_gradient_left.symm.trans (hdf_all (x₀ + t • e₀))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul, h0] using
      (hφd.comp t hlin).hasDerivAt
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hγ_deriv t).differentiableAt)
    (fun t ↦ (hγ_deriv t).deriv) (2 * r) 0
  have hγ0 : γ 0 = 1 := by
    change B (x₀ + (0 : ℝ) • e₀) = 1; rw [zero_smul, add_zero]
    exact B.one_of_mem_closedBall (mem_closedBall_self hr.le)
  have hγ2r : γ (2 * r) = 0 := B.zero_of_le_dist <| by
    have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      he0_norm, mul_one]
  linarith

private lemma exists_pos_div_and_zeroMean {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ u : SobolevH10Vec Ω,
      0 < ‖sobolevDivH10L u‖ ∧ sobolevDivH10L u ∈ l2ZeroMeanSubmodule Ω := by
  obtain ⟨u, hu⟩ := exists_sobolevH10VecToHDiv0L_norm_div_pos hd hne
  have hmem := HDiv0.div_mem_l2ZeroMeanSubmodule hb.measure_lt_top (sobolevH10VecToHDiv0L u)
  rw [div_sobolevH10VecToHDiv0L] at hu hmem; exact ⟨u, hu, hmem⟩

/-- The open planar unit square `(0, 1)² ⊆ ℝ²`. -/
def planarUnitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo (0 : ℝ) 1,
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)⟩

@[simp]
theorem mem_planarUnitSquareOpens_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ planarUnitSquareOpens ↔ ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1 := by
  simp [planarUnitSquareOpens]

/-- The open planar unit disk `B(0, 1) ⊆ ℝ²`. -/
def planarUnitBallOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩

private lemma isBounded_planarUnitSquareOpens :
    IsBounded (planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset fun x hx ↦ ?_
  rw [mem_ball_zero_iff]; refine (sq_lt_sq₀ (norm_nonneg x) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h0 : x 0 ∈ Ioo (0 : ℝ) 1 := mem_iInter.mp hx 0
  have h1 : x 1 ∈ Ioo (0 : ℝ) 1 := mem_iInter.mp hx 1
  have hs0 : ‖x 0‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [h0.1, h0.2]
  have hs1 : ‖x 1‖ ^ 2 < 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [h1.1, h1.2]
  linarith

/-- **Joint benchmark witnesses on `(0, 1)² ⊆ ℝ²`**: strict inclusion `H_0(div) ⊊ H(div)`,
nontrivial zero-mean divergence in `H_0(div)`, and smooth whole-space test characterization. -/
theorem hDiv_witnesses_planarUnitSquare :
    hDiv0Submodule volume planarUnitSquareOpens < ⊤ ∧
      (∃ u : SobolevH10Vec planarUnitSquareOpens,
        0 < ‖sobolevDivH10L u‖ ∧ sobolevDivH10L u ∈ l2ZeroMeanSubmodule planarUnitSquareOpens) ∧
      (∀ J : HDiv volume planarUnitSquareOpens, J ∈ hDiv0Submodule volume planarUnitSquareOpens ↔
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ),
          (∫ x in (planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
              ⟪HDiv.field J x, _root_.gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) +
            ∫ x in (planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))),
              HDiv.div J x * φ x = 0) :=
  have hne : (planarUnitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)), mem_iInter.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  ⟨hDiv0Submodule_lt_top (Nat.zero_lt_succ 1) hne isBounded_planarUnitSquareOpens,
    exists_pos_div_and_zeroMean (Nat.zero_lt_succ 1) hne isBounded_planarUnitSquareOpens,
    HDiv.mem_hDiv0Submodule_iff_forall_topTest_of_convex (Nat.zero_lt_succ 1)
      (convex_iInter fun i ↦
        (convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj i).toLinearMap)
      isBounded_planarUnitSquareOpens⟩

/-- **Joint benchmark witnesses on `B(0, 1) ⊆ ℝ²`**: strict inclusion `H_0(div) ⊊ H(div)` and
nontrivial zero-mean divergence in `H_0(div)`. -/
theorem hDiv_witnesses_planarUnitBall :
    hDiv0Submodule volume planarUnitBallOpens < ⊤ ∧
      ∃ u : SobolevH10Vec planarUnitBallOpens,
        0 < ‖sobolevDivH10L u‖ ∧ sobolevDivH10L u ∈ l2ZeroMeanSubmodule planarUnitBallOpens :=
  ⟨hDiv0Submodule_lt_top (Nat.zero_lt_succ 1) ⟨0, mem_ball_self zero_lt_one⟩ isBounded_ball,
    exists_pos_div_and_zeroMean (Nat.zero_lt_succ 1) ⟨0, mem_ball_self zero_lt_one⟩ isBounded_ball⟩
end Witnesses
end SobolevDiv
