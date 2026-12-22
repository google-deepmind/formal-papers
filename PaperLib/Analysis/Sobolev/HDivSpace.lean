module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic

import PaperLib.Analysis.Approximation.ShallowNetwork.Sobolev
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Divergence Spaces $H(\mathrm{div}; \Omega)$ and Lipschitz Gauss--Green Trace Identities

This module develops the Hilbert Sobolev divergence space $H(\mathrm{div}; \Omega)$ over upstream
distributional weak divergence `TauCeti.HasWeakDivergenceOn`, its continuous embedding from
vector-valued $H^1(\Omega; \mathbb{R}^d)$, normal boundary traces, Sobolev Green's divergence
formula on bounded Lipschitz domains, and universal sharp lower bounds on boundary-trace and
Poincaré--Friedrichs constants:

1. **The Hilbert space `MeasureTheory.HDiv μ Ω`**: defined as the norm-closed graph submodule
   `MeasureTheory.hdivSubmodule μ Ω` inside
   `WithLp 2 (Lp E 2 (μ.restrict Ω) × Lp ℝ 2 (μ.restrict Ω))` with continuous linear projections
   `HDiv.valueL` and `HDiv.divergenceL`, orthogonal squared-norm identity
   `‖w‖² = ‖HDiv.value w‖² + ‖HDiv.divergence w‖²`, `HDiv.ext_value`, bridge
   `HDiv.hasWeakDivergenceOn` to `TauCeti.HasWeakDivergenceOn`, and constructor `HDiv.mk`.
2. **Embedding `H¹(Ω; ℝ^d) → H(div; Ω)` and dimension norm bound**: `HDiv.ofSobolevH1VecL` embeds
   `TauCeti.PDE.SobolevH1Vec Ω` continuously into `HDiv volume Ω` with weak divergence
   `TauCeti.PDE.sobolevDivL`, Cauchy--Schwarz bound `‖sobolevDivL u‖² ≤ d * ‖sobolevGradL u‖²`, and
   `‖ofSobolevH1VecL u‖² ≤ d * ‖u‖²` (`0 < d`).
3. **Normal boundary trace & Sobolev Green's divergence identity**: on bounded Lipschitz domains
   `Ω ⊆ ℝ^d` (`0 < d`), `HDiv.normalFrontierTraceL` pairs `TauCeti.PDE.vecFrontierTraceEuclidL`
   pointwise with `TauCeti.outerNormalBorel` and satisfies Green's divergence identity
   `∫_Ω (div u) v + ∫_Ω ⟪u, ∇v⟫ = ∫_{∂Ω} (u · ν) (tr v) dσ_Ω` for `u ∈ H¹(Ω; ℝ^d)` and
   `v ∈ W^{1,2}(Ω)`.
4. **Universal lower bounds on trace & Poincaré--Friedrichs constants**: on nonempty bounded
   Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`), any trace bound `‖tr u‖² ≤ C * ‖u‖²` forces `1 ≤ C`
   (`HDiv.one_le_frontierTrace_sq_const`), and any `‖u‖² ≤ C * (‖tr u‖² + ‖∇u‖²)` forces `1 < C`
   (`HDiv.one_lt_poincare_trace_sq_const`).
5. **Concrete witnesses on the planar unit disk**: explicit radial dilation and divergence-free
   rotational fields in `HDiv` on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`.

## Main declarations

* `MeasureTheory.hdivSubmodule`, `MeasureTheory.mem_hdivSubmodule_iff`,
  `MeasureTheory.isClosed_hdivSubmodule`, `MeasureTheory.HDiv`, `MeasureTheory.HDiv.valueL`,
  `MeasureTheory.HDiv.value`, `MeasureTheory.HDiv.divergenceL`, `MeasureTheory.HDiv.divergence`,
  `MeasureTheory.HDiv.norm_sq_eq`, `MeasureTheory.HDiv.inner_eq`, `MeasureTheory.HDiv.ext`,
  `MeasureTheory.HDiv.ext_value`, `MeasureTheory.HDiv.hasWeakDivergenceOn`, `MeasureTheory.HDiv.mk`.
* `MeasureTheory.HDiv.ofSobolevH1VecL`, `MeasureTheory.HDiv.divergence_ofSobolevH1VecL`,
  `MeasureTheory.HDiv.value_ofSobolevH1VecL_ae`, `MeasureTheory.HDiv.norm_value_ofSobolevH1VecL_sq`,
  `MeasureTheory.HDiv.norm_ofSobolevH1VecL_sq`, `MeasureTheory.HDiv.norm_sobolevDivL_sq_le`,
  `MeasureTheory.HDiv.norm_ofSobolevH1VecL_sq_le_of_pos`.
* `MeasureTheory.HDiv.normalFrontierTraceL`, `MeasureTheory.HDiv.normalFrontierTraceL_ae_eq`,
  `MeasureTheory.HDiv.normalFrontierTraceL_ae_eq_of_continuousOn`,
  `MeasureTheory.HDiv.norm_normalFrontierTraceL_le`,
  `MeasureTheory.HDiv.integral_sobolevDivL_mul_add_inner_eq_boundary`.
* `MeasureTheory.HDiv.one_le_frontierTrace_sq_const`,
  `MeasureTheory.HDiv.one_lt_poincare_trace_sq_const`.
* `MeasureTheory.HDiv.unitBallDilation`, `MeasureTheory.HDiv.unitBallRotation`,
  `MeasureTheory.HDiv.unitBallDilation_witness`, `MeasureTheory.HDiv.unitBallRotation_witness`.

## References

* Lingfeng Li, Xue-cheng Tai, Jiang Yang, Quanhui Zhu, *Priori Error Estimate of Deep Mixed
  Residual Method for Elliptic PDEs*, arXiv:2206.07474 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace MeasureTheory

open Bornology Filter Function Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. The Hilbert Space `HDiv μ Ω` -/

section HDivSpace

section GeneralHDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

private abbrev HDivJetLp (μ : Measure E) (Ω : Opens E) :=
  WithLp 2 (Lp E 2 (μ.restrict Ω) × Lp ℝ 2 (μ.restrict Ω))

private def hdivTestFunctional (μ : Measure E) [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) : HDivJetLp μ Ω →L[ℝ] ℝ :=
  (innerSL ℝ (TauCeti.gradientTestFunctionLp (mu := μ) 2 φ)).comp
      (WithLp.fstL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))) +
    (innerSL ℝ (TauCeti.testFunctionLp (mu := μ) 2 φ)).comp
      (WithLp.sndL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω)))

private lemma hdivTestFunctional_apply (μ : Measure E) [OpensMeasurableSpace E]
    [IsLocallyFiniteMeasure μ] (Ω : Opens E) (φ : 𝓓(Ω, ℝ)) (p : HDivJetLp μ Ω) :
    hdivTestFunctional μ Ω φ p =
      (∫ x in (Ω : Set E), ⟪∇ (φ : E → ℝ) x, p.fst x⟫_ℝ ∂μ) +
        (∫ x in (Ω : Set E), (φ : E → ℝ) x * p.snd x ∂μ) := by
  change ⟪TauCeti.gradientTestFunctionLp (mu := μ) 2 φ, p.fst⟫_ℝ +
      ⟪TauCeti.testFunctionLp (mu := μ) 2 φ, p.snd⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
    rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
    rw [hx]; simp [mul_comm]

/-- The weak-divergence graph submodule of `WithLp 2 (L²(Ω; E) × L²(Ω; ℝ))`, consisting of all
pairs `(u, g)` satisfying the distributional divergence pairing against every `φ : 𝓓(Ω, ℝ)`. -/
def hdivSubmodule (μ : Measure E) [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    (Ω : Opens E) : Submodule ℝ (WithLp 2 (Lp E 2 (μ.restrict Ω) × Lp ℝ 2 (μ.restrict Ω))) :=
  ⨅ φ : 𝓓(Ω, ℝ), LinearMap.ker (hdivTestFunctional μ Ω φ).toLinearMap

@[simp]
theorem mem_hdivSubmodule_iff {μ : Measure E} [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    {Ω : Opens E} {p : WithLp 2 (Lp E 2 (μ.restrict Ω) × Lp ℝ 2 (μ.restrict Ω))} :
    p ∈ hdivSubmodule μ Ω ↔
      ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), ⟪∇ (φ : E → ℝ) x, p.fst x⟫_ℝ ∂μ =
        -∫ x in (Ω : Set E), (φ : E → ℝ) x * p.snd x ∂μ := by
  rw [hdivSubmodule, Submodule.mem_iInf]
  refine forall_congr' fun φ ↦ ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hdivTestFunctional_apply,
    add_eq_zero_iff_eq_neg]

/-- The weak-divergence graph submodule `hdivSubmodule μ Ω` is norm-closed. -/
theorem isClosed_hdivSubmodule (μ : Measure E) [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    (Ω : Opens E) :
    IsClosed (hdivSubmodule μ Ω :
      Set (WithLp 2 (Lp E 2 (μ.restrict Ω) × Lp ℝ 2 (μ.restrict Ω)))) := by
  rw [hdivSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun φ ↦ (hdivTestFunctional μ Ω φ).isClosed_ker

/-- The Sobolev divergence space $H(\mathrm{div}; \Omega)$ of square-integrable vector fields on
`Ω` possessing a square-integrable weak divergence, equipped with its natural Hilbert graph norm
`‖w‖² = ‖u‖_{L²(Ω)}² + ‖div u‖_{L²(Ω)}²`. -/
def HDiv (μ : Measure E) [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] (Ω : Opens E) :
    Type _ :=
  hdivSubmodule μ Ω

namespace HDiv

variable {μ : Measure E} [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] {Ω : Opens E}

/-- Normed additive group structure on `HDiv μ Ω` inherited from `hdivSubmodule μ Ω`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HDiv μ Ω) :=
  inferInstanceAs (NormedAddCommGroup (hdivSubmodule μ Ω))

/-- Real Hilbert inner product structure on `HDiv μ Ω` inherited from `hdivSubmodule μ Ω`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (HDiv μ Ω) :=
  inferInstanceAs (InnerProductSpace ℝ (hdivSubmodule μ Ω))

/-- Completeness of `HDiv μ Ω` as a closed subspace of the Hilbert product space. -/
instance instCompleteSpace : CompleteSpace (HDiv μ Ω) :=
  (isClosed_hdivSubmodule μ Ω).completeSpace_coe

/-- Continuous linear projection from `HDiv μ Ω` onto its `L²(Ω; E)` vector-field component. -/
def valueL : HDiv μ Ω →L[ℝ] Lp E 2 (μ.restrict Ω) :=
  (WithLp.fstL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).comp
    (hdivSubmodule μ Ω).subtypeL

/-- The `L²(Ω; E)` vector-field component of an element of `HDiv μ Ω`. -/
def value (w : HDiv μ Ω) : Lp E 2 (μ.restrict Ω) :=
  valueL w

/-- Definitional equation for `HDiv.value`. -/
theorem value_def (w : HDiv μ Ω) : value w = valueL w := by rfl

@[simp]
theorem valueL_apply (w : HDiv μ Ω) : valueL w = value w := by rfl

@[simp]
theorem value_zero : value (0 : HDiv μ Ω) = 0 := map_zero valueL

@[simp]
theorem value_add (w₁ w₂ : HDiv μ Ω) : value (w₁ + w₂) = value w₁ + value w₂ :=
  map_add valueL w₁ w₂

@[simp]
theorem value_sub (w₁ w₂ : HDiv μ Ω) : value (w₁ - w₂) = value w₁ - value w₂ :=
  map_sub valueL w₁ w₂

@[simp]
theorem value_neg (w : HDiv μ Ω) : value (-w) = -value w := map_neg valueL w

@[simp]
theorem value_smul (c : ℝ) (w : HDiv μ Ω) : value (c • w) = c • value w :=
  map_smul valueL c w

/-- Continuous linear projection from `HDiv μ Ω` onto its `L²(Ω; ℝ)` weak-divergence component. -/
def divergenceL : HDiv μ Ω →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  (WithLp.sndL 2 ℝ (Lp E 2 (μ.restrict Ω)) (Lp ℝ 2 (μ.restrict Ω))).comp
    (hdivSubmodule μ Ω).subtypeL

/-- The `L²(Ω; ℝ)` weak-divergence component of an element of `HDiv μ Ω`. -/
def divergence (w : HDiv μ Ω) : Lp ℝ 2 (μ.restrict Ω) :=
  divergenceL w

/-- Definitional equation for `HDiv.divergence`. -/
theorem divergence_def (w : HDiv μ Ω) : divergence w = divergenceL w := by rfl

@[simp]
theorem divergenceL_apply (w : HDiv μ Ω) : divergenceL w = divergence w := by rfl

@[simp]
theorem divergence_zero : divergence (0 : HDiv μ Ω) = 0 := map_zero divergenceL

@[simp]
theorem divergence_add (w₁ w₂ : HDiv μ Ω) :
    divergence (w₁ + w₂) = divergence w₁ + divergence w₂ :=
  map_add divergenceL w₁ w₂

@[simp]
theorem divergence_sub (w₁ w₂ : HDiv μ Ω) :
    divergence (w₁ - w₂) = divergence w₁ - divergence w₂ :=
  map_sub divergenceL w₁ w₂

@[simp]
theorem divergence_neg (w : HDiv μ Ω) : divergence (-w) = -divergence w :=
  map_neg divergenceL w

@[simp]
theorem divergence_smul (c : ℝ) (w : HDiv μ Ω) : divergence (c • w) = c • divergence w :=
  map_smul divergenceL c w

/-- Orthogonal graph-norm identity `‖w‖² = ‖HDiv.value w‖² + ‖HDiv.divergence w‖²`. -/
theorem norm_sq_eq (w : HDiv μ Ω) : ‖w‖ ^ 2 = ‖value w‖ ^ 2 + ‖divergence w‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 w.val

/-- Inner product decomposition on `HDiv μ Ω`:
`⟪w₁, w₂⟫_ℝ = ⟪HDiv.value w₁, HDiv.value w₂⟫_ℝ + ⟪HDiv.divergence w₁, HDiv.divergence w₂⟫_ℝ`. -/
theorem inner_eq (w₁ w₂ : HDiv μ Ω) :
    ⟪w₁, w₂⟫_ℝ = ⟪value w₁, value w₂⟫_ℝ + ⟪divergence w₁, divergence w₂⟫_ℝ :=
  WithLp.prod_inner_apply w₁.val w₂.val

/-- The `L²` norm of `HDiv.value w` is bounded by `‖w‖`. -/
theorem norm_value_le (w : HDiv μ Ω) : ‖value w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq]; linarith [sq_nonneg ‖divergence w‖]) (norm_nonneg w)

/-- The `L²` norm of `HDiv.divergence w` is bounded by `‖w‖`. -/
theorem norm_divergence_le (w : HDiv μ Ω) : ‖divergence w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq]; linarith [sq_nonneg ‖value w‖]) (norm_nonneg w)

/-- Two elements of `HDiv μ Ω` are equal iff both their `value` and `divergence` agree. -/
@[ext]
theorem ext {w₁ w₂ : HDiv μ Ω} (hv : value w₁ = value w₂) (hd : divergence w₁ = divergence w₂) :
    w₁ = w₂ :=
  Subtype.ext <| (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective <| Prod.ext hv hd

omit [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] in
private lemma setIntegral_inner_gradient_eq_integral (φ : 𝓓(Ω, ℝ)) (u : E → E) :
    ∫ x in (Ω : Set E), ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ = ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [gradient, fderiv_of_notMem_tsupport ℝ fun hmem ↦ hx (φ.tsupport_subset hmem)]

omit [CompleteSpace E] [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ] in
private lemma setIntegral_testMul_eq_integral (φ : 𝓓(Ω, ℝ)) (g : E → ℝ) :
    ∫ x in (Ω : Set E), (φ : E → ℝ) x * g x ∂μ = ∫ x, (φ : E → ℝ) x * g x ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem), zero_mul]

/-- Every element `w : HDiv μ Ω` satisfies
`TauCeti.HasWeakDivergenceOn μ Ω (HDiv.value w) (HDiv.divergence w)`. -/
theorem hasWeakDivergenceOn (w : HDiv μ Ω) :
    TauCeti.HasWeakDivergenceOn μ Ω (value w) (divergence w) :=
  TauCeti.hasWeakDivergenceOn_iff.mpr
    ⟨Lp.locallyIntegrableOn (value w) one_le_two,
      Lp.locallyIntegrableOn (divergence w) one_le_two, fun φ ↦ by
        have hcomm : ∫ x, ⟪value w x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ =
            ∫ x, ⟪∇ (φ : E → ℝ) x, value w x⟫_ℝ ∂μ :=
          integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
        exact hcomm.trans <|
          (setIntegral_inner_gradient_eq_integral φ (value w)).symm.trans
            (((mem_hdivSubmodule_iff.mp w.property) φ).trans
              (congrArg Neg.neg (setIntegral_testMul_eq_integral φ (divergence w))))⟩

/-- Construct an element of `HDiv μ Ω` from `u : Lp E 2 (μ.restrict Ω)` and
`g : Lp ℝ 2 (μ.restrict Ω)` witnessing `TauCeti.HasWeakDivergenceOn μ Ω u g`. -/
def mk (u : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : TauCeti.HasWeakDivergenceOn μ Ω u g) :
    HDiv μ Ω :=
  ⟨WithLp.toLp 2 (u, g), mem_hdivSubmodule_iff.mpr fun φ ↦ by
    have hcomm : ∫ x, ⟪∇ (φ : E → ℝ) x, u x⟫_ℝ ∂μ =
        ∫ x, ⟪u x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ :=
      integral_congr_ae (.of_forall fun _ ↦ real_inner_comm _ _)
    exact (setIntegral_inner_gradient_eq_integral φ u).trans <|
      hcomm.trans <|
        (h.integral_inner_gradient_eq_neg_integral_mul φ).trans
          (congrArg Neg.neg (setIntegral_testMul_eq_integral φ g).symm)⟩

@[simp]
theorem value_mk (u : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : TauCeti.HasWeakDivergenceOn μ Ω u g) : value (mk u g h) = u := by rfl

@[simp]
theorem divergence_mk (u : Lp E 2 (μ.restrict Ω)) (g : Lp ℝ 2 (μ.restrict Ω))
    (h : TauCeti.HasWeakDivergenceOn μ Ω u g) : divergence (mk u g h) = g := by rfl

end HDiv

end GeneralHDiv

namespace HDiv

/-- **Value extensionality on `HDiv μ Ω`**: on a finite-dimensional Borel inner product space,
two elements of `HDiv μ Ω` with equal `value` components are equal (weak divergence is uniquely
determined in `L²(Ω)`). -/
theorem ext_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsLocallyFiniteMeasure μ] {Ω : Opens E} {w₁ w₂ : HDiv μ Ω} (hv : value w₁ = value w₂) :
    w₁ = w₂ := by
  refine ext hv (Lp.ext ?_)
  have h₁ : TauCeti.HasWeakDivergenceOn μ Ω (value w₂) (divergence w₁) := by
    rw [← hv]; exact hasWeakDivergenceOn w₁
  exact h₁.ae_eq (hasWeakDivergenceOn w₂)

end HDiv

end HDivSpace

/-! ### 2. Embedding `SobolevH1Vec Ω →L[ℝ] HDiv volume Ω` and Dimension Norm Bound -/

namespace HDiv

section SobolevEmbedding

private lemma euclid_finsetSum_apply {d : ℕ} (s : Finset (Fin d))
    (g : Fin d → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma inner_single_one_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪v, EuclideanSpace.single i 1⟫_ℝ = v i := by
  rw [PiLp.inner_apply]
  have h : ∀ k : Fin d, inner ℝ (v k)
      ((EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) k) =
      if k = i then v i else 0 := fun k ↦ by by_cases hk : k = i <;> simp [hk]
  simp_rw [h]; rw [Finset.sum_ite_eq' Finset.univ i]; simp

private def euclidSingleCLM {d : ℕ} (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

private def vecLpAssembleL {α : Type*} [MeasurableSpace α] {d : ℕ} (ν : Measure α) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 ν) →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 ν :=
  ∑ i : Fin d, ((euclidSingleCLM i).compLpL 2 ν).comp
    (PiLp.proj 2 (fun _ : Fin d ↦ Lp ℝ 2 ν) i)

private lemma vecLpAssembleL_coord_ae {α : Type*} [MeasurableSpace α] {d : ℕ} (ν : Measure α)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 ν)) :
    ∀ᵐ x ∂ν, ∀ i : Fin d, vecLpAssembleL ν f x i = f i x := by
  have happly : vecLpAssembleL ν f = ∑ j : Fin d, (euclidSingleCLM j).compLpL 2 ν (f j) := by
    simp only [vecLpAssembleL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin d ↦ (euclidSingleCLM j).compLpL 2 ν (f j)),
    ae_all_iff.2 fun j : Fin d ↦ (euclidSingleCLM j).coeFn_compLpL (f j)] with x hsum hcomp i
  rw [happly, hsum, euclid_finsetSum_apply]
  have hterm : ∀ j : Fin d,
      ((euclidSingleCLM j).compLpL 2 ν (f j)) x i = if j = i then f j x else 0 := fun j ↦ by
    rw [hcomp j]
    change (f j x • EuclideanSpace.single j (1 : ℝ)) i = _
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hterm]; simp

private lemma norm_vecLpAssembleL_sq {α : Type*} [MeasurableSpace α] {d : ℕ} (ν : Measure α)
    (f : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 ν)) :
    ‖vecLpAssembleL ν f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (vecLpAssembleL ν f), PiLp.norm_sq_eq_of_L2]
  have hterm (i : Fin d) : ‖f i‖ ^ 2 = ∫ x, ‖f i x‖ ^ 2 ∂ν :=
    (Lp.integral_norm_sq_eq_norm_sq (f i)).symm
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun i _ ↦ (Lp.memLp (f i)).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [vecLpAssembleL_coord_ae ν f] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hx i]

private lemma sobolevH1Vec_mem_hdivSubmodule {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.PDE.SobolevH1Vec Ω) :
    WithLp.toLp 2
      (vecLpAssembleL (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (TauCeti.PDE.sobolevH1VecValueL u),
       TauCeti.PDE.sobolevDivL u) ∈ hdivSubmodule volume Ω := by
  rw [mem_hdivSubmodule_iff]; intro φ
  let X := EuclideanSpace ℝ (Fin d)
  let ν := volume.restrict (Ω : Set X)
  have hl : ∫ x in (Ω : Set X),
      ⟪∇ (φ : X → ℝ) x, vecLpAssembleL ν (TauCeti.PDE.sobolevH1VecValueL u) x⟫_ℝ =
      ∑ i : Fin d, ∫ x, lineDeriv ℝ (φ : X → ℝ) x (EuclideanSpace.single i 1) •
        TauCeti.W1p.value (u i) x := by
    have hsum_int : ∀ i : Fin d, Integrable
        (fun x ↦ lineDeriv ℝ (φ : X → ℝ) x (EuclideanSpace.single i 1) •
          TauCeti.W1p.value (u i) x) volume := fun i ↦
      TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn
        (Lp.locallyIntegrableOn (TauCeti.W1p.value (u i)) one_le_two) φ
        (EuclideanSpace.single i 1)
    have hset1 : (∑ i : Fin d, ∫ x, lineDeriv ℝ (φ : X → ℝ) x (EuclideanSpace.single i 1) •
          TauCeti.W1p.value (u i) x) =
        ∑ i : Fin d, ∫ x in (Ω : Set X), lineDeriv ℝ (φ : X → ℝ) x (EuclideanSpace.single i 1) •
          TauCeti.W1p.value (u i) x :=
      Finset.sum_congr rfl fun i _ ↦
        (TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ _).symm
    rw [hset1, ← integral_finsetSum Finset.univ fun i _ ↦ (hsum_int i).integrableOn]
    refine integral_congr_ae ?_
    filter_upwards [vecLpAssembleL_coord_ae ν (TauCeti.PDE.sobolevH1VecValueL u)] with x hx
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hline : lineDeriv ℝ (φ : X → ℝ) x (EuclideanSpace.single i 1) = ∇ (φ : X → ℝ) x i := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, ← toDual_gradient,
        InnerProductSpace.toDual_apply_apply, inner_single_one_right]
    rw [hline, hx i, TauCeti.PDE.sobolevH1VecValueL_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial, mul_comm]
  have hr : ∫ x in (Ω : Set X), (φ : X → ℝ) x * TauCeti.PDE.sobolevDivL u x =
      ∑ i : Fin d, ∫ x, (φ : X → ℝ) x •
        ⟪TauCeti.W1p.gradient (u i) x, EuclideanSpace.single i 1⟫_ℝ := by
    have hgrad_int : ∀ i : Fin d, Integrable
        (fun x ↦ (φ : X → ℝ) x •
          ⟪TauCeti.W1p.gradient (u i) x, EuclideanSpace.single i 1⟫_ℝ) volume := fun i ↦
      φ.integrable_smul <|
        ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn_comp
          (TauCeti.W1p.locallyIntegrableOn_gradient (u i))).congr
          (.of_forall fun _ ↦ real_inner_comm _ _)
    have hset2 : (∑ i : Fin d, ∫ x, (φ : X → ℝ) x •
          ⟪TauCeti.W1p.gradient (u i) x, EuclideanSpace.single i 1⟫_ℝ) =
        ∑ i : Fin d, ∫ x in (Ω : Set X), (φ : X → ℝ) x •
          ⟪TauCeti.W1p.gradient (u i) x, EuclideanSpace.single i 1⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ (TauCeti.setIntegral_smul_eq_integral_smul φ).symm
    rw [hset2, ← integral_finsetSum Finset.univ fun i _ ↦ (hgrad_int i).integrableOn,
      TauCeti.PDE.sobolevDivL_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin d ↦ TauCeti.PDE.w1pPartialDerivL i (u i)),
      ae_all_iff.2 fun i : Fin d ↦ TauCeti.PDE.w1pPartialDerivL_apply_ae i (u i)] with x hsum hp
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i, smul_eq_mul]
  rw [WithLp.toLp_fst, WithLp.toLp_snd, hl, hr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [innerSL_apply_apply] using
    ((TauCeti.W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn
      (EuclideanSpace.single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- Continuous linear embedding `H¹(Ω; ℝ^d) →L[ℝ] H(div; Ω)` sending `u` to its `L²` value and
weak divergence `TauCeti.PDE.sobolevDivL u`. -/
def ofSobolevH1VecL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] HDiv volume Ω :=
  let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let ambL : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] HDivJetLp volume Ω :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 ν)
      (Lp ℝ 2 ν)).symm.toContinuousLinearMap.comp
      (((vecLpAssembleL ν).comp TauCeti.PDE.sobolevH1VecValueL).prod TauCeti.PDE.sobolevDivL)
  ambL.codRestrict (hdivSubmodule volume Ω) sobolevH1Vec_mem_hdivSubmodule

@[simp]
theorem divergence_ofSobolevH1VecL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    divergence (ofSobolevH1VecL u) = TauCeti.PDE.sobolevDivL u := by rfl

/-- Almost everywhere on `Ω`, the `i`-th coordinate of `HDiv.value (ofSobolevH1VecL u)` agrees with
`TauCeti.PDE.sobolevH1VecValueL u i`. -/
theorem value_ofSobolevH1VecL_ae {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin d, value (ofSobolevH1VecL u) x i = TauCeti.PDE.sobolevH1VecValueL u i x :=
  vecLpAssembleL_coord_ae _ (TauCeti.PDE.sobolevH1VecValueL u)

/-- The `L²` norm of `HDiv.value (ofSobolevH1VecL u)` equals `‖sobolevH1VecValueL u‖`. -/
theorem norm_value_ofSobolevH1VecL_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖value (ofSobolevH1VecL u)‖ ^ 2 = ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2 :=
  norm_vecLpAssembleL_sq _ (TauCeti.PDE.sobolevH1VecValueL u)

/-- Exact squared `H(div; Ω)` norm of an embedded `H¹` vector field:
`‖ofSobolevH1VecL u‖² = ‖sobolevH1VecValueL u‖² + ‖sobolevDivL u‖²`. -/
theorem norm_ofSobolevH1VecL_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖ofSobolevH1VecL u‖ ^ 2 =
      ‖TauCeti.PDE.sobolevH1VecValueL u‖ ^ 2 + ‖TauCeti.PDE.sobolevDivL u‖ ^ 2 := by
  rw [norm_sq_eq, norm_value_ofSobolevH1VecL_sq, divergence_ofSobolevH1VecL]

/-- Cauchy--Schwarz dimension bound on weak divergence:
`‖sobolevDivL u‖² ≤ d * ‖sobolevGradL u‖²` for all `u ∈ H¹(Ω; ℝ^d)`. -/
theorem norm_sobolevDivL_sq_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖TauCeti.PDE.sobolevDivL u‖ ^ 2 ≤ (d : ℝ) * ‖TauCeti.PDE.sobolevGradL u‖ ^ 2 :=
  (TauCeti.PDE.norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u).trans <|
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        (TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL u) 2)
      (Nat.cast_nonneg d)

/-- In positive ambient dimension `0 < d`, the embedding `H¹(Ω; ℝ^d) → H(div; Ω)` satisfies
`‖ofSobolevH1VecL u‖² ≤ d * ‖u‖²`. -/
theorem norm_ofSobolevH1VecL_sq_le_of_pos {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖ofSobolevH1VecL u‖ ^ 2 ≤ (d : ℝ) * ‖u‖ ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [norm_ofSobolevH1VecL_sq, TauCeti.PDE.norm_sobolevH1Vec_sq_eq, mul_add]
  exact add_le_add
    (by nlinarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL u‖]) (norm_sobolevDivL_sq_le u)

end SobolevEmbedding

/-! ### 3. Normal Boundary Trace and Sobolev Green's Divergence Formula -/

section NormalTraceAndGaussGreen

private lemma norm_outerNormalBorel_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s : Set E) (y : E) :
    ‖TauCeti.outerNormalBorel volume (⊤ : Opens E) s y‖ ≤ 1 := by
  by_cases hy : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens E) s
  · rw [TauCeti.outerNormalBorel_of_mem hy, TauCeti.norm_outerNormal hy]
  · rw [TauCeti.outerNormalBorel_of_notMem hy, norm_zero]; exact zero_le_one

private lemma memLp_inner_outerNormalBorel {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : Lp (EuclideanSpace ℝ (Fin d)) 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    MemLp (fun y ↦ ⟪W y, TauCeti.outerNormalBorel volume (⊤ : Opens _) Ω y⟫_ℝ)
      2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine (Lp.memLp W).norm.mono' ((Lp.aestronglyMeasurable W).inner
    TauCeti.measurable_outerNormalBorel.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  exact (norm_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left (norm_outerNormalBorel_le_one Ω y) (norm_nonneg _)).trans_eq
      (mul_one _)

private def normalDotSurfaceVecL {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  LinearMap.mkContinuous
    { toFun := fun W ↦ (memLp_inner_outerNormalBorel Ω W).toLp _
      map_add' := fun W₁ W₂ ↦ by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add W₁ W₂] with y hy
        simp only [hy, Pi.add_apply, inner_add_left]
      map_smul' := fun c W ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c W] with y hy
        simp only [hy, Pi.smul_apply, real_inner_smul_left, smul_eq_mul] }
    1 fun W ↦ by
      rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_inner_outerNormalBorel Ω W).coeFn_toLp] with y hy
      change ‖(memLp_inner_outerNormalBorel Ω W).toLp _ y‖ ≤ ‖W y‖
      rw [hy]
      exact (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (norm_outerNormalBorel_le_one Ω y) (norm_nonneg _)).trans_eq
          (mul_one _)

private def normalDotSurfaceL {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  (normalDotSurfaceVecL Ω).comp (vecLpAssembleL (TauCeti.PDE.euclideanSurfaceMeasure Ω))

/-- Continuous linear normal boundary trace operator
`γ_ν : H¹(Ω; ℝ^d) →L[ℝ] L²(∂Ω, σ_∂)` on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), taking
the inner product of `TauCeti.PDE.vecFrontierTraceEuclidL` with `TauCeti.outerNormalBorel`. -/
def normalFrontierTraceL {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (normalDotSurfaceL (Ω : Set (EuclideanSpace ℝ (Fin d)))).comp
    (TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ)

/-- Almost everywhere with respect to `euclideanSurfaceMeasure Ω`, `normalFrontierTraceL` equals
`∑ i, outerNormalBorel y i * vecFrontierTraceEuclidL u i y`. -/
theorem normalFrontierTraceL_ae_eq {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      normalFrontierTraceL hd hΩ u y =
        ∑ i : Fin d,
          TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω : Set (EuclideanSpace ℝ (Fin d))) y i *
            TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ u i y := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ωs
  let g := TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ u
  let W := vecLpAssembleL σ g
  filter_upwards [(memLp_inner_outerNormalBorel Ωs W).coeFn_toLp,
    vecLpAssembleL_coord_ae σ g] with y hy hcoord
  change (memLp_inner_outerNormalBorel Ωs W).toLp _ y = _
  rw [hy, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]; simp [g, Ωs]

/-- If `u ∈ H¹(Ω; ℝ^d)` agrees a.e. on `Ω` with a vector field `Φ` continuous on `closure Ω`, then
`normalFrontierTraceL hd hΩ u` agrees `euclideanSurfaceMeasure`-a.e. with
`y ↦ ⟪Φ y, outerNormalBorel volume ⊤ Ω y⟫_ℝ`. -/
theorem normalFrontierTraceL_ae_eq_of_continuousOn {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : TauCeti.PDE.SobolevH1Vec Ω}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hΦ : ContinuousOn Φ (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : value (ofSobolevH1VecL u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] Φ) :
    normalFrontierTraceL hd hΩ u =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ ⟪Φ y,
        TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω : Set (EuclideanSpace ℝ (Fin d))) y⟫_ℝ := by
  have htr_coord : ∀ i : Fin d,
      TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ u i =ᵐ[
        TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun y ↦ Φ y i := fun i ↦ by
    rw [TauCeti.PDE.vecFrontierTraceEuclidL_apply]
    refine TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      ((PiLp.continuous_apply 2 _ i).continuousOn.comp hΦ (mapsTo_univ _ _)) ?_
    filter_upwards [value_ofSobolevH1VecL_ae u, hu] with x hx1 hx2
    have hxi := hx1 i
    rw [TauCeti.PDE.sobolevH1VecValueL_apply] at hxi
    rw [← hxi, hx2]
  filter_upwards [normalFrontierTraceL_ae_eq hd hΩ u, ae_all_iff.2 htr_coord] with y hy htr
  rw [hy, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [htr i]; simp

/-- Pointwise contraction of the normal projection yields
`‖normalFrontierTraceL hd hΩ u‖ ≤ ‖vecFrontierTraceEuclidL hd hΩ u‖`. -/
theorem norm_normalFrontierTraceL_le {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖normalFrontierTraceL hd hΩ u‖ ≤ ‖TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ u‖ := by
  let Ωs : Set (EuclideanSpace ℝ (Fin d)) := Ω
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ωs
  let g := TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ u
  let W := vecLpAssembleL σ g
  have hle1 : ‖normalFrontierTraceL hd hΩ u‖ ≤ ‖W‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(memLp_inner_outerNormalBorel Ωs W).coeFn_toLp] with y hy
    change ‖(memLp_inner_outerNormalBorel Ωs W).toLp _ y‖ ≤ ‖W y‖
    rw [hy]
    exact (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (norm_outerNormalBorel_le_one Ωs y) (norm_nonneg _)).trans_eq
        (mul_one _)
  have hsq := norm_vecLpAssembleL_sq σ g
  exact hle1.trans_eq (le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg g))
    (le_of_sq_le_sq hsq.ge (norm_nonneg W)))

private lemma denseRange_scalarRestrictTestFunction {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) := by
  obtain ⟨L, hLD, _⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))) :=
    (Set.isLipschitzDomain_image_iff
      (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv).mp hLD.isLipschitzDomain
  have hd1 := ShallowNetwork.denseRange_restrictL_ofTestFunctionₗ_of_isLipschitzDomain
    (p := 2) (by simp) (isBoundedLipschitzDomain_iff.mp hΩ).1 hLip 1
  have hfun : (fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) =
    (fun ψ ↦ TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) 1
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ)) :=
    funext fun ψ ↦ ((ContinuousLinearMap.ext_iff.mp (TauCeti.Wkp.restrictL_one (le_top : Ω ≤ ⊤))
      _).trans (congrArg (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤))
        (LinearMap.ext_iff.mp TauCeti.Wkp.ofTestFunctionₗ_one ψ))).symm
  rwa [hfun]

private lemma denseRange_vecRestrictTestFunction {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange (fun Φ : Fin d → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      (WithLp.toLp 2 fun i : Fin d ↦
        TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i)) : TauCeti.PDE.SobolevH1Vec Ω)) := by
  have hscalar := denseRange_scalarRestrictTestFunction hd hΩ
  intro u; rw [Metric.mem_closure_iff]; intro ε hε
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcoord : ∀ i : Fin d, ∃ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      dist (u i) (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) < ε / d := fun i ↦ by
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hscalar (u i)) (ε / d) (div_pos hε hd_pos)
    exact ⟨ψ, hdist⟩
  choose Φ hΦ using hcoord
  let v : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2 fun i ↦
    TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i))
  refine ⟨v, ⟨Φ, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg (u - v)) hε.le, PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin d, ‖(u - v) i‖ ^ 2
      < ∑ _i : Fin d, (ε / d) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i _ ↦ by
          rw [PiLp.sub_apply, ← dist_eq_norm]
          exact (sq_lt_sq₀ dist_nonneg (div_pos hε hd_pos).le).mpr (hΦ i)
    _ = d * (ε / d) ^ 2 := by simp
    _ ≤ ε ^ 2 := by
        have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hdiv : d * (ε / d) ^ 2 = ε ^ 2 / d := by field_simp [hd_pos.ne']
        rw [hdiv]; exact div_le_self (sq_nonneg ε) hd1'

private lemma trace_fderiv_testMulVec {d : ℕ}
    (Φ : Fin d → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (V : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ ∑ i : Fin d, (Φ i : EuclideanSpace ℝ (Fin d) → ℝ) z • EuclideanSpace.single i 1
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (fun z ↦ (V : EuclideanSpace ℝ (Fin d) → ℝ) z • F z) x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (∑ i : Fin d, ⟪∇ (Φ i : EuclideanSpace ℝ (Fin d) → ℝ) x, EuclideanSpace.single i 1⟫_ℝ) *
        (V : EuclideanSpace ℝ (Fin d) → ℝ) x +
      ∑ i : Fin d, (Φ i : EuclideanSpace ℝ (Fin d) → ℝ) x *
        ⟪∇ (V : EuclideanSpace ℝ (Fin d) → ℝ) x, EuclideanSpace.single i 1⟫_ℝ := by
  intro F
  let X := EuclideanSpace ℝ (Fin d)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i : Fin d, b i = EuclideanSpace.single i 1 := fun i ↦ by
    simp [b, EuclideanSpace.basisFun_apply]
  have hψ_eq : (fun z : X ↦ (V : X → ℝ) z • F z) =
      fun z : X ↦ ∑ j : Fin d, ((V : X → ℝ) z * (Φ j : X → ℝ) z) • b j := by
    funext z; simp only [F, Finset.smul_sum, smul_smul, hb]
  have hdiff_term : ∀ j : Fin d, HasFDerivAt
      (fun z : X ↦ ((V : X → ℝ) z * (Φ j : X → ℝ) z) • b j)
      (((V : X → ℝ) x • fderiv ℝ (Φ j : X → ℝ) x +
        (Φ j : X → ℝ) x • fderiv ℝ (V : X → ℝ) x).smulRight (b j)) x := fun j ↦
    (((V.contDiff.differentiable (by simp) x).hasFDerivAt).mul
      (((Φ j).contDiff.differentiable (by simp) x).hasFDerivAt)).smul_const (b j)
  have hfderiv : fderiv ℝ (fun z : X ↦ (V : X → ℝ) z • F z) x =
      ∑ j : Fin d, (((V : X → ℝ) x • fderiv ℝ (Φ j : X → ℝ) x +
        (Φ j : X → ℝ) x • fderiv ℝ (V : X → ℝ) x).smulRight (b j)) := by
    rw [hψ_eq]; exact (HasFDerivAt.fun_sum fun j _ ↦ hdiff_term j).fderiv
  rw [hfderiv, LinearMap.trace_eq_sum_inner _ b, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have happly : (∑ j : Fin d, (((V : X → ℝ) x • fderiv ℝ (Φ j : X → ℝ) x +
        (Φ j : X → ℝ) x • fderiv ℝ (V : X → ℝ) x).smulRight (b j))) (b i) =
      ∑ j : Fin d, (((V : X → ℝ) x * fderiv ℝ (Φ j : X → ℝ) x (b i) +
        (Φ j : X → ℝ) x * fderiv ℝ (V : X → ℝ) x (b i)) • b j) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      add_apply, smul_apply, smul_eq_mul]
  change ⟪b i, (∑ j : Fin d, (((V : X → ℝ) x • fderiv ℝ (Φ j : X → ℝ) x +
      (Φ j : X → ℝ) x • fderiv ℝ (V : X → ℝ) x).smulRight (b j))) (b i)⟫_ℝ = _
  rw [happly, inner_sum]
  have horth : ∀ j : Fin d,
      ⟪b i, ((V : X → ℝ) x * fderiv ℝ (Φ j : X → ℝ) x (b i) +
        (Φ j : X → ℝ) x * fderiv ℝ (V : X → ℝ) x (b i)) • b j⟫_ℝ =
      if j = i then (V : X → ℝ) x * fderiv ℝ (Φ j : X → ℝ) x (b i) +
        (Φ j : X → ℝ) x * fderiv ℝ (V : X → ℝ) x (b i) else 0 := fun j ↦ by
    rw [real_inner_smul_right, b.inner_eq_ite]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  simp_rw [horth]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, ← toDual_gradient (f := (Φ i : X → ℝ)),
    ← toDual_gradient (f := (V : X → ℝ)), InnerProductSpace.toDual_apply_apply, hb i]
  ring

private lemma integral_sobolevDivL_mul_add_inner_eq_boundary_of_testFunction {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Φ : Fin d → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))
    (V : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    let u₀ : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2 fun i ↦
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i))
    let v₀ : TauCeti.W1p volume Ω 2 :=
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 V)
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.sobolevDivL u₀ x * TauCeti.W1p.value v₀ x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u₀ i x *
          TauCeti.PDE.w1pPartialDerivL i v₀ x) =
    ∫ y, normalFrontierTraceL hd hΩ u₀ y * TauCeti.PDE.frontierTraceEuclidL hd hΩ v₀ y
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro u₀ v₀
  let X := EuclideanSpace ℝ (Fin d)
  let νΩ := volume.restrict (Ω : Set X)
  let F : X → X := fun x ↦ ∑ i : Fin d, (Φ i : X → ℝ) x • EuclideanSpace.single i 1
  let ψ : X → X := fun x ↦ (V : X → ℝ) x • F x
  have hF_cd : ContDiff ℝ ∞ F := ContDiff.sum fun i _ ↦ (Φ i).contDiff.smul contDiff_const
  have hψ_cd : ContDiff ℝ 1 ψ := (V.contDiff.smul hF_cd).of_le (by simp)
  have hψ_cpt : HasCompactSupport ψ := V.hasCompactSupport.smul_right
  have hv_val : TauCeti.W1p.value v₀ =ᵐ[νΩ] (V : X → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) V
  have hv_grad : ∀ i : Fin d, TauCeti.PDE.w1pPartialDerivL i v₀ =ᵐ[νΩ]
      fun x ↦ ⟪∇ (V : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ := fun i ↦ by
    have hg : TauCeti.W1p.gradient v₀ =ᵐ[νΩ] fun x ↦ ∇ (V : X → ℝ) x :=
      (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
        (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae V))
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i v₀, hg] with x hx1 hx2
    rw [hx1, hx2]
  have hu_val : ∀ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u₀ i =ᵐ[νΩ] (Φ i : X → ℝ) := fun i ↦ by
    rw [TauCeti.PDE.sobolevH1VecValueL_apply]
    exact TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) (Φ i)
  have hu_F : value (ofSobolevH1VecL u₀) =ᵐ[νΩ] F := by
    filter_upwards [value_ofSobolevH1VecL_ae u₀, ae_all_iff.2 hu_val] with x hx1 hx2
    ext i; rw [hx1 i, hx2 i]; dsimp only [F]; rw [euclid_finsetSum_apply]
    refine ((Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Fintype.sum_ite_eq' i fun j ↦ (Φ j : X → ℝ) x)).symm
    change ((Φ j : X → ℝ) x • (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))) i = _
    by_cases hj : j = i <;> simp [hj]
  have hu_div : TauCeti.PDE.sobolevDivL u₀ =ᵐ[νΩ]
      fun x ↦ ∑ i : Fin d, ⟪∇ (Φ i : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ := by
    have hp : ∀ i : Fin d, TauCeti.PDE.w1pPartialDerivL i (u₀ i) =ᵐ[νΩ]
        fun x ↦ ⟪∇ (Φ i : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ := fun i ↦ by
      have hg : TauCeti.W1p.gradient (u₀ i) =ᵐ[νΩ] fun x ↦ ∇ (Φ i : X → ℝ) x :=
        (TauCeti.W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans
          (ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (Φ i)))
      filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae i (u₀ i), hg] with x hx1 hx2
      rw [hx1, hx2]
    rw [TauCeti.PDE.sobolevDivL_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun i : Fin d ↦ TauCeti.PDE.w1pPartialDerivL i (u₀ i)),
      ae_all_iff.2 hp] with x hsum hpi
    rw [hsum]; exact Finset.sum_congr rfl fun i _ ↦ hpi i
  have hLHS_smooth :
      (∫ x in (Ω : Set X), TauCeti.PDE.sobolevDivL u₀ x * TauCeti.W1p.value v₀ x) +
        (∫ x in (Ω : Set X), ∑ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u₀ i x *
          TauCeti.PDE.w1pPartialDerivL i v₀ x) =
      ∫ x in (Ω : Set X), LinearMap.trace ℝ X (fderiv ℝ ψ x : X →ₗ[ℝ] X) := by
    have h1 : (∫ x in (Ω : Set X), TauCeti.PDE.sobolevDivL u₀ x * TauCeti.W1p.value v₀ x) =
        ∫ x in (Ω : Set X),
          (∑ i : Fin d, ⟪∇ (Φ i : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ) * (V : X → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [hu_div, hv_val] with x hx1 hx2; rw [hx1, hx2]
    have h2 : (∫ x in (Ω : Set X), ∑ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u₀ i x *
          TauCeti.PDE.w1pPartialDerivL i v₀ x) =
        ∫ x in (Ω : Set X), ∑ i : Fin d, (Φ i : X → ℝ) x *
          ⟪∇ (V : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hu_val, ae_all_iff.2 hv_grad] with x hx1 hx2
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hx1 i, hx2 i]
    have hbdd_cl : IsCompact (closure (Ω : Set X)) :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure
    have hint1 : IntegrableOn
        (fun x : X ↦ (∑ i : Fin d, ⟪∇ (Φ i : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ) *
          (V : X → ℝ) x) (Ω : Set X) volume :=
      ((continuous_finsetSum Finset.univ fun i _ ↦
        (TauCeti.continuous_gradient_testFunction (Φ i)).inner continuous_const).mul
        V.continuous).continuousOn.integrableOn_compact hbdd_cl |>.mono_set subset_closure
    have hint2 : IntegrableOn
        (fun x : X ↦ ∑ i : Fin d, (Φ i : X → ℝ) x *
          ⟪∇ (V : X → ℝ) x, EuclideanSpace.single i 1⟫_ℝ) (Ω : Set X) volume :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        (Φ i).continuous.mul
          ((TauCeti.continuous_gradient_testFunction V).inner continuous_const))
        |>.continuousOn.integrableOn_compact hbdd_cl |>.mono_set subset_closure
    rw [h1, h2, ← integral_add hint1 hint2]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦
      (trace_fderiv_testMulVec Φ V x).symm
  have hRHS_smooth :
      (∫ y, normalFrontierTraceL hd hΩ u₀ y * TauCeti.PDE.frontierTraceEuclidL hd hΩ v₀ y
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set X)) =
      ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens X) (Ω : Set X),
        ⟪ψ y, TauCeti.outerNormal volume (⊤ : Opens X) (Ω : Set X) y⟫_ℝ
          ∂μHE[Module.finrank ℝ X - 1] := by
    have htr_u := normalFrontierTraceL_ae_eq_of_continuousOn hd hΩ hF_cd.continuous.continuousOn
      hu_F
    have htr_v := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      V.continuous.continuousOn hv_val
    have hcongr1 :
        (∫ y, normalFrontierTraceL hd hΩ u₀ y * TauCeti.PDE.frontierTraceEuclidL hd hΩ v₀ y
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set X)) =
        ∫ y in frontier (Ω : Set X),
          ⟪ψ y, TauCeti.outerNormalBorel volume (⊤ : Opens X) (Ω : Set X) y⟫_ℝ ∂μHE[d - 1] := by
      have hae : (fun y ↦ normalFrontierTraceL hd hΩ u₀ y *
          TauCeti.PDE.frontierTraceEuclidL hd hΩ v₀ y) =ᵐ[
            TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set X)]
          fun y ↦ ⟪ψ y, TauCeti.outerNormalBorel volume (⊤ : Opens X) (Ω : Set X) y⟫_ℝ := by
        filter_upwards [htr_u, htr_v] with y hyu hyv
        dsimp only [ψ]; rw [hyu, hyv, real_inner_smul_left, mul_comm]
      exact (integral_congr_ae hae).trans (by rw [TauCeti.PDE.euclideanSurfaceMeasure_def])
    have hcongr2 :
        (∫ y in frontier (Ω : Set X),
          ⟪ψ y, TauCeti.outerNormalBorel volume (⊤ : Opens X) (Ω : Set X) y⟫_ℝ ∂μHE[d - 1]) =
        ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens X) (Ω : Set X),
          ⟪ψ y, TauCeti.outerNormalBorel volume (⊤ : Opens X) (Ω : Set X) y⟫_ℝ ∂μHE[d - 1] :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        isClosed_frontier.measurableSet.nullMeasurableSet TauCeti.reducedBoundary_subset_frontier
        (.of_forall fun y hy ↦ by rw [TauCeti.outerNormalBorel_of_notMem hy.2, inner_zero_right])
    rw [hcongr1, hcongr2, finrank_euclideanSpace_fin]
    exact setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [TauCeti.outerNormalBorel_of_mem hy]
  rw [hLHS_smooth, hRHS_smooth]
  exact hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    hψ_cd hψ_cpt (subset_univ _)

/-- **Sobolev Green's divergence formula on bounded Lipschitz domains**: for `0 < d`, any bounded
Lipschitz domain `Ω ⊆ ℝ^d`, any vector field `u ∈ H¹(Ω; ℝ^d)`, and any scalar function
`v ∈ W^{1,2}(Ω)`,
`(∫_Ω div u · v) + (∫_Ω ∑_i u_i ∂_i v) = ∫_{∂Ω} (γ_ν u) (γ v) dσ_∂`. -/
theorem integral_sobolevDivL_mul_add_inner_eq_boundary {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.PDE.SobolevH1Vec Ω) (v : TauCeti.W1p volume Ω 2) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.PDE.sobolevDivL u x * TauCeti.W1p.value v x) +
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u i x *
          TauCeti.PDE.w1pPartialDerivL i v x) =
    ∫ y, normalFrontierTraceL hd hΩ u y * TauCeti.PDE.frontierTraceEuclidL hd hΩ v y
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  let X := EuclideanSpace ℝ (Fin d)
  let νΩ := volume.restrict (Ω : Set X)
  have hL2_mul : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ),
      ∫ x, f x * g x ∂μ = ⟪g, f⟫_ℝ := fun f g ↦ by
    rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun x ↦ by simp)
  have hlhs_eq : ∀ (u' : TauCeti.PDE.SobolevH1Vec Ω) (v' : TauCeti.W1p volume Ω 2),
      (∫ x in (Ω : Set X), TauCeti.PDE.sobolevDivL u' x * TauCeti.W1p.value v' x) +
        (∫ x in (Ω : Set X), ∑ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u' i x *
          TauCeti.PDE.w1pPartialDerivL i v' x) =
      ⟪TauCeti.W1p.value v', TauCeti.PDE.sobolevDivL u'⟫_ℝ +
        ∑ i : Fin d, ⟪TauCeti.PDE.w1pPartialDerivL i v',
          TauCeti.PDE.sobolevH1VecValueL u' i⟫_ℝ := fun u' v' ↦ by
    have h1 : (∫ x in (Ω : Set X), TauCeti.PDE.sobolevDivL u' x * TauCeti.W1p.value v' x) =
        ⟪TauCeti.W1p.value v', TauCeti.PDE.sobolevDivL u'⟫_ℝ :=
      hL2_mul (TauCeti.PDE.sobolevDivL u') (TauCeti.W1p.value v')
    have hsum_int : ∀ i : Fin d, Integrable (fun x ↦ TauCeti.PDE.sobolevH1VecValueL u' i x *
        TauCeti.PDE.w1pPartialDerivL i v' x) νΩ := fun i ↦
      (L2.integrable_inner (TauCeti.PDE.w1pPartialDerivL i v')
        (TauCeti.PDE.sobolevH1VecValueL u' i)).congr (.of_forall fun x ↦ by simp)
    have h2 : (∫ x in (Ω : Set X), ∑ i : Fin d, TauCeti.PDE.sobolevH1VecValueL u' i x *
        TauCeti.PDE.w1pPartialDerivL i v' x) = ∑ i : Fin d,
        ⟪TauCeti.PDE.w1pPartialDerivL i v', TauCeti.PDE.sobolevH1VecValueL u' i⟫_ℝ :=
      (integral_finsetSum Finset.univ fun i _ ↦ hsum_int i).trans <| Finset.sum_congr rfl fun i _ ↦
        hL2_mul (TauCeti.PDE.sobolevH1VecValueL u' i) (TauCeti.PDE.w1pPartialDerivL i v')
    exact congrArg₂ (· + ·) h1 h2
  have hrhs_eq : ∀ (u' : TauCeti.PDE.SobolevH1Vec Ω) (v' : TauCeti.W1p volume Ω 2),
      (∫ y, normalFrontierTraceL hd hΩ u' y * TauCeti.PDE.frontierTraceEuclidL hd hΩ v' y
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set X)) =
      ⟪TauCeti.PDE.frontierTraceEuclidL hd hΩ v', normalFrontierTraceL hd hΩ u'⟫_ℝ :=
    fun u' v' ↦ hL2_mul (normalFrontierTraceL hd hΩ u') (TauCeti.PDE.frontierTraceEuclidL hd hΩ v')
  let lhsFn : TauCeti.PDE.SobolevH1Vec Ω × TauCeti.W1p volume Ω 2 → ℝ := fun p ↦
    ⟪TauCeti.W1p.value p.2, TauCeti.PDE.sobolevDivL p.1⟫_ℝ +
      ∑ i : Fin d, ⟪TauCeti.PDE.w1pPartialDerivL i p.2, TauCeti.PDE.sobolevH1VecValueL p.1 i⟫_ℝ
  let rhsFn : TauCeti.PDE.SobolevH1Vec Ω × TauCeti.W1p volume Ω 2 → ℝ := fun p ↦
    ⟪TauCeti.PDE.frontierTraceEuclidL hd hΩ p.2, normalFrontierTraceL hd hΩ p.1⟫_ℝ
  have hlhs_cont : Continuous lhsFn :=
    ((TauCeti.W1p.value.continuous.comp continuous_snd).inner
      (TauCeti.PDE.sobolevDivL.continuous.comp continuous_fst)).add <|
      continuous_finsetSum Finset.univ fun i _ ↦
        (((TauCeti.PDE.w1pPartialDerivL i).continuous.comp continuous_snd).inner
          ((PiLp.continuous_apply 2 _ i).comp
            (TauCeti.PDE.sobolevH1VecValueL.continuous.comp continuous_fst)))
  have hrhs_cont : Continuous rhsFn :=
    ((TauCeti.PDE.frontierTraceEuclidL hd hΩ).continuous.comp continuous_snd).inner
      ((normalFrontierTraceL hd hΩ).continuous.comp continuous_fst)
  have hdense := (denseRange_vecRestrictTestFunction hd hΩ).prodMap
    (denseRange_scalarRestrictTestFunction hd hΩ)
  have heq_fn : lhsFn = rhsFn := hdense.equalizer hlhs_cont hrhs_cont <| funext fun ⟨Φ, V⟩ ↦ by
    let u₀ : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2 fun i ↦
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ i))
    let v₀ : TauCeti.W1p volume Ω 2 :=
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 V)
    exact (hlhs_eq u₀ v₀).symm.trans <|
      (integral_sobolevDivL_mul_add_inner_eq_boundary_of_testFunction hd hΩ Φ V).trans
        (hrhs_eq u₀ v₀)
  exact (hlhs_eq u v).trans ((congr_fun heq_fn (u, v)).trans (hrhs_eq u v).symm)

end NormalTraceAndGaussGreen

/-! ### 4. Universal Sharp Lower Bounds on Trace and Poincaré--Friedrichs Constants -/

section UniversalLowerBounds

/-- **Universal sharp lower bound `1 ≤ C` on the squared trace constant**: on any nonempty bounded
Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `‖frontierTraceEuclidL hd hΩ u‖² ≤ C * ‖u‖²` holds for
every `u ∈ W^{1,2}(Ω)`, then `1 ≤ C`. -/
theorem one_le_frontierTrace_sq_const {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {C : ℝ}
    (hC : ∀ u : TauCeti.W1p volume Ω 2,
      ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ u‖ ^ 2 ≤ C * ‖u‖ ^ 2) :
    1 ≤ C := by
  let X := EuclideanSpace ℝ (Fin d)
  let i₀ : Fin d := ⟨0, hd⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let e₀ : X := EuclideanSpace.single i₀ 1
  have he₀_b : e₀ = b i₀ := by simp [e₀, b, EuclideanSpace.basisFun_apply]
  have he₀_norm : ‖e₀‖ = 1 := by rw [he₀_b]; exact b.orthonormal.norm_eq_one i₀
  let f : X → ℝ := fun x ↦ Real.exp (x i₀)
  have hf_cd : ContDiff ℝ 1 f :=
    Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff
  have hf_fderiv : ∀ x : X, fderiv ℝ f x = innerSL ℝ (f x • e₀) := fun x ↦ by
    have hproj : HasFDerivAt (fun y : X ↦ y i₀)
        (EuclideanSpace.proj (𝕜 := ℝ) i₀ : X →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀ : X →L[ℝ] ℝ).hasFDerivAt
    rw [hproj.exp.fderiv]; ext v
    change f x * v i₀ = ⟪f x • e₀, v⟫_ℝ
    rw [real_inner_smul_left, real_inner_comm, inner_single_one_right]
  have hf_grad : ∀ x : X, ∇ f x = f x • e₀ := fun x ↦
    (InnerProductSpace.toDual ℝ X).injective <| by
      rw [toDual_gradient, hf_fderiv x]; ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hbdd : Bornology.IsBounded (Ω : Set X) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨u, hu_val, hu_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hf_cd.contDiffOn hbdd.isCompact_closure
      subset_closure (subset_univ _)
  have hexp_sq : ∀ x : X, (f x) ^ 2 = Real.exp (2 * x i₀) := fun x ↦ by
    dsimp only [f]; rw [sq, ← Real.exp_add, two_mul]
  have hu_norm_sq : ‖u‖ ^ 2 = ∫ x in (Ω : Set X), 2 * Real.exp (2 * x i₀) := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hv_sq : ∫ x in (Ω : Set X), (TauCeti.W1p.value u x) ^ 2 =
        ∫ x in (Ω : Set X), Real.exp (2 * x i₀) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_val] with x hx; rw [hx, hexp_sq]
    have hg_sq : ∫ x in (Ω : Set X), ‖TauCeti.W1p.gradient u x‖ ^ 2 =
        ∫ x in (Ω : Set X), Real.exp (2 * x i₀) := by
      refine integral_congr_ae ?_
      filter_upwards [hu_grad] with x hx
      rw [hx, hf_grad x, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs, hexp_sq]
    have hint : IntegrableOn (fun x : X ↦ Real.exp (2 * x i₀)) (Ω : Set X) volume :=
      (Real.continuous_exp.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i₀)))
        |>.continuousOn.integrableOn_compact hbdd.isCompact_closure |>.mono_set subset_closure
    rw [hv_sq, hg_sq, ← integral_add hint hint]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ (two_mul _).symm
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    have hv_ne : TauCeti.W1p.value u ≠ 0 := fun hv0 ↦ by
      have hae0 : f =ᵐ[volume.restrict (Ω : Set X)] 0 :=
        hu_val.symm.trans (hv0 ▸ Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set X)))
      have h1 : (volume.restrict (Ω : Set X)) {x : X | f x ≠ 0} = 0 := ae_iff.mp hae0
      have huniv : {x : X | f x ≠ 0} = univ :=
        eq_univ_of_forall fun x ↦ (Real.exp_pos (x i₀)).ne'
      rw [huniv, Measure.restrict_apply_univ] at h1
      exact (Ω.isOpen.measure_pos volume hne).ne' h1
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
      (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le u) 2)
  have htr_sq : ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ u‖ ^ 2 =
      ∫ y, Real.exp (2 * y i₀) ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set X) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.PDE.frontierTraceEuclidL hd hΩ u)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      hf_cd.continuous.continuousOn hu_val] with y hy
    rw [hy, Real.norm_eq_abs, sq_abs, hexp_sq]
  let φ : X → X := fun x ↦ Real.exp (2 * x i₀) • e₀
  have hφ_cd : ContDiff ℝ 1 φ :=
    (Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff)).smul contDiff_const
  have hφ_tr : ∀ x : X, LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X) =
      2 * Real.exp (2 * x i₀) := fun x ↦ by
    have hlin : HasFDerivAt (fun y : X ↦ 2 * y i₀)
        ((2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) i₀ : X →L[ℝ] ℝ)) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i₀ : X →L[ℝ] ℝ).hasFDerivAt).const_mul 2
    rw [(hlin.exp.smul_const e₀).fderiv, LinearMap.trace_eq_sum_inner _ b]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Fintype.sum_ite_eq' i₀ fun _ ↦ 2 * Real.exp (2 * x i₀))
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, he₀_b,
      real_inner_smul_right, b.inner_eq_ite]
    by_cases hj : j = i₀
    · subst hj
      have hproj_b : (EuclideanSpace.proj (𝕜 := ℝ) i₀ : X →L[ℝ] ℝ) (b i₀) = 1 := by
        change (b i₀) i₀ = 1; simp [b, EuclideanSpace.basisFun_apply]
      simp only [smul_apply, hproj_b, smul_eq_mul, ↓reduceIte, mul_one]; ring
    · simp [hj]
  have hGG := hΩ.integral_trace_fderiv_le_euclideanSurfaceMeasure hφ_cd
  have hLHS_GG : (∫ x in (Ω : Set X), LinearMap.trace ℝ X (fderiv ℝ φ x : X →ₗ[ℝ] X)) =
      ‖u‖ ^ 2 := by
    rw [hu_norm_sq]; exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ hφ_tr x
  have hRHS_GG : (∫ y, ‖φ y‖ ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set X)) =
      ‖TauCeti.PDE.frontierTraceEuclidL hd hΩ u‖ ^ 2 := by
    rw [htr_sq]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [φ]; rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hLHS_GG, hRHS_GG] at hGG
  exact le_of_mul_le_mul_right (by linarith [hC u] : 1 * ‖u‖ ^ 2 ≤ C * ‖u‖ ^ 2) hu_pos

/-- **Universal strict lower bound `1 < C` on the Poincaré--Friedrichs constant**: on any nonempty
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if
`‖u‖² ≤ C * (‖frontierTraceEuclidL hd hΩ u‖² + ‖W1p.gradient u‖²)` holds for every
`u ∈ W^{1,2}(Ω)`, then `1 < C`. -/
theorem one_lt_poincare_trace_sq_const {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) {C : ℝ}
    (hC : ∀ u : TauCeti.W1p volume Ω 2,
      ‖u‖ ^ 2 ≤ C * (‖TauCeti.PDE.frontierTraceEuclidL hd hΩ u‖ ^ 2 +
        ‖TauCeti.W1p.gradient u‖ ^ 2)) :
    1 < C := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨w, hv_ne⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2) hne
  let u : TauCeti.W1p volume Ω 2 := w
  have htr0 : TauCeti.PDE.frontierTraceEuclidL hd hΩ u = 0 :=
    (TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ u).mp w.property
  obtain ⟨R, hR_sub⟩ := (isBoundedLipschitzDomain_iff.mp hΩ).1.subset_ball
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hsub' : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 (max R 1) :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub' w.property
  have hv_pos : 0 < ‖TauCeti.W1p.value u‖ := norm_pos_iff.mpr hv_ne
  have hg_pos : 0 < ‖TauCeti.W1p.gradient u‖ := by
    by_contra hg_le
    have hg0 : ‖TauCeti.W1p.gradient u‖ = 0 := le_antisymm (not_lt.mp hg_le) (norm_nonneg _)
    change ‖TauCeti.W1p.value u‖ ≤ 2 * max R 1 * ‖TauCeti.W1p.gradient u‖ at hpoinc
    rw [hg0, mul_zero] at hpoinc; linarith
  have hg_sq_pos : 0 < ‖TauCeti.W1p.gradient u‖ ^ 2 := sq_pos_of_pos hg_pos
  have hv_sq_pos : 0 < ‖TauCeti.W1p.value u‖ ^ 2 := sq_pos_of_pos hv_pos
  have hCu := hC u
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, htr0, norm_zero] at hCu
  have h0sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0sq, zero_add] at hCu
  exact lt_of_mul_lt_mul_right
    (by linarith : 1 * ‖TauCeti.W1p.gradient u‖ ^ 2 < C * ‖TauCeti.W1p.gradient u‖ ^ 2)
    hg_sq_pos.le

end UniversalLowerBounds

/-! ### 5. Concrete Non-Vacuity Witnesses on the Planar Unit Ball -/

section PlanarBallWitnesses

private abbrev unitDisk : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, isOpen_ball⟩

private def planarRotCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
    (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private lemma memLp_clm_unitDisk (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    MemLp T 2 (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure (volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine (memLp_const (‖T‖ : ℝ)).mono' T.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  change x ∈ Metric.ball 0 1 at hx; rw [mem_ball_zero_iff] at hx
  exact (T.le_opNorm x).trans
    ((mul_le_mul_of_nonneg_left hx.le (norm_nonneg T)).trans_eq (mul_one _))

/-- The radial dilation vector field `x ↦ x` in `H(div; B(0, 1))` on the open unit disk in `ℝ²`. -/
def unitBallDilation : HDiv volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :=
  let ν := volume.restrict (unitDisk : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  mk ((memLp_clm_unitDisk (ContinuousLinearMap.id ℝ _)).toLp _) (Lp.const 2 ν (2 : ℝ)) <| by
    have hcd : TauCeti.HasWeakDivergenceOn volume unitDisk
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ (2 : ℝ)) := by
      have hid := TauCeti.hasWeakDivergenceOn_id (μ := volume) (Ω := unitDisk)
      rw [finrank_euclideanSpace_fin] at hid
      simpa using hid
    exact hcd.congr_ae (memLp_clm_unitDisk _).coeFn_toLp.symm (Lp.coeFn_const 2 ν (2 : ℝ)).symm

/-- The rotational divergence-free vector field `x ↦ (x₁, -x₀)` in `H(div; B(0, 1))` on the open
unit disk in `ℝ²`. -/
def unitBallRotation : HDiv volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :=
  mk ((memLp_clm_unitDisk planarRotCLM).toLp _) 0 <| by
    have hcd := planarRotCLM.hasWeakDivergenceOn (μ := volume) (Ω := unitDisk)
    have htr : (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (planarRotCLM : _ →ₗ[ℝ] _)) = 0 := by
      funext _
      rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ), Fin.sum_univ_two]
      suffices -⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
            EuclideanSpace.single 1 1⟫_ℝ +
          ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)),
            EuclideanSpace.single 0 1⟫_ℝ = 0 by
        simpa [planarRotCLM, EuclideanSpace.basisFun_apply] using this
      rw [real_inner_comm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))]; ring
    rw [htr] at hcd
    exact hcd.congr_ae (memLp_clm_unitDisk planarRotCLM).coeFn_toLp.symm
      (Lp.coeFn_zero ℝ 2 _).symm

/-- **Non-vacuity witness 1 (planar dilation field)**: `unitBallDilation` on `B(0, 1) ⊂ ℝ²` has
value agreeing a.e. with `id`, weak divergence agreeing a.e. with `2`, strictly positive `H(div)`
norm, and nonzero weak divergence. -/
theorem unitBallDilation_witness :
    value unitBallDilation =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] id ∧
      divergence unitBallDilation =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] (fun _ ↦ (2 : ℝ)) ∧
      0 < ‖unitBallDilation‖ ∧ divergence unitBallDilation ≠ 0 := by
  let ν := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hval : value unitBallDilation =ᵐ[ν] id :=
    (memLp_clm_unitDisk (ContinuousLinearMap.id ℝ _)).coeFn_toLp
  have hdiv : divergence unitBallDilation =ᵐ[ν] fun _ ↦ (2 : ℝ) := Lp.coeFn_const 2 ν (2 : ℝ)
  have hdiv_ne : divergence unitBallDilation ≠ 0 := fun h0 ↦ by
    have hae0 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)) =ᵐ[ν] 0 :=
      hdiv.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 ν)
    have h1 : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
        {x : EuclideanSpace ℝ (Fin 2) | (2 : ℝ) ≠ 0} = 0 := by
      simpa only [ν, Pi.zero_apply] using ae_iff.mp hae0
    have huniv : {x : EuclideanSpace ℝ (Fin 2) | (2 : ℝ) ≠ 0} = univ := by ext x; norm_num
    rw [huniv, Measure.restrict_apply_univ] at h1
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne' h1
  exact ⟨hval, hdiv,
    lt_of_lt_of_le (norm_pos_iff.mpr hdiv_ne) (norm_divergence_le unitBallDilation), hdiv_ne⟩

/-- **Non-vacuity witness 2 (planar divergence-free rotation field)**: `unitBallRotation` on
`B(0, 1) ⊂ ℝ²` is strictly nonzero (`value unitBallRotation ≠ 0`) and divergence-free
(`divergence unitBallRotation = 0`). -/
theorem unitBallRotation_witness :
    divergence unitBallRotation = 0 ∧ value unitBallRotation ≠ 0 ∧ 0 < ‖unitBallRotation‖ := by
  let ν := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hval_ne : value unitBallRotation ≠ 0 := fun hv0 ↦ by
    have hcoord0 : ∀ᵐ x ∂ν, x 1 = 0 := by
      filter_upwards [(memLp_clm_unitDisk planarRotCLM).coeFn_toLp,
        hv0 ▸ Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2 ν] with x hx1 hxz
      have h0 : value unitBallRotation x 0 = planarRotCLM x 0 := congrArg (fun v ↦ v 0) hx1
      rw [hxz, Pi.zero_apply, PiLp.zero_apply] at h0
      simpa [planarRotCLM, PiLp.single_apply] using h0.symm
    let p₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 1
    let Bsmall : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p₀ (1 / 4)
    have hsub : Bsmall ⊆ Metric.ball 0 1 := fun y hy ↦ by
      rw [mem_ball] at hy ⊢
      have hp0 : dist p₀ 0 = 1 / 2 := by
        rw [dist_zero_right]; dsimp only [p₀]
        rw [norm_smul, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1, mul_one]
        norm_num
      linarith [dist_triangle y p₀ 0]
    have hnonzero : ∀ y ∈ Bsmall, y 1 ≠ 0 := fun y hy h0 ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      have hle : |y 1 - p₀ 1| ≤ ‖y - p₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - p₀) 1
      have hp1 : p₀ 1 = 1 / 2 := by simp [p₀, EuclideanSpace.basisFun_apply]
      rw [h0, hp1] at hle
      linarith [abs_of_neg (by norm_num : (0 : ℝ) - 1 / 2 < 0)]
    have hB : volume Bsmall = ν Bsmall := by
      dsimp only [ν]
      rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_self_of_subset_left hsub]
    have hnull : volume Bsmall = 0 :=
      hB.trans (measure_mono_null (fun y hy ↦ hnonzero y hy) (ae_iff.mp hcoord0))
    exact (Metric.measure_ball_pos volume p₀ (by norm_num : (0 : ℝ) < 1 / 4)).ne' hnull
  exact ⟨rfl, hval_ne,
    lt_of_lt_of_le (norm_pos_iff.mpr hval_ne) (norm_value_le unitBallRotation)⟩

end PlanarBallWitnesses

end HDiv

end MeasureTheory
