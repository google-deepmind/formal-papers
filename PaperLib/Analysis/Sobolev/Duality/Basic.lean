module

public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Sobolev Jet Embeddings, Divergence Pairing, Reflexivity, and Separability

Because `TauCeti.W1p mu Omega p` and `TauCeti.W1p0 mu Omega p` inherit their norm from the ambient
Bochner–Lebesgue jet space `TauCeti.Sobolev1JetLp mu Omega p` with real Hilbert fiber
`TauCeti.Sobolev1Jet E = WithLp 2 (ℝ × E)`, while `TauCeti.D1p0 mu Omega p` is a closed subspace of
`MeasureTheory.Lp E p (mu.restrict Omega)`, uniform convexity, Milman–Pettis reflexivity, weak
sequential compactness, and topological second-countability transfer cleanly from Bochner `L^p`
theory. This module also defines the Euclidean jet assembly operator `TauCeti.assembleJetLp`, the
Dirichlet gradient and jet isometries `W1p0.gradientL`, `W1p.jetₗᵢ`, `W1p0.jetₗᵢ`, and the
negative-order divergence pairing `W1p0.divergencePairing`.

## Main declarations

- `TauCeti.assembleJetLp`, `TauCeti.W1p0.gradientL`, `TauCeti.W1p.jetₗᵢ`, `TauCeti.W1p0.jetₗᵢ`:
  Euclidean Bochner `L^q` jet assembly, continuous gradient projection on `W^{1,p}_0(Ω)`, and
  linear isometric jet embeddings into `Sobolev1JetLp`.
- `TauCeti.W1p0.divergencePairing`: negative-order divergence pairing
  `L^q(Ω; ℝ) × L^q(Ω; E) →L[ℝ] (W^{1,p}_0(Ω))^*`.
- `TauCeti.W1p.uniformConvexSpace`, `TauCeti.W1p0.uniformConvexSpace`,
  `TauCeti.D1p0.uniformConvexSpace`: uniform convexity of `W^{1,p}`, `W^{1,p}_0`, and `D^{1,p}_0`
  for `1 < p < ∞`.
- `TauCeti.W1p.surjective_inclusionInDoubleDual`, `TauCeti.W1p0.surjective_inclusionInDoubleDual`,
  `TauCeti.D1p0.surjective_inclusionInDoubleDual`, `TauCeti.W1p.isCompact_closure_toWeakSpace`,
  `TauCeti.W1p0.isCompact_closure_toWeakSpace`, `TauCeti.D1p0.isCompact_closure_toWeakSpace`,
  `TauCeti.W1p.exists_subseq_tendsto_toWeakSpace`, `TauCeti.W1p0.exists_subseq_tendsto_toWeakSpace`,
  `TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace`: reflexivity and weak sequential compactness.
- `TauCeti.W1p.secondCountableTopology`, `TauCeti.W1p0.secondCountableTopology`,
  `TauCeti.D1p0.secondCountableTopology`, `TauCeti.W1p.separableSpace`,
  `TauCeti.W1p0.separableSpace`, `TauCeti.D1p0.separableSpace`: second-countability and
  separability for `1 ≤ p < ∞`.
-/

public section

noncomputable section

namespace TauCeti

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Public Hilbert/Banach instances, jet isometries, and divergence pairing -/

section JetAndPairing

section AmbientJet

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Assemble a scalar `L^q(Ω, μ)` density `f₀` and a vector `L^q(Ω, μ; E)` field `F` into an
ambient Euclidean Sobolev `1`-jet in `Sobolev1JetLp mu Omega q = Lp (WithLp 2 (ℝ × E)) q`. -/
def assembleJetLp (mu : Measure E) (Omega : Opens E) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    (Lp ℝ q (mu.restrict Omega) × Lp E q (mu.restrict Omega)) →L[ℝ] Sobolev1JetLp mu Omega q :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ E)).compLpL q (mu.restrict Omega)).coprod
    (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ E)).compLpL q (mu.restrict Omega))

/-- Explicit coprod formula for `assembleJetLp`. -/
theorem assembleJetLp_def (mu : Measure E) (Omega : Opens E) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    assembleJetLp (E := E) mu Omega q =
      (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ ℝ E)).compLpL q (mu.restrict Omega)).coprod
        (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ E)).compLpL q (mu.restrict Omega)) := by
  rfl

/-- Almost everywhere on `(Ω, μ)`, the assembled jet `assembleJetLp mu Omega q (f₀, F)` evaluates
to `WithLp.toLp 2 (f₀ x, F x)`. -/
theorem assembleJetLp_apply_ae {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    ∀ᵐ x ∂mu.restrict Omega,
      assembleJetLp mu Omega q (f₀, F) x = WithLp.toLp 2 (f₀ x, F x) := by
  let L₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ ℝ E)
  let L₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ E)
  change ∀ᵐ x ∂mu.restrict Omega,
    (L₁.compLpL q (mu.restrict Omega) f₀ + L₂.compLpL q (mu.restrict Omega) F) x =
      WithLp.toLp 2 (f₀ x, F x)
  filter_upwards [Lp.coeFn_add (L₁.compLpL q (mu.restrict Omega) f₀)
      (L₂.compLpL q (mu.restrict Omega) F),
    L₁.coeFn_compLpL f₀, L₂.coeFn_compLpL F] with x hadd h₁ h₂
  rw [hadd, Pi.add_apply, h₁, h₂]
  simp [L₁, L₂, ← WithLp.toLp_add]

/-- The scalar value component of `assembleJetLp mu Omega q (f₀, F)` is `f₀`. -/
@[simp, grind =]
theorem value_assembleJetLp {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    Sobolev1JetLp.value (assembleJetLp mu Omega q (f₀, F)) = f₀ := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.value_apply_ae (assembleJetLp mu Omega q (f₀, F)),
    assembleJetLp_apply_ae q f₀ F] with x hv ha
  rw [hv, ha, WithLp.toLp_fst]

/-- The vector gradient component of `assembleJetLp mu Omega q (f₀, F)` is `F`. -/
@[simp, grind =]
theorem gradient_assembleJetLp {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    Sobolev1JetLp.gradient (assembleJetLp mu Omega q (f₀, F)) = F := by
  apply Lp.ext
  filter_upwards [Sobolev1JetLp.gradient_apply_ae (assembleJetLp mu Omega q (f₀, F)),
    assembleJetLp_apply_ae q f₀ F] with x hg ha
  rw [hg, ha, WithLp.toLp_snd]

/-- Reassembling the value and gradient components of a jet `J` recovers `J`. -/
@[simp, grind =]
theorem assembleJetLp_value_gradient {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (J : Sobolev1JetLp mu Omega q) :
    assembleJetLp mu Omega q (Sobolev1JetLp.value J, Sobolev1JetLp.gradient J) = J := by
  ext <;> simp

/-- Triangle-inequality bound `‖assembleJetLp (f₀, F)‖ ≤ ‖f₀‖ + ‖F‖` on the Euclidean jet norm. -/
theorem norm_assembleJetLp_le {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    ‖assembleJetLp mu Omega q (f₀, F)‖ ≤ ‖f₀‖ + ‖F‖ := by
  simpa using Sobolev1JetLp.norm_le_norm_value_add_norm_gradient (assembleJetLp mu Omega q (f₀, F))

/-- The scalar component norm is bounded by the assembled Euclidean jet norm. -/
theorem norm_fst_le_norm_assembleJetLp {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    ‖f₀‖ ≤ ‖assembleJetLp mu Omega q (f₀, F)‖ := by
  simpa using Sobolev1JetLp.norm_value_le (assembleJetLp mu Omega q (f₀, F))

/-- The vector component norm is bounded by the assembled Euclidean jet norm. -/
theorem norm_snd_le_norm_assembleJetLp {mu : Measure E} {Omega : Opens E} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega)) :
    ‖F‖ ≤ ‖assembleJetLp mu Omega q (f₀, F)‖ := by
  simpa using Sobolev1JetLp.norm_gradient_le (assembleJetLp mu Omega q (f₀, F))

end AmbientJet

section SobolevJet

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Continuous linear weak-gradient projection `W^{1,p}_0(Ω, μ) →L[ℝ] L^p(Ω, μ; E)`. -/
def W1p0.gradientL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p0 mu Omega p →L[ℝ] Lp E p (mu.restrict Omega) :=
  W1p.gradient.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL

/-- Explicit composition formula for `W1p0.gradientL`. -/
theorem W1p0.gradientL_def {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p0.gradientL (mu := mu) (Omega := Omega) (p := p) =
      W1p.gradient.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeL := by
  rfl

/-- Evaluation formula for `W1p0.gradientL` as the weak gradient of the coerced `W^{1,p}` element.
-/
@[simp, grind =]
theorem W1p0.gradientL_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 mu Omega p) :
    W1p0.gradientL u = W1p.gradient (u : W1p mu Omega p) := by
  rw [W1p0.gradientL_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]

/-- `W1p0.gradientL` is a norm contraction (`‖W1p0.gradientL‖ ≤ 1`). -/
theorem W1p0.norm_gradientL_le {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ‖W1p0.gradientL (mu := mu) (Omega := Omega) (p := p)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, W1p0.gradientL_apply, ← Submodule.norm_coe]
    exact W1p.norm_gradient_le (u : W1p mu Omega p)

omit [FiniteDimensional ℝ E] in
/-- Canonical linear isometric jet embedding `J_p : W^{1,p}(Ω, μ) →ₗᵢ[ℝ] L^p(Ω, μ; ℝ ⊕_2 E)`. -/
def W1p.jetₗᵢ {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p mu Omega p →ₗᵢ[ℝ] Sobolev1JetLp mu Omega p :=
  (w1pSubmodule mu Omega p).toSubmodule.subtypeₗᵢ

omit [FiniteDimensional ℝ E] in
/-- Explicit subtype-isometry formula for `W1p.jetₗᵢ`. -/
theorem W1p.jetₗᵢ_def {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p.jetₗᵢ (mu := mu) (Omega := Omega) (p := p) =
      (w1pSubmodule mu Omega p).toSubmodule.subtypeₗᵢ := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- Evaluation formula for `W1p.jetₗᵢ` as coercion into `Sobolev1JetLp mu Omega p`. -/
@[simp, grind =]
theorem W1p.jetₗᵢ_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Omega p) :
    W1p.jetₗᵢ u = (u : Sobolev1JetLp mu Omega p) := by
  rfl

omit [FiniteDimensional ℝ E] in
/-- `W1p.jetₗᵢ` preserves norms identically. -/
theorem W1p.norm_jetₗᵢ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Omega p) :
    ‖W1p.jetₗᵢ u‖ = ‖u‖ :=
  W1p.jetₗᵢ.norm_map u

/-- Canonical Dirichlet linear isometric jet embedding
`J_{0,p} : W^{1,p}_0(Ω, μ) →ₗᵢ[ℝ] L^p(Ω, μ; ℝ ⊕_2 E)`. -/
def W1p0.jetₗᵢ {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p0 mu Omega p →ₗᵢ[ℝ] Sobolev1JetLp mu Omega p :=
  W1p.jetₗᵢ.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeₗᵢ

/-- Explicit composition formula for `W1p0.jetₗᵢ`. -/
theorem W1p0.jetₗᵢ_def {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := p) =
      W1p.jetₗᵢ.comp (w1p0Submodule mu Omega p).toSubmodule.subtypeₗᵢ := by
  rfl

/-- Evaluation formula for `W1p0.jetₗᵢ` as coercion into `Sobolev1JetLp mu Omega p`. -/
@[simp, grind =]
theorem W1p0.jetₗᵢ_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 mu Omega p) :
    W1p0.jetₗᵢ u = ((u : W1p mu Omega p) : Sobolev1JetLp mu Omega p) := by
  rfl

/-- `W1p0.jetₗᵢ` preserves norms identically. -/
theorem W1p0.norm_jetₗᵢ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 mu Omega p) :
    ‖W1p0.jetₗᵢ u‖ = ‖u‖ :=
  W1p0.jetₗᵢ.norm_map u

/-- Pointwise inner product of two `L^q` and `L^p` vector fields under Hölder conjugate exponents
is integrable. -/
private lemma integrable_inner_of_holderConjugate {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure α} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (f : Lp H q ν) (g : Lp H p ν) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) ν := by
  have hqp : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hdual : MemLp (fun x ↦ innerSL ℝ (f x)) q ν :=
    (Lp.memLp f).continuousLinearMap_comp (innerSL ℝ)
  exact hdual.integrable_apply (Lp.memLp g)

/-- The **divergence-form negative-order pairing**
`𝒫_{p,q} : L^q(Ω, μ; ℝ) × L^q(Ω, μ; E) →L[ℝ] StrongDual ℝ (W^{1,p}_0(Ω, μ))` representing the
distribution `f₀ - div F` via `v ↦ ∫_Ω f₀ v dμ + ∫_Ω ⟪F, ∇v⟫ dμ`. -/
def W1p0.divergencePairing (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    (Lp ℝ q (mu.restrict Omega) × Lp E q (mu.restrict Omega)) →L[ℝ]
      StrongDual ℝ (W1p0 mu Omega p) :=
  ((W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := p)).toContinuousLinearMap.precomp ℝ).comp
    ((((innerSL ℝ (E := Sobolev1Jet E)).lpPairing (mu.restrict Omega) p q).flip).comp
      (assembleJetLp mu Omega q))

/-- Explicit operator-composition formula for `W1p0.divergencePairing`. -/
theorem W1p0.divergencePairing_def (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] :
    W1p0.divergencePairing (mu := mu) (Omega := Omega) p q =
      ((W1p0.jetₗᵢ (mu := mu) (Omega := Omega) (p := p)).toContinuousLinearMap.precomp ℝ).comp
        ((((innerSL ℝ (E := Sobolev1Jet E)).lpPairing (mu.restrict Omega) p q).flip).comp
          (assembleJetLp mu Omega q)) := by
  rfl

/-- Integral evaluation formula for `W1p0.divergencePairing p q (f₀, F) v`. -/
@[simp, grind =]
theorem W1p0.divergencePairing_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega))
    (v : W1p0 mu Omega p) :
    W1p0.divergencePairing p q (f₀, F) v =
      (∫ x in Omega, f₀ x * W1p.value (v : W1p mu Omega p) x ∂mu) +
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ ∂mu := by
  have hqp : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  rw [W1p0.divergencePairing_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  have hint₁ : Integrable (fun x ↦ f₀ x * W1p.value (v : W1p mu Omega p) x)
      (mu.restrict Omega) :=
    (Lp.memLp f₀).integrable_mul (Lp.memLp (W1p.value (v : W1p mu Omega p)))
  have hint₂ : Integrable (fun x ↦ ⟪F x, W1p.gradient (v : W1p mu Omega p) x⟫_ℝ)
      (mu.restrict Omega) :=
    integrable_inner_of_holderConjugate F (W1p.gradient (v : W1p mu Omega p))
  rw [← integral_add hint₁ hint₂]
  refine integral_congr_ae ?_
  filter_upwards [assembleJetLp_apply_ae q f₀ F,
    W1p.coe_ae_eq_toLp_value_gradient (v : W1p mu Omega p)] with x ha hv
  rw [LinearIsometry.coe_toContinuousLinearMap, W1p0.jetₗᵢ_apply, ha, hv,
    innerSL_apply_apply, real_inner_comm, WithLp.prod_inner_apply]
  simp [RCLike.inner_apply, mul_comm]

/-- On an embedded test function `φ ∈ C_c^∞(Ω)`, `W1p0.divergencePairing` evaluates to
`∫_Ω f₀(x) φ(x) dμ(x) + ∫_Ω ⟪F(x), ∇φ(x)⟫ dμ(x)`. -/
theorem W1p0.divergencePairing_apply_ofTestFunctionₗ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (f₀ : Lp ℝ q (mu.restrict Omega)) (F : Lp E q (mu.restrict Omega))
    (phi : 𝓓(Omega, ℝ)) :
    W1p0.divergencePairing p q (f₀, F)
        ⟨W1p.ofTestFunctionₗ mu Omega p phi, W1p.ofTestFunctionₗ_mem_w1p0Submodule phi⟩ =
      (∫ x in Omega, f₀ x * phi x ∂mu) +
        ∫ x in Omega, ⟪F x, _root_.gradient (phi : E → ℝ) x⟫_ℝ ∂mu := by
  rw [W1p0.divergencePairing_apply]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := mu) (p := p) phi] with x hx
    rw [hx]
  · refine integral_congr_ae ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p phi] with x hx
    rw [hx]

end SobolevJet

end JetAndPairing

/-! ### Uniform convexity, Milman–Pettis reflexivity, weak compactness, and separability -/

section ReflexiveAndSeparable

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

omit [FiniteDimensional ℝ E] in
/-- For `1 < p < ∞`, `W^{1,p}(Ω, μ)` is a uniformly convex Banach space. -/
theorem W1p.uniformConvexSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (W1p mu Omega p) := by
  have huc : UniformConvexSpace (Sobolev1JetLp mu Omega p) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  exact Submodule.uniformConvexSpace _

/-- For `1 < p < ∞`, `W^{1,p}_0(Ω, μ)` is a uniformly convex Banach space. -/
theorem W1p0.uniformConvexSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (W1p0 mu Omega p) := by
  have huc : UniformConvexSpace (W1p mu Omega p) := W1p.uniformConvexSpace hp hp_top
  exact Submodule.uniformConvexSpace _

/-- For `1 < p < ∞`, the homogeneous gradient space `D^{1,p}_0(Ω, ν)` is uniformly convex. -/
theorem D1p0.uniformConvexSpace {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    UniformConvexSpace (D1p0 ν Omega p) := by
  have huc : UniformConvexSpace (Lp E p (ν.restrict Omega)) :=
    MeasureTheory.Lp.uniformConvexSpace hp hp_top
  exact Submodule.uniformConvexSpace _

/-- Milman–Pettis reflexivity of `W^{1,p}(Ω, μ)` for `1 < p < ∞`: the canonical evaluation map into
the continuous bidual is surjective. -/
theorem W1p.surjective_inclusionInDoubleDual {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p mu Omega p)) := by
  have huc : UniformConvexSpace (W1p mu Omega p) := W1p.uniformConvexSpace hp hp_top
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Milman–Pettis reflexivity of `W^{1,p}_0(Ω, μ)` for `1 < p < ∞`: the canonical evaluation map
into the continuous bidual is surjective. -/
theorem W1p0.surjective_inclusionInDoubleDual {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p0 mu Omega p)) := by
  have huc : UniformConvexSpace (W1p0 mu Omega p) := W1p0.uniformConvexSpace hp hp_top
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Milman–Pettis reflexivity of `D^{1,p}_0(Ω, ν)` for `1 < p < ∞`: the canonical evaluation map
into the continuous bidual is surjective. -/
theorem D1p0.surjective_inclusionInDoubleDual {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (D1p0 ν Omega p)) := by
  have huc : UniformConvexSpace (D1p0 ν Omega p) := D1p0.uniformConvexSpace hp hp_top
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- Every norm-bounded subset of `W^{1,p}(Ω, μ)` (`1 < p < ∞`) has weakly compact closure. -/
theorem W1p.isCompact_closure_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {s : Set (W1p mu Omega p)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (W1p mu Omega p) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (W1p.surjective_inclusionInDoubleDual hp hp_top) hs

/-- Every norm-bounded subset of `W^{1,p}_0(Ω, μ)` (`1 < p < ∞`) has weakly compact closure. -/
theorem W1p0.isCompact_closure_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {s : Set (W1p0 mu Omega p)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (W1p0 mu Omega p) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (W1p0.surjective_inclusionInDoubleDual hp hp_top) hs

/-- Every norm-bounded subset of `D^{1,p}_0(Ω, ν)` (`1 < p < ∞`) has weakly compact closure. -/
theorem D1p0.isCompact_closure_toWeakSpace {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {s : Set (D1p0 ν Omega p)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (D1p0 ν Omega p) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (D1p0.surjective_inclusionInDoubleDual hp hp_top) hs

/-- Weak sequential compactness of `W^{1,p}(Ω, μ)` (`1 < p < ∞`): every norm-bounded sequence admits
a weakly convergent subsequence. -/
theorem W1p.exists_subseq_tendsto_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → W1p mu Omega p} (hu : IsBounded (range u)) :
    ∃ x : W1p mu Omega p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p mu Omega p) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p mu Omega p) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := W1p mu Omega p)
    (W1p.isCompact_closure_toWeakSpace hp hp_top hu) (fun n ↦ mem_range_self n)

/-- Weak sequential compactness of `W^{1,p}_0(Ω, μ)` (`1 < p < ∞`): every norm-bounded sequence
admits a weakly convergent subsequence. -/
theorem W1p0.exists_subseq_tendsto_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {u : ℕ → W1p0 mu Omega p} (hu : IsBounded (range u)) :
    ∃ x : W1p0 mu Omega p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (W1p0 mu Omega p) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (W1p0 mu Omega p) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := W1p0 mu Omega p)
    (W1p0.isCompact_closure_toWeakSpace hp hp_top hu) (fun n ↦ mem_range_self n)

/-- Weak sequential compactness of `D^{1,p}_0(Ω, ν)` (`1 < p < ∞`): every norm-bounded sequence
admits a weakly convergent subsequence. -/
theorem D1p0.exists_subseq_tendsto_toWeakSpace {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → D1p0 ν Omega p} (hu : IsBounded (range u)) :
    ∃ x : D1p0 ν Omega p, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (D1p0 ν Omega p) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (D1p0 ν Omega p) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := D1p0 ν Omega p)
    (D1p0.isCompact_closure_toWeakSpace hp hp_top hu) (fun n ↦ mem_range_self n)

/-- For `1 ≤ p < ∞`, `W^{1,p}(Ω, μ)` has a second-countable topology. -/
theorem W1p.secondCountableTopology {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    SecondCountableTopology (W1p mu Omega p) := by
  let hp_fact : Fact (p ≠ ∞) := ⟨hp_top⟩
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For `1 ≤ p < ∞`, `W^{1,p}_0(Ω, μ)` has a second-countable topology. -/
theorem W1p0.secondCountableTopology {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    SecondCountableTopology (W1p0 mu Omega p) := by
  have hsc : SecondCountableTopology (W1p mu Omega p) := W1p.secondCountableTopology hp_top
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For `1 ≤ p < ∞`, `D^{1,p}_0(Ω, ν)` has a second-countable topology for any locally compact
finite-on-compacts Borel measure `ν`. -/
theorem D1p0.secondCountableTopology {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    SecondCountableTopology (D1p0 ν Omega p) := by
  let hp_fact : Fact (p ≠ ∞) := ⟨hp_top⟩
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For `1 ≤ p < ∞`, `W^{1,p}(Ω, μ)` is separable. -/
theorem W1p.separableSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (W1p mu Omega p) := by
  have hsc : SecondCountableTopology (W1p mu Omega p) := W1p.secondCountableTopology hp_top
  infer_instance

/-- For `1 ≤ p < ∞`, `W^{1,p}_0(Ω, μ)` is separable. -/
theorem W1p0.separableSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (W1p0 mu Omega p) := by
  have hsc : SecondCountableTopology (W1p0 mu Omega p) := W1p0.secondCountableTopology hp_top
  infer_instance

/-- For `1 ≤ p < ∞`, `D^{1,p}_0(Ω, ν)` is separable. -/
theorem D1p0.separableSpace {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    TopologicalSpace.SeparableSpace (D1p0 ν Omega p) := by
  have hsc : SecondCountableTopology (D1p0 ν Omega p) := D1p0.secondCountableTopology hp_top
  infer_instance

end ReflexiveAndSeparable

end TauCeti
