/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.LineDeriv.Measurable
import TauCeti.Analysis.Sobolev.W1p.Multiplication

/-!
# `C^{1,1}` Boundary Flattening and `W^{2,p}` Pullback

This module provides the geometric and Sobolev-space change-of-variables infrastructure used to
reduce boundary regularity estimates on bounded `C^{1,1}` domains to the flat half-space model:

* **Coordinate-split isometry**: `TauCeti.PDE.splitFirstIsometry` identifies
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` isometrically with `EuclideanSpace ℝ (Fin (m + 1))`,
  mapping the model half-space `normalHalfSpace 0` onto `{x | 0 < x 0}`.
* **Isometric `W^{2,p}` transport**: `TauCeti.PDE.exists_wkp_two_comp_linearIsometryEquiv`
  pulls back `W^{2,p}` functions, gradients, Hessians, and `W^{1,p}_0` boundary values along any
  linear isometry equivalence between finite-dimensional real inner product spaces.
* **Shrunken `C^{1,1}` charts with quantitative Jacobian bounds**:
  `TauCeti.PDE.exists_c11_chart_bounds` extracts from `IsC11Domain` a pair of matched open
  neighborhoods `(U₀, V₀)` around any boundary point `x₀ ∈ frontier Ω` on which `Φ, Ψ` have
  uniformly bounded differentials and uniformly positive Jacobian determinants.
* **`C^{1,1}` `W^{2,p}` pullback**: `TauCeti.PDE.exists_wkp_two_c11_pullback` pulls back
  `u ∈ W^{2,p}(Ω)` along a `C^{1,1}` chart `Ψ : H_V → Ω ⊓ U₀` using Rademacher's theorem and the
  Lipschitz weak-derivative Leibniz rule, giving the transformed weak Hessian up to an explicit
  `O(‖∇u‖)` error, preserving localized `W^{1,p}_0` boundary values, and transforming the
  non-divergence principal part `∑ a_{ij} ∂_i ∂_j u` into `tr (A_flat ∘ D²v)`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric Filter InnerProductSpace
open scoped ENNReal NNReal Topology Gradient ContDiff

namespace TauCeti.PDE

/-! ### Trace and ellipticity identities -/

section TraceEllipticity

/-- The trace `tr (Matrix.toEuclideanCLM A ∘L H)` equals the coordinate contraction
`∑ i, ∑ j, A i j * ⟪H e_i, e_j⟫`. -/
theorem traceCLM_toEuclideanCLM_comp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    traceCLM ℝ (EuclideanSpace ℝ (Fin n))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A ∘L H) =
      ∑ i : Fin n, ∑ j : Fin n,
        A i j * ⟪H (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫_ℝ := by
  let hb := EuclideanSpace.basisFun (Fin n) ℝ
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ hb]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : hb i = EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [hb, EuclideanSpace.single]
  change ⟪hb i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (H (hb i))⟫_ℝ = _
  rw [hbi, Matrix.inner_toEuclideanCLM]
  have hdot : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      (A.mulVec (H (EuclideanSpace.single i (1 : ℝ))).ofLp) =
      (A.mulVec (H (EuclideanSpace.single i (1 : ℝ))).ofLp) i := by
    simp [EuclideanSpace.single, dotProduct]
  rw [hdot, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Conjugating an endomorphism `A` by `DΦ` and `H` by `DΨ` with `DΨ ∘ DΦ = id` preserves
`tr (A ∘ H)`. -/
theorem traceCLM_conj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (DΦ DΨ A H : E →L[ℝ] E)
    (h2 : DΨ ∘L DΦ = ContinuousLinearMap.id ℝ E) :
    traceCLM ℝ E ((DΦ ∘L A ∘L DΦ.adjoint) ∘L (DΨ.adjoint ∘L H ∘L DΨ)) =
      traceCLM ℝ E (A ∘L H) := by
  have hadj : DΦ.adjoint ∘L DΨ.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, h2, ContinuousLinearMap.adjoint_id]
  have hcomp :
      (DΦ ∘L A ∘L DΦ.adjoint) ∘L (DΨ.adjoint ∘L H ∘L DΨ) = (DΦ ∘L A ∘L H) ∘L DΨ := by
    ext x
    have hax : DΦ.adjoint (DΨ.adjoint (H (DΨ x))) = H (DΨ x) := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun T : E →L[ℝ] E ↦ T (H (DΨ x))) hadj
    simp [ContinuousLinearMap.comp_apply, hax]
  rw [hcomp, ContinuousLinearMap.traceCLM_comp_comm]
  have hcomp2 : DΨ ∘L (DΦ ∘L A ∘L H) = A ∘L H := by
    ext x
    have hx : DΨ (DΦ (A (H x))) = A (H x) := by
      simpa [ContinuousLinearMap.comp_apply] using
        congrArg (fun T : E →L[ℝ] E ↦ T (A (H x))) h2
    simp [ContinuousLinearMap.comp_apply, hx]
  rw [hcomp2]

/-- Uniform ellipticity on `Ω` extends by continuity to every point of `closure Ω`. -/
theorem uniformlyEllipticOn_closure_quadratic {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha_cont : ContinuousOn a (closure Ω)) (ha_ell : UniformlyEllipticOn Ω a lam Lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) (ξ : EuclideanSpace ℝ (Fin n)) :
    lam * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ξ, ξ⟫_ℝ := by
  have hq : ContinuousOn (fun y ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a y) ξ, ξ⟫_ℝ) (closure Ω) := by
    let toCLMLin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      { toFun := fun M ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M
        map_add' := fun M N ↦ map_add (Matrix.toEuclideanCLM (𝕜 := ℝ)) M N
        map_smul' := fun r M ↦ map_smul (Matrix.toEuclideanCLM (𝕜 := ℝ)) r M }
    have hclm : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) M) :=
      toCLMLin.continuous_of_finiteDimensional
    exact (((hclm.comp_continuousOn ha_cont).clm_apply continuousOn_const).inner
      continuousOn_const)
  have hmem : ∀ᶠ y in 𝓝[Ω] x, lam * ‖ξ‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a y) ξ, ξ⟫_ℝ :=
    eventually_nhdsWithin_of_forall fun y hy ↦ by
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
      simpa [Matrix.toQuadraticForm'_apply] using ((uniformlyEllipticOn_iff.1 ha_ell).2.2 hy).1 ξ
  have hne : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have htend : Tendsto (fun y ↦ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a y) ξ, ξ⟫_ℝ)
      (𝓝[Ω] x) (𝓝 ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (a x) ξ, ξ⟫_ℝ) :=
    (hq x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact ge_of_tendsto htend hmem

/-- Operator-norm bound `‖Matrix.toEuclideanCLM (a x)‖ ≤ Lam` for uniformly elliptic `a` on `Ω`. -/
theorem norm_toEuclideanCLM_le_of_uniformlyEllipticOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (ha_ell : UniformlyEllipticOn Ω a lam Lam) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (a x)‖ ≤ Lam := by
  have hLam : 0 ≤ Lam := (uniformlyEllipticOn_iff.1 ha_ell).1.le.trans
    (uniformlyEllipticOn_iff.1 ha_ell).2.1
  refine ContinuousLinearMap.opNorm_le_bound _ hLam fun ξ ↦ ?_
  exact (norm_toEuclideanCLM_apply_le (a x) ξ).trans
    (mul_le_mul_of_nonneg_right (ha_ell.opNorm_matrixBilinearForm_le hx) (norm_nonneg ξ))

end TraceEllipticity

/-! ### Isometric coordinate split and `W^{2,p}` transport along linear isometries -/

section IsometryTransport

/-- Linear isometry equivalence identifying `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))` with
`EuclideanSpace ℝ (Fin (m + 1))` by placing the scalar factor in coordinate `0`. -/
def splitFirstIsometry (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := WithLp.toLp 2 (Fin.cons (WithLp.ofLp y).1 (WithLp.ofLp (WithLp.ofLp y).2))
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin m ↦ x i.succ))
  map_add' y₁ y₂ := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.cons_zero, Fin.cons_succ]
  map_smul' c y := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.cons_zero, Fin.cons_succ]
  left_inv y := by
    apply WithLp.ofLp_injective 2
    ext
    · simp [Fin.cons_zero]
    · simp [Fin.cons_succ]
  right_inv x := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [Fin.cons_zero, Fin.cons_succ]
  norm_map' y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs]

@[simp]
theorem splitFirstIsometry_apply_zero (m : ℕ)
    (y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    splitFirstIsometry m y 0 = y.fst := by
  simp [splitFirstIsometry, Fin.cons_zero]

@[simp]
theorem splitFirstIsometry_symm_fst (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ((splitFirstIsometry m).symm x).fst = x 0 := by
  rw [← splitFirstIsometry_apply_zero m ((splitFirstIsometry m).symm x),
    LinearIsometryEquiv.apply_symm_apply]

/-- Pullback of `lpNorm` along a linear isometry equivalence preserves the `Lᵖ` norm identically. -/
theorem lpNorm_comp_linearIsometryEquiv {F F' G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    [NormedAddCommGroup G]
    (e : F ≃ₗᵢ[ℝ] F') {s : Set F'} (hs : MeasurableSet s)
    {f : F' → G} (hf : AEStronglyMeasurable f (volume.restrict s)) (p : ℝ≥0∞) :
    lpNorm (fun x ↦ f (e x)) p (volume.restrict (e ⁻¹' s)) =
      lpNorm f p (volume.restrict s) := by
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' s)) (volume.restrict s) :=
    e.measurePreserving.restrict_preimage hs
  have heq : eLpNorm (f ∘ e) p (volume.restrict (e ⁻¹' s)) =
      eLpNorm f p (volume.restrict s) :=
    eLpNorm_comp_measurePreserving hf hmp
  simpa only [lpNorm, Function.comp_def] using congrArg ENNReal.toReal heq

/-- Each component `⟪∇u, c⟫` of the weak gradient of `u ∈ W^{2,p}(W)` is the value of an element
`d ∈ W^{1,p}(W)` whose weak gradient has components `⟪D²u f, c⟫`. -/
theorem exists_w1p_value_eq_inner_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Opens E} (u : Wkp mu W p 2) (c : E) :
    ∃ d : W1p mu W p,
      W1p.value d =ᵐ[mu.restrict W]
        (fun y ↦ ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y, c⟫_ℝ) ∧
      ∀ f : E, (fun y ↦ ⟪W1p.gradient d y, f⟫_ℝ) =ᵐ[mu.restrict W]
        fun y ↦ ⟪Wkp.iteratedGradient 1 u y f, c⟫_ℝ := by
  set g := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 1 u c
  have h1 : HasWeakLineDerivOn mu W (Wkp.value 2 u) (fun y ↦ ⟪g y, c⟫_ℝ) c := by
    have h := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 u)).hasWeakLineDerivOn c
    rw [Wkp.value_firstOrder, Wkp.gradient_firstOrder_one] at h
    simpa only [innerSL_apply_apply] using h
  have hvd : W1p.value d =ᵐ[mu.restrict W] (fun y ↦ ⟪g y, c⟫_ℝ) := by
    rw [← Wkp.value_one]
    exact hd.ae_eq h1
  refine ⟨d, hvd, fun f ↦ ?_⟩
  have h2 : HasWeakLineDerivOn mu W (fun y ↦ ⟪g y, c⟫_ℝ)
      (fun y ↦ ⟪Wkp.iteratedGradient 1 u y f, c⟫_ℝ) f := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm c] using
      ((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ c)).hasWeakLineDerivOn f
  have h3 : HasWeakLineDerivOn mu W (fun y ↦ ⟪g y, c⟫_ℝ)
      (fun y ↦ ⟪W1p.gradient d y, f⟫_ℝ) f := by
    simpa only [innerSL_apply_apply] using
      ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn f).congr_ae hvd
  exact h3.ae_eq h2

/-- **Isometric transport of `W^{2,p}` functions between inner product spaces.** Precomposition
with a linear isometry equivalence `e : F ≃ₗᵢ[ℝ] F'` lifts `u ∈ W^{2,p}(V)` to `w ∈ W^{2,p}(U)`
for `U = e⁻¹(V)`, transforming value, gradient, Hessian, and `W^{1,p}_0` boundary values
isometrically. -/
theorem exists_wkp_two_comp_linearIsometryEquiv {F F' : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [MeasurableSpace F'] [BorelSpace F']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : F ≃ₗᵢ[ℝ] F') {U : Opens F} {V : Opens F'}
    (hUV : (U : Set F) = e ⁻¹' V) (u : Wkp (volume : Measure F') V p 2) :
    ∃ w : Wkp (volume : Measure F) U p 2,
      Wkp.firstOrder 1 w =
        W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV (Wkp.firstOrder 1 u) ∧
      Wkp.value 2 w =ᵐ[volume.restrict U] (fun x ↦ Wkp.value 2 u (e x)) ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) =ᵐ[volume.restrict U]
        (fun x ↦ e.symm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x))) ∧
      Wkp.iteratedGradient 1 w =ᵐ[volume.restrict U]
        (fun x ↦ (e.symm : F' →L[ℝ] F) ∘L Wkp.iteratedGradient 1 u (e x) ∘L
          (e : F →L[ℝ] F')) := by
  set T := W1p.compAffineIsometryEquivL (p := p) e.toAffineIsometryEquiv hUV
  have he_lin : e.toAffineIsometryEquiv.linearIsometryEquiv = e := rfl
  have hmp : MeasurePreserving e (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    rw [hUV]
    exact e.measurePreserving.restrict_preimage V.isOpen.measurableSet
  set u₁ := Wkp.firstOrder 1 u
  have hgrad : W1p.gradient u₁ = Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) :=
    Wkp.gradient_firstOrder_one u
  have hval := Wkp.value_firstOrder 1 u
  choose d hdv hdg using exists_w1p_value_eq_inner_gradient u
  set w₁ := T u₁
  have hw₁ (c : F) : (fun x ↦ ⟪W1p.gradient w₁ x, c⟫_ℝ) =ᵐ[volume.restrict U]
      W1p.value (T (d (e c))) := by
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u₁,
      W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV (d (e c)),
      hmp.quasiMeasurePreserving.ae (hdv (e c))] with x h1 h2 h3
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, he_lin] at h1 h2
    rw [h1, h2, h3, hgrad]
    simpa using e.symm.inner_map_eq_flip (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (e x)) c
  have hD (c f : F) : HasWeakLineDerivOn volume U (fun x ↦ ⟪W1p.gradient w₁ x, c⟫_ℝ)
      (fun x ↦ ⟪W1p.gradient (T (d (e c))) x, f⟫_ℝ) f := by
    simpa only [innerSL_apply_apply] using
      ((W1p.hasWeakFDerivOn (T (d (e c)))).hasWeakLineDerivOn f).congr_ae (hw₁ c).symm
  have hDe (c f : F) : (fun x ↦ ⟪W1p.gradient (T (d (e c))) x, f⟫_ℝ) =ᵐ[volume.restrict U]
      fun x ↦ ⟪((e.symm : F' →L[ℝ] F) ∘L Wkp.iteratedGradient 1 u (e x) ∘L
        (e : F →L[ℝ] F')) f, c⟫_ℝ := by
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV (d (e c)),
      hmp.quasiMeasurePreserving.ae (hdg (e c) (e f))] with x h1 h2
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, he_lin] at h1
    rw [h1]
    have hsym : ⟪e.symm (W1p.gradient (d (e c)) (e x)), f⟫_ℝ =
        ⟪W1p.gradient (d (e c)) (e x), e f⟫_ℝ := by
      simpa using e.symm.inner_map_eq_flip (W1p.gradient (d (e c)) (e x)) f
    have hsym2 : ⟪e.symm (Wkp.iteratedGradient 1 u (e x) (e f)), c⟫_ℝ =
        ⟪Wkp.iteratedGradient 1 u (e x) (e f), e c⟫_ℝ := by
      simpa using e.symm.inner_map_eq_flip (Wkp.iteratedGradient 1 u (e x) (e f)) c
    change ⟪e.symm (W1p.gradient (d (e c)) (e x)), f⟫_ℝ =
      ⟪e.symm (Wkp.iteratedGradient 1 u (e x) (e f)), c⟫_ℝ
    exact hsym.trans (h2.trans hsym2.symm)
  set b := stdOrthonormalBasis ℝ F
  obtain ⟨w, hw⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn w₁ b fun i j ↦
    ⟨(innerSL ℝ (b i)).compLp (W1p.gradient (T (d (e (b j))))),
      (hD (b j) (b i)).congr_ae_deriv (by
        filter_upwards [(innerSL ℝ (b i)).coeFn_compLp (W1p.gradient (T (d (e (b j)))))]
          with x hx
        rw [hx, innerSL_apply_apply, real_inner_comm])⟩
  have hfo : Wkp.firstOrder 1 w = w₁ := by rw [Wkp.firstOrder_one, hw]
  refine ⟨w, hfo, ?_, ?_, ?_⟩
  · rw [← Wkp.value_firstOrder 1 w, hfo]
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u₁] with x hx
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv] at hx
    rw [hx, hval]
  · rw [← Wkp.gradient_firstOrder_one w, hfo]
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u₁]
      with x hx
    simp only [LinearIsometryEquiv.coe_toAffineIsometryEquiv, he_lin] at hx
    rw [hx, hgrad]
  · have hentry (c f : F) : (fun x ↦ ⟪Wkp.iteratedGradient 1 w x f, c⟫_ℝ) =ᵐ[volume.restrict U]
        fun x ↦ ⟪((e.symm : F' →L[ℝ] F) ∘L Wkp.iteratedGradient 1 u (e x) ∘L
          (e : F →L[ℝ] F')) f, c⟫_ℝ := by
      have h := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp
        (innerSL ℝ c)).hasWeakLineDerivOn f
      rw [hw, Wkp.iteratedGradient_zero (mu := volume) (Omega := U) (p := p) w₁] at h
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm _ c] at h
      exact (h.ae_eq (hD c f)).trans (hDe c f)
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hentry (b j) (b i)] with x hx
    exact ContinuousLinearMap.coe_injective (b.toBasis.ext fun i ↦
      InnerProductSpace.ext_inner_right_basis b.toBasis fun j ↦ by simpa using hx i j)

end IsometryTransport

/-! ### Shrinking `C^{1,1}` boundary charts with quantitative bounds -/

section C11Chart

/-- On an open set where `Φ` and `Ψ` are `C¹` mutual inverses, `DΨ(Φ x) ∘ DΦ(x) = id`. -/
theorem fderiv_comp_fderiv_of_leftInvOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) {Φ Ψ : E → E}
    (hΦ : ContDiffOn ℝ 1 Φ U) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hmaps : MapsTo Φ U V) (hleft : LeftInvOn Ψ Φ U) {x : E} (hx : x ∈ U) :
    fderiv ℝ Ψ (Φ x) ∘L fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E := by
  have hΦd : DifferentiableAt ℝ Φ x := (hΦ.differentiableOn one_ne_zero x hx).differentiableAt
    (hU.mem_nhds hx)
  have hΨd : DifferentiableAt ℝ Ψ (Φ x) :=
    (hΨ.differentiableOn one_ne_zero (Φ x) (hmaps hx)).differentiableAt (hV.mem_nhds (hmaps hx))
  have hev : (Ψ ∘ Φ) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun z hz ↦ hleft hz
  rw [← fderiv_comp x hΨd hΦd, hev.fderiv_eq, fderiv_id]

/-- Extract from a `C^{1,1}` domain `Ω` around any boundary point `x₀ ∈ frontier Ω` a pair of
matched open charts `(U₀, V₀)` on which `Φ, Ψ` are mutual `C^{1,1}` diffeomorphisms with
uniformly bounded differentials and uniformly positive Jacobian determinants. -/
theorem exists_c11_chart_bounds {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (U₀ V₀ : Opens (EuclideanSpace ℝ (Fin n)))
      (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (K : ℝ≥0) (L c : ℝ),
      x₀ ∈ U₀ ∧ Φ x₀ ∈ V₀ ∧ 0 < L ∧ 0 < c ∧
      MapsTo Φ U₀ V₀ ∧ MapsTo Ψ V₀ U₀ ∧ LeftInvOn Ψ Φ U₀ ∧ RightInvOn Ψ Φ V₀ ∧
      ContDiffOn ℝ 1 Φ U₀ ∧ ContDiffOn ℝ 1 Ψ V₀ ∧
      LipschitzOnWith K (fderiv ℝ Φ) U₀ ∧ LipschitzOnWith K (fderiv ℝ Ψ) V₀ ∧
      (∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L) ∧
      (∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L) ∧
      (∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Φ x).det|) ∧
      (∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det|) ∧
      (∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))), x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) := by
  obtain ⟨U, V, Φ, Ψ, K, hUo, hVo, hx₀U, hΦmaps, hΨmaps, hleft, hright, hΦcd, hΨcd, hΦlip, hΨlip,
    hflat⟩ := ((isC11Domain_iff hn Ω).1 hΩ).2.2.2 x₀ hx₀
  obtain ⟨rU, hrU, hcbU⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀U
  have hcbU' : closedBall x₀ (rU / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hrU)).trans hcbU
  obtain ⟨rV, hrV, hcbV⟩ := Metric.isOpen_iff.1 hVo (Φ x₀) (hΦmaps hx₀U)
  have hcbV' : closedBall (Φ x₀) (rV / 2) ⊆ V :=
    (closedBall_subset_ball (half_lt_self hrV)).trans hcbV
  -- Construct matched open neighborhoods `U₀ ⊆ ball x₀ (rU / 2)` and `V₀ ⊆ ball (Φ x₀) (rV / 2)`.
  have hU₀o : IsOpen (ball x₀ (rU / 2) ∩ Φ ⁻¹' ball (Φ x₀) (rV / 2)) := by
    have hsub : ball x₀ (rU / 2) ⊆ U := ball_subset_closedBall.trans hcbU'
    have hcont : ContinuousOn Φ (ball x₀ (rU / 2)) := hΦcd.continuousOn.mono hsub
    simpa [Set.inter_comm] using hcont.isOpen_inter_preimage isOpen_ball isOpen_ball
  obtain ⟨U₀, hU₀_eq⟩ : ∃ U₀ : Opens (EuclideanSpace ℝ (Fin n)),
      (U₀ : Set (EuclideanSpace ℝ (Fin n))) = ball x₀ (rU / 2) ∩ Φ ⁻¹' ball (Φ x₀) (rV / 2) :=
    ⟨⟨_, hU₀o⟩, rfl⟩
  have hV₀o : IsOpen (ball (Φ x₀) (rV / 2) ∩ Ψ ⁻¹' (U₀ : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hsub : ball (Φ x₀) (rV / 2) ⊆ V := ball_subset_closedBall.trans hcbV'
    have hcont : ContinuousOn Ψ (ball (Φ x₀) (rV / 2)) := hΨcd.continuousOn.mono hsub
    simpa [Set.inter_comm] using hcont.isOpen_inter_preimage isOpen_ball U₀.isOpen
  obtain ⟨V₀, hV₀_eq⟩ : ∃ V₀ : Opens (EuclideanSpace ℝ (Fin n)),
      (V₀ : Set (EuclideanSpace ℝ (Fin n))) =
        ball (Φ x₀) (rV / 2) ∩ Ψ ⁻¹' (U₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨⟨_, hV₀o⟩, rfl⟩
  have hU₀sub : (U₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall x₀ (rU / 2) := fun x hx ↦ by
    rw [hU₀_eq] at hx
    exact ball_subset_closedBall hx.1
  have hV₀sub : (V₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall (Φ x₀) (rV / 2) := fun y hy ↦ by
    rw [hV₀_eq] at hy
    exact ball_subset_closedBall hy.1
  have hU₀U : (U₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ U := hU₀sub.trans hcbU'
  have hV₀V : (V₀ : Set (EuclideanSpace ℝ (Fin n))) ⊆ V := hV₀sub.trans hcbV'
  have hΦdf_cont : ContinuousOn (fderiv ℝ Φ) (closedBall x₀ (rU / 2)) :=
    (hΦcd.continuousOn_fderiv_of_isOpen hUo le_rfl).mono hcbU'
  have hΨdf_cont : ContinuousOn (fderiv ℝ Ψ) (closedBall (Φ x₀) (rV / 2)) :=
    (hΨcd.continuousOn_fderiv_of_isOpen hVo le_rfl).mono hcbV'
  obtain ⟨L₁, hL₁⟩ := (isCompact_closedBall x₀ (rU / 2)).exists_bound_of_continuousOn hΦdf_cont
  obtain ⟨L₂, hL₂⟩ := (isCompact_closedBall (Φ x₀) (rV / 2)).exists_bound_of_continuousOn hΨdf_cont
  have hdet_cont : Continuous (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      |T.det|) :=
    continuous_abs.comp (ContinuousLinearMap.continuous_det (𝕜 := ℝ))
  have hΦdet_ne : ∀ x ∈ closedBall x₀ (rU / 2), |(fderiv ℝ Φ x).det| ≠ 0 := fun x hx ↦ by
    have hcomp := fderiv_comp_fderiv_of_leftInvOn hUo hVo hΦcd hΨcd hΦmaps hleft (hcbU' hx)
    have hlin : (fderiv ℝ Ψ (Φ x)).toLinearMap.comp (fderiv ℝ Φ x).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hcomp
    have hmul : (fderiv ℝ Ψ (Φ x)).det * (fderiv ℝ Φ x).det = 1 := by
      change LinearMap.det (fderiv ℝ Ψ (Φ x)).toLinearMap *
        LinearMap.det (fderiv ℝ Φ x).toLinearMap = 1
      rw [← LinearMap.det_comp, hlin, LinearMap.det_id]
    exact abs_ne_zero.2 (right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero))
  have hΨdet_ne : ∀ y ∈ closedBall (Φ x₀) (rV / 2), |(fderiv ℝ Ψ y).det| ≠ 0 := fun y hy ↦ by
    have hcomp := fderiv_comp_fderiv_of_leftInvOn hVo hUo hΨcd hΦcd hΨmaps hright (hcbV' hy)
    have hlin : (fderiv ℝ Φ (Ψ y)).toLinearMap.comp (fderiv ℝ Ψ y).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hcomp
    have hmul : (fderiv ℝ Φ (Ψ y)).det * (fderiv ℝ Ψ y).det = 1 := by
      change LinearMap.det (fderiv ℝ Φ (Ψ y)).toLinearMap *
        LinearMap.det (fderiv ℝ Ψ y).toLinearMap = 1
      rw [← LinearMap.det_comp, hlin, LinearMap.det_id]
    exact abs_ne_zero.2 (right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero))
  obtain ⟨x_min, hx_min, hminΦ⟩ :=
    (isCompact_closedBall x₀ (rU / 2)).exists_isMinOn
      (nonempty_closedBall.2 (half_pos hrU).le) (hdet_cont.comp_continuousOn hΦdf_cont)
  obtain ⟨y_min, hy_min, hminΨ⟩ :=
    (isCompact_closedBall (Φ x₀) (rV / 2)).exists_isMinOn
      (nonempty_closedBall.2 (half_pos hrV).le) (hdet_cont.comp_continuousOn hΨdf_cont)
  obtain ⟨L, hL_eq⟩ : ∃ L : ℝ, L = max 1 (max L₁ L₂) := ⟨_, rfl⟩
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = min |(fderiv ℝ Φ x_min).det| |(fderiv ℝ Ψ y_min).det| := ⟨_, rfl⟩
  have hLpos : 0 < L := hL_eq ▸ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcpos : 0 < c := hc_eq ▸ lt_min
    (lt_of_le_of_ne (abs_nonneg _) (hΦdet_ne x_min hx_min).symm)
    (lt_of_le_of_ne (abs_nonneg _) (hΨdet_ne y_min hy_min).symm)
  have hx₀U₀ : x₀ ∈ U₀ := by
    change x₀ ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n)))
    rw [hU₀_eq]
    exact ⟨mem_ball_self (half_pos hrU), Set.mem_preimage.2 (mem_ball_self (half_pos hrV))⟩
  have hy₀V₀ : Φ x₀ ∈ V₀ := by
    change Φ x₀ ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n)))
    rw [hV₀_eq]
    refine ⟨mem_ball_self (half_pos hrV), Set.mem_preimage.2 ?_⟩
    rw [hleft hx₀U]
    exact hx₀U₀
  have hΦmaps₀ : MapsTo Φ U₀ V₀ := fun x hx ↦ by
    have hx' : x ∈ ball x₀ (rU / 2) ∩ Φ ⁻¹' ball (Φ x₀) (rV / 2) := hU₀_eq ▸ hx
    rw [hV₀_eq]
    refine ⟨hx'.2, Set.mem_preimage.2 ?_⟩
    rw [hleft (hU₀U hx)]
    exact hx
  have hΨmaps₀ : MapsTo Ψ V₀ U₀ := fun y hy ↦ (hV₀_eq ▸ hy).2
  have hΦL₀ : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L := fun x hx ↦
    hL_eq ▸ (hL₁ x (hU₀sub hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hΨL₀ : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L := fun y hy ↦
    hL_eq ▸ (hL₂ y (hV₀sub hy)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hΦdet₀ : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Φ x).det| := fun x hx ↦
    hc_eq ▸ (min_le_left _ _).trans (hminΦ (hU₀sub hx))
  have hΨdet₀ : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det| := fun y hy ↦
    hc_eq ▸ (min_le_right _ _).trans (hminΨ (hV₀sub hy))
  have hflat₀ : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))), x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩ :=
    fun x hx ↦ hflat x (hU₀U hx)
  exact ⟨U₀, V₀, Φ, Ψ, K, L, c, hx₀U₀, hy₀V₀, hLpos, hcpos, hΦmaps₀, hΨmaps₀,
    hleft.mono hU₀U, hright.mono hV₀V, hΦcd.mono hU₀U, hΨcd.mono hV₀V,
    hΦlip.mono hU₀U, hΨlip.mono hV₀V, hΦL₀, hΨL₀, hΦdet₀, hΨdet₀, hflat₀⟩

end C11Chart

/-! ### `W^{2,p}` pullback along a `C^{1,1}` diffeomorphism -/

section C11Pullback

private theorem lipschitzOnWith_inner_fderiv {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hΨlip : LipschitzOnWith K (fderiv ℝ Ψ) V) (j k : Fin n) :
    LipschitzOnWith K
      (fun z ↦ ⟪fderiv ℝ Ψ z (EuclideanSpace.single j (1 : ℝ)),
        EuclideanSpace.single k (1 : ℝ)⟫_ℝ) V := by
  have hnorm (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [Real.dist_eq, ← inner_sub_left]
  change |⟪(fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂) (EuclideanSpace.single j (1 : ℝ)),
      EuclideanSpace.single k (1 : ℝ)⟫_ℝ| ≤ _
  have h1 : |⟪(fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂) (EuclideanSpace.single j (1 : ℝ)),
      EuclideanSpace.single k (1 : ℝ)⟫_ℝ| ≤
      ‖fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂‖ := by
    calc |⟪(fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂) (EuclideanSpace.single j (1 : ℝ)),
            EuclideanSpace.single k (1 : ℝ)⟫_ℝ|
        ≤ ‖(fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂) (EuclideanSpace.single j (1 : ℝ))‖ *
            ‖EuclideanSpace.single k (1 : ℝ)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) *
            ‖EuclideanSpace.single k (1 : ℝ)‖ := by
          gcongr
          exact (fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂).le_opNorm _
      _ = ‖fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂‖ := by rw [hnorm j, hnorm k, mul_one, mul_one]
  exact h1.trans (by simpa [dist_eq_norm] using hΨlip.dist_le_mul z₁ hz₁ z₂ hz₂)

private theorem norm_lineDeriv_le_of_lipschitzOnWith {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s)
    {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f s) {x : E} (hx : x ∈ s) (v : E) :
    ‖lineDeriv ℝ f x v‖ ≤ K * ‖v‖ := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_real
  have hev : g =ᶠ[𝓝 x] f := Filter.eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ (hgf hy).symm
  rw [← hev.lineDeriv_eq]
  exact norm_lineDeriv_le_of_lipschitz ℝ hg

private theorem opNorm_le_of_abs_inner_single_le {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (hT : ∀ i j : Fin n,
      |⟪T (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ| ≤ M) :
    ‖T‖ ≤ (n : ℝ) ^ 2 * M := by
  have hnorm (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  have hξ : ξ = ∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hTξ : T ξ = ∑ i : Fin n, ξ i • T (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [hξ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul T (ξ i) _
  have hrow (i : Fin n) : ‖T (EuclideanSpace.single i (1 : ℝ))‖ ≤ (n : ℝ) * M := by
    have hv : T (EuclideanSpace.single i (1 : ℝ)) =
        ∑ j : Fin n, ⟪T (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ •
          EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply,
        EuclideanSpace.inner_single_right]
    conv_lhs => rw [hv]
    calc ‖∑ j : Fin n, ⟪T (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ •
            EuclideanSpace.single j (1 : ℝ)‖
        ≤ ∑ j : Fin n, ‖⟪T (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single j (1 : ℝ)⟫_ℝ • EuclideanSpace.single j (1 : ℝ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, M := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, hnorm j, mul_one]
          exact hT i j
      _ = (n : ℝ) * M := by simp
  rw [hTξ]
  calc ‖∑ i : Fin n, ξ i • T (EuclideanSpace.single i (1 : ℝ))‖
      ≤ ∑ i : Fin n, ‖ξ i • T (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖ξ‖ * ((n : ℝ) * M) := Finset.sum_le_sum fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i)
          (hrow i) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) ^ 2 * M * ‖ξ‖ := by simp; ring

private theorem memLp_finset_sum_aux {E F ι : Type*} [MeasurableSpace E]
    {μ : Measure E} [NormedAddCommGroup F] {p : ℝ≥0∞} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hsum]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Second-order `W^{2,p}` pullback along a `C^{1,1}` chart.** Let `(U₀, V₀, Φ, Ψ)` be a
shrunken `C^{1,1}` boundary chart flattening `Ω ∩ U₀` onto `H_V = {y ∈ V₀ | 0 < y 0}`. Then
every `u ∈ W^{2,p}(Ω)` pulls back to `v ∈ W^{2,p}(H_V)` with value `u ∘ Ψ`, gradient
`(DΨ)† (∇u ∘ Ψ)`, and weak Hessian `D²v = (DΨ)† ∘ D²u(Ψ ·) ∘ DΨ + R` with
`‖R‖ ≤ n³ K ‖∇u ∘ Ψ‖` a.e. -/
theorem exists_wkp_two_c11_pullback {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin n))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin n))) =
      {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩} ∩ V₀)
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0} {L c : ℝ}
    (hc : 0 < c)
    (hΨmaps : MapsTo Ψ V₀ U₀) (hright : RightInvOn Ψ Φ V₀)
    (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΨlip : LipschitzOnWith K (fderiv ℝ Ψ) V₀)
    (hΨL : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L)
    (hΨdet : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) ↔ 0 < Φ x ⟨0, hn⟩)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2) :
    ∃ v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) H_V p 2,
      Wkp.value 2 v =ᵐ[volume.restrict H_V] (fun y ↦ Wkp.value 2 u (Ψ y)) ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v) =ᵐ[volume.restrict H_V]
        (fun y ↦ (fderiv ℝ Ψ y).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y))) ∧
      (∀ᵐ y ∂volume.restrict (H_V : Set (EuclideanSpace ℝ (Fin n))),
        ‖Wkp.iteratedGradient 1 v y -
          (fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y‖ ≤
            (n : ℝ) ^ 3 * (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖) := by
  have hnorm (i : Fin n) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  have hHV_V₀ : (H_V : Set (EuclideanSpace ℝ (Fin n))) ⊆ V₀ := fun y hy ↦ (hH_V ▸ hy).2
  let Ω_U : Opens (EuclideanSpace ℝ (Fin n)) := Omega ⊓ U₀
  have hΨmaps_sub : MapsTo Ψ H_V Ω_U := fun y hy ↦ by
    rw [hH_V] at hy
    have hyU : Ψ y ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))) := hΨmaps hy.2
    have hpos : 0 < Φ (Ψ y) ⟨0, hn⟩ := by rw [hright hy.2]; exact hy.1
    exact ⟨(hflat (Ψ y) hyU).2 hpos, hyU⟩
  have hΨd : DifferentiableOn ℝ Ψ H_V := (hΨcd.differentiableOn one_ne_zero).mono hHV_V₀
  have hΨinj : InjOn Ψ H_V := hright.injOn.mono hHV_V₀
  have hΨL' : ∀ y ∈ (H_V : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L :=
    fun y hy ↦ hΨL y (hHV_V₀ hy)
  have hΨdet' : ∀ y ∈ (H_V : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det| :=
    fun y hy ↦ hΨdet y (hHV_V₀ hy)
  have hmap_le := map_restrict_le_smul_restrict_of_differentiableOn volume
    H_V.isOpen hΨd hΨinj hΨmaps_sub hc hΨdet'
  have hΨaem : AEMeasurable Ψ (volume.restrict (H_V : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΨd.continuousOn.aemeasurable H_V.isOpen.measurableSet
  have hae_pull : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict (Ω_U : Set (EuclideanSpace ℝ (Fin n))), P x) →
      ∀ᵐ y ∂volume.restrict (H_V : Set (EuclideanSpace ℝ (Fin n))), P (Ψ y) := fun hP ↦
    ae_comp_of_map_absolutelyContinuous hΨaem (Measure.absolutelyContinuous_of_le_smul hmap_le) hP
  set T : W1p volume Ω_U p →L[ℝ] W1p volume H_V p :=
    W1p.compL Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
  set uU : Wkp volume Ω_U p 2 := Wkp.restrictL (inf_le_left : Ω_U ≤ Omega) 2 u
  set v₁ : W1p volume H_V p := T (Wkp.firstOrder 1 uU)
  have huU_val : Wkp.value 2 uU =ᵐ[volume.restrict Ω_U] Wkp.value 2 u :=
    Wkp.value_restrictL_ae (inf_le_left : Ω_U ≤ Omega) 2 u
  have huU_grad : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 uU) =ᵐ[volume.restrict Ω_U]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) := by
    have hlo : Wkp.lowerOrder 1 uU =
        Wkp.restrictL (inf_le_left : Ω_U ≤ Omega) 1 (Wkp.lowerOrder 1 u) :=
      Wkp.lowerOrder_restrictL (inf_le_left : Ω_U ≤ Omega) 1 u
    rw [hlo]
    exact Wkp.iteratedGradient_restrictL_ae (inf_le_left : Ω_U ≤ Omega) 0 (Wkp.lowerOrder 1 u)
  have huU_hess : Wkp.iteratedGradient 1 uU =ᵐ[volume.restrict Ω_U] Wkp.iteratedGradient 1 u :=
    Wkp.iteratedGradient_restrictL_ae (inf_le_left : Ω_U ≤ Omega) 1 u
  have hv₁_val : W1p.value v₁ =ᵐ[volume.restrict H_V] fun y ↦ Wkp.value 2 u (Ψ y) := by
    filter_upwards [W1p.value_compL_ae Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
        (Wkp.firstOrder 1 uU), hae_pull huU_val] with y h1 h2
    rw [h1, Wkp.value_firstOrder, h2]
  have hv₁_grad : W1p.gradient v₁ =ᵐ[volume.restrict H_V]
      fun y ↦ (fderiv ℝ Ψ y).adjoint (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)) := by
    filter_upwards [W1p.gradient_compL_ae Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
        (Wkp.firstOrder 1 uU), hae_pull huU_grad] with y h1 h2
    rw [h1, Wkp.gradient_firstOrder_one, h2]
  choose d hdv hdg using fun k : Fin n ↦
    exists_w1p_value_eq_inner_gradient uU (EuclideanSpace.single k (1 : ℝ))
  let ψjk (j k : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
    ⟪fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single k (1 : ℝ)⟫_ℝ
  have hψjk_lip (j k : Fin n) : LipschitzOnWith K (ψjk j k) H_V :=
    (lipschitzOnWith_inner_fderiv hΨlip j k).mono hHV_V₀
  have hψjk_bdd (j k : Fin n) :
      ∀ y ∈ (H_V : Set (EuclideanSpace ℝ (Fin n))), ‖ψjk j k y‖ ≤ L := fun y hy ↦ by
    rw [Real.norm_eq_abs]
    calc |⟪fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ)),
            EuclideanSpace.single k (1 : ℝ)⟫_ℝ|
        ≤ ‖fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ))‖ *
            ‖EuclideanSpace.single k (1 : ℝ)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖fderiv ℝ Ψ y‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) *
            ‖EuclideanSpace.single k (1 : ℝ)‖ := by gcongr; exact (fderiv ℝ Ψ y).le_opNorm _
      _ ≤ L := by rw [hnorm j, hnorm k, mul_one, mul_one]; exact hΨL' y hy
  have hterm_deriv (i j k : Fin n) :
      HasWeakLineDerivOn volume H_V
        (fun y ↦ ψjk j k y * W1p.value (T (d k)) y)
        (fun y ↦ ψjk j k y * ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
          lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) * W1p.value (T (d k)) y)
        (EuclideanSpace.single i (1 : ℝ)) := by
    have hd_line : HasWeakLineDerivOn volume H_V (W1p.value (T (d k)))
        (fun y ↦ ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
        (EuclideanSpace.single i (1 : ℝ)) := by
      simpa only [innerSL_apply_apply] using
        (W1p.hasWeakFDerivOn (T (d k))).hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ))
    simpa only [smul_eq_mul] using hd_line.lipschitzOnWith_smul (hψjk_lip j k)
  have hterm_memLp (i j k : Fin n) :
      MemLp (fun y ↦ ψjk j k y * ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
          lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) * W1p.value (T (d k)) y)
        p (volume.restrict H_V) := by
    have hψ_top : MemLp (ψjk j k) ⊤ (volume.restrict H_V) :=
      memLp_top_of_bound ((hψjk_lip j k).continuousOn.aestronglyMeasurable H_V.isOpen.measurableSet)
        L ((ae_restrict_mem H_V.isOpen.measurableSet).mono (hψjk_bdd j k))
    have hgrad_lp : MemLp (fun y ↦ ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
        p (volume.restrict H_V) := by
      have h := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
        (Lp.memLp (W1p.gradient (T (d k))))
      exact h.ae_eq (Filter.Eventually.of_forall fun y ↦ real_inner_comm _ _)
    have hld_top : MemLp (fun y ↦ lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)))
        ⊤ (volume.restrict H_V) :=
      (hψjk_lip j k).memLp_lineDeriv H_V.isOpen (EuclideanSpace.single i (1 : ℝ))
    exact (hψ_top.smul hgrad_lp).add (hld_top.smul (Lp.memLp (W1p.value (T (d k)))))
  let hbasis := EuclideanSpace.basisFun (Fin n) ℝ
  have hbi (i : Fin n) : hbasis i = EuclideanSpace.single i (1 : ℝ) := by
    ext r
    simp [hbasis, EuclideanSpace.single]
  have hcomp_eq (j : Fin n) :
      (fun y ↦ ⟪W1p.gradient v₁ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =ᵐ[volume.restrict H_V]
        fun y ↦ ∑ k : Fin n, ψjk j k y * W1p.value (T (d k)) y := by
    filter_upwards [hv₁_grad,
      ae_all_iff.2 fun k : Fin n ↦ W1p.value_compL_ae Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
        (d k),
      ae_all_iff.2 fun k : Fin n ↦ hae_pull (hdv k),
      hae_pull huU_grad] with y hg hvalT hdv_y hgu
    rw [hg, ContinuousLinearMap.adjoint_inner_left]
    have hsum := hbasis.sum_inner_mul_inner
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y))
      (fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ)))
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hbi k, hvalT k, hdv_y k, hgu, real_inner_comm (fderiv ℝ Ψ y _), mul_comm]
  have hsum_deriv (i j : Fin n) :
      HasWeakLineDerivOn volume H_V
        (fun y ↦ ⟪W1p.gradient v₁ y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ)
        (fun y ↦ ∑ k : Fin n,
          (ψjk j k y * ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
            lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) * W1p.value (T (d k)) y))
        (EuclideanSpace.single i (1 : ℝ)) := by
    have hs := HasWeakLineDerivOn.sum Finset.univ (fun k _ ↦ hterm_deriv i j k)
    exact hs.congr_ae (hcomp_eq j).symm
  have hsum_memLp (i j : Fin n) :
      MemLp (fun y ↦ ∑ k : Fin n,
          (ψjk j k y * ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ +
            lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) * W1p.value (T (d k)) y))
        p (volume.restrict H_V) :=
    memLp_finset_sum_aux Finset.univ fun k _ ↦ hterm_memLp i j k
  obtain ⟨v, hv⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn v₁ hbasis fun i j ↦
    ⟨(hsum_memLp i j).toLp _, by
      rw [hbi i, hbi j]
      exact (hsum_deriv i j).congr_ae_deriv (hsum_memLp i j).coeFn_toLp.symm⟩
  have hv_fo : Wkp.firstOrder 1 v = v₁ := by rw [Wkp.firstOrder_one, hv]
  have hD2_entry (i j : Fin n) :
      (fun y ↦ ⟪Wkp.iteratedGradient 1 v y (EuclideanSpace.single i (1 : ℝ)),
        EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =ᵐ[volume.restrict H_V]
        fun y ↦
          ⟪((fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y)
            (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ +
          ∑ k : Fin n, lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) *
            ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y),
              EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
    have hweak := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 v).clm_comp
      (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))).hasWeakLineDerivOn
      (EuclideanSpace.single i (1 : ℝ))
    rw [hv, Wkp.iteratedGradient_zero (mu := volume) (Omega := H_V) (p := p) v₁] at hweak
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_comm _ (EuclideanSpace.single j (1 : ℝ))] at hweak
    have heq1 := hweak.ae_eq (hsum_deriv i j)
    filter_upwards [heq1,
      ae_all_iff.2 fun k : Fin n ↦ W1p.gradient_compL_ae Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc
        hΨdet' (d k),
      ae_all_iff.2 fun k : Fin n ↦ W1p.value_compL_ae Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
        (d k),
      ae_all_iff.2 fun k : Fin n ↦ hae_pull (hdv k),
      ae_all_iff.2 fun k : Fin n ↦ ae_all_iff.2 fun r : Fin n ↦
        hae_pull (hdg k (EuclideanSpace.single r (1 : ℝ))),
      hae_pull huU_grad, hae_pull huU_hess] with y hy hgdT hvdT hdvy hdgy hgu hhu
    rw [hy, Finset.sum_add_distrib]
    congr 1
    · have hvec (w : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
          ⟪W1p.gradient (d k) (Ψ y), w⟫_ℝ =
            ⟪Wkp.iteratedGradient 1 u (Ψ y) w, EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
        have hw : w = ∑ r : Fin n, w r • EuclideanSpace.single r (1 : ℝ) := by
          ext s; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
        conv_lhs => rw [hw]
        conv_rhs => rw [hw]
        rw [inner_sum, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [inner_smul_right, map_smul, inner_smul_left, RCLike.conj_to_real, hdgy k r, hhu]
      have hsum_eq :
          ∑ k : Fin n, ψjk j k y *
              ⟪W1p.gradient (T (d k)) y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            ∑ k : Fin n,
              ⟪fderiv ℝ Ψ y (EuclideanSpace.single j (1 : ℝ)), hbasis k⟫_ℝ *
              ⟪hbasis k,
                Wkp.iteratedGradient 1 u (Ψ y)
                  (fderiv ℝ Ψ y (EuclideanSpace.single i (1 : ℝ)))⟫_ℝ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hgdT k, ContinuousLinearMap.adjoint_inner_left, hvec _ k, hbi k,
          real_inner_comm (EuclideanSpace.single k (1 : ℝ))]
      rw [hsum_eq, hbasis.sum_inner_mul_inner, real_inner_comm]
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hvdT k, hdvy k, hgu]
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [← Wkp.value_firstOrder 1 v, hv_fo]; exact hv₁_val
  · rw [← Wkp.gradient_firstOrder_one v, hv_fo]; exact hv₁_grad
  · filter_upwards [ae_all_iff.2 fun i : Fin n ↦ ae_all_iff.2 fun j : Fin n ↦ hD2_entry i j,
      ae_restrict_mem H_V.isOpen.measurableSet] with y hy hyH
    refine (opNorm_le_of_abs_inner_single_le _ (M := (n : ℝ) * (K : ℝ) *
        ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖) (by positivity) fun i j ↦ ?_).trans_eq
      (by ring)
    have hent : ⟪(Wkp.iteratedGradient 1 v y -
          (fderiv ℝ Ψ y).adjoint ∘L Wkp.iteratedGradient 1 u (Ψ y) ∘L fderiv ℝ Ψ y)
        (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        ∑ k : Fin n, lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) *
          ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y),
            EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
      rw [sub_apply, inner_sub_left, hy i j, add_sub_cancel_left]
    rw [hent]
    calc |∑ k : Fin n, lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) *
            ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y),
              EuclideanSpace.single k (1 : ℝ)⟫_ℝ|
        ≤ ∑ k : Fin n, |lineDeriv ℝ (ψjk j k) y (EuclideanSpace.single i (1 : ℝ)) *
            ⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y),
              EuclideanSpace.single k (1 : ℝ)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (NNReal.coe_nonneg K)
          · have hld := norm_lineDeriv_le_of_lipschitzOnWith H_V.isOpen (hψjk_lip j k) hyH
              (EuclideanSpace.single i (1 : ℝ))
            rw [Real.norm_eq_abs, hnorm i, mul_one] at hld
            exact hld
          · calc |⟪Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y),
                    EuclideanSpace.single k (1 : ℝ)⟫_ℝ|
                ≤ ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ *
                    ‖EuclideanSpace.single k (1 : ℝ)‖ := abs_real_inner_le_norm _ _
              _ = ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ := by
                  rw [hnorm k, mul_one]
      _ = (n : ℝ) * (K : ℝ) * ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) (Ψ y)‖ := by
          simp [mul_assoc]

/-- **Localized zero Dirichlet trace preservation under a `C^{1,1}` chart pullback.**
If `Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p`, `v ∈ W^{2,p}(H_V)` has value `u ∘ Ψ`, and
`ζ ∈ C_c^∞(V₀)`, then `ζ * v` represents an element of `W^{1,p}_0(H_V)`. -/
theorem exists_w1p0_c11_pullback_mul {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {Omega U₀ V₀ H_V : Opens (EuclideanSpace ℝ (Fin n))}
    (hH_V : (H_V : Set (EuclideanSpace ℝ (Fin n))) =
      {y : EuclideanSpace ℝ (Fin n) | 0 < y ⟨0, hn⟩} ∩ V₀)
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L c : ℝ} (hc : 0 < c)
    (hΦmaps : MapsTo Φ U₀ V₀) (hΨmaps : MapsTo Ψ V₀ U₀) (hright : RightInvOn Ψ Φ V₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hΨL : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L)
    (hΨdet : ∀ y ∈ (V₀ : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det|)
    (hflat : ∀ x ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) ↔ 0 < Φ x ⟨0, hn⟩)
    {u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2}
    (hu0 : Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p)
    {v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) H_V p 2}
    (hv_val : Wkp.value 2 v =ᵐ[volume.restrict H_V] fun y ↦ Wkp.value 2 u (Ψ y))
    {ζ : EuclideanSpace ℝ (Fin n) → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζcpt : HasCompactSupport ζ)
    (hζV : tsupport ζ ⊆ V₀) :
    ∃ w : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) H_V p,
      W1p.value (w : W1p volume H_V p) =ᵐ[volume.restrict H_V]
        fun y ↦ ζ y * Wkp.value 2 v y := by
  have hHV_V₀ : (H_V : Set (EuclideanSpace ℝ (Fin n))) ⊆ V₀ := fun y hy ↦ (hH_V ▸ hy).2
  let Ω_U : Opens (EuclideanSpace ℝ (Fin n)) := Omega ⊓ U₀
  have hΨmaps_sub : MapsTo Ψ H_V Ω_U := fun y hy ↦ by
    rw [hH_V] at hy
    have hyU : Ψ y ∈ (U₀ : Set (EuclideanSpace ℝ (Fin n))) := hΨmaps hy.2
    have hpos : 0 < Φ (Ψ y) ⟨0, hn⟩ := by rw [hright hy.2]; exact hy.1
    exact ⟨(hflat (Ψ y) hyU).2 hpos, hyU⟩
  have hΦmaps_sub : MapsTo Φ Ω_U H_V := fun x hx ↦ by
    rw [hH_V]
    exact ⟨(hflat x hx.2).1 hx.1, hΦmaps hx.2⟩
  have hΨd : DifferentiableOn ℝ Ψ H_V := (hΨcd.differentiableOn one_ne_zero).mono hHV_V₀
  have hΨinj : InjOn Ψ H_V := hright.injOn.mono hHV_V₀
  have hΨL' : ∀ y ∈ (H_V : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L :=
    fun y hy ↦ hΨL y (hHV_V₀ hy)
  have hΨdet' : ∀ y ∈ (H_V : Set (EuclideanSpace ℝ (Fin n))), c ≤ |(fderiv ℝ Ψ y).det| :=
    fun y hy ↦ hΨdet y (hHV_V₀ hy)
  have hmap_le := map_restrict_le_smul_restrict_of_differentiableOn volume
    H_V.isOpen hΨd hΨinj hΨmaps_sub hc hΨdet'
  have hΨaem : AEMeasurable Ψ (volume.restrict (H_V : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΨd.continuousOn.aemeasurable H_V.isOpen.measurableSet
  have hae_pull : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict (Ω_U : Set (EuclideanSpace ℝ (Fin n))), P x) →
      ∀ᵐ y ∂volume.restrict (H_V : Set (EuclideanSpace ℝ (Fin n))), P (Ψ y) := fun hP ↦
    ae_comp_of_map_absolutelyContinuous hΨaem (Measure.absolutelyContinuous_of_le_smul hmap_le) hP
  have hae_pull_Ω : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop},
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), P x) →
      ∀ᵐ y ∂volume.restrict (H_V : Set (EuclideanSpace ℝ (Fin n))), P (Ψ y) := fun hP ↦
    hae_pull (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr inf_le_left) hP)
  set T : W1p volume Ω_U p →L[ℝ] W1p volume H_V p :=
    W1p.compL Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
  have hKx_cpt : IsCompact (Ψ '' tsupport ζ) :=
    hζcpt.isCompact.image_of_continuousOn (hΨcd.continuousOn.mono hζV)
  have hKx_U₀ : Ψ '' tsupport ζ ⊆ (U₀ : Set (EuclideanSpace ℝ (Fin n))) :=
    (hΨmaps.mono_left hζV).image_subset
  obtain ⟨η, Mη, hη, -, hη1, hηcpt, hηU₀, hMη, hηM, hηgM⟩ :=
    hKx_cpt.exists_contDiff_cutoff_with_bounds U₀.isOpen hKx_U₀
  have hη_one : ∀ x ∈ Ψ '' tsupport ζ, η x = 1 := fun x hx ↦ interior_subset (hη1 hx)
  let uη : W1p volume Omega p :=
    W1p.contDiffSMul η hη hMη (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) (Wkp.firstOrder 1 u)
  have huη0 : uη ∈ w1p0Submodule volume Omega p :=
    W1p.contDiffSMul_mem_w1p0Submodule hη hMη (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hu0
  have huη_supp : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))),
      x ∉ tsupport η → W1p.value uη x = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hη hMη (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x)
      (Wkp.firstOrder 1 u)] with x hx hxs
    rw [hx, image_eq_zero_of_notMem_tsupport hxs, zero_smul]
  have huU_mem : W1p.restrictL (inf_le_left : Ω_U ≤ Omega) uη ∈ w1p0Submodule volume Ω_U p :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact hηcpt.isCompact hηU₀ huη0 huη_supp
  have hΦcont_sub : ContinuousOn Φ Ω_U := hΦcd.continuousOn.mono Set.inter_subset_right
  have hleft_sub : LeftInvOn Φ Ψ H_V := fun y hy ↦ hright (hHV_V₀ hy)
  have hvη_mem : T (W1p.restrictL (inf_le_left : Ω_U ≤ Omega) uη) ∈ w1p0Submodule volume H_V p :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
      hΦcont_sub hΦmaps_sub hleft_sub huU_mem
  obtain ⟨Mζ, hMζ, hζM_all, hζgM_all⟩ :=
    (hζ.of_le (by decide : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).exists_abs_le_and_norm_gradient_le hζcpt
  let w₀ : W1p volume H_V p :=
    W1p.contDiffSMul ζ hζ hMζ (fun y _ ↦ hζM_all y) (fun y _ ↦ hζgM_all y)
      (T (W1p.restrictL (inf_le_left : Ω_U ≤ Omega) uη))
  have hw₀_mem : w₀ ∈ w1p0Submodule volume H_V p :=
    W1p.contDiffSMul_mem_w1p0Submodule hζ hMζ (fun y _ ↦ hζM_all y) (fun y _ ↦ hζgM_all y) hvη_mem
  refine ⟨⟨w₀, hw₀_mem⟩, ?_⟩
  filter_upwards [W1p.value_contDiffSMul_ae hζ hMζ (fun y _ ↦ hζM_all y) (fun y _ ↦ hζgM_all y)
      (T (W1p.restrictL (inf_le_left : Ω_U ≤ Omega) uη)),
    W1p.value_compL_ae Ψ hp_top hΨd hΨinj hΨmaps_sub hΨL' hc hΨdet'
      (W1p.restrictL (inf_le_left : Ω_U ≤ Omega) uη),
    hae_pull (W1p.value_restrictL_ae (inf_le_left : Ω_U ≤ Omega) uη),
    hae_pull_Ω (W1p.value_contDiffSMul_ae hη hMη (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x)
      (Wkp.firstOrder 1 u)),
    hv_val] with y h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, Wkp.value_firstOrder, h5, smul_eq_mul, smul_eq_mul]
  by_cases hyζ : y ∈ tsupport ζ
  · rw [hη_one (Ψ y) ⟨y, hyζ, rfl⟩, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hyζ, zero_mul, zero_mul]

end C11Pullback

end TauCeti.PDE
