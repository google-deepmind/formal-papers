module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Scalar Lie Derivatives and Riemannian Differential Jacobians

This module develops scalar Lie derivatives along tangent vector fields, the intrinsic Riemannian
differential Jacobian of smooth self-maps, and global change of variables for the Riemannian volume
measure under $C^1$ partial diffeomorphisms on boundaryless Riemannian manifolds.

## Main definitions

* `Dynamics.lieDerivScalar`: the Lie (directional) derivative $\mathcal{L}_v h(x) = dh_x(v(x))$ of a
  scalar function $h : M \to \mathbb{R}$ along a vector field $v$.
* `Dynamics.riemannianDiffJacobian`: the intrinsic Riemannian differential Jacobian
  $J_P(x) = \mathrm{normDet}(dP_x)$ of a map $P : M \to M$.

## Main results

* `Dynamics.lieDerivScalar_eq_inner_mgradient`, `Dynamics.lieDerivScalar_const`,
  `Dynamics.lieDerivScalar_add`, `Dynamics.lieDerivScalar_sub`, `Dynamics.lieDerivScalar_smul`,
  `Dynamics.lieDerivScalar_mul`, `Dynamics.lieDerivScalar_exp`, `Dynamics.lieDerivScalar_log`:
  metric-gradient and Leibniz/chain rules for scalar Lie derivatives.
* `Dynamics.riemannianDiffJacobian_nonneg`, `Dynamics.riemannianDiffJacobian_id`,
  `Dynamics.riemannianDiffJacobian_comp`, `Dynamics.riemannianDiffJacobian_pos`,
  `Dynamics.riemannianJacobian_comp_partialDiffeomorph_symm`,
  `Dynamics.continuousOn_riemannianDiffJacobian`: nonnegativity, multiplicativity, strict
  positivity for $C^1$ local diffeomorphisms, chart factorization, and continuity of the intrinsic
  Riemannian Jacobian.
* `Dynamics.measurableSet_image_of_partialDiffeomorph`,
  `Dynamics.setLIntegral_riemannianVolume_image_of_partialDiffeomorph`,
  `Dynamics.integrableOn_riemannianVolume_image_iff_of_partialDiffeomorph`,
  `Dynamics.setIntegral_riemannianVolume_image_of_partialDiffeomorph`: global change of variables
  for the Riemannian volume measure over measurable subsets of the source of a $C^1$ partial
  diffeomorphism.

## References

* Igor B. Furtat, *Convex Density Design for Regional Phase-Volume Contraction of Nonlinear
  Systems*, arXiv:2610.06066 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle Filter MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold

namespace Dynamics

section LieDerivScalar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The **Lie derivative** (directional derivative) of a scalar function `h : M → ℝ` along a
vector field `v` at `x ∈ M`, defined by `ℒ_v h(x) = dh_x(v(x))`. -/
noncomputable def lieDerivScalar (I : ModelWithCorners ℝ E H)
    (v : (x : M) → TangentSpace I x) (h : M → ℝ) (x : M) : ℝ :=
  mvfderiv I h x (v x)

/-- Definitional unfolding of `Dynamics.lieDerivScalar`. -/
theorem lieDerivScalar_def (I : ModelWithCorners ℝ E H)
    (v : (x : M) → TangentSpace I x) (h : M → ℝ) (x : M) :
    lieDerivScalar I v h x = mvfderiv I h x (v x) :=
  rfl

/-- On a Riemannian manifold, the scalar Lie derivative along `v` equals the Riemannian inner
product with the manifold gradient `mgradient I h`. -/
theorem lieDerivScalar_eq_inner_mgradient {v : (x : M) → TangentSpace I x}
    [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (h : M → ℝ) (x : M) :
    lieDerivScalar I v h x = inner ℝ (TauCeti.Manifold.mgradient I h x) (v x) :=
  (TauCeti.Manifold.inner_mgradient (I := I) (f := h) (x := x) (v x)).symm

/-- The Lie derivative of a constant scalar function vanishes identically. -/
@[simp]
theorem lieDerivScalar_const (v : (x : M) → TangentSpace I x) (c : ℝ) (x : M) :
    lieDerivScalar I v (fun _ : M ↦ c) x = 0 := by
  simp [lieDerivScalar_def, mvfderiv_const]

/-- Additivity of the scalar Lie derivative at a point of differentiability. -/
theorem lieDerivScalar_add {h₁ h₂ : M → ℝ} {x : M}
    (hh₁ : MDifferentiableAt I 𝓘(ℝ) h₁ x) (hh₂ : MDifferentiableAt I 𝓘(ℝ) h₂ x)
    (v : (y : M) → TangentSpace I y) :
    lieDerivScalar I v (h₁ + h₂) x = lieDerivScalar I v h₁ x + lieDerivScalar I v h₂ x := by
  simp only [lieDerivScalar_def]
  rw [mvfderiv_add hh₁ hh₂, add_apply]

/-- Subtractivity of the scalar Lie derivative at a point of differentiability. -/
theorem lieDerivScalar_sub {h₁ h₂ : M → ℝ} {x : M}
    (hh₁ : MDifferentiableAt I 𝓘(ℝ) h₁ x) (hh₂ : MDifferentiableAt I 𝓘(ℝ) h₂ x)
    (v : (y : M) → TangentSpace I y) :
    lieDerivScalar I v (h₁ - h₂) x = lieDerivScalar I v h₁ x - lieDerivScalar I v h₂ x := by
  simp only [lieDerivScalar_def]
  rw [mvfderiv_sub hh₁ hh₂, sub_apply]

/-- Scalar homogeneity of the scalar Lie derivative. -/
@[simp]
theorem lieDerivScalar_smul (c : ℝ) (h : M → ℝ) (v : (y : M) → TangentSpace I y) (x : M) :
    lieDerivScalar I v (c • h) x = c * lieDerivScalar I v h x := by
  simp only [lieDerivScalar_def, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]

/-- Leibniz product rule for the scalar Lie derivative at a point of differentiability. -/
theorem lieDerivScalar_mul {h₁ h₂ : M → ℝ} {x : M}
    (hh₁ : MDifferentiableAt I 𝓘(ℝ) h₁ x) (hh₂ : MDifferentiableAt I 𝓘(ℝ) h₂ x)
    (v : (y : M) → TangentSpace I y) :
    lieDerivScalar I v (h₁ * h₂) x =
      h₁ x * lieDerivScalar I v h₂ x + h₂ x * lieDerivScalar I v h₁ x := by
  simp only [lieDerivScalar_def]
  change mvfderiv I (fun y ↦ h₁ y * h₂ y) x (v x) = _
  rw [mvfderiv_fun_mul hh₁ hh₂, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Chain rule for the exponential of a differentiable scalar function. -/
theorem lieDerivScalar_exp {h : M → ℝ} {x : M}
    (hh : MDifferentiableAt I 𝓘(ℝ) h x) (v : (y : M) → TangentSpace I y) :
    lieDerivScalar I v (fun y ↦ Real.exp (h y)) x =
      Real.exp (h x) * lieDerivScalar I v h x := by
  simp only [lieDerivScalar_def]
  change mvfderiv I (Real.exp ∘ h) x (v x) = _
  rw [TauCeti.mvfderiv_scalar_comp hh Real.differentiableAt_exp,
    Real.deriv_exp, smul_apply, smul_eq_mul]

/-- Chain rule for the logarithm of a nonvanishing differentiable scalar function. -/
theorem lieDerivScalar_log {h : M → ℝ} {x : M}
    (hh : MDifferentiableAt I 𝓘(ℝ) h x) (hhx : h x ≠ 0) (v : (y : M) → TangentSpace I y) :
    lieDerivScalar I v (fun y ↦ Real.log (h y)) x =
      lieDerivScalar I v h x / h x := by
  simp only [lieDerivScalar_def]
  change mvfderiv I (Real.log ∘ h) x (v x) = _
  rw [TauCeti.mvfderiv_scalar_comp hh (Real.differentiableAt_log hhx),
    Real.deriv_log, smul_apply, smul_eq_mul, inv_mul_eq_div]

end LieDerivScalar

section RiemannianDiffJacobian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hM1 : IsManifold I 1 M]

/-- The intrinsic **Riemannian differential Jacobian** of a map `P : M → M` at `x ∈ M`, defined as
the norm determinant `LinearMap.normDet (mfderiv I I P x).toLinearMap` between the Riemannian
tangent spaces `TangentSpace I x` and `TangentSpace I (P x)`. -/
noncomputable def riemannianDiffJacobian (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : M → M) (x : M) : ℝ :=
  let : NormedAddCommGroup (TangentSpace I x) :=
    inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) x))
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) x))
  let : NormedAddCommGroup (TangentSpace I (P x)) :=
    inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) (P x)))
  let : InnerProductSpace ℝ (TangentSpace I (P x)) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) (P x)))
  LinearMap.normDet (U := TangentSpace I x) (V := TangentSpace I (P x))
    (mfderiv I I P x).toLinearMap

/-- Definitional unfolding of `Dynamics.riemannianDiffJacobian`. -/
theorem riemannianDiffJacobian_def (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : M → M) (x : M) :
    riemannianDiffJacobian I P x =
      let : NormedAddCommGroup (TangentSpace I x) :=
        inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) x))
      let : InnerProductSpace ℝ (TangentSpace I x) :=
        inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) x))
      let : NormedAddCommGroup (TangentSpace I (P x)) :=
        inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) (P x)))
      let : InnerProductSpace ℝ (TangentSpace I (P x)) :=
        inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) (P x)))
      LinearMap.normDet (U := TangentSpace I x) (V := TangentSpace I (P x))
        (mfderiv I I P x).toLinearMap :=
  rfl

omit [IsManifold I 1 M] in
private lemma tangent_normDet_nonneg (x y : M)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I y) :
    0 ≤ (let : NormedAddCommGroup (TangentSpace I x) :=
          inferInstanceAs (NormedAddCommGroup ((fun z : M ↦ TangentSpace I z) x))
        let : InnerProductSpace ℝ (TangentSpace I x) :=
          inferInstanceAs (InnerProductSpace ℝ ((fun z : M ↦ TangentSpace I z) x))
        let : NormedAddCommGroup (TangentSpace I y) :=
          inferInstanceAs (NormedAddCommGroup ((fun z : M ↦ TangentSpace I z) y))
        let : InnerProductSpace ℝ (TangentSpace I y) :=
          inferInstanceAs (InnerProductSpace ℝ ((fun z : M ↦ TangentSpace I z) y))
        LinearMap.normDet (U := TangentSpace I x) (V := TangentSpace I y) L) :=
  LinearMap.normDet_nonneg L

/-- The intrinsic Riemannian differential Jacobian is always nonnegative. -/
theorem riemannianDiffJacobian_nonneg (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : M → M) (x : M) :
    0 ≤ riemannianDiffJacobian I P x :=
  tangent_normDet_nonneg x (P x) (mfderiv I I P x).toLinearMap

omit hM1 in
/-- The intrinsic Riemannian differential Jacobian of the identity map is `1`. -/
@[simp]
theorem riemannianDiffJacobian_id (x : M) :
    riemannianDiffJacobian I id x = 1 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) x))
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) x))
  rw [riemannianDiffJacobian_def, mfderiv_id]
  exact LinearMap.normDet_id

omit [IsManifold I 1 M] in
/-- Multiplicativity of the intrinsic Riemannian differential Jacobian under composition of
differentiable self-maps. -/
theorem riemannianDiffJacobian_comp {P Q : M → M} {x : M}
    (hQ : MDifferentiableAt I I Q (P x)) (hP : MDifferentiableAt I I P x) :
    riemannianDiffJacobian I (Q ∘ P) x =
      riemannianDiffJacobian I Q (P x) * riemannianDiffJacobian I P x := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) x))
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) x))
  let : NormedAddCommGroup (TangentSpace I (P x)) :=
    inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) (P x)))
  let : InnerProductSpace ℝ (TangentSpace I (P x)) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) (P x)))
  let : NormedAddCommGroup (TangentSpace I (Q (P x))) :=
    inferInstanceAs (NormedAddCommGroup ((fun y : M ↦ TangentSpace I y) (Q (P x))))
  let : InnerProductSpace ℝ (TangentSpace I (Q (P x))) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun y : M ↦ TangentSpace I y) (Q (P x))))
  rw [riemannianDiffJacobian_def, mfderiv_comp x hQ hP, ContinuousLinearMap.toLinearMap_comp,
    riemannianDiffJacobian_def, riemannianDiffJacobian_def]
  exact LinearMap.normDet_comp_of_finrank_eq _ _ rfl

omit [IsManifold I 1 M] in
/-- At a point where `P : M → M` is a $C^1$ local diffeomorphism, its intrinsic Riemannian
differential Jacobian is strictly positive. -/
theorem riemannianDiffJacobian_pos {P : M → M} {x : M}
    (hP : IsLocalDiffeomorphAt I I 1 P x) :
    0 < riemannianDiffJacobian I P x := by
  refine lt_of_le_of_ne (riemannianDiffJacobian_nonneg I P x) (Ne.symm ?_)
  rw [riemannianDiffJacobian_def, ne_eq, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not]
  obtain ⟨L, hL⟩ := hP.isInvertible_mfderiv one_ne_zero
  rw [← hL, LinearMap.ker_eq_bot]
  exact L.injective

omit [IsManifold I 1 M] in
/-- On the source of a $C^1$ partial diffeomorphism, its intrinsic Riemannian differential
Jacobian is strictly positive. -/
theorem riemannianDiffJacobian_pos_of_partialDiffeomorph
    (P : PartialDiffeomorph I I M M 1) {x : M} (hx : x ∈ P.source) :
    0 < riemannianDiffJacobian I P x :=
  riemannianDiffJacobian_pos (PartialDiffeomorph.isLocalDiffeomorphAt I I 1 P hx)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- On the target of a $C^1$ partial chart `Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1`, the coordinate
Riemannian Jacobian `TauCeti.riemannianJacobian` of `Φ.symm` is nonvanishing. -/
theorem riemannianJacobian_partialDiffeomorph_symm_ne_zero
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1) {y : E} (hy : y ∈ Φ.target) :
    TauCeti.riemannianJacobian (I := I) b Φ.symm y ≠ 0 := by
  have hΦsymm : IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1 Φ.symm y :=
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 Φ.symm hy
  obtain ⟨eA, heA⟩ := hΦsymm.isInvertible_mfderiv one_ne_zero
  let bT : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (Φ.symm y)) :=
    b.map eA.toLinearEquiv
  have hgram_pos : 0 < (Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E) I Φ.symm y (b i))).det := by
    have heq : (fun i ↦ mfderiv 𝓘(ℝ, E) I Φ.symm y (b i)) = bT :=
      funext fun i ↦ (DFunLike.congr_fun heA (b i)).symm
    rw [heq]
    exact (Matrix.posDef_gram_of_linearIndependent bT.linearIndependent).det_pos
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
  exact (Real.sqrt_pos.mpr hgram_pos).ne'

omit [IsManifold I 1 M] in
/-- Pointwise relation between the coordinate Riemannian Jacobian `TauCeti.riemannianJacobian`
of `P ∘ Φ.symm` and `Φ.symm` for a $C^1$ partial chart `Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1`
and a map `P : M → M` differentiable at `Φ.symm y`. -/
theorem riemannianJacobian_comp_partialDiffeomorph_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E)
    (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1) {y : E} (hy : y ∈ Φ.target)
    {P : M → M} (hP : MDifferentiableAt I I P (Φ.symm y)) :
    TauCeti.riemannianJacobian (I := I) b (P ∘ Φ.symm) y =
      riemannianDiffJacobian I P (Φ.symm y) *
        TauCeti.riemannianJacobian (I := I) b Φ.symm y := by
  have hΦsymm : IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1 Φ.symm y :=
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 Φ.symm hy
  obtain ⟨eA, heA⟩ := hΦsymm.isInvertible_mfderiv one_ne_zero
  let x := Φ.symm y
  let : NormedAddCommGroup (TangentSpace I x) :=
    inferInstanceAs (NormedAddCommGroup ((fun z : M ↦ TangentSpace I z) x))
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun z : M ↦ TangentSpace I z) x))
  let : NormedAddCommGroup (TangentSpace I (P x)) :=
    inferInstanceAs (NormedAddCommGroup ((fun z : M ↦ TangentSpace I z) (P x)))
  let : InnerProductSpace ℝ (TangentSpace I (P x)) :=
    inferInstanceAs (InnerProductSpace ℝ ((fun z : M ↦ TangentSpace I z) (P x)))
  let u : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    stdOrthonormalBasis ℝ (TangentSpace I x)
  let c : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    u.toBasis.map eA.symm.toLinearEquiv
  let eIdx : ι ≃ Fin (Module.finrank ℝ E) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := b.reindex eIdx
  have hdet_ne : b'.det c ≠ 0 := (b'.isUnit_det c).ne_zero
  have hc_symm : TauCeti.riemannianJacobian (I := I) c Φ.symm y = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E) I Φ.symm y (c i)) = 1 := by
      ext i j
      rw [Matrix.gram_apply, ← heA]
      change ⟪eA (eA.symm (u i)), eA (eA.symm (u j))⟫_ℝ = (1 : Matrix _ _ ℝ) i j
      simp only [ContinuousLinearEquiv.apply_symm_apply, orthonormal_iff_ite.mp u.orthonormal,
        Matrix.one_apply]
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  have hc_comp : TauCeti.riemannianJacobian (I := I) c (P ∘ Φ.symm) y =
      riemannianDiffJacobian I P x := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, riemannianDiffJacobian_def]
    have hmd : MDifferentiableAt 𝓘(ℝ, E) I Φ.symm y :=
      hΦsymm.mdifferentiableAt one_ne_zero
    have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, E) I (P ∘ Φ.symm) y (c i)) =
        Matrix.gram ℝ (fun i ↦ (mfderiv I I P x).toLinearMap (u i)) := by
      ext i j
      rw [Matrix.gram_apply, Matrix.gram_apply, mfderiv_comp y hP hmd, ← heA]
      change ⟪mfderiv I I P x (eA (eA.symm (u i))),
        mfderiv I I P x (eA (eA.symm (u j)))⟫_ℝ = _
      simp only [ContinuousLinearEquiv.apply_symm_apply]
      rfl
    have hnorm := LinearMap.normDet_sq_eq_det_gram (U := TangentSpace I x)
      (mfderiv I I P x).toLinearMap u
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hnorm
    rw [hgram, ← hnorm, Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  have h1 := TauCeti.riemannianJacobian_changeBasis (I := I) b' c (P ∘ Φ.symm) y
  have h2 := TauCeti.riemannianJacobian_changeBasis (I := I) b' c Φ.symm y
  rw [hc_comp] at h1
  rw [hc_symm] at h2
  rw [← TauCeti.riemannianJacobian_reindex (I := I) b eIdx (P ∘ Φ.symm) y,
    ← TauCeti.riemannianJacobian_reindex (I := I) b eIdx Φ.symm y]
  change TauCeti.riemannianJacobian (I := I) b' (P ∘ Φ.symm) y =
    riemannianDiffJacobian I P x * TauCeti.riemannianJacobian (I := I) b' Φ.symm y
  calc
    TauCeti.riemannianJacobian (I := I) b' (P ∘ Φ.symm) y
        = |b'.det c|⁻¹ * (|b'.det c| * TauCeti.riemannianJacobian (I := I) b' (P ∘ Φ.symm) y) := by
          rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hdet_ne), one_mul]
    _ = |b'.det c|⁻¹ * riemannianDiffJacobian I P x := by rw [← h1]
    _ = riemannianDiffJacobian I P x * |b'.det c|⁻¹ := mul_comm _ _
    _ = riemannianDiffJacobian I P x * TauCeti.riemannianJacobian (I := I) b' Φ.symm y := by
          rw [eq_inv_of_mul_eq_one_right h2.symm]

/-- On an open set `U` of a boundaryless $C^1$ Riemannian manifold, the intrinsic Riemannian
differential Jacobian of a $C^1$ self-map `P : M → M` is continuous. -/
theorem continuousOn_riemannianDiffJacobian {P : M → M} {U : Set M}
    [I.Boundaryless] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hU : IsOpen U) (hP : ContMDiffOn I I 1 P U) :
    ContinuousOn (riemannianDiffJacobian I P) U := by
  intro x₀ hx₀
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1 := TauCeti.extChartPartialDiffeomorph I 1 x₀
  have hx₀Φ : x₀ ∈ Φ.source :=
    (TauCeti.mem_extChartPartialDiffeomorph_source I 1 x₀).mpr
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
  let V : Set M := Φ.source ∩ U
  have hV_open : IsOpen V := Φ.open_source.inter hU
  have hV_nhds : V ∈ 𝓝[U] x₀ := nhdsWithin_le_nhds (hV_open.mem_nhds ⟨hx₀Φ, hx₀⟩)
  let W : Set E := Φ '' V
  have hW_eq : W = Φ.target ∩ Φ.symm ⁻¹' V := by
    ext y
    simp only [W, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, hxV, rfl⟩
      refine ⟨Φ.map_source hxV.1, ?_⟩
      change Φ.toPartialEquiv.symm (Φ x) ∈ V
      rwa [Φ.left_inv hxV.1]
    · rintro ⟨hyT, hyV⟩
      refine ⟨Φ.symm y, hyV, ?_⟩
      change Φ (Φ.toPartialEquiv.symm y) = y
      exact Φ.right_inv hyT
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hV_open
  have hW_sub : W ⊆ Φ.target := by
    rw [hW_eq]
    exact inter_subset_left
  let b := Module.finBasis ℝ E
  have hPΦ_mdiff : ContMDiffOn 𝓘(ℝ, E) I 1 (P ∘ Φ.symm) W := by
    refine hP.comp (Φ.contMDiffOn_invFun.mono hW_sub) ?_
    intro y hy
    rw [hW_eq] at hy
    exact hy.2.2
  have hnum_cont : ContinuousOn (TauCeti.riemannianJacobian (I := I) b (P ∘ Φ.symm)) W :=
    TauCeti.continuousOn_riemannianJacobian b hPΦ_mdiff hW_open
  have hden_cont : ContinuousOn (TauCeti.riemannianJacobian (I := I) b Φ.symm) W :=
    TauCeti.continuousOn_riemannianJacobian b (Φ.contMDiffOn_invFun.mono hW_sub) hW_open
  have hden_ne : ∀ y ∈ W, TauCeti.riemannianJacobian (I := I) b Φ.symm y ≠ 0 :=
    fun y hy ↦ riemannianJacobian_partialDiffeomorph_symm_ne_zero b Φ (hW_sub hy)
  have hquot_cont : ContinuousOn
      (fun y ↦ TauCeti.riemannianJacobian (I := I) b (P ∘ Φ.symm) y /
        TauCeti.riemannianJacobian (I := I) b Φ.symm y) W :=
    hnum_cont.div hden_cont hden_ne
  have hcomp_cont : ContinuousOn
      ((fun y ↦ TauCeti.riemannianJacobian (I := I) b (P ∘ Φ.symm) y /
        TauCeti.riemannianJacobian (I := I) b Φ.symm y) ∘ Φ) V :=
    hquot_cont.comp (Φ.contMDiffOn_toFun.continuousOn.mono inter_subset_left)
      (fun x hx ↦ mem_image_of_mem Φ hx)
  have heq_on : EqOn (riemannianDiffJacobian I P)
      ((fun y ↦ TauCeti.riemannianJacobian (I := I) b (P ∘ Φ.symm) y /
        TauCeti.riemannianJacobian (I := I) b Φ.symm y) ∘ Φ) V := by
    intro x hx
    have hxT : Φ x ∈ Φ.target := Φ.map_source hx.1
    have hx_inv : Φ.symm (Φ x) = x := Φ.left_inv hx.1
    have hPx : MDifferentiableAt I I P (Φ.symm (Φ x)) := by
      rw [hx_inv]
      exact (hP.contMDiffAt (hU.mem_nhds hx.2)).mdifferentiableAt one_ne_zero
    have hrel := riemannianJacobian_comp_partialDiffeomorph_symm b Φ hxT hPx
    rw [hx_inv] at hrel
    simp only [Function.comp_apply]
    rw [hrel, mul_div_cancel_right₀ _ (hden_ne (Φ x) (mem_image_of_mem Φ hx))]
  exact ((hcomp_cont.congr heq_on).continuousWithinAt ⟨hx₀Φ, hx₀⟩).mono_of_mem_nhdsWithin
    hV_nhds

section GlobalChangeOfVariables

omit [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The image of a measurable subset of the source of a $C^1$ partial diffeomorphism between Borel
manifolds is measurable. -/
theorem measurableSet_image_of_partialDiffeomorph
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [MeasurableSpace M'] [BorelSpace M']
    [MeasurableSpace M] [BorelSpace M]
    (P : PartialDiffeomorph I I' M M' 1) {D : Set M} (hD : MeasurableSet D) (hDP : D ⊆ P.source) :
    MeasurableSet (P '' D) := by
  have heq : P '' D = P.target ∩ P.symm ⁻¹' D := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨x, hxD, rfl⟩
      refine ⟨P.map_source (hDP hxD), ?_⟩
      change P.toPartialEquiv.symm (P x) ∈ D
      rwa [P.left_inv (hDP hxD)]
    · rintro ⟨hyT, hyD⟩
      refine ⟨P.symm y, hyD, ?_⟩
      change P (P.toPartialEquiv.symm y) = y
      exact P.right_inv hyT
  rw [heq]
  have hmeas_sub : Measurable (P.target.domRestrict P.symm) :=
    P.contMDiffOn_invFun.continuousOn.domRestrict.measurable
  have hpre : P.target ∩ P.symm ⁻¹' D =
      Subtype.val '' ((P.target.domRestrict P.symm) ⁻¹' D) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, Set.domRestrict_apply]
    constructor
    · rintro ⟨hyT, hyD⟩
      exact ⟨y, hyT, hyD, rfl⟩
    · rintro ⟨y', hy'T, hy'D, rfl⟩
      exact ⟨hy'T, hy'D⟩
  rw [hpre]
  exact (MeasurableEmbedding.subtypeVal P.open_target.measurableSet).measurableSet_image.mpr
    (hmeas_sub hD)

private theorem setLIntegral_riemannianVolume_image_of_partialDiffeomorph_of_subset_chart
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (P : PartialDiffeomorph I I M M 1) (α : M) {D : Set M} (hD : MeasurableSet D)
    (hDP : D ⊆ P.source) (hDα : D ⊆ (TauCeti.extChartPartialDiffeomorph I 1 α).source)
    {φ : M → ℝ≥0∞} (_hφ : Measurable φ) :
    ∫⁻ y in P '' D, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x) * φ (P x)
        ∂TauCeti.riemannianVolume I M := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  let b := Module.finBasis ℝ E
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E 1 := TauCeti.extChartPartialDiffeomorph I 1 α
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 := Φ.symm.trans P
  let S : Set E := Φ '' D
  have hS_meas : MeasurableSet S := measurableSet_image_of_partialDiffeomorph Φ hD hDα
  have hS_sub_Ψ : S ⊆ Ψ.source := by
    rintro _ ⟨x, hxD, rfl⟩
    refine ⟨Φ.map_source (hDα hxD), ?_⟩
    change Φ.toPartialEquiv.symm (Φ x) ∈ P.source
    rw [Φ.left_inv (hDα hxD)]
    exact hDP hxD
  have hΨ_image : Ψ '' S = P '' D := by
    ext y
    simp only [Ψ, S, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hxD, rfl⟩, rfl⟩
      refine ⟨x, hxD, ?_⟩
      change P x = P (Φ.toPartialEquiv.symm (Φ x))
      rw [Φ.left_inv (hDα hxD)]
    · rintro ⟨x, hxD, rfl⟩
      refine ⟨Φ x, ⟨x, hxD, rfl⟩, ?_⟩
      change P (Φ.toPartialEquiv.symm (Φ x)) = P x
      rw [Φ.left_inv (hDα hxD)]
  have hΦsymm_image : Φ.symm '' S = D := by
    ext x
    simp only [S, mem_image]
    constructor
    · rintro ⟨_, ⟨x', hx'D, rfl⟩, rfl⟩
      change Φ.toPartialEquiv.symm (Φ x') ∈ D
      rwa [Φ.left_inv (hDα hx'D)]
    · intro hxD
      refine ⟨Φ x, ⟨x, hxD, rfl⟩, ?_⟩
      change Φ.toPartialEquiv.symm (Φ x) = x
      exact Φ.left_inv (hDα hxD)
  have hPD_meas : MeasurableSet (P '' D) := measurableSet_image_of_partialDiffeomorph P hD hDP
  have hPD_sub_Ψ : P '' D ⊆ Ψ.target := by
    rw [← hΨ_image]
    exact image_subset_iff.mpr fun w hwS ↦ Ψ.map_source (hS_sub_Ψ hwS)
  have hD_sub_Φsymm : D ⊆ Φ.symm.target := by
    rw [← hΦsymm_image]
    exact image_subset_iff.mpr fun w hwS ↦ Φ.symm.map_source (hS_sub_Ψ hwS).1
  have h_lhs : ∫⁻ y in P '' D, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ w in S, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b (P ∘ Φ.symm) w) *
        φ (P (Φ.symm w)) ∂b.addHaar := by
    have h1 : ∫⁻ y in P '' D, φ y ∂TauCeti.riemannianVolume I M =
        ∫⁻ y in Ψ.target, (P '' D).indicator φ y ∂TauCeti.riemannianVolume I M := by
      rw [lintegral_indicator hPD_meas, Measure.restrict_restrict hPD_meas,
        inter_eq_left.mpr hPD_sub_Ψ]
    rw [h1, PartialDiffeomorph.setLIntegral_riemannianVolume_eq Ψ one_ne_zero b _,
      ← lintegral_indicator hS_meas, ← lintegral_indicator Ψ.open_source.measurableSet]
    refine lintegral_congr fun w ↦ ?_
    by_cases hwΨ : w ∈ Ψ.source
    · have hwT : w ∈ Φ.target := hwΨ.1
      have hwP : Φ.symm w ∈ P.source := hwΨ.2
      rw [indicator_of_mem hwΨ]
      have hΨw : (Ψ : E → M) w = P (Φ.symm w) := rfl
      rw [hΨw]
      by_cases hwS : w ∈ S
      · have hyPD : P (Φ.symm w) ∈ P '' D := by
          rw [← hΨ_image]
          exact ⟨w, hwS, rfl⟩
        rw [indicator_of_mem hyPD, indicator_of_mem hwS]
        rfl
      · have hyPD : P (Φ.symm w) ∉ P '' D := by
          rintro ⟨x, hxD, hx_eq⟩
          have hx_symm : Φ.symm w = x := (P.injOn (hDP hxD) hwP hx_eq).symm
          apply hwS
          exact ⟨x, hxD, by rw [← hx_symm]; exact Φ.right_inv hwT⟩
        rw [indicator_of_notMem hyPD, indicator_of_notMem hwS, mul_zero]
    · have hwS : w ∉ S := fun hmem ↦ hwΨ (hS_sub_Ψ hmem)
      rw [indicator_of_notMem hwΨ, indicator_of_notMem hwS]
  let g0 : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (riemannianDiffJacobian I P x) * φ (P x)
  let g : M → ℝ≥0∞ := D.indicator g0
  have h_rhs : ∫⁻ x in D, g0 x ∂TauCeti.riemannianVolume I M =
      ∫⁻ w in S, ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b Φ.symm w) *
        g0 (Φ.symm w) ∂b.addHaar := by
    have h1 : ∫⁻ x in D, g0 x ∂TauCeti.riemannianVolume I M =
        ∫⁻ x in Φ.symm.target, g x ∂TauCeti.riemannianVolume I M := by
      rw [lintegral_indicator hD, Measure.restrict_restrict hD,
        inter_eq_left.mpr hD_sub_Φsymm]
    rw [h1, PartialDiffeomorph.setLIntegral_riemannianVolume_eq Φ.symm one_ne_zero b g,
      ← lintegral_indicator hS_meas, ← lintegral_indicator Φ.symm.open_source.measurableSet]
    refine lintegral_congr fun w ↦ ?_
    by_cases hwΦ : w ∈ Φ.symm.source
    · rw [indicator_of_mem hwΦ]
      by_cases hwS : w ∈ S
      · have hxD : Φ.symm w ∈ D := by
          rw [← hΦsymm_image]
          exact ⟨w, hwS, rfl⟩
        dsimp only [g]
        rw [indicator_of_mem hxD, indicator_of_mem hwS]
      · have hxD : Φ.symm w ∉ D := by
          intro hmem
          apply hwS
          exact ⟨Φ.symm w, hmem, Φ.right_inv hwΦ⟩
        dsimp only [g]
        rw [indicator_of_notMem hxD, indicator_of_notMem hwS, mul_zero]
    · have hwS : w ∉ S := fun hmem ↦ hwΦ (hS_sub_Ψ hmem).1
      rw [indicator_of_notMem hwΦ, indicator_of_notMem hwS]
  rw [h_lhs, h_rhs]
  refine setLIntegral_congr_fun hS_meas fun w hwS ↦ ?_
  have hwT : w ∈ Φ.target := (hS_sub_Ψ hwS).1
  have hwP : Φ.symm w ∈ P.source := (hS_sub_Ψ hwS).2
  have hPmd : MDifferentiableAt I I P (Φ.symm w) :=
    (P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hwP)).mdifferentiableAt one_ne_zero
  rw [riemannianJacobian_comp_partialDiffeomorph_symm b Φ hwT hPmd,
    ENNReal.ofReal_mul (riemannianDiffJacobian_nonneg I P _)]
  simp only [g0]
  rw [mul_assoc, mul_left_comm]

/-- **Global change of variables for the Riemannian volume measure (extended nonnegative version)**:
for a $C^1$ partial diffeomorphism `P : PartialDiffeomorph I I M M 1` on a boundaryless
Riemannian manifold, a measurable subset `D ⊆ P.source`, and a measurable `φ : M → ℝ≥0∞`,
`∫⁻ y in P '' D, φ y ∂vol =
∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x) * φ (P x) ∂vol`. -/
theorem setLIntegral_riemannianVolume_image_of_partialDiffeomorph [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (P : PartialDiffeomorph I I M M 1) {D : Set M} (hD : MeasurableSet D) (hDP : D ⊆ P.source)
    {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y in P '' D, φ y ∂TauCeti.riemannianVolume I M =
      ∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x) * φ (P x)
        ∂TauCeti.riemannianVolume I M := by
  by_cases hM : IsEmpty M
  · have hD_emp : D = ∅ := Subsingleton.elim _ _
    subst hD_emp
    rw [image_empty, setLIntegral_empty, setLIntegral_empty]
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hM
  obtain ⟨t, ht_count, ht_cover⟩ := LindelofSpace.elim_nhds_subcover
    (fun α : M ↦ (TauCeti.extChartPartialDiffeomorph I 1 α).source)
    (fun α ↦ (TauCeti.extChartPartialDiffeomorph I 1 α).open_source.mem_nhds
      ((TauCeti.mem_extChartPartialDiffeomorph_source I 1 α).mpr
        (BoundarylessManifold.isInteriorPoint (I := I) (x := α))))
  have hne : t.Nonempty := by
    have hx₀ : x₀ ∈ ⋃ α ∈ t, (TauCeti.extChartPartialDiffeomorph I 1 α).source := by
      rw [ht_cover]
      exact mem_univ x₀
    rcases mem_iUnion₂.mp hx₀ with ⟨α, hαt, _⟩
    exact ⟨α, hαt⟩
  obtain ⟨u, hu_range⟩ := ht_count.exists_eq_range hne
  let U : ℕ → Set M := fun n ↦ (TauCeti.extChartPartialDiffeomorph I 1 (u n)).source
  let V : ℕ → Set M := disjointed U
  have hV_disj := disjoint_disjointed U
  have hV_meas : ∀ n, MeasurableSet (V n) :=
    MeasurableSet.disjointed fun n ↦
      (TauCeti.extChartPartialDiffeomorph I 1 (u n)).open_source.measurableSet
  have hV_cover : (⋃ n, V n) = univ := by
    rw [iUnion_disjointed, ← ht_cover, hu_range, Set.biUnion_range]
  have hD_decomp : (⋃ n, D ∩ V n) = D := by
    rw [← inter_iUnion, hV_cover, inter_univ]
  have hPD_decomp : (⋃ n, P '' (D ∩ V n)) = P '' D := by
    rw [← image_iUnion, hD_decomp]
  have hPD_disj : Pairwise fun m n ↦ Disjoint (P '' (D ∩ V m)) (P '' (D ∩ V n)) := by
    intro m n hmn
    rw [disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx₁₂ : x₂ = x₁ := P.injOn (hDP hx₂.1) (hDP hx₁.1) heq
    subst hx₁₂
    exact (hV_disj hmn).le_bot ⟨hx₁.2, hx₂.2⟩
  have hD_disj : Pairwise fun m n ↦ Disjoint (D ∩ V m) (D ∩ V n) := fun m n hmn ↦
    (hV_disj hmn).mono inter_subset_right inter_subset_right
  rw [← hPD_decomp, lintegral_iUnion (fun n ↦ measurableSet_image_of_partialDiffeomorph P
      (hD.inter (hV_meas n)) (inter_subset_left.trans hDP)) hPD_disj]
  conv_rhs =>
    rw [← hD_decomp, lintegral_iUnion (fun n ↦ hD.inter (hV_meas n)) hD_disj]
  refine tsum_congr fun n ↦ ?_
  exact setLIntegral_riemannianVolume_image_of_partialDiffeomorph_of_subset_chart P (u n)
    (hD.inter (hV_meas n)) (inter_subset_left.trans hDP)
    (inter_subset_right.trans (disjointed_subset U n)) hφ

/-- Integrability equivalence under a $C^1$ partial diffeomorphism on a boundaryless Riemannian
manifold. -/
theorem integrableOn_riemannianVolume_image_iff_of_partialDiffeomorph [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (P : PartialDiffeomorph I I M M 1) {D : Set M} (hD : MeasurableSet D) (hDP : D ⊆ P.source)
    {h : M → ℝ} (hh : Measurable h) :
    IntegrableOn h (P '' D) (TauCeti.riemannianVolume I M) ↔
      IntegrableOn (fun x ↦ riemannianDiffJacobian I P x * h (P x)) D
        (TauCeti.riemannianVolume I M) := by
  have haesm_lhs : AEStronglyMeasurable h ((TauCeti.riemannianVolume I M).restrict (P '' D)) :=
    hh.aestronglyMeasurable
  have haesm_rhs :
      AEStronglyMeasurable (fun x ↦ riemannianDiffJacobian I P x * h (P x))
        ((TauCeti.riemannianVolume I M).restrict D) := by
    have hJ : AEStronglyMeasurable (riemannianDiffJacobian I P)
        ((TauCeti.riemannianVolume I M).restrict D) :=
      ((continuousOn_riemannianDiffJacobian (I := I) P.open_source P.contMDiffOn_toFun).mono
        hDP).aestronglyMeasurable hD
    have hP : AEStronglyMeasurable (fun x ↦ h (P x))
        ((TauCeti.riemannianVolume I M).restrict D) :=
      (hh.comp_aemeasurable ((P.contMDiffOn_toFun.continuousOn.mono hDP).aemeasurable
        hD)).aestronglyMeasurable
    exact hJ.mul hP
  simp only [IntegrableOn, Integrable, haesm_lhs, haesm_rhs, true_and, HasFiniteIntegral]
  have hcov := setLIntegral_riemannianVolume_image_of_partialDiffeomorph P hD hDP
    (φ := fun y ↦ ‖h y‖ₑ) hh.eNorm
  have hcongr :
      ∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x) * ‖h (P x)‖ₑ
        ∂TauCeti.riemannianVolume I M =
      ∫⁻ x in D, ‖riemannianDiffJacobian I P x * h (P x)‖ₑ
        ∂TauCeti.riemannianVolume I M := by
    refine setLIntegral_congr_fun hD fun x _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_mul, abs_of_nonneg (riemannianDiffJacobian_nonneg I P x),
      ENNReal.ofReal_mul (riemannianDiffJacobian_nonneg I P x)]
  rw [hcov, hcongr]

/-- **Global change of variables for the Riemannian volume measure (Bochner integral version)**:
for a $C^1$ partial diffeomorphism `P : PartialDiffeomorph I I M M 1` on a boundaryless
Riemannian manifold, a measurable subset `D ⊆ P.source`, and a measurable `h : M → ℝ`,
`∫ y in P '' D, h y ∂vol = ∫ x in D, riemannianDiffJacobian I P x * h (P x) ∂vol`. -/
theorem setIntegral_riemannianVolume_image_of_partialDiffeomorph [I.Boundaryless]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (P : PartialDiffeomorph I I M M 1) {D : Set M} (hD : MeasurableSet D) (hDP : D ⊆ P.source)
    {h : M → ℝ} (hh : Measurable h) :
    ∫ y in P '' D, h y ∂TauCeti.riemannianVolume I M =
      ∫ x in D, riemannianDiffJacobian I P x * h (P x) ∂TauCeti.riemannianVolume I M := by
  by_cases hint : IntegrableOn h (P '' D) (TauCeti.riemannianVolume I M)
  · have hint' :=
      (integrableOn_riemannianVolume_image_iff_of_partialDiffeomorph P hD hDP hh).mp hint
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint']
    have hpos := setLIntegral_riemannianVolume_image_of_partialDiffeomorph P hD hDP
      (ENNReal.measurable_ofReal.comp hh)
    have hneg := setLIntegral_riemannianVolume_image_of_partialDiffeomorph P hD hDP
      (ENNReal.measurable_ofReal.comp hh.neg)
    simp only [Function.comp_apply, Pi.neg_apply] at hpos hneg
    have hpos_congr :
        ∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x) * ENNReal.ofReal (h (P x))
          ∂TauCeti.riemannianVolume I M =
        ∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x * h (P x))
          ∂TauCeti.riemannianVolume I M :=
      setLIntegral_congr_fun hD fun x _ ↦
        (ENNReal.ofReal_mul (riemannianDiffJacobian_nonneg I P x)).symm
    have hneg_congr :
        ∫⁻ x in D, ENNReal.ofReal (riemannianDiffJacobian I P x) * ENNReal.ofReal (-h (P x))
          ∂TauCeti.riemannianVolume I M =
        ∫⁻ x in D, ENNReal.ofReal (-(riemannianDiffJacobian I P x * h (P x)))
          ∂TauCeti.riemannianVolume I M := by
      refine setLIntegral_congr_fun hD fun x _ ↦ ?_
      rw [← ENNReal.ofReal_mul (riemannianDiffJacobian_nonneg I P x), mul_neg]
    rw [hpos, hpos_congr, hneg, hneg_congr]
  · have hint' : ¬IntegrableOn (fun x ↦ riemannianDiffJacobian I P x * h (P x)) D
        (TauCeti.riemannianVolume I M) := fun h' ↦
      hint ((integrableOn_riemannianVolume_image_iff_of_partialDiffeomorph P hD hDP hh).mpr h')
    rw [integral_undef hint, integral_undef hint']

end GlobalChangeOfVariables

end RiemannianDiffJacobian

end Dynamics
