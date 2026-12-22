module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Soliton
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ContMDiff.RPow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Conformal Rescaling of Smooth Nondegenerate Metrics

Conformal rescaling `g ↦ Ω² g` for smooth symmetric nondegenerate metrics
`g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature,
without positivity or `[RiemannianBundle]` assumptions, proved under standard Lean axioms.

## Main declarations

- `rescaleSq`, `rescaleSq_def`, `rescaleSq_apply`, `rescaleSq_one`, `rescaleSq_mul`,
  `rescaleSq_inv`, `signature_rescaleSq`, `isLorentzianMetric_rescaleSq`, `lorentzGrad_rescaleSq`.
- `conformalConnectionTensor`, `conformalConnectionTensor_def`, `conformalConnectionTensor_apply`,
  `conformalConnectionTensor_comm`, `apply_conformalConnectionTensor`,
  `isLeviCivitaConnection_rescaleSq_addOneForm`, `leviCivitaConnection_rescaleSq_apply`,
  `dalembertian_rescaleSq`, `dalembertian_rescaleSq_mvfderiv`, `curvatureOperator_rescaleSq`,
  `ricciTensor_rescaleSq`, `scalarCurvature_rescaleSq`, `scalarCurvature_rescaleSq_of_isScalarFlat`,
  `scalarCurvature_rescaleSq_of_finrank_eq_four`.
- `yamabeOperator`, `yamabeOperator_def`, `yamabeOperator_apply`, `yamabeOperator_zero`,
  `yamabeOperator_add`, `yamabeOperator_smul`, `yamabeOperator_rescaleSq_inv`,
  `yamabeOperator_rescaleSq`, `yamabeOperator_rescaleSq_of_finrank_eq_four`,
  `yamabeOperator_rescaleSq_of_finrank_eq_four_of_isScalarFlat`,
  `scalarCurvature_minkowskiMetric4_rescaleSq_exp_neg_time`,
  `not_isScalarFlat_minkowskiMetric4_rescaleSq_exp_neg_time`.

## References

* Anıl Zenginoğlu, Sebastiano Bernuzzi, Andrea Nützi, *Semilinear wave equations in homothetic
  hyperboloidal coordinates and tail decay*, arXiv:2608.08863 (2026) (source licensed under CC
  BY 4.0).
-/

public section
open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section RescaleSq
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The **conformally rescaled smooth nondegenerate metric** `Ω² g` (`(Ω x)² * g x u v`),
wrapping `g.rescale (fun x ↦ Ω x ^ 2)`. -/
@[expose] def rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (Ω : M → ℝ)
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) :
    ContMDiffNondegenerateMetric (I := I) (M := M) :=
  g.rescale (fun x ↦ Ω x ^ 2) (hΩ.pow 2) (fun x ↦ pow_ne_zero 2 (hΩ₀ x))

theorem rescaleSq_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (Ω : M → ℝ)
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) :
    (g.rescaleSq Ω hΩ hΩ₀ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      fun x ↦ (Ω x ^ 2) • g x := by rfl

@[simp, grind =] theorem rescaleSq_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Ω : M → ℝ) (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) (x : M) (u v : TangentSpace I x) :
    g.rescaleSq Ω hΩ hΩ₀ x u v = Ω x ^ 2 * g x u v := by rfl

/-- Rescaling a nondegenerate metric by `1` leaves it unchanged. -/
@[simp] theorem rescaleSq_one (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.rescaleSq (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) = g := by ext x u v; simp

/-- Iterated conformal rescaling multiplies the conformal factors. -/
theorem rescaleSq_mul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω₁ Ω₂ : M → ℝ}
    (hΩ₁ : ContMDiff I 𝓘(ℝ) ∞ Ω₁) (hΩ₁₀ : ∀ x, Ω₁ x ≠ 0) (hΩ₂ : ContMDiff I 𝓘(ℝ) ∞ Ω₂)
    (hΩ₂₀ : ∀ x, Ω₂ x ≠ 0) : (g.rescaleSq Ω₁ hΩ₁ hΩ₁₀).rescaleSq Ω₂ hΩ₂ hΩ₂₀ =
      g.rescaleSq (Ω₁ * Ω₂) (hΩ₁.mul hΩ₂) (fun x ↦ mul_ne_zero (hΩ₁₀ x) (hΩ₂₀ x)) := by
  ext x u v; simp [Pi.mul_apply]; ring

/-- Rescaling by `Ω` and then by `Ω⁻¹` recovers the original metric `g`. -/
@[simp] theorem rescaleSq_inv (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) :
    (g.rescaleSq Ω hΩ hΩ₀).rescaleSq (fun x ↦ (Ω x)⁻¹) (hΩ.inv₀ hΩ₀)
      (fun x ↦ inv_ne_zero (hΩ₀ x)) = g := by
  ext x u v; simp only [rescaleSq_apply]; have hne : Ω x ≠ 0 := hΩ₀ x; field_simp

/-- Conformal rescaling by `Ω² > 0` preserves the pointwise inertia signature `(p, q)`. -/
@[simp] theorem signature_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) (x : M) :
    (g.rescaleSq Ω hΩ hΩ₀).signature x = g.signature x := by
  have hQ : ((g.rescaleSq Ω hΩ hΩ₀) x).toBilinForm.toQuadraticMap =
      (Ω x ^ 2) • (g x).toBilinForm.toQuadraticMap := by ext v; rfl
  exact Prod.ext (by rw [signature_fst, signature_fst, hQ,
      QuadraticForm.sigPos_smul_of_pos _ (sq_pos_of_ne_zero (hΩ₀ x))])
    (by rw [signature_snd, signature_snd, hQ,
      QuadraticForm.sigNeg_smul_of_pos _ (sq_pos_of_ne_zero (hΩ₀ x))])

/-- Conformal rescaling by `Ω²` preserves the Lorentzian signature `(k, 1)`. -/
theorem isLorentzianMetric_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (k : ℕ) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) :
    IsLorentzianMetric k (g.rescaleSq Ω hΩ hΩ₀) ↔ IsLorentzianMetric k g := by
  simp only [isLorentzianMetric_iff, signature_rescaleSq]

/-- Under `g ↦ Ω² g`, the metric gradient scales by `(Ω x ^ 2)⁻¹`. -/
theorem lorentzGrad_rescaleSq [FiniteDimensional ℝ E]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω)
    (hΩ₀ : ∀ x, Ω x ≠ 0) (ψ : M → ℝ) (x : M) :
    TauCeti.Manifold.lorentzGrad (g.rescaleSq Ω hΩ hΩ₀) ψ x =
      (Ω x ^ 2)⁻¹ • TauCeti.Manifold.lorentzGrad g ψ x := by
  rw [TauCeti.Manifold.lorentzGrad_def, TauCeti.Manifold.lorentzGrad_def]
  exact g.rescale_sharp (fun y ↦ Ω y ^ 2) (hΩ.pow 2) (fun y ↦ pow_ne_zero 2 (hΩ₀ y)) x
    (mvfderiv I ψ x)
end RescaleSq

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_comp_hasDerivAt {F : ℝ → ℝ} {f' : ℝ} {ψ : M → ℝ} {x : M}
    (hF : HasDerivAt F f' (ψ x)) (hψ : MDiffAt ψ x) (v : TangentSpace I x) :
    mvfderiv I (F ∘ ψ) x v = f' * mvfderiv I ψ x v := by
  rw [TauCeti.mvfderiv_scalar_comp hψ hF.differentiableAt, hF.deriv, smul_apply, smul_eq_mul]

private theorem lorentzGrad_comp_hasDerivAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {F : ℝ → ℝ} {f' : ℝ} {ψ : M → ℝ} {x : M} (hF : HasDerivAt F f' (ψ x)) (hψ : MDiffAt ψ x) :
    TauCeti.Manifold.lorentzGrad g (F ∘ ψ) x = f' • TauCeti.Manifold.lorentzGrad g ψ x := by
  refine ((eq_lorentzGrad_iff g (F ∘ ψ) x _).2 fun v ↦ ?_).symm
  rw [map_smul, smul_apply, smul_eq_mul, apply_lorentzGrad_apply, mvfderiv_comp_hasDerivAt hF hψ]

private theorem divVec_smul_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {X : Π x : M, TangentSpace I x} {x : M} (hf : MDiffAt f x) (hX : MDiffAt (T% X) x) :
    TauCeti.Manifold.divVec cov (f • X) x =
      f x * TauCeti.Manifold.divVec cov X x + mvfderiv I f x (X x) := by
  rw [divVec_def, divVec_def, cov.isCovariantDerivativeOnUniv.leibniz hX hf,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    smul_eq_mul, show ((mvfderiv I f x).smulRight (X x)).toLinearMap =
      (mvfderiv I f x).toLinearMap.smulRight (X x) from LinearMap.ext fun _ ↦ rfl,
    LinearMap.trace_smulRight]; rfl

/-- The **conformal connection tensor** of `g` and `Ω : M → ℝ`, wrapping
`g.conformalTransitionTensor (logDerivForm Ω) x`. -/
@[expose] def conformalConnectionTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (Ω : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  g.conformalTransitionTensor (logDerivForm (I := I) Ω) x

theorem conformalConnectionTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Ω : M → ℝ) (x : M) : g.conformalConnectionTensor Ω x = (LinearMap.mk₂ ℝ
      (fun v w ↦ (Ω x)⁻¹ • (mvfderiv I Ω x w • v + mvfderiv I Ω x v • w -
        g x v w • TauCeti.Manifold.lorentzGrad g Ω x))
      (fun _ _ _ ↦ by simp only [map_add, add_apply, add_smul, smul_add]; module)
      (fun _ _ _ ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; module)
      (fun _ _ _ ↦ by simp only [map_add, add_smul, smul_add]; module)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; module)).toContinuousBilinearMap := by
  ext v w
  have hsharp : g.sharp x (logDerivForm (I := I) Ω x) =
      (Ω x)⁻¹ • TauCeti.Manifold.lorentzGrad g Ω x := by
    rw [logDerivForm_def, TauCeti.Manifold.lorentzGrad_def]
    exact map_smul (g.sharp x) (Ω x)⁻¹ (mvfderiv I Ω x).toLinearMap
  dsimp only [conformalConnectionTensor]
  simp only [conformalTransitionTensor_apply, logDerivForm_apply, hsharp,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, smul_sub, smul_add, smul_smul]
  rw [mul_comm (g x v w) (Ω x)⁻¹]

@[simp, grind =] theorem conformalConnectionTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (Ω : M → ℝ) (x : M)
    (v w : TangentSpace I x) : g.conformalConnectionTensor Ω x v w =
      (Ω x)⁻¹ • (mvfderiv I Ω x w • v + mvfderiv I Ω x v • w -
        g x v w • TauCeti.Manifold.lorentzGrad g Ω x) := by
  have hsharp : g.sharp x (logDerivForm (I := I) Ω x) =
      (Ω x)⁻¹ • TauCeti.Manifold.lorentzGrad g Ω x := by
    rw [logDerivForm_def, TauCeti.Manifold.lorentzGrad_def]
    exact map_smul (g.sharp x) (Ω x)⁻¹ (mvfderiv I Ω x).toLinearMap
  dsimp only [conformalConnectionTensor]
  simp only [conformalTransitionTensor_apply, logDerivForm_apply, hsharp, smul_sub, smul_add,
    smul_smul]
  rw [mul_comm (g x v w) (Ω x)⁻¹]

/-- Symmetry of the conformal connection tensor in its two tangent arguments. -/
theorem conformalConnectionTensor_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Ω : M → ℝ) (x : M) (v w : TangentSpace I x) :
    g.conformalConnectionTensor Ω x v w = g.conformalConnectionTensor Ω x w v :=
  g.conformalTransitionTensor_comm (logDerivForm (I := I) Ω) x v w

/-- Pairing the conformal connection tensor against `z` under `g_x`. -/
theorem apply_conformalConnectionTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Ω : M → ℝ) (x : M) (v w z : TangentSpace I x) : g x (g.conformalConnectionTensor Ω x v w) z =
      (Ω x)⁻¹ * (mvfderiv I Ω x w * g x v z + mvfderiv I Ω x v * g x w z -
        mvfderiv I Ω x z * g x v w) := by
  dsimp only [conformalConnectionTensor]
  rw [g.apply_conformalTransitionTensor (logDerivForm (I := I) Ω) x v w z]
  simp only [logDerivForm_apply]; ring

/-- **Levi-Civita connection of `Ω² g` via `addOneForm`**. -/
theorem isLeviCivitaConnection_rescaleSq_addOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω)
    (hΩ₀ : ∀ x, Ω x ≠ 0) : (g.rescaleSq Ω hΩ hΩ₀).IsLeviCivitaConnection
      (g.leviCivitaConnection.addOneForm (g.conformalConnectionTensor Ω)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  refine ⟨(g.rescaleSq Ω hΩ hΩ₀).isMetricCompatible_def.2 fun x Y Z hY hZ v ↦ ?_,
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
      (CovariantDerivative.isTorsionFree_addOneForm
        ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2 hlc.torsion)
        (g.conformalConnectionTensor_comm Ω))⟩
  have hdΩsq : mvfderiv I (fun y ↦ Ω y ^ 2) x v = 2 * Ω x * mvfderiv I Ω x v := by
    have h := mvfderiv_comp_hasDerivAt (hasDerivAt_pow 2 (Ω x))
      ((hΩ x).mdifferentiableAt (by simp)) v
    change mvfderiv I ((fun t : ℝ ↦ t ^ 2) ∘ Ω) x v = _; rw [h]; ring
  change mvfderiv I (fun y ↦ Ω y ^ 2 * g y (Y y) (Z y)) x v = _
  rw [mvfderiv_fun_mul (((hΩ.pow 2) x).mdifferentiableAt (by simp))
    (g.mdifferentiableAt_apply (by simp) hY hZ)]
  simp only [CovariantDerivative.addOneForm, add_apply, rescaleSq_apply, map_add, smul_apply,
    smul_eq_mul, hdΩsq, hlc.isMetricCompatible.mvfderiv_eq hY hZ v,
    g.apply_conformalConnectionTensor Ω x (Y x) v (Z x),
    g.apply_comm x (Y x) (g.conformalConnectionTensor Ω x (Z x) v),
    g.apply_conformalConnectionTensor Ω x (Z x) v (Y x),
    g.apply_comm x (Z x) (Y x), g.apply_comm x (Z x) v, g.apply_comm x (Y x) v]
  have hne : Ω x ≠ 0 := hΩ₀ x; field_simp; ring

/-- **Pointwise evaluation of the Levi-Civita connection of `Ω² g`**. -/
theorem leviCivitaConnection_rescaleSq_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v + g.conformalConnectionTensor Ω x (Y x) v :=
  (g.rescaleSq Ω hΩ hΩ₀).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (g.isLeviCivitaConnection_rescaleSq_addOneForm hΩ hΩ₀) hY v

/-- **Conformal transformation of the d'Alembertian** under `g ↦ Ω² g`. -/
theorem dalembertian_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (x : M) : (g.rescaleSq Ω hΩ hΩ₀).dalembertian ψ x = g.dalembertian ψ x / Ω x ^ 2 +
      ((Module.finrank ℝ E : ℝ) - 2) / Ω x ^ 3 *
        g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g ψ x) := by
  let W := TauCeti.Manifold.lorentzGrad g ψ; let f : M → ℝ := fun y ↦ (Ω y ^ 2)⁻¹
  have hW : MDiffAt (T% W) x := ((contMDiff_lorentzGrad g hψ) x).mdifferentiableAt (by simp)
  have hf : MDiffAt f x :=
    (((hΩ.pow 2).inv₀ fun y ↦ pow_ne_zero 2 (hΩ₀ y)) x).mdifferentiableAt (by simp)
  let L := (mvfderiv I Ω x).toLinearMap.smulRight (W x) + mvfderiv I Ω x (W x) • LinearMap.id -
    (g x (W x)).toLinearMap.smulRight (TauCeti.Manifold.lorentzGrad g Ω x)
  have hdf : mvfderiv I f x (W x) = -2 * (Ω x ^ 3)⁻¹ * mvfderiv I Ω x (W x) := by
    rw [show mvfderiv I f x (W x) = _ from
      mvfderiv_comp_hasDerivAt ((hasDerivAt_pow 2 (Ω x)).inv (pow_ne_zero 2 (hΩ₀ x)))
        ((hΩ x).mdifferentiableAt (by simp)) (W x)]; have hne : Ω x ≠ 0 := hΩ₀ x; field_simp; ring
  rw [dalembertian_def, show TauCeti.Manifold.lorentzGrad (g.rescaleSq Ω hΩ hΩ₀) ψ = f • W from
      funext (g.lorentzGrad_rescaleSq hΩ hΩ₀ ψ), divVec_def,
    show ((g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection (f • W) x).toLinearMap =
      (g.leviCivitaConnection (f • W) x).toLinearMap + (f x * (Ω x)⁻¹) • L by
      ext u; change (g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection (f • W) x u = _
      rw [g.leviCivitaConnection_rescaleSq_apply hΩ hΩ₀ (hf.smul_section hW) u, Pi.smul_apply',
        map_smul, smul_apply, conformalConnectionTensor_apply]
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.smulRight_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe, mul_smul],
    map_add, map_smul, smul_eq_mul, ← divVec_def, divVec_smul_apply g.leviCivitaConnection hf hW,
    ← g.dalembertian_def, hdf]
  simp only [L, f, W, map_sub, map_add, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    ContinuousLinearMap.coe_coe, g.apply_comm x (TauCeti.Manifold.lorentzGrad g ψ x),
    ← apply_lorentzGrad_apply g Ω x, smul_eq_mul, TauCeti.finrank_tangentSpace]
  have hne : Ω x ≠ 0 := hΩ₀ x; field_simp; ring

/-- Directional-derivative form of `dalembertian_rescaleSq`. -/
theorem dalembertian_rescaleSq_mvfderiv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (x : M) : (g.rescaleSq Ω hΩ hΩ₀).dalembertian ψ x =
      g.dalembertian ψ x / Ω x ^ 2 + ((Module.finrank ℝ E : ℝ) - 2) / Ω x ^ 3 *
        mvfderiv I ψ x (TauCeti.Manifold.lorentzGrad g Ω x) := by
  rw [g.dalembertian_rescaleSq hΩ hΩ₀ hψ x, apply_apply_lorentzGrad]

private theorem dalembertian_comp_hasDerivAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {F F' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hF'diff : ContDiffOn ℝ ∞ F' s)
    (hF' : ∀ t ∈ s, HasDerivAt F (F' t) t) {f'' : ℝ} {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hψs : ∀ y, ψ y ∈ s) {x : M} (hF'' : HasDerivAt F' f'' (ψ x)) :
    (∀ u v, g.hessian (F ∘ ψ) x u v =
        F' (ψ x) * g.hessian ψ x u v + f'' * mvfderiv I ψ x u * mvfderiv I ψ x v) ∧
      g.dalembertian (F ∘ ψ) x = F' (ψ x) * g.dalembertian ψ x +
        f'' * g x (TauCeti.Manifold.lorentzGrad g ψ x) (TauCeti.Manifold.lorentzGrad g ψ x) := by
  have hF'ψ : ContMDiff I 𝓘(ℝ) ∞ (F' ∘ ψ) := fun y ↦
    ((hF'diff.contDiffAt (hs.mem_nhds (hψs y))).contMDiffAt).comp y (hψ y)
  have hhess (u v : TangentSpace I x) : g.hessian (F ∘ ψ) x u v =
      F' (ψ x) * g.hessian ψ x u v + f'' * mvfderiv I ψ x u * mvfderiv I ψ x v := by
    rw [hessian_apply, show TauCeti.Manifold.lorentzGrad g (F ∘ ψ) =
        (F' ∘ ψ) • TauCeti.Manifold.lorentzGrad g ψ from funext fun y ↦
        lorentzGrad_comp_hasDerivAt g (hF' (ψ y) (hψs y)) ((hψ y).mdifferentiableAt (by simp)),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        (((contMDiff_lorentzGrad g hψ) x).mdifferentiableAt (by simp))
        ((hF'ψ x).mdifferentiableAt (by simp))]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, Function.comp_apply,
      mvfderiv_comp_hasDerivAt hF'' ((hψ x).mdifferentiableAt (by simp)) u,
      apply_lorentzGrad_apply, ← g.hessian_apply, mul_assoc, add_comm]
  let α := (g x).toBilinForm.toDual (g.nondegenerate x) (TauCeti.Manifold.lorentzGrad g ψ x)
  refine ⟨hhess, ?_⟩
  rw [← g.metricTrace_hessian_eq_dalembertian, show g.hessian (F ∘ ψ) x =
      F' (ψ x) • g.hessian ψ x + f'' • α.smulRight α by
      ext u v; simp only [hhess u v, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, smul_eq_mul,
        show α u = mvfderiv I ψ x u from apply_lorentzGrad_apply g ψ x u,
        show α v = mvfderiv I ψ x v from apply_lorentzGrad_apply g ψ x v]; ring,
    LinearMap.BilinForm.metricTrace_add, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, g.metricTrace_hessian_eq_dalembertian,
    LinearMap.BilinForm.metricTrace_smulRight, LinearMap.BilinForm.metricSharp_toDual_apply]; rfl

/-- **Curvature operator of `Ω² g`** on smooth vector fields `X, Y, Z`. -/
theorem curvatureOperator_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ₀ : ∀ x, Ω x ≠ 0)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection.curvatureOperator X Y Z x =
      g.leviCivitaConnection.curvatureOperator X Y Z x +
        (g.leviCivitaConnection (fun y ↦ g.conformalConnectionTensor Ω y (Z y) (Y y)) x (X x) -
          g.conformalConnectionTensor Ω x (g.leviCivitaConnection Z x (X x)) (Y x) -
          g.conformalConnectionTensor Ω x (Z x) (g.leviCivitaConnection Y x (X x))) -
        (g.leviCivitaConnection (fun y ↦ g.conformalConnectionTensor Ω y (Z y) (X y)) x (Y x) -
          g.conformalConnectionTensor Ω x (g.leviCivitaConnection Z x (Y x)) (X x) -
          g.conformalConnectionTensor Ω x (Z x) (g.leviCivitaConnection X x (Y x))) +
        (g.conformalConnectionTensor Ω x (g.conformalConnectionTensor Ω x (Z x) (Y x)) (X x) -
          g.conformalConnectionTensor Ω x (g.conformalConnectionTensor Ω x (Z x) (X x)) (Y x)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let A := g.conformalConnectionTensor Ω; have hgrad := contMDiff_lorentzGrad g hΩ
  have hpair {U W : Π z : M, TangentSpace I z} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (U y) (W y)) := fun y ↦
    (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hU y) (hW y))).2
  have hA {V W : Π z : M, TangentSpace I z} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (T% (fun y ↦ A y (V y) (W y))) x := by
    refine ((((hΩ.inv₀ hΩ₀).smul_section ((((hpair hgrad hW).smul_section hV).add_section
      ((hpair hgrad hV).smul_section hW)).sub_section ((hpair hV hW).smul_section hgrad))).congr
      fun y ↦ ?_) x).mdifferentiableAt (by simp)
    dsimp only [Pi.smul_apply', Pi.add_apply, Pi.sub_apply]
    simp only [A, conformalConnectionTensor_apply, apply_lorentzGrad_apply]
  have hcov {V : Π z : M, TangentSpace I z} (hV : CMDiff ∞ (T% V)) :
      MDiffAt (T% (fun y ↦ g.leviCivitaConnection Z y (V y))) x :=
    ((g.leviCivitaConnection.contMDiff_apply hV hZ) x).mdifferentiableAt (by simp)
  rw [CovariantDerivative.curvatureOperator_congr_covariantDerivative _
      (fun _ _ hσ ↦ ContinuousLinearMap.ext fun v ↦
        (g.rescaleSq Ω hΩ hΩ₀).isLeviCivitaConnection_leviCivitaConnection.uniqueness
          (g.isLeviCivitaConnection_rescaleSq_addOneForm hΩ hΩ₀) hσ v)
      (hZ.mdifferentiable (by simp)) (mdifferentiableAt_add_section (hcov hX) (hA hZ hX))
      (mdifferentiableAt_add_section (hcov hY) (hA hZ hY)),
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero g.leviCivitaConnection
      g.isLeviCivitaConnection_leviCivitaConnection.torsion A
      ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      (hcov hX) (hcov hY) (hA hZ hX) (hA hZ hY)]

section T2
variable [T2Space M]
/-- **Ricci tensor of `Ω² g` directly in terms of `Ω > 0`**. -/
theorem ricciTensor_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ x, 0 < Ω x) (x : M) (u v : TangentSpace I x) :
    (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').leviCivitaConnection.ricciTensor x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 2) / Ω x * g.hessian Ω x u v +
        2 * ((Module.finrank ℝ E : ℝ) - 2) / Ω x ^ 2 * (mvfderiv I Ω x u * mvfderiv I Ω x v) -
        (g.dalembertian Ω x / Ω x + ((Module.finrank ℝ E : ℝ) - 3) / Ω x ^ 2 *
          g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g Ω x)) *
          g x u v := by
  let hΩ₀ : ∀ y, Ω y ≠ 0 := fun y ↦ (hΩ_pos y).ne'
  let φ : M → ℝ := Real.log ∘ Ω; have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hΩ.log hΩ₀
  have hφ' : MDiff φ := hφ.mdifferentiable (by simp); have hG := contMDiff_lorentzGrad g hφ
  have hAexp {y : M} (hy : MDiffAt φ y) (a b : TangentSpace I y) :
      g.conformalConnectionTensor (fun z ↦ Real.exp (φ z)) y a b = mvfderiv I φ y b • a +
        mvfderiv I φ y a • b - g y a b • TauCeti.Manifold.lorentzGrad g φ y := by
    have hexp := Real.hasDerivAt_exp (φ y); have hne := Real.exp_ne_zero (φ y)
    change g.conformalConnectionTensor (Real.exp ∘ φ) y a b = _
    rw [conformalConnectionTensor_apply, mvfderiv_comp_hasDerivAt hexp hy b,
      mvfderiv_comp_hasDerivAt hexp hy a, lorentzGrad_comp_hasDerivAt g hexp hy]
    simp only [Function.comp_apply, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hne]
    rw [mul_comm (g y a b), inv_mul_cancel_left₀ hne]
  have hLCexp {X Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
      g.leviCivitaConnection
          (fun y ↦ g.conformalConnectionTensor (fun z ↦ Real.exp (φ z)) y (Z y) (Y y)) x (X x) -
        g.conformalConnectionTensor (fun z ↦ Real.exp (φ z)) x
          (g.leviCivitaConnection Z x (X x)) (Y x) -
        g.conformalConnectionTensor (fun z ↦ Real.exp (φ z)) x (Z x)
          (g.leviCivitaConnection Y x (X x)) =
      g.hessian φ x (X x) (Y x) • Z x + g.hessian φ x (X x) (Z x) • Y x -
        g x (Z x) (Y x) • g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) x (X x) := by
    have hp {U W : Π z : M, TangentSpace I z} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
        MDiffAt (fun y ↦ g y (U y) (W y)) x :=
      g.mdifferentiableAt_apply (by simp) ((hU x).mdifferentiableAt (by simp))
        ((hW x).mdifferentiableAt (by simp))
    have hd {W : Π z : M, TangentSpace I z} (hW : CMDiff ∞ (T% W)) :
        MDiffAt (fun y ↦ mvfderiv I φ y (W y)) x := by
      simpa only [apply_lorentzGrad_apply] using hp hG hW
    have hYx := (hY x).mdifferentiableAt (by simp); have hZx := (hZ x).mdifferentiableAt (by simp)
    have hGx := (hG x).mdifferentiableAt (by simp); have hn := (hp hZ hY).neg
    rw [show (fun y ↦ g.conformalConnectionTensor (fun z ↦ Real.exp (φ z)) y (Z y) (Y y)) =
        (fun y ↦ mvfderiv I φ y (Y y)) • Z + (fun y ↦ mvfderiv I φ y (Z y)) • Y +
          (-(fun y ↦ g y (Z y) (Y y))) • TauCeti.Manifold.lorentzGrad g φ from funext fun y ↦ by
        simp only [hAexp (hφ' y), Pi.add_apply, Pi.smul_apply', Pi.neg_apply, neg_smul,
          sub_eq_add_neg],
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
        (mdifferentiableAt_add_section ((hd hY).smul_section hZx) ((hd hZ).smul_section hYx))
        (hn.smul_section hGx),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
        ((hd hY).smul_section hZx) ((hd hZ).smul_section hYx),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hZx (hd hY),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hYx (hd hZ),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hGx hn]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_neg,
      neg_apply, Pi.neg_apply, hAexp (hφ' x), g.hessian_apply_eq_mvfderiv_sub hφ X hYx,
      g.hessian_apply_eq_mvfderiv_sub hφ X hZx,
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hZx hYx (X x)]
    module
  let R₀ := ((g.leviCivitaConnection.curvatureTensor x).flip u).flip v
  let H₁ := ((g.hessian φ x).flip v).smulRight u
  let H₂ := g.hessian φ x u v • LinearMap.id (R := ℝ) (M := TangentSpace I x)
  let H₃ := (g x v).toLinearMap.smulRight
    (g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) x u)
  let H₄ := g x u v • (g.hessianOp φ x).toLinearMap
  let D₁ := (mvfderiv I φ x u * mvfderiv I φ x v) • LinearMap.id (R := ℝ) (M := TangentSpace I x)
  let D₂ := mvfderiv I φ x v • (mvfderiv I φ x).toLinearMap.smulRight u
  let D₃ := (g x u v • (mvfderiv I φ x).toLinearMap -
    mvfderiv I φ x u • (g x v).toLinearMap).smulRight (TauCeti.Manifold.lorentzGrad g φ x)
  let N := g x (TauCeti.Manifold.lorentzGrad g φ x) (TauCeti.Manifold.lorentzGrad g φ x) •
    (g x u v • LinearMap.id - (g x v).toLinearMap.smulRight u)
  have hmap : (((g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection.curvatureTensor x).flip u).flip v =
      R₀ + H₁ - H₂ + H₃ - H₄ + D₁ - D₂ + D₃ - N := by
    ext w; change (g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection.curvatureTensor x w u v = _
    have hΩφ : Ω = fun y ↦ Real.exp (φ y) := funext fun y ↦ (Real.exp_log (hΩ_pos y)).symm
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    have hgsq : g.rescaleSq Ω hΩ hΩ₀ = g.rescaleSq (fun y ↦ Real.exp (φ y))
        (hΩφ ▸ hΩ) (fun y ↦ Real.exp_ne_zero (φ y)) := by ext y a b; simp [← hΩφ]
    rw [hgsq, (g.rescaleSq _ _ _).leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
      g.curvatureOperator_rescaleSq _ _ hX hY hZ x,
      ← g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
      hLCexp (X := X) hY hZ, hLCexp (X := Y) hX hZ, g.hessian_comm hφ x (Y x) (X x)]
    simp only [R₀, H₁, H₂, H₃, H₄, D₁, D₂, D₃, N, hAexp (hφ' x), LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      LinearMap.BilinForm.flip_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, hessianOp_apply, map_add, map_sub, map_smul, add_apply,
      sub_apply, smul_apply, apply_lorentzGrad_apply]
    rw [← apply_lorentzGrad_apply g φ x (TauCeti.Manifold.lorentzGrad g φ x),
      g.apply_comm x (Z x) (X x), g.apply_comm x (Z x) (Y x), g.apply_comm x (Y x) (X x),
      g.apply_comm x (X x) (Z x)]; module
  have ⟨hhess, hdal⟩ := dalembertian_comp_hasDerivAt g isOpen_Ioi
    (contDiffOn_id.inv fun _ ht ↦ ht.ne') (fun _ ht ↦ Real.hasDerivAt_log ht.ne') hΩ hΩ_pos
    (hasDerivAt_inv (hΩ₀ x))
  have hd := Real.hasDerivAt_log (hΩ₀ x); have hΩx := (hΩ x).mdifferentiableAt (by simp)
  rw [(g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection.ricciTensor_apply, hmap]
  simp only [R₀, H₁, H₂, H₃, H₄, D₁, D₂, D₃, N, map_add, map_sub, map_smul,
    LinearMap.trace_smulRight, LinearMap.trace_id, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.flip_apply, ContinuousLinearMap.coe_coe, smul_eq_mul,
    ← g.leviCivitaConnection.ricciTensor_apply, ← g.dalembertian_eq_trace_hessianOp,
    TauCeti.finrank_tangentSpace, apply_apply_lorentzGrad, g.apply_comm x v u,
    show g x v (g.leviCivitaConnection (TauCeti.Manifold.lorentzGrad g φ) x u) =
      g.hessian φ x u v by rw [g.apply_comm, ← g.hessian_apply]]
  rw [← apply_lorentzGrad_apply g φ x (TauCeti.Manifold.lorentzGrad g φ x),
    show g.hessian φ x u v = _ from hhess u v, show g.dalembertian φ x = _ from hdal,
    show mvfderiv I φ x u = _ from mvfderiv_comp_hasDerivAt hd hΩx u,
    show mvfderiv I φ x v = _ from mvfderiv_comp_hasDerivAt hd hΩx v,
    show TauCeti.Manifold.lorentzGrad g φ x = _ from lorentzGrad_comp_hasDerivAt g hd hΩx]
  simp only [Pi.inv_apply, id_eq, map_smul, smul_apply, smul_eq_mul, apply_lorentzGrad_apply]
  have hne := hΩ₀ x; field_simp; ring

/-- **Scalar curvature of `Ω² g` directly in terms of `Ω > 0`**. -/
theorem scalarCurvature_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ x, 0 < Ω x) (x : M) :
    (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').scalarCurvature
        (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').leviCivitaConnection x =
      g.scalarCurvature g.leviCivitaConnection x / Ω x ^ 2 -
        2 * ((Module.finrank ℝ E : ℝ) - 1) * g.dalembertian Ω x / Ω x ^ 3 -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 4) *
          g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g Ω x) /
          Ω x ^ 4 := by
  let hΩ₀ : ∀ y, Ω y ≠ 0 := fun y ↦ (hΩ_pos y).ne'
  let R' := (g.rescaleSq Ω hΩ hΩ₀).leviCivitaConnection.ricciTensor x
  let α := (g x).toBilinForm.toDual (g.nondegenerate x) (TauCeti.Manifold.lorentzGrad g Ω x)
  rw [scalarCurvature_def, LinearMap.BilinForm.metricTrace_def,
    show ((g.rescaleSq Ω hΩ hΩ₀) x).toBilinForm.metricOp
        ((g.rescaleSq Ω hΩ hΩ₀).nondegenerate x) R' =
      (Ω x ^ 2)⁻¹ • (g x).toBilinForm.metricOp (g.nondegenerate x) R' from
      ((LinearMap.BilinForm.eq_metricOp_iff ((g.rescaleSq Ω hΩ hΩ₀).nondegenerate x) R' _).2
        fun u v ↦ by
          change Ω x ^ 2 * g x (((Ω x ^ 2)⁻¹ • (g x).toBilinForm.metricOp _ R') u) v = R' u v
          rw [LinearMap.smul_apply, map_smul, smul_apply, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero 2 (hΩ₀ x)), one_mul]
          exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm _ R' u v).symm,
    map_smul, smul_eq_mul, ← LinearMap.BilinForm.metricTrace_def,
    show R' = g.leviCivitaConnection.ricciTensor x -
      (((Module.finrank ℝ E : ℝ) - 2) / Ω x) • g.hessian Ω x +
      (2 * ((Module.finrank ℝ E : ℝ) - 2) / Ω x ^ 2) • α.smulRight α -
      (g.dalembertian Ω x / Ω x + ((Module.finrank ℝ E : ℝ) - 3) / Ω x ^ 2 *
        g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g Ω x)) •
        (g x).toBilinForm by
      ext u v; simp only [R', g.ricciTensor_rescaleSq hΩ hΩ_pos x u v, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
        show α u = mvfderiv I Ω x u from apply_lorentzGrad_apply g Ω x u,
        show α v = mvfderiv I Ω x v from apply_lorentzGrad_apply g Ω x v],
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, ← g.scalarCurvature_def,
    g.metricTrace_hessian_eq_dalembertian, LinearMap.BilinForm.metricTrace_smulRight,
    LinearMap.BilinForm.metricSharp_toDual_apply, TauCeti.finrank_tangentSpace]
  change (Ω x ^ 2)⁻¹ * (g.scalarCurvature g.leviCivitaConnection x -
    ((Module.finrank ℝ E : ℝ) - 2) / Ω x * g.dalembertian Ω x +
    2 * ((Module.finrank ℝ E : ℝ) - 2) / Ω x ^ 2 *
      g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g Ω x) -
    (g.dalembertian Ω x / Ω x + ((Module.finrank ℝ E : ℝ) - 3) / Ω x ^ 2 *
      g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g Ω x)) *
      (Module.finrank ℝ E : ℝ)) = _
  have hne : Ω x ≠ 0 := hΩ₀ x; field_simp; ring

/-- Scalar curvature of `Ω² g` when the background metric `g` is scalar-flat. -/
theorem scalarCurvature_rescaleSq_of_isScalarFlat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hflat : g.IsScalarFlat g.leviCivitaConnection) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω)
    (hΩ_pos : ∀ x, 0 < Ω x) (x : M) :
    (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').scalarCurvature
        (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').leviCivitaConnection x =
      -2 * ((Module.finrank ℝ E : ℝ) - 1) * g.dalembertian Ω x / Ω x ^ 3 -
        ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 4) *
          g x (TauCeti.Manifold.lorentzGrad g Ω x) (TauCeti.Manifold.lorentzGrad g Ω x) /
          Ω x ^ 4 := by
  rw [g.scalarCurvature_rescaleSq hΩ hΩ_pos x, (g.isScalarFlat_iff _).1 hflat x]; ring

/-- In dimension four (`finrank ℝ E = 4`), `Scal(Ω² g) = Scal(g) / Ω² - 6 □_g Ω / Ω³`. -/
theorem scalarCurvature_rescaleSq_of_finrank_eq_four
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ x, 0 < Ω x) (x : M) :
    (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').scalarCurvature
        (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').leviCivitaConnection x =
      g.scalarCurvature g.leviCivitaConnection x / Ω x ^ 2 - 6 * g.dalembertian Ω x / Ω x ^ 3 := by
  rw [g.scalarCurvature_rescaleSq hΩ hΩ_pos x, hE]; ring

/-- The **pseudo-Riemannian Yamabe operator** (conformal wave operator). -/
def yamabeOperator (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ψ : M → ℝ) (x : M) : ℝ :=
  g.dalembertian ψ x - (((Module.finrank ℝ E : ℝ) - 2) / (4 * ((Module.finrank ℝ E : ℝ) - 1))) *
    g.scalarCurvature g.leviCivitaConnection x * ψ x

theorem yamabeOperator_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ψ : M → ℝ) :
    g.yamabeOperator ψ = fun x ↦ g.dalembertian ψ x -
      (((Module.finrank ℝ E : ℝ) - 2) / (4 * ((Module.finrank ℝ E : ℝ) - 1))) *
        g.scalarCurvature g.leviCivitaConnection x * ψ x := by rfl

@[simp, grind =] theorem yamabeOperator_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ψ : M → ℝ) (x : M) :
    g.yamabeOperator ψ x = g.dalembertian ψ x -
      (((Module.finrank ℝ E : ℝ) - 2) / (4 * ((Module.finrank ℝ E : ℝ) - 1))) *
        g.scalarCurvature g.leviCivitaConnection x * ψ x := by rfl

/-- Vanishing of `yamabeOperator` on the identically zero function. -/
theorem yamabeOperator_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    g.yamabeOperator (0 : M → ℝ) x = 0 := by
  change g.yamabeOperator (fun _ ↦ 0) x = 0; simp [yamabeOperator_apply]

/-- Additivity of `yamabeOperator` on smooth functions. -/
theorem yamabeOperator_add (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {ψ₁ ψ₂ : M → ℝ}
    (h₁ : ContMDiff I 𝓘(ℝ) ∞ ψ₁) (h₂ : ContMDiff I 𝓘(ℝ) ∞ ψ₂) (x : M) :
    g.yamabeOperator (ψ₁ + ψ₂) x = g.yamabeOperator ψ₁ x + g.yamabeOperator ψ₂ x := by
  rw [yamabeOperator_apply, yamabeOperator_apply, yamabeOperator_apply, dalembertian_def,
    show TauCeti.Manifold.lorentzGrad g (ψ₁ + ψ₂) =
      TauCeti.Manifold.lorentzGrad g ψ₁ + TauCeti.Manifold.lorentzGrad g ψ₂ from funext fun y ↦
      ((eq_lorentzGrad_iff g (ψ₁ + ψ₂) y _).2 fun v ↦ by
        rw [Pi.add_apply, map_add, add_apply, apply_lorentzGrad_apply, apply_lorentzGrad_apply,
          mvfderiv_add ((h₁ y).mdifferentiableAt (by simp)) ((h₂ y).mdifferentiableAt (by simp)),
          add_apply]).symm,
    divVec_def, g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (((contMDiff_lorentzGrad g h₁) x).mdifferentiableAt (by simp))
      (((contMDiff_lorentzGrad g h₂) x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_add, map_add, ← divVec_def, ← divVec_def,
    ← g.dalembertian_def, ← g.dalembertian_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `yamabeOperator` on smooth functions. -/
theorem yamabeOperator_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (x : M) :
    g.yamabeOperator (c • ψ) x = c * g.yamabeOperator ψ x := by
  rw [yamabeOperator_apply, yamabeOperator_apply, dalembertian_def,
    show TauCeti.Manifold.lorentzGrad g (c • ψ) = c • TauCeti.Manifold.lorentzGrad g ψ from
      funext fun y ↦ ((eq_lorentzGrad_iff g (c • ψ) y _).2 fun v ↦ by
        rw [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul, apply_lorentzGrad_apply,
          TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]).symm,
    divVec_def, g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const c
      (((contMDiff_lorentzGrad g hψ) x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, ← divVec_def,
    ← g.dalembertian_def, Pi.smul_apply, smul_eq_mul]; ring

/-- **Dual conformal covariance of `yamabeOperator`** for `n ≥ 2` and `Ω > 0`. -/
theorem yamabeOperator_rescaleSq_inv (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hn : 2 ≤ Module.finrank ℝ E) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (x : M) :
    (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').yamabeOperator ψ x =
      Ω x ^ (-(((Module.finrank ℝ E : ℝ) + 2) / 2)) *
        g.yamabeOperator (fun y ↦ Ω y ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) * ψ y) x := by
  let p : ℝ := ((Module.finrank ℝ E : ℝ) - 2) / 2
  have hn' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hΩx := hΩ_pos x; have hΩ_ne : Ω x ≠ 0 := hΩx.ne'
  have hΩp : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Ω y ^ p) :=
    hΩ.rpow_const_of_ne (fun y ↦ (hΩ_pos y).ne') p
  have hΩp_ne : Ω x ^ p ≠ 0 := (Real.rpow_pos_of_pos hΩx p).ne'
  have hdal_mul : g.dalembertian ((fun y ↦ Ω y ^ p) * ψ) x =
      Ω x ^ p * g.dalembertian ψ x + 2 * g x (TauCeti.Manifold.lorentzGrad g (fun y ↦ Ω y ^ p) x)
        (TauCeti.Manifold.lorentzGrad g ψ x) + ψ x * g.dalembertian (fun y ↦ Ω y ^ p) x := by
    have hg₁ := ((contMDiff_lorentzGrad g hΩp) x).mdifferentiableAt (by simp)
    have hg₂ := ((contMDiff_lorentzGrad g hψ) x).mdifferentiableAt (by simp)
    have hd₁ := (hΩp x).mdifferentiableAt (by simp); have hd₂ := (hψ x).mdifferentiableAt (by simp)
    rw [dalembertian_def, show TauCeti.Manifold.lorentzGrad g ((fun y ↦ Ω y ^ p) * ψ) =
        (fun y ↦ Ω y ^ p) • TauCeti.Manifold.lorentzGrad g ψ +
          ψ • TauCeti.Manifold.lorentzGrad g (fun y ↦ Ω y ^ p) from funext fun y ↦
        ((eq_lorentzGrad_iff g ((fun z ↦ Ω z ^ p) * ψ) y _).2 fun v ↦ by
          rw [Pi.add_apply, Pi.smul_apply', Pi.smul_apply', map_add, add_apply, map_smul, map_smul,
            smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, apply_lorentzGrad_apply,
            apply_lorentzGrad_apply,
            mvfderiv_mul ((hΩp y).mdifferentiableAt (by simp)) ((hψ y).mdifferentiableAt (by simp)),
            add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (Ω y ^ p),
            mul_comm (ψ y), add_comm]).symm,
      divVec_def, g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
        (hd₁.smul_section hg₂) (hd₂.smul_section hg₁),
      ContinuousLinearMap.toLinearMap_add, map_add, ← divVec_def, ← divVec_def,
      divVec_smul_apply g.leviCivitaConnection hd₁ hg₂,
      divVec_smul_apply g.leviCivitaConnection hd₂ hg₁, ← g.dalembertian_def, ← g.dalembertian_def,
      ← apply_lorentzGrad_apply g _ x, ← apply_lorentzGrad_apply g ψ x,
      g.apply_comm x (TauCeti.Manifold.lorentzGrad g ψ x)]; ring
  have ⟨_, hdp⟩ := dalembertian_comp_hasDerivAt g isOpen_Ioi
    (contDiffOn_const.mul fun _ ht ↦ (Real.contDiffAt_rpow_const_of_ne ht.ne').contDiffWithinAt)
    (fun _ ht ↦ Real.hasDerivAt_rpow_const (Or.inl ht.ne')) hΩ hΩ_pos
    ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hΩ_ne)).const_mul p)
  rw [yamabeOperator_apply, yamabeOperator_apply,
    show (fun y ↦ Ω y ^ p * ψ y) = (fun y ↦ Ω y ^ p) * ψ from rfl, hdal_mul,
    show g.dalembertian (fun y ↦ Ω y ^ p) x = _ from hdp, show p - 1 - 1 = p - 2 by ring,
    show TauCeti.Manifold.lorentzGrad g (fun y ↦ Ω y ^ p) x = _ from
      lorentzGrad_comp_hasDerivAt g (Real.hasDerivAt_rpow_const (Or.inl hΩ_ne))
        ((hΩ x).mdifferentiableAt (by simp)),
    g.dalembertian_rescaleSq hΩ (fun y ↦ (hΩ_pos y).ne') hψ x,
    g.scalarCurvature_rescaleSq hΩ hΩ_pos x,
    show Ω x ^ (-(((Module.finrank ℝ E : ℝ) + 2) / 2)) = (Ω x ^ p)⁻¹ * (Ω x ^ 2)⁻¹ by
      rw [show -(((Module.finrank ℝ E : ℝ) + 2) / 2) = -p + -(2 : ℝ) by simp only [p]; ring,
        Real.rpow_add hΩx, Real.rpow_neg hΩx.le, Real.rpow_neg hΩx.le, Real.rpow_two],
    show Ω x ^ (p - 1) = Ω x ^ p * (Ω x)⁻¹ by rw [Real.rpow_sub_one hΩ_ne, div_eq_mul_inv],
    show Ω x ^ (p - 2) = Ω x ^ p * (Ω x ^ 2)⁻¹ by
      rw [show p - 2 = p + -(2 : ℝ) by ring, Real.rpow_add hΩx, Real.rpow_neg hΩx.le,
        Real.rpow_two]]
  simp only [map_smul, smul_apply, smul_eq_mul, p]; field_simp; ring

/-- **Conformal covariance of `yamabeOperator`** for `n ≥ 2` and `Ω > 0`. -/
theorem yamabeOperator_rescaleSq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hn : 2 ≤ Module.finrank ℝ E) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ x, 0 < Ω x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) : g.yamabeOperator φ x =
      Ω x ^ (((Module.finrank ℝ E : ℝ) + 2) / 2) *
        (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').yamabeOperator
          (fun y ↦ Ω y ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) * φ y) x := by
  let p : ℝ := ((Module.finrank ℝ E : ℝ) - 2) / 2
  have h := g.yamabeOperator_rescaleSq_inv hn hΩ hΩ_pos
    ((hΩ.rpow_const_of_ne (fun y ↦ (hΩ_pos y).ne') (-p)).mul hφ) x
  rw [show (fun y ↦ Ω y ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) * φ y) =
      (fun y ↦ Ω y ^ (-p)) * φ from rfl, h,
    show (fun y ↦ Ω y ^ p * (((fun z ↦ Ω z ^ (-p)) * φ) y)) = φ from funext fun y ↦ by
      rw [Pi.mul_apply, ← mul_assoc, ← Real.rpow_add (hΩ_pos y), add_neg_cancel, Real.rpow_zero,
        one_mul],
    ← mul_assoc, ← Real.rpow_add (hΩ_pos x), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Four-dimensional conformal covariance of `yamabeOperator`. -/
theorem yamabeOperator_rescaleSq_of_finrank_eq_four
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4) {Ω : M → ℝ}
    (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ x, 0 < Ω x) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (x : M) : Ω x ^ 3 * (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').yamabeOperator
      (fun y ↦ (Ω y)⁻¹ * φ y) x = g.yamabeOperator φ x := by
  have h := (g.yamabeOperator_rescaleSq (by omega) hΩ hΩ_pos hφ x).symm
  rw [show (((Module.finrank ℝ E : ℝ) + 2) / 2) = (3 : ℕ) by rw [hE]; norm_num,
    show (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) = -1 by rw [hE]; norm_num,
    Real.rpow_natCast (Ω x) 3] at h
  rwa [show (fun y ↦ Ω y ^ (-1 : ℝ) * φ y) = fun y ↦ (Ω y)⁻¹ * φ y from
    funext fun y ↦ by rw [Real.rpow_neg_one]] at h

/-- Four-dimensional scalar-flat specialization of `yamabeOperator`. -/
theorem yamabeOperator_rescaleSq_of_finrank_eq_four_of_isScalarFlat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hE : Module.finrank ℝ E = 4)
    (hflat : g.IsScalarFlat g.leviCivitaConnection) {Ω : M → ℝ} (hΩ : ContMDiff I 𝓘(ℝ) ∞ Ω)
    (hΩ_pos : ∀ x, 0 < Ω x) (ψ : M → ℝ) (x : M) :
    (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').yamabeOperator ψ x =
      (g.rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne').dalembertian ψ x +
        (g.dalembertian Ω x / Ω x ^ 3) * ψ x := by
  rw [yamabeOperator_apply, g.scalarCurvature_rescaleSq_of_finrank_eq_four hE hΩ hΩ_pos x,
    (g.isScalarFlat_iff _).1 hflat x, hE]; ring
end T2
end Core

section MinkowskiWitnesses
/-- **Concrete Lorentzian conformal scalar-curvature witness**: rescaling `minkowskiMetric4` by
`Ω(x) = exp (-x₀)` produces positive scalar curvature `6 * exp (2 * x₀)`. -/
theorem scalarCurvature_minkowskiMetric4_rescaleSq_exp_neg_time (x : EuclideanSpace ℝ (Fin 4)) :
    let hΩ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0)) :=
      (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg).contMDiff
    let g' := minkowskiMetric4.rescaleSq (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0)) hΩ
      (fun y ↦ Real.exp_ne_zero (-y 0))
    g'.scalarCurvature g'.leviCivitaConnection x = 6 * Real.exp (2 * x 0) := by
  intro hΩ g'
  have hdf (y : EuclideanSpace ℝ (Fin 4)) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-z 0))
        ((-Real.exp (-y 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) y :=
    (((Real.hasDerivAt_exp (-y 0)).comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.neg).congr_fderiv
        (by ext v; simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  let W := TauCeti.Manifold.lorentzGrad minkowskiMetric4 (fun y ↦ Real.exp (-y 0))
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e0t (y : EuclideanSpace ℝ (Fin 4)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    (NormedSpace.fromTangentSpace y).symm e0
  have hW_eq : (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      fun y ↦ Real.exp (-y 0) • e0 := funext fun y ↦ by
    change W y = Real.exp (-y 0) • e0t y
    refine ((eq_lorentzGrad_iff minkowskiMetric4 (fun z ↦ Real.exp (-z 0)) y _).2 fun v ↦ ?_).symm
    rw [minkowskiMetric4_apply, map_smul, minkowskiBilin4CLM_apply, mvfderiv_eq_fderiv,
      (hdf y).fderiv, ContinuousLinearEquiv.apply_symm_apply]
    simp [e0, EuclideanSpace.proj]
  have hdiff : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x := by
    rw [hW_eq]; exact (hdf x).differentiableAt.smul_const e0
  have hd : HasFDerivAt (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (((-Real.exp (-x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight e0) x := by
    rw [hW_eq]; exact (hdf x).smul_const e0
  let L := (-Real.exp (-x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap.comp
    (NormedSpace.fromTangentSpace x).toLinearMap
  have hdal : minkowskiMetric4.dalembertian (fun y ↦ Real.exp (-y 0)) x = -Real.exp (-x 0) := by
    rw [dalembertian_def, divVec_def, show TauCeti.Manifold.lorentzGrad minkowskiMetric4
      (fun y ↦ Real.exp (-y 0)) = W from rfl,
      show (minkowskiMetric4.leviCivitaConnection W x).toLinearMap = L.smulRight (e0t x) by
        ext u; change minkowskiMetric4.leviCivitaConnection W x u = L u • e0t x
        rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _
          (mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hdiff) u]
        have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hdiff
          (NormedSpace.fromTangentSpace x u)
        change CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)) W x u = fderiv ℝ W x (NormedSpace.fromTangentSpace x u) at hf
        rw [hf, hd.fderiv]; refine (NormedSpace.fromTangentSpace x).injective ?_
        change ((-Real.exp (-x 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))
          (NormedSpace.fromTangentSpace x u) • e0 = NormedSpace.fromTangentSpace x (L u • e0t x)
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]; rfl, LinearMap.trace_smulRight]
    simp [L, e0t, e0, EuclideanSpace.proj]
  change (minkowskiMetric4.rescaleSq (fun y ↦ Real.exp (-y 0)) hΩ
      (fun y ↦ (Real.exp_pos (-y 0)).ne')).scalarCurvature _ x = 6 * Real.exp (2 * x 0)
  rw [minkowskiMetric4.scalarCurvature_rescaleSq_of_finrank_eq_four (by simp) hΩ
      (fun y ↦ Real.exp_pos (-y 0)) x,
    show minkowskiMetric4.scalarCurvature minkowskiMetric4.leviCivitaConnection x = 0 by
      rw [minkowskiMetric4_def, scalarCurvature_constNondegenerateMetric],
    hdal, zero_div, zero_sub, show Real.exp (-x 0) ^ 3 = Real.exp (-x 0) * Real.exp (-2 * x 0) by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring]
  have hne1 := Real.exp_ne_zero (-x 0); have hne2 := Real.exp_ne_zero (-2 * x 0)
  calc -(6 * -Real.exp (-x 0) / (Real.exp (-x 0) * Real.exp (-2 * x 0)))
      = 6 * (Real.exp (-2 * x 0))⁻¹ := by field_simp
    _ = 6 * Real.exp (2 * x 0) := by rw [← Real.exp_neg]; congr 2; ring

/-- Consequently, `minkowskiMetric4` rescaled by `Ω(x) = exp (-x₀)` is Lorentzian of signature
`(3, 1)` and **not** scalar-flat. -/
theorem not_isScalarFlat_minkowskiMetric4_rescaleSq_exp_neg_time :
    let hΩ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0)) :=
      (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.neg).contMDiff
    let g' := minkowskiMetric4.rescaleSq (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (-y 0)) hΩ
      (fun y ↦ Real.exp_ne_zero (-y 0))
    IsLorentzianMetric 3 g' ∧ ¬ g'.IsScalarFlat g'.leviCivitaConnection := by
  intro hΩ g'
  refine ⟨(minkowskiMetric4.isLorentzianMetric_rescaleSq 3 hΩ _).2
    isLorentzianMetric_minkowskiMetric4, fun hflat ↦ ?_⟩
  have h0 := (g'.isScalarFlat_iff _).1 hflat 0
  rw [scalarCurvature_minkowskiMetric4_rescaleSq_exp_neg_time 0] at h0; simp at h0
end MinkowskiWitnesses

end TauCeti.Manifold.ContMDiffNondegenerateMetric
