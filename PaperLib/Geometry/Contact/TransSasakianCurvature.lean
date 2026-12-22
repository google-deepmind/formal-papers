module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Nil.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Identities for 3-Dimensional Trans-Sasakian Manifolds

Intrinsic curvature infrastructure for smooth almost contact metric manifolds and the complete
curvature, Ricci, Ricci-operator, and `*-Ricci` identities for `3`-dimensional trans-Sasakian
manifolds of type `(α, β)` and their constant-`(a, b)` specialization.

## Main declarations
- `TauCeti.Manifold.AlmostContactMetricStructure.starRicciTensor`, `starRicciTensor_def`,
  `starRicciTensor_eq_sum`: intrinsic `*-Ricci` tensor `S*(u, v) = (1 / 2) tr(z ↦ φ(R(u, φ v) z))`.
- `TauCeti.Manifold.ricciOperator`, `ricciOperator_def`, `inner_ricciOperator`,
  `inner_ricciOperator_left`: the Riemannian Ricci operator `Q` satisfying `⟪Q u, v⟫ = Ric(u, v)`.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsTransSasakian.curvatureTensor_ξ`,
  `mvfderiv_α_ξ_add_two_mul`, `mul_eq_zero_of_const_α`, `ricciTensor_ξ`, `ricciTensor_eq`,
  `curvatureTensor_eq`: unconditional `3`-dimensional trans-Sasakian curvature formulas.
- `TauCeti.Manifold.AlmostContactMetricStructure.IsTransSasakian.curvatureTensor_ξ_const`,
  `ricciTensor_const`, `ricciTensor_ξ_const`, `ricciOperator_const`, `starRicciTensor_const`:
  constant-`(a, b)` specializations.
- `TauCeti.Manifold.scalarCurvature_nil`, `TauCeti.Manifold.starRicciTensor_nilSasakianStructure`:
  curvature witnesses on Thurston's `Nil` geometry.

## References

* Sumanjit Sarkar, Santu Dey, Arindam Bhattacharyya, *Ricci solitons and certain related metrics
  on 3-dimensional trans-Sasakian manifold*, arXiv:2106.10722 (2021) (source licensed under CC
  BY 4.0).
-/

public section

open Bundle CovariantDerivative VectorField Riemannian.Tensor
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

/-! ### Intrinsic `*-Ricci` Tensor and Ricci Operator -/

section StarRicci

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The intrinsic `*-Ricci` tensor of a smooth almost contact metric manifold, defined by
`S*(u, v) = (1 / 2) * tr(z ↦ φ(R(u, φ v) z))`. -/
@[expose] def AlmostContactMetricStructure.starRicciTensor
    (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x)
    ((S.φ x).comp ((leviCivitaConnection I M).curvatureTensor x u (S.φ x v)))

/-- Unfolding lemma for `AlmostContactMetricStructure.starRicciTensor`. -/
theorem AlmostContactMetricStructure.starRicciTensor_def
    (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    S.starRicciTensor x u v = (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x)
      ((S.φ x).comp ((leviCivitaConnection I M).curvatureTensor x u (S.φ x v))) := rfl

/-- Orthonormal-basis trace formula for the `*-Ricci` tensor:
`S*(u, v) = (1 / 2) * ∑ i, ⟪φ(R(u, φ v) (b i)), b i⟫`. -/
theorem AlmostContactMetricStructure.starRicciTensor_eq_sum
    {ι : Type*} [Fintype ι] (S : AlmostContactMetricStructure I M) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    S.starRicciTensor x u v = (1 / 2 : ℝ) *
      ∑ i, inner ℝ (S.φ x ((leviCivitaConnection I M).curvatureTensor x u (S.φ x v) (b i)))
        (b i) := by
  rw [starRicciTensor_def, LinearMap.trace_eq_sum_inner _ b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, LinearMap.comp_apply]

end StarRicci

section RicciOperator

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Ricci operator `Q : T_x M →ₗ[ℝ] T_x M` associated with the Levi-Civita Ricci tensor by
metric duality `⟪Q u, v⟫ = Ric(u, v)`. -/
@[expose] def ricciOperator (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := rieszDual (I := I) x ((leviCivitaConnection I M).ricciTensor x u).toContinuousLinearMap
  map_add' u₁ u₂ := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left, inner_rieszDual, inner_rieszDual, inner_rieszDual]
    simp
  map_smul' c u := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_smul_left, inner_rieszDual, inner_rieszDual]
    simp

/-- Unfolding lemma for `ricciOperator`. -/
theorem ricciOperator_def (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      rieszDual (I := I) x ((leviCivitaConnection I M).ricciTensor x u).toContinuousLinearMap := rfl

/-- Metric duality for the Ricci operator: `⟪Q u, v⟫ = Ric(u, v)`. -/
@[simp, grind =]
theorem inner_ricciOperator (x : M) (u v : TangentSpace I x) :
    inner ℝ (ricciOperator I x u) v = (leviCivitaConnection I M).ricciTensor x u v := by
  rw [ricciOperator_def, inner_rieszDual]
  rfl

/-- Symmetry of the Ricci operator: `⟪u, Q v⟫ = Ric(u, v)`. -/
theorem inner_ricciOperator_left (x : M) (u v : TangentSpace I x) :
    inner ℝ u (ricciOperator I x v) = (leviCivitaConnection I M).ricciTensor x u v := by
  rw [real_inner_comm, inner_ricciOperator]
  exact IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
    (torsion_leviCivitaConnection_eq_zero I) x v u

end RicciOperator

/-! ### Unconditional 3D Trans-Sasakian Curvature Formulas -/

namespace AlmostContactMetricStructure.IsTransSasakian

section Curvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M} {α β : M → ℝ}

omit [T2Space M] in
private theorem leviCivita_torsion_free {U V : Π y : M, TangentSpace I y} {y : M}
    (hU : MDiffAt (T% U) y) (hV : MDiffAt (T% V) y) :
    leviCivitaConnection I M V y (U y) - leviCivitaConnection I M U y (V y) =
      mlieBracket I U V y :=
  ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
    (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).torsion) hU hV

private theorem covDeriv_covDeriv_ξ (h : S.IsTransSasakian α β)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M S.ξ y (Y y)) x (X x) =
      (α x ^ 2 - β x ^ 2) • (S.η x (Y x) • X x) +
        (2 * α x * β x) • (S.η x (Y x) • S.φ x (X x)) -
        mvfderiv I α x (X x) • S.φ x (Y x) +
        mvfderiv I β x (X x) • (Y x - S.η x (Y x) • S.ξ x) +
        (-(α x ^ 2 * inner ℝ (X x) (Y x)) -
          β x ^ 2 * inner ℝ (S.φ x (X x)) (S.φ x (Y x)) +
          β x ^ 2 * S.η x (Y x) * S.η x (X x)) • S.ξ x +
        leviCivitaConnection I M S.ξ x (leviCivitaConnection I M Y x (X x)) := by
  let cov := leviCivitaConnection I M
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  have hαd : MDifferentiableAt I 𝓘(ℝ) α x := h.contMDiff_α.contMDiffAt.mdifferentiableAt (by simp)
  have hβd : MDifferentiableAt I 𝓘(ℝ) β x := h.contMDiff_β.contMDiffAt.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.contMDiffAt.mdifferentiableAt (by simp)
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hφYd : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := hφY.contMDiffAt.mdifferentiableAt (by simp)
  have hηY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (Y y)) := S.contMDiff_η_apply hY
  have hηYd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.η y (Y y)) x :=
    hηY.contMDiffAt.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  let fnegα : M → ℝ := fun y ↦ -α y
  let fnegβη : M → ℝ := fun y ↦ -(β y * S.η y (Y y))
  have h1s : CMDiff ∞ (T% (fnegα • fun y ↦ S.φ y (Y y))) := h.contMDiff_α.neg.smul_section hφY
  have h2s : CMDiff ∞ (T% (β • Y)) := h.contMDiff_β.smul_section hY
  have h3s : CMDiff ∞ (T% (fnegβη • S.ξ)) := (h.contMDiff_β.mul hηY).neg.smul_section S.contMDiff_ξ
  have hsmul : ∀ (f : M → ℝ) (V : Π y : M, TangentSpace I y) (y : M), (f • V) y = f y • V y :=
    fun _ _ _ ↦ rfl
  have hfun : (fun y ↦ cov S.ξ y (Y y)) =
      (fnegα • fun y ↦ S.φ y (Y y)) + ((β • Y) + (fnegβη • S.ξ)) := by
    funext y
    rw [h.covDeriv_ξ y (Y y)]
    simp only [Pi.add_apply, hsmul, fnegα, fnegβη, smul_sub]
    module
  have hmuld : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ β y * S.η y (Y y)) x := hβd.mul hηYd
  have hderiv_mul : mvfderiv I (fun y ↦ β y * S.η y (Y y)) x (X x) =
      β x * mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) +
        S.η x (Y x) * mvfderiv I β x (X x) := by
    have hmul' : (fun y ↦ β y * S.η y (Y y)) = β * fun y ↦ S.η y (Y y) := rfl
    rw [hmul', mvfderiv_mul (I := I) hβd hηYd]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hφ_cov : cov (fun y ↦ S.φ y (Y y)) x (X x) =
      S.covDerivPhi X Y x + S.φ x (cov Y x (X x)) := by
    rw [AlmostContactMetricStructure.covDerivPhi_def]; abel
  have hη_cov : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      S.covDerivEta X Y x + S.η x (cov Y x (X x)) := by
    rw [AlmostContactMetricStructure.covDerivEta_def]; abel
  have hfnegαd : MDifferentiableAt I 𝓘(ℝ) fnegα x := hαd.neg
  have hfnegβηd : MDifferentiableAt I 𝓘(ℝ) fnegβη x := hmuld.neg
  change cov (fun y ↦ cov S.ξ y (Y y)) x (X x) = _
  rw [hfun,
    hcov.add (h1s.contMDiffAt.mdifferentiableAt (by simp))
      ((h2s.add_section h3s).contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply,
    hcov.add (h2s.contMDiffAt.mdifferentiableAt (by simp))
      (h3s.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x),
    add_apply,
    hcov.leibniz hφYd hfnegαd (Set.mem_univ x),
    hcov.leibniz hYd hβd (Set.mem_univ x),
    hcov.leibniz hξd hfnegβηd (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, fnegα, fnegβη]
  have hnegα : mvfderiv I (fun y ↦ -α y) x (X x) = -mvfderiv I α x (X x) := by
    change mvfderiv I (-α) x (X x) = _; rw [mvfderiv_neg]; simp
  have hnegβη : mvfderiv I (fun y ↦ -(β y * S.η y (Y y))) x (X x) =
      -mvfderiv I (fun y ↦ β y * S.η y (Y y)) x (X x) := by
    change mvfderiv I (-(fun y ↦ β y * S.η y (Y y))) x (X x) = _; rw [mvfderiv_neg]; simp
  rw [hnegα, hnegβη, hderiv_mul, hφ_cov, hη_cov, h.covDerivPhi_eq hX hY x, h.covDerivEta_eq X hY x,
    h.covDeriv_ξ x (X x), h.covDeriv_ξ x (cov Y x (X x))]
  module

/-- Unconditional formula for `R(u, v) ξ` on any trans-Sasakian manifold of type `(α, β)` (in any
dimension):
`R(u, v) ξ = (α² - β²)(η(v) u - η(u) v) + 2 α β (η(v) φ u - η(u) φ v)
  + (v α) φ u - (u α) φ v + (u β)(v - η(v) ξ) - (v β)(u - η(u) ξ)`. -/
theorem curvatureTensor_ξ (h : S.IsTransSasakian α β) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      (α x ^ 2 - β x ^ 2) • (S.η x v • u - S.η x u • v) +
        (2 * α x * β x) • (S.η x v • S.φ x u - S.η x u • S.φ x v) +
        mvfderiv I α x v • S.φ x u - mvfderiv I α x u • S.φ x v +
        mvfderiv I β x u • (v - S.η x v • S.ξ x) -
        mvfderiv I β x v • (u - S.η x u • S.ξ x) := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [← hXu, ← hYv,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hξ,
    (leviCivitaConnection I M).curvatureOperator_apply,
    h.covDeriv_covDeriv_ξ hX hY x, h.covDeriv_covDeriv_ξ hY hX x,
    ← leviCivita_torsion_free (hX.contMDiffAt.mdifferentiableAt (by simp))
      (hY.contMDiffAt.mdifferentiableAt (by simp)),
    map_sub, real_inner_comm (Y x) (X x), real_inner_comm (S.φ x (Y x)) (S.φ x (X x))]
  module

private theorem curvatureTensor_ξ_of_η_eq_zero (h : S.IsTransSasakian α β) (x : M)
    {u : TangentSpace I x} (hu : S.η x u = 0) :
    (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) =
      (α x ^ 2 - β x ^ 2 - mvfderiv I β x (S.ξ x)) • u +
        (2 * α x * β x + mvfderiv I α x (S.ξ x)) • S.φ x u := by
  rw [h.curvatureTensor_ξ x u (S.ξ x), S.η_ξ, hu, S.φ_ξ]
  simp only [one_smul, zero_smul, sub_zero, sub_self, smul_zero, add_zero]
  module

/-- Compatibility identity on every `3`-dimensional trans-Sasakian manifold:
`ξ(α) + 2 α β = 0`. -/
theorem mvfderiv_α_ξ_add_two_mul (h : S.IsTransSasakian α β)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    mvfderiv I α x (S.ξ x) + 2 * α x * β x = 0 := by
  obtain ⟨b, hb2, hφ0, hφ1, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (b 0) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by
    rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hsymm : inner ℝ ((leviCivitaConnection I M).curvatureTensor x (b 0) (S.ξ x) (S.ξ x)) (b 1) =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x (b 1) (S.ξ x) (S.ξ x)) (b 0) := by
    let cov := leviCivitaConnection I M
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
    calc inner ℝ (cov.curvatureTensor x (b 0) (S.ξ x) (S.ξ x)) (b 1)
        = cov.riemannCurvatureTensor x (b 0) (S.ξ x) (S.ξ x) (b 1) :=
          (cov.riemannCurvatureTensor_apply x _ _ _ _).symm
      _ = cov.riemannCurvatureTensor x (S.ξ x) (b 1) (b 0) (S.ξ x) :=
          IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hmc ht x _ _ _ _
      _ = -cov.riemannCurvatureTensor x (b 1) (S.ξ x) (b 0) (S.ξ x) :=
          cov.riemannCurvatureTensor_antisymm_first x _ _ _ _
      _ = cov.riemannCurvatureTensor x (b 1) (S.ξ x) (S.ξ x) (b 0) := by
          rw [IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x _ _ _ _, neg_neg]
      _ = inner ℝ (cov.curvatureTensor x (b 1) (S.ξ x) (S.ξ x)) (b 0) :=
          cov.riemannCurvatureTensor_apply x _ _ _ _
  rw [h.curvatureTensor_ξ_of_η_eq_zero x hη0, h.curvatureTensor_ξ_of_η_eq_zero x hη1,
    hφ0, hφ1] at hsymm
  simp only [inner_add_left, inner_smul_left, inner_neg_left, RCLike.conj_to_real,
    b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
    b.inner_eq_one] at hsymm
  linarith

/-- On a `3`-dimensional trans-Sasakian manifold with constant first structure function `α = a`,
necessarily `a * β x = 0` at every point `x`. -/
theorem mul_eq_zero_of_const_α {a : ℝ} (h : S.IsTransSasakian (fun _ ↦ a) β)
    (hdim : Module.finrank ℝ E = 3) (x : M) : a * β x = 0 := by
  have h1 := h.mvfderiv_α_ξ_add_two_mul hdim x
  rw [mvfderiv_const, zero_apply, zero_add] at h1
  linarith

private theorem ricciTensor_basis_ξ (h : S.IsTransSasakian α β) {x : M}
    {b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x)}
    (hb2 : b 2 = S.ξ x) (hφ0 : S.φ x (b 0) = b 1) (hφ1 : S.φ x (b 1) = -b 0)
    (i : Fin 3) :
    (leviCivitaConnection I M).ricciTensor x (b i) (S.ξ x) =
      (2 * (α x ^ 2 - β x ^ 2) - mvfderiv I β x (S.ξ x)) * S.η x (b i) -
        mvfderiv I β x (b i) - mvfderiv I α x (S.φ x (b i)) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b, Fin.sum_univ_three]
  have hself : ∀ u, cov.riemannCurvatureTensor x u u (S.ξ x) u = 0 := fun u ↦ by
    have h0 := cov.riemannCurvatureTensor_antisymm_first x u u (S.ξ x) u; linarith
  have hlast : ∀ u, cov.riemannCurvatureTensor x (S.ξ x) u (S.ξ x) (S.ξ x) = 0 := fun u ↦ by
    have h0 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x (S.ξ x) u (S.ξ x)
      (S.ξ x)
    linarith
  match i with
  | 0 =>
    rw [hself (b 0), hb2, hlast (b 0), zero_add, add_zero, riemannCurvatureTensor_apply,
      h.curvatureTensor_ξ x (b 1) (b 0), hη0, hη1, hφ0, hφ1]
    simp only [zero_smul, sub_self, smul_zero, zero_add, sub_zero, inner_sub_left, inner_add_left,
      inner_smul_left, inner_neg_left, RCLike.conj_to_real,
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), b.inner_eq_one]
    ring
  | 1 =>
    rw [hself (b 1), hb2, hlast (b 1), add_zero, add_zero, riemannCurvatureTensor_apply,
      h.curvatureTensor_ξ x (b 0) (b 1), hη0, hη1, hφ0, hφ1]
    simp only [zero_smul, sub_self, smul_zero, zero_add, sub_zero, inner_sub_left, inner_add_left,
      inner_smul_left, inner_neg_left, RCLike.conj_to_real,
      b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0), b.inner_eq_one, map_neg]
    ring
  | 2 =>
    rw [hb2, hself (S.ξ x), add_zero, riemannCurvatureTensor_apply, riemannCurvatureTensor_apply,
      h.curvatureTensor_ξ_of_η_eq_zero x hη0, h.curvatureTensor_ξ_of_η_eq_zero x hη1,
      hφ0, hφ1, S.η_ξ, S.φ_ξ, map_zero (mvfderiv I α x)]
    simp only [inner_add_left, inner_smul_left, inner_neg_left, RCLike.conj_to_real,
      b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), b.inner_eq_one]
    ring

/-- Ricci curvature against `ξ` on a `3`-dimensional trans-Sasakian manifold:
`Ric(u, ξ) = (2 (α² - β²) - ξ(β)) η(u) - u(β) - (φ u)(α)`. -/
theorem ricciTensor_ξ (h : S.IsTransSasakian α β) (hdim : Module.finrank ℝ E = 3)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      (2 * (α x ^ 2 - β x ^ 2) - mvfderiv I β x (S.ξ x)) * S.η x u -
        mvfderiv I β x u - mvfderiv I α x (S.φ x u) := by
  obtain ⟨b, hb2, hφ0, hφ1, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hu : u = ∑ i : Fin 3, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h.ricciTensor_basis_ξ hb2 hφ0 hφ1 i]
  ring

private theorem ricciTensor_basis (h : S.IsTransSasakian α β) (hdim : Module.finrank ℝ E = 3)
    {x : M} {b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x)}
    (hb2 : b 2 = S.ξ x) (hφ0 : S.φ x (b 0) = b 1) (hφ1 : S.φ x (b 1) = -b 0)
    (i j : Fin 3) :
    (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
      ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
          (α x ^ 2 - β x ^ 2)) * inner ℝ (b i) (b j) -
        ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
          3 * (α x ^ 2 - β x ^ 2)) * S.η x (b i) * S.η x (b j) -
        (mvfderiv I β x (b j) + mvfderiv I α x (S.φ x (b j))) * S.η x (b i) -
        (mvfderiv I β x (b i) + mvfderiv I α x (S.φ x (b i))) * S.η x (b j) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hη0 : S.η x (b 0) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη1 : S.η x (b 1) = 0 := by rw [← S.inner_ξ_right, ← hb2, b.inner_eq_zero (by decide)]
  have hη2 : S.η x (b 2) = 1 := by rw [hb2, S.η_ξ]
  have hself1 : ∀ u v z, cov.riemannCurvatureTensor x u u v z = 0 := fun u v z ↦ by
    have h0 := cov.riemannCurvatureTensor_antisymm_first x u u v z; linarith
  have hself2 : ∀ u v w, cov.riemannCurvatureTensor x u v w w = 0 := fun u v w ↦ by
    have h0 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc x u v w w; linarith
  have hR02 : cov.riemannCurvatureTensor x (b 2) (b 0) (b 0) (b 2) =
      α x ^ 2 - β x ^ 2 - mvfderiv I β x (S.ξ x) := by
    rw [cov.riemannCurvatureTensor_antisymm_first,
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc, neg_neg,
      riemannCurvatureTensor_apply, hb2, h.curvatureTensor_ξ_of_η_eq_zero x hη0, hφ0]
    simp [inner_add_left, inner_smul_left, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]
  have hR12 : cov.riemannCurvatureTensor x (b 2) (b 1) (b 1) (b 2) =
      α x ^ 2 - β x ^ 2 - mvfderiv I β x (S.ξ x) := by
    rw [cov.riemannCurvatureTensor_antisymm_first,
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc, neg_neg,
      riemannCurvatureTensor_apply, hb2, h.curvatureTensor_ξ_of_η_eq_zero x hη1, hφ1]
    simp [inner_add_left, inner_smul_left, inner_neg_left,
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]
  have hR01 : cov.ricciTensor x (b 0) (b 1) = 0 := by
    rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b, Fin.sum_univ_three, hself1, hself2,
      zero_add, zero_add, cov.riemannCurvatureTensor_antisymm_first,
      IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc, neg_neg,
      riemannCurvatureTensor_apply, hb2, h.curvatureTensor_ξ_of_η_eq_zero x hη0, hφ0]
    have hcomp := h.mvfderiv_α_ξ_add_two_mul hdim x
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), b.inner_eq_one, mul_zero, zero_add, mul_one]
    linarith
  have hdiag_eq : cov.ricciTensor x (b 0) (b 0) = cov.ricciTensor x (b 1) (b 1) := by
    rw [cov.ricciTensor_eq_sum_riemannCurvatureTensor x b,
      cov.ricciTensor_eq_sum_riemannCurvatureTensor x b, Fin.sum_univ_three, Fin.sum_univ_three,
      hself1, hself1, zero_add, add_zero, hR02, hR12]
    have hK : cov.riemannCurvatureTensor x (b 1) (b 0) (b 0) (b 1) =
        cov.riemannCurvatureTensor x (b 0) (b 1) (b 1) (b 0) := by
      rw [cov.riemannCurvatureTensor_antisymm_first,
        IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc, neg_neg]
    linarith
  have hscal : cov.scalarCurvature x =
      cov.ricciTensor x (b 0) (b 0) + cov.ricciTensor x (b 1) (b 1) +
        cov.ricciTensor x (b 2) (b 2) := by
    rw [cov.scalarCurvature_eq_sum x b, Fin.sum_univ_three]
  have h22 : cov.ricciTensor x (b 2) (b 2) =
      2 * (α x ^ 2 - β x ^ 2) - 2 * mvfderiv I β x (S.ξ x) := by
    have h22' := h.ricciTensor_basis_ξ hb2 hφ0 hφ1 2
    rw [← hb2] at h22'
    rw [h22', hb2, S.η_ξ, S.φ_ξ, map_zero]
    ring
  have h00 : cov.ricciTensor x (b 0) (b 0) =
      cov.scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) - (α x ^ 2 - β x ^ 2) := by linarith
  have h11 : cov.ricciTensor x (b 1) (b 1) =
      cov.scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) - (α x ^ 2 - β x ^ 2) := by linarith
  have h02 : cov.ricciTensor x (b 0) (b 2) = -(mvfderiv I β x (b 0) + mvfderiv I α x (b 1)) := by
    have h02' := h.ricciTensor_basis_ξ hb2 hφ0 hφ1 0
    rw [← hb2, hη0, hφ0] at h02'; linarith
  have h12 : cov.ricciTensor x (b 1) (b 2) = -(mvfderiv I β x (b 1) - mvfderiv I α x (b 0)) := by
    have h12' := h.ricciTensor_basis_ξ hb2 hφ0 hφ1 1
    rw [← hb2, hη1, hφ1, map_neg] at h12'; linarith
  have hcomm : ∀ p q, cov.ricciTensor x (b p) (b q) = cov.ricciTensor x (b q) (b p) :=
    fun p q ↦ IsMetricCompatible.ricciTensor_comm cov hmc ht x (b p) (b q)
  change cov.ricciTensor x (b i) (b j) =
    (cov.scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) - (α x ^ 2 - β x ^ 2)) *
        inner ℝ (b i) (b j) -
      (cov.scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) - 3 * (α x ^ 2 - β x ^ 2)) *
        S.η x (b i) * S.η x (b j) -
      (mvfderiv I β x (b j) + mvfderiv I α x (S.φ x (b j))) * S.η x (b i) -
      (mvfderiv I β x (b i) + mvfderiv I α x (S.φ x (b i))) * S.η x (b j)
  match i, j with
  | 0, 0 => rw [h00, hη0, b.inner_eq_one]; ring
  | 0, 1 => rw [hR01, hη0, hη1, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1)]; ring
  | 0, 2 => rw [h02, hη0, hη2, hφ0, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)]; ring
  | 1, 0 => rw [hcomm 1 0, hR01, hη0, hη1, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]; ring
  | 1, 1 => rw [h11, hη1, b.inner_eq_one]; ring
  | 1, 2 => rw [h12, hη1, hη2, hφ1, map_neg, b.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]; ring
  | 2, 0 => rw [hcomm 2 0, h02, hη0, hη2, hφ0, b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]; ring
  | 2, 1 =>
    rw [hcomm 2 1, h12, hη1, hη2, hφ1, map_neg, b.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
    ring
  | 2, 2 => rw [h22, hη2, b.inner_eq_one, hb2, S.φ_ξ, map_zero]; ring

/-- Full Ricci tensor formula on a `3`-dimensional trans-Sasakian manifold in terms of the scalar
curvature, `(α, β)`, and their derivatives along `ξ` and `φ`. -/
theorem ricciTensor_eq (h : S.IsTransSasakian α β) (hdim : Module.finrank ℝ E = 3)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
          (α x ^ 2 - β x ^ 2)) * inner ℝ u v -
        ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
          3 * (α x ^ 2 - β x ^ 2)) * S.η x u * S.η x v -
        (mvfderiv I β x v + mvfderiv I α x (S.φ x v)) * S.η x u -
        (mvfderiv I β x u + mvfderiv I α x (S.φ x u)) * S.η x v := by
  obtain ⟨b, hb2, hφ0, hφ1, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hu : u = ∑ i : Fin 3, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
  have hv : v = ∑ j : Fin 3, inner ℝ (b j) v • b j := (b.sum_repr' v).symm
  have hstep : ∀ i : Fin 3,
      (leviCivitaConnection I M).ricciTensor x (b i) v =
        ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
            (α x ^ 2 - β x ^ 2)) * inner ℝ (b i) v -
          ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
            3 * (α x ^ 2 - β x ^ 2)) * S.η x (b i) * S.η x v -
          (mvfderiv I β x v + mvfderiv I α x (S.φ x v)) * S.η x (b i) -
          (mvfderiv I β x (b i) + mvfderiv I α x (S.φ x (b i))) * S.η x v := by
    intro i
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, inner_sum, inner_smul_right,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h.ricciTensor_basis hdim hb2 hφ0 hφ1 i j]
    ring
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sum_inner, inner_smul_left, RCLike.conj_to_real,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hstep i]
  ring

/-- Full Riemann curvature tensor formula on a `3`-dimensional trans-Sasakian manifold in terms of
the scalar curvature, `(α, β)`, and their gradients `mgradient I α`, `mgradient I β`. -/
theorem curvatureTensor_eq (h : S.IsTransSasakian α β) (hdim : Module.finrank ℝ E = 3)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      ((leviCivitaConnection I M).scalarCurvature x / 2 + 2 * mvfderiv I β x (S.ξ x) -
          2 * (α x ^ 2 - β x ^ 2)) • (inner ℝ v w • u - inner ℝ u w • v) -
        inner ℝ v w •
          ((((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
              3 * (α x ^ 2 - β x ^ 2)) * S.η x u) • S.ξ x -
            S.η x u • (S.φ x (mgradient I α x) - mgradient I β x) +
            (mvfderiv I β x u + mvfderiv I α x (S.φ x u)) • S.ξ x) +
        inner ℝ u w •
          ((((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
              3 * (α x ^ 2 - β x ^ 2)) * S.η x v) • S.ξ x -
            S.η x v • (S.φ x (mgradient I α x) - mgradient I β x) +
            (mvfderiv I β x v + mvfderiv I α x (S.φ x v)) • S.ξ x) -
        ((mvfderiv I β x w + mvfderiv I α x (S.φ x w)) * S.η x v +
          (mvfderiv I β x v + mvfderiv I α x (S.φ x v)) * S.η x w +
          ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
            3 * (α x ^ 2 - β x ^ 2)) * S.η x v * S.η x w) • u +
        ((mvfderiv I β x w + mvfderiv I α x (S.φ x w)) * S.η x u +
          (mvfderiv I β x u + mvfderiv I α x (S.φ x u)) * S.η x w +
          ((leviCivitaConnection I M).scalarCurvature x / 2 + mvfderiv I β x (S.ξ x) -
            3 * (α x ^ 2 - β x ^ 2)) * S.η x u * S.η x w) • v := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  apply ext_inner_right ℝ
  intro z
  have hRm : inner ℝ (cov.curvatureTensor x u v w) z =
      LinearMap.BilinForm.kulkarniNomizu (cov.schoutenTensor x)
        (innerₗ (TangentSpace I x)) u v w z := by
    rw [← cov.riemannCurvatureTensor_apply]
    exact IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
      cov hmc x hfin u v w z
  have hP : ∀ p q : TangentSpace I x, cov.schoutenTensor x p q =
      cov.ricciTensor x p q - cov.scalarCurvature x / 4 * inner ℝ p q := fun p q ↦ by
    rw [cov.schoutenTensor_apply x p q, hfin]
    norm_num
  have hgrad_α : inner ℝ (S.φ x (mgradient I α x)) z = -mvfderiv I α x (S.φ x z) := by
    rw [S.inner_φ_left, inner_mgradient]
  have hgrad_β : inner ℝ (mgradient I β x) z = mvfderiv I β x z := inner_mgradient z
  change inner ℝ (cov.curvatureTensor x u v w) z = _
  rw [hRm, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [innerₗ_apply_apply, hP, cov, h.ricciTensor_eq hdim x,
    inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    S.inner_ξ_left, hgrad_α, hgrad_β]
  ring

end Curvature

/-! ### Constant `(a, b)` Specializations -/

section ConstantType

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : AlmostContactMetricStructure I M} {a b : ℝ}

/-- On a `3`-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`R(u, v) ξ = (a² - b²)(η(v) u - η(u) v)`. -/
theorem curvatureTensor_ξ_const (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      (a ^ 2 - b ^ 2) • (S.η x v • u - S.η x u • v) := by
  have hab : a * b = 0 := h.mul_eq_zero_of_const_α hdim x
  rw [h.curvatureTensor_ξ x u v, mvfderiv_const, mvfderiv_const]
  simp [show 2 * a * b = 0 by linarith]

/-- On a `3`-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`Ric(u, v) = (r/2 - (a² - b²)) ⟪u, v⟫ - (r/2 - 3(a² - b²)) η(u) η(v)`. -/
theorem ricciTensor_const (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - (a ^ 2 - b ^ 2)) * inner ℝ u v -
        ((leviCivitaConnection I M).scalarCurvature x / 2 - 3 * (a ^ 2 - b ^ 2)) *
          S.η x u * S.η x v := by
  rw [h.ricciTensor_eq hdim x u v, mvfderiv_const, mvfderiv_const]
  simp

/-- On a `3`-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`Ric(u, ξ) = 2 (a² - b²) η(u)`. -/
theorem ricciTensor_ξ_const (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = 2 * (a ^ 2 - b ^ 2) * S.η x u := by
  rw [h.ricciTensor_ξ hdim x u, mvfderiv_const, mvfderiv_const]
  simp

/-- On a `3`-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`Q u = (r/2 - (a² - b²)) u - (r/2 - 3(a² - b²)) η(u) ξ`. -/
theorem ricciOperator_const (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u : TangentSpace I x) :
    ricciOperator I x u =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - (a ^ 2 - b ^ 2)) • u -
        (((leviCivitaConnection I M).scalarCurvature x / 2 - 3 * (a ^ 2 - b ^ 2)) *
          S.η x u) • S.ξ x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_ricciOperator, h.ricciTensor_const hdim x u v]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]

/-- On a `3`-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`S*(u, v) = (1 / 2) (r - 4 (a² - b²)) (⟪u, v⟫ - η(u) η(v))`. -/
theorem starRicciTensor_const (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u v : TangentSpace I x) :
    S.starRicciTensor x u v =
      (1 / 2 : ℝ) * ((leviCivitaConnection I M).scalarCurvature x - 4 * (a ^ 2 - b ^ 2)) *
        (inner ℝ u v - S.η x u * S.η x v) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
  obtain ⟨e, he2, hφ0, hφ1, hφ2⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hsum : S.starRicciTensor x u v =
      cov.riemannCurvatureTensor x u (S.φ x v) (e 1) (e 0) := by
    rw [S.starRicciTensor_eq_sum x e u v, Fin.sum_univ_three]
    have h0 : inner ℝ (S.φ x (cov.curvatureTensor x u (S.φ x v) (e 0))) (e 0) =
        cov.riemannCurvatureTensor x u (S.φ x v) (e 1) (e 0) := by
      rw [S.inner_φ_left, hφ0, ← cov.riemannCurvatureTensor_apply,
        IsMetricCompatible.riemannCurvatureTensor_antisymm_last cov hmc, neg_neg]
    have h1 : inner ℝ (S.φ x (cov.curvatureTensor x u (S.φ x v) (e 1))) (e 1) =
        cov.riemannCurvatureTensor x u (S.φ x v) (e 1) (e 0) := by
      rw [S.inner_φ_left, hφ1, inner_neg_right, neg_neg, cov.riemannCurvatureTensor_apply]
    have h2 : inner ℝ (S.φ x (cov.curvatureTensor x u (S.φ x v) (e 2))) (e 2) = 0 := by
      rw [S.inner_φ_left, hφ2, inner_zero_right, neg_zero]
    rw [h0, h1, h2]; ring
  have hP : ∀ w z : TangentSpace I x, cov.schoutenTensor x w z =
      cov.ricciTensor x w z - cov.scalarCurvature x / 4 * inner ℝ w z := fun w z ↦ by
    rw [cov.schoutenTensor_apply x w z, hfin]; norm_num
  have hRm := IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
    cov hmc x hfin u (S.φ x v) (e 1) (e 0)
  have hφv0 : inner ℝ (S.φ x v) (e 0) = -inner ℝ v (e 1) := by rw [S.inner_φ_left, hφ0]
  have hφv1 : inner ℝ (S.φ x v) (e 1) = inner ℝ v (e 0) := by
    rw [S.inner_φ_left, hφ1, inner_neg_right, neg_neg]
  have hparseval : inner ℝ u v =
      inner ℝ u (e 0) * inner ℝ v (e 0) + inner ℝ u (e 1) * inner ℝ v (e 1) +
        S.η x u * S.η x v := by
    have h1 := e.sum_inner_mul_inner u v
    rw [Fin.sum_univ_three, he2, S.inner_ξ_right, S.inner_ξ_left,
      real_inner_comm v (e 0), real_inner_comm v (e 1)] at h1
    linarith
  rw [hsum, hRm, LinearMap.BilinForm.kulkarniNomizu_apply]
  simp only [innerₗ_apply_apply, hP, cov, h.ricciTensor_const hdim x,
    hη0, hη1, hφv0, hφv1, S.η_φ, mul_zero, sub_zero]
  rw [hparseval]
  ring

end ConstantType

end AlmostContactMetricStructure.IsTransSasakian

/-! ### Curvature Witnesses on Thurston's `Nil` Geometry -/

section NilWitness

private abbrev NilR3 := ℝ × ℝ × ℝ

private def nilFrameVec (p : Nil) : Fin 3 → TangentSpace 𝓘(ℝ, NilR3) p :=
  ![mulInvariantVectorField (I := 𝓘(ℝ, NilR3)) (G := Nil) (1, 0, 0) p,
    mulInvariantVectorField (I := 𝓘(ℝ, NilR3)) (G := Nil) (0, 1, 0) p,
    mulInvariantVectorField (I := 𝓘(ℝ, NilR3)) (G := Nil) (0, 0, 1) p]

private theorem orthonormal_nilFrameVec (p : Nil) : Orthonormal ℝ (nilFrameVec p) := by
  rw [orthonormal_iff_ite]; intro i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    rw [Nil.inner_def]
    simp only [nilFrameVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nil.tangentSpaceCastModel_mulInvariantVectorField, ite_true, ite_false, Fin.reduceEq]
    ring

private def nilOrthonormalBasis (p : Nil) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, NilR3) p) := by
  have horth := orthonormal_nilFrameVec p
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, NilR3) p) = 3 := by
    change Module.finrank ℝ NilR3 = 3
    simp [NilR3, Module.finrank_prod]
  let bas := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hbas : (bas : Fin 3 → TangentSpace 𝓘(ℝ, NilR3) p) = nilFrameVec p := by ext i; simp [bas]
  exact bas.toOrthonormalBasis (hbas.symm ▸ horth)

private theorem nilOrthonormalBasis_apply (p : Nil) (i : Fin 3) :
    nilOrthonormalBasis p i = nilFrameVec p i := by
  simp [nilOrthonormalBasis]

/-- The scalar curvature of Thurston's `Nil` geometry is identically `-1 / 2`. -/
theorem scalarCurvature_nil (p : Nil) :
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).scalarCurvature p = -1 / 2 := by
  rw [(leviCivitaConnection 𝓘(ℝ, ℝ × ℝ × ℝ) Nil).scalarCurvature_eq_sum p (nilOrthonormalBasis p),
    Fin.sum_univ_three]
  simp only [nilOrthonormalBasis_apply, nilFrameVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nil.ricciTensor_eq, Nil.tangentSpaceCastModel_mulInvariantVectorField]
  ring

/-- The `*-Ricci` tensor of the standard `(1/2)`-Sasakian structure on `Nil` is
`S*(u, v) = (-3 / 4) (⟪u, v⟫ - η(u) η(v))`. -/
theorem starRicciTensor_nilSasakianStructure (p : Nil)
    (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    nilSasakianStructure.starRicciTensor p u v =
      (-3 / 4 : ℝ) * (inner ℝ u v - nilSasakianStructure.η p u * nilSasakianStructure.η p v) := by
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  have hTS : nilSasakianStructure.IsTransSasakian (fun _ ↦ 1 / 2) (fun _ ↦ 0) :=
    isTransSasakian_nilSasakianStructure
  have h := hTS.starRicciTensor_const hdim p u v
  rw [scalarCurvature_nil p] at h
  rw [h]
  ring

end NilWitness

end TauCeti.Manifold
