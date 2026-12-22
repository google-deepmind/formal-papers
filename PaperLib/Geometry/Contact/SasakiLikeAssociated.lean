module

public import PaperLib.Geometry.Contact.BMetricCurvature

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Associated B-Metric Curvature, Vertical Lie Derivatives, and Contact Homotheties

Domain-agnostic differential-geometric identities for the associated (twin) B-metric
`g̃(u, v) = g(u, φ v) + η(u) η(v)`, vertical vector field Lie derivatives, and contact homothetic
transformations on Sasaki-like almost contact B-metric manifolds, built directly on
`TauCeti.Manifold.AlmostContactBMetricStructure`.

## Main declarations

- **Associated metric connection & curvature (`TauCeti.Manifold.AlmostContactBMetricStructure`)**:
  `associatedCov`, `associatedCurvatureTensor`, `associatedRicciTensor`,
  `associatedScalarCurvature`, `starScalarCurvature`,
  `IsSasakiLike.associatedCov_eq`, `IsSasakiLike.associatedCov_ξ`,
  `IsSasakiLike.associatedRicciTensor_eq`, `IsSasakiLike.associatedScalarCurvature_eq`,
  `IsSasakiLike.starScalarCurvature_eq_of_isEinsteinLike`,
  `IsSasakiLike.associatedScalarCurvature_eq_of_isEinsteinLike`.
- **Vertical vector field Lie derivatives on Sasaki-like manifolds**:
  `IsSasakiLike.lieDerivMetric_smul_ξ`, `IsSasakiLike.lieDerivAssociatedMetric_smul_ξ`.
- **Contact homothetic transformations of Sasaki-like B-metrics**:
  `contactHomothetyMetric`, `contactHomothetyStructure`,
  `IsSasakiLike.contactHomothety_cov_eq`, `IsSasakiLike.contactHomothety_isSasakiLike`,
  `IsSasakiLike.contactHomothety_ricciTensor_eq`,
  `IsSasakiLike.contactHomothety_ricciTensor_of_isEinstein`,
  `IsSasakiLike.contactHomothety_scalarCurvature_of_isEinstein`,
  `IsSasakiLike.contactHomothety_associatedScalarCurvature_of_isEinstein`.

## References

* Mancho Manev, *Ricci--Bourguignon Almost Solitons with Special Potential on Sasaki-like Almost
  Contact Complex Riemannian Manifolds*, arXiv:2405.14364 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.AlmostContactBMetricStructure

section Definitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- The Levi-Civita connection `∇̃` of the associated (twin) B-metric `S.associatedMetric`. -/
def associatedCov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.associatedMetric.leviCivitaConnection

theorem associatedCov_def : S.associatedCov = S.associatedMetric.leviCivitaConnection := by rfl

theorem isLeviCivitaConnection_associatedCov :
    S.associatedMetric.IsLeviCivitaConnection S.associatedCov :=
  S.associatedMetric.isLeviCivitaConnection_leviCivitaConnection

theorem isMetricCompatible_associatedCov :
    S.associatedMetric.IsMetricCompatible S.associatedCov :=
  S.isLeviCivitaConnection_associatedCov.isMetricCompatible

instance instContMDiffAssociatedCov : ContMDiffCovariantDerivative S.associatedCov ∞ :=
  S.isLeviCivitaConnection_associatedCov.contMDiffCovariantDerivative le_rfl

section CurvatureDefs
variable [T2Space M]

/-- The curvature tensor `R̃` of the associated B-metric `g̃`. -/
def associatedCurvatureTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  S.associatedCov.curvatureTensor x

theorem associatedCurvatureTensor_def (x : M) :
    S.associatedCurvatureTensor x = S.associatedCov.curvatureTensor x := by rfl

/-- The Ricci tensor `ρ̃` of the associated B-metric `g̃`. -/
def associatedRicciTensor (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.associatedCov.ricciTensor x

theorem associatedRicciTensor_def (x : M) :
    S.associatedRicciTensor x = S.associatedCov.ricciTensor x := by rfl

/-- The scalar curvature `τ̃(x) = tr_{g̃}(ρ̃_x)` of the associated B-metric `g̃`. -/
def associatedScalarCurvature (x : M) : ℝ :=
  S.associatedMetric.scalarCurvature S.associatedCov x

theorem associatedScalarCurvature_def (x : M) :
    S.associatedScalarCurvature x = S.associatedMetric.scalarCurvature S.associatedCov x := by rfl

/-- The `*`-scalar curvature `τ^*(x) = tr_g(Ric(·, φ ·))` of an almost contact B-metric manifold. -/
def starScalarCurvature (x : M) : ℝ :=
  (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
    (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.φ x))

theorem starScalarCurvature_def (x : M) :
    S.starScalarCurvature x =
      (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
        (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.φ x)) := by rfl

end CurvatureDefs
end Definitions

/-! ### 1. Contact Homothetic Metrics -/

section ContactHomothety
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M) (p q : ℝ)

private def contactHomothetyBilinCLM (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  p • S.metric x + q • S.associatedMetric x + (1 - p - q) • S.etaTensor x

private lemma contactHomothetyBilinCLM_apply (x : M) (u v : TangentSpace I x) :
    S.contactHomothetyBilinCLM p q x u v =
      p * S.metric x u v + q * S.associatedMetric x u v +
        (1 - p - q) * (S.η x u * S.η x v) := by
  simp [contactHomothetyBilinCLM]

private lemma contactHomothetyBilinCLM_isSymm (x : M) :
    (S.contactHomothetyBilinCLM p q x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, contactHomothetyBilinCLM_apply,
      S.metric.apply_comm x u v, S.associatedMetric.apply_comm x u v,
      mul_comm (S.η x u) (S.η x v)]⟩

private lemma contactHomothetyBilinCLM_nondegenerate (hpq : p ^ 2 + q ^ 2 ≠ 0) (x : M) :
    (S.contactHomothetyBilinCLM p q x).toBilinForm.Nondegenerate := by
  have hsym := S.contactHomothetyBilinCLM_isSymm p q x
  have hleft : ∀ u, (∀ v, (S.contactHomothetyBilinCLM p q x).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    have hξ : S.η x u = 0 := by
      have h0 := hu (S.ξ x)
      simp only [ContinuousLinearMap.toBilinForm_apply, contactHomothetyBilinCLM_apply,
        S.metric_apply_ξ, S.associatedMetric_apply, S.φ_ξ, map_zero, S.η_ξ, mul_one] at h0
      linarith
    have h1 : p • u + q • S.φ x u = 0 := (S.metric.nondegenerate x).1 _ fun w ↦ by
      have h0 := hu w
      simp only [ContinuousLinearMap.toBilinForm_apply, contactHomothetyBilinCLM_apply, hξ,
        zero_mul, mul_zero, add_zero, S.associatedMetric_apply, ← S.metric_φ_apply] at h0
      simpa [map_add, map_smul, smul_eq_mul] using h0
    have h2 : p • S.φ x u - q • u = 0 := by
      have hφ := congrArg (S.φ x) h1
      simp only [map_add, map_smul, map_zero, S.φ_apply_φ, hξ, zero_smul, add_zero] at hφ
      rw [smul_neg, ← sub_eq_add_neg] at hφ; exact hφ
    have hsq : (p ^ 2 + q ^ 2) • u = 0 :=
      calc (p ^ 2 + q ^ 2) • u = p • (p • u + q • S.φ x u) - q • (p • S.φ x u - q • u) := by
            module
        _ = 0 := by rw [h1, h2, smul_zero, smul_zero, sub_self]
    exact (smul_eq_zero.mp hsq).resolve_left hpq
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ (hsym.eq v u).trans (hv u)⟩

/-- The **contact homothetic B-metric** `g_{p,q} = p g + q g̃ + (1 - p - q) η ⊗ η` for real
constants `(p, q)` with `p² + q² ≠ 0`. -/
def contactHomothetyMetric (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    ⟨S.contactHomothetyBilinCLM p q,
      ((contMDiff_const.smul_section S.metric.contMDiff).add_section
        (contMDiff_const.smul_section S.associatedMetric.contMDiff)).add_section
        (contMDiff_const.smul_section S.contMDiff_etaTensor)⟩
  symm := S.contactHomothetyBilinCLM_isSymm p q
  nondegenerate := S.contactHomothetyBilinCLM_nondegenerate p q hpq

instance instContMDiffContactHomothetyCov (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    ContMDiffCovariantDerivative (S.contactHomothetyMetric p q hpq).leviCivitaConnection ∞ :=
  (S.contactHomothetyMetric p q hpq).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

@[simp, grind =] theorem contactHomothetyMetric_apply (hpq : p ^ 2 + q ^ 2 ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    S.contactHomothetyMetric p q hpq x u v =
      p * S.metric x u v + q * S.associatedMetric x u v +
        (1 - p - q) * (S.η x u * S.η x v) :=
  S.contactHomothetyBilinCLM_apply p q x u v

/-- The **contact homothetic almost contact B-metric structure** `(φ, ξ, η, g_{p,q})` induced by
`p g + q g̃ + (1 - p - q) η ⊗ η` (`p² + q² ≠ 0`). -/
def contactHomothetyStructure (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    AlmostContactBMetricStructure I M where
  toAlmostContact := S.toAlmostContact
  metric := S.contactHomothetyMetric p q hpq
  contMDiff_ξ := S.contMDiff_ξ
  contMDiff_φ := S.contMDiff_φ
  metric_φ_φ x u v := by
    rw [← S.φ_def, ← S.η_def, contactHomothetyMetric_apply, contactHomothetyMetric_apply,
      associatedMetric_apply, associatedMetric_apply, S.metric_φ_φ', S.φ_apply_φ,
      S.η_φ, zero_mul, add_zero, map_add, map_neg, map_smul,
      smul_eq_mul, S.metric_apply_ξ, mul_zero, S.η_φ, mul_zero, add_zero, S.metric_φ_apply]
    ring

@[simp, grind =] theorem contactHomothetyStructure_metric (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    (S.contactHomothetyStructure p q hpq).metric = S.contactHomothetyMetric p q hpq := by rfl

@[simp, grind =] theorem contactHomothetyStructure_φ (hpq : p ^ 2 + q ^ 2 ≠ 0) (x : M) :
    (S.contactHomothetyStructure p q hpq).φ x = S.φ x := by rfl

@[simp, grind =] theorem contactHomothetyStructure_ξ (hpq : p ^ 2 + q ^ 2 ≠ 0) (x : M) :
    (S.contactHomothetyStructure p q hpq).ξ x = S.ξ x := by rfl

@[simp, grind =] theorem contactHomothetyStructure_η (hpq : p ^ 2 + q ^ 2 ≠ 0) (x : M) :
    (S.contactHomothetyStructure p q hpq).η x = S.η x := by rfl

theorem contactHomothetyStructure_associatedMetric_apply (hpq : p ^ 2 + q ^ 2 ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (S.contactHomothetyStructure p q hpq).associatedMetric x u v =
      -q * S.metric x u v + p * S.associatedMetric x u v +
        (1 + q - p) * (S.η x u * S.η x v) := by
  simp only [associatedMetric_apply, contactHomothetyStructure_metric,
    contactHomothetyStructure_φ, contactHomothetyStructure_η, contactHomothetyMetric_apply,
    S.η_φ, mul_zero, add_zero, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
    S.metric_apply_ξ]
  ring

end ContactHomothety

/-! ### 2. Connection, Curvature, and Lie Derivatives on Sasaki-Like Manifolds -/

namespace IsSasakiLike
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def sasakiDiffFormLin (S : AlmostContactBMetricStructure I M) (p q : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (q * S.metric x (S.φ x v) (S.φ x u) - (1 - p) * S.metric x v (S.φ x u)) • S.ξ x)
    (fun _ _ _ ↦ by simp [sub_smul]; module)
    (fun _ _ _ ↦ by simp; module)
    (fun _ _ _ ↦ by simp [sub_smul]; module)
    (fun _ _ _ ↦ by simp; module)

private def sasakiDiffForm (S : AlmostContactBMetricStructure I M) (p q : ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (LinearMap.mk (AddHom.mk
      (fun u ↦ (sasakiDiffFormLin S p q x u).toContinuousLinearMap)
      (fun _ _ ↦ by ext; simp))
    (fun _ _ ↦ by ext; simp)).toContinuousLinearMap

private lemma sasakiDiffForm_apply (S : AlmostContactBMetricStructure I M) (p q : ℝ) (x : M)
    (u v : TangentSpace I x) :
    sasakiDiffForm S p q x u v =
      (q * S.metric x (S.φ x v) (S.φ x u) - (1 - p) * S.metric x v (S.φ x u)) • S.ξ x := rfl

private lemma sasakiDiffForm_comm (S : AlmostContactBMetricStructure I M) (p q : ℝ) (x : M)
    (u v : TangentSpace I x) :
    sasakiDiffForm S p q x u v = sasakiDiffForm S p q x v u := by
  simp only [sasakiDiffForm_apply, S.metric.apply_comm x (S.φ x v), S.metric.apply_comm x v,
    S.metric_φ_apply]

private lemma contMDiff_sasakiDiffForm (S : AlmostContactBMetricStructure I M) (p q : ℝ) :
    ContMDiff I
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) x
        (sasakiDiffForm S p q x)) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (((S.metric x).comp (S.φCLM x)).comp (S.φCLM x))) :=
    (S.metric.contMDiff.clm_bundle_comp S.contMDiff_φ).clm_bundle_comp S.contMDiff_φ
  have h2 : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        ((S.metric x).comp (S.φCLM x))) :=
    S.metric.contMDiff.clm_bundle_comp S.contMDiff_φ
  have hbil := ((contMDiff_const (c := q)).smul_section h1).sub_section
    ((contMDiff_const (c := 1 - p)).smul_section h2)
  intro x
  have hb := hbil x
  have hξ := S.contMDiff_ξ x
  rw [contMDiffAt_section_iff] at hb hξ ⊢
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
  let _ : ∀ i : M, TopologicalSpace (TangentSpace I i →L[ℝ] TangentSpace I i →L[ℝ] ℝ) :=
    fun _ ↦ inferInstance
  let b₀ := Module.finBasis ℝ E
  let Bsec : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x
      ⟨y, (((fun _ : M ↦ q) • fun z ↦ (S.metric.toContMDiffSection z ∘SL S.φCLM z) ∘SL S.φCLM z) -
        (fun _ : M ↦ 1 - p) • fun z ↦ S.metric.toContMDiffSection z ∘SL S.φCLM z) y⟩).2
  let ξsec : M → E := fun y ↦ (trivializationAt E (TangentSpace I) x ⟨y, (S.toAlmostContact y).ξ⟩).2
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞
        (fun y ↦ ((b₀.coord i).toContinuousLinearMap).smulRight
          (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y))) x := fun i ↦
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E (E →L[ℝ] E))
      (b₀.coord i).toContinuousLinearMap).contDiff.comp_contMDiffAt
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).contDiff.comp_contMDiffAt
        (hb.clm_apply contMDiffAt_const)).clm_apply hξ)
  have hp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞
      (fun y ↦ ∑ i : Fin (Module.finrank ℝ E),
        ((b₀.coord i).toContinuousLinearMap).smulRight
          (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y))) x := by
    have hsum_fn : (fun y ↦ ∑ i : Fin (Module.finrank ℝ E),
        ((b₀.coord i).toContinuousLinearMap).smulRight
          (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y))) =
        ∑ i : Fin (Module.finrank ℝ E), fun y ↦
          ((b₀.coord i).toContinuousLinearMap).smulRight
            (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y)) :=
      funext fun y ↦ (Finset.sum_apply y Finset.univ
        (fun i y ↦ ((b₀.coord i).toContinuousLinearMap).smulRight
          (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y)))).symm
    rw [hsum_fn]
    exact Finset.sum_induction (s := Finset.univ)
      (fun i y ↦ ((b₀.coord i).toContinuousLinearMap).smulRight
        (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y)))
      (fun g ↦ ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ g x)
      (fun _ _ h1 h2 ↦ h1.add h2) contMDiffAt_const fun i _ ↦ hterm i
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  ext u v
  have hy1 : y ∈ (trivializationAt (E →L[ℝ] E)
      (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x).baseSet := ⟨hy, hy⟩
  have hy2 : y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun z ↦ TangentSpace I z →L[ℝ] ℝ) x).baseSet := ⟨hy, Set.mem_univ _⟩
  have hsum : ∑ i : Fin (Module.finrank ℝ E),
      b₀.coord i u * (q * S.metric y (S.φ y ((Trivialization.symmL ℝ
        (trivializationAt E (TangentSpace I) x) y) (b₀ i)))
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) -
      (1 - p) * S.metric y ((Trivialization.symmL ℝ
        (trivializationAt E (TangentSpace I) x) y) (b₀ i))
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))) =
      q * S.metric y (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) -
      (1 - p) * S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) := by
    have h1 : ∑ i : Fin (Module.finrank ℝ E),
        b₀.coord i u * S.metric y (S.φ y ((Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I) x) y) (b₀ i)))
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) =
        S.metric y (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) := by
      calc ∑ i : Fin (Module.finrank ℝ E),
          b₀.coord i u * S.metric y (S.φ y ((Trivialization.symmL ℝ
            (trivializationAt E (TangentSpace I) x) y) (b₀ i)))
            (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
        _ = S.metric y (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y)
              (∑ i : Fin (Module.finrank ℝ E), b₀.coord i u • b₀ i)))
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) := by
            simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        _ = S.metric y
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u))
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) := by
            simp only [b₀.coord_apply, b₀.sum_repr]
        _ = S.metric y
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) :=
            S.metric.apply_comm y (S.φ y _) (S.φ y _)
    have h2 : ∑ i : Fin (Module.finrank ℝ E),
        b₀.coord i u * S.metric y ((Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I) x) y) (b₀ i))
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) =
        S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) := by
      calc ∑ i : Fin (Module.finrank ℝ E),
          b₀.coord i u * S.metric y ((Trivialization.symmL ℝ
            (trivializationAt E (TangentSpace I) x) y) (b₀ i))
            (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
        _ = S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y)
              (∑ i : Fin (Module.finrank ℝ E), b₀.coord i u • b₀ i))
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) := by
            simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
              FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        _ = S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) := by
            simp only [b₀.coord_apply, b₀.sum_repr]
        _ = S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)
              (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) := by
            rw [← S.metric_φ_apply, S.metric.apply_comm y (S.φ y _) _, ← S.metric_φ_apply]
    have hq : ∑ i : Fin (Module.finrank ℝ E),
        b₀.coord i u * (q * S.metric y (S.φ y ((Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I) x) y) (b₀ i)))
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))) =
        q * S.metric y
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) := by
      simp only [mul_left_comm (b₀.coord _ u) q _, ← Finset.mul_sum, h1]
    have hp1 : ∑ i : Fin (Module.finrank ℝ E),
        b₀.coord i u * ((1 - p) * S.metric y ((Trivialization.symmL ℝ
          (trivializationAt E (TangentSpace I) x) y) (b₀ i))
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))) =
        (1 - p) * S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)
          (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) := by
      simp only [mul_left_comm (b₀.coord _ u) (1 - p) _, ← Finset.mul_sum, h2]
    simp only [mul_sub, Finset.sum_sub_distrib, hq, hp1]
  have hlhs : ((trivializationAt (E →L[ℝ] E →L[ℝ] E)
      (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z) x
      ⟨y, sasakiDiffForm S p q y⟩).2 u v) =
      (q * S.metric y (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v))
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u)) -
      (1 - p) * S.metric y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) u))) •
      ξsec y := by
    dsimp only [ξsec]
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.coe_linearMapAt_of_mem _ hy1, hom_trivializationAt_apply,
      Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy,
      sasakiDiffForm_apply, S.ξ_def, map_smul]
  have hrhs : ∀ i : Fin (Module.finrank ℝ E),
      (((b₀.coord i).toContinuousLinearMap).smulRight
        (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E) (Bsec y (b₀ i))) (ξsec y)) u v) =
      (b₀.coord i u * (q * S.metric y (S.φ y ((Trivialization.symmL ℝ
        (trivializationAt E (TangentSpace I) x) y) (b₀ i)))
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)) -
      (1 - p) * S.metric y ((Trivialization.symmL ℝ
        (trivializationAt E (TangentSpace I) x) y) (b₀ i))
        (S.φ y ((Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x) y) v)))) •
      ξsec y := fun i ↦ by
    change b₀.coord i u • (Bsec y (b₀ i) v • ξsec y) = _
    dsimp only [Bsec]
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivialization.coe_linearMapAt_of_mem _ hy2, hom_trivializationAt_apply,
      Trivialization.continuousLinearMapAt_apply, smul_smul]
    congr 2
    rw [Trivialization.coe_linearMapAt_of_mem _ (Set.mem_univ y)]
    dsimp only
    simp only [Trivial.fiberBundle_trivializationAt', Pi.sub_apply, Pi.smul_apply', sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, φCLM_apply, φ_apply_φ, map_add, map_neg,
      map_smul, smul_add, smul_neg, add_apply, neg_apply, smul_eq_mul, metric_ξ_apply,
      Trivial.trivialization_apply]
    rw [S.metric_φ_φ']
    simp only [S.metric_φ_apply]
    ring
  rw [hlhs]
  simp only [sum_apply, hrhs, ← Finset.sum_smul, hsum]

private lemma isLeviCivitaConnection_contactHomothety_addOneForm
    {S : AlmostContactBMetricStructure I M}
    (hs : S.IsSasakiLike) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    (S.contactHomothetyMetric p q hpq).IsLeviCivitaConnection
      (S.cov.addOneForm (sasakiDiffForm S p q)) := by
  let gpq := S.contactHomothetyMetric p q hpq
  let cov' := S.cov.addOneForm (sasakiDiffForm S p q)
  have hcomp : gpq.IsMetricCompatible cov' := by
    rw [gpq.isMetricCompatible_iff]; intro x X Y Z _ hY hZ
    let f1 : M → ℝ := fun y ↦ p * S.metric y (Y y) (Z y)
    let f2 : M → ℝ := fun y ↦ q * S.associatedMetric y (Y y) (Z y)
    let f3 : M → ℝ := fun y ↦ (1 - p - q) * S.etaTensor y (Y y) (Z y)
    have hfun : (fun y ↦ gpq y (Y y) (Z y)) = fun y ↦ (f1 y + f2 y) + f3 y :=
      funext fun y ↦ by simp [gpq, f1, f2, f3, contactHomothetyMetric_apply, S.etaTensor_apply]
    have hd1 : MDiffAt (fun y ↦ S.metric y (Y y) (Z y)) x :=
      S.metric.mdifferentiableAt_apply (by simp) hY hZ
    have hd2 : MDiffAt (fun y ↦ S.associatedMetric y (Y y) (Z y)) x :=
      S.associatedMetric.mdifferentiableAt_apply (by simp) hY hZ
    have hd3 : MDiffAt (fun y ↦ S.etaTensor y (Y y) (Z y)) x := by
      have he : (fun y ↦ S.etaTensor y (Y y) (Z y)) = fun y ↦ S.η y (Y y) * S.η y (Z y) :=
        funext fun y ↦ S.etaTensor_apply y (Y y) (Z y)
      rw [he]; exact (S.mdifferentiableAt_η_apply hY).mul (S.mdifferentiableAt_η_apply hZ)
    have hB2 := S.cov.derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ S.associatedMetric.mdifferentiableAt_apply (by simp) hσ hτ) hY hZ (X x)
    have hB3 := S.cov.derivBilinearTensor_apply
      (fun σ τ hσ hτ ↦ by
        have he : (fun y ↦ S.etaTensor y (σ y) (τ y)) = fun y ↦ S.η y (σ y) * S.η y (τ y) :=
          funext fun y ↦ S.etaTensor_apply y (σ y) (τ y)
        rw [he]; exact (S.mdifferentiableAt_η_apply hσ).mul (S.mdifferentiableAt_η_apply hτ))
      hY hZ (X x)
    rw [S.derivBilinearTensor_associatedMetric x (X x) (Y x) (Z x),
      (S.isSasakiLike_iff_tensorF.1 hs) x (X x) (Y x) (Z x), hs.cov_ξ] at hB2
    rw [S.derivBilinearTensor_etaTensor x (X x) (Y x) (Z x), hs.cov_ξ] at hB3
    have hm1 := S.isMetricCompatible.mvfderiv_eq hY hZ (X x)
    have hm2 : mvfderiv I (fun y ↦ S.associatedMetric y (Y y) (Z y)) x (X x) =
        S.associatedMetric x (S.cov Y x (X x)) (Z x) +
          S.associatedMetric x (Y x) (S.cov Z x (X x)) +
          (S.metric x (S.φ x (X x)) (S.φ x (Y x)) * S.η x (Z x) +
            S.metric x (S.φ x (X x)) (S.φ x (Z x)) * S.η x (Y x) +
            S.metric x (-S.φ x (X x)) (Y x) * S.η x (Z x) +
            S.metric x (-S.φ x (X x)) (Z x) * S.η x (Y x)) := by linarith
    have hm3 : mvfderiv I (fun y ↦ S.etaTensor y (Y y) (Z y)) x (X x) =
        S.etaTensor x (S.cov Y x (X x)) (Z x) + S.etaTensor x (Y x) (S.cov Z x (X x)) +
          (S.metric x (-S.φ x (X x)) (Y x) * S.η x (Z x) +
            S.metric x (-S.φ x (X x)) (Z x) * S.η x (Y x)) := by linarith
    have hc1 : MDiffAt f1 x := (mdifferentiableAt_const (c := p)).mul hd1
    have hc2 : MDiffAt f2 x := (mdifferentiableAt_const (c := q)).mul hd2
    have hc12 : MDiffAt (fun y ↦ f1 y + f2 y) x := hc1.add hc2
    have hc3 : MDiffAt f3 x := (mdifferentiableAt_const (c := 1 - p - q)).mul hd3
    rw [hfun, mvfderiv_fun_add hc12 hc3, mvfderiv_fun_add hc1 hc2]
    dsimp only [f1, f2, f3]
    rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := p)) hd1,
      mvfderiv_fun_mul (mdifferentiableAt_const (c := q)) hd2,
      mvfderiv_fun_mul (mdifferentiableAt_const (c := 1 - p - q)) hd3]
    simp only [gpq, add_apply, smul_apply, mvfderiv_const, smul_zero, add_zero, smul_eq_mul]
    rw [hm1, hm2, hm3]
    simp only [cov', CovariantDerivative.addOneForm_apply, add_apply, contactHomothetyMetric_apply,
      sasakiDiffForm_apply, map_add, map_smul, S.etaTensor_apply, associatedMetric_apply,
      S.metric_apply_ξ, S.η_ξ, S.φ_ξ, map_zero, zero_add, S.metric_φ_apply]
    simp only [smul_apply, smul_eq_mul, map_neg, neg_apply, contactHomothetyMetric_apply,
      associatedMetric_apply, S.metric_ξ_apply, S.η_ξ, S.η_φ, S.metric_φ_apply]
    ring
  have htors : cov'.torsion = 0 := by
    rw [cov'.torsion_eq_zero_iff]; intro X Y x hX hY
    have ht := (S.cov.torsion_eq_zero_iff.1 S.isLeviCivitaConnection.torsion) hX hY
    simp only [cov', CovariantDerivative.addOneForm_apply, add_apply,
      sasakiDiffForm_comm S p q x (Y x) (X x)]
    abel_nf at ht ⊢; exact ht
  exact ⟨hcomp, htors⟩

variable {S : AlmostContactBMetricStructure I M}

/-- On a Sasaki-like manifold, the Levi-Civita connection `∇^{p,q}` of a contact homothetic
B-metric satisfies `∇^{p,q}_u Y = ∇_u Y + (q g(φ u, φ Y) - (1 - p) g(u, φ Y)) ξ`. -/
theorem contactHomothety_cov_eq (hs : S.IsSasakiLike) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    (S.contactHomothetyMetric p q hpq).leviCivitaConnection Y x u =
      S.cov Y x u +
        (q * S.metric x (S.φ x u) (S.φ x (Y x)) -
          (1 - p) * S.metric x u (S.φ x (Y x))) • S.ξ x := by
  have hun :=
    ((S.contactHomothetyMetric p q hpq).isLeviCivitaConnection_leviCivitaConnection).uniqueness
      (isLeviCivitaConnection_contactHomothety_addOneForm hs hpq) hY u
  rw [hun, CovariantDerivative.addOneForm_apply, add_apply, sasakiDiffForm_apply]

/-- On a Sasaki-like manifold, every contact homothetic structure `(φ, ξ, η, g_{p,q})` is again
Sasaki-like. -/
theorem contactHomothety_isSasakiLike (hs : S.IsSasakiLike) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0) :
    (S.contactHomothetyStructure p q hpq).IsSasakiLike := by
  rw [(S.contactHomothetyStructure p q hpq).isSasakiLike_iff_alt]; intro x u v
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hv : Y x = v := extend_apply_self ..
  have hφ_fun : (fun y ↦ (S.contactHomothetyStructure p q hpq).φ y (Y y)) =
      fun y ↦ S.φ y (Y y) := rfl
  rw [← hv, (S.contactHomothetyStructure p q hpq).covDerivPhi_apply hY u, hφ_fun,
    AlmostContactBMetricStructure.cov_def, contactHomothetyStructure_metric,
    contactHomothetyStructure_φ, contactHomothetyStructure_ξ, contactHomothetyStructure_η,
    hs.contactHomothety_cov_eq hpq hφY u, hs.contactHomothety_cov_eq hpq hY u, hv,
    map_add, map_smul, sub_add_eq_sub_sub, add_sub_right_comm,
    ← S.covDerivPhi_apply hY u, hv, (S.isSasakiLike_iff_alt.1 hs) x u v,
    S.φ_ξ, smul_zero, sub_zero]
  simp only [contactHomothetyMetric_apply, associatedMetric_apply,
    S.φ_apply_φ, S.η_φ, zero_mul, add_zero, S.metric_φ_apply]
  module

/-- On a Sasaki-like manifold, the Levi-Civita connection `∇̃` of the associated metric `g̃`
satisfies `∇̃_u Y = ∇_u Y + (g(φ u, φ Y) - g(u, φ Y)) ξ`. -/
theorem associatedCov_eq (hs : S.IsSasakiLike) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    S.associatedCov Y x u =
      S.cov Y x u +
        (S.metric x (S.φ x u) (S.φ x (Y x)) - S.metric x u (S.φ x (Y x))) • S.ξ x := by
  have hpq : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hmet : S.contactHomothetyMetric 0 1 hpq = S.associatedMetric := by
    ext y a b; simp [contactHomothetyMetric_apply]
  have heq := hs.contactHomothety_cov_eq hpq hY u
  rw [hmet] at heq
  simpa [associatedCov_def] using heq

/-- On a Sasaki-like manifold, `∇̃_u ξ = -φ u`. -/
theorem associatedCov_ξ (hs : S.IsSasakiLike) (x : M) (u : TangentSpace I x) :
    S.associatedCov S.ξ x u = -S.φ x u := by
  simp [hs.associatedCov_eq (S.mdifferentiableAt_ξ x) u, hs.cov_ξ]

section CurvatureIdentities
variable [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma contMDiff_cov_apply (cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [hcov : ContMDiffCovariantDerivative cov' ∞]
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% fun y ↦ cov' V y (U y)) := by
  have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z)
        y (cov' V y)) Set.univ :=
    hcov.contMDiff.contMDiff (contMDiffOn_univ.mpr hV)
  exact (contMDiffOn_univ.mp h1).clm_bundle_apply hU

/-- On a Sasaki-like manifold, every contact homothetic B-metric `g_{p,q}` has the exact same
Ricci tensor as `g`: `Ric^{p,q} = Ric`. -/
theorem contactHomothety_ricciTensor_eq (hs : S.IsSasakiLike) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (S.contactHomothetyMetric p q hpq).leviCivitaConnection.ricciTensor x u v =
      S.cov.ricciTensor x u v := by
  let gpq := S.contactHomothetyMetric p q hpq
  let A := sasakiDiffForm S p q
  let cov' := S.cov.addOneForm A
  have hlc := isLeviCivitaConnection_contactHomothety_addOneForm hs hpq
  have : ContMDiffCovariantDerivative gpq.leviCivitaConnection ∞ :=
    gpq.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  have : ContMDiffCovariantDerivative cov' ∞ := hlc.contMDiffCovariantDerivative le_rfl
  have huniq : ∀ w : TangentSpace I x,
      gpq.leviCivitaConnection.curvatureTensor x w u v = cov'.curvatureTensor x w u v := by
    intro w
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    have hV_diff : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
    have h1 : (fun y ↦ gpq.leviCivitaConnection V y (U y)) = fun y ↦ cov' V y (U y) :=
      funext fun y ↦ (gpq.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc
        ((hV y).mdifferentiableAt (by simp)) (U y))
    have h2 : (fun y ↦ gpq.leviCivitaConnection V y (W y)) = fun y ↦ cov' V y (W y) :=
      funext fun y ↦ (gpq.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc
        ((hV y).mdifferentiableAt (by simp)) (W y))
    have h3 := gpq.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hV_diff
      (mlieBracket I W U x)
    have h4 := gpq.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc
      ((contMDiff_cov_apply cov' hU hV).mdifferentiableAt (by simp)) (W x)
    have h5 := gpq.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc
      ((contMDiff_cov_apply cov' hW hV).mdifferentiableAt (by simp)) (U x)
    rw [gpq.leviCivitaConnection.curvatureTensor_apply x hW hU hV,
      cov'.curvatureTensor_apply x hW hU hV, curvatureOperator_apply, curvatureOperator_apply,
      h1, h2, h3, h4, h5]
  have hR_eq : gpq.leviCivitaConnection.ricciTensor x u v = cov'.ricciTensor x u v := by
    rw [gpq.leviCivitaConnection.ricciTensor_apply, cov'.ricciTensor_apply]
    congr 1; ext w; exact huniq w
  rw [hR_eq, cov'.ricciTensor_apply, S.cov.ricciTensor_apply]
  let φ_pair (a b : TangentSpace I x) : ℝ :=
    q * S.metric x (S.φ x a) (S.φ x b) - (1 - p) * S.metric x a (S.φ x b)
  have hA_val (y : M) (a b : TangentSpace I y) :
      A y a b = (q * S.metric y (S.φ y b) (S.φ y a) - (1 - p) * S.metric y b (S.φ y a)) • S.ξ y :=
    sasakiDiffForm_apply S p q y a b
  have hA_ξ (a : TangentSpace I x) : A x (S.ξ x) a = 0 := by
    simp [hA_val, S.φ_ξ]
  have hR_add (w : TangentSpace I x) :
      cov'.curvatureTensor x w u v =
        S.cov.curvatureTensor x w u v +
          ((φ_pair (S.φ x w) v * S.η x u) • S.ξ x - (φ_pair (S.φ x u) v * S.η x w) • S.ξ x -
            φ_pair v u • S.φ x w + φ_pair v w • S.φ x u) := by
    obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    have hWm := (hW x).mdifferentiableAt (by simp)
    have hUm := (hU x).mdifferentiableAt (by simp)
    have hVm := (hV x).mdifferentiableAt (by simp)
    have hA_cmd := contMDiff_sasakiDiffForm S p q
    have hAVU := ((hA_cmd.clm_bundle_apply hV).clm_bundle_apply hU x).mdifferentiableAt (by simp)
    have hAVW := ((hA_cmd.clm_bundle_apply hV).clm_bundle_apply hW x).mdifferentiableAt (by simp)
    have hWV := (contMDiff_cov_apply S.cov hW hV x).mdifferentiableAt (by simp)
    have hUV := (contMDiff_cov_apply S.cov hU hV x).mdifferentiableAt (by simp)
    rw [cov'.curvatureTensor_apply x hW hU hV,
      CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero S.cov
        S.isLeviCivitaConnection.torsion A hWm hUm hWV hUV hAVW hAVU,
      ← S.cov.curvatureTensor_apply x hW hU hV]
    have hcovA (Z : Π y : M, TangentSpace I y) (hZ : MDiffAt (T% Z) x) (d : TangentSpace I x) :
        S.cov (fun y ↦ A y (V y) (Z y)) x d - A x (S.cov V x d) (Z x) - A x (V x) (S.cov Z x d) =
          (φ_pair (S.φ x d) (V x) * S.η x (Z x) -
              q * S.η x (V x) * S.metric x (Z x) (S.φ x d) +
              (1 - p) * S.η x (V x) * (S.metric x (Z x) d - S.η x (Z x) * S.η x d)) • S.ξ x -
            φ_pair (V x) (Z x) • S.φ x d := by
      let f1 : M → ℝ := fun y ↦ q * S.metric y (S.φ y (Z y)) (S.φ y (V y))
      let f2 : M → ℝ := fun y ↦ (1 - p) * S.metric y (Z y) (S.φ y (V y))
      let f : M → ℝ := fun y ↦ f1 y - f2 y
      have hm1_diff : MDiffAt (fun y ↦ S.metric y (S.φ y (Z y)) (S.φ y (V y))) x :=
        S.metric.mdifferentiableAt_apply (by simp) (S.mdifferentiableAt_φ_apply hZ)
          (S.mdifferentiableAt_φ_apply hVm)
      have hm2_diff : MDiffAt (fun y ↦ S.metric y (Z y) (S.φ y (V y))) x :=
        S.metric.mdifferentiableAt_apply (by simp) hZ (S.mdifferentiableAt_φ_apply hVm)
      have hf1 : MDiffAt f1 x := (mdifferentiableAt_const (c := q)).mul hm1_diff
      have hf2 : MDiffAt f2 x := (mdifferentiableAt_const (c := 1 - p)).mul hm2_diff
      have hf_diff : MDiffAt f x := hf1.sub hf2
      have hfun : (fun y ↦ A y (V y) (Z y)) = f • S.ξ :=
        funext fun y ↦ hA_val y (V y) (Z y)
      have hcov_fξ : S.cov (fun y ↦ A y (V y) (Z y)) x d =
          mvfderiv I f x d • S.ξ x + f x • S.cov S.ξ x d := by
        rw [hfun, S.cov.isCovariantDerivativeOnUniv.leibniz (S.mdifferentiableAt_ξ x) hf_diff
          (Set.mem_univ x), add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
      have hm1 := S.isMetricCompatible.mvfderiv_eq (S.mdifferentiableAt_φ_apply hZ)
        (S.mdifferentiableAt_φ_apply hVm) d
      have hm2 := S.isMetricCompatible.mvfderiv_eq hZ (S.mdifferentiableAt_φ_apply hVm) d
      have hφZ : S.cov (fun y ↦ S.φ y (Z y)) x d =
          S.covDerivPhi x d (Z x) + S.φ x (S.cov Z x d) :=
        eq_add_of_sub_eq (S.covDerivPhi_apply hZ d).symm
      have hφV : S.cov (fun y ↦ S.φ y (V y)) x d =
          S.covDerivPhi x d (V x) + S.φ x (S.cov V x d) :=
        eq_add_of_sub_eq (S.covDerivPhi_apply hVm d).symm
      have hmvf : mvfderiv I f x d =
          q * mvfderiv I (fun y ↦ S.metric y (S.φ y (Z y)) (S.φ y (V y))) x d -
            (1 - p) * mvfderiv I (fun y ↦ S.metric y (Z y) (S.φ y (V y))) x d := by
        rw [mvfderiv_fun_sub hf1 hf2]
        dsimp only [f1, f2]
        rw [mvfderiv_fun_mul (mdifferentiableAt_const (c := q)) hm1_diff,
          mvfderiv_fun_mul (mdifferentiableAt_const (c := 1 - p)) hm2_diff]
        simp [mvfderiv_const]
      rw [hcov_fξ, hmvf, hm1, hm2, hφZ, hφV, (S.isSasakiLike_iff_alt.1 hs) x d (Z x),
        (S.isSasakiLike_iff_alt.1 hs) x d (V x), hs.cov_ξ, hA_val, hA_val]
      simp only [f, f1, f2, φ_pair, map_add, map_smul, map_zero, add_apply, smul_apply,
        smul_eq_mul, S.metric_ξ_apply, S.metric_apply_ξ, S.φ_ξ, S.η_φ, mul_zero,
        add_zero, zero_add, S.φ_apply_φ, map_neg, neg_apply,
        S.metric.apply_comm x (Z x) (V x), S.metric.apply_comm x (Z x) (S.φ x (V x)),
        S.metric_φ_apply]
      module
    rw [hcovA U hUm (W x), hcovA W hWm (U x), hA_val x (V x) (U x), hA_val x (V x) (W x)]
    simp only [map_smul, smul_apply, hA_ξ, smul_zero, φ_pair,
      S.metric.apply_comm x (U x) (W x), S.metric.apply_comm x (U x) (S.φ x (W x)),
      S.metric_φ_apply]
    module
  let α₁ : Module.Dual ℝ (TangentSpace I x) :=
    { toFun := fun w ↦ φ_pair (S.φ x w) v * S.η x u
      map_add' := fun a b ↦ by simp [φ_pair]; ring
      map_smul' := fun r a ↦ by simp [φ_pair]; ring }
  let α₂ : Module.Dual ℝ (TangentSpace I x) :=
    { toFun := fun w ↦ φ_pair v w
      map_add' := fun a b ↦ by simp [φ_pair, mul_add]; ring
      map_smul' := fun r a ↦ by simp [φ_pair, mul_left_comm]; ring }
  have hlin : (((cov'.curvatureTensor x).flip u).flip v) =
      (((S.cov.curvatureTensor x).flip u).flip v) +
        (α₁.smulRight (S.ξ x) - (φ_pair (S.φ x u) v • S.η x).smulRight (S.ξ x) -
          φ_pair v u • S.φ x + α₂.smulRight (S.φ x u)) := by
    ext w
    simp only [LinearMap.flip_apply, hR_add w, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, α₁, α₂, LinearMap.coe_mk,
      AddHom.coe_mk]
  have htr1 : LinearMap.trace ℝ (TangentSpace I x) (α₁.smulRight (S.ξ x)) = 0 := by
    rw [LinearMap.trace_smulRight]; simp [α₁, φ_pair, S.φ_ξ]
  have htr2 : LinearMap.trace ℝ (TangentSpace I x)
      ((φ_pair (S.φ x u) v • S.η x).smulRight (S.ξ x)) = φ_pair (S.φ x u) v := by
    rw [LinearMap.trace_smulRight]; simp
  have htr3 : LinearMap.trace ℝ (TangentSpace I x) (φ_pair v u • S.φ x) = 0 := by
    rw [map_smul, S.φ_def, (S.toAlmostContact x).trace_φ_eq_zero, smul_zero]
  have htr4 : LinearMap.trace ℝ (TangentSpace I x) (α₂.smulRight (S.φ x u)) =
      φ_pair (S.φ x u) v := by
    rw [LinearMap.trace_smulRight]
    have hφ3 : S.φ x (S.φ x (S.φ x v)) = -S.φ x v := by
      rw [S.φ_apply_φ, S.η_φ, zero_smul, add_zero]
    simp only [α₂, φ_pair, LinearMap.coe_mk, AddHom.coe_mk, S.metric.apply_comm x v,
      S.metric_φ_apply, hφ3, map_neg]
  rw [hlin, map_add, map_add, map_sub, map_sub, htr1, htr2, htr3, htr4]; ring

private lemma ricciTensor_congr_metric {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    [ContMDiffCovariantDerivative g₁.leviCivitaConnection ∞]
    [ContMDiffCovariantDerivative g₂.leviCivitaConnection ∞]
    (hg : g₁ = g₂) (x : M) (u v : TangentSpace I x) :
    g₁.leviCivitaConnection.ricciTensor x u v = g₂.leviCivitaConnection.ricciTensor x u v := by
  subst hg; congr!

private lemma ricciTensor_congr_cov
    {cov₁ cov₂ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]
    (hcov : cov₁ = cov₂) (x : M) (u v : TangentSpace I x) :
    cov₁.ricciTensor x u v = cov₂.ricciTensor x u v := by
  subst hcov; congr!

/-- On a Sasaki-like manifold, the Ricci tensor of the associated B-metric `g̃` equals `Ric`:
`ρ̃ = ρ`. -/
theorem associatedRicciTensor_eq (hs : S.IsSasakiLike) (x : M) (u v : TangentSpace I x) :
    S.associatedRicciTensor x u v = S.cov.ricciTensor x u v := by
  have hpq : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hmet : S.contactHomothetyMetric 0 1 hpq = S.associatedMetric := by
    ext y a b; simp [contactHomothetyMetric_apply]
  have : ContMDiffCovariantDerivative S.associatedMetric.leviCivitaConnection ∞ :=
    S.instContMDiffAssociatedCov
  have h1 : S.associatedRicciTensor x u v =
      S.associatedMetric.leviCivitaConnection.ricciTensor x u v :=
    ricciTensor_congr_cov S.associatedCov_def x u v
  rw [h1, ← ricciTensor_congr_metric hmet x u v]
  exact hs.contactHomothety_ricciTensor_eq hpq x u v

/-- **Scalar curvature identity on Sasaki-like manifolds**: `τ̃ = -τ^* + 2n`. -/
theorem associatedScalarCurvature_eq (hs : S.IsSasakiLike) (x : M) :
    S.associatedScalarCurvature x = -S.starScalarCurvature x + 2 * (S.halfDim : ℝ) := by
  have hric : S.associatedRicciTensor x = S.cov.ricciTensor x :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hs.associatedRicciTensor_eq x u v
  have hsharp : S.η x ((S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
      ((S.cov.ricciTensor x) (S.ξ x))) = 2 * (S.halfDim : ℝ) := by
    rw [← S.metric_ξ_apply x]
    simp only [← ContinuousLinearMap.toBilinForm_apply,
      LinearMap.BilinForm.apply_apply_metricSharp (S.metric.symm x) (S.metric.nondegenerate x),
      hs.ricciTensor_ξ_ξ x]
  have hop : (S.associatedMetric x).toBilinForm.metricOp (S.associatedMetric.nondegenerate x)
      (S.cov.ricciTensor x) =
      (-(S.φ x)).comp ((S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
        (S.cov.ricciTensor x)) +
      (S.η x).smulRight ((S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
        ((S.cov.ricciTensor x) (S.ξ x))) := by
    refine ((LinearMap.BilinForm.eq_metricOp_iff (S.associatedMetric.nondegenerate x)
      (S.cov.ricciTensor x) _).2 fun u v ↦ ?_).symm
    have hcomm : S.cov.ricciTensor x (S.ξ x) (S.φ x v) = 0 := by
      rw [S.isLeviCivitaConnection.ricciTensor_comm, hs.ricciTensor_φ_ξ]
    change S.associatedMetric x
        (-(S.φ x (((S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
          (S.cov.ricciTensor x)) u)) +
          S.η x u • (S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
            ((S.cov.ricciTensor x) (S.ξ x))) v =
      S.cov.ricciTensor x u v
    rw [S.associatedMetric_apply, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      smul_eq_mul, S.metric_φ_apply, ← S.metric_ξ_apply x]
    simp only [← ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.apply_metricOp_apply,
      LinearMap.BilinForm.apply_metricSharp_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
      smul_eq_mul, hs.ricciTensor_ξ_right, hcomm, S.η_φ, mul_zero, add_zero]
    simp only [ContinuousLinearMap.toBilinForm_apply, S.metric_ξ_apply, hsharp]
    ring
  have htr1 : LinearMap.trace ℝ (TangentSpace I x)
      ((-(S.φ x)).comp ((S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
        (S.cov.ricciTensor x))) = -S.starScalarCurvature x := by
    rw [S.starScalarCurvature_def, LinearMap.BilinForm.metricTrace_def]
    have hcomp : (S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
        (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.φ x)) =
        (S.φ x).comp ((S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
          (S.cov.ricciTensor x)) := by
      refine ((LinearMap.BilinForm.eq_metricOp_iff (S.metric.nondegenerate x)
        (LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.φ x)) _).2 fun u v ↦ ?_).symm
      change S.metric x (S.φ x (((S.metric x).toBilinForm.metricOp (S.metric.nondegenerate x)
        (S.cov.ricciTensor x)) u)) v = S.cov.ricciTensor x u (S.φ x v)
      rw [S.metric_φ_apply]
      simp only [← ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.apply_metricOp_apply]
    rw [hcomp, LinearMap.neg_comp, map_neg]
  have htr2 : LinearMap.trace ℝ (TangentSpace I x)
      ((S.η x).smulRight ((S.metric x).toBilinForm.metricSharp (S.metric.nondegenerate x)
        ((S.cov.ricciTensor x) (S.ξ x)))) = 2 * (S.halfDim : ℝ) := by
    rw [LinearMap.trace_smulRight, ← S.metric_ξ_apply x]
    simp only [← ContinuousLinearMap.toBilinForm_apply,
      LinearMap.BilinForm.apply_apply_metricSharp (S.metric.symm x) (S.metric.nondegenerate x),
      hs.ricciTensor_ξ_ξ x]
  rw [S.associatedScalarCurvature_def, S.associatedMetric.scalarCurvature_def,
    ← S.associatedRicciTensor_def, hric, LinearMap.BilinForm.metricTrace_def, hop, map_add,
    htr1, htr2]

/-- On an Einstein-like manifold `Ric = a g + b g̃ + c η ⊗ η`, `τ^* = -2n b`. -/
theorem starScalarCurvature_eq_of_isEinsteinLike {a b c : ℝ} (he : S.IsEinsteinLike a b c)
    (x : M) : S.starScalarCurvature x = -2 * (S.halfDim : ℝ) * b := by
  have : Nonempty M := ⟨x⟩
  have hcomp : LinearMap.BilinForm.compRight (S.cov.ricciTensor x) (S.φ x) =
      a • LinearMap.BilinForm.compRight (S.metric x).toBilinForm (S.φ x) +
        b • (-(S.metric x).toBilinForm + (S.η x).smulRight (S.η x)) := by
    ext u v
    simp only [LinearMap.BilinForm.compRight_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, ContinuousLinearMap.toBilinForm_apply, LinearMap.smulRight_apply,
      smul_eq_mul, (S.isEinsteinLike_iff a b c).1 he x u (S.φ x v), S.associatedMetric_apply,
      S.φ_apply_φ, S.η_φ, mul_zero, add_zero, map_add, map_neg, map_smul, S.metric_apply_ξ]
    ring
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [S.starScalarCurvature_def, hcomp, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
    (S.toAlmostContact x).trace_φ_eq_zero, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_self, S.η_def,
    (S.isBMetric x).metricTrace_etaMulEta, hdim]
  ring

/-- On a Sasaki-like Einstein-like manifold, `τ̃ = 2n (b + 1)`. -/
theorem associatedScalarCurvature_eq_of_isEinsteinLike (hs : S.IsSasakiLike) {a b c : ℝ}
    (he : S.IsEinsteinLike a b c) (x : M) :
    S.associatedScalarCurvature x = 2 * (S.halfDim : ℝ) * (b + 1) := by
  rw [hs.associatedScalarCurvature_eq x, IsSasakiLike.starScalarCurvature_eq_of_isEinsteinLike he x]
  ring

/-- Contact homothetic transformation of an Einstein Sasaki-like manifold (`Ric = 2n g`):
`Ric_{p,q} = (2n / (p² + q²)) (p g_{p,q} - q g̃_{p,q} + (p² + q² - p + q) η ⊗ η)`. -/
theorem contactHomothety_ricciTensor_of_isEinstein (hs : S.IsSasakiLike)
    (hE : S.IsEinstein (2 * (S.halfDim : ℝ))) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0)
    (x : M) (u v : TangentSpace I x) :
    (S.contactHomothetyStructure p q hpq).cov.ricciTensor x u v =
      (2 * (S.halfDim : ℝ) / (p ^ 2 + q ^ 2)) *
        (p * (S.contactHomothetyStructure p q hpq).metric x u v -
          q * (S.contactHomothetyStructure p q hpq).associatedMetric x u v +
          (p ^ 2 + q ^ 2 - p + q) *
            ((S.contactHomothetyStructure p q hpq).η x u *
              (S.contactHomothetyStructure p q hpq).η x v)) := by
  have : ContMDiffCovariantDerivative
      (S.contactHomothetyStructure p q hpq).metric.leviCivitaConnection ∞ :=
    S.instContMDiffContactHomothetyCov p q hpq
  have h1 : (S.contactHomothetyStructure p q hpq).cov.ricciTensor x u v =
      (S.contactHomothetyMetric p q hpq).leviCivitaConnection.ricciTensor x u v :=
    ricciTensor_congr_cov (AlmostContactBMetricStructure.cov_def _) x u v
  have hric : (S.contactHomothetyStructure p q hpq).cov.ricciTensor x u v =
      2 * (S.halfDim : ℝ) * S.metric x u v := by
    rw [h1, hs.contactHomothety_ricciTensor_eq hpq x u v, (S.isEinstein_iff _).1 hE x u v]
  rw [hric, contactHomothetyStructure_metric, contactHomothetyMetric_apply,
    S.contactHomothetyStructure_associatedMetric_apply p q hpq, contactHomothetyStructure_η]
  field_simp [hpq]; ring

/-- Scalar curvature of `g_{p,q}` when `g` is Einstein Sasaki-like:
`τ_{p,q} = 2n (1 + 2n p / (p² + q²))`. -/
theorem contactHomothety_scalarCurvature_of_isEinstein (hs : S.IsSasakiLike)
    (hE : S.IsEinstein (2 * (S.halfDim : ℝ))) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (x : M) :
    (S.contactHomothetyStructure p q hpq).scalarCurvature x =
      2 * (S.halfDim : ℝ) * (1 + 2 * (S.halfDim : ℝ) * p / (p ^ 2 + q ^ 2)) := by
  let Spq := S.contactHomothetyStructure p q hpq
  have hel : Spq.IsEinsteinLike
      (2 * (S.halfDim : ℝ) * p / (p ^ 2 + q ^ 2))
      (-2 * (S.halfDim : ℝ) * q / (p ^ 2 + q ^ 2))
      (2 * (S.halfDim : ℝ) * (p ^ 2 + q ^ 2 - p + q) / (p ^ 2 + q ^ 2)) :=
    (Spq.isEinsteinLike_iff _ _ _).2 fun y u v ↦ by
      rw [hs.contactHomothety_ricciTensor_of_isEinstein hE hpq y u v]; ring
  have hdim : Spq.halfDim = S.halfDim := by
    rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def]
  rw [hel.scalarCurvature_eq x, hdim]; field_simp [hpq]; ring

/-- Associated scalar curvature of `g_{p,q}` when `g` is Einstein Sasaki-like:
`τ̃_{p,q} = 2n (1 - 2n q / (p² + q²))`. -/
theorem contactHomothety_associatedScalarCurvature_of_isEinstein (hs : S.IsSasakiLike)
    (hE : S.IsEinstein (2 * (S.halfDim : ℝ))) {p q : ℝ} (hpq : p ^ 2 + q ^ 2 ≠ 0) (x : M) :
    (S.contactHomothetyStructure p q hpq).associatedScalarCurvature x =
      2 * (S.halfDim : ℝ) * (1 - 2 * (S.halfDim : ℝ) * q / (p ^ 2 + q ^ 2)) := by
  let Spq := S.contactHomothetyStructure p q hpq
  have hel : Spq.IsEinsteinLike
      (2 * (S.halfDim : ℝ) * p / (p ^ 2 + q ^ 2))
      (-2 * (S.halfDim : ℝ) * q / (p ^ 2 + q ^ 2))
      (2 * (S.halfDim : ℝ) * (p ^ 2 + q ^ 2 - p + q) / (p ^ 2 + q ^ 2)) :=
    (Spq.isEinsteinLike_iff _ _ _).2 fun y u v ↦ by
      rw [hs.contactHomothety_ricciTensor_of_isEinstein hE hpq y u v]; ring
  have hdim : Spq.halfDim = S.halfDim := by
    rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def]
  rw [(hs.contactHomothety_isSasakiLike hpq).associatedScalarCurvature_eq_of_isEinsteinLike hel x,
    hdim]
  field_simp [hpq]; ring

end CurvatureIdentities

/-! ### 3. Vertical Potential Lie Derivatives on Sasaki-Like Manifolds -/

/-- Lie derivative of `g` along a vertical vector field `ϑ = k • ξ` on a Sasaki-like manifold:
`(𝓛_{k ξ} g)(u, v) = dk(u) η(v) + dk(v) η(u) - 2 k (g̃(u, v) - η(u) η(v))`. -/
theorem lieDerivMetric_smul_ξ (hs : S.IsSasakiLike) {k : M → ℝ} {x : M}
    (hk : MDiffAt k x) (u v : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov (fun y ↦ k y • S.ξ y) x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u -
        2 * k x * (S.associatedMetric x u v - S.η x u * S.η x v) := by
  have hcov_w (w : TangentSpace I x) :
      S.cov (fun y ↦ k y • S.ξ y) x w = mvfderiv I k x w • S.ξ x - k x • S.φ x w := by
    have hleib := S.cov.isCovariantDerivativeOnUniv.leibniz (S.mdifferentiableAt_ξ x) hk
      (Set.mem_univ x)
    have hfun : (fun y ↦ k y • S.ξ y) = k • S.ξ := rfl
    rw [hfun, hleib, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hs.cov_ξ,
      smul_neg, sub_eq_add_neg, add_comm]
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcov_w u, hcov_w v]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply,
    S.metric_apply_ξ, S.associatedMetric_apply, S.metric_φ_apply]
  ring

/-- Lie derivative of the associated B-metric `g̃` along a vertical vector field `ϑ = k • ξ` on a
Sasaki-like manifold:
`(𝓛_{k ξ} g̃)(u, v) = dk(u) η(v) + dk(v) η(u) + 2 k (g(u, v) - η(u) η(v))`. -/
theorem lieDerivAssociatedMetric_smul_ξ (hs : S.IsSasakiLike) {k : M → ℝ} {x : M}
    (hk : MDiffAt k x) (u v : TangentSpace I x) :
    S.associatedMetric.lieDerivMetric S.associatedCov (fun y ↦ k y • S.ξ y) x u v =
      mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u +
        2 * k x * (S.metric x u v - S.η x u * S.η x v) := by
  have hcov_w (w : TangentSpace I x) :
      S.associatedCov (fun y ↦ k y • S.ξ y) x w = mvfderiv I k x w • S.ξ x - k x • S.φ x w := by
    have hleib := S.associatedCov.isCovariantDerivativeOnUniv.leibniz (S.mdifferentiableAt_ξ x) hk
      (Set.mem_univ x)
    have hfun : (fun y ↦ k y • S.ξ y) = k • S.ξ := rfl
    rw [hfun, hleib, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hs.associatedCov_ξ, smul_neg, sub_eq_add_neg, add_comm]
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hcov_w u, hcov_w v]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, associatedMetric_apply,
    S.φ_ξ, S.η_φ, S.η_ξ, map_zero, mul_zero, add_zero, S.metric_φ_φ', S.φ_apply_φ,
    map_add, map_neg, S.metric_ξ_apply, S.metric_apply_ξ]
  ring

end IsSasakiLike
end TauCeti.Manifold.AlmostContactBMetricStructure
end
