module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Pathwise Differentiability, Canonical Gradients, and Efficiency Covariance

This module develops pathwise differentiability of statistical functionals along differentiable in
quadratic mean (DQM) submodels, Euclidean gradient operators, Riesz canonical gradients, $L^2(P)$
inner-product and covariance matrices, and Loewner covariance optimality:

- Pathwise differentiability (`HasPathwiseDerivativeAt`, `IsPathwiseDifferentiableAt`,
  `pathwiseDerivative`) of functionals `ψ : Measure 𝒳 → E` into any real normed space `E`,
  with uniqueness on `semiparametricTangentSpace M P`, linearity, continuous linear
  post-composition, and model monotonicity.
- Euclidean gradient operators (`gradientOperator`), gradients (`IsGradientAt`), and Riesz
  canonical gradients (`IsCanonicalGradientAt`, `canonicalGradient`).
- $L^2(P)$ inner-product and covariance matrices (`l2InnerMatrix`, `l2CovMatrix`), orthogonal
  additivity (`l2CovMatrix_add_of_inner_eq_zero`), Loewner covariance optimality, semiparametric
  efficiency covariance (`efficiencyCovariance`), and model monotonicity under `M₁ ⊆ M₂`.

## Main declarations

- `MeasureTheory.HasPathwiseDerivativeAt`, `MeasureTheory.IsPathwiseDifferentiableAt`,
  `MeasureTheory.pathwiseDerivative`: pathwise differentiability and unique pathwise derivative.
- `MeasureTheory.gradientOperator`, `MeasureTheory.IsGradientAt`,
  `MeasureTheory.IsCanonicalGradientAt`, `MeasureTheory.canonicalGradient`: Euclidean gradients
  and the unique Riesz canonical gradient in `semiparametricTangentSpace M P`.
- `MeasureTheory.l2InnerMatrix`, `MeasureTheory.l2CovMatrix`,
  `MeasureTheory.efficiencyCovariance`: $L^2(P)$ covariance matrices and Loewner optimality.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace MeasureTheory

section PathwiseDifferentiability

variable {𝒳 : Type*} [MeasurableSpace 𝒳]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded linear operator `ψ_dot : semiparametricTangentSpace M P →L[ℝ] E` is a pathwise
derivative of `ψ : Measure 𝒳 → E` at $P$ relative to $M$ if $t^{-1}(\psi(P_t) - \psi(P)) \to
\dot{\psi}_P(g)$ as $t \to 0$ ($t \neq 0$) along every DQM submodel $t \mapsto P_t$ in $M$ through
$P$ with score $g$. -/
def HasPathwiseDerivativeAt (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → E) (P : Measure 𝒳)
    [IsProbabilityMeasure P] (ψ_dot : semiparametricTangentSpace M P →L[ℝ] E) : Prop :=
  ∀ (P_path : ℝ → Measure 𝒳) (g : Lp ℝ 2 P) (hg : HasModelDQMScoreAt M P_path P g),
    Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (P_path t) - ψ P)) (𝓝[≠] 0)
      (𝓝 (ψ_dot ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩))

/-- Definitional equality for `HasPathwiseDerivativeAt`. -/
lemma hasPathwiseDerivativeAt_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → E)
    (P : Measure 𝒳) [IsProbabilityMeasure P]
    (ψ_dot : semiparametricTangentSpace M P →L[ℝ] E) :
    HasPathwiseDerivativeAt M ψ P ψ_dot =
      ∀ (P_path : ℝ → Measure 𝒳) (g : Lp ℝ 2 P) (hg : HasModelDQMScoreAt M P_path P g),
        Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (P_path t) - ψ P)) (𝓝[≠] 0)
          (𝓝 (ψ_dot
            ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩)) := rfl

/-- Unfolding equivalence for `HasPathwiseDerivativeAt`. -/
@[simp, grind =]
theorem hasPathwiseDerivativeAt_iff {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ψ_dot : semiparametricTangentSpace M P →L[ℝ] E} :
    HasPathwiseDerivativeAt M ψ P ψ_dot ↔
      ∀ (P_path : ℝ → Measure 𝒳) (g : Lp ℝ 2 P) (hg : HasModelDQMScoreAt M P_path P g),
        Tendsto (fun t : ℝ ↦ t⁻¹ • (ψ (P_path t) - ψ P)) (𝓝[≠] 0)
          (𝓝 (ψ_dot
            ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩)) := Iff.rfl

/-- A functional `ψ : Measure 𝒳 → E` is pathwise differentiable at $P$ relative to $M$ if it
admits a bounded linear pathwise derivative on `semiparametricTangentSpace M P`. -/
def IsPathwiseDifferentiableAt (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → E) (P : Measure 𝒳)
    [IsProbabilityMeasure P] : Prop :=
  ∃ ψ_dot : semiparametricTangentSpace M P →L[ℝ] E, HasPathwiseDerivativeAt M ψ P ψ_dot

/-- Definitional equality for `IsPathwiseDifferentiableAt`. -/
lemma isPathwiseDifferentiableAt_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → E)
    (P : Measure 𝒳) [IsProbabilityMeasure P] :
    IsPathwiseDifferentiableAt M ψ P =
      ∃ ψ_dot : semiparametricTangentSpace M P →L[ℝ] E,
        HasPathwiseDerivativeAt M ψ P ψ_dot := rfl

/-- Unfolding equivalence for `IsPathwiseDifferentiableAt`. -/
@[simp, grind =]
theorem isPathwiseDifferentiableAt_iff {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P] :
    IsPathwiseDifferentiableAt M ψ P ↔
      ∃ ψ_dot : semiparametricTangentSpace M P →L[ℝ] E,
        HasPathwiseDerivativeAt M ψ P ψ_dot := Iff.rfl

/-- Having an explicit pathwise derivative implies pathwise differentiability. -/
theorem HasPathwiseDerivativeAt.isPathwiseDifferentiableAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → E} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ψ_dot : semiparametricTangentSpace M P →L[ℝ] E}
    (h : HasPathwiseDerivativeAt M ψ P ψ_dot) :
    IsPathwiseDifferentiableAt M ψ P := ⟨ψ_dot, h⟩

/-- Uniqueness of the pathwise derivative on `semiparametricTangentSpace M P`: any two bounded
linear operators witnessing `HasPathwiseDerivativeAt M ψ P` agree on `tangentSet M P`, hence on its
linear span and closure `semiparametricTangentSpace M P`. -/
theorem HasPathwiseDerivativeAt.unique {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {A₁ A₂ : semiparametricTangentSpace M P →L[ℝ] E}
    (h₁ : HasPathwiseDerivativeAt M ψ P A₁) (h₂ : HasPathwiseDerivativeAt M ψ P A₂) :
    A₁ = A₂ := by
  let T := semiparametricTangentSpace M P
  let K : Submodule ℝ T := LinearMap.ker (A₁ - A₂ : T →ₗ[ℝ] E)
  let S : Submodule ℝ (Lp ℝ 2 P) := K.map T.subtype
  have hS : IsClosed (S : Set (Lp ℝ 2 P)) := (Topology.IsClosedEmbedding.subtypeVal
    (isClosed_semiparametricTangentSpace M P)).isClosedMap _
    (isClosed_eq (A₁ - A₂).continuous continuous_zero)
  have h_tan : tangentSet M P ⊆ (S : Set (Lp ℝ 2 P)) := fun g hg ↦ by
    obtain ⟨P_path, hpath⟩ := mem_tangentSet_iff.mp hg
    have h_eq := tendsto_nhds_unique (h₁ P_path g hpath) (h₂ P_path g hpath)
    exact ⟨⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg⟩,
      show (A₁ - A₂) ⟨g, _⟩ = 0 by simp [h_eq], rfl⟩
  have hT_le : T ≤ S := by
    change semiparametricTangentSpace M P ≤ S; rw [semiparametricTangentSpace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr h_tan) hS
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨u, huK, huv⟩ := hT_le v.property
  have rfl_uv : u = v := Subtype.ext huv
  exact sub_eq_zero.mp (rfl_uv ▸ huK : A₁ v - A₂ v = 0)

/-- The bounded linear pathwise derivative of `ψ` at $P$ relative to $M$ when `ψ` is pathwise
differentiable, and `0` otherwise. -/
noncomputable def pathwiseDerivative (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → E)
    (P : Measure 𝒳) [IsProbabilityMeasure P] : semiparametricTangentSpace M P →L[ℝ] E := by
  classical exact if h : IsPathwiseDifferentiableAt M ψ P then h.choose else 0

/-- Definitional unfolding of `pathwiseDerivative`. -/
lemma pathwiseDerivative_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → E) (P : Measure 𝒳)
    [IsProbabilityMeasure P] : pathwiseDerivative M ψ P =
      by classical exact if h : IsPathwiseDifferentiableAt M ψ P then h.choose else 0 := rfl

/-- If `ψ` is pathwise differentiable at $P$ relative to $M$, then `pathwiseDerivative M ψ P` is a
pathwise derivative of `ψ` at $P$ relative to $M$. -/
theorem IsPathwiseDifferentiableAt.hasPathwiseDerivativeAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → E} {P : Measure 𝒳} [IsProbabilityMeasure P]
    (h : IsPathwiseDifferentiableAt M ψ P) :
    HasPathwiseDerivativeAt M ψ P (pathwiseDerivative M ψ P) := by
  classical rw [pathwiseDerivative_def, dite_eq_left h]; exact h.choose_spec

/-- Any pathwise derivative of `ψ` at $P$ relative to $M$ equals `pathwiseDerivative M ψ P`. -/
theorem HasPathwiseDerivativeAt.pathwiseDerivative_eq {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → E} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {ψ_dot : semiparametricTangentSpace M P →L[ℝ] E}
    (h : HasPathwiseDerivativeAt M ψ P ψ_dot) : pathwiseDerivative M ψ P = ψ_dot :=
  h.isPathwiseDifferentiableAt.hasPathwiseDerivativeAt.unique h

/-- Constant functionals have pathwise derivative `0` at $P$ relative to any model $M$. -/
theorem hasPathwiseDerivativeAt_const (M : Set (Measure 𝒳)) (c : E) (P : Measure 𝒳)
    [IsProbabilityMeasure P] : HasPathwiseDerivativeAt M (fun _ ↦ c) P 0 := fun _ _ _ ↦ by
  simp only [sub_self, smul_zero, zero_apply]; exact tendsto_const_nhds

/-- Pathwise derivatives commute with pointwise addition of functionals. -/
theorem HasPathwiseDerivativeAt.add {M : Set (Measure 𝒳)} {ψ₁ ψ₂ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    {A₁ A₂ : semiparametricTangentSpace M P →L[ℝ] E}
    (h₁ : HasPathwiseDerivativeAt M ψ₁ P A₁)
    (h₂ : HasPathwiseDerivativeAt M ψ₂ P A₂) :
    HasPathwiseDerivativeAt M (ψ₁ + ψ₂) P (A₁ + A₂) := fun P_path g hg ↦
  ((h₁ P_path g hg).add (h₂ P_path g hg)).congr fun _ ↦ by
    simp only [Pi.add_apply, add_sub_add_comm, smul_add]

/-- Pathwise derivatives commute with real scalar multiplication of functionals. -/
theorem HasPathwiseDerivativeAt.smul {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {A : semiparametricTangentSpace M P →L[ℝ] E}
    (c : ℝ) (h : HasPathwiseDerivativeAt M ψ P A) :
    HasPathwiseDerivativeAt M (c • ψ) P (c • A) := fun P_path g hg ↦ by
  have hsmul : Tendsto (fun t : ℝ ↦ c • (t⁻¹ • (ψ (P_path t) - ψ P))) (𝓝[≠] 0)
      (𝓝 ((c • A)
        ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩)) := by
    simpa only [smul_apply] using (h P_path g hg).const_smul c
  exact hsmul.congr fun t ↦ by simp only [Pi.smul_apply, ← smul_sub, smul_comm c t⁻¹]

/-- Pathwise derivatives commute with post-composition by continuous linear maps
`L : E →L[ℝ] F`. -/
theorem HasPathwiseDerivativeAt.clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {A : semiparametricTangentSpace M P →L[ℝ] E} (L : E →L[ℝ] F)
    (h : HasPathwiseDerivativeAt M ψ P A) :
    HasPathwiseDerivativeAt M (fun Q ↦ L (ψ Q)) P (L.comp A) := fun P_path g hg ↦ by
  have hcomp : Tendsto (fun t : ℝ ↦ L (t⁻¹ • (ψ (P_path t) - ψ P))) (𝓝[≠] 0)
      (𝓝 ((L.comp A)
        ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hg.mem_tangentSet⟩)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
      (L.continuous.tendsto _).comp (h P_path g hg)
  exact hcomp.congr fun _ ↦ by rw [map_smul, map_sub]

/-- Model monotonicity: if $M_1 \subseteq M_2$, restricting `A` along the continuous linear
inclusion `semiparametricTangentSpace M₁ P →L[ℝ] semiparametricTangentSpace M₂ P` gives the
pathwise derivative relative to $M_1$. -/
theorem HasPathwiseDerivativeAt.mono {M₁ M₂ : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {A : semiparametricTangentSpace M₂ P →L[ℝ] E}
    (h : HasPathwiseDerivativeAt M₂ ψ P A) (hsub : M₁ ⊆ M₂) :
    HasPathwiseDerivativeAt M₁ ψ P
      (A.comp ((semiparametricTangentSpace M₁ P).subtypeL.codRestrict
        (semiparametricTangentSpace M₂ P) fun x ↦ semiparametricTangentSpace_mono hsub
            x.property)) :=
  fun P_path g hg ↦ h P_path g (hg.mono hsub)

/-- If $M_1 \subseteq M_2$ and `ψ` is pathwise differentiable at $P$ relative to $M_2$, then
`ψ` is pathwise differentiable at $P$ relative to $M_1$. -/
theorem IsPathwiseDifferentiableAt.mono {M₁ M₂ : Set (Measure 𝒳)} {ψ : Measure 𝒳 → E}
    {P : Measure 𝒳} [IsProbabilityMeasure P] (h : IsPathwiseDifferentiableAt M₂ ψ P)
    (hsub : M₁ ⊆ M₂) : IsPathwiseDifferentiableAt M₁ ψ P :=
  (h.hasPathwiseDerivativeAt.mono hsub).isPathwiseDifferentiableAt

end PathwiseDifferentiability

section GradientOperator

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {I : Type*}

/-- The continuous linear operator `T →L[ℝ] EuclideanSpace ℝ I` sending `g : T` to the tuple
`i ↦ ⟪D i, g⟫_ℝ` of $L^2(P)$ inner products. -/
noncomputable def gradientOperator (P : Measure 𝒳) (T : Submodule ℝ (Lp ℝ 2 P))
    (D : I → Lp ℝ 2 P) : T →L[ℝ] EuclideanSpace ℝ I :=
  ((EuclideanSpace.equiv I ℝ).symm : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I).comp
    (ContinuousLinearMap.pi fun i ↦ (innerSL ℝ (D i)).comp T.subtypeL)

/-- Definitional unfolding of `gradientOperator`. -/
lemma gradientOperator_def (P : Measure 𝒳) (T : Submodule ℝ (Lp ℝ 2 P))
    (D : I → Lp ℝ 2 P) : gradientOperator P T D =
      ((EuclideanSpace.equiv I ℝ).symm : (I → ℝ) →L[ℝ] EuclideanSpace ℝ I).comp
        (ContinuousLinearMap.pi fun i ↦ (innerSL ℝ (D i)).comp T.subtypeL) := rfl

/-- Coordinate evaluation of `gradientOperator`. -/
@[simp, grind =]
theorem gradientOperator_apply_apply (P : Measure 𝒳) (T : Submodule ℝ (Lp ℝ 2 P))
    (D : I → Lp ℝ 2 P) (g : T) (i : I) :
    (gradientOperator P T D g).ofLp i = ⟪D i, (g : Lp ℝ 2 P)⟫_ℝ := rfl

end GradientOperator

section CanonicalGradient

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {I : Type*} [Fintype I]

/-- A tuple `D : I → Lp ℝ 2 P` is a gradient of `ψ` at $P$ relative to $M$ if every coordinate
lies in `zeroMeanL2 P` and `ψ` has pathwise derivative
`gradientOperator P (semiparametricTangentSpace M P) D`. -/
def IsGradientAt (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → EuclideanSpace ℝ I)
    (P : Measure 𝒳) [IsProbabilityMeasure P] (D : I → Lp ℝ 2 P) : Prop :=
  (∀ i, D i ∈ zeroMeanL2 P) ∧
    HasPathwiseDerivativeAt M ψ P (gradientOperator P (semiparametricTangentSpace M P) D)

/-- Definitional equality for `IsGradientAt`. -/
lemma isGradientAt_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → EuclideanSpace ℝ I)
    (P : Measure 𝒳) [IsProbabilityMeasure P] (D : I → Lp ℝ 2 P) :
    IsGradientAt M ψ P D = ((∀ i, D i ∈ zeroMeanL2 P) ∧
      HasPathwiseDerivativeAt M ψ P (gradientOperator P (semiparametricTangentSpace M P) D)) := rfl

/-- Unfolding equivalence for `IsGradientAt`. -/
@[simp, grind =]
theorem isGradientAt_iff {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → EuclideanSpace ℝ I}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {D : I → Lp ℝ 2 P} :
    IsGradientAt M ψ P D ↔ (∀ i, D i ∈ zeroMeanL2 P) ∧
      HasPathwiseDerivativeAt M ψ P (gradientOperator P (semiparametricTangentSpace M P) D) :=
  Iff.rfl

/-- A tuple `D : I → Lp ℝ 2 P` is a canonical gradient (efficient influence function) of `ψ` at
$P$ relative to $M$ if every coordinate lies in `semiparametricTangentSpace M P` and `ψ` has
pathwise derivative `gradientOperator P (semiparametricTangentSpace M P) D`. -/
def IsCanonicalGradientAt (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → EuclideanSpace ℝ I)
    (P : Measure 𝒳) [IsProbabilityMeasure P] (D : I → Lp ℝ 2 P) : Prop :=
  (∀ i, D i ∈ semiparametricTangentSpace M P) ∧
    HasPathwiseDerivativeAt M ψ P (gradientOperator P (semiparametricTangentSpace M P) D)

/-- Definitional equality for `IsCanonicalGradientAt`. -/
lemma isCanonicalGradientAt_def (M : Set (Measure 𝒳))
    (ψ : Measure 𝒳 → EuclideanSpace ℝ I) (P : Measure 𝒳) [IsProbabilityMeasure P]
    (D : I → Lp ℝ 2 P) : IsCanonicalGradientAt M ψ P D =
      ((∀ i, D i ∈ semiparametricTangentSpace M P) ∧
        HasPathwiseDerivativeAt M ψ P (gradientOperator P (semiparametricTangentSpace M P) D)) :=
  rfl

/-- Unfolding equivalence for `IsCanonicalGradientAt`. -/
@[simp, grind =]
theorem isCanonicalGradientAt_iff {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} : IsCanonicalGradientAt M ψ P D ↔
      (∀ i, D i ∈ semiparametricTangentSpace M P) ∧
        HasPathwiseDerivativeAt M ψ P (gradientOperator P (semiparametricTangentSpace M P) D) :=
  Iff.rfl

/-- Every canonical gradient at $P$ relative to $M$ is a gradient at $P$ relative to $M$. -/
theorem IsCanonicalGradientAt.isGradientAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (h : IsCanonicalGradientAt M ψ P D) : IsGradientAt M ψ P D :=
  ⟨fun i ↦ semiparametricTangentSpace_le_zeroMeanL2 M P (h.1 i), h.2⟩

/-- For any gradient `D` and canonical gradient `D_star` of `ψ` at $P$ relative to $M$, every
coordinate difference `D i - D_star i` is orthogonal to `semiparametricTangentSpace M P`. -/
theorem IsGradientAt.sub_mem_orthogonal_of_isCanonicalGradientAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D D_star : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D)
    (hDs : IsCanonicalGradientAt M ψ P D_star) (i : I) :
    D i - D_star i ∈ (semiparametricTangentSpace M P)ᗮ := by
  have hop := hD.2.unique hDs.2
  rw [Submodule.mem_orthogonal]; intro g hg
  have h_eval := congrArg (fun v : EuclideanSpace ℝ I ↦ v.ofLp i)
    (DFunLike.congr_fun hop ⟨g, hg⟩)
  rw [gradientOperator_apply_apply, gradientOperator_apply_apply] at h_eval
  rwa [real_inner_comm, inner_sub_left, sub_eq_zero]

/-- For any gradient `D` and canonical gradient `D_star` of `ψ` at $P$ relative to $M$, each
coordinate `D_star i` equals `(semiparametricTangentSpace M P).starProjection (D i)`. -/
theorem IsCanonicalGradientAt.eq_starProjection_of_isGradientAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D D_star : I → Lp ℝ 2 P} (hDs : IsCanonicalGradientAt M ψ P D_star)
    (hD : IsGradientAt M ψ P D) (i : I) :
    D_star i = (semiparametricTangentSpace M P).starProjection (D i) :=
  (Submodule.eq_starProjection_of_mem_orthogonal' (hDs.1 i)
    (hD.sub_mem_orthogonal_of_isCanonicalGradientAt hDs i)
    (add_sub_cancel (D_star i) (D i)).symm).symm

/-- Riesz representation of the canonical gradient: every Euclidean-valued functional that is
pathwise differentiable at $P$ relative to $M$ admits a unique canonical gradient in
`semiparametricTangentSpace M P`. -/
theorem IsPathwiseDifferentiableAt.existsUnique_isCanonicalGradientAt
    {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳}
    [IsProbabilityMeasure P] (h : IsPathwiseDifferentiableAt M ψ P) :
    ∃! D : I → Lp ℝ 2 P, IsCanonicalGradientAt M ψ P D := by
  obtain ⟨ψ_dot, hψ_dot⟩ := h
  let T := semiparametricTangentSpace M P
  let d : I → T := fun i ↦
    (InnerProductSpace.toDual ℝ T).symm ((EuclideanSpace.proj i).comp ψ_dot)
  let D : I → Lp ℝ 2 P := fun i ↦ (d i : Lp ℝ 2 P)
  have hD_op : gradientOperator P T D = ψ_dot := by
    ext g i; rw [gradientOperator_apply_apply]; exact InnerProductSpace.toDual_symm_apply (E := T)
  have hD_can : IsCanonicalGradientAt M ψ P D := ⟨fun i ↦ (d i).property, hD_op ▸ hψ_dot⟩
  exact ⟨D, hD_can, fun D' hD' ↦ funext fun i ↦
    (hD'.eq_starProjection_of_isGradientAt hD_can.isGradientAt i).trans
      (hD_can.eq_starProjection_of_isGradientAt hD_can.isGradientAt i).symm⟩

/-- The canonical gradient (efficient influence function) of `ψ` at $P$ relative to $M$, defined
via Riesz representation when `ψ` is pathwise differentiable and `0` otherwise. -/
noncomputable def canonicalGradient (M : Set (Measure 𝒳))
    (ψ : Measure 𝒳 → EuclideanSpace ℝ I) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    I → Lp ℝ 2 P := by
  classical exact if h : IsPathwiseDifferentiableAt M ψ P then
    h.existsUnique_isCanonicalGradientAt.choose else 0

/-- Definitional unfolding of `canonicalGradient`. -/
lemma canonicalGradient_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → EuclideanSpace ℝ I)
    (P : Measure 𝒳) [IsProbabilityMeasure P] : canonicalGradient M ψ P =
      by classical exact if h : IsPathwiseDifferentiableAt M ψ P then
        h.existsUnique_isCanonicalGradientAt.choose else 0 := rfl

/-- When `ψ` is pathwise differentiable at $P$ relative to $M$, `canonicalGradient M ψ P`
satisfies `IsCanonicalGradientAt M ψ P`. -/
theorem IsPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient
    {M : Set (Measure 𝒳)} {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳}
    [IsProbabilityMeasure P] (h : IsPathwiseDifferentiableAt M ψ P) :
    IsCanonicalGradientAt M ψ P (canonicalGradient M ψ P) := by
  classical rw [canonicalGradient_def, dite_eq_left h]
  exact h.existsUnique_isCanonicalGradientAt.choose_spec.1

/-- Any tuple satisfying `IsCanonicalGradientAt M ψ P D` equals `canonicalGradient M ψ P`. -/
theorem IsCanonicalGradientAt.eq_canonicalGradient {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (hD : IsCanonicalGradientAt M ψ P D) :
    D = canonicalGradient M ψ P := by
  have hdiff := hD.2.isPathwiseDifferentiableAt
  classical rw [canonicalGradient_def, dite_eq_left hdiff]
  exact hdiff.existsUnique_isCanonicalGradientAt.choose_spec.2 D hD

/-- Relative to `{P}`, the canonical gradient of any functional `ψ` at $P$ vanishes. -/
@[simp]
theorem canonicalGradient_singleton (ψ : Measure 𝒳 → EuclideanSpace ℝ I) (P : Measure 𝒳)
    [IsProbabilityMeasure P] : canonicalGradient {P} ψ P = 0 := by
  classical by_cases h : IsPathwiseDifferentiableAt {P} ψ P
  · ext i : 1; have hm := h.isCanonicalGradientAt_canonicalGradient.1 i
    rwa [semiparametricTangentSpace_singleton, Submodule.mem_bot] at hm
  · rw [canonicalGradient_def, dite_eq_right h]

/-- For any gradient `D` of `ψ` at $P$ relative to $M$, `D i - canonicalGradient M ψ P i` lies in
`(semiparametricTangentSpace M P)ᗮ`. -/
theorem IsGradientAt.sub_canonicalGradient_mem_orthogonal {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D) (i : I) :
    D i - canonicalGradient M ψ P i ∈ (semiparametricTangentSpace M P)ᗮ :=
  hD.sub_mem_orthogonal_of_isCanonicalGradientAt
    hD.2.isPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient i

/-- For any gradient `D` of `ψ` at $P$ relative to $M$, `canonicalGradient M ψ P i` equals the
orthogonal projection of `D i` onto `semiparametricTangentSpace M P`. -/
theorem IsGradientAt.canonicalGradient_eq_starProjection {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D) (i : I) :
    canonicalGradient M ψ P i = (semiparametricTangentSpace M P).starProjection (D i) :=
  hD.2.isPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient
    |>.eq_starProjection_of_isGradientAt hD i

/-- If $M_1 \subseteq M_2$ and `ψ` is pathwise differentiable at $P$ relative to $M_2$, then
`canonicalGradient M₁ ψ P i` is the orthogonal projection of `canonicalGradient M₂ ψ P i` onto
`semiparametricTangentSpace M₁ P`. -/
theorem IsPathwiseDifferentiableAt.canonicalGradient_mono_apply {M₁ M₂ : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    (h : IsPathwiseDifferentiableAt M₂ ψ P) (hsub : M₁ ⊆ M₂) (i : I) :
    canonicalGradient M₁ ψ P i =
      (semiparametricTangentSpace M₁ P).starProjection (canonicalGradient M₂ ψ P i) :=
  let hcan₂ := h.isCanonicalGradientAt_canonicalGradient
  IsGradientAt.canonicalGradient_eq_starProjection
    ⟨hcan₂.isGradientAt.1, hcan₂.2.mono hsub⟩ i

end CanonicalGradient

section L2Matrices

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {I J : Type*}

/-- The $L^2(P)$ inner-product matrix $\Sigma_P(u, v)_{i,j} = \langle u_i, v_j \rangle_{L^2(P)}$. -/
noncomputable def l2InnerMatrix (P : Measure 𝒳) (u : I → Lp ℝ 2 P) (v : J → Lp ℝ 2 P) :
    Matrix I J ℝ := Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ

/-- Definitional unfolding of `l2InnerMatrix`. -/
lemma l2InnerMatrix_def (P : Measure 𝒳) (u : I → Lp ℝ 2 P) (v : J → Lp ℝ 2 P) :
    l2InnerMatrix P u v = Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ := rfl

/-- Entrywise evaluation of `l2InnerMatrix`. -/
@[simp, grind =]
theorem l2InnerMatrix_apply (P : Measure 𝒳) (u : I → Lp ℝ 2 P) (v : J → Lp ℝ 2 P) (i : I)
    (j : J) : l2InnerMatrix P u v i j = ⟪u i, v j⟫_ℝ := rfl

/-- Each entry of `l2InnerMatrix P u v` equals $\int u_i v_j\,\mathrm{d}P$. -/
theorem l2InnerMatrix_apply_eq_integral (P : Measure 𝒳) (u : I → Lp ℝ 2 P)
    (v : J → Lp ℝ 2 P) (i : I) (j : J) :
    l2InnerMatrix P u v i j = ∫ x, u i x * v j x ∂P := by
  rw [l2InnerMatrix_apply, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm])

/-- The $L^2(P)$ covariance matrix $\mathrm{Cov}_P(u) := \Sigma_P(u, u)$ of `u`. -/
noncomputable def l2CovMatrix (P : Measure 𝒳) (u : I → Lp ℝ 2 P) : Matrix I I ℝ :=
  l2InnerMatrix P u u

/-- Definitional unfolding of `l2CovMatrix`. -/
lemma l2CovMatrix_def (P : Measure 𝒳) (u : I → Lp ℝ 2 P) :
    l2CovMatrix P u = l2InnerMatrix P u u := rfl

/-- Entrywise evaluation of `l2CovMatrix`. -/
@[simp, grind =]
theorem l2CovMatrix_apply (P : Measure 𝒳) (u : I → Lp ℝ 2 P) (i j : I) :
    l2CovMatrix P u i j = ⟪u i, u j⟫_ℝ := rfl

/-- The $L^2(P)$ covariance matrix `l2CovMatrix P u` is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_l2CovMatrix (P : Measure 𝒳) (u : I → Lp ℝ 2 P) :
    (l2CovMatrix P u).IsHermitian := by ext i j; simp [l2CovMatrix_apply, real_inner_comm]

/-- For finite `I`, `l2CovMatrix P u` is positive semidefinite in the Loewner order. -/
theorem posSemidef_l2CovMatrix [Finite I] (P : Measure 𝒳) (u : I → Lp ℝ 2 P) :
    (l2CovMatrix P u).PosSemidef := by
  cases nonempty_fintype I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_l2CovMatrix P u) fun a ↦ ?_
  have h_eq : star a ⬝ᵥ (l2CovMatrix P u).mulVec a = ‖∑ i : I, a i • u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, dotProduct,
      Matrix.mulVec, l2CovMatrix_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h_eq]; positivity

/-- `l2CovMatrix P u` vanishes if and only if `u = 0`. -/
@[simp]
theorem l2CovMatrix_eq_zero_iff (P : Measure 𝒳) (u : I → Lp ℝ 2 P) :
    l2CovMatrix P u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext; simp⟩
  have hii : l2CovMatrix P u i i = 0 := by rw [h]; rfl
  rwa [l2CovMatrix_apply, inner_self_eq_zero] at hii

/-- Pythagorean additivity of `l2CovMatrix` for mutually orthogonal $L^2(P)$ tuples: if every
coordinate of `v` is orthogonal to every coordinate of `w`, then
`l2CovMatrix P (v + w) = l2CovMatrix P v + l2CovMatrix P w`. -/
theorem l2CovMatrix_add_of_inner_eq_zero (P : Measure 𝒳) {v w : I → Lp ℝ 2 P}
    (horth : ∀ i j, ⟪v i, w j⟫_ℝ = 0) :
    l2CovMatrix P (v + w) = l2CovMatrix P v + l2CovMatrix P w := by
  ext i j
  simp only [l2CovMatrix_apply, Pi.add_apply, Matrix.add_apply, inner_add_left, inner_add_right]
  have h2 : ⟪w i, v j⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth j i
  linarith [horth i j]

end L2Matrices

section CovarianceOptimality

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {I : Type*} [Fintype I]

/-- Orthogonal covariance decomposition `l2CovMatrix P D - l2CovMatrix P D_star =
l2CovMatrix P (D - D_star)` for any gradient `D` and canonical gradient `D_star`. -/
theorem IsGradientAt.l2CovMatrix_sub_eq_of_isCanonicalGradientAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D D_star : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D)
    (hDs : IsCanonicalGradientAt M ψ P D_star) :
    l2CovMatrix P D - l2CovMatrix P D_star = l2CovMatrix P (D - D_star) := by
  have horth : ∀ i j, ⟪D_star i, (D - D_star) j⟫_ℝ = 0 := fun i j ↦
    Submodule.inner_right_of_mem_orthogonal (hDs.1 i)
      (hD.sub_mem_orthogonal_of_isCanonicalGradientAt hDs j)
  have hcov := l2CovMatrix_add_of_inner_eq_zero P horth
  rw [add_sub_cancel D_star D] at hcov; rw [hcov, add_sub_cancel_left]

/-- Loewner positive-semidefinite optimality `(l2CovMatrix P D - l2CovMatrix P D_star).PosSemidef`.
-/
theorem IsGradientAt.posSemidef_l2CovMatrix_sub_of_isCanonicalGradientAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D D_star : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D)
    (hDs : IsCanonicalGradientAt M ψ P D_star) :
    (l2CovMatrix P D - l2CovMatrix P D_star).PosSemidef :=
  hD.l2CovMatrix_sub_eq_of_isCanonicalGradientAt hDs ▸ posSemidef_l2CovMatrix P (D - D_star)

/-- Equality case: `l2CovMatrix P D = l2CovMatrix P D_star ↔ D = D_star`. -/
theorem IsGradientAt.l2CovMatrix_eq_iff_of_isCanonicalGradientAt {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D D_star : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D)
    (hDs : IsCanonicalGradientAt M ψ P D_star) :
    l2CovMatrix P D = l2CovMatrix P D_star ↔ D = D_star := by
  rw [← sub_eq_zero, hD.l2CovMatrix_sub_eq_of_isCanonicalGradientAt hDs, l2CovMatrix_eq_zero_iff,
    sub_eq_zero]

/-- The semiparametric efficiency covariance matrix
$V_{\mathcal{P}}^*(\psi, P) := \mathrm{Cov}_P(D^*(P))$ of `ψ` at $P$ relative to $M$. -/
noncomputable def efficiencyCovariance (M : Set (Measure 𝒳))
    (ψ : Measure 𝒳 → EuclideanSpace ℝ I) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    Matrix I I ℝ := l2CovMatrix P (canonicalGradient M ψ P)

/-- Definitional unfolding of `efficiencyCovariance`. -/
lemma efficiencyCovariance_def (M : Set (Measure 𝒳)) (ψ : Measure 𝒳 → EuclideanSpace ℝ I)
    (P : Measure 𝒳) [IsProbabilityMeasure P] :
    efficiencyCovariance M ψ P = l2CovMatrix P (canonicalGradient M ψ P) := rfl

/-- The semiparametric efficiency covariance matrix is positive semidefinite. -/
theorem posSemidef_efficiencyCovariance (M : Set (Measure 𝒳))
    (ψ : Measure 𝒳 → EuclideanSpace ℝ I) (P : Measure 𝒳) [IsProbabilityMeasure P] :
    (efficiencyCovariance M ψ P).PosSemidef := posSemidef_l2CovMatrix P (canonicalGradient M ψ P)

/-- Relative to `{P}`, the semiparametric efficiency covariance vanishes. -/
@[simp]
theorem efficiencyCovariance_singleton (ψ : Measure 𝒳 → EuclideanSpace ℝ I)
    (P : Measure 𝒳) [IsProbabilityMeasure P] : efficiencyCovariance {P} ψ P = 0 := by
  rw [efficiencyCovariance_def, canonicalGradient_singleton, (l2CovMatrix_eq_zero_iff P 0).mpr rfl]

/-- For any gradient `D` of `ψ`, `l2CovMatrix P D - efficiencyCovariance M ψ P =
l2CovMatrix P (D - canonicalGradient M ψ P)`. -/
theorem IsGradientAt.l2CovMatrix_sub_efficiencyCovariance_eq {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D) :
    l2CovMatrix P D - efficiencyCovariance M ψ P = l2CovMatrix P (D - canonicalGradient M ψ P) :=
  hD.l2CovMatrix_sub_eq_of_isCanonicalGradientAt
    hD.2.isPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient

/-- For any gradient `D` of `ψ`, `(l2CovMatrix P D - efficiencyCovariance M ψ P).PosSemidef`. -/
theorem IsGradientAt.posSemidef_l2CovMatrix_sub_efficiencyCovariance {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D) :
    (l2CovMatrix P D - efficiencyCovariance M ψ P).PosSemidef :=
  hD.posSemidef_l2CovMatrix_sub_of_isCanonicalGradientAt
    hD.2.isPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient

/-- A gradient `D` attains `efficiencyCovariance M ψ P` iff `D = canonicalGradient M ψ P`. -/
theorem IsGradientAt.l2CovMatrix_eq_efficiencyCovariance_iff {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {D : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D) :
    l2CovMatrix P D = efficiencyCovariance M ψ P ↔ D = canonicalGradient M ψ P :=
  hD.l2CovMatrix_eq_iff_of_isCanonicalGradientAt
    hD.2.isPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient

/-- Monotonicity of efficiency covariance under $M_1 \subseteq M_2$:
`(efficiencyCovariance M₂ ψ P - efficiencyCovariance M₁ ψ P).PosSemidef`. -/
theorem IsPathwiseDifferentiableAt.posSemidef_efficiencyCovariance_sub_of_subset
    {M₁ M₂ : Set (Measure 𝒳)} {ψ : Measure 𝒳 → EuclideanSpace ℝ I}
    {P : Measure 𝒳} [IsProbabilityMeasure P]
    (h : IsPathwiseDifferentiableAt M₂ ψ P) (hsub : M₁ ⊆ M₂) :
    (efficiencyCovariance M₂ ψ P - efficiencyCovariance M₁ ψ P).PosSemidef :=
  let hcan₂ := h.isCanonicalGradientAt_canonicalGradient
  IsGradientAt.posSemidef_l2CovMatrix_sub_efficiencyCovariance
    ⟨hcan₂.isGradientAt.1, hcan₂.2.mono hsub⟩

end CovarianceOptimality

end MeasureTheory
