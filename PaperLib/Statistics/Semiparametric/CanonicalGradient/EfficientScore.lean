module

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic

/-!
# Efficient Scores, Partitioned Canonical Gradients, and Mean Functionals

This module develops efficient scores and efficient information matrices relative to closed
nuisance subspaces, partitioned semiparametric canonical gradient formulas, bounded measurable
linear mean functionals, and nontrivial separation witnesses on `Bool`:

- Efficient scores (`efficientScore`), efficient information matrices (`efficientInfoMatrix`),
  exact Fisher information loss (`l2CovMatrix_sub_efficientInfoMatrix_eq`), and target
  biorthogonality with nuisance orthogonality.
- Partitioned canonical gradients (`partitionedCanonicalGradient`), membership in partitioned
  tangent spaces, uniqueness of the partitioned gradient operator, and inverse-information
  covariance (`l2CovMatrix_partitionedCanonicalGradient`).
- Bounded measurable linear mean functionals (`meanFunctional1`) on `probMeasureModel 𝒳` versus
  `{P}`, plus nontrivial separation witnesses on `Bool` under the symmetric Bernoulli law.

## Main declarations

- `MeasureTheory.efficientScore`, `MeasureTheory.efficientInfoMatrix`,
  `MeasureTheory.partitionedCanonicalGradient`: efficient score, efficient information matrix, and
  inverse-information canonical gradient in partitioned models.
- `MeasureTheory.meanFunctional1`, `MeasureTheory.isCanonicalGradientAt_meanFunctional1`,
  `MeasureTheory.canonicalGradient_meanFunctional1_probMeasureModel`: canonical gradient of
  bounded measurable linear mean functionals.
- `MeasureTheory.exists_bounded_observable_separation_bool`,
  `MeasureTheory.exists_noncanonical_gradient_strict_cov_bool`,
  `MeasureTheory.exists_not_isPathwiseDifferentiableAt_bool`,
  `MeasureTheory.exists_not_hasPathwiseDerivativeAt_bool`,
  `MeasureTheory.exists_not_isGradientAt_bool`: separation witnesses on `Bool`.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology InnerProductSpace

namespace MeasureTheory

section EfficientScore

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {I : Type*}

/-- The efficient score tuple $\tilde{\ell}_i := \dot{\ell}_i - \Pi(\dot{\ell}_i \mid
T_{\mathrm{nuis}})$ relative to a closed nuisance subspace `T_nuis`. -/
noncomputable def efficientScore {P : Measure 𝒳} (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) : I → Lp ℝ 2 P :=
  fun i ↦ l_dot i - T_nuis.starProjection (l_dot i)

/-- Definitional unfolding of `efficientScore`. -/
lemma efficientScore_def {P : Measure 𝒳} (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) :
    efficientScore T_nuis l_dot = fun i ↦ l_dot i - T_nuis.starProjection (l_dot i) := rfl

/-- Coordinate evaluation of `efficientScore`. -/
@[simp, grind =]
theorem efficientScore_apply {P : Measure 𝒳} (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) (i : I) :
    efficientScore T_nuis l_dot i = l_dot i - T_nuis.starProjection (l_dot i) := rfl

/-- The semiparametric efficient information matrix $\tilde{I} := \mathrm{Cov}_P(\tilde{\ell})$. -/
noncomputable def efficientInfoMatrix (P : Measure 𝒳) (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) : Matrix I I ℝ :=
  l2CovMatrix P (efficientScore T_nuis l_dot)

/-- Definitional unfolding of `efficientInfoMatrix`. -/
lemma efficientInfoMatrix_def (P : Measure 𝒳) (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) :
    efficientInfoMatrix P T_nuis l_dot = l2CovMatrix P (efficientScore T_nuis l_dot) := rfl

/-- Entrywise evaluation of `efficientInfoMatrix`. -/
@[simp, grind =]
theorem efficientInfoMatrix_apply (P : Measure 𝒳) (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) (i j : I) :
    efficientInfoMatrix P T_nuis l_dot i j =
      ⟪efficientScore T_nuis l_dot i, efficientScore T_nuis l_dot j⟫_ℝ := rfl

/-- Each coordinate of `efficientScore T_nuis l_dot` lies in `T_nuisᗮ`. -/
theorem efficientScore_mem_orthogonal {P : Measure 𝒳} (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) (i : I) :
    efficientScore T_nuis l_dot i ∈ T_nuisᗮ :=
  Submodule.sub_starProjection_mem_orthogonal (l_dot i)

/-- When `T_nuis ≤ zeroMeanL2 P` and `∀ i, l_dot i ∈ zeroMeanL2 P`, each efficient score
coordinate lies in `zeroMeanL2 P`. -/
theorem efficientScore_mem_zeroMeanL2 {P : Measure 𝒳} [IsFiniteMeasure P]
    {T_nuis : Submodule ℝ (Lp ℝ 2 P)} [T_nuis.HasOrthogonalProjection]
    (hT : T_nuis ≤ zeroMeanL2 P) {l_dot : I → Lp ℝ 2 P} (hl : ∀ i, l_dot i ∈ zeroMeanL2 P)
    (i : I) : efficientScore T_nuis l_dot i ∈ zeroMeanL2 P :=
  (zeroMeanL2 P).sub_mem (hl i) (hT (Submodule.starProjection_apply_mem T_nuis (l_dot i)))

/-- Cross inner-product identity $\Sigma_P(\tilde{\ell}, \dot{\ell}) = \tilde{I}$. -/
theorem l2InnerMatrix_efficientScore_right (P : Measure 𝒳) (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) :
    l2InnerMatrix P (efficientScore T_nuis l_dot) l_dot = efficientInfoMatrix P T_nuis l_dot := by
  ext i j; rw [l2InnerMatrix_apply, efficientInfoMatrix_apply]
  nth_rw 1 [show l_dot j = efficientScore T_nuis l_dot j + T_nuis.starProjection (l_dot j) by
    rw [efficientScore_apply, sub_add_cancel]]
  rw [inner_add_right]
  linarith [Submodule.inner_left_of_mem_orthogonal
    (Submodule.starProjection_apply_mem T_nuis (l_dot j))
    (efficientScore_mem_orthogonal T_nuis l_dot i)]

/-- Fisher information loss identity $\mathrm{Cov}_P(\dot{\ell}) - \tilde{I} =
\mathrm{Cov}_P((\Pi(\dot{\ell}_i \mid T_{\mathrm{nuis}}))_{i \in I})$. -/
theorem l2CovMatrix_sub_efficientInfoMatrix_eq (P : Measure 𝒳)
    (T_nuis : Submodule ℝ (Lp ℝ 2 P)) [T_nuis.HasOrthogonalProjection]
    (l_dot : I → Lp ℝ 2 P) :
    l2CovMatrix P l_dot - efficientInfoMatrix P T_nuis l_dot =
      l2CovMatrix P (fun i ↦ T_nuis.starProjection (l_dot i)) := by
  have horth :
      ∀ i j, ⟪efficientScore T_nuis l_dot i, T_nuis.starProjection (l_dot j)⟫_ℝ = 0 :=
    fun i j ↦ Submodule.inner_left_of_mem_orthogonal
      (Submodule.starProjection_apply_mem T_nuis (l_dot j))
      (efficientScore_mem_orthogonal T_nuis l_dot i)
  have hcov := l2CovMatrix_add_of_inner_eq_zero P horth
  rw [show efficientScore T_nuis l_dot + (fun i ↦ T_nuis.starProjection (l_dot i)) = l_dot from
    funext fun i ↦ sub_add_cancel (l_dot i) _, ← efficientInfoMatrix_def] at hcov
  rw [hcov, add_sub_cancel_left]

/-- For finite `I`, `(l2CovMatrix P l_dot - efficientInfoMatrix P T_nuis l_dot).PosSemidef`. -/
theorem posSemidef_l2CovMatrix_sub_efficientInfoMatrix [Finite I] (P : Measure 𝒳)
    (T_nuis : Submodule ℝ (Lp ℝ 2 P)) [T_nuis.HasOrthogonalProjection]
    (l_dot : I → Lp ℝ 2 P) :
    (l2CovMatrix P l_dot - efficientInfoMatrix P T_nuis l_dot).PosSemidef :=
  l2CovMatrix_sub_efficientInfoMatrix_eq P T_nuis l_dot ▸
    posSemidef_l2CovMatrix P (fun i ↦ T_nuis.starProjection (l_dot i))

/-- Direct gradient-operator form of target score biorthogonality and nuisance orthogonality. -/
theorem l2InnerMatrix_eq_one_and_mem_orthogonal_of_gradientOperator [DecidableEq I]
    {P : Measure 𝒳} {T T_nuis : Submodule ℝ (Lp ℝ 2 P)} {D l_dot : I → Lp ℝ 2 P}
    (hl : ∀ r, l_dot r ∈ T) (hT : T_nuis ≤ T)
    (htarget : ∀ r, gradientOperator P T D ⟨l_dot r, hl r⟩ = EuclideanSpace.single r 1)
    (hvanish : ∀ (h : Lp ℝ 2 P) (hh : h ∈ T_nuis),
      gradientOperator P T D ⟨h, hT hh⟩ = 0) :
    l2InnerMatrix P D l_dot = 1 ∧ ∀ i, D i ∈ T_nuisᗮ := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext i r; have h_eval := congrArg (fun v : EuclideanSpace ℝ I ↦ v.ofLp i) (htarget r)
    rw [gradientOperator_apply_apply, PiLp.single_apply] at h_eval
    rwa [l2InnerMatrix_apply, Matrix.one_apply]
  · rw [Submodule.mem_orthogonal]; intro h hh
    have h_eval := congrArg (fun v : EuclideanSpace ℝ I ↦ v.ofLp i) (hvanish h hh)
    rw [gradientOperator_apply_apply] at h_eval; rwa [real_inner_comm]

end EfficientScore

section PartitionedGradient

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {I : Type*} [Fintype I] [DecidableEq I]

/-- Target score biorthogonality and nuisance orthogonality for any gradient `D` of `ψ` whose
pathwise derivative maps `l_dot r ↦ EuclideanSpace.single r 1` and vanishes on `T_nuis`. -/
theorem IsGradientAt.l2InnerMatrix_eq_one_and_mem_orthogonal {M : Set (Measure 𝒳)}
    {ψ : Measure 𝒳 → EuclideanSpace ℝ I} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {T_nuis : Submodule ℝ (Lp ℝ 2 P)} {D l_dot : I → Lp ℝ 2 P} (hD : IsGradientAt M ψ P D)
    (hl : ∀ r, l_dot r ∈ semiparametricTangentSpace M P)
    (hT : T_nuis ≤ semiparametricTangentSpace M P)
    (htarget : ∀ r, pathwiseDerivative M ψ P ⟨l_dot r, hl r⟩ = EuclideanSpace.single r 1)
    (hvanish : ∀ (h : Lp ℝ 2 P) (hh : h ∈ T_nuis),
      pathwiseDerivative M ψ P ⟨h, hT hh⟩ = 0) :
    l2InnerMatrix P D l_dot = 1 ∧ ∀ i, D i ∈ T_nuisᗮ :=
  let hp := hD.2.pathwiseDerivative_eq
  l2InnerMatrix_eq_one_and_mem_orthogonal_of_gradientOperator hl hT
    (fun r ↦ hp ▸ htarget r) (fun h hh ↦ hp ▸ hvanish h hh)

/-- The partitioned canonical gradient tuple
$D_{\mathrm{eff}, i}^* := \sum_{j \in I} (\tilde{I}^{-1})_{i,j} \tilde{\ell}_j$. -/
noncomputable def partitionedCanonicalGradient (P : Measure 𝒳)
    (T_nuis : Submodule ℝ (Lp ℝ 2 P)) [T_nuis.HasOrthogonalProjection]
    (l_dot : I → Lp ℝ 2 P) : I → Lp ℝ 2 P :=
  fun i ↦
    ∑ j : I, (efficientInfoMatrix P T_nuis l_dot)⁻¹ i j • efficientScore T_nuis l_dot j

/-- Definitional unfolding of `partitionedCanonicalGradient`. -/
lemma partitionedCanonicalGradient_def (P : Measure 𝒳) (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) :
    partitionedCanonicalGradient P T_nuis l_dot =
      fun i ↦ ∑ j : I,
        (efficientInfoMatrix P T_nuis l_dot)⁻¹ i j • efficientScore T_nuis l_dot j := rfl

/-- Coordinate evaluation of `partitionedCanonicalGradient`. -/
@[simp, grind =]
theorem partitionedCanonicalGradient_apply (P : Measure 𝒳) (T_nuis : Submodule ℝ (Lp ℝ 2 P))
    [T_nuis.HasOrthogonalProjection] (l_dot : I → Lp ℝ 2 P) (i : I) :
    partitionedCanonicalGradient P T_nuis l_dot i =
      ∑ j : I,
        (efficientInfoMatrix P T_nuis l_dot)⁻¹ i j • efficientScore T_nuis l_dot j := rfl

/-- When `semiparametricTangentSpace M P = span(range l_dot) ⊔ T_nuis`, every coordinate of
`partitionedCanonicalGradient P T_nuis l_dot` belongs to `semiparametricTangentSpace M P`. -/
theorem partitionedCanonicalGradient_mem_semiparametricTangentSpace {M : Set (Measure 𝒳)}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {T_nuis : Submodule ℝ (Lp ℝ 2 P)}
    [T_nuis.HasOrthogonalProjection] {l_dot : I → Lp ℝ 2 P}
    (hpart : semiparametricTangentSpace M P = Submodule.span ℝ (Set.range l_dot) ⊔ T_nuis)
    (i : I) : partitionedCanonicalGradient P T_nuis l_dot i ∈ semiparametricTangentSpace M P := by
  rw [hpart, partitionedCanonicalGradient_apply]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [efficientScore_apply]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
    (Submodule.mem_sup_right (Submodule.starProjection_apply_mem T_nuis (l_dot j)))

/-- When `efficientInfoMatrix P T_nuis l_dot` is strictly positive definite, `gradientOperator` on
`partitionedCanonicalGradient P T_nuis l_dot` maps `l_dot r ↦ EuclideanSpace.single r 1`. -/
theorem gradientOperator_partitionedCanonicalGradient_target {P : Measure 𝒳}
    {T T_nuis : Submodule ℝ (Lp ℝ 2 P)} [T_nuis.HasOrthogonalProjection]
    {l_dot : I → Lp ℝ 2 P} (hpos : (efficientInfoMatrix P T_nuis l_dot).PosDef) (r : I)
    (hr : l_dot r ∈ T) :
    gradientOperator P T (partitionedCanonicalGradient P T_nuis l_dot) ⟨l_dot r, hr⟩ =
      EuclideanSpace.single r 1 := by
  have hinv_mul :
      (efficientInfoMatrix P T_nuis l_dot)⁻¹ * efficientInfoMatrix P T_nuis l_dot = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  ext i
  rw [gradientOperator_apply_apply, partitionedCanonicalGradient_apply, sum_inner,
    PiLp.single_apply]
  have h_sum : ∑ j : I,
      ⟪(efficientInfoMatrix P T_nuis l_dot)⁻¹ i j •
        efficientScore T_nuis l_dot j, l_dot r⟫_ℝ =
      ((efficientInfoMatrix P T_nuis l_dot)⁻¹ * efficientInfoMatrix P T_nuis l_dot) i r := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, ← l2InnerMatrix_apply, l2InnerMatrix_efficientScore_right]
  rw [h_sum, hinv_mul, Matrix.one_apply]

/-- `gradientOperator` on `partitionedCanonicalGradient P T_nuis l_dot` vanishes on `T_nuis`. -/
theorem gradientOperator_partitionedCanonicalGradient_nuisance {P : Measure 𝒳}
    {T T_nuis : Submodule ℝ (Lp ℝ 2 P)} [T_nuis.HasOrthogonalProjection]
    (l_dot : I → Lp ℝ 2 P) {h : Lp ℝ 2 P} (hh : h ∈ T_nuis) (hhT : h ∈ T) :
    gradientOperator P T (partitionedCanonicalGradient P T_nuis l_dot) ⟨h, hhT⟩ = 0 := by
  ext i; rw [gradientOperator_apply_apply, partitionedCanonicalGradient_apply, sum_inner]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_smul_left,
      Submodule.inner_left_of_mem_orthogonal hh (efficientScore_mem_orthogonal T_nuis l_dot j),
      mul_zero]

/-- In a partitioned tangent space `semiparametricTangentSpace M P = span(range l_dot) ⊔ T_nuis`
with strictly positive-definite efficient information matrix, `gradientOperator` on
`partitionedCanonicalGradient P T_nuis l_dot` is the unique continuous linear operator on
`semiparametricTangentSpace M P` sending `l_dot r ↦ EuclideanSpace.single r 1` and
`T_nuis ↦ 0`. -/
theorem eq_gradientOperator_partitionedCanonicalGradient_of_target_and_nuisance
    {M : Set (Measure 𝒳)} {P : Measure 𝒳} [IsProbabilityMeasure P]
    {T_nuis : Submodule ℝ (Lp ℝ 2 P)} [T_nuis.HasOrthogonalProjection]
    {l_dot : I → Lp ℝ 2 P}
    (hpart : semiparametricTangentSpace M P = Submodule.span ℝ (Set.range l_dot) ⊔ T_nuis)
    (hpos : (efficientInfoMatrix P T_nuis l_dot).PosDef)
    {A : semiparametricTangentSpace M P →L[ℝ] EuclideanSpace ℝ I}
    (htarget : ∀ r,
      A ⟨l_dot r, hpart ▸ Submodule.mem_sup_left (Submodule.subset_span ⟨r, rfl⟩)⟩ =
        EuclideanSpace.single r 1)
    (hnuis : ∀ (h : Lp ℝ 2 P) (hh : h ∈ T_nuis),
      A ⟨h, hpart ▸ Submodule.mem_sup_right hh⟩ = 0) :
    A = gradientOperator P (semiparametricTangentSpace M P)
      (partitionedCanonicalGradient P T_nuis l_dot) := by
  let T := semiparametricTangentSpace M P
  let B := gradientOperator P T (partitionedCanonicalGradient P T_nuis l_dot)
  let S : Submodule ℝ (Lp ℝ 2 P) :=
    (LinearMap.ker (A - B : T →ₗ[ℝ] EuclideanSpace ℝ I)).map T.subtype
  have h_span : Submodule.span ℝ (Set.range l_dot) ≤ S :=
    Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ by
      subst hr
      have hrT : l_dot r ∈ semiparametricTangentSpace M P :=
        hpart ▸ Submodule.mem_sup_left (Submodule.subset_span ⟨r, rfl⟩)
      refine ⟨⟨l_dot r, hrT⟩,
        show A ⟨l_dot r, hrT⟩ - B ⟨l_dot r, hrT⟩ = 0 from ?_, rfl⟩
      rw [htarget r, gradientOperator_partitionedCanonicalGradient_target hpos r hrT, sub_self]
  have h_nuis_le : T_nuis ≤ S := fun h hh ↦ by
    have hhT : h ∈ semiparametricTangentSpace M P := hpart ▸ Submodule.mem_sup_right hh
    refine ⟨⟨h, hhT⟩, show A ⟨h, hhT⟩ - B ⟨h, hhT⟩ = 0 from ?_, rfl⟩
    rw [hnuis h hh, gradientOperator_partitionedCanonicalGradient_nuisance l_dot hh hhT, sub_self]
  have hT_le : T ≤ S := by
    change semiparametricTangentSpace M P ≤ S; rw [hpart]; exact sup_le h_span h_nuis_le
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨u, huK, huv⟩ := hT_le v.property
  have rfl_uv : u = v := Subtype.ext huv
  exact sub_eq_zero.mp (rfl_uv ▸ huK : A v - B v = 0)

/-- When `efficientInfoMatrix P T_nuis l_dot` is strictly positive definite,
`l2CovMatrix P (partitionedCanonicalGradient P T_nuis l_dot) =
(efficientInfoMatrix P T_nuis l_dot)⁻¹`. -/
theorem l2CovMatrix_partitionedCanonicalGradient {P : Measure 𝒳}
    {T_nuis : Submodule ℝ (Lp ℝ 2 P)} [T_nuis.HasOrthogonalProjection]
    {l_dot : I → Lp ℝ 2 P} (hpos : (efficientInfoMatrix P T_nuis l_dot).PosDef) :
    l2CovMatrix P (partitionedCanonicalGradient P T_nuis l_dot) =
      (efficientInfoMatrix P T_nuis l_dot)⁻¹ := by
  set M_info := efficientInfoMatrix P T_nuis l_dot
  have hinv_symm : M_info⁻¹.IsHermitian := hpos.inv.isHermitian
  have h_prod : M_info⁻¹ * M_info * M_info⁻¹ = M_info⁻¹ := by
    rw [Matrix.nonsing_inv_mul M_info (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.one_mul]
  ext i k
  rw [l2CovMatrix_apply, partitionedCanonicalGradient_apply, partitionedCanonicalGradient_apply,
    sum_inner]
  have h_expand : ∑ j : I,
      ⟪M_info⁻¹ i j • efficientScore T_nuis l_dot j,
        ∑ m : I, M_info⁻¹ k m • efficientScore T_nuis l_dot m⟫_ℝ =
      (M_info⁻¹ * M_info * M_info⁻¹) i k := by
    rw [Matrix.mul_apply]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h_symm_mk : M_info⁻¹ k m = M_info⁻¹ m k := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        congrArg (fun A : Matrix I I ℝ ↦ A m k) hinv_symm.eq
    have hijm : ⟪efficientScore T_nuis l_dot j, efficientScore T_nuis l_dot m⟫_ℝ =
        M_info j m := rfl
    rw [h_symm_mk, hijm]; ring
  rw [h_expand, h_prod]

end PartitionedGradient

section MeanFunctional

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma dqm_mean_pointwise_bound {C δ t q p gx fx : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (ht0 : t ≠ 0) (hfx : |fx| ≤ C) (hp : 0 ≤ p) :
    let r := q - p - (t / 2) * gx * p
    |t⁻¹ * (q ^ 2 * fx - p ^ 2 * fx) - p ^ 2 * (fx * gx)| ≤
      (C * δ) * p ^ 2 + (3 * C * |t| / 4) * (p ^ 2 * gx ^ 2) +
        ((C * δ⁻¹ + (3 / 2) * C * |t|) * t⁻¹ ^ 2) * r ^ 2 := by
  intro r; have ht_abs_pos : 0 < |t| := abs_pos.mpr ht0
  have h_id : t⁻¹ * (q ^ 2 * fx - p ^ 2 * fx) - p ^ 2 * (fx * gx) =
      fx * ((t / 4) * (p ^ 2 * gx ^ 2) + 2 * p * (t⁻¹ * r) + (p * gx) * r + t⁻¹ * r ^ 2) := by
    rw [show q = p + (t / 2) * gx * p + r by dsimp [r]; ring]; field_simp [ht0]; ring
  rw [h_id, abs_mul]
  set Z := (t / 4) * (p ^ 2 * gx ^ 2) + 2 * p * (t⁻¹ * r) + (p * gx) * r + t⁻¹ * r ^ 2
  have hZ_bound : |Z| ≤ δ * p ^ 2 + (3 * |t| / 4) * (p ^ 2 * gx ^ 2) +
      (δ⁻¹ + (3 / 2) * |t|) * (t⁻¹ ^ 2 * r ^ 2) := by
    have h1 : |(t / 4) * (p ^ 2 * gx ^ 2)| = (|t| / 4) * (p ^ 2 * gx ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (a := p ^ 2 * gx ^ 2) (mul_nonneg (sq_nonneg p) (sq_nonneg gx))]
    have h2 : |2 * p * (t⁻¹ * r)| ≤ δ * p ^ 2 + δ⁻¹ * (t⁻¹ ^ 2 * r ^ 2) := by
      have ha : 0 ≤ δ * (p - δ⁻¹ * |t⁻¹ * r|) ^ 2 := by positivity
      have hb : δ⁻¹ * |t⁻¹ * r| ^ 2 = δ⁻¹ * (t⁻¹ ^ 2 * r ^ 2) := by rw [sq_abs]; ring
      have hc : |2 * p * (t⁻¹ * r)| = 2 * p * |t⁻¹ * r| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hp]
      have hd : δ * (p - δ⁻¹ * |t⁻¹ * r|) ^ 2 =
          δ * p ^ 2 - 2 * p * |t⁻¹ * r| + δ⁻¹ * |t⁻¹ * r| ^ 2 := by
        field_simp [hδ.ne']; ring
      linarith
    have h3 : |(p * gx) * r| ≤
        (|t| / 2) * (p ^ 2 * gx ^ 2) + (|t| / 2) * (t⁻¹ ^ 2 * r ^ 2) := by
      have ha : 0 ≤ (|t| / 2) * (|p * gx| - |t|⁻¹ * |r|) ^ 2 := by positivity
      have hpg : |p * gx| ^ 2 = p ^ 2 * gx ^ 2 := by rw [sq_abs]; ring
      have htinv : (|t|⁻¹) ^ 2 = t⁻¹ ^ 2 := by rw [inv_pow, sq_abs, ← inv_pow]
      have hc : (|t| / 2) * (|p * gx| - |t|⁻¹ * |r|) ^ 2 =
          (|t| / 2) * (p ^ 2 * gx ^ 2) - |p * gx| * |r| + (|t| / 2) * (t⁻¹ ^ 2 * r ^ 2) := by
        calc (|t| / 2) * (|p * gx| - |t|⁻¹ * |r|) ^ 2
            = (|t| / 2) * |p * gx| ^ 2 - (|t| * |t|⁻¹) * (|p * gx| * |r|) +
                (|t| / 2) * ((|t|⁻¹) ^ 2 * |r| ^ 2) := by ring
          _ = _ := by rw [hpg, sq_abs, htinv, mul_inv_cancel₀ ht_abs_pos.ne', one_mul]
      rw [abs_mul]; linarith
    have h4 : |t⁻¹ * r ^ 2| = |t| * (t⁻¹ ^ 2 * r ^ 2) := by
      rw [abs_mul, abs_inv, abs_of_nonneg (sq_nonneg r), inv_pow, ← sq_abs t, ← inv_pow]
      field_simp [ht_abs_pos.ne']
    have htri : |Z| ≤ |(t / 4) * (p ^ 2 * gx ^ 2)| + |2 * p * (t⁻¹ * r)| +
        |(p * gx) * r| + |t⁻¹ * r ^ 2| := by
      dsimp [Z]
      linarith [abs_add_le ((t / 4) * (p ^ 2 * gx ^ 2) + 2 * p * (t⁻¹ * r) + (p * gx) * r)
        (t⁻¹ * r ^ 2),
        abs_add_le ((t / 4) * (p ^ 2 * gx ^ 2) + 2 * p * (t⁻¹ * r)) ((p * gx) * r),
        abs_add_le ((t / 4) * (p ^ 2 * gx ^ 2)) (2 * p * (t⁻¹ * r))]
    linarith
  nlinarith [mul_le_mul hfx hZ_bound (abs_nonneg Z) hC]

private lemma tendsto_mean_diff_quot {P : Measure 𝒳} [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf_meas : Measurable f) {C : ℝ} (hf_bdd : ∀ x, |f x| ≤ C)
    {P_path : ℝ → Measure 𝒳} {g : Lp ℝ 2 P} (hg : HasDQMScoreAt P_path P g) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((∫ x, f x ∂(P_path t)) - ∫ x, f x ∂P))
      (𝓝[≠] 0) (𝓝 (∫ x, f x * g x ∂P)) := by
  have hne : Nonempty 𝒳 := by
    by_contra! h_empty; have h1 : P Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set 𝒳), measure_empty] at h1; exact zero_ne_one h1
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf_bdd hne.some)
  obtain ⟨_, hprob, hrem⟩ := hasDQMScoreAt_iff.mp hg
  have h_lim_δ : ∀ δ > (0 : ℝ), ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      |t⁻¹ * ((∫ x, f x ∂(P_path t)) - ∫ x, f x ∂P) - ∫ x, f x * g x ∂P| ≤
        C * δ + (3 * C * |t| / 4) * ∫ x, g x ^ 2 ∂P +
          (C * δ⁻¹ + (3 / 2) * C * |t|) * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g) := by
    intro δ hδ
    filter_upwards [nhdsWithin_le_nhds hprob, self_mem_nhdsWithin] with t ht_prob ht_ne
    have : IsProbabilityMeasure (P_path t) := ht_prob
    let Q := P_path t; let μ := P + Q
    have hPμ : P ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
    have hQμ : Q ≪ μ := by
      change Q ≪ P + Q; rw [add_comm P Q]; exact Measure.AbsolutelyContinuous.rfl.add_right P
    have hf_int_P : Integrable f P := (integrable_const C).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd x)
    have hf_int_Q : Integrable f Q := (integrable_const C).mono' hf_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd x)
    have hfg_int_P : Integrable (fun x ↦ f x * g x) P :=
      (((Lp.memLp g).integrable one_le_two).norm.const_mul C).mono'
        (hf_meas.mul g.val.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _))
    have hQ_f_μ := (integrable_toReal_rnDeriv_mul_iff hQμ).mpr hf_int_Q
    have hP_f_μ := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr hf_int_P
    have hP_fg_μ := (integrable_toReal_rnDeriv_mul_iff hPμ).mpr hfg_int_P
    have h_diff_μ :
        Integrable (fun x ↦ (Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x) μ :=
      hQ_f_μ.sub hP_f_μ
    have h_lhs_eq : t⁻¹ * ((∫ x, f x ∂Q) - ∫ x, f x ∂P) - ∫ x, f x * g x ∂P =
        ∫ x, (t⁻¹ * ((Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x) -
          (P.rnDeriv μ x).toReal * (f x * g x)) ∂μ := by
      rw [← integral_toReal_rnDeriv_mul hQμ, ← integral_toReal_rnDeriv_mul hPμ,
        ← integral_toReal_rnDeriv_mul hPμ, ← integral_sub hQ_f_μ hP_f_μ]
      change t⁻¹ * ∫ x, ((Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x) ∂μ -
        ∫ x, (P.rnDeriv μ x).toReal * (f x * g x) ∂μ = _
      rw [← integral_const_mul, ← integral_sub (h_diff_μ.const_mul t⁻¹) hP_fg_μ]
    let d₁ : 𝒳 → ℝ := fun x ↦ (C * δ) * (P.rnDeriv μ x).toReal
    let d₂ : 𝒳 → ℝ := fun x ↦ (3 * C * |t| / 4) * ((P.rnDeriv μ x).toReal * g x ^ 2)
    let d₃ : 𝒳 → ℝ := fun x ↦ ((C * δ⁻¹ + (3 / 2) * C * |t|) * t⁻¹ ^ 2) *
      (√((Q.rnDeriv μ x).toReal) - √((P.rnDeriv μ x).toReal) -
        (t / 2) * g x * √((P.rnDeriv μ x).toReal)) ^ 2
    have hd₁ : Integrable d₁ μ := (integrableOn_univ.mp
      (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))).const_mul _
    have hd₂ : Integrable d₂ μ :=
      ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp g).integrable_sq).const_mul _
    have hd₃ : Integrable d₃ μ := (integrable_dqmIntegrand P Q t g).const_mul _
    have hd₁₂ : Integrable (fun x ↦ d₁ x + d₂ x) μ := hd₁.add hd₂
    have h_pt : ∀ x : 𝒳,
        ‖t⁻¹ * ((Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x) -
          (P.rnDeriv μ x).toReal * (f x * g x)‖ ≤ d₁ x + d₂ x + d₃ x := fun x ↦ by
      rw [Real.norm_eq_abs]
      have hq2 := (Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q.rnDeriv μ x))).symm
      have hp2 := (Real.sq_sqrt (ENNReal.toReal_nonneg (a := P.rnDeriv μ x))).symm
      have hb := dqm_mean_pointwise_bound hC hδ ht_ne (hf_bdd x)
        (Real.sqrt_nonneg (P.rnDeriv μ x).toReal) (q := √((Q.rnDeriv μ x).toReal)) (gx := g x)
      dsimp only at hb; rwa [← hq2, ← hp2] at hb
    rw [← Real.norm_eq_abs, h_lhs_eq]
    calc ‖∫ x, (t⁻¹ * ((Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x) -
            (P.rnDeriv μ x).toReal * (f x * g x)) ∂μ‖
        ≤ ∫ x, ‖t⁻¹ * ((Q.rnDeriv μ x).toReal * f x - (P.rnDeriv μ x).toReal * f x) -
            (P.rnDeriv μ x).toReal * (f x * g x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (d₁ x + d₂ x + d₃ x) ∂μ :=
          integral_mono ((h_diff_μ.const_mul t⁻¹).sub hP_fg_μ).norm (hd₁₂.add hd₃) h_pt
      _ = C * δ + (3 * C * |t| / 4) * ∫ x, g x ^ 2 ∂P +
            (C * δ⁻¹ + (3 / 2) * C * |t|) * (t⁻¹ ^ 2 * dqmRemainderSq P Q t g) := by
          rw [integral_add hd₁₂ hd₃, integral_add hd₁ hd₂]; dsimp only [d₁, d₂, d₃]
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            Measure.integral_toReal_rnDeriv hPμ, probReal_univ, mul_one,
            integral_toReal_rnDeriv_mul hPμ, ← dqmRemainderSq_def]; ring
  rw [Metric.tendsto_nhds]; intro ε hε
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · filter_upwards [h_lim_δ 1 zero_lt_one] with t ht; rw [Real.dist_eq]; linarith
  · let δ := ε / (4 * C)
    have hδ : 0 < δ := by positivity
    have h_abs_t : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h_rhs_lim : Tendsto
        (fun t : ℝ ↦ C * δ + (3 * C * |t| / 4) * ∫ x, g x ^ 2 ∂P +
          (C * δ⁻¹ + (3 / 2) * C * |t|) * (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g))
        (𝓝[≠] 0) (𝓝 (ε / 4)) := by
      have h1 : C * δ = ε / 4 := by dsimp [δ]; field_simp [hC_pos.ne']
      have h2 : Tendsto
          (fun t : ℝ ↦ ((3 * C / 4) * ∫ x, g x ^ 2 ∂P) * |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using h_abs_t.const_mul _
      have h2' : Tendsto
          (fun t : ℝ ↦ (3 * C * |t| / 4) * ∫ x, g x ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0) :=
        h2.congr fun _ ↦ by ring
      have h3 : Tendsto
          (fun t : ℝ ↦ C * δ⁻¹ + (3 / 2) * C * |t|) (𝓝[≠] 0) (𝓝 (C * δ⁻¹)) := by
        simpa using tendsto_const_nhds.add (h_abs_t.const_mul ((3 / 2) * C))
      have h4 : Tendsto
          (fun t : ℝ ↦ (C * δ⁻¹ + (3 / 2) * C * |t|) *
            (t⁻¹ ^ 2 * dqmRemainderSq P (P_path t) t g)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using h3.mul hrem
      simpa [h1] using ((tendsto_const_nhds (x := C * δ)).add h2').add h4
    have hε4 : ε / 4 < ε := by linarith
    filter_upwards [h_lim_δ δ hδ, h_rhs_lim.eventually (gt_mem_nhds hε4)] with t hle hlt
    rw [Real.dist_eq]; exact lt_of_le_of_lt hle hlt

/-- The linear mean functional $\psi_f(Q) := \int_{\mathcal{X}} f\,\mathrm{d}Q$ valued in
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def meanFunctional1 (f : 𝒳 → ℝ) (Q : Measure 𝒳) :
    EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ ∫ x, f x ∂Q

/-- Definitional unfolding of `meanFunctional1`. -/
lemma meanFunctional1_def (f : 𝒳 → ℝ) (Q : Measure 𝒳) :
    meanFunctional1 f Q = (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ ∫ x, f x ∂Q := rfl

/-- Coordinate evaluation of `meanFunctional1`. -/
@[simp, grind =]
theorem meanFunctional1_apply (f : 𝒳 → ℝ) (Q : Measure 𝒳) (i : Fin 1) :
    (meanFunctional1 f Q).ofLp i = ∫ x, f x ∂Q := rfl

/-- For any bounded measurable observable $f : \mathcal{X} \to \mathbb{R}$, `meanFunctional1 f` is
pathwise differentiable at $P$ relative to `probMeasureModel 𝒳` with canonical gradient
`(zeroMeanL2 P).starProjection (hf_memLp.toLp f)`. -/
theorem isCanonicalGradientAt_meanFunctional1 {P : Measure 𝒳} [IsProbabilityMeasure P]
    {f : 𝒳 → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_memLp : MemLp f 2 P := let ⟨C, hC⟩ := hf_bdd
      MemLp.of_bound hf_meas.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)) :
    IsCanonicalGradientAt (probMeasureModel 𝒳) (meanFunctional1 f) P
      (fun _ ↦ (zeroMeanL2 P).starProjection (hf_memLp.toLp f)) := by
  obtain ⟨C, hC⟩ := hf_bdd
  refine ⟨fun _ ↦ ?_, fun P_path g hg ↦ ?_⟩
  · rw [semiparametricTangentSpace_probMeasureModel]
    exact Submodule.starProjection_apply_mem (zeroMeanL2 P) _
  · obtain ⟨_, hg_dqm⟩ := hasModelDQMScoreAt_iff.mp hg
    have h0 : ⟪hf_memLp.toLp f - (zeroMeanL2 P).starProjection (hf_memLp.toLp f), g⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hg_dqm.mem_zeroMeanL2
        (Submodule.sub_starProjection_mem_orthogonal _)
    have h_proj_inner : ⟪(zeroMeanL2 P).starProjection (hf_memLp.toLp f), g⟫_ℝ =
        ⟪hf_memLp.toLp f, g⟫_ℝ := (sub_eq_zero.mp (by rwa [inner_sub_left] at h0)).symm
    have h_inner_eq :
        ⟪(zeroMeanL2 P).starProjection (hf_memLp.toLp f), g⟫_ℝ = ∫ x, f x * g x ∂P := by
      rw [h_proj_inner, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf_memLp.coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    have h_scalar := h_inner_eq.symm ▸ tendsto_mean_diff_quot hf_meas hC hg_dqm
    have h_vec : Tendsto
        (fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun _ ↦ t⁻¹ * ((∫ x, f x ∂(P_path t)) - ∫ x, f x ∂P))) (𝓝[≠] 0)
        (𝓝 ((EuclideanSpace.equiv (Fin 1) ℝ).symm
          (fun _ ↦ ⟪(zeroMeanL2 P).starProjection (hf_memLp.toLp f), g⟫_ℝ))) :=
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp
        (tendsto_pi_nhds.mpr fun _ ↦ h_scalar)
    exact h_vec.congr fun t ↦ by ext i; simp [meanFunctional1_apply, smul_eq_mul]

/-- Explicit formula for `canonicalGradient (probMeasureModel 𝒳) (meanFunctional1 f) P` for a
bounded measurable observable $f$. -/
theorem canonicalGradient_meanFunctional1_probMeasureModel {P : Measure 𝒳}
    [IsProbabilityMeasure P] {f : 𝒳 → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hf_memLp : MemLp f 2 P := let ⟨C, hC⟩ := hf_bdd
      MemLp.of_bound hf_meas.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)) :
    canonicalGradient (probMeasureModel 𝒳) (meanFunctional1 f) P =
      fun _ ↦ (zeroMeanL2 P).starProjection (hf_memLp.toLp f) :=
  (isCanonicalGradientAt_meanFunctional1 hf_meas hf_bdd hf_memLp).eq_canonicalGradient.symm

/-- Relative to `{P}`, the canonical gradient of `meanFunctional1 f` vanishes. -/
theorem canonicalGradient_meanFunctional1_singleton (P : Measure 𝒳) [IsProbabilityMeasure P]
    (f : 𝒳 → ℝ) : canonicalGradient {P} (meanFunctional1 f) P = 0 :=
  canonicalGradient_singleton (meanFunctional1 f) P

end MeanFunctional

section SeparationWitnesses

/-- Local `IsProbabilityMeasure` instance for the symmetric Bernoulli measure on `Bool`. -/
local instance instIsProbabilityMeasureSymmBernoulliBoolEffScore : IsProbabilityMeasure
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
  isProbabilityMeasure_symmBernoulliBool

/-- On `Bool` under the symmetric Bernoulli law $P$, there exists a bounded measurable observable
$f : \mathrm{Bool} \to \mathbb{R}$ whose mean functional has nonzero canonical gradient and nonzero
efficiency covariance on `probMeasureModel Bool`, while both vanish on `{P}`. -/
theorem exists_bounded_observable_separation_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ f : Bool → ℝ, Measurable f ∧ (∃ C : ℝ, ∀ b, |f b| ≤ C) ∧
      canonicalGradient (probMeasureModel Bool) (meanFunctional1 f) P ≠ 0 ∧
      efficiencyCovariance (probMeasureModel Bool) (meanFunctional1 f) P ≠ 0 ∧
      canonicalGradient {P} (meanFunctional1 f) P = 0 ∧
      efficiencyCovariance {P} (meanFunctional1 f) P = 0 := by
  intro P; let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_bdd : ∀ b : Bool, |f b| ≤ 1 := fun b ↦ by cases b <;> simp [f]
  have hf_memLp : MemLp f 2 P := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; exact hf_bdd b)
  have h2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hf_int : ∫ b, f b ∂P = 0 := by
    rw [integral_add_measure (Integrable.of_finite.smul_measure h2_ne_top)
      (Integrable.of_finite.smul_measure h2_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]; simp [f]
  have hproj_eq : (zeroMeanL2 P).starProjection (hf_memLp.toLp f) = hf_memLp.toLp f :=
    Submodule.starProjection_eq_self_iff.mpr
      (mem_zeroMeanL2_iff.mpr ((integral_congr_ae hf_memLp.coeFn_toLp).trans hf_int))
  have hf_ne_zero : hf_memLp.toLp f ≠ 0 := fun h0 ↦ by
    have h1 : ⟪hf_memLp.toLp f, hf_memLp.toLp f⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    have h2 : ⟪hf_memLp.toLp f, hf_memLp.toLp f⟫_ℝ = ∫ b, f b ^ 2 ∂P := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hf_memLp.coeFn_toLp] with b hb; rw [hb]; simp [sq]
    have h_norm_sq : ∫ b, f b ^ 2 ∂P = 0 := h2.symm.trans h1
    rw [integral_add_measure (Integrable.of_finite.smul_measure h2_ne_top)
      (Integrable.of_finite.smul_measure h2_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac] at h_norm_sq; simp [f] at h_norm_sq
  have hcan_ne : canonicalGradient (probMeasureModel Bool) (meanFunctional1 f) P ≠ 0 := by
    rw [canonicalGradient_meanFunctional1_probMeasureModel hf_meas ⟨1, hf_bdd⟩ hf_memLp,
      hproj_eq]
    exact fun h0 ↦ hf_ne_zero (congrFun h0 0)
  have hcov_ne : efficiencyCovariance (probMeasureModel Bool) (meanFunctional1 f) P ≠ 0 := by
    rwa [efficiencyCovariance_def, Ne, l2CovMatrix_eq_zero_iff]
  exact ⟨f, hf_meas, ⟨1, hf_bdd⟩, hcan_ne, hcov_ne, canonicalGradient_singleton _ P,
    efficiencyCovariance_singleton _ P⟩

/-- Strict Loewner gap witness on `Bool`: relative to `{P}`, there exists a non-canonical gradient
`D` of a constant functional whose covariance strictly dominates `efficiencyCovariance {P} ψ P`. -/
theorem exists_noncanonical_gradient_strict_cov_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ (ψ : Measure Bool → EuclideanSpace ℝ (Fin 1)) (D : Fin 1 → Lp ℝ 2 P),
      IsGradientAt {P} ψ P D ∧ ¬ IsCanonicalGradientAt {P} ψ P D ∧
      (l2CovMatrix P D - efficiencyCovariance {P} ψ P).PosSemidef ∧
      l2CovMatrix P D ≠ efficiencyCovariance {P} ψ P := by
  intro P; obtain ⟨g, hg_ne, hg_mem⟩ := exists_ne_zero_mem_zeroMeanL2_bool
  let ψ : Measure Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let D : Fin 1 → Lp ℝ 2 P := fun _ ↦ g
  have hgrad_zero : gradientOperator P (semiparametricTangentSpace {P} P) D = 0 := by
    ext ⟨w, hw⟩ i
    have hw0 : w = 0 := by rwa [semiparametricTangentSpace_singleton, Submodule.mem_bot] at hw
    rw [gradientOperator_apply_apply]; change ⟪D i, w⟫_ℝ = 0; rw [hw0, inner_zero_right]
  have hD_grad : IsGradientAt {P} ψ P D :=
    ⟨fun _ ↦ hg_mem, hgrad_zero.symm ▸ hasPathwiseDerivativeAt_const {P} 0 P⟩
  have hD_not_can : ¬ IsCanonicalGradientAt {P} ψ P D := fun hcan ↦ by
    have h0 := hcan.eq_canonicalGradient; rw [canonicalGradient_singleton] at h0
    exact hg_ne (congrFun h0 0)
  refine ⟨ψ, D, hD_grad, hD_not_can,
    hD_grad.posSemidef_l2CovMatrix_sub_efficiencyCovariance, ?_⟩
  rw [efficiencyCovariance_singleton, Ne, l2CovMatrix_eq_zero_iff]
  exact fun h0 ↦ hg_ne (congrFun h0 0)

/-- Negative non-tautology witness on `Bool`: there exists `ψ : Measure Bool → ℝ` that is not
pathwise differentiable at the symmetric Bernoulli measure $P$ relative to `probMeasureModel Bool`.
-/
theorem exists_not_isPathwiseDifferentiableAt_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ ψ : Measure Bool → ℝ, ¬ IsPathwiseDifferentiableAt (probMeasureModel Bool) ψ P := by
  intro P; obtain ⟨P_path, g, hg_ne, hpath⟩ := exists_nontrivial_hasModelDQMScoreAt_bool
  classical let ψ : Measure Bool → ℝ := fun Q ↦ if Q = P then 0 else 1
  refine ⟨ψ, fun ⟨ψ_dot, hderiv⟩ ↦ ?_⟩
  have h_not_ev_eq : ¬ (∀ᶠ t in 𝓝[≠] (0 : ℝ), P_path t = P) := fun hev ↦ by
    obtain ⟨_, _, hlim⟩ := hasDQMScoreAt_iff.mp hpath.2
    have hconst : HasDQMScoreAt (fun _ ↦ P) P g := hasDQMScoreAt_iff.mpr
      ⟨rfl, Eventually.of_forall fun _ ↦ inferInstance,
        hlim.congr' (by filter_upwards [hev] with t ht; rw [ht])⟩
    exact hg_ne (hconst.unique (HasDQMScoreAt.const P))
  have h_freq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), P_path t ≠ P :=
    Filter.not_eventually.mp h_not_ev_eq
  set L := ψ_dot ⟨g, mem_semiparametricTangentSpace_of_mem_tangentSet hpath.mem_tangentSet⟩
  have h_ball : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t⁻¹ • (ψ (P_path t) - ψ P) - L| < 1 := by
    simpa [Real.dist_eq] using
      (hderiv P_path g hpath).eventually (Metric.ball_mem_nhds L zero_lt_one)
  have h_small_t : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < (|L| + 2)⁻¹ := by
    have h_abs : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact h_abs.eventually (gt_mem_nhds (by positivity))
  obtain ⟨t, ht_neP, ⟨ht_ball, ht_small⟩, ht_ne0⟩ :=
    (h_freq.and_eventually ((h_ball.and h_small_t).and self_mem_nhdsWithin)).exists
  rw [show ψ (P_path t) = 1 from ite_eq_right ht_neP, show ψ P = 0 from ite_eq_left rfl,
    sub_zero, smul_eq_mul, mul_one] at ht_ball
  have hL2 : 0 < |L| + 2 := by positivity
  have h_inv_gt : |L| + 2 < |t|⁻¹ := (lt_inv_comm₀ hL2 (abs_pos.mpr ht_ne0)).mpr ht_small
  have h_tri : |t|⁻¹ - |L| ≤ |t⁻¹ - L| := by
    simpa only [abs_inv] using abs_sub_abs_le_abs_sub t⁻¹ L
  linarith

/-- Negative non-tautology witness on `Bool` for `HasPathwiseDerivativeAt`: there exists
`ψ : Measure Bool → ℝ` admitting no pathwise derivative at the symmetric Bernoulli measure $P$
relative to `probMeasureModel Bool`. -/
theorem exists_not_hasPathwiseDerivativeAt_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ ψ : Measure Bool → ℝ,
      ∀ ψ_dot : semiparametricTangentSpace (probMeasureModel Bool) P →L[ℝ] ℝ,
        ¬ HasPathwiseDerivativeAt (probMeasureModel Bool) ψ P ψ_dot := by
  intro P
  obtain ⟨ψ, hψ⟩ := exists_not_isPathwiseDifferentiableAt_bool
  exact ⟨ψ, fun ψ_dot h ↦ hψ h.isPathwiseDifferentiableAt⟩

/-- Negative non-tautology witness on `Bool` for `IsGradientAt`: there exists a tuple
`D : Fin 1 → Lp ℝ 2 P` that is not a gradient of any functional at the symmetric Bernoulli measure
$P$ relative to any model $M$. -/
theorem exists_not_isGradientAt_bool :
    let P : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∃ D : Fin 1 → Lp ℝ 2 P,
      ∀ (M : Set (Measure Bool)) (ψ : Measure Bool → EuclideanSpace ℝ (Fin 1)),
        ¬ IsGradientAt M ψ P D := by
  intro P
  obtain ⟨f, hf⟩ := exists_notMem_zeroMeanL2_bool
  exact ⟨fun _ ↦ f, fun _ _ h ↦ hf (h.1 0)⟩

end SeparationWitnesses

end MeasureTheory
