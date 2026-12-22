/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.LatticeFuglede.LatticeTheorem
public import PaperLib.Analysis.Fourier.SpectralMeasure.PairMeasure
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Linear Pushforward-Rescaling Measures and Sublattice Dual Pairs

Linear change-of-variables measure action $A^{\mathsf{T}} \mu$, canonical Euclidean coordinate
splitting, sublattice dual pairs, and $\mathrm{GL}_d(\mathbb{R})$ invariance of whole-space
translational tiling and spectral pair measures:

1. **Matrix transpose action measure (`MeasureTheory.matrixTransposeActionMeasure`)**:
   pushforward-rescaling $A^{\mathsf{T}} \mu = |\det A^{-\mathsf{T}}| \, (A^{-\mathsf{T}})_\# \mu$,
   set evaluation, Bochner integration, local finiteness, and null-complement invariance.
2. **Coordinate splitting and sublattice dual pairs**:
   `MeasureTheory.splitEuclideanEquiv`, sublattice translations `MeasureTheory.sublatticeTileSet`
   ($A(\mathbb{Z}^{d_1} \times \{0\})$), dual sublattice `MeasureTheory.dualSublatticeSet`
   ($A^{-\mathsf{T}}(\mathbb{Z}^{d_1} \times \mathbb{R}^{d_2})$), and sublattice pair measure
   `MeasureTheory.sublatticePairMeasure`
   ($A^{\mathsf{T}}(\delta_{\mathbb{Z}^{d_1}} \times \mathfrak{m}_{d_2})$).
3. **$\mathrm{GL}_d(\mathbb{R})$ invariance**:
   `MeasureTheory.tilesSpaceBy_image_continuousLinearEquiv_iff` and
   `MeasureTheory.hasSpectralPairMeasure_image_matrix_iff`.

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix Pointwise
  RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Matrix transpose pushforward-rescaling measure -/

section MatrixTransposeAction

variable {d : ℕ}

private lemma transpose_det_ne_zero {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    (Aᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]

private lemma inv_transpose_det_ne_zero {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0) :
    (Aᵀ)⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (transpose_det_ne_zero hA)

private lemma toEuclideanCLM_transpose_inv_apply {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ x) = x :=
  Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (transpose_det_ne_zero hA) x

private lemma toEuclideanCLM_inv_transpose_apply {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ x) = x :=
  Matrix.toEuclideanCLM_inv_apply_toEuclideanCLM_apply (transpose_det_ne_zero hA) x

private lemma preimage_toEuclideanCLM_inv_transpose_eq_image {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (E : Set (EuclideanSpace ℝ (Fin d))) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) ⁻¹' E =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ) '' E := by
  ext x; simp only [Set.mem_preimage, Set.mem_image]
  refine ⟨fun hx ↦ ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ x, hx,
    toEuclideanCLM_transpose_inv_apply hA x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩; rwa [toEuclideanCLM_inv_transpose_apply hA]

private lemma inner_toEuclideanCLM_right (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ x, y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.toEuclideanCLM_adjoint]

private lemma ae_smul_measure_iff {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {P : α → Prop} {a : ℝ≥0∞} (ha : a ≠ 0) : (∀ᵐ x ∂(a • ν), P x) ↔ ∀ᵐ x ∂ν, P x := by
  simp [ae_iff, ha]

private lemma memLp_smul_measure_iff {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℂ} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) :
    MemLp g 2 (c • ν) ↔ MemLp g 2 ν :=
  ⟨fun h ↦ h.of_measure_le_smul (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc0)
    (by rw [smul_smul, ENNReal.inv_mul_cancel hc0 hcTop, one_smul]),
   fun h ↦ h.smul_measure hcTop⟩

private lemma integrable_smul_measure_iff {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℂ} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcTop : c ≠ ⊤) :
    Integrable g (c • ν) ↔ Integrable g ν :=
  ⟨fun h ↦ h.of_measure_le_smul (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc0)
    (by rw [smul_smul, ENNReal.inv_mul_cancel hc0 hcTop, one_smul]),
   fun h ↦ h.smul_measure hcTop⟩

/-- The linear pushforward-rescaling measure
$A^{\mathsf{T}} \mu = |\det A^{-\mathsf{T}}| \, (A^{-\mathsf{T}})_\# \mu$ on $\mathbb{R}^d$. -/
@[expose] def matrixTransposeActionMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal |(Aᵀ)⁻¹.det| • Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ

lemma matrixTransposeActionMeasure_def (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    matrixTransposeActionMeasure A μ =
      ENNReal.ofReal |(Aᵀ)⁻¹.det| • Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ :=
  rfl

/-- On measurable sets $E$,
$(A^{\mathsf{T}} \mu)(E) = |\det A^{-\mathsf{T}}| \, \mu(A^{\mathsf{T}} E)$
whenever $\det A \neq 0$. -/
theorem matrixTransposeActionMeasure_apply {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : MeasurableSet E) :
    matrixTransposeActionMeasure A μ E =
      ENNReal.ofReal |(Aᵀ)⁻¹.det| * μ ((Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ) '' E) := by
  rw [matrixTransposeActionMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹).continuous.measurable hE,
    preimage_toEuclideanCLM_inv_transpose_eq_image hA]

/-- The identity matrix acts trivially on measures. -/
@[simp] theorem matrixTransposeActionMeasure_one (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    matrixTransposeActionMeasure (1 : Matrix (Fin d) (Fin d) ℝ) μ = μ := by
  simp [matrixTransposeActionMeasure_def]

/-- When $\det A \neq 0$, `matrixTransposeActionMeasure A` preserves local finiteness. -/
theorem isLocallyFiniteMeasure_matrixTransposeActionMeasure {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (matrixTransposeActionMeasure A μ) := by
  let L := (Aᵀ)⁻¹.toEuclideanCLE (inv_transpose_det_ne_zero hA)
  have hmap : Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ = μ.map L := by
    congr 1; ext x; simp [L]
  rw [matrixTransposeActionMeasure_def, hmap]
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds (L.symm x)
  refine ⟨L.symm ⁻¹' K, L.symm.continuous.continuousAt (by simpa using hKx), ?_⟩
  rw [smul_apply, smul_eq_mul, Measure.map_apply L.continuous.measurable
    (hKc.isClosed.measurableSet.preimage L.symm.continuous.measurable), ← Set.preimage_comp,
    show (L.symm ∘ L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = id from
      funext L.symm_apply_apply, Set.preimage_id]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top

/-- Bochner integration against `matrixTransposeActionMeasure A μ` for any integrable function. -/
theorem integral_matrixTransposeActionMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : Integrable f (matrixTransposeActionMeasure A μ)) :
    ∫ x, f x ∂matrixTransposeActionMeasure A μ =
      |(Aᵀ)⁻¹.det| • ∫ x, f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ x) ∂μ := by
  have hc_pos : 0 < |(Aᵀ)⁻¹.det| := abs_pos.mpr (inv_transpose_det_ne_zero hA)
  have hc_ne : ENNReal.ofReal |(Aᵀ)⁻¹.det| ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hf' : Integrable f (ENNReal.ofReal |(Aᵀ)⁻¹.det| •
      Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ) := hf
  have hf_meas : AEStronglyMeasurable f (Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ) :=
    hf'.aestronglyMeasurable.stronglyMeasurable_mk.aestronglyMeasurable.congr
      ((ae_smul_measure_iff hc_ne).mp hf'.aestronglyMeasurable.ae_eq_mk.symm)
  rw [matrixTransposeActionMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
    integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹).continuous.aemeasurable hf_meas]

/-- Bochner integration against `matrixTransposeActionMeasure A μ` for compactly supported
continuous functions when `μ` is locally finite. -/
theorem integral_matrixTransposeActionMeasure_of_continuous_hasCompactSupport
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∫ x, f x ∂matrixTransposeActionMeasure A μ =
      |(Aᵀ)⁻¹.det| • ∫ x, f (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ x) ∂μ := by
  have : IsLocallyFiniteMeasure (matrixTransposeActionMeasure A μ) :=
    isLocallyFiniteMeasure_matrixTransposeActionMeasure hA μ
  exact integral_matrixTransposeActionMeasure hA (hf.integrable_of_hasCompactSupport hcs)

/-- If $\mu(\Lambda^{\mathsf{c}}) = 0$ and $\det A \neq 0$, then
$(A^{\mathsf{T}} \mu)((A^{-\mathsf{T}} \Lambda)^{\mathsf{c}}) = 0$. -/
theorem matrixTransposeActionMeasure_compl_image_eq_zero {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) (hcompl : μ Λᶜ = 0) :
    matrixTransposeActionMeasure A μ (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) '' Λ)ᶜ) = 0 := by
  let L := (Aᵀ)⁻¹.toEuclideanCLE (inv_transpose_det_ne_zero hA)
  have himg_eq : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) '' Λ = L '' Λ := by ext x; simp [L]
  have hmeas_compl : MeasurableSet (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) '' Λ)ᶜ) := by
    rw [himg_eq]
    exact MeasurableSet.compl (L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hΛ)
  have hback : (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ) ''
      (((Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) '' Λ)ᶜ) = Λᶜ := by
    ext y; simp only [Set.mem_image, Set.mem_compl_iff, not_exists, not_and]
    refine ⟨?_, fun hy ↦ ⟨Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ y, fun z hz hzy ↦ ?_,
        toEuclideanCLM_transpose_inv_apply hA y⟩⟩
    · rintro ⟨x, hx, hxy⟩ hy
      exact hx y hy (by rw [← hxy, toEuclideanCLM_inv_transpose_apply hA])
    · have h := congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ) hzy
      rw [toEuclideanCLM_transpose_inv_apply hA, toEuclideanCLM_transpose_inv_apply hA] at h
      exact hy (h ▸ hz)
  rw [matrixTransposeActionMeasure_apply hA μ hmeas_compl, hback, hcompl, mul_zero]

end MatrixTransposeAction

/-! ### 2. Orthogonal splitting, sublattice tiles, dual sublattices, and pair measures -/

section SublatticeDefs

/-- Canonical coordinate splitting
$\mathbb{R}^{d_1 + d_2} \simeq_L \mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$. -/
@[expose] def splitEuclideanEquiv (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  EuclideanSpace.finAddEquivProd

lemma splitEuclideanEquiv_def (d₁ d₂ : ℕ) :
    splitEuclideanEquiv d₁ d₂ = EuclideanSpace.finAddEquivProd := rfl

@[simp] lemma splitEuclideanEquiv_apply_fst (d₁ d₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    (splitEuclideanEquiv d₁ d₂ x).1 i = x (Fin.castAdd d₂ i) := by
  simp [splitEuclideanEquiv_def, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    finSumFinEquiv_apply_left]

@[simp] lemma splitEuclideanEquiv_apply_snd (d₁ d₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (j : Fin d₂) :
    (splitEuclideanEquiv d₁ d₂ x).2 j = x (Fin.natAdd d₁ j) := by
  simp [splitEuclideanEquiv_def, EuclideanSpace.finAddEquivProd, EuclideanSpace.sumEquivProd,
    finSumFinEquiv_apply_right]

@[simp] lemma splitEuclideanEquiv_symm_apply_castAdd (d₁ d₂ : ℕ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    (splitEuclideanEquiv d₁ d₂).symm (u, v) (Fin.castAdd d₂ i) = u i := by
  simpa using (splitEuclideanEquiv_apply_fst d₁ d₂ ((splitEuclideanEquiv d₁ d₂).symm (u, v)) i).symm

@[simp] lemma splitEuclideanEquiv_symm_apply_natAdd (d₁ d₂ : ℕ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    (splitEuclideanEquiv d₁ d₂).symm (u, v) (Fin.natAdd d₁ j) = v j := by
  simpa using (splitEuclideanEquiv_apply_snd d₁ d₂ ((splitEuclideanEquiv d₁ d₂).symm (u, v)) j).symm

/-- Inner product splitting under `splitEuclideanEquiv d₁ d₂`. -/
theorem inner_splitEuclideanEquiv (d₁ d₂ : ℕ)
    (x y : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ⟪x, y⟫_ℝ =
      ⟪(splitEuclideanEquiv d₁ d₂ x).1, (splitEuclideanEquiv d₁ d₂ y).1⟫_ℝ +
        ⟪(splitEuclideanEquiv d₁ d₂ x).2, (splitEuclideanEquiv d₁ d₂ y).2⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    splitEuclideanEquiv_apply_fst, splitEuclideanEquiv_apply_snd]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private def splitEuclideanMeasurableEquiv (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ᵐ
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  (splitEuclideanEquiv d₁ d₂).toHomeomorph.toMeasurableEquiv

/-- `splitEuclideanEquiv d₁ d₂` preserves Lebesgue measure (`volume` to `volume.prod volume`). -/
theorem measurePreserving_splitEuclideanEquiv (d₁ d₂ : ℕ) :
    MeasurePreserving (splitEuclideanEquiv d₁ d₂)
      (volume : Measure (EuclideanSpace ℝ (Fin (d₁ + d₂))))
      ((volume : Measure (EuclideanSpace ℝ (Fin d₁))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d₂)))) := by
  let e₁ : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := d₁) (n := d₂)).symm
  let e₂ : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 _
  have hmp : MeasurePreserving (splitEuclideanEquiv d₁ d₂) volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))).comp
      (e₂.measurePreserving.comp e₁.measurePreserving)
  rwa [Measure.volume_eq_prod] at hmp

/-- The inverse `(splitEuclideanEquiv d₁ d₂).symm` preserves Lebesgue measure. -/
theorem measurePreserving_splitEuclideanEquiv_symm (d₁ d₂ : ℕ) :
    MeasurePreserving (splitEuclideanEquiv d₁ d₂).symm
      ((volume : Measure (EuclideanSpace ℝ (Fin d₁))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d₂))))
      (volume : Measure (EuclideanSpace ℝ (Fin (d₁ + d₂)))) := by
  let e : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ᵐ
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
    (splitEuclideanEquiv d₁ d₂).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_splitEuclideanEquiv d₁ d₂
  exact ⟨(splitEuclideanEquiv d₁ d₂).symm.continuous.measurable, hmp.symm.map_eq⟩

/-- The sublattice translation set $\mathcal{T} = A(\mathbb{Z}^{d_1} \times \{0\})$ in
$\mathbb{R}^{d_1 + d_2}$. -/
@[expose] def sublatticeTileSet (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A ''
    {x | (splitEuclideanEquiv d₁ d₂ x).1 ∈ Set.range (zLatticeVec (d := d₁)) ∧
      (splitEuclideanEquiv d₁ d₂ x).2 = 0}

lemma sublatticeTileSet_def (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    sublatticeTileSet d₁ d₂ A =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A ''
        {x | (splitEuclideanEquiv d₁ d₂ x).1 ∈ Set.range (zLatticeVec (d := d₁)) ∧
          (splitEuclideanEquiv d₁ d₂ x).2 = 0} := rfl

/-- `sublatticeTileSet d₁ d₂ A` is the image of `sublatticeTileSet d₁ d₂ 1` under `A`. -/
theorem sublatticeTileSet_eq_image (d₁ d₂ : ℕ)
    (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    sublatticeTileSet d₁ d₂ A =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A '' sublatticeTileSet d₁ d₂ 1 := by
  simp [sublatticeTileSet_def]

/-- The dual sublattice $\mathcal{T}^* = \{\gamma \in \mathbb{R}^{d_1 + d_2} :
\forall t \in \mathcal{T},\ \langle \gamma, t \rangle \in \mathbb{Z}\}$. -/
@[expose] def dualSublatticeSet (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  {γ | ∀ t ∈ sublatticeTileSet d₁ d₂ A, ∃ m : ℤ, ⟪γ, t⟫_ℝ = (m : ℝ)}

lemma dualSublatticeSet_def (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    dualSublatticeSet d₁ d₂ A =
      {γ | ∀ t ∈ sublatticeTileSet d₁ d₂ A, ∃ m : ℤ, ⟪γ, t⟫_ℝ = (m : ℝ)} := rfl

private instance instSFiniteDiracCombZLattice (d₁ : ℕ) :
    SFinite (diracComb (Set.range (zLatticeVec (d := d₁)))) := by
  have : Countable (Set.range (zLatticeVec (d := d₁))) := (Set.countable_range _).to_subtype
  rw [diracComb_def]; infer_instance

/-- The canonical sublattice spectral pair measure
$\mu = A^{\mathsf{T}}(\delta_{\mathbb{Z}^{d_1}} \times \mathfrak{m}_{d_2})$ on
$\mathbb{R}^{d_1 + d_2}$. -/
@[expose] def sublatticePairMeasure (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    Measure (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  matrixTransposeActionMeasure A
    (Measure.map (splitEuclideanEquiv d₁ d₂).symm
      ((diracComb (Set.range (zLatticeVec (d := d₁)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d₂)))))

lemma sublatticePairMeasure_def (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    sublatticePairMeasure d₁ d₂ A =
      matrixTransposeActionMeasure A
        (Measure.map (splitEuclideanEquiv d₁ d₂).symm
          ((diracComb (Set.range (zLatticeVec (d := d₁)))).prod
            (volume : Measure (EuclideanSpace ℝ (Fin d₂))))) := rfl

/-- `sublatticePairMeasure d₁ d₂ A` equals
`matrixTransposeActionMeasure A (sublatticePairMeasure d₁ d₂ 1)`. -/
theorem sublatticePairMeasure_eq_matrixTransposeActionMeasure_one
    (d₁ d₂ : ℕ) (A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ) :
    sublatticePairMeasure d₁ d₂ A =
      matrixTransposeActionMeasure A (sublatticePairMeasure d₁ d₂ 1) := by
  simp [sublatticePairMeasure_def]

/-- When $\det A \neq 0$, the dual sublattice $\mathcal{T}^*$ equals
$A^{-\mathsf{T}}(\mathbb{Z}^{d_1} \times \mathbb{R}^{d_2})$. -/
theorem dualSublatticeSet_eq_image (d₁ d₂ : ℕ)
    {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ} (hA : A.det ≠ 0) :
    dualSublatticeSet d₁ d₂ A =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) ''
        {y | (splitEuclideanEquiv d₁ d₂ y).1 ∈ Set.range (zLatticeVec (d := d₁))} := by
  ext γ
  simp only [dualSublatticeSet_def, sublatticeTileSet_def, Set.mem_ofPred_eq]
  rw [Set.forall_mem_image]
  simp only [Set.mem_image]
  simp_rw [inner_toEuclideanCLM_right A γ]
  let y := Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ γ
  constructor
  · intro hall
    refine ⟨y, ?_, toEuclideanCLM_inv_transpose_apply hA γ⟩
    have hcoord : ∀ i : Fin d₁, ∃ m : ℤ, ((splitEuclideanEquiv d₁ d₂ y).1 i) = (m : ℝ) := by
      intro i
      let x := (splitEuclideanEquiv d₁ d₂).symm (EuclideanSpace.single i (1 : ℝ), 0)
      have hx1 : (splitEuclideanEquiv d₁ d₂ x).1 = zLatticeVec (Pi.single i (1 : ℤ)) := by
        ext j; rw [splitEuclideanEquiv_apply_fst, splitEuclideanEquiv_symm_apply_castAdd,
          zLatticeVec_single_one]
      have hx2 : (splitEuclideanEquiv d₁ d₂ x).2 = 0 := by
        ext j
        rw [splitEuclideanEquiv_apply_snd, splitEuclideanEquiv_symm_apply_natAdd, PiLp.zero_apply]
      obtain ⟨m, hm⟩ := hall ⟨⟨Pi.single i (1 : ℤ), hx1.symm⟩, hx2⟩
      refine ⟨m, ?_⟩
      rw [inner_splitEuclideanEquiv, hx2, inner_zero_right, add_zero, hx1, zLatticeVec_single_one,
        EuclideanSpace.inner_single_right] at hm
      simpa [y] using hm
    choose n hn using hcoord
    exact ⟨n, by ext i; rw [zLatticeVec_apply, hn i]⟩
  · rintro ⟨w, ⟨n, hnw⟩, rfl⟩ x ⟨⟨k, hkx⟩, hx2⟩
    rw [toEuclideanCLM_transpose_inv_apply hA, inner_splitEuclideanEquiv, hx2, inner_zero_right,
      add_zero, ← hnw, ← hkx]
    refine ⟨∑ i : Fin d₁, n i * k i, ?_⟩
    simp [PiLp.inner_apply, zLatticeVec_apply, mul_comm]

/-- When $\det A \neq 0$, `sublatticePairMeasure d₁ d₂ A` is supported on
`dualSublatticeSet d₁ d₂ A` (its complement has measure zero). -/
theorem sublatticePairMeasure_compl_dualSublatticeSet (d₁ d₂ : ℕ)
    {A : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ} (hA : A.det ≠ 0) :
    sublatticePairMeasure d₁ d₂ A (dualSublatticeSet d₁ d₂ A)ᶜ = 0 := by
  let Λ₀ : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
    {y | (splitEuclideanEquiv d₁ d₂ y).1 ∈ Set.range (zLatticeVec (d := d₁))}
  have hΛ₀_meas : MeasurableSet Λ₀ :=
    (Set.countable_range _).measurableSet.preimage
      (continuous_fst.comp (splitEuclideanEquiv d₁ d₂).continuous).measurable
  let e := splitEuclideanMeasurableEquiv d₁ d₂
  have hμ₀_compl : (Measure.map (splitEuclideanEquiv d₁ d₂).symm
      ((diracComb (Set.range (zLatticeVec (d := d₁)))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d₂))))) Λ₀ᶜ = 0 := by
    rw [show Measure.map (splitEuclideanEquiv d₁ d₂).symm _ = Measure.map e.symm _ from rfl,
      Measure.map_apply e.symm.measurable (MeasurableSet.compl hΛ₀_meas),
      show e.symm ⁻¹' Λ₀ᶜ = (Set.range (zLatticeVec (d := d₁)))ᶜ ×ˢ Set.univ by
        ext ⟨u, v⟩; simp [e, splitEuclideanMeasurableEquiv, Λ₀], Measure.prod_prod]
    have hcomb0 : diracComb (Set.range (zLatticeVec (d := d₁)))
        (Set.range (zLatticeVec (d := d₁)))ᶜ = 0 := by
      rw [diracComb_def, Measure.map_apply measurable_subtypeVal
        (MeasurableSet.compl (Set.countable_range _).measurableSet),
        show (Subtype.val : Set.range (zLatticeVec (d := d₁)) →
          EuclideanSpace ℝ (Fin d₁)) ⁻¹' (Set.range (zLatticeVec (d := d₁)))ᶜ = ∅ by
          ext ⟨_, hx⟩; simp, measure_empty]
    rw [hcomb0, zero_mul]
  rw [dualSublatticeSet_eq_image d₁ d₂ hA, sublatticePairMeasure_def]
  exact matrixTransposeActionMeasure_compl_image_eq_zero hA hΛ₀_meas hμ₀_compl

end SublatticeDefs

/-! ### 3. General linear invariance of whole-space tiling and spectral pair measures -/

section LinearInvariance

variable {d : ℕ}

private lemma image_cle_vadd_eq (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    L t +ᵥ (L '' Ω) = L '' (t +ᵥ Ω) := by
  ext y; obtain ⟨x, rfl⟩ := L.surjective y
  simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hxz⟩ ↦ ⟨t + z, ⟨z, hz, rfl⟩, by rw [map_add, hxz]⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, hxz⟩ ↦ ⟨L z, ⟨z, hz, rfl⟩, by rw [← map_add, L.injective hxz]⟩⟩

private lemma measure_image_cle_eq_zero_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (L '' s) = 0 ↔ volume s = 0 := by
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    L.toLinearEquiv.isUnit_det'.ne_zero
  rw [Measure.addHaar_image_continuousLinearEquiv, mul_eq_zero]
  simp [(ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne']

private lemma tilesSpaceBy_image_cle_of_tilesSpaceBy
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {Ω T : Set (EuclideanSpace ℝ (Fin d))} (h : TilesSpaceBy Ω T) :
    TilesSpaceBy (L '' Ω) (L '' T) := by
  rw [tilesSpaceBy_iff_sdiff_null] at h ⊢
  refine ⟨L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr h.1, h.2.1.image L, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
    rw [image_cle_vadd_eq, image_cle_vadd_eq, ← Set.image_inter L.injective,
      measure_image_cle_eq_zero_iff]
    exact h.2.2.1 t₁ ht₁ t₂ ht₂ fun heq ↦ hne (congrArg L heq)
  · have huniv : Set.univ \ ⋃ u ∈ L '' T, u +ᵥ (L '' Ω) =
        L '' (Set.univ \ ⋃ t ∈ T, t +ᵥ Ω) := by
      ext y; obtain ⟨x, rfl⟩ := L.surjective y
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop, Set.mem_image]
      refine ⟨fun hnot ↦ ⟨x, fun ⟨t, ht, hxt⟩ ↦ hnot ⟨L t, ⟨t, ht, rfl⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [image_cle_vadd_eq]; exact Set.mem_image_of_mem L hxt
      · rintro ⟨z, hz, hzx⟩ ⟨_, ⟨t, ht, rfl⟩, hmem⟩
        rw [← L.injective hzx, image_cle_vadd_eq] at hmem
        exact hz ⟨t, ht, (L.injective.mem_set_image).mp hmem⟩
    rw [huniv, measure_image_cle_eq_zero_iff]; exact h.2.2.2

/-- Whole-space tiling is invariant under every continuous linear automorphism `L`. -/
theorem tilesSpaceBy_image_continuousLinearEquiv_iff
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) :
    TilesSpaceBy (L '' Ω) (L '' T) ↔ TilesSpaceBy Ω T :=
  ⟨fun h ↦ by simpa [Set.image_image] using tilesSpaceBy_image_cle_of_tilesSpaceBy L.symm h,
    tilesSpaceBy_image_cle_of_tilesSpaceBy L⟩

private lemma fourier_indicator_image_cle_comp
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((L '' Ω).indicator f) ξ =
      |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| •
        𝓕 (Ω.indicator (f ∘ L))
          (ContinuousLinearMap.adjoint
            (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ξ) := by
  have hind : (L '' Ω).indicator f = (Ω.indicator (f ∘ L)) ∘ L.symm := by
    ext y; by_cases hy : y ∈ L '' Ω
    · obtain ⟨x, hx, rfl⟩ := hy; simp [hx]
    · have hny : L.symm y ∉ Ω := fun hm ↦ hy ⟨L.symm y, hm, L.apply_symm_apply y⟩; simp [hy, hny]
  have hdet_s : LinearMap.det
      ((L.symm : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)).toLinearEquiv :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      (LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))⁻¹ :=
    LinearEquiv.det_coe_symm L.toLinearEquiv
  rw [hind, L.symm.fourier_comp]
  change _ = _ • 𝓕 (Ω.indicator (f ∘ L))
    (ContinuousLinearMap.adjoint
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ξ)
  have hsymm : (L.symm.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
  rw [hsymm, hdet_s, abs_inv, inv_inv]

private lemma measurePreserving_cle_smul
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving L
      (ENNReal.ofReal
        |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| • volume)
      volume := by
  let c := |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    L.toLinearEquiv.isUnit_det'.ne_zero
  have hc_pos : 0 < c := abs_pos.mpr hdet
  refine ⟨L.continuous.measurable, ?_⟩
  rw [Measure.map_smul _ L.continuous.aemeasurable,
    show (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    smul_smul, abs_inv, ← ENNReal.ofReal_mul hc_pos.le,
    mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_smul]

private lemma ae_of_ae_matrixAction {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d) → Prop}
    (hP : ∀ᵐ ξ ∂(matrixTransposeActionMeasure A μ), P ξ) :
    ∀ᵐ η ∂μ, P (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ η) := by
  have hc_pos : 0 < |(Aᵀ)⁻¹.det| := abs_pos.mpr (inv_transpose_det_ne_zero hA)
  let M_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹
  have hqmp : QuasiMeasurePreserving M_clm μ (μ.map M_clm) :=
    ⟨M_clm.continuous.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
  exact hqmp.ae ((ae_smul_measure_iff (ENNReal.ofReal_pos.mpr hc_pos).ne').mp hP)

private lemma ae_matrixAction_of_ae {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {P : EuclideanSpace ℝ (Fin d) → Prop}
    (hP : ∀ᵐ η ∂μ, P (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ η)) :
    ∀ᵐ ξ ∂(matrixTransposeActionMeasure A μ), P ξ := by
  have hc_pos : 0 < |(Aᵀ)⁻¹.det| := abs_pos.mpr (inv_transpose_det_ne_zero hA)
  let M_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹
  let S_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ
  have hinv_map : (μ.map M_clm).map S_clm = μ := by
    rw [Measure.map_map S_clm.continuous.measurable M_clm.continuous.measurable,
      show (S_clm ∘ M_clm : EuclideanSpace ℝ (Fin d) → _) = id from
        funext (toEuclideanCLM_transpose_inv_apply hA), Measure.map_id]
  have hqmp : QuasiMeasurePreserving S_clm (μ.map M_clm) μ :=
    ⟨S_clm.continuous.aemeasurable, Measure.absolutelyContinuous_of_le hinv_map.le⟩
  have hmap : ∀ᵐ ξ ∂(μ.map M_clm), P ξ := by
    filter_upwards [hqmp.ae hP] with ξ hξ
    rwa [show M_clm (S_clm ξ) = ξ from toEuclideanCLM_inv_transpose_apply hA ξ] at hξ
  exact (ae_smul_measure_iff (ENNReal.ofReal_pos.mpr hc_pos).ne').mpr hmap

private def matrixActionLpEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Lp ℂ 2 (matrixTransposeActionMeasure A μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let c : ℝ := |(Aᵀ)⁻¹.det|
  have hc_pos : 0 < c := abs_pos.mpr (inv_transpose_det_ne_zero hA)
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  let M := (Aᵀ)⁻¹.toEuclideanCLE (inv_transpose_det_ne_zero hA)
  let emb := M.toHomeomorph.measurableEmbedding
  have hM_pt : ∀ x, Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ x = M x := fun x ↦ by simp [M]
  have hM_map : Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ = μ.map M.toHomeomorph := by
    congr 1; ext x; simp [M]
  let s : ℝ := c.sqrt
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne'
  have hfwd : ∀ u : Lp ℂ 2 (matrixTransposeActionMeasure A μ),
      MemLp (fun η ↦ (s : ℂ) * (u : _ → ℂ) (M η)) 2 μ := fun u ↦ by
    have hu' : MemLp (u : _ → ℂ) 2 (ENNReal.ofReal c • μ.map M.toHomeomorph) := by
      rw [← hM_map, ← matrixTransposeActionMeasure_def]; exact Lp.memLp u
    exact (emb.memLp_map_measure_iff.mp
      ((memLp_smul_measure_iff hc_ne ENNReal.ofReal_ne_top).mp hu')).const_mul (s : ℂ)
  have hinv : ∀ v : Lp ℂ 2 μ,
      MemLp (fun ξ ↦ (s : ℂ)⁻¹ * (v : _ → ℂ) (M.symm ξ)) 2
        (matrixTransposeActionMeasure A μ) := fun v ↦ by
    have hv' : MemLp ((fun ξ ↦ (v : _ → ℂ) (M.symm ξ)) ∘ M.toHomeomorph) 2 μ := by
      simpa [Function.comp_def] using Lp.memLp v
    have hm := ((emb.memLp_map_measure_iff.mpr hv').const_mul (s : ℂ)⁻¹).smul_measure
      (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
    rwa [← hM_map, ← matrixTransposeActionMeasure_def] at hm
  let L : Lp ℂ 2 (matrixTransposeActionMeasure A μ) ≃ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun u ↦ (hfwd u).toLp _
      map_add' := fun u₁ u₂ ↦ by
        rw [← MemLp.toLp_add]; apply MemLp.toLp_congr
        filter_upwards [ae_of_ae_matrixAction hA (Lp.coeFn_add u₁ u₂)] with η hη
        rw [hM_pt] at hη; simp only [Pi.add_apply] at hη ⊢; rw [hη, mul_add]
      map_smul' := fun z u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; apply MemLp.toLp_congr
        filter_upwards [ae_of_ae_matrixAction hA (Lp.coeFn_smul z u)] with η hη
        rw [hM_pt] at hη; simp only [Pi.smul_apply, smul_eq_mul] at hη ⊢; rw [hη]; ring
      invFun := fun v ↦ (hinv v).toLp _
      left_inv := fun u ↦ Lp.ext <| ae_matrixAction_of_ae hA <| by
        filter_upwards [ae_of_ae_matrixAction hA ((hinv _).coeFn_toLp), (hfwd u).coeFn_toLp]
          with η h₁ h₂
        rw [hM_pt] at h₁ ⊢
        have h₂' : ((hfwd u).toLp _ : _ → ℂ) (M.symm (M η)) =
            (s : ℂ) * (u : _ → ℂ) (M (M.symm (M η))) := by rw [M.symm_apply_apply]; exact h₂
        rw [h₁, h₂', M.symm_apply_apply, inv_mul_cancel_left₀ hs_ne]
      right_inv := fun v ↦ Lp.ext <| by
        filter_upwards [(hfwd _).coeFn_toLp, ae_of_ae_matrixAction hA ((hinv v).coeFn_toLp)]
          with η h₁ h₂
        rw [hM_pt] at h₂
        have h₂' : ((hinv v).toLp _ : _ → ℂ) (M η) = (s : ℂ)⁻¹ * (v : _ → ℂ) (M.symm (M η)) := h₂
        rw [h₁, h₂', M.symm_apply_apply, mul_inv_cancel_left₀ hs_ne] }
  refine L.isometryOfInner fun u₁ u₂ ↦ ?_
  have h1 : ∫ η, ⟪(u₁ : _ → ℂ) (M η), (u₂ : _ → ℂ) (M η)⟫_ℂ ∂μ =
      ∫ ξ, ⟪(u₁ : _ → ℂ) ξ, (u₂ : _ → ℂ) ξ⟫_ℂ ∂(μ.map M.toHomeomorph) :=
    (emb.integral_map (fun ξ ↦ ⟪(u₁ : _ → ℂ) ξ, (u₂ : _ → ℂ) ξ⟫_ℂ)).symm
  have h2 : ∫ ξ, ⟪(u₁ : _ → ℂ) ξ, (u₂ : _ → ℂ) ξ⟫_ℂ ∂(matrixTransposeActionMeasure A μ) =
      c * ∫ ξ, ⟪(u₁ : _ → ℂ) ξ, (u₂ : _ → ℂ) ξ⟫_ℂ ∂(μ.map M.toHomeomorph) := by
    have hsm := integral_smul_measure
      (f := fun ξ ↦ ⟪(u₁ : _ → ℂ) ξ, (u₂ : _ → ℂ) ξ⟫_ℂ) (c := ENNReal.ofReal c)
      (μ := μ.map M.toHomeomorph)
    rw [ENNReal.toReal_ofReal hc_pos.le, Complex.real_smul] at hsm
    convert hsm using 2
    rw [matrixTransposeActionMeasure_def, hM_map]
  have h_rhs : ∫ ξ, ⟪(u₁ : _ → ℂ) ξ, (u₂ : _ → ℂ) ξ⟫_ℂ ∂(matrixTransposeActionMeasure A μ) =
      c * ∫ η, ⟪(u₁ : _ → ℂ) (M η), (u₂ : _ → ℂ) (M η)⟫_ℂ ∂μ := by rw [h2, h1]
  rw [L2.inner_def, L2.inner_def, h_rhs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(hfwd u₁).coeFn_toLp, (hfwd u₂).coeFn_toLp] with η h₁ h₂
  change ⟪((hfwd u₁).toLp _ : _ → ℂ) η, ((hfwd u₂).toLp _ : _ → ℂ) η⟫_ℂ = _
  rw [h₁, h₂, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : (s : ℂ) * (s : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos.le]
  calc (s : ℂ) * (u₂ : _ → ℂ) (M η) * ((s : ℂ) * star ((u₁ : _ → ℂ) (M η)))
      = ((s : ℂ) * (s : ℂ)) * ((u₂ : _ → ℂ) (M η) * star ((u₁ : _ → ℂ) (M η))) := by ring
    _ = (c : ℂ) * ((u₂ : _ → ℂ) (M η) * star ((u₁ : _ → ℂ) (M η))) := by rw [hsq]

private lemma coeFn_matrixActionLpEquiv {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (u : Lp ℂ 2 (matrixTransposeActionMeasure A μ)) :
    (matrixActionLpEquiv hA μ u : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      fun η ↦ ((|(Aᵀ)⁻¹.det|.sqrt : ℝ) : ℂ) *
        (u : EuclideanSpace ℝ (Fin d) → ℂ) (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹ η) := by
  let c : ℝ := |(Aᵀ)⁻¹.det|
  have hc_pos : 0 < c := abs_pos.mpr (inv_transpose_det_ne_zero hA)
  have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  let M := (Aᵀ)⁻¹.toEuclideanCLE (inv_transpose_det_ne_zero hA)
  have hM_map : Measure.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹) μ = μ.map M.toHomeomorph := by
    congr 1; ext x; simp [M]
  have hu' : MemLp (u : _ → ℂ) 2 (ENNReal.ofReal c • μ.map M.toHomeomorph) := by
    rw [← hM_map, ← matrixTransposeActionMeasure_def]; exact Lp.memLp u
  have hmem : MemLp (fun η ↦ (c.sqrt : ℂ) * (u : _ → ℂ) (M η)) 2 μ :=
    (M.toHomeomorph.measurableEmbedding.memLp_map_measure_iff.mp
      ((memLp_smul_measure_iff hc_ne ENNReal.ofReal_ne_top).mp hu')).const_mul (c.sqrt : ℂ)
  refine hmem.coeFn_toLp.trans (ae_of_all μ fun η ↦ ?_); simp [M, c]

/-- Invertible linear change-of-variables invariance of `HasSpectralPairMeasure`:
$(A \Omega, A^{\mathsf{T}} \mu)$ is a spectral pair if and only if $(\Omega, \mu)$ is. -/
theorem hasSpectralPairMeasure_image_matrix_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    HasSpectralPairMeasure (Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω)
        (matrixTransposeActionMeasure A μ) ↔
      HasSpectralPairMeasure Ω μ := by
  let L := A.toEuclideanCLE hA
  have hL_img : Matrix.toEuclideanCLM (𝕜 := ℝ) A '' Ω = L '' Ω := by ext x; simp [L]
  let a : ℝ := |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))|
  have ha_eq : a = |A.det| := by simp [a, L]
  have ha_pos : 0 < a := ha_eq ▸ abs_pos.mpr hA
  let c : ℝ := |(Aᵀ)⁻¹.det|
  have hc_pos : 0 < c := abs_pos.mpr (inv_transpose_det_ne_zero hA)
  have hc_eq : c = a⁻¹ := by
    dsimp only [c]; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose,
      abs_inv, ha_eq]
  have hca : c * a = 1 := by rw [hc_eq, inv_mul_cancel₀ ha_pos.ne']
  have hmpL_res := (measurePreserving_cle_smul L).restrict_image_emb
    L.toHomeomorph.measurableEmbedding Ω
  have hloc_iff : IsLocallyFiniteMeasure (matrixTransposeActionMeasure A μ) ↔
      IsLocallyFiniteMeasure μ :=
    ⟨fun _ ↦ inferInstance, fun _ ↦ isLocallyFiniteMeasure_matrixTransposeActionMeasure hA μ⟩
  have hmeas_iff : MeasurableSet (L '' Ω) ↔ MeasurableSet Ω :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image
  rw [hL_img, hasSpectralPairMeasure_iff, hasSpectralPairMeasure_iff, hmeas_iff, hloc_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  let M_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ)⁻¹
  have hfour_rel : ∀ (f : EuclideanSpace ℝ (Fin d) → ℂ) (η : EuclideanSpace ℝ (Fin d)),
      𝓕 ((L '' Ω).indicator f) (M_clm η) = (a : ℂ) * 𝓕 (Ω.indicator (f ∘ L)) η := fun f η ↦ by
    rw [fourier_indicator_image_cle_comp L Ω f, Matrix.coe_toEuclideanCLE,
      Matrix.toEuclideanCLM_adjoint, toEuclideanCLM_transpose_inv_apply hA, Complex.real_smul]
  have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
  have hcond_eq : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      (IntegrableOn f (L '' Ω) volume ∧ MemLp f 2 (volume.restrict (L '' Ω))) ↔
        (IntegrableOn (f ∘ L) Ω volume ∧ MemLp (f ∘ L) 2 (volume.restrict Ω)) := fun f ↦ by
    rw [IntegrableOn, IntegrableOn,
      ← (hmpL_res.integrable_comp_emb L.toHomeomorph.measurableEmbedding), ← hmpL_res.map_eq,
      show Measure.map L ((ENNReal.ofReal a • volume).restrict Ω) =
        Measure.map L.toHomeomorph ((ENNReal.ofReal a • volume).restrict Ω) from rfl,
      L.toHomeomorph.measurableEmbedding.memLp_map_measure_iff, Measure.restrict_smul]
    exact and_congr (integrable_smul_measure_iff ha_ne ENNReal.ofReal_ne_top)
      (memLp_smul_measure_iff ha_ne ENNReal.ofReal_ne_top)
  have hnorm_dom : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      ∫ x in L '' Ω, ‖f x‖ ^ 2 ∂volume = a * ∫ x in Ω, ‖(f ∘ L) x‖ ^ 2 ∂volume := fun f ↦ by
    rw [← hmpL_res.integral_comp L.toHomeomorph.measurableEmbedding (fun x ↦ ‖f x‖ ^ 2),
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ha_pos.le, smul_eq_mul]
    rfl
  let M_cle := (Aᵀ)⁻¹.toEuclideanCLE (inv_transpose_det_ne_zero hA)
  have hM_cle_eq : (M_clm : EuclideanSpace ℝ (Fin d) → _) = M_cle.toHomeomorph := by
    ext x; simp [M_clm, M_cle]
  have hnorm_freq : ∀ f : EuclideanSpace ℝ (Fin d) → ℂ,
      (MemLp (𝓕 ((L '' Ω).indicator f)) 2 (matrixTransposeActionMeasure A μ) ↔
        MemLp (𝓕 (Ω.indicator (f ∘ L))) 2 μ) ∧
      (∫ ξ, ‖𝓕 ((L '' Ω).indicator f) ξ‖ ^ 2 ∂matrixTransposeActionMeasure A μ =
        a * ∫ η, ‖𝓕 (Ω.indicator (f ∘ L)) η‖ ^ 2 ∂μ) := fun f ↦ by
    have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hcomp_eq : (𝓕 ((L '' Ω).indicator f) ∘ M_cle.toHomeomorph) =
        fun η ↦ (a : ℂ) * 𝓕 (Ω.indicator (f ∘ L)) η := by
      ext η; change 𝓕 ((L '' Ω).indicator f) (M_cle.toHomeomorph η) = _
      rw [← hM_cle_eq]; exact hfour_rel f η
    refine ⟨?_, ?_⟩
    · rw [matrixTransposeActionMeasure_def, hM_cle_eq,
        memLp_smul_measure_iff hc_ne ENNReal.ofReal_ne_top,
        M_cle.toHomeomorph.measurableEmbedding.memLp_map_measure_iff, hcomp_eq]
      refine ⟨fun h ↦ (h.const_mul ((a : ℂ)⁻¹)).ae_eq (ae_of_all μ fun η ↦ ?_),
        fun h ↦ h.const_mul (a : ℂ)⟩
      simp [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha_pos.ne')]
    · rw [matrixTransposeActionMeasure_def, hM_cle_eq, integral_smul_measure,
        ENNReal.toReal_ofReal hc_pos.le,
        M_cle.toHomeomorph.measurableEmbedding.integral_map, smul_eq_mul]
      simp_rw [← hM_cle_eq, hfour_rel f, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ha_pos.le, mul_pow]
      rw [integral_const_mul, sq, ← mul_assoc, ← mul_assoc, hca, one_mul]
  let U := matrixActionLpEquiv hA μ
  have hsa : c.sqrt * a = a.sqrt := by
    rw [show c = a⁻¹ from hc_eq, Real.sqrt_inv, inv_mul_eq_div,
      div_eq_iff (Real.sqrt_pos.mpr ha_pos).ne', Real.mul_self_sqrt ha_pos.le]
  have hU_mem : ∀ u : Lp ℂ 2 (matrixTransposeActionMeasure A μ),
      (∃ f : EuclideanSpace ℝ (Fin d) → ℂ,
        IntegrableOn f (L '' Ω) volume ∧ MemLp f 2 (volume.restrict (L '' Ω)) ∧
        (u : _ → ℂ) =ᵐ[matrixTransposeActionMeasure A μ] 𝓕 ((L '' Ω).indicator f)) ↔
      (∃ g : EuclideanSpace ℝ (Fin d) → ℂ,
        IntegrableOn g Ω volume ∧ MemLp g 2 (volume.restrict Ω) ∧
        (U u : _ → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator g)) := fun u ↦ by
    constructor
    · rintro ⟨f, hf₁, hf₂, hu⟩
      obtain ⟨hg₁, hg₂⟩ := (hcond_eq f).mp ⟨hf₁, hf₂⟩
      refine ⟨(a.sqrt : ℂ) • (f ∘ L), hg₁.smul _, hg₂.const_smul _, ?_⟩
      filter_upwards [coeFn_matrixActionLpEquiv hA μ u, ae_of_ae_matrixAction hA hu] with η hUη hη
      have hind_sm : Ω.indicator ((a.sqrt : ℂ) • (f ∘ L)) =
          (a.sqrt : ℂ) • Ω.indicator (f ∘ L) := by
        ext x; by_cases hx : x ∈ Ω <;> simp [hx]
      rw [hUη, hη, hfour_rel f η, hind_sm, Real.fourier_const_smul, Pi.smul_apply,
        smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsa]
    · rintro ⟨g, hg₁, hg₂, hUg⟩
      let f : EuclideanSpace ℝ (Fin d) → ℂ := ((a.sqrt : ℂ)⁻¹) • (g ∘ L.symm)
      have hfL : f ∘ L = ((a.sqrt : ℂ)⁻¹) • g := by ext x; simp [f]
      obtain ⟨hf₁, hf₂⟩ := (hcond_eq f).mpr ⟨hfL ▸ hg₁.smul _, hfL ▸ hg₂.const_smul _⟩
      refine ⟨f, hf₁, hf₂, ae_matrixAction_of_ae hA ?_⟩
      filter_upwards [coeFn_matrixActionLpEquiv hA μ u, hUg] with η hUη hη
      have hind_sm : Ω.indicator (((a.sqrt : ℂ)⁻¹) • g) =
          ((a.sqrt : ℂ)⁻¹) • Ω.indicator g := by
        ext x; by_cases hx : x ∈ Ω <;> simp [hx]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc_pos).ne') <| by
        rw [← hUη, hη, hfour_rel f η, hfL, hind_sm, Real.fourier_const_smul,
          Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hsa,
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne')]
  refine and_congr ⟨fun h g hg₁ hg₂ ↦ ?_, fun h f hf₁ hf₂ ↦ ?_⟩ ?_
  · let f : EuclideanSpace ℝ (Fin d) → ℂ := g ∘ L.symm
    have hfL : f ∘ L = g := by ext x; simp [f]
    obtain ⟨hf₁, hf₂⟩ := (hcond_eq f).mpr ⟨hfL ▸ hg₁, hfL ▸ hg₂⟩
    obtain ⟨hmem, heq⟩ := h f hf₁ hf₂
    have hmem' : MemLp (𝓕 (Ω.indicator (f ∘ L))) 2 μ := (hnorm_freq f).1.mp hmem
    rw [hfL] at hmem'
    have heq' := (hnorm_freq f).2
    rw [hfL, heq, hnorm_dom f, hfL] at heq'
    exact ⟨hmem', (mul_left_cancel₀ ha_pos.ne' heq').symm⟩
  · obtain ⟨hg₁, hg₂⟩ := (hcond_eq f).mp ⟨hf₁, hf₂⟩
    obtain ⟨hmem, heq⟩ := h (f ∘ L) hg₁ hg₂
    exact ⟨(hnorm_freq f).1.mpr hmem, by rw [(hnorm_freq f).2, hnorm_dom f, heq]⟩
  · let S₁ : Set (Lp ℂ 2 (matrixTransposeActionMeasure A μ)) :=
      {u | ∃ f : EuclideanSpace ℝ (Fin d) → ℂ, IntegrableOn f (L '' Ω) volume ∧
        MemLp f 2 (volume.restrict (L '' Ω)) ∧
        (u : _ → ℂ) =ᵐ[matrixTransposeActionMeasure A μ] 𝓕 ((L '' Ω).indicator f)}
    let S₂ : Set (Lp ℂ 2 μ) :=
      {v | ∃ g : EuclideanSpace ℝ (Fin d) → ℂ, IntegrableOn g Ω volume ∧
        MemLp g 2 (volume.restrict Ω) ∧ (v : _ → ℂ) =ᵐ[μ] 𝓕 (Ω.indicator g)}
    have himg : U.toHomeomorph '' S₁ = S₂ := by
      ext v; simp only [Set.mem_image, S₁, S₂, Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, hUv⟩ ↦ hUv ▸ (hU_mem u).mp hu,
        fun hv ↦ ⟨U.symm v, (hU_mem (U.symm v)).mpr (by simpa using hv), U.apply_symm_apply v⟩⟩
    change Dense S₁ ↔ Dense S₂
    rw [U.toHomeomorph.isInducing.dense_iff, ← U.toHomeomorph.surjective.forall, himg]; rfl

end LinearInvariance

end MeasureTheory
