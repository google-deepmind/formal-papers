module

public import PaperLib.Analysis.LiebThirring.DensityMatrix
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt

import PaperLib.Analysis.PositiveTrace
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Multi-Spin Fermionic One-Body Density Matrices and Spectral Square Roots

Extension of `PaperLib.Analysis.LiebThirring.DensityMatrix` to `q`-component spin-position
Hilbert spaces `L²(E × Fin q; ℂ)` equipped with `spinMeasure E q = volume.prod Measure.count`,
including spin slicing and embedding operators, spatial multipliers and indicator projections,
spin-summed one-body density and non-relativistic kinetic energy `tr((1/2) p² γ)`, `W^{1,2}`
spectral decomposition, admissible fermionic 1-pdm predicates, and spectral square-root expansions
for `γ.posSqrt` and `(γ ∘L (1 - γ)).posSqrt`.

## Main declarations

* Spin-position measure space: `LiebThirring.SpinSpace`, `LiebThirring.spinMeasure`,
  `LiebThirring.instSigmaFiniteSpinMeasure`, `LiebThirring.lintegral_spinMeasure`,
  `LiebThirring.lintegral_spinMeasure_eq_lintegral_sum`, `LiebThirring.integral_spinMeasure`,
  `LiebThirring.integral_spinMeasure_eq_integral_sum`.
* Spin slicing and embedding operators: `LiebThirring.spinSliceCLM`, `LiebThirring.spinEmbedCLM`,
  `LiebThirring.coeFn_spinSliceCLM`, `LiebThirring.coeFn_spinEmbedCLM`,
  `LiebThirring.spinSliceCLM_comp_spinEmbedCLM_self`,
  `LiebThirring.spinSliceCLM_comp_spinEmbedCLM_of_ne`,
  `LiebThirring.sum_spinEmbedCLM_comp_spinSliceCLM`, `LiebThirring.adjoint_spinSliceCLM`,
  `LiebThirring.adjoint_spinEmbedCLM`, `LiebThirring.inner_eq_sum_spinSliceCLM`,
  `LiebThirring.norm_sq_eq_sum_spinSliceCLM`.
* Spatial multipliers and indicator projections: `LiebThirring.spinSpatialMulCLM`,
  `LiebThirring.spinSpatialIndicatorCLM`, `LiebThirring.coeFn_spinSpatialIndicatorCLM`,
  `LiebThirring.isSelfAdjoint_spinSpatialIndicatorCLM`,
  `LiebThirring.spinSpatialIndicatorCLM_comp_self`,
  `LiebThirring.norm_spinSpatialIndicatorCLM_le_one`.
* Spin-summed one-body density and kinetic energy: `LiebThirring.spinDiagonalBlock`,
  `LiebThirring.nuclearENorm_eq_sum_spinDiagonalBlock`, `LiebThirring.spinOneBodyDensity`,
  `LiebThirring.integral_spinOneBodyDensity_eq_nuclearENorm`,
  `LiebThirring.spinOneBodyDensity_ae_eq_tsum_of_spectral`,
  `LiebThirring.spinKineticEnergyENorm`, `LiebThirring.spinKineticEnergy`,
  `LiebThirring.exists_w12_spin_spectral_decomposition`.
* Admissible fermionic 1-pdm predicates and witness: `LiebThirring.IsAdmissibleDensityMatrix`,
  `LiebThirring.IsParticleBoundedDensityMatrix`,
  `LiebThirring.exists_admissibleDensityMatrix_pos_kineticEnergy`.
* Spectral square-root expansions on a Hilbert space: `LiebThirring.comp_one_sub_nonneg`,
  `LiebThirring.nuclearENorm_comp_one_sub_le`, `LiebThirring.isHilbertSchmidt_of_nonneg_traceClass`,
  `LiebThirring.isHilbertSchmidt_posSqrt_of_traceClass`,
  `LiebThirring.isHilbertSchmidt_posSqrt_comp_one_sub`, `LiebThirring.hasSum_posSqrt_apply`,
  `LiebThirring.hasSum_posSqrt_mul_one_sub_apply`.

## References

* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace InnerProduct ComplexConjugate

namespace LiebThirring

/-! ### 1. Spin-position space and product counting measure -/

section SpinMeasure

/-- The `q`-component spin-position configuration space `E × Fin q`. -/
abbrev SpinSpace (E : Type*) (q : ℕ) : Type _ := E × Fin q

/-- Product of the ambient measure `volume` on `E` with counting measure on `Fin q`. -/
def spinMeasure (E : Type*) [MeasureSpace E] (q : ℕ) : Measure (SpinSpace E q) :=
  (volume : Measure E).prod Measure.count

/-- Definitional unfolding of `spinMeasure`. -/
theorem spinMeasure_def (E : Type*) [MeasureSpace E] (q : ℕ) :
    spinMeasure E q = (volume : Measure E).prod Measure.count := by
  unfold spinMeasure; rfl

/-- `spinMeasure E q` is `σ`-finite whenever `volume : Measure E` is `σ`-finite. -/
instance instSigmaFiniteSpinMeasure {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (q : ℕ) : SigmaFinite (spinMeasure E q) := by
  unfold spinMeasure; infer_instance

/-- Tonelli decomposition of the Lebesgue integral on `spinMeasure E q` as a finite spin sum of
spatial integrals. -/
theorem lintegral_spinMeasure {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] {q : ℕ} (f : SpinSpace E q → ℝ≥0∞)
    (hf : AEMeasurable f (spinMeasure E q)) :
    ∫⁻ x, f x ∂spinMeasure E q = ∑ σ : Fin q, ∫⁻ r : E, f (r, σ) := by
  rw [spinMeasure_def, lintegral_prod_symm f hf, lintegral_count, tsum_fintype]

/-- Swapped Tonelli decomposition of the Lebesgue integral on `spinMeasure E q` integrating the
pointwise spin sum over `E`. -/
theorem lintegral_spinMeasure_eq_lintegral_sum {E : Type*} [MeasureSpace E]
    {q : ℕ} (f : SpinSpace E q → ℝ≥0∞) (hf : AEMeasurable f (spinMeasure E q)) :
    ∫⁻ x, f x ∂spinMeasure E q = ∫⁻ r : E, ∑ σ : Fin q, f (r, σ) := by
  rw [spinMeasure_def, lintegral_prod f hf]
  refine lintegral_congr fun r ↦ ?_
  rw [lintegral_count, tsum_fintype]

/-- Fubini decomposition of the Bochner integral on `spinMeasure E q` as a finite spin sum of
spatial Bochner integrals. -/
theorem integral_spinMeasure {E F : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {q : ℕ} (f : SpinSpace E q → F) (hf : Integrable f (spinMeasure E q)) :
    ∫ x, f x ∂spinMeasure E q = ∑ σ : Fin q, ∫ r : E, f (r, σ) := by
  rw [spinMeasure_def, integral_prod_symm f hf, integral_count]

/-- Swapped Fubini decomposition of the Bochner integral on `spinMeasure E q`. -/
theorem integral_spinMeasure_eq_integral_sum {E F : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {q : ℕ} (f : SpinSpace E q → F) (hf : Integrable f (spinMeasure E q)) :
    ∫ x, f x ∂spinMeasure E q = ∫ r : E, ∑ σ : Fin q, f (r, σ) := by
  rw [spinMeasure_def, integral_prod f hf]
  exact integral_congr_ae (.of_forall fun r ↦ integral_count fun σ ↦ f (r, σ))

private theorem quasiMeasurePreserving_spinMk {E : Type*} [MeasureSpace E]
    {q : ℕ} (σ : Fin q) :
    QuasiMeasurePreserving (fun r : E ↦ (r, σ)) volume (spinMeasure E q) where
  aemeasurable := measurable_prodMk_right.aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [Measure.map_apply measurable_prodMk_right hs]
    have hsub : ((fun r : E ↦ (r, σ)) ⁻¹' s) ×ˢ ({σ} : Set (Fin q)) ⊆ s := by
      rintro ⟨r, τ⟩ ⟨hr, hτ⟩
      dsimp only at hr hτ
      rw [mem_singleton_iff.mp hτ]; exact hr
    have hle : spinMeasure E q (((fun r : E ↦ (r, σ)) ⁻¹' s) ×ˢ ({σ} : Set (Fin q))) ≤
        spinMeasure E q s := measure_mono hsub
    rw [h0, spinMeasure_def, Measure.prod_prod, Measure.count_singleton, mul_one,
      nonpos_iff_eq_zero] at hle
    exact hle

private theorem ae_spinMeasure_iff {E : Type*} [MeasureSpace E]
    {q : ℕ} {P : SpinSpace E q → Prop} :
    (∀ᵐ x ∂spinMeasure E q, P x) ↔ ∀ σ : Fin q, ∀ᵐ r ∂(volume : Measure E), P (r, σ) := by
  constructor
  · intro h σ
    have hae := Measure.ae_ae_of_ae_prod (μ := (volume : Measure E)) (ν := Measure.count) h
    exact hae.mono fun r hr ↦ (Measure.ae_count_iff.mp hr) σ
  · intro h
    rw [ae_iff]
    let N : Fin q → Set E := fun σ ↦ toMeasurable volume {r : E | ¬ P (r, σ)}
    have hN_null (σ : Fin q) : volume (N σ) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.mp (h σ)
    have hsub : {x : SpinSpace E q | ¬ P x} ⊆ ⋃ σ : Fin q, N σ ×ˢ ({σ} : Set (Fin q)) := by
      rintro ⟨r, σ⟩ hx
      exact mem_iUnion.mpr ⟨σ, subset_toMeasurable volume _ hx, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun σ ↦ ?_)
    rw [spinMeasure_def, Measure.prod_prod, hN_null σ, zero_mul]

end SpinMeasure

/-! ### 2. Spin-component slicing and embedding operators -/

section SpinL2

private lemma integral_norm_sq_eq_norm_sq_lp_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℂ 2 μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = ‖g‖ ^ 2 := by
  have hre : ‖g‖ ^ 2 = RCLike.re ⟪g, g⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) g).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (g x)).symm)

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℂ 2 μ) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖g‖ ^ 2) := by
  rw [← integral_norm_sq_eq_norm_sq_lp_measure g,
    ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)] {q : ℕ}

private lemma spinSlice_memLp (σ : Fin q) (ψ : Lp ℂ 2 (spinMeasure E q)) :
    MemLp (fun r : E ↦ ψ (r, σ)) 2 (volume : Measure E) := by
  have hm : AEStronglyMeasurable (fun r : E ↦ ψ (r, σ)) volume :=
    (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving (quasiMeasurePreserving_spinMk σ)
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
  have hle : (∫⁻ r : E, ENNReal.ofReal (‖ψ (r, σ)‖ ^ 2)) ≤
      ∫⁻ x, ‖ψ x‖ₑ ^ 2 ∂spinMeasure E q := by
    have hconv : (fun r : E ↦ ENNReal.ofReal (‖ψ (r, σ)‖ ^ 2)) = fun r : E ↦ ‖ψ (r, σ)‖ₑ ^ 2 := by
      ext r; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hconv, lintegral_spinMeasure (fun x ↦ ‖ψ x‖ₑ ^ 2)
      ((Lp.aestronglyMeasurable ψ).eNorm.pow_const 2)]
    exact Finset.single_le_sum (f := fun τ ↦ ∫⁻ r : E, ‖ψ (r, τ)‖ₑ ^ 2)
      (fun _ _ ↦ zero_le) (Finset.mem_univ σ)
  rw [lintegral_enorm_sq_eq_ofReal_norm_sq_measure ψ] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Continuous `ℂ`-linear operator extracting the `σ`-th spin component
`ψ ↦ (x ↦ ψ (x, σ))` from `L²(E × Fin q; ℂ)` into `L²(E; ℂ)`. -/
def spinSliceCLM (σ : Fin q) :
    Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (spinSlice_memLp σ ψ).toLp (fun r ↦ ψ (r, σ))
      map_add' := fun ψ φ ↦ Lp.ext <| by
        filter_upwards [(spinSlice_memLp σ (ψ + φ)).coeFn_toLp,
          Lp.coeFn_add ((spinSlice_memLp σ ψ).toLp _) ((spinSlice_memLp σ φ).toLp _),
          (spinSlice_memLp σ ψ).coeFn_toLp, (spinSlice_memLp σ φ).coeFn_toLp,
          ae_spinMeasure_iff.mp (Lp.coeFn_add ψ φ) σ] with r h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c ψ ↦ Lp.ext <| by
        filter_upwards [(spinSlice_memLp σ (c • ψ)).coeFn_toLp,
          Lp.coeFn_smul c ((spinSlice_memLp σ ψ).toLp _),
          (spinSlice_memLp σ ψ).coeFn_toLp,
          ae_spinMeasure_iff.mp (Lp.coeFn_smul c ψ) σ] with r h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1 fun ψ ↦ by
      rw [one_mul]
      change ‖(spinSlice_memLp σ ψ).toLp (fun r ↦ ψ (r, σ))‖ ≤ ‖ψ‖
      have hsq : ENNReal.ofReal (‖(spinSlice_memLp σ ψ).toLp (fun r ↦ ψ (r, σ))‖ ^ 2) ≤
          ENNReal.ofReal (‖ψ‖ ^ 2) := by
        rw [← lintegral_enorm_sq_eq_ofReal_norm_sq_measure,
          ← lintegral_enorm_sq_eq_ofReal_norm_sq_measure ψ,
          lintegral_congr_ae (((spinSlice_memLp σ ψ).coeFn_toLp).mono fun r hr ↦ by rw [hr]),
          lintegral_spinMeasure (fun x ↦ ‖ψ x‖ₑ ^ 2)
            ((Lp.aestronglyMeasurable ψ).eNorm.pow_const 2)]
        exact Finset.single_le_sum (f := fun τ ↦ ∫⁻ r : E, ‖ψ (r, τ)‖ₑ ^ 2)
          (fun _ _ ↦ zero_le) (Finset.mem_univ σ)
      rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Almost-everywhere evaluation of `spinSliceCLM σ ψ`. -/
theorem coeFn_spinSliceCLM (σ : Fin q) (ψ : Lp ℂ 2 (spinMeasure E q)) :
    (spinSliceCLM σ ψ : E → ℂ) =ᵐ[volume] fun x ↦ ψ (x, σ) :=
  (spinSlice_memLp σ ψ).coeFn_toLp

/-- The operator norm of `spinSliceCLM σ` is at most `1`. -/
theorem norm_spinSliceCLM_le_one (σ : Fin q) :
    ‖spinSliceCLM (E := E) (q := q) σ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul]
  have hsq : ENNReal.ofReal (‖spinSliceCLM σ ψ‖ ^ 2) ≤ ENNReal.ofReal (‖ψ‖ ^ 2) := by
    rw [← lintegral_enorm_sq_eq_ofReal_norm_sq_measure,
      ← lintegral_enorm_sq_eq_ofReal_norm_sq_measure ψ,
      lintegral_congr_ae ((coeFn_spinSliceCLM σ ψ).mono fun r hr ↦ by rw [hr]),
      lintegral_spinMeasure (fun x ↦ ‖ψ x‖ₑ ^ 2)
        ((Lp.aestronglyMeasurable ψ).eNorm.pow_const 2)]
    exact Finset.single_le_sum (f := fun τ ↦ ∫⁻ r : E, ‖ψ (r, τ)‖ₑ ^ 2)
      (fun _ _ ↦ zero_le) (Finset.mem_univ σ)
  rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma spinEmbed_memLp (σ : Fin q) (f : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun x : SpinSpace E q ↦ if x.2 = σ then f x.1 else 0) 2 (spinMeasure E q) := by
  have heq : (fun x : SpinSpace E q ↦ if x.2 = σ then f x.1 else 0) =
      (Set.univ ×ˢ ({σ} : Set (Fin q))).indicator (fun x : SpinSpace E q ↦ f x.1) := by
    ext ⟨r, τ⟩; by_cases h : τ = σ <;> simp [h]
  have hm : AEStronglyMeasurable (fun x : SpinSpace E q ↦ if x.2 = σ then f x.1 else 0)
      (spinMeasure E q) := by
    rw [heq, spinMeasure_def]
    exact ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := Measure.count))).indicator
        (MeasurableSet.univ.prod (measurableSet_singleton σ))
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨hm.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
  have hconv : (fun x : SpinSpace E q ↦
      ENNReal.ofReal (‖(if x.2 = σ then f x.1 else 0 : ℂ)‖ ^ 2)) =
      fun x : SpinSpace E q ↦ ‖(if x.2 = σ then f x.1 else 0 : ℂ)‖ₑ ^ 2 := by
    ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hconv, lintegral_spinMeasure _ (hm.eNorm.pow_const 2), Finset.sum_eq_single σ]
  · simp only [↓reduceIte]
    rw [lintegral_enorm_sq_eq_ofReal_norm_sq_measure f]
    exact ENNReal.ofReal_lt_top
  · intro τ _ hτ; simp [hτ]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- Isometric `ℂ`-linear embedding of `L²(E; ℂ)` into the `σ`-th spin channel of
`L²(E × Fin q; ℂ)`. -/
def spinEmbedCLM (σ : Fin q) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (spinMeasure E q) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (spinEmbed_memLp σ f).toLp (fun x : SpinSpace E q ↦ if x.2 = σ then f x.1 else 0)
      map_add' := fun f g ↦ Lp.ext <| ae_spinMeasure_iff.mpr fun τ ↦ by
        filter_upwards [ae_spinMeasure_iff.mp (spinEmbed_memLp σ (f + g)).coeFn_toLp τ,
          ae_spinMeasure_iff.mp (Lp.coeFn_add ((spinEmbed_memLp σ f).toLp _)
            ((spinEmbed_memLp σ g).toLp _)) τ,
          ae_spinMeasure_iff.mp (spinEmbed_memLp σ f).coeFn_toLp τ,
          ae_spinMeasure_iff.mp (spinEmbed_memLp σ g).coeFn_toLp τ,
          Lp.coeFn_add f g] with r h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hτ : τ = σ
        · simp only [hτ, ↓reduceIte]; rw [h5, Pi.add_apply]
        · simp [hτ]
      map_smul' := fun c f ↦ Lp.ext <| ae_spinMeasure_iff.mpr fun τ ↦ by
        filter_upwards [ae_spinMeasure_iff.mp (spinEmbed_memLp σ (c • f)).coeFn_toLp τ,
          ae_spinMeasure_iff.mp (Lp.coeFn_smul c ((spinEmbed_memLp σ f).toLp _)) τ,
          ae_spinMeasure_iff.mp (spinEmbed_memLp σ f).coeFn_toLp τ,
          Lp.coeFn_smul c f] with r h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hτ : τ = σ
        · simp only [hτ, ↓reduceIte]; rw [h4, Pi.smul_apply]
        · simp [hτ] }
    1 fun f ↦ by
      rw [one_mul]
      change ‖(spinEmbed_memLp σ f).toLp
        (fun x : SpinSpace E q ↦ if x.2 = σ then f x.1 else 0)‖ ≤ ‖f‖
      have hsq : ENNReal.ofReal
          (‖(spinEmbed_memLp σ f).toLp
            (fun x : SpinSpace E q ↦ if x.2 = σ then f x.1 else 0)‖ ^ 2) =
          ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [← lintegral_enorm_sq_eq_ofReal_norm_sq_measure,
          lintegral_congr_ae (((spinEmbed_memLp σ f).coeFn_toLp).mono fun x hx ↦ by rw [hx]),
          lintegral_spinMeasure _ (((spinEmbed_memLp σ f).aestronglyMeasurable).eNorm.pow_const 2),
          Finset.sum_eq_single σ]
        · simp only [↓reduceIte]; exact lintegral_enorm_sq_eq_ofReal_norm_sq_measure f
        · intro τ _ hτ; simp [hτ]
        · intro h; exact absurd (Finset.mem_univ σ) h
      have hle := hsq.le
      rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hle
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Almost-everywhere evaluation of `spinEmbedCLM σ f`. -/
theorem coeFn_spinEmbedCLM (σ : Fin q) (f : Lp ℂ 2 (volume : Measure E)) :
    (spinEmbedCLM σ f : SpinSpace E q → ℂ) =ᵐ[spinMeasure E q]
      fun x ↦ if x.2 = σ then f x.1 else 0 :=
  (spinEmbed_memLp σ f).coeFn_toLp

/-- Slicing `spinEmbedCLM σ f` in the same spin channel recovers `f`. -/
@[simp, grind =]
theorem spinSliceCLM_spinEmbedCLM_self (σ : Fin q) (f : Lp ℂ 2 (volume : Measure E)) :
    spinSliceCLM σ (spinEmbedCLM σ f) = f :=
  Lp.ext <| by
    filter_upwards [coeFn_spinSliceCLM σ (spinEmbedCLM σ f),
      ae_spinMeasure_iff.mp (coeFn_spinEmbedCLM σ f) σ] with r h1 h2
    rw [h1, h2]; simp

/-- Operator-composition form of `spinSliceCLM_spinEmbedCLM_self`. -/
@[simp, grind =]
theorem spinSliceCLM_comp_spinEmbedCLM_self (σ : Fin q) :
    spinSliceCLM (E := E) (q := q) σ ∘L spinEmbedCLM σ = 1 :=
  ContinuousLinearMap.ext fun f ↦ spinSliceCLM_spinEmbedCLM_self σ f

/-- Slicing `spinEmbedCLM τ f` in a distinct spin channel `σ ≠ τ` gives `0`. -/
theorem spinSliceCLM_spinEmbedCLM_of_ne {σ τ : Fin q} (h : σ ≠ τ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    spinSliceCLM σ (spinEmbedCLM τ f) = 0 :=
  Lp.ext <| by
    filter_upwards [coeFn_spinSliceCLM σ (spinEmbedCLM τ f),
      ae_spinMeasure_iff.mp (coeFn_spinEmbedCLM τ f) σ,
      Lp.coeFn_zero ℂ 2 (volume : Measure E)] with r h1 h2 h0
    rw [h1, h2, h0, Pi.zero_apply]; simp [h]

/-- Operator-composition form of `spinSliceCLM_spinEmbedCLM_of_ne`. -/
theorem spinSliceCLM_comp_spinEmbedCLM_of_ne {σ τ : Fin q} (h : σ ≠ τ) :
    spinSliceCLM (E := E) (q := q) σ ∘L spinEmbedCLM τ = 0 :=
  ContinuousLinearMap.ext fun f ↦ spinSliceCLM_spinEmbedCLM_of_ne h f

/-- Decomposition of the `L²(E × Fin q; ℂ)` inner product across spin slices. -/
theorem inner_eq_sum_spinSliceCLM (ψ φ : Lp ℂ 2 (spinMeasure E q)) :
    ⟪ψ, φ⟫_ℂ = ∑ σ : Fin q, ⟪spinSliceCLM σ ψ, spinSliceCLM σ φ⟫_ℂ := by
  rw [L2.inner_def, integral_spinMeasure _ (L2.integrable_inner ψ φ)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spinSliceCLM σ ψ, coeFn_spinSliceCLM σ φ] with r hψ hφ
  rw [hψ, hφ]

/-- Decomposition of the squared `L²(E × Fin q; ℂ)` norm across spin slices. -/
theorem norm_sq_eq_sum_spinSliceCLM (ψ : Lp ℂ 2 (spinMeasure E q)) :
    ‖ψ‖ ^ 2 = ∑ σ : Fin q, ‖spinSliceCLM σ ψ‖ ^ 2 := by
  have h := congrArg RCLike.re (inner_eq_sum_spinSliceCLM ψ ψ)
  simpa only [inner_self_eq_norm_sq, map_sum] using h

/-- `spinEmbedCLM σ` is an isometry: `‖spinEmbedCLM σ f‖ = ‖f‖`. -/
@[simp, grind =]
theorem norm_spinEmbedCLM_apply (σ : Fin q) (f : Lp ℂ 2 (volume : Measure E)) :
    ‖spinEmbedCLM σ f‖ = ‖f‖ := by
  have hsq : ‖spinEmbedCLM σ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_sum_spinSliceCLM, Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ; rw [spinSliceCLM_spinEmbedCLM_of_ne hτ]; simp
    · intro h; exact absurd (Finset.mem_univ σ) h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The operator norm of `spinEmbedCLM σ` is at most `1`. -/
theorem norm_spinEmbedCLM_le_one (σ : Fin q) :
    ‖spinEmbedCLM (E := E) (q := q) σ‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun f ↦ by simp

/-- The Hilbert-space adjoint of `spinSliceCLM σ` is `spinEmbedCLM σ`. -/
@[simp]
theorem adjoint_spinSliceCLM (σ : Fin q) :
    (spinSliceCLM (E := E) (q := q) σ)† = spinEmbedCLM σ := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun ψ ↦ ?_
  rw [adjoint_inner_left, inner_eq_sum_spinSliceCLM, Finset.sum_eq_single σ]
  · rw [spinSliceCLM_spinEmbedCLM_self]
  · intro τ _ hτ; rw [spinSliceCLM_spinEmbedCLM_of_ne hτ, inner_zero_left]
  · intro h; exact absurd (Finset.mem_univ σ) h

/-- The Hilbert-space adjoint of `spinEmbedCLM σ` is `spinSliceCLM σ`. -/
@[simp]
theorem adjoint_spinEmbedCLM (σ : Fin q) :
    (spinEmbedCLM (E := E) (q := q) σ)† = spinSliceCLM σ := by
  rw [← adjoint_spinSliceCLM, adjoint_adjoint]

/-- Resolution of the identity on `L²(E × Fin q; ℂ)` by spin-channel projections. -/
@[simp]
theorem sum_spinEmbedCLM_comp_spinSliceCLM :
    ∑ σ : Fin q, (spinEmbedCLM (E := E) (q := q) σ ∘L spinSliceCLM σ) = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [sum_apply, sum_inner, one_apply_eq_self, inner_eq_sum_spinSliceCLM]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [comp_apply, ← adjoint_spinSliceCLM, adjoint_inner_left]

end SpinL2

/-! ### 3. Spatial multipliers and spatial indicator projections -/

section SpinSpatialMul

variable {E : Type*} [MeasureSpace E] {q : ℕ}

private lemma spinSpatialMul_memLp {g : E → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (ψ : Lp ℂ 2 (spinMeasure E q)) :
    MemLp (fun x : SpinSpace E q ↦ (g x.1 : ℂ) * ψ x) 2 (spinMeasure E q) := by
  let C : ℝ := max M 0
  have hm : AEStronglyMeasurable (fun x : SpinSpace E q ↦ (g x.1 : ℂ) * ψ x) (spinMeasure E q) :=
    ((Complex.continuous_ofReal.measurable.comp (hg.comp measurable_fst)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable ψ)
  refine MemLp.mono' ((Lp.memLp ψ).norm.const_mul C) hm (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hM x.1).trans (le_max_left M 0)) (norm_nonneg _)

/-- Bounded spatial real-multiplier operator `ψ ↦ (x ↦ g x.1 * ψ x)` on `L²(E × Fin q; ℂ)`. -/
def spinSpatialMulCLM (g : E → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ (spinSpatialMul_memLp hg hM ψ).toLp (fun x ↦ (g x.1 : ℂ) * ψ x)
      map_add' := fun ψ φ ↦ Lp.ext <| by
        filter_upwards [(spinSpatialMul_memLp hg hM (ψ + φ)).coeFn_toLp,
          Lp.coeFn_add ((spinSpatialMul_memLp hg hM ψ).toLp _)
            ((spinSpatialMul_memLp hg hM φ).toLp _),
          (spinSpatialMul_memLp hg hM ψ).coeFn_toLp,
          (spinSpatialMul_memLp hg hM φ).coeFn_toLp,
          Lp.coeFn_add ψ φ] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c ψ ↦ Lp.ext <| by
        filter_upwards [(spinSpatialMul_memLp hg hM (c • ψ)).coeFn_toLp,
          Lp.coeFn_smul c ((spinSpatialMul_memLp hg hM ψ).toLp _),
          (spinSpatialMul_memLp hg hM ψ).coeFn_toLp,
          Lp.coeFn_smul c ψ] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    (max M 0) fun ψ ↦ by
      let C : ℝ := max M 0
      have hC : 0 ≤ C := le_max_right M 0
      change ‖(spinSpatialMul_memLp hg hM ψ).toLp (fun x ↦ (g x.1 : ℂ) * ψ x)‖ ≤ C * ‖ψ‖
      have hle : ‖(spinSpatialMul_memLp hg hM ψ).toLp (fun x ↦ (g x.1 : ℂ) * ψ x)‖ ≤
          ‖(C : ℂ) • ψ‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [(spinSpatialMul_memLp hg hM ψ).coeFn_toLp,
          Lp.coeFn_smul (C : ℂ) ψ] with x hx1 hx2
        rw [hx1, hx2, Pi.smul_apply, norm_mul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right ((hM x.1).trans (le_max_left M 0)) (norm_nonneg _)
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] using hle

/-- Almost-everywhere evaluation of `spinSpatialMulCLM`. -/
theorem coeFn_spinSpatialMulCLM (g : E → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M)
    (ψ : Lp ℂ 2 (spinMeasure E q)) :
    (spinSpatialMulCLM g hg M hM ψ : SpinSpace E q → ℂ) =ᵐ[spinMeasure E q]
      fun x ↦ (g x.1 : ℂ) * ψ x :=
  (spinSpatialMul_memLp hg hM ψ).coeFn_toLp

/-- Every real spatial multiplier `spinSpatialMulCLM` is self-adjoint. -/
theorem isSelfAdjoint_spinSpatialMulCLM (g : E → ℝ) (hg : Measurable g) (M : ℝ)
    (hM : ∀ x, |g x| ≤ M) :
    IsSelfAdjoint (spinSpatialMulCLM (E := E) (q := q) g hg M hM) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  simp only [coe_coe]
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spinSpatialMulCLM g hg M hM ψ,
    coeFn_spinSpatialMulCLM g hg M hM φ] with x hψ hφ
  rw [hψ, hφ]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Spatial indicator projection `ψ ↦ (x ↦ s.indicator (fun _ ↦ ψ x) x.1)` on `L²(E × Fin q; ℂ)`.
-/
def spinSpatialIndicatorCLM (s : Set E) (hs : MeasurableSet s) :
    Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q) :=
  spinSpatialMulCLM (s.indicator 1) (measurable_const.indicator hs) 1 fun x ↦ by
    by_cases hx : x ∈ s <;> simp [hx]

/-- Almost-everywhere evaluation of `spinSpatialIndicatorCLM s hs ψ` via `Set.indicator`. -/
theorem coeFn_spinSpatialIndicatorCLM (s : Set E) (hs : MeasurableSet s)
    (ψ : Lp ℂ 2 (spinMeasure E q)) :
    (spinSpatialIndicatorCLM s hs ψ : SpinSpace E q → ℂ) =ᵐ[spinMeasure E q]
      fun x ↦ s.indicator (fun _ ↦ ψ x) x.1 := by
  unfold spinSpatialIndicatorCLM
  filter_upwards [coeFn_spinSpatialMulCLM (s.indicator 1) (measurable_const.indicator hs) 1
    (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]) ψ] with x hx
  rw [hx]
  by_cases hxs : x.1 ∈ s <;> simp [hxs]

/-- `ite`-form almost-everywhere evaluation of `spinSpatialIndicatorCLM s hs ψ`. -/
theorem coeFn_spinSpatialIndicatorCLM_ite (s : Set E) [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (ψ : Lp ℂ 2 (spinMeasure E q)) :
    (spinSpatialIndicatorCLM s hs ψ : SpinSpace E q → ℂ) =ᵐ[spinMeasure E q]
      fun x ↦ if x.1 ∈ s then ψ x else 0 := by
  filter_upwards [coeFn_spinSpatialIndicatorCLM s hs ψ] with x hx
  rw [hx]
  by_cases hxs : x.1 ∈ s <;> simp [hxs]

/-- `spinSpatialIndicatorCLM s hs` is self-adjoint. -/
theorem isSelfAdjoint_spinSpatialIndicatorCLM (s : Set E) (hs : MeasurableSet s) :
    IsSelfAdjoint (spinSpatialIndicatorCLM (q := q) s hs) :=
  isSelfAdjoint_spinSpatialMulCLM _ _ _ _

/-- The adjoint of `spinSpatialIndicatorCLM s hs` is itself. -/
@[simp]
theorem adjoint_spinSpatialIndicatorCLM (s : Set E) (hs : MeasurableSet s) :
    (spinSpatialIndicatorCLM (q := q) s hs)† = spinSpatialIndicatorCLM s hs :=
  (isSelfAdjoint_spinSpatialIndicatorCLM s hs).adjoint_eq

/-- `spinSpatialIndicatorCLM s hs` is idempotent. -/
@[simp]
theorem spinSpatialIndicatorCLM_comp_self (s : Set E) (hs : MeasurableSet s) :
    spinSpatialIndicatorCLM (q := q) s hs ∘L spinSpatialIndicatorCLM s hs =
      spinSpatialIndicatorCLM s hs :=
  ContinuousLinearMap.ext fun ψ ↦ Lp.ext <| by
    filter_upwards [coeFn_spinSpatialIndicatorCLM s hs (spinSpatialIndicatorCLM s hs ψ),
      coeFn_spinSpatialIndicatorCLM s hs ψ] with x hx1 hx2
    rw [comp_apply, hx1]
    by_cases hxs : x.1 ∈ s <;> simp [hxs, hx2]

/-- `spinSpatialIndicatorCLM s hs` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_spinSpatialIndicatorCLM (s : Set E) (hs : MeasurableSet s) :
    IsStarProjection (spinSpatialIndicatorCLM (q := q) s hs) :=
  isStarProjection_iff'.mpr
    ⟨spinSpatialIndicatorCLM_comp_self s hs, adjoint_spinSpatialIndicatorCLM s hs⟩

/-- The operator norm of `spinSpatialIndicatorCLM s hs` is at most `1`. -/
theorem norm_spinSpatialIndicatorCLM_le_one (s : Set E) (hs : MeasurableSet s) :
    ‖spinSpatialIndicatorCLM (q := q) s hs‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_spinSpatialIndicatorCLM s hs ψ] with x hx
  rw [hx]
  by_cases hxs : x.1 ∈ s <;> simp [hxs]

end SpinSpatialMul

/-! ### 4. Spin-summed one-body density and non-relativistic kinetic energy -/

section SpinDensity

private lemma ennreal_sum_tsum {α : Type*} (s : Finset α) (f : α → ℕ → ℝ≥0∞) :
    (∑ a ∈ s, ∑' n : ℕ, f a n) = ∑' n : ℕ, ∑ a ∈ s, f a n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ih, ← _root_.tsum_add]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℕ}

/-- The `(σ, σ)` diagonal spatial block `spinSliceCLM σ ∘L γ ∘L spinEmbedCLM σ` of an operator `γ`
on `L²(E × Fin q; ℂ)`. -/
def spinDiagonalBlock (σ : Fin q)
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  spinSliceCLM σ ∘L γ ∘L spinEmbedCLM σ

/-- Definitional unfolding of `spinDiagonalBlock`. -/
theorem spinDiagonalBlock_def (σ : Fin q)
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    spinDiagonalBlock σ γ = spinSliceCLM σ ∘L γ ∘L spinEmbedCLM σ := by
  unfold spinDiagonalBlock; rfl

/-- `spinDiagonalBlock σ` maps `0` to `0`. -/
@[simp, grind =]
theorem spinDiagonalBlock_zero (σ : Fin q) :
    spinDiagonalBlock (E := E) (q := q) σ 0 = 0 := by
  ext f; simp [spinDiagonalBlock_def]

/-- `spinDiagonalBlock σ` preserves operator positivity. -/
theorem spinDiagonalBlock_nonneg (σ : Fin q)
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)} (hγ : 0 ≤ γ) :
    0 ≤ spinDiagonalBlock σ γ := by
  rw [spinDiagonalBlock_def, ← adjoint_spinEmbedCLM, nonneg_iff_isPositive, ← comp_assoc]
  exact (nonneg_iff_isPositive.mp hγ).adjoint_conj (spinEmbedCLM σ)

/-- Each diagonal spin block has nuclear gauge bounded by `γ.nuclearENorm`. -/
theorem nuclearENorm_spinDiagonalBlock_le (σ : Fin q)
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    (spinDiagonalBlock σ γ).nuclearENorm ≤ γ.nuclearENorm := by
  have hs : ‖spinSliceCLM (E := E) (q := q) σ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (norm_spinSliceCLM_le_one σ)
  have he : ‖spinEmbedCLM (E := E) (q := q) σ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (norm_spinEmbedCLM_le_one σ)
  calc (spinDiagonalBlock σ γ).nuclearENorm
      ≤ ‖spinSliceCLM (E := E) (q := q) σ‖ₑ * γ.nuclearENorm *
          ‖spinEmbedCLM (E := E) (q := q) σ‖ₑ := by
        rw [spinDiagonalBlock_def]; exact nuclearENorm_comp_comp_le _ _ _
    _ ≤ 1 * γ.nuclearENorm * 1 := by gcongr
    _ = γ.nuclearENorm := by simp

private def l2SpatialIndicatorCLM {A : Set E} (hA : MeasurableSet A) :
    Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  spinDiagonalBlock (0 : Fin 1) (spinSpatialIndicatorCLM (q := 1) A hA)

private lemma adjoint_l2SpatialIndicatorCLM {A : Set E} (hA : MeasurableSet A) :
    (l2SpatialIndicatorCLM hA)† = l2SpatialIndicatorCLM hA := by
  simp [l2SpatialIndicatorCLM, spinDiagonalBlock_def, adjoint_comp, comp_assoc]

private lemma enorm_sq_l2SpatialIndicatorCLM {A : Set E} (hA : MeasurableSet A)
    (g : Lp ℂ 2 (volume : Measure E)) :
    ‖l2SpatialIndicatorCLM hA g‖ₑ ^ 2 = ∫⁻ x in A, ‖g x‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← lintegral_enorm_sq_eq_ofReal_norm_sq_measure (l2SpatialIndicatorCLM hA g),
    ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  have h1 := coeFn_spinSliceCLM (0 : Fin 1)
    (spinSpatialIndicatorCLM (q := 1) A hA (spinEmbedCLM (0 : Fin 1) g))
  have h2 := ae_spinMeasure_iff.mp (coeFn_spinSpatialIndicatorCLM (q := 1) A hA
    (spinEmbedCLM (0 : Fin 1) g)) (0 : Fin 1)
  have h3 := ae_spinMeasure_iff.mp (coeFn_spinEmbedCLM (0 : Fin 1) g) (0 : Fin 1)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [l2SpatialIndicatorCLM, spinDiagonalBlock, comp_apply]
  rw [hx1, hx2]
  by_cases hxA : x ∈ A <;> simp [hxA, hx3]

/-- Master Parseval identity for positive operators: any sequence `(ψ, lam)` (not necessarily
orthogonal) reproducing the quadratic form of `γ₀` reproduces `∑' n, ofReal (lam n) * ‖B† (ψ n)‖ₑ²`
for every bounded operator `B`. -/
private theorem tsum_ofReal_mul_enorm_sq_adjoint_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {γ₀ : H →L[ℂ] H} {ψ : ℕ → H} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n)
    (hquad : ∀ f : H, HasSum (fun n ↦ lam n * ‖⟪ψ n, f⟫_ℂ‖ ^ 2) (⟪f, γ₀ f⟫_ℂ).re)
    {ι : Type*} (b : HilbertBasis ι ℂ H) (B : H →L[ℂ] H) :
    (∑' n : ℕ, ENNReal.ofReal (lam n) * ‖(B†) (ψ n)‖ₑ ^ 2) =
      ∑' i : ι, ENNReal.ofReal (⟪B (b i), γ₀ (B (b i))⟫_ℂ).re := by
  have hcol (i : ι) :
      ENNReal.ofReal (⟪B (b i), γ₀ (B (b i))⟫_ℂ).re =
        ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖⟪b i, (B†) (ψ n)⟫_ℂ‖ₑ ^ 2 := by
    rw [← (hquad (B (b i))).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (hlam_nn n) (sq_nonneg _))
        (hquad (B (b i))).summable]
    refine tsum_congr fun n ↦ ?_
    have hnorm_eq : ‖⟪ψ n, B (b i)⟫_ℂ‖ = ‖⟪b i, (B†) (ψ n)⟫_ℂ‖ := by
      rw [← adjoint_inner_left B (b i) (ψ n), ← inner_conj_symm (b i), RCLike.norm_conj]
    rw [hnorm_eq, ENNReal.ofReal_mul (hlam_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hcol]
  rw [_root_.tsum_comm]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.tsum_mul_left, b.tsum_eNorm_inner_sq ((B†) (ψ n))]

/-- Non-orthogonal rank-one decomposition formula for `oneBodyDensity`: if `(ψ, lam)` (without
orthogonality or normalization assumptions) reproduces `f ↦ (⟪f, γ₀ f⟫_ℂ).re`, then
`ENNReal.ofReal (oneBodyDensity γ₀ x) = ∑' n, ENNReal.ofReal (lam n) * ‖ψ n x‖ₑ²` a.e. -/
private theorem ofReal_oneBodyDensity_ae_eq_tsum_of_quadratic
    {γ₀ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    (hγ₀_pos : 0 ≤ γ₀) (hγ₀_tr : γ₀.nuclearENorm ≠ ∞)
    {ψ : ℕ → Lp ℂ 2 (volume : Measure E)} {lam : ℕ → ℝ}
    (hlam_nn : ∀ n, 0 ≤ lam n)
    (hquad : ∀ f, HasSum (fun n ↦ lam n * ‖⟪ψ n, f⟫_ℂ‖ ^ 2) (⟪f, γ₀ f⟫_ℂ).re) :
    (fun x : E ↦ ENNReal.ofReal (oneBodyDensity γ₀ x)) =ᵐ[volume]
      fun x : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖ψ n x‖ₑ ^ 2 := by
  obtain ⟨φ, μ, hμ_nn, hφ_norm, -, hφ_orth, -, -, -, hφ_quad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ₀_pos hγ₀_tr
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
  have hm_lhs : AEMeasurable (fun x : E ↦ ENNReal.ofReal (oneBodyDensity γ₀ x)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (integrable_oneBodyDensity hγ₀_pos hγ₀_tr).aestronglyMeasurable.aemeasurable
  have hm_rhs : AEMeasurable (fun x : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖ψ n x‖ₑ ^ 2)
      volume :=
    AEMeasurable.tsum fun n ↦ ((Lp.aestronglyMeasurable (ψ n)).eNorm.pow_const 2).const_mul _
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ hm_lhs hm_rhs fun A hA _ ↦ ?_
  have hlhs : (∫⁻ x in A, ENNReal.ofReal (oneBodyDensity γ₀ x)) =
      ∑' m : ℕ, ENNReal.ofReal (μ m) * ∫⁻ x in A, ‖φ m x‖ₑ ^ 2 := by
    rw [← lintegral_indicator hA]
    have heq : A.indicator (fun x : E ↦ ENNReal.ofReal (oneBodyDensity γ₀ x)) =
        fun x : E ↦ A.indicator (fun _ : E ↦ (1 : ℝ≥0∞)) x *
          ENNReal.ofReal (oneBodyDensity γ₀ x) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [heq, lintegral_mul_oneBodyDensity_eq_tsum hγ₀_pos hγ₀_tr hμ_nn hφ_norm hφ_orth hφ_quad
      (measurable_const.indicator hA).aemeasurable]
    refine tsum_congr fun m ↦ ?_
    congr 1
    rw [← lintegral_indicator hA]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have hrhs : (∫⁻ x in A, ∑' n : ℕ, ENNReal.ofReal (lam n) * ‖ψ n x‖ₑ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (lam n) * ∫⁻ x in A, ‖ψ n x‖ₑ ^ 2 := by
    rw [lintegral_tsum fun n ↦
      (((Lp.aestronglyMeasurable (ψ n)).restrict.eNorm.pow_const 2).const_mul _)]
    exact tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h1 := (tsum_ofReal_mul_enorm_sq_adjoint_eq hμ_nn hφ_quad b (l2SpatialIndicatorCLM hA)).trans
    (tsum_ofReal_mul_enorm_sq_adjoint_eq hlam_nn hquad b (l2SpatialIndicatorCLM hA)).symm
  simp_rw [adjoint_l2SpatialIndicatorCLM hA, enorm_sq_l2SpatialIndicatorCLM hA] at h1
  rw [hlhs, hrhs, h1]

private lemma spinDiagonalBlock_hasSum_quadratic (σ : Fin q)
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    {ξ : ℕ → Lp ℂ 2 (spinMeasure E q)} {lam : ℕ → ℝ}
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    (f : Lp ℂ 2 (volume : Measure E)) :
    HasSum (fun n ↦ lam n * ‖⟪spinSliceCLM σ (ξ n), f⟫_ℂ‖ ^ 2)
      (⟪f, spinDiagonalBlock σ γ f⟫_ℂ).re := by
  have hinner : ⟪f, spinDiagonalBlock σ γ f⟫_ℂ =
      ⟪spinEmbedCLM σ f, γ (spinEmbedCLM σ f)⟫_ℂ := by
    rw [spinDiagonalBlock_def, comp_apply, comp_apply, ← adjoint_spinEmbedCLM,
      adjoint_inner_right]
  rw [hinner]
  refine (hquad (spinEmbedCLM σ f)).congr_fun fun n ↦ ?_
  rw [← adjoint_spinSliceCLM, adjoint_inner_right]

/-- **Spin-block trace decomposition.** For any positive trace-class operator `γ` on
`L²(E × Fin q; ℂ)`, `γ.nuclearENorm = ∑ σ : Fin q, (spinDiagonalBlock σ γ).nuclearENorm`. -/
theorem nuclearENorm_eq_sum_spinDiagonalBlock
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    γ.nuclearENorm = ∑ σ : Fin q, (spinDiagonalBlock σ γ).nuclearENorm := by
  obtain ⟨ξ, lam, hlam_nn, hξ_norm, -, -, hlam_sum, hlam_tsum, -, hquad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  have hblock_eq (σ : Fin q) :
      (spinDiagonalBlock σ γ).nuclearENorm =
        ∑' n : ℕ, ENNReal.ofReal (lam n * ‖spinSliceCLM σ (ξ n)‖ ^ 2) := by
    have hb_pos := spinDiagonalBlock_nonneg σ hγ_pos
    have hb_tr : (spinDiagonalBlock σ γ).nuclearENorm ≠ ∞ :=
      ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
    obtain ⟨φ, μ, hμ_nn, hφ_norm, -, -, hμ_sum, hμ_tsum, -, hφ_quad⟩ :=
      exists_spectral_decomposition_of_isPositive_traceClass hb_pos hb_tr
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E))
    have h1 := (tsum_ofReal_mul_enorm_sq_adjoint_eq hμ_nn hφ_quad b 1).trans
      (tsum_ofReal_mul_enorm_sq_adjoint_eq hlam_nn
        (spinDiagonalBlock_hasSum_quadratic σ hquad) b 1).symm
    have hadj1 : (1 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))† = 1 :=
      isPositive_one.isSelfAdjoint.adjoint_eq
    simp only [hadj1, one_apply_eq_self] at h1
    have hlhs : (∑' m : ℕ, ENNReal.ofReal (μ m) * ‖φ m‖ₑ ^ 2) =
        (spinDiagonalBlock σ γ).nuclearENorm := by
      have hterm (m : ℕ) : ENNReal.ofReal (μ m) * ‖φ m‖ₑ ^ 2 = ENNReal.ofReal (μ m) := by
        by_cases h0 : μ m = 0
        · simp [h0]
        · rw [← ofReal_norm, hφ_norm m h0, ENNReal.ofReal_one, one_pow, mul_one]
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hμ_nn hμ_sum, hμ_tsum,
        ENNReal.ofReal_toReal hb_tr]
    rw [← hlhs, h1]
    refine tsum_congr fun n ↦ ?_
    rw [ENNReal.ofReal_mul (hlam_nn n), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hblock_eq]
  rw [ennreal_sum_tsum]
  have hrow (n : ℕ) :
      (∑ σ : Fin q, ENNReal.ofReal (lam n * ‖spinSliceCLM σ (ξ n)‖ ^ 2)) =
        ENNReal.ofReal (lam n) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)),
      ← Finset.mul_sum, ← norm_sq_eq_sum_spinSliceCLM]
    by_cases h0 : lam n = 0
    · simp [h0]
    · rw [hξ_norm n h0, one_pow, mul_one]
  simp_rw [hrow, ← ENNReal.ofReal_tsum_of_nonneg hlam_nn hlam_sum, hlam_tsum,
    ENNReal.ofReal_toReal hγ_tr]

/-- Spin-summed canonical one-body spatial density
`ρ_γ(x) = ∑ σ : Fin q, oneBodyDensity (spinDiagonalBlock σ γ) x`. -/
def spinOneBodyDensity
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) (x : E) : ℝ :=
  ∑ σ : Fin q, oneBodyDensity (spinDiagonalBlock σ γ) x

/-- Definitional unfolding of `spinOneBodyDensity`. -/
theorem spinOneBodyDensity_def
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) (x : E) :
    spinOneBodyDensity γ x = ∑ σ : Fin q, oneBodyDensity (spinDiagonalBlock σ γ) x := by
  unfold spinOneBodyDensity; rfl

/-- `spinOneBodyDensity γ` is everywhere nonnegative. -/
theorem spinOneBodyDensity_nonneg
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) (x : E) :
    0 ≤ spinOneBodyDensity γ x := by
  rw [spinOneBodyDensity_def]
  exact Finset.sum_nonneg fun σ _ ↦ oneBodyDensity_nonneg (spinDiagonalBlock σ γ) x

/-- For any positive trace-class operator `γ`, `spinOneBodyDensity γ` is integrable on `E`. -/
theorem integrable_spinOneBodyDensity
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    Integrable (spinOneBodyDensity γ) volume := by
  have heq : spinOneBodyDensity γ =
      fun x ↦ ∑ σ : Fin q, oneBodyDensity (spinDiagonalBlock σ γ) x :=
    funext (spinOneBodyDensity_def γ)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun σ _ ↦
    integrable_oneBodyDensity (spinDiagonalBlock_nonneg σ hγ_pos)
      ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne

/-- The spatial integral of `spinOneBodyDensity γ` equals `γ.nuclearENorm.toReal`. -/
theorem integral_spinOneBodyDensity_eq_nuclearENorm
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) :
    ∫ x : E, spinOneBodyDensity γ x = γ.nuclearENorm.toReal := by
  have hb_tr (σ : Fin q) : (spinDiagonalBlock σ γ).nuclearENorm ≠ ∞ :=
    ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
  simp_rw [spinOneBodyDensity_def]
  rw [integral_finsetSum Finset.univ fun σ _ ↦
    integrable_oneBodyDensity (spinDiagonalBlock_nonneg σ hγ_pos) (hb_tr σ)]
  simp_rw [integral_oneBodyDensity_eq_nuclearENorm (spinDiagonalBlock_nonneg _ hγ_pos) (hb_tr _)]
  rw [nuclearENorm_eq_sum_spinDiagonalBlock hγ_pos hγ_tr,
    ENNReal.toReal_sum fun σ _ ↦ hb_tr σ]

/-- **Spectral expansion of `spinOneBodyDensity`.** For any positive trace-class operator `γ` on
`L²(E × Fin q; ℂ)` and any spectral decomposition `(ξ, lam)` reproducing `ψ ↦ (⟪ψ, γ ψ⟫_ℂ).re`,
`spinOneBodyDensity γ` agrees almost everywhere with `x ↦ ∑' n, ∑ σ, lam n * ‖ξ n (x, σ)‖²`. -/
theorem spinOneBodyDensity_ae_eq_tsum_of_spectral
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure E q)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (_hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (_hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    spinOneBodyDensity γ =ᵐ[volume]
      fun x : E ↦ ∑' n : ℕ, ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2 := by
  have hb_pos (σ : Fin q) := spinDiagonalBlock_nonneg σ hγ_pos
  have hb_tr (σ : Fin q) : (spinDiagonalBlock σ γ).nuclearENorm ≠ ∞ :=
    ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
  have hae_block (σ : Fin q) :
      ∀ᵐ x ∂(volume : Measure E),
        Summable (fun n : ℕ ↦ lam n * ‖ξ n (x, σ)‖ ^ 2) ∧
          oneBodyDensity (spinDiagonalBlock σ γ) x =
            ∑' n : ℕ, lam n * ‖ξ n (x, σ)‖ ^ 2 := by
    have hae_enn := ofReal_oneBodyDensity_ae_eq_tsum_of_quadratic (hb_pos σ) (hb_tr σ)
      hlam_nonneg (spinDiagonalBlock_hasSum_quadratic σ hquad)
    have hint := integrable_oneBodyDensity (hb_pos σ) (hb_tr σ)
    have hlt_top : (∫⁻ x : E, ENNReal.ofReal (oneBodyDensity (spinDiagonalBlock σ γ) x)) ≠ ∞ := by
      have h := hint.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (.of_forall (oneBodyDensity_nonneg _))] at h
      exact h.ne
    have hm_enn : AEMeasurable (fun x : E ↦
        ENNReal.ofReal (oneBodyDensity (spinDiagonalBlock σ γ) x)) volume :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
    filter_upwards [hae_enn, ae_lt_top' hm_enn hlt_top,
      ae_all_iff.mpr fun n ↦ coeFn_spinSliceCLM σ (ξ n)] with x hx_eq hx_lt hslice
    have hterm (n : ℕ) :
        ENNReal.ofReal (lam n * ‖ξ n (x, σ)‖ ^ 2) =
          ENNReal.ofReal (lam n) * ‖spinSliceCLM σ (ξ n) x‖ₑ ^ 2 := by
      rw [hslice n, ENNReal.ofReal_mul (hlam_nonneg n), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm]
    have hne : (∑' n : ℕ, ENNReal.ofReal (lam n * ‖ξ n (x, σ)‖ ^ 2)) ≠ ∞ := by
      simp_rw [hterm]; rw [← hx_eq]; exact hx_lt.ne
    have hsum : Summable (fun n : ℕ ↦ lam n * ‖ξ n (x, σ)‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofReal (mul_nonneg (hlam_nonneg _) (sq_nonneg _))] using
        ENNReal.summable_toReal hne
    refine ⟨hsum, ?_⟩
    have heq2 : ENNReal.ofReal (oneBodyDensity (spinDiagonalBlock σ γ) x) =
        ENNReal.ofReal (∑' n : ℕ, lam n * ‖ξ n (x, σ)‖ ^ 2) := by
      rw [hx_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _)) hsum]
      simp_rw [hterm]
    have htr := congrArg ENNReal.toReal heq2
    rwa [ENNReal.toReal_ofReal (oneBodyDensity_nonneg _ x),
      ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ mul_nonneg (hlam_nonneg n) (sq_nonneg _))] at htr
  filter_upwards [ae_all_iff.mpr hae_block] with x hx
  rw [spinOneBodyDensity_def]
  have h1 : (∑ σ : Fin q, oneBodyDensity (spinDiagonalBlock σ γ) x) =
      ∑ σ : Fin q, ∑' n : ℕ, lam n * ‖ξ n (x, σ)‖ ^ 2 :=
    Finset.sum_congr rfl fun σ _ ↦ (hx σ).2
  rw [h1]
  exact ((hasSum_sum fun σ _ ↦ (hx σ).1.hasSum).tsum_eq).symm

/-- Extended-real non-relativistic spin-summed kinetic energy
`tr((1/2) p² γ) = (1/2) * ∑ σ : Fin q, kineticEnergyENorm (spinDiagonalBlock σ γ)`. -/
def spinKineticEnergyENorm
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∑ σ : Fin q, kineticEnergyENorm (spinDiagonalBlock σ γ)

/-- Definitional unfolding of `spinKineticEnergyENorm`. -/
theorem spinKineticEnergyENorm_def
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    spinKineticEnergyENorm γ =
      (1 / 2 : ℝ≥0∞) * ∑ σ : Fin q, kineticEnergyENorm (spinDiagonalBlock σ γ) := by
  unfold spinKineticEnergyENorm; rfl

/-- Real-valued non-relativistic spin-summed kinetic energy `(spinKineticEnergyENorm γ).toReal`. -/
def spinKineticEnergy
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) : ℝ :=
  (spinKineticEnergyENorm γ).toReal

/-- Definitional unfolding of `spinKineticEnergy`. -/
theorem spinKineticEnergy_def
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    spinKineticEnergy γ = (spinKineticEnergyENorm γ).toReal := by
  unfold spinKineticEnergy; rfl

/-- `spinKineticEnergy γ` is nonnegative. -/
theorem spinKineticEnergy_nonneg
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    0 ≤ spinKineticEnergy γ := by
  rw [spinKineticEnergy_def]; exact ENNReal.toReal_nonneg

private theorem kineticEnergyENorm_spinDiagonalBlock_eq_tsum (σ : Fin q)
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure E q)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    kineticEnergyENorm (spinDiagonalBlock σ γ) =
      ∑' n : ℕ, ENNReal.ofReal (lam n) *
        ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
          ‖(Lp.bochnerPlancherelEquiv E ℂ (spinSliceCLM σ (ξ n))) p‖ₑ ^ 2 := by
  let F := Lp.bochnerPlancherelEquiv E ℂ
  let γ_σ := spinDiagonalBlock σ γ
  have hb_pos : 0 ≤ γ_σ := spinDiagonalBlock_nonneg σ hγ_pos
  have hb_tr : γ_σ.nuclearENorm ≠ ∞ :=
    ((nuclearENorm_spinDiagonalBlock_le σ γ).trans_lt hγ_tr.lt_top).ne
  have hmom_pos : 0 ≤ momentumOperator γ_σ := momentumOperator_nonneg hb_pos
  have hmom_tr : (momentumOperator γ_σ).nuclearENorm ≠ ∞ := by
    rwa [nuclearENorm_momentumOperator]
  have hF_quad : ∀ f, HasSum (fun n ↦ lam n * ‖⟪F (spinSliceCLM σ (ξ n)), f⟫_ℂ‖ ^ 2)
      (⟪f, momentumOperator γ_σ f⟫_ℂ).re := fun f ↦ by
    have hinner : ⟪f, momentumOperator γ_σ f⟫_ℂ = ⟪F.symm f, γ_σ (F.symm f)⟫_ℂ := by
      rw [momentumOperator_apply]
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        F.inner_map_map (F.symm f) (γ_σ (F.symm f))
    rw [hinner]
    refine (spinDiagonalBlock_hasSum_quadratic σ hquad (F.symm f)).congr_fun fun n ↦ ?_
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      congrArg (fun z : ℂ ↦ lam n * ‖z‖ ^ 2)
        (F.inner_map_map (spinSliceCLM σ (ξ n)) (F.symm f))
  have hae := ofReal_oneBodyDensity_ae_eq_tsum_of_quadratic hmom_pos hmom_tr hlam_nonneg hF_quad
  rw [kineticEnergyENorm_def]
  have hae_mul : (fun p : E ↦ ENNReal.ofReal (‖p‖ ^ 2) *
      ENNReal.ofReal (oneBodyDensity (momentumOperator γ_σ) p)) =ᵐ[volume]
      fun p : E ↦ ∑' n : ℕ, ENNReal.ofReal (lam n) *
        (ENNReal.ofReal (‖p‖ ^ 2) * ‖F (spinSliceCLM σ (ξ n)) p‖ₑ ^ 2) := by
    filter_upwards [hae] with p hp
    rw [hp, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  have hW : AEMeasurable (fun p : E ↦ ENNReal.ofReal (‖p‖ ^ 2)) volume :=
    (continuous_norm.pow 2 |> ENNReal.continuous_ofReal.comp).aemeasurable
  rw [lintegral_congr_ae hae_mul,
    lintegral_tsum (f := fun n p ↦ ENNReal.ofReal (lam n) *
      (ENNReal.ofReal (‖p‖ ^ 2) * ‖F (spinSliceCLM σ (ξ n)) p‖ₑ ^ 2)) fun n ↦
      (hW.mul ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)).const_mul _]
  exact tsum_congr fun n ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Sobolev `W^{1,2}` regularity of spin-orbital eigenfunctions under finite kinetic energy.**
If `0 ≤ γ`, `γ.nuclearENorm ≠ ∞`, and `spinKineticEnergyENorm γ ≠ ∞`, then for any spectral
decomposition `(ξ, lam)` of `γ`, every spin slice `spinSliceCLM σ (ξ n)` lifts to
`u n σ : TauCeti.W12Complex volume ⊤` with
`spinKineticEnergy γ = (1 / 2) * ∑' n, lam n * ∑ σ, dirichletEnergy (u n σ)`. -/
theorem exists_w12_spin_spectral_decomposition
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ_pos : 0 ≤ γ) (hγ_tr : γ.nuclearENorm ≠ ∞) (hkin : spinKineticEnergyENorm γ ≠ ∞)
    {ξ : ℕ → Lp ℂ 2 (spinMeasure E q)} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (_hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_zero : ∀ n, lam n = 0 → ξ n = 0)
    (_hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re) :
    ∃ u : ℕ → Fin q → TauCeti.W12Complex (volume : Measure E) ⊤,
      (∀ n σ, w12ToL2 (u n σ) = spinSliceCLM σ (ξ n)) ∧
      Summable (fun n ↦ lam n * ∑ σ : Fin q, dirichletEnergy (u n σ)) ∧
      spinKineticEnergy γ =
        (1 / 2 : ℝ) * ∑' n : ℕ, lam n * ∑ σ : Fin q, dirichletEnergy (u n σ) := by
  have hhalf_ne0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have hsum_kin_ne_top : (∑ σ : Fin q, kineticEnergyENorm (spinDiagonalBlock σ γ)) ≠ ∞ := by
    intro htop
    apply hkin
    rw [spinKineticEnergyENorm_def, htop, ENNReal.mul_top hhalf_ne0]
  let I (n : ℕ) (σ : Fin q) : ℝ≥0∞ :=
    ∫⁻ p : E, ENNReal.ofReal (‖p‖ ^ 2) *
      ‖(Lp.bochnerPlancherelEquiv E ℂ (spinSliceCLM σ (ξ n))) p‖ₑ ^ 2
  have hex (n : ℕ) (σ : Fin q) :
      ∃ unσ : TauCeti.W12Complex (volume : Measure E) ⊤,
        w12ToL2 unσ = spinSliceCLM σ (ξ n) := by
    by_cases h0 : lam n = 0
    · exact ⟨0, by rw [map_zero, hξ_zero n h0, map_zero]⟩
    · have hpos : 0 < lam n := lt_of_le_of_ne (hlam_nonneg n) (Ne.symm h0)
      have hσ_lt : kineticEnergyENorm (spinDiagonalBlock σ γ) < ∞ :=
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ σ)).trans_lt
          hsum_kin_ne_top.lt_top
      rw [kineticEnergyENorm_spinDiagonalBlock_eq_tsum σ hγ_pos hγ_tr hlam_nonneg hquad] at hσ_lt
      have hterm_lt : ENNReal.ofReal (lam n) * I n σ < ∞ :=
        (le_tsum (fun m ↦ ENNReal.ofReal (lam m) * I m σ) n).trans_lt hσ_lt
      refine exists_w12Complex_of_lintegral_norm_sq_mul_bochnerPlancherel_lt_top fun htop ↦ ?_
      change I n σ = ∞ at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne'] at hterm_lt
      exact lt_irrefl ∞ hterm_lt
  choose u hu using hex
  have hsum_eq : (∑ σ : Fin q, kineticEnergyENorm (spinDiagonalBlock σ γ)) =
      ∑' n : ℕ, ENNReal.ofReal (lam n * ∑ σ : Fin q, dirichletEnergy (u n σ)) := by
    simp_rw [kineticEnergyENorm_spinDiagonalBlock_eq_tsum _ hγ_pos hγ_tr hlam_nonneg hquad]
    rw [ennreal_sum_tsum]
    refine tsum_congr fun n ↦ ?_
    have hrow : (∑ σ : Fin q, ENNReal.ofReal (lam n) * I n σ) =
        ∑ σ : Fin q, ENNReal.ofReal (lam n * dirichletEnergy (u n σ)) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [I]
      rw [← hu n σ, lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy,
        ENNReal.ofReal_mul (hlam_nonneg n)]
    rw [hrow, ← ENNReal.ofReal_sum_of_nonneg
      (fun σ _ ↦ mul_nonneg (hlam_nonneg n) (dirichletEnergy_nonneg _)), ← Finset.mul_sum]
  have hnn (n : ℕ) : 0 ≤ lam n * ∑ σ : Fin q, dirichletEnergy (u n σ) :=
    mul_nonneg (hlam_nonneg n) (Finset.sum_nonneg fun _ _ ↦ dirichletEnergy_nonneg _)
  have hne : (∑' n : ℕ, ENNReal.ofReal (lam n * ∑ σ : Fin q, dirichletEnergy (u n σ))) ≠ ∞ :=
    hsum_eq ▸ hsum_kin_ne_top
  have hsummable : Summable (fun n : ℕ ↦ lam n * ∑ σ : Fin q, dirichletEnergy (u n σ)) := by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal hne
  refine ⟨u, hu, hsummable, ?_⟩
  have hhalf_toReal : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [spinKineticEnergy_def, spinKineticEnergyENorm_def, ENNReal.toReal_mul, hhalf_toReal,
    hsum_eq, ← ENNReal.ofReal_tsum_of_nonneg hnn hsummable,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-! ### 5. Admissible fermionic one-body density matrices -/

/-- The class `\mathfrak{Q}` of admissible fermionic one-body density matrices on
`L²(E × Fin q; ℂ)`: `0 ≤ γ ≤ 1` with finite trace norm and finite kinetic energy. -/
def IsAdmissibleDensityMatrix
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ γ.nuclearENorm ≠ ∞ ∧ spinKineticEnergyENorm γ ≠ ∞

/-- Definitional iff characterization of `IsAdmissibleDensityMatrix`. -/
@[simp, grind =]
theorem isAdmissibleDensityMatrix_iff
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    IsAdmissibleDensityMatrix γ ↔
      0 ≤ γ ∧ γ ≤ 1 ∧ γ.nuclearENorm ≠ ∞ ∧ spinKineticEnergyENorm γ ≠ ∞ := by
  unfold IsAdmissibleDensityMatrix; rfl

/-- The zero operator is an admissible fermionic one-body density matrix. -/
theorem isAdmissibleDensityMatrix_zero :
    IsAdmissibleDensityMatrix (0 : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) := by
  rw [isAdmissibleDensityMatrix_iff]
  refine ⟨le_rfl, ContinuousLinearMap.le_def.mpr (by simp [isPositive_one]), by simp, ?_⟩
  have hkin0 :
      kineticEnergyENorm (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) =
        0 := by
    rw [kineticEnergyENorm_def,
      show momentumOperator (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) = 0
        by ext x; simp [momentumOperator_apply]]
    have htr0 : (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)).nuclearENorm ≠
        ∞ := by simp
    have hq0 (f : Lp ℂ 2 (volume : Measure E)) :
        HasSum (fun _ : ℕ ↦ (0 : ℝ) * ‖⟪(0 : Lp ℂ 2 (volume : Measure E)), f⟫_ℂ‖ ^ 2)
          (⟪f, (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) f⟫_ℂ).re := by
      simp [hasSum_zero]
    have hae0 := oneBodyDensity_ae_eq_tsum_of_spectral (le_refl 0) htr0
      (fun _ ↦ le_rfl) (fun _ h ↦ absurd rfl h) (fun _ _ _ ↦ by simp) hq0
    have hae0' : (fun p : E ↦ ENNReal.ofReal (‖p‖ ^ 2) *
        ENNReal.ofReal (oneBodyDensity
          (0 : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) p)) =ᵐ[volume] 0 :=
      hae0.mono fun p hp ↦ by simp [hp]
    rw [lintegral_congr_ae hae0']
    simp
  rw [spinKineticEnergyENorm_def]
  simp [spinDiagonalBlock_zero, hkin0]

/-- The class `\mathfrak{Q}_N` of admissible fermionic one-body density matrices with total
particle number `tr(γ) ≤ N`. -/
def IsParticleBoundedDensityMatrix (N : ℝ)
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) : Prop :=
  IsAdmissibleDensityMatrix γ ∧ γ.nuclearENorm.toReal ≤ N

/-- Definitional iff characterization of `IsParticleBoundedDensityMatrix`. -/
@[simp, grind =]
theorem isParticleBoundedDensityMatrix_iff (N : ℝ)
    (γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) :
    IsParticleBoundedDensityMatrix N γ ↔
      IsAdmissibleDensityMatrix γ ∧ γ.nuclearENorm.toReal ≤ N := by
  unfold IsParticleBoundedDensityMatrix; rfl

/-- For `0 ≤ N`, the zero operator lies in `{γ | IsParticleBoundedDensityMatrix N γ}`. -/
theorem isParticleBoundedDensityMatrix_zero {N : ℝ} (hN : 0 ≤ N) :
    IsParticleBoundedDensityMatrix N
      (0 : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)) := by
  rw [isParticleBoundedDensityMatrix_iff]
  exact ⟨isAdmissibleDensityMatrix_zero, by simpa using hN⟩

/-- Monotonicity of `IsParticleBoundedDensityMatrix` in the particle bound `N`. -/
theorem IsParticleBoundedDensityMatrix.mono {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q)}
    (hγ : IsParticleBoundedDensityMatrix N₁ γ) :
    IsParticleBoundedDensityMatrix N₂ γ := by
  rw [isParticleBoundedDensityMatrix_iff] at hγ ⊢
  exact ⟨hγ.1, hγ.2.trans hN⟩

end SpinDensity

/-! ### 6. Spectral square-root expansions for fermionic contractions -/

section SpectralPosSqrt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- For any operator `0 ≤ γ ≤ 1` on a Hilbert space, `0 ≤ γ ∘L (1 - γ)`. -/
theorem comp_one_sub_nonneg {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) :
    0 ≤ γ ∘L (1 - γ) := by
  have hpos : γ.IsPositive := nonneg_iff_isPositive.mp hγ_pos
  have h1pos : (1 - γ).IsPositive := ContinuousLinearMap.le_def.mp hγ_le
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  have hid : (γ ∘L (1 - γ)) x =
      γ ((1 - γ) (γ x)) + (1 - γ) (γ ((1 - γ) x)) := by
    simp only [comp_apply, sub_apply, one_apply_eq_self, map_sub]
    abel
  have hi1 : ⟪γ ((1 - γ) (γ x)), x⟫_ℂ = ⟪(1 - γ) (γ x), γ x⟫_ℂ :=
    hpos.isSymmetric ((1 - γ) (γ x)) x
  have hi2 : ⟪(1 - γ) (γ ((1 - γ) x)), x⟫_ℂ = ⟪γ ((1 - γ) x), (1 - γ) x⟫_ℂ :=
    h1pos.isSymmetric (γ ((1 - γ) x)) x
  obtain ⟨hr1, hn1⟩ := (isPositive_iff_complex (1 - γ)).mp h1pos (γ x)
  obtain ⟨hr2, hn2⟩ := (isPositive_iff_complex γ).mp hpos ((1 - γ) x)
  rw [hid, inner_add_left, hi1, hi2]
  refine ⟨?_, ?_⟩
  · rw [map_add, Complex.ofReal_add, hr1, hr2]
  · rw [map_add]; exact add_nonneg hn1 hn2

omit [CompleteSpace H] in
/-- For any operator `0 ≤ γ` on a Hilbert space, `γ ∘L (1 - γ) ≤ γ`. -/
theorem comp_one_sub_le_self {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ) :
    γ ∘L (1 - γ) ≤ γ := by
  have hpos : γ.IsPositive := nonneg_iff_isPositive.mp hγ_pos
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro x
  have hval : ((γ - γ ∘L (1 - γ) : H →L[ℂ] H)) x = γ (γ x) := by
    simp only [sub_apply, comp_apply, one_apply_eq_self, map_sub, sub_sub_cancel]
  have hsymm : ⟪γ (γ x), x⟫_ℂ = ⟪γ x, γ x⟫_ℂ := hpos.isSymmetric (γ x) x
  rw [hval, hsymm, inner_self_eq_norm_sq_to_K, RCLike.re_to_complex]
  norm_cast
  exact ⟨rfl, sq_nonneg _⟩

/-- For `0 ≤ γ ≤ 1`, the nuclear gauge satisfies `(γ ∘L (1 - γ)).nuclearENorm ≤ γ.nuclearENorm`. -/
theorem nuclearENorm_comp_one_sub_le {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1) :
    (γ ∘L (1 - γ)).nuclearENorm ≤ γ.nuclearENorm :=
  nuclearENorm_le_of_nonneg_of_le (comp_one_sub_nonneg hγ_pos hγ_le) (comp_one_sub_le_self hγ_pos)

/-- If `0 ≤ γ` and `γ.nuclearENorm ≠ ∞`, then `γ.posSqrt` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_posSqrt_of_traceClass {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ)
    (hγ_tr : γ.nuclearENorm ≠ ∞) : γ.posSqrt.IsHilbertSchmidt := by
  refine (nonneg_iff_isPositive.mp hγ_pos).isHilbertSchmidt_posSqrt ?_
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hγ_tr

/-- If `0 ≤ γ` and `γ.nuclearENorm ≠ ∞`, then `γ` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_nonneg_traceClass {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ)
    (hγ_tr : γ.nuclearENorm ≠ ∞) : γ.IsHilbertSchmidt := by
  rw [← posSqrt_comp_posSqrt hγ_pos]
  exact (isHilbertSchmidt_posSqrt_of_traceClass hγ_pos hγ_tr).comp_left γ.posSqrt

/-- If `0 ≤ γ ≤ 1` and `γ.nuclearENorm ≠ ∞`, then `(γ ∘L (1 - γ)).posSqrt` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_posSqrt_comp_one_sub {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1)
    (hγ_tr : γ.nuclearENorm ≠ ∞) : (γ ∘L (1 - γ)).posSqrt.IsHilbertSchmidt :=
  isHilbertSchmidt_posSqrt_of_traceClass (comp_one_sub_nonneg hγ_pos hγ_le)
    ((nuclearENorm_comp_one_sub_le hγ_pos hγ_le).trans_lt hγ_tr.lt_top).ne

omit [CompleteSpace H] in
private theorem bessel_sum_le_norm_sq {ξ : ℕ → H} {c : ℕ → ℝ}
    (hξ_norm : ∀ n, c n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (t : Finset ℕ) (ψ : H) :
    ∑ n ∈ t, (if c n = 0 then (0 : ℝ) else 1) * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  classical
  let s := t.filter fun n ↦ c n ≠ 0
  let p : H := ∑ n ∈ s, ⟪ξ n, ψ⟫_ℂ • ξ n
  have hp_norm_sq : ‖p‖ ^ 2 = ∑ n ∈ s, ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 := by
    have hind : ∀ u : Finset ℕ, (∀ n ∈ u, c n ≠ 0) →
        ‖∑ n ∈ u, ⟪ξ n, ψ⟫_ℂ • ξ n‖ ^ 2 = ∑ n ∈ u, ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        intro hu
        have ha_ne : c a ≠ 0 := hu a (Finset.mem_insert_self a u)
        have hu' : ∀ n ∈ u, c n ≠ 0 := fun n hn ↦ hu n (Finset.mem_insert_of_mem hn)
        rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ), ih hu']
        have hinner : ⟪⟪ξ a, ψ⟫_ℂ • ξ a, ∑ n ∈ u, ⟪ξ n, ψ⟫_ℂ • ξ n⟫_ℂ = 0 := by
          rw [inner_sum]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          rw [inner_smul_left, inner_smul_right, hξ_orth a n (fun h ↦ ha (h ▸ hn)),
            mul_zero, mul_zero]
        rw [hinner, map_zero, mul_zero, add_zero, norm_smul, hξ_norm a ha_ne, mul_one]
    exact hind s fun _ hn ↦ (Finset.mem_filter.mp hn).2
  have hinner_p : ⟪ψ, p⟫_ℂ = ((∑ n ∈ s, ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (ξ n) ψ, Complex.conj_mul', Complex.ofReal_pow,
      RCLike.norm_conj]
  have hsub_nonneg : 0 ≤ ‖ψ - p‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ), hinner_p, RCLike.re_to_complex, Complex.ofReal_re,
    hp_norm_sq] at hsub_nonneg
  have hsum_eq : (∑ n ∈ t, (if c n = 0 then (0 : ℝ) else 1) * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) =
      ∑ n ∈ s, ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases h0 : c n = 0 <;> simp [h0]
  rw [hsum_eq]
  linarith

private theorem exists_pos_diagonalCLM_hasSum_sq {ξ : ℕ → H} {c : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hc_nn : ∀ n, 0 ≤ c n) (hc_le : ∀ n, c n ≤ M)
    (hξ_norm : ∀ n, c n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0) :
    ∃ S : H →L[ℂ] H, 0 ≤ S ∧
      (∀ ψ, HasSum (fun n ↦ ((c n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (S ψ)) ∧
      (∀ ψ, HasSum (fun n ↦ (((c n ^ 2 : ℝ) : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) ((S ∘L S) ψ)) := by
  let A (n : ℕ) : H →L[ℂ] H := (c n : ℂ) • rankOne ℂ (ξ n) (ξ n)
  let B : H →L[ℂ] H := (M : ℂ) • (1 : H →L[ℂ] H)
  have hB_sa : IsSelfAdjoint B :=
    (isPositive_one.smul_of_nonneg ((RCLike.ofReal_nonneg (K := ℂ)).mpr hM)).isSelfAdjoint
  have hA_pos (n : ℕ) : 0 ≤ A n :=
    nonneg_iff_isPositive.mpr ((isPositive_rankOne_self (ξ n)).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (hc_nn n)))
  have hbdd (t : Finset ℕ) : ∑ n ∈ t, A n ≤ B := by
    rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
    intro ψ
    have hinner : ⟪(B - ∑ n ∈ t, A n) ψ, ψ⟫_ℂ =
        ((M * ‖ψ‖ ^ 2 - ∑ n ∈ t, c n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, inner_sub_left, smul_apply, one_apply_eq_self, inner_smul_left,
        inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, sum_apply, sum_inner,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [A, smul_apply, rankOne_apply, inner_smul_left, Complex.conj_ofReal,
        Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    refine ⟨rfl, sub_nonneg.mpr ?_⟩
    calc ∑ n ∈ t, c n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2
        ≤ ∑ n ∈ t, M * ((if c n = 0 then (0 : ℝ) else 1) * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          by_cases hc0 : c n = 0
          · simp [hc0]
          · simp only [hc0, ↓reduceIte, one_mul]
            exact mul_le_mul_of_nonneg_right (hc_le n) (sq_nonneg _)
      _ = M * ∑ n ∈ t, (if c n = 0 then (0 : ℝ) else 1) * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 :=
          (Finset.mul_sum t _ M).symm
      _ ≤ M * ‖ψ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (bessel_sum_le_norm_sq hξ_norm hξ_orth t ψ) hM
  obtain ⟨S, hS_pos, -, hS_sum'⟩ := exists_hasSum_of_nonneg_finset_sum_le hB_sa hA_pos hbdd
  have hS_hasSum (ψ : H) : HasSum (fun n ↦ ((c n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (S ψ) :=
    (hS_sum' ψ).congr_fun fun n ↦ by
      dsimp only [A]; rw [smul_apply, rankOne_apply, smul_smul]
  have hS_eig (n : ℕ) (hn : c n ≠ 0) : S (ξ n) = (c n : ℂ) • ξ n := by
    refine (hS_hasSum (ξ n)).unique ?_
    classical
    convert hasSum_ite_eq n ((c n : ℂ) • ξ n) with m
    rcases eq_or_ne m n with rfl | hmn
    · simp [inner_self_eq_norm_sq_to_K, hξ_norm m hn]
    · simp [hmn, hξ_orth m n hmn]
  refine ⟨S, hS_pos, hS_hasSum, fun ψ ↦ ?_⟩
  refine ((hS_hasSum ψ).mapL S).congr_fun fun n ↦ ?_
  by_cases hc0 : c n = 0
  · simp [hc0]
  · rw [map_smul, hS_eig n hc0, smul_smul]
    congr 1; push_cast; ring

/-- **Spectral expansion of `γ.posSqrt`.** Given any positive operator `0 ≤ γ` on `H` and an
orthogonal family `(ξ, lam)` reproducing `ψ ↦ (⟪ψ, γ ψ⟫_ℂ).re`, the positive square root expands in
norm as `γ.posSqrt ψ = ∑' n, (Real.sqrt (lam n) * ⟪ξ n, ψ⟫_ℂ) • ξ n`. -/
theorem hasSum_posSqrt_apply {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ)
    {ξ : ℕ → H} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    (ψ : H) :
    HasSum (fun n ↦ ((Real.sqrt (lam n) : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (γ.posSqrt ψ) := by
  have hlam_le (n : ℕ) : lam n ≤ ‖γ‖ := by
    by_cases h0 : lam n = 0
    · rw [h0]; exact norm_nonneg γ
    · have hsingle : HasSum (fun m ↦ lam m * ‖⟪ξ m, ξ n⟫_ℂ‖ ^ 2) (lam n) := by
        classical
        convert hasSum_ite_eq n (lam n) with m
        rcases eq_or_ne m n with rfl | hmn
        · simp [inner_self_eq_norm_sq_to_K, hξ_norm m h0]
        · simp [hmn, hξ_orth m n hmn]
      rw [hsingle.unique (hquad (ξ n))]
      calc (⟪ξ n, γ (ξ n)⟫_ℂ).re ≤ ‖⟪ξ n, γ (ξ n)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖ξ n‖ * ‖γ (ξ n)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ n‖ * (‖γ‖ * ‖ξ n‖) := mul_le_mul_of_nonneg_left (γ.le_opNorm _) (norm_nonneg _)
        _ = ‖γ‖ := by rw [hξ_norm n h0]; ring
  obtain ⟨S, hS_pos, hS_sum, hS_sq⟩ := exists_pos_diagonalCLM_hasSum_sq
    (c := fun n ↦ Real.sqrt (lam n)) (M := Real.sqrt ‖γ‖)
    (Real.sqrt_nonneg _) (fun n ↦ Real.sqrt_nonneg _)
    (fun n ↦ Real.sqrt_le_sqrt (hlam_le n))
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth
  have hS_eq : S = γ.posSqrt := by
    refine (eq_posSqrt_iff hγ_pos).mpr ⟨hS_pos, ?_⟩
    ext x
    refine (hS_sq x).unique ?_
    refine (hasSum_spectral_apply hγ_pos hlam_nonneg hξ_norm hξ_orth hquad x).congr_fun fun n ↦ ?_
    rw [Real.sq_sqrt (hlam_nonneg n)]
  rw [← hS_eq]
  exact hS_sum ψ

/-- **Spectral expansion of `(γ ∘L (1 - γ)).posSqrt`.** Given any fermionic operator `0 ≤ γ ≤ 1`
on `H` and an orthogonal family `(ξ, lam)` reproducing `ψ ↦ (⟪ψ, γ ψ⟫_ℂ).re`, the positive square
root of `γ ∘L (1 - γ)` expands in norm as
`(γ ∘L (1 - γ)).posSqrt ψ = ∑' n, (Real.sqrt (lam n * (1 - lam n)) * ⟪ξ n, ψ⟫_ℂ) • ξ n`. -/
theorem hasSum_posSqrt_mul_one_sub_apply {γ : H →L[ℂ] H} (hγ_pos : 0 ≤ γ) (hγ_le : γ ≤ 1)
    {ξ : ℕ → H} {lam : ℕ → ℝ}
    (hlam_nonneg : ∀ n, 0 ≤ lam n)
    (hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1)
    (hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0)
    (hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re)
    (ψ : H) :
    HasSum (fun n ↦ ((Real.sqrt (lam n * (1 - lam n)) : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n)
      ((γ ∘L (1 - γ)).posSqrt ψ) := by
  have hγ_eig (n : ℕ) (hn : lam n ≠ 0) : γ (ξ n) = (lam n : ℂ) • ξ n := by
    refine (hasSum_spectral_apply hγ_pos hlam_nonneg hξ_norm hξ_orth hquad (ξ n)).unique ?_
    classical
    convert hasSum_ite_eq n ((lam n : ℂ) • ξ n) with m
    rcases eq_or_ne m n with rfl | hmn
    · simp [inner_self_eq_norm_sq_to_K, hξ_norm m hn]
    · simp [hmn, hξ_orth m n hmn]
  have hlam_le_one (n : ℕ) : lam n ≤ 1 := by
    by_cases h0 : lam n = 0
    · linarith
    · have hre : 0 ≤ (⟪(1 - γ) (ξ n), ξ n⟫_ℂ).re :=
        ((isPositive_iff_complex (1 - γ)).mp
          (ContinuousLinearMap.le_def.mp hγ_le) (ξ n)).2
      have hval : (1 - γ) (ξ n) = ((1 - lam n : ℝ) : ℂ) • ξ n := by
        rw [sub_apply, one_apply_eq_self, hγ_eig n h0,
          Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hval, inner_smul_left, inner_self_eq_norm_sq_to_K, hξ_norm n h0,
        Complex.conj_ofReal] at hre
      simpa using hre
  have hprod_nn (n : ℕ) : 0 ≤ lam n * (1 - lam n) :=
    mul_nonneg (hlam_nonneg n) (sub_nonneg.mpr (hlam_le_one n))
  have hprod_le (n : ℕ) : lam n * (1 - lam n) ≤ 1 := by
    nlinarith [hlam_nonneg n, hlam_le_one n]
  obtain ⟨S, hS_pos, hS_sum, hS_sq⟩ := exists_pos_diagonalCLM_hasSum_sq
    (c := fun n ↦ Real.sqrt (lam n * (1 - lam n))) (M := 1)
    zero_le_one (fun n ↦ Real.sqrt_nonneg _)
    (fun n ↦ (Real.sqrt_le_one).mpr (hprod_le n))
    (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [h0])) hξ_orth
  have hS_eq : S = (γ ∘L (1 - γ)).posSqrt := by
    refine (eq_posSqrt_iff (comp_one_sub_nonneg hγ_pos hγ_le)).mpr ⟨hS_pos, ?_⟩
    ext x
    have hcomm : (γ ∘L (1 - γ)) x = (1 - γ) (γ x) := by simp [comp_apply]
    rw [hcomm]
    refine (hS_sq x).unique ?_
    refine ((hasSum_spectral_apply hγ_pos hlam_nonneg hξ_norm hξ_orth hquad x).mapL
      (1 - γ)).congr_fun fun n ↦ ?_
    rw [Real.sq_sqrt (hprod_nn n)]
    by_cases h0 : lam n = 0
    · simp [h0]
    · rw [map_smul, sub_apply, one_apply_eq_self, hγ_eig n h0, smul_sub, smul_smul]
      have hsub_eq : ((lam n : ℂ) * ⟪ξ n, x⟫_ℂ) • ξ n -
          (((lam n : ℂ) * ⟪ξ n, x⟫_ℂ) * (lam n : ℂ)) • ξ n =
          (((lam n * (1 - lam n) : ℝ) : ℂ) * ⟪ξ n, x⟫_ℂ) • ξ n := by
        rw [← sub_smul]; congr 1; push_cast; ring
      exact hsub_eq.symm
  rw [← hS_eq]
  exact hS_sum ψ

end SpectralPosSqrt

/-! ### 7. Non-vacuity witness -/

section NonVacuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Non-vacuity witness.** On every nontrivial finite-dimensional real inner product space `E`
and for every spin multiplicity `1 ≤ q`, there exists an admissible fermionic 1-pdm `γ` satisfying
`IsParticleBoundedDensityMatrix 1 γ`, `0 < spinKineticEnergy γ`, and
`∫ x : E, spinOneBodyDensity γ x = 1`. -/
theorem exists_admissibleDensityMatrix_pos_kineticEnergy {q : ℕ} (hq : 1 ≤ q) :
    ∃ γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q),
      IsParticleBoundedDensityMatrix 1 γ ∧
      0 < spinKineticEnergy γ ∧
      ∫ x : E, spinOneBodyDensity γ x = 1 := by
  obtain ⟨γ₀, hγ₀_pos, _, hγ₀_tr, hγ₀_kin_fin, hγ₀_kin_pos, _⟩ :=
    exists_fermionic_densityMatrix_pos_kineticEnergy (E := E)
  obtain ⟨φ₀, lam₀, hlam₀_nn, hφ₀_norm, hφ₀_zero, hφ₀_orth, _, _, _, hφ₀_quad⟩ :=
    exists_spectral_decomposition_of_isPositive_traceClass hγ₀_pos hγ₀_tr
  obtain ⟨u₀, hu₀_val, _, hu₀_kin⟩ :=
    exists_w12_spectral_decomposition_of_kineticEnergyENorm_ne_top hγ₀_pos hγ₀_tr hγ₀_kin_fin
      hlam₀_nn hφ₀_norm hφ₀_zero hφ₀_orth hφ₀_quad
  rw [hu₀_kin] at hγ₀_kin_pos
  have hex_mode : ∃ n₀ : ℕ, lam₀ n₀ ≠ 0 ∧ 0 < dirichletEnergy (u₀ n₀) := by
    by_contra! hall
    have hterm0 (n : ℕ) : lam₀ n * dirichletEnergy (u₀ n) = 0 := by
      by_cases h0 : lam₀ n = 0
      · simp [h0]
      · have hd0 : dirichletEnergy (u₀ n) = 0 :=
          le_antisymm (hall n h0) (dirichletEnergy_nonneg _)
        simp [hd0]
    simp_rw [hterm0, tsum_zero] at hγ₀_kin_pos
    exact lt_irrefl 0 hγ₀_kin_pos
  obtain ⟨n₀, hn₀_ne, hdir_pos⟩ := hex_mode
  let u := u₀ n₀
  let ψ : Lp ℂ 2 (volume : Measure E) := w12ToL2 u
  have hψ_norm : ‖ψ‖ = 1 := by rw [show ψ = φ₀ n₀ from hu₀_val n₀]; exact hφ₀_norm n₀ hn₀_ne
  let σ₀ : Fin q := ⟨0, by omega⟩
  let Ψ : Lp ℂ 2 (spinMeasure E q) := spinEmbedCLM σ₀ ψ
  have hΨ_norm : ‖Ψ‖ = 1 := by simp [Ψ, hψ_norm]
  let γ : Lp ℂ 2 (spinMeasure E q) →L[ℂ] Lp ℂ 2 (spinMeasure E q) := rankOne ℂ Ψ Ψ
  have hγ_pos : 0 ≤ γ := nonneg_iff_isPositive.mpr (isPositive_rankOne_self Ψ)
  have hγ_le : γ ≤ 1 := by
    rw [ContinuousLinearMap.le_def, isPositive_iff_complex]; intro g
    have hinner : ⟪(1 - γ) g, g⟫_ℂ = ((‖g‖ ^ 2 - ‖⟪Ψ, g⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_self_eq_norm_sq_to_K,
        rankOne_apply, inner_smul_left, Complex.conj_mul']; push_cast; rfl
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) Ψ g; rw [hΨ_norm, one_mul] at hcs
    exact ⟨rfl, by nlinarith [norm_nonneg ⟪Ψ, g⟫_ℂ, norm_nonneg g]⟩
  have hγ_nuc : γ.nuclearENorm = 1 := by
    simp [γ, nuclearENorm_rankOne, ← ofReal_norm, hΨ_norm]
  have hγ_tr : γ.nuclearENorm ≠ ∞ := by rw [hγ_nuc]; exact ENNReal.one_ne_top
  let ξ_seq : ℕ → Lp ℂ 2 (spinMeasure E q) := fun n ↦ if n = 0 then Ψ else 0
  let lam_seq : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hseq_nn (n : ℕ) : 0 ≤ lam_seq n := by dsimp only [lam_seq]; split_ifs <;> norm_num
  have hseq_quad (g : Lp ℂ 2 (spinMeasure E q)) :
      HasSum (fun n ↦ lam_seq n * ‖⟪ξ_seq n, g⟫_ℂ‖ ^ 2) (⟪g, γ g⟫_ℂ).re := by
    have hre : (⟪g, γ g⟫_ℂ).re = ‖⟪Ψ, g⟫_ℂ‖ ^ 2 := by
      rw [rankOne_apply, inner_smul_right, ← inner_conj_symm Ψ g, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, RCLike.norm_conj]
    rw [hre]; convert hasSum_ite_eq 0 (‖⟪Ψ, g⟫_ℂ‖ ^ 2) with n
    dsimp only [lam_seq, ξ_seq]; split_ifs <;> simp
  have hkin_eq : spinKineticEnergyENorm γ =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (dirichletEnergy u) := by
    rw [spinKineticEnergyENorm_def]
    congr 1
    rw [Finset.sum_eq_single σ₀]
    · rw [kineticEnergyENorm_spinDiagonalBlock_eq_tsum σ₀ hγ_pos hγ_tr hseq_nn hseq_quad,
        tsum_eq_single 0 (fun n hn ↦ by simp [lam_seq, hn])]
      simp only [lam_seq, ξ_seq, ↓reduceIte, ENNReal.ofReal_one, one_mul, Ψ,
        spinSliceCLM_spinEmbedCLM_self, ψ]
      exact lintegral_norm_sq_mul_bochnerPlancherel_eq_dirichletEnergy u
    · intro σ _ hσ
      rw [kineticEnergyENorm_spinDiagonalBlock_eq_tsum σ hγ_pos hγ_tr hseq_nn hseq_quad]
      refine tsum_eq_zero_iff.mpr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn
        simp [lam_seq, ξ_seq, Ψ, spinSliceCLM_spinEmbedCLM_of_ne hσ]
      · simp [lam_seq, hn]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hkin_ne_top : spinKineticEnergyENorm γ ≠ ∞ := by
    rw [hkin_eq]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hkin_real : spinKineticEnergy γ = (1 / 2 : ℝ) * dirichletEnergy u := by
    have hhalf : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
    rw [spinKineticEnergy_def, hkin_eq, ENNReal.toReal_mul, hhalf,
      ENNReal.toReal_ofReal (dirichletEnergy_nonneg u)]
  refine ⟨γ, ⟨⟨hγ_pos, hγ_le, hγ_tr, hkin_ne_top⟩, by rw [hγ_nuc, ENNReal.toReal_one]⟩,
    by rw [hkin_real]; positivity,
    by rw [integral_spinOneBodyDensity_eq_nuclearENorm hγ_pos hγ_tr, hγ_nuc, ENNReal.toReal_one]⟩

end NonVacuity

end LiebThirring

end
