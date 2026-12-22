module

public import PaperLib.Analysis.PDE.NonlocalEnergy.Poincare
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hilbert Completeness, Continuous $L^2$ Embeddings, and Domain-Authentic Witnesses

This module completes the Hilbert-space theory of `NonlocalPDE.NonlocalEnergySpace` and provides
concrete one-dimensional and sharpness witnesses:

1. **Real Hilbert space structure (`nonlocalEnergyCore`,
   `instNormedAddCommGroupNonlocalEnergySpace`, `instInnerProductSpaceNonlocalEnergySpace`,
   `instCompleteSpaceNonlocalEnergySpace`)**:
   under `[Nontrivial E]` and `Fact` assumptions for Borel measurability and boundedness of
   $\Omega$, $\delta > 0$, and `IsNonlocalDiffKernel E γ`, `NonlocalEnergySpace E Ω δ γ` is a
   complete real Hilbert space with inner product `nonlocalEnergyForm` and explicit $L^2$
   continuous linear embeddings `toL2ExtendedCLM` and `toL2OmegaCLM`.
2. **Domain-authentic 1D `Nontrivial` and sharpness witnesses**:
   * `indicator_Ioo_mem_nonlocalEnergySpace` and `nontrivial_nonlocalEnergySpace_Ioo`:
     $\mathbf{1}_{(1/4, 3/4)} \in S_{1/2}((0, 1))$ witnesses nontriviality.
   * `not_constOne_mem_nonlocalEnergySubmodule`:
     constant $1$ violates the volume constraint on $\Omega_{1/2} = (-1/2, 0] \cup [1, 3/2)$.
   * `exists_nonzero_zero_energy_fin_zero`:
     on `EuclideanSpace ℝ (Fin 0)`, a valid `IsNonlocalDiffKernel` admits a nonzero function
     with zero energy (sharpness of `[Nontrivial E]`).
   * `not_exists_poincare_univ_real`:
     on $\Omega = \mathbb{R}$, no positive Poincaré constant holds (sharpness of
     `Bornology.IsBounded Ω`).

## Main declarations

* `NonlocalPDE.NonlocalEnergySpace.nonlocalEnergyCore`,
  `NonlocalPDE.NonlocalEnergySpace.instNormedAddCommGroupNonlocalEnergySpace`,
  `NonlocalPDE.NonlocalEnergySpace.instInnerProductSpaceNonlocalEnergySpace`,
  `NonlocalPDE.NonlocalEnergySpace.inner_eq_nonlocalEnergyForm`,
  `NonlocalPDE.NonlocalEnergySpace.norm_sq_eq_nonlocalEnergyForm`,
  `NonlocalPDE.NonlocalEnergySpace.nonlocalPoincareConst`,
  `NonlocalPDE.NonlocalEnergySpace.toL2ExtendedCLM`,
  `NonlocalPDE.NonlocalEnergySpace.toL2OmegaCLM`,
  `NonlocalPDE.NonlocalEnergySpace.instCompleteSpaceNonlocalEnergySpace`.
* `NonlocalPDE.indicator_Ioo_mem_nonlocalEnergySpace`,
  `NonlocalPDE.nontrivial_nonlocalEnergySpace_Ioo`,
  `NonlocalPDE.not_constOne_mem_nonlocalEnergySubmodule`,
  `NonlocalPDE.exists_nonzero_zero_energy_fin_zero`,
  `NonlocalPDE.not_exists_poincare_univ_real`.

## References

* Yu Leng, Xiaochuan Tian, Leszek Demkowicz, Hector Gomez, John T. Foster, *A Petrov-Galerkin
  method for nonlocal convection-dominated diffusion problems*, arXiv:2107.07080 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPDE

open _root_.MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace NonlocalEnergySpace

section HilbertCore

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ : ℝ) (γ : ℝ → ℝ)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ)]

/-- Pre-Hilbert inner product core on $S_{\delta}(\Omega)$ defined by `nonlocalEnergyForm`. -/
abbrev nonlocalEnergyCore : InnerProductSpace.Core ℝ (NonlocalEnergySpace E Ω δ γ) where
  inner := nonlocalEnergyForm
  conj_inner_symm u v := by simp only [conj_trivial, nonlocalEnergyForm_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact nonlocalEnergyForm_self_nonneg (Fact.out : IsNonlocalDiffKernel E γ).nonneg u
  definite u hu := (nonlocalEnergyForm_self_eq_zero_iff Fact.out Fact.out Fact.out Fact.out).mp hu
  add_left := nonlocalEnergyForm_add_left Fact.out Fact.out
  smul_left u v r := by simp only [conj_trivial]; exact nonlocalEnergyForm_smul_left r u v

/-- Normed additive commutative group structure on `NonlocalEnergySpace E Ω δ γ` induced by
`nonlocalEnergyCore`. -/
instance instNormedAddCommGroupNonlocalEnergySpace :
    NormedAddCommGroup (NonlocalEnergySpace E Ω δ γ) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup
    (cd := nonlocalEnergyCore E Ω δ γ)

/-- Real inner product space structure on `NonlocalEnergySpace E Ω δ γ` induced by
`nonlocalEnergyCore`. -/
instance instInnerProductSpaceNonlocalEnergySpace :
    InnerProductSpace ℝ (NonlocalEnergySpace E Ω δ γ) :=
  fast_instance% InnerProductSpace.ofCore (nonlocalEnergyCore E Ω δ γ).toCore

end HilbertCore

section HilbertInnerLemmas

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ : ℝ) (γ : ℝ → ℝ)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ)]

/-- Inner product formula `⟪u, v⟫_ℝ = nonlocalEnergyForm u v`. -/
@[simp, grind =]
theorem inner_eq_nonlocalEnergyForm (u v : NonlocalEnergySpace E Ω δ γ) :
    ⟪u, v⟫_ℝ = nonlocalEnergyForm u v := by rfl

/-- Energy norm squared formula `‖u‖ ^ 2 = nonlocalEnergyForm u u`. -/
theorem norm_sq_eq_nonlocalEnergyForm (u : NonlocalEnergySpace E Ω δ γ) :
    ‖u‖ ^ 2 = nonlocalEnergyForm u u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_nonlocalEnergyForm]

end HilbertInnerLemmas

section HilbertPoincareAndL2

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ : ℝ) (γ : ℝ → ℝ)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ)]

/-- Canonical positive Poincaré constant for $(E, \Omega, \delta, \gamma)$. -/
def nonlocalPoincareConst : ℝ :=
  Classical.choose (nonlocalEnergyPoincare (E := E) (Ω := Ω) (δ := δ) (γ := γ)
    Fact.out Fact.out Fact.out Fact.out)

/-- Strict positivity of `nonlocalPoincareConst`. -/
theorem nonlocalPoincareConst_pos : 0 < nonlocalPoincareConst E Ω δ γ :=
  (Classical.choose_spec (nonlocalEnergyPoincare (E := E) (Ω := Ω) (δ := δ) (γ := γ)
    Fact.out Fact.out Fact.out Fact.out)).1

/-- Explicit $L^2$-to-energy Poincaré bound with `nonlocalPoincareConst`. -/
theorem nonlocalPoincareConst_mul_norm_toLp_sq_le (u : NonlocalEnergySpace E Ω δ γ) :
    nonlocalPoincareConst E Ω δ γ * ‖u.toLp‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_eq_nonlocalEnergyForm]
  exact (Classical.choose_spec (nonlocalEnergyPoincare (E := E) (Ω := Ω) (δ := δ) (γ := γ)
    Fact.out Fact.out Fact.out Fact.out)).2 u

/-- Explicit linear Poincaré bound `‖u.toLp‖ ≤ (Real.sqrt (nonlocalPoincareConst ...))⁻¹ * ‖u‖`. -/
theorem norm_toLp_le_poincare (u : NonlocalEnergySpace E Ω δ γ) :
    ‖u.toLp‖ ≤ (Real.sqrt (nonlocalPoincareConst E Ω δ γ))⁻¹ * ‖u‖ := by
  have hC := nonlocalPoincareConst_pos E Ω δ γ
  have hsq : ‖u.toLp‖ ^ 2 ≤ ((Real.sqrt (nonlocalPoincareConst E Ω δ γ))⁻¹ * ‖u‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hC.le, ← div_eq_inv_mul, le_div_iff₀ hC, mul_comm]
    exact nonlocalPoincareConst_mul_norm_toLp_sq_le E Ω δ γ u
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg u))

/-- Continuous linear embedding $S_{\delta}(\Omega) \to L^2(\widetilde{\Omega}_{\delta})$ with
Poincaré operator norm bound. -/
def toL2ExtendedCLM :
    NonlocalEnergySpace E Ω δ γ →L[ℝ] Lp ℝ 2 (volume.restrict (extendedDomain Ω δ)) :=
  LinearMap.mkContinuous
    { toFun := NonlocalEnergySpace.toLp
      map_add' := NonlocalEnergySpace.toLp_add
      map_smul' := NonlocalEnergySpace.toLp_smul }
    ((Real.sqrt (nonlocalPoincareConst E Ω δ γ))⁻¹)
    (norm_toLp_le_poincare E Ω δ γ)

/-- Evaluation of `toL2ExtendedCLM`. -/
@[simp, grind =]
theorem toL2ExtendedCLM_apply (u : NonlocalEnergySpace E Ω δ γ) :
    toL2ExtendedCLM E Ω δ γ u = u.toLp := by rfl

/-- Poincaré operator norm bound on `toL2ExtendedCLM`. -/
theorem norm_toL2ExtendedCLM_le :
    ‖toL2ExtendedCLM E Ω δ γ‖ ≤ (Real.sqrt (nonlocalPoincareConst E Ω δ γ))⁻¹ :=
  LinearMap.mkContinuous_norm_le _
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_toLp_le_poincare E Ω δ γ)

omit [Nontrivial E] [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ)] in
private theorem restrictToOmegaLp_norm (u : NonlocalEnergySpace E Ω δ γ) :
    ‖((Lp.memLp u.toLp).mono_measure
      (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp‖ = ‖u.toLp‖ := by
  have hae := ((Lp.memLp u.toLp).mono_measure
    (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp
  have hsq : ‖((Lp.memLp u.toLp).mono_measure
      (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp‖ ^ 2 =
      ‖u.toLp‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ x in Ω,
        ⟪(((Lp.memLp u.toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp) x,
         (((Lp.memLp u.toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp) x⟫_ℝ =
        ∫ x in Ω, (u.toLp x) ^ 2 :=
      integral_congr_ae (hae.mono fun x hx ↦ by simp [hx, sq])
    rw [hcongr, u.norm_toLp_restrict_Omega_eq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuous linear embedding $S_{\delta}(\Omega) \to L^2(\Omega)$ obtained by restriction
from $\widetilde{\Omega}_{\delta}$ to $\Omega$. -/
def toL2OmegaCLM :
    NonlocalEnergySpace E Ω δ γ →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u.toLp).mono_measure
        (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        have hu := ((Lp.memLp u.toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp
        have hv := ((Lp.memLp v.toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp
        have huv := ((Lp.memLp (u + v).toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp
        have hsum_lp := ae_mono (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
          (Lp.coeFn_add u.toLp v.toLp)
        filter_upwards [hu, hv, huv, hsum_lp,
          Lp.coeFn_add
            (((Lp.memLp u.toLp).mono_measure
              (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp)
            (((Lp.memLp v.toLp).mono_measure
              (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp v.toLp)]
          with x h1 h2 h3 h4 h5
        rw [h3, NonlocalEnergySpace.toLp_add, h4, h5, Pi.add_apply, Pi.add_apply, h1, h2]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have hu := ((Lp.memLp u.toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp
        have hcu := ((Lp.memLp (c • u).toLp).mono_measure
          (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp
        have hsm_lp := ae_mono (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)
          (Lp.coeFn_smul c u.toLp)
        filter_upwards [hu, hcu, hsm_lp,
          Lp.coeFn_smul c (((Lp.memLp u.toLp).mono_measure
            (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).toLp u.toLp)]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h2, NonlocalEnergySpace.toLp_smul, h3, h4, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1] }
    ((Real.sqrt (nonlocalPoincareConst E Ω δ γ))⁻¹)
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [restrictToOmegaLp_norm]
      exact norm_toLp_le_poincare E Ω δ γ u

/-- Isometric identification `‖toL2OmegaCLM u‖ = ‖u.toLp‖`. -/
theorem norm_toL2OmegaCLM_apply (u : NonlocalEnergySpace E Ω δ γ) :
    ‖toL2OmegaCLM E Ω δ γ u‖ = ‖u.toLp‖ := by
  dsimp only [toL2OmegaCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact restrictToOmegaLp_norm E Ω δ γ u

/-- Almost everywhere agreement of `toL2OmegaCLM u` with `u.toLp` on $\Omega$. -/
theorem toL2OmegaCLM_ae (u : NonlocalEnergySpace E Ω δ γ) :
    toL2OmegaCLM E Ω δ γ u =ᵐ[volume.restrict Ω] u.toLp := by
  dsimp only [toL2OmegaCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ((Lp.memLp u.toLp).mono_measure
    (Measure.restrict_mono (subset_extendedDomain Ω δ) le_rfl)).coeFn_toLp

/-- Poincaré operator norm bound on `toL2OmegaCLM`. -/
theorem norm_toL2OmegaCLM_le :
    ‖toL2OmegaCLM E Ω δ γ‖ ≤ (Real.sqrt (nonlocalPoincareConst E Ω δ γ))⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun u ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [restrictToOmegaLp_norm]
    exact norm_toLp_le_poincare E Ω δ γ u

end HilbertPoincareAndL2

section HilbertAndComplete

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (Ω : Set E) (δ : ℝ) (γ : ℝ → ℝ)
  [Fact (MeasurableSet Ω)] [Fact (Bornology.IsBounded Ω)] [Fact (0 < δ)]
  [Fact (IsNonlocalDiffKernel E γ)]

private theorem ofReal_norm_sq_eq_lintegral (v : NonlocalEnergySpace E Ω δ γ) :
    ENNReal.ofReal (‖v‖ ^ 2) =
      ∫⁻ z : E × E, ENNReal.ofReal
        (nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (v.toLp z.2 - v.toLp z.1) ^ 2)
        ∂((volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))) := by
  have hδ : 0 < δ := Fact.out
  have hγ : IsNonlocalDiffKernel E γ := Fact.out
  have hnn : 0 ≤ᵐ[(volume.restrict (extendedDomain Ω δ)).prod
      (volume.restrict (extendedDomain Ω δ))]
      fun z : E × E ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖ * (v.toLp z.2 - v.toLp z.1) ^ 2 :=
    Filter.Eventually.of_forall fun z ↦
      mul_nonneg (nonlocalDiffKernelScaled_nonneg E hγ.nonneg δ _) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (v.integrable_energy_sq hδ hγ) hnn,
    norm_sq_eq_nonlocalEnergyForm, nonlocalEnergyForm_def]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); ring

/-- **Completeness of `NonlocalEnergySpace`**: under `[Nontrivial E]`, Borel measurability and
boundedness of $\Omega$, $\delta > 0$, and `IsNonlocalDiffKernel E γ`, `NonlocalEnergySpace E Ω δ γ`
is a complete real Hilbert space. -/
instance instCompleteSpaceNonlocalEnergySpace :
    CompleteSpace (NonlocalEnergySpace E Ω δ γ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let μ_int : Measure E := volume.restrict (interactionDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have hδ : 0 < δ := Fact.out
  have hγ : IsNonlocalDiffKernel E γ := Fact.out
  obtain ⟨f, hf_lp⟩ := cauchySeq_tendsto_of_complete
    ((toL2ExtendedCLM E Ω δ γ).uniformContinuous.comp_cauchySeq hu)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hf_lp).exists_seq_tendsto_ae
  have hf_int : f =ᵐ[μ_int] 0 := by
    have hφ_int := ae_mono
      (Measure.restrict_mono (interactionDomain_subset_extendedDomain Ω δ) le_rfl) hφ_ae
    have hall_int : ∀ᵐ x ∂μ_int, ∀ k, (u (φ k)).toLp x = 0 :=
      ae_all_iff.mpr fun k ↦ (u (φ k)).ae_zero_interactionDomain
    filter_upwards [hφ_int, hall_int] with x hlim h0
    exact (tendsto_const_nhds_iff.mp (by simpa [h0] using hlim :
      Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 (f x)))).symm
  let K : E × E → ℝ := fun z ↦ nonlocalDiffKernelScaled E γ δ ‖z.2 - z.1‖
  have hK_meas : Measurable K := hγ.measurable_comp_norm_sub hδ
  have hprod_ae : ∀ᵐ z : E × E ∂ν,
      Filter.Tendsto (fun k ↦ (u (φ k)).toLp z.1) Filter.atTop (𝓝 (f z.1)) ∧
      Filter.Tendsto (fun k ↦ (u (φ k)).toLp z.2) Filter.atTop (𝓝 (f z.2)) :=
    (Measure.quasiMeasurePreserving_fst.ae hφ_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hφ_ae)
  have hmeas_seq : ∀ v : NonlocalEnergySpace E Ω δ γ,
      AEMeasurable (fun z : E × E ↦ ENNReal.ofReal (K z * (v.toLp z.2 - v.toLp z.1) ^ 2)) ν :=
    fun v ↦ (hK_meas.aemeasurable.mul
      ((((Lp.aestronglyMeasurable v.toLp).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).sub
        ((Lp.aestronglyMeasurable v.toLp).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).pow 2).aemeasurable).ennreal_ofReal
  have hf_energy_ae : (fun z : E × E ↦ ENNReal.ofReal (K z * (f z.2 - f z.1) ^ 2)) =ᵐ[ν]
      fun z : E × E ↦ Filter.liminf
        (fun k ↦ ENNReal.ofReal (K z * ((u (φ k)).toLp z.2 - (u (φ k)).toLp z.1) ^ 2))
        Filter.atTop := by
    filter_upwards [hprod_ae] with z ⟨hz1, hz2⟩
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((hz2.sub hz1).pow 2))).liminf_eq.symm
  obtain ⟨R, hR⟩ := (CauchySeq.isBounded_range hu).subset_ball 0
  set M : ℝ := max R 0
  have hM : ∀ k, ‖u (φ k)‖ ≤ M := fun k ↦ by
    have hlt : ‖u (φ k)‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR ⟨φ k, rfl⟩
    exact hlt.le.trans (le_max_left R 0)
  have hf_lt_top : ∫⁻ z : E × E, ENNReal.ofReal (K z * (f z.2 - f z.1) ^ 2) ∂ν < ⊤ := by
    have hfatou : ∫⁻ z : E × E, ENNReal.ofReal (K z * (f z.2 - f z.1) ^ 2) ∂ν ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal (‖u (φ k)‖ ^ 2)) Filter.atTop := by
      simp_rw [ofReal_norm_sq_eq_lintegral]
      rw [lintegral_congr_ae hf_energy_ae]
      exact lintegral_liminf_le' (fun k ↦ hmeas_seq (u (φ k)))
    have hliminf_le : Filter.liminf (fun k ↦ ENNReal.ofReal (‖u (φ k)‖ ^ 2)) Filter.atTop ≤
        ENNReal.ofReal (M ^ 2) :=
      Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall fun k ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM k) 2)).frequently
    exact (hfatou.trans hliminf_le).trans_lt ENNReal.ofReal_lt_top
  let u_lim : NonlocalEnergySpace E Ω δ γ := mkOfMem hf_int hf_lt_top
  refine ⟨u_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsq_le : ‖u n - u_lim‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    have hdiff_ae : (fun z : E × E ↦ ENNReal.ofReal
          (K z * ((u n - u_lim).toLp z.2 - (u n - u_lim).toLp z.1) ^ 2)) =ᵐ[ν]
        fun z : E × E ↦ Filter.liminf
          (fun k ↦ ENNReal.ofReal
            (K z * ((u n - u (φ k)).toLp z.2 - (u n - u (φ k)).toLp z.1) ^ 2))
          Filter.atTop := by
      have hsub_lim := Lp.coeFn_sub (u n).toLp f
      have hall_k1 : ∀ᵐ z : E × E ∂ν, ∀ k,
          (u n - u (φ k)).toLp z.1 = (u n).toLp z.1 - (u (φ k)).toLp z.1 :=
        ae_all_iff.mpr fun k ↦ Measure.quasiMeasurePreserving_fst.ae
          (Lp.coeFn_sub (u n).toLp (u (φ k)).toLp)
      have hall_k2 : ∀ᵐ z : E × E ∂ν, ∀ k,
          (u n - u (φ k)).toLp z.2 = (u n).toLp z.2 - (u (φ k)).toLp z.2 :=
        ae_all_iff.mpr fun k ↦ Measure.quasiMeasurePreserving_snd.ae
          (Lp.coeFn_sub (u n).toLp (u (φ k)).toLp)
      filter_upwards [hprod_ae, Measure.quasiMeasurePreserving_fst.ae hsub_lim,
        Measure.quasiMeasurePreserving_snd.ae hsub_lim, hall_k1, hall_k2]
        with z ⟨hz1, hz2⟩ hl1 hl2 hk1 hk2
      have heq_lim : (u n - u_lim).toLp z.2 - (u n - u_lim).toLp z.1 =
          ((u n).toLp z.2 - f z.2) - ((u n).toLp z.1 - f z.1) := by
        rw [NonlocalEnergySpace.toLp_sub, NonlocalEnergySpace.toLp_mkOfMem hf_int hf_lt_top]
        have h1 : ((u n).toLp - f) z.1 = (u n).toLp z.1 - f z.1 := hl1
        have h2 : ((u n).toLp - f) z.2 = (u n).toLp z.2 - f z.2 := hl2
        rw [h1, h2]
      have heq_seq : (fun k ↦ ENNReal.ofReal
          (K z * ((u n - u (φ k)).toLp z.2 - (u n - u (φ k)).toLp z.1) ^ 2)) =
          fun k ↦ ENNReal.ofReal (K z * (((u n).toLp z.2 - (u (φ k)).toLp z.2) -
            ((u n).toLp z.1 - (u (φ k)).toLp z.1)) ^ 2) := by
        ext k; rw [hk1 k, hk2 k]
      rw [heq_seq, heq_lim]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul
          (((tendsto_const_nhds.sub hz2).sub (tendsto_const_nhds.sub hz1)).pow 2))).liminf_eq.symm
    have hfatou : ENNReal.ofReal (‖u n - u_lim‖ ^ 2) ≤
        Filter.liminf (fun k ↦ ENNReal.ofReal (‖u n - u (φ k)‖ ^ 2)) Filter.atTop := by
      simp_rw [ofReal_norm_sq_eq_lintegral]
      rw [lintegral_congr_ae hdiff_ae]
      exact lintegral_liminf_le' (fun k ↦ hmeas_seq (u n - u (φ k)))
    have hlim_le : Filter.liminf (fun k ↦ ENNReal.ofReal (‖u n - u (φ k)‖ ^ 2)) Filter.atTop ≤
        ENNReal.ofReal ((ε / 2) ^ 2) :=
      Filter.liminf_le_of_frequently_le (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
          (by simpa [dist_eq_norm] using (hN n hn (φ k) (hk.trans (hφ_mono.id_le k))).le)
          2)⟩).frequently
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (ε / 2))).mp (hfatou.trans hlim_le)
  simpa [dist_eq_norm] using (le_of_sq_le_sq hsq_le (half_pos hε).le).trans_lt (half_lt_self hε)

end HilbertAndComplete

end NonlocalEnergySpace

section Witnesses

/-- Membership proof that $\mathbf{1}_{(1/4, 3/4)} \in L^2(\widetilde{\Omega}_{1/2})$ for
$\Omega = (0, 1)$. -/
theorem indicatorIoo_memLp :
    MemLp ((Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) 2
      (volume.restrict (extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))) := by
  refine memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet 1 (Or.inr ?_)
  exact ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne

/-- Underlying $L^2((-1/2, 3/2))$ representative of the indicator $\mathbf{1}_{(1/4, 3/4)}$ for
$\Omega = (0, 1)$ and $\delta = 1/2$. -/
def indicatorIooLp :
    Lp ℝ 2 (volume.restrict (extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))) :=
  indicatorIoo_memLp.toLp _

/-- Definitional formula for `indicatorIooLp`. -/
theorem indicatorIooLp_def :
    indicatorIooLp = indicatorIoo_memLp.toLp _ := by rfl

/-- The indicator $\mathbf{1}_{(1/4, 3/4)}$ belongs to `nonlocalEnergySubmodule (Ioo 0 1) (1 / 2)
constDiffKernel1D`. -/
theorem indicator_Ioo_mem_nonlocalEnergySpace :
    indicatorIooLp ∈ nonlocalEnergySubmodule (Set.Ioo (0 : ℝ) 1) (1 / 2) constDiffKernel1D := by
  let μ_int : Measure ℝ := volume.restrict (interactionDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))
  have hae_int : indicatorIooLp =ᵐ[μ_int]
      (Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) :=
    ae_mono (Measure.restrict_mono
      (interactionDomain_subset_extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2)) le_rfl)
      indicatorIoo_memLp.coeFn_toLp
  have hu_int : indicatorIooLp =ᵐ[μ_int] 0 := by
    have hmem_int : ∀ᵐ x ∂μ_int, x ∈ interactionDomain (Set.Ioo (0 : ℝ) 1) (1 / 2) :=
      ae_restrict_mem (measurableSet_interactionDomain measurableSet_Ioo (1 / 2))
    filter_upwards [hae_int, hmem_int] with x hx1 hx2
    rw [interactionDomain_Ioo_zero_one] at hx2
    have hnot : x ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ) := by
      rcases hx2 with h1 | h2 <;> intro hmem'
      · linarith [h1.2, hmem'.1]
      · linarith [h2.1, hmem'.2]
    rw [hx1, Set.indicator_of_notMem hnot, Pi.zero_apply]
  exact mem_nonlocalEnergySubmodule_of_bdd (by norm_num) (Metric.isBounded_Ioo 0 1) (3 / 2)
    (fun r _ ↦ constDiffKernel1D_le r) hu_int

/-- Concrete nonzero element of `NonlocalEnergySpace ℝ (Set.Ioo 0 1) (1 / 2) constDiffKernel1D`. -/
def indicatorIoo : NonlocalEnergySpace ℝ (Set.Ioo (0 : ℝ) 1) (1 / 2) constDiffKernel1D :=
  ⟨⟨indicatorIooLp, indicator_Ioo_mem_nonlocalEnergySpace⟩⟩

/-- Underlying `toLp` element of `indicatorIoo`. -/
@[simp, grind =]
theorem toLp_indicatorIoo : indicatorIoo.toLp = indicatorIooLp := by rfl

/-- The concrete indicator element `indicatorIoo` is nonzero. -/
theorem indicatorIoo_ne_zero : indicatorIoo ≠ 0 := by
  intro h0
  have hlp0 : indicatorIooLp = 0 := by
    have h1 := congrArg NonlocalEnergySpace.toLp h0
    rwa [toLp_indicatorIoo, NonlocalEnergySpace.toLp_zero] at h1
  let μ_ext : Measure ℝ := volume.restrict (extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))
  let μ_sub : Measure ℝ := volume.restrict (Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ))
  have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ) ⊆ extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2) :=
    fun _ hx ↦ subset_extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : μ_sub ≤ μ_ext := Measure.restrict_mono hsub le_rfl
  have hae_sub : ∀ᵐ x ∂μ_sub, (1 : ℝ) = 0 := by
    filter_upwards [ae_mono hle indicatorIoo_memLp.coeFn_toLp,
      ae_mono hle (hlp0 ▸ Lp.coeFn_zero ℝ 2 μ_ext),
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    have h1' : indicatorIooLp x = 1 := by
      rw [indicatorIooLp_def]
      exact h1.trans (Set.indicator_of_mem hx _)
    rw [← h1', h2, Pi.zero_apply]
  have hvol0 : volume (Set.Ioo (1 / 4 : ℝ) (3 / 4 : ℝ)) = 0 := by
    simpa [μ_sub, Measure.restrict_apply_univ] using ae_iff.mp hae_sub
  rw [Real.volume_Ioo] at hvol0
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 4)).ne' hvol0

/-- Nontriviality of the 1D nonlocal energy space `NonlocalEnergySpace ℝ (Ioo 0 1) (1 / 2)
constDiffKernel1D`. -/
theorem nontrivial_nonlocalEnergySpace_Ioo :
    Nontrivial (NonlocalEnergySpace ℝ (Set.Ioo (0 : ℝ) 1) (1 / 2) constDiffKernel1D) :=
  ⟨⟨indicatorIoo, 0, indicatorIoo_ne_zero⟩⟩

/-- Constant $1$ in $L^2(\widetilde{\Omega}_{\delta})$ for $\Omega = (0, 1)$, $\delta = 1/2$. -/
def constOneIooLp :
    Lp ℝ 2 (volume.restrict (extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))) :=
  have _ : IsFiniteMeasure (volume.restrict (extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))) :=
    isFiniteMeasure_restrict.mpr
      (isBounded_extendedDomain (Metric.isBounded_Ioo 0 1) (1 / 2)).measure_lt_top.ne
  (memLp_const (1 : ℝ)).toLp _

/-- Negative witness: constant $1$ fails the exterior volume constraint on
$\Omega_{\delta} = (-1/2, 0] \cup [1, 3/2)$ and hence does not belong to
`nonlocalEnergySubmodule`. -/
theorem not_constOne_mem_nonlocalEnergySubmodule :
    constOneIooLp ∉ nonlocalEnergySubmodule (Set.Ioo (0 : ℝ) 1) (1 / 2) constDiffKernel1D := by
  intro hmem
  rw [mem_nonlocalEnergySubmodule_iff] at hmem
  let μ_ext : Measure ℝ := volume.restrict (extendedDomain (Set.Ioo (0 : ℝ) 1) (1 / 2))
  let μ_sub : Measure ℝ := volume.restrict (Set.Ico (1 : ℝ) (3 / 2 : ℝ))
  have _ : IsFiniteMeasure μ_ext :=
    isFiniteMeasure_restrict.mpr
      (isBounded_extendedDomain (Metric.isBounded_Ioo 0 1) (1 / 2)).measure_lt_top.ne
  have hae1 : constOneIooLp =ᵐ[μ_ext] (fun _ ↦ (1 : ℝ)) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hsub_int : Set.Ico (1 : ℝ) (3 / 2 : ℝ) ⊆ interactionDomain (Set.Ioo (0 : ℝ) 1) (1 / 2) := by
    rw [interactionDomain_Ioo_zero_one]; intro x hx; exact Or.inr ⟨hx.1, by linarith [hx.2]⟩
  have hae_sub : ∀ᵐ x ∂μ_sub, (1 : ℝ) = 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono (hsub_int.trans
      (interactionDomain_subset_extendedDomain _ _)) le_rfl) hae1,
      ae_mono (Measure.restrict_mono hsub_int le_rfl) hmem.1] with x h1 h2
    exact h1.symm.trans h2
  have hvol0 : volume (Set.Ico (1 : ℝ) (3 / 2 : ℝ)) = 0 := by
    simpa [μ_sub, Measure.restrict_apply_univ] using ae_iff.mp hae_sub
  rw [Real.volume_Ico] at hvol0
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2 - 1)).ne' hvol0

/-- Sharpness of `[Nontrivial E]`: on the zero-dimensional space `EuclideanSpace ℝ (Fin 0)`,
the zero kernel is a valid `IsNonlocalDiffKernel`, yet there exists a nonzero element of
`NonlocalEnergySpace` with zero nonlocal energy. -/
theorem exists_nonzero_zero_energy_fin_zero :
    IsNonlocalDiffKernel (EuclideanSpace ℝ (Fin 0)) (fun _ ↦ 0) ∧
      ∃ u : NonlocalEnergySpace (EuclideanSpace ℝ (Fin 0)) Set.univ 1 (fun _ ↦ 0),
        u ≠ 0 ∧ nonlocalEnergyForm u u = 0 := by
  have hγ : IsNonlocalDiffKernel (EuclideanSpace ℝ (Fin 0)) (fun _ ↦ 0) := by
    rw [isNonlocalDiffKernel_iff]
    refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ le_rfl, ?_, ?_⟩
    · simp [IntegrableOn]
    · simp [Module.finrank_zero_of_subsingleton]
  refine ⟨hγ, ?_⟩
  let E0 := EuclideanSpace ℝ (Fin 0)
  have hext : extendedDomain (Set.univ : Set E0) 1 = Set.univ := by
    rw [extendedDomain_def]; ext x; simp
  have hint : interactionDomain (Set.univ : Set E0) 1 = ∅ := by
    rw [interactionDomain_def]; ext x; simp
  let μ_ext : Measure E0 := volume.restrict (extendedDomain (Set.univ : Set E0) 1)
  have huniv_ball : (Set.univ : Set E0) ⊆ Metric.ball (0 : E0) 1 := fun x _ ↦ by
    rw [Subsingleton.elim x 0]; simp
  have hvol_lt_top : volume (extendedDomain (Set.univ : Set E0) 1) < ⊤ := by
    rw [hext]
    exact (measure_mono huniv_ball).trans_lt measure_ball_lt_top
  have _ : IsFiniteMeasure μ_ext := isFiniteMeasure_restrict.mpr hvol_lt_top.ne
  let u₀ : Lp ℝ 2 μ_ext := (memLp_const (1 : ℝ)).toLp _
  have hu₀_int : u₀ =ᵐ[volume.restrict (interactionDomain (Set.univ : Set E0) 1)] 0 := by
    rw [hint, Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
  have hu₀_fin : ∫⁻ z : E0 × E0, ENNReal.ofReal
      (nonlocalDiffKernelScaled E0 (fun _ ↦ 0) 1 ‖z.2 - z.1‖ * (u₀ z.2 - u₀ z.1) ^ 2)
      ∂(μ_ext.prod μ_ext) < ⊤ := by
    simp [nonlocalDiffKernelScaled_def]
  let u : NonlocalEnergySpace E0 Set.univ 1 (fun _ ↦ 0) :=
    NonlocalEnergySpace.mkOfMem hu₀_int hu₀_fin
  refine ⟨u, ?_, ?_⟩
  · intro h0
    have hlp0 : u₀ = 0 := by
      have h1 := congrArg NonlocalEnergySpace.toLp h0
      simpa [u] using h1
    have hae_one : ∀ᵐ _ : E0 ∂μ_ext, (1 : ℝ) = 0 := by
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp,
        hlp0 ▸ Lp.coeFn_zero ℝ 2 μ_ext] with x h1 h2
      exact h1.symm.trans h2
    have hμ0 : μ_ext Set.univ = 0 := by simpa using ae_iff.mp hae_one
    have hvol_pos : 0 < μ_ext Set.univ := by
      rw [Measure.restrict_apply MeasurableSet.univ, hext, Set.univ_inter]
      exact IsOpen.measure_pos volume isOpen_univ ⟨0, Set.mem_univ _⟩
    exact hvol_pos.ne' hμ0
  · simp [nonlocalEnergyForm_def, nonlocalDiffKernelScaled_def]

private theorem edge_indicator_diff_zero {L x y : ℝ}
    (hx : x ∉ Set.Icc (-1 : ℝ) 1 ∪ Set.Icc (L - 1) (L + 1)) (hdist : |y - x| ≤ 1) :
    (Set.Ioo (0 : ℝ) L).indicator (fun _ ↦ (1 : ℝ)) y -
      (Set.Ioo (0 : ℝ) L).indicator (fun _ ↦ (1 : ℝ)) x = 0 := by
  simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hx
  have hbd := abs_le.mp hdist
  rcases lt_or_ge x (-1) with hlt | hge
  · have hx1 : x ∉ Set.Ioo 0 L := fun h ↦ by linarith [h.1]
    have hy1 : y ∉ Set.Ioo 0 L := fun h ↦ by linarith [h.1]
    simp [hx1, hy1]
  · have hgt1 : 1 < x := hx.1 hge
    rcases lt_or_ge x (L - 1) with hlt2 | hge2
    · have hx1 : x ∈ Set.Ioo 0 L := ⟨by linarith, by linarith⟩
      have hy1 : y ∈ Set.Ioo 0 L := ⟨by linarith, by linarith⟩
      simp [hx1, hy1]
    · have hgtL : L + 1 < x := hx.2 hge2
      have hx1 : x ∉ Set.Ioo 0 L := fun h ↦ by linarith [h.2]
      have hy1 : y ∉ Set.Ioo 0 L := fun h ↦ by linarith [h.2]
      simp [hx1, hy1]

/-- Sharpness of `Bornology.IsBounded Ω`: on the unbounded domain $\Omega = \mathbb{R}$ with
horizon $\delta = 1$ and kernel `constDiffKernel1D`, no positive Poincaré constant $C > 0$
satisfies $C \|u\|_{L^2(\mathbb{R})}^2 \le \mathcal{E}_{1, \gamma}(u, u)$ for all $u \in
S_1(\mathbb{R})$. -/
theorem not_exists_poincare_univ_real :
    ¬ ∃ C > 0, ∀ u : NonlocalEnergySpace ℝ Set.univ 1 constDiffKernel1D,
      C * ‖u.toLp‖ ^ 2 ≤ nonlocalEnergyForm u u := by
  rintro ⟨C, hC_pos, hC⟩
  have hext : extendedDomain (Set.univ : Set ℝ) 1 = Set.univ := by
    rw [extendedDomain_def]; ext x; simp
  have hint : interactionDomain (Set.univ : Set ℝ) 1 = ∅ := by
    rw [interactionDomain_def]; ext x; simp
  let μ_ext : Measure ℝ := volume.restrict (extendedDomain (Set.univ : Set ℝ) 1)
  have hμ_eq : μ_ext = volume := by dsimp only [μ_ext]; rw [hext, Measure.restrict_univ]
  obtain ⟨n, hn⟩ := exists_nat_gt (24 / C)
  let L : ℝ := (n : ℝ) + 2
  let f : ℝ → ℝ := (Set.Ioo (0 : ℝ) L).indicator (fun _ ↦ 1)
  have hf_mem : MemLp f 2 μ_ext := by
    rw [hμ_eq]
    exact memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet 1
      (Or.inr measure_Ioo_lt_top.ne)
  let u₀ : Lp ℝ 2 μ_ext := hf_mem.toLp f
  have hu₀_ae : u₀ =ᵐ[μ_ext] f := hf_mem.coeFn_toLp
  let S_edge : Set ℝ := Set.Icc (-1 : ℝ) 1 ∪ Set.Icc (L - 1) (L + 1)
  have hS_meas : MeasurableSet S_edge := measurableSet_Icc.union measurableSet_Icc
  have hS_vol : volume S_edge ≤ 4 := by
    calc volume S_edge
        ≤ volume (Set.Icc (-1 : ℝ) 1) + volume (Set.Icc (L - 1) (L + 1)) := measure_union_le _ _
      _ = 2 + 2 := by rw [Real.volume_Icc, Real.volume_Icc]; norm_num
      _ = 4 := by norm_num
  have hsupport : ∀ z : ℝ × ℝ,
      nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ * (f z.2 - f z.1) ^ 2 ≤
      if z ∈ S_edge ×ˢ S_edge then (3 / 2 : ℝ) else 0 := fun z ↦ by
    split_ifs with hz
    · have hK_le : nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ ≤ (3 / 2 : ℝ) := by
        rw [nonlocalDiffKernelScaled_def]; split_ifs
        · rw [Module.finrank_self ℝ]
          simpa using constDiffKernel1D_le (‖z.2 - z.1‖ / 1)
        · norm_num
      have hf_sq : (f z.2 - f z.1) ^ 2 ≤ 1 := by
        dsimp [f]
        by_cases h1 : z.1 ∈ Set.Ioo (0 : ℝ) L <;> by_cases h2 : z.2 ∈ Set.Ioo (0 : ℝ) L <;>
          simp [h1, h2]
      have hmul := mul_le_mul hK_le hf_sq (sq_nonneg _) (by norm_num)
      simpa using hmul
    · have h0 : nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ *
          (f z.2 - f z.1) ^ 2 = 0 := by
        by_cases hdist : ‖z.2 - z.1‖ ≤ 1
        · have hdist' : |z.2 - z.1| ≤ 1 := by simpa [Real.norm_eq_abs] using hdist
          by_cases hz1 : z.1 ∈ S_edge
          · have hdiff := edge_indicator_diff_zero (L := L) (x := z.2) (y := z.1)
              (fun h2 ↦ hz ⟨hz1, h2⟩) (by rwa [abs_sub_comm])
            have hdiff' : f z.2 - f z.1 = 0 := by
              rw [← neg_sub (f z.1) (f z.2)]; dsimp [f]; rw [hdiff, neg_zero]
            simp [hdiff']
          · rw [edge_indicator_diff_zero hz1 hdist']; ring
        · rw [nonlocalDiffKernelScaled_apply_of_gt ℝ constDiffKernel1D (lt_of_not_ge hdist),
            zero_mul]
      exact h0.le
  have hint_bound : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal
      (nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ * (u₀ z.2 - u₀ z.1) ^ 2)
      ∂(μ_ext.prod μ_ext) ≤ ENNReal.ofReal 24 := by
    have hae : (fun z : ℝ × ℝ ↦ ENNReal.ofReal
        (nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ * (u₀ z.2 - u₀ z.1) ^ 2)) =ᵐ[
          μ_ext.prod μ_ext]
        fun z : ℝ × ℝ ↦ ENNReal.ofReal
          (nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ * (f z.2 - f z.1) ^ 2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu₀_ae,
        Measure.quasiMeasurePreserving_snd.ae hu₀_ae] with z h1 h2; rw [h1, h2]
    rw [lintegral_congr_ae hae]
    have hset : ∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (if z ∈ S_edge ×ˢ S_edge then (3 / 2 : ℝ) else 0) ∂(μ_ext.prod μ_ext) =
        ENNReal.ofReal (3 / 2 : ℝ) * (μ_ext.prod μ_ext) (S_edge ×ˢ S_edge) := by
      have hind : (fun z : ℝ × ℝ ↦
          ENNReal.ofReal (if z ∈ S_edge ×ˢ S_edge then (3 / 2 : ℝ) else 0)) =
          (S_edge ×ˢ S_edge).indicator (fun _ ↦ ENNReal.ofReal (3 / 2 : ℝ)) := by
        ext z; by_cases hz : z ∈ S_edge ×ˢ S_edge <;> simp [hz]
      rw [hind, lintegral_indicator (hS_meas.prod hS_meas), lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hprod_le : (μ_ext.prod μ_ext) (S_edge ×ˢ S_edge) ≤ 16 := by
      rw [Measure.prod_prod, hμ_eq]
      calc volume S_edge * volume S_edge ≤ 4 * 4 := mul_le_mul' hS_vol hS_vol
        _ = 16 := by norm_num
    calc ∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          (nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ * (f z.2 - f z.1) ^ 2)
          ∂(μ_ext.prod μ_ext)
        ≤ ENNReal.ofReal (3 / 2 : ℝ) * (μ_ext.prod μ_ext) (S_edge ×ˢ S_edge) :=
          hset ▸ lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hsupport z)
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) * 16 := by gcongr
      _ = ENNReal.ofReal 24 := by
          rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hu₀_int : u₀ =ᵐ[volume.restrict (interactionDomain (Set.univ : Set ℝ) 1)] 0 := by
    rw [hint, Measure.restrict_empty, ae_zero]; exact Filter.eventually_bot
  let u : NonlocalEnergySpace ℝ Set.univ 1 constDiffKernel1D :=
    NonlocalEnergySpace.mkOfMem hu₀_int (hint_bound.trans_lt ENNReal.ofReal_lt_top)
  have hu_toLp : u.toLp = u₀ :=
    NonlocalEnergySpace.toLp_mkOfMem hu₀_int (hint_bound.trans_lt ENNReal.ofReal_lt_top)
  have hnorm_sq : ‖u.toLp‖ ^ 2 = L := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ x, ⟪u.toLp x, u.toLp x⟫_ℝ ∂μ_ext = ∫ x, (f x) ^ 2 ∂volume := by
      conv_rhs => rw [← hμ_eq]
      refine integral_congr_ae (hu₀_ae.mono fun x hx ↦ ?_)
      rw [hu_toLp]
      change u₀ x * u₀ x = (f x) ^ 2; rw [hx, sq]
    have hfsq : (fun x ↦ (f x) ^ 2) = (Set.Ioo (0 : ℝ) L).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) L <;> simp [f, hx]
    rw [hcongr, hfsq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by dsimp [L]; linarith)]
    ring
  have henergy_le : nonlocalEnergyForm u u ≤ 24 := by
    have hint_sq := u.integrable_energy_sq one_pos isNonlocalDiffKernel_constDiffKernel1D
    have hnn : 0 ≤ᵐ[μ_ext.prod μ_ext] fun z : ℝ × ℝ ↦
        nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ *
          (u.toLp z.2 - u.toLp z.1) ^ 2 :=
      Filter.Eventually.of_forall fun z ↦ mul_nonneg
        (nonlocalDiffKernelScaled_nonneg ℝ isNonlocalDiffKernel_constDiffKernel1D.nonneg 1 _)
        (sq_nonneg _)
    have hint_eq : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        (nonlocalDiffKernelScaled ℝ constDiffKernel1D 1 ‖z.2 - z.1‖ *
          (u.toLp z.2 - u.toLp z.1) ^ 2) ∂(μ_ext.prod μ_ext) =
        ENNReal.ofReal (nonlocalEnergyForm u u) := by
      dsimp only [μ_ext]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq hnn, nonlocalEnergyForm_def]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_); ring
    rw [← hu_toLp] at hint_bound
    rw [hint_eq] at hint_bound
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hint_bound
  have hmain := hC u
  rw [hnorm_sq] at hmain
  have hcontra : 24 < C * L := (div_lt_iff₀' hC_pos).mp (hn.trans (by dsimp [L]; linarith))
  linarith

end Witnesses

end NonlocalPDE

end
