module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Circle Spectral Measure, Eigenspaces, and Spectral Riemann–Lebesgue Decay of Unitary Operators

For a unitary operator `U : H →L[ℂ] H` on a complex Hilbert space `H`, this module constructs the
normalized Borel Haar probability measure `Circle.haarCircle` on `Circle` and the pushed-forward
Borel projection-valued spectral measure `ContinuousLinearMap.circleSpectralPVM` on `Circle`,
establishing unitary power functional calculus, singleton eigenspace projections, spectral
Riemann–Lebesgue decay, weak-operator decay on locally absolutely continuous Borel sets,
accumulation-point persistence in the deflated spectrum, and concrete coordinate-multiplication
and identity sharpness witnesses, all proved under standard Lean axioms.

## Main declarations

- Circle Haar measure and Riemann–Lebesgue decay (`Circle`): `haarCircle`, `haarCircle_def`,
  `measurableEquivAddCircleOne`, `measurableEquivAddCircleOne_def`,
  `measurableEquivAddCircleOne_apply`, `measurableEmbedding_toCircle_one`,
  `instIsProbabilityMeasureHaarCircle`, `instNoAtomsHaarCircle`, `haarCircle_singleton`,
  `instIsOpenPosMeasureHaarCircle`, `integrable_haarCircle_iff`, `integral_haarCircle`,
  `tendsto_integral_pow_mul_haarCircle`.
- Unitary circle spectral measure and eigenspaces (`ContinuousLinearMap`):
  `mem_unitSphere_of_mem_spectrum_of_mem_unitary`, `isStarNormal_of_mem_unitary`,
  `spectrumToCircle`, `coe_spectrumToCircle`, `continuous_spectrumToCircle`,
  `measurable_spectrumToCircle`, `circleSpectralPVM`, `circleSpectralPVM_def`,
  `circleSpectralPVM_proj`, `circleSpectralPVM_diag`, `integral_circleSpectralPVM`,
  `commute_circleSpectralPVM_proj`, `integral_circleSpectralPVM_pow`,
  `inner_pow_eq_integral_circleSpectralPVM_diag`, `norm_sq_integral_circleSpectralPVM_apply`,
  `ker_sub_smul_eq_range_circleSpectralPVM_singleton`,
  `circleSpectralPVM_proj_singleton_eq_starProjection`, `instCompleteSpaceEqLocusOne`,
  `circleSpectralPVM_proj_one_eq_starProjection_eqLocus`,
  `comp_circleSpectralPVM_proj_singleton`, `comp_circleSpectralPVM_proj_one`,
  `circleSpectralPVM_proj_one_comp`, `circleSpectralPVM_diag_sub_proj_singleton_apply_singleton`,
  `pow_comp_circleSpectralPVM_proj_compl_one`.
- Weak-operator decay and accumulation-point spectrum (`ContinuousLinearMap`):
  `tendsto_inner_pow_comp_circleSpectralPVM_proj_zero`,
  `tendsto_inner_pow_comp_circleSpectralPVM_proj_zero_left`,
  `mem_spectrum_comp_circleSpectralPVM_proj_compl_singleton_of_accPt`.
- Coordinate multiplication unitary and sharpness witnesses (`Circle`, `ContinuousLinearMap`):
  `Circle.memLp_mulZ`, `Circle.mulZUnitary`, `Circle.mulZUnitary_def`, `Circle.coeFn_mulZUnitary`,
  `Circle.mulZUnitary_mem_unitary`, `Circle.constOneLp`, `Circle.constOneLp_def`,
  `Circle.coeFn_constOneLp`, `Circle.circleSpectralPVM_diag_mulZUnitary`,
  `Circle.circleSpectralPVM_diag_mulZUnitary_constOneLp`, `Circle.spectrum_mulZUnitary`,
  `Circle.accPt_spectrum_mulZUnitary`, `Circle.accPt_one_spectrum_mulZUnitary`,
  `Circle.mem_spectrum_mulZUnitary_comp_proj_compl_one`,
  `Circle.tendsto_inner_pow_mulZUnitary_zero`,
  `ContinuousLinearMap.exists_not_tendsto_inner_pow_id_zero`.

## References

* Moacir Aloisio, Silas L. de Carvalho, César R. de Oliveira, Edson Souza, *On spectral measures
  and convergence rates in von Neumann's Ergodic Theorem*, arXiv:2209.05290 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal Real

/-! ### Normalized Haar probability measure and Riemann–Lebesgue decay on `Circle` -/

namespace Circle

private instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Normalized Borel Haar probability measure on `Circle`, pushing `AddCircle.haarAddCircle` on
`AddCircle (1 : ℝ)` forward along `AddCircle.toCircle`. -/
def haarCircle : Measure Circle :=
  Measure.map (AddCircle.toCircle (T := (1 : ℝ))) (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-- Definitional equality for `Circle.haarCircle`. -/
theorem haarCircle_def : haarCircle =
    Measure.map (AddCircle.toCircle (T := 1)) (AddCircle.haarAddCircle (T := 1)) := (rfl)

/-- Measurable equivalence `AddCircle (1 : ℝ) ≃ᵐ Circle` induced by `AddCircle.homeomorphCircle`. -/
def measurableEquivAddCircleOne : AddCircle (1 : ℝ) ≃ᵐ Circle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toMeasurableEquiv

/-- Definitional equality for `Circle.measurableEquivAddCircleOne`. -/
theorem measurableEquivAddCircleOne_def : measurableEquivAddCircleOne =
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).toMeasurableEquiv := (rfl)

/-- Evaluation of `Circle.measurableEquivAddCircleOne` agrees with `AddCircle.toCircle`. -/
@[simp, grind =] theorem measurableEquivAddCircleOne_apply (t : AddCircle (1 : ℝ)) :
    measurableEquivAddCircleOne t = AddCircle.toCircle t :=
  AddCircle.homeomorphCircle_apply one_ne_zero t

private lemma coe_measurableEquivAddCircleOne :
    (measurableEquivAddCircleOne : AddCircle (1 : ℝ) → Circle) =
      AddCircle.toCircle (T := (1 : ℝ)) := funext measurableEquivAddCircleOne_apply

/-- `AddCircle.toCircle : AddCircle (1 : ℝ) → Circle` is a measurable embedding. -/
theorem measurableEmbedding_toCircle_one :
    MeasurableEmbedding (AddCircle.toCircle (T := (1 : ℝ))) :=
  coe_measurableEquivAddCircleOne ▸ measurableEquivAddCircleOne.measurableEmbedding

/-- Normalized Haar measure `Circle.haarCircle` on `Circle` is a probability measure. -/
instance instIsProbabilityMeasureHaarCircle : IsProbabilityMeasure haarCircle := by
  rw [haarCircle_def]
  exact (Measure.isProbabilityMeasure_map_iff AddCircle.continuous_toCircle.aemeasurable).2
    inferInstance

/-- Normalized Haar measure `Circle.haarCircle` on `Circle` has no atoms (`NullSingletonClass`). -/
instance instNoAtomsHaarCircle : NullSingletonClass haarCircle where
  measure_singleton w := by
    let t : AddCircle (1 : ℝ) := measurableEquivAddCircleOne.symm w
    have hpre : (AddCircle.toCircle (T := (1 : ℝ))) ⁻¹' {w} = {t} := by
      ext x
      rw [mem_preimage, mem_singleton_iff, ← measurableEquivAddCircleOne_apply,
        ← measurableEquivAddCircleOne.eq_symm_apply, mem_singleton_iff]
    rw [haarCircle_def, Measure.map_apply AddCircle.continuous_toCircle.measurable
      (measurableSet_singleton w), hpre]
    simp

/-- Every singleton on `Circle` has zero `Circle.haarCircle` measure. -/
theorem haarCircle_singleton (w : Circle) : haarCircle {w} = 0 := measure_singleton w

/-- Normalized Haar measure `Circle.haarCircle` is positive on nonempty open subsets of `Circle`. -/
instance instIsOpenPosMeasureHaarCircle : Measure.IsOpenPosMeasure haarCircle where
  open_pos U hU hne := by
    obtain ⟨w, hw⟩ := hne
    rw [haarCircle_def,
      Measure.map_apply AddCircle.continuous_toCircle.measurable hU.measurableSet]
    refine (hU.preimage AddCircle.continuous_toCircle).measure_ne_zero _
      ⟨measurableEquivAddCircleOne.symm w, ?_⟩
    simpa [mem_preimage, ← measurableEquivAddCircleOne_apply] using hw

/-- Integrability against `Circle.haarCircle` is equivalent to integrability of the pullback along
`AddCircle.toCircle` against `AddCircle.haarAddCircle`. -/
theorem integrable_haarCircle_iff {E : Type*} [NormedAddCommGroup E] {f : Circle → E} :
    Integrable f haarCircle ↔
      Integrable (fun t : AddCircle (1 : ℝ) ↦ f (AddCircle.toCircle t))
        (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  haarCircle_def ▸ measurableEmbedding_toCircle_one.integrable_map_iff

/-- Bochner integrals against `Circle.haarCircle` pull back along `AddCircle.toCircle` to
`AddCircle.haarAddCircle` on `AddCircle (1 : ℝ)`. -/
theorem integral_haarCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Circle → E) :
    ∫ z : Circle, f z ∂haarCircle =
      ∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t)
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  haarCircle_def ▸ measurableEmbedding_toCircle_one.integral_map f

private lemma fourier_natCast_apply_one (j : ℕ) (t : AddCircle (1 : ℝ)) :
    AddCircle.fourier (j : ℤ) t = (AddCircle.toCircle t : ℂ) ^ j := by
  induction j with
  | zero => simp
  | succ k ih => push_cast; rw [AddCircle.fourier_add, ih, AddCircle.fourier_one, pow_succ]

private lemma fourierCoeff_neg_natCast_eq_integral (g : AddCircle (1 : ℝ) → ℂ) (j : ℕ) :
    AddCircle.fourierCoeff g (-(j : ℤ)) =
      ∫ t : AddCircle (1 : ℝ), (AddCircle.toCircle t : ℂ) ^ j * g t
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  unfold AddCircle.fourierCoeff; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [neg_neg, fourier_natCast_apply_one, smul_eq_mul]

private lemma norm_fourierCoeff_sub_le {g h : AddCircle (1 : ℝ) → ℂ}
    (hg : Integrable g (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (hh : Integrable h (AddCircle.haarAddCircle (T := (1 : ℝ)))) (n : ℤ) :
    ‖AddCircle.fourierCoeff g n - AddCircle.fourierCoeff h n‖ ≤
      ∫ t : AddCircle (1 : ℝ), ‖g t - h t‖ ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := by
  have hsub : AddCircle.fourierCoeff g n - AddCircle.fourierCoeff h n =
      ∫ t : AddCircle (1 : ℝ), AddCircle.fourier (-n) t • (g t - h t)
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := by
    unfold AddCircle.fourierCoeff
    rw [← integral_sub (hg.fourier_smul (-n)) (hh.fourier_smul (-n))]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae ?_))
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only
  have hfn : ‖AddCircle.fourier (-n) t‖ = 1 := Circle.norm_coe (AddCircle.toCircle ((-n) • t))
  rw [norm_smul, hfn, one_mul]

private lemma tendsto_fourierCoeff_neg_natCast_of_continuous (φ : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun j : ℕ ↦ AddCircle.fourierCoeff (⇑φ) (-(j : ℤ))) atTop (𝓝 0) := by
  let h₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) ℂ φ
  have hcoeff : AddCircle.fourierCoeff (⇑h₂) = AddCircle.fourierCoeff (⇑φ) :=
    AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ φ)
  have hsq : Tendsto (fun j : ℕ ↦ ‖AddCircle.fourierCoeff (⇑φ) (-(j : ℤ))‖ ^ 2) atTop (𝓝 0) := by
    rw [← hcoeff]
    refine (AddCircle.hasSum_sq_fourierCoeff h₂).summable.tendsto_cofinite_zero.comp ?_
    exact Nat.cofinite_eq_atTop ▸
      Function.Injective.tendsto_cofinite fun a b hab ↦ Int.ofNat.inj (neg_inj.1 hab)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Spectral Riemann–Lebesgue lemma on the unit circle**: for every `haarCircle`-integrable
function `f : Circle → ℂ`, `∫ z, z ^ j * f z ∂Circle.haarCircle → 0` as `j → ∞`. -/
theorem tendsto_integral_pow_mul_haarCircle {f : Circle → ℂ} (hf : Integrable f haarCircle) :
    Tendsto (fun j : ℕ ↦ ∫ z : Circle, (z : ℂ) ^ j * f z ∂haarCircle) atTop (𝓝 0) := by
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := (1 : ℝ))
  let g : AddCircle (1 : ℝ) → ℂ := fun t ↦ f (AddCircle.toCircle t)
  have hg : Integrable g μ := integrable_haarCircle_iff.1 hf
  have heq : (fun j : ℕ ↦ ∫ z : Circle, (z : ℂ) ^ j * f z ∂haarCircle) =
      fun j : ℕ ↦ AddCircle.fourierCoeff g (-(j : ℤ)) := by
    ext j; rw [integral_haarCircle, fourierCoeff_neg_natCast_eq_integral]
  rw [heq, Metric.tendsto_nhds]; intro ε hε
  let g₁ : Lp ℂ 1 μ := (memLp_one_iff_integrable.2 hg).toLp g
  have hdense := ContinuousMap.toLp_denseRange ℂ μ ℂ ENNReal.one_ne_top g₁
  rw [Metric.mem_closure_iff] at hdense
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := hdense (ε / 2) (half_pos hε)
  let φ₁ : Lp ℂ 1 μ := ContinuousMap.toLp (E := ℂ) 1 μ ℂ φ
  have hφ_int : Integrable (⇑φ) μ :=
    .of_bound φ.continuous.aestronglyMeasurable ‖φ‖ (Eventually.of_forall φ.norm_coe_le_norm)
  have hL1_dist : ∫ t : AddCircle (1 : ℝ), ‖g t - φ t‖ ∂μ < ε / 2 := by
    have hae : (fun t ↦ ‖g t - φ t‖) =ᵐ[μ] fun t ↦ ‖(g₁ - φ₁ : Lp ℂ 1 μ) t‖ := by
      filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.2 hg),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ φ, Lp.coeFn_sub g₁ φ₁] with t hgt hφt hsub
      rw [hsub, Pi.sub_apply, hgt, hφt]
    rw [integral_congr_ae hae, ← L1.norm_eq_integral_norm (g₁ - φ₁)]
    simpa [dist_eq_norm] using hdist
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_fourierCoeff_neg_natCast_of_continuous φ)
    (ε / 2) (half_pos hε)] with j hj
  rw [dist_zero_right] at hj ⊢
  calc
    ‖AddCircle.fourierCoeff g (-(j : ℤ))‖
        ≤ (∫ t : AddCircle (1 : ℝ), ‖g t - φ t‖ ∂μ) + ‖AddCircle.fourierCoeff (⇑φ) (-(j : ℤ))‖ :=
        (norm_le_norm_sub_add _ _).trans (add_le_add (norm_fourierCoeff_sub_le hg hφ_int _) le_rfl)
    _ < ε / 2 + ε / 2 := add_lt_add hL1_dist hj
    _ = ε := add_halves ε

end Circle

/-! ### Circle spectral measure, eigenspaces, and WOT decay of unitary operators -/

namespace ContinuousLinearMap

section UnitaryCircle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sharpness witness for local absolute continuity: on any nontrivial complex inner product space
`H`, `ContinuousLinearMap.id ℂ H` has a vector `ψ` whose diagonal matrix elements
`⟪ψ, (id ^ j) ψ⟫_ℂ` do not converge to `0`. -/
theorem exists_not_tendsto_inner_pow_id_zero [Nontrivial H] :
    ∃ ψ : H, ¬ Tendsto (fun j : ℕ ↦ ⟪ψ, ((ContinuousLinearMap.id ℂ H) ^ j) ψ⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
  refine ⟨ψ, fun hlim ↦ ?_⟩
  have hconst : (fun j : ℕ ↦ ⟪ψ, ((ContinuousLinearMap.id ℂ H) ^ j) ψ⟫_ℂ) =
      fun _ : ℕ ↦ ⟪ψ, ψ⟫_ℂ := by
    ext j; rw [← ContinuousLinearMap.one_def, one_pow, one_apply_eq_self]
  rw [hconst] at hlim
  exact inner_self_ne_zero.2 hψ (tendsto_nhds_unique tendsto_const_nhds hlim)

private lemma starProjection_congr {K₁ K₂ : Submodule ℂ H} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.starProjection = K₂.starProjection := by subst h; rfl

variable [CompleteSpace H]

/-- Every spectral value of a unitary operator `U : H →L[ℂ] H` lies on `Metric.sphere (0 : ℂ) 1`. -/
theorem mem_unitSphere_of_mem_spectrum_of_mem_unitary (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {z : ℂ} (hz : z ∈ spectrum ℂ U) :
    z ∈ Metric.sphere (0 : ℂ) 1 := spectrum.subset_circle_of_unitary hU hz

/-- Every unitary operator `U : H →L[ℂ] H` is normal (`IsStarNormal U`). -/
theorem isStarNormal_of_mem_unitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsStarNormal U :=
  ⟨by rw [Commute, SemiconjBy, (Unitary.mem_iff.1 hU).1, (Unitary.mem_iff.1 hU).2]⟩

/-- Canonical inclusion of `spectrum ℂ U` into `Circle` for a unitary operator `U`. -/
def spectrumToCircle (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (z : spectrum ℂ U) : Circle :=
  ⟨(z : ℂ), U.mem_unitSphere_of_mem_spectrum_of_mem_unitary hU z.property⟩

/-- Coercion to `ℂ` of `U.spectrumToCircle hU z` recovers `(z : ℂ)`. -/
@[simp, grind =] theorem coe_spectrumToCircle (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (z : spectrum ℂ U) : (U.spectrumToCircle hU z : ℂ) = (z : ℂ) := (rfl)

/-- Continuity of `U.spectrumToCircle hU`. -/
@[fun_prop] theorem continuous_spectrumToCircle (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    Continuous (U.spectrumToCircle hU) := Continuous.subtype_mk continuous_subtypeVal _

/-- Measurability of `U.spectrumToCircle hU`. -/
@[fun_prop] theorem measurable_spectrumToCircle (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    Measurable (U.spectrumToCircle hU) := (U.continuous_spectrumToCircle hU).measurable

/-- The Borel projection-valued spectral measure on `Circle` of a unitary operator `U`, obtained by
pushing `U.spectralPVM` forward from `spectrum ℂ U` along `U.spectrumToCircle hU`. -/
def circleSpectralPVM (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    TauCeti.ProjValMeasure Circle H :=
  have := U.isStarNormal_of_mem_unitary hU
  U.spectralPVM.map (U.spectrumToCircle hU) (U.measurable_spectrumToCircle hU)

/-- Definitional equality for `U.circleSpectralPVM hU`. -/
theorem circleSpectralPVM_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    have := U.isStarNormal_of_mem_unitary hU
    U.circleSpectralPVM hU =
      U.spectralPVM.map (U.spectrumToCircle hU) (U.measurable_spectrumToCircle hU) := (rfl)

/-- Spectral projections of `U.circleSpectralPVM hU` are pullbacks of `U.spectralPVM` projections
along `U.spectrumToCircle hU`. -/
@[simp] theorem circleSpectralPVM_proj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (B : Set Circle) (hB : MeasurableSet B) :
    have := U.isStarNormal_of_mem_unitary hU
    (U.circleSpectralPVM hU).proj B hB =
      U.spectralPVM.proj (U.spectrumToCircle hU ⁻¹' B)
        ((U.measurable_spectrumToCircle hU) hB) := by
  have := U.isStarNormal_of_mem_unitary hU
  rw [circleSpectralPVM_def, TauCeti.ProjValMeasure.map_proj]

/-- Diagonal scalar measures of `U.circleSpectralPVM hU` are pushforwards of `U.diagMeasure` along
`U.spectrumToCircle hU`. -/
@[simp] theorem circleSpectralPVM_diag (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ψ : H) :
    have := U.isStarNormal_of_mem_unitary hU
    (U.circleSpectralPVM hU).diag ψ = Measure.map (U.spectrumToCircle hU) (U.diagMeasure ψ) := by
  have := U.isStarNormal_of_mem_unitary hU
  rw [circleSpectralPVM_def, TauCeti.ProjValMeasure.map_diag, U.spectralPVM_diag]

/-- Change of variables for integrating a bounded Borel symbol on `Circle` against
`U.circleSpectralPVM hU`. -/
theorem integral_circleSpectralPVM (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (f : TauCeti.BoundedBorelFunction Circle) :
    have := U.isStarNormal_of_mem_unitary hU
    (U.circleSpectralPVM hU).integral f =
      U.borelCalculus (TauCeti.BoundedBorelFunction.compStarAlgHom'
        (U.spectrumToCircle hU) (U.measurable_spectrumToCircle hU) f) := by
  have := U.isStarNormal_of_mem_unitary hU
  rw [circleSpectralPVM_def, TauCeti.ProjValMeasure.integral_map, U.integral_spectralPVM]

/-- Every spectral projection of `U.circleSpectralPVM hU` commutes with `U`. -/
theorem commute_circleSpectralPVM_proj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (B : Set Circle) (hB : MeasurableSet B) :
    Commute U ((U.circleSpectralPVM hU).proj B hB) := by
  have := U.isStarNormal_of_mem_unitary hU
  rw [circleSpectralPVM_proj]
  exact (U.forall_commute_spectralPVM_proj_iff U).2 (Commute.refl U) _ _

private def circleCoeContinuousMap : C(Circle, ℂ) :=
  ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩

private lemma integral_circleSpectralPVM_coe (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    (U.circleSpectralPVM hU).integral
      (TauCeti.BoundedBorelFunction.ofContinuousMap circleCoeContinuousMap) = U := by
  have := U.isStarNormal_of_mem_unitary hU
  rw [U.integral_circleSpectralPVM hU]
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (U.spectrumToCircle hU) (U.measurable_spectrumToCircle hU)
      (TauCeti.BoundedBorelFunction.ofContinuousMap circleCoeContinuousMap) =
      U.spectrumId := by
    rw [ContinuousLinearMap.spectrumId_eq_ofContinuousMap]
    ext z
    rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply]; rfl
  rw [hcomp, U.borelCalculus_spectrumId]

/-- **Unitary power functional calculus**: for every `j : ℕ`, integrating `z ↦ z ^ j` over
`Circle` against `U.circleSpectralPVM hU` recovers `U ^ j`. -/
theorem integral_circleSpectralPVM_pow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (j : ℕ) :
    (U.circleSpectralPVM hU).integral
      (TauCeti.BoundedBorelFunction.ofContinuousMap ⟨fun z : Circle ↦ (z : ℂ) ^ j, by fun_prop⟩) =
      U ^ j := by
  have hpow : (⟨fun z : Circle ↦ (z : ℂ) ^ j, by fun_prop⟩ : C(Circle, ℂ)) =
      circleCoeContinuousMap ^ j := by ext z; rfl
  rw [hpow, map_pow, map_pow, U.integral_circleSpectralPVM_coe hU]

/-- Diagonal matrix elements of `U ^ j` are scalar integrals of `z ^ j` against
`(U.circleSpectralPVM hU).diag ψ`. -/
theorem inner_pow_eq_integral_circleSpectralPVM_diag (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (j : ℕ) (ψ : H) :
    ⟪ψ, (U ^ j) ψ⟫_ℂ = ∫ z : Circle, (z : ℂ) ^ j ∂((U.circleSpectralPVM hU).diag ψ) := by
  let sym : TauCeti.BoundedBorelFunction Circle :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ⟨fun z : Circle ↦ (z : ℂ) ^ j, by fun_prop⟩
  rw [← U.integral_circleSpectralPVM_pow hU j,
    ← (U.circleSpectralPVM hU).integral_diag_eq_inner_integral sym ψ]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sym])

/-- Vector-norm identity for bounded Borel symbols integrated against `U.circleSpectralPVM hU`. -/
theorem norm_sq_integral_circleSpectralPVM_apply (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (f : TauCeti.BoundedBorelFunction Circle) (φ : H) :
    ‖(U.circleSpectralPVM hU).integral f φ‖ ^ 2 =
      ∫ z : Circle, ‖f z‖ ^ 2 ∂((U.circleSpectralPVM hU).diag φ) :=
  (U.circleSpectralPVM hU).norm_sq_integral_apply f φ

private lemma integral_circleSpectralPVM_sub_const (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (c : ℂ) :
    (U.circleSpectralPVM hU).integral
      (TauCeti.BoundedBorelFunction.ofContinuousMap ⟨fun z : Circle ↦ (z : ℂ) - c, by fun_prop⟩) =
      U - c • ContinuousLinearMap.id ℂ H := by
  have hsym : (TauCeti.BoundedBorelFunction.ofContinuousMap
      ⟨fun z : Circle ↦ (z : ℂ) - c, by fun_prop⟩) =
      TauCeti.BoundedBorelFunction.ofContinuousMap circleCoeContinuousMap - algebraMap ℂ _ c := by
    ext z
    simp [TauCeti.BoundedBorelFunction.ofContinuousMap_apply]; rfl
  rw [hsym, map_sub, U.integral_circleSpectralPVM_coe hU, Algebra.algebraMap_eq_smul_one, map_smul,
    map_one, ContinuousLinearMap.one_def]

/-- **Singleton eigenspace characterization**: for every `w : Circle`, `ker (U - w • id)` coincides
with the range of `(U.circleSpectralPVM hU).proj {w}`. -/
theorem ker_sub_smul_eq_range_circleSpectralPVM_singleton (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (w : Circle) :
    (U - (w : ℂ) • ContinuousLinearMap.id ℂ H).ker =
      ((U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w)).range := by
  ext ψ
  rw [LinearMap.mem_ker, (U.circleSpectralPVM hU).mem_range_proj_iff (measurableSet_singleton w),
    (U.circleSpectralPVM hU).proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton w)]
  change (U - (w : ℂ) • ContinuousLinearMap.id ℂ H) ψ = 0 ↔ _
  rw [← U.integral_circleSpectralPVM_sub_const hU (w : ℂ),
    (U.circleSpectralPVM hU).integral_apply_eq_zero_iff, Filter.EventuallyEq, ae_iff]
  have hset : {z : Circle | ¬ ((z : ℂ) - (w : ℂ) = 0)} = ({w} : Set Circle)ᶜ := by
    ext z; simp [sub_eq_zero, Circle.coe_inj]
  simp only [TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
    Pi.zero_apply]; rw [hset]

/-- **Orthogonal projection onto unitary eigenspaces**: for every `w : Circle`,
`(U.circleSpectralPVM hU).proj {w}` equals the orthogonal projection onto `ker (U - w • id)`. -/
theorem circleSpectralPVM_proj_singleton_eq_starProjection (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (w : Circle) :
    (U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w) =
      (U - (w : ℂ) • ContinuousLinearMap.id ℂ H).ker.starProjection := by
  let P := (U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w)
  let K := (U - (w : ℂ) • ContinuousLinearMap.id ℂ H).ker
  have hKR : K = P.range := U.ker_sub_smul_eq_range_circleSpectralPVM_singleton hU w
  ext ψ
  refine (K.eq_starProjection_of_mem_orthogonal (by rw [hKR]; exact ⟨ψ, rfl⟩) ?_).symm
  rw [Submodule.mem_orthogonal]; intro u hu
  rw [hKR, (U.circleSpectralPVM hU).mem_range_proj_iff (measurableSet_singleton w)] at hu
  calc
    ⟪u, ψ - P ψ⟫_ℂ = ⟪P u, ψ - P ψ⟫_ℂ := by rw [hu]
    _ = ⟪u, P (ψ - P ψ)⟫_ℂ :=
        ((U.circleSpectralPVM hU).isSelfAdjoint_proj {w} (measurableSet_singleton w)).isSymmetric
          u (ψ - P ψ)
    _ = 0 := by rw [map_sub, (U.circleSpectralPVM hU).proj_apply_proj, sub_self, inner_zero_right]

/-- The fixed-point subspace `LinearMap.eqLocus T.toLinearMap 1` of a bounded operator on a
complete space is complete. -/
scoped instance instCompleteSpaceEqLocusOne (T : H →L[ℂ] H) :
    CompleteSpace (LinearMap.eqLocus T.toLinearMap 1) :=
  inferInstanceAs (CompleteSpace (T.eqLocus (ContinuousLinearMap.id ℂ H)))

/-- At `w = 1`, `(U.circleSpectralPVM hU).proj {1}` is the orthogonal projection onto
`LinearMap.eqLocus U.toLinearMap 1`. -/
theorem circleSpectralPVM_proj_one_eq_starProjection_eqLocus (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) =
      (LinearMap.eqLocus U.toLinearMap 1).starProjection := by
  rw [U.circleSpectralPVM_proj_singleton_eq_starProjection hU 1]
  exact starProjection_congr <| by
    ext ψ; simp [LinearMap.mem_ker, LinearMap.mem_eqLocus, sub_eq_zero]

/-- Composing `U` with `(U.circleSpectralPVM hU).proj {w}` scales that projection by `(w : ℂ)`. -/
theorem comp_circleSpectralPVM_proj_singleton (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (w : Circle) :
    U.comp ((U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w)) =
      (w : ℂ) • (U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w) := by
  ext ψ
  have hmem : (U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w) ψ ∈
      (U - (w : ℂ) • ContinuousLinearMap.id ℂ H).ker := by
    rw [U.ker_sub_smul_eq_range_circleSpectralPVM_singleton hU w]; exact ⟨ψ, rfl⟩
  rw [LinearMap.mem_ker] at hmem
  change (U - (w : ℂ) • ContinuousLinearMap.id ℂ H) _ = 0 at hmem
  rw [sub_apply, smul_apply, id_apply, sub_eq_zero] at hmem; simpa using hmem

/-- Composing `U` on the left with `(U.circleSpectralPVM hU).proj {1}` fixes the projection. -/
theorem comp_circleSpectralPVM_proj_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.comp ((U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1)) =
      (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) := by
  simpa using U.comp_circleSpectralPVM_proj_singleton hU 1

/-- Composing `(U.circleSpectralPVM hU).proj {1}` with `U` on the right fixes the projection. -/
theorem circleSpectralPVM_proj_one_comp (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ((U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1)).comp U =
      (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) := by
  change (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) * U = _
  rw [(U.commute_circleSpectralPVM_proj hU {1} (measurableSet_singleton 1)).symm.eq]
  exact U.comp_circleSpectralPVM_proj_one hU

/-- Subtracting `(U.circleSpectralPVM hU).proj {w} ψ` removes the atom at `w` from the diagonal
spectral measure. -/
theorem circleSpectralPVM_diag_sub_proj_singleton_apply_singleton (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (w : Circle) (ψ : H) :
    ((U.circleSpectralPVM hU).diag
      (ψ - (U.circleSpectralPVM hU).proj {w} (measurableSet_singleton w) ψ)) {w} = 0 := by
  rw [(U.circleSpectralPVM hU).diag_apply_eq_zero_iff (measurableSet_singleton w), map_sub,
    (U.circleSpectralPVM hU).proj_apply_proj, sub_self]

private lemma pow_mul_circleSpectralPVM_proj_idem (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {B : Set Circle} (hB : MeasurableSet B) {j : ℕ} (hj : 1 ≤ j) :
    (U.comp ((U.circleSpectralPVM hU).proj B hB)) ^ j =
      U ^ j * (U.circleSpectralPVM hU).proj B hB := by
  change (U * (U.circleSpectralPVM hU).proj B hB) ^ j = _
  rw [(U.commute_circleSpectralPVM_proj hU B hB).mul_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact congrArg (U ^ (k + 1) * ·)
    (IsIdempotentElem.pow_succ_eq k ((U.circleSpectralPVM hU).proj_idem B hB))

private lemma pow_mul_circleSpectralPVM_proj_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (j : ℕ) :
    U ^ j * (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) =
      (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) := by
  induction j with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih]; exact U.comp_circleSpectralPVM_proj_one hU

/-- For every `j ≥ 1`, `(U ∘ E_U({1}ᶜ)) ^ j = U ^ j - E_U({1})`. -/
theorem pow_comp_circleSpectralPVM_proj_compl_one (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {j : ℕ} (hj : 1 ≤ j) :
    (U.comp ((U.circleSpectralPVM hU).proj ({1} : Set Circle)ᶜ
      (measurableSet_singleton 1).compl)) ^ j =
      U ^ j - (U.circleSpectralPVM hU).proj {1} (measurableSet_singleton 1) := by
  rw [U.pow_mul_circleSpectralPVM_proj_idem hU (measurableSet_singleton 1).compl hj,
    (U.circleSpectralPVM hU).proj_compl {1} (measurableSet_singleton 1), mul_sub,
    ← ContinuousLinearMap.one_def, mul_one, U.pow_mul_circleSpectralPVM_proj_one hU]

private lemma tendsto_inner_self_pow_comp_circleSpectralPVM_proj_zero (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {Λ : Set Circle} (hΛ : MeasurableSet Λ)
    (hac : ∀ ψ : H, ((U.circleSpectralPVM hU).diag ψ).restrict Λ ≪ Circle.haarCircle) (ξ : H) :
    Tendsto (fun j : ℕ ↦ ⟪ξ, ((U.comp ((U.circleSpectralPVM hU).proj Λ hΛ)) ^ j) ξ⟫_ℂ)
      atTop (𝓝 0) := by
  let PΛ := (U.circleSpectralPVM hU).proj Λ hΛ
  let ν : Measure Circle := ((U.circleSpectralPVM hU).diag ξ).restrict Λ
  have hν_ac : ν ≪ Circle.haarCircle := hac ξ
  have hrn_int : Integrable
      (fun z : Circle ↦ ((ν.rnDeriv Circle.haarCircle z).toReal : ℂ)) Circle.haarCircle := by
    have hsmul := (MeasureTheory.integrable_rnDeriv_smul_iff hν_ac
      (f := fun _ : Circle ↦ (1 : ℂ))).2 (integrable_const (1 : ℂ))
    simpa [Complex.real_smul] using hsmul
  refine (Circle.tendsto_integral_pow_mul_haarCircle hrn_int).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hpow := U.pow_mul_circleSpectralPVM_proj_idem hU hΛ hj
  have hcomm : Commute (U ^ j) PΛ := (U.commute_circleSpectralPVM_proj hU Λ hΛ).pow_left j
  have habsorb : U ^ j * PΛ = PΛ * (U ^ j * PΛ) := by
    rw [← mul_assoc, ← hcomm.eq, mul_assoc, (U.circleSpectralPVM hU).proj_idem Λ hΛ]
  have hinner : ⟪ξ, ((U.comp PΛ) ^ j) ξ⟫_ℂ = ⟪PΛ ξ, (U ^ j) (PΛ ξ)⟫_ℂ := by
    rw [hpow]; nth_rw 1 [habsorb]; rw [mul_apply_eq_comp]
    exact (((U.circleSpectralPVM hU).isSelfAdjoint_proj Λ hΛ).isSymmetric ξ ((U ^ j * PΛ) ξ)).symm
  rw [hinner, U.inner_pow_eq_integral_circleSpectralPVM_diag hU j (PΛ ξ),
    (U.circleSpectralPVM hU).diag_proj Λ hΛ ξ, ← MeasureTheory.integral_rnDeriv_smul hν_ac]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [Complex.real_smul, mul_comm]

/-- **Weak-operator Riemann–Lebesgue decay on locally absolutely continuous sets**: if
`((U.circleSpectralPVM hU).diag ψ).restrict Λ ≪ Circle.haarCircle` for all `ψ : H`, then
`(U ∘ E_U(Λ)) ^ j → 0` in the weak operator topology. -/
theorem tendsto_inner_pow_comp_circleSpectralPVM_proj_zero (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {Λ : Set Circle} (hΛ : MeasurableSet Λ)
    (hac : ∀ ψ : H, ((U.circleSpectralPVM hU).diag ψ).restrict Λ ≪ Circle.haarCircle)
    (φ ψ : H) :
    Tendsto (fun j : ℕ ↦ ⟪φ, ((U.comp ((U.circleSpectralPVM hU).proj Λ hΛ)) ^ j) ψ⟫_ℂ)
      atTop (𝓝 0) := by
  let L := U.comp ((U.circleSpectralPVM hU).proj Λ hΛ)
  have hdiag (ξ : H) : Tendsto (fun j : ℕ ↦ ⟪ξ, (L ^ j) ξ⟫_ℂ) atTop (𝓝 0) :=
    U.tendsto_inner_self_pow_comp_circleSpectralPVM_proj_zero hU hΛ hac ξ
  have hcomb :=
    ((((hdiag (ψ + φ)).add ((hdiag (ψ + Complex.I • φ)).const_mul Complex.I)).sub
      (hdiag (ψ - φ))).sub ((hdiag (ψ - Complex.I • φ)).const_mul Complex.I)).const_mul (1 / 4 : ℂ)
  have hzero : (1 / 4 : ℂ) * (0 + Complex.I * 0 - 0 - Complex.I * 0) = 0 := by ring
  rw [hzero] at hcomb
  exact hcomb.congr fun j ↦ LinearMap.inner_polarization (L ^ j).toLinearMap φ ψ

/-- Left-slot weak-operator Riemann–Lebesgue decay: under local absolute continuity on `Λ`,
`⟪((U ∘ E_U(Λ)) ^ j) ψ, φ⟫_ℂ → 0` as `j → ∞`. -/
theorem tendsto_inner_pow_comp_circleSpectralPVM_proj_zero_left (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {Λ : Set Circle} (hΛ : MeasurableSet Λ)
    (hac : ∀ ψ : H, ((U.circleSpectralPVM hU).diag ψ).restrict Λ ≪ Circle.haarCircle)
    (ψ φ : H) :
    Tendsto (fun j : ℕ ↦ ⟪((U.comp ((U.circleSpectralPVM hU).proj Λ hΛ)) ^ j) ψ, φ⟫_ℂ)
      atTop (𝓝 0) := by
  have hstar := (continuous_star.tendsto (0 : ℂ)).comp
    (U.tendsto_inner_pow_comp_circleSpectralPVM_proj_zero hU hΛ hac φ ψ)
  rw [star_zero] at hstar; exact hstar.congr fun j ↦ inner_conj_symm _ _

/-- **Accumulation-point persistence in the deflated unitary spectrum**: if `w : Circle` is an
accumulation point of `spectrum ℂ U`, then `(w : ℂ)` lies in the spectrum of `U ∘ E_U({w}ᶜ)`. -/
theorem mem_spectrum_comp_circleSpectralPVM_proj_compl_singleton_of_accPt (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {w : Circle} (hw : AccPt (w : ℂ) (𝓟 (spectrum ℂ U))) :
    (w : ℂ) ∈ spectrum ℂ
      (U.comp ((U.circleSpectralPVM hU).proj ({w} : Set Circle)ᶜ
        (measurableSet_singleton w).compl)) := by
  have := U.isStarNormal_of_mem_unitary hU
  let Q := (U.circleSpectralPVM hU).proj ({w} : Set Circle)ᶜ (measurableSet_singleton w).compl
  let L := U.comp Q
  by_contra hnot
  rw [spectrum.mem_iff, not_not] at hnot; obtain ⟨u, hu⟩ := hnot
  let C : ℝ := ‖(↑u⁻¹ : H →L[ℂ] H)‖ + 1
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := (2 * C)⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨z₀, ⟨hz₀_ball, hz₀_spec⟩, hz₀_ne⟩ :=
    accPt_iff_nhds.1 hw (Metric.ball (w : ℂ) (ε / 2))
      (Metric.ball_mem_nhds (w : ℂ) (half_pos hε_pos))
  let r : ℝ := min (ε / 2) (dist z₀ (w : ℂ))
  have hr_pos : 0 < r := lt_min (half_pos hε_pos) (dist_pos.2 hz₀_ne)
  let V : Set Circle := ((↑) : Circle → ℂ) ⁻¹' Metric.ball z₀ r
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_subtypeVal
  have hV_sub : V ⊆ ({w} : Set Circle)ᶜ := by
    intro z hz hzw; rw [mem_singleton_iff] at hzw; subst hzw
    have hlt : dist (z : ℂ) z₀ < dist z₀ (z : ℂ) :=
      (Metric.mem_ball.1 hz).trans_le (min_le_right _ _)
    rw [dist_comm] at hlt; exact lt_irrefl _ hlt
  have hV_bound : ∀ z ∈ V, ‖(w : ℂ) - (z : ℂ)‖ ≤ ε := by
    intro z hz; rw [← dist_eq_norm, dist_comm]
    calc
      dist (z : ℂ) (w : ℂ) ≤ dist (z : ℂ) z₀ + dist z₀ (w : ℂ) := dist_triangle _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add ((Metric.mem_ball.1 hz).le.trans (min_le_left _ _))
          (Metric.mem_ball.1 hz₀_ball).le
      _ = ε := add_halves ε
  have hPV_ne : (U.circleSpectralPVM hU).proj V hV_open.measurableSet ≠ 0 := by
    rw [circleSpectralPVM_proj]
    exact U.spectralPVM_proj_ne_zero (hV_open.preimage (U.continuous_spectrumToCircle hU))
      ⟨⟨z₀, hz₀_spec⟩, Metric.mem_ball_self hr_pos⟩
  obtain ⟨v, hv⟩ : ∃ v : H, (U.circleSpectralPVM hU).proj V hV_open.measurableSet v ≠ 0 := by
    by_contra! hall; exact hPV_ne (ContinuousLinearMap.ext hall)
  let x : H := (U.circleSpectralPVM hU).proj V hV_open.measurableSet v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hv
  have hQx : Q x = x := by
    change (Q * (U.circleSpectralPVM hU).proj V hV_open.measurableSet) v = x
    rw [(U.circleSpectralPVM hU).proj_mul_eq_right_of_subset hV_sub hV_open.measurableSet
      (measurableSet_singleton w).compl]
  let sym : TauCeti.BoundedBorelFunction Circle :=
    TauCeti.BoundedBorelFunction.ofContinuousMap ⟨fun z : Circle ↦ (z : ℂ) - (w : ℂ), by fun_prop⟩
  have hAx_eq : (algebraMap ℂ (H →L[ℂ] H) (w : ℂ) - L) x =
      - (U.circleSpectralPVM hU).integral sym x := by
    rw [U.integral_circleSpectralPVM_sub_const hU (w : ℂ), Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.one_def, sub_apply, sub_apply, neg_sub]
    change (w : ℂ) • x - U (Q x) = (w : ℂ) • x - U x; rw [hQx]
  have hdiag_compl : (U.circleSpectralPVM hU).diag x Vᶜ = 0 := by
    rw [← (U.circleSpectralPVM hU).proj_apply_eq_self_iff_diag_compl_eq_zero hV_open.measurableSet]
    exact (U.circleSpectralPVM hU).proj_apply_proj V hV_open.measurableSet v
  have hae_V : ∀ᵐ z ∂(U.circleSpectralPVM hU).diag x, z ∈ V := by rw [ae_iff]; exact hdiag_compl
  have hae_bound : (fun z : Circle ↦ ‖sym z‖ ^ 2) ≤ᵐ[(U.circleSpectralPVM hU).diag x]
      fun _ ↦ ε ^ 2 := by
    filter_upwards [hae_V] with z hzV
    simp only [sym, TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk]
    exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact hV_bound z hzV) 2
  have hint_sym : Integrable (fun z : Circle ↦ ‖sym z‖ ^ 2) ((U.circleSpectralPVM hU).diag x) :=
    .of_bound (sym.measurable.norm.pow_const 2).aestronglyMeasurable (‖sym‖ ^ 2)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (sym.norm_coe_le_norm z) 2)
  have hAx_sq : ‖(algebraMap ℂ (H →L[ℂ] H) (w : ℂ) - L) x‖ ^ 2 ≤ (ε * ‖x‖) ^ 2 := by
    rw [hAx_eq, norm_neg, U.norm_sq_integral_circleSpectralPVM_apply hU sym x]
    calc
      (∫ z : Circle, ‖sym z‖ ^ 2 ∂((U.circleSpectralPVM hU).diag x))
          ≤ ∫ _ : Circle, ε ^ 2 ∂((U.circleSpectralPVM hU).diag x) :=
          integral_mono_ae hint_sym (integrable_const _) hae_bound
      _ = ((U.circleSpectralPVM hU).diag x).real Set.univ * ε ^ 2 := by
          rw [integral_const, smul_eq_mul]
      _ = (ε * ‖x‖) ^ 2 := by rw [(U.circleSpectralPVM hU).diag_real_univ x]; ring
  have hAx_le : ‖(algebraMap ℂ (H →L[ℂ] H) (w : ℂ) - L) x‖ ≤ ε * ‖x‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hAx_sq
  have hinv_x : (↑u⁻¹ : H →L[ℂ] H) ((algebraMap ℂ (H →L[ℂ] H) (w : ℂ) - L) x) = x := by
    rw [← hu]; change (↑(u⁻¹ * u) : H →L[ℂ] H) x = x; simp
  have hnorm_x : ‖x‖ ≤ ‖(↑u⁻¹ : H →L[ℂ] H)‖ * (ε * ‖x‖) := by
    conv_lhs => rw [← hinv_x]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hAx_le (norm_nonneg _))
  have hCε : C * ε = (2 : ℝ)⁻¹ := by dsimp [ε]; field_simp [hC_pos.ne']
  have hstrict : ‖(↑u⁻¹ : H →L[ℂ] H)‖ * (ε * ‖x‖) < ‖x‖ := by
    calc
      ‖(↑u⁻¹ : H →L[ℂ] H)‖ * (ε * ‖x‖) < C * (ε * ‖x‖) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (mul_pos hε_pos hx_pos)
      _ = (2 : ℝ)⁻¹ * ‖x‖ := by rw [← mul_assoc, hCε]
      _ < 1 * ‖x‖ := mul_lt_mul_of_pos_right (by norm_num) hx_pos
      _ = ‖x‖ := one_mul _
  exact lt_irrefl ‖x‖ (hnorm_x.trans_lt hstrict)

end UnitaryCircle

end ContinuousLinearMap

/-! ### Non-vacuity benchmark: coordinate multiplication unitary on `L²(Circle, haarCircle)` -/

namespace Circle

private lemma memLp_mulCont (φ : C(Circle, ℂ)) (f : Lp ℂ 2 haarCircle) :
    MemLp (fun z : Circle ↦ φ z * f z) 2 haarCircle :=
  (Lp.memLp f).of_le_mul (φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _))

private def mulContLM (φ : C(Circle, ℂ)) : Lp ℂ 2 haarCircle →ₗ[ℂ] Lp ℂ 2 haarCircle where
  toFun f := (memLp_mulCont φ f).toLp (fun z ↦ φ z * f z)
  map_add' f g := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    filter_upwards [Lp.coeFn_add f g, MemLp.coeFn_toLp (memLp_mulCont φ f),
      MemLp.coeFn_toLp (memLp_mulCont φ g)] with z hfg hf hg
    rw [Pi.add_apply, hf, hg, hfg, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm))
    filter_upwards [Lp.coeFn_smul c f, MemLp.coeFn_toLp (memLp_mulCont φ f)] with z hcf hf
    rw [Pi.smul_apply, hf, hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private def mulContCLM (φ : C(Circle, ℂ)) : Lp ℂ 2 haarCircle →L[ℂ] Lp ℂ 2 haarCircle :=
  (mulContLM φ).mkContinuous ‖φ‖ fun f ↦ by
    rw [mulContLM, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
      ← ENNReal.toReal_ofReal (norm_nonneg φ), ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun z : Circle ↦ φ z * f z)
      (φ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun z ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm z) (norm_nonneg _)) 2

private lemma coeFn_mulContCLM (φ : C(Circle, ℂ)) (f : Lp ℂ 2 haarCircle) :
    ⇑(mulContCLM φ f) =ᵐ[haarCircle] fun z : Circle ↦ φ z * f z :=
  MemLp.coeFn_toLp (memLp_mulCont φ f)

private def mulContStarAlgHom :
    C(Circle, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 haarCircle →L[ℂ] Lp ℂ 2 haarCircle) where
  toFun := mulContCLM
  map_one' := by
    ext f : 1; refine Lp.ext ?_; filter_upwards [coeFn_mulContCLM 1 f] with z hz; simpa using hz
  map_mul' φ ψ := by
    ext f : 1; rw [mul_apply_eq_comp]; refine Lp.ext ?_
    filter_upwards [coeFn_mulContCLM (φ * ψ) f,
      coeFn_mulContCLM φ (mulContCLM ψ f), coeFn_mulContCLM ψ f] with z hφψ hφ hψ
    rw [hφψ, hφ, hψ, mul_apply, mul_assoc]
  map_zero' := by
    ext f : 1; refine Lp.ext ?_
    filter_upwards [coeFn_mulContCLM 0 f, Lp.coeFn_zero ℂ 2 haarCircle] with z hz h0
    simpa [h0] using hz
  map_add' φ ψ := by
    ext f : 1; rw [add_apply]; refine Lp.ext ?_
    filter_upwards [coeFn_mulContCLM (φ + ψ) f, coeFn_mulContCLM φ f, coeFn_mulContCLM ψ f,
      Lp.coeFn_add (mulContCLM φ f) (mulContCLM ψ f)] with z hφψ hφ hψ hadd
    rw [hφψ, hadd, Pi.add_apply, hφ, hψ, add_apply, add_mul]
  commutes' c := by
    ext f : 1; conv_rhs => rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    refine Lp.ext ?_
    filter_upwards [coeFn_mulContCLM (algebraMap ℂ C(Circle, ℂ) c) f,
      Lp.coeFn_smul c f] with z hc hsmul
    simpa [hsmul, smul_eq_mul] using hc
  map_star' φ := by
    ext f : 1; refine ext_inner_left ℂ fun g ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_mulContCLM (star φ) f, coeFn_mulContCLM φ g] with z hstar hφ
    rw [hstar, hφ]
    simp only [RCLike.inner_apply, ContinuousMap.star_apply, starRingEnd_apply, star_mul']; ring

/-- Pointwise multiplication by `z ↦ (z : ℂ)` preserves `MemLp 2 Circle.haarCircle`. -/
theorem memLp_mulZ (f : Lp ℂ 2 haarCircle) :
    MemLp (fun z : Circle ↦ (z : ℂ) * f z) 2 haarCircle :=
  memLp_mulCont ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ f

/-- Coordinate multiplication `(M_z f)(z) = (z : ℂ) * f(z)` on `Lp ℂ 2 Circle.haarCircle`. -/
def mulZUnitary : Lp ℂ 2 haarCircle →L[ℂ] Lp ℂ 2 haarCircle :=
  mulContStarAlgHom ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩

/-- Definitional characterization of `Circle.mulZUnitary` via pointwise multiplication. -/
theorem mulZUnitary_def (f : Lp ℂ 2 haarCircle) :
    mulZUnitary f = (memLp_mulZ f).toLp (fun z : Circle ↦ (z : ℂ) * f z) := (rfl)

/-- Almost-everywhere evaluation formula for `Circle.mulZUnitary`. -/
theorem coeFn_mulZUnitary (f : Lp ℂ 2 haarCircle) :
    ⇑(mulZUnitary f) =ᵐ[haarCircle] fun z : Circle ↦ (z : ℂ) * f z :=
  coeFn_mulContCLM ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ f

/-- `Circle.mulZUnitary` is a unitary operator on `Lp ℂ 2 Circle.haarCircle`. -/
theorem mulZUnitary_mem_unitary :
    mulZUnitary ∈ unitary (Lp ℂ 2 haarCircle →L[ℂ] Lp ℂ 2 haarCircle) := by
  let φ₀ : C(Circle, ℂ) := ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩
  have hstar_mul : star φ₀ * φ₀ = 1 := by
    ext z; change star (z : ℂ) * (z : ℂ) = 1; rw [mul_comm]; simpa using Complex.mul_conj' (z : ℂ)
  have hmul_star : φ₀ * star φ₀ = 1 := by rw [mul_comm, hstar_mul]
  have hdef : mulZUnitary = mulContStarAlgHom φ₀ := rfl
  rw [Unitary.mem_iff, hdef]
  exact ⟨by rw [← map_star, ← map_mul, hstar_mul, map_one],
    by rw [← map_star, ← map_mul, hmul_star, map_one]⟩

private lemma integral_circleSpectralPVM_mulZUnitary_ofContinuousMap (φ : C(Circle, ℂ)) :
    (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).integral
      (TauCeti.BoundedBorelFunction.ofContinuousMap φ) = mulContStarAlgHom φ := by
  let π₁ : C(Circle, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 haarCircle →L[ℂ] Lp ℂ 2 haarCircle) :=
    (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).integral.comp
      TauCeti.BoundedBorelFunction.ofContinuousMap
  have hcont₁ : Continuous π₁ :=
    (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).continuous_integral.comp
      TauCeti.BoundedBorelFunction.isometry_ofContinuousMap.continuous
  have hcont₂ : Continuous mulContStarAlgHom :=
    AddMonoidHomClass.continuous_of_bound mulContStarAlgHom 1 fun f ↦ by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le mulContStarAlgHom f
  let S : StarSubalgebra ℂ C(Circle, ℂ) := StarAlgHom.equalizer π₁ mulContStarAlgHom
  have hclosed : IsClosed (S : Set C(Circle, ℂ)) := isClosed_eq hcont₁ hcont₂
  let φ₀ : C(Circle, ℂ) := ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩
  have hφ₀_mem : φ₀ ∈ S := by
    change (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).integral
        (TauCeti.BoundedBorelFunction.ofContinuousMap φ₀) = mulZUnitary
    simpa [φ₀, pow_one] using mulZUnitary.integral_circleSpectralPVM_pow mulZUnitary_mem_unitary 1
  have hsep : S.SeparatesPoints := fun z₁ z₂ hz ↦
    ⟨⇑φ₀, ⟨φ₀, hφ₀_mem, rfl⟩, Subtype.coe_injective.ne hz⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  have hmem_cl : φ ∈ (S.topologicalClosure : Set C(Circle, ℂ)) := by rw [htop]; trivial
  rw [S.topologicalClosure_coe, hclosed.closure_eq] at hmem_cl; exact hmem_cl

/-- The constant-`1` unit vector in `Lp ℂ 2 Circle.haarCircle`. -/
def constOneLp : Lp ℂ 2 haarCircle := ContinuousMap.toLp (E := ℂ) 2 haarCircle ℂ 1

/-- Definitional equality for `Circle.constOneLp`. -/
theorem constOneLp_def : constOneLp = ContinuousMap.toLp (E := ℂ) 2 haarCircle ℂ 1 := (rfl)

/-- Almost-everywhere evaluation of `Circle.constOneLp` as the constant function `1`. -/
theorem coeFn_constOneLp : ⇑constOneLp =ᵐ[haarCircle] (1 : Circle → ℂ) :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarCircle (1 : C(Circle, ℂ))

/-- For every `f : Lp ℂ 2 Circle.haarCircle`, the diagonal circle spectral measure of
`Circle.mulZUnitary` at `f` has density `‖f z‖ ^ 2` with respect to `Circle.haarCircle`. -/
theorem circleSpectralPVM_diag_mulZUnitary (f : Lp ℂ 2 haarCircle) :
    (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).diag f =
      haarCircle.withDensity fun z : Circle ↦ ENNReal.ofReal (‖(f : Circle → ℂ) z‖ ^ 2) := by
  let ν := haarCircle.withDensity fun z : Circle ↦ ENNReal.ofReal (‖(f : Circle → ℂ) z‖ ^ 2)
  have hfin : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity
      (ne_of_lt (lt_of_le_of_lt ?_ (Lp.memLp f).norm.integrable_sq.hasFiniteIntegral))
    refine lintegral_mono fun z ↦ ?_; rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  let φ : C(Circle, ℂ) := g.toContinuousMap.realToRCLike ℂ
  have h₁ : ((∫ z : Circle, g z ∂((mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).diag f) :
        ℝ) : ℂ) = ⟪f, mulContStarAlgHom φ f⟫_ℂ := by
    have hφ_int : ∫ z : Circle, (g z : ℂ)
        ∂((mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).diag f) =
        ∫ z : Circle, (TauCeti.BoundedBorelFunction.ofContinuousMap φ) z
          ∂((mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).diag f) :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by simp [φ])
    rw [← integral_complex_ofReal, hφ_int,
      (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).integral_diag_eq_inner_integral _ f,
      integral_circleSpectralPVM_mulZUnitary_ofContinuousMap]
  have h₂ : ((∫ z : Circle, g z ∂ν : ℝ) : ℂ) = ⟪f, mulContStarAlgHom φ f⟫_ℂ := by
    have hae_meas : AEMeasurable
        (fun z : Circle ↦ ENNReal.ofReal (‖(f : Circle → ℂ) z‖ ^ 2)) haarCircle :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((Lp.aestronglyMeasurable f).norm.pow 2).aemeasurable)
    rw [integral_withDensity_eq_integral_toReal_smul₀ hae_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_complex_ofReal, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [coeFn_mulContCLM φ f] with z hz
    change ↑((ENNReal.ofReal (‖(f : Circle → ℂ) z‖ ^ 2)).toReal • g z) =
      ⟪(f : Circle → ℂ) z, (mulContCLM φ f : Circle → ℂ) z⟫_ℂ
    have hφz : φ z = (g z : ℂ) := rfl
    rw [hz, hφz, smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg _), RCLike.inner_apply,
      Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj' ((f : Circle → ℂ) z)]
    ring
  exact Complex.ofReal_injective (h₁.trans h₂.symm)

/-- The diagonal circle spectral measure of `Circle.mulZUnitary` at `Circle.constOneLp` equals
`Circle.haarCircle`. -/
theorem circleSpectralPVM_diag_mulZUnitary_constOneLp :
    (mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).diag constOneLp = haarCircle := by
  rw [circleSpectralPVM_diag_mulZUnitary]
  have hae : (fun z : Circle ↦ ENNReal.ofReal (‖(constOneLp : Circle → ℂ) z‖ ^ 2)) =ᵐ[haarCircle]
      1 := by filter_upwards [coeFn_constOneLp] with z hz; simp [hz]
  rw [withDensity_congr_ae hae, withDensity_one]

/-- The complex spectrum of `Circle.mulZUnitary` is `Metric.sphere (0 : ℂ) 1`. -/
@[simp] theorem spectrum_mulZUnitary : spectrum ℂ mulZUnitary = Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm
    (fun z hz ↦
      mulZUnitary.mem_unitSphere_of_mem_spectrum_of_mem_unitary mulZUnitary_mem_unitary hz)
    fun w₀ hw₀ ↦ ?_
  by_contra hnot
  let V : Set Circle := ((↑) : Circle → ℂ) ⁻¹' (spectrum ℂ mulZUnitary)ᶜ
  have hV_open : IsOpen V :=
    (spectrum.isClosed (𝕜 := ℂ) (a := mulZUnitary)).isOpen_compl.preimage continuous_subtypeVal
  have hpos : haarCircle V ≠ 0 := hV_open.measure_ne_zero haarCircle ⟨⟨w₀, hw₀⟩, hnot⟩
  have hzero : haarCircle V = 0 := by
    have := mulZUnitary.isStarNormal_of_mem_unitary mulZUnitary_mem_unitary
    rw [← circleSpectralPVM_diag_mulZUnitary_constOneLp, ContinuousLinearMap.circleSpectralPVM_diag,
      Measure.map_apply (mulZUnitary.measurable_spectrumToCircle mulZUnitary_mem_unitary)
        hV_open.measurableSet]
    have hempty : mulZUnitary.spectrumToCircle mulZUnitary_mem_unitary ⁻¹' V = ∅ := by
      ext z; exact ⟨fun hz ↦ hz z.property, False.elim⟩
    rw [hempty, measure_empty]
  exact hpos hzero

/-- Every point `w : Circle` is an accumulation point of `spectrum ℂ Circle.mulZUnitary`. -/
theorem accPt_spectrum_mulZUnitary (w : Circle) :
    AccPt (w : ℂ) (𝓟 (spectrum ℂ mulZUnitary)) := by
  rw [spectrum_mulZUnitary, accPt_iff_nhds]; intro W hW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
  have hcont : Continuous fun t : ℝ ↦ ((Circle.exp t * w : Circle) : ℂ) := by fun_prop
  have h0 : ((Circle.exp 0 * w : Circle) : ℂ) = (w : ℂ) := by simp
  obtain ⟨η, hη, hη_sub⟩ := Metric.continuousAt_iff.1 hcont.continuousAt δ hδ
  let t : ℝ := min (η / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hη) zero_lt_one
  have ht_dist : dist t 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hη)
  have ht_le_pi : t ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.two_le_pi])
  have ht_gt_neg_pi : -Real.pi < t := by linarith [Real.pi_pos]
  let y : Circle := Circle.exp t * w
  refine ⟨(y : ℂ), ⟨hball ?_, by simp⟩, ?_⟩
  · have hd := hη_sub ht_dist; rwa [h0] at hd
  · intro hyw
    have hexp1 : Circle.exp t = 1 :=
      mul_right_cancel ((one_mul w).symm ▸ Circle.ext hyw : y = 1 * w)
    have harg := congrArg (fun z : Circle ↦ Complex.arg (z : ℂ)) hexp1
    rw [Circle.arg_exp ht_gt_neg_pi ht_le_pi, Circle.coe_one, Complex.arg_one] at harg
    exact ht_pos.ne' harg

/-- `1 : ℂ` is an accumulation point of `spectrum ℂ Circle.mulZUnitary`. -/
theorem accPt_one_spectrum_mulZUnitary : AccPt (1 : ℂ) (𝓟 (spectrum ℂ mulZUnitary)) :=
  accPt_spectrum_mulZUnitary 1

/-- Non-vacuity witness for accumulation-point persistence: `(1 : ℂ)` lies in the spectrum of
`Circle.mulZUnitary` composed with the complementary spectral projection off `{1}`. -/
theorem mem_spectrum_mulZUnitary_comp_proj_compl_one :
    (1 : ℂ) ∈ spectrum ℂ
      (mulZUnitary.comp ((mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).proj
        ({1} : Set Circle)ᶜ (measurableSet_singleton 1).compl)) :=
  mulZUnitary.mem_spectrum_comp_circleSpectralPVM_proj_compl_singleton_of_accPt
    mulZUnitary_mem_unitary accPt_one_spectrum_mulZUnitary

/-- Global weak-operator decay of `Circle.mulZUnitary`: `⟪φ, (Circle.mulZUnitary ^ j) ψ⟫_ℂ → 0`. -/
theorem tendsto_inner_pow_mulZUnitary_zero (φ ψ : Lp ℂ 2 haarCircle) :
    Tendsto (fun j : ℕ ↦ ⟪φ, (mulZUnitary ^ j) ψ⟫_ℂ) atTop (𝓝 0) := by
  have hac (ξ : Lp ℂ 2 haarCircle) :
      ((mulZUnitary.circleSpectralPVM mulZUnitary_mem_unitary).diag ξ).restrict Set.univ ≪
        haarCircle := by
    rw [Measure.restrict_univ, circleSpectralPVM_diag_mulZUnitary]
    exact withDensity_absolutelyContinuous _ _
  simpa using mulZUnitary.tendsto_inner_pow_comp_circleSpectralPVM_proj_zero
    mulZUnitary_mem_unitary MeasurableSet.univ hac φ ψ

end Circle
