module

public import PaperLib.Probability.Distributions.MonotonePushforward
public import PaperLib.Probability.Distributions.RayleighFading.Erlang
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Gaussian Rayleigh Fading Channels and MRT Householder Decomposition

Distributional theory for scalar and multi-antenna proper complex Gaussian Rayleigh fading channels
and orthogonal decomposition under maximum ratio transmission (MRT) beamforming:

1. **Scalar and vector Rayleigh fading laws**:
   - `PaperLib.ProbabilityTheory.complexScalarRayleighLaw` ($\mathcal{CN}(0, v)$ on `ℂ`),
     probability instance
     `PaperLib.ProbabilityTheory.isProbabilityMeasure_complexScalarRayleighLaw`, and exponential
     squared-modulus law `PaperLib.ProbabilityTheory.hasLaw_norm_sq_of_complexScalarRayleigh`.
   - `PaperLib.ProbabilityTheory.rayleighChannelLaw` ($\mathcal{CN}(0, v I_N)$ on
     `EuclideanSpace ℂ (Fin N)`), probability instance
     `PaperLib.ProbabilityTheory.isProbabilityMeasure_rayleighChannelLaw`, almost-sure nonvanishing
     `PaperLib.ProbabilityTheory.ae_ne_zero_of_hasLaw_rayleighChannelLaw` for `N = n + 1` and
     `0 < v`, squared-norm laws `PaperLib.ProbabilityTheory.hasLaw_norm_sq_of_rayleighChannel`
     (`erlangMeasure N v⁻¹`) and
     `PaperLib.ProbabilityTheory.hasLaw_norm_sq_of_rayleighChannel_gamma`
     (`gammaMeasure ((n + 1 : ℕ) : ℝ) v⁻¹`), and unitary invariance
     `PaperLib.ProbabilityTheory.map_mulVec_rayleighChannelLaw_of_conjTranspose_mul_self` and
     `PaperLib.ProbabilityTheory.map_mulVec_rayleighChannelLaw_of_mem_unitaryGroup`.
2. **MRT beamformer and unitary Householder frame**:
   - `PaperLib.ProbabilityTheory.mrtBeamformer`, `PaperLib.ProbabilityTheory.mrtProjectedGain`, and
     Cauchy–Schwarz and normalization identities (`PaperLib.ProbabilityTheory.norm_mrtBeamformer`,
     `PaperLib.ProbabilityTheory.mrtProjectedGain_nonneg`,
     `PaperLib.ProbabilityTheory.mrtProjectedGain_le_norm_sq`,
     `PaperLib.ProbabilityTheory.mrtProjectedGain_eq_norm_sq_inner_mrt`).
   - `PaperLib.ProbabilityTheory.mrtHouseholderPhase`,
     `PaperLib.ProbabilityTheory.mrtHouseholderVec`, and
     `PaperLib.ProbabilityTheory.mrtHouseholderMatrix`, proving unitarity
     (`PaperLib.ProbabilityTheory.mrtHouseholderMatrix_conjTranspose_mul_self`,
     `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_mul_conjTranspose`,
     `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_mem_unitaryGroup`), Householder vector norm
     bound `PaperLib.ProbabilityTheory.two_le_norm_sq_mrtHouseholderVec`, and basis-vector
     alignment `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_mulVec_single_zero`.
3. **Joint product law and dual projection formula**:
   - `PaperLib.ProbabilityTheory.hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq` and
     `PaperLib.ProbabilityTheory.hasLaw_mrtProjectedGain_orthogonal_prod_norm_sq`, showing that for
     independent `h₁ ~ rayleighChannelLaw (n + 1) v₁` and `h₂ ~ rayleighChannelLaw (n + 1) v₂`,
     the MRT gain `Y`, orthogonal residual power `Rperp`, and beamformer channel power `S₁` have
     product law `expMeasure v₂⁻¹ ⊗ erlangMeasure n v₂⁻¹ ⊗ gammaMeasure (n + 1) v₁⁻¹`.
   - Marginal laws (`PaperLib.ProbabilityTheory.hasLaw_mrtProjectedGain`,
     `PaperLib.ProbabilityTheory.hasLaw_orthogonal_norm_sq`,
     `PaperLib.ProbabilityTheory.hasLaw_first_norm_sq`), pairwise independence
     (`PaperLib.ProbabilityTheory.indepFun_mrtProjectedGain_orthogonal`,
     `PaperLib.ProbabilityTheory.indepFun_mrtProjectedGain_norm_sq`,
     `PaperLib.ProbabilityTheory.indepFun_orthogonal_norm_sq`), and the almost-sure dual
     projection identity `PaperLib.ProbabilityTheory.mrtProjectedGain_dual_ae_eq`.

## Main declarations

* `PaperLib.ProbabilityTheory.complexScalarRayleighLaw`,
  `PaperLib.ProbabilityTheory.complexScalarRayleighLaw_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_complexScalarRayleighLaw`,
  `PaperLib.ProbabilityTheory.complexScalarRayleighLaw_one`,
  `PaperLib.ProbabilityTheory.hasLaw_norm_sq_of_complexScalarRayleigh`,
  `PaperLib.ProbabilityTheory.map_norm_sq_complexScalarRayleighLaw`
* `PaperLib.ProbabilityTheory.rayleighChannelLaw`,
  `PaperLib.ProbabilityTheory.rayleighChannelLaw_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_rayleighChannelLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_norm_sq_of_rayleighChannel_gamma`,
  `PaperLib.ProbabilityTheory.hasLaw_norm_sq_of_rayleighChannel`,
  `PaperLib.ProbabilityTheory.map_norm_sq_rayleighChannelLaw`,
  `PaperLib.ProbabilityTheory.ae_ne_zero_of_hasLaw_rayleighChannelLaw`,
  `PaperLib.ProbabilityTheory.map_mulVec_rayleighChannelLaw_of_conjTranspose_mul_self`,
  `PaperLib.ProbabilityTheory.map_mulVec_rayleighChannelLaw_of_mem_unitaryGroup`,
  `PaperLib.ProbabilityTheory.HasLaw.mulVec_rayleighChannelLaw_of_conjTranspose_mul_self`,
  `PaperLib.ProbabilityTheory.HasLaw.mulVec_rayleighChannelLaw_of_mem_unitaryGroup`
* `PaperLib.ProbabilityTheory.mrtBeamformer`, `PaperLib.ProbabilityTheory.mrtBeamformer_def`,
  `PaperLib.ProbabilityTheory.mrtProjectedGain`, `PaperLib.ProbabilityTheory.mrtProjectedGain_def`,
  `PaperLib.ProbabilityTheory.norm_mrtBeamformer`,
  `PaperLib.ProbabilityTheory.mrtProjectedGain_nonneg`,
  `PaperLib.ProbabilityTheory.mrtProjectedGain_le_norm_sq`,
  `PaperLib.ProbabilityTheory.mrtProjectedGain_eq_norm_sq_inner_mrt`
* `PaperLib.ProbabilityTheory.mrtHouseholderPhase`,
  `PaperLib.ProbabilityTheory.mrtHouseholderPhase_def`,
  `PaperLib.ProbabilityTheory.mrtHouseholderVec`,
  `PaperLib.ProbabilityTheory.mrtHouseholderVec_def`,
  `PaperLib.ProbabilityTheory.mrtHouseholderMatrix`,
  `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_def`,
  `PaperLib.ProbabilityTheory.norm_mrtHouseholderPhase_eq_one`,
  `PaperLib.ProbabilityTheory.two_le_norm_sq_mrtHouseholderVec`,
  `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_conjTranspose_mul_self`,
  `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_mul_conjTranspose`,
  `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_mem_unitaryGroup`,
  `PaperLib.ProbabilityTheory.mrtHouseholderMatrix_mulVec_single_zero`
* `PaperLib.ProbabilityTheory.hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq`,
  `PaperLib.ProbabilityTheory.hasLaw_mrtProjectedGain_orthogonal_prod_norm_sq`,
  `PaperLib.ProbabilityTheory.hasLaw_mrtProjectedGain`,
  `PaperLib.ProbabilityTheory.hasLaw_orthogonal_norm_sq`,
  `PaperLib.ProbabilityTheory.hasLaw_first_norm_sq`,
  `PaperLib.ProbabilityTheory.indepFun_mrtProjectedGain_orthogonal`,
  `PaperLib.ProbabilityTheory.indepFun_mrtProjectedGain_norm_sq`,
  `PaperLib.ProbabilityTheory.indepFun_orthogonal_norm_sq`,
  `PaperLib.ProbabilityTheory.indepFun_mrtProjectedGain_prod`,
  `PaperLib.ProbabilityTheory.indepFun_mrtProjectedGain_orthogonal_norm_sq`,
  `PaperLib.ProbabilityTheory.ae_add_orthogonal_pos`,
  `PaperLib.ProbabilityTheory.mrtProjectedGain_dual_ae_eq`

## References

* Hongjiang Lei, Mingxu Yang, Ki-Hong Park, Nasir Saeed, Xusheng She, et al., *Dynamic Resource
  Management in CDRT Systems through Adaptive NOMA*, arXiv:2310.14200 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal ProbabilityTheory Real Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open TauCeti TauCeti.Probability

/-! ### 1. Complex Gaussian scalar and vector Rayleigh fading laws -/

private lemma posSemidef_ofReal_smul_one (N : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  have hdiag : ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      Matrix.diagonal (fun _ : Fin N ↦ (v : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal (fun _ ↦ Complex.zero_le_real.mpr hv)

/-- Centered circularly symmetric complex Gaussian scalar fading law $\mathcal{CN}(0, v)$ on `ℂ`
with complex variance `v`. -/
@[expose] def complexScalarRayleighLaw (v : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.complexScalarRayleighLaw`. -/
theorem complexScalarRayleighLaw_def (v : ℝ) :
    complexScalarRayleighLaw v =
      (properComplexGaussianMeasure (0 : Fin 1 → ℂ)
        ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).map (fun z ↦ z 0) := rfl

/-- `complexScalarRayleighLaw v` is a Borel probability measure on `ℂ`. -/
instance isProbabilityMeasure_complexScalarRayleighLaw (v : ℝ) :
    IsProbabilityMeasure (complexScalarRayleighLaw v) := by
  rw [complexScalarRayleighLaw_def]
  infer_instance

/-- At unit variance `v = 1`, `complexScalarRayleighLaw 1` coincides with
`stdComplexGaussianMeasure`. -/
@[simp]
theorem complexScalarRayleighLaw_one :
    complexScalarRayleighLaw 1 = stdComplexGaussianMeasure := by
  rw [complexScalarRayleighLaw_def, stdComplexGaussianMeasure_def]
  simp

/-- The squared modulus of a scalar $\mathcal{CN}(0, v)$ fading variable (`0 < v`) has
exponential distribution `expMeasure v⁻¹`. -/
theorem hasLaw_norm_sq_of_complexScalarRayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {v : ℝ} (hh : HasLaw h (complexScalarRayleighLaw v) P) (hv : 0 < v) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure v⁻¹) P := by
  have hC : ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    posSemidef_ofReal_smul_one 1 hv.le
  have hmap : (complexScalarRayleighLaw v).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure v⁻¹ := by
    rw [complexScalarRayleighLaw_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hmod := map_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC 0
    simp only [Function.comp_def, Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Complex.ofReal_re] at hmod ⊢
    rw [hmod]
    simpa [one_div] using expMeasure_map_const_mul (r := 1) (c := v) hv
  exact (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable hmap).comp hh

/-- Measure-pushforward form: `(complexScalarRayleighLaw v).map (‖·‖ ^ 2) = expMeasure v⁻¹`
for `0 < v`. -/
@[simp]
theorem map_norm_sq_complexScalarRayleighLaw {v : ℝ} (hv : 0 < v) :
    (complexScalarRayleighLaw v).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure v⁻¹ :=
  (hasLaw_norm_sq_of_complexScalarRayleigh
    (HasLaw.id (μ := complexScalarRayleighLaw v)) hv).map_eq

/-- Centered isotropic proper complex Gaussian vector fading law $\mathcal{CN}(0, v I_N)$ on
`EuclideanSpace ℂ (Fin N)` with per-antenna complex variance `v`. -/
@[expose] def rayleighChannelLaw (N : ℕ) (v : ℝ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map (WithLp.toLp 2)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.rayleighChannelLaw`. -/
theorem rayleighChannelLaw_def (N : ℕ) (v : ℝ) :
    rayleighChannelLaw N v =
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map (WithLp.toLp 2) := rfl

/-- `rayleighChannelLaw N v` is a Borel probability measure on `EuclideanSpace ℂ (Fin N)`. -/
instance isProbabilityMeasure_rayleighChannelLaw (N : ℕ) (v : ℝ) :
    IsProbabilityMeasure (rayleighChannelLaw N v) := by
  rw [rayleighChannelLaw_def]
  infer_instance

private lemma properComplexGaussianMeasure_zero_smul_one_eq_map (N : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    properComplexGaussianMeasure (0 : Fin N → ℂ) ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun z ↦ (Real.sqrt v : ℂ) • z) := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ).PosSemidef := Matrix.PosSemidef.one
  let L : Matrix (Fin N) (Fin N) ℂ := (Real.sqrt v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hL_mul : ∀ z : Fin N → ℂ, L *ᵥ z = (Real.sqrt v : ℂ) • z := fun z ↦ by
    simp [L, Matrix.smul_mulVec]
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ =
      (v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hsq : (Real.sqrt v : ℂ) * (Real.sqrt v : ℂ) = (v : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv]
    simp only [L, Matrix.mul_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [hsq]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) h1 L 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  rw [← haff]
  simp only [hL_mul, add_zero]

/-- For positive antenna count `n + 1` and `0 < v`, the squared Euclidean norm of a
`rayleighChannelLaw (n + 1) v` random vector has law `gammaMeasure ((n + 1 : ℕ) : ℝ) v⁻¹`. -/
theorem hasLaw_norm_sq_of_rayleighChannel_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {h : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v : ℝ}
    (hh : HasLaw h (rayleighChannelLaw (n + 1) v) P) (hv : 0 < v) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (gammaMeasure ((n + 1 : ℕ) : ℝ) v⁻¹) P := by
  have hmap : (rayleighChannelLaw (n + 1) v).map
      (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2) =
      gammaMeasure ((n + 1 : ℕ) : ℝ) v⁻¹ := by
    rw [rayleighChannelLaw_def, properComplexGaussianMeasure_zero_smul_one_eq_map (n + 1) hv.le,
      Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def]
    have hfn : (fun z : Fin (n + 1) → ℂ ↦ ‖WithLp.toLp 2 ((Real.sqrt v : ℂ) • z)‖ ^ 2) =
        fun z : Fin (n + 1) → ℂ ↦ v * ∑ i : Fin (n + 1), ‖z i‖ ^ 2 := by
      ext z
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg v), mul_pow, Real.sq_sqrt hv.le]
    rw [hfn]
    have hid : HasLaw (fun z : Fin (n + 1) → ℂ ↦ z)
        (properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ) 1)
        (properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ) 1) :=
      HasLaw.id (μ := properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ) 1)
    simpa using (hasLaw_mul_sum_norm_sq_properComplexGaussianMeasure hid hv).map_eq
  exact (HasLaw.mk
    (by fun_prop : Measurable fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2).aemeasurable
    hmap).comp hh

/-- For any antenna count `N : ℕ` and `0 < v`, the squared Euclidean norm of a
`rayleighChannelLaw N v` random vector has law `erlangMeasure N v⁻¹`. -/
theorem hasLaw_norm_sq_of_rayleighChannel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {h : Ω → EuclideanSpace ℂ (Fin N)} {v : ℝ}
    (hh : HasLaw h (rayleighChannelLaw N v) P) (hv : 0 < v) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (erlangMeasure N v⁻¹) P := by
  cases N with
  | zero =>
    have h0 : (fun ω ↦ ‖h ω‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext ω
      have hz : h ω = 0 := Subsingleton.elim _ _
      simp [hz]
    rw [h0, erlangMeasure_zero]
    let _ := hh.isProbabilityMeasure
    refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
  | succ n =>
    rw [erlangMeasure_succ, ← Nat.cast_succ]
    exact hasLaw_norm_sq_of_rayleighChannel_gamma hh hv

/-- Measure-pushforward form: `(rayleighChannelLaw N v).map (‖·‖ ^ 2) = erlangMeasure N v⁻¹`
for `0 < v`. -/
@[simp]
theorem map_norm_sq_rayleighChannelLaw (N : ℕ) {v : ℝ} (hv : 0 < v) :
    (rayleighChannelLaw N v).map (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖z‖ ^ 2) =
      erlangMeasure N v⁻¹ :=
  (hasLaw_norm_sq_of_rayleighChannel (HasLaw.id (μ := rayleighChannelLaw N v)) hv).map_eq

/-- A multi-antenna Rayleigh fading channel vector `h ~ rayleighChannelLaw (n + 1) v` with `0 < v`
is almost surely nonzero. -/
theorem ae_ne_zero_of_hasLaw_rayleighChannelLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {h : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v : ℝ}
    (hh : HasLaw h (rayleighChannelLaw (n + 1) v) P) (hv : 0 < v) :
    ∀ᵐ ω ∂P, h ω ≠ 0 := by
  have hsq := hasLaw_norm_sq_of_rayleighChannel_gamma hh hv
  have hae_pos : ∀ᵐ ω ∂P, 0 < ‖h ω‖ ^ 2 :=
    (hsq.ae_iff (measurableSet_Ioi (a := (0 : ℝ))).mem).2
      (ae_pos_gammaMeasure ((n + 1 : ℕ) : ℝ) v⁻¹)
  filter_upwards [hae_pos] with ω hω hzero
  simp [hzero] at hω

private lemma measurable_mulVec {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    Measurable (fun z : Fin N → ℂ ↦ U *ᵥ z) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma measurable_lpMulVec {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    Measurable (fun z : EuclideanSpace ℂ (Fin N) ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)) :=
  (WithLp.measurable_toLp 2 _).comp ((measurable_mulVec U).comp (WithLp.measurable_ofLp 2 _))

/-- Unitary invariance of `rayleighChannelLaw N v` (`0 ≤ v`) under matrices satisfying
`Uᴴ * U = 1`. -/
theorem map_mulVec_rayleighChannelLaw_of_conjTranspose_mul_self {N : ℕ} {v : ℝ} (hv : 0 ≤ v)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) :
    (rayleighChannelLaw N v).map (fun z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)) =
      rayleighChannelLaw N v := by
  have hC : ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    posSemidef_ofReal_smul_one N hv
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hcov : U * ((v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * Uᴴ =
      (v : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hC U 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  simp only [add_zero] at haff
  rw [rayleighChannelLaw_def, Measure.map_map (measurable_lpMulVec U) (WithLp.measurable_toLp 2 _)]
  simp only [Function.comp_def]
  rw [show (fun z : Fin N → ℂ ↦ WithLp.toLp 2 (U *ᵥ (WithLp.toLp 2 z).ofLp)) =
      (WithLp.toLp 2) ∘ (fun z : Fin N → ℂ ↦ U *ᵥ z) from rfl,
    ← Measure.map_map (WithLp.measurable_toLp 2 _) (measurable_mulVec U), haff]

/-- Unitary invariance of `rayleighChannelLaw N v` (`0 ≤ v`) under elements of
`Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem map_mulVec_rayleighChannelLaw_of_mem_unitaryGroup {N : ℕ} {v : ℝ} (hv : 0 ≤ v)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (rayleighChannelLaw N v).map (fun z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)) =
      rayleighChannelLaw N v :=
  map_mulVec_rayleighChannelLaw_of_conjTranspose_mul_self hv
    (Matrix.mem_unitaryGroup_iff'.mp hU)

/-- Random-vector form of unitary invariance of `rayleighChannelLaw N v` for `Uᴴ * U = 1`. -/
theorem HasLaw.mulVec_rayleighChannelLaw_of_conjTranspose_mul_self {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h : Ω → EuclideanSpace ℂ (Fin N)} {v : ℝ}
    (hh : HasLaw h (rayleighChannelLaw N v) P) (hv : 0 ≤ v)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (U *ᵥ (h ω).ofLp)) (rayleighChannelLaw N v) P :=
  (HasLaw.mk (measurable_lpMulVec U).aemeasurable
    (map_mulVec_rayleighChannelLaw_of_conjTranspose_mul_self hv hU)).comp hh

/-- Random-vector form of unitary invariance of `rayleighChannelLaw N v` for
`U ∈ Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem HasLaw.mulVec_rayleighChannelLaw_of_mem_unitaryGroup {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h : Ω → EuclideanSpace ℂ (Fin N)} {v : ℝ}
    (hh : HasLaw h (rayleighChannelLaw N v) P) (hv : 0 ≤ v)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (U *ᵥ (h ω).ofLp)) (rayleighChannelLaw N v) P :=
  HasLaw.mulVec_rayleighChannelLaw_of_conjTranspose_mul_self hh hv
    (Matrix.mem_unitaryGroup_iff'.mp hU)

/-! ### 2. MRT beamformer and unitary Householder frame -/

/-- Unit-norm maximum ratio transmission (MRT) beamforming vector `‖v‖⁻¹ • v`. -/
@[expose] def mrtBeamformer {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- Definitional expansion of `PaperLib.ProbabilityTheory.mrtBeamformer`. -/
theorem mrtBeamformer_def {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) :
    mrtBeamformer v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := rfl

@[simp]
theorem mrtBeamformer_zero (N : ℕ) :
    mrtBeamformer (0 : EuclideanSpace ℂ (Fin N)) = 0 := by
  simp [mrtBeamformer]

/-- Effective MRT channel power gain `‖⟪hBeam, hTarget⟫‖ ^ 2 / ‖hBeam‖ ^ 2` of `hTarget`
projected along beamformer direction `hBeam`. -/
@[expose] def mrtProjectedGain {N : ℕ} (hTarget hBeam : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ‖inner ℂ hBeam hTarget‖ ^ 2 / ‖hBeam‖ ^ 2

/-- Definitional expansion of `PaperLib.ProbabilityTheory.mrtProjectedGain`. -/
theorem mrtProjectedGain_def {N : ℕ} (hTarget hBeam : EuclideanSpace ℂ (Fin N)) :
    mrtProjectedGain hTarget hBeam = ‖inner ℂ hBeam hTarget‖ ^ 2 / ‖hBeam‖ ^ 2 := rfl

@[simp]
theorem mrtProjectedGain_zero_left {N : ℕ} (hBeam : EuclideanSpace ℂ (Fin N)) :
    mrtProjectedGain 0 hBeam = 0 := by
  simp [mrtProjectedGain]

@[simp]
theorem mrtProjectedGain_zero_right {N : ℕ} (hTarget : EuclideanSpace ℂ (Fin N)) :
    mrtProjectedGain hTarget 0 = 0 := by
  simp [mrtProjectedGain]

/-- For nonzero `v`, `mrtBeamformer v` has unit Euclidean norm. -/
theorem norm_mrtBeamformer {N : ℕ} {v : EuclideanSpace ℂ (Fin N)} (hv : v ≠ 0) :
    ‖mrtBeamformer v‖ = 1 := by
  rw [mrtBeamformer_def, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- `mrtProjectedGain hTarget hBeam` is always nonnegative. -/
theorem mrtProjectedGain_nonneg {N : ℕ} (hTarget hBeam : EuclideanSpace ℂ (Fin N)) :
    0 ≤ mrtProjectedGain hTarget hBeam := by
  rw [mrtProjectedGain_def]
  positivity

/-- Cauchy–Schwarz bound: `mrtProjectedGain hTarget hBeam ≤ ‖hTarget‖ ^ 2`. -/
theorem mrtProjectedGain_le_norm_sq {N : ℕ} (hTarget hBeam : EuclideanSpace ℂ (Fin N)) :
    mrtProjectedGain hTarget hBeam ≤ ‖hTarget‖ ^ 2 := by
  by_cases h0 : hBeam = 0
  · simp [h0]
  · rw [mrtProjectedGain_def]
    have hpos : 0 < ‖hBeam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    rw [div_le_iff₀ hpos]
    calc
      ‖inner ℂ hBeam hTarget‖ ^ 2 ≤ (‖hBeam‖ * ‖hTarget‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm hBeam hTarget) 2
      _ = ‖hTarget‖ ^ 2 * ‖hBeam‖ ^ 2 := by ring

/-- Expresses `mrtProjectedGain hTarget hBeam` as `‖⟪mrtBeamformer hBeam, hTarget⟫‖ ^ 2`. -/
theorem mrtProjectedGain_eq_norm_sq_inner_mrt {N : ℕ}
    (hTarget hBeam : EuclideanSpace ℂ (Fin N)) :
    mrtProjectedGain hTarget hBeam = ‖inner ℂ (mrtBeamformer hBeam) hTarget‖ ^ 2 := by
  rw [mrtProjectedGain_def, mrtBeamformer_def, inner_smul_left, Complex.conj_ofReal, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg hBeam))]
  ring

/-- Unit-modulus phase factor `ζ` used in the Householder reflection aligning `e₀` with
`mrtBeamformer v`. -/
@[expose] def mrtHouseholderPhase {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) : ℂ :=
  let vhat := mrtBeamformer v
  if vhat 0 = 0 then 1 else vhat 0 / (‖vhat 0‖ : ℂ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.mrtHouseholderPhase`. -/
theorem mrtHouseholderPhase_def {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    mrtHouseholderPhase v =
      if mrtBeamformer v 0 = 0 then 1
      else mrtBeamformer v 0 / (‖mrtBeamformer v 0‖ : ℂ) := rfl

/-- Householder vector `u = mrtBeamformer v + mrtHouseholderPhase v • e₀`. -/
@[expose] def mrtHouseholderVec {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  mrtBeamformer v + mrtHouseholderPhase v • EuclideanSpace.single 0 (1 : ℂ)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.mrtHouseholderVec`. -/
theorem mrtHouseholderVec_def {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    mrtHouseholderVec v =
      mrtBeamformer v + mrtHouseholderPhase v • EuclideanSpace.single 0 (1 : ℂ) := rfl

/-- Unitary Householder matrix `U(v) = -ζ • (I - (2 / ‖u‖^2) • u uᴴ)` mapping `e₀` to
`mrtBeamformer v`. -/
@[expose] def mrtHouseholderMatrix {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  let u := mrtHouseholderVec v
  (-mrtHouseholderPhase v) •
    ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
      ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec u.ofLp (star u.ofLp))

/-- Definitional expansion of `PaperLib.ProbabilityTheory.mrtHouseholderMatrix`. -/
theorem mrtHouseholderMatrix_def {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    mrtHouseholderMatrix v =
      (-mrtHouseholderPhase v) •
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
          ((2 / ‖mrtHouseholderVec v‖ ^ 2 : ℝ) : ℂ) •
            Matrix.vecMulVec (mrtHouseholderVec v).ofLp
              (star (mrtHouseholderVec v).ofLp)) := rfl

/-- `mrtHouseholderPhase v` has unit modulus for every `v`. -/
theorem norm_mrtHouseholderPhase_eq_one {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖mrtHouseholderPhase v‖ = 1 := by
  rw [mrtHouseholderPhase_def]
  split_ifs with h0
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]

private lemma star_mrtHouseholderPhase_mul_self {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    star (mrtHouseholderPhase v) * mrtHouseholderPhase v = 1 := by
  have h1 : ‖mrtHouseholderPhase v‖ = 1 := norm_mrtHouseholderPhase_eq_one v
  rw [Complex.star_def]
  simpa [h1] using Complex.conj_mul' (mrtHouseholderPhase v)

private lemma star_mrtHouseholderPhase_mul_coord {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    star (mrtHouseholderPhase v) * mrtBeamformer v 0 = (‖mrtBeamformer v 0‖ : ℂ) := by
  rw [mrtHouseholderPhase_def]
  split_ifs with h0
  · simp [h0]
  · rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul']
    have hne : (‖mrtBeamformer v 0‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    rw [sq, mul_div_cancel_right₀ _ hne]

private lemma norm_sq_mrtHouseholderVec_eq {n : ℕ} (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖mrtHouseholderVec v‖ ^ 2 = ‖mrtBeamformer v‖ ^ 2 + 2 * ‖mrtBeamformer v 0‖ + 1 := by
  let vhat := mrtBeamformer v
  let ζ := mrtHouseholderPhase v
  let e₀ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_left : inner ℂ e₀ vhat = vhat 0 := by
    simp [e₀, EuclideanSpace.inner_single_left]
  have he₀_right : inner ℂ vhat e₀ = star (vhat 0) := by
    simp [e₀, EuclideanSpace.inner_single_right]
  have h1 : inner ℂ (ζ • e₀) vhat = (‖vhat 0‖ : ℂ) := by
    rw [inner_smul_left, he₀_left]
    exact star_mrtHouseholderPhase_mul_coord v
  have h2 : inner ℂ vhat (ζ • e₀) = (‖vhat 0‖ : ℂ) := by
    rw [inner_smul_right, he₀_right]
    have hconj := congrArg star (star_mrtHouseholderPhase_mul_coord v)
    simpa [mul_comm] using hconj
  have h3 : inner ℂ (ζ • e₀) (ζ • e₀) = (1 : ℂ) := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]
    simp only [map_one, one_pow, mul_one]
    exact star_mrtHouseholderPhase_mul_self v
  have hfull : inner ℂ (mrtHouseholderVec v) (mrtHouseholderVec v) =
      inner ℂ vhat vhat + 2 * (‖vhat 0‖ : ℂ) + 1 := by
    rw [mrtHouseholderVec_def, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3]
    ring
  simp only [inner_self_eq_norm_sq_to_K] at hfull
  rw [sq, sq, ← map_mul, ← map_mul] at hfull
  have hre := congrArg RCLike.re hfull
  simpa [sq] using hre

/-- For `v ≠ 0`, `‖mrtHouseholderVec v‖ ^ 2 ≥ 2`. -/
theorem two_le_norm_sq_mrtHouseholderVec {n : ℕ}
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    2 ≤ ‖mrtHouseholderVec v‖ ^ 2 := by
  rw [norm_sq_mrtHouseholderVec_eq, norm_mrtBeamformer hv]
  linarith [norm_nonneg (mrtBeamformer v 0)]

private lemma one_le_norm_sq_mrtHouseholderVec {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    1 ≤ ‖mrtHouseholderVec v‖ ^ 2 := by
  rw [norm_sq_mrtHouseholderVec_eq]
  linarith [sq_nonneg ‖mrtBeamformer v‖, norm_nonneg (mrtBeamformer v 0)]

/-- Unitarity (`Uᴴ * U = 1`) of `mrtHouseholderMatrix v`. -/
theorem mrtHouseholderMatrix_conjTranspose_mul_self {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    (mrtHouseholderMatrix v)ᴴ * mrtHouseholderMatrix v = 1 := by
  let u := mrtHouseholderVec v
  let ζ := mrtHouseholderPhase v
  let c : ℂ := ((2 / ‖u‖ ^ 2 : ℝ) : ℂ)
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vecMulVec u.ofLp (star u.ofLp)
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 1 - c • P
  have hP_herm : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_vecMulVec]
  have hH_herm : Hᴴ = H := by
    simp [H, c, hP_herm]
  have hdot : star u.ofLp ⬝ᵥ u.ofLp = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have hinner : star u.ofLp ⬝ᵥ u.ofLp = inner ℂ u u := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simp
  have hP_sq : P * P = ((‖u‖ ^ 2 : ℝ) : ℂ) • P := by
    simp [P, Matrix.vecMulVec_mul_vecMulVec, hdot]
  have hu_ne : (‖u‖ ^ 2 : ℝ) ≠ 0 := by
    linarith [one_le_norm_sq_mrtHouseholderVec v]
  have hc_sq : c * c * ((‖u‖ ^ 2 : ℝ) : ℂ) = 2 * c := by
    have hreal : (2 / ‖u‖ ^ 2) * (2 / ‖u‖ ^ 2) * ‖u‖ ^ 2 = 2 * (2 / ‖u‖ ^ 2) := by
      field_simp
    have hcomplex := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    simpa [c] using hcomplex
  have hH_sq : H * H = 1 := by
    calc
      H * H = (1 - c • P) * (1 - c • P) := rfl
      _ = 1 - (2 * c) • P + (c * c) • (P * P) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, two_mul, add_smul]
        abel
      _ = 1 - (2 * c) • P + (c * c * ((‖u‖ ^ 2 : ℝ) : ℂ)) • P := by
        rw [hP_sq, smul_smul]
      _ = 1 := by
        rw [hc_sq, sub_add_cancel]
  have hU : mrtHouseholderMatrix v = (-ζ) • H := rfl
  have hzeta : star (-ζ) * (-ζ) = 1 := by
    simpa using star_mrtHouseholderPhase_mul_self v
  rw [hU, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hzeta,
    one_smul, hH_herm, hH_sq]

/-- Unitarity (`U * Uᴴ = 1`) of `mrtHouseholderMatrix v`. -/
theorem mrtHouseholderMatrix_mul_conjTranspose {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    mrtHouseholderMatrix v * (mrtHouseholderMatrix v)ᴴ = 1 :=
  mul_eq_one_comm.mp (mrtHouseholderMatrix_conjTranspose_mul_self v)

/-- `mrtHouseholderMatrix v` belongs to `Matrix.unitaryGroup (Fin (n + 1)) ℂ`. -/
theorem mrtHouseholderMatrix_mem_unitaryGroup {n : ℕ}
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    mrtHouseholderMatrix v ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (mrtHouseholderMatrix_conjTranspose_mul_self v)

/-- `mrtHouseholderMatrix v` maps the first standard basis vector `e₀` to `mrtBeamformer v` for
every nonzero `v`. -/
theorem mrtHouseholderMatrix_mulVec_single_zero {n : ℕ}
    {v : EuclideanSpace ℂ (Fin (n + 1))} (hv : v ≠ 0) :
    WithLp.toLp 2 ((mrtHouseholderMatrix v) *ᵥ (EuclideanSpace.single 0 (1 : ℂ)).ofLp) =
      mrtBeamformer v := by
  let vhat := mrtBeamformer v
  let ζ := mrtHouseholderPhase v
  let u := mrtHouseholderVec v
  let e₀ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℂ)
  have hu_sq : ‖u‖ ^ 2 = 2 * (1 + ‖vhat 0‖) := by
    rw [norm_sq_mrtHouseholderVec_eq, norm_mrtBeamformer hv]
    ring
  have hdot : star u.ofLp ⬝ᵥ e₀.ofLp = star ζ * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ) := by
    have hinner : star u.ofLp ⬝ᵥ e₀.ofLp = inner ℂ u e₀ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hinner]
    change inner ℂ (mrtHouseholderVec v) e₀ = star ζ * ((‖u‖ ^ 2 / 2 : ℝ) : ℂ)
    rw [mrtHouseholderVec_def, inner_add_left, inner_smul_left]
    have he₀_right : inner ℂ vhat e₀ = star (vhat 0) := by
      simp [e₀, EuclideanSpace.inner_single_right]
    have he₀_self : inner ℂ e₀ e₀ = (1 : ℂ) := by
      simp [e₀]
    rw [he₀_right, he₀_self, mul_one, hu_sq]
    have hconj : star (vhat 0) = star ζ * (‖vhat 0‖ : ℂ) := by
      have h1 : star ζ * vhat 0 = (‖vhat 0‖ : ℂ) := star_mrtHouseholderPhase_mul_coord v
      have h2 : mrtHouseholderPhase v * star (vhat 0) = (‖vhat 0‖ : ℂ) := by
        simpa [mul_comm] using congrArg star h1
      calc
        star (vhat 0) = (star ζ * ζ) * star (vhat 0) := by
          rw [star_mrtHouseholderPhase_mul_self v, one_mul]
        _ = star ζ * (ζ * star (vhat 0)) := by ring
        _ = star ζ * (‖vhat 0‖ : ℂ) := by rw [h2]
    rw [hconj]
    push_cast
    change star ζ * (‖vhat 0‖ : ℂ) + star ζ = star ζ * (2 * (1 + (‖vhat 0‖ : ℂ)) / 2)
    ring
  have hu_pos : (0 : ℝ) < ‖u‖ ^ 2 := by
    linarith [two_le_norm_sq_mrtHouseholderVec hv]
  have hcoeff : ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ e₀.ofLp) = star ζ := by
    rw [hdot, mul_comm (star ζ), ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_div_cancel₀ hu_pos.ne', div_self two_ne_zero, Complex.ofReal_one, one_mul]
  have hmulVec : (mrtHouseholderMatrix v) *ᵥ e₀.ofLp = vhat.ofLp := by
    rw [mrtHouseholderMatrix_def]
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    have hvec : (-ζ) • (e₀.ofLp - ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) •
        (MulOpposite.op (star u.ofLp ⬝ᵥ e₀.ofLp) • u.ofLp)) = vhat.ofLp := by
      have hzeta1 : star ζ * ζ = 1 := star_mrtHouseholderPhase_mul_self v
      have hzeta2 : (-ζ) * (-star ζ) = 1 := by
        rw [neg_mul_neg, mul_comm]
        exact hzeta1
      ext i
      have hcoord : ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ e₀.ofLp) * u i = star ζ * u i := by
        rw [hcoeff]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      rw [mul_comm (u i), ← mul_assoc, hcoord]
      have hu_i : u i = vhat i + ζ * e₀ i := rfl
      rw [hu_i]
      calc
        (-ζ) * (e₀ i - star ζ * (vhat i + ζ * e₀ i))
          = (-ζ) * ((1 - star ζ * ζ) * e₀ i - star ζ * vhat i) := by ring
        _ = (-ζ) * (-star ζ * vhat i) := by rw [hzeta1, sub_self, zero_mul, zero_sub]; ring
        _ = ((-ζ) * (-star ζ)) * vhat i := by ring
        _ = vhat i := by rw [hzeta2, one_mul]
    exact hvec
  ext i
  exact congrArg (fun f : Fin (n + 1) → ℂ ↦ f i) hmulVec

/-! ### 3. Joint product law and dual projection formula under MRT beamforming -/

private lemma inner_mulVec_of_conjTranspose_mul_self {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (x y : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (WithLp.toLp 2 (U *ᵥ x.ofLp)) (WithLp.toLp 2 (U *ᵥ y.ofLp)) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (U *ᵥ y.ofLp) ⬝ᵥ star (U *ᵥ x.ofLp) = y.ofLp ⬝ᵥ star x.ofLp
  rw [dotProduct_comm (U *ᵥ y.ofLp), dotProduct_comm y.ofLp,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private lemma norm_sq_mulVec_of_conjTranspose_mul_self {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : Uᴴ * U = 1) (z : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (U *ᵥ z.ofLp)‖ ^ 2 = ‖z‖ ^ 2 := by
  have h := inner_mulVec_of_conjTranspose_mul_self hU z z
  simp only [inner_self_eq_norm_sq_to_K] at h
  rw [sq, sq, ← map_mul, ← map_mul] at h
  have hre := congrArg RCLike.re h
  simpa [sq] using hre

private lemma hasLaw_coord_zero_prod_sum_erase {n : ℕ} {v₂ : ℝ} (hv₂ : 0 < v₂) :
    HasLaw (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ (‖z 0‖ ^ 2, ‖z‖ ^ 2 - ‖z 0‖ ^ 2))
      ((expMeasure v₂⁻¹).prod (erlangMeasure n v₂⁻¹)) (rayleighChannelLaw (n + 1) v₂) := by
  let πStd : Measure (Fin (n + 1) → ℂ) :=
    Measure.pi (fun _ : Fin (n + 1) ↦ stdComplexGaussianMeasure)
  let X : Fin (n + 1) → (Fin (n + 1) → ℂ) → ℝ := fun i w ↦ v₂ * ‖w i‖ ^ 2
  have hX_ind : iIndepFun X πStd := by
    have hpi : iIndepFun (fun (i : Fin (n + 1)) (w : Fin (n + 1) → ℂ) ↦ w i) πStd :=
      iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ stdComplexGaussianMeasure)
        (fun _ ↦ aemeasurable_id)
    exact hpi.comp (fun _ z ↦ v₂ * ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hX_exp (i : Fin (n + 1)) : HasLaw (X i) (expMeasure v₂⁻¹) πStd := by
    have heval : HasLaw (fun w : Fin (n + 1) → ℂ ↦ w i) stdComplexGaussianMeasure πStd :=
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ stdComplexGaussianMeasure) i).map_eq⟩
    exact hasLaw_mul_norm_sq_of_stdComplexGaussian heval hv₂
  have hX_erlang (i : Fin (n + 1)) : HasLaw (X i) (erlangMeasure 1 v₂⁻¹) πStd := by
    rw [erlangMeasure_one]
    exact hX_exp i
  let sRest : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hsRest_sum : ∑ i ∈ sRest, (1 : ℕ) = n := by
    simp [sRest]
  have hRest_law : HasLaw (fun w ↦ ∑ i ∈ sRest, X i w) (erlangMeasure n v₂⁻¹) πStd := by
    have h := iIndepFun.hasLaw_sum_erlangMeasure hX_ind (s := sRest) (inv_pos.mpr hv₂)
      (fun i _ ↦ hX_erlang i)
    rwa [hsRest_sum] at h
  have h0_ind : IndepFun (X 0) (fun w ↦ ∑ i ∈ sRest, X i w) πStd := by
    have hind := (hX_ind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX_exp i).aemeasurable)
      (Finset.notMem_erase 0 Finset.univ)).symm
    convert hind using 1
    ext w
    simp [sRest]
  have hpair_π : HasLaw (fun w ↦ (X 0 w, ∑ i ∈ sRest, X i w))
      ((expMeasure v₂⁻¹).prod (erlangMeasure n v₂⁻¹)) πStd :=
    h0_ind.hasLaw_prod (hX_exp 0) hRest_law
  have hscale_law : HasLaw (fun w : Fin (n + 1) → ℂ ↦ (Real.sqrt v₂ : ℂ) • w)
      (properComplexGaussianMeasure (0 : Fin (n + 1) → ℂ)
        ((v₂ : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))) πStd := by
    refine ⟨(by fun_prop : Measurable fun w : Fin (n + 1) → ℂ ↦
      (Real.sqrt v₂ : ℂ) • w).aemeasurable, ?_⟩
    rw [properComplexGaussianMeasure_zero_smul_one_eq_map (n + 1) hv₂.le,
      properComplexGaussianMeasure_zero_one_eq_pi (Fin (n + 1))]
  have hfn : (fun w : Fin (n + 1) → ℂ ↦
      (‖WithLp.toLp 2 ((Real.sqrt v₂ : ℂ) • w) 0‖ ^ 2,
        ‖WithLp.toLp 2 ((Real.sqrt v₂ : ℂ) • w)‖ ^ 2 -
          ‖WithLp.toLp 2 ((Real.sqrt v₂ : ℂ) • w) 0‖ ^ 2)) =
      fun w : Fin (n + 1) → ℂ ↦ (X 0 w, ∑ i ∈ sRest, X i w) := by
    ext w
    · simp [X, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v₂), mul_pow,
        Real.sq_sqrt hv₂.le]
    · have h0eq : ‖WithLp.toLp 2 ((Real.sqrt v₂ : ℂ) • w) 0‖ ^ 2 = X 0 w := by
        simp [X, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v₂), mul_pow,
          Real.sq_sqrt hv₂.le]
      have htot : ‖WithLp.toLp 2 ((Real.sqrt v₂ : ℂ) • w)‖ ^ 2 = ∑ i : Fin (n + 1), X i w := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [X, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v₂), mul_pow,
          Real.sq_sqrt hv₂.le]
      rw [h0eq, htot, ← Finset.add_sum_erase Finset.univ (fun i ↦ X i w) (Finset.mem_univ 0),
        add_sub_cancel_left]
  refine ⟨(by fun_prop : Measurable fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦
    (‖z 0‖ ^ 2, ‖z‖ ^ 2 - ‖z 0‖ ^ 2)).aemeasurable, ?_⟩
  rw [rayleighChannelLaw_def, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _),
    ← hscale_law.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, hfn] using hpair_π.map_eq

/-- Joint product law of MRT beamforming gain `Y`, orthogonal residual power `Rperp`, and
beamformer channel power `S₁` for two independent multi-antenna Rayleigh fading channels:
`(Y, (Rperp, S₁)) ~ expMeasure v₂⁻¹ ⊗ (erlangMeasure n v₂⁻¹ ⊗ gammaMeasure (n + 1) v₁⁻¹)`. -/
theorem hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    HasLaw (fun ω ↦
        (mrtProjectedGain (h₂ ω) (h₁ ω),
          (‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω), ‖h₁ ω‖ ^ 2)))
      ((expMeasure v₂⁻¹).prod
        ((erlangMeasure n v₂⁻¹).prod (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹))) P := by
  let _ := hh₁.isProbabilityMeasure
  let μ₁ := rayleighChannelLaw (n + 1) v₁
  let μ₂ := rayleighChannelLaw (n + 1) v₂
  let νY := expMeasure v₂⁻¹
  let νR := erlangMeasure n v₂⁻¹
  let νS := gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure (by positivity : (0 : ℝ) < (n + 1 : ℕ))
    (inv_pos.mpr hv₁)
  let Φ : EuclideanSpace ℂ (Fin (n + 1)) × EuclideanSpace ℂ (Fin (n + 1)) → ℝ × (ℝ × ℝ) :=
    fun p ↦ (mrtProjectedGain p.2 p.1, (‖p.2‖ ^ 2 - mrtProjectedGain p.2 p.1, ‖p.1‖ ^ 2))
  have hΦ_meas : Measurable Φ := by
    have hgain : Measurable (fun p : EuclideanSpace ℂ (Fin (n + 1)) ×
        EuclideanSpace ℂ (Fin (n + 1)) ↦ mrtProjectedGain p.2 p.1) := by
      simp only [mrtProjectedGain_def]
      exact (continuous_inner.norm.pow 2).measurable.div
        (continuous_norm.comp continuous_fst |>.pow 2).measurable
    exact hgain.prodMk (((continuous_norm.comp continuous_snd |>.pow 2).measurable.sub hgain).prodMk
      (continuous_norm.comp continuous_fst |>.pow 2).measurable)
  have hmap_eq : (μ₁.prod μ₂).map Φ = νY.prod (νR.prod νS) := by
    have hpair_law : HasLaw (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦
        (‖z 0‖ ^ 2, ‖z‖ ^ 2 - ‖z 0‖ ^ 2)) (νY.prod νR) μ₂ :=
      hasLaw_coord_zero_prod_sum_erase hv₂
    have hS_law : HasLaw (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖v‖ ^ 2) νS μ₁ :=
      hasLaw_norm_sq_of_rayleighChannel_gamma (HasLaw.id (μ := μ₁)) hv₁
    have hfiber : ∀ v : EuclideanSpace ℂ (Fin (n + 1)), v ≠ 0 →
        μ₂.map (fun w ↦ Φ (v, w)) =
          (νY.prod νR).map (fun p : ℝ × ℝ ↦ (p.1, (p.2, ‖v‖ ^ 2))) := by
      intro v hv
      let U := mrtHouseholderMatrix v
      have hU : Uᴴ * U = 1 := mrtHouseholderMatrix_conjTranspose_mul_self v
      let T : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) :=
        fun z ↦ WithLp.toLp 2 (U *ᵥ z.ofLp)
      have hT_meas : Measurable T := measurable_lpMulVec U
      have hμ₂_inv : μ₂.map T = μ₂ :=
        map_mulVec_rayleighChannelLaw_of_conjTranspose_mul_self hv₂.le hU
      have hΦ_meas_v : Measurable (fun w ↦ Φ (v, w)) :=
        hΦ_meas.comp (measurable_const.prodMk measurable_id)
      rw [← hμ₂_inv, Measure.map_map hΦ_meas_v hT_meas]
      change Measure.map (fun z ↦ Φ (v, T z)) μ₂ = _
      have hcomp_eq : (fun z ↦ Φ (v, T z)) =
          (fun p : ℝ × ℝ ↦ (p.1, (p.2, ‖v‖ ^ 2))) ∘
            (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ (‖z 0‖ ^ 2, ‖z‖ ^ 2 - ‖z 0‖ ^ 2)) := by
        ext z
        · simp only [Function.comp_apply, Φ]
          rw [mrtProjectedGain_eq_norm_sq_inner_mrt,
            ← mrtHouseholderMatrix_mulVec_single_zero hv]
          change ‖inner ℂ (T (EuclideanSpace.single 0 (1 : ℂ))) (T z)‖ ^ 2 = ‖z 0‖ ^ 2
          rw [inner_mulVec_of_conjTranspose_mul_self hU]
          simp [EuclideanSpace.inner_single_left]
        · simp only [Function.comp_apply, Φ]
          have hnorm_Tz : ‖T z‖ ^ 2 = ‖z‖ ^ 2 := norm_sq_mulVec_of_conjTranspose_mul_self hU z
          have hgain_Tz : mrtProjectedGain (T z) v = ‖z 0‖ ^ 2 := by
            rw [mrtProjectedGain_eq_norm_sq_inner_mrt,
              ← mrtHouseholderMatrix_mulVec_single_zero hv]
            change ‖inner ℂ (T (EuclideanSpace.single 0 (1 : ℂ))) (T z)‖ ^ 2 = ‖z 0‖ ^ 2
            rw [inner_mulVec_of_conjTranspose_mul_self hU]
            simp [EuclideanSpace.inner_single_left]
          rw [hnorm_Tz, hgain_Tz]
        · rfl
      rw [hcomp_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hpair_law.map_eq]
    ext s hs
    rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs)]
    have hae_v : ∀ᵐ v ∂μ₁, v ≠ 0 :=
      ae_ne_zero_of_hasLaw_rayleighChannelLaw (HasLaw.id (μ := μ₁)) hv₁
    have hae_integrand :
        (fun v ↦ μ₂ (Prod.mk v ⁻¹' (Φ ⁻¹' s))) =ᵐ[μ₁]
          fun v ↦ ∫⁻ p : ℝ × ℝ, s.indicator 1 (p.1, (p.2, ‖v‖ ^ 2)) ∂(νY.prod νR) := by
      filter_upwards [hae_v] with v hv
      have hΦ_meas_v : Measurable (fun w ↦ Φ (v, w)) :=
        hΦ_meas.comp (measurable_const.prodMk measurable_id)
      have hpre : Prod.mk v ⁻¹' (Φ ⁻¹' s) = (fun w ↦ Φ (v, w)) ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hΦ_meas_v hs, hfiber v hv, Measure.map_apply (by fun_prop) hs,
        ← lintegral_indicator_one ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
          (p.1, (p.2, ‖v‖ ^ 2))) hs)]
      rfl
    rw [lintegral_congr_ae hae_integrand]
    have hswap :
        (∫⁻ v, ∫⁻ p : ℝ × ℝ, s.indicator 1 (p.1, (p.2, ‖v‖ ^ 2)) ∂(νY.prod νR) ∂μ₁) =
          ∫⁻ p : ℝ × ℝ, ∫⁻ v, s.indicator 1 (p.1, (p.2, ‖v‖ ^ 2)) ∂μ₁ ∂(νY.prod νR) := by
      refine lintegral_lintegral_swap ?_
      exact (measurable_const.indicator hs).comp
        (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk
          (continuous_norm.comp continuous_fst |>.pow 2).measurable)) |>.aemeasurable
    rw [hswap]
    have hinner_S : ∀ p : ℝ × ℝ,
        (∫⁻ v, s.indicator 1 (p.1, (p.2, ‖v‖ ^ 2)) ∂μ₁) =
          νS ((fun s₁ : ℝ ↦ (p.1, (p.2, s₁))) ⁻¹' s) := by
      intro p
      let g : EuclideanSpace ℂ (Fin (n + 1)) → ℝ := fun v ↦ ‖v‖ ^ 2
      have hg : Measurable g := by fun_prop
      let t : Set ℝ := (fun s₁ : ℝ ↦ (p.1, (p.2, s₁))) ⁻¹' s
      have ht : MeasurableSet t := (by fun_prop : Measurable fun s₁ : ℝ ↦ (p.1, (p.2, s₁))) hs
      have hind_eq : (fun v ↦ s.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (p.1, (p.2, ‖v‖ ^ 2))) =
          (g ⁻¹' t).indicator 1 := rfl
      rw [hind_eq, lintegral_indicator_one (hg ht), ← Measure.map_apply hg ht, hS_law.map_eq]
    simp_rw [hinner_S]
    let B : Set ((ℝ × ℝ) × ℝ) := MeasurableEquiv.prodAssoc ⁻¹' s
    have hB : MeasurableSet B := MeasurableEquiv.prodAssoc.measurable hs
    have hpre_B : ∀ p : ℝ × ℝ, Prod.mk p ⁻¹' B = (fun s₁ : ℝ ↦ (p.1, (p.2, s₁))) ⁻¹' s :=
      fun _ ↦ rfl
    simp_rw [← hpre_B]
    rw [← Measure.prod_apply hB, ← (measurePreserving_prodAssoc νY νR νS).measure_preimage
      hs.nullMeasurableSet]
  exact (HasLaw.mk hΦ_meas.aemeasurable hmap_eq).comp (hindep.hasLaw_prod hh₁ hh₂)

private lemma isProbabilityMeasure_gammaMeasure_succ (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (gammaMeasure ((n + 1 : ℕ) : ℝ) r) :=
  isProbabilityMeasure_gammaMeasure (by positivity) hr

private lemma hasLaw_orthogonal_prod_first_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    HasLaw (fun ω ↦ (‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω), ‖h₁ ω‖ ^ 2))
      ((erlangMeasure n v₂⁻¹).prod (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹)) P := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv₂)
  exact (HasLaw.mk measurable_snd.aemeasurable Measure.snd_prod).comp
    (hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Nested product-law form `((Y, Rperp), S₁) ~ (expMeasure v₂⁻¹ ⊗ erlangMeasure n v₂⁻¹) ⊗
gammaMeasure (n + 1) v₁⁻¹` for independent multi-antenna Rayleigh fading channels. -/
theorem hasLaw_mrtProjectedGain_orthogonal_prod_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    HasLaw (fun ω ↦
        ((mrtProjectedGain (h₂ ω) (h₁ ω), ‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)),
          ‖h₁ ω‖ ^ 2))
      (((expMeasure v₂⁻¹).prod (erlangMeasure n v₂⁻¹)).prod
        (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹)) P := by
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  have hassoc := (measurePreserving_prodAssoc (expMeasure v₂⁻¹) (erlangMeasure n v₂⁻¹)
    (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹)).symm
  exact (HasLaw.mk hassoc.measurable.aemeasurable hassoc.map_eq).comp
    (hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Marginal exponential law `expMeasure v₂⁻¹` of the MRT projected gain
`mrtProjectedGain (h₂ ω) (h₁ ω)`. -/
theorem hasLaw_mrtProjectedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    HasLaw (fun ω ↦ mrtProjectedGain (h₂ ω) (h₁ ω)) (expMeasure v₂⁻¹) P := by
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  exact (HasLaw.mk measurable_fst.aemeasurable Measure.fst_prod).comp
    (hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Marginal Erlang law `erlangMeasure n v₂⁻¹` of the orthogonal residual power
`‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)`. -/
theorem hasLaw_orthogonal_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    HasLaw (fun ω ↦ ‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω))
      (erlangMeasure n v₂⁻¹) P := by
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  exact (HasLaw.mk measurable_fst.aemeasurable Measure.fst_prod).comp
    (hasLaw_orthogonal_prod_first_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Marginal Gamma law `gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹` of `‖h₁ ω‖ ^ 2`. -/
theorem hasLaw_first_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    HasLaw (fun ω ↦ ‖h₁ ω‖ ^ 2) (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹) P := by
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  exact (HasLaw.mk measurable_snd.aemeasurable Measure.snd_prod).comp
    (hasLaw_orthogonal_prod_first_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

private lemma indepFun_of_hasLaw_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} {f : Ω → α} {g : Ω → β} {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfg : HasLaw (fun ω ↦ (f ω, g ω)) (μ.prod ν) P) :
    IndepFun f g P := by
  let _ := hfg.isProbabilityMeasure
  have hf : HasLaw f μ P := (HasLaw.mk measurable_fst.aemeasurable Measure.fst_prod).comp hfg
  have hg : HasLaw g ν P := (HasLaw.mk measurable_snd.aemeasurable Measure.snd_prod).comp hfg
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    hfg.map_eq, hf.map_eq, hg.map_eq]

/-- Independence of the MRT projected gain `Y` and orthogonal residual power `Rperp`. -/
theorem indepFun_mrtProjectedGain_orthogonal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    IndepFun (fun ω ↦ mrtProjectedGain (h₂ ω) (h₁ ω))
      (fun ω ↦ ‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)) P := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  exact indepFun_of_hasLaw_prod ((HasLaw.mk measurable_fst.aemeasurable Measure.fst_prod).comp
    (hasLaw_mrtProjectedGain_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂))

/-- Independence of the MRT projected gain `Y` and beamformer channel power `S₁`. -/
theorem indepFun_mrtProjectedGain_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    IndepFun (fun ω ↦ mrtProjectedGain (h₂ ω) (h₁ ω)) (fun ω ↦ ‖h₁ ω‖ ^ 2) P := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  have hmap : ((expMeasure v₂⁻¹).prod
      ((erlangMeasure n v₂⁻¹).prod (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹))).map
      (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, p.2.2)) =
      (expMeasure v₂⁻¹).prod (gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹) :=
    ((MeasurePreserving.id (expMeasure v₂⁻¹)).prod
      (measurePreserving_snd (μ := erlangMeasure n v₂⁻¹)
        (ν := gammaMeasure ((n + 1 : ℕ) : ℝ) v₁⁻¹))).map_eq
  exact indepFun_of_hasLaw_prod ((HasLaw.mk (by fun_prop) hmap).comp
    (hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂))

/-- Independence of the orthogonal residual power `Rperp` and beamformer channel power `S₁`. -/
theorem indepFun_orthogonal_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    IndepFun (fun ω ↦ ‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)) (fun ω ↦ ‖h₁ ω‖ ^ 2) P := by
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  exact indepFun_of_hasLaw_prod (hasLaw_orthogonal_prod_first_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Independence of the MRT projected gain `Y` and the pair `(Rperp, S₁)`. -/
theorem indepFun_mrtProjectedGain_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    IndepFun (fun ω ↦ mrtProjectedGain (h₂ ω) (h₁ ω))
      (fun ω ↦ (‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω), ‖h₁ ω‖ ^ 2)) P := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  exact indepFun_of_hasLaw_prod
    (hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Independence of the pair `(Y, Rperp)` and the beamformer channel power `S₁`. -/
theorem indepFun_mrtProjectedGain_orthogonal_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hindep : IndepFun h₁ h₂ P)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    IndepFun (fun ω ↦ (mrtProjectedGain (h₂ ω) (h₁ ω),
        ‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)))
      (fun ω ↦ ‖h₁ ω‖ ^ 2) P := by
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_erlangMeasure n (inv_pos.mpr hv₂)
  let _ := isProbabilityMeasure_gammaMeasure_succ n (inv_pos.mpr hv₁)
  exact indepFun_of_hasLaw_prod
    (hasLaw_mrtProjectedGain_orthogonal_prod_norm_sq hv₁ hv₂ hindep hh₁ hh₂)

/-- Almost sure positivity of `Y + Rperp = ‖h₂‖ ^ 2` for `h₂ ~ rayleighChannelLaw (n + 1) v₂`
with `0 < v₂`. -/
theorem ae_add_orthogonal_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₂ : ℝ} (hv₂ : 0 < v₂)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    ∀ᵐ ω ∂P, 0 < mrtProjectedGain (h₂ ω) (h₁ ω) +
      (‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)) := by
  filter_upwards [ae_ne_zero_of_hasLaw_rayleighChannelLaw hh₂ hv₂] with ω hω
  rw [add_sub_cancel]
  exact sq_pos_of_pos (norm_pos_iff.mpr hω)

/-- Almost-sure dual projection identity:
`mrtProjectedGain (h₁ ω) (h₂ ω) = S₁ ω * (Y ω / (Y ω + Rperp ω))`. -/
theorem mrtProjectedGain_dual_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {h₁ h₂ : Ω → EuclideanSpace ℂ (Fin (n + 1))} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hh₁ : HasLaw h₁ (rayleighChannelLaw (n + 1) v₁) P)
    (hh₂ : HasLaw h₂ (rayleighChannelLaw (n + 1) v₂) P) :
    ∀ᵐ ω ∂P, mrtProjectedGain (h₁ ω) (h₂ ω) =
      ‖h₁ ω‖ ^ 2 *
        (mrtProjectedGain (h₂ ω) (h₁ ω) /
          (mrtProjectedGain (h₂ ω) (h₁ ω) + (‖h₂ ω‖ ^ 2 - mrtProjectedGain (h₂ ω) (h₁ ω)))) := by
  filter_upwards [ae_ne_zero_of_hasLaw_rayleighChannelLaw hh₁ hv₁,
    ae_ne_zero_of_hasLaw_rayleighChannelLaw hh₂ hv₂] with ω hω₁ hω₂
  rw [add_sub_cancel, mrtProjectedGain_def, mrtProjectedGain_def, norm_inner_symm (h₂ ω) (h₁ ω)]
  have hn₁ : ‖h₁ ω‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hω₁)).ne'
  rw [← mul_div_assoc, mul_div_cancel₀ _ hn₁]

/-- Active two-antenna witness (`n = 1`, `N = 2`) on the canonical product probability space
`EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)` with `v₁ = 1` and `v₂ = 2`. -/
private theorem witness_mrt_joint_orthogonal_law :
    let P : Measure (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
      (rayleighChannelLaw 2 1).prod (rayleighChannelLaw 2 2)
    HasLaw (fun ω : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) ↦
        (mrtProjectedGain ω.2 ω.1, (‖ω.2‖ ^ 2 - mrtProjectedGain ω.2 ω.1, ‖ω.1‖ ^ 2)))
      ((expMeasure 2⁻¹).prod ((erlangMeasure 1 2⁻¹).prod (gammaMeasure 2 1))) P ∧
      ∀ᵐ ω ∂P, mrtProjectedGain ω.1 ω.2 =
        ‖ω.1‖ ^ 2 *
          (mrtProjectedGain ω.2 ω.1 /
            (mrtProjectedGain ω.2 ω.1 + (‖ω.2‖ ^ 2 - mrtProjectedGain ω.2 ω.1))) := by
  intro P
  have hh₁ : HasLaw Prod.fst (rayleighChannelLaw 2 1) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hh₂ : HasLaw Prod.snd (rayleighChannelLaw 2 2) P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hindep : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hh₁.map_eq, hh₂.map_eq]
    exact Measure.map_id
  refine ⟨?_, mrtProjectedGain_dual_ae_eq one_pos two_pos hh₁ hh₂⟩
  simpa using hasLaw_mrtProjectedGain_prod_orthogonal_prod_norm_sq one_pos two_pos hindep hh₁ hh₂

/-- Sharpness witness showing `0 < v` cannot be relaxed to `0 ≤ v` in
`ae_ne_zero_of_hasLaw_rayleighChannelLaw`: at `v = 0`, `rayleighChannelLaw (n + 1) 0` is
`Measure.dirac 0`, so samples vanish almost everywhere. -/
private theorem witness_rayleighChannelLaw_zero_ae_zero (n : ℕ) :
    rayleighChannelLaw (n + 1) 0 = Measure.dirac 0 ∧
      ∀ᵐ z ∂rayleighChannelLaw (n + 1) 0, z = 0 := by
  have hdir : rayleighChannelLaw (n + 1) 0 = Measure.dirac 0 := by
    rw [rayleighChannelLaw_def, Complex.ofReal_zero, zero_smul, properComplexGaussianMeasure_zero,
      Measure.map_dirac' (WithLp.measurable_toLp 2 _)]
    rfl
  refine ⟨hdir, ?_⟩
  rw [hdir]
  simp

end PaperLib.ProbabilityTheory
