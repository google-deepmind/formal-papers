module

public import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
public import PaperLib.Analysis.Bochner.MatrixSpectralDensity
public import PaperLib.Probability.Process.SpectralRepresentation.OrthogonallyScattered

import Mathlib.Analysis.Fourier.AddCircle

/-!
# The Multivariate Discrete-Time Cramér–Rozanov Spectral Representation

This module establishes the discrete-time multivariate Cramér–Rozanov spectral representation for
`q`-dimensional wide-sense stationary sequences in `L²(Ω, P; ℂ)`:

1. **Multivariate wide-sense stationary sequences (`IsMultiWideSenseStationarySeq`)**:
   square-integrable two-sided complex sequences `η : Fin q → ℤ → Ω → ℂ` with shift-invariant
   expectations and cross-correlations, together with the real-valued counterpart
   `IsMultiWideSenseStationarySeqReal`, complexification `toComplex`, correlation matrix sequence
   `stationaryCorrMatrix`, and matrix-valued positive definiteness
   `isPosDefKernel_stationaryCorrMatrix`.
2. **Herglotz spectral measures on `[0, 2π)` and trigonometric `L²` density
   (`herglotzIcoMeasure`, `fourierModeLp`, `span_fourierModeLp_closure_eq_top`)**:
   pushes `TauCeti.herglotzMeasure` from `Circle` onto `[0, 2π) ⊆ ℝ` via
   `AddCircle.homeomorphCircle'` and `AddCircle.measurableEquivIco`, proves moment representation
   and uniqueness among finite Borel measures concentrated on `[0, 2π)`, and proves density of the
   trigonometric polynomials `span {ω ↦ exp(i ω n) : n ∈ ℤ}` in `Lp ℂ 2 μ` for every finite Borel
   measure `μ` on `ℝ` with `μ (Set.Ico 0 (2 * π))ᶜ = 0`.
3. **Cramér–Rozanov random spectral measures and cross-spectral distribution matrix
   (`spectralControlMeasure`, `cramerRozanovMeasure`, `spectralDistMatrix`)**:
   constructs the componentwise orthogonally scattered random measures `Φ_u` via Kolmogorov's
   isometric extension and the complex cross-spectral vector measures `F_{uν}` via four-term
   polarization, establishing the `P`-a.s. harmonic representation `η_u(n) = ∫ exp(i ω n) Φ_u(dω)`,
   cross-orthogonality `𝔼[Φ_u(Δ₁) conj(Φ_ν(Δ₂))] = F_{uν}(Δ₁ ∩ Δ₂)`, correlation integral
   recovery `B_{uν}(τ) = ∫ᵛ exp(i ω τ) dF_{uν}`, and concentration on `[0, 2π)`.

## Main declarations

* `PaperLib.ProbabilityTheory.IsMultiWideSenseStationarySeq`,
  `PaperLib.ProbabilityTheory.IsMultiWideSenseStationarySeqReal`,
  `PaperLib.ProbabilityTheory.IsMultiWideSenseStationarySeqReal.toComplex`,
  `PaperLib.ProbabilityTheory.stationaryCorrMatrix`,
  `PaperLib.ProbabilityTheory.IsMultiWideSenseStationarySeq.isPosDefKernel_stationaryCorrMatrix`:
  multivariate wide-sense stationary sequences and positive-definite correlation kernels.
* `PaperLib.ProbabilityTheory.herglotzIcoMeasure`,
  `PaperLib.ProbabilityTheory.herglotzIcoMeasure_compl_Ico`,
  `PaperLib.ProbabilityTheory.integral_exp_herglotzIcoMeasure`,
  `PaperLib.ProbabilityTheory.eq_herglotzIcoMeasure`,
  `PaperLib.ProbabilityTheory.fourierModeLp`,
  `PaperLib.ProbabilityTheory.span_fourierModeLp_closure_eq_top`:
  Herglotz representing measures on `[0, 2π)` and trigonometric `L²` density.
* `PaperLib.ProbabilityTheory.spectralControlMeasure`,
  `PaperLib.ProbabilityTheory.cramerRozanovMeasure`,
  `PaperLib.ProbabilityTheory.spectralDistMatrix`:
  Cramér–Rozanov random spectral measures and cross-spectral distribution matrix.
* `PaperLib.ProbabilityTheory.cramerRozanovMeasure_stochIntegral_fourierModeLp`,
  `PaperLib.ProbabilityTheory.integral_mul_conj_cramerRozanovMeasure`,
  `PaperLib.ProbabilityTheory.integral_mul_conj_cramerRozanovMeasure_of_disjoint`,
  `PaperLib.ProbabilityTheory.integral_mul_conj_cramerRozanovMeasure_self`,
  `PaperLib.ProbabilityTheory.spectralDistMatrix_diag_apply`,
  `PaperLib.ProbabilityTheory.stationaryCorrMatrix_eq_integral_spectralDistMatrix`,
  `PaperLib.ProbabilityTheory.spectralDistMatrix_apply_eq_zero_of_disjoint_Ico`,
  `PaperLib.ProbabilityTheory.variation_spectralDistMatrix_compl_Ico`:
  multivariate Cramér–Rozanov representation, cross-orthogonality, and correlation recovery.

## References

* N . Modarresi, S . Rezakhah, *A new structure for analyzing discrete scale invariant
  processes: Covariance and Spectra*, arXiv:1003.1187 (2010) (source licensed under CC BY 3.0).
-/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Multivariate Wide-Sense Stationary Sequences and Correlation Kernels -/

section WideSenseStationary

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A `q`-dimensional two-sided complex stochastic sequence `η : Fin q → ℤ → Ω → ℂ` is
**wide-sense stationary** under `P` when every variable belongs to `L²(P)` and both the first
moments and second-order cross-moments are shift-invariant in time. -/
def IsMultiWideSenseStationarySeq {q : ℕ} (η : Fin q → ℤ → Ω → ℂ) (P : Measure Ω) : Prop :=
  (∀ u n, MemLp (η u n) 2 P) ∧
    (∀ u n τ, ∫ ω, η u (n + τ) ω ∂P = ∫ ω, η u n ω ∂P) ∧
    (∀ u ν n τ, ∫ ω, η u (n + τ) ω * conj (η ν n ω) ∂P =
      ∫ ω, η u τ ω * conj (η ν 0 ω) ∂P)

/-- Definitional unfolding of `IsMultiWideSenseStationarySeq`. -/
theorem isMultiWideSenseStationarySeq_def {q : ℕ} (η : Fin q → ℤ → Ω → ℂ) (P : Measure Ω) :
    IsMultiWideSenseStationarySeq η P =
      ((∀ u n, MemLp (η u n) 2 P) ∧
        (∀ u n τ, ∫ ω, η u (n + τ) ω ∂P = ∫ ω, η u n ω ∂P) ∧
        (∀ u ν n τ, ∫ ω, η u (n + τ) ω * conj (η ν n ω) ∂P =
          ∫ ω, η u τ ω * conj (η ν 0 ω) ∂P)) := by rfl

@[grind =]
theorem isMultiWideSenseStationarySeq_iff {q : ℕ} {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω} :
    IsMultiWideSenseStationarySeq η P ↔
      (∀ u n, MemLp (η u n) 2 P) ∧
        (∀ u n τ, ∫ ω, η u (n + τ) ω ∂P = ∫ ω, η u n ω ∂P) ∧
        (∀ u ν n τ, ∫ ω, η u (n + τ) ω * conj (η ν n ω) ∂P =
          ∫ ω, η u τ ω * conj (η ν 0 ω) ∂P) := by exact Iff.rfl

/-- Real-valued `q`-dimensional wide-sense stationarity predicate on `(Ω, P)`. -/
def IsMultiWideSenseStationarySeqReal {q : ℕ} (η : Fin q → ℤ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ u n, MemLp (η u n) 2 P) ∧
    (∀ u n τ, ∫ ω, η u (n + τ) ω ∂P = ∫ ω, η u n ω ∂P) ∧
    (∀ u ν n τ, ∫ ω, η u (n + τ) ω * η ν n ω ∂P = ∫ ω, η u τ ω * η ν 0 ω ∂P)

/-- Definitional unfolding of `IsMultiWideSenseStationarySeqReal`. -/
theorem isMultiWideSenseStationarySeqReal_def {q : ℕ} (η : Fin q → ℤ → Ω → ℝ) (P : Measure Ω) :
    IsMultiWideSenseStationarySeqReal η P =
      ((∀ u n, MemLp (η u n) 2 P) ∧
        (∀ u n τ, ∫ ω, η u (n + τ) ω ∂P = ∫ ω, η u n ω ∂P) ∧
        (∀ u ν n τ, ∫ ω, η u (n + τ) ω * η ν n ω ∂P = ∫ ω, η u τ ω * η ν 0 ω ∂P)) := by rfl

@[grind =]
theorem isMultiWideSenseStationarySeqReal_iff {q : ℕ} {η : Fin q → ℤ → Ω → ℝ} {P : Measure Ω} :
    IsMultiWideSenseStationarySeqReal η P ↔
      (∀ u n, MemLp (η u n) 2 P) ∧
        (∀ u n τ, ∫ ω, η u (n + τ) ω ∂P = ∫ ω, η u n ω ∂P) ∧
        (∀ u ν n τ, ∫ ω, η u (n + τ) ω * η ν n ω ∂P = ∫ ω, η u τ ω * η ν 0 ω ∂P) := by exact Iff.rfl

/-- Complexification of a real multivariate wide-sense stationary sequence is wide-sense
stationary in `L²(Ω, P; ℂ)`. -/
theorem IsMultiWideSenseStationarySeqReal.toComplex {q : ℕ} {η : Fin q → ℤ → Ω → ℝ}
    {P : Measure Ω} (hη : IsMultiWideSenseStationarySeqReal η P) :
    IsMultiWideSenseStationarySeq (fun u n ω ↦ (η u n ω : ℂ)) P := by
  rcases hη with ⟨hmem, hmean, hcov⟩
  refine ⟨fun u n ↦ (hmem u n).continuousLinearMap_comp Complex.ofRealCLM,
    fun u n τ ↦ ?_, fun u ν n τ ↦ ?_⟩
  · rw [integral_complex_ofReal, integral_complex_ofReal, hmean u n τ]
  · simp_rw [conj_ofReal, ← ofReal_mul]
    rw [integral_complex_ofReal, integral_complex_ofReal, hcov u ν n τ]

/-- The `q × q` correlation matrix `stationaryCorrMatrix η P τ` of `η` at lag `τ : ℤ`, with
`(u, ν)`-entry `∫ ω, η u τ ω * conj (η ν 0 ω) ∂P`. -/
noncomputable def stationaryCorrMatrix {q : ℕ} (η : Fin q → ℤ → Ω → ℂ) (P : Measure Ω)
    (τ : ℤ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun u ν ↦ ∫ ω, η u τ ω * conj (η ν 0 ω) ∂P

/-- Definitional formula for `stationaryCorrMatrix`. -/
theorem stationaryCorrMatrix_def {q : ℕ} (η : Fin q → ℤ → Ω → ℂ) (P : Measure Ω) (τ : ℤ) :
    stationaryCorrMatrix η P τ = Matrix.of fun u ν ↦ ∫ ω, η u τ ω * conj (η ν 0 ω) ∂P := by rfl

@[simp, grind =]
theorem stationaryCorrMatrix_apply {q : ℕ} (η : Fin q → ℤ → Ω → ℂ) (P : Measure Ω)
    (τ : ℤ) (u ν : Fin q) :
    stationaryCorrMatrix η P τ u ν = ∫ ω, η u τ ω * conj (η ν 0 ω) ∂P := by rfl

namespace IsMultiWideSenseStationarySeq

variable {q : ℕ} {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω}

/-- Componentwise `L²(P)` membership of a wide-sense stationary sequence. -/
theorem memLp (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) (n : ℤ) :
    MemLp (η u n) 2 P :=
  hη.1 u n

/-- Integrability of `ω ↦ η u m ω * conj (η ν n ω)` for any two components and times. -/
theorem integrable_mul_conj (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (m n : ℤ) :
    Integrable (fun ω ↦ η u m ω * conj (η ν n ω)) P := by
  let fu := (hη.memLp u m).toLp (η u m)
  let fν := (hη.memLp ν n).toLp (η ν n)
  have hint := L2.integrable_inner (𝕜 := ℂ) fν fu
  refine hint.congr ?_
  filter_upwards [MemLp.coeFn_toLp (hη.memLp u m), MemLp.coeFn_toLp (hη.memLp ν n)]
    with ω hωu hων
  simp [fu, fν, hωu, hων]

/-- Lag-difference cross-correlation identity:
`∫ ω, η u m ω * conj (η ν n ω) ∂P = stationaryCorrMatrix η P (m - n) u ν`. -/
theorem integral_mul_conj_eq_stationaryCorrMatrix (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (m n : ℤ) :
    (∫ ω, η u m ω * conj (η ν n ω) ∂P) = stationaryCorrMatrix η P (m - n) u ν := by
  have hm : m = n + (m - n) := by omega
  conv_lhs => rw [hm]
  exact hη.2.2 u ν n (m - n)

/-- **Positive definiteness of the stationary correlation matrix kernel.** For any wide-sense
stationary sequence `η`, `stationaryCorrMatrix η P` satisfies `Matrix.IsPosDefKernel`. -/
theorem isPosDefKernel_stationaryCorrMatrix (hη : IsMultiWideSenseStationarySeq η P) :
    Matrix.IsPosDefKernel (stationaryCorrMatrix η P) := by
  rw [Matrix.isPosDefKernel_iff]
  intro m a s
  let Z : Fin q → Fin m → Lp ℂ 2 P := fun u k ↦ (hη.memLp u (s k)).toLp (η u (s k))
  have hcov : ∀ (u ν : Fin q) (k l : Fin m),
      stationaryCorrMatrix η P (s k - s l) u ν = ⟪Z ν l, Z u k⟫_ℂ := by
    intro u ν k l
    rw [← hη.integral_mul_conj_eq_stationaryCorrMatrix u ν (s k) (s l), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hη.memLp u (s k)),
      MemLp.coeFn_toLp (hη.memLp ν (s l))] with ω hk hl
    simp [Z, hk, hl]
  have hsum :
      (∑ u, ∑ ν, ∑ k, ∑ l, a u k * conj (a ν l) * stationaryCorrMatrix η P (s k - s l) u ν) =
        ⟪∑ ν, ∑ l, a ν l • Z ν l, ∑ u, ∑ k, a u k • Z u k⟫_ℂ := by
    simp_rw [hcov]
    rw [sum_inner]
    simp_rw [inner_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_smul_right, sum_inner, inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]
  exact Complex.nonneg_iff.mpr
    ⟨inner_self_nonneg (𝕜 := ℂ), by simpa using (inner_self_im (𝕜 := ℂ) _).symm⟩

end IsMultiWideSenseStationarySeq

end WideSenseStationary

/-! ### Part 2: Herglotz Measure on `[0, 2π)` and Trigonometric Polynomial `L²` Density -/

section HerglotzIco

private theorem continuous_circle_zpow (n : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ n :=
  (continuous_subtypeVal.comp (continuous_zpow (G := Circle) n)).congr
    fun z ↦ Circle.coe_zpow z n

/-- Canonical Borel measurable inverse `Circle → [0, 2π) ⊆ ℝ` sending `z` on the unit circle to
its unique angular representative in `Set.Ico 0 (2 * Real.pi)`. -/
noncomputable def circleToIco (z : Circle) : ℝ :=
  ((@AddCircle.measurableEquivIco (2 * Real.pi) ⟨Real.two_pi_pos⟩ 0
    (AddCircle.homeomorphCircle'.symm z)) : ℝ)

private theorem measurable_circleToIco : Measurable circleToIco :=
  measurable_subtypeVal.comp
    ((@AddCircle.measurableEquivIco (2 * Real.pi) ⟨Real.two_pi_pos⟩ 0).measurable.comp
      AddCircle.homeomorphCircle'.symm.continuous.measurable)

private theorem circleToIco_mem_Ico (z : Circle) :
    circleToIco z ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  dsimp only [circleToIco]
  rcases ((@AddCircle.measurableEquivIco (2 * Real.pi) ⟨Real.two_pi_pos⟩ 0)
    (AddCircle.homeomorphCircle'.symm z)).property with ⟨h1, h2⟩
  exact ⟨h1, by linarith⟩

private theorem exp_circleToIco (z : Circle) :
    Circle.exp (circleToIco z) = z := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  change AddCircle.homeomorphCircle'
    ((AddCircle.equivIco (2 * Real.pi) 0 (AddCircle.homeomorphCircle'.symm z) : ℝ) :
      AddCircle (2 * Real.pi)) = z
  rw [AddCircle.coe_equivIco, Homeomorph.apply_symm_apply]

private theorem circleToIco_exp {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    circleToIco (Circle.exp ω) = ω := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hω' : ω ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by rwa [zero_add]
  have hsymm : AddCircle.homeomorphCircle'.symm (Circle.exp ω) =
      (ω : AddCircle (2 * Real.pi)) := by
    apply AddCircle.homeomorphCircle'.injective
    rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk]
  change (AddCircle.equivIco (2 * Real.pi) 0
    (AddCircle.homeomorphCircle'.symm (Circle.exp ω)) : ℝ) = ω
  rw [hsymm]
  exact AddCircle.equivIco_coe_of_mem hω'

private theorem circle_exp_zpow_eq (ω : ℝ) (τ : ℤ) :
    ((Circle.exp ω : ℂ) ^ τ) = Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) := by
  rw [Circle.coe_exp, ← exp_intCast_mul]
  congr 1
  ring

/-- The canonical Herglotz representing measure on `ℝ` concentrated on `Set.Ico 0 (2 * Real.pi)`
associated to a sequence `φ : ℤ → ℂ`, obtained by pushing `TauCeti.herglotzMeasure φ` from
`Circle` onto `[0, 2π)` via `circleToIco`. -/
noncomputable def herglotzIcoMeasure (φ : ℤ → ℂ) : Measure ℝ :=
  (TauCeti.herglotzMeasure φ).map circleToIco

/-- Definitional formula for `herglotzIcoMeasure`. -/
theorem herglotzIcoMeasure_def (φ : ℤ → ℂ) :
    herglotzIcoMeasure φ = (TauCeti.herglotzMeasure φ).map circleToIco := by rfl

/-- `herglotzIcoMeasure φ` is a finite Borel measure on `ℝ`. -/
instance isFiniteMeasure_herglotzIcoMeasure (φ : ℤ → ℂ) :
    IsFiniteMeasure (herglotzIcoMeasure φ) := by
  rw [herglotzIcoMeasure]
  infer_instance

/-- `herglotzIcoMeasure φ` assigns measure `0` to the complement of `[0, 2π)`. -/
@[simp, grind =]
theorem herglotzIcoMeasure_compl_Ico (φ : ℤ → ℂ) :
    herglotzIcoMeasure φ (Set.Ico 0 (2 * Real.pi))ᶜ = 0 := by
  rw [herglotzIcoMeasure,
    Measure.map_apply measurable_circleToIco measurableSet_Ico.compl]
  have hpre : circleToIco ⁻¹' (Set.Ico (0 : ℝ) (2 * Real.pi))ᶜ = ∅ := by
    ext z
    simp [circleToIco_mem_Ico z]
  rw [hpre, measure_empty]

/-- **Herglotz moment representation on `[0, 2π)`.** For any positive-definite sequence
`φ : ℤ → ℂ` and lag `τ : ℤ`, `φ τ = ∫ ω, exp (i ω τ) ∂herglotzIcoMeasure φ`. -/
theorem integral_exp_herglotzIcoMeasure {φ : ℤ → ℂ} (hφ : TauCeti.IsPositiveDefiniteSub φ)
    (τ : ℤ) :
    (∫ ω, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) ∂herglotzIcoMeasure φ) = φ τ := by
  rw [herglotzIcoMeasure,
    integral_map measurable_circleToIco.aemeasurable (by fun_prop)]
  have heq : (fun z : Circle ↦ Complex.exp (Complex.I * (circleToIco z : ℂ) * (τ : ℂ))) =
      fun z : Circle ↦ (z : ℂ) ^ τ := by
    ext z
    rw [← circle_exp_zpow_eq, exp_circleToIco]
  rw [heq]
  exact TauCeti.integral_zpow_herglotzMeasure hφ τ

/-- **Uniqueness of the Herglotz measure on `[0, 2π)`.** Any finite Borel measure `μ` on `ℝ`
concentrated on `[0, 2π)` whose Fourier moments match `φ` equals `herglotzIcoMeasure φ`. -/
theorem eq_herglotzIcoMeasure {φ : ℤ → ℂ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ico 0 (2 * Real.pi))ᶜ = 0)
    (hrep : ∀ τ : ℤ, φ τ = ∫ ω, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) ∂μ) :
    μ = herglotzIcoMeasure φ := by
  let ν : Measure Circle := μ.map Circle.exp
  have hν_eq : ν = TauCeti.herglotzMeasure φ := by
    apply TauCeti.eq_herglotzMeasure
    intro τ
    rw [hrep τ]
    symm
    rw [integral_map Circle.exp.continuous.aemeasurable
      (continuous_circle_zpow τ).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ circle_exp_zpow_eq ω τ)
  have hmap : ν.map circleToIco = μ := by
    dsimp only [ν]
    rw [Measure.map_map measurable_circleToIco Circle.exp.continuous.measurable]
    have hae : circleToIco ∘ Circle.exp =ᵐ[μ] id := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) hsupp
      intro hmem
      exact hω (circleToIco_exp hmem)
    rw [Measure.map_congr hae, Measure.map_id]
  rw [herglotzIcoMeasure, ← hν_eq, hmap]

/-- The Herglotz `[0, 2π)` measure of the constant sequence `1` is `Measure.dirac 0`. -/
@[simp]
theorem herglotzIcoMeasure_one :
    herglotzIcoMeasure (1 : ℤ → ℂ) = Measure.dirac (0 : ℝ) := by
  symm
  apply eq_herglotzIcoMeasure
  · rw [Measure.dirac_apply' _ measurableSet_Ico.compl]
    have h0 : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos⟩
    simp [h0]
  · intro τ
    rw [integral_dirac]
    simp

/-- The `n`-th complex exponential Fourier mode `ω ↦ exp(i ω n)` as an element of `Lp ℂ 2 μ` for a
finite Borel measure `μ` on `ℝ`. -/
noncomputable def fourierModeLp (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ) : Lp ℂ 2 μ :=
  (MemLp.of_bound (by fun_prop : Continuous fun ω : ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ))).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      have h : Complex.I * (ω : ℂ) * (n : ℂ) = (((ω * n : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I])).toLp
    (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ)))

/-- Definitional formula for `fourierModeLp`. -/
theorem fourierModeLp_def (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ) :
    fourierModeLp μ n =
      (MemLp.of_bound (by fun_prop : Continuous fun ω : ℝ ↦
          Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ))).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          have h : Complex.I * (ω : ℂ) * (n : ℂ) = (((ω * n : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h, Complex.norm_exp_ofReal_mul_I])).toLp
        (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `fourierModeLp`. -/
theorem coeFn_fourierModeLp (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℤ) :
    (fourierModeLp μ n : ℝ → ℂ) =ᵐ[μ]
      fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ)) :=
  MemLp.coeFn_toLp _

/-- **Trigonometric polynomial density on `[0, 2π)`.** For every finite Borel measure `μ` on `ℝ`
satisfying `μ (Set.Ico 0 (2 * Real.pi))ᶜ = 0`, the `ℂ`-linear span of `{fourierModeLp μ n : n ∈ ℤ}`
is dense in `Lp ℂ 2 μ`. -/
theorem span_fourierModeLp_closure_eq_top {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ico 0 (2 * Real.pi))ᶜ = 0) :
    (Submodule.span ℂ (Set.range (fourierModeLp μ))).topologicalClosure = ⊤ := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let q : ℝ → AddCircle (2 * Real.pi) := QuotientAddGroup.mk
  have hq_meas : Measurable q := AddCircle.measurable_mk'
  let μT : Measure (AddCircle (2 * Real.pi)) := μ.map q
  let r : AddCircle (2 * Real.pi) → ℝ :=
    fun θ ↦ (AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ)
  have hr_meas : Measurable r :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable
  have hrq_ae : r ∘ q =ᵐ[μ] id := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hsupp
    intro hmem
    have hmem' : ω ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi) := by rwa [zero_add]
    exact hω (AddCircle.equivIco_coe_of_mem hmem')
  have hmp_q : MeasurePreserving q μ μT := ⟨hq_meas, rfl⟩
  have hmp_r : MeasurePreserving r μT μ := by
    refine ⟨hr_meas, ?_⟩
    dsimp only [μT]
    rw [Measure.map_map hr_meas hq_meas, Measure.map_congr hrq_ae, Measure.map_id]
  let U : Lp ℂ 2 μT →L[ℂ] Lp ℂ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℂ q hmp_q).toContinuousLinearMap
  let V : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μT :=
    (Lp.compMeasurePreservingₗᵢ ℂ r hmp_r).toContinuousLinearMap
  have hUV : ∀ f : Lp ℂ 2 μ, U (V f) = f := by
    intro f
    change Lp.compMeasurePreserving q hmp_q (Lp.compMeasurePreserving r hmp_r f) = f
    rw [← Lp.compMeasurePreserving_comp_apply (hf := hmp_r) (hf' := hmp_q)]
    ext1
    refine (Lp.coeFn_compMeasurePreserving f (hmp_r.comp hmp_q)).trans ?_
    exact hrq_ae.mono fun ω hω ↦ congrArg (⇑f) hω
  have hU_dense : DenseRange U := (Function.RightInverse.surjective hUV).denseRange
  have hT_dense :
      (Submodule.span ℂ
        (Set.range fun n : ℤ ↦ ContinuousMap.toLp (E :=
            ℂ) 2 μT ℂ (AddCircle.fourier n))).topologicalClosure =
        ⊤ := by
    have hd := (ContinuousMap.toLp_denseRange (E := ℂ) (μ := μT) ℂ
      (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
      (@AddCircle.span_fourier_closure_eq_top (2 * Real.pi) _)
    rwa [Submodule.map_span, ← Set.range_comp] at hd
  have hmap_top := hU_dense.topologicalClosure_map_submodule hT_dense
  rw [Submodule.map_span, ← Set.range_comp] at hmap_top
  simp only [ContinuousLinearMap.coe_coe] at hmap_top
  have hmode : (U ∘ fun n : ℤ ↦ ContinuousMap.toLp (E := ℂ) 2 μT ℂ (AddCircle.fourier n)) =
      fourierModeLp μ := by
    ext1 n
    ext1
    change ⇑(Lp.compMeasurePreserving q hmp_q
      (ContinuousMap.toLp (E := ℂ) 2 μT ℂ (AddCircle.fourier n))) =ᵐ[μ] ⇑(fourierModeLp μ n)
    have hc1 := Lp.coeFn_compMeasurePreserving
      (ContinuousMap.toLp (E := ℂ) 2 μT ℂ (AddCircle.fourier n)) hmp_q
    have hc2 : ((ContinuousMap.toLp (E := ℂ) 2 μT ℂ (AddCircle.fourier n)) ∘ q) =ᵐ[μ]
        ((AddCircle.fourier n : AddCircle (2 * Real.pi) → ℂ) ∘ q) :=
      hmp_q.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp μT (AddCircle.fourier n))
    have hc3 := coeFn_fourierModeLp μ n
    filter_upwards [hc1, hc2, hc3] with ω h1 h2 h3
    rw [h1, h2, h3]
    dsimp only [Function.comp_apply, q]
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    field_simp [hpi]
  rwa [hmode] at hmap_top

end HerglotzIco

/-! ### Part 3: Multivariate Cramér–Rozanov Spectral Representation and Cross-Orthogonality -/

section CramerRozanov

variable {q : ℕ} {Ω : Type*} [MeasurableSpace Ω] {η : Fin q → ℤ → Ω → ℂ} {P : Measure Ω}

/-- The diagonal Herglotz control measure `μ_u` on `[0, 2π)` of component `u : Fin q` of a
wide-sense stationary sequence `η`. -/
noncomputable def spectralControlMeasure (hη : IsMultiWideSenseStationarySeq η P)
    (u : Fin q) : Measure ℝ :=
  herglotzIcoMeasure fun τ ↦ ⟪(hη.memLp u 0).toLp (η u 0), (hη.memLp u τ).toLp (η u τ)⟫_ℂ

/-- Definitional formula for `spectralControlMeasure`. -/
theorem spectralControlMeasure_def (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) :
    spectralControlMeasure hη u =
      herglotzIcoMeasure fun τ ↦
        ⟪(hη.memLp u 0).toLp (η u 0), (hη.memLp u τ).toLp (η u τ)⟫_ℂ := by rfl

/-- `spectralControlMeasure hη u` equals `herglotzIcoMeasure` of
`τ ↦ stationaryCorrMatrix η P τ u u`. -/
theorem spectralControlMeasure_eq_herglotzIcoMeasure (hη : IsMultiWideSenseStationarySeq η P)
    (u : Fin q) :
    spectralControlMeasure hη u =
      herglotzIcoMeasure (fun τ ↦ stationaryCorrMatrix η P τ u u) := by
  rw [spectralControlMeasure_def]
  congr 1
  ext τ
  rw [L2.inner_def, stationaryCorrMatrix_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hη.memLp u 0), MemLp.coeFn_toLp (hη.memLp u τ)] with ω h0 hτ
  simp [h0, hτ]

instance isFiniteMeasure_spectralControlMeasure (hη : IsMultiWideSenseStationarySeq η P)
    (u : Fin q) : IsFiniteMeasure (spectralControlMeasure hη u) := by
  rw [spectralControlMeasure]
  infer_instance

/-- `spectralControlMeasure hη u` is concentrated on `[0, 2π)`. -/
@[simp, grind =]
theorem spectralControlMeasure_compl_Ico (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) :
    spectralControlMeasure hη u (Set.Ico 0 (2 * Real.pi))ᶜ = 0 :=
  herglotzIcoMeasure_compl_Ico _

/-- Isometric Gram identity between `(η u m).toLp` in `L²(P)` and `fourierModeLp` in
`L²(spectralControlMeasure hη u)`. -/
theorem inner_stationary_eq_inner_fourierModeLp
    (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) (m n : ℤ) :
    ⟪(hη.memLp u m).toLp (η u m), (hη.memLp u n).toLp (η u n)⟫_ℂ =
      ⟪fourierModeLp (spectralControlMeasure hη u) m,
        fourierModeLp (spectralControlMeasure hη u) n⟫_ℂ := by
  have hLHS : ⟪(hη.memLp u m).toLp (η u m), (hη.memLp u n).toLp (η u n)⟫_ℂ =
      stationaryCorrMatrix η P (n - m) u u := by
    rw [L2.inner_def, ← hη.integral_mul_conj_eq_stationaryCorrMatrix u u n m]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hη.memLp u m), MemLp.coeFn_toLp (hη.memLp u n)]
      with ω hωm hωn
    simp [hωm, hωn]
  have hpd : TauCeti.IsPositiveDefiniteSub (fun τ ↦ stationaryCorrMatrix η P τ u u) :=
    hη.isPosDefKernel_stationaryCorrMatrix.isPositiveDefiniteSub_diag u
  have hRHS : ⟪fourierModeLp (spectralControlMeasure hη u) m,
      fourierModeLp (spectralControlMeasure hη u) n⟫_ℂ =
        stationaryCorrMatrix η P (n - m) u u := by
    rw [L2.inner_def, ← integral_exp_herglotzIcoMeasure hpd (n - m)]
    conv_rhs => rw [← spectralControlMeasure_eq_herglotzIcoMeasure hη u]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierModeLp (spectralControlMeasure hη u) m,
      coeFn_fourierModeLp (spectralControlMeasure hη u) n] with x hxm hxn
    rw [hxm, hxn, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, conj_I, conj_ofReal, map_intCast, Int.cast_sub]
    ring
  exact hLHS.trans hRHS.symm

/-- **Cramér–Rozanov random spectral measure.** Componentwise `L²(P)`-valued orthogonally scattered
spectral measure `Φ_u` on `ℝ` with control measure `spectralControlMeasure hη u`, constructed via
Kolmogorov's isometric extension on the Fourier modes `fourierModeLp`. -/
noncomputable def cramerRozanovMeasure (hη : IsMultiWideSenseStationarySeq η P)
    (u : Fin q) : OrthogonallyScatteredMeasure ℝ (spectralControlMeasure hη u) P :=
  OrthogonallyScatteredMeasure.ofSpanDense
    (span_fourierModeLp_closure_eq_top (spectralControlMeasure_compl_Ico hη u))
    (inner_stationary_eq_inner_fourierModeLp hη u)

/-- Definitional formula for `cramerRozanovMeasure`. -/
theorem cramerRozanovMeasure_def (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) :
    cramerRozanovMeasure hη u =
      OrthogonallyScatteredMeasure.ofSpanDense
        (span_fourierModeLp_closure_eq_top (spectralControlMeasure_compl_Ico hη u))
        (inner_stationary_eq_inner_fourierModeLp hη u) := by rfl

/-- `Lp ℂ 2 P` harmonic representation: `Φ_u` integrates the `n`-th Fourier mode to
`(η u n).toLp`. -/
@[simp]
theorem cramerRozanovMeasure_stochIntegral_fourierModeLp_eq
    (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) (n : ℤ) :
    (cramerRozanovMeasure hη u).stochIntegral
      (fourierModeLp (spectralControlMeasure hη u) n) =
        (hη.memLp u n).toLp (η u n) := by
  rw [cramerRozanovMeasure_def, OrthogonallyScatteredMeasure.ofSpanDense_stochIntegral_apply]

/-- **Cramér–Rozanov harmonic spectral representation.** For every component `u : Fin q` and time
`n : ℤ`, the stochastic spectral integral of `ω ↦ exp(i ω n)` against `cramerRozanovMeasure hη u`
equals `η u n` `P`-almost everywhere. -/
theorem cramerRozanovMeasure_stochIntegral_fourierModeLp
    (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) (n : ℤ) :
    (((cramerRozanovMeasure hη u).stochIntegral
      (fourierModeLp (spectralControlMeasure hη u) n) : Lp ℂ 2 P) : Ω → ℂ) =ᵐ[P] η u n := by
  rw [cramerRozanovMeasure_stochIntegral_fourierModeLp_eq]
  exact MemLp.coeFn_toLp (hη.memLp u n)

/-- Autocovariance sequence in `L²(P)` of the scalar linear combination `η u + c • η ν` at lag
`τ : ℤ`. -/
noncomputable def stationaryLinearCombAutocorr (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (c : ℂ) (τ : ℤ) : ℂ :=
  ⟪(hη.memLp u 0).toLp (η u 0) + c • (hη.memLp ν 0).toLp (η ν 0),
    (hη.memLp u τ).toLp (η u τ) + c • (hη.memLp ν τ).toLp (η ν τ)⟫_ℂ

private theorem inner_toLp_stationary (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (n m : ℤ) :
    ⟪(hη.memLp ν n).toLp (η ν n), (hη.memLp u m).toLp (η u m)⟫_ℂ =
      stationaryCorrMatrix η P (m - n) u ν := by
  rw [L2.inner_def, ← hη.integral_mul_conj_eq_stationaryCorrMatrix u ν m n]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hη.memLp ν n), MemLp.coeFn_toLp (hη.memLp u m)] with ω hn hm
  simp [hn, hm]

private theorem stationaryLinearCombAutocorr_eq_formula (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (c : ℂ) (τ : ℤ) :
    stationaryLinearCombAutocorr hη u ν c τ =
      stationaryCorrMatrix η P τ u u + conj c * stationaryCorrMatrix η P τ u ν +
        c * stationaryCorrMatrix η P τ ν u + (c * conj c) * stationaryCorrMatrix η P τ ν ν := by
  dsimp only [stationaryLinearCombAutocorr]
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right,
    inner_toLp_stationary hη u u 0 τ, inner_toLp_stationary hη ν u 0 τ,
    inner_toLp_stationary hη u ν 0 τ, inner_toLp_stationary hη ν ν 0 τ, sub_zero]
  ring

private theorem inner_linearComb_toLp_eq (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (c : ℂ) (j l : ℤ) :
    ⟪(hη.memLp u l).toLp (η u l) + c • (hη.memLp ν l).toLp (η ν l),
      (hη.memLp u j).toLp (η u j) + c • (hη.memLp ν j).toLp (η ν j)⟫_ℂ =
        stationaryLinearCombAutocorr hη u ν c (j - l) := by
  rw [stationaryLinearCombAutocorr_eq_formula, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_toLp_stationary hη u u l j, inner_toLp_stationary hη ν u l j,
    inner_toLp_stationary hη u ν l j, inner_toLp_stationary hη ν ν l j]
  ring

private theorem isPositiveDefiniteSub_stationaryLinearCombAutocorr
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) (c : ℂ) :
    TauCeti.IsPositiveDefiniteSub (stationaryLinearCombAutocorr hη u ν c) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m a s
  let Z : Fin m → Lp ℂ 2 P :=
    fun k ↦ (hη.memLp u (s k)).toLp (η u (s k)) + c • (hη.memLp ν (s k)).toLp (η ν (s k))
  have hsum : (∑ k, ∑ l, a k * conj (a l) * stationaryLinearCombAutocorr hη u ν c (s k - s l)) =
      ⟪∑ l, a l • Z l, ∑ k, a k • Z k⟫_ℂ := by
    rw [sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Z]
    rw [inner_linearComb_toLp_eq hη u ν c (s k) (s l)]
    ring
  rw [hsum]
  exact Complex.nonneg_iff.mpr
    ⟨inner_self_nonneg (𝕜 := ℂ), by simpa using (inner_self_im (𝕜 := ℂ) _).symm⟩

/-- **Cross-spectral distribution matrix (`spectralDistMatrix`).** For `u, ν : Fin q`, combines the
four Herglotz `[0, 2π)` measures associated to `η u + η ν`, `η u - η ν`, `η u + i η ν`, and
`η u - i η ν` via `polarizedComplexMeasure`. -/
noncomputable def spectralDistMatrix (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) : VectorMeasure ℝ ℂ :=
  polarizedComplexMeasure
    (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν 1))
    (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν (-1)))
    (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν Complex.I))
    (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν (-Complex.I)))

/-- Definitional formula for `spectralDistMatrix`. -/
theorem spectralDistMatrix_def (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) :
    spectralDistMatrix hη u ν =
      polarizedComplexMeasure
        (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν 1))
        (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν (-1)))
        (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν Complex.I))
        (herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν (-Complex.I))) := by rfl

instance isFiniteMeasure_variation_spectralDistMatrix (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) : IsFiniteMeasure (spectralDistMatrix hη u ν).variation := by
  rw [spectralDistMatrix_def]
  infer_instance

private theorem polarization_stationaryCorrMatrix (hη : IsMultiWideSenseStationarySeq η P)
    (u ν : Fin q) (τ : ℤ) :
    4⁻¹ * (stationaryLinearCombAutocorr hη u ν 1 τ -
      stationaryLinearCombAutocorr hη u ν (-1) τ +
      Complex.I * stationaryLinearCombAutocorr hη u ν Complex.I τ -
      Complex.I * stationaryLinearCombAutocorr hη u ν (-Complex.I) τ) =
        stationaryCorrMatrix η P τ u ν := by
  simp only [stationaryLinearCombAutocorr_eq_formula, map_one, map_neg, conj_I, mul_neg, neg_mul,
    neg_neg]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2⁻¹ * (stationaryCorrMatrix η P τ ν u - stationaryCorrMatrix η P τ u ν)) * hI2

/-- **Correlation integral representation.** Every entry `stationaryCorrMatrix η P τ u ν` equals the
vector-measure integral of `ω ↦ exp(i ω τ)` against `spectralDistMatrix hη u ν`. -/
theorem stationaryCorrMatrix_eq_integral_spectralDistMatrix
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) (τ : ℤ) :
    stationaryCorrMatrix η P τ u ν =
      ∫ᵛ ω, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))
        ∂[ContinuousLinearMap.mul ℝ ℂ; spectralDistMatrix hη u ν] := by
  have hmeas : Measurable (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) := by
    fun_prop
  have hbdd : ∃ C : ℝ, ∀ ω : ℝ, ‖Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))‖ ≤ C :=
    ⟨1, fun ω ↦ by
      have h : Complex.I * (ω : ℂ) * (τ : ℂ) = (((ω * τ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]⟩
  rw [spectralDistMatrix_def, integral_polarizedComplexMeasure _ _ _ _ hmeas hbdd,
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν 1) τ,
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν (-1)) τ,
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν Complex.I) τ,
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν (-Complex.I)) τ,
    polarization_stationaryCorrMatrix hη u ν τ]

/-- `spectralDistMatrix hη u ν` vanishes on every measurable subset disjoint from `[0, 2π)`. -/
theorem spectralDistMatrix_apply_eq_zero_of_disjoint_Ico
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) {Δ : Set ℝ}
    (hΔ : MeasurableSet Δ) (hdisj : Disjoint Δ (Set.Ico 0 (2 * Real.pi))) :
    spectralDistMatrix hη u ν Δ = 0 := by
  have hsub : Δ ⊆ (Set.Ico 0 (2 * Real.pi))ᶜ := hdisj.subset_compl_right
  have hzero : ∀ φ : ℤ → ℂ, (herglotzIcoMeasure φ).real Δ = 0 := fun φ ↦ by
    rw [measureReal_def, measure_mono_null hsub (herglotzIcoMeasure_compl_Ico φ),
      ENNReal.toReal_zero]
  rw [spectralDistMatrix_def, polarizedComplexMeasure_apply_of_measurableSet _ _ _ _ hΔ]
  simp_rw [hzero]
  simp

/-- The total variation of `spectralDistMatrix hη u ν` assigns measure `0` to
`(Set.Ico 0 (2π))ᶜ`. -/
@[simp]
theorem variation_spectralDistMatrix_compl_Ico
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) :
    (spectralDistMatrix hη u ν).variation (Set.Ico 0 (2 * Real.pi))ᶜ = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine (variation_polarizedComplexMeasure_le _ _ _ _ _).trans ?_
  simp [herglotzIcoMeasure_compl_Ico]

/-! #### Domination of Polarization Measures and Cross-Orthogonality -/

private theorem measure_le_of_trigPoly_sq_le {σc σ : Measure Circle}
    [IsFiniteMeasure σc] [IsFiniteMeasure σ]
    (hpoly : let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      ∀ Q ∈ Submodule.span ℂ (Set.range (@AddCircle.fourier (2 * Real.pi))),
        (∫ z : Circle, ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2 ∂σc) ≤
          ∫ z : Circle, ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2 ∂σ) :
    σc ≤ σ := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcont_le : ∀ g : Circle → ℝ, Continuous g → (∀ z, 0 ≤ g z) →
      (∫ z, g z ∂σc) ≤ ∫ z, g z ∂σ := by
    intro g hg hg_nonneg
    let hsqrt : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun θ ↦ (Real.sqrt (g (AddCircle.homeomorphCircle' θ)) : ℂ),
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (hg.comp AddCircle.homeomorphCircle'.continuous))⟩
    have hmem : hsqrt ∈
        ((Submodule.span ℂ (Set.range (@AddCircle.fourier (2 * Real.pi)))).topologicalClosure :
          Set C(AddCircle (2 * Real.pi), ℂ)) := by
      change hsqrt ∈ (Submodule.span ℂ (Set.range (@AddCircle.fourier
          (2 * Real.pi)))).topologicalClosure
      rw [AddCircle.span_fourier_closure_eq_top]; trivial
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let M : ℝ := ‖hsqrt‖ + 1
    have hM_pos : 0 < M := by positivity
    let K : ℝ := 1 + σc.real Set.univ + σ.real Set.univ
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := min 1 (ε / (4 * M * K))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨Q, hQ_span, hQ_dist⟩ := hmem δ hδ_pos
    have hpt : ∀ z : Circle,
        |‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2 - g z| ≤ 3 * M * δ := fun z ↦ by
      let θ := AddCircle.homeomorphCircle'.symm z
      have hdiff_lt : ‖Q θ - hsqrt θ‖ < δ :=
        (ContinuousMap.norm_coe_le_norm (Q - hsqrt) θ).trans_lt (by rwa [dist_eq_norm'] at hQ_dist)
      have hnorm_Q : ‖Q θ‖ ≤ ‖hsqrt‖ + 1 := by
        have h1 : ‖Q θ‖ ≤ ‖hsqrt θ‖ + ‖Q θ - hsqrt θ‖ := norm_le_insert' _ _
        linarith [ContinuousMap.norm_coe_le_norm hsqrt θ, min_le_left 1 (ε / (4 * M * K))]
      have hsq_h : ‖hsqrt θ‖ ^ 2 = g z := by
        dsimp only [hsqrt, ContinuousMap.coe_mk, θ]
        rw [Homeomorph.apply_symm_apply, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hg_nonneg z)]
      rw [← hsq_h, show |‖Q θ‖ ^ 2 - ‖hsqrt θ‖ ^ 2| =
        |‖Q θ‖ - ‖hsqrt θ‖| * (‖Q θ‖ + ‖hsqrt θ‖) by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]]
      have habs : |‖Q θ‖ - ‖hsqrt θ‖| ≤ δ := (abs_norm_sub_norm_le _ _).trans hdiff_lt.le
      have hsum_le : ‖Q θ‖ + ‖hsqrt θ‖ ≤ 3 * M := by
        dsimp [M]; linarith [ContinuousMap.norm_coe_le_norm hsqrt θ, norm_nonneg (hsqrt θ)]
      exact (mul_le_mul habs hsum_le (by positivity) hδ_pos.le).trans_eq (by ring)
    have hcontQ : Continuous (fun z : Circle ↦ ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2) :=
      ((Q.continuous.comp AddCircle.homeomorphCircle'.symm.continuous).norm).pow 2
    have hi_g_c : Integrable g σc :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_g_σ : Integrable g σ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_Q_c : Integrable (fun z ↦ ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2) σc :=
      hcontQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_Q_σ : Integrable (fun z ↦ ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2) σ :=
      hcontQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have herr_c : (∫ z, g z ∂σc) ≤
        (∫ z, ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2 ∂σc) +
          3 * M * δ * σc.real Set.univ := by
      refine (integral_mono hi_g_c (hi_Q_c.add (integrable_const (3 * M * δ))) fun z ↦
        by dsimp only [Pi.add_apply]; linarith [(abs_le.mp (hpt z)).1]).trans_eq ?_
      rw [Pi.add_def, integral_add hi_Q_c (integrable_const _), integral_const, smul_eq_mul]; ring
    have herr_σ : (∫ z, ‖Q (AddCircle.homeomorphCircle'.symm z)‖ ^ 2 ∂σ) ≤
        (∫ z, g z ∂σ) + 3 * M * δ * σ.real Set.univ := by
      refine (integral_mono hi_Q_σ (hi_g_σ.add (integrable_const (3 * M * δ))) fun z ↦
        by dsimp only [Pi.add_apply]; linarith [(abs_le.mp (hpt z)).2]).trans_eq ?_
      rw [Pi.add_def, integral_add hi_g_σ (integrable_const _), integral_const, smul_eq_mul]; ring
    have hδ_le : δ ≤ ε / (4 * M * K) := min_le_right _ _
    have htot : 3 * M * δ * (σc.real Set.univ + σ.real Set.univ) < ε := by
      have h1 : σc.real Set.univ + σ.real Set.univ < K := by dsimp [K]; linarith
      have h2 : 3 * M * δ * K ≤ 3 * M * (ε / (4 * M * K)) * K := by gcongr
      have h3 : 3 * M * (ε / (4 * M * K)) * K = 3 / 4 * ε := by
        field_simp [hM_pos.ne', hK_pos.ne']
      have h4 : 3 * M * δ * (σc.real Set.univ + σ.real Set.univ) < 3 * M * δ * K := by gcongr
      linarith
    linarith [hpoly Q hQ_span]
  have hclosed : ∀ F : Set Circle, IsClosed F → σc F ≤ σ F := fun F hF ↦ by
    have hlim_c := tendsto_integral_thickenedIndicator_of_isClosed σc hF
      (fun n : ℕ ↦ (Nat.one_div_pos_of_nat : 0 < (1 : ℝ) / (n + 1)))
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_σ := tendsto_integral_thickenedIndicator_of_isClosed σ hF
      (fun n : ℕ ↦ (Nat.one_div_pos_of_nat : 0 < (1 : ℝ) / (n + 1)))
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hreal_le : σc.real F ≤ σ.real F :=
      le_of_tendsto_of_tendsto hlim_c hlim_σ <| Eventually.of_forall fun n ↦
        hcont_le _ (NNReal.continuous_coe.comp (BoundedContinuousFunction.continuous _))
          fun _ ↦ NNReal.coe_nonneg _
    rw [← ofReal_measureReal (measure_ne_top σc F), ← ofReal_measureReal (measure_ne_top σ F)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top σc A),
    hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top σ A)]
  exact iSup₂_mono fun K _ ↦ iSup_mono fun hK ↦ hclosed K hK

private theorem herglotzMeasure_stationaryLinearCombAutocorr_le
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    TauCeti.herglotzMeasure (stationaryLinearCombAutocorr hη u ν c) ≤
      (2 : ℝ≥0) •
        (TauCeti.herglotzMeasure (fun τ ↦ stationaryCorrMatrix η P τ u u) +
          TauCeti.herglotzMeasure (fun τ ↦ stationaryCorrMatrix η P τ ν ν)) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let σu := TauCeti.herglotzMeasure (fun τ ↦ stationaryCorrMatrix η P τ u u)
  let σν := TauCeti.herglotzMeasure (fun τ ↦ stationaryCorrMatrix η P τ ν ν)
  have hpd_c := isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν c
  have hpd_u := hη.isPosDefKernel_stationaryCorrMatrix.isPositiveDefiniteSub_diag u
  have hpd_ν := hη.isPosDefKernel_stationaryCorrMatrix.isPositiveDefiniteSub_diag ν
  refine measure_le_of_trigPoly_sq_le fun Q hQ ↦ ?_
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range] at hQ
  rcases hQ with ⟨w, rfl⟩
  let S := w.support
  have hval : ∀ z : Circle,
      (Finsupp.linearCombination ℂ (@AddCircle.fourier (2 * Real.pi)) w)
        (AddCircle.homeomorphCircle'.symm z) = ∑ n ∈ S, w n * (z : ℂ) ^ n := fun z ↦ by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S]
    refine Finset.sum_congr rfl fun n _ ↦ congrArg (w n * ·) ?_
    let x : ℝ := circleToIco z
    have hx : AddCircle.homeomorphCircle'.symm z = (x : AddCircle (2 * Real.pi)) := by
      apply AddCircle.homeomorphCircle'.injective
      rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle'_apply_mk, exp_circleToIco]
    rw [hx, AddCircle.fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (x : ℂ) * (n : ℂ) := by
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [harg, ← circle_exp_zpow_eq, exp_circleToIco]
  have hint_sq : ∀ {φ : ℤ → ℂ} (hφ : TauCeti.IsPositiveDefiniteSub φ),
      (∫ z : Circle, ‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2 ∂TauCeti.herglotzMeasure φ) =
        (∑ j ∈ S, ∑ l ∈ S, w j * conj (w l) * φ (j - l)).re := fun {φ} hφ ↦ by
    have hexp : ∀ z : Circle, (‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2 : ℝ) =
        (∑ j ∈ S, ∑ l ∈ S, w j * conj (w l) * (z : ℂ) ^ (j - l)).re := fun z ↦ by
      have h1 : (((‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2 : ℝ) : ℂ)) =
          (∑ n ∈ S, w n * (z : ℂ) ^ n) * conj (∑ n ∈ S, w n * (z : ℂ) ^ n) := by
        push_cast; exact (Complex.mul_conj' _).symm
      rw [← Complex.ofReal_re (‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2), h1]
      congr 1
      have hconj : ∀ m : ℤ, conj ((z : ℂ) ^ m) = (z : ℂ) ^ (-m) := fun m ↦ by
        have hcz : conj (z : ℂ) = (z : ℂ)⁻¹ := (Circle.coe_inv_eq_conj z).symm
        rw [map_zpow₀, hcz, inv_zpow, zpow_neg]
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hconj l, mul_mul_mul_comm, ← zpow_add₀ (Circle.coe_ne_zero z), sub_eq_add_neg]
    simp_rw [hexp]
    have hint_term : ∀ j l : ℤ, Integrable (fun z : Circle ↦
        w j * conj (w l) * (z : ℂ) ^ (j - l)) (TauCeti.herglotzMeasure φ) := fun j l ↦
      (continuous_const.mul (continuous_circle_zpow (j - l))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_int := Complex.reCLM.integral_comp_comm
      (integrable_finsetSum S fun j _ ↦ integrable_finsetSum S fun l _ ↦ hint_term j l)
    change (∫ z : Circle, Complex.reCLM (∑ j ∈ S, ∑ l ∈ S, w j * conj (w l) * (z : ℂ) ^ (j - l))
      ∂TauCeti.herglotzMeasure φ) = _
    rw [hre_int]; dsimp only [Complex.reCLM_apply]; congr 1
    rw [integral_finsetSum S fun j _ ↦ integrable_finsetSum S fun l _ ↦ hint_term j l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum S fun l _ ↦ hint_term j l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, TauCeti.integral_zpow_herglotzMeasure hφ (j - l)]
  have hLp_sq : ∀ (Z : ℤ → Lp ℂ 2 P) (φ : ℤ → ℂ) (hcov : ∀ j l, ⟪Z l, Z j⟫_ℂ = φ (j - l)),
      (∑ j ∈ S, ∑ l ∈ S, w j * conj (w l) * φ (j - l)).re = ‖∑ j ∈ S, w j • Z j‖ ^ 2 :=
    fun Z φ hcov ↦ by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1; rw [sum_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [inner_sum, inner_smul_left, inner_smul_right]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hcov l j]; ring
  simp_rw [hval]
  have hcontQ : Continuous (fun z : Circle ↦ ‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2) :=
    ((continuous_finsetSum S fun n _ ↦
      continuous_const.mul (continuous_circle_zpow n)).norm).pow 2
  have hint_σu : Integrable (fun z : Circle ↦ ‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2) σu :=
    hcontQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_σν : Integrable (fun z : Circle ↦ ‖∑ n ∈ S, w n * (z : ℂ) ^ n‖ ^ 2) σν :=
    hcontQ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Zu : ℤ → Lp ℂ 2 P := fun n ↦ (hη.memLp u n).toLp (η u n)
  let Zν : ℤ → Lp ℂ 2 P := fun n ↦ (hη.memLp ν n).toLp (η ν n)
  rw [integral_smul_nnreal_measure, integral_add_measure hint_σu hint_σν, NNReal.smul_def,
    smul_eq_mul, NNReal.coe_ofNat, hint_sq hpd_c, hint_sq hpd_u, hint_sq hpd_ν,
    hLp_sq (fun n ↦ Zu n + c • Zν n) (stationaryLinearCombAutocorr hη u ν c)
      (inner_linearComb_toLp_eq hη u ν c),
    hLp_sq Zu (fun τ ↦ stationaryCorrMatrix η P τ u u) (fun j l ↦ inner_toLp_stationary hη u u l j),
    hLp_sq Zν (fun τ ↦ stationaryCorrMatrix η P τ ν ν) (fun j l ↦ inner_toLp_stationary hη ν ν l j)]
  let Au : Lp ℂ 2 P := ∑ j ∈ S, w j • Zu j
  let Aν : Lp ℂ 2 P := ∑ j ∈ S, w j • Zν j
  rw [show (∑ j ∈ S, w j • (Zu j + c • Zν j)) = Au + c • Aν by
    simp only [Au, Aν, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    exact congrArg (Au + ·) (Finset.sum_congr rfl fun j _ ↦ smul_comm (w j) c (Zν j))]
  have htri : ‖Au + c • Aν‖ ≤ ‖Au‖ + ‖Aν‖ := (norm_add_le Au (c • Aν)).trans <| by
    rw [norm_smul]; gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hc
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (by nlinarith [sq_nonneg (‖Au‖ - ‖Aν‖)])

private theorem herglotzIcoMeasure_stationaryLinearCombAutocorr_le
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    herglotzIcoMeasure (stationaryLinearCombAutocorr hη u ν c) ≤
      (2 : ℝ≥0) • (spectralControlMeasure hη u + spectralControlMeasure hη ν) := by
  rw [herglotzIcoMeasure, spectralControlMeasure_eq_herglotzIcoMeasure,
    spectralControlMeasure_eq_herglotzIcoMeasure]
  have hle := Measure.map_mono (herglotzMeasure_stationaryLinearCombAutocorr_le hη u ν hc)
    measurable_circleToIco
  refine hle.trans_eq ?_
  ext A hA
  rw [Measure.map_apply measurable_circleToIco hA]
  simp [herglotzIcoMeasure, Measure.map_apply measurable_circleToIco hA]

/-- **Cross-orthogonality and cross-spectral expectation.** For any components `u, ν : Fin q` and
any measurable sets `Δ₁, Δ₂ ⊆ ℝ`,
`∫ ω, (Φ_u(Δ₁)) ω * conj ((Φ_ν(Δ₂)) ω) ∂P = spectralDistMatrix hη u ν (Δ₁ ∩ Δ₂)`. -/
theorem integral_mul_conj_cramerRozanovMeasure
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) {Δ₁ Δ₂ : Set ℝ}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) :
    (∫ ω, ((cramerRozanovMeasure hη u).toVectorMeasure Δ₁) ω *
      conj (((cramerRozanovMeasure hη ν).toVectorMeasure Δ₂) ω) ∂P) =
        spectralDistMatrix hη u ν (Δ₁ ∩ Δ₂) := by
  let μu := spectralControlMeasure hη u
  let μν := spectralControlMeasure hη ν
  let e : ℤ → ℝ → ℂ := fun n x ↦ Complex.exp (Complex.I * (x : ℂ) * (n : ℂ))
  have he_mem : ∀ n : ℤ, MemLp (e n) 2 (μu + μν) := fun n ↦
    MemLp.of_bound (by dsimp [e]; fun_prop) 1 <| Eventually.of_forall fun x ↦ by
      have h : Complex.I * (x : ℂ) * (n : ℂ) = (((x * n : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      dsimp [e]; rw [h, Complex.norm_exp_ofReal_mul_I]
  have hsupp_sum : (μu + μν) (Set.Ico 0 (2 * Real.pi))ᶜ = 0 := by
    simp [μu, μν, spectralControlMeasure_compl_Ico]
  have htoLp_eq : (fun n : ℤ ↦ (he_mem n).toLp (e n)) = fourierModeLp (μu + μν) := by
    ext1 n; ext1
    exact (MemLp.coeFn_toLp _).trans (coeFn_fourierModeLp _ n).symm
  have he_dense :
      (Submodule.span ℂ (Set.range fun n : ℤ ↦ (he_mem n).toLp (e n))).topologicalClosure = ⊤ := by
    rw [htoLp_eq]
    exact span_fourierModeLp_closure_eq_top hsupp_sum
  rw [spectralDistMatrix_def]
  refine OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_eq_polarized
    (cramerRozanovMeasure hη u) (cramerRozanovMeasure hη ν)
    (herglotzIcoMeasure_stationaryLinearCombAutocorr_le hη u ν (by simp))
    (herglotzIcoMeasure_stationaryLinearCombAutocorr_le hη u ν (by simp))
    (herglotzIcoMeasure_stationaryLinearCombAutocorr_le hη u ν (by simp))
    (herglotzIcoMeasure_stationaryLinearCombAutocorr_le hη u ν (by simp))
    he_mem he_dense ?_ hΔ₁ hΔ₂
  intro m n
  have hfu : ((he_mem m).mono_measure (Measure.le_add_right le_rfl)).toLp (e m) =
      fourierModeLp μu m := by
    ext1; exact (MemLp.coeFn_toLp _).trans (coeFn_fourierModeLp μu m).symm
  have hfν : ((he_mem n).mono_measure (Measure.le_add_left le_rfl)).toLp (e n) =
      fourierModeLp μν n := by
    ext1; exact (MemLp.coeFn_toLp _).trans (coeFn_fourierModeLp μν n).symm
  rw [hfu, hfν, cramerRozanovMeasure_stochIntegral_fourierModeLp_eq,
    cramerRozanovMeasure_stochIntegral_fourierModeLp_eq]
  have hLHS : (∫ ω, ((hη.memLp u m).toLp (η u m)) ω *
      conj (((hη.memLp ν n).toLp (η ν n)) ω) ∂P) = stationaryCorrMatrix η P (m - n) u ν := by
    rw [← hη.integral_mul_conj_eq_stationaryCorrMatrix u ν m n]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hη.memLp u m), MemLp.coeFn_toLp (hη.memLp ν n)]
      with ω hm hn
    simp [hm, hn]
  have hexp_prod : (fun x : ℝ ↦ e m x * conj (e n x)) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * ((m - n : ℤ) : ℂ)) := by
    ext x
    dsimp only [e]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, conj_I, conj_ofReal, map_intCast, Int.cast_sub]
    ring
  rw [hLHS, hexp_prod,
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν 1) (m - n),
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν (-1)) (m - n),
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν Complex.I) (m - n),
    integral_exp_herglotzIcoMeasure
      (isPositiveDefiniteSub_stationaryLinearCombAutocorr hη u ν (-Complex.I)) (m - n),
    polarization_stationaryCorrMatrix hη u ν (m - n)]

/-- Disjoint Borel frequency bands have orthogonal Cramér–Rozanov spectral increments across all
component pairs `(u, ν)`. -/
theorem integral_mul_conj_cramerRozanovMeasure_of_disjoint
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) {Δ₁ Δ₂ : Set ℝ}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) (hdisj : Disjoint Δ₁ Δ₂) :
    (∫ ω, ((cramerRozanovMeasure hη u).toVectorMeasure Δ₁) ω *
      conj (((cramerRozanovMeasure hη ν).toVectorMeasure Δ₂) ω) ∂P) = 0 := by
  rw [integral_mul_conj_cramerRozanovMeasure hη u ν hΔ₁ hΔ₂, hdisj.inter_eq, VectorMeasure.empty]

/-- Cross-spectral expectation on a single Borel frequency band `Δ`:
`∫ ω, (Φ_u(Δ)) ω * conj ((Φ_ν(Δ)) ω) ∂P = spectralDistMatrix hη u ν Δ`. -/
@[simp]
theorem integral_mul_conj_cramerRozanovMeasure_self
    (hη : IsMultiWideSenseStationarySeq η P) (u ν : Fin q) {Δ : Set ℝ}
    (hΔ : MeasurableSet Δ) :
    (∫ ω, ((cramerRozanovMeasure hη u).toVectorMeasure Δ) ω *
      conj (((cramerRozanovMeasure hη ν).toVectorMeasure Δ) ω) ∂P) =
        spectralDistMatrix hη u ν Δ := by
  rw [integral_mul_conj_cramerRozanovMeasure hη u ν hΔ hΔ, Set.inter_self]

/-- Diagonal entries of `spectralDistMatrix` agree with `spectralControlMeasure`:
`spectralDistMatrix hη u u Δ = ((spectralControlMeasure hη u).real Δ : ℂ)`. -/
@[simp]
theorem spectralDistMatrix_diag_apply
    (hη : IsMultiWideSenseStationarySeq η P) (u : Fin q) {Δ : Set ℝ}
    (hΔ : MeasurableSet Δ) :
    spectralDistMatrix hη u u Δ = ((spectralControlMeasure hη u).real Δ : ℂ) := by
  rw [← integral_mul_conj_cramerRozanovMeasure_self hη u u hΔ,
    OrthogonallyScatteredMeasure.integral_mul_conj_toVectorMeasure_self _ hΔ]

end CramerRozanov

end PaperLib.ProbabilityTheory
