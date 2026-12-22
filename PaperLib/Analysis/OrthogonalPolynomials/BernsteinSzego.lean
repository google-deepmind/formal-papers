module

public import PaperLib.Analysis.OrthogonalPolynomials.CircleMeasure
public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.MeanValue
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Orthonormal OPUC, Wall Polynomials, and Bernstein–Szegő Approximations

Normalized Haar measure on `Circle`, orthonormal OPUC, Simon's standard Verblunsky coefficients
`opucGamma`, Szegő transfer matrices, Wall polynomials and Khrushchev identities, and
Bernstein–Szegő approximations with moment matching and weak-* convergence.

## References

* Sergey A. Denisov, *Convergence of sparse square-summable NLFT*, arXiv:2606.06661 (2026)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Set
open scoped ComplexOrder ComplexConjugate ENNReal Matrix Topology

namespace MeasureTheory

/-! ### Section 1: Normalized Haar Measure on `Circle` and `UnitAddCircle` Bridge -/

/-- Normalized arc-length (Haar) probability measure on `Circle`, factored onto
`MeasureTheory.circleLebesgueMeasure`. -/
@[expose] def circleHaar : Measure Circle := circleLebesgueMeasure

/-- Definitional unfolding of `MeasureTheory.circleHaar`. -/
theorem circleHaar_def : circleHaar = TauCeti.circleDensityMeasure (fun _ ↦ 1) :=
  circleLebesgueMeasure_def

private lemma circleIntegrable_of_continuousOn_sphere {φ : ℂ → ℝ}
    (hφc : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) : CircleIntegrable φ 0 1 :=
  (hφc.comp_continuous (continuous_circleMap 0 1)
    fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ).intervalIntegrable 0 (2 * Real.pi)

private lemma isFiniteMeasure_circleDensityMeasure_of_continuousOn {φ : ℂ → ℝ}
    (hφc : ContinuousOn φ (Metric.sphere (0 : ℂ) 1)) :
    IsFiniteMeasure (TauCeti.circleDensityMeasure φ) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_of_continuousOn_sphere hφc)

/-- Integration against `circleHaar` equals `Real.circleAverage · 0 1`. -/
theorem integral_circleHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E) :
    ∫ z : Circle, g (z : ℂ) ∂circleHaar = Real.circleAverage g 0 1 :=
  integral_circleLebesgueMeasure_eq_circleAverage g

/-- `circleHaar` is a Borel probability measure on `Circle`. -/
instance isProbabilityMeasure_circleHaar : IsProbabilityMeasure circleHaar :=
  inferInstanceAs (IsProbabilityMeasure circleLebesgueMeasure)

/-- `circleHaar` has full support `Set.univ` on `Circle`. -/
theorem support_circleHaar_eq_univ : circleHaar.support = Set.univ :=
  support_circleLebesgueMeasure

/-- `circleHaar` has infinite topological support. -/
theorem infinite_support_circleHaar : circleHaar.support.Infinite :=
  infinite_support_circleLebesgueMeasure

/-- Any continuous nonnegative weight `φ` on `Metric.sphere 0 1` defines the `withDensity` measure
`circleHaar.withDensity (fun z ↦ ENNReal.ofReal (φ (z : ℂ)))`. -/
theorem circleDensityMeasure_eq_withDensity {φ : ℂ → ℝ}
    (hφc : ContinuousOn φ (Metric.sphere (0 : ℂ) 1))
    (hφ_nonneg : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z) :
    TauCeti.circleDensityMeasure φ =
      circleHaar.withDensity (fun z ↦ ENNReal.ofReal (φ (z : ℂ))) := by
  have hfin₁ := isFiniteMeasure_circleDensityMeasure_of_continuousOn hφc
  have hφ_cont : Continuous (fun z : Circle ↦ φ (z : ℂ)) :=
    hφc.comp_continuous continuous_subtypeVal fun z ↦ mem_sphere_zero_iff_norm.mpr z.norm_coe
  have hdens_meas : Measurable (fun z : Circle ↦ ENNReal.ofReal (φ (z : ℂ))) :=
    ENNReal.continuous_ofReal.measurable.comp hφ_cont.measurable
  have hfin₂ :
      IsFiniteMeasure (circleHaar.withDensity (fun z ↦ ENNReal.ofReal (φ (z : ℂ)))) :=
    isFiniteMeasure_withDensity_ofReal
      (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  refine Measure.ext_of_forall_integral_circle_zpow_eq fun n ↦ ?_
  have havg :
      ∫ z : Circle, (z : ℂ) ^ n ∂TauCeti.circleDensityMeasure φ =
        Real.circleAverage (fun ζ ↦ φ ζ • ζ ^ n) 0 1 := by
    simpa using TauCeti.integral_circleDensityMeasure
      (circleIntegrable_of_continuousOn_sphere hφc).1.aestronglyMeasurable
      hφ_nonneg (fun ζ : ℂ ↦ ζ ^ n)
  rw [havg, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : (fun z : Circle ↦ (ENNReal.ofReal (φ (z : ℂ))).toReal • (z : ℂ) ^ n) =
      fun z : Circle ↦ φ (z : ℂ) • (z : ℂ) ^ n := by
    ext z
    rw [ENNReal.toReal_ofReal (hφ_nonneg (z : ℂ) (mem_sphere_zero_iff_norm.mpr z.norm_coe))]
  rw [htoReal]
  exact (integral_circleLebesgueMeasure_eq_circleAverage (fun ζ : ℂ ↦ φ ζ • ζ ^ n)).symm

private lemma infinite_support_circleDensityMeasure_of_continuousOn {φ : ℂ → ℝ}
    (hφc : ContinuousOn φ (Metric.sphere (0 : ℂ) 1))
    (hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z) :
    (TauCeti.circleDensityMeasure φ).support.Infinite := by
  have hfin := isFiniteMeasure_circleDensityMeasure_of_continuousOn hφc
  have hφ_nn : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ φ z := fun z hz ↦ (hφ_pos z hz).le
  have huniv : (TauCeti.circleDensityMeasure φ).support = Set.univ := by
    ext z₀; simp only [Set.mem_univ, iff_true]
    rw [circleDensityMeasure_eq_withDensity hφc hφ_nn]
    change z₀ ∈
      (circleLebesgueMeasure.withDensity (fun z ↦ ENNReal.ofReal (φ (z : ℂ)))).support
    rw [Measure.support_eq_forall_isOpen]
    intro U hz₀U hUopen
    have hφ_cont : Continuous (fun z : Circle ↦ φ (z : ℂ)) :=
      hφc.comp_continuous continuous_subtypeVal fun z ↦ mem_sphere_zero_iff_norm.mpr z.norm_coe
    let V : Set Circle := {z : Circle | φ (z₀ : ℂ) / 2 < φ (z : ℂ)}
    have hz₀_pos : 0 < φ (z₀ : ℂ) := hφ_pos (z₀ : ℂ) (mem_sphere_zero_iff_norm.mpr z₀.norm_coe)
    have hUVopen : IsOpen (U ∩ V) := hUopen.inter (isOpen_lt continuous_const hφ_cont)
    have hUVpos : 0 < circleLebesgueMeasure (U ∩ V) :=
      (Measure.mem_support_iff_forall z₀).mp (by rw [support_circleLebesgueMeasure]; trivial)
        (U ∩ V) (hUVopen.mem_nhds ⟨hz₀U, by dsimp [V, Set.mem_ofPred_eq]; linarith⟩)
    have hmeas : Measurable (fun z : Circle ↦ ENNReal.ofReal (φ (z : ℂ))) :=
      ENNReal.continuous_ofReal.measurable.comp hφ_cont.measurable
    refine lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hz₀_pos)).ne' hUVpos.ne') ?_
    calc ENNReal.ofReal (φ (z₀ : ℂ) / 2) * circleLebesgueMeasure (U ∩ V)
        = ∫⁻ _ in U ∩ V, ENNReal.ofReal (φ (z₀ : ℂ) / 2) ∂circleLebesgueMeasure :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in U ∩ V, ENNReal.ofReal (φ (z : ℂ)) ∂circleLebesgueMeasure :=
            setLIntegral_mono_ae hmeas.aemeasurable
              (Filter.Eventually.of_forall fun z hz ↦ ENNReal.ofReal_le_ofReal (le_of_lt hz.2))
      _ = (circleLebesgueMeasure.withDensity (fun z ↦ ENNReal.ofReal (φ (z : ℂ)))) (U ∩ V) :=
            (withDensity_apply _ hUVopen.measurableSet).symm
      _ ≤ (circleLebesgueMeasure.withDensity (fun z ↦ ENNReal.ofReal (φ (z : ℂ)))) U :=
            measure_mono Set.inter_subset_left
  rw [huniv, ← support_circleLebesgueMeasure]; exact infinite_support_circleLebesgueMeasure

/-- `AddCircle.toCircle` pushes normalized Haar measure on `UnitAddCircle` forward to
`circleHaar`. -/
theorem measurePreserving_toCircle_circleHaar :
    MeasurePreserving (AddCircle.toCircle (T := 1)) AddCircle.haarAddCircle circleHaar := by
  have hmeas : Measurable (AddCircle.toCircle (T := 1)) := AddCircle.continuous_toCircle.measurable
  refine ⟨hmeas, ?_⟩
  have hfin := Measure.isFiniteMeasure_map AddCircle.haarAddCircle (AddCircle.toCircle (T := 1))
  refine Measure.ext_of_forall_integral_circle_zpow_eq fun n ↦ ?_
  rw [integral_map hmeas.aemeasurable
    ((continuous_subtypeVal.comp (continuous_zpow (G := Circle) n)).congr
      fun z ↦ Circle.coe_zpow z n).aestronglyMeasurable]
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
    (fun z : ℂ ↦ z ^ n) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at hhaar
  exact hhaar.trans (integral_circleLebesgueMeasure_eq_circleAverage (fun z : ℂ ↦ z ^ n)).symm

/-- Almost-everywhere statements on `Circle` with respect to `circleHaar` correspond to
almost-everywhere statements on `UnitAddCircle` with respect to `AddCircle.haarAddCircle`. -/
theorem ae_circleHaar_iff_ae_unitAddCircle {p : Circle → Prop} :
    (∀ᵐ z : Circle ∂circleHaar, p z) ↔
      ∀ᵐ θ : UnitAddCircle ∂AddCircle.haarAddCircle, p (AddCircle.toCircle θ) := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he_eq : (e : UnitAddCircle → Circle) = AddCircle.toCircle :=
    funext fun θ ↦ AddCircle.homeomorphCircle_apply one_ne_zero θ
  have hemb : MeasurableEmbedding (AddCircle.toCircle (T := 1)) := by
    rw [← he_eq]; exact e.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_toCircle_circleHaar.map_eq, hemb.ae_map_iff]

end MeasureTheory

namespace Polynomial

/-! ### Section 2: Orthonormal OPUC, Standard Verblunsky Parameters, and Szegő Transfer -/

/-- Simon's standard `n`-th Verblunsky coefficient `γ_n(μ) = -conj(Φ_{n+1}(μ; 0))`. -/
def opucGamma (μ : Measure Circle) (n : ℕ) : ℂ := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))

/-- Definitional unfolding of `Polynomial.opucGamma`. -/
theorem opucGamma_def (μ : Measure Circle) (n : ℕ) :
    opucGamma μ n = -starRingEnd ℂ (verblunskyAlpha μ (n + 1)) := by rfl

/-- Strict contraction of the standard Verblunsky coefficients: `‖opucGamma μ n‖ < 1`. -/
theorem norm_opucGamma_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) : ‖opucGamma μ n‖ < 1 := by
  rw [opucGamma_def, norm_neg, Complex.norm_conj]; exact norm_verblunskyAlpha_lt_one hsupp n

/-- Forward Szegő recurrence in terms of `opucGamma`:
`Φ_{n+1}(μ) = X * Φ_n(μ) - C (conj (opucGamma μ n)) * Φ_n^*(μ)`. -/
theorem opucPhi_succ_eq_gamma {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhi μ (n + 1) = X * opucPhi μ n - C (starRingEnd ℂ (opucGamma μ n)) * opucPhiStar μ n := by
  have h := opucPhi_succ_eq hsupp n
  rwa [opucGamma_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, map_neg, neg_mul,
    sub_neg_eq_add]

/-- Dual forward Szegő recurrence in terms of `opucGamma`:
`Φ_{n+1}^*(μ) = Φ_n^*(μ) - C (opucGamma μ n) * X * Φ_n(μ)`. -/
theorem opucPhiStar_succ_eq_gamma {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucPhiStar μ (n + 1) = opucPhiStar μ n - C (opucGamma μ n) * X * opucPhi μ n := by
  rw [opucGamma_def, map_neg, neg_mul, neg_mul, sub_neg_eq_add]; exact opucPhiStar_succ_eq hsupp n

/-- The `n`-th orthonormal polynomial on the unit circle `φ_n(μ) = (‖Φ_n(μ)‖_μ)⁻¹ Φ_n(μ)`. -/
def opucOrthonormal (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhi μ n

/-- The `n`-th reversed orthonormal polynomial `φ_n^*(μ) = (‖Φ_n(μ)‖_μ)⁻¹ Φ_n^*(μ)`. -/
def opucOrthonormalStar (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhiStar μ n

/-- Definitional unfolding of `Polynomial.opucOrthonormal`. -/
theorem opucOrthonormal_def (μ : Measure Circle) (n : ℕ) :
    opucOrthonormal μ n = C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhi μ n := by rfl

/-- Definitional unfolding of `Polynomial.opucOrthonormalStar`. -/
theorem opucOrthonormalStar_def (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalStar μ n = C (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * opucPhiStar μ n := by
  rfl

/-- `opucOrthonormalStar μ n` is the `n`-th reversal `circleStar n (opucOrthonormal μ n)`. -/
@[simp, grind =]
theorem opucOrthonormalStar_eq_circleStar (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalStar μ n = circleStar n (opucOrthonormal μ n) := by
  rw [opucOrthonormal_def, opucOrthonormalStar_def, circleStar_C_mul, Complex.conj_ofReal,
    opucPhiStar_def]

/-- Under infinite support, `opucOrthonormal μ n` has exact degree `n`. -/
theorem degree_opucOrthonormal {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) : (opucOrthonormal μ n).degree = (n : WithBot ℕ) := by
  have hc : (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (opucNormSq_pos hsupp n)).ne')
  rw [opucOrthonormal_def, degree_C_mul hc, degree_opucPhi]

/-- Under infinite support, the `n`-th coefficient of `opucOrthonormal μ n` is strictly positive
in `ComplexOrder`. -/
theorem coeff_opucOrthonormal_self {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) : 0 < (opucOrthonormal μ n).coeff n := by
  have hpos : 0 < Real.sqrt (opucNormSq μ n) := Real.sqrt_pos.mpr (opucNormSq_pos hsupp n)
  have hlead : (opucPhi μ n).coeff n = 1 := by
    have hlc := (opucPhi_monic μ n).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (degree_opucPhi μ n)] at hlc
  rw [opucOrthonormal_def, coeff_C_mul, hlead, mul_one]
  exact Complex.pos_iff.mpr ⟨inv_pos.mpr hpos, rfl⟩

/-- Orthonormality of `opucOrthonormal μ` in `L²(Circle, μ)`:
`⟨φ_m(μ), φ_n(μ)⟩_μ = δ_{m, n}`. -/
theorem circlePolyInner_opucOrthonormal_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m n : ℕ) :
    circlePolyInner μ (opucOrthonormal μ m) (opucOrthonormal μ n) = if m = n then 1 else 0 := by
  rw [opucOrthonormal_def, opucOrthonormal_def, circlePolyInner_C_mul_left,
    circlePolyInner_C_mul_right, Complex.conj_ofReal]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have horth : circlePolyInner μ (opucPhi μ m) (opucPhi μ n) = 0 := by
      rw [← circlePolyInner_conj_symm, opucPhi_orthog_of_degree_lt hsupp n
        ((degree_opucPhi μ m).trans_lt (WithBot.coe_lt_coe.mpr hlt)), map_zero]
    rw [ite_eq_right hlt.ne, horth, mul_zero, mul_zero]
  · rw [ite_eq_left rfl, ← coe_opucNormSq μ m]
    have hnn : 0 ≤ opucNormSq μ m := opucNormSq_nonneg μ m
    have hpos : opucNormSq μ m ≠ 0 := (opucNormSq_pos hsupp m).ne'
    norm_cast
    rw [mul_left_comm, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hnn, inv_mul_cancel₀ hpos]
  · have horth : circlePolyInner μ (opucPhi μ m) (opucPhi μ n) = 0 :=
      opucPhi_orthog_of_degree_lt hsupp m
        ((degree_opucPhi μ n).trans_lt (WithBot.coe_lt_coe.mpr hgt))
    rw [ite_eq_right hgt.ne', horth, mul_zero, mul_zero]

/-- `opucOrthonormal μ n` does not vanish on `{w : ℂ | 1 ≤ ‖w‖}`. -/
theorem opucOrthonormal_eval_ne_zero_of_one_le_norm {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    (opucOrthonormal μ n).eval w ≠ 0 := by
  have hc : (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (opucNormSq_pos hsupp n)).ne')
  rw [opucOrthonormal_def, eval_mul, eval_C]
  exact mul_ne_zero hc (opucPhi_eval_ne_zero_of_one_le_norm hsupp n hw)

/-- `opucOrthonormalStar μ n` does not vanish on the closed unit disk `{w : ℂ | ‖w‖ ≤ 1}`. -/
theorem opucOrthonormalStar_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (opucOrthonormalStar μ n).eval w ≠ 0 := by
  have hc : (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (opucNormSq_pos hsupp n)).ne')
  rw [opucOrthonormalStar_def, eval_mul, eval_C]
  exact mul_ne_zero hc (opucPhiStar_eval_ne_zero_of_norm_le_one hsupp n hw)

/-- Product formula for the squared `L²(Circle, μ)` norm:
`opucNormSq μ n = opucNormSq μ 0 * ∏ k ∈ Finset.range n, (1 - ‖opucGamma μ k‖ ^ 2)`. -/
theorem opucNormSq_eq_mul_prod {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucNormSq μ n = opucNormSq μ 0 * ∏ k ∈ Finset.range n, (1 - ‖opucGamma μ k‖ ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [opucNormSq_succ hsupp k, ih, Finset.prod_range_succ, opucGamma_def, norm_neg,
      Complex.norm_conj]; ring

/-- The `2 × 2` normalized Szegő transfer matrix at Verblunsky parameter `γ : ℂ` and spectral
point `w : ℂ`, constructed via `Matrix.of`. -/
def szegoStepMatrix (γ w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * w
    | 0, 1 => -((((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ γ)
    | 1, 0 => -((((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * γ * w)
    | 1, 1 => (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `Polynomial.szegoStepMatrix`. -/
theorem szegoStepMatrix_def (γ w : ℂ) :
    szegoStepMatrix γ w = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * w
      | 0, 1 => -((((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ γ)
      | 1, 0 => -((((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * γ * w)
      | 1, 1 => (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) := by rfl

/-- Determinant of the normalized Szegő transfer matrix: when `‖γ‖ < 1`,
`(szegoStepMatrix γ w).det = w`. -/
theorem det_szegoStepMatrix {γ : ℂ} (hγ : ‖γ‖ < 1) (w : ℂ) : (szegoStepMatrix γ w).det = w := by
  have hpos : 0 < 1 - ‖γ‖ ^ 2 := by
    have : ‖γ‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hγ (norm_nonneg _) (by norm_num); linarith
  rw [szegoStepMatrix_def, Matrix.det_fin_two]; simp only [Matrix.of_apply]
  have hs_sq : (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) ^ 2 = ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
    norm_cast; rw [inv_pow, Real.sq_sqrt hpos.le]
  have hconj : γ * starRingEnd ℂ γ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * w * (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) -
        -((((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * starRingEnd ℂ γ) *
          -((((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) * γ * w)
      = (((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ : ℝ) : ℂ) ^ 2 * (1 - γ * starRingEnd ℂ γ) * w := by ring
    _ = ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * w := by rw [hs_sq, hconj]; simp
    _ = w := by rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'), one_mul]

/-- Szegő matrix transfer identity for the orthonormal polynomials:
`szegoStepMatrix (opucGamma μ n) w *ᵥ ![φ_n(w), φ_n^*(w)] = ![φ_{n+1}(w), φ_{n+1}^*(w)]`. -/
theorem szegoStepMatrix_mulVec_opucOrthonormal {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (w : ℂ) :
    szegoStepMatrix (opucGamma μ n) w *ᵥ
        ![(opucOrthonormal μ n).eval w, (opucOrthonormalStar μ n).eval w] =
      ![(opucOrthonormal μ (n + 1)).eval w, (opucOrthonormalStar μ (n + 1)).eval w] := by
  have hrho : 0 < 1 - ‖opucGamma μ n‖ ^ 2 := sub_pos.mpr (by
    simpa only [one_pow] using pow_lt_pow_left₀ (norm_opucGamma_lt_one hsupp n)
      (norm_nonneg _) (by decide : 2 ≠ 0))
  have hsucc : opucNormSq μ (n + 1) = (1 - ‖opucGamma μ n‖ ^ 2) * opucNormSq μ n := by
    rw [opucNormSq_succ hsupp n, opucGamma_def, norm_neg, Complex.norm_conj]
  have hsqrt : (((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) := by
    norm_cast; rw [hsucc, Real.sqrt_mul hrho.le, mul_inv]
  ext i; fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, szegoStepMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, opucOrthonormal_def,
      opucOrthonormalStar_def, eval_mul, eval_C]
    have hphi := congrArg (fun p : ℂ[X] ↦ p.eval w) (opucPhi_succ_eq_gamma hsupp n)
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hphi
    calc (((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) * w *
          ((((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * (opucPhi μ n).eval w) +
          -((((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) *
              starRingEnd ℂ (opucGamma μ n)) *
            ((((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * (opucPhiStar μ n).eval w)
        = ((((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ)) *
            (w * (opucPhi μ n).eval w -
              starRingEnd ℂ (opucGamma μ n) * (opucPhiStar μ n).eval w) := by ring
      _ = (((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) * (opucPhi μ (n + 1)).eval w := by
            rw [hsqrt, hphi]
      _ = ![(((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) * (opucPhi μ (n + 1)).eval w,
            (((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) *
              (opucPhiStar μ (n + 1)).eval w] ⟨0, by decide⟩ := rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, szegoStepMatrix_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, opucOrthonormal_def,
      opucOrthonormalStar_def, eval_mul, eval_C]
    have hstar := congrArg (fun p : ℂ[X] ↦ p.eval w) (opucPhiStar_succ_eq_gamma hsupp n)
    simp only [eval_sub, eval_mul, eval_X, eval_C] at hstar
    calc -((((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) * opucGamma μ n * w) *
          ((((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * (opucPhi μ n).eval w) +
          (((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ) * (opucPhiStar μ n).eval w)
        = ((((Real.sqrt (1 - ‖opucGamma μ n‖ ^ 2))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (opucNormSq μ n))⁻¹ : ℝ) : ℂ)) *
            ((opucPhiStar μ n).eval w - opucGamma μ n * w * (opucPhi μ n).eval w) := by ring
      _ = (((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) * (opucPhiStar μ (n + 1)).eval w := by
            rw [hsqrt, hstar]
      _ = ![(((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) * (opucPhi μ (n + 1)).eval w,
            (((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℝ) : ℂ) *
              (opucPhiStar μ (n + 1)).eval w] ⟨1, by decide⟩ := rfl

/-! ### Section 3: Wall Polynomials and Khrushchev Identities -/

mutual
/-- First Wall polynomial sequence `A_n(γ)` associated to `γ : ℕ → ℂ`:
`A_0 = C (γ 0)`, `A_{n+1} = A_n + C (γ (n + 1)) * X * circleStar n (B_n)`. -/
def opucWallA (γ : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => C (γ 0)
  | n + 1 => opucWallA γ n + C (γ (n + 1)) * X * circleStar n (opucWallB γ n)

/-- Second Wall polynomial sequence `B_n(γ)` associated to `γ : ℕ → ℂ`:
`B_0 = 1`, `B_{n+1} = B_n + C (γ (n + 1)) * X * circleStar n (A_n)`. -/
def opucWallB (γ : ℕ → ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => opucWallB γ n + C (γ (n + 1)) * X * circleStar n (opucWallA γ n)
end

@[simp, grind =] theorem opucWallA_zero (γ : ℕ → ℂ) : opucWallA γ 0 = C (γ 0) := by rfl

@[simp, grind =] theorem opucWallB_zero (γ : ℕ → ℂ) : opucWallB γ 0 = 1 := by rfl

/-- Step recurrence for the first Wall polynomial `opucWallA`. -/
theorem opucWallA_succ (γ : ℕ → ℂ) (n : ℕ) :
    opucWallA γ (n + 1) =
      opucWallA γ n + C (γ (n + 1)) * X * circleStar n (opucWallB γ n) := by rfl

/-- Step recurrence for the second Wall polynomial `opucWallB`. -/
theorem opucWallB_succ (γ : ℕ → ℂ) (n : ℕ) :
    opucWallB γ (n + 1) =
      opucWallB γ n + C (γ (n + 1)) * X * circleStar n (opucWallA γ n) := by rfl

/-- Definitional unfolding of `Polynomial.opucWallA`. -/
theorem opucWallA_def (γ : ℕ → ℂ) (n : ℕ) : opucWallA γ n = match n with
    | 0 => C (γ 0)
    | k + 1 => opucWallA γ k + C (γ (k + 1)) * X * circleStar k (opucWallB γ k) := by
  cases n <;> rfl

/-- Definitional unfolding of `Polynomial.opucWallB`. -/
theorem opucWallB_def (γ : ℕ → ℂ) (n : ℕ) : opucWallB γ n = match n with
    | 0 => 1
    | k + 1 => opucWallB γ k + C (γ (k + 1)) * X * circleStar k (opucWallA γ k) := by
  cases n <;> rfl

private lemma degree_opucWall_le (γ : ℕ → ℂ) (n : ℕ) :
    (opucWallA γ n).degree ≤ (n : WithBot ℕ) ∧ (opucWallB γ n).degree ≤ (n : WithBot ℕ) := by
  induction n with
  | zero => exact ⟨degree_C_le, degree_one_le⟩
  | succ k ih =>
    have hstep (p q : ℂ[X]) (hp : p.degree ≤ (k : WithBot ℕ)) (c : ℂ) :
        (p + C c * X * circleStar k q).degree ≤ ((k + 1 : ℕ) : WithBot ℕ) := by
      refine (degree_add_le _ _).trans
        (max_le (hp.trans (WithBot.coe_le_coe.mpr (Nat.le_succ k))) ?_)
      calc (C c * X * circleStar k q).degree
          ≤ (C c * X).degree + (circleStar k q).degree := degree_mul_le _ _
        _ ≤ ((C c).degree + X.degree) + (k : WithBot ℕ) :=
            add_le_add (degree_mul_le _ _) (degree_circleStar_le k q)
        _ ≤ (0 + 1) + (k : WithBot ℕ) := add_le_add (add_le_add degree_C_le degree_X_le) le_rfl
        _ = ((k + 1 : ℕ) : WithBot ℕ) := by simp [Nat.cast_add, add_comm]
    exact ⟨by rw [opucWallA_succ]; exact hstep _ _ ih.1 _,
      by rw [opucWallB_succ]; exact hstep _ _ ih.2 _⟩

/-- The degree of `opucWallA γ n` is at most `n`. -/
theorem degree_opucWallA_le (γ : ℕ → ℂ) (n : ℕ) :
    (opucWallA γ n).degree ≤ (n : WithBot ℕ) := (degree_opucWall_le γ n).1

/-- The degree of `opucWallB γ n` is at most `n`. -/
theorem degree_opucWallB_le (γ : ℕ → ℂ) (n : ℕ) :
    (opucWallB γ n).degree ≤ (n : WithBot ℕ) := (degree_opucWall_le γ n).2

/-- Wall determinant identity on the unit circle:
`‖B_n(z)‖^2 - ‖A_n(z)‖^2 = ∏_{k=0}^n (1 - ‖γ k‖^2)` for all `z : Circle`. -/
theorem opucWall_norm_sq_sub (γ : ℕ → ℂ) (n : ℕ) (z : Circle) :
    ‖(opucWallB γ n).eval (z : ℂ)‖ ^ 2 - ‖(opucWallA γ n).eval (z : ℂ)‖ ^ 2 =
      ∏ k ∈ Finset.range (n + 1), (1 - ‖γ k‖ ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [opucWallA_succ, opucWallB_succ, Finset.prod_range_succ]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [eval_circleStar_circle k (degree_opucWallA_le γ k) z,
      eval_circleStar_circle k (degree_opucWallB_le γ k) z]
    set a := (opucWallA γ k).eval (z : ℂ); set b := (opucWallB γ k).eval (z : ℂ)
    set u := γ (k + 1) * (z : ℂ) * (z : ℂ) ^ k
    have hu : ‖u‖ = ‖γ (k + 1)‖ := by simp [u, norm_pow, Circle.norm_coe]
    have hns (x y : ℂ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * starRingEnd ℂ y).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have hcross : (b * starRingEnd ℂ (u * starRingEnd ℂ a)).re =
        (a * starRingEnd ℂ (u * starRingEnd ℂ b)).re := by
      congr 1; simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hB : ‖b + γ (k + 1) * (z : ℂ) * ((z : ℂ) ^ k * starRingEnd ℂ a)‖ ^ 2 =
        ‖b‖ ^ 2 + ‖γ (k + 1)‖ ^ 2 * ‖a‖ ^ 2 + 2 * (b * starRingEnd ℂ (u * starRingEnd ℂ a)).re := by
      rw [show b + γ (k + 1) * (z : ℂ) * ((z : ℂ) ^ k * starRingEnd ℂ a) =
        b + u * starRingEnd ℂ a by dsimp [u]; ring]
      rw [hns b _, norm_mul, Complex.norm_conj, hu, mul_pow]
    have hA : ‖a + γ (k + 1) * (z : ℂ) * ((z : ℂ) ^ k * starRingEnd ℂ b)‖ ^ 2 =
        ‖a‖ ^ 2 + ‖γ (k + 1)‖ ^ 2 * ‖b‖ ^ 2 + 2 * (a * starRingEnd ℂ (u * starRingEnd ℂ b)).re := by
      rw [show a + γ (k + 1) * (z : ℂ) * ((z : ℂ) ^ k * starRingEnd ℂ b) =
        a + u * starRingEnd ℂ b by dsimp [u]; ring]
      rw [hns a _, norm_mul, Complex.norm_conj, hu, mul_pow]
    rw [hB, hA, hcross, ← ih]; ring

/-- Representation of the reversed orthogonal polynomial `opucPhiStar μ (n + 1)` in terms of the
Wall polynomials: `B_n - X * A_n = Φ_{n+1}^*`. -/
theorem opucWallB_sub_X_mul_opucWallA {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucWallB (opucGamma μ) n - X * opucWallA (opucGamma μ) n = opucPhiStar μ (n + 1) := by
  induction n with
  | zero =>
    rw [opucWallB_zero, opucWallA_zero, opucPhiStar_succ_eq_gamma hsupp 0,
      opucPhiStar_zero, opucPhi_zero, mul_one, mul_comm (C (opucGamma μ 0)) X]
  | succ k ih =>
    have hphi : X * circleStar k (opucWallB (opucGamma μ) k) -
        circleStar k (opucWallA (opucGamma μ) k) = opucPhi μ (k + 1) := by
      have hrev := congrArg (circleStar (k + 1)) ih
      rwa [circleStar_sub, circleStar_succ_of_degree_le (degree_opucWallB_le _ k),
        circleStar_succ_X_mul, opucPhiStar_def,
        circleStar_circleStar (degree_opucPhi μ (k + 1)).le] at hrev
    rw [opucWallB_succ, opucWallA_succ, opucPhiStar_succ_eq_gamma hsupp (k + 1), ← ih, ← hphi]
    ring

private lemma prod_one_sub_norm_gamma_sq_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    0 < ∏ k ∈ Finset.range (n + 1), (1 - ‖opucGamma μ k‖ ^ 2) :=
  Finset.prod_pos fun k _ ↦ sub_pos.mpr (by
    simpa only [one_pow] using
      pow_lt_pow_left₀ (norm_opucGamma_lt_one hsupp k) (norm_nonneg _) (by decide : 2 ≠ 0))

/-- Under infinite support, `opucWallB (opucGamma μ) n` never vanishes on `Circle`. -/
theorem opucWallB_eval_ne_zero_circle {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z : Circle) :
    (opucWallB (opucGamma μ) n).eval (z : ℂ) ≠ 0 := by
  have hprod_pos := prod_one_sub_norm_gamma_sq_pos hsupp n
  have hdiff := opucWall_norm_sq_sub (opucGamma μ) n z
  have hBpos : 0 < ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖(opucWallA (opucGamma μ) n).eval (z : ℂ)‖]
  intro h0; rw [h0, norm_zero, sq, mul_zero] at hBpos; exact lt_irrefl 0 hBpos

/-- On `Circle`, the Wall ratio `r_{n+1}(z) = A_n(z) / B_n(z)` satisfies `‖r_{n+1}(z)‖ < 1`. -/
theorem norm_opucWallA_div_opucWallB_lt_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z : Circle) :
    ‖(opucWallA (opucGamma μ) n).eval (z : ℂ) / (opucWallB (opucGamma μ) n).eval (z : ℂ)‖ < 1 := by
  have hprod_pos := prod_one_sub_norm_gamma_sq_pos hsupp n
  have hdiff := opucWall_norm_sq_sub (opucGamma μ) n z
  have hB_pos : 0 < ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ :=
    norm_pos_iff.mpr (opucWallB_eval_ne_zero_circle hsupp n z)
  rw [norm_div, div_lt_one hB_pos]; exact lt_of_pow_lt_pow_left₀ 2 hB_pos.le (by linarith)

private lemma norm_opucOrthonormal_eval_eq_star_circle (μ : Measure Circle) (n : ℕ) (z : Circle) :
    ‖(opucOrthonormal μ n).eval (z : ℂ)‖ = ‖(opucOrthonormalStar μ n).eval (z : ℂ)‖ := by
  have hdeg : (opucOrthonormal μ n).degree ≤ (n : WithBot ℕ) :=
    (degree_mul_le _ _).trans (by simpa using add_le_add degree_C_le (degree_opucPhi μ n).le)
  rw [opucOrthonormalStar_eq_circleStar, eval_circleStar_circle n hdeg z,
    norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, Complex.norm_conj]

/-- Scaled Khrushchev identity for general finite measures on `Circle`:
`(‖φ_{n+1}(z)‖ ^ 2)⁻¹ = opucNormSq μ 0 * (1 - ‖r_{n+1}(z)‖ ^ 2) / ‖1 - z * r_{n+1}(z)‖ ^ 2`. -/
theorem inv_norm_sq_opucOrthonormal_eq_of_isFiniteMeasure {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (n : ℕ) (z : Circle) :
    let r : ℂ := (opucWallA (opucGamma μ) n).eval (z : ℂ) /
      (opucWallB (opucGamma μ) n).eval (z : ℂ)
    (‖(opucOrthonormal μ (n + 1)).eval (z : ℂ)‖ ^ 2)⁻¹ =
      opucNormSq μ 0 * (1 - ‖r‖ ^ 2) / ‖1 - (z : ℂ) * r‖ ^ 2 := by
  intro r
  have hB_ne := opucWallB_eval_ne_zero_circle hsupp n z
  have hB_sq_pos : 0 < ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hB_ne) 2
  have hnorm_pos : 0 < opucNormSq μ (n + 1) := opucNormSq_pos hsupp (n + 1)
  have hφ_norm : ‖(opucOrthonormal μ (n + 1)).eval (z : ℂ)‖ ^ 2 =
      ‖(opucPhiStar μ (n + 1)).eval (z : ℂ)‖ ^ 2 / opucNormSq μ (n + 1) := by
    rw [norm_opucOrthonormal_eval_eq_star_circle, opucOrthonormalStar_def, eval_mul, eval_C,
      norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hnorm_pos.le, inv_mul_eq_div]
  have hPhiStar_eq : (opucPhiStar μ (n + 1)).eval (z : ℂ) =
      (opucWallB (opucGamma μ) n).eval (z : ℂ) * (1 - (z : ℂ) * r) := by
    have h := congrArg (fun p : ℂ[X] ↦ p.eval (z : ℂ)) (opucWallB_sub_X_mul_opucWallA hsupp n)
    simp only [eval_sub, eval_mul, eval_X] at h; rw [← h]; dsimp [r]; field_simp [hB_ne]
  have hr_sq : 1 - ‖r‖ ^ 2 = (∏ k ∈ Finset.range (n + 1), (1 - ‖opucGamma μ k‖ ^ 2)) /
      ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ ^ 2 := by
    dsimp [r]; rw [norm_div, div_pow, one_sub_div hB_sq_pos.ne', opucWall_norm_sq_sub]
  have h1r_ne : ‖1 - (z : ℂ) * r‖ ^ 2 ≠ 0 := by
    have hsub : 0 < 1 - ‖r‖ := sub_pos.mpr (norm_opucWallA_div_opucWallB_lt_one hsupp n z)
    have hle : 1 - ‖r‖ ≤ ‖1 - (z : ℂ) * r‖ := by
      simpa [norm_mul, Circle.norm_coe] using norm_sub_norm_le (1 : ℂ) ((z : ℂ) * r)
    exact (pow_pos (lt_of_lt_of_le hsub hle) 2).ne'
  rw [hφ_norm, inv_div, hPhiStar_eq, norm_mul, mul_pow, hr_sq, opucNormSq_eq_mul_prod hsupp (n + 1)]
  field_simp [hB_sq_pos.ne', h1r_ne]

/-- **Khrushchev's Wall ratio identity** for Borel probability measures on `Circle`:
`(‖φ_{n+1}(z)‖ ^ 2)⁻¹ = (1 - ‖r_{n+1}(z)‖ ^ 2) / ‖1 - z * r_{n+1}(z)‖ ^ 2`. -/
theorem inv_norm_sq_opucOrthonormal_eq {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z : Circle) :
    let r : ℂ := (opucWallA (opucGamma μ) n).eval (z : ℂ) /
      (opucWallB (opucGamma μ) n).eval (z : ℂ)
    (‖(opucOrthonormal μ (n + 1)).eval (z : ℂ)‖ ^ 2)⁻¹ =
      (1 - ‖r‖ ^ 2) / ‖1 - (z : ℂ) * r‖ ^ 2 := by
  have h0 : opucNormSq μ 0 = 1 := by rw [opucNormSq_zero, probReal_univ]
  simpa [h0] using inv_norm_sq_opucOrthonormal_eq_of_isFiniteMeasure hsupp n z

/-- **Khrushchev's `(6.3)` / `(4.14)` bound** for Borel probability measures on `Circle`:
`(‖φ_{n+1}(z)‖ ^ 2)⁻¹ ≤ 4 * ‖B_n(z)‖ ^ 2 / opucNormSq μ (n + 1)`. -/
theorem inv_norm_sq_opucOrthonormal_le {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z : Circle) :
    (‖(opucOrthonormal μ (n + 1)).eval (z : ℂ)‖ ^ 2)⁻¹ ≤
      4 * ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ ^ 2 / opucNormSq μ (n + 1) := by
  let r : ℂ := (opucWallA (opucGamma μ) n).eval (z : ℂ) /
    (opucWallB (opucGamma μ) n).eval (z : ℂ)
  have hr_lt : ‖r‖ < 1 := norm_opucWallA_div_opucWallB_lt_one hsupp n z
  have hr_nn : 0 ≤ ‖r‖ := norm_nonneg r
  have h1r_pos : 0 < 1 - ‖r‖ := sub_pos.mpr hr_lt
  have h1r2_pos : 0 < 1 - ‖r‖ ^ 2 := by nlinarith
  have htri : 1 - ‖r‖ ≤ ‖1 - (z : ℂ) * r‖ := by
    simpa [norm_mul, Circle.norm_coe] using norm_sub_norm_le (1 : ℂ) ((z : ℂ) * r)
  have hden : (1 - ‖r‖) ^ 2 ≤ ‖1 - (z : ℂ) * r‖ ^ 2 := pow_le_pow_left₀ h1r_pos.le htri 2
  have h1r_sq : 1 - ‖r‖ ^ 2 = (1 - ‖r‖) * (1 + ‖r‖) := by ring
  have hB_pos : 0 < ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ :=
    norm_pos_iff.mpr (opucWallB_eval_ne_zero_circle hsupp n z)
  have hns_eq : opucNormSq μ (n + 1) =
      ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ ^ 2 * (1 - ‖r‖ ^ 2) := by
    have h0 : opucNormSq μ 0 = 1 := by rw [opucNormSq_zero, probReal_univ]
    rw [opucNormSq_eq_mul_prod hsupp (n + 1), h0, one_mul, ← opucWall_norm_sq_sub (opucGamma μ) n z]
    dsimp [r]; rw [norm_div, div_pow]; field_simp [hB_pos.ne']
  rw [inv_norm_sq_opucOrthonormal_eq hsupp n z]
  calc (1 - ‖r‖ ^ 2) / ‖1 - (z : ℂ) * r‖ ^ 2
      ≤ (1 - ‖r‖ ^ 2) / (1 - ‖r‖) ^ 2 :=
        div_le_div_of_nonneg_left h1r2_pos.le (pow_pos h1r_pos 2) hden
    _ = (1 + ‖r‖) ^ 2 / (1 - ‖r‖ ^ 2) := by
        field_simp [h1r_pos.ne', (by linarith : 1 + ‖r‖ ≠ 0), h1r2_pos.ne']; rw [h1r_sq]; ring
    _ ≤ 4 / (1 - ‖r‖ ^ 2) := div_le_div_of_nonneg_right (by nlinarith) h1r2_pos.le
    _ = 4 * ‖(opucWallB (opucGamma μ) n).eval (z : ℂ)‖ ^ 2 / opucNormSq μ (n + 1) := by
        rw [hns_eq]; field_simp [hB_pos.ne', h1r2_pos.ne']

end Polynomial

namespace MeasureTheory

/-! ### Section 4: Bernstein–Szegő Approximations, Moment Matching, and Weak-* Convergence -/

/-- The Bernstein–Szegő weight `(‖φ_n(μ; z)‖^2)⁻¹` on `ℂ`. -/
@[expose] def bernsteinSzegoDensity (μ : Measure Circle) (n : ℕ) (z : ℂ) : ℝ :=
  (‖(opucOrthonormal μ n).eval z‖ ^ 2)⁻¹

/-- Definitional unfolding of `MeasureTheory.bernsteinSzegoDensity`. -/
theorem bernsteinSzegoDensity_def (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    bernsteinSzegoDensity μ n z = (‖(opucOrthonormal μ n).eval z‖ ^ 2)⁻¹ := by rfl

/-- The `n`-th Bernstein–Szegő approximating measure on `Circle` associated to `μ`. -/
def bernsteinSzegoMeasure (μ : Measure Circle) (n : ℕ) : Measure Circle :=
  TauCeti.circleDensityMeasure (bernsteinSzegoDensity μ n)

/-- Definitional unfolding of `MeasureTheory.bernsteinSzegoMeasure`. -/
theorem bernsteinSzegoMeasure_def (μ : Measure Circle) (n : ℕ) :
    bernsteinSzegoMeasure μ n = TauCeti.circleDensityMeasure (bernsteinSzegoDensity μ n) := by rfl

private lemma continuousOn_bernsteinSzegoDensity {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ContinuousOn (bernsteinSzegoDensity μ n) (Metric.sphere (0 : ℂ) 1) := by
  refine ((opucOrthonormal μ n).continuous.norm.pow 2).continuousOn.inv₀ fun z hz ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hz
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (opucOrthonormal_eval_ne_zero_of_one_le_norm hsupp n (by rw [hz])))

private lemma pos_bernsteinSzegoDensity {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    0 < bernsteinSzegoDensity μ n z := by
  rw [mem_sphere_zero_iff_norm] at hz; rw [bernsteinSzegoDensity_def, inv_pos]
  exact pow_pos (norm_pos_iff.mpr
    (opucOrthonormal_eval_ne_zero_of_one_le_norm hsupp n (by rw [hz]))) 2

/-- Every Bernstein–Szegő measure `bernsteinSzegoMeasure μ n` is finite when `μ` is finite with
infinite support. -/
theorem isFiniteMeasure_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) : IsFiniteMeasure (bernsteinSzegoMeasure μ n) := by
  rw [bernsteinSzegoMeasure_def]
  exact isFiniteMeasure_circleDensityMeasure_of_continuousOn
    (continuousOn_bernsteinSzegoDensity hsupp n)

/-- Every Bernstein–Szegő measure `bernsteinSzegoMeasure μ n` has infinite topological support
when `μ` is finite with infinite support. -/
theorem infinite_support_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) : (bernsteinSzegoMeasure μ n).support.Infinite := by
  rw [bernsteinSzegoMeasure_def]
  exact infinite_support_circleDensityMeasure_of_continuousOn
    (continuousOn_bernsteinSzegoDensity hsupp n) (fun z hz ↦ pos_bernsteinSzegoDensity hsupp n hz)

private lemma circleAverage_div_poly_eval {g : ℂ → ℂ} {q : ℂ[X]}
    (hg : Differentiable ℂ g) (hq : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, q.eval w ≠ 0)
    (hq0 : q.eval 0 = 1) : Real.circleAverage (fun ζ : ℂ ↦ g ζ / q.eval ζ) 0 1 = g 0 := by
  have hcl : DifferentiableOn ℂ (fun w : ℂ ↦ g w / q.eval w) (Metric.closedBall (0 : ℂ) |1|) :=
    fun w hw ↦ ((hg w).div (q.differentiableAt (x := w))
      (hq w (by rwa [abs_one] at hw))).differentiableWithinAt
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ g w / q.eval w) (Metric.ball (0 : ℂ) |1|) :=
    ⟨hcl.mono Metric.ball_subset_closedBall,
      by simpa [abs_one, closure_ball (0 : ℂ) one_ne_zero] using hcl.continuousOn⟩
  simpa [hq0] using hd.circleAverage

private lemma conj_eq_inv_of_norm_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : starRingEnd ℂ ζ = ζ⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp

private lemma circlePolyInner_bernsteinSzego_opucPhi_X_pow {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (n k : ℕ) (hk : k ≤ n) :
    circlePolyInner (bernsteinSzegoMeasure μ n) (opucPhi μ n) (X ^ k) =
      if k = n then (opucNormSq μ n : ℂ) else 0 := by
  rw [circlePolyInner_def, bernsteinSzegoMeasure_def,
    TauCeti.integral_circleDensityMeasure (E := ℂ)
      (circleIntegrable_of_continuousOn_sphere
        (continuousOn_bernsteinSzegoDensity hsupp n)).1.aestronglyMeasurable
      (fun z hz ↦ (pos_bernsteinSzegoDensity hsupp n hz).le)
      (fun ζ : ℂ ↦ (opucPhi μ n).eval ζ * starRingEnd ℂ ((X ^ k).eval ζ))]
  have hnorm_pos := opucNormSq_pos hsupp n
  have hsphere : Set.EqOn
      (fun ζ : ℂ ↦ (bernsteinSzegoDensity μ n ζ : ℝ) •
        ((opucPhi μ n).eval ζ * starRingEnd ℂ ((X ^ k).eval ζ)))
      (fun ζ : ℂ ↦ (opucNormSq μ n : ℂ) * (ζ ^ (n - k) / (opucPhiStar μ n).eval ζ))
      (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
    rw [abs_one, mem_sphere_zero_iff_norm] at hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    have hconj_ζ := conj_eq_inv_of_norm_one hζ
    have hstar_eval : (opucPhiStar μ n).eval ζ = ζ ^ n * starRingEnd ℂ ((opucPhi μ n).eval ζ) := by
      rw [opucPhiStar_def, eval_circleStar_eq_pow_mul_conj_eval n (degree_opucPhi μ n).le hζ_ne,
        hconj_ζ, inv_inv]
    have hphi_eval : (opucPhi μ n).eval ζ = ζ ^ n * starRingEnd ℂ ((opucPhiStar μ n).eval ζ) := by
      have h := congrArg (fun w ↦ ζ ^ n * starRingEnd ℂ w) hstar_eval
      simp only [map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, hconj_ζ,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, one_mul] at h
      exact h.symm
    have hc_ne : starRingEnd ℂ ((opucPhiStar μ n).eval ζ) ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr
        (opucPhiStar_eval_ne_zero_of_norm_le_one hsupp n hζ.le)
    have hdens : (bernsteinSzegoDensity μ n ζ : ℂ) = (opucNormSq μ n : ℂ) /
        ((opucPhiStar μ n).eval ζ * starRingEnd ℂ ((opucPhiStar μ n).eval ζ)) := by
      rw [bernsteinSzegoDensity_def, opucOrthonormal_def, eval_mul, eval_C, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt hnorm_pos.le, mul_inv, inv_inv, mul_comm, Complex.ofReal_mul,
        Complex.ofReal_inv, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hstar_eval, map_mul,
        map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, hconj_ζ, div_eq_mul_inv]
      have hzn : ζ ^ n * (ζ⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow]
      calc ((opucPhi μ n).eval ζ * starRingEnd ℂ ((opucPhi μ n).eval ζ))⁻¹ * (opucNormSq μ n : ℂ)
          = (opucNormSq μ n : ℂ) * ((ζ ^ n * (ζ⁻¹) ^ n)⁻¹ *
              ((opucPhi μ n).eval ζ * starRingEnd ℂ ((opucPhi μ n).eval ζ))⁻¹) := by
            rw [hzn, inv_one, one_mul, mul_comm]
        _ = (opucNormSq μ n : ℂ) * (ζ ^ n * starRingEnd ℂ ((opucPhi μ n).eval ζ) *
              ((ζ⁻¹) ^ n * (opucPhi μ n).eval ζ))⁻¹ := by rw [← mul_inv]; congr 2; ring
    have hpow : ζ ^ n * (ζ⁻¹) ^ k = ζ ^ (n - k) := by
      rw [← zpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hζ_ne,
        ← sub_eq_add_neg, ← Nat.cast_sub hk, zpow_natCast]
    dsimp only; rw [Complex.real_smul, hdens, eval_pow, eval_X, map_pow, hconj_ζ, hphi_eval]
    calc (opucNormSq μ n : ℂ) /
          ((opucPhiStar μ n).eval ζ * starRingEnd ℂ ((opucPhiStar μ n).eval ζ)) *
          (ζ ^ n * starRingEnd ℂ ((opucPhiStar μ n).eval ζ) * (ζ⁻¹) ^ k)
        = (opucNormSq μ n : ℂ) * ((ζ ^ n * (ζ⁻¹) ^ k) * starRingEnd ℂ ((opucPhiStar μ n).eval ζ) /
            ((opucPhiStar μ n).eval ζ * starRingEnd ℂ ((opucPhiStar μ n).eval ζ))) := by ring
      _ = (opucNormSq μ n : ℂ) * (ζ ^ (n - k) / (opucPhiStar μ n).eval ζ) := by
          rw [hpow, mul_div_mul_right _ _ hc_ne]
  have hdiv : Real.circleAverage (fun ζ : ℂ ↦ ζ ^ (n - k) / (opucPhiStar μ n).eval ζ) 0 1 =
      (0 : ℂ) ^ (n - k) := circleAverage_div_poly_eval (differentiable_id.pow (n - k))
    (fun w hw ↦ opucPhiStar_eval_ne_zero_of_norm_le_one hsupp n (mem_closedBall_zero_iff.mp hw))
    (eval_zero_opucPhiStar μ n)
  rw [Real.circleAverage_congr_sphere hsphere,
    show (fun ζ : ℂ ↦ (opucNormSq μ n : ℂ) * (ζ ^ (n - k) / (opucPhiStar μ n).eval ζ)) =
      fun ζ : ℂ ↦ (opucNormSq μ n : ℂ) • (ζ ^ (n - k) / (opucPhiStar μ n).eval ζ) from rfl,
    Real.circleAverage_fun_smul, hdiv]
  split_ifs with hkn
  · simp [hkn]
  · simp [zero_pow (Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne hk hkn))]

/-- Orthogonality of `opucPhi μ n` to `X ^ k` (`k < n`) under `bernsteinSzegoMeasure μ n`. -/
theorem circlePolyInner_bernsteinSzego_opucPhi_eq_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {k : ℕ} (hk : k < n) :
    circlePolyInner (bernsteinSzegoMeasure μ n) (opucPhi μ n) (X ^ k) = 0 := by
  rw [circlePolyInner_bernsteinSzego_opucPhi_X_pow hsupp n k hk.le, ite_eq_right hk.ne]

private lemma opucPhi_and_normSq_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ∀ k ≤ n, opucPhi (bernsteinSzegoMeasure μ n) k = opucPhi μ k ∧
      opucNormSq (bernsteinSzegoMeasure μ n) k = opucNormSq μ k := by
  let ν : Measure Circle := bernsteinSzegoMeasure μ n
  have : IsFiniteMeasure ν := isFiniteMeasure_bernsteinSzegoMeasure hsupp n
  have hν_supp := infinite_support_bernsteinSzegoMeasure hsupp n
  have htop_phi : opucPhi ν n = opucPhi μ n :=
    (opucPhi_unique hν_supp (opucPhi_monic μ n) (degree_opucPhi μ n)
      fun k hk ↦ circlePolyInner_bernsteinSzego_opucPhi_eq_zero hsupp n hk).symm
  have htop_norm : opucNormSq ν n = opucNormSq μ n := by
    have hinner := circlePolyInner_bernsteinSzego_opucPhi_X_pow hsupp n n le_rfl
    rw [ite_eq_left rfl] at hinner
    have hself := opucPhi_inner_self_eq_X_pow hν_supp n
    rw [htop_phi, ← circlePolyInner_conj_symm ν (opucPhi μ n) (X ^ n), hinner,
      Complex.conj_ofReal] at hself
    rw [opucNormSq_def, htop_phi]
    exact (congrArg Complex.re hself).trans (Complex.ofReal_re _)
  intro k hkn; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn; revert k
  induction d with
  | zero => intro k _ hk; rw [add_zero] at hk; subst hk; exact ⟨htop_phi, htop_norm⟩
  | succ d ih =>
    intro k hkn hk
    obtain ⟨ih_phi, ih_norm⟩ := ih (k + 1) (by omega) (by omega)
    have halpha : verblunskyAlpha ν (k + 1) = verblunskyAlpha μ (k + 1) := by
      rw [verblunskyAlpha_def, ih_phi, ← verblunskyAlpha_def]
    have hrho : opucRho ν (k + 1) = opucRho μ (k + 1) := by
      rw [opucRho_def, halpha, ← opucRho_def]
    have hstar : opucPhiStar ν (k + 1) = opucPhiStar μ (k + 1) := by
      rw [opucPhiStar_def, ih_phi, ← opucPhiStar_def]
    have hinv := ih_phi
    rw [opucPhi_succ_eq_inverse hν_supp k, opucPhi_succ_eq_inverse hsupp k, halpha, hstar, hrho]
      at hinv
    have hrho_pos := opucRho_succ_pos hsupp k
    have hCX_ne : C (opucRho μ (k + 1) : ℂ) * X ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hrho_pos.ne')) X_ne_zero
    have hnorm_k : opucNormSq ν k = opucNormSq μ k := by
      have hnν := opucNormSq_succ_eq_opucRho_mul hν_supp k
      rw [ih_norm, hrho, opucNormSq_succ_eq_opucRho_mul hsupp k] at hnν
      exact mul_left_cancel₀ hrho_pos.ne' hnν.symm
    exact ⟨mul_left_cancel₀ hCX_ne (by simpa [mul_assoc] using add_left_cancel hinv), hnorm_k⟩

/-- Exact preservation of monic OPUC: `opucPhi (bernsteinSzegoMeasure μ n) k = opucPhi μ k` for
all `k ≤ n`. -/
theorem opucPhi_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n k : ℕ} (hk : k ≤ n) :
    opucPhi (bernsteinSzegoMeasure μ n) k = opucPhi μ k :=
  (opucPhi_and_normSq_bernsteinSzegoMeasure hsupp n k hk).1

/-- Exact preservation of squared OPUC norms:
`opucNormSq (bernsteinSzegoMeasure μ n) k = opucNormSq μ k` for all `k ≤ n`. -/
theorem opucNormSq_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n k : ℕ} (hk : k ≤ n) :
    opucNormSq (bernsteinSzegoMeasure μ n) k = opucNormSq μ k :=
  (opucPhi_and_normSq_bernsteinSzegoMeasure hsupp n k hk).2

/-- Total real mass of `bernsteinSzegoMeasure μ n` equals `μ.real Set.univ`. -/
theorem bernsteinSzegoMeasure_real_univ {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (bernsteinSzegoMeasure μ n).real Set.univ = μ.real Set.univ := by
  rw [← opucNormSq_zero, opucNormSq_bernsteinSzegoMeasure hsupp (Nat.zero_le n), opucNormSq_zero]

/-- When `μ` is a probability measure with infinite support, every `bernsteinSzegoMeasure μ n`
is a Borel probability measure on `Circle`. -/
theorem isProbabilityMeasure_bernsteinSzegoMeasure {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) : IsProbabilityMeasure (bernsteinSzegoMeasure μ n) := by
  have := isFiniteMeasure_bernsteinSzegoMeasure hsupp n
  refine ⟨?_⟩
  have h1 : (bernsteinSzegoMeasure μ n Set.univ).toReal = 1 := by
    rw [← Measure.real_def, bernsteinSzegoMeasure_real_univ hsupp n, probReal_univ]
  exact (ENNReal.toReal_eq_one_iff (bernsteinSzegoMeasure μ n Set.univ)).mp h1

private lemma integral_pow_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ∀ m ≤ n,
      ∫ z : Circle, (z : ℂ) ^ m ∂bernsteinSzegoMeasure μ n = ∫ z : Circle, (z : ℂ) ^ m ∂μ := by
  let ν : Measure Circle := bernsteinSzegoMeasure μ n
  have : IsFiniteMeasure ν := isFiniteMeasure_bernsteinSzegoMeasure hsupp n
  have hν_supp := infinite_support_bernsteinSzegoMeasure hsupp n
  intro m hmn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [pow_zero, integral_const, Complex.real_smul, mul_one, Complex.ofReal_inj]
      exact bernsteinSzegoMeasure_real_univ hsupp n
    · have hinner_eq (ρ : Measure Circle) [IsFiniteMeasure ρ] (p : ℂ[X])
          (hp : p.degree = (m : WithBot ℕ)) (hpm : p.Monic) :
          circlePolyInner ρ p 1 = ∫ z : Circle, (z : ℂ) ^ m ∂ρ +
            ∑ j ∈ Finset.range m, p.coeff j * ∫ z : Circle, (z : ℂ) ^ j ∂ρ := by
        have hp_eq : p = X ^ m + ∑ j ∈ Finset.range m, C (p.coeff j) * X ^ j := by
          ext k
          simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, Finset.mem_range]
          split_ifs with hkm hkj
          · omega
          · subst hkm; have hlc := hpm.coeff_natDegree
            rw [natDegree_eq_of_degree_eq_some hp] at hlc; simp [hlc]
          · simp
          · have hgt : m < k := by omega
            rw [zero_add, coeff_eq_zero_of_degree_lt (hp.trans_lt (WithBot.coe_lt_coe.mpr hgt))]
        conv_lhs => rw [hp_eq]
        rw [circlePolyInner_add_left, circlePolyInner_sum_left]
        simp_rw [circlePolyInner_C_mul_left]
        simp only [circlePolyInner_def, eval_pow, eval_X, eval_one, map_one, mul_one]
      have hν0 : circlePolyInner ν (opucPhi ν m) 1 = 0 := by
        simpa using opucPhi_orthog_X_pow hν_supp m hm_pos
      have hμ0 : circlePolyInner μ (opucPhi μ m) 1 = 0 := by
        simpa using opucPhi_orthog_X_pow hsupp m hm_pos
      have hν_exp := hinner_eq ν (opucPhi ν m) (degree_opucPhi ν m) (opucPhi_monic ν m)
      have hμ_exp := hinner_eq μ (opucPhi μ m) (degree_opucPhi μ m) (opucPhi_monic μ m)
      rw [hν0, opucPhi_bernsteinSzegoMeasure hsupp hmn] at hν_exp; rw [hμ0] at hμ_exp
      have hsum_eq :
          (∑ j ∈ Finset.range m, (opucPhi μ m).coeff j * ∫ z : Circle, (z : ℂ) ^ j ∂ν) =
            ∑ j ∈ Finset.range m, (opucPhi μ m).coeff j * ∫ z : Circle, (z : ℂ) ^ j ∂μ :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [ih j (Finset.mem_range.mp hj) (le_trans (Finset.mem_range.mp hj).le hmn)]
      have hcomb := hν_exp.symm.trans hμ_exp
      rw [hsum_eq] at hcomb; exact add_right_cancel hcomb

/-- **Exact moment matching**: for all integers `k` with `k.natAbs ≤ n`, the `k`-th moment of
`bernsteinSzegoMeasure μ n` equals the `k`-th moment of `μ`. -/
theorem integral_zpow_bernsteinSzegoMeasure {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} {k : ℤ} (hk : k.natAbs ≤ n) :
    ∫ z : Circle, (z : ℂ) ^ k ∂bernsteinSzegoMeasure μ n = ∫ z : Circle, (z : ℂ) ^ k ∂μ := by
  rcases le_or_gt 0 k with hk_nn | hk_neg
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.natAbs, (Int.natAbs_of_nonneg hk_nn).symm⟩
    simpa only [zpow_natCast] using integral_pow_bernsteinSzegoMeasure hsupp n m (by simpa using hk)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
    have hpos_m := integral_pow_bernsteinSzegoMeasure hsupp n m (by simpa using hk)
    have hconj_int (ρ : Measure Circle) :
        ∫ z : Circle, (z : ℂ) ^ (-(m : ℤ)) ∂ρ = starRingEnd ℂ (∫ z : Circle, (z : ℂ) ^ m ∂ρ) := by
      rw [← integral_conj]; congr 1; ext z
      have hinv : (z : ℂ) ^ (-(m : ℤ)) = (starRingEnd ℂ (z : ℂ)) ^ m := by
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_pow, ← zpow_natCast, zpow_neg]
      rw [hinv]; exact (map_pow (starRingEnd ℂ) (z : ℂ) m).symm
    rw [hconj_int, hconj_int, hpos_m]

private lemma exists_trigPoly_norm_sub_lt (f : C(Circle, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset ℤ, ∃ c : ℤ → ℂ,
      ‖f - ∑ k ∈ s, c k • (⟨fun z : Circle ↦ (z : ℂ) ^ k,
        (continuous_subtypeVal.comp (continuous_zpow (G := Circle) k)).congr
          fun z ↦ Circle.coe_zpow z k⟩ : C(Circle, ℂ))‖ < δ := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let eMap : C(UnitAddCircle, Circle) := ⟨e, e.continuous⟩
  let f' : C(UnitAddCircle, ℂ) := f.comp eMap
  have hcl : (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1)))).topologicalClosure = ⊤ :=
    AddCircle.span_fourier_closure_eq_top (T := (1 : ℝ))
  have hf'_mem : f' ∈ closure (Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1))) :
      Set C(UnitAddCircle, ℂ)) := by rw [← Submodule.topologicalClosure_coe, hcl]; trivial
  obtain ⟨g', hg'_mem, hg'_dist⟩ := Metric.mem_closure_iff.mp hf'_mem δ hδ
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (SetLike.mem_coe.mp hg'_mem)
  refine ⟨a.support, a, ?_⟩
  let mono : ℤ → C(Circle, ℂ) := fun k ↦ ⟨fun z : Circle ↦ (z : ℂ) ^ k,
    (continuous_subtypeVal.comp (continuous_zpow (G := Circle) k)).congr
      fun z ↦ Circle.coe_zpow z k⟩
  let g : C(Circle, ℂ) := ∑ k ∈ a.support, a k • mono k
  have hcomp_g : g.comp eMap = g' := by
    ext θ
    simp only [g, eMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk, sum_apply,
      smul_apply, ← ha, Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heθ : (e θ : ℂ) = (AddCircle.toCircle θ : ℂ) :=
      congrArg ((↑) : Circle → ℂ) (AddCircle.homeomorphCircle_apply one_ne_zero θ)
    change a k * ((e θ : ℂ) ^ k) = a k * (AddCircle.fourier k θ)
    rw [heθ, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
  have hnorm_eq : ‖f - g‖ = ‖f' - g'‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
    have hbdd1 := (isCompact_range (f' - g').continuous.norm).bddAbove
    have hbdd2 := (isCompact_range (f - g).continuous.norm).bddAbove
    exact le_antisymm
      (ciSup_le fun z ↦ by
        simpa [f', eMap, ← hcomp_g, e.apply_symm_apply] using le_ciSup hbdd1 (e.symm z))
      (ciSup_le fun θ ↦ by simpa [f', eMap, ← hcomp_g] using le_ciSup hbdd2 (e θ))
  rwa [hnorm_eq, ← dist_eq_norm]

/-- **Weak-* convergence against continuous test functions**: for every finite measure `μ` on
`Circle` with infinite support and every `f : C(Circle, ℂ)`,
`∫ z, f z ∂bernsteinSzegoMeasure μ n → ∫ z, f z ∂μ`. -/
theorem tendsto_integral_bernsteinSzegoMeasure_continuous {μ : Measure Circle}
    [IsFiniteMeasure μ] (hsupp : μ.support.Infinite) (f : C(Circle, ℂ)) :
    Tendsto (fun n : ℕ ↦ ∫ z : Circle, f z ∂bernsteinSzegoMeasure μ n)
      atTop (𝓝 (∫ z : Circle, f z ∂μ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hmass_pos : 0 < μ.real Set.univ := by rw [← opucNormSq_zero]; exact opucNormSq_pos hsupp 0
  let δ : ℝ := ε / (3 * μ.real Set.univ)
  obtain ⟨s, c, happrox⟩ :=
    exists_trigPoly_norm_sub_lt f (show 0 < δ from div_pos hε (by positivity))
  let mono : ℤ → C(Circle, ℂ) := fun k ↦ ⟨fun z : Circle ↦ (z : ℂ) ^ k,
    (continuous_subtypeVal.comp (continuous_zpow (G := Circle) k)).congr
      fun z ↦ Circle.coe_zpow z k⟩
  let p : C(Circle, ℂ) := ∑ k ∈ s, c k • mono k
  have happrox' : ‖f - p‖ < δ := happrox
  refine ⟨s.sup Int.natAbs, fun n hn ↦ ?_⟩
  have hfin_n := isFiniteMeasure_bernsteinSzegoMeasure hsupp n
  have hp_eq : ∫ z : Circle, p z ∂bernsteinSzegoMeasure μ n = ∫ z : Circle, p z ∂μ := by
    have hp_fun : (fun z : Circle ↦ p z) = fun z : Circle ↦ ∑ k ∈ s, c k * (z : ℂ) ^ k := by
      ext z; simp [p, mono, smul_eq_mul]
    have hint_k (ρ : Measure Circle) [IsFiniteMeasure ρ] (k : ℤ) :
        Integrable (fun z : Circle ↦ c k * (z : ℂ) ^ k) ρ :=
      (continuous_const.mul (mono k).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hp_fun, integral_finsetSum (μ := bernsteinSzegoMeasure μ n) s
        (fun k _ ↦ hint_k (bernsteinSzegoMeasure μ n) k),
      integral_finsetSum (μ := μ) s (fun k _ ↦ hint_k μ k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      integral_zpow_bernsteinSzegoMeasure hsupp ((Finset.le_sup hk).trans hn)]
  have hbd_int (ρ : Measure Circle) [IsFiniteMeasure ρ] :
      ‖∫ z : Circle, f z ∂ρ - ∫ z : Circle, p z ∂ρ‖ ≤ ‖f - p‖ * ρ.real Set.univ := by
    rw [← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z ↦
      (f - p).norm_coe_le_norm z)
  have h1 := hbd_int (bernsteinSzegoMeasure μ n); rw [bernsteinSzegoMeasure_real_univ hsupp n] at h1
  have h2 := hbd_int μ; rw [Complex.dist_eq]
  calc ‖∫ z : Circle, f z ∂bernsteinSzegoMeasure μ n - ∫ z : Circle, f z ∂μ‖
      ≤ ‖∫ z : Circle, f z ∂bernsteinSzegoMeasure μ n -
            ∫ z : Circle, p z ∂bernsteinSzegoMeasure μ n‖ +
          ‖∫ z : Circle, p z ∂μ - ∫ z : Circle, f z ∂μ‖ := by
        rw [← hp_eq]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖f - p‖ * μ.real Set.univ + ‖f - p‖ * μ.real Set.univ := by
        rw [norm_sub_rev (∫ z : Circle, p z ∂μ)]; exact add_le_add h1 h2
    _ < δ * μ.real Set.univ + δ * μ.real Set.univ := by gcongr
    _ < ε := by
        have hmul : δ * μ.real Set.univ = ε / 3 := by dsimp [δ]; field_simp [hmass_pos.ne']
        rw [hmul]; linarith

/-- **Weak-* convergence of Bernstein–Szegő measures** in `ProbabilityMeasure Circle`: when `μ`
is a Borel probability measure with infinite support, `bernsteinSzegoMeasure μ n → μ` weakly. -/
theorem tendsto_bernsteinSzegoMeasure {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) :
    Tendsto (fun n : ℕ ↦ @Measure.toProbabilityMeasure Circle _ (bernsteinSzegoMeasure μ n)
        (isProbabilityMeasure_bernsteinSzegoMeasure hsupp n))
      atTop (𝓝 μ.toProbabilityMeasure) := by
  let ν : ℕ → ProbabilityMeasure Circle := fun n ↦
    @Measure.toProbabilityMeasure Circle _ (bernsteinSzegoMeasure μ n)
      (isProbabilityMeasure_bernsteinSzegoMeasure hsupp n)
  change Tendsto ν atTop (𝓝 μ.toProbabilityMeasure)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f; simpa [ν] using tendsto_integral_bernsteinSzegoMeasure_continuous hsupp f.toContinuousMap

private lemma sparse_witness_moments :
    let φ : ℂ → ℝ := fun z ↦ (3 / 4 : ℝ) / ‖1 - (1 / 2 : ℂ) * z ^ 3‖ ^ 2
    let μ : Measure Circle := TauCeti.circleDensityMeasure φ
    let P : ℂ[X] := X ^ 3 - C (1 / 2 : ℂ)
    IsFiniteMeasure μ ∧ μ.support.Infinite ∧
      (∀ d k : ℕ, k < 3 + d → circlePolyInner μ (X ^ d * P) (X ^ k) = 0) ∧
      (∀ m < 3, ∫ z : Circle, (z : ℂ) ^ m ∂μ = if m = 0 then 1 else 0) := by
  intro φ μ P
  let Q : ℂ[X] := 1 - C (1 / 2 : ℂ) * X ^ 3
  have hQ_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Q.eval w ≠ 0 := fun w hw h0 ↦ by
    rw [mem_closedBall_zero_iff] at hw
    have hnorm := congrArg norm (sub_eq_zero.mp (by simpa [Q] using h0) : (1 : ℂ) = 1 / 2 * w ^ 3)
    rw [norm_one, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hnorm
    have hpow : ‖w‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw; linarith
  have hφ_contOn : ContinuousOn φ (Metric.sphere (0 : ℂ) 1) :=
    continuousOn_const.div
      (((continuous_const.sub (continuous_const.mul (continuous_pow 3))).norm).pow 2).continuousOn
      fun z hz ↦ by
        simpa [Q] using pow_ne_zero 2
          (norm_ne_zero_iff.mpr (hQ_ne z (Metric.sphere_subset_closedBall hz)))
  have hφ_pos : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 < φ z := fun z hz ↦
    div_pos (by norm_num) (pow_pos (norm_pos_iff.mpr
      (by simpa [Q] using hQ_ne z (Metric.sphere_subset_closedBall hz))) 2)
  have hfin := isFiniteMeasure_circleDensityMeasure_of_continuousOn hφ_contOn
  have hsupp := infinite_support_circleDensityMeasure_of_continuousOn hφ_contOn hφ_pos
  have hQ0 : Q.eval 0 = 1 := by simp [Q]
  refine ⟨hfin, hsupp, fun d k hk ↦ ?_, fun m hm ↦ ?_⟩
  · rw [circlePolyInner_def]; dsimp only [μ]
    have havg := TauCeti.integral_circleDensityMeasure (E := ℂ)
      (circleIntegrable_of_continuousOn_sphere hφ_contOn).1.aestronglyMeasurable
      (fun z hz ↦ (hφ_pos z hz).le)
      (fun ζ : ℂ ↦ (X ^ d * P).eval ζ * starRingEnd ℂ ((X ^ k).eval ζ))
    rw [havg]
    have hsphere : Set.EqOn
        (fun ζ : ℂ ↦ (φ ζ : ℝ) • ((X ^ d * P).eval ζ * starRingEnd ℂ ((X ^ k).eval ζ)))
        (fun ζ : ℂ ↦ (3 / 4 : ℂ) * (ζ ^ (3 + d - k) / Q.eval ζ))
        (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
      have hconj_ζ := conj_eq_inv_of_norm_one hζ
      have hP_eval : P.eval ζ = ζ ^ 3 * starRingEnd ℂ (Q.eval ζ) := by
        have h3 : ζ ^ 3 * (ζ⁻¹) ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow]
        have hQc : starRingEnd ℂ (Q.eval ζ) = 1 - (1 / 2 : ℂ) * (ζ⁻¹) ^ 3 := by
          simp only [Q, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, map_sub, map_one,
            map_mul, map_div₀, Complex.conj_ofNat, map_pow, hconj_ζ]
        rw [hQc]; simp only [P, eval_sub, eval_pow, eval_X, eval_C]
        calc ζ ^ 3 - 1 / 2 = ζ ^ 3 - (1 / 2 : ℂ) * (ζ ^ 3 * (ζ⁻¹) ^ 3) := by rw [h3, mul_one]
          _ = ζ ^ 3 * (1 - 1 / 2 * (ζ⁻¹) ^ 3) := by ring
      have hcQ_ne : starRingEnd ℂ (Q.eval ζ) ≠ 0 :=
        (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr
          (hQ_ne ζ (by rw [mem_closedBall_zero_iff, hζ]))
      have hdens : (φ ζ : ℂ) = (3 / 4 : ℂ) / (Q.eval ζ * starRingEnd ℂ (Q.eval ζ)) := by
        dsimp [φ]; push_cast
        rw [show (‖1 - (1 / 2 : ℂ) * ζ ^ 3‖ : ℂ) ^ 2 = Q.eval ζ * starRingEnd ℂ (Q.eval ζ) by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]; simp [Q]]
      have hpow : ζ ^ d * ζ ^ 3 * (ζ⁻¹) ^ k = ζ ^ (3 + d - k) := by
        rw [← pow_add, add_comm d 3, ← zpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ hζ_ne, ← sub_eq_add_neg, ← Nat.cast_sub hk.le, zpow_natCast]
      dsimp only
      rw [Complex.real_smul, hdens, eval_mul, eval_pow, eval_X, eval_pow, eval_X, map_pow,
        hconj_ζ, hP_eval]
      calc (3 / 4 : ℂ) / (Q.eval ζ * starRingEnd ℂ (Q.eval ζ)) *
              (ζ ^ d * (ζ ^ 3 * starRingEnd ℂ (Q.eval ζ)) * (ζ⁻¹) ^ k)
          = (3 / 4 : ℂ) * ((ζ ^ d * ζ ^ 3 * (ζ⁻¹) ^ k) * starRingEnd ℂ (Q.eval ζ) /
              (Q.eval ζ * starRingEnd ℂ (Q.eval ζ))) := by ring
        _ = (3 / 4 : ℂ) * (ζ ^ (3 + d - k) / Q.eval ζ) := by rw [hpow, mul_div_mul_right _ _ hcQ_ne]
    have h1 : Real.circleAverage (fun ζ : ℂ ↦ ζ ^ (3 + d - k) / Q.eval ζ) 0 1 =
        (0 : ℂ) ^ (3 + d - k) := circleAverage_div_poly_eval (differentiable_id.pow _) hQ_ne hQ0
    rw [Real.circleAverage_congr_sphere hsphere,
      show (fun ζ : ℂ ↦ (3 / 4 : ℂ) * (ζ ^ (3 + d - k) / Q.eval ζ)) =
        fun ζ : ℂ ↦ (3 / 4 : ℂ) • (ζ ^ (3 + d - k) / Q.eval ζ) from rfl,
      Real.circleAverage_fun_smul, h1]
    simp [zero_pow (Nat.sub_ne_zero_iff_lt.mpr hk)]
  · dsimp only [μ]
    rw [TauCeti.integral_circleDensityMeasure (E := ℂ)
      (circleIntegrable_of_continuousOn_sphere hφ_contOn).1.aestronglyMeasurable
      (fun z hz ↦ (hφ_pos z hz).le) (fun ζ : ℂ ↦ ζ ^ m)]
    have hsphere : Set.EqOn (fun ζ : ℂ ↦ (φ ζ : ℝ) • ζ ^ m)
        (fun ζ : ℂ ↦ ζ ^ m / Q.eval ζ + ((1 / 2 : ℂ) * (ζ⁻¹) ^ (3 - m)) / Q.eval (ζ⁻¹))
        (Metric.sphere (0 : ℂ) |1|) := fun ζ hζ ↦ by
      rw [abs_one, mem_sphere_zero_iff_norm] at hζ
      have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; exact zero_ne_one hζ
      have hQ_ne_ζ : Q.eval ζ ≠ 0 := hQ_ne ζ (by rw [mem_closedBall_zero_iff, hζ])
      have hQ_ne_inv : Q.eval (ζ⁻¹) ≠ 0 :=
        hQ_ne ζ⁻¹ (by rw [mem_closedBall_zero_iff, norm_inv, hζ, inv_one])
      have hconj_ζ := conj_eq_inv_of_norm_one hζ
      have hdens : (φ ζ : ℂ) = (3 / 4 : ℂ) / (Q.eval ζ * Q.eval (ζ⁻¹)) := by
        dsimp [φ]; push_cast
        rw [show (‖1 - (1 / 2 : ℂ) * ζ ^ 3‖ : ℂ) ^ 2 = Q.eval ζ * Q.eval (ζ⁻¹) by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
          simp [Q, hconj_ζ, Complex.conj_ofNat]; ring]
      have h3m : ζ ^ m * (ζ⁻¹) ^ 3 = (ζ⁻¹) ^ (3 - m) := by
        rw [← zpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hζ_ne,
          inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
      have h3m' : ζ ^ 3 * (ζ⁻¹) ^ (3 - m) = ζ ^ m := by
        rw [← zpow_natCast, inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hζ_ne,
          ← zpow_natCast]; congr 1; omega
      dsimp only; rw [Complex.real_smul, hdens, div_add_div _ _ hQ_ne_ζ hQ_ne_inv]
      have hnum : ζ ^ m * Q.eval (ζ⁻¹) + Q.eval ζ * ((1 / 2 : ℂ) * (ζ⁻¹) ^ (3 - m)) =
          (3 / 4 : ℂ) * ζ ^ m := by
        simp only [Q, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X]
        calc ζ ^ m * (1 - 1 / 2 * (ζ⁻¹) ^ 3) + (1 - 1 / 2 * ζ ^ 3) * (1 / 2 * (ζ⁻¹) ^ (3 - m))
            = ζ ^ m - 1 / 2 * (ζ ^ m * (ζ⁻¹) ^ 3) + 1 / 2 * (ζ⁻¹) ^ (3 - m) -
                1 / 4 * (ζ ^ 3 * (ζ⁻¹) ^ (3 - m)) := by ring
          _ = ζ ^ m - 1 / 2 * (ζ⁻¹) ^ (3 - m) + 1 / 2 * (ζ⁻¹) ^ (3 - m) - 1 / 4 * ζ ^ m := by
              rw [h3m, h3m']
          _ = (3 / 4 : ℂ) * ζ ^ m := by ring
      rw [hnum]; ring
    have hc1 : CircleIntegrable (fun ζ : ℂ ↦ ζ ^ m / Q.eval ζ) 0 1 :=
      ContinuousOn.circleIntegrable' (by
        rw [abs_one]; exact (continuous_pow m).continuousOn.div Q.continuous.continuousOn
          fun ζ hζ ↦ hQ_ne ζ (Metric.sphere_subset_closedBall hζ))
    have hc2 : CircleIntegrable (fun ζ : ℂ ↦ ((1 / 2 : ℂ) * (ζ⁻¹) ^ (3 - m)) / Q.eval (ζ⁻¹))
        0 1 := ContinuousOn.circleIntegrable' (by
      rw [abs_one]
      have hne_inv : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ζ ≠ 0 := fun ζ hζ ↦
        norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact one_ne_zero)
      refine (continuousOn_const.mul ((continuousOn_inv₀.mono hne_inv).pow (3 - m))).div
        (Q.continuous.continuousOn.comp (continuousOn_inv₀.mono hne_inv) fun _ _ ↦ Set.mem_univ _)
        fun ζ hζ ↦ hQ_ne ζ⁻¹ (Metric.sphere_subset_closedBall (by
          rw [mem_sphere_zero_iff_norm] at hζ ⊢; rw [norm_inv, hζ, inv_one])))
    have h2 :
        Real.circleAverage (fun ζ : ℂ ↦ ((1 / 2 : ℂ) * ζ ^ (3 - m)) / Q.eval ζ) 0 1 =
          (1 / 2 : ℂ) * (0 : ℂ) ^ (3 - m) :=
      circleAverage_div_poly_eval ((differentiable_id.pow (3 - m)).const_mul _) hQ_ne hQ0
    rw [Real.circleAverage_congr_sphere hsphere, Real.circleAverage_fun_add hc1 hc2,
      show Real.circleAverage (fun ζ : ℂ ↦ ζ ^ m / Q.eval ζ) 0 1 = (0 : ℂ) ^ m from
        circleAverage_div_poly_eval (differentiable_id.pow m) hQ_ne hQ0,
      show Real.circleAverage (fun ζ : ℂ ↦ ((1 / 2 : ℂ) * (ζ⁻¹) ^ (3 - m)) / Q.eval (ζ⁻¹)) 0 1 =
          Real.circleAverage (fun ζ : ℂ ↦ ((1 / 2 : ℂ) * ζ ^ (3 - m)) / Q.eval ζ) 0 1 from by
        simpa using Real.circleAverage_zero_one_congr_inv
          (f := fun ζ : ℂ ↦ ((1 / 2 : ℂ) * ζ ^ (3 - m)) / Q.eval ζ),
      h2, zero_pow (Nat.sub_ne_zero_iff_lt.mpr hm), mul_zero, add_zero]
    rcases eq_or_ne m 0 with rfl | hne
    · simp
    · simp [hne]

/-- **Non-Haar sparse Verblunsky witness**: the measure with weight
`(3 / 4) / ‖1 - (1 / 2) * z ^ 3‖ ^ 2` is a Borel probability measure on `Circle` with infinite
support whose standard Verblunsky coefficients satisfy `γ_0 = 0`, `γ_1 = 0`, `γ_2 = 1 / 2 ≠ 0`,
and `γ_k = 0` for all `k ≥ 3`. -/
private theorem opucGamma_sparse_density_witness :
    let μ := TauCeti.circleDensityMeasure
      (fun z : ℂ ↦ (3 / 4 : ℝ) / ‖1 - (1 / 2 : ℂ) * z ^ 3‖ ^ 2)
    IsProbabilityMeasure μ ∧ μ.support.Infinite ∧
      opucGamma μ 0 = 0 ∧ opucGamma μ 1 = 0 ∧
      opucGamma μ 2 = 1 / 2 ∧ opucGamma μ 2 ≠ 0 ∧ ∀ k ≥ 3, opucGamma μ k = 0 := by
  let φ : ℂ → ℝ := fun z ↦ (3 / 4 : ℝ) / ‖1 - (1 / 2 : ℂ) * z ^ 3‖ ^ 2
  let μ : Measure Circle := TauCeti.circleDensityMeasure φ
  let P : ℂ[X] := X ^ 3 - C (1 / 2 : ℂ)
  obtain ⟨hfin, hsupp, hinner_XP, hmom⟩ := sparse_witness_moments
  have hprob : IsProbabilityMeasure μ := ⟨by
    have h0 := hmom 0 (by norm_num)
    simp only [pow_zero, integral_const, Complex.real_smul, mul_one, ↓reduceIte] at h0
    have hreal : μ.real Set.univ = 1 := by exact_mod_cast h0
    rw [Measure.real_def] at hreal; exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp hreal⟩
  have hphi_lt3 : ∀ n, n < 3 → opucPhi μ n = X ^ n := fun n hn ↦
    (opucPhi_unique hsupp (monic_X_pow n) (degree_X_pow n) fun k hk ↦ by
      rw [circlePolyInner_def]
      have hcongr :
          (fun z : Circle ↦ (X ^ n).eval (z : ℂ) * starRingEnd ℂ ((X ^ k).eval (z : ℂ))) =
            fun z : Circle ↦ (z : ℂ) ^ (n - k) := by
        ext z
        have hconj : starRingEnd ℂ (z : ℂ) = (z : ℂ)⁻¹ := by
          rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
        rw [eval_pow, eval_X, eval_pow, eval_X, map_pow, hconj, ← zpow_natCast, inv_pow,
          ← zpow_natCast, ← zpow_neg, ← zpow_add₀ z.coe_ne_zero, ← sub_eq_add_neg,
          ← Nat.cast_sub hk.le, zpow_natCast]
      rw [hcongr, hmom (n - k) (by omega), ite_eq_right (Nat.sub_ne_zero_iff_lt.mpr hk)]).symm
  have hphi_ge3 (d : ℕ) : opucPhi μ (3 + d) = X ^ d * P := by
    have hC_deg : (C (1 / 2 : ℂ)).degree < (X ^ 3 : ℂ[X]).degree := by
      rw [degree_X_pow]; exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
    have hP_deg : P.degree = (3 : WithBot ℕ) := by
      change (X ^ 3 - C (1 / 2 : ℂ)).degree = (3 : WithBot ℕ)
      rw [degree_sub_eq_left_of_degree_lt hC_deg, degree_X_pow]; rfl
    have hmon : (X ^ d * P).Monic := (monic_X_pow d).mul ((monic_X_pow 3).sub_of_left hC_deg)
    have hdeg : (X ^ d * P).degree = ((3 + d : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X_pow, hP_deg, add_comm]; push_cast; rfl
    exact (opucPhi_unique hsupp hmon hdeg (hinner_XP d)).symm
  have hγ0 : opucGamma μ 0 = 0 := by
    rw [opucGamma_def, verblunskyAlpha_def, hphi_lt3 1 (by norm_num)]; simp
  have hγ1 : opucGamma μ 1 = 0 := by
    rw [opucGamma_def, verblunskyAlpha_def, hphi_lt3 2 (by norm_num)]; simp
  have hγ2 : opucGamma μ 2 = 1 / 2 := by
    rw [opucGamma_def, verblunskyAlpha_def, show (2 + 1 : ℕ) = 3 + 0 by rfl, hphi_ge3 0]
    simp [P, Complex.conj_ofNat]
  have hγ_ge3 : ∀ k ≥ 3, opucGamma μ k = 0 := fun k hk ↦ by
    rw [opucGamma_def, verblunskyAlpha_def, show k + 1 = 3 + (k - 2) by omega, hphi_ge3 (k - 2)]
    simp [zero_pow (by omega : k - 2 ≠ 0)]
  exact ⟨hprob, hsupp, hγ0, hγ1, hγ2, by rw [hγ2]; norm_num, hγ_ge3⟩

end MeasureTheory

end
