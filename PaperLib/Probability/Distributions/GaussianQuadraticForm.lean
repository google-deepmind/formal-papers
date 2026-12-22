module

public import PaperLib.Probability.Moments.Cumulant
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Law
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Moments

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Spectral Law, Cumulants, and Satterthwaite Moments of Gaussian Quadratic Forms

For a finite weight family `w : ι → ℝ`, `weightedChiSquaredLaw w` is the pushforward of the finite
product of `χ²(1)` laws under `z ↦ ∑ j, w j * z j`. Pulling back a real symmetric matrix `Θ` along
`CFC.sqrt S` identifies the law of `x ↦ ⟪x, Θ.toEuclideanLin x⟫` under `multivariateGaussian 0 S`
with `weightedChiSquaredLaw` at the eigenvalues of `CFC.sqrt S * Θ * CFC.sqrt S`. Differentiating
the `χ²(k)` cumulant-generating function at `0` yields all cumulants of order `n ≥ 1` of
chi-squared measures, weighted `χ²(1)` sums, and centered Gaussian quadratic forms (equaling
`2 ^ (n - 1) * (n - 1)! * ((Θ * S) ^ n).trace` when `S` is positive semidefinite). Finally, we
formalize the Box–Satterthwaite moment-matched scaled `χ²` parameters `satterthwaiteScale` and
`satterthwaiteDof`, the Cauchy–Schwarz bound `satterthwaiteDof w ≤ Fintype.card ι` with strict
inequality when two weights differ, and third-cumulant separation on `Fin 2`.

## Main declarations

* `ProbabilityTheory.weightedChiSquaredLaw`: weighted `χ²(1)` sum law, probability instance,
  reindexing invariance, and closure under independent sums (`hasLaw_sum_mul_chiSquaredOne`,
  `map_sum_pi_weightedChiSquaredLaw`, `hasLaw_sum_weightedChiSquaredLaw`).
* `ProbabilityTheory.map_inner_toEuclideanLin_stdGaussian`,
  `ProbabilityTheory.map_inner_toEuclideanLin_multivariateGaussian_zero`,
  `ProbabilityTheory.HasLaw.inner_toEuclideanLin_multivariateGaussian_zero`,
  `ProbabilityTheory.sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow`: spectral law of centered
  Gaussian quadratic forms and equality of sandwich eigenvalue power sums with matrix power traces.
* `ProbabilityTheory.cumulant_id_chiSquaredMeasure`,
  `ProbabilityTheory.cumulant_id_weightedChiSquaredLaw`,
  `ProbabilityTheory.cumulant_inner_toEuclideanLin_multivariateGaussian_zero_eq_trace`: cumulants,
  means, and variances of `χ²(k)`, `weightedChiSquaredLaw w`, and Gaussian quadratic forms.
* `ProbabilityTheory.satterthwaiteScale`, `ProbabilityTheory.satterthwaiteDof`,
  `ProbabilityTheory.integral_map_satterthwaite_eq`,
  `ProbabilityTheory.variance_map_satterthwaite_eq`, `ProbabilityTheory.satterthwaiteDof_le_card`,
  `ProbabilityTheory.satterthwaiteDof_lt_card_of_ne`,
  `ProbabilityTheory.satterthwaite_fin_two_witness`,
  `ProbabilityTheory.satterthwaite_fin_two_third_cumulant_ne`: Satterthwaite moment matching,
  Cauchy–Schwarz cardinality bounds, and two-coordinate third-cumulant separation.

## References

* G. E. P. Box, *Some theorems on quadratic forms applied in the study of analysis of variance
  problems, I. Effect of inequality of variance in the one-way classification*, Ann. Math. Statist.
  25(2) (1954), 290–302.
* F. E. Satterthwaite, *An approximate distribution of estimates of variance components*,
  Biometrics Bull. 2(6) (1946), 110–114.
* Dean Dustin, Bertrand Clarke, *Testing for the Important Components of Posterior Predictive
  Variance*, arXiv:2209.00636 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Matrix Real Set TauCeti.Probability
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal ProbabilityTheory
open scoped RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma isProb_chiSquaredOne : IsProbabilityMeasure (chiSquaredMeasure 1) :=
  isProbabilityMeasure_chiSquaredMeasure zero_le_one

/-! ### Weighted sums of independent one-degree-of-freedom chi-squared variables -/

section WeightedChiSquaredLaw

/-- Probability law on `ℝ` of `∑ j, w j * z j` under independent `χ²(1)` coordinates. -/
def weightedChiSquaredLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) : Measure ℝ :=
  (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1).map (fun z ↦ ∑ j, w j * z j)

/-- Definitional unfolding of `ProbabilityTheory.weightedChiSquaredLaw`. -/
theorem weightedChiSquaredLaw_def {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    weightedChiSquaredLaw w =
      (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1).map (fun z ↦ ∑ j, w j * z j) := by rfl

/-- `weightedChiSquaredLaw w` is a Borel probability measure for every finite family `w : ι → ℝ`. -/
instance isProbabilityMeasure_weightedChiSquaredLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    IsProbabilityMeasure (weightedChiSquaredLaw w) := by
  let _ := isProb_chiSquaredOne
  exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).mpr
    inferInstance

/-- When all weights vanish, `weightedChiSquaredLaw 0` is the Dirac point mass at `0`. -/
@[simp]
theorem weightedChiSquaredLaw_zero {ι : Type*} [Fintype ι] :
    weightedChiSquaredLaw (0 : ι → ℝ) = Measure.dirac 0 := by
  let _ := isProb_chiSquaredOne; simp [weightedChiSquaredLaw]

/-- On an empty index type, `weightedChiSquaredLaw w` is the Dirac point mass at `0`. -/
@[simp]
theorem weightedChiSquaredLaw_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (w : ι → ℝ) :
    weightedChiSquaredLaw w = Measure.dirac 0 := by
  let _ := isProb_chiSquaredOne; simp [weightedChiSquaredLaw]

/-- Reindexing a weight vector along a bijection of finite index types preserves its law. -/
theorem weightedChiSquaredLaw_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (w : ι → ℝ) : weightedChiSquaredLaw (w ∘ e) = weightedChiSquaredLaw w := by
  let _ := isProb_chiSquaredOne
  have hmp := measurePreserving_piCongrLeft (fun _ : ι ↦ chiSquaredMeasure 1) e
  rw [weightedChiSquaredLaw_def, weightedChiSquaredLaw_def, ← hmp.map_eq,
    Measure.map_map (by fun_prop) hmp.measurable]
  congr 1; ext z; simp only [Function.comp_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [MeasurableEquiv.piCongrLeft]

/-- Independent `χ²(1)` variables weighted by `w` sum to `weightedChiSquaredLaw w`. -/
theorem iIndepFun.hasLaw_sum_mul_chiSquaredOne {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {Z : ι → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ j, HasLaw (Z j) (chiSquaredMeasure 1) P) (w : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ j, w j * Z j ω) (weightedChiSquaredLaw w) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hjoint : HasLaw (fun ω j ↦ Z j ω) (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1) P :=
    ⟨AEMeasurable.of_eval fun j ↦ (hlaw j).aemeasurable,
      (hindep.map_fun_eq_pi_map fun j ↦ (hlaw j).aemeasurable).trans
        (congrArg Measure.pi (funext fun j ↦ (hlaw j).map_eq))⟩
  have hsum : HasLaw (fun z : ι → ℝ ↦ ∑ j, w j * z j) (weightedChiSquaredLaw w)
      (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1) :=
    ⟨(by fun_prop : Measurable fun z : ι → ℝ ↦ ∑ j, w j * z j).aemeasurable, rfl⟩
  exact hsum.comp hjoint

/-- Coordinate sum pushforward of a product of `weightedChiSquaredLaw` measures over `Σ b, ι b`. -/
theorem map_sum_pi_weightedChiSquaredLaw {β : Type*} [Fintype β] {ι : β → Type*}
    [∀ b, Fintype (ι b)] (w : ∀ b, ι b → ℝ) :
    (Measure.pi fun b ↦ weightedChiSquaredLaw (w b)).map (fun y ↦ ∑ b, y b) =
      weightedChiSquaredLaw (fun p : Σ b, ι b ↦ w p.1 p.2) := by
  let _ := isProb_chiSquaredOne
  have hpi := MeasureTheory.measurePreserving_pi
    (fun b ↦ Measure.pi fun _ : ι b ↦ chiSquaredMeasure 1)
    (fun b ↦ weightedChiSquaredLaw (w b)) fun b ↦ ⟨by fun_prop, rfl⟩
  have hcomp := hpi.comp (TauCeti.measurePreserving_piCurry (ι := β) (κ := ι)
    (X := fun _ _ ↦ ℝ) (fun _ _ ↦ chiSquaredMeasure 1))
  rw [← hcomp.map_eq, Measure.map_map (by fun_prop) hcomp.measurable, weightedChiSquaredLaw_def]
  congr 1; ext z
  change ∑ b : β, ∑ j : ι b, w b j * z ⟨b, j⟩ = ∑ p : Σ b, ι b, w p.1 p.2 * z p
  exact (Fintype.sum_sigma (f := fun p : Σ b, ι b ↦ w p.1 p.2 * z p)).symm

/-- Finite independent sums of `weightedChiSquaredLaw` variables remain `weightedChiSquaredLaw`. -/
theorem iIndepFun.hasLaw_sum_weightedChiSquaredLaw {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] {P : Measure Ω} {Q : β → Ω → ℝ} {w : ∀ b, ι b → ℝ}
    (hindep : iIndepFun Q P) (hlaw : ∀ b, HasLaw (Q b) (weightedChiSquaredLaw (w b)) P) :
    HasLaw (fun ω ↦ ∑ b, Q b ω) (weightedChiSquaredLaw (fun p : Σ b, ι b ↦ w p.1 p.2)) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hjoint : HasLaw (fun ω b ↦ Q b ω) (Measure.pi fun b ↦ weightedChiSquaredLaw (w b)) P :=
    ⟨AEMeasurable.of_eval fun b ↦ (hlaw b).aemeasurable,
      (hindep.map_fun_eq_pi_map fun b ↦ (hlaw b).aemeasurable).trans
        (congrArg Measure.pi (funext fun b ↦ (hlaw b).map_eq))⟩
  have hsum : HasLaw (fun y : β → ℝ ↦ ∑ b, y b)
      (weightedChiSquaredLaw (fun p : Σ b, ι b ↦ w p.1 p.2))
      (Measure.pi fun b ↦ weightedChiSquaredLaw (w b)) :=
    ⟨(by fun_prop : Measurable fun y : β → ℝ ↦ ∑ b, y b).aemeasurable,
      map_sum_pi_weightedChiSquaredLaw w⟩
  exact hsum.comp hjoint

end WeightedChiSquaredLaw

/-! ### Spectral law of centered multivariate Gaussian quadratic forms -/

section SpectralQuadraticFormLaw

/-- Weighted sum of squares of independent `gaussianReal 0 1` coordinates has law
`weightedChiSquaredLaw w`. -/
theorem map_sum_mul_sq_pi_gaussianReal {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun c : ι → ℝ ↦ ∑ j, w j * c j ^ 2) =
      weightedChiSquaredLaw w := by
  let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun (j : ι) (c : ι → ℝ) ↦ c j ^ 2) P := by
    simpa [Function.comp_def] using
      (iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
        (fun (_ : ι) (u : ℝ) ↦ u ^ 2) (fun _ ↦ by fun_prop)
  have hsq : HasLaw (fun u : ℝ ↦ u ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1) :=
    ⟨(by fun_prop : Measurable fun u : ℝ ↦ u ^ 2).aemeasurable, gaussianReal_map_sq⟩
  have hlaw (j : ι) : HasLaw (fun c : ι → ℝ ↦ c j ^ 2) (chiSquaredMeasure 1) P := by
    simpa [Function.comp_def] using hsq.comp
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  exact (hindep.hasLaw_sum_mul_chiSquaredOne hlaw w).map_eq

section DecidableIndex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under `stdGaussian (EuclideanSpace ℝ ι)`, `x ↦ ⟪x, B.toEuclideanLin x⟫` for symmetric `B` has
law `weightedChiSquaredLaw hB.eigenvalues`. -/
theorem map_inner_toEuclideanLin_stdGaussian {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ ⟪x, B.toEuclideanLin x⟫) =
      weightedChiSquaredLaw hB.eigenvalues := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop), ← map_sum_mul_sq_pi_gaussianReal hB.eigenvalues]
  congr 1; ext c
  simp only [Function.comp_apply, hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis,
    RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs]

/-- Under `multivariateGaussian 0 S` (for any `S : Matrix ι ι ℝ`), `x ↦ ⟪x, Θ.toEuclideanLin x⟫`
for symmetric `Θ` has law `weightedChiSquaredLaw` at the sandwich eigenvalues. -/
theorem map_inner_toEuclideanLin_multivariateGaussian_zero (S : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ}
    (hΘ : Θ.IsHermitian) :
    (multivariateGaussian 0 S).map (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫) =
      weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues := by
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← map_inner_toEuclideanLin_stdGaussian (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ)]
  congr 1; ext x; simp only [Function.comp_apply, Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]

/-- If `X` has law `multivariateGaussian 0 S` under `P` and `Θ` is symmetric, then
`ω ↦ ⟪X ω, Θ.toEuclideanLin (X ω)⟫` has law `weightedChiSquaredLaw` at the sandwich eigenvalues. -/
theorem HasLaw.inner_toEuclideanLin_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι} {S Θ : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hΘ : Θ.IsHermitian) :
    HasLaw (fun ω ↦ ⟪X ω, Θ.toEuclideanLin (X ω)⟫)
      (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues) P := by
  have hY : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪x, Θ.toEuclideanLin x⟫)
      (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues)
      (multivariateGaussian 0 S) :=
    ⟨(by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ ⟪x, Θ.toEuclideanLin x⟫).aemeasurable,
      map_inner_toEuclideanLin_multivariateGaussian_zero S hΘ⟩
  simpa [Function.comp_def] using hY.comp hX

/-- For positive-semidefinite `S` and symmetric `Θ`, the `m`-th power sum of the eigenvalues of
`CFC.sqrt S * Θ * CFC.sqrt S` equals `((Θ * S) ^ m).trace` for every `m : ℕ`. -/
theorem sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow {S Θ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) (m : ℕ) :
    ∑ j, (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues j ^ m = ((Θ * S) ^ m).trace := by
  have htr := (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).trace_pow_eq_sum_eigenvalues_pow m
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr, Matrix.trace_mul_pow_comm (CFC.sqrt S * Θ) (CFC.sqrt S) m, ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self S hS.nonneg, Matrix.trace_mul_pow_comm S Θ m]

/-- Symmetric-order form expressing the `m`-th power sum of sandwich eigenvalues as
`((S * Θ) ^ m).trace` for positive-semidefinite `S`. -/
theorem sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_mul_pow {S Θ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) (m : ℕ) :
    ∑ j, (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues j ^ m = ((S * Θ) ^ m).trace := by
  rw [sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS hΘ m, Matrix.trace_mul_pow_comm Θ S m]

end DecidableIndex
end SpectralQuadraticFormLaw

/-! ### Cumulants of chi-squared measures, weighted sums, and Gaussian quadratic forms -/

section Cumulants

private lemma iteratedDeriv_inv_one_sub_two_mul (m : ℕ) {s : ℝ} (hs : s < 2⁻¹) :
    iteratedDeriv m (fun u : ℝ ↦ (1 - 2 * u)⁻¹) s =
      2 ^ m * (Nat.factorial m : ℝ) * ((1 - 2 * s) ^ (m + 1))⁻¹ := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hev : iteratedDeriv m (fun u : ℝ ↦ (1 - 2 * u)⁻¹) =ᶠ[𝓝 s]
        fun u ↦ 2 ^ m * (Nat.factorial m : ℝ) * ((1 - 2 * u) ^ (m + 1))⁻¹ := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with u hu using ih hu
    have hpos : 0 < 1 - 2 * s := by linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (0 - 2 * 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul (2 : ℝ))
    have hinv := ((hlin.pow (m + 1)).inv (pow_ne_zero (m + 1) hpos.ne')).deriv
    simp only [add_tsub_cancel_right, Pi.pow_apply] at hinv
    have hfn : (fun u : ℝ ↦ ((1 - 2 * u) ^ (m + 1))⁻¹) =
        ((fun u : ℝ ↦ 1 - 2 * u) ^ (m + 1))⁻¹ := rfl
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul_field, hfn, hinv, Nat.factorial_succ]
    have hne0 : 1 - 2 * s ≠ 0 := hpos.ne'
    push_cast; field_simp [hne0]; ring

/-- For every `k ≥ 0`, `0 ∈ interior (integrableExpSet id (chiSquaredMeasure k))`. -/
theorem zero_mem_interior_integrableExpSet_chiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) :
    (0 : ℝ) ∈ interior (integrableExpSet id (chiSquaredMeasure k)) := by
  rcases hk.eq_or_lt' with rfl | hk'
  · rw [integrableExpSet_id_chiSquaredMeasure_zero, interior_univ]; trivial
  · rw [integrableExpSet_id_chiSquaredMeasure hk', interior_Iio]; norm_num

/-- For `k ≥ 0` and `n ≥ 1`, `cumulant id n (chiSquaredMeasure k) = k * 2 ^ (n - 1) * (n - 1)!`. -/
theorem cumulant_id_chiSquaredMeasure {k : ℝ} (hk : 0 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    cumulant id n (chiSquaredMeasure k) = k * 2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have h0 : (0 : ℝ) < 2⁻¹ := by norm_num
  have hev_cgf : cgf id (chiSquaredMeasure k) =ᶠ[𝓝 0] fun t ↦ -(k / 2) * Real.log (1 - 2 * t) := by
    filter_upwards [isOpen_Iio.mem_nhds h0] with t ht using cgf_id_chiSquaredMeasure hk ht
  have hev_deriv : deriv (fun t : ℝ ↦ -(k / 2) * Real.log (1 - 2 * t)) =ᶠ[𝓝 0]
      fun s ↦ k * (1 - 2 * s)⁻¹ := by
    filter_upwards [isOpen_Iio.mem_nhds h0] with s hs
    have hpos : 0 < 1 - 2 * s := by linarith [mem_Iio.mp hs]
    have hlog : HasDerivAt (fun t : ℝ ↦ -(k / 2) * Real.log (1 - 2 * t))
        (-(k / 2) * ((0 - 2 * 1) / (1 - 2 * s))) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub
        ((hasDerivAt_id s).const_mul (2 : ℝ))).log hpos.ne').const_mul (-(k / 2))
    rw [hlog.deriv]
    have hne : 1 - 2 * s ≠ 0 := hpos.ne'
    field_simp [hne]; ring
  rw [cumulant_def, hev_cgf.iteratedDeriv_eq (m + 1), iteratedDeriv_succ',
    hev_deriv.iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_one_sub_two_mul m h0]
  simp only [add_tsub_cancel_right, mul_zero, sub_zero, one_pow, inv_one, mul_one]; ring

private lemma zero_mem_interior_integrableExpSet_eval_pi_chiSquaredOne {ι : Type*} [Fintype ι]
    (j : ι) : (0 : ℝ) ∈ interior (integrableExpSet (fun z : ι → ℝ ↦ z j)
      (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1)) := by
  let _ := isProb_chiSquaredOne
  have hmp := measurePreserving_eval (fun _ : ι ↦ chiSquaredMeasure 1) j
  have heval : integrableExpSet (fun z : ι → ℝ ↦ z j)
      (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1) = integrableExpSet id (chiSquaredMeasure 1) := by
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    conv_rhs => rw [← hmp.map_eq, integrable_map_measure (by fun_prop) hmp.measurable.aemeasurable]
    rfl
  rw [heval]; exact zero_mem_interior_integrableExpSet_chiSquaredMeasure zero_le_one

private lemma iIndepFun_mul_eval_pi_chiSquaredOne {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    iIndepFun (fun (j : ι) (z : ι → ℝ) ↦ w j * z j)
      (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1) := by
  let _ := isProb_chiSquaredOne
  simpa [Function.comp_def] using
    (iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
      (fun j (u : ℝ) ↦ w j * u) (fun _ ↦ by fun_prop)

/-- For every `w : ι → ℝ`, `0 ∈ interior (integrableExpSet id (weightedChiSquaredLaw w))`. -/
theorem zero_mem_interior_integrableExpSet_weightedChiSquaredLaw {ι : Type*} [Fintype ι]
    (w : ι → ℝ) : (0 : ℝ) ∈ interior (integrableExpSet id (weightedChiSquaredLaw w)) := by
  let _ := isProb_chiSquaredOne
  have hmap : integrableExpSet id (weightedChiSquaredLaw w) =
      integrableExpSet (∑ j : ι, fun z : ι → ℝ ↦ w j * z j)
        (Measure.pi fun _ : ι ↦ chiSquaredMeasure 1) := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, weightedChiSquaredLaw_def,
      Finset.sum_apply]
    rw [integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))]; rfl
  rw [hmap]
  exact (iIndepFun_mul_eval_pi_chiSquaredOne w).zero_mem_interior_integrableExpSet_sum fun j _ ↦
    zero_mem_interior_integrableExpSet_const_mul
      (zero_mem_interior_integrableExpSet_eval_pi_chiSquaredOne j) (w j)

/-- Every cumulant of order `n ≥ 1` of `weightedChiSquaredLaw w` equals
`2 ^ (n - 1) * (n - 1)! * ∑ j, w j ^ n`. -/
theorem cumulant_id_weightedChiSquaredLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) {n : ℕ}
    (hn : 1 ≤ n) : cumulant id n (weightedChiSquaredLaw w) =
      2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * ∑ j, w j ^ n := by
  let _ := isProb_chiSquaredOne
  let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ chiSquaredMeasure 1
  have hj_dom (j : ι) : (0 : ℝ) ∈ interior (integrableExpSet (fun z : ι → ℝ ↦ w j * z j) P) :=
    zero_mem_interior_integrableExpSet_const_mul
      (zero_mem_interior_integrableExpSet_eval_pi_chiSquaredOne j) (w j)
  rw [weightedChiSquaredLaw_def, cumulant_id_map (Measurable.aemeasurable (by fun_prop)) n,
    (iIndepFun_mul_eval_pi_chiSquaredOne w).cumulant_fun_sum (s := Finset.univ)
      (fun j _ ↦ hj_dom j) n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmp := measurePreserving_eval (fun _ : ι ↦ chiSquaredMeasure 1) j
  have hid : cumulant (fun z : ι → ℝ ↦ z j) n P = cumulant id n (chiSquaredMeasure 1) := by
    change cumulant (Function.eval j) n P = cumulant id n (chiSquaredMeasure 1)
    rw [← cumulant_id_map hmp.measurable.aemeasurable n, hmp.map_eq]
  rw [cumulant_const_mul (zero_mem_interior_integrableExpSet_eval_pi_chiSquaredOne j) (w j) n,
    hid, cumulant_id_chiSquaredMeasure zero_le_one hn]; ring

/-- The mean of `weightedChiSquaredLaw w` is `∑ j, w j`. -/
@[simp]
theorem integral_id_weightedChiSquaredLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∫ x, x ∂weightedChiSquaredLaw w = ∑ j, w j := by
  have h := cumulant_one_eq_integral (zero_mem_interior_integrableExpSet_weightedChiSquaredLaw w)
  rw [cumulant_id_weightedChiSquaredLaw w le_rfl] at h; simpa using h.symm

/-- The variance of `weightedChiSquaredLaw w` is `2 * ∑ j, w j ^ 2`. -/
@[simp]
theorem variance_id_weightedChiSquaredLaw {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    variance id (weightedChiSquaredLaw w) = 2 * ∑ j, w j ^ 2 := by
  rw [← cumulant_two_eq_variance (zero_mem_interior_integrableExpSet_weightedChiSquaredLaw w),
    cumulant_id_weightedChiSquaredLaw w (by decide)]; norm_num

section MultivariateCumulants
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every `S : Matrix ι ι ℝ` and symmetric `Θ`, the origin lies in the open interior of
`integrableExpSet (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫) (multivariateGaussian 0 S)`. -/
theorem zero_mem_interior_integrableExpSet_inner_multivariateGaussian_zero
    (S : Matrix ι ι ℝ) {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsHermitian) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫)
      (multivariateGaussian 0 S)) := by
  have hmap : integrableExpSet (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫) (multivariateGaussian 0 S) =
      integrableExpSet id
        (weightedChiSquaredLaw (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues) := by
    rw [← map_inner_toEuclideanLin_multivariateGaussian_zero S hΘ]
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    rw [integrable_map_measure (by fun_prop) (Measurable.aemeasurable (by fun_prop))]; rfl
  rw [hmap]; exact zero_mem_interior_integrableExpSet_weightedChiSquaredLaw _

/-- For any `S : Matrix ι ι ℝ` and symmetric `Θ`, the `n`-th cumulant (`n ≥ 1`) of
`x ↦ ⟪x, Θ.toEuclideanLin x⟫` under `multivariateGaussian 0 S` equals `2 ^ (n - 1) * (n - 1)!`
times the `n`-th power sum of the eigenvalues of `CFC.sqrt S * Θ * CFC.sqrt S`. -/
theorem cumulant_inner_toEuclideanLin_multivariateGaussian_zero (S : Matrix ι ι ℝ)
    {Θ : Matrix ι ι ℝ} (hΘ : Θ.IsHermitian) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫) n (multivariateGaussian 0 S) =
      2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) *
        ∑ j, (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues j ^ n := by
  rw [← cumulant_id_map (Measurable.aemeasurable (by fun_prop)) n,
    map_inner_toEuclideanLin_multivariateGaussian_zero S hΘ,
    cumulant_id_weightedChiSquaredLaw _ hn]

/-- When `S` is positive semidefinite and `Θ` is symmetric, the `n`-th cumulant (`n ≥ 1`) of
`x ↦ ⟪x, Θ.toEuclideanLin x⟫` under `multivariateGaussian 0 S` equals
`2 ^ (n - 1) * (n - 1)! * ((Θ * S) ^ n).trace`. -/
theorem cumulant_inner_toEuclideanLin_multivariateGaussian_zero_eq_trace {S Θ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫) n (multivariateGaussian 0 S) =
      2 ^ (n - 1) * (Nat.factorial (n - 1) : ℝ) * ((Θ * S) ^ n).trace := by
  rw [cumulant_inner_toEuclideanLin_multivariateGaussian_zero S hΘ hn,
    sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS hΘ n]

/-- For positive-semidefinite `S` and symmetric `Θ`, the expectation of
`x ↦ ⟪x, Θ.toEuclideanLin x⟫` under `multivariateGaussian 0 S` equals `(Θ * S).trace`. -/
theorem integral_inner_toEuclideanLin_multivariateGaussian_zero {S Θ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) :
    ∫ x, ⟪x, Θ.toEuclideanLin x⟫ ∂multivariateGaussian 0 S = (Θ * S).trace := by
  have h := cumulant_one_eq_integral
    (zero_mem_interior_integrableExpSet_inner_multivariateGaussian_zero S hΘ)
  rw [cumulant_inner_toEuclideanLin_multivariateGaussian_zero_eq_trace hS hΘ le_rfl] at h
  simpa using h.symm

/-- For positive-semidefinite `S` and symmetric `Θ`, the variance of
`x ↦ ⟪x, Θ.toEuclideanLin x⟫` under `multivariateGaussian 0 S` equals `2 * ((Θ * S) ^ 2).trace`. -/
theorem variance_inner_toEuclideanLin_multivariateGaussian_zero {S Θ : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hΘ : Θ.IsHermitian) :
    variance (fun x ↦ ⟪x, Θ.toEuclideanLin x⟫) (multivariateGaussian 0 S) =
      2 * ((Θ * S) ^ 2).trace := by
  rw [← cumulant_two_eq_variance
      (zero_mem_interior_integrableExpSet_inner_multivariateGaussian_zero S hΘ),
    cumulant_inner_toEuclideanLin_multivariateGaussian_zero_eq_trace hS hΘ (by decide)]; norm_num

end MultivariateCumulants
end Cumulants

/-! ### Box–Satterthwaite moment-matched scaled chi-squared parameters -/

section Satterthwaite
variable {ι : Type*} [Fintype ι]

/-- Box–Satterthwaite scale `(∑ j, w j ^ 2) / (∑ j, w j)` matching half variance over mean. -/
def satterthwaiteScale (w : ι → ℝ) : ℝ := (∑ j, w j ^ 2) / (∑ j, w j)

/-- Definitional unfolding of `ProbabilityTheory.satterthwaiteScale`. -/
theorem satterthwaiteScale_def (w : ι → ℝ) :
    satterthwaiteScale w = (∑ j, w j ^ 2) / (∑ j, w j) := by rfl

/-- Box–Satterthwaite effective degrees of freedom `(∑ j, w j) ^ 2 / (∑ j, w j ^ 2)`. -/
def satterthwaiteDof (w : ι → ℝ) : ℝ := (∑ j, w j) ^ 2 / (∑ j, w j ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.satterthwaiteDof`. -/
theorem satterthwaiteDof_def (w : ι → ℝ) :
    satterthwaiteDof w = (∑ j, w j) ^ 2 / (∑ j, w j ^ 2) := by rfl

/-- `satterthwaiteDof w` is nonnegative for every weight vector `w : ι → ℝ`. -/
theorem satterthwaiteDof_nonneg (w : ι → ℝ) : 0 ≤ satterthwaiteDof w :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j))

/-- When all weights are nonnegative, `satterthwaiteScale w` is nonnegative. -/
theorem satterthwaiteScale_nonneg {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) :
    0 ≤ satterthwaiteScale w :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j))
    (Finset.sum_nonneg fun j _ ↦ hw_nonneg j)

/-- Under nonnegative weights with at least one positive entry, `0 < satterthwaiteScale w`. -/
theorem satterthwaiteScale_pos {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) :
    0 < satterthwaiteScale w := by
  rcases hw_pos with ⟨j₀, hj₀⟩
  exact div_pos
    (Finset.sum_pos' (fun j _ ↦ sq_nonneg (w j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos hj₀⟩)
    (Finset.sum_pos' (fun j _ ↦ hw_nonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩)

/-- Under nonnegative weights with at least one positive entry, `0 < satterthwaiteDof w`. -/
theorem satterthwaiteDof_pos {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) :
    0 < satterthwaiteDof w := by
  rcases hw_pos with ⟨j₀, hj₀⟩
  exact div_pos
    (sq_pos_of_pos (Finset.sum_pos' (fun j _ ↦ hw_nonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩))
    (Finset.sum_pos' (fun j _ ↦ sq_nonneg (w j)) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos hj₀⟩)

/-- Product identity `satterthwaiteScale w * satterthwaiteDof w = ∑ j, w j` for all `w : ι → ℝ`. -/
theorem satterthwaiteScale_mul_satterthwaiteDof (w : ι → ℝ) :
    satterthwaiteScale w * satterthwaiteDof w = ∑ j, w j := by
  rw [satterthwaiteScale_def, satterthwaiteDof_def]
  by_cases hsum : ∑ j, w j = 0
  · simp [hsum]
  · have hex : ∃ j, w j ≠ 0 := by
      by_contra! hall; exact hsum (Finset.sum_eq_zero fun j _ ↦ hall j)
    rcases hex with ⟨j₀, hj₀⟩
    have hsq : ∑ j, w j ^ 2 ≠ 0 := (Finset.sum_pos' (fun j _ ↦ sq_nonneg (w j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩).ne'
    field_simp [hsum, hsq]

/-- For nonnegative weights,
`2 * satterthwaiteScale w ^ 2 * satterthwaiteDof w = 2 * ∑ j, w j ^ 2`. -/
theorem two_mul_sq_satterthwaiteScale_mul_satterthwaiteDof {w : ι → ℝ}
    (hw_nonneg : ∀ j, 0 ≤ w j) :
    2 * satterthwaiteScale w ^ 2 * satterthwaiteDof w = 2 * ∑ j, w j ^ 2 := by
  rw [satterthwaiteScale_def, satterthwaiteDof_def]
  by_cases hall : ∀ j, w j = 0
  · simp [hall]
  · push Not at hall; rcases hall with ⟨j₀, hj₀⟩
    have hj₀_pos : 0 < w j₀ := lt_of_le_of_ne (hw_nonneg j₀) hj₀.symm
    have hsum : (∑ j, w j) ≠ 0 :=
      (Finset.sum_pos' (fun j _ ↦ hw_nonneg j) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩).ne'
    have hsq : (∑ j, w j ^ 2) ≠ 0 := (Finset.sum_pos' (fun j _ ↦ sq_nonneg (w j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos hj₀_pos⟩).ne'
    field_simp [hsum, hsq]

/-- The Satterthwaite scaled chi-squared law has the same expectation as
`weightedChiSquaredLaw w`. -/
theorem integral_map_satterthwaite_eq (w : ι → ℝ) :
    ∫ x, x ∂(chiSquaredMeasure (satterthwaiteDof w)).map (satterthwaiteScale w * ·) =
      ∫ x, x ∂weightedChiSquaredLaw w := by
  rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), integral_const_mul,
    integral_id_chiSquaredMeasure (satterthwaiteDof_nonneg w),
    satterthwaiteScale_mul_satterthwaiteDof, integral_id_weightedChiSquaredLaw]

/-- For nonnegative weights, the Satterthwaite scaled chi-squared law has the same variance as
`weightedChiSquaredLaw w`. -/
theorem variance_map_satterthwaite_eq {w : ι → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j) :
    variance id ((chiSquaredMeasure (satterthwaiteDof w)).map (satterthwaiteScale w * ·)) =
      variance id (weightedChiSquaredLaw w) := by
  rw [variance_id_map (Measurable.aemeasurable (by fun_prop)), variance_const_mul]
  change satterthwaiteScale w ^ 2 * variance id (chiSquaredMeasure (satterthwaiteDof w)) =
    variance id (weightedChiSquaredLaw w)
  rw [variance_id_chiSquaredMeasure (satterthwaiteDof_nonneg w), variance_id_weightedChiSquaredLaw]
  linarith [two_mul_sq_satterthwaiteScale_mul_satterthwaiteDof hw_nonneg]

/-- Cauchy–Schwarz upper bound: `satterthwaiteDof w ≤ Fintype.card ι` for every `w : ι → ℝ`. -/
theorem satterthwaiteDof_le_card (w : ι → ℝ) : satterthwaiteDof w ≤ Fintype.card ι := by
  rw [satterthwaiteDof_def]
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (w j)).eq_or_lt' with h0 | hp
  · rw [h0, div_zero]; exact Nat.cast_nonneg _
  · rw [div_le_iff₀ hp]; simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := w))

/-- On a nonempty finite index type, a constant weight `fun _ ↦ c` has `satterthwaiteScale = c`. -/
@[simp]
theorem satterthwaiteScale_const [Nonempty ι] (c : ℝ) :
    satterthwaiteScale (fun _ : ι ↦ c) = c := by
  rw [satterthwaiteScale_def, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hc, hcard]

/-- Nonzero constant weights achieve `satterthwaiteDof (fun _ ↦ c) = Fintype.card ι`. -/
theorem satterthwaiteDof_const [Nonempty ι] {c : ℝ} (hc : c ≠ 0) :
    satterthwaiteDof (fun _ : ι ↦ c) = Fintype.card ι := by
  rw [satterthwaiteDof_def, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hc, hcard]

/-- Constant weights give `(chiSquaredMeasure (Fintype.card ι)).map (c * ·)`. -/
theorem weightedChiSquaredLaw_const (c : ℝ) :
    weightedChiSquaredLaw (fun _ : ι ↦ c) = (chiSquaredMeasure (Fintype.card ι)).map (c * ·) := by
  let _ := isProb_chiSquaredOne
  let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ chiSquaredMeasure 1
  have hindep : iIndepFun (fun (j : ι) (z : ι → ℝ) ↦ z j) P :=
    iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hsum : P.map (fun z : ι → ℝ ↦ ∑ j, z j) = chiSquaredMeasure (Fintype.card ι) := by
    simpa using (TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep fun j ↦
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩).map_eq
  rw [weightedChiSquaredLaw_def, ← hsum, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext z; simp [Finset.mul_sum]

/-- Strict Cauchy–Schwarz inequality: whenever two coordinates of `w : ι → ℝ` differ,
`satterthwaiteDof w < Fintype.card ι`. -/
theorem satterthwaiteDof_lt_card_of_ne {w : ι → ℝ} (h : ∃ i j, w i ≠ w j) :
    satterthwaiteDof w < Fintype.card ι := by
  rcases h with ⟨i₀, j₀, hij⟩
  have hex_nz : ∃ k, w k ≠ 0 := by
    by_contra! hall; exact hij ((hall i₀).trans (hall j₀).symm)
  rcases hex_nz with ⟨k₀, hk₀⟩
  have hsq_pos : 0 < ∑ k, w k ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ sq_nonneg (w k)) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀⟩
  have hlagrange : 2 * ((Fintype.card ι : ℝ) * (∑ k, w k ^ 2) - (∑ k, w k) ^ 2) =
      ∑ i : ι, ∑ j : ι, (w i - w j) ^ 2 := by
    have hexpand : ∑ i : ι, ∑ j : ι, (w i - w j) ^ 2 =
        ∑ i : ι, ((Fintype.card ι : ℝ) * w i ^ 2 - 2 * w i * (∑ j : ι, w j) +
          ∑ j : ι, w j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∑ j : ι, (w i - w j) ^ 2 = ∑ j : ι, ((w i ^ 2 - 2 * w i * w j) + w j ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmid : ∑ i : ι, 2 * w i * (∑ j : ι, w j) = 2 * ((∑ i : ι, w i) * (∑ j : ι, w j)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmid]; ring
  have hpair_pos : 0 < ∑ i : ι, ∑ j : ι, (w i - w j) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (w i - w j))
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg (w i₀ - w j))
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩⟩
  rw [satterthwaiteDof_def, div_lt_iff₀ hsq_pos]; linarith

end Satterthwaite

/-! ### Concrete two-coordinate benchmark and third-cumulant separation -/

section Witnesses

/-- Concrete benchmark on `Fin 2` for `w = ![1, 3]`: `satterthwaiteScale = 5 / 2`,
`satterthwaiteDof = 8 / 5 < 2`, and `cumulant id 2 (weightedChiSquaredLaw ![1, 3]) = 20`. -/
theorem satterthwaite_fin_two_witness :
    satterthwaiteScale (![1, 3] : Fin 2 → ℝ) = 5 / 2 ∧
      satterthwaiteDof (![1, 3] : Fin 2 → ℝ) = 8 / 5 ∧
      satterthwaiteDof (![1, 3] : Fin 2 → ℝ) < Fintype.card (Fin 2) ∧
      cumulant id 2 (weightedChiSquaredLaw (![1, 3] : Fin 2 → ℝ)) = 20 := by
  refine ⟨?_, ?_, satterthwaiteDof_lt_card_of_ne ⟨0, 1, by norm_num⟩, ?_⟩
  · rw [satterthwaiteScale_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  · rw [satterthwaiteDof_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  · rw [cumulant_id_weightedChiSquaredLaw (![1, 3] : Fin 2 → ℝ) (by decide), Fin.sum_univ_two]
    norm_num

/-- Third-cumulant separation on `Fin 2` for `w = ![1, 3]`: the Satterthwaite scaled chi-squared
law has third cumulant `200` whereas `weightedChiSquaredLaw ![1, 3]` has third cumulant `224`, so
the two laws are distinct. -/
theorem satterthwaite_fin_two_third_cumulant_ne :
    cumulant id 3 (weightedChiSquaredLaw (![1, 3] : Fin 2 → ℝ)) = 224 ∧
      cumulant id 3 ((chiSquaredMeasure (satterthwaiteDof (![1, 3] : Fin 2 → ℝ))).map
        (satterthwaiteScale (![1, 3] : Fin 2 → ℝ) * ·)) = 200 ∧
      weightedChiSquaredLaw (![1, 3] : Fin 2 → ℝ) ≠
        (chiSquaredMeasure (satterthwaiteDof (![1, 3] : Fin 2 → ℝ))).map
          (satterthwaiteScale (![1, 3] : Fin 2 → ℝ) * ·) := by
  have hk_exact : cumulant id 3 (weightedChiSquaredLaw (![1, 3] : Fin 2 → ℝ)) = 224 := by
    rw [cumulant_id_weightedChiSquaredLaw (![1, 3] : Fin 2 → ℝ) (by decide), Fin.sum_univ_two]
    norm_num
  have hk_approx : cumulant id 3
      ((chiSquaredMeasure (satterthwaiteDof (![1, 3] : Fin 2 → ℝ))).map
        (satterthwaiteScale (![1, 3] : Fin 2 → ℝ) * ·)) = 200 := by
    obtain ⟨hscale, hdof, -, -⟩ := satterthwaite_fin_two_witness
    let _ : IsProbabilityMeasure (chiSquaredMeasure (satterthwaiteDof (![1, 3] : Fin 2 → ℝ))) :=
      isProbabilityMeasure_chiSquaredMeasure (satterthwaiteDof_nonneg _)
    have hmul := cumulant_const_mul (X := id)
      (zero_mem_interior_integrableExpSet_chiSquaredMeasure
        (satterthwaiteDof_nonneg (![1, 3] : Fin 2 → ℝ)))
      (satterthwaiteScale (![1, 3] : Fin 2 → ℝ)) 3
    rw [cumulant_id_map (Measurable.aemeasurable (by fun_prop)) 3]
    change cumulant (fun x ↦ satterthwaiteScale (![1, 3] : Fin 2 → ℝ) * id x) 3
      (chiSquaredMeasure (satterthwaiteDof (![1, 3] : Fin 2 → ℝ))) = 200
    rw [hmul, cumulant_id_chiSquaredMeasure (satterthwaiteDof_nonneg _) (by decide), hscale, hdof]
    norm_num
  refine ⟨hk_exact, hk_approx, fun heq ↦ ?_⟩
  have hcongr := congrArg (cumulant id 3) heq
  linarith

end Witnesses
end ProbabilityTheory
