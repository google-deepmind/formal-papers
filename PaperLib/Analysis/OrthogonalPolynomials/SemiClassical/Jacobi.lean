module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.Connection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Semiclassical Jacobi Polynomials and Two-Diagonal Differentiation Operators

Constructs the three-parameter semiclassical Jacobi weight `w^{t,(a,b,c)}(x) = x^a (1-x)^b (t-x)^c`
on `(0, 1)` (`1 < t`, `-1 < a`, `-1 < b`, `c : ℝ`), Borel orthogonality measure
`Polynomial.semiclassicalJacobiMeasure`, orthonormal polynomial system
`Polynomial.semiclassicalJacobiPoly`, Hilbert basis `Polynomial.semiclassicalJacobiHilbertBasis`,
Jacobi matrix `Polynomial.semiclassicalJacobiMatrix`, Boolean-indexed connection and differentiation
operators (`Polynomial.semiclassicalConnectionMatrix`, `Polynomial.semiclassicalDiffPoly`,
`Polynomial.semiclassicalDiffMatrix`), `c = 0` classical Jacobi bridge, Cholesky and QR stepping
(including `p`-step QR synthesis), skew-adjoint duality, two-diagonal sparsity for all 8
differentiation operators, the `c + 1` triple-product recursion, and sharpness witnesses.

## Main declarations

* `Polynomial.semiclassicalJacobiWeight`, `Polynomial.semiclassicalJacobiMeasure`,
  `Polynomial.semiclassicalJacobiPoly`, `Polynomial.semiclassicalJacobiHilbertBasis`,
  `Polynomial.semiclassicalJacobiMatrix`: core semiclassical Jacobi carrier and orthogonal system.
* `Polynomial.semiclassicalPartialWeight`, `Polynomial.semiclassicalConnectionMatrix`,
  `Polynomial.semiclassicalShiftParam`, `Polynomial.semiclassicalDiffPoly`,
  `Polynomial.semiclassicalDiffMatrix`: Boolean-indexed weighted connection and differentiation API.
* `Polynomial.semiclassicalJacobiPoly_zero_right`,
  `Polynomial.derivative_semiclassicalJacobiPoly_zero_right`: `c = 0` classical Jacobi bridge and
  derivative formula.
* `Polynomial.semiclassicalQRMatrix`, `Polynomial.semiclassicalQRChain`, Cholesky stepping, QR
  stepping in `c`, Jacobi similarity/conjugation, and `p`-step QR synthesis.
* `Polynomial.semiclassicalDiffMatrix_skew`, `Polynomial.semiclassicalDiffMatrix_eq_zero`,
  `Polynomial.semiclassicalDiffMatrix_succ_c_matrix`: skew-adjoint duality, two-diagonal sparsity
  for all 8 differentiation operators, and `c + 1` triple-product matrix recursion.
* `Polynomial.semiclassicalJacobiPoly_legendre_witness`,
  `Polynomial.semiclassicalJacobi_cholesky_witness`,
  `Polynomial.not_integrableOn_semiclassicalJacobiWeight_left`,
  `Polynomial.not_integrableOn_semiclassicalJacobiWeight_pole`: positive and boundary witnesses.

## References

* Ioannis P. A. Papadopoulos, Timon S. Gutleb, Richard M. Slevinsky, Sheehan Olver, *Building
  hierarchies of semiclassical Jacobi polynomials for spectral methods in annuli*,
  arXiv:2310.07541 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Finset MeasureTheory Set
open scoped Matrix Nat Polynomial

namespace Polynomial

section WeightAndMeasure

/-- The semiclassical Jacobi weight `w^{t,(a,b,c)}(x) = x ^ a * (1 - x) ^ b * (t - x) ^ c`. -/
@[expose] def semiclassicalJacobiWeight (t a b c x : ℝ) : ℝ :=
  x ^ a * (1 - x) ^ b * (t - x) ^ c

theorem semiclassicalJacobiWeight_def (t a b c x : ℝ) :
    semiclassicalJacobiWeight t a b c x = x ^ a * (1 - x) ^ b * (t - x) ^ c := rfl

@[simp, grind =] theorem semiclassicalJacobiWeight_apply (t a b c x : ℝ) :
    semiclassicalJacobiWeight t a b c x = x ^ a * (1 - x) ^ b * (t - x) ^ c := rfl

/-- Strict positivity of `semiclassicalJacobiWeight t a b c` on `(0, 1)` when `1 < t`. -/
theorem semiclassicalJacobiWeight_pos {t : ℝ} (ht : 1 < t) (a b c : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < semiclassicalJacobiWeight t a b c x :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 a) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) b))
    (Real.rpow_pos_of_pos (by linarith [hx.2]) c)

/-- Nonnegativity of `semiclassicalJacobiWeight t a b c` on `[0, 1]` when `1 ≤ t`. -/
theorem semiclassicalJacobiWeight_nonneg {t : ℝ} (ht : 1 ≤ t) (a b c : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ semiclassicalJacobiWeight t a b c x :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1 a) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) b))
    (Real.rpow_nonneg (by linarith [hx.2]) c)

theorem measurable_semiclassicalJacobiWeight (t a b c : ℝ) :
    Measurable (semiclassicalJacobiWeight t a b c) :=
  ((continuous_id.measurable.pow_const a).mul
    ((continuous_const.sub continuous_id).measurable.pow_const b)).mul
    ((continuous_const.sub continuous_id).measurable.pow_const c)

theorem continuousOn_sub_rpow_Icc {t : ℝ} (ht : 1 < t) (c : ℝ) :
    ContinuousOn (fun x : ℝ ↦ (t - x) ^ c) (Icc (0 : ℝ) 1) :=
  (continuousOn_const.sub continuousOn_id).rpow_const fun _ hx ↦
    Or.inl (sub_pos.mpr (by dsimp only [id_eq]; linarith [hx.2])).ne'

theorem continuousOn_semiclassicalJacobiWeight {t : ℝ} (ht : 1 < t) (a b c : ℝ) :
    ContinuousOn (semiclassicalJacobiWeight t a b c) (Ioo (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ x ^ a) (Ioo (0 : ℝ) 1) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne'
  have h2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ b) (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
      Or.inl (sub_ne_zero.mpr hx.2.ne')
  exact ((h1.mul h2).mul ((continuousOn_sub_rpow_Icc ht c).mono Ioo_subset_Icc_self)).congr
    fun _ _ ↦ rfl

private lemma intervalIntegrable_semiclassicalJacobiWeight_mul {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun x : ℝ ↦ f x * semiclassicalJacobiWeight t a b c x) volume 0 1 := by
  have hbeta : IntervalIntegrable (fun x : ℝ ↦ x ^ a * (1 - x) ^ b) volume 0 1 := by
    simpa only [add_sub_cancel_right] using TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
      (a := a + 1) (b := b + 1) (by linarith) (by linarith) (u := 0) (v := 1)
  have hcont : ContinuousOn (fun x : ℝ ↦ f x * (t - x) ^ c) (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]; exact hf.mul (continuousOn_sub_rpow_Icc ht c)
  exact (hbeta.mul_continuousOn hcont).congr_uIoo fun x _ ↦ by
    simp only [semiclassicalJacobiWeight_def]; ring

theorem integrableOn_continuous_mul_semiclassicalJacobiWeight {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun x : ℝ ↦ f x * semiclassicalJacobiWeight t a b c x) (Ioo (0 : ℝ) 1) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (intervalIntegrable_semiclassicalJacobiWeight_mul ht ha hb c hf)

theorem integrableOn_pow_mul_semiclassicalJacobiWeight {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * semiclassicalJacobiWeight t a b c x) (Ioo (0 : ℝ) 1) :=
  integrableOn_continuous_mul_semiclassicalJacobiWeight ht ha hb c (continuous_pow k).continuousOn

/-- Strict positivity of the weighted polynomial quadratic form on `(0, 1)` for any nonzero `Q`.
-/
theorem pos_integral_eval_sq_mul_semiclassicalJacobiWeight {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ x in Ioo (0 : ℝ) 1, (Q.eval x) ^ 2 * semiclassicalJacobiWeight t a b c x := by
  obtain ⟨x₀, hx₀, hx₀_nr⟩ :=
    ((Ioo_infinite zero_lt_one).sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hQne : Q.eval x₀ ≠ 0 := fun h ↦ hx₀_nr (by simp [Multiset.mem_toFinset, mem_roots hQ, h])
  let δ : ℝ := min x₀ (1 - x₀) / 2
  have hδ : 0 < δ := half_pos (lt_min hx₀.1 (sub_pos.mpr hx₀.2))
  have hδ1 : δ ≤ x₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ2 : δ ≤ (1 - x₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hsub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
  have hcont : ContinuousOn (fun x ↦ (Q.eval x) ^ 2 * semiclassicalJacobiWeight t a b c x)
      (Icc (x₀ - δ) (x₀ + δ)) :=
    ((Q.continuous.pow 2).continuousOn).mul
      ((continuousOn_semiclassicalJacobiWeight ht a b c).mono hsub)
  have hint := intervalIntegral.integral_pos (by linarith : x₀ - δ < x₀ + δ) hcont
    (fun x hx ↦ mul_nonneg (sq_nonneg _)
      (semiclassicalJacobiWeight_pos ht a b c (hsub (Ioc_subset_Icc_self hx))).le)
    ⟨x₀, ⟨by linarith, by linarith⟩,
      mul_pos (sq_pos_of_ne_zero hQne) (semiclassicalJacobiWeight_pos ht a b c hx₀)⟩
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at hint
  exact hint.trans_le (setIntegral_mono_set
    (integrableOn_continuous_mul_semiclassicalJacobiWeight ht ha hb c
      (Q.continuous.pow 2).continuousOn)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      mul_nonneg (sq_nonneg _) (semiclassicalJacobiWeight_pos ht a b c hx).le)
    (Filter.Eventually.of_forall fun _ hx ↦ hsub (Ioo_subset_Icc_self hx)))

/-- The semiclassical Jacobi measure on `(0, 1)`. -/
@[expose] def semiclassicalJacobiMeasure (t a b c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    fun x ↦ ENNReal.ofReal (semiclassicalJacobiWeight t a b c x)

theorem semiclassicalJacobiMeasure_def (t a b c : ℝ) :
    semiclassicalJacobiMeasure t a b c = (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (semiclassicalJacobiWeight t a b c x) := rfl

theorem semiclassicalJacobiMeasure_compl_Ioo (t a b c : ℝ) :
    semiclassicalJacobiMeasure t a b c (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [semiclassicalJacobiMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  exact setLIntegral_measure_zero _ _ (by
    rw [Measure.restrict_apply measurableSet_Ioo.compl, Set.compl_inter_self, measure_empty])

theorem ae_mem_Ioo_semiclassicalJacobiMeasure (t a b c : ℝ) :
    ∀ᵐ x ∂(semiclassicalJacobiMeasure t a b c), x ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]; exact semiclassicalJacobiMeasure_compl_Ioo t a b c

theorem isFiniteMeasure_semiclassicalJacobiMeasure {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) : IsFiniteMeasure (semiclassicalJacobiMeasure t a b c) := by
  have hint := integrableOn_pow_mul_semiclassicalJacobiWeight ht ha hb c 0
  simp only [pow_zero, one_mul] at hint
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

theorem integral_semiclassicalJacobiMeasure {t : ℝ} (ht : 1 ≤ t) (a b c : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(semiclassicalJacobiMeasure t a b c) =
      ∫ x in Ioo (0 : ℝ) 1, f x * semiclassicalJacobiWeight t a b c x := by
  rw [semiclassicalJacobiMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (measurable_semiclassicalJacobiWeight t a b c).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
  dsimp only; rw [smul_eq_mul,
    ENNReal.toReal_ofReal (semiclassicalJacobiWeight_nonneg ht a b c (Ioo_subset_Icc_self hx)),
    mul_comm]

theorem integrable_semiclassicalJacobiMeasure_of_continuousOn {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Integrable f (semiclassicalJacobiMeasure t a b c) := by
  rw [semiclassicalJacobiMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (measurable_semiclassicalJacobiWeight t a b c).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (integrableOn_continuous_mul_semiclassicalJacobiWeight ht ha hb c hf).congr_fun
    (fun x hx ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (semiclassicalJacobiWeight_pos ht a b c hx).le,
        mul_comm]) measurableSet_Ioo

theorem integrable_exp_mul_abs_semiclassicalJacobiMeasure {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) (semiclassicalJacobiMeasure t a b c) :=
  integrable_semiclassicalJacobiMeasure_of_continuousOn ht ha hb c
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn

theorem semiclassicalJacobiMeasure_eval_eq_zero (t a b c : ℝ) {s : ℝ[X]} (hs : s ≠ 0) :
    semiclassicalJacobiMeasure t a b c {x : ℝ | s.eval x = 0} = 0 := by
  have hsub : {x : ℝ | s.eval x = 0} ⊆ (s.roots.toFinset : Set ℝ) := fun x hx ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hs).mpr hx))
  exact withDensity_absolutelyContinuous _ _ <| measure_mono_null hsub (le_antisymm
    ((Measure.restrict_apply_le _ _).trans_eq (s.roots.toFinset.finite_toSet.measure_zero volume))
    zero_le)

theorem semiclassicalJacobiMeasure_withDensity_eq {t : ℝ} (ht : 1 < t) (a b c da db dc : ℝ) :
    (semiclassicalJacobiMeasure t a b c).withDensity
        (fun x ↦ ENNReal.ofReal (x ^ da * (1 - x) ^ db * (t - x) ^ dc)) =
      semiclassicalJacobiMeasure t (a + da) (b + db) (c + dc) := by
  have hrew : (fun x ↦ ENNReal.ofReal (x ^ da * (1 - x) ^ db * (t - x) ^ dc)) =
      fun x ↦ ENNReal.ofReal (semiclassicalJacobiWeight t da db dc x) := rfl
  rw [hrew, semiclassicalJacobiMeasure_def, semiclassicalJacobiMeasure_def,
    ← withDensity_mul₀ (measurable_semiclassicalJacobiWeight t a b c).ennreal_ofReal.aemeasurable
      (measurable_semiclassicalJacobiWeight t da db dc).ennreal_ofReal.aemeasurable]
  refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (semiclassicalJacobiWeight_pos ht a b c hx).le]
  congr 1; simp only [semiclassicalJacobiWeight_def]
  rw [Real.rpow_add hx.1, Real.rpow_add (sub_pos.mpr hx.2),
    Real.rpow_add (by linarith [hx.2] : 0 < t - x)]; ring

end WeightAndMeasure

section PolynomialsAndOperators

/-- Positive-leading orthonormal semiclassical Jacobi polynomial `Q_n^{t,(a,b,c)}` on `(0, 1)`. -/
@[expose] def semiclassicalJacobiPoly (t a b c : ℝ) (n : ℕ) : ℝ[X] :=
  orthonormalFromMonic (gramSchmidtMonicPoly (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c))
    (gramSchmidtNormSq (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c)) n

theorem semiclassicalJacobiPoly_def (t a b c : ℝ) (n : ℕ) :
    semiclassicalJacobiPoly t a b c n = orthonormalFromMonic
      (gramSchmidtMonicPoly (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c))
      (gramSchmidtNormSq (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c)) n := rfl

theorem natDegree_semiclassicalJacobiPoly_le (t a b c : ℝ) (n : ℕ) :
    (semiclassicalJacobiPoly t a b c n).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans (gramSchmidtMonicPoly_natDegree _ _ n).le

theorem isMonicOrthogonalOn_semiclassicalJacobi {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) :
    IsMonicOrthogonalOn (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c)
      (gramSchmidtMonicPoly (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c))
      (gramSchmidtNormSq (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c)) :=
  isMonicOrthogonalOn_gramSchmidt (Ioo (0 : ℝ) 1) (semiclassicalJacobiWeight t a b c)
    (integrableOn_pow_mul_semiclassicalJacobiWeight ht ha hb c)
    fun _ hQ ↦ pos_integral_eval_sq_mul_semiclassicalJacobiWeight ht ha hb c hQ

/-- Positive-leading orthonormality of `semiclassicalJacobiPoly t a b c`. -/
theorem isPosOrthonormalOn_semiclassicalJacobiPoly {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) :
    IsPosOrthonormalOn (semiclassicalJacobiMeasure t a b c) (semiclassicalJacobiPoly t a b c) :=
  (isMonicOrthogonalOn_semiclassicalJacobi ht ha hb c).isPosOrthonormalOn measurableSet_Ioo
    (measurable_semiclassicalJacobiWeight t a b c).aemeasurable
    fun _ hx ↦ (semiclassicalJacobiWeight_pos ht a b c hx).le

theorem natDegree_semiclassicalJacobiPoly {t a b : ℝ} (ht : 1 < t) (ha : -1 < a) (hb : -1 < b)
    (c : ℝ) (n : ℕ) : (semiclassicalJacobiPoly t a b c n).natDegree = n :=
  (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c).natDegree_eq n

theorem leadingCoeff_semiclassicalJacobiPoly_pos {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) (n : ℕ) : 0 < (semiclassicalJacobiPoly t a b c n).leadingCoeff :=
  (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c).leadingCoeff_pos n

theorem semiclassicalJacobiPoly_ne_zero {t a b : ℝ} (ht : 1 < t) (ha : -1 < a) (hb : -1 < b)
    (c : ℝ) (n : ℕ) : semiclassicalJacobiPoly t a b c n ≠ 0 :=
  (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c).ne_zero n

/-- Uniqueness: any positive-leading orthonormal system for `semiclassicalJacobiMeasure t a b c`
equals `semiclassicalJacobiPoly t a b c`. -/
theorem eq_of_isPosOrthonormalOn_semiclassicalJacobi {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) {P : ℕ → ℝ[X]}
    (hP : IsPosOrthonormalOn (semiclassicalJacobiMeasure t a b c) P) :
    P = semiclassicalJacobiPoly t a b c :=
  hP.eq_of_isPosOrthonormalOn (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)

/-- Complete `L²` Hilbert basis of `Lp ℝ 2 (semiclassicalJacobiMeasure t a b c)`. -/
@[expose] def semiclassicalJacobiHilbertBasis {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) : HilbertBasis ℕ ℝ (Lp ℝ 2 (semiclassicalJacobiMeasure t a b c)) :=
  (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c).hilbertBasis
    ⟨1, one_pos, integrable_exp_mul_abs_semiclassicalJacobiMeasure ht ha hb c 1⟩

theorem coeFn_semiclassicalJacobiHilbertBasis {t a b : ℝ} (ht : 1 < t) (ha : -1 < a) (hb : -1 < b)
    (c : ℝ) (n : ℕ) :
    ⇑(semiclassicalJacobiHilbertBasis ht ha hb c n) =ᵐ[semiclassicalJacobiMeasure t a b c]
      fun x : ℝ ↦ (semiclassicalJacobiPoly t a b c n).eval x :=
  IsPosOrthonormalOn.coeFn_hilbertBasis _ _ n

/-- The symmetric tridiagonal Jacobi matrix `X_{t,(a,b,c)}` of `semiclassicalJacobiPoly`. -/
@[expose] def semiclassicalJacobiMatrix (t a b c : ℝ) (i j : ℕ) : ℝ :=
  opJacobiMatrix (semiclassicalJacobiMeasure t a b c) (semiclassicalJacobiPoly t a b c) i j

theorem semiclassicalJacobiMatrix_def (t a b c : ℝ) (i j : ℕ) :
    semiclassicalJacobiMatrix t a b c i j = opJacobiMatrix (semiclassicalJacobiMeasure t a b c)
      (semiclassicalJacobiPoly t a b c) i j := rfl

end PolynomialsAndOperators

section ConnectionAndDiffDefs

/-- Partial semiclassical weight `w_σ^{t,(a,b,c)}(x)` selected by `(sa, sb, sc)`. -/
@[expose] def semiclassicalPartialWeight (sa sb sc : Bool) (t a b c x : ℝ) : ℝ :=
  (if sa then x ^ a else 1) * (if sb then (1 - x) ^ b else 1) * (if sc then (t - x) ^ c else 1)

theorem semiclassicalPartialWeight_def (sa sb sc : Bool) (t a b c x : ℝ) :
    semiclassicalPartialWeight sa sb sc t a b c x = (if sa then x ^ a else 1) *
      (if sb then (1 - x) ^ b else 1) * (if sc then (t - x) ^ c else 1) := rfl

@[simp, grind =] theorem semiclassicalPartialWeight_apply (sa sb sc : Bool) (t a b c x : ℝ) :
    semiclassicalPartialWeight sa sb sc t a b c x = (if sa then x ^ a else 1) *
      (if sb then (1 - x) ^ b else 1) * (if sc then (t - x) ^ c else 1) := rfl

theorem semiclassicalPartialWeight_mul_compl (sa sb sc : Bool) (t a b c x : ℝ) :
    semiclassicalPartialWeight sa sb sc t a b c x *
        semiclassicalPartialWeight (!sa) (!sb) (!sc) t a b c x =
      semiclassicalJacobiWeight t a b c x := by
  cases sa <;> cases sb <;> cases sc <;> simp <;> ring

/-- Boolean-indexed connection matrix `(R^{t,(α,β,γ)}_{σ,(a,b,c)})_{i, j}` on `(0, 1)`. -/
@[expose] def semiclassicalConnectionMatrix (sa sb sc : Bool) (t α β γ a b c : ℝ)
    (i j : ℕ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1,
    (semiclassicalJacobiPoly t α β γ i).eval x * (semiclassicalJacobiPoly t a b c j).eval x *
      semiclassicalJacobiWeight t (if sa then a else α) (if sb then b else β)
        (if sc then c else γ) x

theorem semiclassicalConnectionMatrix_def (sa sb sc : Bool) (t α β γ a b c : ℝ) (i j : ℕ) :
    semiclassicalConnectionMatrix sa sb sc t α β γ a b c i j = ∫ x in Ioo (0 : ℝ) 1,
      (semiclassicalJacobiPoly t α β γ i).eval x * (semiclassicalJacobiPoly t a b c j).eval x *
        semiclassicalJacobiWeight t (if sa then a else α) (if sb then b else β)
          (if sc then c else γ) x := rfl

/-- Bridge from `semiclassicalConnectionMatrix false false false` to `opConnectionMatrix`. -/
theorem semiclassicalConnectionMatrix_eq_opConnectionMatrix {t : ℝ} (ht : 1 < t)
    (α β γ a b c : ℝ) (i j : ℕ) :
    semiclassicalConnectionMatrix false false false t α β γ a b c i j =
      opConnectionMatrix (semiclassicalJacobiMeasure t a b c)
        (semiclassicalJacobiPoly t a b c) (semiclassicalJacobiPoly t α β γ)
        (fun x ↦ x ^ (α - a) * (1 - x) ^ (β - b) * (t - x) ^ (γ - c)) i j := by
  rw [semiclassicalConnectionMatrix_def, opConnectionMatrix_def,
    integral_semiclassicalJacobiMeasure ht.le]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  simp only [Bool.false_eq_true, ↓reduceIte, semiclassicalJacobiWeight_def]
  rw [show x ^ α = x ^ (α - a) * x ^ a by rw [← Real.rpow_add hx.1, sub_add_cancel],
    show (1 - x) ^ β = (1 - x) ^ (β - b) * (1 - x) ^ b by
      rw [← Real.rpow_add (sub_pos.mpr hx.2), sub_add_cancel],
    show (t - x) ^ γ = (t - x) ^ (γ - c) * (t - x) ^ c by
      rw [← Real.rpow_add (by linarith [hx.2] : 0 < t - x), sub_add_cancel]]; ring

/-- Polynomial expansion `Q_j^{t,(a,b,c)} = ∑_{i ≤ j} R_{i,j} Q_i^{t,(α,β,γ)}`. -/
theorem semiclassicalJacobiPoly_eq_sum_connection {t α β γ a b : ℝ} (ht : 1 < t)
    (hα : -1 < α) (hβ : -1 < β) (c : ℝ) (j : ℕ) :
    semiclassicalJacobiPoly t a b c j = ∑ i ∈ range (j + 1),
      C (semiclassicalConnectionMatrix false false false t α β γ a b c i j) *
        semiclassicalJacobiPoly t α β γ i := by
  refine ((isPosOrthonormalOn_semiclassicalJacobiPoly ht hα hβ γ).poly_eq_sum_of_natDegree_le
    (natDegree_semiclassicalJacobiPoly_le t a b c j)).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [polyInner_def, integral_semiclassicalJacobiMeasure ht.le, semiclassicalConnectionMatrix_def]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    simp only [Bool.false_eq_true, ↓reduceIte]; ring

/-- Transpose duality
`R_{!sa,!sb,!sc}^{t,(a,b,c),(α,β,γ)}(j, i) = R_{sa,sb,sc}^{t,(α,β,γ),(a,b,c)}(i, j)`. -/
theorem semiclassicalConnectionMatrix_symm (sa sb sc : Bool) (t α β γ a b c : ℝ) (i j : ℕ) :
    semiclassicalConnectionMatrix (!sa) (!sb) (!sc) t a b c α β γ j i =
      semiclassicalConnectionMatrix sa sb sc t α β γ a b c i j := by
  rw [semiclassicalConnectionMatrix_def, semiclassicalConnectionMatrix_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  cases sa <;> cases sb <;> cases sc <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> ring

theorem semiclassicalConnectionMatrix_true_true_false_eq {t α β c a b : ℝ} (i j : ℕ) :
    semiclassicalConnectionMatrix true true false t α β c a b c i j =
      semiclassicalConnectionMatrix false false false t a b c α β c j i := by
  rw [semiclassicalConnectionMatrix_def, semiclassicalConnectionMatrix_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma natDegree_triple_le (p q r : ℝ[X]) :
    (p * q * r).natDegree ≤ p.natDegree + q.natDegree + r.natDegree :=
  (natDegree_mul_le).trans (Nat.add_le_add_right natDegree_mul_le _)

private lemma natDegree_step_poly_le (t : ℝ) (ma mb mc : ℕ) :
    (X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc).natDegree ≤ ma + mb + mc :=
  (natDegree_triple_le _ _ _).trans (Nat.add_le_add (Nat.add_le_add (natDegree_X_pow_le ma)
    ((natDegree_pow_le).trans (by
      simpa using Nat.mul_le_mul_left mb (natDegree_sub_le (1 : ℝ[X]) X))))
    ((natDegree_pow_le).trans (by
      simpa using Nat.mul_le_mul_left mc (natDegree_sub_le (C t) X))))

/-- Polynomial weighted lowering for natural parameter steps `(ma, mb, mc)`. -/
theorem poly_mul_semiclassicalJacobiPoly_eq_sum_connection {sa sb sc : Bool}
    {t α β γ a b c : ℝ} (ht : 1 < t) (hα : -1 < α) (hβ : -1 < β) (ma mb mc : ℕ)
    (ha_eq : (if sa then a else α) = α + ma) (hb_eq : (if sb then b else β) = β + mb)
    (hc_eq : (if sc then c else γ) = γ + mc) (j : ℕ) :
    X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc * semiclassicalJacobiPoly t a b c j =
      ∑ i ∈ range (j + ma + mb + mc + 1),
        C (semiclassicalConnectionMatrix sa sb sc t α β γ a b c i j) *
          semiclassicalJacobiPoly t α β γ i := by
  have hdeg : (X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc *
      semiclassicalJacobiPoly t a b c j).natDegree ≤ j + ma + mb + mc :=
    (natDegree_mul_le).trans (by
      have := natDegree_step_poly_le t ma mb mc
      have := natDegree_semiclassicalJacobiPoly_le t a b c j; omega)
  refine ((isPosOrthonormalOn_semiclassicalJacobiPoly ht hα hβ γ).poly_eq_sum_of_natDegree_le
    hdeg).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [polyInner_def, integral_semiclassicalJacobiMeasure ht.le, semiclassicalConnectionMatrix_def]
  congr 2; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [ha_eq, hb_eq, hc_eq]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, semiclassicalJacobiWeight_def]
  rw [Real.rpow_add hx.1, Real.rpow_natCast, Real.rpow_add (sub_pos.mpr hx.2), Real.rpow_natCast,
    Real.rpow_add (by linarith [hx.2] : 0 < t - x), Real.rpow_natCast]; ring

theorem X_mul_one_sub_X_mul_semiclassicalJacobiPoly {t c : ℝ} (ht : 1 < t) (j : ℕ) :
    X * (1 - X) * semiclassicalJacobiPoly t 1 1 c j = ∑ i ∈ range (j + 3),
      C (semiclassicalConnectionMatrix true true false t 0 0 c 1 1 c i j) *
        semiclassicalJacobiPoly t 0 0 c i := by
  simpa using poly_mul_semiclassicalJacobiPoly_eq_sum_connection (sa := true) (sb := true)
    (sc := false) ht (by norm_num) (by norm_num) 1 1 0 (by norm_num) (by norm_num) (by simp) j

theorem sub_X_mul_semiclassicalJacobiPoly_succ_c {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) (j : ℕ) :
    (C t - X) * semiclassicalJacobiPoly t a b (c + 1) j = ∑ i ∈ range (j + 2),
      C (semiclassicalConnectionMatrix false false false t a b (c + 1) a b c j i) *
        semiclassicalJacobiPoly t a b c i := by
  have h := poly_mul_semiclassicalJacobiPoly_eq_sum_connection (sa := true) (sb := true)
    (sc := true) (a := a) (b := b) (c := c + 1) (α := a) (β := b) (γ := c)
    ht ha hb 0 0 1 (by simp) (by simp) (by simp) j
  rw [pow_zero, pow_zero, one_mul, one_mul, pow_one, show j + 0 + 0 + 1 + 1 = j + 2 by omega] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hs := semiclassicalConnectionMatrix_symm true true true t a b c a b (c + 1) i j
  simp only [Bool.not_true] at hs; rw [hs]

/-- Parameter shift: decrements by `1` if `s = true`, increments by `1` if `s = false`. -/
@[expose] def semiclassicalShiftParam (s : Bool) (p : ℝ) : ℝ := if s then p - 1 else p + 1

theorem semiclassicalShiftParam_def (s : Bool) (p : ℝ) :
    semiclassicalShiftParam s p = if s then p - 1 else p + 1 := rfl

@[simp, grind =] theorem semiclassicalShiftParam_apply (s : Bool) (p : ℝ) :
    semiclassicalShiftParam s p = if s then p - 1 else p + 1 := rfl

theorem semiclassicalShiftParam_invol (s : Bool) (p : ℝ) :
    semiclassicalShiftParam (!s) (semiclassicalShiftParam s p) = p := by cases s <;> simp

/-- Unified differentiation polynomial operator `P ↦ D_σ P` for Boolean subset `(sa, sb, sc)`. -/
@[expose] def semiclassicalDiffPoly (sa sb sc : Bool) (t a b c : ℝ) (P : ℝ[X]) : ℝ[X] :=
  let fa : ℝ[X] := if sa then X else 1; let fb : ℝ[X] := if sb then 1 - X else 1
  let fc : ℝ[X] := if sc then C t - X else 1; let da : ℝ[X] := if sa then C a else 0
  let db : ℝ[X] := if sb then -C b else 0; let dc : ℝ[X] := if sc then -C c else 0
  (da * fb * fc + fa * db * fc + fa * fb * dc) * P + fa * fb * fc * P.derivative

theorem semiclassicalDiffPoly_def (sa sb sc : Bool) (t a b c : ℝ) (P : ℝ[X]) :
    semiclassicalDiffPoly sa sb sc t a b c P =
      ((if sa then C a else 0) * (if sb then 1 - X else 1) * (if sc then C t - X else 1) +
        (if sa then X else 1) * (if sb then -C b else 0) * (if sc then C t - X else 1) +
        (if sa then X else 1) * (if sb then 1 - X else 1) * (if sc then -C c else 0)) * P +
        (if sa then X else 1) * (if sb then 1 - X else 1) *
          (if sc then C t - X else 1) * P.derivative := rfl

theorem semiclassicalDiffPoly_false_false_false (t a b c : ℝ) (P : ℝ[X]) :
    semiclassicalDiffPoly false false false t a b c P = P.derivative := by
  simp [semiclassicalDiffPoly_def]

theorem semiclassicalDiffPoly_true_true_false_one_one (t c : ℝ) (P : ℝ[X]) :
    semiclassicalDiffPoly true true false t 1 1 c P = (X * (1 - X) * P).derivative := by
  simp only [semiclassicalDiffPoly_def, ↓reduceIte, Bool.false_eq_true, map_one, mul_one,
    mul_zero, add_zero, derivative_mul, derivative_X, one_mul, derivative_sub,
    derivative_one, zero_sub]

theorem semiclassicalDiffPoly_false_false_true (t a b c : ℝ) (P : ℝ[X]) :
    semiclassicalDiffPoly false false true t a b c P = -C c * P + (C t - X) * P.derivative := by
  simp [semiclassicalDiffPoly_def]

private lemma natDegree_bool_linear (s : Bool) (q : ℝ[X]) (hq : q.natDegree ≤ 1) :
    (if s then q else (1 : ℝ[X])).natDegree ≤ s.toNat := by cases s <;> simp [hq]

theorem natDegree_semiclassicalDiffPoly_le (sa sb sc : Bool) (t a b c : ℝ) (P : ℝ[X]) :
    (semiclassicalDiffPoly sa sb sc t a b c P).natDegree ≤
      P.natDegree + (sa.toNat + sb.toNat + sc.toNat) - 1 := by
  rw [semiclassicalDiffPoly_def]
  set fa : ℝ[X] := if sa then X else 1; set fb : ℝ[X] := if sb then 1 - X else 1
  set fc : ℝ[X] := if sc then C t - X else 1; set da : ℝ[X] := if sa then C a else 0
  set db : ℝ[X] := if sb then -C b else 0; set dc : ℝ[X] := if sc then -C c else 0
  have hfa : fa.natDegree ≤ sa.toNat := natDegree_bool_linear sa X (by simp)
  have hfb : fb.natDegree ≤ sb.toNat :=
    natDegree_bool_linear sb (1 - X) ((natDegree_sub_le _ _).trans (by simp))
  have hfc : fc.natDegree ≤ sc.toNat :=
    natDegree_bool_linear sc (C t - X) ((natDegree_sub_le _ _).trans (by simp))
  have hd_prod : (da * fb * fc + fa * db * fc + fa * fb * dc).natDegree ≤
      sa.toNat + sb.toNat + sc.toNat - 1 := by
    have ha0 : (da * fb * fc).natDegree ≤ sa.toNat + sb.toNat + sc.toNat - 1 := by
      cases sa; · simp [da]
      · have := natDegree_triple_le (C a) fb fc
        simp only [da, ↓reduceIte, natDegree_C, zero_add, Bool.toNat_true] at this ⊢; omega
    have hb0 : (fa * db * fc).natDegree ≤ sa.toNat + sb.toNat + sc.toNat - 1 := by
      cases sb; · simp [db]
      · have := natDegree_triple_le fa (-C b) fc
        simp only [db, ↓reduceIte, natDegree_neg, natDegree_C, add_zero, Bool.toNat_true] at this ⊢
        omega
    have hc0 : (fa * fb * dc).natDegree ≤ sa.toNat + sb.toNat + sc.toNat - 1 := by
      cases sc; · simp [dc]
      · have := natDegree_triple_le fa fb (-C c)
        simp only [dc, ↓reduceIte, natDegree_neg, natDegree_C, add_zero, Bool.toNat_true] at this ⊢
        omega
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ha0 hb0)) hc0)
  by_cases hcard : sa.toNat + sb.toNat + sc.toNat = 0
  · obtain ⟨rfl, rfl, rfl⟩ : sa = false ∧ sb = false ∧ sc = false := by
      cases sa <;> cases sb <;> cases sc <;> simp_all
    simp only [da, db, dc, fa, fb, fc, Bool.false_eq_true, ↓reduceIte, mul_one, zero_mul,
      add_zero, one_mul, Bool.toNat_false, zero_add]; exact natDegree_derivative_le P
  · by_cases hP0 : P.natDegree = 0
    · obtain ⟨r, rfl⟩ := natDegree_eq_zero.mp hP0
      simp only [derivative_C, mul_zero, add_zero]
      exact (natDegree_mul_le).trans (by simpa using hd_prod)
    · have hfff := natDegree_triple_le fa fb fc; have hPd := natDegree_derivative_le P
      have h1 := natDegree_mul_le (p := da * fb * fc + fa * db * fc + fa * fb * dc) (q := P)
      have h2 := natDegree_mul_le (p := fa * fb * fc) (q := P.derivative)
      exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))

/-- The Boolean-indexed differentiation matrix `(D^{t,(a',b',c')}_{σ,(a,b,c)})_{k, n}`. -/
@[expose] def semiclassicalDiffMatrix (sa sb sc : Bool) (t a b c : ℝ) (k n : ℕ) : ℝ :=
  polyInner (semiclassicalJacobiMeasure t (semiclassicalShiftParam sa a)
    (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c))
    (semiclassicalJacobiPoly t (semiclassicalShiftParam sa a)
      (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) k)
    (semiclassicalDiffPoly sa sb sc t a b c (semiclassicalJacobiPoly t a b c n))

theorem semiclassicalDiffMatrix_def (sa sb sc : Bool) (t a b c : ℝ) (k n : ℕ) :
    semiclassicalDiffMatrix sa sb sc t a b c k n = polyInner
      (semiclassicalJacobiMeasure t (semiclassicalShiftParam sa a)
        (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c))
      (semiclassicalJacobiPoly t (semiclassicalShiftParam sa a)
        (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) k)
      (semiclassicalDiffPoly sa sb sc t a b c (semiclassicalJacobiPoly t a b c n)) := rfl

/-- Polynomial expansion of `semiclassicalDiffPoly sa sb sc t a b c (Q_n^{t,(a,b,c)})`
in the shifted semiclassical Jacobi basis `{Q_k^{t,(a',b',c')}}`. -/
theorem semiclassicalDiffPoly_eq_sum (sa sb sc : Bool) {t a b : ℝ} (ht : 1 < t) (c : ℝ)
    (ha' : -1 < semiclassicalShiftParam sa a) (hb' : -1 < semiclassicalShiftParam sb b) (n : ℕ) :
    semiclassicalDiffPoly sa sb sc t a b c (semiclassicalJacobiPoly t a b c n) =
      ∑ k ∈ range (n + (sa.toNat + sb.toNat + sc.toNat) + 1),
        C (semiclassicalDiffMatrix sa sb sc t a b c k n) * semiclassicalJacobiPoly t
          (semiclassicalShiftParam sa a) (semiclassicalShiftParam sb b)
          (semiclassicalShiftParam sc c) k := by
  have hQ' := isPosOrthonormalOn_semiclassicalJacobiPoly ht ha' hb' (semiclassicalShiftParam sc c)
  have hdeg : (semiclassicalDiffPoly sa sb sc t a b c
      (semiclassicalJacobiPoly t a b c n)).natDegree ≤ n + (sa.toNat + sb.toNat + sc.toNat) := by
    have := natDegree_semiclassicalDiffPoly_le sa sb sc t a b c (semiclassicalJacobiPoly t a b c n)
    have := natDegree_semiclassicalJacobiPoly_le t a b c n; omega
  refine (hQ'.poly_eq_sum_of_natDegree_le hdeg).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [semiclassicalDiffMatrix_def, polyInner_comm]

private lemma rpow_if_eq_mul_shift {s : Bool} {p u : ℝ} (hu : u ≠ 0) :
    (if s then u ^ p else 1) =
      (if s then u else 1) * (if s then u ^ (semiclassicalShiftParam s p) else 1) := by
  cases s <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, semiclassicalShiftParam_apply]
  rw [Real.rpow_sub_one hu, mul_div_cancel₀ _ hu]

private lemma hasDerivAt_bool_sub_rpow (s : Bool) {r p x : ℝ} (hrx : r - x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ if s then (r - y) ^ p else 1)
      ((if s then -p else 0) * (if s then (r - x) ^ (semiclassicalShiftParam s p) else 1)) x := by
  cases s
  · simp [hasDerivAt_const]
  · simp only [↓reduceIte, semiclassicalShiftParam_apply]
    exact ((Real.hasDerivAt_rpow_const (Or.inl hrx)).comp x
      ((hasDerivAt_id x).const_sub r)).congr_deriv (by ring)

/-- Analytic `HasDerivAt` identity for `w_σ^{t,(a,b,c)} * P` on `(0, 1)`. -/
theorem hasDerivAt_semiclassicalPartialWeight_mul_eval (sa sb sc : Bool) {t : ℝ} (ht : 1 < t)
    (a b c : ℝ) (P : ℝ[X]) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ semiclassicalPartialWeight sa sb sc t a b c y * P.eval y)
      (semiclassicalPartialWeight sa sb sc t (semiclassicalShiftParam sa a)
        (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) x *
        (semiclassicalDiffPoly sa sb sc t a b c P).eval x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'; have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have htx : t - x ≠ 0 := by linarith [hx.2]
  have hxa : HasDerivAt (fun y : ℝ ↦ if sa then y ^ a else 1)
      ((if sa then a else 0) * (if sa then x ^ (semiclassicalShiftParam sa a) else 1)) x := by
    cases sa; · simp [hasDerivAt_const]
    · simpa using (Real.hasDerivAt_rpow_const (Or.inl hx0)).congr_deriv (by simp)
  refine (((hxa.mul (hasDerivAt_bool_sub_rpow sb h1x)).mul
    (hasDerivAt_bool_sub_rpow sc htx)).mul (P.hasDerivAt x)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  simp only [semiclassicalPartialWeight_apply, semiclassicalDiffPoly_def, eval_add, eval_mul]
  rw [rpow_if_eq_mul_shift (s := sa) (p := a) hx0, rpow_if_eq_mul_shift (s := sb) (p := b) h1x,
    rpow_if_eq_mul_shift (s := sc) (p := c) htx]
  have hc1 : (if sb then -b else (0 : ℝ)) = -(if sb then b else 0) := by cases sb <;> simp
  have hc2 : (if sc then -c else (0 : ℝ)) = -(if sc then c else 0) := by cases sc <;> simp
  simp only [apply_ite (eval x), eval_C, eval_X, eval_sub, eval_one, eval_neg, eval_zero]; ring

/-- Analytic `HasDerivAt` expansion of `(w_σ^{t,(a,b,c)} * Q_n^{t,(a,b,c)})'` on `(0, 1)`. -/
theorem hasDerivAt_semiclassicalPartialWeight_mul_poly (sa sb sc : Bool) {t a b : ℝ}
    (ht : 1 < t) (c : ℝ) (ha' : -1 < semiclassicalShiftParam sa a)
    (hb' : -1 < semiclassicalShiftParam sb b) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ semiclassicalPartialWeight sa sb sc t a b c y *
        (semiclassicalJacobiPoly t a b c n).eval y)
      (semiclassicalPartialWeight sa sb sc t (semiclassicalShiftParam sa a)
        (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) x *
        ∑ k ∈ range (n + (sa.toNat + sb.toNat + sc.toNat) + 1),
          semiclassicalDiffMatrix sa sb sc t a b c k n * (semiclassicalJacobiPoly t
            (semiclassicalShiftParam sa a) (semiclassicalShiftParam sb b)
            (semiclassicalShiftParam sc c) k).eval x) x := by
  have h := hasDerivAt_semiclassicalPartialWeight_mul_eval sa sb sc ht a b c
    (semiclassicalJacobiPoly t a b c n) hx
  rw [semiclassicalDiffPoly_eq_sum sa sb sc ht c ha' hb' n, eval_finsetSum] at h
  simpa only [eval_mul, eval_C] using h

end ConnectionAndDiffDefs

section ClassicalBridgeAndStepping

private lemma natDegree_two_mul_X_sub_one : (2 * X - (1 : ℝ[X])).natDegree = 1 := by
  have h : (2 * X - (1 : ℝ[X])) = C 2 * X - C 1 := by simp [← C_ofNat]
  rw [h, natDegree_sub_C, natDegree_C_mul two_ne_zero, natDegree_X]

private lemma leadingCoeff_two_mul_X_sub_one : (2 * X - (1 : ℝ[X])).leadingCoeff = 2 := by
  have h : (2 * X - (1 : ℝ[X])) = C 2 * X - C 1 := by simp [← C_ofNat]
  rw [leadingCoeff, natDegree_two_mul_X_sub_one, h, coeff_sub, coeff_C_mul, coeff_X_one,
    mul_one, coeff_C]; norm_num

private lemma jacobiNormSq_comm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiNormSq α β n = jacobiNormSq β α n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [jacobiNormSq_zero_eq hα hβ, jacobiNormSq_zero_eq hβ hα, ProbabilityTheory.beta_comm,
      add_comm α β]
  · rw [jacobiNormSq_eq hα hβ n (Or.inl hn), jacobiNormSq_eq hβ hα n (Or.inl hn)]; ring_nf

/-- For `c = 0`, `semiclassicalJacobiPoly t a b 0 n` is the affine-scaled classical orthonormal
Jacobi polynomial `2^((a+b+1)/2) * p_n^{(b,a)}(2x - 1)`. -/
theorem semiclassicalJacobiPoly_zero_right {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (n : ℕ) :
    semiclassicalJacobiPoly t a b 0 n =
      C ((2 : ℝ) ^ ((a + b + 1) / 2)) * (orthonormalJacobiPoly b a n).comp (2 * X - 1) := by
  let c₀ : ℝ := (2 : ℝ) ^ ((a + b + 1) / 2)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos two_pos _
  let P : ℕ → ℝ[X] := fun m ↦ C c₀ * (orthonormalJacobiPoly b a m).comp (2 * X - 1)
  have hP_pos : IsPosOrthonormalOn (semiclassicalJacobiMeasure t a b 0) P := by
    refine ⟨isOrthonormalPolySystem_iff.mpr ⟨fun m ↦ memLp_two_eval_of_hasFiniteMoments
        (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb 0).hasFiniteMoments (P m),
      fun m k ↦ ?_⟩, fun m ↦ ?_⟩
    · rw [polyInner_def, integral_semiclassicalJacobiMeasure ht.le]
      have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
        (f := fun y : ℝ ↦ jacobiWeight b a y *
          (orthonormalJacobiPoly b a m).eval y * (orthonormalJacobiPoly b a k).eval y) 2 1
      rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul,
        integral_orthonormalJacobiPoly_mul_intervalIntegral hb ha m k,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul] at hsub
      rw [← hsub]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have h2a : (1 + (2 * x - 1)) ^ a = (2 : ℝ) ^ a * x ^ a := by
        rw [show 1 + (2 * x - 1) = 2 * x by ring, Real.mul_rpow (by norm_num) hx.1.le]
      have h2b : (1 - (2 * x - 1)) ^ b = (2 : ℝ) ^ b * (1 - x) ^ b := by
        rw [show 1 - (2 * x - 1) = 2 * (1 - x) by ring,
          Real.mul_rpow (by norm_num) (sub_pos.mpr hx.2).le]
      have hc₀_sq : c₀ * c₀ = (2 : ℝ) ^ (a + b + 1) := by
        dsimp only [c₀]; rw [← Real.rpow_add two_pos]; ring_nf
      have h2pow : (2 : ℝ) * ((2 : ℝ) ^ b * (2 : ℝ) ^ a) = (2 : ℝ) ^ (a + b + 1) := by
        rw [← Real.rpow_add two_pos, Real.rpow_add_one two_pos.ne', add_comm b a]; ring
      simp only [P, eval_mul, eval_C, eval_comp, eval_sub, eval_ofNat, eval_X, eval_one,
        semiclassicalJacobiWeight_def, Real.rpow_zero, mul_one, jacobiWeight_def, h2a, h2b]
      linear_combination (eval (2 * x - 1) (orthonormalJacobiPoly b a m) *
        eval (2 * x - 1) (orthonormalJacobiPoly b a k) * x ^ a * (1 - x) ^ b) * (hc₀_sq - h2pow)
    · have hnd := natDegree_orthonormalJacobiPoly hb ha m
      refine ⟨by dsimp only [P]; rw [natDegree_C_mul hc₀.ne', natDegree_comp, hnd,
        natDegree_two_mul_X_sub_one, mul_one], ?_⟩
      dsimp only [P]; rw [leadingCoeff, natDegree_C_mul hc₀.ne', coeff_C_mul, ← leadingCoeff,
        leadingCoeff_comp (by rw [natDegree_two_mul_X_sub_one]; exact one_ne_zero),
        leadingCoeff_two_mul_X_sub_one, hnd]
      exact mul_pos hc₀ (mul_pos (leadingCoeff_orthonormalJacobiPoly_pos hb ha m) (by positivity))
  exact congrArg (fun f ↦ f n) (eq_of_isPosOrthonormalOn_semiclassicalJacobi ht ha hb 0 hP_pos).symm

/-- Reflected `c = 0` bridge:
`semiclassicalJacobiPoly t a b 0 n = (-1)^n * 2^((a+b+1)/2) * p_n^{(a,b)}(1 - 2x)`. -/
theorem semiclassicalJacobiPoly_zero_right_reflect {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (n : ℕ) :
    semiclassicalJacobiPoly t a b 0 n =
      C ((-1 : ℝ) ^ n * (2 : ℝ) ^ ((a + b + 1) / 2)) *
        (orthonormalJacobiPoly a b n).comp (1 - 2 * X) := by
  rw [semiclassicalJacobiPoly_zero_right ht ha hb n]
  have href : (orthonormalJacobiPoly b a n).comp (-X) =
      C ((-1 : ℝ) ^ n) * orthonormalJacobiPoly a b n := by
    rw [orthonormalJacobiPoly_def, orthonormalJacobiPoly_def, mul_comp, C_comp,
      jacobiPoly_comp_neg_X, jacobiNormSq_comm hb ha n]
    simp only [map_pow, map_neg, map_one]; ring
  have hcomp := congrArg (fun p : ℝ[X] ↦ C ((2 : ℝ) ^ ((a + b + 1) / 2)) * p.comp (1 - 2 * X))
    href
  rwa [comp_assoc, show (-X : ℝ[X]).comp (1 - 2 * X) = 2 * X - 1 by simp, mul_comp, C_comp,
    ← mul_assoc, ← map_mul, mul_comm ((2 : ℝ) ^ ((a + b + 1) / 2))] at hcomp

theorem derivative_semiclassicalJacobiPoly_zero_right_zero {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) : (semiclassicalJacobiPoly t a b 0 0).derivative = 0 := by
  rw [semiclassicalJacobiPoly_zero_right ht ha hb 0, orthonormalJacobiPoly_zero, C_comp,
    ← map_mul, derivative_C]

private lemma jacobiNormSq_step_ratio {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (n : ℕ) :
    jacobiNormSq (b + 1) (a + 1) n / jacobiNormSq b a (n + 1) =
      4 * ((n : ℝ) + 1) / ((n : ℝ) + a + b + 2) := by
  have h1 := jacobiNormSq_eq hb ha (n + 1) (Or.inl (Nat.succ_ne_zero n))
  have h0 : jacobiNormSq (b + 1) (a + 1) n = 2 ^ (a + b + 3) / (2 * (n : ℝ) + a + b + 3) *
      (Real.Gamma ((n : ℝ) + b + 2) * Real.Gamma ((n : ℝ) + a + 2) /
        (Real.Gamma ((n : ℝ) + a + b + 3) * (n ! : ℝ))) := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [jacobiNormSq_zero_eq (by linarith) (by linarith), ProbabilityTheory.beta,
        show (b + 1) + (a + 1) + 1 = a + b + 3 by ring, show (b + 1) + 1 = b + 2 by ring,
        show (a + 1) + 1 = a + 2 by ring, show b + 2 + (a + 2) = (a + b + 3) + 1 by ring,
        Real.Gamma_add_one (by linarith)]
      simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
      field_simp [(by linarith : a + b + 3 ≠ 0)]
    · rw [jacobiNormSq_eq (by linarith) (by linarith) n (Or.inl hn),
        show (b + 1) + (a + 1) + 1 = a + b + 3 by ring,
        show 2 * (n : ℝ) + (b + 1) + (a + 1) + 1 = 2 * (n : ℝ) + a + b + 3 by ring,
        show (n : ℝ) + (b + 1) + 1 = (n : ℝ) + b + 2 by ring,
        show (n : ℝ) + (a + 1) + 1 = (n : ℝ) + a + 2 by ring,
        show (n : ℝ) + (b + 1) + (a + 1) + 1 = (n : ℝ) + a + b + 3 by ring]
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [h0, h1, show (n : ℝ) + a + b + 3 = ((n : ℝ) + a + b + 2) + 1 by ring,
    Real.Gamma_add_one (by linarith), Nat.factorial_succ,
    show a + b + 3 = (a + b + 1) + 2 by ring, Real.rpow_add two_pos]
  push_cast
  rw [show b + a + 1 = a + b + 1 by ring,
    show 2 * ((n : ℝ) + 1) + b + a + 1 = 2 * (n : ℝ) + a + b + 3 by ring,
    show (n : ℝ) + 1 + b + 1 = (n : ℝ) + b + 2 by ring,
    show (n : ℝ) + 1 + a + 1 = (n : ℝ) + a + 2 by ring,
    show (n : ℝ) + 1 + b + a + 1 = (n : ℝ) + a + b + 2 by ring]
  field_simp [(by linarith : (n : ℝ) + a + b + 2 ≠ 0), (by linarith : 2 * (n : ℝ) + a + b + 3 ≠ 0),
    (Real.rpow_pos_of_pos two_pos (a + b + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + b + 2)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + a + 2)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + a + b + 2)).ne',
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero), (by linarith : (n : ℝ) + 1 ≠ 0)]; ring

/-- Derivative formula at `c = 0`:
`(Q_{n+1}^{t,(a,b,0)})' = sqrt((n + 1) * (n + a + b + 2)) * Q_n^{t,(a+1,b+1,0)}`. -/
theorem derivative_semiclassicalJacobiPoly_zero_right {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (n : ℕ) :
    (semiclassicalJacobiPoly t a b 0 (n + 1)).derivative =
      C (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + a + b + 2))) *
        semiclassicalJacobiPoly t (a + 1) (b + 1) 0 n := by
  have hd2 : (2 * X - (1 : ℝ[X])).derivative = C 2 := by
    rw [show (2 * X - (1 : ℝ[X])) = C 2 * X - C 1 by simp [← C_ofNat], derivative_sub,
      derivative_C_mul, derivative_X, derivative_C, mul_one, sub_zero]
  rw [semiclassicalJacobiPoly_zero_right ht ha hb (n + 1),
    semiclassicalJacobiPoly_zero_right ht (by linarith) (by linarith) n, derivative_C_mul,
    derivative_comp, hd2, orthonormalJacobiPoly_def, derivative_C_mul,
    derivative_jacobiPoly_succ ℝ b a n, mul_comp, mul_comp, C_comp, C_comp,
    orthonormalJacobiPoly_def, mul_comp, C_comp]
  have hlhs : C ((2 : ℝ) ^ ((a + b + 1) / 2)) * (C 2 * (C (Real.sqrt (jacobiNormSq b a (n + 1)))⁻¹ *
        (C (((n : ℝ) + b + a + 2) / 2) * (jacobiPoly ℝ (b + 1) (a + 1) n).comp (2 * X - 1)))) =
      C ((2 : ℝ) ^ ((a + b + 1) / 2) * 2 * ((Real.sqrt (jacobiNormSq b a (n + 1)))⁻¹ *
        (((n : ℝ) + a + b + 2) / 2))) * (jacobiPoly ℝ (b + 1) (a + 1) n).comp (2 * X - 1) := by
    rw [show (n : ℝ) + b + a + 2 = (n : ℝ) + a + b + 2 by ring]; simp only [map_mul]; ring
  have hrhs : C (Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + a + b + 2))) *
        (C ((2 : ℝ) ^ ((a + 1 + (b + 1) + 1) / 2)) *
          (C (Real.sqrt (jacobiNormSq (b + 1) (a + 1) n))⁻¹ *
            (jacobiPoly ℝ (b + 1) (a + 1) n).comp (2 * X - 1))) =
      C ((2 : ℝ) ^ ((a + 1 + (b + 1) + 1) / 2) * (Real.sqrt (jacobiNormSq (b + 1) (a + 1) n))⁻¹ *
        Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + a + b + 2))) *
        (jacobiPoly ℝ (b + 1) (a + 1) n).comp (2 * X - 1) := by simp only [map_mul]; ring
  rw [hlhs, hrhs]; congr 2
  have hsq_pos : 0 < jacobiNormSq b a (n + 1) := jacobiNormSq_pos hb ha (n + 1)
  have hsq_pos' : 0 < jacobiNormSq (b + 1) (a + 1) n :=
    jacobiNormSq_pos (by linarith) (by linarith) n
  have h2pow : (2 : ℝ) ^ ((a + 1 + (b + 1) + 1) / 2) = (2 : ℝ) ^ ((a + b + 1) / 2) * 2 := by
    rw [show (a + 1 + (b + 1) + 1) / 2 = (a + b + 1) / 2 + 1 by ring,
      Real.rpow_add two_pos, Real.rpow_one]
  have hsqrt_eq : Real.sqrt (jacobiNormSq (b + 1) (a + 1) n) /
      Real.sqrt (jacobiNormSq b a (n + 1)) * (((n : ℝ) + a + b + 2) / 2) =
      Real.sqrt (((n : ℝ) + 1) * ((n : ℝ) + a + b + 2)) := by
    rw [← Real.sqrt_div hsq_pos'.le, jacobiNormSq_step_ratio ha hb n]
    rw [← Real.sqrt_sq (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 ≤ ((n : ℝ) + a + b + 2) / 2),
      ← Real.sqrt_mul (div_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
    congr 1; field_simp [(by linarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) + a + b + 2 ≠ 0)]; ring
  rw [h2pow, ← hsqrt_eq]
  field_simp [(Real.sqrt_pos.mpr hsq_pos).ne', (Real.sqrt_pos.mpr hsq_pos').ne']

/-- Exact single-superdiagonal formula for `D^{t,(a+1,b+1,0)}_{(a,b,0)}`. -/
theorem polyInner_semiclassicalJacobiPoly_derivative_zero_right {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (k n : ℕ) :
    polyInner (semiclassicalJacobiMeasure t (a + 1) (b + 1) 0)
        (semiclassicalJacobiPoly t (a + 1) (b + 1) 0 k)
        (semiclassicalJacobiPoly t a b 0 n).derivative =
      if n = k + 1 then Real.sqrt ((n : ℝ) * ((n : ℝ) + a + b + 1)) else 0 := by
  have hQ := isPosOrthonormalOn_semiclassicalJacobiPoly ht (by linarith : -1 < a + 1)
    (by linarith : -1 < b + 1) 0
  cases n with
  | zero =>
    rw [derivative_semiclassicalJacobiPoly_zero_right_zero ht ha hb, polyInner_zero_right]; simp
  | succ m =>
    rw [derivative_semiclassicalJacobiPoly_zero_right ht ha hb m, polyInner_C_mul_right,
      hQ.polyInner_eq k m]
    split_ifs with heq hkm <;> [(subst heq; simp only [Nat.cast_add, Nat.cast_one]; ring_nf);
      omega; omega; simp]

/-- Exact formula for `semiclassicalDiffMatrix false false false t a b 0 k n`
(`D^{t,(a+1,b+1,1)}_{(a,b,0)}`). -/
theorem semiclassicalDiffMatrix_false_false_false_zero_right {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (k n : ℕ) :
    semiclassicalDiffMatrix false false false t a b 0 k n =
      if n = 0 then 0 else Real.sqrt ((n : ℝ) * ((n : ℝ) + a + b + 1)) *
        semiclassicalConnectionMatrix false false false
          t (a + 1) (b + 1) 1 (a + 1) (b + 1) 0 k (n - 1) := by
  rw [semiclassicalDiffMatrix_def, semiclassicalDiffPoly_false_false_false]
  simp only [semiclassicalShiftParam_apply, Bool.false_eq_true, ↓reduceIte, zero_add]
  cases n with
  | zero =>
    rw [derivative_semiclassicalJacobiPoly_zero_right_zero ht ha hb, polyInner_zero_right]; simp
  | succ m =>
    rw [derivative_semiclassicalJacobiPoly_zero_right ht ha hb m, polyInner_C_mul_right,
      polyInner_def, integral_semiclassicalJacobiMeasure ht.le, semiclassicalConnectionMatrix_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Bool.false_eq_true,
      Nat.cast_add, Nat.cast_one]
    rw [show ((m : ℝ) + 1) * ((m : ℝ) + a + b + 2) =
      ((m : ℝ) + 1) * ((m : ℝ) + 1 + a + b + 1) by ring]

section CholeskyAndQRStepping

private lemma aem_nonneg_step_weight {t : ℝ} (ht : 1 < t) (a b c da db dc : ℝ) :
    AEMeasurable (fun x : ℝ ↦ x ^ da * (1 - x) ^ db * (t - x) ^ dc)
        (semiclassicalJacobiMeasure t a b c) ∧
      ∀ᵐ x ∂(semiclassicalJacobiMeasure t a b c),
        0 ≤ x ^ da * (1 - x) ^ db * (t - x) ^ dc :=
  ⟨(((continuous_id.measurable.pow_const _).mul
      ((continuous_const.sub continuous_id).measurable.pow_const _)).mul
      ((continuous_const.sub continuous_id).measurable.pow_const _)).aemeasurable,
   (ae_mem_Ioo_semiclassicalJacobiMeasure t a b c).mono fun _ hx ↦
     (semiclassicalJacobiWeight_pos ht da db dc hx).le⟩

private lemma isPosOrthonormalOn_withDensity_step {t : ℝ} (ht : 1 < t)
    (a b c da db dc : ℝ) (hda : -1 < a + da) (hdb : -1 < b + db) :
    IsPosOrthonormalOn ((semiclassicalJacobiMeasure t a b c).withDensity
        fun x ↦ ENNReal.ofReal (x ^ da * (1 - x) ^ db * (t - x) ^ dc))
      (semiclassicalJacobiPoly t (a + da) (b + db) (c + dc)) := by
  rw [semiclassicalJacobiMeasure_withDensity_eq ht a b c da db dc]
  exact isPosOrthonormalOn_semiclassicalJacobiPoly ht hda hdb (c + dc)

private lemma poly_step_ae_eq {t : ℝ} (a b c : ℝ) (ma mb mc : ℕ) :
    ∀ᵐ x ∂(semiclassicalJacobiMeasure t a b c),
      x ^ (ma : ℝ) * (1 - x) ^ (mb : ℝ) * (t - x) ^ (mc : ℝ) =
        (X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc).eval x :=
  (ae_mem_Ioo_semiclassicalJacobiMeasure t a b c).mono fun _ _ ↦ by simp [Real.rpow_natCast]

private lemma matrix_connection_eq_op {t : ℝ} (ht : 1 < t) (a b c : ℝ) (ma mb mc : ℕ) (N : ℕ) :
    (Matrix.of fun p q : Fin N ↦ semiclassicalConnectionMatrix false false false t
      (a + ma) (b + mb) (c + mc) a b c p.val q.val) =
    Matrix.of fun p q : Fin N ↦ opConnectionMatrix (semiclassicalJacobiMeasure t a b c)
      (semiclassicalJacobiPoly t a b c) (semiclassicalJacobiPoly t (a + ma) (b + mb) (c + mc))
      (fun x ↦ x ^ (ma : ℝ) * (1 - x) ^ (mb : ℝ) * (t - x) ^ (mc : ℝ)) p.val q.val := by
  ext p q; simp only [Matrix.of_apply, semiclassicalConnectionMatrix_eq_opConnectionMatrix ht,
    add_sub_cancel_left]

/-- Upper triangularity of `semiclassicalConnectionMatrix false false false` (`R_{i,j} = 0` for
`j < i`). -/
theorem semiclassicalConnectionMatrix_eq_zero_of_lt {t α β γ a b c : ℝ} (ht : 1 < t)
    (hα : -1 < α) (hβ : -1 < β) (ha : -1 < a) (hb : -1 < b) {i j : ℕ} (hij : j < i) :
    semiclassicalConnectionMatrix false false false t α β γ a b c i j = 0 := by
  rw [semiclassicalConnectionMatrix_eq_opConnectionMatrix ht]
  obtain ⟨hm, hnn⟩ := aem_nonneg_step_weight ht a b c (α - a) (β - b) (γ - c)
  have hQ := isPosOrthonormalOn_withDensity_step ht a b c (α - a) (β - b) (γ - c)
    (by linarith) (by linarith)
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at hQ
  exact opConnectionMatrix_eq_zero_of_lt hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c) hQ hij

/-- Strict positivity of diagonal entries of `semiclassicalConnectionMatrix false false false`. -/
theorem semiclassicalConnectionMatrix_diag_pos {t α β γ a b c : ℝ} (ht : 1 < t)
    (hα : -1 < α) (hβ : -1 < β) (ha : -1 < a) (hb : -1 < b) (i : ℕ) :
    0 < semiclassicalConnectionMatrix false false false t α β γ a b c i i := by
  rw [semiclassicalConnectionMatrix_eq_opConnectionMatrix ht]
  obtain ⟨hm, hnn⟩ := aem_nonneg_step_weight ht a b c (α - a) (β - b) (γ - c)
  have hQ := isPosOrthonormalOn_withDensity_step ht a b c (α - a) (β - b) (γ - c)
    (by linarith) (by linarith)
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at hQ
  exact opConnectionMatrix_diag_pos hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c) hQ i

/-- Upper bandwidth `ma + mb + mc` of the Cholesky connection matrix
`R^{t,(a+ma,b+mb,c+mc)}_{(a,b,c)}`. -/
theorem semiclassicalConnectionMatrix_eq_zero_of_add_lt {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (ma mb mc : ℕ) {i j : ℕ} (hij : i + (ma + mb + mc) < j) :
    semiclassicalConnectionMatrix false false false t
      (a + ma) (b + mb) (c + mc) a b c i j = 0 := by
  rw [semiclassicalConnectionMatrix_eq_opConnectionMatrix ht, add_sub_cancel_left,
    add_sub_cancel_left, add_sub_cancel_left]
  exact opConnectionMatrix_eq_zero_of_natDegree_add_lt
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (isPosOrthonormalOn_withDensity_step ht a b c ma mb mc (by linarith) (by linarith))
    (X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc) (poly_step_ae_eq a b c ma mb mc)
    (lt_of_le_of_lt (Nat.add_le_add_left (natDegree_step_poly_le t ma mb mc) i) hij)

/-- Cholesky factorization `(R_Nᵀ R_N)_{i, j} = (X^{ma} (1 - X)^{mb} (tI - X)^{mc})_{i, j}`. -/
theorem semiclassicalConnectionMatrix_cholesky_matrix {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (ma mb mc : ℕ) {N : ℕ} (i j : Fin N) :
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p q ↦
      semiclassicalConnectionMatrix false false false t (a + ma) (b + mb) (c + mc) a b c p.val q.val
    (Rᵀ * R) i j = opJacobiPoly (semiclassicalJacobiMeasure t a b c)
      (semiclassicalJacobiPoly t a b c) (X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc) i.val j.val := by
  intro R; obtain ⟨hm, hnn⟩ := aem_nonneg_step_weight ht a b c ma mb mc
  rw [show R = _ from matrix_connection_eq_op ht a b c ma mb mc N]
  exact opConnectionMatrix_cholesky_poly_eq hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (isPosOrthonormalOn_withDensity_step ht a b c ma mb mc (by linarith) (by linarith))
    (X ^ ma * (1 - X) ^ mb * (C t - X) ^ mc) (poly_step_ae_eq a b c ma mb mc) i j

/-- Jacobi intertwining `R X_{t,(a,b,c)} = X_{t,(a+ma,b+mb,c+mc)} R` entrywise. -/
theorem semiclassicalConnectionMatrix_mul_jacobiMatrix_eq {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (ma mb mc i j : ℕ) :
    ∑ k ∈ range (j + 2), semiclassicalConnectionMatrix false false false t
          (a + ma) (b + mb) (c + mc) a b c i k * semiclassicalJacobiMatrix t a b c k j =
      ∑ k ∈ range (min (i + 1) j + 1), semiclassicalJacobiMatrix t (a + ma) (b + mb) (c + mc) i k *
          semiclassicalConnectionMatrix false false false t
            (a + ma) (b + mb) (c + mc) a b c k j := by
  obtain ⟨hm, hnn⟩ := aem_nonneg_step_weight ht a b c ma mb mc
  have h := opConnectionMatrix_mul_opJacobiMatrix_eq hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (isPosOrthonormalOn_withDensity_step ht a b c ma mb mc (by linarith) (by linarith)) i j
  have hμ := semiclassicalJacobiMeasure_withDensity_eq ht a b c ma mb mc
  simp_rw [semiclassicalConnectionMatrix_eq_opConnectionMatrix ht, add_sub_cancel_left,
    semiclassicalJacobiMatrix_def, hμ] at h ⊢; exact h

/-- Finite-block Cholesky Jacobi similarity `(R_N X_N R_N⁻¹)_{i,j} = X'_{i,j}` for `j + 1 < N`. -/
theorem semiclassicalConnectionMatrix_similarity_matrix {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (ma mb mc : ℕ) {N : ℕ} (i j : Fin N) (hj : j.val + 1 < N) :
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p q ↦
      semiclassicalConnectionMatrix false false false t (a + ma) (b + mb) (c + mc) a b c p.val q.val
    let XN : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun p q ↦ semiclassicalJacobiMatrix t a b c p.val q.val
    (R * XN * R⁻¹) i j = semiclassicalJacobiMatrix t (a + ma) (b + mb) (c + mc) i.val j.val := by
  intro R XN; obtain ⟨hm, hnn⟩ := aem_nonneg_step_weight ht a b c ma mb mc
  rw [show R = _ from matrix_connection_eq_op ht a b c ma mb mc N]
  have h := opConnectionMatrix_similarity_matrix hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (isPosOrthonormalOn_withDensity_step ht a b c ma mb mc (by linarith) (by linarith)) i j hj
  have hμ := semiclassicalJacobiMeasure_withDensity_eq ht a b c ma mb mc
  dsimp only [XN]; simpa only [semiclassicalJacobiMatrix_def, hμ] using h

/-- QR orthogonal factor matrix `Q` for `c ↦ c + 2` with multiplier `s = C t - X`. -/
@[expose] def semiclassicalQRMatrix (t a b c : ℝ) (i j : ℕ) : ℝ :=
  opQRMatrix (semiclassicalJacobiMeasure t a b c) (semiclassicalJacobiPoly t a b c)
    (semiclassicalJacobiPoly t a b (c + 2)) (C t - X) i j

theorem semiclassicalQRMatrix_def (t a b c : ℝ) (i j : ℕ) :
    semiclassicalQRMatrix t a b c i j = opQRMatrix (semiclassicalJacobiMeasure t a b c)
      (semiclassicalJacobiPoly t a b c) (semiclassicalJacobiPoly t a b (c + 2)) (C t - X) i j := rfl

private lemma qr_step_hypotheses {t : ℝ} (ht : 1 < t) (a b c : ℝ) :
    let μ := semiclassicalJacobiMeasure t a b c
    let w : ℝ → ℝ := fun x ↦ x ^ (0 : ℝ) * (1 - x) ^ (0 : ℝ) * (t - x) ^ (2 : ℝ)
    AEMeasurable w μ ∧ (∀ᵐ x ∂μ, 0 ≤ w x) ∧ (∀ᵐ x ∂μ, w x = ((C t - X).eval x) ^ 2) ∧
      μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) = semiclassicalJacobiMeasure t a b (c + 2) := by
  obtain ⟨hm, hnn⟩ := aem_nonneg_step_weight ht a b c 0 0 2
  have hμ := semiclassicalJacobiMeasure_withDensity_eq ht a b c 0 0 2
  rw [add_zero, add_zero] at hμ
  exact ⟨hm, hnn, (ae_mem_Ioo_semiclassicalJacobiMeasure t a b c).mono fun x _ ↦ by
    simp [Real.rpow_zero], hμ⟩

private lemma natDegree_C_sub_X (t : ℝ) : (C t - X : ℝ[X]).natDegree = 1 := by
  have hle : (C t - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hc : (C t - X : ℝ[X]).coeff 1 = -1 := by simp
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; norm_num))

/-- Lower bandwidth `1` of the QR factor `Q`: `Q_{i, j} = 0` for `j + 1 < i`. -/
theorem semiclassicalQRMatrix_eq_zero_of_succ_lt {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) {i j : ℕ} (hij : j + 1 < i) : semiclassicalQRMatrix t a b c i j = 0 := by
  obtain ⟨_, _, _, hμ⟩ := qr_step_hypotheses ht a b c
  exact opQRMatrix_eq_zero_of_add_lt (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (hμ ▸ isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (c + 2))
    (by rw [natDegree_C_sub_X]; exact hij)

/-- Basis lowering `(C t - X) * Q_j^{t,(a,b,c+2)} = ∑_{i ≤ j+1} Q_{i,j} Q_i^{t,(a,b,c)}`. -/
theorem sub_X_mul_semiclassicalJacobiPoly_add_two {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) (j : ℕ) :
    (C t - X) * semiclassicalJacobiPoly t a b (c + 2) j = ∑ i ∈ range (j + 2),
      C (semiclassicalQRMatrix t a b c i j) * semiclassicalJacobiPoly t a b c i := by
  obtain ⟨_, _, _, hμ⟩ := qr_step_hypotheses ht a b c
  have hqr := poly_mul_eq_sum_opQRMatrix (s := C t - X)
    (w := fun x ↦ x ^ (0 : ℝ) * (1 - x) ^ (0 : ℝ) * (t - x) ^ (2 : ℝ))
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (hμ ▸ isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (c + 2)) j
  simpa only [natDegree_C_sub_X, semiclassicalQRMatrix_def] using hqr

theorem semiclassicalQRMatrix_mul_connectionMatrix_matrix {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) {N : ℕ} (i j : Fin N) :
    let QN : Matrix (Fin N) (Fin N) ℝ :=
        Matrix.of fun p q ↦ semiclassicalQRMatrix t a b c p.val q.val
    let RN : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p q ↦
      semiclassicalConnectionMatrix false false false t a b (c + 2) a b c p.val q.val
    let XN : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun p q ↦ semiclassicalJacobiMatrix t a b c p.val q.val
    (QN * RN) i j = (t • (1 : Matrix (Fin N) (Fin N) ℝ) - XN) i j := by
  intro QN RN XN; obtain ⟨hm, hnn, _, hμ⟩ := qr_step_hypotheses ht a b c
  have hRN : RN = Matrix.of fun p q : Fin N ↦
      opConnectionMatrix (semiclassicalJacobiMeasure t a b c) (semiclassicalJacobiPoly t a b c)
        (semiclassicalJacobiPoly t a b (c + 2))
        (fun x ↦ x ^ (0 : ℝ) * (1 - x) ^ (0 : ℝ) * (t - x) ^ (2 : ℝ)) p.val q.val := by
    ext p q; simp only [RN, Matrix.of_apply,
      semiclassicalConnectionMatrix_eq_opConnectionMatrix ht, sub_self, show c + 2 - c = 2 by ring]
  have hqr := opQRMatrix_mul_opConnectionMatrix_matrix hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (hμ ▸ isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (c + 2)) (s := C t - X) i j
  have haev := aeval_opJacobiMatrix_apply_of_natDegree_le_one
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c) (natDegree_C_sub_X t).le i.isLt j.isLt
  rw [show QN = Matrix.of fun p q : Fin N ↦ opQRMatrix (semiclassicalJacobiMeasure t a b c)
      (semiclassicalJacobiPoly t a b c) (semiclassicalJacobiPoly t a b (c + 2))
      (C t - X) p.val q.val from rfl, hRN, hqr, ← haev]
  change (Polynomial.aeval XN (C t - X)) i j = (t • (1 : Matrix (Fin N) (Fin N) ℝ) - XN) i j
  simp [Algebra.algebraMap_eq_smul_one]

/-- Column orthonormality `Qᵀ Q = I` of the QR factor `Q`. -/
theorem semiclassicalQRMatrix_hasSum_transpose_mul_self {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (i j : ℕ) :
    HasSum (fun k : ℕ ↦ semiclassicalQRMatrix t a b c k i * semiclassicalQRMatrix t a b c k j)
      (if i = j then 1 else 0) := by
  obtain ⟨hm, hnn, hwsq, hμ⟩ := qr_step_hypotheses ht a b c
  exact opQRMatrix_hasSum_transpose_mul_self hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (hμ ▸ isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (c + 2)) hwsq i j

/-- Row orthonormality `Q Qᵀ = I` of the QR factor `Q`. -/
theorem semiclassicalQRMatrix_hasSum_mul_transpose {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (i k : ℕ) :
    HasSum (fun j : ℕ ↦ semiclassicalQRMatrix t a b c i j * semiclassicalQRMatrix t a b c k j)
      (if i = k then 1 else 0) := by
  obtain ⟨hm, hnn, hwsq, hμ⟩ := qr_step_hypotheses ht a b c
  have hne : (C t - X : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0; simp at hc
  exact opQRMatrix_hasSum_mul_transpose hm hnn
    (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
    (hμ ▸ isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (c + 2)) hwsq
    ⟨1, one_pos, integrable_exp_mul_abs_semiclassicalJacobiMeasure ht ha hb c 1⟩
    (semiclassicalJacobiMeasure_eval_eq_zero t a b c hne) i k

/-- QR Jacobi conjugation `X_{t,(a,b,c+2)} = Qᵀ X_{t,(a,b,c)} Q`. -/
theorem semiclassicalJacobiMatrix_add_two_eq_qr_conj {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (i j : ℕ) :
    semiclassicalJacobiMatrix t a b (c + 2) i j = ∑ k ∈ range (i + 2), ∑ l ∈ range (j + 2),
      semiclassicalQRMatrix t a b c k i * semiclassicalJacobiMatrix t a b c k l *
        semiclassicalQRMatrix t a b c l j := by
  obtain ⟨hm, hnn, hwsq, hμ⟩ := qr_step_hypotheses ht a b c
  simpa only [semiclassicalJacobiMatrix_def, semiclassicalQRMatrix_def, hμ, natDegree_C_sub_X]
    using opJacobiMatrix_eq_opQRMatrix_conj hm hnn
      (isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb c)
      (hμ ▸ isPosOrthonormalOn_semiclassicalJacobiPoly ht ha hb (c + 2)) (C t - X) hwsq i j

/-- Iterated `p`-step QR factor product `Q_c Q_{c+2} ⋯ Q_{c+2p-2}` mapping `Fin N → Fin (N + p)`. -/
@[expose] def semiclassicalQRChain (t a b c : ℝ) (N : ℕ) : (p : ℕ) → Matrix (Fin (N + p)) (Fin N) ℝ
  | 0 => 1
  | p + 1 => (Matrix.of fun (i : Fin (N + p + 1)) (j : Fin (N + p)) ↦
      semiclassicalQRMatrix t a b c i.val j.val) * semiclassicalQRChain t a b (c + 2) N p

@[simp, grind =] theorem semiclassicalQRChain_zero (t a b c : ℝ) (N : ℕ) :
    semiclassicalQRChain t a b c N 0 = 1 := rfl

@[simp, grind =] theorem semiclassicalQRChain_succ (t a b c : ℝ) (N p : ℕ) :
    semiclassicalQRChain t a b c N (p + 1) =
      (Matrix.of fun (i : Fin (N + p + 1)) (j : Fin (N + p)) ↦
        semiclassicalQRMatrix t a b c i.val j.val) * semiclassicalQRChain t a b (c + 2) N p := rfl

/-- Iterated `p`-step QR synthesis identity:
`(t - x)^p ∑_{j < N} f_j Q_j^{t,(a,b,c+2p)}(x) = ∑_{i < N+p} (Q_chain *ᵥ f)_i Q_i^{t,(a,b,c)}(x)`.
-/
theorem semiclassicalQRChain_synthesis {t a b : ℝ} (ht : 1 < t) (ha : -1 < a) (hb : -1 < b)
    (c : ℝ) (N p : ℕ) (f : Fin N → ℝ) (x : ℝ) :
    (t - x) ^ p * ∑ j : Fin N, f j * (semiclassicalJacobiPoly t a b (c + 2 * p) j.val).eval x =
      ∑ i : Fin (N + p), (semiclassicalQRChain t a b c N p *ᵥ f) i *
        (semiclassicalJacobiPoly t a b c i.val).eval x := by
  induction p generalizing c with
  | zero => simp [Matrix.one_mulVec]
  | succ p ih =>
    have hmul : (t - x) ^ (p + 1) *
        ∑ j : Fin N, f j * (semiclassicalJacobiPoly t a b (c + 2 * ↑(p + 1)) j.val).eval x =
        (t - x) * ((t - x) ^ p *
          ∑ j : Fin N, f j * (semiclassicalJacobiPoly t a b ((c + 2) + 2 * p) j.val).eval x) := by
      push_cast; rw [show c + 2 * ((p : ℝ) + 1) = c + 2 + 2 * p by ring, pow_succ']; ring
    rw [hmul, ih (c + 2), semiclassicalQRChain_succ, ← Matrix.mulVec_mulVec, Finset.mul_sum]
    set g := semiclassicalQRChain t a b (c + 2) N p *ᵥ f
    have hstep : ∀ k : Fin (N + p),
        (t - x) * (g k * (semiclassicalJacobiPoly t a b (c + 2) k.val).eval x) =
          ∑ i : Fin (N + p + 1), g k * semiclassicalQRMatrix t a b c i.val k.val *
            (semiclassicalJacobiPoly t a b c i.val).eval x := fun k ↦ by
      have hk := congrArg (eval x) (sub_X_mul_semiclassicalJacobiPoly_add_two ht ha hb c k.val)
      simp only [eval_mul, eval_sub, eval_C, eval_X, eval_finsetSum] at hk
      rw [mul_left_comm, hk, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦
        g k * semiclassicalQRMatrix t a b c i k.val * (semiclassicalJacobiPoly t a b c i).eval x)]
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hin ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [semiclassicalQRMatrix_eq_zero_of_succ_lt ht ha hb c
        (by have := Finset.mem_range.not.mp hin; omega), zero_mul, mul_zero]
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

end CholeskyAndQRStepping

end ClassicalBridgeAndStepping

section TwoDiagonalSparsity

private lemma integral_partialWeight_mul_eq_diffMatrix (sa sb sc : Bool) {t : ℝ} (ht : 1 < t)
    (a b c : ℝ) (P Q : ℝ[X]) :
    ∫ x in (0 : ℝ)..1,
      (semiclassicalPartialWeight sa sb sc t (semiclassicalShiftParam sa a)
          (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) x *
          (semiclassicalDiffPoly sa sb sc t a b c P).eval x) *
        (semiclassicalPartialWeight (!sa) (!sb) (!sc) t (semiclassicalShiftParam sa a)
          (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) x * Q.eval x) =
      polyInner (semiclassicalJacobiMeasure t (semiclassicalShiftParam sa a)
          (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c)) Q
        (semiclassicalDiffPoly sa sb sc t a b c P) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, polyInner_def,
    integral_semiclassicalJacobiMeasure ht.le]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
    rw [← semiclassicalPartialWeight_mul_compl sa sb sc t (semiclassicalShiftParam sa a)
      (semiclassicalShiftParam sb b) (semiclassicalShiftParam sc c) x]; ring

/-- Unified skew-adjoint integration-by-parts duality across all 8 differentiation operators:
`D_{σ,(a,b,c)}(k, n) = -D_{σᶜ,(a',b',c')}(n, k)`. -/
theorem semiclassicalDiffMatrix_skew (sa sb sc : Bool) {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (ha' : -1 < semiclassicalShiftParam sa a)
    (hb' : -1 < semiclassicalShiftParam sb b) (k n : ℕ) :
    semiclassicalDiffMatrix sa sb sc t a b c k n =
      -semiclassicalDiffMatrix (!sa) (!sb) (!sc) t
        (semiclassicalShiftParam sa a) (semiclassicalShiftParam sb b)
        (semiclassicalShiftParam sc c) n k := by
  let a' := semiclassicalShiftParam sa a; let b' := semiclassicalShiftParam sb b
  let c' := semiclassicalShiftParam sc c
  let P := semiclassicalJacobiPoly t a b c n; let Q := semiclassicalJacobiPoly t a' b' c' k
  let a_tot : ℝ := if sa then a else a'; let b_tot : ℝ := if sb then b else b'
  let c_tot : ℝ := if sc then c else c'
  have ha_tot : 0 < a_tot := by cases sa <;> simp only [a_tot, Bool.false_eq_true, ↓reduceIte, a',
    semiclassicalShiftParam_apply] at ha' ⊢ <;> linarith
  have hb_tot : 0 < b_tot := by cases sb <;> simp only [b_tot, Bool.false_eq_true, ↓reduceIte, b',
    semiclassicalShiftParam_apply] at hb' ⊢ <;> linarith
  let F : ℝ → ℝ := fun y ↦ (semiclassicalPartialWeight sa sb sc t a b c y * P.eval y) *
    (semiclassicalPartialWeight (!sa) (!sb) (!sc) t a' b' c' y * Q.eval y)
  have hF_eq : ∀ y : ℝ, F y = y ^ a_tot * (1 - y) ^ b_tot * (t - y) ^ c_tot *
      (P.eval y * Q.eval y) := fun y ↦ by
    dsimp only [F, a_tot, b_tot, c_tot, semiclassicalPartialWeight]
    cases sa <;> cases sb <;> cases sc <;> simp <;> ring
  have hcont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    ((((continuousOn_id.rpow_const fun _ _ ↦ Or.inr ha_tot.le).mul
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hb_tot.le)).mul
      (continuousOn_sub_rpow_Icc ht c_tot)).mul
      (P.continuous.mul Q.continuous).continuousOn).congr fun y _ ↦ hF_eq y
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F _ x := fun x hx ↦ by
    have h1 := hasDerivAt_semiclassicalPartialWeight_mul_eval sa sb sc ht a b c P hx
    have h2 := hasDerivAt_semiclassicalPartialWeight_mul_eval (!sa) (!sb) (!sc) ht a' b' c' Q hx
    rw [semiclassicalShiftParam_invol sa a, semiclassicalShiftParam_invol sb b,
      semiclassicalShiftParam_invol sc c] at h2; exact h1.mul h2
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (semiclassicalPartialWeight sa sb sc t a' b' c' x *
      (semiclassicalDiffPoly sa sb sc t a b c P).eval x) *
      (semiclassicalPartialWeight (!sa) (!sb) (!sc) t a' b' c' x * Q.eval x)) volume 0 1 := by
    refine (intervalIntegrable_semiclassicalJacobiWeight_mul ht ha' hb' c'
      ((semiclassicalDiffPoly sa sb sc t a b c P).continuous.mul Q.continuous).continuousOn
      ).congr_uIoo fun x _ ↦ ?_
    dsimp only [a', b', c', Pi.mul_apply]; rw [← semiclassicalPartialWeight_mul_compl sa sb sc t
      (semiclassicalShiftParam sa a) (semiclassicalShiftParam sb b)
      (semiclassicalShiftParam sc c) x]; ring
  have hint2 : IntervalIntegrable (fun x : ℝ ↦
      (semiclassicalPartialWeight sa sb sc t a b c x * P.eval x) *
      (semiclassicalPartialWeight (!sa) (!sb) (!sc) t a b c x *
        (semiclassicalDiffPoly (!sa) (!sb) (!sc) t a' b' c' Q).eval x)) volume 0 1 := by
    refine (intervalIntegrable_semiclassicalJacobiWeight_mul ht ha hb c
      (P.continuous.mul
        (semiclassicalDiffPoly (!sa) (!sb) (!sc) t a' b' c' Q).continuous).continuousOn
      ).congr_uIoo fun x _ ↦ ?_
    dsimp only [Pi.mul_apply]; rw [← semiclassicalPartialWeight_mul_compl sa sb sc t a b c x]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv
    (hint1.add hint2)
  rw [show F 1 = 0 by rw [hF_eq 1, sub_self, Real.zero_rpow hb_tot.ne']; ring,
    show F 0 = 0 by rw [hF_eq 0, Real.zero_rpow ha_tot.ne']; ring,
    sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  have hI1 := integral_partialWeight_mul_eq_diffMatrix sa sb sc ht a b c P Q
  have hI2 := integral_partialWeight_mul_eq_diffMatrix (!sa) (!sb) (!sc) ht a' b' c' Q P
  rw [semiclassicalShiftParam_invol sa a, semiclassicalShiftParam_invol sb b,
    semiclassicalShiftParam_invol sc c] at hI2
  have hcomm : ∫ x in (0 : ℝ)..1, (semiclassicalPartialWeight sa sb sc t a b c x * P.eval x) *
        (semiclassicalPartialWeight (!sa) (!sb) (!sc) t a b c x *
          (semiclassicalDiffPoly (!sa) (!sb) (!sc) t a' b' c' Q).eval x) =
      polyInner (semiclassicalJacobiMeasure t a b c) P
        (semiclassicalDiffPoly (!sa) (!sb) (!sc) t a' b' c' Q) := by
    rw [← hI2]; exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ by
      simp only [Bool.not_not]; ring)
  rw [hI1, hcomm] at hftc
  simp only [semiclassicalDiffMatrix_def, semiclassicalShiftParam_invol] at hftc ⊢; linarith

private lemma semiclassicalDiffMatrix_eq_zero_of_le (sa sb sc : Bool) {t a b : ℝ} (ht : 1 < t)
    (c : ℝ) (ha' : -1 < semiclassicalShiftParam sa a)
    (hb' : -1 < semiclassicalShiftParam sb b) {k n : ℕ}
    (hkn : n + (sa.toNat + sb.toNat + sc.toNat) ≤ k) :
    semiclassicalDiffMatrix sa sb sc t a b c k n = 0 := by
  have hQ' := isPosOrthonormalOn_semiclassicalJacobiPoly ht ha' hb' (semiclassicalShiftParam sc c)
  rw [semiclassicalDiffMatrix_def, polyInner_comm]
  by_cases hcard : n = 0 ∧ sa.toNat + sb.toNat + sc.toNat = 0
  · obtain ⟨rfl, _⟩ := hcard
    obtain ⟨rfl, rfl, rfl⟩ : sa = false ∧ sb = false ∧ sc = false := by
      cases sa <;> cases sb <;> cases sc <;> simp_all
    obtain ⟨r, hr⟩ := natDegree_eq_zero.mp
      (Nat.eq_zero_of_le_zero (natDegree_semiclassicalJacobiPoly_le t a b c 0))
    rw [semiclassicalDiffPoly_false_false_false, ← hr, derivative_C, polyInner_zero_left]
  · refine hQ'.polyInner_eq_zero_of_natDegree_lt (Or.inr ?_)
    have := natDegree_semiclassicalDiffPoly_le sa sb sc t a b c (semiclassicalJacobiPoly t a b c n)
    have := natDegree_semiclassicalJacobiPoly_le t a b c n; omega

/-- Two-diagonal sparsity of all 8 semiclassical Jacobi differentiation matrices:
`D_{σ,(a,b,c)}(k, n) = 0` unless `k + 2 = n + |σ| ∨ k + 1 = n + |σ|`. -/
theorem semiclassicalDiffMatrix_eq_zero (sa sb sc : Bool) {t a b : ℝ} (ht : 1 < t)
    (ha : -1 < a) (hb : -1 < b) (c : ℝ) (ha' : -1 < semiclassicalShiftParam sa a)
    (hb' : -1 < semiclassicalShiftParam sb b) {k n : ℕ}
    (hkn : ¬ (k + 2 = n + (sa.toNat + sb.toNat + sc.toNat) ∨
      k + 1 = n + (sa.toNat + sb.toNat + sc.toNat))) :
    semiclassicalDiffMatrix sa sb sc t a b c k n = 0 := by
  by_cases hup : n + (sa.toNat + sb.toNat + sc.toNat) ≤ k
  · exact semiclassicalDiffMatrix_eq_zero_of_le sa sb sc ht c ha' hb' hup
  · have hlow : n ≥ k + ((!sa).toNat + (!sb).toNat + (!sc).toNat) := by
      have hs : ∀ s : Bool, s.toNat + (!s).toNat = 1 := fun s ↦ by cases s <;> simp
      have ha1 := hs sa; have hb1 := hs sb; have hc1 := hs sc; omega
    rw [semiclassicalDiffMatrix_skew sa sb sc ht ha hb c ha' hb' k n,
      semiclassicalDiffMatrix_eq_zero_of_le (!sa) (!sb) (!sc) ht (semiclassicalShiftParam sc c)
        (by rw [semiclassicalShiftParam_invol]; exact ha)
        (by rw [semiclassicalShiftParam_invol]; exact hb) hlow, neg_zero]

theorem semiclassicalDiffMatrix_unweighted_eq_zero {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) {k n : ℕ} (hkn : ¬ (k + 2 = n ∨ k + 1 = n)) :
    semiclassicalDiffMatrix false false false t a b c k n = 0 :=
  semiclassicalDiffMatrix_eq_zero false false false ht ha hb c (by simpa using by linarith)
    (by simpa using by linarith) (by simpa using hkn)

theorem semiclassicalDiffMatrix_single_eq_zero (sa sb sc : Bool)
    (hcard : sa.toNat + sb.toNat + sc.toNat = 1) {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) (ha' : -1 < semiclassicalShiftParam sa a)
    (hb' : -1 < semiclassicalShiftParam sb b) {k n : ℕ} (hkn : ¬ (k + 2 = n + 1 ∨ k + 1 = n + 1)) :
    semiclassicalDiffMatrix sa sb sc t a b c k n = 0 :=
  semiclassicalDiffMatrix_eq_zero sa sb sc ht ha hb c ha' hb' (by rwa [hcard])

theorem semiclassicalDiffMatrix_double_eq_zero (sa sb sc : Bool)
    (hcard : sa.toNat + sb.toNat + sc.toNat = 2) {t a b : ℝ} (ht : 1 < t) (ha : -1 < a)
    (hb : -1 < b) (c : ℝ) (ha' : -1 < semiclassicalShiftParam sa a)
    (hb' : -1 < semiclassicalShiftParam sb b) {k n : ℕ} (hkn : ¬ (k + 2 = n + 2 ∨ k + 1 = n + 2)) :
    semiclassicalDiffMatrix sa sb sc t a b c k n = 0 :=
  semiclassicalDiffMatrix_eq_zero sa sb sc ht ha hb c ha' hb' (by rwa [hcard])

theorem semiclassicalDiffMatrix_triple_eq_zero {t a b : ℝ} (ht : 1 < t) (ha : 0 < a) (hb : 0 < b)
    (c : ℝ) {k n : ℕ} (hkn : ¬ (k + 2 = n + 3 ∨ k + 1 = n + 3)) :
    semiclassicalDiffMatrix true true true t a b c k n = 0 :=
  semiclassicalDiffMatrix_eq_zero true true true ht (by linarith) (by linarith) c
    (by simp; linarith) (by simp; linarith) (by simpa using hkn)

private lemma sum_fin_eq_sum_range_of_lt {N : ℕ} (k : ℕ) (hk : k < N) (f : ℕ → ℝ)
    (hf : ∀ m, k < m → f m = 0) : ∑ m : Fin N, f m.val = ∑ m ∈ Finset.range (k + 1), f m := by
  rw [Fin.sum_univ_eq_sum_range f]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_).symm
  exact hf m (by have := Finset.mem_range.not.mp hm; omega)

/-- Finite-block triple-product recursion `D_{c+1, N} = R_{2,N} * D_{c, N} * R_{1,N}⁻¹` on
every `N × N` leading block (`eq:diff1`). -/
theorem semiclassicalDiffMatrix_succ_c_matrix {t a b : ℝ} (ht : 1 < t) (ha : -1 < a) (hb : -1 < b)
    (c : ℝ) (N : ℕ) :
    let D2N : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ semiclassicalDiffMatrix false false false t a b (c + 1) i.val j.val
    let R2N : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
      semiclassicalConnectionMatrix false false false t
        (a + 1) (b + 1) (c + 2) (a + 1) (b + 1) (c + 1) i.val j.val
    let D1N : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ semiclassicalDiffMatrix false false false t a b c i.val j.val
    let R1N : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
      semiclassicalConnectionMatrix false false false t a b (c + 1) a b c i.val j.val
    D2N = R2N * D1N * R1N⁻¹ := by
  intro D2N R2N D1N R1N
  have hDet : R1N.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (M := R1N) fun i j hij ↦
      semiclassicalConnectionMatrix_eq_zero_of_lt ht (by linarith) (by linarith) ha hb
        (Fin.lt_def.mp hij)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (semiclassicalConnectionMatrix_diag_pos ht (by linarith) (by linarith) ha hb i.val).ne'
  have hmul : D2N * R1N = R2N * D1N := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [D2N, R2N, D1N, R1N, Matrix.of_apply]
    rw [sum_fin_eq_sum_range_of_lt j.val j.isLt (fun k ↦
          semiclassicalDiffMatrix false false false t a b (c + 1) i.val k *
            semiclassicalConnectionMatrix false false false t a b (c + 1) a b c k j.val)
        (fun k hk ↦ by
          rw [semiclassicalConnectionMatrix_eq_zero_of_lt ht ha hb ha hb hk, mul_zero]),
      sum_fin_eq_sum_range_of_lt j.val j.isLt (fun l ↦
          semiclassicalConnectionMatrix false false false t
              (a + 1) (b + 1) (c + 2) (a + 1) (b + 1) (c + 1) i.val l *
            semiclassicalDiffMatrix false false false t a b c l j.val)
        (fun l hl ↦ by
          rw [semiclassicalDiffMatrix_unweighted_eq_zero ht ha hb c (by omega), mul_zero])]
    have hconn := congrArg Polynomial.derivative (semiclassicalJacobiPoly_eq_sum_connection
      (α := a) (β := b) (γ := c + 1) (a := a) (b := b) ht ha hb c j.val)
    rw [derivative_sum] at hconn
    have hD1 : (semiclassicalJacobiPoly t a b c j.val).derivative =
        ∑ l ∈ Finset.range (j.val +
            1), C (semiclassicalDiffMatrix false false false t a b c l j.val) *
          semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 1) l := by
      simpa [semiclassicalDiffPoly_false_false_false] using semiclassicalDiffPoly_eq_sum
        false false false ht c (by simp; linarith) (by simp; linarith) j.val
    have hD2 : ∀ k ∈ Finset.range (j.val + 1),
        (C (semiclassicalConnectionMatrix false false false t a b (c + 1) a b c k j.val) *
            semiclassicalJacobiPoly t a b (c + 1) k).derivative =
          ∑ m ∈ Finset.range (k + 1),
            C (semiclassicalConnectionMatrix false false false t a b (c + 1) a b c k j.val *
                semiclassicalDiffMatrix false false false t a b (c + 1) m k) *
              semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 2) m := fun k _ ↦ by
      have hd := semiclassicalDiffPoly_eq_sum false false false ht (a := a) (b := b) (c + 1)
        (by simp; linarith) (by simp; linarith) k
      simp only [semiclassicalDiffPoly_false_false_false, semiclassicalShiftParam_apply,
        Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero] at hd
      rw [show c + 1 + 1 = c + 2 by ring] at hd; rw [derivative_C_mul, hd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← map_mul]
    rw [hD1, Finset.sum_congr rfl hD2] at hconn
    let μ2 := semiclassicalJacobiMeasure t (a + 1) (b + 1) (c + 2)
    have hQ2 := isPosOrthonormalOn_semiclassicalJacobiPoly ht (by linarith : -1 < a + 1)
      (by linarith : -1 < b + 1) (c + 2)
    have hinner := congrArg (polyInner μ2 (semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 2) i.val))
      hconn
    rw [polyInner_sum_right hQ2.hasFiniteMoments,
      polyInner_sum_right hQ2.hasFiniteMoments] at hinner
    have hL' : ∀ l ∈ Finset.range (j.val + 1),
        polyInner μ2 (semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 2) i.val)
            (C (semiclassicalDiffMatrix false false false t a b c l j.val) *
              semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 1) l) =
          semiclassicalConnectionMatrix false false false t
              (a + 1) (b + 1) (c + 2) (a + 1) (b + 1) (c + 1) i.val l *
            semiclassicalDiffMatrix false false false t a b c l j.val := fun l _ ↦ by
      rw [polyInner_C_mul_right, polyInner_def, integral_semiclassicalJacobiMeasure ht.le,
        semiclassicalConnectionMatrix_def]; simp only [Bool.false_eq_true, ↓reduceIte, mul_comm]
    have hR' : ∀ k ∈ Finset.range (j.val + 1),
        polyInner μ2 (semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 2) i.val)
            (∑ m ∈ Finset.range (k + 1),
              C (semiclassicalConnectionMatrix false false false t a b (c + 1) a b c k j.val *
                  semiclassicalDiffMatrix false false false t a b (c + 1) m k) *
                semiclassicalJacobiPoly t (a + 1) (b + 1) (c + 2) m) =
          semiclassicalDiffMatrix false false false t a b (c + 1) i.val k *
            semiclassicalConnectionMatrix false false false
              t a b (c + 1) a b c k j.val := fun k _ ↦ by
      rw [polyInner_sum_right hQ2.hasFiniteMoments]
      simp_rw [polyInner_C_mul_right, hQ2.polyInner_eq]
      by_cases hik : i.val ∈ Finset.range (k + 1)
      · rw [Finset.sum_eq_single i.val (fun _ _ hm ↦ by simp [hm.symm]) (fun h ↦ absurd hik h)]
        simp [mul_comm]
      · rw [Finset.sum_eq_zero (fun m hm ↦ by
          have hne : m ≠ i.val := fun h ↦ hik (h ▸ hm); simp [hne.symm])]
        rw [semiclassicalDiffMatrix_unweighted_eq_zero ht ha hb (c + 1)
          (by have := Finset.mem_range.not.mp hik; omega), zero_mul]
    rw [Finset.sum_congr rfl hL', Finset.sum_congr rfl hR'] at hinner; exact hinner.symm
  rw [← Matrix.mul_one D2N, ← Matrix.mul_nonsing_inv R1N (Ne.isUnit hDet), ← Matrix.mul_assoc, hmul]

end TwoDiagonalSparsity

section Witnesses

private lemma sqrt_mul_inv_sqrt_div {u : ℝ} (hu : 0 < u) (v : ℝ) :
    Real.sqrt u * (Real.sqrt (u / v))⁻¹ = Real.sqrt v := by
  rw [Real.sqrt_div hu.le, inv_div, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hu).ne']

private lemma jacobiPoly_zero_zero_two :
    (jacobiPoly ℝ 0 0 2).comp (2 * X - 1) = 6 * X ^ 2 - 6 * X + 1 := by
  apply Polynomial.funext; intro x
  simp only [jacobiPoly_def, sum_range_succ, range_one, sum_singleton, eval_comp, eval_sub,
    eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one, eval_C]
  rw [show (0 : ℝ) + (2 : ℕ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_zero_right,
    Ring.choose_one_right, Ring.choose_natCast, Nat.choose_self]; norm_num; ring

/-- Positive `c = 0` Legendre witness (`a = b = c = 0`, `1 < t`), computing `Q_0, Q_1, Q_2` for
`(0, 0, 0)` and `Q_0, Q_1` for `(1, 1, 0)` and verifying their derivatives. -/
theorem semiclassicalJacobiPoly_legendre_witness {t : ℝ} (ht : 1 < t) :
    semiclassicalJacobiPoly t 0 0 0 0 = 1 ∧
      semiclassicalJacobiPoly t 0 0 0 1 = C (Real.sqrt 3) * (2 * X - 1) ∧
      semiclassicalJacobiPoly t 0 0 0 2 = C (Real.sqrt 5) * (6 * X ^ 2 - 6 * X + 1) ∧
      semiclassicalJacobiPoly t 1 1 0 0 = C (Real.sqrt 6) ∧
      semiclassicalJacobiPoly t 1 1 0 1 = C (Real.sqrt 30) * (2 * X - 1) ∧
      (semiclassicalJacobiPoly t 0 0 0 1).derivative =
        C (Real.sqrt 2) * semiclassicalJacobiPoly t 1 1 0 0 ∧
      (semiclassicalJacobiPoly t 0 0 0 2).derivative =
        C (Real.sqrt 6) * semiclassicalJacobiPoly t 1 1 0 1 := by
  have h2_0 : (2 : ℝ) ^ ((0 + 0 + 1 : ℝ) / 2) = Real.sqrt 2 := by
    rw [show (0 + 0 + 1 : ℝ) / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h2_1 : (2 : ℝ) ^ ((1 + 1 + 1 : ℝ) / 2) = Real.sqrt 8 := by
    rw [show (1 + 1 + 1 : ℝ) / 2 = 3 / 2 by norm_num, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by
      norm_num, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  have h32 : Real.sqrt 8 * 2 = Real.sqrt 32 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num
  have hd1 := derivative_semiclassicalJacobiPoly_zero_right ht (a := 0) (b := 0) (by norm_num)
    (by norm_num) 0
  have hd2 := derivative_semiclassicalJacobiPoly_zero_right ht (a := 0) (b := 0) (by norm_num)
    (by norm_num) 1
  norm_num at hd1 hd2; refine ⟨?_, ?_, ?_, ?_, ?_, hd1, hd2⟩
  · rw [semiclassicalJacobiPoly_zero_right ht (by norm_num) (by norm_num) 0,
      orthonormalJacobiPoly_zero, jacobiNormSq_zero_zero, h2_0]; norm_num [C_comp, ← map_mul]
  · have h1 : (C ((0 + 0 + 2 : ℝ) / 2) * X + C ((0 - 0 : ℝ) / 2)).comp (2 * X - 1) =
        (2 * X - 1 : ℝ[X]) := by apply Polynomial.funext; intro x; simp
    rw [semiclassicalJacobiPoly_zero_right ht (by norm_num) (by norm_num) 1,
      orthonormalJacobiPoly_def, jacobiNormSq_zero_zero, jacobiPoly_one, mul_comp, C_comp,
      ← mul_assoc, ← map_mul, h2_0, show (2 : ℝ) / (2 * (1 : ℕ) + 1) = 2 / 3 by norm_num,
      sqrt_mul_inv_sqrt_div (by norm_num) 3, h1]
  · rw [semiclassicalJacobiPoly_zero_right ht (by norm_num) (by norm_num) 2,
      orthonormalJacobiPoly_def, jacobiNormSq_zero_zero, mul_comp, C_comp, ← mul_assoc, ← map_mul,
      h2_0, jacobiPoly_zero_zero_two, show (2 : ℝ) / (2 * (2 : ℕ) + 1) = 2 / 5 by norm_num,
      sqrt_mul_inv_sqrt_div (by norm_num) 5]
  · rw [semiclassicalJacobiPoly_zero_right ht (by norm_num) (by norm_num) 0,
      orthonormalJacobiPoly_zero, jacobiNormSq_one_one, C_comp, ← map_mul, h2_1]
    congr 1; rw [show (8 : ℝ) * ((0 : ℕ) + 1) / ((2 * (0 : ℕ) + 3) * ((0 : ℕ) + 2)) = 8 / 6 by
      norm_num]; exact sqrt_mul_inv_sqrt_div (by norm_num) 6
  · have hlin : (C ((1 + 1 + 2 : ℝ) / 2) * X + C ((1 - 1 : ℝ) / 2)).comp (2 * X - 1) =
        C 2 * (2 * X - 1) := by
      apply Polynomial.funext; intro x
      simp only [eval_comp, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_one]
      ring
    rw [semiclassicalJacobiPoly_zero_right ht (by norm_num) (by norm_num) 1,
      orthonormalJacobiPoly_def, jacobiNormSq_one_one, jacobiPoly_one, mul_comp, C_comp,
      ← mul_assoc, ← map_mul, h2_1, hlin, ← mul_assoc, ← map_mul,
      show (8 : ℝ) * ((1 : ℕ) + 1) / ((2 * (1 : ℕ) + 3) * ((1 : ℕ) + 2)) = 32 / 30 by norm_num,
      mul_right_comm, h32, sqrt_mul_inv_sqrt_div (by norm_num) 30]

/-- Positive `c = 1` Cholesky witness (`a = b = 0, c = 1, t = 2`): `Rᵀ R = 2 I - X` is `PosDef`. -/
theorem semiclassicalJacobi_cholesky_witness (N : ℕ) :
    let R : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
      semiclassicalConnectionMatrix false false false 2 0 0 1 0 0 0 i.val j.val
    let XN : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i j ↦ semiclassicalJacobiMatrix 2 0 0 0 i.val j.val
    (Rᵀ * R).PosDef ∧ Rᵀ * R = (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - XN := by
  intro R XN
  have hDet : R.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (M := R) fun i j hij ↦
      semiclassicalConnectionMatrix_eq_zero_of_lt (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Fin.lt_def.mp hij)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (semiclassicalConnectionMatrix_diag_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) i.val).ne'
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext a b; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]) fun x hx ↦ ?_, ?_⟩
  · have hUnit : IsUnit R := by rw [Matrix.isUnit_iff_isUnit_det]; exact Ne.isUnit hDet
    have hRx : R *ᵥ x ≠ 0 := fun h ↦ hx
      ((Matrix.mulVec_injective_of_isUnit hUnit) (h.trans (Matrix.mulVec_zero R).symm))
    rw [show dotProduct (star x) ((Rᵀ * R) *ᵥ x) = dotProduct (R *ᵥ x) (R *ᵥ x) by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose],
      dotProduct]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hRx
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  · ext i j
    have hc := semiclassicalConnectionMatrix_cholesky_matrix (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) 0 0 0 1 i j
    simp only [zero_add, Nat.cast_zero, Nat.cast_one, pow_zero, one_mul, pow_one] at hc
    have haev := aeval_opJacobiMatrix_apply_of_natDegree_le_one
      (isPosOrthonormalOn_semiclassicalJacobiPoly (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) 0)
      ((natDegree_sub_le (C (2 : ℝ)) X).trans (by simp)) i.isLt j.isLt
    rw [hc, ← haev]
    change (Polynomial.aeval XN (C (2 : ℝ) - X)) i j =
      ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - XN) i j
    simp [Algebra.algebraMap_eq_smul_one]

/-- Endpoint obstruction at `a = -1`: `x⁻¹` is not integrable on `(0, 1)`. -/
theorem not_integrableOn_semiclassicalJacobiWeight_left :
    ¬ IntegrableOn (semiclassicalJacobiWeight 2 (-1) 0 0) (Ioo (0 : ℝ) 1) := fun hint ↦ by
  have hb : IntegrableOn (fun x : ℝ ↦ x ^ ((0 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1))
      (Ioo (0 : ℝ) 1) := hint.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  linarith [(TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hb).1]

/-- Pole obstruction at `t = 1, c = -1`: `(1 - x)⁻¹` is not integrable on `(0, 1)`. -/
theorem not_integrableOn_semiclassicalJacobiWeight_pole :
    ¬ IntegrableOn (semiclassicalJacobiWeight 1 0 0 (-1)) (Ioo (0 : ℝ) 1) := fun hint ↦ by
  have hb : IntegrableOn (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((0 : ℝ) - 1))
      (Ioo (0 : ℝ) 1) := hint.congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo
  linarith [(TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hb).2]

end Witnesses

end Polynomial

end
