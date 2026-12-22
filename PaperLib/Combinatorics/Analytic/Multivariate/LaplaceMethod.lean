module

public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Polydisc Coefficient Extraction and the Multivariate Laplace Method

Cauchy-product and geometric-series evaluations on closed polydiscs, Fourier--Cauchy coefficient
extraction on the distinguished torus of a closed polydisc, complex symmetric Gaussian integrals
with positive-definite real part, the $C^3$ multivariate Laplace method, and one-dimensional
sharpness benchmarks.

## Main declarations

- `MvPowerSeries.OnClosedPolydisc.mul`, `MvPowerSeries.OnClosedPolydisc.pow`,
  `MvPowerSeries.evalComplex_mul`, `MvPowerSeries.evalComplex_pow`,
  `MvPowerSeries.onClosedPolydisc_geomProdSeries`, `MvPowerSeries.evalComplex_geomProdSeries`,
  `MvPowerSeries.OnClosedPolydisc.divProdOneSub`, `MvPowerSeries.evalComplex_divProdOneSub`:
  closed-polydisc Cauchy product, power, and geometric-denominator evaluation identities.
- `MvPowerSeries.coeff_eq_torus_integral_Ioc`, `MvPowerSeries.coeff_eq_re_torus_integral_Ioc`,
  `MvPowerSeries.coeff_eq_torus_integral_Icc`, `MvPowerSeries.coeff_eq_re_torus_integral_Icc`:
  Fourier--Cauchy coefficient extraction on the distinguished torus.
- `Matrix.complexGaussianIntegral`, `Matrix.complexGaussianIntegral_eq_of_re_posDef`,
  `Matrix.sq_complexGaussianIntegral_of_re_posDef`, `Matrix.complexGaussianIntegral_map_ofReal`:
  full-space complex symmetric Gaussian integral and simultaneous spectral evaluation.
- `Matrix.tendsto_laplace_of_re_posDef`, `Matrix.tendsto_laplace_of_contDiffAt_three_re_posDef`,
  `Matrix.tendsto_laplace_gaussian_benchmark_dim_one`,
  `Matrix.not_convergent_laplace_nonzero_phase_dim_one`: multivariate Laplace method for
  positive-definite real-part Hessians and one-dimensional phase sharpness.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Asymptotics
open scoped Topology Matrix

private lemma integral_mulVec_det' {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A.det) {s : Set (Fin d → ℝ)} (hs : MeasurableSet s)
    (g : (Fin d → ℝ) → E) :
    ∫ x in (fun y ↦ A.mulVec y) '' s, g x = ∫ y in s, |A.det| • g (A.mulVec y) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := A.mulVecLin.toContinuousLinearMap
  have hinj : Set.InjOn L s := fun x _ y _ hxy ↦ by
    have hmul : A.mulVec (x - y) = 0 := by simpa [L, Matrix.mulVec_sub, sub_eq_zero] using hxy
    have hinv : A⁻¹.mulVec (A.mulVec (x - y)) = 0 := by rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec] at hinv
    exact sub_eq_zero.mp hinv
  change ∫ x in L '' s, g x = _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj g]
  have hdet : L.det = A.det := Matrix.det_mulVecLin A
  simp_rw [hdet]; rfl

private lemma dot_mulVec_left' {d : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin d) (Fin d) R) (y w : Fin d → R) :
    dotProduct (A.mulVec y) w = dotProduct y (Aᵀ.mulVec w) := by
  rw [Matrix.dotProduct_mulVec y Aᵀ w, ← Matrix.mulVec_transpose Aᵀ y, Matrix.transpose_transpose]

private lemma cont_finset_sum {X ι R : Type*} [TopologicalSpace X] [AddCommMonoid R]
    [TopologicalSpace R] [ContinuousAdd R] (s : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma cont_finset_prod {X ι R : Type*} [TopologicalSpace X] [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (s : Finset ι) {f : ι → X → R}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hf a (by simp)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sq_le_sum_sq {d : ℕ} (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ ∑ j : Fin d, x j ^ 2 := by
  classical
  by_cases hd : d = 0
  · subst hd; rw [Subsingleton.elim x 0]; simp
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
    let img := Finset.univ.image (fun j : Fin d ↦ |x j|)
    obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp (Finset.max'_mem img (hne.image _))
    have hnorm : ‖x‖ ≤ |x j₀| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
      rw [Real.norm_eq_abs, hj₀]
      exact Finset.le_max' img _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact (pow_le_pow_left₀ (norm_nonneg x) hnorm 2).trans
      ((sq_abs (x j₀)).trans_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ _)))

private lemma isHermitian_ortho_diag {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsHermitian) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      P = U * Matrix.diagonal hP.eigenvalues * Uᵀ ∧
      Uᵀ * P * U = Matrix.diagonal hP.eigenvalues := by
  let U : Matrix (Fin d) (Fin d) ℝ := hP.eigenvectorUnitary
  have hstarU : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 :=
    hstarU ▸ Matrix.mem_unitaryGroup_iff'.mp hP.eigenvectorUnitary.prop
  have hUUt : U * Uᵀ = 1 :=
    hstarU ▸ Matrix.mem_unitaryGroup_iff.mp hP.eigenvectorUnitary.prop
  have hPspec : P = U * Matrix.diagonal hP.eigenvalues * Uᵀ := by
    have hs := hP.spectral_theorem
    change P = U * Matrix.diagonal hP.eigenvalues * star U at hs; rwa [hstarU] at hs
  refine ⟨U, hUtU, hUUt, hPspec, ?_⟩
  calc Uᵀ * P * U = (Uᵀ * U) * Matrix.diagonal hP.eigenvalues * (Uᵀ * U) := by
        conv_lhs => rw [hPspec]
        simp [Matrix.mul_assoc]
    _ = Matrix.diagonal hP.eigenvalues := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]

private lemma posDef_lower' {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ} (hP : P.PosDef) :
    ∃ c > 0, ∀ x : Fin d → ℝ, c * ∑ j : Fin d, x j ^ 2 ≤ dotProduct x (P.mulVec x) := by
  obtain ⟨U, hUtU, hUUt, -, hdiag⟩ := isHermitian_ortho_diag hP.isHermitian
  let ev := hP.isHermitian.eigenvalues
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun _ ↦ by simp [dotProduct]⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd))
    refine ⟨Finset.univ.inf' hne ev, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hP.eigenvalues_pos i,
      fun x ↦ ?_⟩
    let y : Fin d → ℝ := Uᵀ.mulVec x
    have hxy : x = U.mulVec y := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hnorm : ∑ j : Fin d, x j ^ 2 = ∑ i : Fin d, y i ^ 2 := by
      calc ∑ j : Fin d, x j ^ 2 = dotProduct (U.mulVec y) (U.mulVec y) := by
            rw [← hxy]; simp [dotProduct, sq]
        _ = dotProduct y ((Uᵀ * U).mulVec y) := by rw [dot_mulVec_left' U y, Matrix.mulVec_mulVec]
        _ = ∑ i : Fin d, y i ^ 2 := by rw [hUtU, Matrix.one_mulVec]; simp [dotProduct, sq]
    have hquad : dotProduct (U.mulVec y) (P.mulVec (U.mulVec y)) = ∑ i : Fin d, ev i * y i ^ 2 := by
      rw [dot_mulVec_left' U y, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_diagonal]; ring
    rw [hnorm, hxy, hquad, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le ev (Finset.mem_univ i)) (sq_nonneg _)

/-! ### Polydisc Torus Coefficient Extraction -/

namespace MvPowerSeries

private lemma countable_finsupp_nat (d : ℕ) : Countable (Fin d →₀ ℕ) :=
  (Finsupp.equivFunOnFinite (α := Fin d) (M := ℕ)).injective.countable

private def antidiagonalFiberEquiv {d : ℕ} (n : Fin d →₀ ℕ) :
    ↥(Finset.antidiagonal n) ≃ {p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) // p.1 + p.2 = n} :=
  ⟨fun s ↦ ⟨s.val, Finset.mem_antidiagonal.mp s.property⟩,
   fun s ↦ ⟨s.val, Finset.mem_antidiagonal.mpr s.property⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Closed-polydisc absolute convergence is preserved under Cauchy multiplication. -/
theorem OnClosedPolydisc.mul {d : ℕ} {F G : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hF : F.OnClosedPolydisc r) (hG : G.OnClosedPolydisc r) : (F * G).OnClosedPolydisc r := by
  have := countable_finsupp_nat d
  rw [onClosedPolydisc_def] at hF hG ⊢
  let af : (Fin d →₀ ℕ) → ℝ := fun n ↦ |MvPowerSeries.coeff n F| * ∏ j : Fin d, |r j| ^ (n j)
  let ag : (Fin d →₀ ℕ) → ℝ := fun n ↦ |MvPowerSeries.coeff n G| * ∏ j : Fin d, |r j| ^ (n j)
  have hprod : Summable (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦ af p.1 * ag p.2) :=
    Summable.mul_of_nonneg hF hG (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let e := Equiv.sigmaFiberEquiv (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦ p.1 + p.2)
  have hsig : Summable
      (fun s : Σ n : Fin d →₀ ℕ, {p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) // p.1 + p.2 = n} ↦
        af s.2.val.1 * ag s.2.val.2) := e.summable_iff.mpr hprod
  have hfib : Summable (fun n : Fin d →₀ ℕ ↦
      ∑ p ∈ Finset.antidiagonal n, af p.1 * ag p.2) := by
    refine hsig.sigma.congr fun n ↦ ?_
    rw [← (antidiagonalFiberEquiv n).tsum_eq, tsum_fintype]
    simp only [antidiagonalFiberEquiv, Equiv.coe_fn_mk]
    exact Finset.sum_coe_sort (Finset.antidiagonal n) (fun p ↦ af p.1 * ag p.2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hfib
  rw [MvPowerSeries.coeff_mul]
  calc |∑ p ∈ Finset.antidiagonal n, MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G| *
        ∏ j : Fin d, |r j| ^ (n j)
      ≤ (∑ p ∈ Finset.antidiagonal n, |MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 G|) *
          ∏ j : Fin d, |r j| ^ (n j) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ p ∈ Finset.antidiagonal n, af p.1 * ag p.2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hp, abs_mul]
        simp only [af, ag, add_apply, pow_add, Finset.prod_mul_distrib]; ring

/-- Closed-polydisc absolute convergence is preserved under natural powers. -/
theorem OnClosedPolydisc.pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hB : B.OnClosedPolydisc r) (n : ℕ) : (B ^ n).OnClosedPolydisc r := by
  induction n with
  | zero => simpa using onClosedPolydisc_coe_mvPolynomial (1 : MvPolynomial (Fin d) ℝ) r
  | succ k ih => rw [pow_succ]; exact ih.mul hB

/-- Complex evaluation of a Cauchy product on a closed polydisc factors as the product of
evaluations. -/
theorem evalComplex_mul {d : ℕ} {F G : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hF : F.OnClosedPolydisc r) (hG : G.OnClosedPolydisc r) {z : Fin d → ℂ}
    (hz : z ∈ Complex.closedPolydisc r) :
    (F * G).evalComplex z = F.evalComplex z * G.evalComplex z := by
  have := countable_finsupp_nat d
  have hF' := hF; rw [onClosedPolydisc_def] at hF'
  have hG' := hG; rw [onClosedPolydisc_def] at hG'
  let cf : (Fin d →₀ ℕ) → ℂ := fun n ↦ ((MvPowerSeries.coeff n F : ℝ) : ℂ) * ∏ j : Fin d, z j ^ n j
  let cg : (Fin d →₀ ℕ) → ℂ := fun n ↦ ((MvPowerSeries.coeff n G : ℝ) : ℂ) * ∏ j : Fin d, z j ^ n j
  have hle_z : ∀ j : Fin d, ‖z j‖ ≤ |r j| := fun j ↦
    (Complex.mem_closedPolydisc_iff.mp hz j).trans (le_abs_self _)
  have hcf : Summable (fun n ↦ ‖cf n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simp only [cf, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
          (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle_z j) _)) (abs_nonneg _)) hF'
  have hcg : Summable (fun n ↦ ‖cg n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simp only [cg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
          (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle_z j) _)) (abs_nonneg _)) hG'
  have hprod_norm : Summable (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦ ‖cf p.1 * cg p.2‖) := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hcf hcg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦ cf p.1 * cg p.2) :=
    hprod_norm.of_norm
  let e := Equiv.sigmaFiberEquiv (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦ p.1 + p.2)
  have hsig : Summable
      (fun c : Σ n : Fin d →₀ ℕ, {p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) // p.1 + p.2 = n} ↦
        cf (e c).1 * cg (e c).2) := e.summable_iff.mpr hprod
  rw [evalComplex_def, evalComplex_def, evalComplex_def]
  change (∑' n, ((MvPowerSeries.coeff n (F * G) : ℝ) : ℂ) * ∏ j, z j ^ n j) =
    (∑' n, cf n) * (∑' n, cg n)
  rw [tsum_mul_tsum_of_summable_norm hcf hcg, ← e.tsum_eq (fun p ↦ cf p.1 * cg p.2),
    hsig.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  rw [← (antidiagonalFiberEquiv n).tsum_eq, tsum_fintype, MvPowerSeries.coeff_mul,
    Complex.ofReal_sum, Finset.sum_mul]
  simp only [e, Equiv.sigmaFiberEquiv_apply, antidiagonalFiberEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_coe_sort (Finset.antidiagonal n) (fun p ↦ cf p.1 * cg p.2)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  simp only [cf, cg, add_apply, pow_add, Finset.prod_mul_distrib, Complex.ofReal_mul]
  ring

/-- Complex evaluation of a natural power on a closed polydisc equals the power of the
evaluation. -/
theorem evalComplex_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hB : B.OnClosedPolydisc r) {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc r) (n : ℕ) :
    (B ^ n).evalComplex z = B.evalComplex z ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← MvPolynomial.coe_one, evalComplex_coe_mvPolynomial]
    simp
  | succ k ih => rw [pow_succ, pow_succ, evalComplex_mul (hB.pow k) hB hz, ih]

/-- The all-ones geometric series `geomProdSeries d ℝ` converges absolutely on the closed polydisc
of any polyradius $r$ with $|r_j| < 1$ for all $j$. -/
theorem onClosedPolydisc_geomProdSeries {d : ℕ} {r : Fin d → ℝ} (hr : ∀ j : Fin d, |r j| < 1) :
    (geomProdSeries d ℝ).OnClosedPolydisc r := by
  rw [onClosedPolydisc_def]
  simp_rw [coeff_geomProdSeries, abs_one, one_mul]
  let e : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  rw [← e.summable_iff]
  change Summable (fun f : Fin d → ℕ ↦ ∏ j : Fin d, |r j| ^ f j)
  induction d with
  | zero =>
    exact (hasSum_single (0 : Fin 0 → ℕ) fun f hf ↦ (hf (Subsingleton.elim f 0)).elim).summable
  | succ k ih =>
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    rw [← eqv.summable_iff]
    refine (Summable.mul_of_nonneg (summable_geometric_of_lt_one (abs_nonneg _) (hr 0))
      (ih (r := fun j ↦ r j.succ) (fun j ↦ hr j.succ))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).congr fun p ↦ ?_
    change |r 0| ^ p.1 * (∏ j : Fin k, |r j.succ| ^ p.2 j) = ∏ j : Fin (k + 1), |r j| ^ eqv p j
    rw [Fin.prod_univ_succ]; simp [eqv]

/-- Complex evaluation of `geomProdSeries d ℝ` on the open unit polydisc $\|z_j\| < 1$ equals
$\prod_j (1 - z_j)^{-1}$. -/
theorem evalComplex_geomProdSeries {d : ℕ} {z : Fin d → ℂ} (hz : ∀ j : Fin d, ‖z j‖ < 1) :
    (geomProdSeries d ℝ).evalComplex z = 1 / ∏ j : Fin d, (1 - z j) := by
  rw [evalComplex_def]
  simp_rw [coeff_geomProdSeries, Complex.ofReal_one, one_mul]
  let e : (Fin d → ℕ) ≃ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  rw [← e.tsum_eq]
  change (∑' f : Fin d → ℕ, ∏ j : Fin d, z j ^ f j) = 1 / ∏ j : Fin d, (1 - z j)
  rw [one_div, ← Finset.prod_inv_distrib]
  induction d with
  | zero => rw [tsum_fintype]; simp
  | succ k ih =>
    let eqv : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv fun _ ↦ ℕ
    have ha_norm : Summable (fun m : ℕ ↦ ‖z 0 ^ m‖) := by
      simp_rw [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) (hz 0)
    have ht_norm : Summable (fun g : Fin k → ℕ ↦ ‖∏ j : Fin k, z j.succ ^ g j‖) := by
      have hr_lt : ∀ j : Fin k, |‖z j.succ‖| < 1 := fun j ↦ by simp [hz j.succ]
      have htot := (Finsupp.equivFunOnFinite (α := Fin k) (M := ℕ)).symm.summable_iff.mpr
        (by simpa [onClosedPolydisc_def, coeff_geomProdSeries] using
          onClosedPolydisc_geomProdSeries hr_lt)
      exact htot.congr fun g ↦ by simp [norm_prod]
    rw [← eqv.tsum_eq,
      show (fun p : ℕ × (Fin k → ℕ) ↦ ∏ j : Fin (k + 1), z j ^ eqv p j) =
        fun p ↦ z 0 ^ p.1 * ∏ j : Fin k, z j.succ ^ p.2 j by
          ext p; rw [Fin.prod_univ_succ]; simp [eqv],
      ← tsum_mul_tsum_of_summable_norm ha_norm ht_norm,
      tsum_geometric_of_norm_lt_one (hz 0),
      ih (z := fun j ↦ z j.succ) (fun j ↦ hz j.succ), Fin.prod_univ_succ]

/-- Closed-polydisc absolute convergence of `F.divProdOneSub` for $|r_j| < 1$. -/
theorem OnClosedPolydisc.divProdOneSub {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hF : F.OnClosedPolydisc r) (hr : ∀ j : Fin d, |r j| < 1) :
    F.divProdOneSub.OnClosedPolydisc r := by
  rw [divProdOneSub_def]; exact hF.mul (onClosedPolydisc_geomProdSeries hr)

/-- Complex evaluation of `F.divProdOneSub` on $z \in \overline{D}(r)$ when $0 \le r_j < 1$. -/
theorem evalComplex_divProdOneSub {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hF : F.OnClosedPolydisc r) (hr₀ : ∀ j : Fin d, 0 ≤ r j) (hr₁ : ∀ j : Fin d, r j < 1)
    {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc r) :
    F.divProdOneSub.evalComplex z = F.evalComplex z / ∏ j : Fin d, (1 - z j) := by
  have hr_abs : ∀ j : Fin d, |r j| < 1 := fun j ↦ by rw [abs_of_nonneg (hr₀ j)]; exact hr₁ j
  have hz_lt : ∀ j : Fin d, ‖z j‖ < 1 := fun j ↦
    (Complex.mem_closedPolydisc_iff.mp hz j).trans_lt (hr₁ j)
  rw [divProdOneSub_def, evalComplex_mul hF (onClosedPolydisc_geomProdSeries hr_abs) hz,
    evalComplex_geomProdSeries hz_lt, mul_one_div]

private lemma integral_Ioc_cexp_int_mul (m : ℤ) :
    (∫ t in Set.Ioc (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
    push_cast; ring
  · simp only [hm, ↓reduceIte]
    let c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ)) / c
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      exact (hlin.cexp.div_const c).congr_deriv (mul_div_cancel_right₀ _ hc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show c * (Real.pi : ℂ) = c * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I)
        by simp only [c, Complex.ofReal_neg]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

private lemma restrict_pi_Ioc_eq_Icc (d : ℕ) :
    volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi) =
      volume.restrict (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
  rw [volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  congr 1; ext j : 1; exact restrict_Ioc_eq_restrict_Icc

private lemma torusTerm_eq {d : ℕ} (r : Fin d → ℝ) (n κ : Fin d →₀ ℕ) (θ : Fin d → ℝ) :
    (∏ j : Fin d, Complex.torusPoint r θ j ^ (n j)) /
        (∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j)) =
      ∏ j : Fin d, (((r j : ℂ) ^ (n j) / (r j : ℂ) ^ (κ j)) *
        Complex.exp (Complex.I * (((n j : ℤ) - (κ j : ℤ) : ℤ) : ℂ) * (θ j : ℂ))) := by
  rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Complex.torusPoint_apply, mul_pow, ← Complex.exp_natCast_mul]
  rw [mul_div_mul_comm, ← Complex.exp_sub]; congr 2; push_cast; ring

private noncomputable def torusSeriesTerm {d : ℕ} (F : MvPowerSeries (Fin d) ℝ) (r : Fin d → ℝ)
    (κ n : Fin d →₀ ℕ) (θ : Fin d → ℝ) : ℂ :=
  (((MvPowerSeries.coeff n F : ℝ) : ℂ) * ∏ j : Fin d, Complex.torusPoint r θ j ^ (n j)) /
    ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j)

private noncomputable def torusSeriesBound {d : ℕ} (F : MvPowerSeries (Fin d) ℝ) (r : Fin d → ℝ)
    (κ n : Fin d →₀ ℕ) : ℝ :=
  (|MvPowerSeries.coeff n F| * ∏ j : Fin d, r j ^ (n j)) / ∏ j : Fin d, r j ^ (κ j)

private lemma torus_series_data {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    Summable (torusSeriesBound F r κ) ∧
      (∀ n θ, ‖torusSeriesTerm F r κ n θ‖ ≤ torusSeriesBound F r κ n) ∧
      (∀ n, Continuous (torusSeriesTerm F r κ n)) ∧
      ((fun θ : Fin d → ℝ ↦ F.evalComplex (Complex.torusPoint r θ) /
        ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j)) =
          fun θ ↦ ∑' n, torusSeriesTerm F r κ n θ) := by
  let D : ℝ := ∏ j : Fin d, r j ^ (κ j)
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ pow_pos (hr j) _
  have hb_sum : Summable (torusSeriesBound F r κ) := Summable.div_const
    (by simpa [onClosedPolydisc_def, fun j ↦ abs_of_pos (hr j)] using hF) D
  have hg_norm : ∀ n θ, ‖torusSeriesTerm F r κ n θ‖ ≤ torusSeriesBound F r κ n := fun n θ ↦
    le_of_eq <| by simp only [torusSeriesTerm, torusSeriesBound, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_prod, norm_pow,
      Complex.norm_torusPoint_apply_of_nonneg (fun j ↦ (hr j).le)]
  have hcont_tp : ∀ j : Fin d, Continuous (fun θ : Fin d → ℝ ↦ Complex.torusPoint r θ j) :=
    fun j ↦ by
      simp_rw [Complex.torusPoint_apply]
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))))
  have hg_cont : ∀ n, Continuous (torusSeriesTerm F r κ n) := fun n ↦ by
    refine Continuous.div (continuous_const.mul (cont_finset_prod _ fun j _ ↦ (hcont_tp j).pow _))
      (cont_finset_prod _ fun j _ ↦ (hcont_tp j).pow _) fun θ ↦ ?_
    have hnorm : ‖∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j)‖ = D := by
      simp [D, norm_prod, fun j ↦ abs_of_pos (hr j)]
    exact norm_ne_zero_iff.mp (hnorm.symm ▸ hD_pos.ne')
  refine ⟨hb_sum, hg_norm, hg_cont, ?_⟩
  ext θ; simp only [evalComplex_def, torusSeriesTerm, div_eq_mul_inv, tsum_mul_right]

/-- Integrability of the Cauchy kernel $F(z(r,\theta)) / \prod_j z(r,\theta)_j^{\kappa_j}$ on the
torus domain $(-\pi, \pi]^d$. -/
theorem integrableOn_evalComplex_div_torusPoint_pow_Ioc {d : ℕ} {F : MvPowerSeries (Fin d) ℝ}
    {r : Fin d → ℝ} (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    IntegrableOn (fun θ : Fin d → ℝ ↦
      F.evalComplex (Complex.torusPoint r θ) / ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j))
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi) := by
  let T : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi
  have hT_lt : volume T < ⊤ := by
    rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ by simp
  have : IsFiniteMeasure (volume.restrict T) := ⟨by simpa using hT_lt⟩
  obtain ⟨hb_sum, hg_norm, hg_cont, heq⟩ := torus_series_data hr hF κ
  rw [IntegrableOn, heq]
  refine (integrable_const (∑' n, torusSeriesBound F r κ n)).mono'
    (continuous_tsum hg_cont hb_sum hg_norm).aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  have hgn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hg_norm n θ) hb_sum
  exact (norm_tsum_le_tsum_norm hgn).trans (hgn.tsum_mono hb_sum fun n ↦ hg_norm n θ)

/-- Integrability of the Cauchy kernel $F(z(r,\theta)) / \prod_j z(r,\theta)_j^{\kappa_j}$ on the
closed cube $[-\pi, \pi]^d$. -/
theorem integrableOn_evalComplex_div_torusPoint_pow_Icc {d : ℕ} {F : MvPowerSeries (Fin d) ℝ}
    {r : Fin d → ℝ} (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    IntegrableOn (fun θ : Fin d → ℝ ↦
      F.evalComplex (Complex.torusPoint r θ) / ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j))
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
  rw [IntegrableOn, ← restrict_pi_Ioc_eq_Icc]
  exact integrableOn_evalComplex_div_torusPoint_pow_Ioc hr hF κ

/-- Polydisc torus Fourier--Cauchy coefficient extraction on $(-\pi, \pi]^d$. -/
theorem coeff_eq_torus_integral_Ioc {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    ((MvPowerSeries.coeff κ F : ℝ) : ℂ) = (1 / (2 * Real.pi : ℂ) ^ d) *
      ∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi),
        F.evalComplex (Complex.torusPoint r θ) / ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j) := by
  have := countable_finsupp_nat d
  let T : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi
  let μ : Measure (Fin d → ℝ) := volume.restrict T
  have hT_lt : volume T < ⊤ := by
    rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ by simp
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hT_lt⟩
  obtain ⟨hb_sum, hg_norm, hg_cont, heq⟩ := torus_series_data hr hF κ
  have hhasSum : HasSum (fun n ↦ ∫ θ, torusSeriesTerm F r κ n θ ∂μ)
      (∫ θ, (∑' n, torusSeriesTerm F r κ n θ) ∂μ) :=
    hasSum_integral_of_dominated_convergence (fun n _ ↦ torusSeriesBound F r κ n)
      (fun n ↦ (hg_cont n).aestronglyMeasurable) (fun n ↦ Eventually.of_forall (hg_norm n))
      (Eventually.of_forall fun _ ↦ hb_sum) (integrable_const (∑' n, torusSeriesBound F r κ n))
      (Eventually.of_forall fun θ ↦ (hb_sum.of_norm_bounded fun n ↦ hg_norm n θ).hasSum)
  have hterm_int : ∀ n : Fin d →₀ ℕ, (∫ θ, torusSeriesTerm F r κ n θ ∂μ) =
      if n = κ then (2 * Real.pi : ℂ) ^ d * ((MvPowerSeries.coeff κ F : ℝ) : ℂ) else 0 := fun n ↦ by
    let fcoord : Fin d → ℝ → ℂ := fun j t ↦ ((r j : ℂ) ^ (n j) / (r j : ℂ) ^ (κ j)) *
      Complex.exp (Complex.I * (((n j : ℤ) - (κ j : ℤ) : ℤ) : ℂ) * (t : ℂ))
    have hgn : torusSeriesTerm F r κ n =
        fun θ ↦ ((MvPowerSeries.coeff n F : ℝ) : ℂ) * ∏ j : Fin d, fcoord j (θ j) := by
      ext θ; simp only [torusSeriesTerm, fcoord, mul_div_assoc, torusTerm_eq r n κ θ]
    rw [hgn, integral_const_mul, show μ = Measure.pi
      (fun _ : Fin d ↦ volume.restrict (Set.Ioc (-Real.pi) Real.pi)) from
        Measure.restrict_pi_pi (μ := fun _ ↦ volume) _,
      integral_fintype_prod_eq_prod (f := fcoord)]
    by_cases hnk : n = κ
    · subst hnk
      simp only [fcoord, ↓reduceIte, sub_self, integral_const_mul, integral_Ioc_cexp_int_mul]
      rw [Finset.prod_congr rfl fun j _ ↦ by
        rw [div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hr j).ne')), one_mul]]
      simp [mul_comm]
    · simp only [hnk, ↓reduceIte]
      have hex : ∃ j : Fin d, n j ≠ κ j := by
        by_contra hall; exact hnk (Finsupp.ext fun j ↦ Classical.not_not.mp (mt (⟨j, ·⟩) hall))
      obtain ⟨j₀, hj₀⟩ := hex
      have hsub_ne : (n j₀ : ℤ) - (κ j₀ : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hj₀)
      have hzero : (∫ t in Set.Ioc (-Real.pi) Real.pi, fcoord j₀ t) = 0 := by
        simp only [fcoord, integral_const_mul, integral_Ioc_cexp_int_mul,
          ite_eq_right_iff.mpr (fun h ↦ (hsub_ne h).elim), mul_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
  change _ = (1 / (2 * Real.pi : ℂ) ^ d) * ∫ θ, _ ∂μ
  rw [heq, ← hhasSum.tsum_eq]; simp_rw [hterm_int]; rw [tsum_ite_eq]
  field_simp [pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]

/-- Real-part form of polydisc torus Fourier--Cauchy coefficient extraction on $(-\pi, \pi]^d$. -/
theorem coeff_eq_re_torus_integral_Ioc {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    MvPowerSeries.coeff κ F = (1 / (2 * Real.pi) ^ d) *
      (∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (-Real.pi) Real.pi),
        F.evalComplex (Complex.torusPoint r θ) /
          ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j)).re := by
  have h := congr_arg Complex.re (coeff_eq_torus_integral_Ioc hr hF κ)
  rwa [Complex.ofReal_re, show (1 / (2 * Real.pi : ℂ) ^ d) =
    ((1 / (2 * Real.pi) ^ d : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at h

/-- Polydisc torus Fourier--Cauchy coefficient extraction on $[-\pi, \pi]^d$. -/
theorem coeff_eq_torus_integral_Icc {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    ((MvPowerSeries.coeff κ F : ℝ) : ℂ) = (1 / (2 * Real.pi : ℂ) ^ d) *
      ∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi),
        F.evalComplex (Complex.torusPoint r θ) / ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j) := by
  rw [← restrict_pi_Ioc_eq_Icc]; exact coeff_eq_torus_integral_Ioc hr hF κ

/-- Real-part form of polydisc torus Fourier--Cauchy coefficient extraction on $[-\pi, \pi]^d$. -/
theorem coeff_eq_re_torus_integral_Icc {d : ℕ} {F : MvPowerSeries (Fin d) ℝ} {r : Fin d → ℝ}
    (hr : ∀ j, 0 < r j) (hF : F.OnClosedPolydisc r) (κ : Fin d →₀ ℕ) :
    MvPowerSeries.coeff κ F = (1 / (2 * Real.pi) ^ d) *
      (∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi),
        F.evalComplex (Complex.torusPoint r θ) /
          ∏ j : Fin d, Complex.torusPoint r θ j ^ (κ j)).re := by
  rw [← restrict_pi_Ioc_eq_Icc]; exact coeff_eq_re_torus_integral_Ioc hr hF κ

end MvPowerSeries

/-! ### Laplace Asymptotics for Positive-Definite Real-Part Hessians -/

namespace Matrix

/-- The full-space complex Gaussian integral
$\mathcal{G}(H) = \int_{\mathbb{R}^d} \exp(-\frac{1}{2} \sum_{j,k} H_{j,k} u_j u_k) \, du$. -/
noncomputable def complexGaussianIntegral {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∫ u : Fin d → ℝ,
    Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ))

/-- Unfolding definition of `Matrix.complexGaussianIntegral`. -/
theorem complexGaussianIntegral_def {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) :
    complexGaussianIntegral H = ∫ u : Fin d → ℝ,
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ)) := by
  rfl

private lemma re_quadForm_eq_dotProduct {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℝ) :
    (∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ)).re =
      dotProduct u ((H.map Complex.re).mulVec u) := by
  simp only [Complex.re_sum, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_re]; ring

/-- Integrability of $\exp(-\frac{1}{2} \sum_{j,k} H_{j,k} u_j u_k)$ on $\mathbb{R}^d$ when
$\mathrm{Re}\,H$ is positive definite. -/
theorem integrable_cexp_neg_quad_of_re_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hP : (H.map Complex.re).PosDef) :
    Integrable (fun u : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ))) := by
  have hcont : Continuous (fun u : Fin d → ℝ ↦
      Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (cont_finset_sum _ fun j _ ↦ cont_finset_sum _ fun k _ ↦
        ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j))).mul
          (Complex.continuous_ofReal.comp (continuous_apply k)))))
  refine hP.integrable_exp_neg_dotProduct_mulVec_div_two.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr (le_of_eq ?_)
  rw [show (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ)) =
    ((-1 / 2 : ℝ) : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul, re_quadForm_eq_dotProduct]; ring

private lemma ofReal_div_slitPlane_cpow {a : ℝ} {w : ℂ} (ha : 0 < a) (hw : w ∈ Complex.slitPlane)
    (r : ℂ) : ((a : ℂ) / w) ^ r = (a : ℂ) ^ r / w ^ r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hwinv_ne : w⁻¹ ≠ 0 := inv_ne_zero (Complex.slitPlane_ne_zero hw)
  rw [div_eq_mul_inv, Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hwinv_ne),
    Complex.log_ofReal_mul ha hwinv_ne, Complex.ofReal_log ha.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero ha_ne, ← Complex.cpow_def_of_ne_zero hwinv_ne,
    Complex.inv_cpow w r (Complex.slitPlane_arg_ne_pi hw), div_eq_mul_inv]

/-- Simultaneous spectral evaluation of `Matrix.complexGaussianIntegral` for symmetric $H$ with
positive-definite real part $P = \mathrm{Re}\,H$. -/
theorem complexGaussianIntegral_eq_of_re_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_symm : H.IsSymm) (hP : (H.map Complex.re).PosDef) :
    ∃ μ : Fin d → ℝ,
      H.det = (((H.map Complex.re).det : ℝ) : ℂ) * ∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) ∧
        complexGaussianIntegral H = (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) /
          (((Real.sqrt (H.map Complex.re).det : ℝ) : ℂ) *
            ∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ)) := by
  let P : Matrix (Fin d) (Fin d) ℝ := H.map Complex.re
  let Q : Matrix (Fin d) (Fin d) ℝ := H.map Complex.im
  obtain ⟨U, hUtU, hUUt, hPspec, -⟩ := isHermitian_ortho_diag hP.isHermitian
  let ev : Fin d → ℝ := hP.isHermitian.eigenvalues
  change P = U * Matrix.diagonal ev * Uᵀ at hPspec
  let Dinv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (ev i))⁻¹)
  let PinvSqrt : Matrix (Fin d) (Fin d) ℝ := U * Dinv * Uᵀ
  have hPinvSqrt_symm : PinvSqrtᵀ = PinvSqrt := by
    simp [PinvSqrt, Dinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hQ_symm : Qᵀ = Q := Matrix.ext fun j k ↦
    congr_arg Complex.im (congr_fun (congr_fun hH_symm j) k)
  let S : Matrix (Fin d) (Fin d) ℝ := PinvSqrt * Q * PinvSqrt
  have hS_herm : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; change Sᵀ = S
    simp [S, Matrix.transpose_mul, hPinvSqrt_symm, hQ_symm, Matrix.mul_assoc]
  obtain ⟨V, hVtV, -, -, hSspec⟩ := isHermitian_ortho_diag hS_herm
  let μ : Fin d → ℝ := hS_herm.eigenvalues
  let W : Matrix (Fin d) (Fin d) ℝ := PinvSqrt * V
  have hP_cong : PinvSqrt * P * PinvSqrt = 1 := by
    have hD2 : Dinv * Matrix.diagonal ev * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hev : 0 < ev i := hP.eigenvalues_pos i
        field_simp [(Real.sqrt_pos.mpr hev).ne']; linarith [Real.mul_self_sqrt hev.le]
      · simp [hij]
    calc PinvSqrt * P * PinvSqrt
        = U * (Dinv * (Uᵀ * U) * Matrix.diagonal ev * (Uᵀ * U) * Dinv) * Uᵀ := by
          rw [hPspec]; simp [PinvSqrt, Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, Matrix.mul_one, hD2, Matrix.mul_one, hUUt]
  have hWPW : Wᵀ * P * W = 1 := by
    calc Wᵀ * P * W = Vᵀ * (PinvSqrt * P * PinvSqrt) * V := by
          simp [W, Matrix.transpose_mul, hPinvSqrt_symm, Matrix.mul_assoc]
      _ = 1 := by rw [hP_cong, Matrix.mul_one, hVtV]
  have hWQW : Wᵀ * Q * W = Matrix.diagonal μ := by
    simpa [W, S, Matrix.transpose_mul, hPinvSqrt_symm, Matrix.mul_assoc] using hSspec
  have hUdet_sq : U.det * U.det = 1 := by
    nth_rw 1 [← Matrix.det_transpose U]; rw [← Matrix.det_mul, hUtU, Matrix.det_one]
  have hVdet_sq : V.det * V.det = 1 := by
    nth_rw 1 [← Matrix.det_transpose V]; rw [← Matrix.det_mul, hVtV, Matrix.det_one]
  have hPdet : P.det = ∏ i : Fin d, ev i := by
    simpa [ev] using hP.isHermitian.det_eq_prod_eigenvalues
  have hDinv_det : Dinv.det = (Real.sqrt P.det)⁻¹ := by
    rw [Matrix.det_diagonal, hPdet, Real.sqrt_prod _ (fun i _ ↦ (hP.eigenvalues_pos i).le),
      Finset.prod_inv_distrib]
  have hPinvSqrt_det : PinvSqrt.det = (Real.sqrt P.det)⁻¹ := by
    simp only [PinvSqrt, Matrix.det_mul, Matrix.det_transpose]
    linear_combination Dinv.det * hUdet_sq + hDinv_det
  have hWdet_pos_inv : 0 < (Real.sqrt P.det)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hP.det_pos)
  have hWdet_abs : |W.det| = (Real.sqrt P.det)⁻¹ := by
    have hVabs : |V.det| = 1 := by nlinarith [abs_nonneg V.det, sq_abs V.det]
    rw [Matrix.det_mul, abs_mul, hPinvSqrt_det, hVabs, mul_one, abs_of_pos hWdet_pos_inv]
  have hWdet_sq : W.det ^ 2 = (P.det)⁻¹ := by
    rw [← sq_abs, hWdet_abs, inv_pow, Real.sq_sqrt hP.det_pos.le]
  let WC : Matrix (Fin d) (Fin d) ℂ := W.map Complex.ofRealHom
  let PC : Matrix (Fin d) (Fin d) ℂ := P.map Complex.ofRealHom
  let QC : Matrix (Fin d) (Fin d) ℂ := Q.map Complex.ofRealHom
  have hH_split : H = PC + Complex.I • QC := Matrix.ext fun j k ↦ by
    simp only [P, Q, PC, QC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul]; rw [mul_comm Complex.I, Complex.re_add_im]
  have hWHW : WCᵀ * H * WC = Matrix.diagonal (fun j ↦ 1 + Complex.I * (μ j : ℂ)) := by
    have h1 : WCᵀ * PC * WC = 1 := by
      simpa [WC, PC, Complex.ofRealHom.map_matrix_mul, Matrix.transpose_map] using
        congr_arg (Matrix.map · Complex.ofRealHom) hWPW
    have h2 : WCᵀ * QC * WC = Matrix.diagonal (fun j ↦ (μ j : ℂ)) := by
      have hm := congr_arg (Matrix.map · Complex.ofRealHom) hWQW
      ext j k; replace hm := congr_fun (congr_fun hm j) k
      by_cases hjk : j = k <;> simpa [WC, QC, Complex.ofRealHom.map_matrix_mul,
        Matrix.transpose_map, Matrix.diagonal_apply, hjk] using hm
    calc WCᵀ * H * WC = WCᵀ * PC * WC + Complex.I • (WCᵀ * QC * WC) := by
          rw [hH_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = Matrix.diagonal (fun j ↦ 1 + Complex.I * (μ j : ℂ)) := by
          rw [h1, h2]; ext j k; by_cases hjk : j = k <;> simp [hjk]
  have hdet_eq : H.det = ((P.det : ℝ) : ℂ) * ∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) := by
    have hd := congr_arg Matrix.det hWHW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
    have hWC_sq : WC.det * WC.det = ((P.det : ℝ) : ℂ)⁻¹ := by
      have hWC_det : WC.det = (W.det : ℂ) := by
        simpa [WC, RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom W).symm
      rw [hWC_det, ← sq, ← Complex.ofReal_pow, hWdet_sq, Complex.ofReal_inv]
    calc H.det = ((P.det : ℝ) : ℂ) * ((WC.det * WC.det) * H.det) := by
          rw [hWC_sq, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hP.det_pos.ne')]
      _ = ((P.det : ℝ) : ℂ) * ∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) := by
          rw [show (WC.det * WC.det) * H.det = WC.det * H.det * WC.det by ring, hd]
  refine ⟨μ, hdet_eq, ?_⟩
  have hWunit : IsUnit W.det :=
    isUnit_iff_ne_zero.mpr (abs_ne_zero.mp (hWdet_abs.symm ▸ hWdet_pos_inv.ne'))
  have hsurj : (fun y ↦ W.mulVec y) '' Set.univ = Set.univ := Set.eq_univ_of_forall fun x ↦
    ⟨W⁻¹.mulVec x, trivial, by
      dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hWunit, Matrix.one_mulVec]⟩
  have hcov := integral_mulVec_det' hWunit MeasurableSet.univ (fun u : Fin d → ℝ ↦
    Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ)))
  rw [hsurj, hWdet_abs] at hcov; simp only [setIntegral_univ] at hcov
  rw [complexGaussianIntegral_def, hcov]; simp_rw [Complex.real_smul]; rw [integral_const_mul]
  let b : Fin d → ℂ := fun j ↦ (1 + Complex.I * (μ j : ℂ)) / 2
  have hb : ∀ j : Fin d, 0 < (b j).re := fun j ↦ by simp [b]
  have hquad_y : ∀ y : Fin d → ℝ,
      (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d,
          H j k * ((W.mulVec y) j : ℂ) * ((W.mulVec y) k : ℂ)) =
        -∑ j : Fin d, b j * (y j : ℂ) ^ 2 + ∑ j : Fin d, (0 : ℂ) * (y j : ℂ) := fun y ↦ by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    let yc : Fin d → ℂ := fun j ↦ (y j : ℂ)
    let w : Fin d → ℂ := WC.mulVec yc
    have hWy : ∀ j : Fin d, ((W.mulVec y) j : ℂ) = w j := fun j ↦ by
      simp [w, WC, yc, Matrix.mulVec, dotProduct]
    have hdot : (∑ j : Fin d, ∑ k : Fin d,
          H j k * ((W.mulVec y) j : ℂ) * ((W.mulVec y) k : ℂ)) = dotProduct w (H.mulVec w) := by
      simp_rw [hWy]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdot, show w = WC.mulVec yc from rfl, dot_mulVec_left' WC yc, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hWHW]
    simp only [dotProduct, Matrix.mulVec_diagonal, b, yc, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hquad_y]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb (fun _ ↦ 0)]
  simp only [sq, zero_mul, zero_div, Complex.exp_zero, mul_one]
  have hprod_eq : (∏ j : Fin d, ((Real.pi : ℂ) / b j) ^ (1 / 2 : ℂ)) =
      ((2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ)) /
        ∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := by
    have hterm : ∀ j : Fin d, ((Real.pi : ℂ) / b j) ^ (1 / 2 : ℂ) =
        ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) / (1 + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ) := fun j ↦ by
      have hw_slit : 1 + Complex.I * (μ j : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
      rw [show (Real.pi : ℂ) / b j = ((2 * Real.pi : ℝ) : ℂ) / (1 + Complex.I * (μ j : ℂ)) by
        simp only [b, Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [Complex.slitPlane_ne_zero hw_slit],
        ofReal_div_slitPlane_cpow (mul_pos zero_lt_two Real.pi_pos) hw_slit (1 / 2 : ℂ)]; simp
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; congr 1
    have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h2pi_pos, ← Complex.ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pi_pos, Complex.ofReal_cpow h2pi_pos]; congr 1; push_cast; ring
  rw [hprod_eq, Complex.ofReal_inv]; change (((Real.sqrt P.det : ℝ) : ℂ))⁻¹ * _ = _; ring

/-- Non-vanishing of the determinant and complex Gaussian integral when $\mathrm{Re}\,H$ is
positive definite. -/
theorem complexGaussianIntegral_ne_zero_of_re_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_symm : H.IsSymm) (hP : (H.map Complex.re).PosDef) :
    complexGaussianIntegral H ≠ 0 ∧ H.det ≠ 0 := by
  obtain ⟨μ, hdet, hint⟩ := complexGaussianIntegral_eq_of_re_posDef hH_symm hP
  have h1_ne : ∀ j : Fin d, 1 + Complex.I * (μ j : ℂ) ≠ 0 := fun j h ↦ by
    have := congr_arg Complex.re h; simp at this
  have h2pi_ne : (2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hprod_sqrt_ne : (∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (h1_ne j)
  exact ⟨hint ▸ div_ne_zero h2pi_ne (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP.det_pos).ne') hprod_sqrt_ne),
    hdet ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hP.det_pos.ne')
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ h1_ne j)⟩

private lemma two_pi_cpow_half_sq (d : ℕ) :
    ((2 * Real.pi : ℂ) ^ ((d : ℝ) / 2 : ℂ)) ^ 2 = (2 * Real.pi : ℂ) ^ d := by
  have h2pi_pos : (0 : ℝ) ≤ 2 * Real.pi := mul_nonneg zero_le_two Real.pi_pos.le
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by simp,
    show ((d : ℝ) / 2 : ℂ) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow h2pi_pos, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul h2pi_pos, show (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) by push_cast; ring,
    Real.rpow_natCast, Complex.ofReal_pow]

/-- Square identity $\mathcal{G}(H)^2 = (2\pi)^d / \det H$ for symmetric $H$ with
$\mathrm{Re}\,H$ positive definite. -/
theorem sq_complexGaussianIntegral_of_re_posDef {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_symm : H.IsSymm) (hP : (H.map Complex.re).PosDef) :
    complexGaussianIntegral H ^ 2 = (2 * Real.pi : ℂ) ^ d / H.det := by
  obtain ⟨μ, hdet, hint⟩ := complexGaussianIntegral_eq_of_re_posDef hH_symm hP
  rw [hint, hdet, div_pow, mul_pow, ← Finset.prod_pow, two_pi_cpow_half_sq,
    ← Complex.ofReal_pow, Real.sq_sqrt hP.det_pos.le]
  have hsq_prod : (∏ j : Fin d, ((1 + Complex.I * (μ j : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) =
      ∏ j : Fin d, (1 + Complex.I * (μ j : ℂ)) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [one_div]
  rw [hsq_prod]

/-- For a real symmetric positive-definite matrix $H_0$, `Matrix.complexGaussianIntegral` recovers
$\sqrt{(2\pi)^d / \det H_0}$. -/
theorem complexGaussianIntegral_map_ofReal {d : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℝ}
    (hH₀ : H₀.PosDef) : complexGaussianIntegral (H₀.map Complex.ofReal) =
      ((Real.sqrt ((2 * Real.pi) ^ d / H₀.det) : ℝ) : ℂ) := by
  rw [complexGaussianIntegral_def]
  have hc := hH₀.integral_cexp_neg_quad_add_linear (fun _ ↦ 0)
  simpa only [Matrix.map_apply, zero_mul, mul_zero, Finset.sum_const_zero, Complex.exp_zero,
    mul_one, add_zero] using hc

private lemma tendsto_rpow_half_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
  have hscale := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
    have hdiv := hscale.const_mul ((δ ^ d)⁻¹); simp only [mul_zero] at hdiv
    refine hdiv.congr fun n ↦ ?_
    change (δ ^ d)⁻¹ * (((n : ℝ) * δ) ^ d * Real.exp (-((n : ℝ) * δ))) = _
    rw [neg_mul]; field_simp [pow_ne_zero d hδ.ne']; ring
  refine squeeze_zero_norm' ?_ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (by linarith [Nat.cast_nonneg (α := ℝ) d])

/-- Multivariate Laplace method when $\mathrm{Re}\,H$ is positive definite under cubic Taylor
remainder $\varphi(x) - \frac{1}{2} x^T H x = O(\|x\|^3)$. -/
theorem tendsto_laplace_of_re_posDef {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hφ0 : φ 0 = 0) (hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH_posDef : (H.map Complex.re).PosDef)
    (hφ_taylor : (fun x : Fin d → ℝ ↦
      φ x - (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (x j : ℂ) * (x k : ℂ)) =O[𝓝 0]
        (fun x ↦ ‖x‖ ^ 3)) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 (complexGaussianIntegral H * A 0)) := by
  by_cases hd : d = 0
  · subst hd
    have hC_univ : C = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rw [Subsingleton.elim x 0]; exact mem_of_mem_nhds hC_nhds
    have hG1 : complexGaussianIntegral H = 1 := by
      rw [complexGaussianIntegral_def, show (fun u : Fin 0 → ℝ ↦
        Complex.exp (-(1 / 2 : ℂ) * ∑ j : Fin 0, ∑ k : Fin 0, H j k * (u j : ℂ) * (u k : ℂ))) =
          fun _ ↦ ∏ _ : Fin 0, (1 : ℂ) by ext; simp,
        volume_pi, integral_fintype_prod_eq_prod (f := fun (_ : Fin 0) (_ : ℝ) ↦ (1 : ℂ))]; simp
    have hconst : ∀ n : ℕ, (((n : ℝ) ^ (((0 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x) = A 0 := fun n ↦ by
      rw [hC_univ, setIntegral_univ, Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one,
        one_mul, show (fun x : Fin 0 → ℝ ↦ A x * Complex.exp (-(n : ℂ) * φ x)) =
          fun _ ↦ A 0 * ∏ _ : Fin 0, (1 : ℂ) by ext x; rw [Subsingleton.elim x 0, hφ0]; simp,
        integral_const_mul, volume_pi,
        integral_fintype_prod_eq_prod (f := fun (_ : Fin 0) (_ : ℝ) ↦ (1 : ℂ))]; simp
    simp_rw [hconst, hG1, one_mul]; exact tendsto_const_nhds
  let P : Matrix (Fin d) (Fin d) ℝ := H.map Complex.re
  obtain ⟨c₀, hc₀_pos, hP_lower⟩ := posDef_lower' hH_posDef
  let qH : (Fin d → ℝ) → ℂ := fun x ↦
    (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (x j : ℂ) * (x k : ℂ)
  obtain ⟨K₀, hK₀⟩ := hφ_taylor.bound
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hK_bound : ∀ᶠ x in 𝓝 (0 : Fin d → ℝ), ‖φ x - qH x‖ ≤ K * ‖x‖ ^ 3 := by
    filter_upwards [hK₀] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 3)] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (by positivity))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hC_nhds hK_bound)
  let r : ℝ := min r₀ (c₀ / (4 * K))
  have hr_pos : 0 < r := lt_min hr₀_pos (by positivity)
  have hball_sub_C : Metric.ball (0 : Fin d → ℝ) r ⊆ C :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans fun x hx ↦ (hr₀_sub hx).1
  have hre_ball : ∀ x ∈ Metric.ball (0 : Fin d → ℝ) r,
      (c₀ / 4) * ∑ j : Fin d, x j ^ 2 ≤ (φ x).re := fun x hx ↦ by
    have hx_tay := (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hx)).2
    have hnx : ‖x‖ ≤ c₀ / (4 * K) :=
      (by simpa [dist_zero_right] using hx : ‖x‖ < r).le.trans (min_le_right _ _)
    have hrem : |(φ x - qH x).re| ≤ (c₀ / 4) * ∑ j : Fin d, x j ^ 2 :=
      (Complex.abs_re_le_norm _).trans <| (hx_tay.trans_eq (by ring)).trans <| mul_le_mul
        ((mul_le_mul_of_nonneg_left hnx hK_pos.le).trans_eq (by field_simp [hK_pos.ne']))
        (norm_sq_le_sum_sq x) (sq_nonneg _) (by positivity)
    have hq_re : (c₀ / 2) * ∑ j : Fin d, x j ^ 2 ≤ (qH x).re := by
      have hre : (qH x).re = (1 / 2 : ℝ) * dotProduct x (P.mulVec x) := by
        rw [show qH x = ((1 / 2 : ℝ) : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (x j : ℂ) * (x k : ℂ)
          by simp [qH], Complex.re_ofReal_mul, re_quadForm_eq_dotProduct]
      linarith [hP_lower x]
    have hsub_re : (φ x).re = (qH x).re + (φ x - qH x).re := by simp
    linarith [(abs_le.mp hrem).1]
  obtain ⟨M₀, hM₀⟩ := hC_compact.exists_bound_of_continuousOn hA_cont
  let M_A : ℝ := max M₀ 0
  have hM_A_nonneg : 0 ≤ M_A := le_max_right M₀ 0
  have hA_bound : ∀ x ∈ C, ‖A x‖ ≤ M_A := fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
  let Kr : Set (Fin d → ℝ) := C \ Metric.ball 0 r
  have hKr_compact : IsCompact Kr := hC_compact.diff Metric.isOpen_ball
  have hInt_C : ∀ n : ℕ, IntegrableOn (fun x ↦ A x * Complex.exp (-(n : ℂ) * φ x)) C := fun n ↦
    (hA_cont.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hφ_cont))).integrableOn_compact hC_compact
  have hsplit : ∀ n : ℕ, (∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x)) =
      (∫ x in Metric.ball 0 r, A x * Complex.exp (-(n : ℂ) * φ x)) +
        (∫ x in Kr, A x * Complex.exp (-(n : ℂ) * φ x)) := fun n ↦ by
    rw [← Set.union_sdiff_cancel hball_sub_C]
    exact setIntegral_union Set.disjoint_sdiff_right hKr_compact.isClosed.measurableSet
      ((hInt_C n).mono_set hball_sub_C) ((hInt_C n).mono_set Set.sdiff_subset)
  have htail : Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ∫ x in Kr, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 0) := by
    rcases Kr.eq_empty_or_nonempty with hKr_emp | hKr_ne
    · simp [hKr_emp]
    · obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := hKr_compact.exists_isMinOn hKr_ne
        ((Complex.continuous_re.comp_continuousOn hφ_cont).mono Set.sdiff_subset)
      have hδ₀_pos : 0 < (φ xmin).re :=
        hφ_pos xmin hxmin_mem.1 (fun h0 ↦ hxmin_mem.2 (h0 ▸ Metric.mem_ball_self hr_pos))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ((tendsto_rpow_half_mul_exp_neg hδ₀_pos d).const_mul
          (M_A * volume.real Kr) |>.trans (by simp)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      have hint_bound : ‖∫ x in Kr, A x * Complex.exp (-(n : ℂ) * φ x)‖ ≤
          (M_A * Real.exp (-(n : ℝ) * (φ xmin).re)) * volume.real Kr := by
        refine norm_setIntegral_le_of_norm_le_const hKr_compact.measure_lt_top fun x hx ↦ ?_
        rw [norm_mul, Complex.norm_exp]
        refine mul_le_mul (hA_bound x hx.1) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM_A_nonneg
        have hmin_x : (φ xmin).re ≤ (φ x).re := hxmin_min hx
        rw [show (-(n : ℂ) * φ x).re = -(n : ℝ) * (φ x).re by
          rw [show -(n : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (mul_le_mul_of_nonneg_left hint_bound
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by ring)
  have hlocal : Tendsto (fun n : ℕ ↦ (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x in Metric.ball 0 r, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 (complexGaussianIntegral H * A 0)) := by
    let Fn : ℕ → (Fin d → ℝ) → ℂ := fun n u ↦ if n = 0 then 0 else
      Set.indicator (Metric.ball 0 (r * Real.sqrt (n : ℝ))) (fun v ↦ A ((Real.sqrt (n : ℝ))⁻¹ • v) *
        Complex.exp (-(n : ℂ) * φ ((Real.sqrt (n : ℝ))⁻¹ • v))) u
    let bound : (Fin d → ℝ) → ℝ := fun u ↦ M_A * Real.exp (-(c₀ / 4) * ∑ j : Fin d, u j ^ 2)
    have hbound_int : Integrable bound := by
      rw [show bound = fun u : Fin d → ℝ ↦ M_A * ∏ j : Fin d, Real.exp (-(c₀ / 4) * u j ^ 2) by
        ext u; simp only [bound, ← Real.exp_sum, Finset.mul_sum]]
      exact (Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-(c₀ / 4) * t ^ 2))
        fun _ ↦ integrable_exp_neg_mul_sq (by positivity)).const_mul M_A
    have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) volume := fun n ↦ by
      by_cases hn : n = 0
      · simp [Fn, hn, aestronglyMeasurable_const]
      · simp only [Fn, hn, ↓reduceIte]
        have hsn_pos : 0 < Real.sqrt (n : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        let sc : (Fin d → ℝ) → (Fin d → ℝ) := fun v ↦ (Real.sqrt (n : ℝ))⁻¹ • v
        have hsc_cont : Continuous sc := by unfold sc; fun_prop
        have hmaps : Set.MapsTo sc (Metric.ball 0 (r * Real.sqrt (n : ℝ))) C := fun v hv ↦ by
          refine hball_sub_C ?_
          simp only [sc, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hsn_pos] at hv ⊢
          rwa [inv_mul_lt_iff₀ hsn_pos, mul_comm]
        have hcont_on : ContinuousOn (fun v ↦ A (sc v) * Complex.exp (-(n : ℂ) * φ (sc v)))
            (Metric.ball 0 (r * Real.sqrt (n : ℝ))) :=
          (hA_cont.comp hsc_cont.continuousOn hmaps).mul (Complex.continuous_exp.comp_continuousOn
            ((hφ_cont.comp hsc_cont.continuousOn hmaps).const_smul (-(n : ℂ))))
        exact (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          (hcont_on.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    have hFn_le : ∀ n : ℕ, ∀ᵐ u ∂volume, ‖Fn n u‖ ≤ bound u := fun n ↦
      Eventually.of_forall fun u ↦ by
        by_cases hn : n = 0
        · simp only [Fn, hn, ↓reduceIte, norm_zero]
          exact mul_nonneg hM_A_nonneg (Real.exp_pos _).le
        · simp only [Fn, hn, ↓reduceIte]
          by_cases hu : u ∈ Metric.ball (0 : Fin d → ℝ) (r * Real.sqrt (n : ℝ))
          · rw [Set.indicator_of_mem hu, norm_mul, Complex.norm_exp]
            have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            have hx_ball : (Real.sqrt (n : ℝ))⁻¹ • u ∈ Metric.ball (0 : Fin d → ℝ) r := by
              simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos hsn_pos] at hu ⊢; rwa [inv_mul_lt_iff₀ hsn_pos, mul_comm]
            refine mul_le_mul (hA_bound _ (hball_sub_C hx_ball)) (Real.exp_le_exp.mpr ?_)
              (Real.exp_pos _).le hM_A_nonneg
            have hre := hre_ball _ hx_ball
            rw [show ∑ j : Fin d, (((Real.sqrt (n : ℝ))⁻¹ • u) j) ^ 2 =
              (n : ℝ)⁻¹ * ∑ j : Fin d, u j ^ 2 by
                simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
                  Real.sq_sqrt hn_pos.le]] at hre
            rw [show (-(n : ℂ) * φ ((Real.sqrt (n : ℝ))⁻¹ • u)).re =
              -(n : ℝ) * (φ ((Real.sqrt (n : ℝ))⁻¹ • u)).re by
                rw [show -(n : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]]
            have hmul := mul_le_mul_of_nonneg_left hre hn_pos.le
            have hcancel : (n : ℝ) * ((c₀ / 4) * ((n : ℝ)⁻¹ * ∑ j : Fin d, u j ^ 2)) =
                (c₀ / 4) * ∑ j : Fin d, u j ^ 2 := by field_simp [hn_pos.ne']
            linarith
          · rw [Set.indicator_of_notMem hu, norm_zero]
            exact mul_nonneg hM_A_nonneg (Real.exp_pos _).le
    have hFn_lim : ∀ᵐ u ∂volume, Tendsto (fun n : ℕ ↦ Fn n u) atTop
        (𝓝 (A 0 * Complex.exp (-(1 / 2 : ℂ) *
          ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ)))) :=
      Eventually.of_forall fun u ↦ by
        have hsqrt_top : Tendsto (fun n : ℕ ↦ r * Real.sqrt (n : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hr_pos (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have hinv_zero : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have hA_lim : Tendsto (fun n : ℕ ↦ A ((Real.sqrt (n : ℝ))⁻¹ • u)) atTop (𝓝 (A 0)) :=
          (hA_cont.continuousAt hC_nhds).tendsto.comp (by simpa using hinv_zero.smul_const u)
        have hexp_lim : Tendsto (fun n : ℕ ↦ -(n : ℂ) * φ ((Real.sqrt (n : ℝ))⁻¹ • u)) atTop
            (𝓝 (-(1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, H j k * (u j : ℂ) * (u k : ℂ))) := by
          have hrem_zero : Tendsto (fun n : ℕ ↦
              -(n : ℂ) * (φ ((Real.sqrt (n : ℝ))⁻¹ • u) - qH ((Real.sqrt (n : ℝ))⁻¹ • u)))
              atTop (𝓝 0) := by
            refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
              (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
              (hinv_zero.const_mul (K * ‖u‖ ^ 3) |>.trans (by simp)))
            filter_upwards [eventually_ge_atTop 1, hsqrt_top.eventually_gt_atTop ‖u‖]
              with n hn hu_lt
            have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
            have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
            have hx_ball : (Real.sqrt (n : ℝ))⁻¹ • u ∈ Metric.ball (0 : Fin d → ℝ) r := by
              simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos hsn_pos]; rwa [inv_mul_lt_iff₀ hsn_pos, mul_comm]
            have htay := (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hx_ball)).2
            rw [norm_mul, norm_neg, Complex.norm_natCast]
            refine (mul_le_mul_of_nonneg_left htay hn_pos.le).trans_eq ?_
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn_pos, mul_pow, inv_pow,
              show Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) by
                rw [pow_succ, Real.sq_sqrt hn_pos.le]]
            field_simp [hn_pos.ne', hsn_pos.ne']
          have hq_ident : ∀ᶠ n : ℕ in atTop, -(n : ℂ) * φ ((Real.sqrt (n : ℝ))⁻¹ • u) =
              -(qH u) + (-(n : ℂ) *
                (φ ((Real.sqrt (n : ℝ))⁻¹ • u) - qH ((Real.sqrt (n : ℝ))⁻¹ • u))) := by
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
            have hinv_sq : ((Real.sqrt (n : ℝ))⁻¹ : ℂ) ^ 2 = ((n : ℂ))⁻¹ := by
              rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hn_pos.le,
                Complex.ofReal_inv, Complex.ofReal_natCast]
            have hn_cne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
            have hq_scale : (n : ℂ) * qH ((Real.sqrt (n : ℝ))⁻¹ • u) = qH u := by
              simp only [qH, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              calc (n : ℂ) * ((1 / 2 : ℂ) * (H j k * (((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (u j : ℂ)) *
                    (((Real.sqrt (n : ℝ))⁻¹ : ℂ) * (u k : ℂ))))
                  = ((n : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℂ) ^ 2)) *
                      ((1 / 2 : ℂ) * (H j k * (u j : ℂ) * (u k : ℂ))) := by ring
                _ = (1 / 2 : ℂ) * (H j k * (u j : ℂ) * (u k : ℂ)) := by
                      rw [hinv_sq, mul_inv_cancel₀ hn_cne, one_mul]
            linear_combination -hq_scale
          simpa [qH, neg_mul] using (tendsto_const_nhds.add hrem_zero).congr'
            (hq_ident.mono fun _ h ↦ h.symm)
        refine (hA_lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp hexp_lim)).congr' ?_
        filter_upwards [eventually_ge_atTop 1, hsqrt_top.eventually_gt_atTop ‖u‖] with n hn hu_lt
        have hu_mem : u ∈ Metric.ball (0 : Fin d → ℝ) (r * Real.sqrt (n : ℝ)) := by
          simpa [dist_zero_right] using hu_lt
        simp [Fn, Nat.pos_iff_ne_zero.mp hn, Set.indicator_of_mem hu_mem]
    have hdct := tendsto_integral_of_dominated_convergence bound hFn_meas hbound_int hFn_le hFn_lim
    rw [integral_const_mul, ← complexGaussianIntegral_def, mul_comm (A 0)] at hdct
    refine hdct.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let Mn : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt (n : ℝ))⁻¹ • 1
    have hMn_det : |Mn.det| = ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        abs_of_pos (pow_pos (inv_pos.mpr hsn_pos) d), inv_pow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * d = d / 2 by ring]
    have hMn_unit : IsUnit Mn.det := isUnit_iff_ne_zero.mpr <| abs_ne_zero.mp <| by
      rw [hMn_det]; exact inv_ne_zero (Real.rpow_pos_of_pos hn_pos _).ne'
    have himg : (fun v ↦ Mn.mulVec v) '' Metric.ball (0 : Fin d → ℝ) (r * Real.sqrt (n : ℝ)) =
        Metric.ball (0 : Fin d → ℝ) r := by
      ext x; simp only [Mn, Matrix.smul_mulVec, Matrix.one_mulVec, Set.mem_image, Metric.mem_ball,
        dist_zero_right]
      refine ⟨fun ⟨v, hv, hvx⟩ ↦ ?_, fun hx ↦ ⟨Real.sqrt (n : ℝ) • x, ?_, ?_⟩⟩
      · rw [← hvx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn_pos]
        rwa [inv_mul_lt_iff₀ hsn_pos, mul_comm]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsn_pos, mul_comm]
        exact mul_lt_mul_of_pos_right hx hsn_pos
      · rw [smul_smul, inv_mul_cancel₀ hsn_pos.ne', one_smul]
    have hcov := integral_mulVec_det'
      (s := Metric.ball (0 : Fin d → ℝ) (r * Real.sqrt (n : ℝ))) hMn_unit
      Metric.isOpen_ball.measurableSet (fun x : Fin d → ℝ ↦ A x * Complex.exp (-(n : ℂ) * φ x))
    rw [himg, hMn_det] at hcov
    simp only [Mn, Matrix.smul_mulVec, Matrix.one_mulVec, Complex.real_smul,
      Complex.ofReal_inv] at hcov
    rw [integral_const_mul] at hcov
    simp only [Fn, hn_ne, ↓reduceIte, integral_indicator Metric.isOpen_ball.measurableSet]
    rw [hcov, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne')]
  simpa only [add_zero] using (hlocal.add htail).congr fun n ↦ by rw [← mul_add, ← hsplit n]

private lemma norm_le_of_fderiv_norm_le {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} {δ M : ℝ} (hM : 0 ≤ M) (hg0 : g 0 = 0) (m : ℕ)
    (hdiff : ∀ z ∈ Metric.ball (0 : E) δ, DifferentiableAt 𝕜 g z)
    (hbound : ∀ z ∈ Metric.ball (0 : E) δ, ‖fderiv 𝕜 g z‖ ≤ M * ‖z‖ ^ m) :
    ∀ x ∈ Metric.ball (0 : E) δ, ‖g x‖ ≤ M * ‖x‖ ^ (m + 1) := fun x hx ↦ by
  have hx_lt : ‖x‖ < δ := by simpa [dist_zero_right] using hx
  let s : Set E := Metric.closedBall 0 ‖x‖
  have hs_ball : s ⊆ Metric.ball 0 δ := fun z hz ↦ by
    simp only [s, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hz ⊢
    exact hz.trans_lt hx_lt
  have h0_mem : (0 : E) ∈ s := by simp [s]
  have hx_mem : x ∈ s := by simp [s]
  have hnorm_sub := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := 𝕜)
    (fun z hz ↦ hdiff z (hs_ball hz))
    (fun z hz ↦ by
      have hz_le : ‖z‖ ≤ ‖x‖ := by simpa [s, dist_zero_right] using hz
      exact (hbound z (hs_ball hz)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le m) hM))
    (convex_closedBall 0 ‖x‖) h0_mem hx_mem
  simpa [hg0, pow_succ, mul_assoc] using hnorm_sub

private lemma isBigO_sub_sndFDeriv_of_contDiffAt_three {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} (hf : ContDiffAt 𝕜 3 f 0) (hf0 : f 0 = 0) (hdf0 : fderiv 𝕜 f 0 = 0) :
    (fun x : E ↦ f x - (1 / 2 : 𝕜) • (fderiv 𝕜 (fderiv 𝕜 f) 0 x x)) =O[𝓝 0]
      (fun x : E ↦ ‖x‖ ^ 3) ∧
    (fun x : E ↦ fderiv 𝕜 f x - fderiv 𝕜 (fderiv 𝕜 f) 0 x) =O[𝓝 0]
      (fun x : E ↦ ‖x‖ ^ 2) := by
  let B : E →L[𝕜] E →L[𝕜] F := fderiv 𝕜 (fderiv 𝕜 f) 0
  have hsymm : IsSymmSndFDerivAt 𝕜 f 0 := hf.isSymmSndFDerivAt (by simp; norm_num)
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (n := 3) (le_refl _) (by simp)
  obtain ⟨δ₀, hδ₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hf_cd_ball : ∀ z ∈ Metric.ball (0 : E) δ₀, ContDiffAt 𝕜 3 f z := fun z hz ↦
    hU_cd.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hball_sub)
  let r : E → F := fun x ↦ f x - (1 / 2 : 𝕜) • (B x x)
  let D₁ : E → (E →L[𝕜] F) := fun x ↦ fderiv 𝕜 f x - B x
  have hB_quad_fderiv : ∀ x : E,
      HasFDerivAt (fun y : E ↦ (1 / 2 : 𝕜) • (B y y)) (B x) x := fun x ↦ by
    refine ((B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (1 / 2 : 𝕜)).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, id_eq]
    have hsym_xv : B v x = B x v := hsymm v x
    rw [hsym_xv, ← two_smul 𝕜 (B x v), smul_smul, one_div,
      inv_mul_cancel₀ (two_ne_zero' 𝕜), one_smul]
  have hr_fderiv : ∀ z ∈ Metric.ball (0 : E) δ₀, HasFDerivAt r (D₁ z) z := fun z hz ↦
    ((hf_cd_ball z hz).differentiableAt (by norm_num)).hasFDerivAt.sub (hB_quad_fderiv z)
  have hD₁_diff_ball : ∀ z ∈ Metric.ball (0 : E) δ₀, DifferentiableAt 𝕜 D₁ z := fun z hz ↦
    (((hf_cd_ball z hz).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)).sub
      B.differentiableAt
  have hfderiv_D₁_0 : fderiv 𝕜 D₁ 0 = 0 :=
    ((((hf_cd_ball 0 (Metric.mem_ball_self hδ₀_pos)).fderiv_right (m := 2) (by norm_num)
      |>.differentiableAt (by norm_num)).hasFDerivAt).sub B.hasFDerivAt).fderiv.trans (sub_self B)
  have hD₂_diff_0 : DifferentiableAt 𝕜 (fderiv 𝕜 D₁) 0 :=
    ((((hf_cd_ball 0 (Metric.mem_ball_self hδ₀_pos)).fderiv_right (m := 2) (by norm_num)).sub
      B.contDiff.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD₂_bigO : (fun z : E ↦ fderiv 𝕜 D₁ z) =O[𝓝 0] (fun z : E ↦ z) := by
    simpa [hfderiv_D₁_0] using hD₂_diff_0.isBigO_sub
  obtain ⟨M₀, hM₀⟩ := hD₂_bigO.bound
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hM₀
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  have hD₁_bound : ∀ x ∈ Metric.ball (0 : E) δ, ‖D₁ x‖ ≤ M * ‖x‖ ^ 2 :=
    norm_le_of_fderiv_norm_le hM_nonneg (by simp [D₁, hdf0]) 1
      (fun z hz ↦ hD₁_diff_ball z (Metric.ball_subset_ball (min_le_left _ _) hz))
      (fun z hz ↦ by
        have hz₁ : ‖fderiv 𝕜 D₁ z‖ ≤ M₀ * ‖z‖ := by
          simpa using hδ₁ (Metric.ball_subset_ball (min_le_right _ _) hz)
        exact (hz₁.trans (mul_le_mul_of_nonneg_right (le_max_left M₀ 0) (norm_nonneg z))).trans_eq
          (by rw [pow_one]))
  have hr_bound : ∀ x ∈ Metric.ball (0 : E) δ, ‖r x‖ ≤ M * ‖x‖ ^ 3 :=
    norm_le_of_fderiv_norm_le hM_nonneg (by simp [r, hf0]) 2
      (fun z hz ↦ (hr_fderiv z (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt)
      (fun z hz ↦ by
        rw [(hr_fderiv z (Metric.ball_subset_ball (min_le_left _ _) hz)).fderiv]
        exact hD₁_bound z hz)
  refine ⟨isBigO_iff.mpr ⟨M, ?_⟩, isBigO_iff.mpr ⟨M, ?_⟩⟩
  · filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 3)]; exact hr_bound x hx
  · filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) 2)]; exact hD₁_bound x hx

/-- $C^3$ convenience form of `Matrix.tendsto_laplace_of_re_posDef` when $\varphi$ is $C^3$ at $0$
with $D\varphi(0) = 0$. -/
theorem tendsto_laplace_of_contDiffAt_three_re_posDef {d : ℕ} {C : Set (Fin d → ℝ)}
    (hC_compact : IsCompact C) (hC_nhds : C ∈ 𝓝 0)
    {A φ : (Fin d → ℝ) → ℂ} (hA_cont : ContinuousOn A C) (hφ_cont : ContinuousOn φ C)
    (hφ_cd : ContDiffAt ℝ 3 φ 0) (hφ0 : φ 0 = 0) (hdf0 : fderiv ℝ φ 0 = 0)
    (hφ_pos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH_entry : ∀ j k : Fin d,
      H j k = fderiv ℝ (fun x ↦ fderiv ℝ φ x (Pi.single k 1)) 0 (Pi.single j 1))
    (hH_posDef : (H.map Complex.re).PosDef) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ∫ x in C, A x * Complex.exp (-(n : ℂ) * φ x))
      atTop (𝓝 (complexGaussianIntegral H * A 0)) := by
  refine tendsto_laplace_of_re_posDef hC_compact hC_nhds hA_cont hφ_cont hφ0 hφ_pos hH_posDef ?_
  have htay := (isBigO_sub_sndFDeriv_of_contDiffAt_three hφ_cd hφ0 hdf0).1
  have hsymm : IsSymmSndFDerivAt ℝ φ 0 := hφ_cd.isSymmSndFDerivAt (by simp; norm_num)
  refine htay.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hdecomp : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hB : ∀ j k : Fin d, fderiv ℝ (fderiv ℝ φ) 0 (Pi.single j 1) (Pi.single k 1) = H j k := by
    intro j k; rw [hH_entry j k]
    have hdiff0 : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
      (hφ_cd.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    let evk : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1)
    exact (evk.hasFDerivAt.comp 0 hdiff0.hasFDerivAt).fderiv.symm ▸ rfl
  have hH_symm : ∀ j k : Fin d, H j k = H k j := fun j k ↦ by
    rw [← hB j k, ← hB k j]; exact hsymm _ _
  have hquad : fderiv ℝ (fderiv ℝ φ) 0 x x =
      ∑ j : Fin d, ∑ k : Fin d, H j k * (x j : ℂ) * (x k : ℂ) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Complex.real_smul, hB]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hH_symm k j]; ring
  rw [hquad, Complex.real_smul]; push_cast; rfl

/-! ### Explicit Gaussian Benchmark and Phase Sharpness -/

/-- One-dimensional Gaussian Laplace benchmark on $[-1, 1]^1 \subseteq \mathbb{R}^1$:
$\lim_{n \to \infty} \sqrt{n} \int_{[-1, 1]^1} e^{-n x_0^2 / 2} \, dx = \sqrt{2\pi}$. -/
theorem tendsto_laplace_gaussian_benchmark_dim_one :
    Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1),
        Complex.exp (-(n : ℂ) * ((1 / 2 : ℂ) * (x 0 : ℂ) ^ 2)))
      atTop (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
  let C : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1
  have hC_nhds : C ∈ 𝓝 (0 : Fin 1 → ℝ) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) fun x hx i _ ↦ by
      have hi : |x i| < 1 := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans_lt (by simpa using hx)
      exact ⟨by linarith [(abs_lt.mp hi).1], (abs_lt.mp hi).2.le⟩
  let H₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hH₀_posDef : H₀.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one
    fun u hu ↦ by
      have hu0 : u 0 ≠ 0 := fun h0 ↦ hu (by ext i; fin_cases i; exact h0)
      simpa [H₀, dotProduct] using mul_self_pos.mpr hu0
  let H : Matrix (Fin 1) (Fin 1) ℂ := H₀.map Complex.ofReal
  have hH_re : H.map Complex.re = H₀ := by ext i j; by_cases hij : i = j <;> simp [H, H₀, hij]
  let φ : (Fin 1 → ℝ) → ℂ := fun x ↦ (1 / 2 : ℂ) * (x 0 : ℂ) ^ 2
  have hlap := tendsto_laplace_of_re_posDef (A := fun _ ↦ (1 : ℂ))
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) hC_nhds
    continuousOn_const (by fun_prop : Continuous φ).continuousOn (by simp [φ])
    (fun x _ hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      rw [show (φ x).re = (1 / 2 : ℝ) * (x 0) ^ 2 by
        rw [show φ x = (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : ℂ) by
          simp only [φ, Complex.ofReal_mul, Complex.ofReal_pow]; norm_num]
        exact Complex.ofReal_re _]; positivity)
    (hH_re ▸ hH₀_posDef)
    (by rw [show (fun x : Fin 1 → ℝ ↦
          φ x - (1 / 2 : ℂ) * ∑ j : Fin 1, ∑ k : Fin 1, H j k * (x j : ℂ) * (x k : ℂ)) =
          fun _ ↦ 0 by ext x; simp [φ, H, H₀, sq]]; exact isBigO_zero _ _)
  rw [complexGaussianIntegral_map_ofReal hH₀_posDef, mul_one,
    show H₀.det = 1 from Matrix.det_one, pow_one, div_one] at hlap
  refine hlap.congr fun n ↦ ?_
  simp_rw [one_mul, Real.sqrt_eq_rpow]; congr 2; norm_num

/-- Non-zero phase counterexample on $[-1, 1]^1$: $\varphi(x) = i + \frac{1}{2} x_0^2$ satisfies
every hypothesis of `Matrix.tendsto_laplace_of_re_posDef` with $A = 1$ and $H = [1]$ except
$\varphi(0) = 0$, yet $\sqrt{n} \int_{[-1, 1]^1} e^{-n(i + x_0^2 / 2)} \, dx$ diverges. -/
theorem not_convergent_laplace_nonzero_phase_dim_one :
    let C : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1
    let φ : (Fin 1 → ℝ) → ℂ := fun x ↦ Complex.I + (1 / 2 : ℂ) * (x 0 : ℂ) ^ 2
    (∀ x ∈ C, x ≠ 0 → 0 < (φ x).re) ∧ fderiv ℝ φ 0 = 0 ∧ φ 0 ≠ 0 ∧
      ¬ ∃ L : ℂ, Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          ∫ x in C, Complex.exp (-(n : ℂ) * φ x)) atTop (𝓝 L) := by
  intro C φ
  have hpos : ∀ x ∈ C, x ≠ 0 → 0 < (φ x).re := fun x _ hx ↦ by
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    rw [show (φ x).re = (1 / 2 : ℝ) * (x 0) ^ 2 by
      rw [show φ x = Complex.I + (((1 / 2 : ℝ) * (x 0) ^ 2 : ℝ) : ℂ) by
        simp only [φ, Complex.ofReal_mul, Complex.ofReal_pow]; norm_num,
        Complex.add_re, Complex.I_re, Complex.ofReal_re, zero_add]]; positivity
  have hdf0 : fderiv ℝ φ 0 = 0 := by
    let pr : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have h1 : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0 : ℂ)) (Complex.ofRealCLM.comp pr) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp 0 pr.hasFDerivAt
    have hsq : HasFDerivAt (fun x : Fin 1 → ℝ ↦ (x 0 : ℂ) ^ 2) (0 : (Fin 1 → ℝ) →L[ℝ] ℂ) 0 := by
      simp_rw [sq]; exact (HasFDerivAt.mul (𝕜 := ℝ) h1 h1).congr_fderiv (by ext v; simp)
    rw [show φ = fun x : Fin 1 → ℝ ↦ Complex.I + (1 / 2 : ℝ) • (x 0 : ℂ) ^ 2 by
      ext x; simp [φ, Complex.real_smul]]
    exact (((hsq.const_smul (1 / 2 : ℝ)).const_add Complex.I).congr_fderiv (by ext v; simp)).fderiv
  refine ⟨hpos, hdf0, by simp [φ, Complex.I_ne_zero], ?_⟩
  rintro ⟨L, hL⟩
  let I_gauss : ℕ → ℂ := fun n ↦ ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
    ∫ x in C, Complex.exp (-(n : ℂ) * ((1 / 2 : ℂ) * (x 0 : ℂ) ^ 2))
  have hfact : ∀ n : ℕ, ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ∫ x in C, Complex.exp (-(n : ℂ) * φ x) =
      Complex.exp (-(n : ℂ) * Complex.I) * I_gauss n := fun n ↦ by
    rw [show (fun x : Fin 1 → ℝ ↦ Complex.exp (-(n : ℂ) * φ x)) = fun x ↦
      Complex.exp (-(n : ℂ) * Complex.I) * Complex.exp (-(n : ℂ) * ((1 / 2 : ℂ) * (x 0 : ℂ) ^ 2))
        by ext x; simp only [φ, ← Complex.exp_add]; congr 1; ring, integral_const_mul]; ring
  simp_rw [hfact] at hL
  have hI_lim := tendsto_laplace_gaussian_benchmark_dim_one
  have h2pi_ne : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
  let M : ℂ := L / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  have hexp_lim : Tendsto (fun n : ℕ ↦ Complex.exp (-(n : ℂ) * Complex.I)) atTop (𝓝 M) :=
    (hL.div hI_lim h2pi_ne).congr'
      ((hI_lim.eventually_ne h2pi_ne).mono fun _ hn ↦ mul_div_cancel_right₀ _ hn)
  have hnorm_M : ‖M‖ = 1 := by
    have hn1 : ∀ n : ℕ, ‖Complex.exp (-(n : ℂ) * Complex.I)‖ = 1 := fun n ↦ by
      rw [Complex.norm_exp, show (-(n : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero]
    exact tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hexp_lim)
      (by simp_rw [Function.comp_def, hn1]; exact tendsto_const_nhds)
  have hM_ne : M ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_M; norm_num at hnorm_M
  have hshift : Tendsto (fun n : ℕ ↦ Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I)) atTop (𝓝 M) :=
    (tendsto_add_atTop_iff_nat 1).mpr hexp_lim
  have hshift2 : Tendsto (fun n : ℕ ↦ Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I))
      atTop (𝓝 (Complex.exp (-Complex.I) * M)) :=
    (hexp_lim.const_mul (Complex.exp (-Complex.I))).congr fun n ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
    (mul_right_cancel₀ hM_ne ((tendsto_nhds_unique hshift2 hshift).trans (one_mul M).symm))
  rw [show (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring] at hm
  have him : (-1 : ℝ) = (m : ℝ) * (2 * Real.pi) := by simpa using congr_arg Complex.im hm
  by_cases hm0 : m = 0
  · subst hm0; norm_num at him
  · have habs := congr_arg abs him
    rw [abs_neg, abs_one, abs_mul, abs_of_pos (mul_pos zero_lt_two Real.pi_pos)] at habs
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    nlinarith [Real.two_le_pi]

end Matrix

end
