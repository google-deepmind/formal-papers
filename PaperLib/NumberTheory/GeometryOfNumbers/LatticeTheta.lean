module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Multivariate Positive-Definite Theta Reciprocity and Lattice Gaussian Theta Bounds

Multivariate Bellman–Sherman theta reciprocity for positive-definite real symmetric matrices via
Schur-complement completion of the square and one-dimensional Gaussian Poisson summation, together
with canonical `ℤ`-lattice Gaussian theta series, superlattice coset decompositions, and the
Banaszczyk–Aharonov–Regev shifted theta inequalities, proved under standard Lean axioms.

## Main declarations

- **Positive-definite matrix theta series and Euclidean bridges**:
  `Matrix.dotProduct_mulVec_eq_inner_toEuclideanLin`, `Matrix.sum_mul_intCast_eq_inner_toLp`,
  `Matrix.posDefTheta`, `Matrix.posDefTheta_def`, `Matrix.posDefThetaShift`,
  `Matrix.posDefThetaShift_def`, `Matrix.posDefThetaChar`, `Matrix.posDefThetaChar_def`,
  `Matrix.posDefThetaShift_zero`, `Matrix.posDefThetaChar_zero`, `Matrix.posDefThetaShift_neg`,
  `Matrix.posDefThetaChar_neg`, `Matrix.posDefThetaChar_im`,
  `Matrix.posDefThetaChar_eq_ofReal_re`.
- **Coercivity, summability, and strict positivity**:
  `Matrix.PosDef.exists_pos_forall_le_dotProduct_mulVec`, `Matrix.PosDef.summable_posDefThetaShift`,
  `Matrix.PosDef.summable_posDefTheta`, `Matrix.PosDef.summable_posDefThetaChar`,
  `Matrix.PosDef.posDefThetaShift_pos`, `Matrix.PosDef.one_le_posDefTheta`,
  `Matrix.PosDef.posDefTheta_pos`, `Matrix.PosDef.re_posDefThetaChar_le_posDefTheta`.
- **Multivariate Bellman–Sherman theta reciprocity**:
  `Matrix.ofReal_posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar`,
  `Matrix.posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar`,
  `Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_posDefThetaChar`,
  `Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar`,
  `Matrix.posDefTheta_eq_pi_pow_div_sqrt_det_mul_posDefTheta`,
  `Matrix.PosDef.re_posDefThetaChar_pos`, `Matrix.PosDef.posDefThetaShift_le_posDefTheta`.
- **Euclidean `ℤ`-lattice Gaussian theta series, coset decomposition, and shifted bounds**:
  `ZLattice.shiftedTheta`, `ZLattice.shiftedTheta_def`, `ZLattice.shiftedTheta_neg`,
  `ZLattice.shiftedTheta_add_mem`, `ZLattice.shiftedTheta_sub_mem`,
  `ZLattice.summable_shiftedTheta`, `ZLattice.one_le_shiftedTheta_zero`,
  `ZLattice.shiftedTheta_pos`, `ZLattice.shiftedTheta_eq_posDefThetaShift_gram`,
  `ZLattice.relIndex_pos_of_le`, `ZLattice.finite_quotient_subgroupOf`,
  `ZLattice.shiftedTheta_eq_sum_coset_rep`, `ZLattice.shiftedTheta_eq_sum_quotient_out`,
  `ZLattice.shiftedTheta_le_zero`, `ZLattice.shiftedTheta_le_covolume_div_covolume_mul_zero`,
  `ZLattice.exists_norm_sub_eq_infDist`, `ZLattice.shiftedTheta_zero_le_mul_exp_infDist_sq`.

## References

* R. Bellman, *A Brief Introduction to Theta Functions*, Holt, Rinehart and Winston, 1961.
* D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Math. Ann. 296 (1993), 625–635.
* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Classics in Mathematics,
  Springer, 1997.
* D. Aharonov and O. Regev, *Lattice problems in NP ∩ coNP*, J. ACM 52 (2005), no. 5, 749–765.
* Alexander Barvinok, *Computing the theta function*, arXiv:2208.05405 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Matrix

section Defs

variable {ι : Type*} [Fintype ι]

/-- The quadratic form `v ⬝ᵥ (B *ᵥ v)` of a real matrix `B` agrees with the `EuclideanSpace ℝ ι`
inner product against `B.toEuclideanLin`. -/
theorem dotProduct_mulVec_eq_inner_toEuclideanLin [DecidableEq ι] (B : Matrix ι ι ℝ)
    (v : ι → ℝ) :
    v ⬝ᵥ (B *ᵥ v) = ⟪WithLp.toLp 2 v, B.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  have h : Matrix.toEuclideanLin B (WithLp.toLp 2 v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (WithLp.toLp 2 v) := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  rw [h, Matrix.inner_toEuclideanCLM]

/-- The coordinate pairing `∑ i, b i * (x i : ℝ)` with an integer vector `x : ι → ℤ` agrees with
the `EuclideanSpace ℝ ι` inner product. -/
theorem sum_mul_intCast_eq_inner_toLp (b : EuclideanSpace ℝ ι) (x : ι → ℤ) :
    ∑ i, b i * (x i : ℝ) = ⟪b, WithLp.toLp 2 (fun i ↦ (x i : ℝ))⟫_ℝ := by
  simp [PiLp.inner_apply, mul_comm]

/-- Unshifted Gaussian theta series `∑_{x ∈ ℤ^ι} exp(-⟨x, B x⟩)` of a real matrix `B`. -/
noncomputable def posDefTheta (B : Matrix ι ι ℝ) : ℝ :=
  ∑' x : ι → ℤ, Real.exp (-((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ))))

theorem posDefTheta_def (B : Matrix ι ι ℝ) :
    B.posDefTheta =
      ∑' x : ι → ℤ, Real.exp (-((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)))) := by
  rfl

/-- Shifted Gaussian theta series `∑_{x ∈ ℤ^ι} exp(-⟨x - y, B (x - y)⟩)` of a real matrix `B`
centered at `y : EuclideanSpace ℝ ι`. -/
noncomputable def posDefThetaShift (B : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑' x : ι → ℤ,
    Real.exp (-((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ) - y i)))

theorem posDefThetaShift_def (B : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    B.posDefThetaShift y =
      ∑' x : ι → ℤ,
        Real.exp (-((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ) - y i))) := by
  rfl

/-- Character-modulated Gaussian theta series `∑_{x ∈ ℤ^ι} exp(-⟨x, B x⟩ + i ⟨b, x⟩)` of a real
matrix `B` at frequency `b : EuclideanSpace ℝ ι`. -/
noncomputable def posDefThetaChar (B : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) : ℂ :=
  ∑' x : ι → ℤ,
    Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ))

theorem posDefThetaChar_def (B : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    B.posDefThetaChar b =
      ∑' x : ι → ℤ,
        Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem posDefThetaShift_zero (B : Matrix ι ι ℝ) :
    B.posDefThetaShift 0 = B.posDefTheta := by
  simp [posDefThetaShift_def, posDefTheta_def]

@[simp, grind =]
theorem posDefThetaChar_zero (B : Matrix ι ι ℝ) :
    B.posDefThetaChar 0 = (B.posDefTheta : ℂ) := by
  simp [posDefThetaChar_def, posDefTheta_def, Complex.ofReal_tsum, Complex.ofReal_exp]

@[simp, grind =]
theorem posDefThetaShift_neg (B : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    B.posDefThetaShift (-y) = B.posDefThetaShift y := by
  rw [posDefThetaShift_def, ← (Equiv.neg (ι → ℤ)).tsum_eq, posDefThetaShift_def]
  refine tsum_congr fun x ↦ congrArg Real.exp (congrArg Neg.neg ?_)
  have hv : (fun i ↦ (((Equiv.neg (ι → ℤ) x) i : ℝ) - (-y) i)) =
      -(fun i ↦ (x i : ℝ) - y i) := by
    ext i
    simp [Equiv.neg]
    ring
  rw [hv, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

@[simp, grind =]
theorem posDefThetaChar_neg (B : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    B.posDefThetaChar (-b) = B.posDefThetaChar b := by
  rw [posDefThetaChar_def, ← (Equiv.neg (ι → ℤ)).tsum_eq, posDefThetaChar_def]
  refine tsum_congr fun x ↦ congrArg Complex.exp ?_
  have hv : (fun i ↦ ((Equiv.neg (ι → ℤ) x i : ℝ))) = -(fun i ↦ (x i : ℝ)) := by
    ext i; simp [Equiv.neg]
  have hs : (∑ i, (-b) i * ((Equiv.neg (ι → ℤ) x i : ℝ))) = ∑ i, b i * (x i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Equiv.neg]
  rw [hv, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hs]

/-- Every character-modulated theta value of a real matrix has zero imaginary part, by pairing `x`
with `-x` on `ι → ℤ`. -/
@[simp, grind =]
theorem posDefThetaChar_im (B : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    (B.posDefThetaChar b).im = 0 := by
  suffices starRingEnd ℂ (B.posDefThetaChar b) = B.posDefThetaChar b by
    exact Complex.conj_eq_iff_im.mp this
  rw [posDefThetaChar_def, Complex.conj_tsum]
  conv_rhs => rw [← (Equiv.neg (ι → ℤ)).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [← Complex.exp_conj]
  congr 1
  have hv : (fun i ↦ ((Equiv.neg (ι → ℤ) x i : ℝ))) = -(fun i ↦ (x i : ℝ)) := by
    ext i; simp [Equiv.neg]
  have hs : (∑ i, b i * ((Equiv.neg (ι → ℤ) x i : ℝ))) = -(∑ i, b i * (x i : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Equiv.neg]
  rw [hv, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hs]
  simp

/-- The character-modulated theta series of a real matrix coincides with the coercion of its real
part. -/
theorem posDefThetaChar_eq_ofReal_re (B : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    B.posDefThetaChar b = ((B.posDefThetaChar b).re : ℂ) := by
  apply Complex.ext <;> simp

end Defs

section Summability

variable {ι : Type*} [Fintype ι]

/-- Every real positive-definite matrix on a `Fintype` index set is coercive with respect to the
Euclidean dot product: `∃ c > 0, ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)`. -/
theorem PosDef.exists_pos_forall_le_dotProduct_mulVec {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ∃ c > 0, ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hB.1.eigenvalues
    have hc : 0 < c := (Finset.lt_inf'_iff _).2 fun i _ ↦ hB.eigenvalues_pos i
    have hpsd : (B - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
      have hdiag : (diagonal fun i ↦ hB.1.eigenvalues i - c).PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro i
        exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
      let U : Matrix ι ι ℝ := (hB.1.eigenvectorUnitary : Matrix ι ι ℝ)
      have heq : B - c • (1 : Matrix ι ι ℝ) =
          U * diagonal (fun i ↦ hB.1.eigenvalues i - c) * star U := by
        conv_lhs => rw [hB.1.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply]
        have hu : U * star U = 1 := Unitary.coe_mul_star_self hB.1.eigenvectorUnitary
        have hdiagc : c • (1 : Matrix ι ι ℝ) = U * (c • (1 : Matrix ι ι ℝ)) * star U := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hu]
        have hc_diag : diagonal (fun i ↦ hB.1.eigenvalues i - c) =
            diagonal hB.1.eigenvalues - c • (1 : Matrix ι ι ℝ) := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        calc
          U * diagonal hB.1.eigenvalues * star U - c • (1 : Matrix ι ι ℝ) =
              U * diagonal hB.1.eigenvalues * star U - U * (c • 1) * star U := by
            rw [← hdiagc]
          _ = U * (diagonal hB.1.eigenvalues - c • 1) * star U := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          _ = U * diagonal (fun i ↦ hB.1.eigenvalues i - c) * star U := by
            rw [hc_diag]
      rw [heq]
      have hU_unit : IsUnit U := Unitary.isUnit_coe
      exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU_unit).2 hdiag
    refine ⟨c, hc, fun v ↦ ?_⟩
    have hv := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hv
    exact hv

private theorem summable_exp_neg_mul_norm_sub_sq_pi_int {c : ℝ} (hc : 0 < c)
    (y : EuclideanSpace ℝ ι) :
    Summable fun x : ι → ℤ ↦
      Real.exp (-c * ∑ i, ((x i : ℝ) - y i) ^ 2) := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let L : Submodule ℤ (EuclideanSpace ℝ ι) := Submodule.span ℤ (Set.range b)
  have hmem (x : ι → ℤ) : (WithLp.toLp 2 fun i ↦ (x i : ℝ)) ∈ L := by
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨x, ?_⟩
    ext i
    simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
  let f : (ι → ℤ) → L := fun x ↦ ⟨WithLp.toLp 2 fun i ↦ (x i : ℝ), hmem x⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    ext i
    have hi := congr_fun (congrArg (WithLp.ofLp ∘ Subtype.val) h) i
    simpa [f] using hi
  have hsum := (ZLattice.summable_exp_neg_mul_norm_add_sq L hc (-y)).comp_injective hinj
  refine hsum.congr fun x ↦ congrArg Real.exp ?_
  have hnorm : ‖-y + (WithLp.toLp 2 fun i ↦ (x i : ℝ))‖ ^ 2 = ∑ i, ((x i : ℝ) - y i) ^ 2 := by
    rw [add_comm, ← sub_eq_add_neg, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  change -c * ‖-y + (f x : EuclideanSpace ℝ ι)‖ ^ 2 = _
  rw [show (f x : EuclideanSpace ℝ ι) = WithLp.toLp 2 fun i ↦ (x i : ℝ) from rfl, hnorm]

/-- For a positive-definite real matrix `B` and any shift `y : EuclideanSpace ℝ ι`, the Gaussian
series defining `B.posDefThetaShift y` is summable. -/
theorem PosDef.summable_posDefThetaShift {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (y : EuclideanSpace ℝ ι) :
    Summable fun x : ι → ℤ ↦
      Real.exp (-((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ) - y i))) := by
  obtain ⟨c, hc, hcoerc⟩ := hB.exists_pos_forall_le_dotProduct_mulVec
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun x ↦ ?_)
    (summable_exp_neg_mul_norm_sub_sq_pi_int hc y)
  refine Real.exp_le_exp.mpr ?_
  have h1 := hcoerc (fun i ↦ (x i : ℝ) - y i)
  have h2 : ((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ fun i ↦ (x i : ℝ) - y i) =
      ∑ i, ((x i : ℝ) - y i) ^ 2 := by
    simp [dotProduct, sq]
  rw [h2] at h1
  linarith

/-- For a positive-definite real matrix `B`, the unshifted Gaussian theta series is summable. -/
theorem PosDef.summable_posDefTheta {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    Summable fun x : ι → ℤ ↦
      Real.exp (-((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)))) := by
  simpa using hB.summable_posDefThetaShift 0

/-- For a positive-definite real matrix `B` and any frequency `b : EuclideanSpace ℝ ι`, the
character-modulated Gaussian theta series is absolutely summable. -/
theorem PosDef.summable_posDefThetaChar {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (b : EuclideanSpace ℝ ι) :
    Summable fun x : ι → ℤ ↦
      Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ)) := by
  refine Summable.of_norm ?_
  refine hB.summable_posDefTheta.congr fun x ↦ ?_
  rw [Complex.norm_exp]
  simp

/-- The shifted Gaussian theta series of a positive-definite matrix is strictly positive at every
shift `y : EuclideanSpace ℝ ι`. -/
theorem PosDef.posDefThetaShift_pos {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (y : EuclideanSpace ℝ ι) :
    0 < B.posDefThetaShift y := by
  rw [posDefThetaShift_def]
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((hB.summable_posDefThetaShift y).le_tsum (0 : ι → ℤ) fun x _ ↦ (Real.exp_pos _).le)

/-- The unshifted Gaussian theta series of a positive-definite matrix is at least `1`. -/
theorem PosDef.one_le_posDefTheta {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    1 ≤ B.posDefTheta := by
  rw [posDefTheta_def]
  have h0 : Real.exp (-((fun i : ι ↦ ((0 : ι → ℤ) i : ℝ)) ⬝ᵥ
      (B *ᵥ fun i : ι ↦ ((0 : ι → ℤ) i : ℝ)))) = 1 := by simp
  exact h0 ▸ hB.summable_posDefTheta.le_tsum (0 : ι → ℤ) fun x _ ↦ (Real.exp_pos _).le

/-- The unshifted Gaussian theta series of a positive-definite matrix is strictly positive. -/
theorem PosDef.posDefTheta_pos {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    0 < B.posDefTheta :=
  lt_of_lt_of_le zero_lt_one hB.one_le_posDefTheta

/-- The real part of the character-modulated theta series of a positive-definite matrix is bounded
above by the unshifted theta value `B.posDefTheta`. -/
theorem PosDef.re_posDefThetaChar_le_posDefTheta {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (b : EuclideanSpace ℝ ι) :
    (B.posDefThetaChar b).re ≤ B.posDefTheta := by
  rw [posDefThetaChar_def, Complex.re_tsum (hB.summable_posDefThetaChar b), posDefTheta_def]
  have hre : Summable fun x : ι → ℤ ↦
      (Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ))).re :=
    Complex.reCLM.summable (hB.summable_posDefThetaChar b)
  refine hre.tsum_le_tsum (fun x ↦ ?_) hB.summable_posDefTheta
  rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_neg, Complex.exp_ofReal_re,
    Complex.exp_ofReal_im, zero_mul, sub_zero, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  simpa using mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)

end Summability

section Reciprocity

private noncomputable def thetaGen {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (y z : ι → ℝ) : ℂ :=
  ∑' x : ι → ℤ,
    Complex.exp (-Real.pi * (((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
        (A *ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * (((z ⬝ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ))

private theorem summable_thetaGen {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (y z : ι → ℝ) :
    Summable fun x : ι → ℤ ↦
      Complex.exp (-Real.pi * (((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
          (A *ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * (((z ⬝ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ)) := by
  refine Summable.of_norm ?_
  have hpiA : (Real.pi • A).PosDef := hA.smul Real.pi_pos
  refine (hpiA.summable_posDefThetaShift (WithLp.toLp 2 y)).congr fun x ↦ ?_
  rw [Complex.norm_exp]
  congr 1
  have hre : (-Real.pi * (((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
        (A *ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * (((z ⬝ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ)).re =
      -Real.pi * ((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ (A *ᵥ fun i ↦ (x i : ℝ) - y i)) := by
    have h1 : (-Real.pi * (((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
        (A *ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ)) =
        ((-Real.pi * ((fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
          (A *ᵥ fun i ↦ (x i : ℝ) - y i)) : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (2 * Real.pi * Complex.I * (((z ⬝ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ)) =
        (((2 * Real.pi * (z ⬝ᵥ fun i ↦ (x i : ℝ) - y i) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
  rw [hre]
  simp [smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]

private theorem tsum_cexp_shift_phase_int {α : ℝ} (hα : 0 < α) (y₀ z₀ : ℝ) :
    (∑' x : ℤ, Complex.exp (-Real.pi * (α : ℂ) * ((x : ℝ) - y₀ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (z₀ : ℂ) * ((x : ℝ) - y₀ : ℂ))) =
      ((Real.sqrt α)⁻¹ : ℂ) *
        ∑' m : ℤ, Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m : ℝ) - z₀ : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (m : ℂ) * (y₀ : ℂ)) := by
  let b : ℂ := (α * y₀ : ℝ) + Complex.I * z₀
  let c : ℂ := Complex.exp (-Real.pi * (α : ℂ) * (y₀ : ℂ) ^ 2 -
    2 * Real.pi * Complex.I * (z₀ : ℂ) * (y₀ : ℂ))
  have hα_re : 0 < (α : ℂ).re := by simpa using hα
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hlhs : ∀ x : ℤ,
      Complex.exp (-Real.pi * (α : ℂ) * ((x : ℝ) - y₀ : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (z₀ : ℂ) * ((x : ℝ) - y₀ : ℂ)) =
        c * Complex.exp (-Real.pi * (α : ℂ) * (x : ℂ) ^ 2 + 2 * Real.pi * b * (x : ℂ)) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    simp only [b, Complex.ofReal_intCast, Complex.ofReal_mul]
    ring
  have hcpow : (1 : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt α)⁻¹ : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hα.le, ← Real.sqrt_eq_rpow, one_div]
  have hrhs : ∀ m : ℤ,
      c * Complex.exp (-Real.pi / (α : ℂ) * ((m : ℂ) + Complex.I * b) ^ 2) =
        Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m : ℝ) - z₀ : ℂ) ^ 2 -
          2 * Real.pi * Complex.I * (m : ℂ) * (y₀ : ℂ)) := by
    intro m
    rw [← Complex.exp_add]
    congr 1
    simp only [b, Complex.ofReal_intCast, Complex.ofReal_mul]
    have hIb : Complex.I * ((α : ℂ) * (y₀ : ℂ) + Complex.I * (z₀ : ℂ)) =
        -(z₀ : ℂ) + Complex.I * (α : ℂ) * (y₀ : ℂ) := by
      calc
        Complex.I * ((α : ℂ) * (y₀ : ℂ) + Complex.I * (z₀ : ℂ)) =
            Complex.I * (α : ℂ) * (y₀ : ℂ) + Complex.I ^ 2 * (z₀ : ℂ) := by ring
        _ = -(z₀ : ℂ) + Complex.I * (α : ℂ) * (y₀ : ℂ) := by rw [Complex.I_sq]; ring
    rw [hIb]
    calc
      -Real.pi * (α : ℂ) * (y₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (z₀ : ℂ) * (y₀ : ℂ) +
          -Real.pi / (α : ℂ) * ((m : ℂ) + (-(z₀ : ℂ) + Complex.I * (α : ℂ) * (y₀ : ℂ))) ^ 2 =
          -Real.pi * (α : ℂ) * (y₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (z₀ : ℂ) * (y₀ : ℂ) +
            (-Real.pi * (α : ℂ)⁻¹ * ((m : ℂ) - (z₀ : ℂ)) ^ 2 -
              2 * Real.pi * Complex.I * ((m : ℂ) - (z₀ : ℂ)) * (y₀ : ℂ) -
              Real.pi * (α : ℂ) * Complex.I ^ 2 * (y₀ : ℂ) ^ 2) := by
        field_simp [hα_ne]
        ring
      _ = -Real.pi * (α : ℂ)⁻¹ * ((m : ℂ) - (z₀ : ℂ)) ^ 2 -
            2 * Real.pi * Complex.I * (m : ℂ) * (y₀ : ℂ) := by
        rw [Complex.I_sq]
        ring
  simp_rw [hlhs, tsum_mul_left, Complex.tsum_exp_neg_quadratic hα_re b, hcpow, ← mul_assoc,
    mul_comm c, mul_assoc, ← tsum_mul_left, hrhs]
  refine tsum_congr fun m ↦ congrArg (((Real.sqrt α)⁻¹ : ℂ) * ·) (congrArg Complex.exp ?_)
  push_cast
  ring

private theorem thetaGen_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (A : Matrix ι ι ℝ) (y z : ι → ℝ) :
    thetaGen (A.submatrix e e) (y ∘ e) (z ∘ e) = thetaGen A y z := by
  let pe : (κ → ℤ) ≃ (ι → ℤ) := Equiv.piCongrLeft (fun _ ↦ ℤ) e
  have hpe : ∀ x : κ → ℤ, ∀ k : κ, pe x (e k) = x k := fun x k ↦
    Equiv.piCongrLeft_apply_apply (fun _ ↦ ℤ) e x k
  rw [thetaGen, thetaGen, ← pe.tsum_eq]
  refine tsum_congr fun x ↦ congrArg Complex.exp ?_
  have hq : ((fun k ↦ (x k : ℝ) - (y ∘ e) k) ⬝ᵥ
      (A.submatrix e e *ᵥ fun k ↦ (x k : ℝ) - (y ∘ e) k)) =
      ((fun i ↦ (pe x i : ℝ) - y i) ⬝ᵥ (A *ᵥ fun i ↦ (pe x i : ℝ) - y i)) := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← e.sum_comp]
    simp [hpe]
  have hl : ((z ∘ e) ⬝ᵥ fun k ↦ (x k : ℝ) - (y ∘ e) k) =
      (z ⬝ᵥ fun i ↦ (pe x i : ℝ) - y i) := by
    simp only [dotProduct, Function.comp_apply]
    rw [← e.sum_comp]
    simp [hpe]
  rw [hq, hl]

private theorem thetaGen_reciprocity_card :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] (_hn : Fintype.card ι = n)
      {A : Matrix ι ι ℝ} (_hA : A.PosDef) (y z : ι → ℝ),
      thetaGen A y z =
        ((Real.sqrt A.det)⁻¹ : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((z ⬝ᵥ y : ℝ) : ℂ)) *
          thetaGen A⁻¹ z (-y)
  | 0, ι, _, _, hn, A, _, y, z => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [thetaGen, tsum_fintype, Subsingleton.elim _ (0 : ι → ℝ)]
  | n + 1, ι, _, _, hn, A, hA, y, z => by
    have hcard_pos : 0 < Fintype.card ι := by omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    let κ := {j : ι // j ≠ i₀}
    have hκ_card : Fintype.card κ = n := by
      have := Fintype.card_subtype_compl (fun j : ι ↦ j = i₀)
      simp [κ, hn]
    let e : Unit ⊕ κ ≃ ι :=
      { toFun := Sum.elim (fun _ ↦ i₀) Subtype.val
        invFun := fun i ↦ if h : i = i₀ then Sum.inl () else Sum.inr ⟨i, h⟩
        left_inv := by
          rintro (_ | ⟨j, hj⟩)
          · simp
          · simp [hj]
        right_inv := fun i ↦ by by_cases h : i = i₀ <;> simp [h] }
    let M : Matrix (Unit ⊕ κ) (Unit ⊕ κ) ℝ := A.submatrix e e
    have hM : M.PosDef := hA.submatrix e.injective
    have hMinv : M⁻¹ = A⁻¹.submatrix e e := by
      apply inv_eq_left_inv
      calc
        A⁻¹.submatrix e e * A.submatrix e e = (A⁻¹ * A).submatrix e e :=
          Matrix.submatrix_mul_equiv A⁻¹ A e e e
        _ = (1 : Matrix ι ι ℝ).submatrix e e := by
          rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
        _ = 1 := Matrix.submatrix_one_equiv e
    have hMdet : M.det = A.det := det_submatrix_equiv_self e A
    have hzy : ((z ∘ e) ⬝ᵥ (y ∘ e)) = z ⬝ᵥ y := by
      simp only [dotProduct, Function.comp_apply]
      exact e.sum_comp fun i ↦ z i * y i
    rw [← thetaGen_reindex e A y z, ← hMdet, ← hzy]
    have hneg_y : (-y) ∘ e = -(y ∘ e) := rfl
    conv_rhs => rw [← thetaGen_reindex e A⁻¹ z (-y), ← hMinv, hneg_y]
    set yU : Unit ⊕ κ → ℝ := y ∘ e
    set zU : Unit ⊕ κ → ℝ := z ∘ e
    let A₁₁ : Matrix Unit Unit ℝ := M.toBlocks₁₁
    let B₁₂ : Matrix Unit κ ℝ := M.toBlocks₁₂
    let D : Matrix κ κ ℝ := M.toBlocks₂₂
    have hB₂₁ : M.toBlocks₂₁ = B₁₂ᴴ := by
      ext j u
      have := congr_fun (congr_fun hM.isHermitian (Sum.inl u)) (Sum.inr j)
      simpa [Matrix.toBlocks₂₁, B₁₂, Matrix.toBlocks₁₂] using this
    have hM_blocks : M = fromBlocks A₁₁ B₁₂ B₁₂ᴴ D := by
      simpa [A₁₁, B₁₂, D, hB₂₁] using (fromBlocks_toBlocks M).symm
    have hA₁₁ : A₁₁.PosDef := hM.submatrix Sum.inl_injective
    let α : ℝ := A₁₁ () ()
    have hα : 0 < α := hA₁₁.diag_pos
    have hα_ne : α ≠ 0 := hα.ne'
    let _ : Invertible A₁₁ := hA₁₁.isUnit.invertible
    have hA₁₁_det : A₁₁.det = α := det_unique A₁₁
    have hA₁₁_inv_apply : A₁₁⁻¹ () () = α⁻¹ := by
      have h1 := congr_fun (congr_fun
        (mul_nonsing_inv A₁₁ (isUnit_iff_ne_zero.mpr (hA₁₁_det ▸ hα_ne))) ()) ()
      simp only [Matrix.mul_apply, Fintype.sum_unique, one_apply_eq] at h1
      have h1' : α * A₁₁⁻¹ () () = 1 := by simpa [α] using h1
      exact eq_inv_of_mul_eq_one_right h1'
    let S : Matrix κ κ ℝ := D - B₁₂ᴴ * A₁₁⁻¹ * B₁₂
    have hS_psd : S.PosSemidef := by
      have hpsd := hM.posSemidef
      rw [hM_blocks] at hpsd
      exact (PosDef.fromBlocks₁₁ B₁₂ D hA₁₁).mp hpsd
    have hS_unit : IsUnit S := by
      have hunit := hM.isUnit
      rw [hM_blocks, isUnit_fromBlocks_iff_of_invertible₁₁, invOf_eq_nonsing_inv] at hunit
      exact hunit
    have hS : S.PosDef := hS_psd.posDef_iff_isUnit.mpr hS_unit
    have hdet_split : M.det = α * S.det := by
      rw [hM_blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv, hA₁₁_det]
    let u : κ → ℝ := fun j ↦ B₁₂ () j
    have hAB_mulVec : ∀ v' : κ → ℝ, ((A₁₁⁻¹ * B₁₂) *ᵥ v') () = α⁻¹ * (u ⬝ᵥ v') := by
      intro v'
      simp [mulVec, dotProduct, Matrix.mul_apply, u, α, Finset.mul_sum, mul_assoc]
    have hBA_mulVec : ∀ w₀ : ℝ, ((B₁₂ᴴ * A₁₁⁻¹) *ᵥ fun _ : Unit ↦ w₀) = (α⁻¹ * w₀) • u := by
      intro w₀
      ext j
      simp [mulVec, Matrix.mul_apply, u]
      ring
    have hquad_M : ∀ (v₀ : ℝ) (v' : κ → ℝ),
        (Sum.elim (fun _ : Unit ↦ v₀) v') ⬝ᵥ (M *ᵥ Sum.elim (fun _ : Unit ↦ v₀) v') =
          α * (v₀ + α⁻¹ * (u ⬝ᵥ v')) ^ 2 + v' ⬝ᵥ (S *ᵥ v') := by
      intro v₀ v'
      have hsc := schur_complement_eq₁₁ B₁₂ D (fun _ : Unit ↦ v₀) v' hA₁₁.isHermitian
      simp only [star_trivial] at hsc
      rw [hM_blocks, dotProduct_mulVec, hsc, ← dotProduct_mulVec, ← dotProduct_mulVec]
      congr 1
      have hAB : ((A₁₁⁻¹ * B₁₂) *ᵥ v') = fun _ : Unit ↦ α⁻¹ * (u ⬝ᵥ v') :=
        funext fun () ↦ hAB_mulVec v'
      have hA_mulVec : ∀ c : ℝ, A₁₁ *ᵥ (fun _ : Unit ↦ c) = fun _ : Unit ↦ α * c :=
        fun c ↦ funext fun () ↦ by simp [mulVec, dotProduct, α]
      rw [hAB]
      have hadd : (fun _ : Unit ↦ v₀) + (fun _ : Unit ↦ α⁻¹ * (u ⬝ᵥ v')) =
          fun _ : Unit ↦ v₀ + α⁻¹ * (u ⬝ᵥ v') := rfl
      rw [hadd, hA_mulVec, dotProduct, Fintype.sum_unique]
      change (v₀ + α⁻¹ * (u ⬝ᵥ v')) * (α * (v₀ + α⁻¹ * (u ⬝ᵥ v'))) = _
      ring
    let _ : Invertible M := hM.isUnit.invertible
    let _ : Invertible (D - B₁₂ᴴ * ⅟A₁₁ * B₁₂) := by
      rw [invOf_eq_nonsing_inv]
      exact hS.isUnit.invertible
    have hMinv_blocks : M⁻¹ =
        fromBlocks (A₁₁⁻¹ + A₁₁⁻¹ * B₁₂ * S⁻¹ * B₁₂ᴴ * A₁₁⁻¹)
          (-(A₁₁⁻¹ * B₁₂ * S⁻¹)) (-(S⁻¹ * B₁₂ᴴ * A₁₁⁻¹)) S⁻¹ := by
      let _ := Matrix.fromBlocks₁₁Invertible A₁₁ B₁₂ B₁₂ᴴ D
      have hinv := invOf_fromBlocks₁₁_eq A₁₁ B₁₂ B₁₂ᴴ D
      simp only [← hM_blocks, invOf_eq_nonsing_inv] at hinv
      exact hinv
    have hquad_Minv : ∀ (w₀ : ℝ) (w' : κ → ℝ),
        (Sum.elim (fun _ : Unit ↦ w₀) w') ⬝ᵥ (M⁻¹ *ᵥ Sum.elim (fun _ : Unit ↦ w₀) w') =
          α⁻¹ * w₀ ^ 2 + (w' - (α⁻¹ * w₀) • u) ⬝ᵥ (S⁻¹ *ᵥ (w' - (α⁻¹ * w₀) • u)) := by
      intro w₀ w'
      have hBA' : B₁₂ᴴ *ᵥ (A₁₁⁻¹ *ᵥ fun _ : Unit ↦ w₀) = (α⁻¹ * w₀) • u := by
        rw [mulVec_mulVec, hBA_mulVec]
      have hAB_dot : ∀ z : κ → ℝ,
          (fun _ : Unit ↦ w₀) ⬝ᵥ (A₁₁⁻¹ *ᵥ (B₁₂ *ᵥ z)) = ((α⁻¹ * w₀) • u) ⬝ᵥ z := by
        intro z
        rw [mulVec_mulVec, dotProduct, Fintype.sum_unique]
        change w₀ * ((A₁₁⁻¹ * B₁₂) *ᵥ z) () = _
        rw [hAB_mulVec z, smul_dotProduct, smul_eq_mul]
        ring
      rw [hMinv_blocks, fromBlocks_mulVec]
      simp only [sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec,
        neg_mulVec, ← mulVec_mulVec, hBA', dotProduct_add, dotProduct_neg]
      have h1 : (fun _ : Unit ↦ w₀) ⬝ᵥ (A₁₁⁻¹ *ᵥ fun _ : Unit ↦ w₀) = α⁻¹ * w₀ ^ 2 := by
        simp [dotProduct, mulVec, hA₁₁_inv_apply, sq]
        ring
      have h5 : (w' - (α⁻¹ * w₀) • u) ⬝ᵥ (S⁻¹ *ᵥ (w' - (α⁻¹ * w₀) • u)) =
          w' ⬝ᵥ (S⁻¹ *ᵥ w') - w' ⬝ᵥ (S⁻¹ *ᵥ ((α⁻¹ * w₀) • u)) -
            ((α⁻¹ * w₀) • u) ⬝ᵥ (S⁻¹ *ᵥ w') +
            ((α⁻¹ * w₀) • u) ⬝ᵥ (S⁻¹ *ᵥ ((α⁻¹ * w₀) • u)) := by
        rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
        ring
      rw [h1, hAB_dot (S⁻¹ *ᵥ ((α⁻¹ * w₀) • u)), hAB_dot (S⁻¹ *ᵥ w'), h5]
      ring
    let pe : (κ → ℤ) × ℤ ≃ (Unit ⊕ κ → ℤ) :=
      { toFun := fun p ↦ Sum.elim (fun _ ↦ p.2) p.1
        invFun := fun x ↦ (x ∘ Sum.inr, x (Sum.inl ()))
        left_inv := fun ⟨x', x₀⟩ ↦ by ext <;> rfl
        right_inv := fun x ↦ by ext (_ | j) <;> rfl }
    let y₀ : ℝ := yU (Sum.inl ())
    let y' : κ → ℝ := yU ∘ Sum.inr
    let z₀ : ℝ := zU (Sum.inl ())
    let z' : κ → ℝ := zU ∘ Sum.inr
    have hsum_lhs : Summable fun p : (κ → ℤ) × ℤ ↦
        Complex.exp (-Real.pi * (((fun i ↦ (pe p i : ℝ) - yU i) ⬝ᵥ
            (M *ᵥ fun i ↦ (pe p i : ℝ) - yU i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (((zU ⬝ᵥ fun i ↦ (pe p i : ℝ) - yU i) : ℝ) : ℂ)) :=
      pe.summable_iff.mpr (summable_thetaGen hM yU zU)
    rw [thetaGen, ← pe.tsum_eq, hsum_lhs.tsum_prod]
    have hstep1 : ∀ x' : κ → ℤ,
        (∑' x₀ : ℤ, Complex.exp (-Real.pi * (((fun i ↦ (pe (x', x₀) i : ℝ) - yU i) ⬝ᵥ
            (M *ᵥ fun i ↦ (pe (x', x₀) i : ℝ) - yU i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I *
            (((zU ⬝ᵥ fun i ↦ (pe (x', x₀) i : ℝ) - yU i) : ℝ) : ℂ))) =
          ((Real.sqrt α)⁻¹ : ℂ) *
            ∑' m₀ : ℤ,
              Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m₀ : ℝ) - z₀ : ℂ) ^ 2 -
                2 * Real.pi * Complex.I * (m₀ : ℂ) * (y₀ : ℂ) -
                Real.pi * (((fun j ↦ (x' j : ℝ) - y' j) ⬝ᵥ
                  (S *ᵥ fun j ↦ (x' j : ℝ) - y' j) : ℝ) : ℂ) +
                2 * Real.pi * Complex.I *
                  ((((z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) ⬝ᵥ
                    fun j ↦ (x' j : ℝ) - y' j) : ℝ) : ℂ)) := by
      intro x'
      set v' : κ → ℝ := fun j ↦ (x' j : ℝ) - y' j
      let t : ℝ := y₀ - α⁻¹ * (u ⬝ᵥ v')
      have hexp : ∀ x₀ : ℤ,
          Complex.exp (-Real.pi * (((fun i ↦ (pe (x', x₀) i : ℝ) - yU i) ⬝ᵥ
              (M *ᵥ fun i ↦ (pe (x', x₀) i : ℝ) - yU i) : ℝ) : ℂ) +
            2 * Real.pi * Complex.I *
              (((zU ⬝ᵥ fun i ↦ (pe (x', x₀) i : ℝ) - yU i) : ℝ) : ℂ)) =
            Complex.exp (-Real.pi * ((v' ⬝ᵥ (S *ᵥ v') : ℝ) : ℂ) +
                2 * Real.pi * Complex.I * ((((z' - (α⁻¹ * z₀) • u) ⬝ᵥ v') : ℝ) : ℂ)) *
              Complex.exp (-Real.pi * (α : ℂ) * ((x₀ : ℝ) - t : ℂ) ^ 2 +
                2 * Real.pi * Complex.I * (z₀ : ℂ) * ((x₀ : ℝ) - t : ℂ)) := by
        intro x₀
        have hv : (fun i ↦ (pe (x', x₀) i : ℝ) - yU i) =
            Sum.elim (fun _ : Unit ↦ (x₀ : ℝ) - y₀) v' := by
          ext (_ | j) <;> rfl
        have hz_split : (zU ⬝ᵥ Sum.elim (fun _ : Unit ↦ (x₀ : ℝ) - y₀) v') =
            z₀ * ((x₀ : ℝ) - y₀) + z' ⬝ᵥ v' := by
          have hzU : zU = Sum.elim (fun _ : Unit ↦ z₀) z' := by ext (_ | j) <;> rfl
          conv_lhs => rw [hzU]
          simp [dotProduct]
        rw [hv, hquad_M, hz_split, ← Complex.exp_add]
        congr 1
        simp only [t, sub_dotProduct, smul_dotProduct, smul_eq_mul]
        push_cast
        ring
      simp_rw [hexp, tsum_mul_left, tsum_cexp_shift_phase_int hα t z₀]
      rw [mul_left_comm]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun m₀ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      simp only [t, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      push_cast
      ring
    simp_rw [hstep1, tsum_mul_left]
    let F : (κ → ℤ) → ℤ → ℂ := fun x' m₀ ↦
      Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m₀ : ℝ) - z₀ : ℂ) ^ 2 -
        2 * Real.pi * Complex.I * (m₀ : ℂ) * (y₀ : ℂ) -
        Real.pi * (((fun j ↦ (x' j : ℝ) - y' j) ⬝ᵥ
          (S *ᵥ fun j ↦ (x' j : ℝ) - y' j) : ℝ) : ℂ) +
        2 * Real.pi * Complex.I *
          ((((z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) ⬝ᵥ
            fun j ↦ (x' j : ℝ) - y' j) : ℝ) : ℂ))
    have hF_summable : Summable (Function.uncurry F) := by
      refine Summable.of_norm ?_
      have hg₁ : Summable fun x' : κ → ℤ ↦
          Real.exp (-Real.pi * ((fun j ↦ (x' j : ℝ) - y' j) ⬝ᵥ
            (S *ᵥ fun j ↦ (x' j : ℝ) - y' j))) := by
        simpa [smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul] using
          (hS.smul Real.pi_pos).summable_posDefThetaShift (WithLp.toLp 2 y')
      have hg₂ : Summable fun m₀ : ℤ ↦
          Real.exp (-Real.pi * α⁻¹ * ((m₀ : ℝ) - z₀) ^ 2) := by
        have h1d := ZLattice.summable_exp_neg_mul_norm_add_sq
          (Submodule.span ℤ {(1 : ℝ)}) (mul_pos Real.pi_pos (inv_pos.mpr hα)) (-z₀)
        have hinj : Function.Injective
            (fun m₀ : ℤ ↦ (⟨(m₀ : ℝ), Submodule.mem_span_singleton.mpr ⟨m₀, by simp⟩⟩ :
              Submodule.span ℤ {(1 : ℝ)})) := by
          intro a b h
          exact Int.cast_injective (congrArg Subtype.val h)
        refine (h1d.comp_injective hinj).congr fun m₀ ↦ congrArg Real.exp ?_
        simp [Real.norm_eq_abs, sq_abs, add_comm (-z₀), ← sub_eq_add_neg]
      have hprod := summable_mul_of_summable_norm
        (f := fun x' : κ → ℤ ↦
          Real.exp (-Real.pi * ((fun j ↦ (x' j : ℝ) - y' j) ⬝ᵥ
            (S *ᵥ fun j ↦ (x' j : ℝ) - y' j))))
        (g := fun m₀ : ℤ ↦ Real.exp (-Real.pi * α⁻¹ * ((m₀ : ℝ) - z₀) ^ 2))
        (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hg₁)
        (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hg₂)
      refine hprod.congr fun ⟨x', m₀⟩ ↦ ?_
      dsimp [Function.uncurry, F]
      rw [← Real.exp_add, Complex.norm_exp]
      congr 1
      simp [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im]
      ring
    change ((Real.sqrt α)⁻¹ : ℂ) * (∑' x' : κ → ℤ, ∑' m₀ : ℤ, F x' m₀) = _
    rw [← hF_summable.tsum_comm]
    have hstep2 : ∀ m₀ : ℤ,
        (∑' x' : κ → ℤ, F x' m₀) =
          Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m₀ : ℝ) - z₀ : ℂ) ^ 2 -
              2 * Real.pi * Complex.I * (m₀ : ℂ) * (y₀ : ℂ)) *
            (((Real.sqrt S.det)⁻¹ : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ((((z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) ⬝ᵥ y') : ℝ) : ℂ)) *
              thetaGen S⁻¹ (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) (-y')) := by
      intro m₀
      have hF_split : ∀ x' : κ → ℤ,
          F x' m₀ =
            Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m₀ : ℝ) - z₀ : ℂ) ^ 2 -
                2 * Real.pi * Complex.I * (m₀ : ℂ) * (y₀ : ℂ)) *
              Complex.exp (-Real.pi * (((fun j ↦ (x' j : ℝ) - y' j) ⬝ᵥ
                  (S *ᵥ fun j ↦ (x' j : ℝ) - y' j) : ℝ) : ℂ) +
                2 * Real.pi * Complex.I *
                  ((((z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) ⬝ᵥ
                    fun j ↦ (x' j : ℝ) - y' j) : ℝ) : ℂ)) := by
        intro x'
        dsimp [F]
        rw [← Complex.exp_add]
        congr 1
        ring
      simp_rw [hF_split, tsum_mul_left]
      congr 1
      exact thetaGen_reciprocity_card n hκ_card hS y' (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u)
    simp_rw [hstep2]
    have hsum_rhs : Summable fun p : (κ → ℤ) × ℤ ↦
        Complex.exp (-Real.pi * (((fun i ↦ (pe p i : ℝ) - zU i) ⬝ᵥ
            (M⁻¹ *ᵥ fun i ↦ (pe p i : ℝ) - zU i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (((-yU ⬝ᵥ fun i ↦ (pe p i : ℝ) - zU i) : ℝ) : ℂ)) :=
      pe.summable_iff.mpr (summable_thetaGen hM.inv zU (-yU))
    have hrhs_match : ∀ m₀ : ℤ,
        Complex.exp (-Real.pi * (α⁻¹ : ℂ) * ((m₀ : ℝ) - z₀ : ℂ) ^ 2 -
            2 * Real.pi * Complex.I * (m₀ : ℂ) * (y₀ : ℂ)) *
          (((Real.sqrt S.det)⁻¹ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ((((z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) ⬝ᵥ y') : ℝ) : ℂ)) *
            thetaGen S⁻¹ (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) (-y')) =
          ((Real.sqrt S.det)⁻¹ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((zU ⬝ᵥ yU : ℝ) : ℂ)) *
            ∑' m' : κ → ℤ,
              Complex.exp (-Real.pi * (((fun i ↦ (pe (m', m₀) i : ℝ) - zU i) ⬝ᵥ
                  (M⁻¹ *ᵥ fun i ↦ (pe (m', m₀) i : ℝ) - zU i) : ℝ) : ℂ) +
                2 * Real.pi * Complex.I *
                  (((-yU ⬝ᵥ fun i ↦ (pe (m', m₀) i : ℝ) - zU i) : ℝ) : ℂ)) := by
      intro m₀
      rw [thetaGen]
      have hpull : ∀ a b c : ℂ, a * (b * c * ∑' m' : κ → ℤ,
          Complex.exp (-Real.pi * (((fun j ↦ (m' j : ℝ) -
              (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) ⬝ᵥ
              (S⁻¹ *ᵥ fun j ↦ (m' j : ℝ) -
                (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) : ℝ) : ℂ) +
            2 * Real.pi * Complex.I *
              (((-y' ⬝ᵥ fun j ↦ (m' j : ℝ) -
                (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) : ℝ) : ℂ))) =
          b * ∑' m' : κ → ℤ, (a * c *
            Complex.exp (-Real.pi * (((fun j ↦ (m' j : ℝ) -
                (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) ⬝ᵥ
                (S⁻¹ *ᵥ fun j ↦ (m' j : ℝ) -
                  (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) : ℝ) : ℂ) +
              2 * Real.pi * Complex.I *
                (((-y' ⬝ᵥ fun j ↦ (m' j : ℝ) -
                  (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) : ℝ) : ℂ))) := by
        intro a b c
        rw [tsum_mul_left]
        ring
      rw [hpull, mul_assoc ((Real.sqrt S.det)⁻¹ : ℂ), ← tsum_mul_left
        (a := Complex.exp (-2 * Real.pi * Complex.I * ((zU ⬝ᵥ yU : ℝ) : ℂ)))]
      congr 1
      refine tsum_congr fun m' ↦ ?_
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hw : (fun i ↦ (pe (m', m₀) i : ℝ) - zU i) =
          Sum.elim (fun _ : Unit ↦ (m₀ : ℝ) - z₀) (fun j ↦ (m' j : ℝ) - z' j) := by
        ext (_ | j) <;> rfl
      have hzy_split : zU ⬝ᵥ yU = z₀ * y₀ + z' ⬝ᵥ y' := by
        have hzU : zU = Sum.elim (fun _ : Unit ↦ z₀) z' := by ext (_ | j) <;> rfl
        have hyU : yU = Sum.elim (fun _ : Unit ↦ y₀) y' := by ext (_ | j) <;> rfl
        conv_lhs => rw [hzU, hyU]
        simp [dotProduct]
      have hyw_split : (-yU ⬝ᵥ Sum.elim (fun _ : Unit ↦ (m₀ : ℝ) - z₀)
          (fun j ↦ (m' j : ℝ) - z' j)) =
          -y₀ * ((m₀ : ℝ) - z₀) + (-y' ⬝ᵥ fun j ↦ (m' j : ℝ) - z' j) := by
        have hyU : (-yU) = Sum.elim (fun _ : Unit ↦ -y₀) (-y') := by ext (_ | j) <;> rfl
        conv_lhs => rw [hyU]
        simp [dotProduct]
      have hw_shift : (fun j ↦ (m' j : ℝ) - (z' + (α⁻¹ * ((m₀ : ℝ) - z₀)) • u) j) =
          (fun j ↦ (m' j : ℝ) - z' j) - (α⁻¹ * ((m₀ : ℝ) - z₀)) • u := by
        ext j
        simp [sub_sub]
      rw [hw, hquad_Minv, hzy_split, hyw_split, hw_shift]
      simp only [add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        neg_dotProduct, smul_eq_mul, dotProduct_comm u y']
      push_cast
      ring
    simp_rw [hrhs_match, tsum_mul_left]
    have hcomm_rhs : (∑' m₀ : ℤ, ∑' m' : κ → ℤ,
        Complex.exp (-Real.pi * (((fun i ↦ (pe (m', m₀) i : ℝ) - zU i) ⬝ᵥ
            (M⁻¹ *ᵥ fun i ↦ (pe (m', m₀) i : ℝ) - zU i) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I *
            (((-yU ⬝ᵥ fun i ↦ (pe (m', m₀) i : ℝ) - zU i) : ℝ) : ℂ))) =
        thetaGen M⁻¹ zU (-yU) := by
      have hunc : Summable (Function.uncurry fun (m' : κ → ℤ) (m₀ : ℤ) ↦
          Complex.exp (-Real.pi * (((fun i ↦ (pe (m', m₀) i : ℝ) - zU i) ⬝ᵥ
              (M⁻¹ *ᵥ fun i ↦ (pe (m', m₀) i : ℝ) - zU i) : ℝ) : ℂ) +
            2 * Real.pi * Complex.I *
              (((-yU ⬝ᵥ fun i ↦ (pe (m', m₀) i : ℝ) - zU i) : ℝ) : ℂ))) := hsum_rhs
      rw [hunc.tsum_comm, ← hsum_rhs.tsum_prod]
      conv_rhs => rw [thetaGen, ← pe.tsum_eq]
    rw [hcomm_rhs, hdet_split, Real.sqrt_mul hα.le, Complex.ofReal_mul, mul_inv]
    ring

/-- **Multivariate Bellman–Sherman theta reciprocity** (complex form, `π`-scaled): for any
positive-definite real matrix `B` and shift `y : EuclideanSpace ℝ ι`, the shifted theta series of
`π • B` equals `(√det B)⁻¹` times the character-modulated theta series of `π • B⁻¹` at frequency
`2π • y`. -/
theorem ofReal_posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) (y : EuclideanSpace ℝ ι) :
    ((posDefThetaShift (Real.pi • B) y : ℝ) : ℂ) =
      ((Real.sqrt B.det)⁻¹ : ℂ) *
        posDefThetaChar (Real.pi • B⁻¹) ((2 * Real.pi) • y) := by
  have hrec := thetaGen_reciprocity_card (Fintype.card ι) rfl hB y 0
  have hlhs : thetaGen B y 0 = ((posDefThetaShift (Real.pi • B) y : ℝ) : ℂ) := by
    rw [thetaGen, posDefThetaShift_def, Complex.ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [Complex.ofReal_exp]
    congr 1
    simp [smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]
  have hrhs : thetaGen B⁻¹ 0 (-y) =
      posDefThetaChar (Real.pi • B⁻¹) ((2 * Real.pi) • y) := by
    rw [thetaGen, posDefThetaChar_def, ← (Equiv.neg (ι → ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ congrArg Complex.exp ?_
    have hm : (fun i ↦ ((Equiv.neg (ι → ℤ) m i : ℝ) - (0 : ι → ℝ) i)) =
        -(fun i ↦ (m i : ℝ)) := by
      ext i; simp [Equiv.neg]
    have hdot : (-y.ofLp ⬝ᵥ -(fun i ↦ (m i : ℝ))) = ∑ i, y i * (m i : ℝ) := by
      simp [dotProduct]
    rw [hm, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, hdot]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, PiLp.smul_apply]
    push_cast
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  rw [hlhs, hrhs] at hrec
  simpa using hrec

/-- **Multivariate Bellman–Sherman theta reciprocity** (real form, `π`-scaled). -/
theorem posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) (y : EuclideanSpace ℝ ι) :
    posDefThetaShift (Real.pi • B) y =
      (Real.sqrt B.det)⁻¹ *
        (posDefThetaChar (Real.pi • B⁻¹) ((2 * Real.pi) • y)).re := by
  have h := congrArg Complex.re
    (ofReal_posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar hB y)
  simpa using h

/-- **Multivariate Bellman–Sherman theta reciprocity** (complex form, unscaled matrix `B`). -/
theorem posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_posDefThetaChar {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) (y : EuclideanSpace ℝ ι) :
    ((posDefThetaShift B y : ℝ) : ℂ) =
      ((Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt B.det : ℝ) : ℂ) *
        posDefThetaChar (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) := by
  have hpi_inv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hA : (Real.pi⁻¹ • B).PosDef := hB.smul hpi_inv
  have hrec := ofReal_posDefThetaShift_pi_eq_inv_sqrt_det_mul_posDefThetaChar hA y
  have hsmul : Real.pi • (Real.pi⁻¹ • B) = B := by
    rw [smul_smul, mul_inv_cancel₀ Real.pi_ne_zero, one_smul]
  have hinv : Real.pi • (Real.pi⁻¹ • B)⁻¹ = Real.pi ^ 2 • B⁻¹ := by
    let u : ℝˣ := Units.mk0 Real.pi⁻¹ (inv_ne_zero Real.pi_ne_zero)
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
    have hsmul_inv : (u • B)⁻¹ = u⁻¹ • B⁻¹ := Matrix.inv_smul' B u hB_unit
    change Real.pi • (u • B)⁻¹ = _
    rw [hsmul_inv, Units.smul_def, smul_smul]
    have hcoeff : Real.pi * ((u⁻¹ : ℝˣ) : ℝ) = Real.pi ^ 2 := by
      simp [u, sq]
    rw [hcoeff]
  have hdet : (Real.sqrt (Real.pi⁻¹ • B).det)⁻¹ =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt B.det := by
    rw [det_smul, inv_pow, Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv,
      div_eq_mul_inv]
    have hsq : Real.sqrt (Real.pi ^ Fintype.card ι) =
        Real.pi ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi,
        ← Real.rpow_mul Real.pi_pos.le, ← div_eq_mul_one_div]
    rw [hsq]
  rw [hsmul, hinv] at hrec
  rw [hrec, ← hdet]
  simp only [Complex.ofReal_inv]

/-- **Multivariate Bellman–Sherman theta reciprocity** (real form, unscaled matrix `B`). -/
theorem posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) (y : EuclideanSpace ℝ ι) :
    posDefThetaShift B y =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt B.det *
        (posDefThetaChar (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y)).re := by
  have h := congrArg Complex.re
    (posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_posDefThetaChar hB y)
  simpa using h

/-- **Unshifted multivariate theta reciprocity**: `posDefTheta B` transforms into
`posDefTheta (π^2 • B⁻¹)` with prefactor `π^(|ι|/2) / √det B`. -/
theorem posDefTheta_eq_pi_pow_div_sqrt_det_mul_posDefTheta {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    B.posDefTheta =
      Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt B.det *
        (Real.pi ^ 2 • B⁻¹).posDefTheta := by
  simpa using posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hB 0

/-- For every positive-definite real matrix `B` and every frequency `b : EuclideanSpace ℝ ι`, the
real part `(B.posDefThetaChar b).re` is strictly positive. -/
theorem PosDef.re_posDefThetaChar_pos {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (b : EuclideanSpace ℝ ι) :
    0 < (B.posDefThetaChar b).re := by
  classical
  let A : Matrix ι ι ℝ := Real.pi ^ 2 • B⁻¹
  have hA : A.PosDef := hB.inv.smul (sq_pos_of_pos Real.pi_pos)
  let y : EuclideanSpace ℝ ι := (2 * Real.pi)⁻¹ • b
  have hy : (2 * Real.pi) • y = b := by
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  have hAinv : Real.pi ^ 2 • A⁻¹ = B := by
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    let u : ℝˣ := Units.mk0 (Real.pi ^ 2) hpi2
    have hBinv_unit : IsUnit B⁻¹.det := isUnit_iff_ne_zero.mpr hB.inv.det_pos.ne'
    have hsmul_inv : (u • B⁻¹)⁻¹ = u⁻¹ • (B⁻¹)⁻¹ := Matrix.inv_smul' B⁻¹ u hBinv_unit
    let _ : Invertible B := hB.isUnit.invertible
    dsimp [A]
    change Real.pi ^ 2 • (u • B⁻¹)⁻¹ = B
    rw [hsmul_inv, inv_inv_of_invertible, Units.smul_def, smul_smul]
    have hcoeff : Real.pi ^ 2 * ((u⁻¹ : ℝˣ) : ℝ) = 1 := by simp [u]
    rw [hcoeff, one_smul]
  have hrec := posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hA y
  rw [hy, hAinv] at hrec
  have hpos_lhs : 0 < A.posDefThetaShift y := hA.posDefThetaShift_pos y
  have hpos_fac : 0 < Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt A.det :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hA.det_pos)
  rw [hrec] at hpos_lhs
  exact pos_of_mul_pos_right hpos_lhs hpos_fac.le

/-- Every shifted Gaussian theta value of a positive-definite real matrix is bounded above by its
unshifted value at `0`. -/
theorem PosDef.posDefThetaShift_le_posDefTheta {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (y : EuclideanSpace ℝ ι) :
    B.posDefThetaShift y ≤ B.posDefTheta := by
  classical
  rw [posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hB y,
    posDefTheta_eq_pi_pow_div_sqrt_det_mul_posDefTheta hB]
  have hdual : (Real.pi ^ 2 • B⁻¹).PosDef := hB.inv.smul (sq_pos_of_pos Real.pi_pos)
  have hfac : 0 ≤ Real.pi ^ ((Fintype.card ι : ℝ) / 2) / Real.sqrt B.det :=
    div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (hdual.re_posDefThetaChar_le_posDefTheta ((2 * Real.pi) • y)) hfac

end Reciprocity

end Matrix

namespace ZLattice

section Basic

/-- Shifted Gaussian theta series `∑_{u ∈ Λ} exp(-τ ‖u - v‖^2)` of a `ℤ`-submodule `Λ` in a normed
group `E`. -/
noncomputable def shiftedTheta {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E)
    (τ : ℝ) (v : E) : ℝ :=
  ∑' u : Λ, Real.exp (-τ * ‖(u : E) - v‖ ^ 2)

theorem shiftedTheta_def {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E)
    (τ : ℝ) (v : E) :
    shiftedTheta Λ τ v = ∑' u : Λ, Real.exp (-τ * ‖(u : E) - v‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem shiftedTheta_neg {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E)
    (τ : ℝ) (v : E) :
    shiftedTheta Λ τ (-v) = shiftedTheta Λ τ v := by
  rw [shiftedTheta_def, ← (Equiv.neg Λ).tsum_eq, shiftedTheta_def]
  refine tsum_congr fun u ↦ congrArg Real.exp (congrArg (fun r ↦ -τ * r ^ 2) ?_)
  change ‖((-u : Λ) : E) - -v‖ = ‖(u : E) - v‖
  rw [Submodule.coe_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, norm_sub_rev]

/-- Translation invariance of `ZLattice.shiftedTheta` by lattice vectors `w ∈ Λ`. -/
theorem shiftedTheta_add_mem {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E)
    (τ : ℝ) (v : E) {w : E} (hw : w ∈ Λ) :
    shiftedTheta Λ τ (v + w) = shiftedTheta Λ τ v := by
  rw [shiftedTheta_def, ← (Equiv.addRight (⟨w, hw⟩ : Λ)).tsum_eq, shiftedTheta_def]
  refine tsum_congr fun u ↦ congrArg Real.exp ?_
  congr 2
  simp [add_sub_add_right_eq_sub]

/-- Subtraction invariance of `ZLattice.shiftedTheta` by lattice vectors `w ∈ Λ`. -/
theorem shiftedTheta_sub_mem {E : Type*} [NormedAddCommGroup E] (Λ : Submodule ℤ E)
    (τ : ℝ) (v : E) {w : E} (hw : w ∈ Λ) :
    shiftedTheta Λ τ (v - w) = shiftedTheta Λ τ v := by
  rw [sub_eq_add_neg]
  exact shiftedTheta_add_mem Λ τ v (Λ.neg_mem hw)

/-- For `0 < τ`, the Gaussian series over any discrete `ℤ`-submodule `Λ` of a finite-dimensional
real normed space is summable. -/
theorem summable_shiftedTheta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] {τ : ℝ} (hτ : 0 < τ)
    (v : E) :
    Summable fun u : Λ ↦ Real.exp (-τ * ‖(u : E) - v‖ ^ 2) := by
  refine (ZLattice.summable_exp_neg_mul_norm_add_sq Λ hτ (-v)).congr fun u ↦ congrArg Real.exp ?_
  rw [add_comm (-v), ← sub_eq_add_neg]

/-- For `0 < τ`, the unshifted Gaussian theta value `shiftedTheta Λ τ 0` is at least `1`. -/
theorem one_le_shiftedTheta_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] {τ : ℝ} (hτ : 0 < τ) :
    1 ≤ shiftedTheta Λ τ 0 := by
  rw [shiftedTheta_def]
  have h0 : Real.exp (-τ * ‖((0 : Λ) : E) - 0‖ ^ 2) = 1 := by simp
  exact h0 ▸ (summable_shiftedTheta Λ hτ 0).le_tsum (0 : Λ) fun _ _ ↦ (Real.exp_pos _).le

/-- For `0 < τ`, `shiftedTheta Λ τ v` is strictly positive at every shift `v : E`. -/
theorem shiftedTheta_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] {τ : ℝ} (hτ : 0 < τ)
    (v : E) :
    0 < shiftedTheta Λ τ v := by
  rw [shiftedTheta_def]
  exact lt_of_lt_of_le (Real.exp_pos _)
    ((summable_shiftedTheta Λ hτ v).le_tsum (0 : Λ) fun _ _ ↦ (Real.exp_pos _).le)

end Basic

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- In any `ℤ`-basis `u : Basis ι ℤ Λ` of a full `ℤ`-lattice `Λ`, `ZLattice.shiftedTheta Λ τ v`
coincides with `Matrix.posDefThetaShift` of the scaled Gram matrix `τ • Matrix.gram ℝ u` evaluated
at the `ℝ`-basis coordinate vector of `v`. -/
theorem shiftedTheta_eq_posDefThetaShift_gram (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {ι : Type*} [Fintype ι] (u : Module.Basis ι ℤ Λ) (τ : ℝ) (v : E) :
    shiftedTheta Λ τ v =
      Matrix.posDefThetaShift (τ • Matrix.gram ℝ fun i ↦ (u i : E))
        (WithLp.toLp 2 ((u.ofZLatticeBasis ℝ Λ).repr v)) := by
  let e : (ι → ℤ) ≃ Λ := (u.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ ι)).symm.toEquiv
  rw [shiftedTheta_def, ← e.tsum_eq, Matrix.posDefThetaShift_def]
  refine tsum_congr fun x ↦ congrArg Real.exp ?_
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 ((u.ofZLatticeBasis ℝ Λ).repr v)
  have hex : ((e x : Λ) : E) = ∑ i, (x i : ℝ) • (u i : E) := by
    have hrepr : e x = ∑ i, x i • u i := by
      simp [e, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    rw [hrepr, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
  have hv : v = ∑ i, y i • (u i : E) := by
    conv_lhs => rw [← (u.ofZLatticeBasis ℝ Λ).sum_repr v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((u.ofZLatticeBasis ℝ Λ).repr v i) • (u.ofZLatticeBasis ℝ Λ i) = _
    rw [u.ofZLatticeBasis_apply ℝ]
  have hsub : ((e x : Λ) : E) - v = ∑ i, ((x i : ℝ) - y i) • (u i : E) := by
    rw [hex, hv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul]
  have hnorm : ‖((e x : Λ) : E) - v‖ ^ 2 =
      (fun i ↦ (x i : ℝ) - y i) ⬝ᵥ
        ((Matrix.gram ℝ (fun i ↦ (u i : E))).mulVec fun i ↦ (x i : ℝ) - y i) := by
    rw [← real_inner_self_eq_norm_sq, hsub, ← Matrix.star_dotProduct_gram_mulVec, star_trivial]
  rw [hnorm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul]

/-- If `Λ₀ ≤ Λ` are full `ℤ`-lattices in `E`, the relative index
`Λ₀.toAddSubgroup.relIndex Λ.toAddSubgroup` is strictly positive. -/
theorem relIndex_pos_of_le {Λ₀ Λ : Submodule ℤ E} [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hΛ : Λ₀ ≤ Λ) :
    0 < Λ₀.toAddSubgroup.relIndex Λ.toAddSubgroup := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hdiv : 0 < ZLattice.covolume Λ₀ MeasureTheory.volume /
      ZLattice.covolume Λ MeasureTheory.volume :=
    div_pos (ZLattice.covolume_pos Λ₀ MeasureTheory.volume)
      (ZLattice.covolume_pos Λ MeasureTheory.volume)
  rw [ZLattice.covolume_div_covolume_eq_relIndex' Λ₀ Λ hΛ] at hdiv
  exact_mod_cast hdiv

/-- If `Λ₀ ≤ Λ` are full `ℤ`-lattices in `E`, the coset quotient
`Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup` is finite. -/
theorem finite_quotient_subgroupOf {Λ₀ Λ : Submodule ℤ E} [DiscreteTopology Λ₀]
    [IsZLattice ℝ Λ₀] [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hΛ : Λ₀ ≤ Λ) :
    Finite (Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
  Nat.finite_of_card_ne_zero (relIndex_pos_of_le hΛ).ne'

/-- **Superlattice coset decomposition of the Gaussian theta series**: for full `ℤ`-lattices
`Λ₀ ≤ Λ`, `0 < τ`, and any finite family of coset representatives `rep : Q → Λ` bijecting onto
`Λ / Λ₀`, `shiftedTheta Λ τ v` splits as the sum of `shiftedTheta Λ₀ τ (v - rep q)`. -/
theorem shiftedTheta_eq_sum_coset_rep {Λ₀ Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : Λ₀ ≤ Λ)
    {Q : Type*} [Fintype Q] (rep : Q → Λ)
    (hrep : Function.Bijective fun q : Q ↦
      (QuotientAddGroup.mk (rep q) :
        Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup))
    {τ : ℝ} (hτ : 0 < τ) (v : E) :
    shiftedTheta Λ τ v = ∑ q : Q, shiftedTheta Λ₀ τ (v - (rep q : E)) := by
  let H : AddSubgroup Λ.toAddSubgroup := Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup
  let φ : Q × Λ₀ → Λ := fun p ↦ rep p.1 + ⟨p.2.val, hΛ p.2.property⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ h
      have hmk : (QuotientAddGroup.mk (rep q₁) : Λ.toAddSubgroup ⧸ H) =
          QuotientAddGroup.mk (rep q₂) := by
        have hsub : -(rep q₁ : Λ.toAddSubgroup) + rep q₂ ∈ H := by
          rw [AddSubgroup.mem_addSubgroupOf]
          have he : (rep q₁ : E) + (u₁ : E) = (rep q₂ : E) + (u₂ : E) :=
            congrArg Subtype.val h
          have he' : -(rep q₁ : E) + (rep q₂ : E) = (u₁ : E) - (u₂ : E) := by
            calc
              -(rep q₁ : E) + (rep q₂ : E) =
                  ((rep q₁ : E) + (u₁ : E)) - (rep q₁ : E) - (u₂ : E) := by
                rw [he]; abel
              _ = (u₁ : E) - (u₂ : E) := by abel
          change -(rep q₁ : E) + (rep q₂ : E) ∈ Λ₀
          rw [he']
          exact Λ₀.sub_mem u₁.property u₂.property
        exact QuotientAddGroup.eq.mpr hsub
      have hq : q₁ = q₂ := hrep.1 hmk
      subst hq
      have hu : u₁ = u₂ := by
        apply Subtype.ext
        have he := congrArg Subtype.val h
        exact add_left_cancel he
      rw [hu]
    · intro x
      obtain ⟨q, hq⟩ := hrep.2 (QuotientAddGroup.mk x)
      have hmem : (x : E) - (rep q : E) ∈ Λ₀ := by
        have hsub : -(rep q : Λ.toAddSubgroup) + x ∈ H := QuotientAddGroup.eq.mp hq
        rw [AddSubgroup.mem_addSubgroupOf] at hsub
        change -(rep q : E) + (x : E) ∈ Λ₀ at hsub
        rwa [sub_eq_add_neg, add_comm]
      refine ⟨(q, ⟨(x : E) - (rep q : E), hmem⟩), ?_⟩
      apply Subtype.ext
      change (rep q : E) + ((x : E) - (rep q : E)) = (x : E)
      abel
  let ev : Q × Λ₀ ≃ Λ := Equiv.ofBijective φ hφ
  have hsum : Summable fun p : Q × Λ₀ ↦ Real.exp (-τ * ‖((ev p : Λ) : E) - v‖ ^ 2) :=
    ev.summable_iff.mpr (summable_shiftedTheta Λ hτ v)
  rw [shiftedTheta_def, ← ev.tsum_eq, hsum.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [shiftedTheta_def]
  refine tsum_congr fun u₀ ↦ congrArg Real.exp ?_
  congr 2
  change ‖((rep q : E) + (u₀ : E)) - v‖ = ‖(u₀ : E) - (v - (rep q : E))‖
  congr 1
  abel

/-- Quotient-representative form of the superlattice coset decomposition of
`ZLattice.shiftedTheta`. -/
theorem shiftedTheta_eq_sum_quotient_out {Λ₀ Λ : Submodule ℤ E} [DiscreteTopology Λ]
    (hΛ : Λ₀ ≤ Λ)
    [Fintype (Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup)]
    {τ : ℝ} (hτ : 0 < τ) (v : E) :
    shiftedTheta Λ τ v =
      ∑ q : Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup,
        shiftedTheta Λ₀ τ (v - ((Quotient.out q : Λ.toAddSubgroup) : E)) := by
  refine shiftedTheta_eq_sum_coset_rep hΛ Quotient.out ⟨?_, ?_⟩ hτ v
  · intro q₁ q₂ h
    dsimp only at h
    have h₁ : QuotientAddGroup.mk (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
    have h₂ : QuotientAddGroup.mk (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
    rw [← h₁, ← h₂, h]
  · intro q
    exact ⟨q, Quotient.out_eq q⟩

/-- **Banaszczyk–Aharonov–Regev upper shifted theta inequality**: for every full `ℤ`-lattice `Λ`,
`0 < τ`, and `v : E`, shifting by `v` never increases `shiftedTheta`:
`shiftedTheta Λ τ v ≤ shiftedTheta Λ τ 0`. -/
theorem shiftedTheta_le_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {τ : ℝ} (hτ : 0 < τ) (v : E) :
    shiftedTheta Λ τ v ≤ shiftedTheta Λ τ 0 := by
  classical
  let u := Module.Free.chooseBasis ℤ Λ
  rw [shiftedTheta_eq_posDefThetaShift_gram Λ u τ v,
    shiftedTheta_eq_posDefThetaShift_gram Λ u τ 0]
  have hli : LinearIndependent ℝ (fun i ↦ (u i : E)) := by
    have heq : (fun i ↦ (u i : E)) = ⇑(u.ofZLatticeBasis ℝ Λ) := by
      ext i
      exact (u.ofZLatticeBasis_apply ℝ Λ i).symm
    rw [heq]
    exact (u.ofZLatticeBasis ℝ Λ).linearIndependent
  have hB : (τ • Matrix.gram ℝ fun i ↦ (u i : E)).PosDef :=
    (Matrix.posDef_gram_of_linearIndependent hli).smul hτ
  have h0 : (WithLp.toLp 2 ⇑((u.ofZLatticeBasis ℝ Λ).repr (0 : E))) = 0 := by
    ext i
    simp
  rw [h0, Matrix.posDefThetaShift_zero]
  exact hB.posDefThetaShift_le_posDefTheta _

/-- For full `ℤ`-lattices `Λ₀ ≤ Λ` and `0 < τ`, `shiftedTheta Λ τ v` is bounded above by the
covolume ratio `(covolume Λ₀ / covolume Λ)` times `shiftedTheta Λ₀ τ 0`. -/
theorem shiftedTheta_le_covolume_div_covolume_mul_zero [MeasurableSpace E] [BorelSpace E]
    {Λ₀ Λ : Submodule ℤ E} [DiscreteTopology Λ₀] [IsZLattice ℝ Λ₀]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hΛ : Λ₀ ≤ Λ) {τ : ℝ} (hτ : 0 < τ) (v : E) :
    shiftedTheta Λ τ v ≤
      (ZLattice.covolume Λ₀ / ZLattice.covolume Λ) * shiftedTheta Λ₀ τ 0 := by
  have : Finite (Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
    finite_quotient_subgroupOf hΛ
  let _ : Fintype (Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) :=
    Fintype.ofFinite _
  rw [shiftedTheta_eq_sum_quotient_out hΛ hτ v,
    ZLattice.covolume_div_covolume_eq_relIndex' Λ₀ Λ hΛ]
  have hcard :
      (Fintype.card (Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup) : ℝ) =
        (Λ₀.toAddSubgroup.relIndex Λ.toAddSubgroup : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [← hcard]
  calc
    (∑ q : Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup,
        shiftedTheta Λ₀ τ (v - ((Quotient.out q : Λ.toAddSubgroup) : E))) ≤
        ∑ _q : Λ.toAddSubgroup ⧸ Λ₀.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup,
          shiftedTheta Λ₀ τ 0 :=
      Finset.sum_le_sum fun q _ ↦ shiftedTheta_le_zero Λ₀ hτ _
    _ = _ := by simp

/-- Every vector `v : E` admits a closest point `u₀ ∈ Λ` in any discrete `ℤ`-submodule `Λ` of a
finite-dimensional real inner product space, attaining `Metric.infDist v (Λ : Set E)`. -/
theorem exists_norm_sub_eq_infDist (Λ : Submodule ℤ E) [DiscreteTopology Λ] (v : E) :
    ∃ u₀ ∈ Λ, ‖v - u₀‖ = Metric.infDist v (Λ : Set E) := by
  have hclosed : IsClosed (Λ : Set E) := Λ.toAddSubgroup.isClosed_of_discreteTopology
  obtain ⟨u₀, hu₀, hdist⟩ := hclosed.exists_infDist_eq_dist ⟨0, Λ.zero_mem⟩ v
  exact ⟨u₀, hu₀, by rw [hdist, dist_eq_norm]⟩

private theorem two_mul_exp_half_add_le_exp_add_exp (a b : ℝ) :
    2 * Real.exp ((a + b) / 2) ≤ Real.exp a + Real.exp b := by
  let m : ℝ := (a + b) / 2
  let d : ℝ := (a - b) / 4
  have ha : a = m + (d + d) := by dsimp [m, d]; ring
  have hb : b = m + (-d + -d) := by dsimp [m, d]; ring
  have hprod : Real.exp d * Real.exp (-d) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : 0 ≤ Real.exp m * (Real.exp d ^ 2 - 2 + Real.exp (-d) ^ 2) := by
    have hdiff : (Real.exp d - Real.exp (-d)) ^ 2 = Real.exp d ^ 2 - 2 + Real.exp (-d) ^ 2 := by
      calc
        (Real.exp d - Real.exp (-d)) ^ 2 =
            Real.exp d ^ 2 - 2 * (Real.exp d * Real.exp (-d)) + Real.exp (-d) ^ 2 := by ring
        _ = Real.exp d ^ 2 - 2 + Real.exp (-d) ^ 2 := by rw [hprod]; ring
    rw [← hdiff]
    exact mul_nonneg (Real.exp_pos m).le (sq_nonneg _)
  have hexp1 : Real.exp (m + (d + d)) = Real.exp m * (Real.exp d) ^ 2 := by
    rw [Real.exp_add, Real.exp_add, sq]
  have hexp2 : Real.exp (m + (-d + -d)) = Real.exp m * (Real.exp (-d)) ^ 2 := by
    rw [Real.exp_add, Real.exp_add, sq]
  have hm : (m + (d + d) + (m + (-d + -d))) / 2 = m := by ring
  rw [ha, hb, hexp1, hexp2, hm]
  linarith [hsq]

/-- **Banaszczyk–Aharonov–Regev lower shifted theta inequality**: for every discrete `ℤ`-submodule
`Λ` of a finite-dimensional real inner product space, `0 < τ`, and `v : E`,
`shiftedTheta Λ τ 0 ≤ exp(τ * infDist(v, Λ)^2) * shiftedTheta Λ τ v`. -/
theorem shiftedTheta_zero_le_mul_exp_infDist_sq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {τ : ℝ} (hτ : 0 < τ) (v : E) :
    shiftedTheta Λ τ 0 ≤
      Real.exp (τ * Metric.infDist v (Λ : Set E) ^ 2) * shiftedTheta Λ τ v := by
  obtain ⟨u₀, hu₀, hdist⟩ := exists_norm_sub_eq_infDist Λ v
  let w : E := v - u₀
  have htrans : shiftedTheta Λ τ v = shiftedTheta Λ τ w := by
    have hv : v = w + u₀ := by dsimp [w]; abel
    rw [hv, shiftedTheta_add_mem Λ τ w hu₀]
  rw [htrans, ← hdist]
  have hneg_sum : shiftedTheta Λ τ w = ∑' u : Λ, Real.exp (-τ * ‖(u : E) + w‖ ^ 2) := by
    rw [shiftedTheta_def, ← (Equiv.neg Λ).tsum_eq]
    refine tsum_congr fun u ↦ congrArg Real.exp ?_
    have hn : ‖((Equiv.neg Λ u : Λ) : E) - w‖ = ‖(u : E) + w‖ := by
      change ‖-(u : E) - w‖ = ‖(u : E) + w‖
      rw [← norm_neg]
      congr 1
      abel
    rw [hn]
  have hsum1 := summable_shiftedTheta Λ hτ w
  have hsum2 : Summable fun u : Λ ↦ Real.exp (-τ * ‖(u : E) + w‖ ^ 2) := by
    refine (summable_shiftedTheta Λ hτ (-w)).congr fun u ↦ congrArg Real.exp ?_
    rw [sub_neg_eq_add]
  have hsum0 := summable_shiftedTheta Λ hτ 0
  have hbound : ∀ u : Λ,
      2 * (Real.exp (-τ * ‖w‖ ^ 2) * Real.exp (-τ * ‖(u : E) - 0‖ ^ 2)) ≤
        Real.exp (-τ * ‖(u : E) - w‖ ^ 2) + Real.exp (-τ * ‖(u : E) + w‖ ^ 2) := by
    intro u
    have hpar : ‖(u : E) + w‖ ^ 2 + ‖(u : E) - w‖ ^ 2 = 2 * (‖(u : E)‖ ^ 2 + ‖w‖ ^ 2) := by
      have hp := parallelogram_law_with_norm ℝ (u : E) w
      linarith
    have hhalf : ((-τ * ‖(u : E) - w‖ ^ 2) + (-τ * ‖(u : E) + w‖ ^ 2)) / 2 =
        -τ * ‖w‖ ^ 2 + -τ * ‖(u : E) - 0‖ ^ 2 := by
      rw [sub_zero]
      nlinarith [hpar]
    calc
      2 * (Real.exp (-τ * ‖w‖ ^ 2) * Real.exp (-τ * ‖(u : E) - 0‖ ^ 2)) =
          2 * Real.exp (((-τ * ‖(u : E) - w‖ ^ 2) + (-τ * ‖(u : E) + w‖ ^ 2)) / 2) := by
        rw [← Real.exp_add, hhalf]
      _ ≤ Real.exp (-τ * ‖(u : E) - w‖ ^ 2) + Real.exp (-τ * ‖(u : E) + w‖ ^ 2) :=
        two_mul_exp_half_add_le_exp_add_exp _ _
  have htsum := ((hsum0.mul_left (Real.exp (-τ * ‖w‖ ^ 2))).mul_left 2).tsum_le_tsum
    hbound (hsum1.add hsum2)
  rw [tsum_mul_left, tsum_mul_left, ← shiftedTheta_def, hsum1.tsum_add hsum2, ← shiftedTheta_def,
    ← hneg_sum] at htsum
  have htsum' : Real.exp (-τ * ‖w‖ ^ 2) * shiftedTheta Λ τ 0 ≤ shiftedTheta Λ τ w := by
    linarith
  calc
    shiftedTheta Λ τ 0 =
        Real.exp (τ * ‖w‖ ^ 2) * (Real.exp (-τ * ‖w‖ ^ 2) * shiftedTheta Λ τ 0) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp (τ * ‖w‖ ^ 2) * shiftedTheta Λ τ w :=
      mul_le_mul_of_nonneg_left htsum' (Real.exp_pos _).le

end FiniteDimensional

end InnerProduct

end ZLattice
