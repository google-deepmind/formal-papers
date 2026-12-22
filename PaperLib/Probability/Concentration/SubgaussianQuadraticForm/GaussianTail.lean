module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Concentration.SubGamma
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gram Spectral Moments and Gaussian Quadratic-Linear Tail Bounds

Spectral moment identities for Gram and co-Gram matrices, cumulant and exponential moment bounds
for quadratic-plus-linear forms of independent Gaussian variables, the Laurent–Massart weighted
$\chi^2_1$ upper tail inequality, and the isotropic multivariate Gaussian quadratic-form tail
inequality:

1. **Gram and co-Gram spectral moments**:
   `PaperLib.Matrix.sum_eigenvalues_transpose_mul_self`,
   `PaperLib.Matrix.sum_sq_eigenvalues_transpose_mul_self`,
   `PaperLib.Matrix.norm_eigenvalues_transpose_mul_self`, and matching co-Gram identities for
   $A A^T$.
2. **Gaussian quadratic-plus-linear CGF and MGF bounds**:
   `PaperLib.ProbabilityTheory.iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le` and
   `PaperLib.ProbabilityTheory.integral_exp_quad_add_linear_stdGaussian_le`.
3. **Weighted $\chi^2_1$ and isotropic Gaussian quadratic tails**:
   `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_mul_chiSquared_one_gt_le`,
   `PaperLib.ProbabilityTheory.measureReal_quadForm_gt_le_of_hasLaw_stdGaussian`,
   `PaperLib.ProbabilityTheory.measureReal_quadForm_gt_le_of_hasLaw_multivariateGaussian_zero_one`,
   and `PaperLib.ProbabilityTheory.exists_gaussian_quadForm_tail_witness_and_sharpness`.

## Main declarations

- `PaperLib.Matrix.sum_eigenvalues_transpose_mul_self`,
  `PaperLib.Matrix.sum_sq_eigenvalues_transpose_mul_self`,
  `PaperLib.Matrix.norm_eigenvalues_transpose_mul_self`.
- `PaperLib.ProbabilityTheory.iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le`,
  `PaperLib.ProbabilityTheory.integral_exp_quad_add_linear_stdGaussian_le`.
- `PaperLib.ProbabilityTheory.iIndepFun.measureReal_sum_mul_chiSquared_one_gt_le`,
  `PaperLib.ProbabilityTheory.measureReal_quadForm_gt_le_of_hasLaw_stdGaussian`,
  `PaperLib.ProbabilityTheory.exists_gaussian_quadForm_tail_witness_and_sharpness`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Gram and co-Gram spectral moment identities -/

namespace PaperLib.Matrix

open _root_.Matrix

section GramSpectralMoments

/-- Positive semidefiniteness of the real Gram matrix $A^{\mathsf{T}} A$. -/
theorem posSemidef_transpose_mul_self_real {m n : Type*} [Fintype m] [Finite n]
    (A : Matrix m n ℝ) :
    (Aᵀ * A).PosSemidef := by
  cases nonempty_fintype n
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self A

/-- Positive semidefiniteness of the real co-Gram matrix $A A^{\mathsf{T}}$. -/
theorem posSemidef_self_mul_transpose_real {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) :
    (A * Aᵀ).PosSemidef := by
  cases nonempty_fintype m
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A

section FiniteDims

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Every orthogonal/unitary real matrix has $\ell_2$ operator norm at most $1$. -/
private lemma l2_opNorm_coe_unitary_le_one [DecidableEq m] (U : unitaryGroup m ℝ) :
    ‖(U : Matrix m m ℝ)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix m m ℝ)‖ * ‖(U : Matrix m m ℝ)‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self (U : Matrix m m ℝ),
      show (U : Matrix m m ℝ)ᴴ * (U : Matrix m m ℝ) = 1 from U.property.1]
    rcases isEmpty_or_nonempty m with hm | hm
    · rw [Subsingleton.elim (1 : Matrix m m ℝ) 0, norm_zero]
      exact zero_le_one
    · simp
  nlinarith [norm_nonneg (U : Matrix m m ℝ)]

/-- Unitary conjugation preserves the $\ell_2$ operator norm of a square real matrix. -/
private lemma l2_opNorm_conjStarAlgAut_unitary [DecidableEq m] (U : unitaryGroup m ℝ)
    (D : Matrix m m ℝ) :
    ‖Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U D‖ = ‖D‖ := by
  have hle : ∀ (V : unitaryGroup m ℝ) (M : Matrix m m ℝ),
      ‖Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) V M‖ ≤ ‖M‖ := fun V M ↦ by
    rw [Unitary.conjStarAlgAut_apply]
    have hU1 : ‖(V : Matrix m m ℝ)‖ ≤ 1 := l2_opNorm_coe_unitary_le_one V
    have hU2 : ‖star (V : Matrix m m ℝ)‖ ≤ 1 := by
      simpa only [star_eq_conjTranspose, l2_opNorm_conjTranspose] using hU1
    calc ‖(V : Matrix m m ℝ) * M * star (V : Matrix m m ℝ)‖
        ≤ ‖(V : Matrix m m ℝ) * M‖ * ‖star (V : Matrix m m ℝ)‖ := l2_opNorm_mul _ _
      _ ≤ (‖(V : Matrix m m ℝ)‖ * ‖M‖) * 1 :=
          mul_le_mul (l2_opNorm_mul _ _) hU2 (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖M‖) * 1 := by gcongr
      _ = ‖M‖ := by ring
  refine le_antisymm (hle U D) ?_
  have hinv : Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) (star U)
      (Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U D) = D := by
    have hstar : star U * U = 1 := Subtype.ext U.property.1
    rw [← Unitary.conjStarAlgAut_mul_apply, hstar, map_one]
    rfl
  simpa only [hinv] using hle (star U) (Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) U D)

/-- For any real Hermitian matrix $B$, the $\ell_2$ operator norm equals the supremum norm of its
eigenvalue vector. -/
theorem IsHermitian.norm_eigenvalues_eq_l2_opNorm [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.IsHermitian) :
    ‖hB.eigenvalues‖ = ‖B‖ := by
  conv_rhs => rw [hB.spectral_theorem]
  rw [l2_opNorm_conjStarAlgAut_unitary]
  have hd : RCLike.ofReal (K := ℝ) ∘ hB.eigenvalues = hB.eigenvalues := rfl
  rw [hd, l2_opNorm_diagonal]

/-- For any real Hermitian matrix $B$, the sum of squared eigenvalues equals $\mathrm{tr}(B^2)$. -/
theorem IsHermitian.sum_sq_eigenvalues_eq_trace_sq [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.IsHermitian) :
    ∑ i, hB.eigenvalues i ^ 2 = (B ^ 2).trace := by
  have hsq : B ^ 2 = Unitary.conjStarAlgAut ℝ (Matrix m m ℝ) hB.eigenvectorUnitary
      (diagonal fun i ↦ hB.eigenvalues i ^ 2) := by
    have hd : RCLike.ofReal (K := ℝ) ∘ hB.eigenvalues = hB.eigenvalues := rfl
    conv_lhs => rw [sq, hB.spectral_theorem]
    rw [hd, ← map_mul, diagonal_mul_diagonal]
    simp only [sq]
  rw [hsq, Unitary.conjStarAlgAut_apply, _root_.Matrix.trace_mul_cycle,
    show star (hB.eigenvectorUnitary : Matrix m m ℝ) * (hB.eigenvectorUnitary : Matrix m m ℝ) = 1
      from hB.eigenvectorUnitary.property.1,
    one_mul, trace_diagonal]

/-- Sum of eigenvalues of $A A^{\mathsf{T}}$ equals $\mathrm{tr}(A^{\mathsf{T}} A)$. -/
theorem sum_eigenvalues_self_mul_transpose [DecidableEq m] (A : Matrix m n ℝ) :
    ∑ i, (posSemidef_self_mul_transpose_real A).isHermitian.eigenvalues i = (Aᵀ * A).trace := by
  have htr := (posSemidef_self_mul_transpose_real A).isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [← htr, trace_mul_comm]

/-- Sum of squared eigenvalues of $A A^{\mathsf{T}}$ equals $\mathrm{tr}((A^{\mathsf{T}} A)^2)$. -/
theorem sum_sq_eigenvalues_self_mul_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ∑ i, (posSemidef_self_mul_transpose_real A).isHermitian.eigenvalues i ^ 2 =
      ((Aᵀ * A) ^ 2).trace := by
  rw [IsHermitian.sum_sq_eigenvalues_eq_trace_sq (posSemidef_self_mul_transpose_real A).isHermitian,
    sq, sq, ← _root_.Matrix.mul_assoc, trace_mul_comm (A * Aᵀ * A) Aᵀ]
  simp only [_root_.Matrix.mul_assoc]

/-- Supremum norm of eigenvalues of $A A^{\mathsf{T}}$ equals $\|A^{\mathsf{T}} A\|$. -/
theorem norm_eigenvalues_self_mul_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(posSemidef_self_mul_transpose_real A).isHermitian.eigenvalues‖ = ‖Aᵀ * A‖ := by
  rw [IsHermitian.norm_eigenvalues_eq_l2_opNorm (posSemidef_self_mul_transpose_real A).isHermitian]
  have h1 : ‖A * Aᵀ‖ = ‖Aᵀ‖ * ‖Aᵀ‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial, _root_.Matrix.transpose_transpose] using
      l2_opNorm_conjTranspose_mul_self Aᵀ
  have h2 : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose_mul_self A
  have h3 : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A
  rw [h1, h2, h3]

/-- Sum of eigenvalues of $A^{\mathsf{T}} A$ equals $\mathrm{tr}(A^{\mathsf{T}} A)$. -/
theorem sum_eigenvalues_transpose_mul_self [DecidableEq n] (A : Matrix m n ℝ) :
    ∑ j, (posSemidef_transpose_mul_self_real A).isHermitian.eigenvalues j = (Aᵀ * A).trace := by
  have htr := (posSemidef_transpose_mul_self_real A).isHermitian.trace_eq_sum_eigenvalues
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using htr.symm

/-- Sum of squared eigenvalues of $A^{\mathsf{T}} A$ equals $\mathrm{tr}((A^{\mathsf{T}} A)^2)$. -/
theorem sum_sq_eigenvalues_transpose_mul_self [DecidableEq n] (A : Matrix m n ℝ) :
    ∑ j, (posSemidef_transpose_mul_self_real A).isHermitian.eigenvalues j ^ 2 =
      ((Aᵀ * A) ^ 2).trace :=
  IsHermitian.sum_sq_eigenvalues_eq_trace_sq (posSemidef_transpose_mul_self_real A).isHermitian

/-- Supremum norm of eigenvalues of $A^{\mathsf{T}} A$ equals $\|A^{\mathsf{T}} A\|$. -/
theorem norm_eigenvalues_transpose_mul_self [DecidableEq n] (A : Matrix m n ℝ) :
    ‖(posSemidef_transpose_mul_self_real A).isHermitian.eigenvalues‖ = ‖Aᵀ * A‖ :=
  IsHermitian.norm_eigenvalues_eq_l2_opNorm (posSemidef_transpose_mul_self_real A).isHermitian

/-- Squared spectral norm is bounded by $\mathrm{tr}((A^{\mathsf{T}} A)^2)$. -/
theorem sq_opNorm_transpose_mul_self_le_trace_sq [DecidableEq n] (A : Matrix m n ℝ) :
    ‖Aᵀ * A‖ ^ 2 ≤ ((Aᵀ * A) ^ 2).trace := by
  rw [← norm_eigenvalues_transpose_mul_self A, ← sum_sq_eigenvalues_transpose_mul_self A]
  let ρ := (posSemidef_transpose_mul_self_real A).isHermitian.eigenvalues
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (posSemidef_transpose_mul_self_real A).isHermitian.eigenvalues 0]; simp
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ ‖ρ j‖₊
    have hnorm : ‖ρ‖ = ‖ρ j₀‖ := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hj₀]; rfl
    rw [hnorm, norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (ρ j)) (Finset.mem_univ j₀)

/-- Strict positivity of $\|A^{\mathsf{T}} A\|$ whenever $A \ne 0$. -/
theorem opNorm_transpose_mul_self_pos_of_ne_zero [DecidableEq n] {A : Matrix m n ℝ}
    (hA : A ≠ 0) :
    0 < ‖Aᵀ * A‖ := by
  classical
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have h2 : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose_mul_self A
  rw [h2]
  exact mul_pos hpos hpos

/-- Strict positivity of $\mathrm{tr}((A^{\mathsf{T}} A)^2)$ whenever $A \ne 0$. -/
theorem trace_transpose_mul_self_sq_pos_of_ne_zero [DecidableEq n] {A : Matrix m n ℝ}
    (hA : A ≠ 0) :
    0 < ((Aᵀ * A) ^ 2).trace :=
  lt_of_lt_of_le (pow_pos (opNorm_transpose_mul_self_pos_of_ne_zero hA) 2)
    (sq_opNorm_transpose_mul_self_le_trace_sq A)

/-- Quadratic identity $\|A x\|_2^2 = x^{\mathsf{T}} (A^{\mathsf{T}} A) x$ on Euclidean space. -/
theorem norm_toLp_mulVec_sq (A : Matrix m n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [_root_.Real.norm_eq_abs, sq_abs]
  calc ∑ i, (A *ᵥ x) i ^ 2
      = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by simp [dotProduct, sq]
    _ = ((A *ᵥ x) ᵥ* A) ⬝ᵥ x := dotProduct_mulVec (A *ᵥ x) A x
    _ = x ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ x)) := by rw [dotProduct_comm, mulVec_transpose]
    _ = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by rw [mulVec_mulVec]

end FiniteDims

end GramSpectralMoments

end PaperLib.Matrix

/-! ### 2. Gaussian quadratic-linear cumulant bounds -/

namespace PaperLib.Real

/-- Sharp logarithmic inequality $-\frac{1}{2}\log(1 - u) \le \frac{u}{2} + \frac{u^2}{4(1 - u)}$
for all $0 \le u < 1$. -/
theorem neg_half_log_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(1 / 2 : ℝ) * _root_.Real.log (1 - u) ≤ u / 2 + u ^ 2 / (4 * (1 - u)) := by
  let g : ℝ → ℝ := fun s ↦ (2 * s - s ^ 2) / (4 * (1 - s)) + (1 / 2) * _root_.Real.log (1 - s)
  have hg_der : ∀ s ∈ Icc 0 u, HasDerivAt g (s ^ 2 / (4 * (1 - s) ^ 2)) s := fun s hs ↦ by
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hd_num : HasDerivAt (fun r : ℝ ↦ 2 * r - r ^ 2) (2 - 2 * s) s :=
      (((hasDerivAt_id s).const_mul 2).fun_sub (hasDerivAt_pow 2 s)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun r : ℝ ↦ 4 * (1 - r)) (-4) s :=
      (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).const_mul 4).congr_deriv (by ring)
    have hd_sub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * _root_.Real.log (1 - r))
        (-(1 / (2 * (1 - s)))) s :=
      ((hd_sub.log h1s.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [h1s.ne'])
    refine ((hd_num.div hd_den (by positivity)).add hd_log).congr_deriv ?_
    field_simp [h1s.ne']
    ring
  have hmono : MonotoneOn g (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun s hs ↦ (hg_der s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_der s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ ↦ div_nonneg (sq_nonneg s) (by positivity))
  have h0u : 0 ≤ g u := by
    have h0 : g 0 = 0 := by simp [g]
    simpa [h0] using hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  have h1u : 1 - u ≠ 0 := by linarith
  have hrew : u / 2 + u ^ 2 / (4 * (1 - u)) = (2 * u - u ^ 2) / (4 * (1 - u)) := by
    field_simp [h1u]; ring
  rw [hrew]
  dsimp only [g] at h0u
  linarith

end PaperLib.Real

namespace PaperLib.ProbabilityTheory

section GaussianQuadLinear

/-- Finite-sum exponential integrability for `AEMeasurable` mutually independent variables. -/
private lemma integrable_exp_sum_of_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ι → Ω → ℝ} (hindY : iIndepFun Y P)
    (hmeas : ∀ i, AEMeasurable (Y i) P) {s : Finset ι}
    (hint : ∀ i ∈ s, Integrable (fun ω ↦ _root_.Real.exp (Y i ω)) P) :
    Integrable (fun ω ↦ _root_.Real.exp (∑ i ∈ s, Y i ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs_int := ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    have hi_int := hint i (Finset.mem_insert_self i s)
    have hind_pair : IndepFun (Y i) (∑ j ∈ s, Y j) P :=
      (hindY.indepFun_finsetSum_of_notMem₀ hmeas hi).symm
    have hind_exp : IndepFun (fun ω ↦ _root_.Real.exp (Y i ω))
        (fun ω ↦ _root_.Real.exp (∑ j ∈ s, Y j ω)) P := by
      have hc := hind_pair.comp _root_.Real.measurable_exp _root_.Real.measurable_exp
      simpa only [Function.comp_def, Finset.sum_apply] using hc
    have hmul := hind_exp.integrable_mul hi_int hs_int
    refine hmul.congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, ← _root_.Real.exp_add, Finset.sum_insert hi]

/-- Integrability of $\exp(\lambda \alpha z^2 + \beta z)$ under the standard normal distribution
whenever $2 \alpha \lambda < 1$. -/
theorem integrable_exp_quad_add_linear_gaussianReal {α β lam : ℝ} (h : 2 * α * lam < 1) :
    Integrable (fun z : ℝ ↦ _root_.Real.exp (lam * α * z ^ 2 + β * z)) (gaussianReal 0 1) := by
  let δ : ℝ := (1 - 2 * α * lam) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let w : ℝ := lam * α + δ / 2
  have hw : 2 * (1 : ℝ) * w < 1 := by dsimp [w, δ]; linarith
  have hdom : Integrable (fun z : ℝ ↦ _root_.Real.exp (1 * (w * z ^ 2))) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff w 1).mpr hw
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ _root_.Real.exp (lam * α * z ^ 2 + β * z))
      (gaussianReal 0 1) :=
    (_root_.Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)))
      |>.aestronglyMeasurable
  refine ((hdom.const_mul (_root_.Real.exp (β ^ 2 / (2 * δ))))).mono' hmeas (.of_forall fun z ↦ ?_)
  rw [_root_.Real.norm_of_nonneg (_root_.Real.exp_pos _).le, one_mul, ← _root_.Real.exp_add]
  refine _root_.Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ (δ * z - β) ^ 2 / (2 * δ) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : β ^ 2 / (2 * δ) + w * z ^ 2 - (lam * α * z ^ 2 + β * z) =
      (δ * z - β) ^ 2 / (2 * δ) := by
    dsimp [w]; field_simp [hδ.ne']; ring
  linarith

/-- Exact moment-generating identity for a quadratic-plus-linear form in a standard Gaussian
random variable: for $2 \alpha \lambda < 1$,
$$\mathbb{E}[\exp(\lambda \alpha Z^2 + \beta Z)] =
  (1 - 2\alpha\lambda)^{-1/2} \exp\!\left(\frac{\beta^2}{2(1 - 2\alpha\lambda)}\right).$$ -/
theorem integral_exp_quad_add_linear_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {α β lam : ℝ} (h : 2 * α * lam < 1) :
    ∫ ω, _root_.Real.exp (lam * α * Z ω ^ 2 + β * Z ω) ∂P =
      (1 - 2 * α * lam) ^ (-1 / 2 : ℝ) * _root_.Real.exp (β ^ 2 / (2 * (1 - 2 * α * lam))) := by
  have hb : 0 < 1 - 2 * α * lam := by linarith
  have hcont : Continuous fun z : ℝ ↦ _root_.Real.exp (lam * α * z ^ 2 + β * z) :=
    _root_.Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
  have hmap : ∫ ω, _root_.Real.exp (lam * α * Z ω ^ 2 + β * Z ω) ∂P =
      ∫ z : ℝ, _root_.Real.exp (lam * α * z ^ 2 + β * z) ∂(gaussianReal 0 1) := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable hcont.aestronglyMeasurable]
  let d : ℝ := 1 - 2 * α * lam
  have hd : d ≠ 0 := hb.ne'
  let a : ℝ := d / 2
  let m : ℝ := β / d
  have hcomplete : ∀ x : ℝ, -x ^ 2 / 2 + (lam * α * x ^ 2 + β * x) =
      -a * (x - m) ^ 2 + β ^ 2 / (2 * (1 - 2 * α * lam)) := fun x ↦ by
    change -x ^ 2 / 2 + (lam * α * x ^ 2 + β * x) = -(d / 2) * (x - β / d) ^ 2 + β ^ 2 / (2 * d)
    field_simp [hd]
    dsimp only [d]
    ring
  rw [hmap, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, smul_eq_mul]
  have hfn : (fun x : ℝ ↦ (√(2 * π))⁻¹ * _root_.Real.exp (-x ^ 2 / 2) *
      _root_.Real.exp (lam * α * x ^ 2 + β * x)) =
      fun x : ℝ ↦ (√(2 * π))⁻¹ *
        (_root_.Real.exp (-a * (x - m) ^ 2) *
          _root_.Real.exp (β ^ 2 / (2 * (1 - 2 * α * lam)))) := by
    ext x
    rw [mul_assoc, ← _root_.Real.exp_add, hcomplete x, _root_.Real.exp_add]
  rw [hfn, integral_const_mul, integral_mul_const]
  have hshift : (∫ x : ℝ, _root_.Real.exp (-a * (x - m) ^ 2)) = √(π / a) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun x : ℝ ↦ _root_.Real.exp (-a * x ^ 2)) (-m)).trans
        (integral_gaussian a)
  rw [hshift]
  have hfactor : (√(2 * π))⁻¹ * √(π / a) = (1 - 2 * α * lam) ^ (-1 / 2 : ℝ) := by
    have hdiv : π / a = 2 * π / (1 - 2 * α * lam) := by change π / (d / 2) = 2 * π / d; field_simp
    rw [hdiv, _root_.Real.sqrt_div (by positivity), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      _root_.Real.rpow_neg hb.le, ← _root_.Real.sqrt_eq_rpow]
    have hp : √(2 * π) ≠ 0 := (_root_.Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [← mul_assoc, hfactor]

/-- Exact cumulant-generating identity for a quadratic-plus-linear form in independent standard
Gaussian random variables: for $2 \alpha_i \lambda < 1$ ($\forall i$),
$$\log \mathbb{E}\bigl[\exp\bigl(\lambda \sum_i \alpha_i z_i^2 + \sum_i \beta_i z_i\bigr)\bigr]
  = \frac{1}{2} \sum_i \frac{\beta_i^2}{1 - 2 \alpha_i \lambda}
    - \frac{1}{2} \sum_i \log(1 - 2 \alpha_i \lambda).$$ -/
theorem iIndepFun.cgf_sum_quad_add_linear_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {z : ι → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) (gaussianReal 0 1) P) {α β : ι → ℝ} {lam : ℝ}
    (hlam : ∀ i, 2 * α i * lam < 1) :
    cgf (fun ω ↦ lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω) P 1 =
      (1 / 2 : ℝ) * ∑ i, β i ^ 2 / (1 - 2 * α i * lam) -
        (1 / 2 : ℝ) * ∑ i, _root_.Real.log (1 - 2 * α i * lam) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ lam * α i * z i ω ^ 2 + β i * z i ω
  have hsum : (fun ω ↦ lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω) = ∑ i, Y i := by
    ext ω
    simp only [Finset.sum_apply, Y, Finset.mul_sum, ← Finset.sum_add_distrib, mul_assoc]
  have hindY : iIndepFun Y P :=
    hindep.comp (fun i x ↦ lam * α i * x ^ 2 + β i * x) (fun _ ↦ by fun_prop)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ by
    have hm := (hz i).aemeasurable
    exact ((hm.pow_const 2).const_mul (lam * α i)).add (hm.const_mul (β i))
  have hY_int : ∀ i ∈ (Finset.univ : Finset ι),
    Integrable (fun ω ↦ _root_.Real.exp (1 * Y i ω)) P :=
    fun i _ ↦ by
      simp only [one_mul, Y]
      have hi := integrable_exp_quad_add_linear_gaussianReal (β := β i) (hlam i)
      have hcont : Continuous fun x : ℝ ↦ _root_.Real.exp (lam * α i * x ^ 2 + β i * x) :=
        _root_.Real.continuous_exp.comp
          ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
      exact (integrable_map_measure hcont.aestronglyMeasurable (hz i).aemeasurable).mp
        (by rwa [(hz i).map_eq])
  rw [hsum, hindY.cgf_sum₀ hY_meas hY_int]
  have hterm : ∀ i, cgf (Y i) P 1 =
      (1 / 2 : ℝ) * (β i ^ 2 / (1 - 2 * α i * lam)) -
        (1 / 2 : ℝ) * _root_.Real.log (1 - 2 * α i * lam) := fun i ↦ by
    have hb : 0 < 1 - 2 * α i * lam := by linarith [hlam i]
    rw [cgf, mgf]
    simp only [one_mul, Y]
    rw [integral_exp_quad_add_linear_gaussianReal (hz i) (hlam i),
      _root_.Real.log_mul (_root_.Real.rpow_pos_of_pos hb _).ne' (_root_.Real.exp_pos _).ne',
      _root_.Real.log_rpow hb, _root_.Real.log_exp]
    field_simp [hb.ne']
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Quadratic-Plus-Linear Gaussian Cumulant Generating Function Bound**: for mutually independent
standard Gaussian random variables $z_i \sim \mathcal{N}(0, 1)$, non-negative weights
$\alpha_i \ge 0$, arbitrary linear coefficients $\beta_i \in \mathbb{R}$, and any $\lambda \ge 0$
with $2 \|\alpha\|_\infty \lambda < 1$,
$$\mathrm{cgf}\!\left(\lambda \sum_i \alpha_i z_i^2 + \sum_i \beta_i z_i,\, 1\right)
  \le \left(\sum_i \alpha_i\right) \lambda
    + \frac{\left(\sum_i \alpha_i^2\right) \lambda^2 + \frac{1}{2}\sum_i \beta_i^2}
        {1 - 2 \|\alpha\|_\infty \lambda}.$$ -/
theorem iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {z : ι → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) (gaussianReal 0 1) P) {α β : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 2 * ‖α‖ * lam < 1) :
    cgf (fun ω ↦ lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω) P 1 ≤
      (∑ i, α i) * lam +
        ((∑ i, α i ^ 2) * lam ^ 2 + (∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam) := by
  have hα_le : ∀ i, α i ≤ ‖α‖ := fun i ↦
    (_root_.Real.norm_of_nonneg (hα i)).symm.trans_le (norm_le_pi_norm α i)
  have hlam_i : ∀ i, 2 * α i * lam < 1 := fun i ↦
    lt_of_le_of_lt (by nlinarith [hα_le i, hlam0]) hlam
  have hden : 0 < 1 - 2 * ‖α‖ * lam := by linarith
  rw [iIndepFun.cgf_sum_quad_add_linear_gaussianReal hindep hz hlam_i]
  have h1 : (1 / 2 : ℝ) * ∑ i, β i ^ 2 / (1 - 2 * α i * lam) ≤
      ((∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam) := by
    have hrw : ((∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam) =
        (1 / 2 : ℝ) * ∑ i, β i ^ 2 / (1 - 2 * ‖α‖ * lam) := by
      rw [← Finset.sum_div]; field_simp [hden.ne']
    rw [hrw]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg (β i)) hden (by nlinarith [hα_le i, hlam0])
  have h2 : -(1 / 2 : ℝ) * ∑ i, _root_.Real.log (1 - 2 * α i * lam) ≤
      (∑ i, α i) * lam + ((∑ i, α i ^ 2) * lam ^ 2) / (1 - 2 * ‖α‖ * lam) := by
    have hlhs : -(1 / 2 : ℝ) * ∑ i, _root_.Real.log (1 - 2 * α i * lam) =
        ∑ i, -(1 / 2 : ℝ) * _root_.Real.log (1 - 2 * α i * lam) := Finset.mul_sum _ _ _
    have hrhs : (∑ i, α i) * lam + ((∑ i, α i ^ 2) * lam ^ 2) / (1 - 2 * ‖α‖ * lam) =
        ∑ i, (α i * lam + α i ^ 2 * lam ^ 2 / (1 - 2 * ‖α‖ * lam)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hu0 : 0 ≤ 2 * α i * lam := mul_nonneg (mul_nonneg zero_le_two (hα i)) hlam0
    have hlog := Real.neg_half_log_one_sub_le hu0 (hlam_i i)
    have hden_i : 0 < 1 - 2 * α i * lam := by linarith [hlam_i i]
    have hstep : (2 * α i * lam) / 2 + (2 * α i * lam) ^ 2 / (4 * (1 - 2 * α i * lam)) =
        α i * lam + α i ^ 2 * lam ^ 2 / (1 - 2 * α i * lam) := by
      field_simp [hden_i.ne']; ring
    rw [hstep] at hlog
    have hdiv_le : α i ^ 2 * lam ^ 2 / (1 - 2 * α i * lam) ≤
        α i ^ 2 * lam ^ 2 / (1 - 2 * ‖α‖ * lam) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden
        (by nlinarith [hα_le i, hlam0])
    linarith
  linarith [show ((∑ i, α i ^ 2) * lam ^ 2 + (∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam) =
      ((∑ i, α i ^ 2) * lam ^ 2) / (1 - 2 * ‖α‖ * lam) +
        ((∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam) from add_div _ _ _]

/-- Reciprocal-form corollary of `iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le` when
$\|\alpha\|_\infty > 0$ and $0 \le \lambda < 1 / (2 \|\alpha\|_\infty)$. -/
theorem iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le_of_lt_inv {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {z : ι → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) (gaussianReal 0 1) P) {α β : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hα_pos : 0 < ‖α‖) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam < 1 / (2 * ‖α‖)) :
    cgf (fun ω ↦ lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω) P 1 ≤
      (∑ i, α i) * lam +
        ((∑ i, α i ^ 2) * lam ^ 2 + (∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam) :=
  iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le hindep hz hα hlam0
    (by have := (lt_div_iff₀ (by positivity : 0 < 2 * ‖α‖)).mp hlam; linarith)

/-- Exponentiated MGF form of `iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le`, together with
integrability. -/
theorem iIndepFun.integral_exp_sum_quad_add_linear_gaussianReal_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {z : ι → Ω → ℝ} (hindep : iIndepFun z P)
    (hz : ∀ i, HasLaw (z i) (gaussianReal 0 1) P) {α β : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : 2 * ‖α‖ * lam < 1) :
    Integrable (fun ω ↦ _root_.Real.exp (lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω)) P ∧
      ∫ ω, _root_.Real.exp (lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω) ∂P ≤
        _root_.Real.exp ((∑ i, α i) * lam +
          ((∑ i, α i ^ 2) * lam ^ 2 + (∑ i, β i ^ 2) / 2) / (1 - 2 * ‖α‖ * lam)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hα_le : ∀ i, α i ≤ ‖α‖ := fun i ↦
    (_root_.Real.norm_of_nonneg (hα i)).symm.trans_le (norm_le_pi_norm α i)
  let Y : ι → Ω → ℝ := fun i ω ↦ lam * α i * z i ω ^ 2 + β i * z i ω
  have hindY : iIndepFun Y P :=
    hindep.comp (fun i x ↦ lam * α i * x ^ 2 + β i * x) (fun _ ↦ by fun_prop)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ by
    have hm := (hz i).aemeasurable
    exact ((hm.pow_const 2).const_mul (lam * α i)).add (hm.const_mul (β i))
  have hY_int : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun ω ↦ _root_.Real.exp (Y i ω)) P :=
    fun i _ ↦ by
      have hi := integrable_exp_quad_add_linear_gaussianReal (α := α i) (β := β i) (lam := lam)
        (lt_of_le_of_lt (by nlinarith [hα_le i, hlam0]) hlam)
      have hcont : Continuous fun x : ℝ ↦ _root_.Real.exp (lam * α i * x ^ 2 + β i * x) :=
        _root_.Real.continuous_exp.comp
          ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id))
      exact (integrable_map_measure hcont.aestronglyMeasurable (hz i).aemeasurable).mp
        (by rwa [(hz i).map_eq])
  have hint_tot := integrable_exp_sum_of_aemeasurable hindY hY_meas hY_int
  have hint :
      Integrable (fun ω ↦ _root_.Real.exp (lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω)) P := by
    refine hint_tot.congr (.of_forall fun ω ↦ ?_)
    simp only [Y, Finset.mul_sum, ← Finset.sum_add_distrib, mul_assoc]
  refine ⟨hint, ?_⟩
  have hcgf :=
    iIndepFun.cgf_sum_quad_add_linear_gaussianReal_le hindep (β := β) hz hα hlam0 hlam
  have hmgf_pos : 0 < mgf (fun ω ↦ lam * ∑ i, α i * z i ω ^ 2 + ∑ i, β i * z i ω) P 1 :=
    mgf_pos (by simpa only [one_mul] using hint)
  have hexp := _root_.Real.exp_le_exp.mpr hcgf
  rw [cgf, _root_.Real.exp_log hmgf_pos, mgf] at hexp
  simpa only [one_mul] using hexp

/-- Isotropic multivariate Gaussian quadratic-plus-linear MGF bound on `EuclideanSpace ℝ m`:
for $z \sim \mathcal{N}(0, I_m)$, $A \in \mathbb{R}^{m \times n}$, $w \in \mathbb{R}^m$, and
$0 \le \gamma$ with $2 \|A^{\mathsf{T}} A\| \gamma < 1$,
$$\mathbb{E}\!\left[\exp\bigl(\gamma \|A^{\mathsf{T}} z\|_2^2 + \langle w, z\rangle\bigr)\right]
  \le \exp\!\left(\mathrm{tr}(A^{\mathsf{T}} A)\,\gamma
    + \frac{\mathrm{tr}((A^{\mathsf{T}} A)^2)\,\gamma^2 + \|w\|_2^2 / 2}
        {1 - 2 \|A^{\mathsf{T}} A\|\,\gamma}\right).$$ -/
theorem integral_exp_quad_add_linear_stdGaussian_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (w : EuclideanSpace ℝ m) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : 2 * ‖Aᵀ * A‖ * γ < 1) :
    Integrable (fun z : EuclideanSpace ℝ m ↦
        _root_.Real.exp (γ * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 + inner ℝ w z))
      (stdGaussian (EuclideanSpace ℝ m)) ∧
      ∫ z : EuclideanSpace ℝ m,
          _root_.Real.exp (γ * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 + inner ℝ w z)
          ∂(stdGaussian (EuclideanSpace ℝ m)) ≤
        _root_.Real.exp ((Aᵀ * A).trace * γ +
          (((Aᵀ * A) ^ 2).trace * γ ^ 2 + ‖w‖ ^ 2 / 2) / (1 - 2 * ‖Aᵀ * A‖ * γ)) := by
  classical
  let hB := (Matrix.posSemidef_self_mul_transpose_real A).isHermitian
  let b : OrthonormalBasis m ℝ (EuclideanSpace ℝ m) := hB.eigenvectorBasis
  let ρ : m → ℝ := hB.eigenvalues
  let ν : m → ℝ := fun i ↦ inner ℝ w (b i)
  have hρ_nn : ∀ i, 0 ≤ ρ i := (Matrix.posSemidef_self_mul_transpose_real A).eigenvalues_nonneg
  have hρ_norm : ‖ρ‖ = ‖Aᵀ * A‖ := Matrix.norm_eigenvalues_self_mul_transpose A
  have hρ_sum : ∑ i, ρ i = (Aᵀ * A).trace := Matrix.sum_eigenvalues_self_mul_transpose A
  have hρ_sq : ∑ i, ρ i ^ 2 = ((Aᵀ * A) ^ 2).trace :=
    Matrix.sum_sq_eigenvalues_self_mul_transpose A
  have hν_sq : ∑ i, ν i ^ 2 = ‖w‖ ^ 2 := by
    have hparse := b.sum_sq_inner_right w
    simpa only [ν, real_inner_comm w, _root_.Real.norm_eq_abs, sq_abs] using hparse
  let μpi : Measure (m → ℝ) := Measure.pi fun _ : m ↦ gaussianReal 0 1
  let T : (m → ℝ) → EuclideanSpace ℝ m := fun y ↦ ∑ i, y i • b i
  have hstd : stdGaussian (EuclideanSpace ℝ m) = μpi.map T :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hquad : ∀ y : m → ℝ,
      ‖WithLp.toLp 2 (Aᵀ *ᵥ (T y).ofLp)‖ ^ 2 = ∑ i, ρ i * y i ^ 2 := fun y ↦ by
    rw [Matrix.norm_toLp_mulVec_sq, _root_.Matrix.transpose_transpose]
    have hmul : (A * Aᵀ) *ᵥ (T y).ofLp = (∑ i, (y i * ρ i) • b i).ofLp := by
      have hT_ofLp : (T y).ofLp = ∑ i, y i • (b i).ofLp := by
        ext k; simp [T]
      have hR_ofLp : (∑ i, (y i * ρ i) • b i).ofLp = ∑ i, (y i * ρ i) • (b i).ofLp := by
        ext k; simp
      have hlin : (A * Aᵀ) *ᵥ ∑ i, y i • (b i).ofLp = ∑ i, y i • ((A * Aᵀ) *ᵥ (b i).ofLp) := by
        change (A * Aᵀ).mulVecLin (∑ i, y i • (b i).ofLp) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
      have heig : ∀ i, (A * Aᵀ) *ᵥ (b i).ofLp = ρ i • (b i).ofLp := fun i ↦ by
        simpa [ρ, b] using hB.mulVec_eigenvectorBasis i
      rw [hT_ofLp, hR_ofLp, hlin]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [heig, smul_smul]
    have hdot : (T y).ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ (T y).ofLp) =
        inner ℝ (T y) (∑ i, (y i * ρ i) • b i) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      congr 1
    rw [hdot]
    simp only [T, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin_w : ∀ y : m → ℝ, inner ℝ w (T y) = ∑ i, ν i * y i := fun y ↦ by
    simp only [T, inner_sum, real_inner_smul_right, ν, mul_comm (y _)]
  have hindep : iIndepFun (fun (i : m) (y : m → ℝ) ↦ y i) μpi :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hz_law : ∀ i : m, HasLaw (fun y : m → ℝ ↦ y i) (gaussianReal 0 1) μpi := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  obtain ⟨hint_pi, hle_pi⟩ := iIndepFun.integral_exp_sum_quad_add_linear_gaussianReal_le hindep
    (α := ρ) (β := ν) hz_law hρ_nn hγ0 (by rwa [hρ_norm])
  have hT_meas : Measurable T := by fun_prop
  let g : EuclideanSpace ℝ m → ℝ := fun z ↦
    _root_.Real.exp (γ * ‖WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp)‖ ^ 2 + inner ℝ w z)
  have hg_meas : Measurable g := by
    have hm1 : Continuous fun z : EuclideanSpace ℝ m ↦ WithLp.toLp 2 (Aᵀ *ᵥ z.ofLp) := by
      continuity
    have hm2 : Continuous fun z : EuclideanSpace ℝ m ↦ inner ℝ w z :=
      continuous_const.inner continuous_id
    exact (_root_.Real.continuous_exp.comp
      ((continuous_const.mul (hm1.norm.pow 2)).add hm2)).measurable
  have hcomp : g ∘ T = fun y : m → ℝ ↦
      _root_.Real.exp (γ * ∑ i, ρ i * y i ^ 2 + ∑ i, ν i * y i) := by
    ext y; simp only [Function.comp_apply, g, hquad y, hlin_w y]
  rw [hstd]
  refine ⟨(integrable_map_measure hg_meas.aestronglyMeasurable hT_meas.aemeasurable).mpr
      (by rwa [hcomp]), ?_⟩
  rw [integral_map hT_meas.aemeasurable hg_meas.aestronglyMeasurable]
  have hconv : ∫ x, g (T x) ∂μpi =
      ∫ y, _root_.Real.exp (γ * ∑ i, ρ i * y i ^ 2 + ∑ i, ν i * y i) ∂μpi := by
    exact integral_congr_ae (.of_forall fun y ↦ congrFun hcomp y)
  rw [hconv, ← hρ_sum, ← hρ_sq, ← hν_sq, ← hρ_norm]
  exact hle_pi

end GaussianQuadLinear

/-! ### 3. Laurent–Massart $\chi^2_1$ tail inequality and Gaussian quadratic forms -/

section ChiSquaredAndGaussianQuadForms

/-- **Laurent–Massart $\chi^2_1$ Tail Inequality**: for mutually independent random variables
$q_i \sim \chi^2_1$, non-negative weights $\gamma_i \ge 0$, and any $t \ge 0$,
$$\mathbb{P}\!\left[\sum_i \gamma_i q_i >
  \sum_i \gamma_i + 2\sqrt{\left(\sum_i \gamma_i^2\right) t} + 2 \|\gamma\|_\infty t\right]
  \le e^{-t}.$$ -/
theorem iIndepFun.measureReal_sum_mul_chiSquared_one_gt_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {q : ι → Ω → ℝ} (hindep : iIndepFun q P)
    (hq : ∀ i, HasLaw (q i) (TauCeti.Probability.chiSquaredMeasure 1) P)
    {γ : ι → ℝ} (hγ : ∀ i, 0 ≤ γ i) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i, γ i * q i ω >
        ∑ i, γ i + 2 * √((∑ i, γ i ^ 2) * t) + 2 * ‖γ‖ * t} ≤
      _root_.Real.exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let γnn : ι → ℝ≥0 := fun i ↦ ⟨γ i, hγ i⟩
  let Y : ι → Ω → ℝ := fun i ω ↦ γ i * (q i ω - 1)
  have hindY : iIndepFun Y P :=
    hindep.comp (fun i x ↦ γ i * (x - 1)) (fun _ ↦ by fun_prop)
  have hY_sg : ∀ i ∈ (Finset.univ : Finset ι),
      HasSubGammaMGF (Y i) (γnn i ^ 2 * 2) (γnn i * 2) P := fun i _ ↦ by
    have hbase : HasSubGammaMGF (fun x : ℝ ↦ x - (1 : ℝ≥0)) (2 * 1) 2
        (TauCeti.Probability.chiSquaredMeasure (1 : ℝ≥0)) :=
      (hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1).right
    have hmap_sg : HasSubGammaMGF (fun x : ℝ ↦ x - 1) 2 2 (P.map (q i)) := by
      rw [(hq i).map_eq]
      simpa only [NNReal.coe_one, mul_one] using hbase
    have h1 : HasSubGammaMGF (fun ω ↦ q i ω - 1) 2 2 P := by
      simpa only [Function.comp_def] using HasSubGammaMGF.of_map (hq i).aemeasurable hmap_sg
    exact (h1.const_mul_nonneg (γnn i)).congr (.of_forall fun _ ↦ rfl)
  have hsum_sg := HasSubGammaMGF.sum_of_iIndepFun hindY hY_sg
  have htail := hsum_sg.measureReal_gt_quantile_le ht
  have hγnn_coe : ∀ i : ι, ((γnn i : ℝ≥0) : ℝ) = γ i := fun _ ↦ rfl
  have hv_eq : ((∑ i : ι, γnn i ^ 2 * 2 : ℝ≥0) : ℝ) = 2 * ∑ i, γ i ^ 2 := by
    rw [NNReal.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [NNReal.coe_mul, NNReal.coe_pow, hγnn_coe i, NNReal.coe_two, mul_comm]
  have hc_le : ((Finset.univ.sup fun i : ι ↦ γnn i * 2 : ℝ≥0) : ℝ) = 2 * ‖γ‖ := by
    have hγnn_eq : ∀ i : ι, γnn i = ‖γ i‖₊ := fun i ↦ by
      ext; rw [hγnn_coe i, coe_nnNorm, _root_.Real.norm_of_nonneg (hγ i)]
    have hsup : (Finset.univ.sup fun i : ι ↦ γnn i * 2) =
        2 * Finset.univ.sup fun i : ι ↦ ‖γ i‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        rw [mul_comm, hγnn_eq i]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup (f := fun j : ι ↦ ‖γ j‖₊) (Finset.mem_univ i)) zero_le_two
      · rcases isEmpty_or_nonempty ι with hι | hι
        · simp [Finset.univ_eq_empty]
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ‖γ i‖₊
          rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀, ← hγnn_eq i₀, mul_comm]
          exact Finset.le_sup (f := fun j : ι ↦ γnn j * 2) (Finset.mem_univ i₀)
    rw [hsup, NNReal.coe_mul, NNReal.coe_two, Pi.norm_def]
  have hsqrt : √(2 * (2 * ∑ i, γ i ^ 2) * t) = 2 * √((∑ i, γ i ^ 2) * t) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq zero_le_two]
    rw [show 2 * (2 * ∑ i, γ i ^ 2) * t = 4 * ((∑ i, γ i ^ 2) * t) by ring,
      _root_.Real.sqrt_mul (by norm_num), h4]
  refine (measureReal_mono fun ω hω ↦ ?_).trans htail
  simp only [Set.mem_ofPred_eq, hv_eq, hc_le, hsqrt, Y] at hω ⊢
  have hlin : ∑ i, γ i * (q i ω - 1) = ∑ i, γ i * q i ω - ∑ i, γ i := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith

/-- **Isotropic Multivariate Gaussian Quadratic Form Tail Bound**: for any matrix
$A \in \mathbb{R}^{m \times n}$, $\Sigma := A^{\mathsf{T}} A$, any isotropic centered Gaussian
random vector $X$ on `EuclideanSpace ℝ n`, and any $t \ge 0$,
$$\mathbb{P}\!\left[\|A X\|_2^2 > \mathrm{tr}(\Sigma) + 2\sqrt{\mathrm{tr}(\Sigma^2) t}
  + 2 \|\Sigma\| t\right] \le e^{-t}.$$ -/
theorem measureReal_quadForm_gt_le_of_hasLaw_stdGaussian {Ω m n : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ n)) P) (A : Matrix m n ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
        (Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t} ≤
      _root_.Real.exp (-t) := by
  let hGram := (Matrix.posSemidef_transpose_mul_self_real A).isHermitian
  let b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) := hGram.eigenvectorBasis
  let ρ : n → ℝ := hGram.eigenvalues
  have hρ_nn : ∀ j, 0 ≤ ρ j := (Matrix.posSemidef_transpose_mul_self_real A).eigenvalues_nonneg
  let μpi : Measure (n → ℝ) := Measure.pi fun _ : n ↦ gaussianReal 0 1
  let T : (n → ℝ) → EuclideanSpace ℝ n := fun y ↦ ∑ j, y j • b j
  have hstd : stdGaussian (EuclideanSpace ℝ n) = μpi.map T :=
    stdGaussian_eq_map_pi_orthonormalBasis b
  have hquad : ∀ y : n → ℝ,
      ‖WithLp.toLp 2 (A *ᵥ (T y).ofLp)‖ ^ 2 = ∑ j, ρ j * y j ^ 2 := fun y ↦ by
    rw [Matrix.norm_toLp_mulVec_sq]
    have hmul : (Aᵀ * A) *ᵥ (T y).ofLp = (∑ j, (y j * ρ j) • b j).ofLp := by
      have hT_ofLp : (T y).ofLp = ∑ j, y j • (b j).ofLp := by
        ext k; simp [T]
      have hR_ofLp : (∑ j, (y j * ρ j) • b j).ofLp = ∑ j, (y j * ρ j) • (b j).ofLp := by
        ext k; simp
      have hlin : (Aᵀ * A) *ᵥ ∑ j, y j • (b j).ofLp = ∑ j, y j • ((Aᵀ * A) *ᵥ (b j).ofLp) := by
        change (Aᵀ * A).mulVecLin (∑ j, y j • (b j).ofLp) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
      have heig : ∀ j, (Aᵀ * A) *ᵥ (b j).ofLp = ρ j • (b j).ofLp := fun j ↦ by
        simpa [ρ, b] using hGram.mulVec_eigenvectorBasis j
      rw [hT_ofLp, hR_ofLp, hlin]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [heig, smul_smul]
    have hdot : (T y).ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ (T y).ofLp) =
        inner ℝ (T y) (∑ j, (y j * ρ j) • b j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      congr 1
    rw [hdot]
    simp only [T, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      b.inner_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let c : ℝ := (Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t
  let f : EuclideanSpace ℝ n → ℝ := fun x ↦ ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2
  have hf_meas : Measurable f := by
    have hm : Continuous fun x : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (A *ᵥ x.ofLp) := by continuity
    exact (hm.norm.pow 2).measurable
  have hT_meas : Measurable T := by fun_prop
  have heq_prob : P.real {ω | f (X ω) > c} = μpi.real {y | ∑ j, ρ j * y j ^ 2 > c} := by
    have hS : MeasurableSet {x : EuclideanSpace ℝ n | f x > c} :=
      measurableSet_lt measurable_const hf_meas
    have h1 : P.real {ω | f (X ω) > c} = (P.map X).real {x | f x > c} := by
      simp only [measureReal_def]
      rw [Measure.map_apply_of_aemeasurable hX.aemeasurable hS]
      rfl
    rw [h1, hX.map_eq, hstd, map_measureReal_apply hT_meas hS]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, hquad y]
  rw [show P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 > c} = P.real {ω | f (X ω) > c}
    from rfl, heq_prob]
  have hindep : iIndepFun (fun (j : n) (y : n → ℝ) ↦ y j ^ 2) μpi := by
    have hi : iIndepFun (fun (j : n) (y : n → ℝ) ↦ y j) μpi :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    simpa [Function.comp_def] using hi.comp (fun _ (u : ℝ) ↦ u ^ 2) (fun _ ↦ by fun_prop)
  have hchi : ∀ j : n,
      HasLaw (fun y : n → ℝ ↦ y j ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) μpi := fun j ↦ by
    have hsq : HasLaw (fun u : ℝ ↦ u ^ 2) (TauCeti.Probability.chiSquaredMeasure 1)
        (gaussianReal 0 1) := ⟨by fun_prop, TauCeti.Probability.gaussianReal_map_sq⟩
    have hj : HasLaw (fun y : n → ℝ ↦ y j) (gaussianReal 0 1) μpi :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    simpa [Function.comp_def] using hsq.comp hj
  simpa only [c, Matrix.sum_eigenvalues_transpose_mul_self A,
    Matrix.sum_sq_eigenvalues_transpose_mul_self A,
    Matrix.norm_eigenvalues_transpose_mul_self A, ρ] using
    iIndepFun.measureReal_sum_mul_chiSquared_one_gt_le hindep hchi hρ_nn ht

/-- Specialization of `measureReal_quadForm_gt_le_of_hasLaw_stdGaussian` to
`multivariateGaussian 0 1`. -/
theorem measureReal_quadForm_gt_le_of_hasLaw_multivariateGaussian_zero_one {Ω m n : Type*}
    [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq n] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n}
    (hX : HasLaw X (multivariateGaussian 0 1) P) (A : Matrix m n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ‖WithLp.toLp 2 (A *ᵥ (X ω).ofLp)‖ ^ 2 >
        (Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t} ≤
      _root_.Real.exp (-t) := by
  rw [multivariateGaussian_zero_one] at hX
  exact measureReal_quadForm_gt_le_of_hasLaw_stdGaussian hX A ht

/-- **`[Nontrivial]` Positive and Negative Witnesses for Gaussian Quadratic Form Tails**: on the
nontrivial Euclidean space `EuclideanSpace ℝ (Fin 2)` under `stdGaussian`, the identity matrix
$A = I_2$ satisfies the Gaussian quadratic tail bound for all $t \ge 0$, whereas dropping the
deviation term ($t = 1$ replaced by threshold $0$ on LHS while comparing to $e^{-2}$) fails. -/
theorem exists_gaussian_quadForm_tail_witness_and_sharpness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ t : ℝ, 0 ≤ t →
        (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          {x | ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 >
            (Aᵀ * A).trace + 2 * √(((Aᵀ * A) ^ 2).trace * t) + 2 * ‖Aᵀ * A‖ * t} ≤
          _root_.Real.exp (-t)) ∧
      ¬ ((stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          {x | ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 > 0} ≤ _root_.Real.exp (-2)) := by
  refine ⟨1, fun t ht ↦ measureReal_quadForm_gt_le_of_hasLaw_stdGaussian
    ⟨aemeasurable_id, Measure.map_id⟩ 1 ht, ?_⟩
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let μpi : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real
      {x | ‖WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp)‖ ^ 2 > 0} = 1 := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) |
        ‖WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp)‖ ^ 2 > 0} = {0}ᶜ := by
      ext x
      simp only [gt_iff_lt, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      rw [_root_.Matrix.one_mulVec, WithLp.toLp_ofLp, sq_pos_iff, norm_ne_zero_iff]
    have hcompl : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real ({0}ᶜ) =
        1 - (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {0} := by
      rw [measureReal_def, measureReal_def, prob_compl_eq_one_sub (MeasurableSet.singleton 0),
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rw [hset, hcompl]
    have hsing : (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {0} = 0 := by
      rw [stdGaussian_eq_map_pi_orthonormalBasis b,
        map_measureReal_apply (by fun_prop) (MeasurableSet.singleton 0)]
      have hsub : (fun y : Fin 2 → ℝ ↦ ∑ i, y i • b i) ⁻¹' {0} ⊆
          {y : Fin 2 → ℝ | y 0 = 0} := fun y hy ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hy
        simpa [b] using h0
      refine le_antisymm ((measureReal_mono hsub).trans ?_) measureReal_nonneg
      have heval : μpi.real {y : Fin 2 → ℝ | y 0 = 0} = (gaussianReal 0 1).real {0} := by
        rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).map_eq,
          map_measureReal_apply (measurable_pi_apply 0) (MeasurableSet.singleton 0)]
        rfl
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [heval, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    rw [hsing, sub_zero]
  rw [h1]
  intro hle
  have hexp : _root_.Real.exp (-2) < 1 := _root_.Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ChiSquaredAndGaussianQuadForms

end PaperLib.ProbabilityTheory
