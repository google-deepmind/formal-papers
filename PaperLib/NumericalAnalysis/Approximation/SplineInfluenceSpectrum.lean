module

public import PaperLib.NumericalAnalysis.Approximation.SmoothingSplineRates
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Smoothing-Spline Influence-Matrix Spectrum and Utreras Variance Bounds

Variational symmetry, positive semidefiniteness, `[0, 1]` spectral localization, exact quadratic
form and trace identities, Courant--Fischer eigenvalue decay, effective degrees-of-freedom bounds,
and Utreras (1988) stochastic derivative variance and mean integrated squared error bounds for
order-$m$ smoothing splines on bounded intervals $[a, b] \subset \mathbb{R}$, together with a
polynomial-nullspace counterexample showing sharpness of the large-smoothing regime growth exponent
for derivative orders $j \ge 1$.

## Main declarations

* `SmoothingSpline.influenceMatrix`: smoothing-spline influence (hat) matrix
  $A(\lambda) \in \mathbb{R}^{n \times n}$ mapping observations $y$ to fitted knot values.
* `SmoothingSpline.influenceMatrix_quadForm_eq`, `SmoothingSpline.influenceMatrix_trace_eq`: exact
  variational quadratic-form and trace identities decomposing $\mathrm{tr}\,A(\lambda)$ into the
  squared Frobenius norm plus $n \lambda$ times the cardinal-basis $m$-th derivative energy sum.
* `SmoothingSpline.influenceMatrix_eigenvalues0_le`, `SmoothingSpline.influenceMatrix_trace_le`:
  Courant--Fischer eigenvalue decay $\mu_k = O((\lambda (k / m)^{2m})^{-1})$ and effective
  degrees-of-freedom bound $\mathrm{tr}\,A(\lambda) \le m + C_{\mathrm{tr}}\,\lambda^{-1/(2m)}$.
* `SmoothingSpline.utreras_variance_bound_unconditional`,
  `SmoothingSpline.utreras_variance_bound_small_lam`, `SmoothingSpline.utreras_variance_bound`,
  `SmoothingSpline.ragozin_utreras_mise_bound`: Utreras (1988) derivative variance and
  Ragozin--Utreras mean integrated squared error bounds across all $0 \le j \le m$.
* `SmoothingSpline.not_utreras_subcritical_lam0_growth`: polynomial-nullspace sharpness witness for
  cubic smoothing splines ($m = 2$, $j = 1$) refuting $\lambda_0^{1/(2m)}$ growth as
  $\lambda_0 \to \infty$.

## References

* Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali, *Coded Computing for Resilient
  Distributed Computing: A Learning-Theoretic Framework*, arXiv:2406.00300 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProductSpace ENNReal NNReal Matrix

namespace SmoothingSpline

/-! ### 1. Smoothing-Spline Influence Matrix, Variational Symmetry, and Exact Trace Identity -/

section InfluenceMatrix
variable {a b : ℝ} {m n : ℕ} (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
  (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx)) {lam : ℝ} (hlam : 0 < lam)

private lemma natCast_n_pos {m n : ℕ} {t : Fin n → ℝ} (hm : 1 ≤ m)
    (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx)) : 0 < (n : ℝ) := by
  obtain ⟨idx, _⟩ := hdistinct
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact (idx ⟨0, hm⟩).elim0)

/-- Order-$m$ smoothing-spline influence (hat) matrix $A(\lambda) \in \mathbb{R}^{n \times n}$. -/
def influenceMatrix : Matrix (Fin n) (Fin n) ℝ :=
  fun i r ↦ (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single r (1 : ℝ))).eval (t i)

@[simp, grind =] theorem influenceMatrix_apply (i r : Fin n) :
    influenceMatrix hab hm t ht hdistinct hlam i r =
      (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single r (1 : ℝ))).eval (t i) := by
  rfl

/-- Matrix-vector multiplication by `influenceMatrix` recovers fitted spline values at $t_i$. -/
theorem influenceMatrix_mulVec_eval (y : Fin n → ℝ) (i : Fin n) :
    (influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) i =
      (smoothingSplineHmLinear hab hm t ht hdistinct hlam y).eval (t i) := by
  let ev_i : (Fin n → ℝ) →L[ℝ] ℝ := (IntervalHm.evalCLM hab hm (t i) (ht i)).comp
    (smoothingSplineHmLinear (E := ℝ) hab hm t ht hdistinct hlam)
  have hy : y = ∑ r : Fin n, y r • Pi.single r (1 : ℝ) := funext fun r ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single r (fun j _ hne ↦ by
      simp [Pi.single_eq_of_ne (Ne.symm hne)]) (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]; simp
  change (influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) i = ev_i y
  conv_rhs => rw [hy]
  rw [map_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- Exact polynomial reproduction of `influenceMatrix` on degree-$< m$ polynomials. -/
theorem influenceMatrix_mulVec_ofPoly (c : Fin m → ℝ) :
    influenceMatrix hab hm t ht hdistinct hlam *ᵥ (fun i ↦ (IntervalHm.ofPoly a b c).eval (t i)) =
      fun i ↦ (IntervalHm.ofPoly a b c).eval (t i) := by
  ext i; rw [influenceMatrix_mulVec_eval]
  change (smoothingSplineHm hab hm t ht hdistinct hlam _).eval (t i) = _
  rw [funext fun j ↦ IntervalHm.ofPoly_eval hm c (ht j),
    smoothingSplineHm_ofPoly hab hm t ht hdistinct hlam c]

private lemma smoothingSplineHmLinear_variational_eq (y : Fin n → ℝ) (v : IntervalHm a b m ℝ) :
    (∑ i : Fin n, (smoothingSplineHmLinear hab hm t ht hdistinct hlam y).eval (t i) *
        v.eval (t i)) +
      (n : ℝ) * lam * ⟪(smoothingSplineHmLinear hab hm t ht hdistinct hlam y).derivM,
        v.derivM⟫_ℝ = ∑ i : Fin n, y i * v.eval (t i) := by
  have hn_pos := natCast_n_pos hm hdistinct; set u := smoothingSplineHm hab hm t ht hdistinct hlam y
  have hex := smoothingSplineHmObjective_sub_minimizer hab hm t ht hdistinct hlam y (u + v)
  rw [show u + v - u = v from add_sub_cancel_left u v, smoothingSplineHmBilin_apply] at hex
  have hdiff : smoothingSplineHmObjective t y lam (u + v) - smoothingSplineHmObjective t y lam u =
      (1 / (n : ℝ)) * (∑ i : Fin n,
          (2 * ((u.eval (t i) - y i) * v.eval (t i)) + ⟪v.eval (t i), v.eval (t i)⟫_ℝ)) +
        lam * (2 * ⟪u.derivM, v.derivM⟫_ℝ + ⟪v.derivM, v.derivM⟫_ℝ) := by
    change ((1 / (n : ℝ)) * (∑ i : Fin n, ‖(u + v).eval (t i) - y i‖ ^ 2) +
        lam * ‖(u + v).derivM‖ ^ 2) -
      ((1 / (n : ℝ)) * (∑ i : Fin n, ‖u.eval (t i) - y i‖ ^ 2) + lam * ‖u.derivM‖ ^ 2) = _
    have hdm : ‖(u + v).derivM‖ ^ 2 - ‖u.derivM‖ ^ 2 =
        2 * ⟪u.derivM, v.derivM⟫_ℝ + ⟪v.derivM, v.derivM⟫_ℝ := by
      rw [IntervalHm.add_derivM, norm_add_sq_real, real_inner_self_eq_norm_sq]; ring
    have hpt : ∀ i : Fin n, ‖(u + v).eval (t i) - y i‖ ^ 2 - ‖u.eval (t i) - y i‖ ^ 2 =
        2 * ((u.eval (t i) - y i) * v.eval (t i)) + ⟪v.eval (t i), v.eval (t i)⟫_ℝ := fun i ↦ by
      have hev : (u + v).eval (t i) = u.eval (t i) + v.eval (t i) :=
        IntervalHm.derivK_add u v 0 (ht i)
      rw [hev, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, RCLike.inner_apply,
        conj_trivial]; ring
    rw [add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, hdm]; simp_rw [hpt]
  rw [hdiff] at hex
  have h1 : (1 / (n : ℝ)) * (∑ i : Fin n, (u.eval (t i) - y i) * v.eval (t i)) +
      lam * ⟪u.derivM, v.derivM⟫_ℝ = 0 := by
    simp_rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum] at hex; linarith
  have hmul := congrArg ((n : ℝ) * ·) h1; field_simp [hn_pos.ne'] at hmul
  have hlin : (∑ i : Fin n, (u.eval (t i) - y i) * v.eval (t i)) =
      (∑ i : Fin n, u.eval (t i) * v.eval (t i)) - ∑ i : Fin n, y i * v.eval (t i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  change (∑ i : Fin n, u.eval (t i) * v.eval (t i)) + (n : ℝ) * lam * ⟪u.derivM, v.derivM⟫_ℝ = _
  linarith

private lemma dotProduct_influenceMatrix_mulVec_eq_bilin (y z : Fin n → ℝ) :
    dotProduct y (influenceMatrix hab hm t ht hdistinct hlam *ᵥ z) =
      (∑ i : Fin n, (smoothingSplineHmLinear hab hm t ht hdistinct hlam z).eval (t i) *
          (smoothingSplineHmLinear hab hm t ht hdistinct hlam y).eval (t i)) +
        (n : ℝ) * lam * ⟪(smoothingSplineHmLinear hab hm t ht hdistinct hlam z).derivM,
          (smoothingSplineHmLinear hab hm t ht hdistinct hlam y).derivM⟫_ℝ := by
  have hsym := smoothingSplineHmLinear_variational_eq hab hm t ht hdistinct hlam y
    (smoothingSplineHmLinear hab hm t ht hdistinct hlam z)
  have hdot : dotProduct y (influenceMatrix hab hm t ht hdistinct hlam *ᵥ z) =
      ∑ i : Fin n, y i * (smoothingSplineHmLinear hab hm t ht hdistinct hlam z).eval (t i) := by
    simp only [dotProduct, influenceMatrix_mulVec_eval]
  rw [hdot, ← hsym, real_inner_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Symmetry of the smoothing-spline influence matrix $A(\lambda)^{\mathsf{T}} = A(\lambda)$. -/
theorem isSymm_influenceMatrix : (influenceMatrix hab hm t ht hdistinct hlam).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  have h1 := dotProduct_influenceMatrix_mulVec_eq_bilin hab hm t ht hdistinct hlam
    (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ))
  have h2 := dotProduct_influenceMatrix_mulVec_eq_bilin hab hm t ht hdistinct hlam
    (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  simp only [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] at h1 h2
  rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, real_inner_comm] at h1; exact h1.trans h2.symm

/-- Hermitianness of the real smoothing-spline influence matrix $A(\lambda)$. -/
theorem isHermitian_influenceMatrix : (influenceMatrix hab hm t ht hdistinct hlam).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_influenceMatrix hab hm t ht hdistinct hlam)

/-- **Exact variational quadratic-form identity** for `influenceMatrix`:
$y^{\mathsf{T}} A(\lambda) y = \|A(\lambda) y\|_2^2 + n \lambda |S_\lambda y|_{m, 2}^2$. -/
theorem influenceMatrix_quadForm_eq (y : Fin n → ℝ) :
    dotProduct y (influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) =
      (∑ i : Fin n, ((influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) i) ^ 2) +
        (n : ℝ) * lam * derivL2Sq m (smoothingSplineHmLinear hab hm t ht hdistinct hlam y) := by
  rw [dotProduct_influenceMatrix_mulVec_eq_bilin, derivL2Sq_self, real_inner_self_eq_norm_sq]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by rw [← influenceMatrix_mulVec_eval, sq])

/-- Positive semidefiniteness of the smoothing-spline influence matrix $A(\lambda)$. -/
theorem posSemidef_influenceMatrix : (influenceMatrix hab hm t ht hdistinct hlam).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_influenceMatrix hab hm t ht hdistinct hlam) fun y ↦ by
      rw [star_trivial, influenceMatrix_quadForm_eq]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlam.le) (derivL2Sq_nonneg m _))

/-- Optimal objective identity: $n J_\lambda(S_\lambda y) = \|y\|_2^2 - y^{\mathsf{T}} A y$. -/
theorem influenceMatrix_objective_eq (y : Fin n → ℝ) :
    (n : ℝ) * smoothingSplineHmObjective t y lam
        (smoothingSplineHmLinear hab hm t ht hdistinct hlam y) =
      (∑ i : Fin n, (y i) ^ 2) -
        dotProduct y (influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) := by
  have hn_pos := natCast_n_pos hm hdistinct
  set u := smoothingSplineHmLinear hab hm t ht hdistinct hlam y
  have hex : smoothingSplineHmObjective t y lam 0 - smoothingSplineHmObjective t y lam u =
      smoothingSplineHmBilin hab hm t ht lam (0 - u) (0 - u) :=
    smoothingSplineHmObjective_sub_minimizer hab hm t ht hdistinct hlam y 0
  have hobj0 : smoothingSplineHmObjective t y lam (0 : IntervalHm a b m ℝ) =
      (1 / (n : ℝ)) * ∑ i : Fin n, (y i) ^ 2 := by
    change (1 / (n : ℝ)) * (∑ i : Fin n, ‖(0 : IntervalHm a b m ℝ).eval (t i) - y i‖ ^ 2) +
      lam * ‖(0 : IntervalHm a b m ℝ).derivM‖ ^ 2 = _
    rw [IntervalHm.zero_derivM, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact congrArg ((1 / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [IntervalHm.eval_zero (ht i), zero_sub, norm_neg, Real.norm_eq_abs, sq_abs])
  have hbil : smoothingSplineHmBilin hab hm t ht lam (0 - u) (0 - u) =
      (1 / (n : ℝ)) * dotProduct y (influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) := by
    rw [zero_sub, map_neg, map_neg, neg_apply, neg_neg, smoothingSplineHmBilin_apply,
      influenceMatrix_quadForm_eq, derivL2Sq_self, ← real_inner_self_eq_norm_sq]
    have hev : (∑ i : Fin n, ⟪u.eval (t i), u.eval (t i)⟫_ℝ) =
        ∑ i : Fin n, ((influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [RCLike.inner_apply, conj_trivial, ← sq, ← influenceMatrix_mulVec_eval]
    rw [hev]; field_simp [hn_pos.ne']; rfl
  rw [hobj0, hbil] at hex
  have hmul := congrArg ((n : ℝ) * ·) hex; field_simp [hn_pos.ne'] at hmul; linarith

/-- Upper quadratic-form bound $y^{\mathsf{T}} A(\lambda) y \le \|y\|_2^2$. -/
theorem influenceMatrix_quadForm_le_sum_sq (y : Fin n → ℝ) :
    dotProduct y (influenceMatrix hab hm t ht hdistinct hlam *ᵥ y) ≤ ∑ i : Fin n, (y i) ^ 2 := by
  have hobj_nn : 0 ≤ (n : ℝ) * smoothingSplineHmObjective t y lam
      (smoothingSplineHmLinear hab hm t ht hdistinct hlam y) :=
    mul_nonneg (Nat.cast_nonneg n) (add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg hlam.le (sq_nonneg _)))
  linarith [influenceMatrix_objective_eq hab hm t ht hdistinct hlam y]

/-- Every eigenvalue of `influenceMatrix` lies in $[0, 1]$. -/
theorem eigenvalues_influenceMatrix_mem_Icc (i : Fin n) :
    (isHermitian_influenceMatrix hab hm t ht hdistinct hlam).eigenvalues i ∈ Icc (0 : ℝ) 1 := by
  set hH := isHermitian_influenceMatrix hab hm t ht hdistinct hlam
  refine ⟨(posSemidef_influenceMatrix hab hm t ht hdistinct hlam).eigenvalues_nonneg i, ?_⟩
  rw [hH.eigenvalues_eq i, star_trivial, RCLike.re_to_real]
  refine (influenceMatrix_quadForm_le_sum_sq hab hm t ht hdistinct hlam _).trans ?_
  have hnorm := congrArg (· ^ 2) (hH.eigenvectorBasis.orthonormal.1 i)
  rw [one_pow, EuclideanSpace.norm_sq_eq] at hnorm
  exact le_of_eq (by simpa [Real.norm_eq_abs, sq_abs] using hnorm)

/-- Every decreasingly ordered eigenvalue `eigenvalues₀` of `influenceMatrix` lies in $[0, 1]$. -/
theorem eigenvalues0_influenceMatrix_mem_Icc (k : Fin (Fintype.card (Fin n))) :
    (isHermitian_influenceMatrix hab hm t ht hdistinct hlam).eigenvalues₀ k ∈ Icc (0 : ℝ) 1 := by
  rw [← (isHermitian_influenceMatrix hab hm t ht hdistinct hlam).eigenvalues_apply_equivOfCardEq k]
  exact eigenvalues_influenceMatrix_mem_Icc hab hm t ht hdistinct hlam _

/-- **Exact smoothing-spline trace identity**: $\mathrm{tr}\,A(\lambda) =
\sum_{r, i} A(\lambda)_{i r}^2 + n \lambda \sum_r |S_\lambda e_r|_{m, 2}^2$. -/
theorem influenceMatrix_trace_eq :
    Matrix.trace (influenceMatrix hab hm t ht hdistinct hlam) =
      (∑ r : Fin n, ∑ i : Fin n, (influenceMatrix hab hm t ht hdistinct hlam i r) ^ 2) +
        (n : ℝ) * lam * ∑ r : Fin n, derivL2Sq m
          (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single r (1 : ℝ))) := by
  set A := influenceMatrix hab hm t ht hdistinct hlam
  rw [Matrix.trace, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hq := influenceMatrix_quadForm_eq hab hm t ht hdistinct hlam (Pi.single r (1 : ℝ))
  have hlhs : dotProduct (Pi.single r (1 : ℝ)) (A *ᵥ Pi.single r (1 : ℝ)) = A r r := by
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  have hrhs : (∑ i : Fin n, ((A *ᵥ Pi.single r (1 : ℝ)) i) ^ 2) = ∑ i : Fin n, (A i r) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rwa [hlhs, hrhs] at hq

/-- Frobenius knot-evaluation bound for cardinal basis splines via $\mathrm{tr}\,A(\lambda)$. -/
theorem sum_eval_sq_basis_le_trace :
    (∑ r : Fin n, ∑ i : Fin n,
      ((smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single r (1 : ℝ))).eval (t i)) ^ 2) ≤
      Matrix.trace (influenceMatrix hab hm t ht hdistinct hlam) := by
  rw [influenceMatrix_trace_eq]
  simpa only [influenceMatrix_apply] using le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlam.le)
      (Finset.sum_nonneg fun _ _ ↦ derivL2Sq_nonneg m _))

/-- Cardinal-basis $m$-th derivative $L^2$ energy sum bound via $\mathrm{tr}\,A(\lambda)$. -/
theorem sum_derivL2Sq_top_basis_le_trace :
    (∑ r : Fin n,
        derivL2Sq m (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single r (1 : ℝ)))) ≤
      (1 / ((n : ℝ) * lam)) * Matrix.trace (influenceMatrix hab hm t ht hdistinct hlam) := by
  have hnlam : 0 < (n : ℝ) * lam := mul_pos (natCast_n_pos hm hdistinct) hlam
  rw [influenceMatrix_trace_eq, one_div_mul_eq_div, le_div_iff₀ hnlam, mul_comm _ ((n : ℝ) * lam)]
  linarith [Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ : Finset (Fin n))) ↦
    Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      sq_nonneg (influenceMatrix hab hm t ht hdistinct hlam i r)]

end InfluenceMatrix

/-! ### 2. Eigenvalue Decay and Effective Degrees of Freedom Bound -/

/-- Spectral decay constant $C_{\mathrm{spec}}(a, b, m, B) = (2 B + 1) (b - a)^{2m - 1}$. -/
def splineSpecConst (a b : ℝ) (m : ℕ) (B : ℝ) : ℝ := (2 * B + 1) * (b - a) ^ (2 * m - 1)

theorem splineSpecConst_def (a b : ℝ) (m : ℕ) (B : ℝ) :
    splineSpecConst a b m B = (2 * B + 1) * (b - a) ^ (2 * m - 1) := by rfl

/-- Strict positivity of `splineSpecConst a b m B` whenever `a < b` and `0 ≤ B`. -/
theorem splineSpecConst_pos {a b : ℝ} (hab : a < b) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 < splineSpecConst a b m B := by
  unfold splineSpecConst; have := sub_pos.mpr hab; positivity

/-- Effective degrees-of-freedom trace prefactor
$C_{\mathrm{tr}}(a, b, m, B) = m (1 + 2^{2m - 1}) C_{\mathrm{spec}}(a, b, m, B)^{1 / (2m)}$. -/
def splineTraceConst (a b : ℝ) (m : ℕ) (B : ℝ) : ℝ :=
  (m : ℝ) * (1 + 2 ^ (2 * m - 1)) * (splineSpecConst a b m B) ^ (1 / (2 * (m : ℝ)))

theorem splineTraceConst_def (a b : ℝ) (m : ℕ) (B : ℝ) :
    splineTraceConst a b m B =
      (m : ℝ) * (1 + 2 ^ (2 * m - 1)) * (splineSpecConst a b m B) ^ (1 / (2 * (m : ℝ))) := by rfl

/-- Strict positivity of `splineTraceConst a b m B` whenever `a < b`, `1 ≤ m`, and `0 ≤ B`. -/
theorem splineTraceConst_pos {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    0 < splineTraceConst a b m B := by
  unfold splineTraceConst; have := splineSpecConst_pos hab m hB; positivity

private lemma one_le_of_knotDelta_ratio_le {n : ℕ} {a b B : ℝ} {t : Fin n → ℝ}
    (hn2 : 2 ≤ n) (hmono : StrictMono t) (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) :
    1 ≤ B :=
  ((one_le_div (knotDeltaMin_pos hn2 hmono)).mpr (knotDeltaMin_le_knotDeltaMax hn2)).trans hB

private lemma integral_pow_sub_div_fac (c y : ℝ) (l : ℕ) :
    ∫ s in c..y, (s - c) ^ l / (l.factorial : ℝ) = (y - c) ^ (l + 1) / ((l + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun z : ℝ ↦ z ^ l) c,
    sub_self, integral_pow, zero_pow (Nat.succ_ne_zero l), sub_zero, div_div, Nat.factorial_succ]
  push_cast; ring

private lemma eval_sub_taylor_sq_le {a b c d : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) (u : IntervalHm a b m ℝ) {x : ℝ} (hx : x ∈ Icc c d) :
    (u.eval x - ∑ k : Fin m, u.derivK k.val c * ((x - c) ^ k.val / (k.val.factorial : ℝ))) ^ 2 ≤
      (d - c) ^ (2 * m - 1) * ∫ s in Ioo c d, ((u.derivM : ℝ → ℝ) s) ^ 2 := by
  have hab : a ≤ b := hc.trans (hcd.trans hd); have hc_ab : c ∈ Icc a b := ⟨hc, hcd.trans hd⟩
  set Icd : ℝ := ∫ s in Ioo c d, ((u.derivM : ℝ → ℝ) s) ^ 2
  have hI_nn : 0 ≤ Icd := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have _ : IsFiniteMeasure (volume.restrict (Ioo c d)) := ⟨by simp [Real.volume_Ioo]⟩
  have hdm_l2 : MemLp (u.derivM : ℝ → ℝ) 2 (volume.restrict (Ioo c d)) :=
    (Lp.memLp u.derivM).mono_measure
      (Measure.restrict_mono ((Ioo_subset_Ioo hc hd).trans Ioo_subset_Ioc_self) le_rfl)
  have hdm_int : IntegrableOn (u.derivM : ℝ → ℝ) (Ioo c d) volume := hdm_l2.integrable one_le_two
  have hcs : ∫ s in Ioo c d, |(u.derivM : ℝ → ℝ) s| ≤ Real.sqrt (d - c) * Real.sqrt Icd := by
    have hle := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using (memLp_const 1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo c d))))
      (by simpa using hdm_l2)
    simpa [Icd, setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), Real.norm_eq_abs, Real.rpow_two, sq_abs,
      Real.sqrt_eq_rpow] using hle
  let rem : ℕ → ℝ → ℝ := fun r y ↦ u.derivK (m - 1 - r) y -
    ∑ l ∈ Finset.range (r + 1), u.derivK (m - 1 - r + l) c * ((y - c) ^ l / (l.factorial : ℝ))
  have hrem_bd : ∀ r < m, ∀ y ∈ Icc c d,
      |rem r y| ≤ (d - c) ^ r * Real.sqrt (d - c) * Real.sqrt Icd := by
    intro r; induction r with
    | zero =>
      intro _ y hy; have hy_ab : y ∈ Icc a b := Icc_subset_Icc hc hd hy
      have hftc : u.derivK (m - 1) y - u.derivK (m - 1) c = ∫ s in c..y, (u.derivM : ℝ → ℝ) s := by
        rw [u.derivK_pred hm y, u.derivK_pred hm c, add_sub_add_left_eq_sub]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          ((u.intervalIntegrable_derivM hab).mono_set
            (uIcc_subset_uIcc_left (Icc_subset_uIcc hc_ab)))
          ((u.intervalIntegrable_derivM hab).mono_set
            (uIcc_subset_uIcc (Icc_subset_uIcc hc_ab) (Icc_subset_uIcc hy_ab)))]
      rw [show rem 0 y = u.derivK (m - 1) y - u.derivK (m - 1) c by simp [rem],
        hftc, pow_zero, one_mul]
      have hu : uIoc c y ⊆ Ioc c d := fun _ hs ↦
        ⟨lt_of_le_of_lt (le_min le_rfl hy.1) hs.1, le_trans hs.2 (max_le hcd hy.2)⟩
      exact ((Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
        ((setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hdm_int.norm)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hs ↦ hu hs)).trans_eq
          (by rw [integral_Ioc_eq_integral_Ioo]; simp_rw [Real.norm_eq_abs]))).trans hcs
    | succ r ih =>
      intro hr1 y hy; have hy_ab : y ∈ Icc a b := Icc_subset_Icc hc hd hy
      set k := m - 1 - (r + 1); have hk1 : k + 1 < m := by omega
      have hkr : m - 1 - r = k + 1 := by omega
      have hi_dk : IntervalIntegrable (u.derivK (k + 1)) volume c y :=
        ((u.continuousOn_derivK hab (k + 1)).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
          (uIcc_subset_uIcc (Icc_subset_uIcc hc_ab) (Icc_subset_uIcc hy_ab))
      have hftc : u.derivK k y - u.derivK k c = ∫ s in c..y, u.derivK (k + 1) s := by
        rw [u.derivK_lt_pred hab hk1 hy_ab, u.derivK_lt_pred hab hk1 hc_ab, add_sub_add_left_eq_sub]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (((u.continuousOn_derivK hab (k + 1)).intervalIntegrable_of_Icc
            (μ := volume) hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hc_ab))) hi_dk]
      have hrem_int : rem (r + 1) y = ∫ s in c..y, rem r s := by
        have hint_sum : (∫ s in c..y, ∑ l ∈ Finset.range (r + 1),
              u.derivK (k + 1 + l) c * ((s - c) ^ l / (l.factorial : ℝ))) =
            ∑ l ∈ Finset.range (r + 1),
              u.derivK (k + (l + 1)) c * ((y - c) ^ (l + 1) / ((l + 1).factorial : ℝ)) := by
          rw [intervalIntegral.integral_finsetSum fun _ _ ↦
            (by fun_prop : Continuous _).intervalIntegrable c y]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [intervalIntegral.integral_const_mul, integral_pow_sub_div_fac,
              show k + 1 + l = k + (l + 1) by omega]
        dsimp only [rem]; simp_rw [hkr]
        rw [show m - 1 - (r + 1) = k from rfl, intervalIntegral.integral_sub hi_dk
          ((by fun_prop : Continuous _).intervalIntegrable c y), ← hftc, hint_sum,
          Finset.sum_range_succ']
        simp only [Nat.add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]; ring
      set M_r : ℝ := (d - c) ^ r * Real.sqrt (d - c) * Real.sqrt Icd
      have hMr_nn : 0 ≤ M_r := by have := sub_nonneg.mpr hcd; positivity
      have hbd : |∫ s in c..y, rem r s| ≤ M_r * |y - c| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [Real.norm_eq_abs]
        exact ih (by omega) s (uIcc_subset_Icc ⟨le_rfl, hcd⟩ hy (uIoc_subset_uIcc hs))
      have hyc : |y - c| ≤ d - c := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
      rw [hrem_int, pow_succ]
      exact (hbd.trans (mul_le_mul_of_nonneg_left hyc hMr_nn)).trans_eq (by dsimp [M_r]; ring)
  have hfinal := hrem_bd (m - 1) (by omega) x hx
  rw [show rem (m - 1) x =
      u.eval x - ∑ k : Fin m, u.derivK k.val c * ((x - c) ^ k.val / (k.val.factorial : ℝ)) by
    dsimp only [rem]; rw [show m - 1 - (m - 1) = 0 by omega, show m - 1 + 1 = m by omega]
    simp only [zero_add, ← Fin.sum_univ_eq_sum_range]; rfl] at hfinal
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hfinal 2).trans_eq (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hcd), Real.sq_sqrt hI_nn, ← pow_mul,
      ← pow_succ, show (m - 1) * 2 + 1 = 2 * m - 1 by omega])

private def cellIdx (a b : ℝ) (K : ℕ) (hK : 1 ≤ K) (x : ℝ) : Fin K :=
  ⟨min (K - 1) ⌊(x - a) / ((b - a) / (K : ℝ))⌋₊, by omega⟩

private lemma mem_cell_Icc {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : x ∈ Icc a b) :
    let h := (b - a) / (K : ℝ); let q := cellIdx a b K hK x
    x ∈ Icc (a + (q.val : ℝ) * h) (a + ((q.val : ℝ) + 1) * h) ∧
      a ≤ a + (q.val : ℝ) * h ∧ a + ((q.val : ℝ) + 1) * h ≤ b := by
  have hK_pos : 0 < (K : ℝ) := by positivity
  set h := (b - a) / (K : ℝ); have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hK_pos
  have hKh : (K : ℝ) * h = b - a := mul_div_cancel₀ _ hK_pos.ne'
  set z := (x - a) / h; have hz_nn : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx.1) hh_pos.le
  have hzx : a + z * h = x := by rw [div_mul_cancel₀ _ hh_pos.ne']; ring
  let q := cellIdx a b K hK x
  have h1 : a ≤ a + (q.val : ℝ) * h := by linarith [mul_nonneg (Nat.cast_nonneg q.val) hh_pos.le]
  have h2 : a + ((q.val : ℝ) + 1) * h ≤ b := by
    have hqK : (q.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast q.isLt
    nlinarith [mul_le_mul_of_nonneg_right hqK hh_pos.le]
  refine ⟨⟨?_, ?_⟩, h1, h2⟩
  · have hq_z : (q.val : ℝ) ≤ z :=
      (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le hz_nn)
    nlinarith [mul_le_mul_of_nonneg_right hq_z hh_pos.le]
  · by_cases hfl : ⌊z⌋₊ ≤ K - 1
    · have hz_lt : z < (q.val : ℝ) + 1 := by
        dsimp only [q, cellIdx]; rw [Nat.min_eq_right hfl]; exact Nat.lt_floor_add_one z
      nlinarith [mul_lt_mul_of_pos_right hz_lt hh_pos]
    · have hq1 : (q.val : ℝ) + 1 = (K : ℝ) := by
        dsimp only [q, cellIdx]
        rw [Nat.min_eq_left (not_le.mp hfl).le, Nat.cast_sub hK, Nat.cast_one, sub_add_cancel]
      rw [hq1, hKh]; linarith [hx.2]

private lemma sum_cell_derivM_sq {a b : ℝ} {m K : ℕ} (hab : a < b) (hK : 1 ≤ K)
    (u : IntervalHm a b m ℝ) :
    (∑ q : Fin K, ∫ s in Ioo (a + (q.val : ℝ) * ((b - a) / (K : ℝ)))
        (a + ((q.val : ℝ) + 1) * ((b - a) / (K : ℝ))), ((u.derivM : ℝ → ℝ) s) ^ 2) =
      derivL2Sq m u := by
  have hK_pos : 0 < (K : ℝ) := by positivity
  set h := (b - a) / (K : ℝ); have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hK_pos
  have hKh : (K : ℝ) * h = b - a := mul_div_cancel₀ _ hK_pos.ne'
  let g : ℝ → ℝ := fun s ↦ ((u.derivM : ℝ → ℝ) s) ^ 2
  have hg_int : IntegrableOn g (Ioo a b) volume := by
    have _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((memLp_two_iff_integrable_sq (Lp.memLp u.derivM).aestronglyMeasurable).mp
        (Lp.memLp u.derivM))
  have hstep : ∀ k ≤ K,
      (∑ j ∈ Finset.range k, ∫ s in Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h), g s) =
        ∫ s in Ioo a (a + (k : ℝ) * h), g s := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk1; rw [Finset.sum_range_succ, ih (by omega)]
      have hle1 : a ≤ a + (k : ℝ) * h := by linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
      have hle2 : a + (k : ℝ) * h ≤ a + ((k : ℝ) + 1) * h := by linarith
      have hleb : a + ((k : ℝ) + 1) * h ≤ b := by
        have hkK : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk1
        nlinarith [mul_le_mul_of_nonneg_right hkK hh_pos.le]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle1).mpr
          (hg_int.mono_set (Ioo_subset_Ioo le_rfl (hle2.trans hleb))))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle2).mpr
          (hg_int.mono_set (Ioo_subset_Ioo hle1 hleb)))
      rw [intervalIntegral.integral_of_le hle1, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le hle2, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (hle1.trans hle2), integral_Ioc_eq_integral_Ioo] at hadj
      simpa [Nat.cast_add, Nat.cast_one] using hadj
  change (∑ q : Fin K, ∫ s in Ioo (a + (q.val : ℝ) * h) (a + ((q.val : ℝ) + 1) * h), g s) = _
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ ∫ s in Ioo (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h), g s) K,
    hstep K le_rfl, hKh, add_sub_cancel, derivL2Sq_self_eq_integral]

private lemma card_knots_in_Icc_le {n : ℕ} {c d : ℝ} {t : Fin n → ℝ} (hn2 : 2 ≤ n)
    (hmono : StrictMono t) (hcd : c ≤ d) :
    ((Finset.univ.filter (fun i : Fin n ↦ t i ∈ Icc c d)).card : ℝ) ≤
      (d - c) / knotDeltaMin t + 1 := by
  have hd := knotDeltaMin_pos hn2 hmono
  set S := Finset.univ.filter (fun i : Fin n ↦ t i ∈ Icc c d)
  by_cases hS : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS
    linarith [div_nonneg (sub_nonneg.mpr hcd) hd.le]
  · set M := S.card; let e : Fin M ↪o Fin n := S.orderEmbOfFin rfl
    have he_mem : ∀ r : Fin M, t (e r) ∈ Icc c d := fun r ↦
      (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl r)).2
    have htel : ∀ k (hk : k < M),
        (k : ℝ) * knotDeltaMin t ≤ t (e ⟨k, hk⟩) - t (e ⟨0, by omega⟩) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk1; have hprev := ih (by omega)
        have hgap := knotDeltaMin_le_sub hn2 hmono.monotone
          (e.strictMono (Fin.mk_lt_mk.mpr (by omega) : (⟨k, by omega⟩ : Fin M) < ⟨k + 1, hk1⟩))
        push_cast; linarith
    have hspan : t (e ⟨M - 1, by omega⟩) - t (e ⟨0, by omega⟩) ≤ d - c := by
      linarith [(he_mem ⟨M - 1, by omega⟩).2, (he_mem ⟨0, by omega⟩).1]
    have hdiv := (le_div_iff₀ hd).mpr ((htel (M - 1) (by omega)).trans hspan)
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at hdiv; linarith

private def cellMomentMap (a b : ℝ) (m : ℕ) {n : ℕ} (t : Fin n → ℝ) (K : ℕ) (hK : 1 ≤ K) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin K × Fin m → ℝ) where
  toFun v p := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ cellIdx a b K hK (t i) = p.1),
    v.ofLp i *
      ((t i - (a + (p.1.val : ℝ) * ((b - a) / (K : ℝ)))) ^ p.2.val / (p.2.val.factorial : ℝ))
  map_add' v w := funext fun p ↦ by
    simp only [Pi.add_apply, WithLp.ofLp_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := funext fun p ↦ by
    simp only [Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

private lemma finrank_le_add_finrank_ker_cellMomentMap (a b : ℝ) (m : ℕ) {n : ℕ}
    (t : Fin n → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    n ≤ K * m + Module.finrank ℝ (LinearMap.ker (cellMomentMap a b m t K hK)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (cellMomentMap a b m t K hK)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hrn
  have hle : Module.finrank ℝ (LinearMap.range (cellMomentMap a b m t K hK)) ≤ K * m :=
    (Submodule.finrank_le _).trans_eq (by
      rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  omega

private lemma quadForm_le_of_mem_ker_cellMomentMap {a b B : ℝ} {m n K : ℕ}
    (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n) (hn2 : 2 ≤ n) {t : Fin n → ℝ}
    (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b)
    (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) {lam : ℝ} (hlam : 0 < lam)
    (hK : 1 ≤ K) (hKn : K ≤ n) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ LinearMap.ker (cellMomentMap a b m t K hK)) :
    dotProduct v.ofLp
        (influenceMatrix hab.le hm t ht (distinctKnots_of_strictMono hm_le hmono) hlam *ᵥ
          v.ofLp) ≤
      (splineSpecConst a b m B / (lam * (K : ℝ) ^ (2 * m))) * ∑ i : Fin n, (v.ofLp i) ^ 2 := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hn_pos : 0 < (n : ℝ) := by positivity
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set A := influenceMatrix hab.le hm t ht hdist hlam; set y : Fin n → ℝ := v.ofLp
  set u := smoothingSplineHmLinear hab.le hm t ht hdist hlam y; set h := (b - a) / (K : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hK_pos
  let F : Fin K → Finset (Fin n) := fun q ↦
    Finset.univ.filter (fun i : Fin n ↦ cellIdx a b K hK (t i) = q)
  let xq : Fin K → ℝ := fun q ↦ a + (q.val : ℝ) * h
  let Pq : Fin K → ℝ → ℝ := fun q x ↦
    ∑ k : Fin m, u.derivK k.val (xq q) * ((x - xq q) ^ k.val / (k.val.factorial : ℝ))
  let rem_i : Fin n → ℝ := fun i ↦ u.eval (t i) - Pq (cellIdx a b K hK (t i)) (t i)
  have hker : ∀ q : Fin K, ∀ k : Fin m,
      (∑ i ∈ F q, y i * ((t i - xq q) ^ k.val / (k.val.factorial : ℝ))) = 0 :=
    fun q k ↦ congrFun (LinearMap.mem_ker.mp hv) (q, k)
  have hdot_eq : dotProduct y (A *ᵥ y) = ∑ i : Fin n, y i * rem_i i := by
    have hzero : (∑ i : Fin n, y i * (u.eval (t i) - rem_i i)) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun i : Fin n ↦ cellIdx a b K hK (t i)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hcell : (∑ i ∈ F q, y i * (u.eval (t i) - rem_i i)) =
          ∑ k : Fin m, u.derivK k.val (xq q) *
            ∑ i ∈ F q, y i * ((t i - xq q) ^ k.val / (k.val.factorial : ℝ)) := by
        calc (∑ i ∈ F q, y i * (u.eval (t i) - rem_i i))
            = ∑ i ∈ F q, ∑ k : Fin m, u.derivK k.val (xq q) *
                (y i * ((t i - xq q) ^ k.val / (k.val.factorial : ℝ))) :=
              Finset.sum_congr rfl fun i hi ↦ by
                dsimp only [rem_i, Pq]; rw [(Finset.mem_filter.mp hi).2, sub_sub_cancel,
                  Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
              (Finset.mul_sum ..).symm
      rw [hcell]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hker q k, mul_zero]
    have hdot_u : dotProduct y (A *ᵥ y) = ∑ i : Fin n, y i * u.eval (t i) := by
      simp only [dotProduct, A, influenceMatrix_mulVec_eval]; rfl
    have hdiff : (∑ i : Fin n, y i * u.eval (t i)) - ∑ i : Fin n, y i * rem_i i =
        ∑ i : Fin n, y i * (u.eval (t i) - rem_i i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
    linarith
  have hcs : (dotProduct y (A *ᵥ y)) ^ 2 ≤
      (∑ i : Fin n, (y i) ^ 2) * ∑ i : Fin n, (rem_i i) ^ 2 := by
    rw [hdot_eq]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y rem_i
  have hcard_q : ∀ q : Fin K, ((F q).card : ℝ) ≤ (2 * B + 1) * ((n : ℝ) / (K : ℝ)) := fun q ↦ by
    have hsub : F q ⊆ Finset.univ.filter (fun i : Fin n ↦ t i ∈ Icc (xq q) (xq q + h)) :=
      fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; refine ⟨hi.1, ?_⟩
        have hm_i := (mem_cell_Icc hab hK (ht i)).1; rw [hi.2] at hm_i
        simpa [xq, h, add_mul, one_mul, add_assoc] using hm_i
    have hc1 := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_knots_in_Icc_le hn2 hmono (by linarith : xq q ≤ xq q + h))
    rw [add_sub_cancel_left] at hc1
    have hdiv_le : h / knotDeltaMin t ≤ 2 * B * ((n : ℝ) / (K : ℝ)) :=
      (div_le_div_of_nonneg_left hh_pos.le (div_pos (sub_pos.mpr hab) (by positivity))
        (div_le_knotDeltaMin_of_ratio_le hab hn2 hmono hB_pos hB)).trans_eq (by
          dsimp only [h]; field_simp [(sub_pos.mpr hab).ne', hK_pos.ne', hB_pos.ne', hn_pos.ne'])
    have h1_le : 1 ≤ (n : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr (by exact_mod_cast hKn)
    linarith
  have hrem_sum : (∑ i : Fin n, (rem_i i) ^ 2) ≤
      ((splineSpecConst a b m B * (n : ℝ)) / (K : ℝ) ^ (2 * m)) * derivL2Sq m u := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun i : Fin n ↦ cellIdx a b K hK (t i)) (fun _ _ ↦ Finset.mem_univ _)]
    have hcell_bd : ∀ q : Fin K, (∑ i ∈ F q, (rem_i i) ^ 2) ≤
        ((2 * B + 1) * ((n : ℝ) / (K : ℝ)) * h ^ (2 * m - 1)) *
          ∫ s in Ioo (xq q) (xq q + h), ((u.derivM : ℝ → ℝ) s) ^ 2 := fun q ↦ by
      have hq_sub : ∀ i ∈ F q, (rem_i i) ^ 2 ≤ h ^ (2 * m - 1) *
          ∫ s in Ioo (xq q) (xq q + h), ((u.derivM : ℝ → ℝ) s) ^ 2 := fun i hi ↦ by
        have hqi : cellIdx a b K hK (t i) = q := (Finset.mem_filter.mp hi).2
        obtain ⟨hm_i, ha_q, hq_b⟩ := mem_cell_Icc hab hK (ht i); rw [hqi] at hm_i ha_q hq_b
        have hpt := eval_sub_taylor_sq_le hm ha_q (by linarith)
          (by simpa [xq, h, add_mul, one_mul, add_assoc] using hq_b : xq q + h ≤ b) u
          (by simpa [xq, h, add_mul, one_mul, add_assoc] using hm_i)
        rw [add_sub_cancel_left] at hpt; dsimp only [rem_i, Pq]; rwa [hqi]
      refine (Finset.sum_le_sum hq_sub).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc ((2 * B + 1) * ((n : ℝ) / (K : ℝ)))]
      exact mul_le_mul_of_nonneg_right (hcard_q q) (mul_nonneg (pow_nonneg hh_pos.le _)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
    refine (Finset.sum_le_sum fun q _ ↦ hcell_bd q).trans_eq ?_
    rw [← Finset.mul_sum, (Finset.sum_congr rfl fun q _ ↦ by
      congr 2; simp [xq, h, add_mul, one_mul, add_assoc]).trans (sum_cell_derivM_sq hab hK u)]
    congr 1; dsimp only [splineSpecConst, h]
    rw [div_pow, show (K : ℝ) ^ (2 * m) = (K : ℝ) * (K : ℝ) ^ (2 * m - 1) by
      rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]]
    field_simp [hK_pos.ne']
  have hdm_le : derivL2Sq m u * ((n : ℝ) * lam) ≤ dotProduct y (A *ᵥ y) := by
    rw [influenceMatrix_quadForm_eq]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      sq_nonneg ((A *ᵥ y) i)]
  have hdot_nn : 0 ≤ dotProduct y (A *ᵥ y) := by
    rw [influenceMatrix_quadForm_eq]; exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg hn_pos.le hlam.le) (derivL2Sq_nonneg m u))
  rcases eq_or_lt_of_le hdot_nn with hzero | hpos
  · rw [← hzero]; exact mul_nonneg
      (div_nonneg (splineSpecConst_pos hab m hB_pos.le).le (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hrem_dot : (∑ i : Fin n, (rem_i i) ^ 2) ≤
        (splineSpecConst a b m B / (lam * (K : ℝ) ^ (2 * m))) * dotProduct y (A *ᵥ y) := by
      refine hrem_sum.trans ((mul_le_mul_of_nonneg_left
        ((le_div_iff₀ (mul_pos hn_pos hlam)).mpr hdm_le)
        (div_nonneg (mul_nonneg (splineSpecConst_pos hab m hB_pos.le).le hn_pos.le)
          (by positivity))).trans_eq ?_)
      field_simp [hn_pos.ne', hlam.ne', hK_pos.ne']
    have hsq_bd : (dotProduct y (A *ᵥ y)) ^ 2 ≤
        ((splineSpecConst a b m B / (lam * (K : ℝ) ^ (2 * m))) * ∑ i : Fin n, (y i) ^ 2) *
          dotProduct y (A *ᵥ y) :=
      (hcs.trans (mul_le_mul_of_nonneg_left hrem_dot
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (by ring)
    exact le_of_mul_le_mul_right (by rwa [sq] at hsq_bd) hpos

private lemma sum_Ico_inv_sq_le {A : ℕ} (hA : 1 ≤ A) (N : ℕ) :
    (∑ q ∈ Finset.Ico (A + 1) N, (1 / (q : ℝ) ^ 2)) ≤ 1 / (A : ℝ) := by
  have htel : ∀ k, (∑ j ∈ Finset.range k,
      (1 / ((A + j : ℕ) : ℝ) - 1 / ((A + j + 1 : ℕ) : ℝ))) =
      1 / (A : ℝ) - 1 / ((A + k : ℕ) : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ k ihk => rw [Finset.sum_range_succ, ihk, show A + (k + 1) = A + k + 1 by omega]; ring
  rw [Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_le_sum (g := fun j ↦
      1 / ((A + j : ℕ) : ℝ) - 1 / ((A + j + 1 : ℕ) : ℝ)) fun j _ ↦ ?_).trans ?_
  · have hp1 : 0 < ((A + j : ℕ) : ℝ) := by positivity
    have hp2 : 0 < ((A + j + 1 : ℕ) : ℝ) := by positivity
    have hle : ((A + j : ℕ) : ℝ) * ((A + j + 1 : ℕ) : ℝ) ≤ ((A + 1 + j : ℕ) : ℝ) ^ 2 := by
      rw [show A + 1 + j = A + j + 1 by omega]
      have : ((A + j : ℕ) : ℝ) ≤ ((A + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    exact (one_div_le_one_div_of_le (mul_pos hp1 hp2) hle).trans_eq
      (by field_simp [hp1.ne', hp2.ne']; push_cast; ring)
  · rw [htel (N - (A + 1))]
    linarith [show (0 : ℝ) ≤ 1 / ((A + (N - (A + 1)) : ℕ) : ℝ) by positivity]

private lemma sum_Ico_min_one_div_pow_le {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (∑ q ∈ Finset.Ico 1 n, min (1 : ℝ) (α / (q : ℝ) ^ (2 * m))) ≤
      (1 + 2 ^ (2 * m - 1)) * α ^ (1 / (2 * (m : ℝ))) := by
  have hm_pos : 0 < (m : ℝ) := by positivity
  set Λ := α ^ (1 / (2 * (m : ℝ))); have hΛ_pos : 0 < Λ := Real.rpow_pos_of_pos hα _
  have hΛ_pow : Λ ^ (2 * m) = α := by
    dsimp only [Λ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα.le,
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp [hm_pos.ne'],
      Real.rpow_one]
  set K₀ := ⌊Λ⌋₊
  by_cases hK0 : K₀ = 0
  · have hΛ_lt1 : Λ < 1 := by
      have hfl : Λ < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one Λ
      rwa [hK0, Nat.cast_zero, zero_add] at hfl
    have hα_le_Λ : α ≤ Λ := by
      rw [← hΛ_pow, show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
      exact mul_le_of_le_one_left hΛ_pos.le (pow_le_one₀ hΛ_pos.le hΛ_lt1.le)
    have hsplit : (∑ q ∈ Finset.Ico 1 n, min (1 : ℝ) (α / (q : ℝ) ^ (2 * m))) ≤
        α + α * ∑ q ∈ Finset.Ico 2 n, (1 / (q : ℝ) ^ 2) := by
      by_cases hn1 : n ≤ 1
      · rw [Finset.Ico_eq_empty_of_le hn1, Finset.Ico_eq_empty_of_le (by omega : n ≤ 2)]
        simp [hα.le]
      · rw [show Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) by
          ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), Finset.mul_sum]
        refine add_le_add (by simp) (Finset.sum_le_sum fun q hq ↦ ?_)
        have hq1 : 1 ≤ (q : ℝ) := by
          have := (Finset.mem_Ico.mp hq).1; exact_mod_cast (by omega : 1 ≤ q)
        exact (min_le_right _ _).trans ((div_le_div_of_nonneg_left hα.le (by positivity)
          (pow_le_pow_right₀ hq1 (by omega : 2 ≤ 2 * m))).trans_eq (by ring))
    have htail := sum_Ico_inv_sq_le le_rfl n
    simp only [Nat.reduceAdd, Nat.cast_one, div_one] at htail
    have htwo_pow : (2 : ℝ) ≤ 1 + 2 ^ (2 * m - 1) := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 * m - 1)]
    nlinarith [mul_le_mul_of_nonneg_left htail hα.le,
      mul_le_mul_of_nonneg_right htwo_pow hΛ_pos.le]
  · have hK0_pos : 1 ≤ K₀ := Nat.pos_of_ne_zero hK0
    have hK0_rpos : 0 < (K₀ : ℝ) := by positivity
    have hΛ_lt_2K0 : Λ ≤ 2 * (K₀ : ℝ) := by
      have : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0_pos
      linarith [(Nat.lt_floor_add_one Λ).le]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 n) (fun q ↦ q ≤ K₀)]
    have hhead : (∑ q ∈ (Finset.Ico 1 n).filter (fun q ↦ q ≤ K₀),
          min (1 : ℝ) (α / (q : ℝ) ^ (2 * m))) ≤ Λ := by
      have hsub : (Finset.Ico 1 n).filter (fun q ↦ q ≤ K₀) ⊆ Finset.Icc 1 K₀ := fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
      refine (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (by rw [Nat.card_Icc, show K₀ + 1 - 1 = K₀ by omega]; exact Nat.floor_le hΛ_pos.le)
    have htail : (∑ q ∈ (Finset.Ico 1 n).filter (fun q ↦ ¬q ≤ K₀),
          min (1 : ℝ) (α / (q : ℝ) ^ (2 * m))) ≤ 2 ^ (2 * m - 1) * Λ := by
      have hsub : (Finset.Ico 1 n).filter (fun q ↦ ¬q ≤ K₀) ⊆ Finset.Ico (K₀ + 1) n :=
        fun q hq ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hq ⊢; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        le_min zero_le_one (div_nonneg hα.le (by positivity))).trans ?_
      have hterm : ∀ q ∈ Finset.Ico (K₀ + 1) n, min (1 : ℝ) (α / (q : ℝ) ^ (2 * m)) ≤
          (α / (K₀ : ℝ) ^ (2 * m - 2)) * (1 / (q : ℝ) ^ 2) := fun q hq ↦ by
        have hK0_q : (K₀ : ℝ) ≤ (q : ℝ) := by
          have := (Finset.mem_Ico.mp hq).1; exact_mod_cast (by omega : K₀ ≤ q)
        have hpow : (K₀ : ℝ) ^ (2 * m - 2) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * m) :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0_rpos.le hK0_q _)
            (sq_nonneg _)).trans_eq (by rw [← pow_add, show 2 * m - 2 + 2 = 2 * m by omega])
        refine (min_le_right _ _).trans ?_; rw [div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left hα.le
          (mul_pos (pow_pos hK0_rpos _) (pow_pos (lt_of_lt_of_le hK0_rpos hK0_q) 2)) hpow
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le hK0_pos n) (by positivity)).trans ?_
      have hpow_Λ : Λ ^ (2 * m) = Λ ^ (2 * m - 1) * Λ := by
        rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
      rw [div_mul_div_comm, mul_one, ← pow_succ, show 2 * m - 2 + 1 = 2 * m - 1 by omega,
        div_le_iff₀ (pow_pos hK0_rpos (2 * m - 1)), ← hΛ_pow, hpow_Λ]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΛ_pos.le hΛ_lt_2K0 _)
        hΛ_pos.le).trans_eq (by rw [mul_pow]; ring)
    linarith

private lemma card_div_fiber_le {m n : ℕ} (hm : 1 ≤ m) (S : Finset (Fin n)) (q : ℕ)
    (hq : ∀ ℓ ∈ S, ℓ.val / m = q) : S.card ≤ m := by
  simpa using Finset.card_le_card_of_injOn (s := S) (t := (Finset.univ : Finset (Fin m)))
    (f := fun ℓ : Fin n ↦ (⟨ℓ.val % m, Nat.mod_lt _ hm⟩ : Fin m)) (fun _ _ ↦ Finset.mem_univ _)
    fun ℓ₁ h₁ ℓ₂ h₂ h ↦ Fin.ext <| by
      have hm_eq : ℓ₁.val % m = ℓ₂.val % m := by simpa using congrArg Fin.val h
      have eq1 := Nat.div_add_mod ℓ₁.val m; have eq2 := Nat.div_add_mod ℓ₂.val m
      rw [hq ℓ₁ h₁, hm_eq] at eq1; rw [hq ℓ₂ h₂] at eq2; exact eq1.symm.trans eq2

section SpectrumBounds
variable {a b B : ℝ} {m n : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n) (hn2 : 2 ≤ n)
  {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b)
  (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) {lam : ℝ} (hlam : 0 < lam)

include hn2 hB in
/-- **Courant--Fischer eigenvalue decay bound for `influenceMatrix`** (Utreras 1988): for every
index $k \ge m$, the $k$-th decreasingly ordered eigenvalue of $A(\lambda)$ satisfies
$\mu_k \le \min\bigl(1,\, C_{\mathrm{spec}}(a, b, m, B) /
(\lambda \lfloor k / m \rfloor^{2m})\bigr)$. -/
theorem influenceMatrix_eigenvalues0_le (k : Fin (Fintype.card (Fin n))) (hkm : m ≤ (k : ℕ)) :
    (isHermitian_influenceMatrix hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam).eigenvalues₀ k ≤
      min 1 (splineSpecConst a b m B / (lam * (((k : ℕ) / m : ℕ) : ℝ) ^ (2 * m))) := by
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set A := influenceMatrix hab.le hm t ht hdist hlam
  set hH := isHermitian_influenceMatrix hab.le hm t ht hdist hlam
  refine le_min (eigenvalues0_influenceMatrix_mem_Icc hab.le hm t ht hdist hlam k).2 ?_
  set K : ℕ := (k : ℕ) / m; have hK1 : 1 ≤ K := Nat.div_pos hkm hm
  have hk_lt_n : (k : ℕ) < n := k.isLt.trans_eq (Fintype.card_fin n)
  have hKn : K ≤ n := (Nat.div_le_self (k : ℕ) m).trans hk_lt_n.le
  have hKm_lt : K * m < (k : ℕ) + 1 := Nat.lt_succ_of_le (Nat.div_mul_le_self (k : ℕ) m)
  obtain ⟨V, hV_dim, hV_le⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    hH).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
  have hker_dim := finrank_le_add_finrank_ker_cellMomentMap a b m t hK1
  have hdim_gt : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) <
      Module.finrank ℝ V + Module.finrank ℝ (LinearMap.ker (cellMomentMap a b m t K hK1)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, hV_dim]; omega
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    (Submodule.ne_bot_iff _).mp (Submodule.inf_ne_bot_of_finrank_lt hdim_gt)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let x : EuclideanSpace ℝ (Fin n) := (‖w‖⁻¹ : ℝ) • w
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hlow : hH.eigenvalues₀ k ≤ dotProduct x.ofLp (A *ᵥ x.ofLp) := by
    have hcf := hV_le x (V.smul_mem _ hw_mem.1) hx_norm
    change hH.eigenvalues₀ k ≤ RCLike.re ⟪Matrix.toLpLin 2 2 A x, x⟫_ℝ at hcf
    rwa [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp] at hcf
  have hsum_sq : (∑ i : Fin n, (x.ofLp i) ^ 2) = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hup := quadForm_le_of_mem_ker_cellMomentMap hab hm hm_le hn2 hmono ht hB hlam hK1 hKn
    ((LinearMap.ker (cellMomentMap a b m t K hK1)).smul_mem (‖w‖⁻¹ : ℝ) hw_mem.2)
  rw [hsum_sq, mul_one] at hup; exact hlow.trans hup

include hn2 hB in
/-- **Effective degrees-of-freedom trace bound for `influenceMatrix`** (Utreras 1988; Wahba 1990):
$\mathrm{tr}\,A(\lambda) \le m + m (1 + 2^{2m - 1})
\bigl((2 B + 1)(b - a)^{2m - 1} / \lambda\bigr)^{1 / (2m)}$. -/
theorem influenceMatrix_trace_le :
    Matrix.trace (influenceMatrix hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam) ≤
      (m : ℝ) + (m : ℝ) * (1 + 2 ^ (2 * m - 1)) *
        (((2 * B + 1) * (b - a) ^ (2 * m - 1)) / lam) ^ (1 / (2 * (m : ℝ))) := by
  have hB_nn : 0 ≤ B := le_trans zero_le_one (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set hH := isHermitian_influenceMatrix hab.le hm t ht hdist hlam
  set α := splineSpecConst a b m B / lam
  have hα_pos : 0 < α := div_pos (splineSpecConst_pos hab m hB_nn) hlam
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  have htr : Matrix.trace (influenceMatrix hab.le hm t ht hdist hlam) =
      ∑ ℓ : Fin n, hH.eigenvalues₀ (e ℓ) := by
    rw [hH.trace_eq_sum_eigenvalues]; simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      hH.eigenvalues]
    simp_rw [hH.eigenvalues_apply_equivOfCardEq]
    exact (Equiv.sum_comp e hH.eigenvalues₀).symm
  rw [htr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin n ↦ ℓ.val < m)]
  have hhead : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.val < m), hH.eigenvalues₀ (e ℓ)) ≤
      (m : ℝ) := by
    have hcard := card_div_fiber_le hm (Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.val < m)) 0
      fun ℓ hℓ ↦ Nat.div_eq_of_lt (Finset.mem_filter.mp hℓ).2
    refine (Finset.sum_le_sum fun ℓ _ ↦
      (eigenvalues0_influenceMatrix_mem_Icc hab.le hm t ht hdist hlam (e ℓ)).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact Nat.cast_le.mpr hcard
  have htail : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin n ↦ ¬ℓ.val < m), hH.eigenvalues₀ (e ℓ)) ≤
      (m : ℝ) * ((1 + 2 ^ (2 * m - 1)) * α ^ (1 / (2 * (m : ℝ)))) := by
    let S_tail := Finset.univ.filter (fun ℓ : Fin n ↦ ¬ℓ.val < m)
    have hmaps : ∀ ℓ ∈ S_tail, ℓ.val / m ∈ Finset.Ico 1 n := fun ℓ hℓ ↦
      Finset.mem_Ico.mpr ⟨Nat.div_pos (Nat.le_of_not_lt (Finset.mem_filter.mp hℓ).2) hm,
        lt_of_le_of_lt (Nat.div_le_self ℓ.val m) ℓ.isLt⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc (∑ q ∈ Finset.Ico 1 n, ∑ ℓ ∈ S_tail.filter (fun ℓ : Fin n ↦ ℓ.val / m = q),
            hH.eigenvalues₀ (e ℓ))
        ≤ ∑ q ∈ Finset.Ico 1 n, (m : ℝ) * min (1 : ℝ) (α / (q : ℝ) ^ (2 * m)) := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          set F_q := S_tail.filter (fun ℓ : Fin n ↦ ℓ.val / m = q)
          have hFq_card := card_div_fiber_le hm F_q q fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
          have hpt : ∀ ℓ ∈ F_q, hH.eigenvalues₀ (e ℓ) ≤ min (1 : ℝ) (α / (q : ℝ) ^ (2 * m)) :=
            fun ℓ hℓ ↦ by
              have hmem := Finset.mem_filter.mp hℓ
              have he_val : ((e ℓ : Fin (Fintype.card (Fin n))) : ℕ) = ℓ.val := rfl
              have hdec := influenceMatrix_eigenvalues0_le hab hm hm_le hn2 hmono ht hB hlam (e ℓ)
                (by rw [he_val]; exact Nat.le_of_not_lt (Finset.mem_filter.mp hmem.1).2)
              rwa [he_val, hmem.2, ← div_div] at hdec
          refine (Finset.sum_le_sum hpt).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFq_card)
            (le_min zero_le_one (div_nonneg hα_pos.le (by positivity)))
      _ ≤ (m : ℝ) * ((1 + 2 ^ (2 * m - 1)) * α ^ (1 / (2 * (m : ℝ)))) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Ico_min_one_div_pow_le hm hα_pos n)
            (Nat.cast_nonneg m)
  dsimp only [α, splineSpecConst] at htail; linarith

include hn2 hB in
/-- Power-law form of `influenceMatrix_trace_le` in terms of `splineTraceConst`:
$\mathrm{tr}\,A(\lambda) \le m + C_{\mathrm{tr}}(a, b, m, B)\,\lambda^{-1 / (2m)}$. -/
theorem influenceMatrix_trace_le_rpow_neg :
    Matrix.trace (influenceMatrix hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam) ≤
      (m : ℝ) + splineTraceConst a b m B * lam ^ (-(1 / (2 * (m : ℝ)))) := by
  have hcs_pos := splineSpecConst_pos hab m
    (le_trans zero_le_one (one_le_of_knotDelta_ratio_le hn2 hmono hB))
  refine (influenceMatrix_trace_le hab hm hm_le hn2 hmono ht hB hlam).trans_eq ?_
  unfold splineTraceConst splineSpecConst
  rw [div_eq_mul_inv, Real.mul_rpow (by unfold splineSpecConst at hcs_pos; exact hcs_pos.le)
    (inv_nonneg.mpr hlam.le), Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]; ring

end SpectrumBounds

/-! ### 3. Utreras (1988) Stochastic Variance Bounds and Ragozin--Utreras MISE Bound -/

/-- Utreras $L^2$ ($j = 0$) cardinal-basis prefactor
$C_{0}(a, b, m, B) = P_m(B)(2 B (b - a)) + D_m (2 B (b - a))^{2m}$. -/
def utrerasZeroConst (a b : ℝ) (m : ℕ) (B : ℝ) : ℝ :=
  ragozinP m B * (2 * B * (b - a)) + ragozinD m * (2 * B * (b - a)) ^ (2 * m)

theorem utrerasZeroConst_def (a b : ℝ) (m : ℕ) (B : ℝ) :
    utrerasZeroConst a b m B =
      ragozinP m B * (2 * B * (b - a)) + ragozinD m * (2 * B * (b - a)) ^ (2 * m) := by rfl

/-- Strict positivity of `utrerasZeroConst a b m B` whenever `a < b` and `0 < B`. -/
theorem utrerasZeroConst_pos {a b : ℝ} (hab : a < b) (m : ℕ) {B : ℝ} (hB : 0 < B) :
    0 < utrerasZeroConst a b m B := by
  unfold utrerasZeroConst
  have hba : 0 < 2 * B * (b - a) := mul_pos (by positivity) (sub_pos.mpr hab)
  linarith [mul_nonneg (ragozinP_nonneg m B) hba.le, mul_pos (ragozinD_pos m) (pow_pos hba (2 * m))]

/-- Leading asymptotic Utreras variance prefactor $\tilde{w}(a, b, m, j, B)$. -/
def utrerasWTilde (a b : ℝ) (m j : ℕ) (B : ℝ) : ℝ :=
  max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * splineTraceConst a b m B

theorem utrerasWTilde_def (a b : ℝ) (m j : ℕ) (B : ℝ) : utrerasWTilde a b m j B =
    max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * splineTraceConst a b m B := by rfl

/-- Strict positivity of `utrerasWTilde` whenever `a < b`, `1 ≤ m`, and `0 < B`. -/
theorem utrerasWTilde_pos {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {B : ℝ}
    (hB : 0 < B) : 0 < utrerasWTilde a b m j B := by
  unfold utrerasWTilde
  have : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB]
  have := splineTraceConst_pos hab hm hB.le; positivity

/-- Global Utreras upper-cutoff prefactor $w(a, b, m, j, B)$. -/
def utrerasW (a b : ℝ) (m j : ℕ) (B : ℝ) : ℝ :=
  max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) *
    ((m : ℝ) + ((b - a)⁻¹) ^ (2 * j) * ((m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹))

theorem utrerasW_def (a b : ℝ) (m j : ℕ) (B : ℝ) :
    utrerasW a b m j B = max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) *
      ((m : ℝ) + ((b - a)⁻¹) ^ (2 * j) * ((m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹)) := by rfl

/-- Strict positivity of `utrerasW` whenever `a < b`, `1 ≤ m`, and `0 < B`. -/
theorem utrerasW_pos {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {B : ℝ}
    (hB : 0 < B) : 0 < utrerasW a b m j B := by
  unfold utrerasW; have := sub_pos.mpr hab; have := splineTraceConst_pos hab hm hB.le
  have : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB]
  positivity

/-- Cutoff-free Utreras variance prefactor $C_{\mathrm{Utr}}(a, b, m, j, B)$. -/
def utrerasConst (a b : ℝ) (m j : ℕ) (B : ℝ) : ℝ := utrerasW a b m j B + utrerasWTilde a b m j B

theorem utrerasConst_def (a b : ℝ) (m j : ℕ) (B : ℝ) :
    utrerasConst a b m j B = utrerasW a b m j B + utrerasWTilde a b m j B := by rfl

/-- Strict positivity of `utrerasConst` whenever `a < b`, `1 ≤ m`, and `0 < B`. -/
theorem utrerasConst_pos {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {B : ℝ}
    (hB : 0 < B) : 0 < utrerasConst a b m j B :=
  add_pos (utrerasW_pos hab hm j hB) (utrerasWTilde_pos hab hm j hB)

/-- Cutoff-dependent Utreras variance prefactor $Q(a, b, m, j, B, \lambda_0)$ for
$0 < \lambda \le \lambda_0$. -/
def utrerasQ (a b : ℝ) (m j : ℕ) (B lam₀ : ℝ) : ℝ :=
  utrerasW a b m j B *
    max (lam₀ ^ (1 / (2 * (m : ℝ)))) (lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) +
    utrerasWTilde a b m j B

theorem utrerasQ_def (a b : ℝ) (m j : ℕ) (B lam₀ : ℝ) :
    utrerasQ a b m j B lam₀ = utrerasW a b m j B *
      max (lam₀ ^ (1 / (2 * (m : ℝ)))) (lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) +
      utrerasWTilde a b m j B := by rfl

/-- Strict positivity of `utrerasQ` whenever `a < b`, `1 ≤ m`, `0 < B`, and `0 < lam₀`. -/
theorem utrerasQ_pos {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {B lam₀ : ℝ}
    (hB : 0 < B) (hlam₀ : 0 < lam₀) : 0 < utrerasQ a b m j B lam₀ := by
  unfold utrerasQ; have := utrerasW_pos hab hm j hB; have := utrerasWTilde_pos hab hm j hB
  have : 0 < max (lam₀ ^ (1 / (2 * (m : ℝ)))) (lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hlam₀ _) (le_max_left _ _)
  positivity

/-- At $j = 0$, `utrerasQ` simplifies to $w \lambda_0^{1 / (2m)} + \tilde{w}$. -/
@[simp, grind =] theorem utrerasQ_zero (a b : ℝ) (m : ℕ) (B lam₀ : ℝ) :
    utrerasQ a b m 0 B lam₀ =
      utrerasW a b m 0 B * lam₀ ^ (1 / (2 * (m : ℝ))) + utrerasWTilde a b m 0 B := by
  unfold utrerasQ; simp

/-- For $0 < \lambda_0 \le 1$, `utrerasQ` simplifies to $w \lambda_0^{1 / (2m)} + \tilde{w}$. -/
theorem utrerasQ_of_le_one (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (B : ℝ) {lam₀ : ℝ}
    (hlam₀_pos : 0 < lam₀) (hlam₀_le : lam₀ ≤ 1) : utrerasQ a b m j B lam₀ =
      utrerasW a b m j B * lam₀ ^ (1 / (2 * (m : ℝ))) + utrerasWTilde a b m j B := by
  unfold utrerasQ
  have hexp : 1 / (2 * (m : ℝ)) ≤ (2 * (j : ℝ) + 1) / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge hlam₀_pos hlam₀_le hexp)]

private lemma mul_m_le_utrerasW {a b B : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m) (j : ℕ)
    (hB : 0 < B) :
    max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * (m : ℝ) ≤ utrerasW a b m j B := by
  unfold utrerasW; have := sub_pos.mpr hab; have := splineTraceConst_pos hab hm hB.le
  have : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB]
  have : 0 ≤ max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) *
      (((b - a)⁻¹) ^ (2 * j) * ((m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹)) := by positivity
  linarith

private lemma large_term_le_utrerasW {a b B : ℝ} (hab : a < b) (m j : ℕ) (hB : 0 < B) :
    max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * ((b - a)⁻¹) ^ (2 * j) *
      ((m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹) ≤ utrerasW a b m j B := by
  unfold utrerasW
  have : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB]
  have : 0 ≤ max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * (m : ℝ) := by positivity
  linarith

section UtrerasBounds
variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
  {a b B : ℝ} {m n : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n) (hn2 : 2 ≤ n)
  {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b)
  (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) {lam : ℝ} (hlam : 0 < lam)

include hn2 hB in
/-- Cardinal-basis $L^2$ ($j = 0$) sum bound via $\mathrm{tr}\,A(\lambda)$ under the mesh density
condition $1 \le n \lambda^{1 / (2m)}$. -/
theorem sum_derivL2Sq_zero_basis_le_trace (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ)))) :
    (∑ r : Fin n, derivL2Sq 0
        (smoothingSplineHmLinear hab.le hm t ht
          (distinctKnots_of_strictMono hm_le hmono) hlam (Pi.single r (1 : ℝ)))) ≤
      (utrerasZeroConst a b m B / (n : ℝ)) *
        Matrix.trace (influenceMatrix hab.le hm t ht
          (distinctKnots_of_strictMono hm_le hmono) hlam) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hm_pos : 0 < (m : ℝ) := by positivity
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set S_op := smoothingSplineHmLinear (E := ℝ) hab.le hm t ht hdist hlam
  set trA := Matrix.trace (influenceMatrix hab.le hm t ht hdist hlam)
  have htr_nn : 0 ≤ trA :=
    Finset.sum_nonneg fun _ _ ↦ (posSemidef_influenceMatrix hab.le hm t ht hdist hlam).diag_nonneg
  have hdmax := knotDeltaMax_le_of_ratio_le hab hn2 hmono ht hB
  have hdmax_pos := knotDeltaMax_pos hab t
  have hn_dmax : (n : ℝ) * knotDeltaMax a b t ≤ 2 * B * (b - a) := by
    have h1 := mul_le_mul_of_nonneg_left hdmax hn_pos.le; rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
  have hn_pow_lam : 1 ≤ (n : ℝ) ^ (2 * m) * lam := by
    have hp := one_le_pow₀ (n := 2 * m) hdens
    rwa [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le,
      show (1 / (2 * (m : ℝ))) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp [hm_pos.ne'],
      Real.rpow_one] at hp
  have hdmax_pow_div : knotDeltaMax a b t ^ (2 * m) * (1 / ((n : ℝ) * lam)) ≤
      (2 * B * (b - a)) ^ (2 * m) / (n : ℝ) := by
    have hp1 : knotDeltaMax a b t ^ (2 * m) ≤ (2 * B * (b - a)) ^ (2 * m) / (n : ℝ) ^ (2 * m) :=
      (pow_le_pow_left₀ hdmax_pos.le hdmax _).trans_eq (div_pow _ _ _)
    have hp2 : 1 / ((n : ℝ) ^ (2 * m) * (n : ℝ) * lam) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le hn_pos <| by
        nlinarith [mul_le_mul_of_nonneg_right hn_pow_lam hn_pos.le]
    refine (mul_le_mul_of_nonneg_right hp1 (by positivity)).trans ?_
    rw [show ((2 * B * (b - a)) ^ (2 * m) / (n : ℝ) ^ (2 * m)) * (1 / ((n : ℝ) * lam)) =
      (2 * B * (b - a)) ^ (2 * m) * (1 / ((n : ℝ) ^ (2 * m) * (n : ℝ) * lam)) by ring]
    exact (mul_le_mul_of_nonneg_left hp2 (by have := sub_pos.mpr hab; positivity)).trans_eq
      (by ring)
  have hP_le := ragozinP_mono m (div_nonneg hdmax_pos.le (knotDeltaMin_pos hn2 hmono).le) hB
  have hsum_rag : (∑ r : Fin n, derivL2Sq 0 (S_op (Pi.single r (1 : ℝ)))) ≤
      ragozinP m (knotDeltaMax a b t / knotDeltaMin t) * ((n : ℝ) * knotDeltaMax a b t) *
        ((1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n, ((S_op (Pi.single r (1 : ℝ))).eval (t i)) ^ 2) +
      ragozinD m * knotDeltaMax a b t ^ (2 * m) *
        ∑ r : Fin n, derivL2Sq m (S_op (Pi.single r (1 : ℝ))) :=
    (Finset.sum_le_sum fun r _ ↦
      derivL2Sq_zero_le_ragozin hab hm hm_le hmono ht (S_op (Pi.single r (1 : ℝ)))).trans_eq <| by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hterm1 : ragozinP m (knotDeltaMax a b t / knotDeltaMin t) * ((n : ℝ) * knotDeltaMax a b t) *
        ((1 / (n : ℝ)) * ∑ r : Fin n, ∑ i : Fin n, ((S_op (Pi.single r (1 : ℝ))).eval (t i)) ^ 2) ≤
      (ragozinP m B * (2 * B * (b - a)) / (n : ℝ)) * trA := by
    refine (mul_le_mul (mul_le_mul hP_le hn_dmax (by positivity) (ragozinP_nonneg m B))
      (mul_le_mul_of_nonneg_left (sum_eval_sq_basis_le_trace hab.le hm t ht hdist hlam)
        (by positivity))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (ragozinP_nonneg m B) ?_)).trans_eq (by ring)
    have := sub_pos.mpr hab; positivity
  have hterm2 : ragozinD m * knotDeltaMax a b t ^ (2 * m) *
        (∑ r : Fin n, derivL2Sq m (S_op (Pi.single r (1 : ℝ)))) ≤
      (ragozinD m * (2 * B * (b - a)) ^ (2 * m) / (n : ℝ)) * trA :=
    ((mul_le_mul_of_nonneg_left (sum_derivL2Sq_top_basis_le_trace hab.le hm t ht hdist hlam)
      (mul_nonneg (ragozinD_pos m).le (pow_nonneg hdmax_pos.le _))).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdmax_pow_div (ragozinD_pos m).le) htr_nn).trans_eq (by ring))
  exact hsum_rag.trans ((add_le_add hterm1 hterm2).trans_eq (by unfold utrerasZeroConst; ring))

include hn2 hB in
private lemma sum_derivL2Sq_basis_le_of_scale {j : ℕ} (hj : j ≤ m)
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ)))) {ℓ : ℝ} (hℓ_pos : 0 < ℓ)
    (hℓ_le : ℓ ≤ b - a) :
    (∑ r : Fin n, derivL2Sq j
        (smoothingSplineHmLinear hab.le hm t ht
          (distinctKnots_of_strictMono hm_le hmono) hlam (Pi.single r (1 : ℝ)))) ≤
      (max 1 (interpConst m j) / (n : ℝ)) *
        (utrerasZeroConst a b m B * (ℓ⁻¹) ^ (2 * j) + ℓ ^ (2 * (m - j)) * (1 / lam)) *
        Matrix.trace (influenceMatrix hab.le hm t ht
          (distinctKnots_of_strictMono hm_le hmono) hlam) := by
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set S_op := smoothingSplineHmLinear (E := ℝ) hab.le hm t ht hdist hlam
  set trA := Matrix.trace (influenceMatrix hab.le hm t ht hdist hlam)
  have hM_pos : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hgn : (∑ r : Fin n, derivL2Sq j (S_op (Pi.single r (1 : ℝ)))) ≤
      max 1 (interpConst m j) *
        ((ℓ⁻¹) ^ (2 * j) * (∑ r : Fin n, derivL2Sq 0 (S_op (Pi.single r (1 : ℝ)))) +
          ℓ ^ (2 * (m - j)) * ∑ r : Fin n, derivL2Sq m (S_op (Pi.single r (1 : ℝ)))) :=
    (Finset.sum_le_sum fun r _ ↦
      derivL2Sq_interp_le hab hj hℓ_pos hℓ_le (S_op (Pi.single r (1 : ℝ)))).trans <|
      (by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] :
        _ = interpConst m j * _).trans_le <|
        mul_le_mul_of_nonneg_right (le_max_right 1 _)
          (add_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hℓ_pos.le) _)
              (Finset.sum_nonneg fun _ _ ↦ derivL2Sq_nonneg 0 _))
            (mul_nonneg (pow_nonneg hℓ_pos.le _)
              (Finset.sum_nonneg fun _ _ ↦ derivL2Sq_nonneg m _)))
  refine hgn.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left
      (sum_derivL2Sq_zero_basis_le_trace hab hm hm_le hn2 hmono ht hB hlam hdens)
      (pow_nonneg (inv_nonneg.mpr hℓ_pos.le) _))
    (mul_le_mul_of_nonneg_left (sum_derivL2Sq_top_basis_le_trace hab.le hm t ht hdist hlam)
      (pow_nonneg hℓ_pos.le _))) hM_pos.le).trans_eq (by ring))

include hn2 hB in
private lemma sum_derivL2Sq_basis_small_lam_core {j : ℕ} (hj : j ≤ m)
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ)))) (hsmall : lam ≤ (b - a) ^ (2 * m)) :
    (∑ r : Fin n, derivL2Sq j
        (smoothingSplineHmLinear hab.le hm t ht
          (distinctKnots_of_strictMono hm_le hmono) hlam (Pi.single r (1 : ℝ)))) ≤
      (max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) / (n : ℝ)) *
        lam ^ (-((j : ℝ) / (m : ℝ))) *
        ((m : ℝ) + splineTraceConst a b m B * lam ^ (-(1 / (2 * (m : ℝ))))) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hm_pos : 0 < (m : ℝ) := by positivity
  set ℓ := lam ^ (1 / (2 * (m : ℝ))); have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hlam _
  have hℓ_le : ℓ ≤ b - a := (Real.rpow_le_rpow hlam.le hsmall (by positivity)).trans_eq <| by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hba_pos.le,
      show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp [hm_pos.ne'],
      Real.rpow_one]
  have hpow1 : (ℓ⁻¹) ^ (2 * j) = lam ^ (-((j : ℝ) / (m : ℝ))) := by
    dsimp only [ℓ]; rw [← Real.rpow_neg hlam.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1; push_cast; field_simp [hm_pos.ne']
  have hpow2 : ℓ ^ (2 * (m - j)) * (1 / lam) = lam ^ (-((j : ℝ) / (m : ℝ))) := by
    have h1 : ℓ ^ (2 * (m - j)) = lam ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) := by
      dsimp only [ℓ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
      congr 1; push_cast; field_simp [hm_pos.ne']
    rw [h1, one_div, ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1; rw [Nat.cast_sub hj]; field_simp [hm_pos.ne']; ring
  have hsc := sum_derivL2Sq_basis_le_of_scale hab hm hm_le hn2 hmono ht hB hlam hj hdens
    hℓ_pos hℓ_le
  rw [hpow1, hpow2, show (max 1 (interpConst m j) / (n : ℝ)) *
      (utrerasZeroConst a b m B * lam ^ (-((j : ℝ) / (m : ℝ))) + lam ^ (-((j : ℝ) / (m : ℝ)))) =
    (max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) / (n : ℝ)) *
      lam ^ (-((j : ℝ) / (m : ℝ))) by ring] at hsc
  have hM_pos : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC0_pos : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB_pos]
  exact hsc.trans (mul_le_mul_of_nonneg_left
    (influenceMatrix_trace_le_rpow_neg hab hm hm_le hn2 hmono ht hB hlam)
    (mul_nonneg (div_nonneg (mul_nonneg hM_pos.le hC0_pos.le) (Nat.cast_nonneg n))
      (Real.rpow_nonneg hlam.le _)))

include hn2 hB in
private lemma sum_derivL2Sq_basis_large_lam_core {j : ℕ} (hj : j ≤ m)
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ)))) (hlarge : (b - a) ^ (2 * m) < lam) :
    (∑ r : Fin n, derivL2Sq j
        (smoothingSplineHmLinear hab.le hm t ht
          (distinctKnots_of_strictMono hm_le hmono) hlam (Pi.single r (1 : ℝ)))) ≤
      (max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * ((b - a)⁻¹) ^ (2 * j) *
        ((m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹)) / (n : ℝ) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hm_pos : 0 < (m : ℝ) := by positivity
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set trA := Matrix.trace (influenceMatrix hab.le hm t ht hdist hlam)
  have htr_nn : 0 ≤ trA :=
    Finset.sum_nonneg fun _ _ ↦ (posSemidef_influenceMatrix hab.le hm t ht hdist hlam).diag_nonneg
  have hsc := sum_derivL2Sq_basis_le_of_scale hab hm hm_le hn2 hmono ht hB hlam hj hdens
    hba_pos le_rfl
  have hlam_inv : (b - a) ^ (2 * (m - j)) * (1 / lam) ≤ ((b - a)⁻¹) ^ (2 * j) := by
    have h1 : 1 / lam ≤ ((b - a)⁻¹) ^ (2 * m) := by
      rw [one_div, inv_pow]; exact inv_anti₀ (pow_pos hba_pos _) hlarge.le
    refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hba_pos.le _)).trans_eq ?_
    rw [show 2 * m = 2 * (m - j) + 2 * j by omega, pow_add, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hba_pos.ne', one_pow, one_mul]
  have htr_const : trA ≤ (m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹ := by
    have hba_lt : b - a ≤ lam ^ (1 / (2 * (m : ℝ))) := by
      have h1 := Real.rpow_le_rpow (pow_pos hba_pos (2 * m)).le hlarge.le
        (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hba_pos.le,
        show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp [hm_pos.ne'],
        Real.rpow_one] at h1
    exact (influenceMatrix_trace_le_rpow_neg hab hm hm_le hn2 hmono ht hB hlam).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by rw [Real.rpow_neg hlam.le]; exact inv_anti₀ hba_pos hba_lt)
        (splineTraceConst_pos hab hm hB_pos.le).le))
  have hM_pos : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC0_pos : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB_pos]
  refine (hsc.trans ?_).trans ((mul_le_mul_of_nonneg_left htr_const
    (div_nonneg (mul_nonneg (mul_nonneg hM_pos.le hC0_pos.le)
      (pow_nonneg (inv_nonneg.mpr hba_pos.le) (2 * j))) (Nat.cast_nonneg n))).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hlam_inv) (div_nonneg hM_pos.le (Nat.cast_nonneg n))) htr_nn).trans_eq
    (by ring)

include hn2 hB in
/-- **Cutoff-free Utreras (1988) smoothing-spline derivative variance bound**: for all
$0 \le j \le m$ and $\lambda > 0$ with $1 \le n \lambda^{1 / (2m)}$, the expected squared $L^2$
norm of the $j$-th derivative of the pure-noise spline is bounded by
$(C_{\mathrm{Utr}} \sigma_0^2 / n)(1 + \lambda^{-(2j + 1) / (2m)})$. -/
theorem utreras_variance_bound_unconditional {j : ℕ} (hj : j ≤ m) {σ₀ : ℝ}
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ))))
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam (ε ω)) ∂ℙ) ≤
      (utrerasConst a b m j B * σ₀ ^ 2 / (n : ℝ)) *
        (1 + lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ))))) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hm_pos : 0 < (m : ℝ) := by positivity
  set hdist := distinctKnots_of_strictMono hm_le hmono
  have hvar := smoothingSpline_variance_le_sum_basis ℙ hab.le hm t ht hdist hlam j
    hε_mem hε_var hε_uncorr
  suffices hsum : (∑ i : Fin n, derivL2Sq j
        (smoothingSplineHmLinear hab.le hm t ht hdist hlam (Pi.single i (1 : ℝ)))) ≤
      (utrerasConst a b m j B / (n : ℝ)) *
        (1 + lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ))))) from
    hvar.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg σ₀)).trans_eq (by ring))
  by_cases hsmall : lam ≤ (b - a) ^ (2 * m)
  · have hcore := sum_derivL2Sq_basis_small_lam_core hab hm hm_le hn2 hmono ht hB hlam hj
      hdens hsmall
    have hexp_add : lam ^ (-((j : ℝ) / (m : ℝ))) * lam ^ (-(1 / (2 * (m : ℝ)))) =
        lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
      rw [← Real.rpow_add hlam]; congr 1; field_simp [hm_pos.ne']; ring
    set E := lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ))))
    have hrpow_sub : lam ^ (-((j : ℝ) / (m : ℝ))) ≤ 1 + E := by
      by_cases hlam1 : lam ≤ 1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by
          rw [neg_le_neg_iff, div_le_div_iff₀ hm_pos (by positivity)]; linarith :
          -((2 * (j : ℝ) + 1) / (2 * (m : ℝ))) ≤ -((j : ℝ) / (m : ℝ)))]
      · linarith [Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge hlam1)
          (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg j) hm_pos.le)), Real.rpow_nonneg hlam.le
          (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ))))]
    have hexp : (max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) / (n : ℝ)) *
          lam ^ (-((j : ℝ) / (m : ℝ))) *
          ((m : ℝ) + splineTraceConst a b m B * lam ^ (-(1 / (2 * (m : ℝ))))) =
        ((max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * (m : ℝ)) / (n : ℝ)) *
          lam ^ (-((j : ℝ) / (m : ℝ))) + (utrerasWTilde a b m j B / (n : ℝ)) * E := by
      dsimp only [E] at hexp_add ⊢; rw [← hexp_add]; unfold utrerasWTilde; ring
    rw [hexp] at hcore; refine hcore.trans ?_; unfold utrerasConst
    have h1 := mul_le_mul (div_le_div_of_nonneg_right (mul_m_le_utrerasW hab hm j hB_pos) hn_pos.le)
      hrpow_sub (Real.rpow_nonneg hlam.le _)
      (div_nonneg (utrerasW_pos hab hm j hB_pos).le hn_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : E ≤ 1 + E)
      (div_nonneg (utrerasWTilde_pos hab hm j hB_pos).le hn_pos.le)
    linarith [show ((utrerasW a b m j B + utrerasWTilde a b m j B) / (n : ℝ)) * (1 + E) =
      (utrerasW a b m j B / (n : ℝ)) * (1 + E) +
        (utrerasWTilde a b m j B / (n : ℝ)) * (1 + E) by ring]
  · refine (sum_derivL2Sq_basis_large_lam_core hab hm hm_le hn2 hmono ht hB hlam hj
      hdens (lt_of_not_ge hsmall)).trans ?_
    have hc_le : max 1 (interpConst m j) * (utrerasZeroConst a b m B + 1) * ((b - a)⁻¹) ^ (2 * j) *
        ((m : ℝ) + splineTraceConst a b m B * (b - a)⁻¹) ≤ utrerasConst a b m j B := by
      unfold utrerasConst
      linarith [large_term_le_utrerasW hab m j hB_pos, utrerasWTilde_pos hab hm j hB_pos]
    exact (div_le_div_of_nonneg_right hc_le hn_pos.le).trans <| by
      simpa using mul_le_mul_of_nonneg_left
        (by linarith [Real.rpow_nonneg hlam.le (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ))))] :
          (1 : ℝ) ≤ 1 + lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))))
        (div_nonneg (utrerasConst_pos hab hm j hB_pos).le hn_pos.le)

include hn2 hB in
/-- **Small-smoothing Utreras (1988) variance bound** ($0 < \lambda \le \min(\lambda_0,
(b - a)^{2m})$) with exact $\lambda_0^{1 / (2m)}$ upper-cutoff growth across all $0 \le j \le m$. -/
theorem utreras_variance_bound_small_lam {j : ℕ} (hj : j ≤ m) {lam₀ σ₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hle₀ : lam ≤ lam₀) (hsmall : lam ≤ (b - a) ^ (2 * m))
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ))))
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam (ε ω)) ∂ℙ) ≤
      ((utrerasW a b m j B * lam₀ ^ (1 / (2 * (m : ℝ))) + utrerasWTilde a b m j B) *
        σ₀ ^ 2 / (n : ℝ)) * lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hm_pos : 0 < (m : ℝ) := by positivity
  set hdist := distinctKnots_of_strictMono hm_le hmono
  have hvar := smoothingSpline_variance_le_sum_basis ℙ hab.le hm t ht hdist hlam j
    hε_mem hε_var hε_uncorr
  have hcore := sum_derivL2Sq_basis_small_lam_core hab hm hm_le hn2 hmono ht hB hlam hj hdens hsmall
  have hratio : 1 ≤ lam₀ ^ (1 / (2 * (m : ℝ))) * lam ^ (-(1 / (2 * (m : ℝ)))) := by
    have h1 := Real.one_le_rpow ((one_le_div hlam).mpr hle₀) (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))
    rwa [div_eq_mul_inv, Real.mul_rpow hlam₀.le (inv_nonneg.mpr hlam.le),
      Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le] at h1
  have hexp_add : lam ^ (-((j : ℝ) / (m : ℝ))) * lam ^ (-(1 / (2 * (m : ℝ)))) =
      lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
    rw [← Real.rpow_add hlam]; congr 1; field_simp [hm_pos.ne']; ring
  have hM_pos : 0 < max 1 (interpConst m j) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC0_pos : 0 < utrerasZeroConst a b m B + 1 := by linarith [utrerasZeroConst_pos hab m hB_pos]
  have hm_le_r : (m : ℝ) ≤ (m : ℝ) * lam₀ ^ (1 / (2 * (m : ℝ))) *
      lam ^ (-(1 / (2 * (m : ℝ)))) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hratio hm_pos.le
  have hsum : (∑ i : Fin n, derivL2Sq j
        (smoothingSplineHmLinear hab.le hm t ht hdist hlam (Pi.single i (1 : ℝ)))) ≤
      ((utrerasW a b m j B * lam₀ ^ (1 / (2 * (m : ℝ))) + utrerasWTilde a b m j B) / (n : ℝ)) *
        lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) :=
    (hcore.trans ((mul_le_mul_of_nonneg_left
      (show (m : ℝ) + splineTraceConst a b m B * lam ^ (-(1 / (2 * (m : ℝ)))) ≤
        ((m : ℝ) * lam₀ ^ (1 / (2 * (m : ℝ))) + splineTraceConst a b m B) *
          lam ^ (-(1 / (2 * (m : ℝ)))) by linarith)
      (mul_nonneg (div_nonneg (mul_nonneg hM_pos.le hC0_pos.le) hn_pos.le)
        (Real.rpow_nonneg hlam.le _))).trans_eq
      (by rw [← hexp_add]; unfold utrerasWTilde; ring))).trans <|
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right (mul_m_le_utrerasW hab hm j hB_pos)
          (Real.rpow_nonneg hlam₀.le _)) le_rfl) hn_pos.le) (Real.rpow_nonneg hlam.le _)
  exact hvar.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg σ₀)).trans_eq (by ring))

include hn2 hB in
/-- **Utreras (1988) smoothing-spline derivative variance bound** valid across all
$0 < \lambda \le \lambda_0$, $0 \le j \le m$, and $1 \le n \lambda^{1 / (2m)}$. -/
theorem utreras_variance_bound {j : ℕ} (hj : j ≤ m) {lam₀ σ₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hle₀ : lam ≤ lam₀)
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ))))
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam (ε ω)) ∂ℙ) ≤
      (utrerasQ a b m j B lam₀ * σ₀ ^ 2 / (n : ℝ)) *
        lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (one_le_of_knotDelta_ratio_le hn2 hmono hB)
  have hn_pos : 0 < (n : ℝ) := by positivity
  set hdist := distinctKnots_of_strictMono hm_le hmono
  by_cases hsmall : lam ≤ (b - a) ^ (2 * m)
  · refine (utreras_variance_bound_small_lam ℙ hab hm hm_le hn2 hmono ht hB hlam hj
      hlam₀ hle₀ hsmall hdens hε_mem hε_var hε_uncorr).trans <| mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ₀)) hn_pos.le)
      (Real.rpow_nonneg hlam.le _)
    unfold utrerasQ
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (utrerasW_pos hab hm j hB_pos).le) le_rfl
  · have hvar := smoothingSpline_variance_le_sum_basis ℙ hab.le hm t ht hdist hlam j
      hε_mem hε_var hε_uncorr
    have hcore := sum_derivL2Sq_basis_large_lam_core hab hm hm_le hn2 hmono ht hB hlam hj
      hdens (lt_of_not_ge hsmall)
    have hratio : 1 ≤ lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (m : ℝ))) *
        lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
      have h1 := Real.one_le_rpow ((one_le_div hlam).mpr hle₀)
        (by positivity : 0 ≤ (2 * (j : ℝ) + 1) / (2 * (m : ℝ)))
      rwa [div_eq_mul_inv, Real.mul_rpow hlam₀.le (inv_nonneg.mpr hlam.le),
        Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le] at h1
    have hW_pos := utrerasW_pos hab hm j hB_pos
    have hsum : (∑ i : Fin n, derivL2Sq j
          (smoothingSplineHmLinear hab.le hm t ht hdist hlam (Pi.single i (1 : ℝ)))) ≤
        (utrerasQ a b m j B lam₀ / (n : ℝ)) * lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
      refine (hcore.trans (div_le_div_of_nonneg_right (large_term_le_utrerasW hab m j hB_pos)
        hn_pos.le)).trans <| ((le_mul_of_one_le_right (div_nonneg hW_pos.le hn_pos.le)
          hratio).trans_eq (by ring : (utrerasW a b m j B / (n : ℝ)) * _ =
            ((utrerasW a b m j B * lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) / (n : ℝ)) *
              lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))))).trans <|
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hn_pos.le)
          (Real.rpow_nonneg hlam.le _)
      unfold utrerasQ
      linarith [utrerasWTilde_pos hab hm j hB_pos,
        mul_le_mul_of_nonneg_left (le_max_right (lam₀ ^ (1 / (2 * (m : ℝ))))
          (lam₀ ^ ((2 * (j : ℝ) + 1) / (2 * (m : ℝ))))) hW_pos.le]
    exact hvar.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg σ₀)).trans_eq (by ring))

include hn2 hB in
/-- **Combined Ragozin--Utreras mean integrated squared error bound** (Ragozin 1983; Utreras 1988;
Wahba 1990) for noisy smoothing-spline $j$-th derivative estimation ($0 \le j \le m$). -/
theorem ragozin_utreras_mise_bound [IsProbabilityMeasure ℙ] {j : ℕ} (hj : j ≤ m)
    {lam₀ σ₀ : ℝ} (hlam₀ : 0 < lam₀) (hle₀ : lam ≤ lam₀)
    (hdens : 1 ≤ (n : ℝ) * lam ^ (1 / (2 * (m : ℝ))))
    (f : IntervalHm a b m ℝ) {ε : Ω → Fin n → ℝ}
    (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_mean : ∀ i : Fin n, ∫ ω, ε ω i ∂ℙ = 0)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (f - smoothingSplineHmLinear hab.le hm t ht
        (distinctKnots_of_strictMono hm_le hmono) hlam
        (fun i ↦ f.eval (t i) + ε ω i)) ∂ℙ) ≤
      ragozinH m j * (1 + ragozinL a b m t lam / (b - a) ^ (2 * m)) ^ ((j : ℝ) / (m : ℝ)) *
        (ragozinL a b m t lam) ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) * derivL2Sq m f +
      (utrerasQ a b m j B lam₀ * σ₀ ^ 2 / (n : ℝ)) *
        lam ^ (-((2 * (j : ℝ) + 1) / (2 * (m : ℝ)))) := by
  set hdist := distinctKnots_of_strictMono hm_le hmono
  rw [smoothingSpline_bias_variance_eq ℙ hab.le hm t ht hdist hlam j f hε_mem hε_mean]
  exact add_le_add (ragozin_error_bound hab hm hm_le hmono ht hlam hj f)
    (utreras_variance_bound ℙ hab hm hm_le hn2 hmono ht hB hlam hj hlam₀ hle₀ hdens
      hε_mem hε_var hε_uncorr)

end UtrerasBounds

/-! ### 4. Polynomial-Nullspace Sharpness of Large-$\lambda_0$ Growth for $j \ge 1$ -/

private lemma derivL2Sq_one_ofPoly_two {a b : ℝ} (hab : a < b) (c : Fin 2 → ℝ) :
    derivL2Sq 1 (IntervalHm.ofPoly a b c) = (b - a) * (c 1) ^ 2 := by
  rw [derivL2Sq_lt (by norm_num : 1 < 2)]
  have hpt : ∀ x ∈ Ioo a b, (IntervalHm.ofPoly a b c).derivK 1 x = c 1 := fun x hx ↦ by
    rw [(IntervalHm.ofPoly a b c).derivK_pred (by norm_num : 1 ≤ 2) x]
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc a x →
        ((IntervalHm.ofPoly a b c).derivM : ℝ → ℝ) s = 0 := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hx.1.le]
      exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2.le)
        (Lp.coeFn_zero ℝ 2 _)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero, add_zero]; rfl
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by rw [hpt x hx]),
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le]

private lemma integral_fin4_uniform (g : Fin 4 → ℝ) :
    (∫ ω : Fin 4, g ω ∂((4 : ℝ≥0∞)⁻¹ • Measure.count)) = (g 0 + g 1 + g 2 + g 3) / 4 := by
  rw [MeasureTheory.integral_smul_measure, integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]; ring

/-- **Sharpness of the $\lambda_0^{(2j + 1) / (2m)}$ large-smoothing exponent in `utrerasQ`**:
on $[a, b] = [-1, 1]$ with $m = 2$, $n = 2$, $j = 1$, strictly increasing knots $t = (-1/2, 1/2)$
with mesh-gap ratio $\Delta_{\max} / \Delta_{\min} \le B$ ($1 \le B$), and zero-mean unit-variance
uncorrelated noise, the pure-noise variance equals $4$ for all $\lambda > 0$, refuting any
subcritical bound $((w \lambda_0^{1 / 4} + \tilde{w}) \sigma_0^2 / n)\,\lambda^{-3 / 4}$ across all
$\lambda_0 > 0$. -/
theorem not_utreras_subcritical_lam0_growth :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ℙ : Measure Ω) (_ : IsProbabilityMeasure ℙ)
      (t : Fin 2 → ℝ) (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 1)
      (B : ℝ) (ε : Ω → Fin 2 → ℝ),
      1 ≤ B ∧ knotDeltaMax (-1) 1 t / knotDeltaMin t ≤ B ∧
      (∀ i : Fin 2, MemLp (fun ω ↦ ε ω i) 2 ℙ) ∧
      (∀ i : Fin 2, ∫ ω, ε ω i ∂ℙ = 0) ∧
      (∀ i : Fin 2, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ (1 : ℝ) ^ 2) ∧
      (∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) ∧
      (∀ {lam : ℝ} (hlam : 0 < lam),
        ∫ ω, derivL2Sq 1 (smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : 1 ≤ 2)
            t ht (distinctKnots_of_strictMono le_rfl hmono) hlam (ε ω)) ∂ℙ = 4) ∧
      ¬∃ w wTilde : ℝ, ∀ {lam₀ lam : ℝ}, 0 < lam₀ → ∀ (hlam : 0 < lam), lam ≤ lam₀ →
        1 ≤ (2 : ℝ) * lam ^ (1 / (2 * (2 : ℝ))) →
        (∫ ω, derivL2Sq 1 (smoothingSplineHmLinear (by norm_num : (-1 : ℝ) ≤ 1)
            (by norm_num : 1 ≤ 2) t ht (distinctKnots_of_strictMono le_rfl hmono) hlam
            (ε ω)) ∂ℙ) ≤
          ((w * lam₀ ^ (1 / (2 * (2 : ℝ))) + wTilde) * (1 : ℝ) ^ 2 / (2 : ℝ)) *
            lam ^ (-((2 * (1 : ℝ) + 1) / (2 * (2 : ℝ)))) := by
  have hab1 : (-1 : ℝ) ≤ 1 := by norm_num
  have hm2 : 1 ≤ 2 := by norm_num
  let ℙ : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure ℙ := ⟨by
    simp only [ℙ, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let t : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
  have hmono : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢; norm_num
  have ht : ∀ i : Fin 2, t i ∈ Icc (-1 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [t] <;> norm_num
  let B : ℝ := knotDeltaMax (-1) 1 t / knotDeltaMin t
  have hB1 : 1 ≤ B := one_le_of_knotDelta_ratio_le le_rfl hmono le_rfl
  let ε : Fin 4 → Fin 2 → ℝ := fun ω i ↦
    match ω, i with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1
    | 2, 0 => -1 | 2, 1 => 1 | 3, 0 => -1 | 3, 1 => -1
  have hε_mem : ∀ i : Fin 2, MemLp (fun ω ↦ ε ω i) 2 ℙ := fun i ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by fin_cases ω <;> fin_cases i <;> simp [ε])
  have hε_mean : ∀ i : Fin 2, ∫ ω, ε ω i ∂ℙ = 0 := fun i ↦ by
    rw [integral_fin4_uniform]; fin_cases i <;> norm_num [ε]
  have hε_var_eq : ∀ i : Fin 2, ∫ ω, (ε ω i) ^ 2 ∂ℙ = 1 := fun i ↦ by
    rw [integral_fin4_uniform]; fin_cases i <;> norm_num [ε]
  have hε_uncorr : ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0 := fun i₁ i₂ hne ↦ by
    rw [integral_fin4_uniform]
    fin_cases i₁ <;> fin_cases i₂ <;> first | exact False.elim (hne rfl) | norm_num [ε]
  have hvar_four : ∀ {lam : ℝ} (hlam : 0 < lam),
      (∫ ω, derivL2Sq 1 (smoothingSplineHmLinear hab1 hm2 t ht
          (distinctKnots_of_strictMono le_rfl hmono) hlam (ε ω)) ∂ℙ) = 4 := fun {lam} hlam ↦ by
    rw [smoothingSpline_variance_eq_sum_basis ℙ hab1 hm2 t ht
      (distinctKnots_of_strictMono le_rfl hmono) hlam 1 hε_mem hε_uncorr, Fin.sum_univ_two,
      hε_var_eq 0, hε_var_eq 1, one_mul, one_mul]
    have hbasis : ∀ y : Fin 2 → ℝ, smoothingSplineHmLinear hab1 hm2 t ht
          (distinctKnots_of_strictMono le_rfl hmono) hlam y =
        IntervalHm.ofPoly (-1) 1 ![(y 0 + y 1) / 2 - (y 1 - y 0), y 1 - y 0] := fun y ↦ by
      let c : Fin 2 → ℝ := ![(y 0 + y 1) / 2 - (y 1 - y 0), y 1 - y 0]
      have hy : y = fun i ↦ ∑ j : Fin 2, ((t i - (-1)) ^ j.val / (j.val.factorial : ℝ)) • c j := by
        ext i; fin_cases i <;> simp [Fin.sum_univ_two, t, c] <;> ring
      conv_lhs => rw [hy]
      exact smoothingSplineHm_ofPoly hab1 hm2 t ht (distinctKnots_of_strictMono le_rfl hmono) hlam c
    rw [hbasis (Pi.single 0 (1 : ℝ)), hbasis (Pi.single 1 (1 : ℝ)),
      derivL2Sq_one_ofPoly_two (by norm_num : (-1 : ℝ) < 1),
      derivL2Sq_one_ofPoly_two (by norm_num : (-1 : ℝ) < 1)]; norm_num
  refine ⟨Fin 4, inferInstance, ℙ, hprob, t, hmono, ht, B, ε, hB1, le_rfl, hε_mem, hε_mean,
    fun i ↦ by rw [hε_var_eq i]; norm_num, hε_uncorr, hvar_four, ?_⟩
  rintro ⟨w, wTilde, hbd⟩
  set M : ℝ := max 1 (|w| + |wTilde| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _; have hM_gt : |w| + |wTilde| + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  set lam₀ : ℝ := M ^ 4; have hlam₀_pos : 0 < lam₀ := pow_pos hM_pos 4
  have hrpow_quarter : lam₀ ^ (1 / (2 * (2 : ℝ))) = M := by
    dsimp only [lam₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
  have hrpow_neg34 : lam₀ ^ (-((2 * (1 : ℝ) + 1) / (2 * (2 : ℝ)))) = 1 / M ^ 3 := by
    dsimp only [lam₀]; rw [← Real.rpow_natCast M 4, ← Real.rpow_mul hM_pos.le]
    rw [show ((4 : ℕ) : ℝ) * (-((2 * (1 : ℝ) + 1) / (2 * (2 : ℝ)))) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hM_pos.le, Real.rpow_natCast, one_div]
  have hinst := hbd hlam₀_pos hlam₀_pos le_rfl (by rw [hrpow_quarter]; linarith)
  rw [hvar_four hlam₀_pos, hrpow_quarter, hrpow_neg34] at hinst
  have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
  have hmul : 8 * M ^ 3 ≤ w * M + wTilde := by
    have h1 := mul_le_mul_of_nonneg_right hinst (by positivity : 0 ≤ 2 * M ^ 3)
    have h2 : ((w * M + wTilde) * (1 : ℝ) ^ 2 / (2 : ℝ)) * (1 / M ^ 3) * (2 * M ^ 3) =
        w * M + wTilde := by field_simp [hM3_pos.ne']
    linarith
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self w) hM_pos.le,
    (le_abs_self wTilde).trans (le_mul_of_one_le_right (abs_nonneg _) hM1),
    show M ^ 2 ≤ M ^ 3 by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg M) hM1]

end SmoothingSpline
