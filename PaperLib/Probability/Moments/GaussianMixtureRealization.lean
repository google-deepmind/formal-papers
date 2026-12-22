module

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.Optimization.SumOfSquares.FlatTruncation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Truncated Hamburger Moment Realizability by Smooth Positive Gaussian Mixtures

Develops the interior realization theory for the truncated univariate Hamburger moment problem up to
even order $2N$ via backward heat deconvolution, Curto--Fialkow flat extension, and finite
Gaussian mixture smoothing (Theorem 9.27 of Schm\"udgen):

1. **Hankel Sylvester criterion and openness**: identification of leading principal submatrices of
   $H_N(s)$ with $H_m(s)$, strict positive definiteness in terms of Hankel determinants
   $\det H_{m+1}(s) > 0$, positivity of $s_0$, stability on $[-\delta, \delta]$ under continuous
   moment perturbations, and necessity for continuous nonnegative densities with a positive point.
2. **Polynomial heat semigroup**: the linear differential operator
   `Polynomial.polyHeatOp v : ℝ[X] →ₗ[ℝ] ℝ[X]` solving Gaussian expectations
   $\int P(x + z)\,d\mathcal{N}(0, w)(z) = (\mathcal{H}_w P)(x)$, its group law
   $\mathcal{H}_u \circ \mathcal{H}_v = \mathcal{H}_{u + v}$, derivative equivariance, and
   continuous backward moment deconvolution.
3. **Univariate flat extension and Gaussian mixture realization**: explicit rank-$(N+1)$ PSD flat
   extension of $H_{N+1}(u) \succ 0$ via Schur complements and Curto--Fialkow atom extraction on
   $\mathbb{R}[X_0] \cong \mathbb{R}[X]$, yielding smooth strictly positive Gaussian mixture
   densities (`TauCeti.Probability.gaussianMixturePDFReal`) and probability measures matching
   $s_0, \dots, s_{2N}$, separated by $N = 2$ Maxwellian, skewed, and Rademacher boundary witnesses.

## Main declarations

- `MeasureTheory.hankelMatrix_leadingPrincipalSubmatrix`,
  `MeasureTheory.posDef_hankelMatrix_iff_forall_det_pos`,
  `MeasureTheory.posDef_hankelMatrix_succ_iff_forall_det_pos`,
  `MeasureTheory.posDef_hankelMatrix_zero_pos`,
  `MeasureTheory.exists_pos_hankelMatrix_posDef_of_continuous`,
  `MeasureTheory.posDef_hankelMatrix_of_continuous_density`.
- `Polynomial.polyHeatOp`, `Polynomial.polyHeatOp_def`, `Polynomial.polyHeatOp_zero_param`,
  `Polynomial.polyHeatOp_C`, `Polynomial.polyHeatOp_X`, `Polynomial.polyHeatOp_natDegree_le`,
  `Polynomial.polyHeatOp_derivative`, `Polynomial.polyHeatOp_add_param`,
  `Polynomial.eval_polyHeatOp_gaussianReal`, `Polynomial.polyHeatOp_gaussianReal_integral`.
- `MeasureTheory.exists_atomic_rep_of_posDef_hankelMatrix`.
- `ProbabilityTheory.exists_smooth_pos_density_of_posDef_hankelMatrix`,
  `ProbabilityTheory.exists_smooth_pos_prob_density_of_forall_hankel_det_pos`,
  `ProbabilityTheory.exists_smooth_pos_gaussianMixtureMeasure_of_posDef_hankelMatrix`,
  `ProbabilityTheory.exists_pos_density_represents_truncated_hamburger_iff_of_continuous`.
- `ProbabilityTheory.truncatedMomentFiveSeq`,
  `ProbabilityTheory.exists_smooth_pos_density_maxwellian_four`,
  `ProbabilityTheory.exists_smooth_pos_density_skewed_four`,
  `ProbabilityTheory.not_exists_continuous_density_rademacher_four`.

## References

* Erica R. Johnson, James A. Rossmanith, Christine Vaughan, *Positivity-Preserving Lax–Wendroff
  Discontinuous Galerkin Schemes for Quadrature-Based Moment-Closure Approximations of Kinetic
  Models*, arXiv:2111.03709 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff NNReal ENNReal Matrix BigOperators Nat Polynomial

section HankelSylvester

namespace MeasureTheory

/-- Every leading `m × m` principal submatrix of `hankelMatrix s N` equals `hankelMatrix s m`. -/
theorem hankelMatrix_leadingPrincipalSubmatrix (s : ℕ → ℝ) {m N : ℕ} (hm : m ≤ N) :
    (hankelMatrix s N).leadingPrincipalSubmatrix hm = hankelMatrix s m := by
  ext i j
  simp [Matrix.leadingPrincipalSubmatrix_apply, hankelMatrix_apply]

/-- Sylvester's criterion for Hankel matrices: `hankelMatrix s N` is positive definite if and only
if `det (hankelMatrix s m) > 0` for all `m ≤ N`. -/
theorem posDef_hankelMatrix_iff_forall_det_pos {s : ℕ → ℝ} {N : ℕ} :
    (hankelMatrix s N).PosDef ↔ ∀ m ≤ N, 0 < (hankelMatrix s m).det := by
  rw [(isHermitian_hankelMatrix s N).posDef_iff_leadingPrincipalMinor_pos]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hmin := h m hm
    rwa [Matrix.leadingPrincipalMinor_def, hankelMatrix_leadingPrincipalSubmatrix s hm] at hmin
  · rw [Matrix.leadingPrincipalMinor_def, hankelMatrix_leadingPrincipalSubmatrix s hm]
    exact h m hm

/-- Sylvester's criterion for order-`N + 1` Hankel matrices: `(hankelMatrix s (N + 1)).PosDef` is
equivalent to strict positivity of all non-empty leading Hankel determinants
`det (hankelMatrix s (m + 1))` for `m ≤ N`. -/
theorem posDef_hankelMatrix_succ_iff_forall_det_pos {s : ℕ → ℝ} {N : ℕ} :
    (hankelMatrix s (N + 1)).PosDef ↔ ∀ m ≤ N, 0 < (hankelMatrix s (m + 1)).det := by
  rw [posDef_hankelMatrix_iff_forall_det_pos]
  refine ⟨fun h m hm ↦ h (m + 1) (Nat.succ_le_succ hm), fun h m hm ↦ ?_⟩
  rcases m with _ | m
  · simp [Matrix.det_isEmpty]
  · exact h m (Nat.le_of_succ_le_succ hm)

/-- Strict positive definiteness of `hankelMatrix s (N + 1)` implies `0 < s 0`. -/
theorem posDef_hankelMatrix_zero_pos {s : ℕ → ℝ} {N : ℕ}
    (hH : (hankelMatrix s (N + 1)).PosDef) : 0 < s 0 := by
  have h1 := (posDef_hankelMatrix_succ_iff_forall_det_pos.mp hH) 0 (Nat.zero_le N)
  rwa [Matrix.det_fin_one, hankelMatrix_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add] at h1

private lemma continuous_det_hankelMatrix {u : ℝ → ℕ → ℝ} {m : ℕ}
    (hu : ∀ k ≤ 2 * m, Continuous fun v ↦ u v k) :
    Continuous fun v ↦ (hankelMatrix (u v) (m + 1)).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [hankelMatrix_apply]
  exact hu ((i : ℕ) + (j : ℕ)) (by omega)

/-- Continuous perturbations preserve strict positive definiteness of `hankelMatrix` on a symmetric
interval `[-δ, δ]` around `0`. -/
theorem exists_pos_hankelMatrix_posDef_of_continuous {u : ℝ → ℕ → ℝ} {N : ℕ}
    (hu : ∀ k ≤ 2 * N, Continuous fun v ↦ u v k)
    (h0 : (hankelMatrix (u 0) (N + 1)).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Set.Icc (-δ) δ, (hankelMatrix (u v) (N + 1)).PosDef := by
  have hopen : IsOpen {v : ℝ | (hankelMatrix (u v) (N + 1)).PosDef} := by
    have heq : {v : ℝ | (hankelMatrix (u v) (N + 1)).PosDef} =
        ⋂ m : Fin (N + 1), (fun v ↦ (hankelMatrix (u v) (m.val + 1)).det) ⁻¹' Set.Ioi 0 := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi,
        posDef_hankelMatrix_succ_iff_forall_det_pos]
      exact ⟨fun hv m ↦ hv m.val (Nat.lt_succ_iff.mp m.isLt),
        fun hv m hm ↦ hv ⟨m, Nat.lt_succ_iff.mpr hm⟩⟩
    rw [heq]
    refine isOpen_iInter_of_finite fun m ↦
      isOpen_Ioi.preimage (continuous_det_hankelMatrix fun k hk ↦ ?_)
    exact hu k (hk.trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp m.isLt)))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε / 2, half_pos hε_pos, fun v hv ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

/-- Any continuous nonnegative density `f` positive at least at one point whose first `2N` moments
are integrable and match `s` induces a strictly positive definite Hankel matrix
`hankelMatrix s (N + 1)`. -/
theorem posDef_hankelMatrix_of_continuous_density {N : ℕ} {s : ℕ → ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) {x₀ : ℝ} (hf_pos : 0 < f x₀)
    (hf_int : ∀ k ≤ 2 * N, Integrable fun x ↦ x ^ k * f x)
    (hf_mom : ∀ k ≤ 2 * N, ∫ x, x ^ k * f x = s k) :
    (hankelMatrix s (N + 1)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_hankelMatrix s (N + 1)) fun c hc ↦ ?_
  let P : ℝ[X] := ∑ j : Fin (N + 1), Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hc
    ext j
    have hj := congrArg (fun q : ℝ[X] ↦ q.coeff (j : ℕ)) hP0
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hj
  have hquad : star c ⬝ᵥ (hankelMatrix s (N + 1)).mulVec c = ∫ x, P.eval x ^ 2 * f x := by
    have hexp : ∀ x : ℝ, P.eval x ^ 2 * f x =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          (c j * c k) * (x ^ ((j : ℕ) + (k : ℕ)) * f x) := fun x ↦ by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
      ring
    have hint_jk : ∀ (j k : Fin (N + 1)),
        Integrable fun x ↦ (c j * c k) * (x ^ ((j : ℕ) + (k : ℕ)) * f x) := fun j k ↦
      (hf_int ((j : ℕ) + (k : ℕ)) (by omega)).const_mul _
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    simp only [star_trivial, dotProduct, Matrix.mulVec, hankelMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hf_mom ((j : ℕ) + (k : ℕ)) (by omega)]
    ring
  rw [hquad]
  have hint_P2f : Integrable fun x ↦ P.eval x ^ 2 * f x := by
    have hP2_eq : ∀ x : ℝ, P.eval x ^ 2 * f x =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          (c j * c k) * (x ^ ((j : ℕ) + (k : ℕ)) * f x) := fun x ↦ by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
      ring
    simp_rw [hP2_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (hf_int ((j : ℕ) + (k : ℕ)) (by omega)).const_mul _
  have hnonneg : ∀ x : ℝ, 0 ≤ P.eval x ^ 2 * f x := fun x ↦ mul_nonneg (sq_nonneg _) (hf_nonneg x)
  have hcont_P2f : Continuous fun x ↦ P.eval x ^ 2 * f x :=
    ((P.continuous.pow 2).mul hf_cont)
  obtain ⟨δ, hδ_pos, hf_ball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf_cont) x₀ hf_pos
  have hroots : ((P.roots.toFinset : Set ℝ)).Finite := Finset.finite_toSet _
  have hsub_inf : (Metric.ball x₀ δ).Infinite :=
    (Set.Ioo_infinite (show x₀ - δ < x₀ + δ by linarith)).mono fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨x₁, hx₁_ball, hx₁_nroot⟩ := (hsub_inf.sdiff hroots).nonempty
  have hP_ne0 : P.eval x₁ ≠ 0 := by
    intro h0
    apply hx₁_nroot
    simpa [Polynomial.mem_roots hP_ne] using h0
  have hx₁_pos : 0 < P.eval x₁ ^ 2 * f x₁ :=
    mul_pos (sq_pos_of_ne_zero hP_ne0) (hf_ball hx₁_ball)
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
    hcont_P2f hint_P2f hnonneg hx₁_pos.ne'

end MeasureTheory

end HankelSylvester

section PolynomialHeatSemigroup

namespace Polynomial

open ProbabilityTheory MeasureTheory

private lemma sum_polyHeatTerm_eq_of_le (v : ℝ) (P : ℝ[X]) {M : ℕ}
    (hM : P.natDegree / 2 ≤ M) :
    ∑ r ∈ Finset.range (M + 1), (v ^ r / (2 ^ r * (r.factorial : ℝ))) • (derivative^[2 * r] P) =
      ∑ r ∈ Finset.range (P.natDegree / 2 + 1),
        (v ^ r / (2 ^ r * (r.factorial : ℝ))) • (derivative^[2 * r] P) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun r _ hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr
  simp [iterate_derivative_eq_zero (p := P) (x := 2 * r) (by omega)]

/-- The polynomial heat semigroup operator
$\mathcal{H}_v(P) = \sum_{r=0}^{\lfloor \deg(P)/2 \rfloor} \frac{v^r}{2^r r!} P^{(2r)}$,
invertible on $\mathbb{R}[X]$ for all $v \in \mathbb{R}$ and realizing Gaussian expectation on
polynomials for $v \ge 0$. -/
noncomputable def polyHeatOp (v : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ∑ r ∈ Finset.range (P.natDegree / 2 + 1),
    (v ^ r / (2 ^ r * (r.factorial : ℝ))) • (derivative^[2 * r] P)
  map_add' P Q := by
    let M : ℕ := max (P.natDegree / 2) (Q.natDegree / 2)
    have hPQ : (P + Q).natDegree / 2 ≤ M := by
      have hdeg := natDegree_add_le P Q
      omega
    rw [← sum_polyHeatTerm_eq_of_le v (P + Q) hPQ,
      ← sum_polyHeatTerm_eq_of_le v P (le_max_left _ _),
      ← sum_polyHeatTerm_eq_of_le v Q (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [smul_add]
  map_smul' c P := by
    have hcP : (c • P).natDegree / 2 ≤ P.natDegree / 2 :=
      Nat.div_le_div_right (natDegree_smul_le c P)
    rw [← sum_polyHeatTerm_eq_of_le v (c • P) hcP, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hiter : ∀ (k : ℕ) (q : ℝ[X]), derivative^[k] (c • q) = c • derivative^[k] q := by
      intro k q
      induction k generalizing q with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_smul, ih]
    simp only [hiter, smul_comm c]

/-- Definitional formula for `Polynomial.polyHeatOp`. -/
theorem polyHeatOp_def (v : ℝ) (P : ℝ[X]) :
    polyHeatOp v P = ∑ r ∈ Finset.range (P.natDegree / 2 + 1),
      (v ^ r / (2 ^ r * (r.factorial : ℝ))) • (derivative^[2 * r] P) := rfl

private lemma polyHeatOp_eq_sum_range_of_le (v : ℝ) (P : ℝ[X]) {M : ℕ}
    (hM : P.natDegree / 2 ≤ M) :
    polyHeatOp v P = ∑ r ∈ Finset.range (M + 1),
      (v ^ r / (2 ^ r * (r.factorial : ℝ))) • (derivative^[2 * r] P) := by
  rw [polyHeatOp_def]
  exact (sum_polyHeatTerm_eq_of_le v P hM).symm

/-- At parameter `v = 0`, `polyHeatOp 0` is the identity on `ℝ[X]`. -/
@[simp]
theorem polyHeatOp_zero_param (P : ℝ[X]) : polyHeatOp 0 P = P := by
  rw [polyHeatOp_def, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [hr]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- Constant polynomials are fixed by `polyHeatOp v`. -/
@[simp]
theorem polyHeatOp_C (v c : ℝ) : polyHeatOp v (C c) = C c := by
  simp [polyHeatOp_def, natDegree_C]

/-- The linear indeterminate `X` is fixed by `polyHeatOp v`. -/
@[simp]
theorem polyHeatOp_X (v : ℝ) : polyHeatOp v X = X := by
  simp [polyHeatOp_def, natDegree_X]

private lemma natDegree_iterate_derivative_le (P : ℝ[X]) (k : ℕ) :
    (derivative^[k] P).natDegree ≤ P.natDegree := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih P.derivative).trans ((natDegree_derivative_le P).trans (Nat.sub_le _ _))

/-- `polyHeatOp v` does not increase polynomial degree. -/
theorem polyHeatOp_natDegree_le (v : ℝ) (P : ℝ[X]) : (polyHeatOp v P).natDegree ≤ P.natDegree := by
  rw [polyHeatOp_def]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  exact (natDegree_smul_le _ _).trans (natDegree_iterate_derivative_le P (2 * r))

/-- Differentiation commutes with `polyHeatOp v`. -/
theorem polyHeatOp_derivative (v : ℝ) (P : ℝ[X]) :
    derivative (polyHeatOp v P) = polyHeatOp v (derivative P) := by
  rw [polyHeatOp_def, polyHeatOp_eq_sum_range_of_le v (derivative P)
    (Nat.div_le_div_right ((natDegree_derivative_le P).trans (Nat.sub_le _ _))), derivative_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [derivative_smul, ← Function.iterate_succ_apply' derivative (2 * r) P,
    Function.iterate_succ_apply derivative (2 * r) P]

private lemma choose_div_two_pow_factorial (r s : ℕ) :
    (1 / (2 ^ r * (r.factorial : ℝ))) * (1 / (2 ^ s * (s.factorial : ℝ))) =
      (((r + s).choose r : ℝ) / (2 ^ (r + s) * ((r + s).factorial : ℝ))) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r s)
  rw [Nat.add_sub_cancel_left r s] at hfac
  have hfacR : (((r + s).choose r : ℝ) * (r.factorial : ℝ) * (s.factorial : ℝ)) =
      ((r + s).factorial : ℝ) := by exact_mod_cast hfac
  have hden1 : (2 : ℝ) ^ r * (r.factorial : ℝ) ≠ 0 := by positivity
  have hden2 : (2 : ℝ) ^ s * (s.factorial : ℝ) ≠ 0 := by positivity
  have hden3 : (2 : ℝ) ^ (r + s) * ((r + s).factorial : ℝ) ≠ 0 := by positivity
  rw [pow_add]
  field_simp [hden1, hden2, hden3]
  linarith [hfacR]

/-- **Semigroup law** for the polynomial heat operator:
`polyHeatOp u (polyHeatOp v P) = polyHeatOp (u + v) P` for all `u, v : ℝ`. -/
theorem polyHeatOp_add_param (u v : ℝ) (P : ℝ[X]) :
    polyHeatOp u (polyHeatOp v P) = polyHeatOp (u + v) P := by
  let M : ℕ := P.natDegree / 2
  have hdeg_v : (polyHeatOp v P).natDegree / 2 ≤ M :=
    Nat.div_le_div_right (polyHeatOp_natDegree_le v P)
  rw [polyHeatOp_eq_sum_range_of_le u (polyHeatOp v P) hdeg_v,
    polyHeatOp_eq_sum_range_of_le v P le_rfl]
  have hiter_sum : ∀ (k : ℕ) (S : Finset ℕ) (f : ℕ → ℝ[X]),
      derivative^[k] (∑ s ∈ S, f s) = ∑ s ∈ S, derivative^[k] (f s) := by
    intro k S f
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_sum]
      refine Finset.sum_congr rfl fun s _ ↦ (Function.iterate_succ_apply' derivative k (f s)).symm
  have hiter_smul : ∀ (k : ℕ) (c : ℝ) (q : ℝ[X]),
      derivative^[k] (c • q) = c • derivative^[k] q := by
    intro k c q
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_smul, ih]
  have hstep : ∀ r ∈ Finset.range (M + 1),
      (u ^ r / (2 ^ r * (r.factorial : ℝ))) •
          (derivative^[2 * r] (∑ s ∈ Finset.range (M + 1),
            (v ^ s / (2 ^ s * (s.factorial : ℝ))) • (derivative^[2 * s] P))) =
        ∑ s ∈ Finset.range (M + 1),
          ((u ^ r / (2 ^ r * (r.factorial : ℝ))) * (v ^ s / (2 ^ s * (s.factorial : ℝ)))) •
            (derivative^[2 * (r + s)] P) := fun r _ ↦ by
    simp only [hiter_sum, hiter_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul, ← Function.iterate_add_apply derivative (2 * r) (2 * s) P, ← Nat.mul_add]
  rw [Finset.sum_congr rfl hstep]
  have htrim : ∀ r s : ℕ, (M < r + s) →
      ((u ^ r / (2 ^ r * (r.factorial : ℝ))) * (v ^ s / (2 ^ s * (s.factorial : ℝ)))) •
        (derivative^[2 * (r + s)] P) = 0 := fun r s hrs ↦ by
    rw [iterate_derivative_eq_zero (by omega), smul_zero]
  have hrect :
      (∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1),
        ((u ^ r / (2 ^ r * (r.factorial : ℝ))) * (v ^ s / (2 ^ s * (s.factorial : ℝ)))) •
          (derivative^[2 * (r + s)] P)) =
      ∑ k ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal k,
        ((u ^ p.1 / (2 ^ p.1 * (p.1.factorial : ℝ))) *
          (v ^ p.2 / (2 ^ p.2 * (p.2.factorial : ℝ)))) •
          (derivative^[2 * k] P) := by
    let F : ℕ × ℕ → ℝ[X] := fun p ↦
      ((u ^ p.1 / (2 ^ p.1 * (p.1.factorial : ℝ))) *
        (v ^ p.2 / (2 ^ p.2 * (p.2.factorial : ℝ)))) •
        (derivative^[2 * (p.1 + p.2)] P)
    change (∑ r ∈ Finset.range (M + 1), ∑ s ∈ Finset.range (M + 1), F (r, s)) =
      ∑ k ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal k,
        ((u ^ p.1 / (2 ^ p.1 * (p.1.factorial : ℝ))) *
          (v ^ p.2 / (2 ^ p.2 * (p.2.factorial : ℝ)))) •
          (derivative^[2 * k] P)
    rw [← Finset.sum_product']
    let box : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
    let tri : Finset ((_ : ℕ) × ℕ × ℕ) :=
      (Finset.range (M + 1)).sigma fun k ↦ Finset.antidiagonal k
    have hsplit : ∑ p ∈ box, F p =
        ∑ p ∈ box.filter (fun p ↦ p.1 + p.2 ≤ M), F p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with hp
      · rfl
      · exact htrim p.1 p.2 (not_le.mp hp)
    change ∑ p ∈ box, F p = _
    rw [hsplit]
    have hbij : ∑ p ∈ box.filter (fun p ↦ p.1 + p.2 ≤ M), F p =
        ∑ x ∈ tri, F x.2 := by
      refine Finset.sum_nbij' (fun p ↦ (⟨p.1 + p.2, p⟩ : (_ : ℕ) × ℕ × ℕ)) (fun x ↦ x.2)
        (fun p hp ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      · rcases Finset.mem_filter.mp hp with ⟨_, hle⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
          Finset.mem_antidiagonal.mpr rfl⟩
      · rcases Finset.mem_sigma.mp hx with ⟨hk, hanti⟩
        have hk' := Finset.mem_range.mp hk
        have hsum := Finset.mem_antidiagonal.mp hanti
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · rcases x with ⟨k, p⟩
        have hsum : p.1 + p.2 = k :=
          Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2
        subst hsum
        rfl
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    simp [F, Finset.mem_antidiagonal.mp hp]
  rw [hrect, polyHeatOp_eq_sum_range_of_le (u + v) P le_rfl]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hbinom : ∑ p ∈ Finset.antidiagonal k,
      (u ^ p.1 / (2 ^ p.1 * (p.1.factorial : ℝ))) * (v ^ p.2 / (2 ^ p.2 * (p.2.factorial : ℝ))) =
      ((u + v) ^ k) / (2 ^ k * (k.factorial : ℝ)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r s ↦
      (u ^ r / (2 ^ r * (r.factorial : ℝ))) * (v ^ s / (2 ^ s * (s.factorial : ℝ)))) k]
    have hrewrite : ∀ r ∈ Finset.range (k + 1),
        (u ^ r / (2 ^ r * (r.factorial : ℝ))) *
          (v ^ (k - r) / (2 ^ (k - r) * ((k - r).factorial : ℝ))) =
            (u ^ r * v ^ (k - r) * (k.choose r : ℝ)) / (2 ^ k * (k.factorial : ℝ)) :=
      fun r hr ↦ by
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hc := choose_div_two_pow_factorial r (k - r)
        rw [Nat.add_sub_cancel' hrk] at hc
        calc (u ^ r / (2 ^ r * (r.factorial : ℝ))) *
              (v ^ (k - r) / (2 ^ (k - r) * ((k - r).factorial : ℝ)))
          _ = (u ^ r * v ^ (k - r)) *
                ((1 / (2 ^ r * (r.factorial : ℝ))) *
                  (1 / (2 ^ (k - r) * ((k - r).factorial : ℝ)))) := by ring
          _ = (u ^ r * v ^ (k - r)) *
                (((k.choose r : ℝ) / (2 ^ k * (k.factorial : ℝ)))) := by rw [hc]
          _ = (u ^ r * v ^ (k - r) * (k.choose r : ℝ)) / (2 ^ k * (k.factorial : ℝ)) := by ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_div, ← add_pow]
  exact hbinom

/-- Cancellation law `polyHeatOp (-v) (polyHeatOp v P) = P`. -/
@[simp]
theorem polyHeatOp_neg_add_cancel (v : ℝ) (P : ℝ[X]) :
    polyHeatOp (-v) (polyHeatOp v P) = P := by
  rw [polyHeatOp_add_param, neg_add_cancel, polyHeatOp_zero_param]

/-- Cancellation law `polyHeatOp v (polyHeatOp (-v) P) = P`. -/
@[simp]
theorem polyHeatOp_add_neg_cancel (v : ℝ) (P : ℝ[X]) :
    polyHeatOp v (polyHeatOp (-v) P) = P := by
  rw [polyHeatOp_add_param, add_neg_cancel, polyHeatOp_zero_param]

private lemma two_mul_factorial_eq_two_pow_mul_doubleFactorial (r : ℕ) :
    ((2 * r).factorial : ℝ) = 2 ^ r * (r.factorial : ℝ) * ((2 * r - 1 : ℕ)‼ : ℝ) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rcases r with _ | r
    · norm_num
    · have hsub : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have hsub' : 2 * (r + 2) - 1 = (2 * r + 1) + 2 := by omega
      rw [hsub] at ih
      rw [hsub', Nat.doubleFactorial_add_two]
      change ((2 * (r + 1) + 2).factorial : ℝ) =
        2 ^ (r + 2) * ((r + 2).factorial : ℝ) * (((2 * r + 1 + 2) * (2 * r + 1)‼ : ℕ) : ℝ)
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ (r + 1)]
      push_cast
      rw [ih]
      ring

private lemma polyHeatOp_X_pow_eval (v : ℝ) (n : ℕ) (x : ℝ) :
    (polyHeatOp v (X ^ n)).eval x =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * x ^ (n - j) *
          (if Even j then v ^ (j / 2) * ((j - 1 : ℕ)‼ : ℝ) else 0) := by
  rw [polyHeatOp_def, natDegree_X_pow, eval_finsetSum]
  let evenTerm : ℕ → ℝ := fun r ↦
    (n.choose (2 * r) : ℝ) * x ^ (n - 2 * r) * (v ^ r * ((2 * r - 1 : ℕ)‼ : ℝ))
  have hterm_eq : ∀ r ∈ Finset.range (n / 2 + 1),
      ((v ^ r / (2 ^ r * (r.factorial : ℝ))) • (derivative^[2 * r] (X ^ n : ℝ[X]))).eval x =
        evenTerm r := fun r hr ↦ by
    have hr_le : 2 * r ≤ n := by
      have := Finset.mem_range.mp hr
      omega
    rw [iterate_derivative_X_pow_eq_smul, smul_smul, eval_smul, smul_eq_mul, eval_pow, eval_X,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rw [two_mul_factorial_eq_two_pow_mul_doubleFactorial]
    have hden : (2 : ℝ) ^ r * (r.factorial : ℝ) ≠ 0 := by positivity
    simp only [evenTerm]
    field_simp [hden]
  rw [Finset.sum_congr rfl hterm_eq]
  symm
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even
    (fun j ↦ (n.choose j : ℝ) * x ^ (n - j) *
      (if Even j then v ^ (j / 2) * ((j - 1 : ℕ)‼ : ℝ) else 0))
  rw [← hsplit]
  have hodd : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
      (n.choose j : ℝ) * x ^ (n - j) *
        (if Even j then v ^ (j / 2) * ((j - 1 : ℕ)‼ : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [(Finset.mem_filter.mp hj).2]
  rw [hodd, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j / 2)
    (fun j hj ↦ Finset.mem_range.mpr <| by
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hj₂).2
      omega)
    (fun r hr ↦ ⟨2 * r, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), ⟨r, by omega⟩⟩,
      by omega⟩)
    (fun j hj ↦ by
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hj).2
      have hjr : j = 2 * r := by omega
      have hdiv : (2 * r) / 2 = r := Nat.mul_div_right _ two_pos
      rw [hjr, hdiv]
      simp only [even_two_mul, ↓reduceIte])

/-- Every polynomial translated by `x` is integrable against a centered Gaussian measure
`gaussianReal 0 v`. -/
theorem integrable_eval_add_gaussianReal (P : ℝ[X]) (x : ℝ) (v : ℝ≥0) :
    Integrable (fun z ↦ P.eval (x + z)) (gaussianReal 0 v) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have heq : (fun z ↦ (P + Q).eval (x + z)) =
        (fun z ↦ P.eval (x + z)) + (fun z ↦ Q.eval (x + z)) := by
      ext z
      simp
    exact heq ▸ ihP.add ihQ
  | monomial n a =>
    have hpow : Integrable (fun z ↦ (x + z) ^ n) (gaussianReal 0 v) := by
      have hbin : (fun z : ℝ ↦ (x + z) ^ n) =
          fun z ↦ ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : ℝ) * x ^ (n - j)) * z ^ j := by
        ext z
        rw [add_comm x z, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hbin]
      exact integrable_finsetSum _ fun j _ ↦ (TauCeti.integrable_pow_gaussianReal 0 v j).const_mul _
    simpa [eval_monomial] using hpow.const_mul a

/-- Gaussian convolution formula on polynomials:
`∫ z, P.eval (x + z) ∂gaussianReal 0 v = (polyHeatOp (v : ℝ) P).eval x`. -/
theorem eval_polyHeatOp_gaussianReal (v : ℝ≥0) (P : ℝ[X]) (x : ℝ) :
    ∫ z, P.eval (x + z) ∂gaussianReal 0 v = (polyHeatOp (v : ℝ) P).eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [eval_add, map_add]
    rw [integral_add (integrable_eval_add_gaussianReal P x v)
      (integrable_eval_add_gaussianReal Q x v), ihP, ihQ]
  | monomial n a =>
    have hmon : (monomial n a : ℝ[X]) = a • X ^ n := by rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    rw [hmon]
    simp only [eval_smul, smul_eq_mul, integral_const_mul, map_smul, eval_pow, eval_X]
    congr 1
    have hbin : (fun z : ℝ ↦ (x + z) ^ n) =
        fun z ↦ ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * x ^ (n - j)) * z ^ j := by
      ext z
      rw [add_comm x z, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hbin, integral_finsetSum _ fun j _ ↦
        (TauCeti.integrable_pow_gaussianReal 0 v j).const_mul _,
      polyHeatOp_X_pow_eval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have hc := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 v k
      simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
        sub_zero] at hc
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [hev, Nat.mul_div_right _ two_pos] using hc
    · have hc := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k
      simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
        sub_zero] at hc
      have hodd : ¬ Even (2 * k + 1) := by
        rintro ⟨r, hr⟩
        omega
      simpa [hodd] using hc

/-- Gaussian expectation of a polynomial equals evaluation of `polyHeatOp v P` at the mean `μ`:
`∫ x, P.eval x ∂gaussianReal μ v = (polyHeatOp (v : ℝ) P).eval μ`. -/
theorem polyHeatOp_gaussianReal_integral (μ : ℝ) (v : ℝ≥0) (P : ℝ[X]) :
    ∫ x, P.eval x ∂gaussianReal μ v = (polyHeatOp (v : ℝ) P).eval μ := by
  have hmap : gaussianReal μ v = (gaussianReal 0 v).map (μ + ·) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  exact eval_polyHeatOp_gaussianReal v P μ

end Polynomial

end PolynomialHeatSemigroup

section FlatExtensionUnivariate

namespace MeasureTheory

open Polynomial Optimization.SumOfSquares

private noncomputable def boundedDegreeUnitEquiv (d : ℕ) :
    Fin (d + 1) ≃ BoundedDegreeIndex Unit d where
  toFun k := ⟨Finsupp.single () k.val, by simp [Nat.lt_succ_iff.mp k.isLt]⟩
  invFun α := ⟨α.val (), Nat.lt_succ_iff.mpr <| by
    have hdeg : α.val.degree = α.val () :=
      (Finsupp.degree_eq_sum α.val).trans (Fintype.sum_unique _)
    simpa [hdeg] using α.property⟩
  left_inv k := Fin.ext (by simp)
  right_inv α := Subtype.ext (Finsupp.ext fun () ↦ by simp)

private lemma hankelMatrix_flat_extension_psd_rank {N : ℕ} {u : ℕ → ℝ}
    (hH : (hankelMatrix u (N + 1)).PosDef) :
    let H := hankelMatrix u (N + 1)
    let b : Fin (N + 1) → ℝ := fun i ↦ if i.val < N then u (i.val + N + 1) else 0
    let u' : ℕ → ℝ := fun k ↦
      if k ≤ 2 * N then u k else if k = 2 * N + 2 then b ⬝ᵥ (H⁻¹ *ᵥ b) else 0
    (hankelMatrix u' (N + 2)).PosSemidef ∧
      (hankelMatrix u' (N + 2)).rank = N + 1 := by
  intro H b u'
  have hH_unit : IsUnit H := hH.isUnit
  have hH_symm : Hᵀ = H := isSymm_hankelMatrix u (N + 1)
  have hH_inv_symm : H⁻¹ᵀ = H⁻¹ := by
    calc H⁻¹ᵀ = Hᵀ⁻¹ := Matrix.transpose_nonsing_inv H
      _ = H⁻¹ := by rw [hH_symm]
  have hH_det_unit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_unit
  have hHH_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det_unit
  have hH_invH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det_unit
  let B : Matrix (Fin (N + 1)) (Fin 1) ℝ := Matrix.of fun i _ ↦ b i
  let V : Matrix (Fin (N + 1)) (Fin 1) ℝ := H⁻¹ * B
  let U : Matrix (Fin (N + 1) ⊕ Fin 1) (Fin (N + 1) ⊕ Fin 1) ℝ := Matrix.fromBlocks 1 V 0 1
  let M₀ : Matrix (Fin (N + 1) ⊕ Fin 1) (Fin (N + 1) ⊕ Fin 1) ℝ := Matrix.fromBlocks H 0 0 0
  let e : Fin (N + 1) ⊕ Fin 1 ≃ Fin (N + 2) := finSumFinEquiv
  have hHV : H * V = B := by
    rw [← Matrix.mul_assoc, hHH_inv, Matrix.one_mul]
  have hVH : Vᵀ * H = Bᵀ := by
    rw [Matrix.transpose_mul, hH_inv_symm, Matrix.mul_assoc, hH_invH, Matrix.mul_one]
  have hBV : Bᵀ * V = Matrix.of fun _ _ ↦ b ⬝ᵥ (H⁻¹ *ᵥ b) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, B, V]
  have hcong : (hankelMatrix u' (N + 2)).submatrix e e = Uᵀ * M₀ * U := by
    have hrhs : Uᵀ * M₀ * U =
        Matrix.fromBlocks H B Bᵀ (Matrix.of fun _ _ ↦ b ⬝ᵥ (H⁻¹ *ᵥ b)) := by
      have hUT : Uᵀ = Matrix.fromBlocks 1 0 Vᵀ 1 := by simp [U, Matrix.fromBlocks_transpose]
      rw [hUT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hHV, hVH, hBV]
    rw [hrhs]
    ext (i | i) (j | j)
    · have hij : (i : ℕ) + (j : ℕ) ≤ 2 * N := by omega
      simp [e, hankelMatrix_apply, u', hij, H]
    · have hj0 : (j : ℕ) = 0 := congrArg Fin.val (Fin.eq_zero j)
      simp only [e, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd, hj0, add_zero,
        hankelMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, B]
      dsimp only [u', b]
      split_ifs <;> first | rfl | (exfalso; omega)
    · have hi0 : (i : ℕ) = 0 := congrArg Fin.val (Fin.eq_zero i)
      simp only [e, Matrix.submatrix_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, Fin.val_natAdd, hi0, add_zero, Fin.val_castAdd,
        hankelMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply, B]
      dsimp only [u', b]
      split_ifs <;> first | rfl | exfalso; omega | (congr 1; omega)
    · have hi0 : (i : ℕ) = 0 := congrArg Fin.val (Fin.eq_zero i)
      have hj0 : (j : ℕ) = 0 := congrArg Fin.val (Fin.eq_zero j)
      simp only [e, Matrix.submatrix_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, hi0, hj0,
        add_zero, hankelMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      dsimp only [u']
      split_ifs <;> first | rfl | exfalso; omega
  have hM₀_psd : M₀.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr <| by
        ext (i | i) (j | j)
        · simp only [M₀, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁]
          exact Matrix.IsSymm.apply hH_symm i j
        · simp [M₀]
        · simp [M₀]
        · simp [M₀]) fun x ↦ ?_
    have hcalc : star x ⬝ᵥ M₀ *ᵥ x = (fun i ↦ x (Sum.inl i)) ⬝ᵥ H *ᵥ (fun i ↦ x (Sum.inl i)) := by
      simp [M₀, dotProduct, Matrix.mulVec, Matrix.fromBlocks]
    rw [hcalc]
    simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (Sum.inl i))
  have hcong_psd : ((hankelMatrix u' (N + 2)).submatrix e e).PosSemidef := by
    rw [hcong]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM₀_psd.conjTranspose_mul_mul_same U
  have hpsd : (hankelMatrix u' (N + 2)).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv e).mp hcong_psd
  have hU_unit : IsUnit U := by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  have hUT_unit : IsUnit Uᵀ := by
    simp only [U, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_one, isUnit_one⟩
  have hrank_M₀ : M₀.rank ≤ N + 1 := by
    let AL : Matrix (Fin (N + 1) ⊕ Fin 1) (Fin (N + 1)) ℝ :=
      Matrix.of fun i j ↦ match i with | Sum.inl i => if i = j then 1 else 0 | Sum.inr _ => 0
    let AR : Matrix (Fin (N + 1)) (Fin (N + 1) ⊕ Fin 1) ℝ :=
      Matrix.of fun i j ↦ match j with | Sum.inl j => H i j | Sum.inr _ => 0
    have hfac : M₀ = AL * AR := by
      ext (i | i) (j | j) <;> simp [M₀, AL, AR, Matrix.mul_apply]
    rw [hfac]
    exact (Matrix.rank_mul_le_left AL AR).trans
      ((Matrix.rank_le_card_width AL).trans_eq (Fintype.card_fin (N + 1)))
  have hrank_le : (hankelMatrix u' (N + 2)).rank ≤ N + 1 := by
    have h1 : (hankelMatrix u' (N + 2)).rank ≤
        ((hankelMatrix u' (N + 2)).submatrix e e).rank := by
      calc (hankelMatrix u' (N + 2)).rank
        _ = (((hankelMatrix u' (N + 2)).submatrix e e).submatrix e.symm e.symm).rank := by
            simp [Matrix.submatrix_submatrix]
        _ ≤ ((hankelMatrix u' (N + 2)).submatrix e e).rank :=
            Matrix.rank_submatrix_le _ e.symm e.symm
    refine h1.trans ?_
    rw [hcong,
      Matrix.rank_mul_eq_left_of_isUnit_det U (Uᵀ * M₀)
        ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit),
      Matrix.rank_mul_eq_right_of_isUnit_det Uᵀ M₀
        ((Matrix.isUnit_iff_isUnit_det Uᵀ).mp hUT_unit)]
    exact hrank_M₀
  have hrank_ge : N + 1 ≤ (hankelMatrix u' (N + 2)).rank := by
    have hH_sub : H = (hankelMatrix u' (N + 2)).submatrix (Fin.castAdd 1) (Fin.castAdd 1) := by
      ext i j
      have hij : (i : ℕ) + (j : ℕ) ≤ 2 * N := by omega
      simp [H, hankelMatrix_apply, u', hij]
    calc N + 1 = Fintype.card (Fin (N + 1)) := (Fintype.card_fin _).symm
      _ = H.rank := (Matrix.rank_of_isUnit H hH_unit).symm
      _ ≤ (hankelMatrix u' (N + 2)).rank := hH_sub ▸ Matrix.rank_submatrix_le _ _ _
  exact ⟨hpsd, le_antisymm hrank_le hrank_ge⟩

private lemma momentLinearMap_eq_of_le_natDegree {u u' : ℕ → ℝ} {M : ℕ}
    (hu : ∀ k ≤ M, u' k = u k) (P : ℝ[X]) (hP : P.natDegree ≤ M) :
    momentLinearMap u P = momentLinearMap u' P := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hP
  simp only [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, hu k hkM]

/-- **Univariate flat extension & atomic representation**: if `(hankelMatrix u (N + 1)).PosDef`,
there exist `N + 1` pairwise distinct real nodes `pts : Fin (N + 1) → ℝ` and strictly positive
weights `w : Fin (N + 1) → ℝ` with `∑ i, w i = u 0` matching `momentLinearMap u P` for every
polynomial `P` of degree at most `2 * N` (and in particular matching `u k` for all `k ≤ 2 * N`). -/
theorem exists_atomic_rep_of_posDef_hankelMatrix {N : ℕ} {u : ℕ → ℝ}
    (hH : (hankelMatrix u (N + 1)).PosDef) :
    ∃ (pts : Fin (N + 1) → ℝ) (w : Fin (N + 1) → ℝ),
      Function.Injective pts ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = u 0 ∧
      (∀ P : ℝ[X], P.natDegree ≤ 2 * N → momentLinearMap u P = ∑ i, w i * P.eval (pts i)) ∧
      (∀ k ≤ 2 * N, ∑ i, w i * pts i ^ k = u k) := by
  let H := hankelMatrix u (N + 1)
  let b : Fin (N + 1) → ℝ := fun i ↦ if i.val < N then u (i.val + N + 1) else 0
  let u' : ℕ → ℝ := fun k ↦
    if k ≤ 2 * N then u k else if k = 2 * N + 2 then b ⬝ᵥ (H⁻¹ *ᵥ b) else 0
  obtain ⟨hH'_psd, hH'_rank⟩ := hankelMatrix_flat_extension_psd_rank hH
  let toPoly : MvPolynomial Unit ℝ ≃ₐ[ℝ] ℝ[X] := MvPolynomial.uniqueAlgEquiv ℝ Unit
  let L : MvPolynomial Unit ℝ →ₗ[ℝ] ℝ := (momentLinearMap u').comp toPoly.toAlgHom.toLinearMap
  have hM_eq : ∀ d : ℕ, d ≤ N + 1 →
      momentMatrix d L =
        (hankelMatrix u' (d + 1)).submatrix (boundedDegreeUnitEquiv d).symm
          (boundedDegreeUnitEquiv d).symm := fun d _ ↦ by
    ext α β
    simp only [momentMatrix_apply, Matrix.submatrix_apply, hankelMatrix_apply, L,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, toPoly]
    have hmon : (MvPolynomial.uniqueAlgEquiv ℝ Unit) (MvPolynomial.monomial (α.val +
        β.val) (1 : ℝ)) =
        X ^ ((α.val () : ℕ) + (β.val () : ℕ)) := by
      rw [MvPolynomial.uniqueAlgEquiv_monomial, add_apply, Subsingleton.elim default (),
        ← C_mul_X_pow_eq_monomial, C_1, one_mul]
    have hmap : ((MvPolynomial.uniqueAlgEquiv ℝ Unit).toAlgHom
        (MvPolynomial.monomial (α.val + β.val) (1 : ℝ))) = X ^ ((α.val () : ℕ) + (β.val () : ℕ)) :=
      hmon
    rw [hmap, momentLinearMap_X_pow]
    rfl
  have hM_Np1_psd : (momentMatrix (N + 1) L).PosSemidef := by
    rw [hM_eq (N + 1) le_rfl]
    exact (Matrix.posSemidef_submatrix_equiv (boundedDegreeUnitEquiv (N + 1)).symm).mpr hH'_psd
  have hrank_d : ∀ (d : ℕ) (hd : d ≤ N + 1),
      (momentMatrix d L).rank = (hankelMatrix u' (d + 1)).rank := fun d hd ↦ by
    rw [hM_eq d hd]
    refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
    have hback := Matrix.rank_submatrix_le
      ((hankelMatrix u' (d + 1)).submatrix (boundedDegreeUnitEquiv d).symm
        (boundedDegreeUnitEquiv d).symm)
      (boundedDegreeUnitEquiv d) (boundedDegreeUnitEquiv d)
    simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id] at hback
    exact hback
  have hM_N_rank : (momentMatrix N L).rank = N + 1 := by
    rw [hrank_d N (Nat.le_succ N)]
    have hHN : hankelMatrix u' (N + 1) = hankelMatrix u (N + 1) := by
      ext i j
      have hij : (i : ℕ) + (j : ℕ) ≤ 2 * N := by omega
      simp [hankelMatrix_apply, u', hij]
    rw [hHN]
    exact (Matrix.rank_of_isUnit _ hH.isUnit).trans (Fintype.card_fin _)
  have hM_Np1_rank : (momentMatrix (N + 1) L).rank = N + 1 := by
    rw [hrank_d (N + 1) le_rfl, hH'_rank]
  have hflat : IsFlatMomentMatrix (N + 1) 1 L :=
    isFlatMomentMatrix_iff.mpr ⟨le_rfl, Nat.le_add_left 1 N, by simpa [hM_N_rank] using hM_Np1_rank⟩
  obtain ⟨pts_mv, w_mv, -, hpts_inj, hw_pos, hw_sum, -, hrep, -, -⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hM_Np1_psd hflat
  let e_r : Fin (N + 1) ≃ Fin (momentMatrix (N + 1) L).rank := finCongr hM_Np1_rank.symm
  let pts : Fin (N + 1) → ℝ := fun i ↦ pts_mv (e_r i) ()
  let w : Fin (N + 1) → ℝ := fun i ↦ w_mv (e_r i)
  have hpts_inj' : Function.Injective pts := by
    intro i j hij
    apply e_r.injective
    apply hpts_inj
    exact funext fun _ ↦ hij
  have hw_pos' : ∀ i, 0 < w i := fun i ↦ hw_pos (e_r i)
  have hu'_eq : ∀ k ≤ 2 * N, u' k = u k := fun k hk ↦ by simp [u', hk]
  have hL_eq : ∀ P : ℝ[X], P.natDegree ≤ 2 * N → momentLinearMap u P = L (toPoly.symm P) :=
    fun P hP ↦ by
      rw [momentLinearMap_eq_of_le_natDegree hu'_eq P hP]
      simp [L]
  have hrep_P : ∀ P : ℝ[X], P.natDegree ≤ 2 * N →
      momentLinearMap u P = ∑ i, w i * P.eval (pts i) := by
    intro P hP
    have hdeg_mv : (toPoly.symm P).totalDegree ≤ 2 * (N + 1) := by
      have h1 : (toPoly.symm P).totalDegree ≤ P.natDegree := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun α hα ↦ ?_
        have hnz : P.coeff (α ()) ≠ 0 := by
          rw [← MvPolynomial.coeff_uniqueAlgEquiv_symm (R := ℝ) (σ := Unit) P α]
          exact MvPolynomial.mem_support_iff.mp hα
        have hle := Polynomial.le_natDegree_of_ne_zero hnz
        have hdeg : (α.sum fun _ e ↦ e) = α () := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_unique]
        rwa [hdeg]
      omega
    rw [hL_eq P hP, hrep (toPoly.symm P) hdeg_mv]
    have hsum := Fintype.sum_equiv e_r (fun i ↦ w i * P.eval (pts i))
      (fun j ↦ w_mv j * MvPolynomial.eval (pts_mv j) (toPoly.symm P)) fun i ↦ by
        simp only [w, pts]
        congr 1
        have hev : MvPolynomial.eval (pts_mv (e_r i)) (toPoly.symm P) =
            P.eval (pts_mv (e_r i) ()) := by
          change (toPoly.symm P).eval₂ (RingHom.id ℝ) (pts_mv (e_r i)) =
            P.eval (pts_mv (e_r i) ())
          rw [MvPolynomial.eval₂_uniqueAlgEquiv_symm, Subsingleton.elim default ()]
          rfl
        exact hev.symm
    exact hsum.symm
  refine ⟨pts, w, hpts_inj', hw_pos', ?_, hrep_P, fun k hk ↦ ?_⟩
  · have h1 := hrep_P 1 (by simp)
    rw [show (1 : ℝ[X]) = X ^ 0 from (pow_zero X).symm, momentLinearMap_X_pow] at h1
    simpa using h1.symm
  · have hk' := hrep_P (X ^ k) (by simpa using hk)
    rw [momentLinearMap_X_pow] at hk'
    simpa using hk'.symm

end MeasureTheory

end FlatExtensionUnivariate

section GaussianMixtureRealizability

namespace ProbabilityTheory

open Convexity MeasureTheory Polynomial

private lemma integrable_pow_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    Integrable fun x : ℝ ↦ x ^ k * gaussianPDFReal μ v x := by
  have hint : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal μ v) :=
    TauCeti.integrable_pow_gaussianReal μ v k
  rw [gaussianReal_of_var_ne_zero μ hv,
    integrable_withDensity_iff (measurable_gaussianPDF μ v)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  simp only [toReal_gaussianPDF] at hint
  have heq : (fun x : ℝ ↦ x ^ k * gaussianPDFReal μ v x) =
      fun x ↦ gaussianPDFReal μ v x • x ^ k := by
    ext x
    rw [smul_eq_mul, mul_comm]
  exact heq ▸ hint

private lemma integral_pow_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    ∫ x, x ^ k * gaussianPDFReal μ v x = (polyHeatOp (v : ℝ) (X ^ k)).eval μ := by
  have h1 := integral_gaussianReal_eq_integral_smul (μ := μ) (v := v) (f := fun x : ℝ ↦ x ^ k) hv
  simp only [smul_eq_mul] at h1
  have heq : (fun x : ℝ ↦ x ^ k * gaussianPDFReal μ v x) =
      fun x ↦ gaussianPDFReal μ v x * x ^ k := funext fun x ↦ mul_comm _ _
  rw [heq, ← h1]
  simpa only [eval_pow, eval_X] using polyHeatOp_gaussianReal_integral μ v (X ^ k)

private lemma integral_pow_mul_gaussianMixturePDFReal {r : ℕ} (p : StdSimplex ℝ≥0 (Fin r))
    (μ : Fin r → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    (Integrable fun x : ℝ ↦ x ^ k * TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v) x) ∧
      ∫ x, x ^ k * TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v) x =
        ∑ i : Fin r, (p.weights i : ℝ) * (polyHeatOp (v : ℝ) (X ^ k)).eval (μ i) := by
  have heq : (fun x : ℝ ↦ x ^ k * TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v) x) =
      fun x ↦ ∑ i : Fin r, (p.weights i : ℝ) * (x ^ k * gaussianPDFReal (μ i) v x) := by
    ext x
    rw [TauCeti.Probability.gaussianMixturePDFReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_i : ∀ i : Fin r,
      Integrable fun x : ℝ ↦ (p.weights i : ℝ) * (x ^ k * gaussianPDFReal (μ i) v x) := fun i ↦
    (integrable_pow_mul_gaussianPDFReal (μ i) hv k).const_mul _
  rw [heq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hint_i i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_pow_mul_gaussianPDFReal (μ i) hv k]

private noncomputable def heatDeconvSeq (s : ℕ → ℝ) (v : ℝ) (k : ℕ) : ℝ :=
  momentLinearMap s (polyHeatOp (-v) (X ^ k))

private lemma heatDeconvSeq_zero (s : ℕ → ℝ) : heatDeconvSeq s 0 = s :=
  funext fun k ↦ by simp [heatDeconvSeq, momentLinearMap_X_pow]

private lemma continuous_heatDeconvSeq (s : ℕ → ℝ) (k : ℕ) :
    Continuous fun v ↦ heatDeconvSeq s v k := by
  have heq : (fun v : ℝ ↦ heatDeconvSeq s v k) =
      fun v ↦ ∑ r ∈ Finset.range ((X ^ k : ℝ[X]).natDegree / 2 + 1),
        ((-v) ^ r / (2 ^ r * (r.factorial : ℝ))) *
          momentLinearMap s (derivative^[2 * r] (X ^ k)) := by
    ext v
    simp only [heatDeconvSeq, polyHeatOp_def, map_sum, map_smul, smul_eq_mul]
  rw [heq]
  fun_prop

private lemma momentLinearMap_heatDeconvSeq (s : ℕ → ℝ) (v : ℝ) (P : ℝ[X]) :
    momentLinearMap (heatDeconvSeq s v) (polyHeatOp v P) = momentLinearMap s P := by
  have hagree : ∀ Q : ℝ[X], momentLinearMap (heatDeconvSeq s v) Q =
      momentLinearMap s (polyHeatOp (-v) Q) := fun Q ↦ by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum]
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, heatDeconvSeq]
  rw [hagree, polyHeatOp_neg_add_cancel]

private lemma contDiff_gaussianMixturePDFReal {r : ℕ} (p : StdSimplex ℝ≥0 (Fin r))
    (μ : Fin r → ℝ) (v : ℝ≥0) :
    ContDiff ℝ ⊤ (TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v)) := by
  have heq : TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v) =
      fun x ↦ ∑ i : Fin r, (p.weights i : ℝ) * gaussianPDFReal (μ i) v x :=
    funext fun x ↦ TauCeti.Probability.gaussianMixturePDFReal_def p μ (fun _ ↦ v) x
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul (TauCeti.Probability.contDiff_gaussianPDFReal (μ i) v)

/-- **Truncated Hamburger moment realizability by smooth strictly positive Gaussian mixtures**
(Schm\"udgen Theorem 9.27, arbitrary positive normalization $s_0 > 0$): whenever the $(N+1) \times
(N+1)$ Hankel matrix of $s$ is strictly positive definite, there exist a variance $v > 0$,
probability simplex weights $p \in \Delta^N$, and pairwise distinct centers
$\mu : \mathrm{Fin}\,(N+1) \to \mathbb{R}$ such that the scaled Gaussian mixture density
$f(x) = s_0 \sum_{i=0}^N p_i\,\varphi_{\mu_i, v}(x)$ is smooth, everywhere strictly positive, has
all polynomial moments finite, and matches $s_k$ for every $k \le 2N$. -/
theorem exists_smooth_pos_density_of_posDef_hankelMatrix {N : ℕ} {s : ℕ → ℝ}
    (hH : (hankelMatrix s (N + 1)).PosDef) :
    ∃ (v : ℝ≥0) (p : StdSimplex ℝ≥0 (Fin (N + 1))) (μ : Fin (N + 1) → ℝ),
      0 < v ∧ Function.Injective μ ∧
      let f : ℝ → ℝ := fun x ↦
        s 0 * TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v) x
      (∀ x, 0 < f x) ∧ ContDiff ℝ ⊤ f ∧
      (∀ k : ℕ, Integrable fun x ↦ x ^ k * f x) ∧
      (∀ k ≤ 2 * N, ∫ x, x ^ k * f x = s k) := by
  obtain ⟨δ, hδ_pos, hδ_pd⟩ := exists_pos_hankelMatrix_posDef_of_continuous
    (fun k _ ↦ continuous_heatDeconvSeq s k) (by simpa [heatDeconvSeq_zero] using hH)
  let v₀ : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hv₀_pos : 0 < v₀ := NNReal.coe_pos.mp hδ_pos
  have hv₀_ne : v₀ ≠ 0 := hv₀_pos.ne'
  have hHv₀ : (hankelMatrix (heatDeconvSeq s (v₀ : ℝ)) (N + 1)).PosDef :=
    hδ_pd δ (Set.mem_Icc.mpr ⟨by linarith, le_rfl⟩)
  obtain ⟨pts, w, hpts_inj, hw_pos, hw_sum, hrep_P, -⟩ :=
    exists_atomic_rep_of_posDef_hankelMatrix hHv₀
  have hs0_pos : 0 < s 0 := posDef_hankelMatrix_zero_pos hH
  have hu0_eq : heatDeconvSeq s (v₀ : ℝ) 0 = s 0 := by
    rw [heatDeconvSeq, pow_zero, ← C_1, polyHeatOp_C, C_1, ← pow_zero X, momentLinearMap_X_pow]
  rw [hu0_eq] at hw_sum
  let wFun : Fin (N + 1) → ℝ≥0 := fun i ↦ ⟨w i / s 0, div_nonneg (hw_pos i).le hs0_pos.le⟩
  let p : StdSimplex ℝ≥0 (Fin (N + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm wFun
      nonneg := fun _ ↦ NNReal.coe_nonneg _
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← NNReal.coe_inj]
        push_cast
        calc ∑ x : Fin (N + 1), ((Finsupp.equivFunOnFinite.symm wFun x : ℝ≥0) : ℝ)
            = ∑ x : Fin (N + 1), w x / s 0 := Finset.sum_congr rfl fun _ _ ↦ rfl
          _ = (∑ x : Fin (N + 1), w x) / s 0 := (Finset.sum_div _ _ _).symm
          _ = 1 := by rw [hw_sum, div_self hs0_pos.ne'] }
  have hp_pos : ∀ i, 0 < p.weights i := fun i ↦ by
    change 0 < wFun i
    exact NNReal.coe_pos.mp (div_pos (hw_pos i) hs0_pos)
  refine ⟨v₀, p, pts, hv₀_pos, hpts_inj, ?_, ?_, ?_, ?_⟩
  · intro x
    refine mul_pos hs0_pos <| TauCeti.Probability.gaussianMixturePDFReal_pos ⟨0, hp_pos 0, hv₀_ne⟩ x
  · exact contDiff_const.mul (contDiff_gaussianMixturePDFReal p pts v₀)
  · intro k
    have heq :
        (fun x : ℝ ↦
          x ^ k * (s 0 * TauCeti.Probability.gaussianMixturePDFReal p pts (fun _ ↦ v₀) x)) =
        fun x ↦
          s 0 * (x ^ k * TauCeti.Probability.gaussianMixturePDFReal p pts (fun _ ↦ v₀) x) := by
      ext x
      ring
    rw [heq]
    exact (integral_pow_mul_gaussianMixturePDFReal p pts hv₀_ne k).1.const_mul (s 0)
  · intro k hk
    have heq :
        (fun x : ℝ ↦
          x ^ k * (s 0 * TauCeti.Probability.gaussianMixturePDFReal p pts (fun _ ↦ v₀) x)) =
        fun x ↦
          s 0 * (x ^ k * TauCeti.Probability.gaussianMixturePDFReal p pts (fun _ ↦ v₀) x) := by
      ext x
      ring
    rw [heq, integral_const_mul, (integral_pow_mul_gaussianMixturePDFReal p pts hv₀_ne k).2,
      Finset.mul_sum]
    have hterm : ∀ i : Fin (N + 1),
        s 0 * ((p.weights i : ℝ) * (polyHeatOp (v₀ : ℝ) (X ^ k)).eval (pts i)) =
          w i * (polyHeatOp (v₀ : ℝ) (X ^ k)).eval (pts i) := fun i ↦ by
      have hp_eq : (p.weights i : ℝ) = w i / s 0 := rfl
      rw [hp_eq, ← mul_assoc, mul_div_cancel₀ _ hs0_pos.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hdeg : (polyHeatOp (v₀ : ℝ) (X ^ k)).natDegree ≤ 2 * N :=
      (polyHeatOp_natDegree_le (v₀ : ℝ) (X ^ k)).trans ((natDegree_X_pow_le k).trans hk)
    rw [← hrep_P (polyHeatOp (v₀ : ℝ) (X ^ k)) hdeg,
      momentLinearMap_heatDeconvSeq s (v₀ : ℝ) (X ^ k), momentLinearMap_X_pow]

/-- **Truncated Hamburger probability density realizability (Schm\"udgen Theorem 9.27)**:
if $s_0 = 1$ and $\det H_{m+1}(s) > 0$ for all $m \le N$, then there exists a smooth, strictly
positive Gaussian mixture probability density $f$ whose moments through order $2N$ coincide
with $s$. -/
theorem exists_smooth_pos_prob_density_of_forall_hankel_det_pos {N : ℕ} {s : ℕ → ℝ}
    (hs0 : s 0 = 1) (hdet : ∀ m ≤ N, 0 < (hankelMatrix s (m + 1)).det) :
    ∃ (v : ℝ≥0) (p : StdSimplex ℝ≥0 (Fin (N + 1))) (μ : Fin (N + 1) → ℝ),
      0 < v ∧ Function.Injective μ ∧
      let f : ℝ → ℝ := TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v)
      (∀ x, 0 < f x) ∧ ContDiff ℝ ⊤ f ∧ ∫ x, f x = 1 ∧
      (∀ k : ℕ, Integrable fun x ↦ x ^ k * f x) ∧
      (∀ k ≤ 2 * N, ∫ x, x ^ k * f x = s k) := by
  have hH : (hankelMatrix s (N + 1)).PosDef := posDef_hankelMatrix_succ_iff_forall_det_pos.mpr hdet
  obtain ⟨v, p, μ, hv_pos, hμ_inj, hf_pos, hf_smooth, hf_int, hf_mom⟩ :=
    exists_smooth_pos_density_of_posDef_hankelMatrix hH
  simp only [hs0, one_mul] at hf_pos hf_smooth hf_int hf_mom
  refine ⟨v, p, μ, hv_pos, hμ_inj, hf_pos, hf_smooth, ?_, hf_int, hf_mom⟩
  simpa [hs0] using hf_mom 0 (Nat.zero_le _)

/-- Gaussian mixture probability-measure form of Schm\"udgen's truncated Hamburger realizability: if
$s_0 = 1$ and $H_{N+1}(s) \succ 0$, there exists a nondegenerate finite Gaussian mixture
probability measure $\nu = \mathrm{volume.withDensity}(\varphi)$ with smooth strictly positive
density matching $s_0, \dots, s_{2N}$. -/
theorem exists_smooth_pos_gaussianMixtureMeasure_of_posDef_hankelMatrix {N : ℕ} {s : ℕ → ℝ}
    (hs0 : s 0 = 1) (hH : (hankelMatrix s (N + 1)).PosDef) :
    ∃ (v : ℝ≥0) (p : StdSimplex ℝ≥0 (Fin (N + 1))) (μ : Fin (N + 1) → ℝ),
      0 < v ∧ Function.Injective μ ∧
      let ν := TauCeti.Probability.gaussianMixtureMeasure p μ (fun _ ↦ v)
      let f := TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v)
      IsProbabilityMeasure ν ∧
      ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      (∀ x, 0 < f x) ∧ ContDiff ℝ ⊤ f ∧
      (∀ k : ℕ, Integrable (fun x ↦ x ^ k) ν) ∧
      (∀ k ≤ 2 * N, ∫ x, x ^ k ∂ν = s k) := by
  obtain ⟨v, p, μ, hv_pos, hμ_inj, hf_pos, hf_smooth, hf_int, hf_mom⟩ :=
    exists_smooth_pos_density_of_posDef_hankelMatrix hH
  simp only [hs0, one_mul] at hf_pos hf_smooth hf_int hf_mom
  have hv_ne : v ≠ 0 := hv_pos.ne'
  refine ⟨v, p, μ, hv_pos, hμ_inj, inferInstance, ?_, hf_pos, hf_smooth, ?_, fun k hk ↦ ?_⟩
  · have hpdf : TauCeti.Probability.gaussianMixturePDF p μ (fun _ ↦ v) =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.gaussianMixturePDFReal p μ (fun _ ↦ v) x) :=
      funext fun x ↦ TauCeti.Probability.gaussianMixturePDF_eq_ofReal p μ (fun _ ↦ v) x
    rw [← hpdf]
    exact TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity
      (p := p) (m := μ) (v := fun _ ↦ v) fun _ _ ↦ hv_ne
  · intro k
    exact TauCeti.Probability.integrable_pow_gaussianMixtureMeasure p μ (fun _ ↦ v) k
  · rw [TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity (p := p) (m := μ)
        (v := fun _ ↦ v) (fun _ _ ↦ hv_ne),
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_gaussianMixturePDF p μ (fun _ ↦ v))
        (ae_of_all _ fun x ↦ by
          rw [TauCeti.Probability.gaussianMixturePDF_eq_ofReal]
          exact ENNReal.ofReal_lt_top)]
    simp only [TauCeti.Probability.toReal_gaussianMixturePDF, smul_eq_mul]
    rw [← hf_mom k hk]
    refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- **Full equivalence on continuous positive densities**: for $s_0 = 1$, there exists a continuous
nonnegative density (positive at some point, or smooth and strictly positive everywhere) matching
$s_0, \dots, s_{2N}$ if and only if $\det H_{m+1}(s) > 0$ for all $m \le N$. -/
theorem exists_pos_density_represents_truncated_hamburger_iff_of_continuous {N : ℕ} {s : ℕ → ℝ}
    (hs0 : s 0 = 1) :
    (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∃ x₀, 0 < f x₀) ∧
      (∀ k ≤ 2 * N, Integrable fun x ↦ x ^ k * f x) ∧
      (∀ k ≤ 2 * N, ∫ x, x ^ k * f x = s k)) ↔
      ∀ m ≤ N, 0 < (hankelMatrix s (m + 1)).det := by
  refine ⟨?_, fun hdet ↦ ?_⟩
  · rintro ⟨f, hf_cont, hf_nonneg, ⟨x₀, hf_pos⟩, hf_int, hf_mom⟩
    exact posDef_hankelMatrix_succ_iff_forall_det_pos.mp
      (posDef_hankelMatrix_of_continuous_density hf_cont hf_nonneg hf_pos hf_int hf_mom)
  · obtain ⟨v, p, μ, -, -, hf_pos, hf_smooth, -, hf_int, hf_mom⟩ :=
      exists_smooth_pos_prob_density_of_forall_hankel_det_pos hs0 hdet
    exact ⟨_, hf_smooth.continuous, fun x ↦ (hf_pos x).le, ⟨0, hf_pos 0⟩,
      fun k _ ↦ hf_int k, hf_mom⟩

end ProbabilityTheory

end GaussianMixtureRealizability

section Witnesses

namespace ProbabilityTheory

open MeasureTheory

/-- Canonical normalized degree-4 moment sequence `(1, 0, 1, m₃, m₄)` used to test truncated
Hamburger realizability and boundary separation. -/
def truncatedMomentFiveSeq (m₃ m₄ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => m₃
  | 4 => m₄
  | _ + 5 => 0

private lemma hankelMatrix_one_det_truncatedMomentFiveSeq (m₃ m₄ : ℝ) :
    (hankelMatrix (truncatedMomentFiveSeq m₃ m₄) 1).det = 1 := by
  rw [Matrix.det_fin_one, hankelMatrix_apply]
  rfl

private lemma hankelMatrix_two_det_truncatedMomentFiveSeq (m₃ m₄ : ℝ) :
    (hankelMatrix (truncatedMomentFiveSeq m₃ m₄) 2).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [hankelMatrix_apply, truncatedMomentFiveSeq]

private lemma hankelMatrix_three_det_truncatedMomentFiveSeq (m₃ m₄ : ℝ) :
    (hankelMatrix (truncatedMomentFiveSeq m₃ m₄) 3).det = m₄ - m₃ ^ 2 - 1 := by
  rw [Matrix.det_fin_three]
  simp only [hankelMatrix_apply, truncatedMomentFiveSeq]
  ring

/-- **Positive non-vacuity witness (Maxwellian $S = 4$)**: the standard normal moment sequence
$(1, 0, 1, 0, 3)$ satisfies $\det H_{m+1} > 0$ for $m = 0, 1, 2$ and admits a smooth strictly
positive Gaussian mixture probability density matching all moments through order $4$. -/
theorem exists_smooth_pos_density_maxwellian_four :
    ∃ f : ℝ → ℝ, (∀ x, 0 < f x) ∧ ContDiff ℝ ⊤ f ∧ ∫ x, f x = 1 ∧
      (∀ k : ℕ, Integrable fun x ↦ x ^ k * f x) ∧
      (∀ k ≤ 4, ∫ x, x ^ k * f x = truncatedMomentFiveSeq 0 3 k) := by
  obtain ⟨v, p, μ, -, -, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩ :=
    exists_smooth_pos_prob_density_of_forall_hankel_det_pos (N := 2)
      (s := truncatedMomentFiveSeq 0 3) rfl fun m hm ↦ by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · rw [hankelMatrix_one_det_truncatedMomentFiveSeq]; norm_num
        · rw [hankelMatrix_two_det_truncatedMomentFiveSeq]; norm_num
        · rw [hankelMatrix_three_det_truncatedMomentFiveSeq]; norm_num
  exact ⟨_, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩

/-- **Positive asymmetric witness ($S = 4$)**: the skewed moment sequence $(1, 0, 1, 1, 3)$
satisfies $m_4 = 3 > 1 + m_3^2 = 2$ and admits a smooth strictly positive Gaussian mixture
probability density matching all moments through order $4$. -/
theorem exists_smooth_pos_density_skewed_four :
    ∃ f : ℝ → ℝ, (∀ x, 0 < f x) ∧ ContDiff ℝ ⊤ f ∧ ∫ x, f x = 1 ∧
      (∀ k : ℕ, Integrable fun x ↦ x ^ k * f x) ∧
      (∀ k ≤ 4, ∫ x, x ^ k * f x = truncatedMomentFiveSeq 1 3 k) := by
  obtain ⟨v, p, μ, -, -, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩ :=
    exists_smooth_pos_prob_density_of_forall_hankel_det_pos (N := 2)
      (s := truncatedMomentFiveSeq 1 3) rfl fun m hm ↦ by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · rw [hankelMatrix_one_det_truncatedMomentFiveSeq]; norm_num
        · rw [hankelMatrix_two_det_truncatedMomentFiveSeq]; norm_num
        · rw [hankelMatrix_three_det_truncatedMomentFiveSeq]; norm_num
  exact ⟨_, hf_pos, hf_smooth, hf_one, hf_int, hf_mom⟩

/-- **Sharpness witness on the Hamburger boundary**: the two-point Rademacher sequence
$(1, 0, 1, 0, 1)$ has $D_0 = D_1 = 1 > 0$ and $D_2 = 0$, so it is realizable by a discrete Borel
probability measure ($\frac{1}{2}(\delta_{-1} + \delta_1)$) yet admits no continuous nonnegative
density matching its moments through order $4$. -/
theorem not_exists_continuous_density_rademacher_four :
    (hankelMatrix (truncatedMomentFiveSeq 0 1) 1).det = 1 ∧
    (hankelMatrix (truncatedMomentFiveSeq 0 1) 2).det = 1 ∧
    (hankelMatrix (truncatedMomentFiveSeq 0 1) 3).det = 0 ∧
    ¬ ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ k ≤ 4, Integrable fun x ↦ x ^ k * f x) ∧
      (∀ k ≤ 4, ∫ x, x ^ k * f x = truncatedMomentFiveSeq 0 1 k) := by
  refine ⟨hankelMatrix_one_det_truncatedMomentFiveSeq 0 1,
    hankelMatrix_two_det_truncatedMomentFiveSeq 0 1, ?_, ?_⟩
  · rw [hankelMatrix_three_det_truncatedMomentFiveSeq]; norm_num
  · rintro ⟨f, hf_cont, hf_nonneg, hf_int, hf_mom⟩
    have hx₀ : ∃ x₀ : ℝ, 0 < f x₀ := by
      by_contra hno
      push Not at hno
      have hf0 : ∀ x : ℝ, f x = 0 := fun x ↦ le_antisymm (hno x) (hf_nonneg x)
      have h0 : ∫ x, x ^ 0 * f x = 0 := by simp [hf0]
      rw [hf_mom 0 (by omega)] at h0
      norm_num [truncatedMomentFiveSeq] at h0
    have hpd := posDef_hankelMatrix_of_continuous_density (N := 2) hf_cont hf_nonneg hx₀.choose_spec
      hf_int hf_mom
    have hdet2 := (posDef_hankelMatrix_succ_iff_forall_det_pos.mp hpd) 2 le_rfl
    rw [hankelMatrix_three_det_truncatedMomentFiveSeq] at hdet2
    norm_num at hdet2

end ProbabilityTheory

end Witnesses
