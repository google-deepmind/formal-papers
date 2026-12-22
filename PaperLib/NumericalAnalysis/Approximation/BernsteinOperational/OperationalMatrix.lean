module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.NumericalAnalysis.Approximation.BernsteinOperational.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Bernstein Operational Matrices and Space-Time Tensor-Product Calculus

Operational matrices of left-sided Riemann–Liouville fractional integration and left-sided Caputo
fractional differentiation in the degree-$M$ Bernstein polynomial basis $\{B_{i, M}\}_{i=0}^M$ via
continuous $L^2([0, 1])$ least-squares projection, together with bivariate spatial tensor-product
Bernstein bases and three-dimensional space-time expansions $\psi_M(t)^{\mathsf{T}} C
\hat{\psi}_M(x, y)$:

* **Riemann–Liouville fractional integration (`PaperLib.NumericalAnalysis.bernsteinFracIntOp`)**:
  exact $L^2([0, 1])$ projection identity for all $\alpha > 0$ on polynomials of degree at most
  $M$, pointwise order-$1$ polynomial exactness on $[0, \infty)$ for polynomials of degree strictly
  less than $M$, degree-sharpness failure on $X^M$ for every $M \in \mathbb{N}$, and the explicit
  $2 \times 2$ matrix at $M = 1, \alpha = 1$.
* **Caputo fractional differentiation (`PaperLib.NumericalAnalysis.caputoOp0`,
  `PaperLib.NumericalAnalysis.bernsteinCaputoOp`)**: general-ceiling Caputo operator unifying
  integer iterated derivatives and non-integer Caputo fractional derivatives at anchor $0$, exact
  $L^2([0, 1])$ projection identity for all $\beta \in \mathbb{R}$ on polynomials of degree at most
  $M$, global integer-order polynomial exactness on $\mathbb{R}$, constant annihilation for all
  $\beta > 0$, and the explicit $2 \times 2$ matrix at $M = 1, \beta = 1$.
* **Bivariate spatial basis and space-time expansion
  (`PaperLib.NumericalAnalysis.bernsteinTensor2D`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D`,
  `PaperLib.NumericalAnalysis.bernsteinCaputo2DX`,
  `PaperLib.NumericalAnalysis.bernsteinCaputo2DY`)**: unique coefficient theorem on $[0, 1]^3$,
  commutativity and Kronecker-product entry formula for directional Caputo operational matrices,
  exact reproduction and order-$1$ time-integration action on separable polynomials, and exact
  integer-order partial differentiation formulas in $t$, $x$, and $y$ for arbitrary matrices $C$.

## Main definitions

* `PaperLib.NumericalAnalysis.bernsteinFracIntOp`: operational matrix of left-sided
  Riemann–Liouville fractional integration in the degree-$M$ Bernstein basis.
* `PaperLib.NumericalAnalysis.caputoOp0`: general-ceiling left-sided Caputo differential operator
  anchored at $0$.
* `PaperLib.NumericalAnalysis.bernsteinCaputoOp`: operational matrix of left-sided Caputo
  fractional differentiation in the degree-$M$ Bernstein basis.
* `PaperLib.NumericalAnalysis.bernsteinTensor2D`: bivariate tensor-product Bernstein basis function
  $B_{i, M}(x) B_{j, M}(y)$.
* `PaperLib.NumericalAnalysis.bernsteinExpansion3D`: three-dimensional space-time Bernstein
  expansion $\psi_M(t)^{\mathsf{T}} C \hat{\psi}_M(x, y)$.
* `PaperLib.NumericalAnalysis.bernsteinCaputo2DX`,
  `PaperLib.NumericalAnalysis.bernsteinCaputo2DY`: $x$- and $y$-directional bivariate spatial
  Caputo operational matrices.
* `PaperLib.NumericalAnalysis.bernsteinSeparableMatrix`: space-time Bernstein coefficient matrix of
  a separable polynomial product $p_t(t) p_x(x) p_y(y)$.

## Main results

* `PaperLib.NumericalAnalysis.bernsteinL2Coeff_congr_Icc`,
  `PaperLib.NumericalAnalysis.bernsteinL2Coeff_finset_sum`
* `PaperLib.NumericalAnalysis.bernsteinFracIntOp_transpose_mulVec_bernsteinL2Coeff`,
  `PaperLib.NumericalAnalysis.bernsteinFracIntOp_one_exact`,
  `PaperLib.NumericalAnalysis.bernsteinFracIntOp_one_not_exact_top_degree`,
  `PaperLib.NumericalAnalysis.bernsteinFracIntOp_one_one`
* `PaperLib.NumericalAnalysis.caputoOp0_natCast`,
  `PaperLib.NumericalAnalysis.caputoOp0_of_ne_ceil`,
  `PaperLib.NumericalAnalysis.caputoOp0_eq_caputoDerivOrder`,
  `PaperLib.NumericalAnalysis.bernsteinCaputoOp_transpose_mulVec_bernsteinL2Coeff`,
  `PaperLib.NumericalAnalysis.bernsteinCaputoOp_nat_exact`,
  `PaperLib.NumericalAnalysis.bernsteinCaputoOp_const_exact`,
  `PaperLib.NumericalAnalysis.bernsteinCaputoOp_one_one`
* `PaperLib.NumericalAnalysis.bernsteinExpansion3D_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D_eq_iff`
* `PaperLib.NumericalAnalysis.bernsteinCaputo2DX_mul_bernsteinCaputo2DY_apply`,
  `PaperLib.NumericalAnalysis.bernsteinCaputo2DX_mul_comm_bernsteinCaputo2DY`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D_separable`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D_mul_fracIntOp_one`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D_mul_caputoOp_nat`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D_mul_caputo2DX_nat`,
  `PaperLib.NumericalAnalysis.bernsteinExpansion3D_mul_caputo2DY_nat`

## References

* A. Saadatmandi, *Bernstein operational matrix of fractional derivatives and its applications*,
  Appl. Math. Model. **38** (2013), 1365–1372, DOI `10.1016/j.apm.2013.08.007`.
* K. Maleknejad, E. Hashemizadeh, and B. Basirat, *Computational method based on Bernstein
  operational matrices for nonlinear Volterra–Fredholm–Hammerstein integral equations*,
  Commun. Nonlinear Sci. Numer. Simul. **17** (2011), 52–61, DOI `10.1016/j.cnsns.2011.04.023`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer-Verlag, Berlin, 1993, DOI `10.1007/978-3-662-02888-9`,
  ISBN `978-3-540-50627-0`.
* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics **41**, Springer-Verlag, Berlin, 2011,
  DOI `10.1007/978-3-540-71041-7`, ISBN `978-3-540-71040-0`.
* Rohollah Bakhshandeh-Chamazkoti, Mohsen Alipour, *Lie symmetries reduction and spectral
  methods on the fractional two-dimensional heat equation*, arXiv:2204.08028 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.NumericalAnalysis

/-! ### Linearity and Interval Locality of `bernsteinL2Coeff` -/

section L2CoeffLinearity

/-- `PaperLib.NumericalAnalysis.bernsteinL2Coeff M f` depends only on the values of $f$ on
$[0, 1]$. -/
theorem bernsteinL2Coeff_congr_Icc {M : ℕ} {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc 0 1)) :
    bernsteinL2Coeff M f = bernsteinL2Coeff M g := by
  rw [bernsteinL2Coeff_def, bernsteinL2Coeff_def]
  congr 1; ext i
  rw [MeasureTheory.momentVec_apply, MeasureTheory.momentVec_apply]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact fun t ht ↦ congrArg (· * bernsteinBasisFn M i t) (hfg ht)

/-- Finite-sum linearity of `PaperLib.NumericalAnalysis.bernsteinL2Coeff M` for functions
continuous on $[0, 1]$. -/
theorem bernsteinL2Coeff_finset_sum {ι : Type*} (M : ℕ) (s : Finset ι) (c : ι → ℝ)
    {g : ι → ℝ → ℝ} (hg : ∀ k ∈ s, ContinuousOn (g k) (Set.Icc 0 1)) :
    bernsteinL2Coeff M (fun t ↦ ∑ k ∈ s, c k * g k t) =
      ∑ k ∈ s, c k • bernsteinL2Coeff M (g k) := by
  have hmom : MeasureTheory.momentVec 0 1 (fun t ↦ ∑ k ∈ s, c k * g k t) (bernsteinBasisFn M) =
      ∑ k ∈ s, c k • MeasureTheory.momentVec 0 1 (g k) (bernsteinBasisFn M) := by
    ext i
    rw [MeasureTheory.momentVec_apply, Finset.sum_apply]
    have hint : ∀ k ∈ s, IntervalIntegrable
        (fun t ↦ c k * (g k t * bernsteinBasisFn M i t)) MeasureTheory.volume 0 1 :=
      fun k hk ↦ (continuousOn_const.mul ((hg k hk).mul
        (continuousOn_bernsteinBasisFn M i _))).intervalIntegrable_of_Icc zero_le_one
    have hrew : (fun t ↦ (∑ k ∈ s, c k * g k t) * bernsteinBasisFn M i t) =
        fun t ↦ ∑ k ∈ s, c k * (g k t * bernsteinBasisFn M i t) := by
      ext t; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    rw [hrew, intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, MeasureTheory.momentVec_apply,
      intervalIntegral.integral_const_mul]
  rw [bernsteinL2Coeff_def, hmom, ← Matrix.mulVecLin_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, Matrix.mulVecLin_apply, ← bernsteinL2Coeff_def]

private lemma mulVec_transpose_of_bernsteinL2Coeff {M : ℕ} (T : (ℝ → ℝ) → (ℝ → ℝ))
    (hcont : ∀ i : Fin (M + 1), ContinuousOn (T (bernsteinBasisFn M i)) (Set.Icc 0 1))
    (c : Fin (M + 1) → ℝ) :
    (Matrix.of (fun i j ↦ bernsteinL2Coeff M (T (bernsteinBasisFn M i)) j))ᵀ *ᵥ c =
      bernsteinL2Coeff M (fun t ↦ ∑ i : Fin (M + 1), c i * T (bernsteinBasisFn M i) t) := by
  rw [bernsteinL2Coeff_finset_sum M Finset.univ c (fun i _ ↦ hcont i)]
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma bernsteinBasisFn_eq_eval (M : ℕ) (i : Fin (M + 1)) :
    bernsteinBasisFn M i = (bernsteinPolynomial ℝ M i).eval :=
  funext (bernsteinBasisFn_def M i)

private lemma natDegree_sum_bernsteinPolynomial_le (M : ℕ) (c : Fin (M + 1) → ℝ) :
    (∑ i : Fin (M + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ M i).natDegree ≤ M := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add, bernsteinPolynomial]
  have h1 : (((M.choose i : ℝ[X]) * Polynomial.X ^ (i : ℕ))).natDegree ≤ (i : ℕ) :=
    Polynomial.natDegree_mul_le.trans (by simp)
  have h2 : ((1 - Polynomial.X : ℝ[X]) ^ (M - (i : ℕ))).natDegree ≤ M - (i : ℕ) := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [show (1 - Polynomial.X : ℝ[X]) = (-1 : ℝ[X]) * Polynomial.X + 1 by ring]
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (M - (i : ℕ)) h1X
  exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma eval_sum_bernsteinPolynomial (M : ℕ) (c : Fin (M + 1) → ℝ) :
    (∑ i : Fin (M + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ M i).eval =
      MeasureTheory.l2Approx (bernsteinBasisFn M) c := by
  ext u
  simp only [MeasureTheory.l2Approx_def, bernsteinBasisFn_def, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]

end L2CoeffLinearity

/-! ### Operational Matrix of Riemann–Liouville Fractional Integration -/

section FractionalIntegration

/-- Operational matrix $P_M^{(\alpha)} \in \mathbb{R}^{(M + 1) \times (M + 1)}$ of left-sided
Riemann–Liouville fractional integration of order $\alpha$ anchored at $0$ in the degree-$M$
Bernstein basis: entry $(i, j)$ is the $j$-th continuous $L^2([0, 1])$ Bernstein projection
coefficient of $I_{0^+}^{\alpha} B_{i, M}$. -/
noncomputable def bernsteinFracIntOp (M : ℕ) (α : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    bernsteinL2Coeff M (MeasureTheory.riemannLiouvilleIntegral α 0 (bernsteinBasisFn M i)) j

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinFracIntOp`. -/
lemma bernsteinFracIntOp_def (M : ℕ) (α : ℝ) :
    bernsteinFracIntOp M α = Matrix.of fun i j ↦
      bernsteinL2Coeff M (MeasureTheory.riemannLiouvilleIntegral α 0 (bernsteinBasisFn M i)) j := by
  rfl

@[grind =]
theorem bernsteinFracIntOp_apply (M : ℕ) (α : ℝ) (i j : Fin (M + 1)) :
    bernsteinFracIntOp M α i j =
      bernsteinL2Coeff M (MeasureTheory.riemannLiouvilleIntegral α 0 (bernsteinBasisFn M i)) j := by
  rfl

private lemma riemannLiouvilleIntegral_finset_sum_continuous {ι : Type*} (s : Finset ι)
    {α a x : ℝ} (hα : 0 < α) (c : ι → ℝ) {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    MeasureTheory.riemannLiouvilleIntegral α a (fun u ↦ ∑ i ∈ s, c i * g i u) x =
      ∑ i ∈ s, c i * MeasureTheory.riemannLiouvilleIntegral α a (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MeasureTheory.riemannLiouvilleIntegral_zero α a x
  | insert i s hi ih =>
    have hi_int : MeasureTheory.RiemannLiouvilleIntegrable α a (c i • g i) x :=
      (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
        (hg i (Finset.mem_insert_self i s)).continuousOn).smul (c i)
    have hs_int : MeasureTheory.RiemannLiouvilleIntegrable α a
        (fun u ↦ ∑ j ∈ s, c j * g j u) x :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hα
        (continuousOn_finsetSum s fun j hj ↦
          continuousOn_const.mul (hg j (Finset.mem_insert_of_mem hj)).continuousOn)
    have hsplit : (fun u ↦ ∑ j ∈ insert i s, c j * g j u) =
        c i • g i + (fun u ↦ ∑ j ∈ s, c j * g j u) := by
      ext u; simp [Finset.sum_insert hi, Pi.smul_apply, smul_eq_mul]
    rw [hsplit, MeasureTheory.riemannLiouvilleIntegral_add hi_int hs_int,
      MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

/-- For every $\alpha > 0$ and every polynomial $p \in \mathbb{R}[X]$ with $\deg(p) \le M$,
$(P_M^{(\alpha)})^{\mathsf{T}} c_M(p)$ equals the exact continuous $L^2([0, 1])$ Bernstein
projection coefficient vector $c_M(I_{0^+}^{\alpha} p)$. -/
theorem bernsteinFracIntOp_transpose_mulVec_bernsteinL2Coeff (M : ℕ) {α : ℝ} (hα : 0 < α)
    {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    (bernsteinFracIntOp M α)ᵀ *ᵥ bernsteinL2Coeff M p.eval =
      bernsteinL2Coeff M (MeasureTheory.riemannLiouvilleIntegral α 0 p.eval) := by
  let c := bernsteinL2Coeff M p.eval
  have hcont : ∀ i : Fin (M + 1),
      ContinuousOn (MeasureTheory.riemannLiouvilleIntegral α 0 (bernsteinBasisFn M i))
        (Set.Icc 0 1) :=
    fun i ↦ MeasureTheory.continuousOn_riemannLiouvilleIntegral hα zero_le_one
      (continuousOn_bernsteinBasisFn M i _)
  rw [bernsteinFracIntOp_def,
    mulVec_transpose_of_bernsteinL2Coeff (MeasureTheory.riemannLiouvilleIntegral α 0) hcont c]
  have hp_eq : p.eval = fun u ↦ ∑ i : Fin (M + 1), c i * bernsteinBasisFn M i u := by
    ext u
    simpa only [MeasureTheory.l2Approx_def, c] using (l2Approx_bernsteinL2Coeff_eq_eval M hp u).symm
  congr 1; ext t; rw [hp_eq]
  exact (riemannLiouvilleIntegral_finset_sum_continuous Finset.univ hα c
    (fun i _ ↦ continuous_bernsteinBasisFn M i)).symm

private noncomputable def polyAntideriv0 (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

private lemma polyAntideriv0_derivative (p : ℝ[X]) : (polyAntideriv0 p).derivative = p := by
  rw [polyAntideriv0, Polynomial.derivative_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Polynomial.derivative_C_mul_X_pow]; push_cast
  rw [div_mul_cancel₀ _ hk1]

private lemma polyAntideriv0_natDegree_le {M : ℕ} {p : ℝ[X]} (hp : p.natDegree < M) :
    (polyAntideriv0 p).natDegree ≤ M := by
  rw [polyAntideriv0]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk_lt : k < p.natDegree + 1 := Finset.mem_range.mp hk
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]; omega

private lemma riemannLiouvilleIntegral_one_poly_eval {p : ℝ[X]} {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral 1 0 p.eval t = (polyAntideriv0 p).eval t := by
  rw [MeasureTheory.riemannLiouvilleIntegral_one, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht]
  have hderiv : ∀ u ∈ Set.uIcc 0 t,
      HasDerivAt (fun s ↦ (polyAntideriv0 p).eval s) (p.eval u) u := fun u _ ↦ by
    simpa only [polyAntideriv0_derivative] using (polyAntideriv0 p).hasDerivAt u
  have hz : (polyAntideriv0 p).eval 0 = 0 := by simp [polyAntideriv0, Polynomial.eval_finsetSum]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (p.continuous.intervalIntegrable 0 t), hz, sub_zero]

/-- **Order-$1$ polynomial exactness of `PaperLib.NumericalAnalysis.bernsteinFracIntOp`**: for
every real polynomial $p \in \mathbb{R}[X]$ of degree strictly less than $M$ and every $t \ge 0$,
the Bernstein operational matrix $(P_M^{(1)})^{\mathsf{T}}$ reproduces
$\int_0^t p(s)\,ds = (I_{0^+}^{1} p)(t)$ identically. -/
theorem bernsteinFracIntOp_one_exact {M : ℕ} {p : ℝ[X]} (hp : p.natDegree < M) {t : ℝ}
    (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral 1 0 p.eval t =
      MeasureTheory.l2Approx (bernsteinBasisFn M)
        ((bernsteinFracIntOp M 1)ᵀ *ᵥ bernsteinL2Coeff M p.eval) t := by
  rw [bernsteinFracIntOp_transpose_mulVec_bernsteinL2Coeff M one_pos hp.le,
    bernsteinL2Coeff_congr_Icc (fun s hs ↦ riemannLiouvilleIntegral_one_poly_eval hs.1),
    l2Approx_bernsteinL2Coeff_eq_eval M (polyAntideriv0_natDegree_le hp),
    riemannLiouvilleIntegral_one_poly_eval ht]

/-- **Degree-sharpness of order-$1$ fractional integration**: for every $M \in \mathbb{N}$, the
top-degree monomial $p(X) = X^M$ is not reproduced identically on $[0, 1]$ by
`PaperLib.NumericalAnalysis.bernsteinFracIntOp M 1`, since
$I_{0^+}^{1}(X^M)(t) = t^{M + 1} / (M + 1)$ has degree $M + 1$. -/
theorem bernsteinFracIntOp_one_not_exact_top_degree (M : ℕ) :
    ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      MeasureTheory.riemannLiouvilleIntegral 1 0 (Polynomial.X ^ M : ℝ[X]).eval t =
        MeasureTheory.l2Approx (bernsteinBasisFn M)
          ((bernsteinFracIntOp M 1)ᵀ *ᵥ
            bernsteinL2Coeff M (Polynomial.X ^ M : ℝ[X]).eval) t := by
  intro hexact
  let c := (bernsteinFracIntOp M 1)ᵀ *ᵥ bernsteinL2Coeff M (Polynomial.X ^ M : ℝ[X]).eval
  let Q : ℝ[X] := ∑ i : Fin (M + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ M i
  let P : ℝ[X] := polyAntideriv0 (Polynomial.X ^ M)
  have hQ_deg : Q.natDegree ≤ M := natDegree_sum_bernsteinPolynomial_le M c
  have hP_eq : P = Polynomial.C ((M + 1 : ℝ)⁻¹) * Polynomial.X ^ (M + 1) := by
    dsimp [P, polyAntideriv0]
    rw [Polynomial.natDegree_X_pow, Finset.sum_eq_single M]
    · simp [div_eq_mul_inv]
    · intro k _ hk; simp [Polynomial.coeff_X_pow, hk]
    · intro hM; exact False.elim (hM (Finset.mem_range.mpr (Nat.lt_succ_self M)))
  have hP_deg : P.natDegree = M + 1 := by
    rw [hP_eq]
    exact Polynomial.natDegree_C_mul_X_pow (M + 1) ((M + 1 : ℝ)⁻¹) (inv_ne_zero (by positivity))
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.Icc_infinite zero_lt_one).mono fun t ht ↦ by
      rw [Set.mem_ofPred_eq]
      dsimp only [P]
      rw [← riemannLiouvilleIntegral_one_poly_eval ht.1, hexact t ht,
        ← congrFun (eval_sum_bernsteinPolynomial M c) t])
  rw [hPQ] at hP_deg; omega

/-- Concrete degree-$1$, order-$1$ Bernstein fractional integration matrix witness:
$P_1^{(1)} = \begin{pmatrix} 1/12 & 7/12 \\ -1/12 & 5/12 \end{pmatrix}$. -/
theorem bernsteinFracIntOp_one_one :
    bernsteinFracIntOp 1 1 = ![![(1 / 12 : ℝ), 7 / 12], ![-1 / 12, 5 / 12]] := by
  have hinj := (posDef_bernsteinGram 1).mulVec_injective
  have hbern_int : ∀ (k j : ℕ), k ≤ 2 → j ≤ 1 →
      ∫ s in (0 : ℝ)..1,
        (bernsteinPolynomial ℝ 2 k).eval s * (bernsteinPolynomial ℝ 1 j).eval s =
        ((2 : ℕ).choose k * (1 : ℕ).choose j : ℝ) / (4 * ((3 : ℕ).choose (k + j) : ℝ)) := by
    intro k j hk hj
    simpa [(by norm_num : (2 : ℝ) + 1 + 1 = 4)] using
      Polynomial.integral_eval_bernsteinPolynomial_mul hk hj
  have hrow_aux : ∀ (i : Fin 2) (a b : ℝ) (v : Fin 2 → ℝ),
      ![![(1 / 3 : ℝ), 1 / 6], ![1 / 6, 1 / 3]] *ᵥ v =
        ![a * (1 / 6) + b * (1 / 12), a * (1 / 6) + b * (1 / 4)] →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        MeasureTheory.riemannLiouvilleIntegral 1 0 (bernsteinBasisFn 1 i) s =
          a * (bernsteinPolynomial ℝ 2 1).eval s + b * (bernsteinPolynomial ℝ 2 2).eval s) →
      bernsteinL2Coeff 1 (MeasureTheory.riemannLiouvilleIntegral 1 0 (bernsteinBasisFn 1 i)) = v :=
    fun i a b v hvec hrl ↦ hinj <| by
      rw [bernsteinGram_mulVec_bernsteinL2Coeff, bernsteinGram_one, hvec]
      ext j; rw [MeasureTheory.momentVec_apply]
      have hcg : (∫ s in (0 : ℝ)..1,
          MeasureTheory.riemannLiouvilleIntegral 1 0 (bernsteinBasisFn 1 i) s *
            bernsteinBasisFn 1 j s) =
          ∫ s in (0 : ℝ)..1,
            (a * ((bernsteinPolynomial ℝ 2 1).eval s * (bernsteinPolynomial ℝ 1 j).eval s) +
              b * ((bernsteinPolynomial ℝ 2 2).eval s * (bernsteinPolynomial ℝ 1 j).eval s)) := by
        refine intervalIntegral.integral_congr ?_
        rw [Set.uIcc_of_le zero_le_one]; intro s hs; dsimp only
        rw [hrl s hs, bernsteinBasisFn_def]; ring
      have hint (k : ℕ) (c : ℝ) : IntervalIntegrable
          (fun s ↦ c * ((bernsteinPolynomial ℝ 2 k).eval s * (bernsteinPolynomial ℝ 1 j).eval s))
          MeasureTheory.volume 0 1 :=
        (continuous_const.mul ((bernsteinPolynomial ℝ 2 k).continuous.mul
          (bernsteinPolynomial ℝ 1 j).continuous)).intervalIntegrable 0 1
      rw [hcg, intervalIntegral.integral_add (hint 1 a) (hint 2 b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      fin_cases j <;> {
        rw [hbern_int 1 _ (by omega) (by omega), hbern_int 2 _ (by omega) (by omega)]
        norm_num [Nat.choose]
      }
  have hrow0 := hrow_aux 0 2⁻¹ 2⁻¹ ![(1 / 12 : ℝ), 7 / 12]
    (by ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
    (fun s hs ↦ by
      rw [MeasureTheory.riemannLiouvilleIntegral_one,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
      have hd : ∀ u ∈ Set.uIcc 0 s,
          HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (bernsteinBasisFn 1 0 u) u := fun u _ ↦ by
        refine ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
        simp [bernsteinBasisFn_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_bernsteinBasisFn 1 0).intervalIntegrable 0 s)]
      simp [bernsteinPolynomial]; ring)
  have hrow1 := hrow_aux 1 0 2⁻¹ ![(-1 / 12 : ℝ), 5 / 12]
    (by ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num)
    (fun s hs ↦ by
      rw [MeasureTheory.riemannLiouvilleIntegral_one,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1]
      have hd : ∀ u ∈ Set.uIcc 0 s,
          HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) (bernsteinBasisFn 1 1 u) u := fun u _ ↦ by
        refine ((hasDerivAt_pow 2 u).div_const 2).congr_deriv ?_
        simp [bernsteinBasisFn_apply]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_bernsteinBasisFn 1 1).intervalIntegrable 0 s)]
      simp [bernsteinPolynomial]; ring)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bernsteinFracIntOp_apply, hrow0, hrow1]

end FractionalIntegration

/-! ### Operational Matrix of Caputo Fractional Differentiation -/

section CaputoDifferentiation

/-- General-ceiling left-sided Caputo fractional differential operator at anchor $0$:
equals the classical iterated derivative $f^{(\lceil \beta \rceil_+)}$ when
$\beta = \lceil \beta \rceil_+$, and the Caputo fractional derivative
${}^C D_{0^+}^{\lceil \beta \rceil_+, \beta} f$ otherwise. -/
noncomputable def caputoOp0 (β : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if β = (⌈β⌉₊ : ℝ) then iteratedDeriv ⌈β⌉₊ f t
    else MeasureTheory.caputoDerivOrder ⌈β⌉₊ β 0 f t

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.caputoOp0`. -/
lemma caputoOp0_def (β : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoOp0 β f t =
      have := Classical.propDecidable (β = (⌈β⌉₊ : ℝ))
      if β = (⌈β⌉₊ : ℝ) then iteratedDeriv ⌈β⌉₊ f t
      else MeasureTheory.caputoDerivOrder ⌈β⌉₊ β 0 f t := by rfl

@[simp, grind =]
theorem caputoOp0_natCast (k : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoOp0 (k : ℝ) f t = iteratedDeriv k f t := by
  rw [caputoOp0_def, Nat.ceil_natCast, ite_eq_left rfl]

/-- When $\beta \ne \lceil \beta \rceil_+$, `PaperLib.NumericalAnalysis.caputoOp0 β` reduces to
`MeasureTheory.caputoDerivOrder ⌈β⌉₊ β 0`. -/
theorem caputoOp0_of_ne_ceil {β : ℝ} (hβ : β ≠ (⌈β⌉₊ : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    caputoOp0 β f t = MeasureTheory.caputoDerivOrder ⌈β⌉₊ β 0 f t := by
  rw [caputoOp0_def, ite_eq_right hβ]

/-- On any open unit band $m - 1 < \beta < m$ ($m \in \mathbb{N}$),
`PaperLib.NumericalAnalysis.caputoOp0 β` agrees with
`MeasureTheory.caputoDerivOrder m β 0`. -/
theorem caputoOp0_eq_caputoDerivOrder {m : ℕ} {β : ℝ} (hlo : (m : ℝ) - 1 < β)
    (hhi : β < (m : ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    caputoOp0 β f t = MeasureTheory.caputoDerivOrder m β 0 f t := by
  have hceil : ⌈β⌉₊ = m := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact Nat.ceil_eq_zero.mpr (by simpa using hhi.le)
    · rw [Nat.ceil_eq_iff hm]
      exact ⟨by rwa [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm), Nat.cast_one], hhi.le⟩
  rw [caputoOp0_of_ne_ceil (by rw [hceil]; exact hhi.ne), hceil]

/-- Operational matrix $D_M^{(\beta)} \in \mathbb{R}^{(M + 1) \times (M + 1)}$ of left-sided
Caputo fractional differentiation of order $\beta$ anchored at $0$ in the degree-$M$ Bernstein
basis: entry $(i, j)$ is the $j$-th continuous $L^2([0, 1])$ Bernstein projection coefficient of
`PaperLib.NumericalAnalysis.caputoOp0 β (bernsteinBasisFn M i)`. -/
noncomputable def bernsteinCaputoOp (M : ℕ) (β : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦ bernsteinL2Coeff M (caputoOp0 β (bernsteinBasisFn M i)) j

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinCaputoOp`. -/
lemma bernsteinCaputoOp_def (M : ℕ) (β : ℝ) :
    bernsteinCaputoOp M β =
      Matrix.of fun i j ↦ bernsteinL2Coeff M (caputoOp0 β (bernsteinBasisFn M i)) j := by rfl

@[grind =]
theorem bernsteinCaputoOp_apply (M : ℕ) (β : ℝ) (i j : Fin (M + 1)) :
    bernsteinCaputoOp M β i j = bernsteinL2Coeff M (caputoOp0 β (bernsteinBasisFn M i)) j := by
  rfl

private lemma iteratedDeriv_eval_eq_eval_iterate_derivative (k : ℕ) (p : ℝ[X]) :
    iteratedDeriv k p.eval = (Polynomial.derivative^[k] p).eval := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    ext t
    have hd : deriv p.eval = p.derivative.eval := funext fun _ ↦ p.deriv
    rw [iteratedDeriv_succ', hd, ih p.derivative, Function.iterate_succ_apply]

private lemma natDegree_iterate_derivative_le (k : ℕ) (p : ℝ[X]) :
    (Polynomial.derivative^[k] p).natDegree ≤ p.natDegree := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih p.derivative).trans
      ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))

private lemma iteratedDeriv_finset_sum_poly_eval {ι : Type*} (s : Finset ι) (k : ℕ) (c : ι → ℝ)
    (q : ι → ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun u ↦ ∑ i ∈ s, c i * (q i).eval u) x =
      ∑ i ∈ s, c i * iteratedDeriv k (q i).eval x := by
  have hpoly : (fun u ↦ ∑ i ∈ s, c i * (q i).eval u) =
      (∑ i ∈ s, Polynomial.C (c i) * q i).eval := by
    ext u; simp [Polynomial.eval_finsetSum]
  have hiter : ∀ m : ℕ, ∀ r : ι → ℝ[X],
      Polynomial.derivative^[m] (∑ i ∈ s, Polynomial.C (c i) * r i) =
        ∑ i ∈ s, Polynomial.C (c i) * (Polynomial.derivative^[m] (r i)) := fun m ↦ by
    induction m with
    | zero => intro r; simp
    | succ m ih => intro r; simp [Function.iterate_succ_apply, ih]
  rw [hpoly, congrFun (iteratedDeriv_eval_eq_eval_iterate_derivative k _) x, hiter k q]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← congrFun (iteratedDeriv_eval_eq_eval_iterate_derivative k (q i)) x]

/-- For every $\beta \in \mathbb{R}$ and every polynomial $p \in \mathbb{R}[X]$ with
$\deg(p) \le M$, $(D_M^{(\beta)})^{\mathsf{T}} c_M(p)$ equals the exact continuous $L^2([0, 1])$
Bernstein projection coefficient vector of `PaperLib.NumericalAnalysis.caputoOp0 β p.eval`. -/
theorem bernsteinCaputoOp_transpose_mulVec_bernsteinL2Coeff (M : ℕ) (β : ℝ)
    {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    (bernsteinCaputoOp M β)ᵀ *ᵥ bernsteinL2Coeff M p.eval =
      bernsteinL2Coeff M (caputoOp0 β p.eval) := by
  let c := bernsteinL2Coeff M p.eval
  have hp_eq : p.eval = fun u ↦ ∑ i : Fin (M + 1), c i * (bernsteinPolynomial ℝ M i).eval u := by
    ext u
    simpa only [MeasureTheory.l2Approx_def, bernsteinBasisFn_def, c] using
      (l2Approx_bernsteinL2Coeff_eq_eval M hp u).symm
  by_cases hceil : β = (⌈β⌉₊ : ℝ)
  · have hcap_eq : ∀ f : ℝ → ℝ, caputoOp0 β f = iteratedDeriv ⌈β⌉₊ f :=
      fun f ↦ funext fun t ↦ by rw [caputoOp0_def, ite_eq_left hceil]
    have hcont : ∀ i : Fin (M + 1),
        ContinuousOn (caputoOp0 β (bernsteinBasisFn M i)) (Set.Icc 0 1) := fun i ↦ by
      rw [hcap_eq, bernsteinBasisFn_eq_eval, iteratedDeriv_eval_eq_eval_iterate_derivative]
      exact (Polynomial.derivative^[⌈β⌉₊] (bernsteinPolynomial ℝ M i)).continuous.continuousOn
    rw [bernsteinCaputoOp_def, mulVec_transpose_of_bernsteinL2Coeff (caputoOp0 β) hcont c]
    congr 1; ext t; simp_rw [hcap_eq, bernsteinBasisFn_eq_eval]; rw [hp_eq]
    exact (iteratedDeriv_finset_sum_poly_eval Finset.univ ⌈β⌉₊ c
      (fun i ↦ bernsteinPolynomial ℝ M i) t).symm
  · have hpos : 0 < (⌈β⌉₊ : ℝ) - β := sub_pos.mpr (lt_of_le_of_ne (Nat.le_ceil β) hceil)
    have hcap_eq : ∀ f : ℝ → ℝ, caputoOp0 β f = MeasureTheory.caputoDerivOrder ⌈β⌉₊ β 0 f :=
      fun f ↦ funext (caputoOp0_of_ne_ceil hceil f)
    have hcont : ∀ i : Fin (M + 1),
        ContinuousOn (caputoOp0 β (bernsteinBasisFn M i)) (Set.Icc 0 1) := fun i ↦ by
      rw [hcap_eq, funext (MeasureTheory.caputoDerivOrder_def ⌈β⌉₊ β 0 _),
        bernsteinBasisFn_eq_eval, iteratedDeriv_eval_eq_eval_iterate_derivative]
      exact MeasureTheory.continuousOn_riemannLiouvilleIntegral hpos zero_le_one
        (Polynomial.derivative^[⌈β⌉₊] (bernsteinPolynomial ℝ M i)).continuous.continuousOn
    rw [bernsteinCaputoOp_def, mulVec_transpose_of_bernsteinL2Coeff (caputoOp0 β) hcont c]
    congr 1; ext t
    simp_rw [hcap_eq, MeasureTheory.caputoDerivOrder_def, bernsteinBasisFn_eq_eval]
    have hder : iteratedDeriv ⌈β⌉₊ p.eval =
        fun u ↦ ∑ i : Fin (M + 1),
          c i * iteratedDeriv ⌈β⌉₊ (bernsteinPolynomial ℝ M i).eval u := by
      ext u; rw [hp_eq]
      exact iteratedDeriv_finset_sum_poly_eval Finset.univ ⌈β⌉₊ c
        (fun i ↦ bernsteinPolynomial ℝ M i) u
    rw [hder]
    exact (riemannLiouvilleIntegral_finset_sum_continuous Finset.univ hpos c fun i _ ↦ by
      rw [iteratedDeriv_eval_eq_eval_iterate_derivative]
      exact (Polynomial.derivative^[⌈β⌉₊] (bernsteinPolynomial ℝ M i)).continuous).symm

/-- **Integer-order polynomial exactness of `PaperLib.NumericalAnalysis.bernsteinCaputoOp`**: for
every $k \in \mathbb{N}$, every polynomial $p \in \mathbb{R}[X]$ with $\deg(p) \le M$, and every
$t \in \mathbb{R}$, $(D_M^{(k)})^{\mathsf{T}}$ reproduces the $k$-th derivative $p^{(k)}(t)$
identically. -/
theorem bernsteinCaputoOp_nat_exact (M k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ M) (t : ℝ) :
    iteratedDeriv k p.eval t =
      MeasureTheory.l2Approx (bernsteinBasisFn M)
        ((bernsteinCaputoOp M (k : ℝ))ᵀ *ᵥ bernsteinL2Coeff M p.eval) t := by
  rw [bernsteinCaputoOp_transpose_mulVec_bernsteinL2Coeff M (k : ℝ) hp,
    funext (caputoOp0_natCast k p.eval), iteratedDeriv_eval_eq_eval_iterate_derivative,
    l2Approx_bernsteinL2Coeff_eq_eval M ((natDegree_iterate_derivative_le k p).trans hp) t]

/-- For every $\beta > 0$ and every constant polynomial $p = C(a)$, the operational matrix
$(D_M^{(\beta)})^{\mathsf{T}}$ annihilates $c_M(C(a))$ identically. -/
theorem bernsteinCaputoOp_const_exact (M : ℕ) {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    (bernsteinCaputoOp M β)ᵀ *ᵥ bernsteinL2Coeff M (Polynomial.C a).eval = 0 := by
  have hdeg : (Polynomial.C a).natDegree ≤ M := by simp
  rw [bernsteinCaputoOp_transpose_mulVec_bernsteinL2Coeff M β hdeg]
  have hceil : 1 ≤ ⌈β⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hβ).ne'
  have hzero : caputoOp0 β (Polynomial.C a).eval = 0 := by
    ext t
    have heval : (Polynomial.C a).eval = fun _ : ℝ ↦ a := by ext s; simp
    rw [heval, caputoOp0_def]
    split_ifs
    · rw [iteratedDeriv_const, ite_eq_right (by omega), Pi.zero_apply]
    · simpa using MeasureTheory.caputoDerivOrder_const hceil β 0 a t
  rw [hzero, bernsteinL2Coeff_def, MeasureTheory.momentVec_zero_fun, Matrix.mulVec_zero]

/-- Concrete degree-$1$, order-$1$ Bernstein Caputo differentiation matrix witness:
$D_1^{(1)} = \begin{pmatrix} -1 & -1 \\ 1 & 1 \end{pmatrix}$. -/
theorem bernsteinCaputoOp_one_one :
    bernsteinCaputoOp 1 1 = ![![(-1 : ℝ), -1], ![1, 1]] := by
  have hcast : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  have hrow : ∀ (i : Fin 2) (v : Fin 2 → ℝ),
      (∀ t : ℝ, (bernsteinPolynomial ℝ 1 i).derivative.eval t =
        MeasureTheory.l2Approx (bernsteinBasisFn 1) v t) →
      bernsteinL2Coeff 1 (caputoOp0 1 (bernsteinBasisFn 1 i)) = v := fun i v hv ↦ by
    have heq : caputoOp0 1 (bernsteinBasisFn 1 i) = MeasureTheory.l2Approx (bernsteinBasisFn 1) v :=
      funext fun t ↦ by
        rw [hcast, caputoOp0_natCast, bernsteinBasisFn_eq_eval,
          congrFun (iteratedDeriv_eval_eq_eval_iterate_derivative 1 _) t]
        exact hv t
    rw [heq, bernsteinL2Coeff_linear_combination]
  have hrow0 := hrow 0 ![(-1 : ℝ), -1] fun t ↦ by
    simp [MeasureTheory.l2Approx_def, Fin.sum_univ_two, bernsteinBasisFn_apply, bernsteinPolynomial]
    ring
  have hrow1 := hrow 1 ![(1 : ℝ), 1] fun t ↦ by
    simp [MeasureTheory.l2Approx_def, Fin.sum_univ_two, bernsteinBasisFn_apply, bernsteinPolynomial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bernsteinCaputoOp_apply, hrow0, hrow1]

end CaputoDifferentiation

/-! ### Bivariate Tensor-Product Bernstein Basis and 3D Space-Time Operational Calculus -/

section TensorProductCalculus

/-- Bivariate degree-$M$ tensor-product Bernstein basis function
$\hat{\psi}_{i, j}(x, y) = B_{i, M}(x)\, B_{j, M}(y)$ indexed by
`idx : Fin (M + 1) × Fin (M + 1)`. -/
noncomputable def bernsteinTensor2D (M : ℕ) (idx : Fin (M + 1) × Fin (M + 1)) (x y : ℝ) : ℝ :=
  bernsteinBasisFn M idx.1 x * bernsteinBasisFn M idx.2 y

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinTensor2D`. -/
lemma bernsteinTensor2D_def (M : ℕ) (idx : Fin (M + 1) × Fin (M + 1)) (x y : ℝ) :
    bernsteinTensor2D M idx x y =
      bernsteinBasisFn M idx.1 x * bernsteinBasisFn M idx.2 y := by rfl

@[grind =]
theorem bernsteinTensor2D_apply (M : ℕ) (idx : Fin (M + 1) × Fin (M + 1)) (x y : ℝ) :
    bernsteinTensor2D M idx x y =
      bernsteinBasisFn M idx.1 x * bernsteinBasisFn M idx.2 y := by rfl

/-- Three-dimensional space-time Bernstein expansion
$\psi_M(t)^{\mathsf{T}} C \hat{\psi}_M(x, y) =
\sum_{i = 0}^{M} \sum_{(j, k)} C_{i, (j, k)} B_{i, M}(t) \hat{\psi}_{j, k}(x, y)$. -/
noncomputable def bernsteinExpansion3D (M : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) : ℝ :=
  ∑ i : Fin (M + 1), ∑ jk : Fin (M + 1) × Fin (M + 1),
    C i jk * bernsteinBasisFn M i t * bernsteinTensor2D M jk x y

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinExpansion3D`. -/
lemma bernsteinExpansion3D_def (M : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M C t x y =
      ∑ i : Fin (M + 1), ∑ jk : Fin (M + 1) × Fin (M + 1),
        C i jk * bernsteinBasisFn M i t * bernsteinTensor2D M jk x y := by rfl

@[simp, grind =]
theorem bernsteinExpansion3D_zero (M : ℕ) (t x y : ℝ) :
    bernsteinExpansion3D M 0 t x y = 0 := by simp [bernsteinExpansion3D_def]

/-- Additivity of `PaperLib.NumericalAnalysis.bernsteinExpansion3D` in the coefficient matrix
$C$. -/
@[simp, grind =]
theorem bernsteinExpansion3D_add (M : ℕ)
    (C₁ C₂ : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (C₁ + C₂) t x y =
      bernsteinExpansion3D M C₁ t x y + bernsteinExpansion3D M C₂ t x y := by
  simp only [bernsteinExpansion3D_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of `PaperLib.NumericalAnalysis.bernsteinExpansion3D` in the coefficient matrix
$C$. -/
@[simp, grind =]
theorem bernsteinExpansion3D_sub (M : ℕ)
    (C₁ C₂ : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (C₁ - C₂) t x y =
      bernsteinExpansion3D M C₁ t x y - bernsteinExpansion3D M C₂ t x y := by
  simp only [bernsteinExpansion3D_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `PaperLib.NumericalAnalysis.bernsteinExpansion3D` in the coefficient
matrix $C$. -/
@[simp, grind =]
theorem bernsteinExpansion3D_smul (M : ℕ) (r : ℝ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (r • C) t x y = r * bernsteinExpansion3D M C t x y := by
  simp only [bernsteinExpansion3D_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma eq_zero_of_sum_bernsteinBasisFn_eq_zero_on_Icc {M : ℕ} (d : Fin (M + 1) → ℝ)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin (M + 1), d i * bernsteinBasisFn M i s = 0) :
    ∀ i : Fin (M + 1), d i = 0 := by
  have hfun : ∑ i : Fin (M + 1),
      d i • (fun x : Set.Icc (0 : ℝ) 1 ↦ bernsteinBasisFn M i x.val) = 0 := by
    ext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hd x.val
        x.property
  exact fun i ↦ Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinBasisFn_Icc M) d hfun i

/-- **Unique coefficient theorem for 3D space-time Bernstein expansions**:
`PaperLib.NumericalAnalysis.bernsteinExpansion3D M C` vanishes identically on $[0, 1]^3$ if and
only if $C = 0$. -/
theorem bernsteinExpansion3D_eq_zero_iff (M : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      bernsteinExpansion3D M C t x y = 0) ↔ C = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have ht_zero : ∀ (i : Fin (M + 1)), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ∑ jk : Fin (M + 1) × Fin (M + 1), C i jk * bernsteinTensor2D M jk x y = 0 := by
      intro i x hx y hy
      refine eq_zero_of_sum_bernsteinBasisFn_eq_zero_on_Icc
        (fun r ↦ ∑ jk : Fin (M + 1) × Fin (M + 1), C r jk * bernsteinTensor2D M jk x y)
        (fun t ht ↦ ?_) i
      rw [← h t ht x hx y hy, bernsteinExpansion3D_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun jk _ ↦ by ring
    have hx_zero : ∀ (i j : Fin (M + 1)), ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ∑ k : Fin (M + 1), C i (j, k) * bernsteinBasisFn M k y = 0 := by
      intro i j y hy
      refine eq_zero_of_sum_bernsteinBasisFn_eq_zero_on_Icc
        (fun r ↦ ∑ k : Fin (M + 1), C i (r, k) * bernsteinBasisFn M k y) (fun x hx ↦ ?_) j
      have h0 := ht_zero i x hx y hy; rw [Fintype.sum_prod_type] at h0; rw [← h0]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [bernsteinTensor2D_def]; ring
    ext i ⟨j, k⟩
    exact eq_zero_of_sum_bernsteinBasisFn_eq_zero_on_Icc
      (fun r ↦ C i (j, r)) (fun y hy ↦ hx_zero i j y hy) k
  · rintro rfl; intro t _ x _ y _; exact bernsteinExpansion3D_zero M t x y

/-- Two 3D space-time Bernstein expansions agree on $[0, 1]^3$ if and only if their coefficient
matrices are equal. -/
theorem bernsteinExpansion3D_eq_iff (M : ℕ)
    (C₁ C₂ : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      bernsteinExpansion3D M C₁ t x y = bernsteinExpansion3D M C₂ t x y) ↔ C₁ = C₂ := by
  rw [← sub_eq_zero, ← bernsteinExpansion3D_eq_zero_iff M (C₁ - C₂)]
  simp only [bernsteinExpansion3D_sub, sub_eq_zero]

/-- Bivariate spatial Caputo operational matrix in the $x$-direction (acting on the right of a
space-time coefficient matrix as $C \cdot H_x^{(\beta)}$):
$(H_x^{(\beta)})_{(i_1, i_2), (j_1, j_2)} = \delta_{i_2, j_2} (D_M^{(\beta)})_{i_1, j_1}$. -/
noncomputable def bernsteinCaputo2DX (M : ℕ) (β : ℝ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.2 = j.2 then bernsteinCaputoOp M β i.1 j.1 else 0

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinCaputo2DX`. -/
lemma bernsteinCaputo2DX_def (M : ℕ) (β : ℝ) :
    bernsteinCaputo2DX M β =
      Matrix.of fun i j ↦ if i.2 = j.2 then bernsteinCaputoOp M β i.1 j.1 else 0 := by rfl

@[grind =]
theorem bernsteinCaputo2DX_apply (M : ℕ) (β : ℝ) (i j : Fin (M + 1) × Fin (M + 1)) :
    bernsteinCaputo2DX M β i j =
      if i.2 = j.2 then bernsteinCaputoOp M β i.1 j.1 else 0 := by rfl

/-- Bivariate spatial Caputo operational matrix in the $y$-direction (acting on the right of a
space-time coefficient matrix as $C \cdot H_y^{(\beta)}$):
$(H_y^{(\beta)})_{(i_1, i_2), (j_1, j_2)} = \delta_{i_1, j_1} (D_M^{(\beta)})_{i_2, j_2}$. -/
noncomputable def bernsteinCaputo2DY (M : ℕ) (β : ℝ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then bernsteinCaputoOp M β i.2 j.2 else 0

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinCaputo2DY`. -/
lemma bernsteinCaputo2DY_def (M : ℕ) (β : ℝ) :
    bernsteinCaputo2DY M β =
      Matrix.of fun i j ↦ if i.1 = j.1 then bernsteinCaputoOp M β i.2 j.2 else 0 := by rfl

@[grind =]
theorem bernsteinCaputo2DY_apply (M : ℕ) (β : ℝ) (i j : Fin (M + 1) × Fin (M + 1)) :
    bernsteinCaputo2DY M β i j =
      if i.1 = j.1 then bernsteinCaputoOp M β i.2 j.2 else 0 := by rfl

/-- Kronecker-product entry formula for the product of the $x$- and $y$-directional Caputo
operational matrices:
$(H_x^{(\alpha)} H_y^{(\beta)})_{(i_1, i_2), (j_1, j_2)} =
(D_M^{(\alpha)})_{i_1, j_1} (D_M^{(\beta)})_{i_2, j_2}$. -/
theorem bernsteinCaputo2DX_mul_bernsteinCaputo2DY_apply (M : ℕ) (α β : ℝ)
    (i j : Fin (M + 1) × Fin (M + 1)) :
    (bernsteinCaputo2DX M α * bernsteinCaputo2DY M β) i j =
      bernsteinCaputoOp M α i.1 j.1 * bernsteinCaputoOp M β i.2 j.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bernsteinCaputo2DX_apply, bernsteinCaputo2DY_apply]
  have h1 : ∀ p₁ : Fin (M + 1),
      (∑ p₂ : Fin (M + 1),
        (if i.2 = p₂ then bernsteinCaputoOp M α i.1 p₁ else 0) *
          (if p₁ = j.1 then bernsteinCaputoOp M β p₂ j.2 else 0)) =
      if p₁ = j.1 then bernsteinCaputoOp M α i.1 p₁ * bernsteinCaputoOp M β i.2 j.2 else 0 :=
    fun p₁ ↦ by
      rw [Finset.sum_eq_single i.2]
      · by_cases hp₁ : p₁ = j.1 <;> simp [hp₁]
      · intro p₂ _ hp₂; simp [hp₂.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
  simp_rw [h1]; simp

/-- The $x$- and $y$-directional bivariate Caputo operational matrices commute for all orders
$\alpha, \beta \in \mathbb{R}$. -/
theorem bernsteinCaputo2DX_mul_comm_bernsteinCaputo2DY (M : ℕ) (α β : ℝ) :
    bernsteinCaputo2DX M α * bernsteinCaputo2DY M β =
      bernsteinCaputo2DY M β * bernsteinCaputo2DX M α := by
  ext i j
  rw [bernsteinCaputo2DX_mul_bernsteinCaputo2DY_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [bernsteinCaputo2DY_apply, bernsteinCaputo2DX_apply]
  have h1 : ∀ p₁ : Fin (M + 1),
      (∑ p₂ : Fin (M + 1),
        (if i.1 = p₁ then bernsteinCaputoOp M β i.2 p₂ else 0) *
          (if p₂ = j.2 then bernsteinCaputoOp M α p₁ j.1 else 0)) =
      if i.1 = p₁ then bernsteinCaputoOp M β i.2 j.2 * bernsteinCaputoOp M α p₁ j.1 else 0 :=
    fun p₁ ↦ by
      rw [Finset.sum_eq_single j.2]
      · by_cases hp₁ : i.1 = p₁ <;> simp [hp₁]
      · intro p₂ _ hp₂; simp [hp₂]
      · intro hj; exact False.elim (hj (Finset.mem_univ _))
  simp_rw [h1]; simp [mul_comm]

/-- Space-time Bernstein coefficient matrix of a separable polynomial product
$p_t(t)\, p_x(x)\, p_y(y)$. -/
noncomputable def bernsteinSeparableMatrix (M : ℕ) (pt px py : ℝ[X]) :
    Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ :=
  Matrix.of fun i jk ↦
    bernsteinL2Coeff M pt.eval i * bernsteinL2Coeff M px.eval jk.1 *
      bernsteinL2Coeff M py.eval jk.2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinSeparableMatrix`. -/
lemma bernsteinSeparableMatrix_def (M : ℕ) (pt px py : ℝ[X]) :
    bernsteinSeparableMatrix M pt px py = Matrix.of fun i jk ↦
      bernsteinL2Coeff M pt.eval i * bernsteinL2Coeff M px.eval jk.1 *
        bernsteinL2Coeff M py.eval jk.2 := by rfl

@[grind =]
theorem bernsteinSeparableMatrix_apply (M : ℕ) (pt px py : ℝ[X]) (i : Fin (M + 1))
    (jk : Fin (M + 1) × Fin (M + 1)) :
    bernsteinSeparableMatrix M pt px py i jk =
      bernsteinL2Coeff M pt.eval i * bernsteinL2Coeff M px.eval jk.1 *
        bernsteinL2Coeff M py.eval jk.2 := by rfl

private lemma bernsteinExpansion3D_of_outer (M : ℕ) (ct cx cy : Fin (M + 1) → ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (Matrix.of fun i jk ↦ ct i * cx jk.1 * cy jk.2) t x y =
      MeasureTheory.l2Approx (bernsteinBasisFn M) ct t *
        MeasureTheory.l2Approx (bernsteinBasisFn M) cx x *
        MeasureTheory.l2Approx (bernsteinBasisFn M) cy y := by
  symm
  rw [MeasureTheory.l2Approx_def, MeasureTheory.l2Approx_def, MeasureTheory.l2Approx_def,
    bernsteinExpansion3D_def]
  simp only [Matrix.of_apply, Fintype.sum_prod_type, bernsteinTensor2D_def]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ a b : ℝ, a * (∑ j : Fin (M + 1), cx j * bernsteinBasisFn M j x) * b =
      ∑ j : Fin (M + 1), a * (cx j * bernsteinBasisFn M j x) * b := by
    intro a b; rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Exact separable polynomial reproduction**: when $\deg(p_t), \deg(p_x), \deg(p_y) \le M$,
`PaperLib.NumericalAnalysis.bernsteinExpansion3D` applied to
`PaperLib.NumericalAnalysis.bernsteinSeparableMatrix M pt px py` reproduces
$p_t(t)\, p_x(x)\, p_y(y)$ for all $t, x, y \in \mathbb{R}$. -/
theorem bernsteinExpansion3D_separable (M : ℕ) {pt px py : ℝ[X]}
    (hpt : pt.natDegree ≤ M) (hpx : px.natDegree ≤ M) (hpy : py.natDegree ≤ M) (t x y : ℝ) :
    bernsteinExpansion3D M (bernsteinSeparableMatrix M pt px py) t x y =
      pt.eval t * px.eval x * py.eval y := by
  rw [bernsteinSeparableMatrix_def, bernsteinExpansion3D_of_outer,
    l2Approx_bernsteinL2Coeff_eq_eval M hpt t,
    l2Approx_bernsteinL2Coeff_eq_eval M hpx x,
    l2Approx_bernsteinL2Coeff_eq_eval M hpy y]

/-- **Exact order-$1$ time-integration action on separable polynomials**: when
$\deg(p_t) < M$, $\deg(p_x) \le M$, $\deg(p_y) \le M$, and $t \ge 0$, left-multiplying
`PaperLib.NumericalAnalysis.bernsteinSeparableMatrix M pt px py` by $(P_M^{(1)})^{\mathsf{T}}$
evaluates to $(I_{0^+}^{1} p_t)(t)\, p_x(x)\, p_y(y)$. -/
theorem bernsteinExpansion3D_mul_fracIntOp_one {M : ℕ} {pt px py : ℝ[X]}
    (hpt : pt.natDegree < M) (hpx : px.natDegree ≤ M) (hpy : py.natDegree ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    bernsteinExpansion3D M
        ((bernsteinFracIntOp M 1)ᵀ * bernsteinSeparableMatrix M pt px py) t x y =
      MeasureTheory.riemannLiouvilleIntegral 1 0 pt.eval t * px.eval x * py.eval y := by
  have hmat : (bernsteinFracIntOp M 1)ᵀ * bernsteinSeparableMatrix M pt px py =
      Matrix.of fun i jk ↦
        (((bernsteinFracIntOp M 1)ᵀ *ᵥ bernsteinL2Coeff M pt.eval) i) *
          bernsteinL2Coeff M px.eval jk.1 * bernsteinL2Coeff M py.eval jk.2 := by
    ext i jk
    simp only [Matrix.mul_apply, bernsteinSeparableMatrix_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hmat, bernsteinExpansion3D_of_outer, ← bernsteinFracIntOp_one_exact hpt ht,
    l2Approx_bernsteinL2Coeff_eq_eval M hpx x,
    l2Approx_bernsteinL2Coeff_eq_eval M hpy y]

private lemma l2Approx_caputoOp_transpose_mulVec_eq_iteratedDeriv (M k : ℕ)
    (c : Fin (M + 1) → ℝ) (s : ℝ) :
    MeasureTheory.l2Approx (bernsteinBasisFn M)
        ((bernsteinCaputoOp M (k : ℝ))ᵀ *ᵥ c) s =
      iteratedDeriv k (MeasureTheory.l2Approx (bernsteinBasisFn M) c) s := by
  let P : ℝ[X] := ∑ i : Fin (M + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ M i
  have hP_eval : P.eval = MeasureTheory.l2Approx (bernsteinBasisFn M) c :=
    eval_sum_bernsteinPolynomial M c
  have hc_eq : bernsteinL2Coeff M P.eval = c := by
    rw [hP_eval, bernsteinL2Coeff_linear_combination]
  rw [← hP_eval, bernsteinCaputoOp_nat_exact M k (natDegree_sum_bernsteinPolynomial_le M c) s,
    hc_eq]

/-- **Exact integer-order time-differentiation action**: for every $k \in \mathbb{N}$ and every
coefficient matrix $C$, left-multiplying $C$ by $(D_M^{(k)})^{\mathsf{T}}$ differentiates
`PaperLib.NumericalAnalysis.bernsteinExpansion3D M C` $k$ times with respect to $t$. -/
theorem bernsteinExpansion3D_mul_caputoOp_nat (M k : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M ((bernsteinCaputoOp M (k : ℝ))ᵀ * C) t x y =
      iteratedDeriv k (fun s ↦ bernsteinExpansion3D M C s x y) t := by
  let Q : Fin (M + 1) × Fin (M + 1) → ℝ[X] :=
    fun jk ↦ ∑ i : Fin (M + 1), Polynomial.C (C i jk) * bernsteinPolynomial ℝ M i
  have hQ_eval : ∀ jk, (Q jk).eval =
      MeasureTheory.l2Approx (bernsteinBasisFn M) (fun i ↦ C i jk) :=
    fun jk ↦ eval_sum_bernsteinPolynomial M (fun i ↦ C i jk)
  have hrew : ∀ s : ℝ, bernsteinExpansion3D M C s x y =
      ∑ jk : Fin (M + 1) × Fin (M + 1), bernsteinTensor2D M jk x y * (Q jk).eval s := fun s ↦ by
    simp_rw [fun jk ↦ congrFun (hQ_eval jk) s]; rw [bernsteinExpansion3D_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    rw [MeasureTheory.l2Approx_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [show (fun s ↦ bernsteinExpansion3D M C s x y) = _ from funext hrew,
    iteratedDeriv_finset_sum_poly_eval Finset.univ k (fun jk ↦ bernsteinTensor2D M jk x y) Q t]
  simp_rw [hQ_eval, ← l2Approx_caputoOp_transpose_mulVec_eq_iteratedDeriv]
  rw [bernsteinExpansion3D_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  rw [MeasureTheory.l2Approx_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]; ring

/-- **Exact integer-order $x$-differentiation action**: for every $k \in \mathbb{N}$ and every
coefficient matrix $C$, right-multiplying $C$ by
`PaperLib.NumericalAnalysis.bernsteinCaputo2DX M (k : ℝ)` differentiates
`PaperLib.NumericalAnalysis.bernsteinExpansion3D M C` $k$ times with respect to $x$. -/
theorem bernsteinExpansion3D_mul_caputo2DX_nat (M k : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (C * bernsteinCaputo2DX M (k : ℝ)) t x y =
      iteratedDeriv k (fun s ↦ bernsteinExpansion3D M C t s y) x := by
  have hmul : ∀ (i q₁ q₂ : Fin (M + 1)),
      (C * bernsteinCaputo2DX M (k : ℝ)) i (q₁, q₂) =
        ((bernsteinCaputoOp M (k : ℝ))ᵀ *ᵥ (fun p₁ ↦ C i (p₁, q₂))) q₁ := fun i q₁ q₂ ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [bernsteinCaputo2DX_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_eq_single q₂]
    · simp [mul_comm]
    · intro p₂ _ hp₂; simp [hp₂]
    · intro hq₂; exact False.elim (hq₂ (Finset.mem_univ _))
  let Q : Fin (M + 1) × Fin (M + 1) → ℝ[X] :=
    fun iq₂ ↦ ∑ p₁ : Fin (M + 1), Polynomial.C (C iq₂.1 (p₁, iq₂.2)) * bernsteinPolynomial ℝ M p₁
  have hQ_eval : ∀ iq₂, (Q iq₂).eval =
      MeasureTheory.l2Approx (bernsteinBasisFn M) (fun p₁ ↦ C iq₂.1 (p₁, iq₂.2)) :=
    fun iq₂ ↦ eval_sum_bernsteinPolynomial M (fun p₁ ↦ C iq₂.1 (p₁, iq₂.2))
  have hrew : ∀ s : ℝ, bernsteinExpansion3D M C t s y =
      ∑ iq₂ : Fin (M + 1) × Fin (M + 1),
        (bernsteinBasisFn M iq₂.1 t * bernsteinBasisFn M iq₂.2 y) * (Q iq₂).eval s := fun s ↦ by
    simp_rw [fun iq₂ ↦ congrFun (hQ_eval iq₂) s]; rw [bernsteinExpansion3D_def]
    simp only [Fintype.sum_prod_type, bernsteinTensor2D_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [MeasureTheory.l2Approx_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₁ _ ↦ by ring
  rw [show (fun s ↦ bernsteinExpansion3D M C t s y) = _ from funext hrew,
    iteratedDeriv_finset_sum_poly_eval Finset.univ k
      (fun iq₂ : Fin (M + 1) × Fin (M + 1) ↦
        bernsteinBasisFn M iq₂.1 t * bernsteinBasisFn M iq₂.2 y) Q x]
  simp_rw [hQ_eval, ← l2Approx_caputoOp_transpose_mulVec_eq_iteratedDeriv]
  rw [bernsteinExpansion3D_def]; simp only [Fintype.sum_prod_type, bernsteinTensor2D_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [MeasureTheory.l2Approx_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q₁ _ ↦ by rw [hmul i q₁ q₂]; ring

private lemma bernsteinExpansion3D_submatrix_swap (M : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (C.submatrix id Prod.swap) t y x =
      bernsteinExpansion3D M C t x y := by
  rw [bernsteinExpansion3D_def, bernsteinExpansion3D_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk,
    bernsteinTensor2D_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Exact integer-order $y$-differentiation action**: for every $k \in \mathbb{N}$ and every
coefficient matrix $C$, right-multiplying $C$ by
`PaperLib.NumericalAnalysis.bernsteinCaputo2DY M (k : ℝ)` differentiates
`PaperLib.NumericalAnalysis.bernsteinExpansion3D M C` $k$ times with respect to $y$. -/
theorem bernsteinExpansion3D_mul_caputo2DY_nat (M k : ℕ)
    (C : Matrix (Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℝ) (t x y : ℝ) :
    bernsteinExpansion3D M (C * bernsteinCaputo2DY M (k : ℝ)) t x y =
      iteratedDeriv k (fun s ↦ bernsteinExpansion3D M C t x s) y := by
  have hswap : (C * bernsteinCaputo2DY M (k : ℝ)).submatrix id Prod.swap =
      C.submatrix id Prod.swap * bernsteinCaputo2DX M (k : ℝ) := by
    ext i ⟨q₁, q₂⟩
    simp only [Matrix.submatrix_apply, id_eq, Prod.swap_prod_mk, Matrix.mul_apply,
      Fintype.sum_prod_type, bernsteinCaputo2DY_apply, bernsteinCaputo2DX_apply]
    rw [Finset.sum_comm]
  rw [← bernsteinExpansion3D_submatrix_swap M _ t x y, hswap,
    bernsteinExpansion3D_mul_caputo2DX_nat]
  congr 1; ext s
  exact bernsteinExpansion3D_submatrix_swap M C t x s

end TensorProductCalculus

end PaperLib.NumericalAnalysis
