module

public import PaperLib.Analysis.Polynomial.Bernstein
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares

/-!
# Bernstein Basis Functions, Gram Matrix, and Continuous $L^2([0, 1])$ Projection

Continuous $L^2([0, 1])$ least-squares approximation in the degree-$M$ Bernstein polynomial basis
$\{B_{i, M}\}_{i=0}^M$: basis functions `PaperLib.NumericalAnalysis.bernsteinBasisFn`, linear
independence over $\mathbb{R}$ and on $[0, 1]$, spanning of polynomials of degree at most $M$,
the closed-form positive-definite Bernstein Gram matrix
`PaperLib.NumericalAnalysis.bernsteinGram`, the $L^2([0, 1])$ projection coefficient map
`PaperLib.NumericalAnalysis.bernsteinL2Coeff`, exact reproduction of polynomials of degree at most
$M$, and concrete low-degree examples.

## Main definitions

* `PaperLib.NumericalAnalysis.bernsteinBasisFn`: the $i$-th degree-$M$ Bernstein basis function
  $B_{i, M}$ on $\mathbb{R}$.
* `PaperLib.NumericalAnalysis.bernsteinGram`: the $(M + 1) \times (M + 1)$ continuous $L^2([0, 1])$
  Gram matrix of the degree-$M$ Bernstein basis.
* `PaperLib.NumericalAnalysis.bernsteinL2Coeff`: the continuous $L^2([0, 1])$ Bernstein
  least-squares coefficient vector $c_M(f) = G_M^{-1} \mu_M(f)$.

## Main results

* `PaperLib.NumericalAnalysis.bernsteinBasisFn_def`,
  `PaperLib.NumericalAnalysis.bernsteinBasisFn_apply`,
  `PaperLib.NumericalAnalysis.continuous_bernsteinBasisFn`,
  `PaperLib.NumericalAnalysis.continuousOn_bernsteinBasisFn`,
  `PaperLib.NumericalAnalysis.bernsteinBasisFn_nonneg`,
  `PaperLib.NumericalAnalysis.sum_bernsteinBasisFn_eq_one`
* `PaperLib.NumericalAnalysis.linearIndependent_bernsteinPolynomial_real`,
  `PaperLib.NumericalAnalysis.linearIndependent_bernsteinBasisFn_Icc`,
  `PaperLib.NumericalAnalysis.linearIndependent_bernsteinBasisFn`,
  `PaperLib.NumericalAnalysis.mem_span_bernsteinPolynomial_of_natDegree_le`,
  `PaperLib.NumericalAnalysis.exists_bernsteinBasisFn_expansion_of_natDegree_le`
* `PaperLib.NumericalAnalysis.bernsteinGram_def`,
  `PaperLib.NumericalAnalysis.bernsteinGram_apply`,
  `PaperLib.NumericalAnalysis.bernsteinGram_transpose`,
  `PaperLib.NumericalAnalysis.posDef_bernsteinGram`,
  `PaperLib.NumericalAnalysis.isUnit_det_bernsteinGram`,
  `PaperLib.NumericalAnalysis.bernsteinGram_mul_inv`,
  `PaperLib.NumericalAnalysis.bernsteinGram_inv_mul`
* `PaperLib.NumericalAnalysis.bernsteinL2Coeff_def`,
  `PaperLib.NumericalAnalysis.bernsteinGram_mulVec_bernsteinL2Coeff`,
  `PaperLib.NumericalAnalysis.isL2LeastSquaresCoeff_bernsteinL2Coeff`,
  `PaperLib.NumericalAnalysis.bernsteinL2Coeff_linear_combination`,
  `PaperLib.NumericalAnalysis.l2Approx_bernsteinL2Coeff_eq_eval`
* `PaperLib.NumericalAnalysis.bernsteinGram_one`

## References

* R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*,
  Comput. Aided Geom. Design **29** (2012), 379–419, DOI `10.1016/j.cagd.2012.03.001`.
* A. Saadatmandi, *Bernstein operational matrix of fractional derivatives and its applications*,
  Appl. Math. Model. **38** (2013), 1365–1372, DOI `10.1016/j.apm.2013.08.007`.
* K. Maleknejad, E. Hashemizadeh, and B. Basirat, *Computational method based on Bernstein
  operational matrices for nonlinear Volterra–Fredholm–Hammerstein integral equations*,
  Commun. Nonlinear Sci. Numer. Simul. **17** (2011), 52–61, DOI `10.1016/j.cnsns.2011.04.023`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer-Verlag, Berlin, 1993, DOI `10.1007/978-3-662-02888-9`,
  ISBN `978-3-540-50627-0`.
* M. J. D. Powell, *Approximation Theory and Methods*, Cambridge University Press, 1981,
  DOI `10.1017/cbo9781139171502`, ISBN `978-0-521-29514-7`.
* Rohollah Bakhshandeh-Chamazkoti, Mohsen Alipour, *Lie symmetries reduction and spectral
  methods on the fractional two-dimensional heat equation*, arXiv:2204.08028 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.NumericalAnalysis

section BasisFunctions

/-- The $i$-th degree-$M$ Bernstein basis function $B_{i, M}(t) = \binom{M}{i} t^i (1 - t)^{M - i}$
on $\mathbb{R}$, indexed by `i : Fin (M + 1)`. -/
noncomputable def bernsteinBasisFn (M : ℕ) (i : Fin (M + 1)) (t : ℝ) : ℝ :=
  (bernsteinPolynomial ℝ M i).eval t

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinBasisFn`. -/
lemma bernsteinBasisFn_def (M : ℕ) (i : Fin (M + 1)) (t : ℝ) :
    bernsteinBasisFn M i t = (bernsteinPolynomial ℝ M i).eval t := by rfl

/-- Closed-form algebraic expansion of `PaperLib.NumericalAnalysis.bernsteinBasisFn`. -/
@[simp, grind =]
theorem bernsteinBasisFn_apply (M : ℕ) (i : Fin (M + 1)) (t : ℝ) :
    bernsteinBasisFn M i t = (M.choose i : ℝ) * t ^ (i : ℕ) * (1 - t) ^ (M - i) := by
  simp [bernsteinBasisFn_def, bernsteinPolynomial]

/-- Every Bernstein basis function `PaperLib.NumericalAnalysis.bernsteinBasisFn M i` is
continuous on $\mathbb{R}$. -/
theorem continuous_bernsteinBasisFn (M : ℕ) (i : Fin (M + 1)) :
    Continuous (bernsteinBasisFn M i) :=
  (bernsteinPolynomial ℝ M i).continuous

/-- Every Bernstein basis function `PaperLib.NumericalAnalysis.bernsteinBasisFn M i` is
continuous on any set `s : Set ℝ`. -/
theorem continuousOn_bernsteinBasisFn (M : ℕ) (i : Fin (M + 1)) (s : Set ℝ) :
    ContinuousOn (bernsteinBasisFn M i) s :=
  (continuous_bernsteinBasisFn M i).continuousOn

/-- Nonnegativity of `PaperLib.NumericalAnalysis.bernsteinBasisFn M i t` for $t \in [0, 1]$. -/
theorem bernsteinBasisFn_nonneg (M : ℕ) (i : Fin (M + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBasisFn M i t :=
  Polynomial.bernsteinPolynomial_eval_nonneg ht.1 ht.2

/-- Partition of unity $\sum_{i = 0}^{M} B_{i, M}(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem sum_bernsteinBasisFn_eq_one (M : ℕ) (t : ℝ) :
    ∑ i : Fin (M + 1), bernsteinBasisFn M i t = 1 := by
  have hsum : ∑ i : Fin (M + 1), bernsteinPolynomial ℝ M i = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ bernsteinPolynomial ℝ M k)]
    exact bernsteinPolynomial.sum ℝ M
  have heval := congrArg (Polynomial.eval t) hsum
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval
  simpa only [bernsteinBasisFn_def] using heval

end BasisFunctions

section LinearIndependenceAndSpan

private lemma bernsteinPolynomial_real_natDegree_le (M : ℕ) (i : Fin (M + 1)) :
    (bernsteinPolynomial ℝ M i).natDegree ≤ M := by
  have hi : (i : ℕ) ≤ M := Nat.lt_succ_iff.mp i.isLt
  rw [bernsteinPolynomial]
  have h1 : (((M.choose i : ℝ[X]) * Polynomial.X ^ (i : ℕ))).natDegree ≤ (i : ℕ) := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  have h2 : ((1 - Polynomial.X : ℝ[X]) ^ (M - (i : ℕ))).natDegree ≤ M - (i : ℕ) := by
    refine (Polynomial.natDegree_pow_le).trans ?_
    have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      have hdeg : (1 - Polynomial.X : ℝ[X]) = (-1 : ℝ[X]) * Polynomial.X + 1 := by ring
      rw [hdeg]
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (M - (i : ℕ)) h1X
  exact (Polynomial.natDegree_mul_le).trans (by omega)

private lemma bernsteinPolynomial_real_mem_degreeLT (M : ℕ) (i : Fin (M + 1)) :
    bernsteinPolynomial ℝ M i ∈ Polynomial.degreeLT ℝ (M + 1) := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : bernsteinPolynomial ℝ M i = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (bernsteinPolynomial_real_natDegree_le M i))

private lemma linearIndependent_bernsteinPolynomial_real_aux (M k : ℕ) (hk : k ≤ M + 1) :
    LinearIndependent ℝ (fun i : Fin k ↦ bernsteinPolynomial ℝ M i) := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    apply linearIndependent_finSucc'.mpr
    refine ⟨ih (Nat.le_of_lt hk), ?_⟩
    have hkm : k ≤ M := Nat.add_le_add_iff_right.mp hk
    simp only [Fin.val_last, Fin.init_def]
    apply Submodule.notMem_span_of_apply_notMem_span_image (@Polynomial.derivative ℝ _ ^ (M - k))
    simp only [not_exists, not_and, Submodule.mem_map, Submodule.span_image _]
    intro p hp
    apply_fun Polynomial.eval (1 : ℝ)
    simp only [pow_apply_eq_iterate, ne_eq]
    suffices h0 : (Polynomial.derivative^[M - k] p).eval 1 = 0 by
      rw [h0]
      exact (bernsteinPolynomial.iterate_derivative_at_1_ne_zero ℝ M k hkm).symm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
      rintro ⟨a, ha⟩
      exact bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt ℝ M
        ((tsub_lt_tsub_iff_left_of_le hkm).mpr ha)
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]

/-- The degree-$M$ Bernstein polynomials $\{b_{M, i}\}_{i=0}^M$ in $\mathbb{R}[X]$ are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_bernsteinPolynomial_real (M : ℕ) :
    LinearIndependent ℝ (fun i : Fin (M + 1) ↦ bernsteinPolynomial ℝ M i) :=
  linearIndependent_bernsteinPolynomial_real_aux M (M + 1) le_rfl

/-- On $[0, 1]$, the restrictions of the degree-$M$ Bernstein basis functions are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_bernsteinBasisFn_Icc (M : ℕ) :
    LinearIndependent ℝ (fun i (x : Set.Icc (0 : ℝ) 1) ↦ bernsteinBasisFn M i x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  let p : ℝ[X] := ∑ i : Fin (M + 1), d i • bernsteinPolynomial ℝ M i
  have hinf : {x : ℝ | p.eval x = (0 : ℝ[X]).eval x}.Infinite :=
    (Set.Icc_infinite zero_lt_one).mono fun x hx ↦ by
      have h0 := congrFun hd ⟨x, hx⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        bernsteinBasisFn_def] at h0
      simpa only [Set.mem_ofPred_eq, p, Polynomial.eval_finsetSum, Polynomial.eval_smul,
        smul_eq_mul, Polynomial.eval_zero] using h0
  have hp0 : p = 0 := Polynomial.eq_of_infinite_eval_eq p 0 hinf
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinPolynomial_real M)) d hp0

/-- The degree-$M$ Bernstein basis functions `PaperLib.NumericalAnalysis.bernsteinBasisFn M` are
linearly independent over $\mathbb{R}$ as functions $\mathbb{R} \to \mathbb{R}$. -/
theorem linearIndependent_bernsteinBasisFn (M : ℕ) :
    LinearIndependent ℝ (bernsteinBasisFn M) := by
  rw [Fintype.linearIndependent_iff]
  intro d hd
  have hIcc :
      ∑ i : Fin (M + 1), d i • (fun x : Set.Icc (0 : ℝ) 1 ↦ bernsteinBasisFn M i x.val) = 0 := by
    ext x
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun hd x.val
  exact (Fintype.linearIndependent_iff.mp (linearIndependent_bernsteinBasisFn_Icc M)) d hIcc

/-- Every real polynomial $p \in \mathbb{R}[X]$ with $\deg(p) \le M$ belongs to the
$\mathbb{R}$-linear span of the degree-$M$ Bernstein polynomials. -/
theorem mem_span_bernsteinPolynomial_of_natDegree_le (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ M) :
    p ∈ Submodule.span ℝ (Set.range fun i : Fin (M + 1) ↦ bernsteinPolynomial ℝ M i) := by
  let v : Fin (M + 1) → Polynomial.degreeLT ℝ (M + 1) :=
    fun i ↦ ⟨bernsteinPolynomial ℝ M i, bernsteinPolynomial_real_mem_degreeLT M i⟩
  have hfd : FiniteDimensional ℝ (Polynomial.degreeLT ℝ (M + 1)) :=
    (Polynomial.degreeLTEquiv ℝ (M + 1)).symm.finiteDimensional
  have hv_li : LinearIndependent ℝ v := by
    have hcomp : (Submodule.subtype (Polynomial.degreeLT ℝ (M + 1))) ∘ v =
        fun i : Fin (M + 1) ↦ bernsteinPolynomial ℝ M i := rfl
    exact LinearIndependent.of_comp (Submodule.subtype (Polynomial.degreeLT ℝ (M + 1)))
      (by simpa only [hcomp] using linearIndependent_bernsteinPolynomial_real M)
  have hfin : Module.finrank ℝ (Polynomial.degreeLT ℝ (M + 1)) = Fintype.card (Fin (M + 1)) := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ (M + 1)), Module.finrank_fin_fun,
      Fintype.card_fin]
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv_li, hfin]
  have hp_mem : p ∈ Polynomial.degreeLT ℝ (M + 1) := by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : p = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  have hmem : (⟨p, hp_mem⟩ : Polynomial.degreeLT ℝ (M + 1)) ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]; trivial
  have hmap := Submodule.apply_mem_span_image_of_mem_span
    (Submodule.subtype (Polynomial.degreeLT ℝ (M + 1))) hmem
  have himg : (Submodule.subtype (Polynomial.degreeLT ℝ (M + 1))) '' Set.range v =
      Set.range (fun i : Fin (M + 1) ↦ bernsteinPolynomial ℝ M i) := by
    rw [← Set.range_comp]; rfl
  rwa [himg] at hmap

/-- Every real polynomial $p \in \mathbb{R}[X]$ with $\deg(p) \le M$ admits a global pointwise
expansion $p(x) = \sum_{i = 0}^{M} c_i B_{i, M}(x)$ for all $x \in \mathbb{R}$. -/
theorem exists_bernsteinBasisFn_expansion_of_natDegree_le (M : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ M) :
    ∃ c : Fin (M + 1) → ℝ, ∀ x : ℝ, p.eval x = ∑ i : Fin (M + 1), c i * bernsteinBasisFn M i x := by
  have hmem := mem_span_bernsteinPolynomial_of_natDegree_le M hp
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨c, fun x ↦ ?_⟩
  have heval := congrArg (Polynomial.eval x) hc.symm
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] at heval
  simpa only [bernsteinBasisFn_def] using heval

end LinearIndependenceAndSpan

section GramMatrixAndProjection

/-- The $(M + 1) \times (M + 1)$ continuous $L^2([0, 1])$ Gram matrix of the degree-$M$ Bernstein
basis, defined by $G_{M}(i, j) = \int_0^1 B_{i, M}(t)\, B_{j, M}(t)\,dt$. -/
noncomputable def bernsteinGram (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  MeasureTheory.gramMatrix 0 1 (bernsteinBasisFn M)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinGram`. -/
lemma bernsteinGram_def (M : ℕ) :
    bernsteinGram M = MeasureTheory.gramMatrix 0 1 (bernsteinBasisFn M) := by rfl

/-- Closed-form entry formula for the Bernstein Gram matrix:
$G_M(i, j) = \frac{\binom{M}{i}\binom{M}{j}}{(2M + 1)\binom{2M}{i + j}}$. -/
theorem bernsteinGram_apply (M : ℕ) (i j : Fin (M + 1)) :
    bernsteinGram M i j =
      (M.choose i * M.choose j : ℝ) / ((2 * M + 1 : ℝ) * ((2 * M).choose (i + j) : ℝ)) := by
  rw [bernsteinGram_def, MeasureTheory.gramMatrix_apply]
  have hint := Polynomial.integral_eval_bernsteinPolynomial_mul
    (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)
  have h2m : M + M = 2 * M := (two_mul M).symm
  simp only [bernsteinBasisFn_def]
  rw [hint, h2m]
  ring

/-- Symmetry of the Bernstein Gram matrix: $G_M^{\mathsf{T}} = G_M$. -/
@[simp, grind =]
theorem bernsteinGram_transpose (M : ℕ) : (bernsteinGram M)ᵀ = bernsteinGram M :=
  MeasureTheory.gramMatrix_transpose 0 1 (bernsteinBasisFn M)

/-- The degree-$M$ Bernstein Gram matrix `PaperLib.NumericalAnalysis.bernsteinGram M` is positive
definite. -/
theorem posDef_bernsteinGram (M : ℕ) : (bernsteinGram M).PosDef := by
  rw [bernsteinGram_def]
  exact (MeasureTheory.posDef_gramMatrix_iff_linearIndependent zero_lt_one
    (fun i ↦ continuousOn_bernsteinBasisFn M i _)).mpr (linearIndependent_bernsteinBasisFn_Icc M)

/-- The determinant of `PaperLib.NumericalAnalysis.bernsteinGram M` is a unit in $\mathbb{R}$. -/
theorem isUnit_det_bernsteinGram (M : ℕ) : IsUnit (bernsteinGram M).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_bernsteinGram M).isUnit

/-- Right inverse identity $G_M G_M^{-1} = I$. -/
@[simp, grind =]
theorem bernsteinGram_mul_inv (M : ℕ) : bernsteinGram M * (bernsteinGram M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (bernsteinGram M) (isUnit_det_bernsteinGram M)

/-- Left inverse identity $G_M^{-1} G_M = I$. -/
@[simp, grind =]
theorem bernsteinGram_inv_mul (M : ℕ) : (bernsteinGram M)⁻¹ * bernsteinGram M = 1 :=
  Matrix.nonsing_inv_mul (bernsteinGram M) (isUnit_det_bernsteinGram M)

/-- The continuous $L^2([0, 1])$ Bernstein least-squares coefficient vector
$c_M(f) = G_M^{-1} \mu_M(f)$, where $\mu_M(f)_i = \int_0^1 f(t) B_{i, M}(t)\,dt$. -/
noncomputable def bernsteinL2Coeff (M : ℕ) (f : ℝ → ℝ) : Fin (M + 1) → ℝ :=
  (bernsteinGram M)⁻¹ *ᵥ MeasureTheory.momentVec 0 1 f (bernsteinBasisFn M)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.bernsteinL2Coeff`. -/
lemma bernsteinL2Coeff_def (M : ℕ) (f : ℝ → ℝ) :
    bernsteinL2Coeff M f =
      (bernsteinGram M)⁻¹ *ᵥ MeasureTheory.momentVec 0 1 f (bernsteinBasisFn M) := by rfl

/-- `PaperLib.NumericalAnalysis.bernsteinL2Coeff M f` solves the Bernstein $L^2([0, 1])$ normal
equations. -/
theorem bernsteinGram_mulVec_bernsteinL2Coeff (M : ℕ) (f : ℝ → ℝ) :
    bernsteinGram M *ᵥ bernsteinL2Coeff M f =
      MeasureTheory.momentVec 0 1 f (bernsteinBasisFn M) := by
  rw [bernsteinL2Coeff_def, Matrix.mulVec_mulVec, bernsteinGram_mul_inv, Matrix.one_mulVec]

/-- For every function $f$ continuous on $[0, 1]$,
`PaperLib.NumericalAnalysis.bernsteinL2Coeff M f` is an $L^2([0, 1])$ least-squares minimizer in
the degree-$M$ Bernstein basis. -/
theorem isL2LeastSquaresCoeff_bernsteinL2Coeff (M : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    MeasureTheory.IsL2LeastSquaresCoeff 0 1 f (bernsteinBasisFn M) (bernsteinL2Coeff M f) := by
  refine (MeasureTheory.isL2LeastSquaresCoeff_iff_normalEq zero_le_one hf
    (fun i ↦ continuousOn_bernsteinBasisFn M i _) _).mpr ?_
  simpa only [bernsteinGram_def] using bernsteinGram_mulVec_bernsteinL2Coeff M f

/-- **Exact coefficient recovery on Bernstein linear combinations**: for any coefficient vector
$c \in \mathbb{R}^{M + 1}$, projecting $x \mapsto \sum_i c_i B_{i, M}(x)$ onto the degree-$M$
Bernstein basis recovers $c$ identically. -/
theorem bernsteinL2Coeff_linear_combination (M : ℕ) (c : Fin (M + 1) → ℝ) :
    bernsteinL2Coeff M (MeasureTheory.l2Approx (bernsteinBasisFn M) c) = c := by
  have hf : ContinuousOn (MeasureTheory.l2Approx (bernsteinBasisFn M) c) (Set.Icc 0 1) :=
    MeasureTheory.continuousOn_l2Approx (fun i ↦ continuousOn_bernsteinBasisFn M i _) c
  have hc_min : MeasureTheory.IsL2LeastSquaresCoeff 0 1
      (MeasureTheory.l2Approx (bernsteinBasisFn M) c) (bernsteinBasisFn M) c := by
    rw [MeasureTheory.isL2LeastSquaresCoeff_iff]
    intro c'
    rw [MeasureTheory.l2ApproxError_def, MeasureTheory.l2ApproxError_def]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  exact MeasureTheory.eq_of_isL2LeastSquaresCoeff_of_posDef zero_le_one hf
    (fun i ↦ continuousOn_bernsteinBasisFn M i _)
    (by simpa only [bernsteinGram_def] using posDef_bernsteinGram M)
    (isL2LeastSquaresCoeff_bernsteinL2Coeff M hf) hc_min

/-- **Exact polynomial reproduction**: for every polynomial $p \in \mathbb{R}[X]$ with
$\deg(p) \le M$ and every $x \in \mathbb{R}$, the degree-$M$ Bernstein $L^2([0, 1])$ approximant
of $p$ reproduces $p(x)$ identically on all of $\mathbb{R}$. -/
theorem l2Approx_bernsteinL2Coeff_eq_eval (M : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ M) (x : ℝ) :
    MeasureTheory.l2Approx (bernsteinBasisFn M) (bernsteinL2Coeff M p.eval) x = p.eval x := by
  obtain ⟨c, hc⟩ := exists_bernsteinBasisFn_expansion_of_natDegree_le M hp
  have hfun : p.eval = MeasureTheory.l2Approx (bernsteinBasisFn M) c := by
    ext t
    rw [hc t, MeasureTheory.l2Approx_def]
  rw [hfun, bernsteinL2Coeff_linear_combination]
  exact (congrFun hfun x).symm

end GramMatrixAndProjection

section ConcreteWitnesses

/-- Degree-$1$ Bernstein Gram matrix:
$G_1 = \begin{pmatrix} 1/3 & 1/6 \\ 1/6 & 1/3 \end{pmatrix}$. -/
theorem bernsteinGram_one :
    bernsteinGram 1 = ![![(1 / 3 : ℝ), 1 / 6], ![1 / 6, 1 / 3]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bernsteinGram_apply, Nat.choose] <;> norm_num

-- Concrete polynomial reproduction example: the degree-2 Bernstein L²([0, 1]) projection
-- reproduces the quadratic monomial p(x) = x² at every x ∈ ℝ.
example (x : ℝ) :
    MeasureTheory.l2Approx (bernsteinBasisFn 2)
      (bernsteinL2Coeff 2 (Polynomial.X ^ 2 : ℝ[X]).eval) x = x ^ 2 := by
  have hdeg : (Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by simp
  simpa using l2Approx_bernsteinL2Coeff_eq_eval 2 hdeg x

end ConcreteWitnesses

end PaperLib.NumericalAnalysis
