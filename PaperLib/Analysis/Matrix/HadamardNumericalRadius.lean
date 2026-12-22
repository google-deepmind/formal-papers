module

public import PaperLib.Analysis.Matrix.NumericalRange

import PaperLib.Analysis.Matrix.HadamardProduct
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Normal

/-!
# Power, Product, and Hadamard Inequalities for the Matrix Numerical Radius

For square complex matrices $X, Y \in M_{n \times n}(\mathbb{C})$, this module develops the
multiplicative and entrywise (Hadamard/Schur) inequality theory of the numerical radius
$w(X) = \sup_{\|x\|_2 = 1} |\langle x, X x \rangle|$:

1. **Indexed finite Hadamard products** (`Matrix.hadamardFinProd`): the $m$-fold entrywise product
   $\bigodot_{k=0}^{m-1} X_k$ over any commutative monoid, with base/step recurrences, multilinear
   scalar extraction, conjugate-transpose functoriality, and Hermitian closure
   (`Matrix.isHermitian_hadamardFinProd`).
2. **Square power and commuting product bounds**: Berger's square inequality $w(X^2) \le w(X)^2$
   proved via strict accretivity of the resolvent average
   $(I - A^2)^{-1} = \tfrac{1}{2}(I - A)^{-1} + \tfrac{1}{2}(I + A)^{-1}$, the general product bound
   $w(X Y) \le 4\, w(X)\, w(Y)$, the commuting polarization bound $w(X Y) \le 2\, w(X)\, w(Y)$, and
   the sharp commuting-normal bound $w(X Y) \le w(X)\, w(Y)$.
3. **Kronecker dilation and Hadamard numerical-radius bounds**: slice inequalities
   $w(X \otimes I) \le w(X)$ and $w(I \otimes Y) \le w(Y)$, isometric diagonal compression
   $w(X \odot Y) \le w(X \otimes Y)$, normal Hadamard submultiplicativity
   $w(X \odot Y) \le w(X)\, w(Y)$, iterated Hermitian Hadamard bounds, the Ando-Okubo bound
   $w(X \odot Y) \le 2\, w(X)\, w(Y)$, and positive-semidefinite diagonal multiplier bounds
   $w(A \odot B) \le (\max_j \mathrm{Re}(A_{jj}))\, w(B)$.
4. **Sharp attainment and separation witnesses** (`Matrix.nilpotentShiftTwo`): the $2 \times 2$
   nilpotent shift $N_2 = \bigl[\begin{smallmatrix} 0 & 2 \\ 0 & 0 \end{smallmatrix}\bigr]$ has
   $w(N_2) = w(N_2^{\mathsf{T}}) = 1$, $w(N_2 N_2^{\mathsf{T}}) = 4$, and $w(N_2 \odot N_2) = 2$,
   while the $4 \times 4$ Kronecker pair $(N_2 \otimes I_2, I_2 \otimes N_2)$ attains the commuting
   constant $2$ and the all-ones matrix strictly separates the positive-semidefinite diagonal bound
   from $w(A)\, w(B)$.

## Main declarations

- `Matrix.hadamardFinProd`, `Matrix.isHermitian_hadamardFinProd`:
  indexed finite Hadamard product and Hermitian closure.
- `Matrix.numericalRadius_sq_le`, `Matrix.numericalRadius_mul_le_four_mul`,
  `Matrix.Commute.numericalRadius_mul_le_two_mul`,
  `Matrix.Commute.numericalRadius_mul_le_of_isStarNormal_left`,
  `Matrix.Commute.numericalRadius_mul_le_of_isStarNormal_right`: square power and product bounds.
- `Matrix.numericalRadius_kronecker_one_le`, `Matrix.numericalRadius_one_kronecker_le`,
  `Matrix.numericalRadius_hadamard_le_kronecker`,
  `Matrix.numericalRadius_hadamard_le_of_isStarNormal_left`,
  `Matrix.numericalRadius_hadamard_le_of_isStarNormal_right`,
  `Matrix.numericalRadius_hadamardFinProd_le_of_isHermitian`,
  `Matrix.numericalRadius_hadamard_le_two_mul`,
  `Matrix.PosSemidef.numericalRadius_hadamard_le_of_re_diag_le`,
  `Matrix.PosSemidef.numericalRadius_hadamard_le_sup'_re_diag_mul`,
  `Matrix.PosSemidef.numericalRadius_hadamard_le_of_diag_eq_one`: Kronecker compression and
  Hadamard numerical-radius inequalities.
- `Matrix.nilpotentShiftTwo`, `Matrix.numericalRadius_nilpotentShiftTwo`,
  `Matrix.numericalRadius_transpose_nilpotentShiftTwo`,
  `Matrix.numericalRadius_mul_nilpotentShiftTwo_transpose`,
  `Matrix.numericalRadius_hadamard_nilpotentShiftTwo_self`,
  `Matrix.exists_commute_numericalRadius_mul_eq_two_mul`,
  `Matrix.numericalRadius_hadamard_of_one_nilpotentShiftTwo_lt_mul`: sharp attainment and
  separation witnesses.

## Source correspondence

- `Matrix.hadamardFinProd`,
  `Matrix.hadamardFinProd_def`, `Matrix.hadamardFinProd_apply`.
- `Matrix.hadamardFinProd_zero`,
  `Matrix.hadamardFinProd_one`, `Matrix.hadamardFinProd_two`, `Matrix.hadamardFinProd_succ`,
  `Matrix.hadamardFinProd_smul`, `Matrix.transpose_hadamardFinProd`,
  `Matrix.conjTranspose_hadamardFinProd`, `Matrix.isHermitian_hadamardFinProd`.
- `Matrix.numericalRadius_sq_le`.
- `Matrix.numericalRadius_mul_le_four_mul`,
  `Matrix.Commute.numericalRadius_mul_le_two_mul`,
  `Matrix.Commute.numericalRadius_mul_le_of_isStarNormal_left`,
  `Matrix.Commute.numericalRadius_mul_le_of_isStarNormal_right`.
- `Matrix.numericalRadius_kronecker_one_le`,
  `Matrix.numericalRadius_one_kronecker_le`, `Matrix.numericalRadius_hadamard_le_kronecker`.
-
  `Matrix.numericalRadius_hadamard_le_of_isStarNormal_left`,
  `Matrix.numericalRadius_hadamard_le_of_isStarNormal_right`,
  `Matrix.numericalRadius_hadamardFinProd_le_of_isHermitian`,
  `Matrix.numericalRadius_hadamard_le_two_mul`.
-
  `Matrix.PosSemidef.numericalRadius_hadamard_le_of_re_diag_le`,
  `Matrix.PosSemidef.numericalRadius_hadamard_le_sup'_re_diag_mul`,
  `Matrix.PosSemidef.numericalRadius_hadamard_le_of_diag_eq_one`.
- `Matrix.nilpotentShiftTwo`,
  `Matrix.nilpotentShiftTwo_def`, `Matrix.nilpotentShiftTwo_apply`.
- `Matrix.numericalRadius_nilpotentShiftTwo`,
  `Matrix.numericalRadius_transpose_nilpotentShiftTwo`,
  `Matrix.numericalRadius_mul_nilpotentShiftTwo_transpose`,
  `Matrix.numericalRadius_hadamard_nilpotentShiftTwo_self`,
  `Matrix.exists_commute_numericalRadius_mul_eq_two_mul`,
  `Matrix.numericalRadius_hadamard_of_one_nilpotentShiftTwo_lt_mul`.

## References

* Mohammad Alakhrass, *Numerical Radius of Products of Special Matrices*, arXiv:2207.08721
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Kronecker

namespace Matrix

/-! ### Indexed Finite Hadamard Products and Hermitian Closure -/

section HadamardFinProdMonoid

variable {m : ℕ} {ι κ α : Type*} [CommMonoid α]

/-- The indexed finite Hadamard (entrywise) product `Matrix.of fun i j ↦ ∏ k : Fin m, X k i j` of a
family `X : Fin m → Matrix ι κ α` over a commutative monoid `α`. -/
def hadamardFinProd (X : Fin m → Matrix ι κ α) : Matrix ι κ α :=
  Matrix.of fun i j ↦ ∏ k : Fin m, X k i j

/-- Definitional expansion of `Matrix.hadamardFinProd`. -/
theorem hadamardFinProd_def (X : Fin m → Matrix ι κ α) :
    hadamardFinProd X = Matrix.of fun i j ↦ ∏ k : Fin m, X k i j := by rfl

/-- Entrywise evaluation of `Matrix.hadamardFinProd`. -/
@[simp, grind =] theorem hadamardFinProd_apply (X : Fin m → Matrix ι κ α) (i : ι) (j : κ) :
    hadamardFinProd X i j = ∏ k : Fin m, X k i j := by rfl

/-- The empty (`Fin 0`) Hadamard product equals the all-ones matrix `Matrix.of 1`. -/
@[simp] theorem hadamardFinProd_zero (X : Fin 0 → Matrix ι κ α) :
    hadamardFinProd X = Matrix.of 1 := by ext i j; simp

/-- The singleton (`Fin 1`) Hadamard product evaluates to `X 0`. -/
@[simp] theorem hadamardFinProd_one (X : Fin 1 → Matrix ι κ α) :
    hadamardFinProd X = X 0 := by ext i j; simp

/-- For a two-element family `X : Fin 2 → Matrix ι κ α`, `hadamardFinProd X = X 0 ⊙ X 1`. -/
theorem hadamardFinProd_two (X : Fin 2 → Matrix ι κ α) :
    hadamardFinProd X = X 0 ⊙ X 1 := by ext i j; simp [Fin.prod_univ_two]

/-- Head-tail unfolding of `Matrix.hadamardFinProd` along `Fin (m + 1)`. -/
theorem hadamardFinProd_succ (X : Fin (m + 1) → Matrix ι κ α) :
    hadamardFinProd X = X 0 ⊙ hadamardFinProd (fun k : Fin m ↦ X k.succ) := by
  ext i j; simp [Fin.prod_univ_succ]

/-- Transposing commutes with `Matrix.hadamardFinProd`. -/
theorem transpose_hadamardFinProd (X : Fin m → Matrix ι κ α) :
    (hadamardFinProd X)ᵀ = hadamardFinProd (fun k ↦ (X k)ᵀ) := by ext i j; simp

end HadamardFinProdMonoid

section HadamardFinProdSemiring

/-- Multilinear scalar extraction for `Matrix.hadamardFinProd` over a commutative semiring. -/
theorem hadamardFinProd_smul {m : ℕ} {ι κ α : Type*} [CommSemiring α]
    (c : Fin m → α) (X : Fin m → Matrix ι κ α) :
    hadamardFinProd (fun k ↦ c k • X k) = (∏ k : Fin m, c k) • hadamardFinProd X := by
  ext i j; simp [Finset.prod_mul_distrib]

end HadamardFinProdSemiring

section HadamardFinProdStar

variable {m : ℕ} {ι κ n α : Type*} [CommMonoid α] [StarMul α]

/-- Taking the conjugate transpose commutes with `Matrix.hadamardFinProd` over a commutative monoid
equipped with `[StarMul α]`. -/
theorem conjTranspose_hadamardFinProd (X : Fin m → Matrix ι κ α) :
    (hadamardFinProd X)ᴴ = hadamardFinProd (fun k ↦ (X k)ᴴ) := by ext i j; simp

/-- The indexed finite Hadamard product of Hermitian matrices is Hermitian. -/
theorem isHermitian_hadamardFinProd {X : Fin m → Matrix n n α}
    (hX : ∀ k, (X k).IsHermitian) : (hadamardFinProd X).IsHermitian := by
  rw [IsHermitian, conjTranspose_hadamardFinProd]; congr 1; funext k; exact (hX k).eq

end HadamardFinProdStar

/-! ### Square Power and Commuting Product Numerical-Radius Inequalities -/

noncomputable section

section PowerAndProductBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_dotProduct {m : Type*} [Fintype m]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_inner_le_numericalRadius_mul_norm_sq (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    ‖⟪x, A.toEuclideanLin x⟫_ℂ‖ ≤ A.numericalRadius * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
        inv_mul_cancel₀ hnorm.ne']
    have hx_eq : x = (‖x‖ : ℂ) • u :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm.ne') x).symm
    conv_lhs => rw [hx_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hnorm.le]
    calc ‖x‖ * (‖x‖ * ‖⟪u, A.toEuclideanLin u⟫_ℂ‖)
        = ‖⟪u, A.toEuclideanLin u⟫_ℂ‖ * ‖x‖ ^ 2 := by ring
      _ ≤ A.numericalRadius * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩))
            (sq_nonneg _)

private lemma inner_one_sub_unit (A : Matrix n n ℂ) {u : EuclideanSpace ℂ n} (hu : ‖u‖ = 1) :
    ⟪u, (1 - A).toEuclideanLin u⟫_ℂ = 1 - ⟪u, A.toEuclideanLin u⟫_ℂ := by
  have huu : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hone : (1 : Matrix n n ℂ).toEuclideanLin u = u := by
    rw [← toEuclideanCLM_apply, map_one, one_apply_eq_self]
  rw [map_sub, LinearMap.sub_apply, hone, inner_sub_right, huu]

private lemma isStrictlyAccretive_one_sub_of_numericalRadius_lt_one {A : Matrix n n ℂ}
    (hA : A.numericalRadius < 1) : (1 - A).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff]
  intro x hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
      inv_mul_cancel₀ hnorm.ne']
  have hx_eq : x = (‖x‖ : ℂ) • u :=
    (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm.ne') x).symm
  have hscale : ⟪x, (1 - A).toEuclideanLin x⟫_ℂ =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * (1 - ⟪u, A.toEuclideanLin u⟫_ℂ) := by
    conv_lhs => rw [hx_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_one_sub_unit A hu]
    push_cast; ring
  have hre_lt : (⟪u, A.toEuclideanLin u⟫_ℂ).re < 1 :=
    (Complex.re_le_norm _).trans_lt
      ((norm_le_numericalRadius_of_mem (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩)).trans_lt hA)
  rw [RCLike.re_to_complex, hscale, ← Complex.real_smul, Complex.smul_re, Complex.sub_re,
    Complex.one_re]
  exact mul_pos (sq_pos_of_pos hnorm) (sub_pos.mpr hre_lt)

private lemma isStrictlyAccretive_add {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    (A + B).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff] at hA hB ⊢
  intro x hx
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  exact add_pos (hA x hx) (hB x hx)

private lemma isStrictlyAccretive_half_smul {A : Matrix n n ℂ} (hA : A.IsStrictlyAccretive) :
    ((1 / 2 : ℂ) • A).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff] at hA ⊢
  intro x hx
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, RCLike.re_to_complex, hhalf,
    ← Complex.real_smul, Complex.smul_re, ← RCLike.re_to_complex]
  exact mul_pos (by norm_num) (hA x hx)

private lemma inv_one_sub_sq_eq_half_sum (A : Matrix n n ℂ)
    (h1sub : IsUnit (1 - A)) (h1add : IsUnit (1 + A)) :
    (1 - A ^ 2)⁻¹ = (1 / 2 : ℂ) • ((1 - A)⁻¹ + (1 + A)⁻¹) := by
  have hdet_sub : IsUnit (1 - A).det := (isUnit_iff_isUnit_det _).mp h1sub
  have hdet_add : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp h1add
  have hfac₁ : 1 - A ^ 2 = (1 + A) * (1 - A) := by noncomm_ring
  have hfac₂ : 1 - A ^ 2 = (1 - A) * (1 + A) := by noncomm_ring
  refine inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.mul_add]
  have hmul₁ : (1 - A ^ 2) * (1 - A)⁻¹ = 1 + A := by
    rw [hfac₁, Matrix.mul_assoc, mul_nonsing_inv (1 - A) hdet_sub, Matrix.mul_one]
  have hmul₂ : (1 - A ^ 2) * (1 + A)⁻¹ = 1 - A := by
    rw [hfac₂, Matrix.mul_assoc, mul_nonsing_inv (1 + A) hdet_add, Matrix.mul_one]
  rw [hmul₁, hmul₂]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma isAccretive_one_sub_sq_of_numericalRadius_lt_one {A : Matrix n n ℂ}
    (hA : A.numericalRadius < 1) : (1 - A ^ 2).IsAccretive := by
  have hnegA : (-A).numericalRadius < 1 := by
    simpa [neg_one_smul] using (numericalRadius_smul (-1 : ℂ) A).trans_lt (by simpa using hA)
  have h1sub : (1 - A).IsStrictlyAccretive :=
    isStrictlyAccretive_one_sub_of_numericalRadius_lt_one hA
  have h1add : (1 + A).IsStrictlyAccretive := by
    simpa [sub_neg_eq_add] using isStrictlyAccretive_one_sub_of_numericalRadius_lt_one hnegA
  have hfac : 1 - A ^ 2 = (1 - A) * (1 + A) := by noncomm_ring
  have hU_sq : IsUnit (1 - A ^ 2).det :=
    (isUnit_iff_isUnit_det _).mp (hfac ▸ h1sub.isUnit.mul h1add.isUnit)
  have hinv_acc : (1 - A ^ 2)⁻¹.IsStrictlyAccretive := by
    rw [inv_one_sub_sq_eq_half_sum A h1sub.isUnit h1add.isUnit]
    exact isStrictlyAccretive_half_smul (isStrictlyAccretive_add h1sub.inv h1add.inv)
  have hinv_inv : ((1 - A ^ 2)⁻¹)⁻¹ = 1 - A ^ 2 := nonsing_inv_nonsing_inv _ hU_sq
  exact (hinv_inv ▸ hinv_acc.inv).isAccretive

/-- **Berger's square inequality for the numerical radius**: for every complex square matrix `X`,
`(X ^ 2).numericalRadius ≤ X.numericalRadius ^ 2`. -/
theorem numericalRadius_sq_le (X : Matrix n n ℂ) :
    (X ^ 2).numericalRadius ≤ X.numericalRadius ^ 2 := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  · have hw_ne : X.numericalRadius ≠ 0 := numericalRadius_eq_zero_iff.not.mpr hX
    have hw_pos : 0 < X.numericalRadius := lt_of_le_of_ne X.numericalRadius_nonneg hw_ne.symm
    let Z : Matrix n n ℂ := (X.numericalRadius : ℂ)⁻¹ • X
    have hZ_rad : Z.numericalRadius = 1 := by
      rw [numericalRadius_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        inv_mul_cancel₀ hw_ne]
    have hX_eq : X = (X.numericalRadius : ℂ) • Z :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hw_ne) X).symm
    have hX2_eq : X ^ 2 = ((X.numericalRadius ^ 2 : ℝ) : ℂ) • Z ^ 2 := by
      conv_lhs => rw [hX_eq]
      rw [smul_pow, Complex.ofReal_pow]
    suffices hZ2 : (Z ^ 2).numericalRadius ≤ 1 by
      rw [hX2_eq, numericalRadius_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) hZ2
    refine (numericalRadius_le_iff zero_le_one).mpr ?_
    intro z hz
    rcases mem_numericalRange_iff.mp hz with ⟨x, hx, rfl⟩
    set z₀ : ℂ := ⟪x, (Z ^ 2).toEuclideanLin x⟫_ℂ
    let θ : ℝ := -z₀.arg / 2
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hu_sq : u ^ 2 * z₀ = (‖z₀‖ : ℂ) := by
      have hexp : u ^ 2 = Complex.exp (((-z₀.arg : ℝ) : ℂ) * Complex.I) := by
        rw [sq, ← Complex.exp_add]
        congr 1; dsimp only [θ]; push_cast; ring
      calc u ^ 2 * z₀
          = Complex.exp (((-z₀.arg : ℝ) : ℂ) * Complex.I) *
              ((‖z₀‖ : ℂ) * Complex.exp ((z₀.arg : ℂ) * Complex.I)) := by
            rw [hexp]; congr 1; exact (Complex.norm_mul_exp_arg_mul_I z₀).symm
        _ = (‖z₀‖ : ℂ) *
              Complex.exp (((-z₀.arg : ℝ) : ℂ) * Complex.I + (z₀.arg : ℂ) * Complex.I) := by
            rw [mul_left_comm, ← Complex.exp_add]
        _ = (‖z₀‖ : ℂ) := by
            have h0 : ((-z₀.arg : ℝ) : ℂ) * Complex.I + (z₀.arg : ℂ) * Complex.I = 0 := by
              push_cast; ring
            rw [h0, Complex.exp_zero, mul_one]
    have hr_bound : ∀ r : ℝ, 0 < r → r < 1 → r ^ 2 * ‖z₀‖ ≤ 1 := by
      intro r hr0 hr1
      let A : Matrix n n ℂ := (r : ℂ) • (u • Z)
      have hA_rad : A.numericalRadius < 1 := by
        rw [numericalRadius_smul, numericalRadius_smul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, hu_norm, hZ_rad, one_mul, mul_one]
        exact hr1
      have hacc := isAccretive_iff.mp (isAccretive_one_sub_sq_of_numericalRadius_lt_one hA_rad) x
      rw [RCLike.re_to_complex, inner_one_sub_unit (A ^ 2) hx, Complex.sub_re,
        Complex.one_re] at hacc
      have hA2 : A ^ 2 = ((r ^ 2 : ℝ) : ℂ) • (u ^ 2 • Z ^ 2) := by
        dsimp only [A]; rw [smul_pow, smul_pow, Complex.ofReal_pow]
      have hinner_A2 : (⟪x, (A ^ 2).toEuclideanLin x⟫_ℂ).re = r ^ 2 * ‖z₀‖ := by
        rw [hA2, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          inner_smul_right, inner_smul_right, hu_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      linarith
    by_contra! hgt
    set s : ℝ := ‖z₀‖
    have hs_pos : 0 < 2 * s := by linarith
    have hr0 : 0 < (1 + s) / (2 * s) := div_pos (by linarith) hs_pos
    have hr1 : (1 + s) / (2 * s) < 1 := (div_lt_one hs_pos).mpr (by linarith)
    have hle := hr_bound ((1 + s) / (2 * s)) hr0 hr1
    have hcontra : (1 + s) ^ 2 * s ≤ 4 * s ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (2 * s))
      have hsimp : ((1 + s) / (2 * s)) ^ 2 * s * (2 * s) ^ 2 = (1 + s) ^ 2 * s := by
        field_simp [hs_pos.ne']
      nlinarith
    nlinarith [sq_pos_of_pos (sub_pos.mpr hgt)]

/-- General product bound for the numerical radius: for all `X, Y : Matrix n n ℂ`,
`(X * Y).numericalRadius ≤ 4 * X.numericalRadius * Y.numericalRadius`. -/
theorem numericalRadius_mul_le_four_mul (X Y : Matrix n n ℂ) :
    (X * Y).numericalRadius ≤ 4 * X.numericalRadius * Y.numericalRadius := by
  have hX : ‖X‖ ≤ 2 * X.numericalRadius := by linarith [half_mul_l2_opNorm_le_numericalRadius X]
  have hY : ‖Y‖ ≤ 2 * Y.numericalRadius := by linarith [half_mul_l2_opNorm_le_numericalRadius Y]
  calc (X * Y).numericalRadius
      ≤ ‖X * Y‖ := (X * Y).numericalRadius_le_l2_opNorm
    _ ≤ ‖X‖ * ‖Y‖ := norm_mul_le X Y
    _ ≤ (2 * X.numericalRadius) * (2 * Y.numericalRadius) :=
        mul_le_mul hX hY (norm_nonneg Y) (mul_nonneg zero_le_two X.numericalRadius_nonneg)
    _ = 4 * X.numericalRadius * Y.numericalRadius := by ring

/-- Commuting product bound for the numerical radius: if `X` and `Y` commute, then
`(X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem Commute.numericalRadius_mul_le_two_mul {X Y : Matrix n n ℂ} (hXY : Commute X Y) :
    (X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  rcases eq_or_ne Y 0 with rfl | hY
  · simp
  have hwX_ne : X.numericalRadius ≠ 0 := numericalRadius_eq_zero_iff.not.mpr hX
  have hwY_ne : Y.numericalRadius ≠ 0 := numericalRadius_eq_zero_iff.not.mpr hY
  have hwX_pos : 0 < X.numericalRadius := lt_of_le_of_ne X.numericalRadius_nonneg hwX_ne.symm
  have hwY_pos : 0 < Y.numericalRadius := lt_of_le_of_ne Y.numericalRadius_nonneg hwY_ne.symm
  let A : Matrix n n ℂ := (X.numericalRadius : ℂ)⁻¹ • X
  let B : Matrix n n ℂ := (Y.numericalRadius : ℂ)⁻¹ • Y
  have hA_rad : A.numericalRadius = 1 := by
    rw [numericalRadius_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hwX_pos.le,
      inv_mul_cancel₀ hwX_ne]
  have hB_rad : B.numericalRadius = 1 := by
    rw [numericalRadius_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hwY_pos.le,
      inv_mul_cancel₀ hwY_ne]
  have hAB_comm : A * B = B * A := by
    dsimp only [A, B]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm, hXY.eq]
  have hpol : A * B = (1 / 4 : ℂ) • ((A + B) ^ 2 + (-1 : ℂ) • (A + (-1 : ℂ) • B) ^ 2) := by
    have hsq₁ : (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by noncomm_ring
    have hsq₂ : (A + (-1 : ℂ) • B) ^ 2 = A ^ 2 - A * B - B * A + B ^ 2 := by
      rw [neg_one_smul]; noncomm_ring
    rw [hsq₁, hsq₂, hAB_comm, neg_one_smul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hAB_le : (A * B).numericalRadius ≤ 2 := by
    have hsum₁ : ((A + B) ^ 2).numericalRadius ≤ 4 := by
      calc ((A + B) ^ 2).numericalRadius
          ≤ (A + B).numericalRadius ^ 2 := numericalRadius_sq_le (A + B)
        _ ≤ (A.numericalRadius + B.numericalRadius) ^ 2 :=
            pow_le_pow_left₀ (numericalRadius_nonneg _) (numericalRadius_add_le A B) 2
        _ = 4 := by rw [hA_rad, hB_rad]; norm_num
    have hsum₂ : ((A + (-1 : ℂ) • B) ^ 2).numericalRadius ≤ 4 := by
      calc ((A + (-1 : ℂ) • B) ^ 2).numericalRadius
          ≤ (A + (-1 : ℂ) • B).numericalRadius ^ 2 := numericalRadius_sq_le _
        _ ≤ (A.numericalRadius + ((-1 : ℂ) • B).numericalRadius) ^ 2 :=
            pow_le_pow_left₀ (numericalRadius_nonneg _) (numericalRadius_add_le A _) 2
        _ = 4 := by rw [numericalRadius_smul (-1 : ℂ) B, hA_rad, hB_rad]; norm_num
    rw [hpol, numericalRadius_smul]
    have hquarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hquarter]
    have hadd := numericalRadius_add_le ((A + B) ^ 2) ((-1 : ℂ) • (A + (-1 : ℂ) • B) ^ 2)
    rw [numericalRadius_smul (-1 : ℂ) ((A + (-1 : ℂ) • B) ^ 2),
      show ‖(-1 : ℂ)‖ = 1 by norm_num, one_mul] at hadd
    linarith
  have hXY_eq : X * Y = ((X.numericalRadius * Y.numericalRadius : ℝ) : ℂ) • (A * B) := by
    have hX_eq : X = (X.numericalRadius : ℂ) • A :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hwX_ne) X).symm
    have hY_eq : Y = (Y.numericalRadius : ℂ) • B :=
      (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hwY_ne) Y).symm
    conv_lhs => rw [hX_eq, hY_eq]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  rw [hXY_eq, numericalRadius_smul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hwX_pos.le hwY_pos.le)]
  have hmul_le := mul_le_mul_of_nonneg_left hAB_le (mul_nonneg hwX_pos.le hwY_pos.le)
  linarith

/-- Commuting normal product bound (left normal factor): if `X` and `Y` commute and `X` is normal,
then `(X * Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius`. -/
theorem Commute.numericalRadius_mul_le_of_isStarNormal_left {X Y : Matrix n n ℂ}
    (hXY : Commute X Y) [IsStarNormal X] :
    (X * Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius := by
  classical
  obtain ⟨U, hU, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal X
  rw [star_eq_conjTranspose] at hd
  have hU_mul : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  let D : Matrix n n ℂ := diagonal d
  let B : Matrix n n ℂ := Uᴴ * Y * U
  have hU_XY : Uᴴ * (X * Y) * U = D * B := by
    calc Uᴴ * (X * Y) * U = Uᴴ * (X * ((U * Uᴴ) * (Y * U))) := by
          simp only [hU_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (Uᴴ * X * U) * (Uᴴ * Y * U) := by simp only [Matrix.mul_assoc]
      _ = D * B := by rw [hd]
  have hDB_comm : D * B = B * D := by
    have hU_YX : Uᴴ * (Y * X) * U = B * D := by
      calc Uᴴ * (Y * X) * U = Uᴴ * (Y * ((U * Uᴴ) * (X * U))) := by
            simp only [hU_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = (Uᴴ * Y * U) * (Uᴴ * X * U) := by simp only [Matrix.mul_assoc]
        _ = B * D := by rw [hd]
    rw [← hU_XY, ← hU_YX, hXY.eq]
  have hB_off : ∀ i j : n, d i ≠ d j → B i j = 0 := by
    intro i j hij
    have hentry := congrFun (congrFun hDB_comm i) j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
    have hsub : (d i - d j) * B i j = 0 := by linear_combination hentry
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij)
  rw [← numericalRadius_conjTranspose_mul_mul_unitary hU (X * Y), hU_XY,
    ← numericalRadius_conjTranspose_mul_mul_unitary hU X, hd,
    ← numericalRadius_conjTranspose_mul_mul_unitary hU Y]
  refine (numericalRadius_le_iff
    (mul_nonneg D.numericalRadius_nonneg B.numericalRadius_nonneg)).mpr ?_
  intro z hz
  rcases mem_numericalRange_iff.mp hz with ⟨x, hx, rfl⟩
  let S : Finset ℂ := Finset.univ.image d
  let slice : ℂ → EuclideanSpace ℂ n := fun c ↦
    WithLp.toLp 2 fun i ↦ if d i = c then x.ofLp i else 0
  have hdecomp : ⟪x, (D * B).toEuclideanLin x⟫_ℂ =
      ∑ c ∈ S, c * ⟪slice c, B.toEuclideanLin (slice c)⟫_ℂ := by
    simp_rw [inner_toEuclideanLin_dotProduct]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, D, Matrix.diagonal_mul]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext i
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : d i = d j
    · rw [Finset.sum_eq_single (d i)]
      · simp [slice, hij]
        ring
      · intro c _ hc
        simp [slice, Ne.symm hc]
      · intro hmem
        exact absurd (Finset.mem_image_of_mem d (Finset.mem_univ i)) hmem
    · simp [hB_off i j hij]
  have hnorm_sum : ∑ c ∈ S, ‖slice c‖ ^ 2 = 1 := by
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    have hrow : ∀ i : n, ∑ c ∈ S, ‖(slice c).ofLp i‖ ^ 2 = ‖x.ofLp i‖ ^ 2 := fun i ↦ by
      rw [Finset.sum_eq_single (d i)]
      · simp [slice]
      · intro c _ hc; simp [slice, Ne.symm hc]
      · intro hmem; exact absurd (Finset.mem_image_of_mem d (Finset.mem_univ i)) hmem
    simp_rw [hrow]
    rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  have hc_le : ∀ c ∈ S, ‖c‖ ≤ D.numericalRadius := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
    simpa [D] using D.norm_diag_le_numericalRadius i
  calc ‖⟪x, (D * B).toEuclideanLin x⟫_ℂ‖
      ≤ ∑ c ∈ S, ‖c * ⟪slice c, B.toEuclideanLin (slice c)⟫_ℂ‖ :=
        hdecomp ▸ norm_sum_le _ _
    _ = ∑ c ∈ S, ‖c‖ * ‖⟪slice c, B.toEuclideanLin (slice c)⟫_ℂ‖ :=
        Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
    _ ≤ ∑ c ∈ S, D.numericalRadius * (B.numericalRadius * ‖slice c‖ ^ 2) :=
        Finset.sum_le_sum fun c hc ↦ mul_le_mul (hc_le c hc)
          (norm_inner_le_numericalRadius_mul_norm_sq B (slice c)) (norm_nonneg _)
          D.numericalRadius_nonneg
    _ = D.numericalRadius * B.numericalRadius * ∑ c ∈ S, ‖slice c‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = D.numericalRadius * B.numericalRadius := by rw [hnorm_sum, mul_one]

/-- Commuting normal product bound (right normal factor): if `X` and `Y` commute and `Y` is normal,
then `(X * Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius`. -/
theorem Commute.numericalRadius_mul_le_of_isStarNormal_right {X Y : Matrix n n ℂ}
    (hXY : Commute X Y) [IsStarNormal Y] :
    (X * Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius := by
  rw [hXY.eq, mul_comm X.numericalRadius Y.numericalRadius]
  exact Commute.numericalRadius_mul_le_of_isStarNormal_left hXY.symm

end PowerAndProductBounds

/-! ### Kronecker Dilation and Hadamard Product Numerical-Radius Inequalities -/

section HadamardBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Tensoring on the right with an identity matrix does not increase the numerical radius:
`(X ⊗ₖ 1).numericalRadius ≤ X.numericalRadius`. -/
theorem numericalRadius_kronecker_one_le {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix n n ℂ) :
    (X ⊗ₖ (1 : Matrix m m ℂ)).numericalRadius ≤ X.numericalRadius := by
  refine (numericalRadius_le_iff X.numericalRadius_nonneg).mpr ?_
  intro w hw
  rcases mem_numericalRange_iff.mp hw with ⟨z, hz, rfl⟩
  let slice : m → EuclideanSpace ℂ n := fun r ↦ WithLp.toLp 2 fun i ↦ z.ofLp (i, r)
  have hinner : ⟪z, (X ⊗ₖ (1 : Matrix m m ℂ)).toEuclideanLin z⟫_ℂ =
      ∑ r : m, ⟪slice r, X.toEuclideanLin (slice r)⟫_ℂ := by
    simp_rw [inner_toEuclideanLin_dotProduct]
    simp only [dotProduct, mulVec, kroneckerMap_apply, Pi.star_apply, slice,
      ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [hs.symm]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have hnorm_sum : ∑ r : m, ‖slice r‖ ^ 2 = 1 := by
    have hz_sq := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow, ← Finset.univ_product_univ, Finset.sum_product_right] at hz_sq
    simpa only [EuclideanSpace.norm_sq_eq, slice] using hz_sq.symm
  calc ‖⟪z, (X ⊗ₖ (1 : Matrix m m ℂ)).toEuclideanLin z⟫_ℂ‖
      ≤ ∑ r : m, ‖⟪slice r, X.toEuclideanLin (slice r)⟫_ℂ‖ := hinner ▸ norm_sum_le _ _
    _ ≤ ∑ r : m, X.numericalRadius * ‖slice r‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ norm_inner_le_numericalRadius_mul_norm_sq X (slice r)
    _ = X.numericalRadius * ∑ r : m, ‖slice r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = X.numericalRadius := by rw [hnorm_sum, mul_one]

/-- Tensoring on the left with an identity matrix does not increase the numerical radius:
`(1 ⊗ₖ Y).numericalRadius ≤ Y.numericalRadius`. -/
theorem numericalRadius_one_kronecker_le {m : Type*} [Fintype m] [DecidableEq m]
    (Y : Matrix n n ℂ) :
    ((1 : Matrix m m ℂ) ⊗ₖ Y).numericalRadius ≤ Y.numericalRadius := by
  refine (numericalRadius_le_iff Y.numericalRadius_nonneg).mpr ?_
  intro w hw
  rcases mem_numericalRange_iff.mp hw with ⟨z, hz, rfl⟩
  let slice : m → EuclideanSpace ℂ n := fun r ↦ WithLp.toLp 2 fun j ↦ z.ofLp (r, j)
  have hinner : ⟪z, ((1 : Matrix m m ℂ) ⊗ₖ Y).toEuclideanLin z⟫_ℂ =
      ∑ r : m, ⟪slice r, Y.toEuclideanLin (slice r)⟫_ℂ := by
    simp_rw [inner_toEuclideanLin_dotProduct]
    simp only [dotProduct, mulVec, kroneckerMap_apply, Pi.star_apply, slice,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [hs.symm]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have hnorm_sum : ∑ r : m, ‖slice r‖ ^ 2 = 1 := by
    have hz_sq := EuclideanSpace.norm_sq_eq z
    rw [hz, one_pow, ← Finset.univ_product_univ, Finset.sum_product] at hz_sq
    simpa only [EuclideanSpace.norm_sq_eq, slice] using hz_sq.symm
  calc ‖⟪z, ((1 : Matrix m m ℂ) ⊗ₖ Y).toEuclideanLin z⟫_ℂ‖
      ≤ ∑ r : m, ‖⟪slice r, Y.toEuclideanLin (slice r)⟫_ℂ‖ := hinner ▸ norm_sum_le _ _
    _ ≤ ∑ r : m, Y.numericalRadius * ‖slice r‖ ^ 2 :=
        Finset.sum_le_sum fun r _ ↦ norm_inner_le_numericalRadius_mul_norm_sq Y (slice r)
    _ = Y.numericalRadius * ∑ r : m, ‖slice r‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = Y.numericalRadius := by rw [hnorm_sum, mul_one]

/-- Isometric diagonal selection compresses `X ⊗ₖ Y` to `X ⊙ Y`, yielding
`(X ⊙ Y).numericalRadius ≤ (X ⊗ₖ Y).numericalRadius`. -/
theorem numericalRadius_hadamard_le_kronecker (X Y : Matrix n n ℂ) :
    (X ⊙ Y).numericalRadius ≤ (X ⊗ₖ Y).numericalRadius := by
  rw [hadamard_eq_conjTranspose_diagSelect_mul_kronecker_mul]
  exact numericalRadius_conjTranspose_mul_mul_le (conjTranspose_diagSelect_mul_self ℂ n) (X ⊗ₖ Y)

private lemma commute_kronecker_one_and_one_kronecker (X Y : Matrix n n ℂ) :
    Commute (X ⊗ₖ (1 : Matrix n n ℂ)) ((1 : Matrix n n ℂ) ⊗ₖ Y) := by
  simp [commute_iff_eq, ← mul_kronecker_mul]

private lemma isStarNormal_kronecker_one (X : Matrix n n ℂ) [IsStarNormal X] :
    IsStarNormal (X ⊗ₖ (1 : Matrix n n ℂ)) where
  star_comm_self := by
    have hX : Xᴴ * X = X * Xᴴ := star_comm_self' X
    rw [commute_iff_eq, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, hX]

/-- Normal Hadamard numerical-radius bound (left normal factor): if `X` is normal, then
`(X ⊙ Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius`. -/
theorem numericalRadius_hadamard_le_of_isStarNormal_left (X Y : Matrix n n ℂ) [IsStarNormal X] :
    (X ⊙ Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius := by
  have : IsStarNormal (X ⊗ₖ (1 : Matrix n n ℂ)) := isStarNormal_kronecker_one X
  have hfac : X ⊗ₖ Y = (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ Y) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc (X ⊙ Y).numericalRadius
      ≤ (X ⊗ₖ Y).numericalRadius := numericalRadius_hadamard_le_kronecker X Y
    _ = ((X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ Y)).numericalRadius := by rw [hfac]
    _ ≤ (X ⊗ₖ (1 : Matrix n n ℂ)).numericalRadius *
          ((1 : Matrix n n ℂ) ⊗ₖ Y).numericalRadius :=
        Commute.numericalRadius_mul_le_of_isStarNormal_left
          (commute_kronecker_one_and_one_kronecker X Y)
    _ ≤ X.numericalRadius * Y.numericalRadius :=
        mul_le_mul (numericalRadius_kronecker_one_le X) (numericalRadius_one_kronecker_le Y)
          (numericalRadius_nonneg _) X.numericalRadius_nonneg

/-- Normal Hadamard numerical-radius bound (right normal factor): if `Y` is normal, then
`(X ⊙ Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius`. -/
theorem numericalRadius_hadamard_le_of_isStarNormal_right (X Y : Matrix n n ℂ) [IsStarNormal Y] :
    (X ⊙ Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius := by
  rw [hadamard_comm, mul_comm]
  exact numericalRadius_hadamard_le_of_isStarNormal_left Y X

/-- Iterated Hermitian Hadamard numerical-radius bound: for any `m ≥ 1` and Hermitian matrices
`X : Fin m → Matrix n n ℂ`, `(hadamardFinProd X).numericalRadius ≤ ∏ k, (X k).numericalRadius`. -/
theorem numericalRadius_hadamardFinProd_le_of_isHermitian {m : ℕ} (hm : 1 ≤ m)
    {X : Fin m → Matrix n n ℂ} (hX : ∀ k, (X k).IsHermitian) :
    (hadamardFinProd X).numericalRadius ≤ ∏ k : Fin m, (X k).numericalRadius := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    rw [hadamardFinProd_one, Fin.prod_univ_one]
  | succ d ih =>
    rw [hadamardFinProd_succ, Fin.prod_univ_succ]
    have : IsStarNormal (X 0) := ⟨by rw [commute_iff_eq, star_eq_conjTranspose, (hX 0).eq]⟩
    calc (X 0 ⊙ hadamardFinProd (fun k : Fin (d + 1) ↦ X k.succ)).numericalRadius
        ≤ (X 0).numericalRadius *
            (hadamardFinProd (fun k : Fin (d + 1) ↦ X k.succ)).numericalRadius :=
          numericalRadius_hadamard_le_of_isStarNormal_left _ _
      _ ≤ (X 0).numericalRadius * ∏ k : Fin (d + 1), (X k.succ).numericalRadius :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_add_left 1 d) fun k ↦ hX k.succ)
            (X 0).numericalRadius_nonneg

/-- **Ando-Okubo Hadamard numerical-radius inequality**: for all complex square matrices `X` and
`Y`, `(X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem numericalRadius_hadamard_le_two_mul (X Y : Matrix n n ℂ) :
    (X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius := by
  have hfac : X ⊗ₖ Y = (X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ Y) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc (X ⊙ Y).numericalRadius
      ≤ (X ⊗ₖ Y).numericalRadius := numericalRadius_hadamard_le_kronecker X Y
    _ = ((X ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ Y)).numericalRadius := by rw [hfac]
    _ ≤ 2 * (X ⊗ₖ (1 : Matrix n n ℂ)).numericalRadius *
          ((1 : Matrix n n ℂ) ⊗ₖ Y).numericalRadius :=
        Commute.numericalRadius_mul_le_two_mul (commute_kronecker_one_and_one_kronecker X Y)
    _ ≤ 2 * X.numericalRadius * Y.numericalRadius := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (numericalRadius_kronecker_one_le X) (numericalRadius_one_kronecker_le Y)
            (numericalRadius_nonneg _) X.numericalRadius_nonneg)
          zero_le_two

section PosSemidefMultiplier

open scoped MatrixOrder ComplexOrder

/-- **Positive-semidefinite diagonal multiplier bound for the numerical radius** (explicit bound
`c` form): if `A` is positive semidefinite with `(A j j).re ≤ c` for all `j` (`0 ≤ c`), then
`(A ⊙ B).numericalRadius ≤ c * B.numericalRadius`. -/
theorem PosSemidef.numericalRadius_hadamard_le_of_re_diag_le {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (B : Matrix n n ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hdiag : ∀ j, (A j j).re ≤ c) :
    (A ⊙ B).numericalRadius ≤ c * B.numericalRadius := by
  let R : Matrix n n ℂ := CFC.sqrt A
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hR_sq : Rᴴ * R = A := by rw [hR_herm.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hcol (j : n) : ∑ k : n, ‖R k j‖ ^ 2 = (A j j).re := by
    have hjj : A j j = ∑ k : n, star (R k j) * R k j := by
      simp only [← hR_sq, Matrix.mul_apply, conjTranspose_apply]
    rw [hjj, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
  let D : n → Matrix n n ℂ := fun k ↦ diagonal fun j ↦ R k j
  have hdecomp : A ⊙ B = ∑ k : n, (D k)ᴴ * B * D k := by
    ext i j
    have hij : A i j = ∑ k : n, star (R k i) * R k j := by
      simp only [← hR_sq, Matrix.mul_apply, conjTranspose_apply]
    rw [hadamard_apply, hij, Finset.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [D, diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  refine (numericalRadius_le_iff (mul_nonneg hc B.numericalRadius_nonneg)).mpr ?_
  intro w hw
  rcases mem_numericalRange_iff.mp hw with ⟨x, hx, rfl⟩
  have hsum_norm_sq : ∑ k : n, ‖(D k).toEuclideanLin x‖ ^ 2 ≤ c := by
    have hDk (k : n) : ‖(D k).toEuclideanLin x‖ ^ 2 = ∑ j : n, ‖R k j‖ ^ 2 * ‖x.ofLp j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [D, toLpLin_apply, mulVec_diagonal, mul_pow]
    simp_rw [hDk]
    rw [Finset.sum_comm]
    calc ∑ j : n, ∑ k : n, ‖R k j‖ ^ 2 * ‖x.ofLp j‖ ^ 2
        = ∑ j : n, (∑ k : n, ‖R k j‖ ^ 2) * ‖x.ofLp j‖ ^ 2 := by simp_rw [← Finset.sum_mul]
      _ ≤ ∑ j : n, c * ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j ▸ mul_le_mul_of_nonneg_right (hdiag j) (sq_nonneg _)
      _ = c := by rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hx, one_pow, mul_one]
  calc ‖⟪x, (A ⊙ B).toEuclideanLin x⟫_ℂ‖
      = ‖∑ k : n, ⟪x, ((D k)ᴴ * B * D k).toEuclideanLin x⟫_ℂ‖ := by
        rw [hdecomp, map_sum, LinearMap.sum_apply, inner_sum]
    _ ≤ ∑ k : n, ‖⟪x, ((D k)ᴴ * B * D k).toEuclideanLin x⟫_ℂ‖ := norm_sum_le _ _
    _ = ∑ k : n, ‖⟪(D k).toEuclideanLin x, B.toEuclideanLin ((D k).toEuclideanLin x)⟫_ℂ‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [(D k).inner_toEuclideanLin_toEuclideanLin B x]
    _ ≤ ∑ k : n, B.numericalRadius * ‖(D k).toEuclideanLin x‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦
          norm_inner_le_numericalRadius_mul_norm_sq B ((D k).toEuclideanLin x)
    _ = B.numericalRadius * ∑ k : n, ‖(D k).toEuclideanLin x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ c * B.numericalRadius := by
        rw [mul_comm c]
        exact mul_le_mul_of_nonneg_left hsum_norm_sq B.numericalRadius_nonneg

/-- **Positive-semidefinite diagonal multiplier bound for the numerical radius** (`Finset.sup'`
form): on a nonempty finite index type `n`, for every positive-semidefinite `A` and any `B`,
`(A ⊙ B).numericalRadius ≤ (max_j (A j j).re) * B.numericalRadius`. -/
theorem PosSemidef.numericalRadius_hadamard_le_sup'_re_diag_mul [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix n n ℂ) :
    (A ⊙ B).numericalRadius ≤
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A j j).re) * B.numericalRadius := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hj₀ : 0 ≤ (A j₀ j₀).re := (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j₀))).1
  have hc : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A j j).re :=
    hj₀.trans (Finset.le_sup' (fun j ↦ (A j j).re) (Finset.mem_univ j₀))
  exact hA.numericalRadius_hadamard_le_of_re_diag_le B hc fun j ↦
    Finset.le_sup' (fun i ↦ (A i i).re) (Finset.mem_univ j)

/-- Correlation-matrix Hadamard contraction for the numerical radius: if `A` is positive
semidefinite with unit diagonal (`A j j = 1` for all `j`), then
`(A ⊙ B).numericalRadius ≤ B.numericalRadius`. -/
theorem PosSemidef.numericalRadius_hadamard_le_of_diag_eq_one {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ j, A j j = 1) (B : Matrix n n ℂ) :
    (A ⊙ B).numericalRadius ≤ B.numericalRadius := by
  simpa only [one_mul] using hA.numericalRadius_hadamard_le_of_re_diag_le B zero_le_one fun j ↦ by
    rw [hdiag j, Complex.one_re]

end PosSemidefMultiplier

end HadamardBounds

end

/-! ### Sharp `Fin 2` Attainment and Separation Witnesses -/

section SharpWitnesses

open scoped ComplexOrder

/-- The scaled `2 × 2` complex nilpotent shift matrix `[[0, 2], [0, 0]]`, attaining the sharp
multiplicative constants `4` in `w(X * Y) ≤ 4 * w(X) * w(Y)` and `2` in
`w(X ⊙ Y) ≤ 2 * w(X) * w(Y)`. -/
def nilpotentShiftTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 2], ![0, 0]]

/-- Definitional expansion of `Matrix.nilpotentShiftTwo`. -/
theorem nilpotentShiftTwo_def : nilpotentShiftTwo = Matrix.of ![![0, 2], ![0, 0]] := by rfl

/-- Entrywise evaluation of `Matrix.nilpotentShiftTwo`. -/
@[simp, grind =] theorem nilpotentShiftTwo_apply (i j : Fin 2) :
    nilpotentShiftTwo i j = if i = 0 ∧ j = 1 then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nilpotentShiftTwo_def]

noncomputable section

private lemma nilpotentShiftTwo_eq_two_smul_single :
    nilpotentShiftTwo = (2 : ℂ) • Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2` nilpotent shift `Matrix.nilpotentShiftTwo` has numerical radius `1`. -/
@[simp] theorem numericalRadius_nilpotentShiftTwo : nilpotentShiftTwo.numericalRadius = 1 := by
  rw [nilpotentShiftTwo_eq_two_smul_single, numericalRadius_smul,
    numericalRadius_single_zero_one_fin_two]; norm_num

/-- The transpose `nilpotentShiftTwoᵀ` has numerical radius `1`. -/
@[simp] theorem numericalRadius_transpose_nilpotentShiftTwo :
    (nilpotentShiftTwoᵀ).numericalRadius = 1 := by
  have htr : nilpotentShiftTwoᵀ = nilpotentShiftTwoᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [htr, numericalRadius_conjTranspose, numericalRadius_nilpotentShiftTwo]

/-- Sharpness of the constant `4` in `Matrix.numericalRadius_mul_le_four_mul`:
`(nilpotentShiftTwo * nilpotentShiftTwoᵀ).numericalRadius = 4` while both factors have numerical
radius `1`. -/
theorem numericalRadius_mul_nilpotentShiftTwo_transpose :
    (nilpotentShiftTwo * nilpotentShiftTwoᵀ).numericalRadius = 4 := by
  refine le_antisymm ?_ ?_
  · simpa using numericalRadius_mul_le_four_mul nilpotentShiftTwo nilpotentShiftTwoᵀ
  · have h00 : (nilpotentShiftTwo * nilpotentShiftTwoᵀ) 0 0 = 4 := by
      simp [Matrix.mul_apply]; norm_num
    have hdiag := (nilpotentShiftTwo * nilpotentShiftTwoᵀ).norm_diag_le_numericalRadius 0
    rw [h00] at hdiag; norm_num at hdiag; exact hdiag

/-- Sharpness of the constant `2` in `Matrix.numericalRadius_hadamard_le_two_mul`:
`(nilpotentShiftTwo ⊙ nilpotentShiftTwo).numericalRadius = 2` while `nilpotentShiftTwo` has
numerical radius `1`. -/
theorem numericalRadius_hadamard_nilpotentShiftTwo_self :
    (nilpotentShiftTwo ⊙ nilpotentShiftTwo).numericalRadius = 2 := by
  have hhad : nilpotentShiftTwo ⊙ nilpotentShiftTwo = (2 : ℂ) • nilpotentShiftTwo := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hhad, numericalRadius_smul, numericalRadius_nilpotentShiftTwo]; norm_num

/-- Sharpness of the constant `2` in `Matrix.Commute.numericalRadius_mul_le_two_mul`: on
`Fin 2 × Fin 2`, the commuting Kronecker shifts `nilpotentShiftTwo ⊗ₖ 1` and
`1 ⊗ₖ nilpotentShiftTwo` each have numerical radius `1` and product of numerical radius `2`. -/
theorem exists_commute_numericalRadius_mul_eq_two_mul :
    ∃ X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      Commute X Y ∧ X.numericalRadius = 1 ∧ Y.numericalRadius = 1 ∧
        (X * Y).numericalRadius = 2 * X.numericalRadius * Y.numericalRadius := by
  let X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    nilpotentShiftTwo ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ nilpotentShiftTwo
  have hcomm : Commute X Y := commute_kronecker_one_and_one_kronecker _ _
  have hmul : X * Y = nilpotentShiftTwo ⊗ₖ nilpotentShiftTwo := by
    dsimp only [X, Y]; rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hX_le : X.numericalRadius ≤ 1 :=
    (numericalRadius_kronecker_one_le nilpotentShiftTwo).trans_eq numericalRadius_nilpotentShiftTwo
  have hY_le : Y.numericalRadius ≤ 1 :=
    (numericalRadius_one_kronecker_le nilpotentShiftTwo).trans_eq numericalRadius_nilpotentShiftTwo
  have hXY_ge : 2 ≤ (X * Y).numericalRadius := by
    rw [hmul, ← numericalRadius_hadamard_nilpotentShiftTwo_self]
    exact numericalRadius_hadamard_le_kronecker nilpotentShiftTwo nilpotentShiftTwo
  have hXY_le : (X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius :=
    Commute.numericalRadius_mul_le_two_mul hcomm
  have hX_eq : X.numericalRadius = 1 := by nlinarith [X.numericalRadius_nonneg]
  have hY_eq : Y.numericalRadius = 1 := by nlinarith [Y.numericalRadius_nonneg]
  refine ⟨X, Y, hcomm, hX_eq, hY_eq, ?_⟩
  rw [hX_eq, hY_eq] at hXY_le ⊢; linarith

/-- Strict separation on `Fin 2` between the positive-semidefinite diagonal multiplier bound
(`1 * 1 = 1`) and the normal product bound (`w(A) * w(B) = 2 * 1 = 2`) for the all-ones matrix
`A = Matrix.of 1` and `B = nilpotentShiftTwo`. -/
theorem numericalRadius_hadamard_of_one_nilpotentShiftTwo_lt_mul :
    ((Matrix.of (1 : Fin 2 → Fin 2 → ℂ)) ⊙ nilpotentShiftTwo).numericalRadius <
      (Matrix.of (1 : Fin 2 → Fin 2 → ℂ)).numericalRadius *
        nilpotentShiftTwo.numericalRadius := by
  have hpos : (Matrix.of (1 : Fin 2 → Fin 2 → ℂ)).PosSemidef := posSemidef_of_one
  have hwJ : (Matrix.of (1 : Fin 2 → Fin 2 → ℂ)).numericalRadius = 2 := by
    rw [hpos.isHermitian.numericalRadius_eq_l2_opNorm, l2_opNorm_of_one]; norm_num
  rw [of_one_hadamard, numericalRadius_nilpotentShiftTwo, hwJ]; norm_num

end

end SharpWitnesses

end Matrix
