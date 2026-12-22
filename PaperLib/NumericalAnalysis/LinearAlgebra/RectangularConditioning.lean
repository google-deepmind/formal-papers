module

public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# Rectangular Spectral Conditioning, Submatrix Monotonicity, and $\ell_0$-Regularized Least Squares

For rectangular matrices over `RCLike` scalar fields (`ℝ` and `ℂ`) and $\ell_0$-regularized
Frobenius least-squares problems over `ℝ`, this module develops:

1. **Rectangular spectral condition number (`Matrix.l2CondNumberRect`)**: the spectral ratio
   `‖A‖ / A.minSingularValue` in the `Matrix.Norms.L2Operator` norm, defined via the canonical
   rectangular condition number carrier `PaperLib.Matrix.rectCondNumber` (with `0` guard when
   `A.minSingularValue = 0`), together with nonnegativity, zero-guard lemmas, the lower bound
   `1 ≤ A.l2CondNumberRect` for full-column-rank matrices, unit-sphere attainment of
   `Matrix.minSingularValue`, the inverse spectral norm identity `‖A⁻¹‖ = (A.minSingularValue)⁻¹`,
   and exact agreement with `Matrix.l2CondNumber` for arbitrary nonsingular square matrices
   `A : Matrix n n 𝕜` (including empty index types).
2. **Column-submatrix monotonicity and Gram positive definiteness**: extracting columns along an
   injective map `e : n' → n` never increases the spectral norm `‖A‖`, never decreases
   `Matrix.minSingularValue` (when `[Nonempty n']`), never increases `Matrix.l2CondNumberRect`
   (when `[Nonempty n']` and `0 < A.minSingularValue`), and preserves both Gram positive
   definiteness `(Aᴴ * A).PosDef` and Gram invertibility `IsUnit (Aᴴ * A)`.
3. **Singularity characterization and near-null ill-conditioning bounds**: nontrivial kernel
   vectors force `A.minSingularValue = 0` and `(Aᴴ * A).det = 0`, and conversely when
   `[Nonempty n]`, `A.minSingularValue = 0` implies `(Aᴴ * A).det = 0` and yields a unit kernel
   vector; quantitatively, any near-null vector `‖A.toEuclideanLin c‖ ≤ ε * ‖c‖` bounds
   `A.minSingularValue ≤ ε` from above and `‖A‖ / ε ≤ A.l2CondNumberRect` from below.
4. **$\ell_0$-regularized Frobenius least squares (`Matrix.l0FrobeniusObjective`)**:
   unconditional existence of a global minimizer of `‖B - A * X‖_F ^ 2 + lam * X.nnz` for any
   `0 ≤ lam` via orthogonal projection (`Submodule.starProjection`) onto finite support
   subspaces, columnwise additive decoupling, support-restricted least-squares optimality and
   normal equations `(Aᵀ * (A * X_opt - B)) i j = 0` on active entries, and sharpness of
   `0 ≤ lam` via a `1 × 1` non-existence witness for every `lam < 0`.

## Main declarations

- `Matrix.l2CondNumberRect`, `Matrix.l2CondNumberRect_eq_rectCondNumber_of_minSingularValue_pos`,
  `Matrix.l2CondNumberRect_def`, `Matrix.l2CondNumberRect_nonneg`,
  `Matrix.l2CondNumberRect_zero`, `Matrix.l2CondNumberRect_of_minSingularValue_eq_zero`,
  `Matrix.l2CondNumberRect_of_isEmpty`, `Matrix.one_le_l2CondNumberRect`,
  `Matrix.l2CondNumberRect_eq_div_singularValues`,
  `Matrix.exists_norm_eq_one_norm_toEuclideanLin_eq_minSingularValue`,
  `Matrix.l2_opNorm_inv_eq_inv_minSingularValue`, `Matrix.l2CondNumberRect_eq_l2CondNumber`.
- `Matrix.l2_opNorm_submatrix_cols_le`, `Matrix.isUnit_gram_iff_injective_toEuclideanLin`,
  `Matrix.posDef_gram_iff_isUnit_gram`, `Matrix.minSingularValue_pos_iff_isUnit_gram`,
  `Matrix.minSingularValue_le_submatrix_cols`, `Matrix.l2CondNumberRect_submatrix_cols_le`,
  `Matrix.posDef_gram_submatrix_cols`, `Matrix.isUnit_gram_submatrix_cols`.
- `Matrix.minSingularValue_eq_zero_of_mulVec_eq_zero`,
  `Matrix.exists_unit_ker_of_minSingularValue_eq_zero`,
  `Matrix.minSingularValue_le_div_of_norm_mulVec_le`,
  `Matrix.div_le_l2CondNumberRect_of_norm_mulVec_le`.
- `Matrix.l0FrobeniusObjective`, `Matrix.l0FrobeniusObjective_def`,
  `Matrix.l0FrobeniusObjective_nonneg`, `Matrix.l0FrobeniusObjective_zero`,
  `Matrix.l0FrobeniusObjective_zero_param`, `Matrix.l0FrobeniusObjective_eq_sum_cols`,
  `Matrix.exists_isMin_l0FrobeniusObjective`, `Matrix.isMin_l0FrobeniusObjective_col`,
  `Matrix.isMin_frobenius_on_sparsityPattern_of_isMin_l0FrobeniusObjective`,
  `Matrix.isMin_l0FrobeniusObjective_normal_eq`,
  `Matrix.not_exists_isMin_l0FrobeniusObjective_of_neg`.

## Axioms

All results in this module rely only on the standard Lean axioms.

## References

* Diemen Delgado-Cano, Erick Kracht, Urban Fasel, Benjamin Herrmann, *SINDy on slow manifolds*,
  arXiv:2507.00747 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Rectangular spectral condition number -/

section RectCondNumber

open scoped Matrix.Norms.L2Operator

section GeneralRectCond
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The rectangular Euclidean spectral condition number
$\kappa_2(A) = \|A\|_{2 \to 2} / \sigma_{\min}(A)$ of `A : Matrix m n 𝕜`
(delegating to `PaperLib.Matrix.rectCondNumber` when `0 < A.minSingularValue`, and evaluating to
`0` when `A.minSingularValue = 0`, in particular when `n` is empty or `A` is rank-deficient). -/
noncomputable def l2CondNumberRect (A : Matrix m n 𝕜) : ℝ := by
  classical
  exact if 0 < A.minSingularValue then PaperLib.Matrix.rectCondNumber A else 0

/-- When `0 < A.minSingularValue`, `Matrix.l2CondNumberRect` agrees with
`PaperLib.Matrix.rectCondNumber`. -/
theorem l2CondNumberRect_eq_rectCondNumber_of_minSingularValue_pos [DecidableEq m]
    {A : Matrix m n 𝕜} (hσ : 0 < A.minSingularValue) :
    A.l2CondNumberRect = PaperLib.Matrix.rectCondNumber A := by
  rw [l2CondNumberRect]
  split_ifs
  convert rfl

/-- Definitional expansion of `Matrix.l2CondNumberRect`. -/
theorem l2CondNumberRect_def (A : Matrix m n 𝕜) :
    A.l2CondNumberRect = ‖A‖ / A.minSingularValue := by
  classical
  rw [l2CondNumberRect]
  split_ifs with hσ
  · have hinj_lin : Function.Injective A.toEuclideanLin := (A.minSingularValue_pos_iff.mp hσ).2
    have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
      have hlin : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) :=
        WithLp.ofLp_injective 2 hxy
      exact congrArg WithLp.ofLp (hinj_lin hlin)
    exact PaperLib.Matrix.rectCondNumber_eq_div_minSingularValue_of_mulVec_injective hinj
  · have h0 : A.minSingularValue = 0 :=
      le_antisymm (not_lt.mp hσ) A.minSingularValue_nonneg
    rw [h0, div_zero]

/-- `Matrix.l2CondNumberRect` is unconditionally nonnegative. -/
theorem l2CondNumberRect_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.l2CondNumberRect := by
  rw [l2CondNumberRect_def]
  exact div_nonneg (norm_nonneg A) A.minSingularValue_nonneg

/-- The rectangular condition number of the zero matrix is `0`. -/
@[simp, grind =]
theorem l2CondNumberRect_zero : (0 : Matrix m n 𝕜).l2CondNumberRect = 0 := by
  simp [l2CondNumberRect_def]

/-- Totalized-value guard: when `A.minSingularValue = 0`, `A.l2CondNumberRect` evaluates to `0`. -/
theorem l2CondNumberRect_of_minSingularValue_eq_zero {A : Matrix m n 𝕜}
    (hσ : A.minSingularValue = 0) : A.l2CondNumberRect = 0 := by
  rw [l2CondNumberRect_def, hσ, div_zero]

/-- On an empty column index type `n`, `Matrix.l2CondNumberRect` evaluates to `0`. -/
@[simp, grind =]
theorem l2CondNumberRect_of_isEmpty [IsEmpty n] (A : Matrix m n 𝕜) : A.l2CondNumberRect = 0 :=
  l2CondNumberRect_of_minSingularValue_eq_zero A.minSingularValue_of_isEmpty

/-- When `0 < A.minSingularValue`, the rectangular spectral condition number satisfies
`1 ≤ A.l2CondNumberRect`. -/
theorem one_le_l2CondNumberRect {A : Matrix m n 𝕜} (hσ : 0 < A.minSingularValue) :
    1 ≤ A.l2CondNumberRect := by
  classical
  have hne : A ≠ 0 := by
    intro h0
    rw [h0, minSingularValue_zero] at hσ
    exact lt_irrefl 0 hσ
  rw [l2CondNumberRect_eq_rectCondNumber_of_minSingularValue_pos hσ]
  exact PaperLib.Matrix.one_le_rectCondNumber_of_ne_zero hne

/-- Singular-value ratio formula for `Matrix.l2CondNumberRect`. -/
theorem l2CondNumberRect_eq_div_singularValues (A : Matrix m n 𝕜) :
    A.l2CondNumberRect =
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (Fintype.card n - 1) := by
  rw [l2CondNumberRect_def, l2_opNorm_eq_singularValues_zero, minSingularValue_def]

/-- **Unit-sphere attainment of `Matrix.minSingularValue`**: whenever `n` is nonempty, there
exists a unit vector `v : EuclideanSpace 𝕜 n` attaining `‖A.toEuclideanLin v‖ = A.minSingularValue`.
-/
theorem exists_norm_eq_one_norm_toEuclideanLin_eq_minSingularValue [Nonempty n]
    (A : Matrix m n 𝕜) :
    ∃ v : EuclideanSpace 𝕜 n, ‖v‖ = 1 ∧ ‖A.toEuclideanLin v‖ = A.minSingularValue := by
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    ⟨Fintype.card n - 1, (Nat.sub_lt Fintype.card_pos Nat.one_pos).trans_eq hfin.symm⟩
  refine ⟨A.toEuclideanLin.rightSingularBasis idx,
    A.toEuclideanLin.rightSingularBasis.norm_eq_one idx, ?_⟩
  rw [A.minSingularValue_def]
  simp [idx]

end GeneralRectCond

section SquareComparison
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Inverse spectral operator norm via `Matrix.minSingularValue`**: for any nonempty finite index
type `n` and nonsingular square matrix `A : Matrix n n 𝕜`, `‖A⁻¹‖ = (A.minSingularValue)⁻¹`. -/
theorem l2_opNorm_inv_eq_inv_minSingularValue [Nonempty n] {A : Matrix n n 𝕜} (hA : IsUnit A) :
    ‖A⁻¹‖ = (A.minSingularValue)⁻¹ := by
  have hσ : 0 < A.minSingularValue :=
    PaperLib.Matrix.minSingularValue_pos_of_mulVec_injective
      (_root_.Matrix.mulVec_injective_iff_isUnit.mpr hA)
  open scoped ComplexOrder in
  refine mul_right_cancel₀ hσ.ne' ?_
  rw [← _root_.Matrix.IsUnit.pinv_eq_inv hA,
    PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective
      (_root_.Matrix.mulVec_injective_iff_isUnit.mpr hA),
    inv_mul_cancel₀ hσ.ne']

/-- **General square compatibility of `Matrix.l2CondNumberRect`**: for any finite index type `n`
(including empty `n`) and any nonsingular square matrix `A : Matrix n n 𝕜`,
`A.l2CondNumberRect = A.l2CondNumber`. -/
theorem l2CondNumberRect_eq_l2CondNumber {A : Matrix n n 𝕜} (hA : IsUnit A) :
    A.l2CondNumberRect = A.l2CondNumber := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · rw [Subsingleton.elim A 0, l2CondNumberRect_zero, l2CondNumber_zero]
  · have hσ : 0 < A.minSingularValue :=
      PaperLib.Matrix.minSingularValue_pos_of_mulVec_injective
        (_root_.Matrix.mulVec_injective_iff_isUnit.mpr hA)
    rw [l2CondNumberRect_eq_rectCondNumber_of_minSingularValue_pos hσ,
      PaperLib.Matrix.IsUnit.rectCondNumber_eq_l2CondNumber hA]

end SquareComparison

end RectCondNumber

/-! ### 2. Column-submatrix monotonicity and Gram positive definiteness -/

section SubmatrixMonotonicity

open scoped ComplexOrder

private lemma toEuclideanLin_piLpExtendByZero_cols {m n n' 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) {e : n' → n} (he : Function.Injective e) (v : EuclideanSpace 𝕜 n') :
    A.toEuclideanLin (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 ⟨e, he⟩ v) =
      (A.submatrix id e).toEuclideanLin v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [toLpLin_apply, mulVec, dotProduct, submatrix_apply, id_eq]
  exact LinearIsometry.sum_mul_piLpExtendByZero (p := 2) ⟨e, he⟩ v (fun j ↦ A i j)

/-- **Column-submatrix spectral norm monotonicity**: extracting columns along an injective map
`e : n' → n` never increases the Euclidean spectral operator norm `‖A‖`. -/
theorem l2_opNorm_submatrix_cols_le {m n n' 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) {e : n' → n} (he : Function.Injective e) :
    open scoped Matrix.Norms.L2Operator in
    ‖A.submatrix id e‖ ≤ ‖A‖ :=
  A.l2_opNorm_submatrix_le Function.injective_id he

/-- Over an `RCLike` scalar field, the Gram matrix `Aᴴ * A` is invertible if and only if
`A.toEuclideanLin` is injective. -/
theorem isUnit_gram_iff_injective_toEuclideanLin {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    IsUnit (Aᴴ * A) ↔ Function.Injective A.toEuclideanLin := by
  classical
  open scoped InnerProductSpace in
  constructor
  · intro hA x y hxy
    have h0 : A.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsub : A *ᵥ (x - y).ofLp = 0 := congrArg WithLp.ofLp h0
    have hmul : (Aᴴ * A) *ᵥ (x - y).ofLp = (Aᴴ * A) *ᵥ 0 := by
      rw [← mulVec_mulVec, hsub, mulVec_zero, mulVec_zero]
    have hxy0 : (x - y).ofLp = 0 := mulVec_injective_of_isUnit hA hmul
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hxy0)
  · intro hinj
    rw [← mulVec_injective_iff_isUnit]
    intro u v huv
    suffices u - v = 0 from sub_eq_zero.mp this
    have hv : (Aᴴ * A) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 (u - v)
    have hx0 : (Aᴴ * A).toEuclideanLin x = 0 := WithLp.ofLp_injective 2 hv
    have hnorm : ‖A.toEuclideanLin x‖ ^ 2 = 0 := by
      have hre : RCLike.re ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_𝕜 =
          RCLike.re ⟪x, (Aᴴ * A).toEuclideanLin x⟫_𝕜 := by
        have hcomp : (Aᴴ * A).toEuclideanLin x = Aᴴ.toEuclideanLin (A.toEuclideanLin x) := by
          apply WithLp.ofLp_injective 2
          simp [toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hcomp, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      rw [inner_self_eq_norm_sq, hx0, inner_zero_right, map_zero] at hre
      exact hre
    have hAx : A.toEuclideanLin x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hx_eq : x = 0 := hinj (hAx.trans (map_zero _).symm)
    exact congrArg WithLp.ofLp hx_eq

/-- Over an `RCLike` scalar field, the Gram matrix `Aᴴ * A` is positive definite if and only if
it is invertible. -/
theorem posDef_gram_iff_isUnit_gram {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    (Aᴴ * A).PosDef ↔ IsUnit (Aᴴ * A) := by
  constructor
  · exact Matrix.PosDef.isUnit
  · intro hA
    have hinj : Function.Injective A.toEuclideanLin :=
      (isUnit_gram_iff_injective_toEuclideanLin A).mp hA
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_conjTranspose_mul_self A, fun x hx ↦ ?_⟩
    have hAx_ne : A *ᵥ x ≠ 0 := by
      intro h0
      have hlin : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin 0 := by
        rw [map_zero]
        apply WithLp.ofLp_injective 2
        simpa using h0
      exact hx (congrArg WithLp.ofLp (hinj hlin))
    have hdot : star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hAx_ne

/-- Strict positivity of `A.minSingularValue` characterizes nonemptiness of `n` together with
invertibility of the Gram matrix `Aᴴ * A`. -/
theorem minSingularValue_pos_iff_isUnit_gram {m n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    0 < A.minSingularValue ↔ Nonempty n ∧ IsUnit (Aᴴ * A) := by
  rw [A.minSingularValue_pos_iff, A.isUnit_gram_iff_injective_toEuclideanLin]

/-- **Column-submatrix minimum singular value monotonicity**: extracting columns along an
injective map `e : n' → n` with `[Nonempty n']` never decreases `Matrix.minSingularValue`. -/
theorem minSingularValue_le_submatrix_cols {m n n' 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Nonempty n']
    (A : Matrix m n 𝕜) {e : n' → n} (he : Function.Injective e) :
    A.minSingularValue ≤ (A.submatrix id e).minSingularValue := by
  let B : Matrix m n' 𝕜 := A.submatrix id e
  obtain ⟨v, hv_norm, hBv⟩ := B.exists_norm_eq_one_norm_toEuclideanLin_eq_minSingularValue
  let emb : n' ↪ n := ⟨e, he⟩
  let vExt : EuclideanSpace 𝕜 n := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 emb v
  have hvExt_norm : ‖vExt‖ = 1 := by
    rw [← hv_norm]
    exact (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 emb).norm_map v
  have hAv : A.toEuclideanLin vExt = B.toEuclideanLin v :=
    A.toEuclideanLin_piLpExtendByZero_cols he v
  have hcoer := A.minSingularValue_mul_norm_le vExt
  rwa [hvExt_norm, mul_one, hAv, hBv] at hcoer

/-- **Column-submatrix condition number monotonicity**: if `0 < A.minSingularValue`,
`[Nonempty n']`, and `e : n' → n` is injective, then `0 < (A.submatrix id e).minSingularValue`
and `(A.submatrix id e).l2CondNumberRect ≤ A.l2CondNumberRect`. -/
theorem l2CondNumberRect_submatrix_cols_le {m n n' 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Nonempty n']
    {A : Matrix m n 𝕜} (hσ : 0 < A.minSingularValue) {e : n' → n} (he : Function.Injective e) :
    0 < (A.submatrix id e).minSingularValue ∧
      (A.submatrix id e).l2CondNumberRect ≤ A.l2CondNumberRect := by
  open scoped Matrix.Norms.L2Operator in
  have hsub_min : A.minSingularValue ≤ (A.submatrix id e).minSingularValue :=
    A.minSingularValue_le_submatrix_cols he
  have hsub_pos : 0 < (A.submatrix id e).minSingularValue := hσ.trans_le hsub_min
  refine ⟨hsub_pos, ?_⟩
  rw [l2CondNumberRect_def, l2CondNumberRect_def]
  exact div_le_div₀ (norm_nonneg A) (A.l2_opNorm_submatrix_cols_le he) hσ hsub_min

/-- **Column-submatrix Gram positive definiteness**: if `Aᴴ * A` is positive definite and
`e : n' → n` is injective, then `(A.submatrix id e)ᴴ * (A.submatrix id e)` is positive definite. -/
theorem posDef_gram_submatrix_cols {m n n' 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef) {e : n' → n} (he : Function.Injective e) :
    ((A.submatrix id e)ᴴ * (A.submatrix id e)).PosDef := by
  have hsub : (A.submatrix id e)ᴴ * (A.submatrix id e) = (Aᴴ * A).submatrix e e := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsub]
  exact hA.submatrix he

/-- **Column-submatrix Gram invertibility**: if `Aᴴ * A` is invertible and `e : n' → n` is
injective, then `(A.submatrix id e)ᴴ * (A.submatrix id e)` is invertible. -/
theorem isUnit_gram_submatrix_cols {m n n' 𝕜 : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {A : Matrix m n 𝕜} (hA : IsUnit (Aᴴ * A)) {e : n' → n} (he : Function.Injective e) :
    IsUnit ((A.submatrix id e)ᴴ * (A.submatrix id e)) :=
  (posDef_gram_submatrix_cols ((posDef_gram_iff_isUnit_gram A).mpr hA) he).isUnit

end SubmatrixMonotonicity

/-! ### 3. Singularity characterization and near-null ill-conditioning bounds -/

section IllConditioning

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- A nontrivial kernel vector `c ≠ 0` with `A *ᵥ c = 0` forces `A.minSingularValue = 0` and
`(Aᴴ * A).det = 0`. -/
theorem minSingularValue_eq_zero_of_mulVec_eq_zero {A : Matrix m n 𝕜} {c : n → 𝕜}
    (hc : c ≠ 0) (hAc : A *ᵥ c = 0) : A.minSingularValue = 0 ∧ (Aᴴ * A).det = 0 := by
  have hnot_inj : ¬ Function.Injective A.toEuclideanLin := by
    intro hinj
    let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 c
    have hv0 : A.toEuclideanLin v = A.toEuclideanLin 0 := by
      rw [map_zero]
      apply WithLp.ofLp_injective 2
      simpa [v] using hAc
    have hv_zero : v = 0 := hinj hv0
    exact hc (congrArg WithLp.ofLp hv_zero)
  have hmin0 : A.minSingularValue = 0 := by
    have hnot_pos : ¬ 0 < A.minSingularValue := by
      rw [A.minSingularValue_pos_iff]
      exact fun ⟨_, hinj⟩ ↦ hnot_inj hinj
    exact le_antisymm (not_lt.mp hnot_pos) A.minSingularValue_nonneg
  have hdet0 : (Aᴴ * A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨c, hc, ?_⟩
    rw [← mulVec_mulVec, hAc, mulVec_zero]
  exact ⟨hmin0, hdet0⟩

/-- **Converse singularity characterization**: whenever `n` is nonempty and
`A.minSingularValue = 0`, the Gram determinant `(Aᴴ * A).det` vanishes and there exists a unit
kernel vector `c : EuclideanSpace 𝕜 n` with `A.toEuclideanLin c = 0`. -/
theorem exists_unit_ker_of_minSingularValue_eq_zero [Nonempty n] {A : Matrix m n 𝕜}
    (hσ : A.minSingularValue = 0) :
    (Aᴴ * A).det = 0 ∧ ∃ c : EuclideanSpace 𝕜 n, ‖c‖ = 1 ∧ A.toEuclideanLin c = 0 := by
  obtain ⟨c, hc_norm, hAc_norm⟩ := A.exists_norm_eq_one_norm_toEuclideanLin_eq_minSingularValue
  rw [hσ] at hAc_norm
  have hAc : A.toEuclideanLin c = 0 := norm_eq_zero.mp hAc_norm
  have hc_ne : c.ofLp ≠ 0 := by
    intro h0
    have hc0 : c = 0 := WithLp.ofLp_injective 2 h0
    rw [hc0, norm_zero] at hc_norm
    exact zero_ne_one hc_norm
  have hAc_mul : A *ᵥ c.ofLp = 0 := congrArg WithLp.ofLp hAc
  exact ⟨(minSingularValue_eq_zero_of_mulVec_eq_zero hc_ne hAc_mul).2, c, hc_norm, hAc⟩

/-- **Minimum singular value upper bound from a near-null vector**: if `c ≠ 0` satisfies
`‖A.toEuclideanLin c‖ ≤ ε * ‖c‖`, then `A.minSingularValue ≤ ε`. -/
theorem minSingularValue_le_div_of_norm_mulVec_le (A : Matrix m n 𝕜) {c : EuclideanSpace 𝕜 n}
    {ε : ℝ} (hc : c ≠ 0) (hle : ‖A.toEuclideanLin c‖ ≤ ε * ‖c‖) :
    A.minSingularValue ≤ ε := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  exact le_of_mul_le_mul_right ((A.minSingularValue_mul_norm_le c).trans hle) hc_pos

/-- **Quantitative ill-conditioning lower bound**: if `0 < A.minSingularValue`, `0 < ε`, and a
nonzero vector `c` satisfies `‖A.toEuclideanLin c‖ ≤ ε * ‖c‖`, then
`‖A‖ / ε ≤ A.l2CondNumberRect`. -/
theorem div_le_l2CondNumberRect_of_norm_mulVec_le {A : Matrix m n 𝕜} (hσ : 0 < A.minSingularValue)
    {ε : ℝ} (hε : 0 < ε) {c : EuclideanSpace 𝕜 n} (hc : c ≠ 0)
    (hle : ‖A.toEuclideanLin c‖ ≤ ε * ‖c‖) :
    open scoped Matrix.Norms.L2Operator in
    ‖A‖ / ε ≤ A.l2CondNumberRect := by
  open scoped Matrix.Norms.L2Operator in
  have hmin_le : A.minSingularValue ≤ ε := A.minSingularValue_le_div_of_norm_mulVec_le hc hle
  rw [l2CondNumberRect_def, div_le_div_iff₀ hε hσ]
  exact mul_le_mul_of_nonneg_left hmin_le (norm_nonneg A)

end IllConditioning

/-! ### 4. $\ell_0$-regularized Frobenius least squares -/

section L0FrobeniusLeastSquares

open scoped Matrix.Norms.Frobenius

section GeneralL0
variable {m l k : Type*} [Fintype m] [Fintype l] [Fintype k]

/-- The $\ell_0$-regularized Frobenius least-squares objective
$\|B - A X\|_{\mathrm{F}}^2 + \lambda \,\mathrm{nnz}(X)$. -/
noncomputable def l0FrobeniusObjective (A : Matrix m l ℝ) (B : Matrix m k ℝ) (lam : ℝ)
    (X : Matrix l k ℝ) : ℝ :=
  open scoped Matrix.Norms.Frobenius in ‖B - A * X‖ ^ 2 + lam * (X.nnz : ℝ)

/-- Definitional expansion of `Matrix.l0FrobeniusObjective`. -/
theorem l0FrobeniusObjective_def (A : Matrix m l ℝ) (B : Matrix m k ℝ) (lam : ℝ)
    (X : Matrix l k ℝ) :
    l0FrobeniusObjective A B lam X = ‖B - A * X‖ ^ 2 + lam * (X.nnz : ℝ) := by
  rfl

/-- Nonnegativity of `Matrix.l0FrobeniusObjective` when `0 ≤ lam`. -/
theorem l0FrobeniusObjective_nonneg (A : Matrix m l ℝ) (B : Matrix m k ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (X : Matrix l k ℝ) : 0 ≤ l0FrobeniusObjective A B lam X := by
  rw [l0FrobeniusObjective_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (Nat.cast_nonneg _))

/-- Evaluating `Matrix.l0FrobeniusObjective` at `X = 0` yields `‖B‖_F ^ 2`. -/
@[simp, grind =]
theorem l0FrobeniusObjective_zero (A : Matrix m l ℝ) (B : Matrix m k ℝ) (lam : ℝ) :
    l0FrobeniusObjective A B lam 0 = ‖B‖ ^ 2 := by
  simp [l0FrobeniusObjective_def]

/-- At zero sparsity penalty `lam = 0`, `Matrix.l0FrobeniusObjective` reduces to
`‖B - A * X‖_F ^ 2`. -/
@[simp, grind =]
theorem l0FrobeniusObjective_zero_param (A : Matrix m l ℝ) (B : Matrix m k ℝ)
    (X : Matrix l k ℝ) :
    l0FrobeniusObjective A B 0 X = ‖B - A * X‖ ^ 2 := by
  simp [l0FrobeniusObjective_def]

private lemma frobenius_norm_sq_eq_sum_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    ‖M‖ ^ 2 = ∑ i : p, ∑ j : q, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma nnz_eq_sum_ite {p q R : Type*} [Zero R] [Fintype p] [Fintype q]
    [DecidableEq R] (M : Matrix p q R) :
    M.nnz = ∑ i : p, ∑ j : q, if M i j ≠ 0 then 1 else 0 := by
  have hset : M.sparsityPattern = ((Finset.univ.filter fun t : p × q ↦ M t.1 t.2 ≠ 0) :
      Set (p × q)) := by
    ext ⟨i, j⟩
    simp [mem_sparsityPattern_iff]
  rw [nnz_def, hset, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type]

/-- **Columnwise additive decomposition** of `Matrix.l0FrobeniusObjective`: the multi-column
objective equals the sum of the single-column objectives over all columns `j : k`. -/
theorem l0FrobeniusObjective_eq_sum_cols (A : Matrix m l ℝ) (B : Matrix m k ℝ) (lam : ℝ)
    (X : Matrix l k ℝ) :
    l0FrobeniusObjective A B lam X =
      ∑ j : k, l0FrobeniusObjective A (B.submatrix id fun _ : Fin 1 ↦ j) lam
        (X.submatrix id fun _ : Fin 1 ↦ j) := by
  classical
  have hsub (j : k) :
      (B - A * X).submatrix id (fun _ : Fin 1 ↦ j) =
        B.submatrix id (fun _ : Fin 1 ↦ j) - A * (X.submatrix id fun _ : Fin 1 ↦ j) := by
    ext i r
    simp [Matrix.mul_apply]
  have hfrob :
      ‖B - A * X‖ ^ 2 =
        ∑ j : k,
          ‖B.submatrix id (fun _ : Fin 1 ↦ j) - A * (X.submatrix id fun _ : Fin 1 ↦ j)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hsub j, frobenius_norm_sq_eq_sum_sq]
    simp
  have hnnz :
      (X.nnz : ℝ) = ∑ j : k, ((X.submatrix id fun _ : Fin 1 ↦ j).nnz : ℝ) := by
    have hnat : X.nnz = ∑ j : k, (X.submatrix id fun _ : Fin 1 ↦ j).nnz := by
      rw [nnz_eq_sum_ite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [nnz_eq_sum_ite]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : X i j = 0 <;> simp [h]
    rw [hnat, Nat.cast_sum]
  simp only [l0FrobeniusObjective_def]
  rw [hfrob, hnnz, Finset.mul_sum, ← Finset.sum_add_distrib]

private noncomputable def matrixToEuclidean :
    Matrix m k ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (m × k) where
  toFun M := WithLp.toLp 2 (fun p : m × k ↦ M p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  left_inv _ := by ext i j; rfl
  right_inv _ := by apply WithLp.ofLp_injective 2; ext ⟨i, j⟩; rfl

private lemma norm_matrixToEuclidean_sq (M : Matrix m k ℝ) :
    ‖(matrixToEuclidean (m := m) (k := k)) M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [matrixToEuclidean, LinearEquiv.coe_mk, Real.norm_eq_abs, sq_abs, Real.rpow_two]
  rfl

private lemma norm_sq_sub_starProjection_le (U : Submodule ℝ (EuclideanSpace ℝ (m × k)))
    [U.HasOrthogonalProjection] (z y : EuclideanSpace ℝ (m × k)) (hy : y ∈ U) :
    ‖z - U.starProjection z‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  open scoped InnerProductSpace in
  have hsplit : z - y = (z - U.starProjection z) + (U.starProjection z - y) := by abel
  have horth : ⟪z - U.starProjection z, U.starProjection z - y⟫_ℝ = 0 :=
    U.starProjection_inner_eq_zero z _ (U.sub_mem (U.starProjection_apply_mem z) hy)
  rw [hsplit, norm_add_sq (𝕜 := ℝ), horth, map_zero, mul_zero, add_zero]
  linarith [sq_nonneg ‖U.starProjection z - y‖]

/-- **Unconditional existence of a global minimizer for $\ell_0$-regularized Frobenius least
squares**: for any design matrix `A : Matrix m l ℝ`, target `B : Matrix m k ℝ`, and regularization
weight `0 ≤ lam`, there exists `X_opt : Matrix l k ℝ` minimizing `l0FrobeniusObjective A B lam`
over all `Matrix l k ℝ`. -/
theorem exists_isMin_l0FrobeniusObjective (A : Matrix m l ℝ) (B : Matrix m k ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ X_opt : Matrix l k ℝ, ∀ X : Matrix l k ℝ,
      l0FrobeniusObjective A B lam X_opt ≤ l0FrobeniusObjective A B lam X := by
  classical
  let toE := matrixToEuclidean (m := m) (k := k)
  let mulA : Matrix l k ℝ →ₗ[ℝ] Matrix m k ℝ :=
    { toFun := (A * ·)
      map_add' := fun X Y ↦ Matrix.mul_add A X Y
      map_smul' := fun c X ↦ Matrix.mul_smul A c X }
  let mulL : Matrix l k ℝ →ₗ[ℝ] EuclideanSpace ℝ (m × k) :=
    toE.toLinearMap.comp mulA
  let subU (S : Finset (l × k)) : Submodule ℝ (EuclideanSpace ℝ (m × k)) :=
    (sparsitySubmodule ℝ (S : Set (l × k))).map mulL
  have hproj (S : Finset (l × k)) :
      ∃ X_S ∈ sparsitySubmodule ℝ (S : Set (l × k)),
        toE (A * X_S) = (subU S).starProjection (toE B) := by
    have hmem : (subU S).starProjection (toE B) ∈ subU S :=
      (subU S).starProjection_apply_mem (toE B)
    rcases (Submodule.mem_map).mp hmem with ⟨X_S, hX_S, hmul⟩
    exact ⟨X_S, hX_S, hmul⟩
  let objS (S : Finset (l × k)) : ℝ :=
    ‖toE B - (subU S).starProjection (toE B)‖ ^ 2 + lam * (S.card : ℝ)
  obtain ⟨S_opt, -, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Finset (l × k))) objS Finset.univ_nonempty
  obtain ⟨X_opt, hX_opt_mem, hX_opt_eq⟩ := hproj S_opt
  refine ⟨X_opt, fun X ↦ ?_⟩
  let S : Finset (l × k) := Finset.univ.filter fun p : l × k ↦ X p.1 p.2 ≠ 0
  have hS_set : (S : Set (l × k)) = X.sparsityPattern := by
    ext ⟨i, j⟩
    simp [S, mem_sparsityPattern_iff]
  have hX_mem : X ∈ sparsitySubmodule ℝ (S : Set (l × k)) := by
    rw [mem_sparsitySubmodule_iff_sparsityPattern_subset, hS_set]
  have hX_nnz : (S.card : ℝ) = (X.nnz : ℝ) := by
    rw [nnz_def, ← hS_set, Set.ncard_coe_finset]
  have hX_opt_nnz : X_opt.nnz ≤ S_opt.card := by
    rw [nnz_def, ← Set.ncard_coe_finset S_opt]
    exact Set.ncard_le_ncard
      ((mem_sparsitySubmodule_iff_sparsityPattern_subset).mp hX_opt_mem) (Set.toFinite _)
  have hopt_le : l0FrobeniusObjective A B lam X_opt ≤ objS S_opt := by
    rw [l0FrobeniusObjective_def, ← norm_matrixToEuclidean_sq (B - A * X_opt), map_sub]
    change ‖toE B - toE (A * X_opt)‖ ^ 2 + lam * (X_opt.nnz : ℝ) ≤ objS S_opt
    rw [hX_opt_eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX_opt_nnz) hlam)
  have hS_le : objS S ≤ l0FrobeniusObjective A B lam X := by
    rw [l0FrobeniusObjective_def, ← norm_matrixToEuclidean_sq (B - A * X), map_sub, ← hX_nnz]
    change objS S ≤ ‖toE B - toE (A * X)‖ ^ 2 + lam * (S.card : ℝ)
    exact add_le_add
      (norm_sq_sub_starProjection_le (subU S) (toE B) (toE (A * X))
        (Submodule.mem_map_of_mem hX_mem))
      le_rfl
  exact hopt_le.trans ((hmin S (Finset.mem_univ S)).trans hS_le)

/-- **Columnwise decoupling of global minimizers**: if `X_opt` globally minimizes
`l0FrobeniusObjective A B lam`, then for every column `j : k`, the single-column matrix
`X_opt.submatrix id fun _ : Fin 1 ↦ j` globally minimizes
`l0FrobeniusObjective A (B.submatrix id fun _ : Fin 1 ↦ j) lam`. -/
theorem isMin_l0FrobeniusObjective_col {A : Matrix m l ℝ} {B : Matrix m k ℝ} {lam : ℝ}
    {X_opt : Matrix l k ℝ}
    (hmin : ∀ X : Matrix l k ℝ,
      l0FrobeniusObjective A B lam X_opt ≤ l0FrobeniusObjective A B lam X)
    (j : k) (v : Matrix l (Fin 1) ℝ) :
    l0FrobeniusObjective A (B.submatrix id fun _ : Fin 1 ↦ j) lam
        (X_opt.submatrix id fun _ : Fin 1 ↦ j) ≤
      l0FrobeniusObjective A (B.submatrix id fun _ : Fin 1 ↦ j) lam v := by
  classical
  let X : Matrix l k ℝ := Matrix.of fun i j' ↦ if j' = j then v i 0 else X_opt i j'
  have hX_j : X.submatrix id (fun _ : Fin 1 ↦ j) = v := by
    ext i r
    fin_cases r
    simp [X]
  have hX_ne {j' : k} (hj' : j' ≠ j) :
      X.submatrix id (fun _ : Fin 1 ↦ j') = X_opt.submatrix id (fun _ : Fin 1 ↦ j') := by
    ext i r
    simp [X, hj']
  have hineq := hmin X
  rw [l0FrobeniusObjective_eq_sum_cols A B lam X_opt,
    l0FrobeniusObjective_eq_sum_cols A B lam X] at hineq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hX_j] at hineq
  have herase :
      (∑ j' ∈ Finset.univ.erase j,
        l0FrobeniusObjective A (B.submatrix id fun _ : Fin 1 ↦ j') lam
          (X.submatrix id fun _ : Fin 1 ↦ j')) =
      ∑ j' ∈ Finset.univ.erase j,
        l0FrobeniusObjective A (B.submatrix id fun _ : Fin 1 ↦ j') lam
          (X_opt.submatrix id fun _ : Fin 1 ↦ j') :=
    Finset.sum_congr rfl fun j' hj' ↦ by rw [hX_ne (Finset.ne_of_mem_erase hj')]
  rw [herase] at hineq
  exact le_of_add_le_add_right hineq

/-- **Support-restricted least-squares optimality**: if `0 ≤ lam` and `X_opt` globally minimizes
`l0FrobeniusObjective A B lam`, then `X_opt` minimizes the unpenalized squared Frobenius residual
`‖B - A * X‖ ^ 2` over the support subspace `sparsitySubmodule ℝ X_opt.sparsityPattern`. -/
theorem isMin_frobenius_on_sparsityPattern_of_isMin_l0FrobeniusObjective {A : Matrix m l ℝ}
    {B : Matrix m k ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {X_opt : Matrix l k ℝ}
    (hmin : ∀ X : Matrix l k ℝ,
      l0FrobeniusObjective A B lam X_opt ≤ l0FrobeniusObjective A B lam X)
    {X : Matrix l k ℝ} (hX : X ∈ sparsitySubmodule ℝ X_opt.sparsityPattern) :
    ‖B - A * X_opt‖ ^ 2 ≤ ‖B - A * X‖ ^ 2 := by
  have hsub : X.sparsityPattern ⊆ X_opt.sparsityPattern :=
    (mem_sparsitySubmodule_iff_sparsityPattern_subset).mp hX
  have hnnz_le : X.nnz ≤ X_opt.nnz := by
    rw [nnz_def, nnz_def]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hpen_le : lam * (X.nnz : ℝ) ≤ lam * (X_opt.nnz : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnnz_le) hlam
  have hobj := hmin X
  rw [l0FrobeniusObjective_def, l0FrobeniusObjective_def] at hobj
  linarith

/-- **Support-restricted normal equations**: if `0 ≤ lam` and `X_opt` globally minimizes
`l0FrobeniusObjective A B lam`, then for every active entry `(i, j)` with `X_opt i j ≠ 0`,
`(Aᵀ * (A * X_opt - B)) i j = 0`. -/
theorem isMin_l0FrobeniusObjective_normal_eq {A : Matrix m l ℝ} {B : Matrix m k ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {X_opt : Matrix l k ℝ}
    (hmin : ∀ X : Matrix l k ℝ,
      l0FrobeniusObjective A B lam X_opt ≤ l0FrobeniusObjective A B lam X)
    {i : l} {j : k} (hij : X_opt i j ≠ 0) :
    (Aᵀ * (A * X_opt - B)) i j = 0 := by
  classical
  let E : Matrix l k ℝ := single i j (1 : ℝ)
  have hX_opt_mem : X_opt ∈ sparsitySubmodule ℝ X_opt.sparsityPattern :=
    (mem_sparsitySubmodule_iff_sparsityPattern_subset).mpr subset_rfl
  have hE_mem : E ∈ sparsitySubmodule ℝ X_opt.sparsityPattern :=
    single_mem_sparsitySubmodule_of_mem ((mem_sparsityPattern_iff).mpr hij) (1 : ℝ)
  let R : Matrix m k ℝ := A * X_opt - B
  let D : Matrix m k ℝ := A * E
  have hD_apply (p : m) (q : k) : D p q = if q = j then A p i else 0 := by
    change (A * single i j (1 : ℝ)) p q = _
    rw [Matrix.mul_apply]
    by_cases hq : q = j
    · subst hq
      simp [single]
    · simp [single, hq, Ne.symm hq]
  have hcross : (∑ p : m, ∑ q : k, R p q * D p q) = (Aᵀ * R) i j := by
    have hinner (p : m) : (∑ q : k, R p q * D p q) = Aᵀ i p * R p j := by
      simp [hD_apply, mul_comm]
    simp_rw [hinner]
    rw [Matrix.mul_apply]
  have hquad (t : ℝ) : 0 ≤ 2 * t * (Aᵀ * R) i j + t ^ 2 * ‖D‖ ^ 2 := by
    have hmem : X_opt + t • E ∈ sparsitySubmodule ℝ X_opt.sparsityPattern :=
      Submodule.add_mem _ hX_opt_mem (Submodule.smul_mem _ t hE_mem)
    have hle := isMin_frobenius_on_sparsityPattern_of_isMin_l0FrobeniusObjective hlam hmin hmem
    have hnegR : ‖B - A * X_opt‖ ^ 2 = ‖R‖ ^ 2 := by
      rw [show B - A * X_opt = -R by simp [R], norm_neg]
    have hnegRt : ‖B - A * (X_opt + t • E)‖ ^ 2 = ‖R + t • D‖ ^ 2 := by
      have heq : B - A * (X_opt + t • E) = -(R + t • D) := by
        simp [R, D, Matrix.mul_add, Matrix.mul_smul, sub_eq_add_neg, add_assoc]
        abel
      rw [heq, norm_neg]
    rw [hnegR, hnegRt] at hle
    have hexp : ‖R + t • D‖ ^ 2 =
        ‖R‖ ^ 2 + 2 * t * (∑ p : m, ∑ q : k, R p q * D p q) + t ^ 2 * ‖D‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
        frobenius_norm_sq_eq_sum_sq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hterm (p : m) (q : k) :
          (R p q + t * D p q) ^ 2 =
            R p q ^ 2 + 2 * t * (R p q * D p q) + t ^ 2 * D p q ^ 2 := by
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, hcross] at hle
    linarith
  set c : ℝ := (Aᵀ * R) i j
  set d : ℝ := ‖D‖ ^ 2
  have hd_nn : 0 ≤ d := sq_nonneg _
  have hden_pos : 0 < d + 1 := by linarith
  have ht := hquad (-c / (d + 1))
  have hmul : 0 ≤ (d + 1) ^ 2 * (2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d) :=
    mul_nonneg (sq_nonneg _) ht
  have hsimp :
      (d + 1) ^ 2 * (2 * (-c / (d + 1)) * c + (-c / (d + 1)) ^ 2 * d) = -(c ^ 2 * (d + 2)) := by
    field_simp [hden_pos.ne']
    ring
  rw [hsimp] at hmul
  have hc2 : c ^ 2 = 0 := by nlinarith
  exact sq_eq_zero_iff.mp hc2

end GeneralL0

/-- **Sharpness of `0 ≤ lam`**: for every `lam < 0`, the $1 \times 1$ problem with `A = 1` and
`B = 0` has no global minimizer for `Matrix.l0FrobeniusObjective`. -/
theorem not_exists_isMin_l0FrobeniusObjective_of_neg {lam : ℝ} (hlam : lam < 0) :
    ¬ ∃ X_opt : Matrix (Fin 1) (Fin 1) ℝ, ∀ X : Matrix (Fin 1) (Fin 1) ℝ,
      l0FrobeniusObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 lam X_opt ≤
        l0FrobeniusObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 lam X := by
  classical
  have heval (X : Matrix (Fin 1) (Fin 1) ℝ) :
      l0FrobeniusObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 lam X =
        (X 0 0) ^ 2 + lam * (if X 0 0 ≠ 0 then 1 else 0) := by
    rw [l0FrobeniusObjective_def, Matrix.one_mul, zero_sub, norm_neg,
      frobenius_norm_sq_eq_sum_sq, nnz_eq_sum_ite]
    simp
  rintro ⟨X_opt, hmin⟩
  by_cases hx0 : X_opt 0 0 = 0
  · let ε : ℝ := Real.sqrt (-lam / 2)
    have hε_sq : ε ^ 2 = -lam / 2 := Real.sq_sqrt (by linarith)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by linarith)
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ε
    have hle := hmin X
    rw [heval X_opt, heval X, hx0] at hle
    have hX0 : X 0 0 = ε := rfl
    rw [hX0] at hle
    split_ifs at hle with h1 h2 h2
    · exact absurd rfl h1
    · exact absurd rfl h1
    · linarith
    · exact absurd hε_pos.ne' h2
  · let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ X_opt 0 0 / 2
    have hX0 : X 0 0 = X_opt 0 0 / 2 := rfl
    have hX_ne : X_opt 0 0 / 2 ≠ 0 := div_ne_zero hx0 two_ne_zero
    have hle := hmin X
    rw [heval X_opt, heval X, hX0, ite_eq_left_iff.mpr fun h ↦ absurd hx0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hX_ne h] at hle
    have hsq_pos : 0 < (X_opt 0 0) ^ 2 := sq_pos_of_ne_zero hx0
    linarith

end L0FrobeniusLeastSquares

end Matrix
