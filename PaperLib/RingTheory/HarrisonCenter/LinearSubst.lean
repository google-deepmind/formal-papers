module

public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.LocalRing.Hessian
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Linear Changes of Variables, Hessian Congruence, and Nondegenerate Forms

This module develops the coordinate-transformation, Hessian congruence, and variable-removal
nondegeneracy foundations for homogeneous multivariate polynomials used in Harrison's theory of
higher-degree forms (`MvPolynomial σ R`):

1. **Characteristic and factorial invertibility bridge**: over a field `k`, `(d! : k)` is a unit
   iff `ringChar k = 0 ∨ d < ringChar k` (`HarrisonCenter.isUnit_factorial_iff_ringChar`),
   and preservation of `ringChar` under `MvPolynomial` and `FractionRing`
   (`MvPolynomial.ringChar_mvPolynomial`, `MvPolynomial.ringChar_fractionRing`).
2. **Linear substitutions and `GL(σ, R)` algebra automorphisms**: building on
   `MvPolynomial.linearSubst` (`TauCeti.RingTheory.MvPolynomial.LinearSubst`), action on constants
   and linear forms (`MvPolynomial.linearSubst_C`, `MvPolynomial.linearSubst_apply_linearForm`),
   equivariance under variable equivalences (`MvPolynomial.linearSubst_rename_equiv`), and the
   bundled `R`-algebra automorphism `MvPolynomial.linearSubstGLEquiv` for
   `P : Matrix.GeneralLinearGroup σ R` together with homogeneity and total-degree invariance.
3. **Hessian chain rule and determinant transformation**: the matrix congruence formula
   `TauCeti.hessian pderiv (linearSubst A f) = Aᵀ.map C * (hessian pderiv f).map (linearSubst A) *
   A.map C` (`MvPolynomial.hessian_pderiv_linearSubst`), its determinant corollary
   (`MvPolynomial.det_hessian_pderiv_linearSubst`,
   `MvPolynomial.det_hessian_pderiv_linearSubstGLEquiv_ne_zero_iff`), symmetry of `hessian pderiv`
   (`MvPolynomial.transpose_hessian_pderiv`), and renaming compatibility
   (`MvPolynomial.hessian_pderiv_rename`, `MvPolynomial.hessian_pderiv_rename_equiv`).
4. **Variable-removal nondegeneracy and first-order differential criterion**:
   `MvPolynomial.IsNondegenerateForm` (requiring every coordinate `i : σ` to appear in
   `linearSubst P.1 f` for all `P ∈ GL(σ, R)`), invariance under `GL(σ, R)`, variable equivalences,
   and nonzero scalar multiples, sufficiency of a nonzero Hessian determinant
   (`MvPolynomial.isNondegenerateForm_of_det_hessian_pderiv_ne_zero`), the homogeneous
   variable-support characterization `MvPolynomial.mem_vars_iff_pderiv_ne_zero_of_isHomogeneous`,
   and the `k`-linear independence criterion
   `MvPolynomial.isNondegenerateForm_iff_linearIndependent_pderiv`.
5. **Concrete benchmarks and sharpness**: nondegeneracy of diagonal degree-`d` forms
   `∑ i, C (c i) * X i ^ d` for `2 ≤ d` (`MvPolynomial.isNondegenerateForm_sum_C_mul_X_pow`),
   together with concrete degeneracy witnesses `(X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ 3`
   (`MvPolynomial.not_isNondegenerateForm_add_X_pow_fin_two`) and `X 0 + X 1` in degree `1`
   (`MvPolynomial.not_isNondegenerateForm_add_X_fin_two`).

## Main declarations

- `HarrisonCenter.isUnit_factorial_iff_ringChar`,
  `MvPolynomial.ringChar_mvPolynomial`, `MvPolynomial.ringChar_fractionRing`
- `MvPolynomial.linearSubst_C`, `MvPolynomial.linearSubst_apply_linearForm`,
  `MvPolynomial.linearSubst_rename_equiv`,
  `MvPolynomial.linearSubstGLEquiv`, `MvPolynomial.linearSubstGLEquiv_def`,
  `MvPolynomial.linearSubstGLEquiv_apply`, `MvPolynomial.linearSubstGLEquiv_symm_apply`,
  `MvPolynomial.linearSubstGLEquiv_one`, `MvPolynomial.linearSubstGLEquiv_mul`,
  `MvPolynomial.linearSubstGLEquiv_inv`, `MvPolynomial.isHomogeneous_linearSubstGLEquiv_iff`,
  `MvPolynomial.totalDegree_linearSubstGLEquiv`
- `MvPolynomial.transpose_hessian_pderiv`, `MvPolynomial.hessian_pderiv_linearSubst`,
  `MvPolynomial.det_hessian_pderiv_linearSubst`,
  `MvPolynomial.det_hessian_pderiv_linearSubstGLEquiv_ne_zero_iff`,
  `MvPolynomial.hessian_pderiv_rename`, `MvPolynomial.hessian_pderiv_rename_equiv`
- `MvPolynomial.IsNondegenerateForm`, `MvPolynomial.isNondegenerateForm_def`,
  `MvPolynomial.isNondegenerateForm_iff`, `MvPolynomial.IsNondegenerateForm.mem_vars`,
  `MvPolynomial.not_isNondegenerateForm_zero`, `MvPolynomial.not_isNondegenerateForm_C`,
  `MvPolynomial.isNondegenerateForm_linearSubstGLEquiv_iff`,
  `MvPolynomial.isNondegenerateForm_smul_iff`, `MvPolynomial.isNondegenerateForm_rename_equiv`,
  `MvPolynomial.isNondegenerateForm_of_det_hessian_pderiv_ne_zero`,
  `MvPolynomial.mem_vars_iff_pderiv_ne_zero_of_isHomogeneous`,
  `MvPolynomial.isNondegenerateForm_iff_linearIndependent_pderiv`
- `MvPolynomial.isNondegenerateForm_sum_C_mul_X_pow`,
  `MvPolynomial.not_isNondegenerateForm_add_X_pow_fin_two`,
  `MvPolynomial.not_isNondegenerateForm_add_X_fin_two`

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace HarrisonCenter

/-! ### 1. Characteristic and Factorial Invertibility Bridge -/

/-- Over a field `k`, `(d! : k)` is a unit if and only if `ringChar k = 0` or `d < ringChar k`. -/
theorem isUnit_factorial_iff_ringChar {k : Type*} [Field k] {d : ℕ} :
    IsUnit (d.factorial : k) ↔ ringChar k = 0 ∨ d < ringChar k := by
  rw [isUnit_iff_ne_zero, ne_eq, CharP.cast_eq_zero_iff k (ringChar k)]
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
  · rw [hp.dvd_factorial, not_le]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hp.ne_zero⟩
  · simp [h0, Nat.factorial_ne_zero]

end HarrisonCenter

namespace MvPolynomial

private lemma natCast_ne_zero_of_ringChar {k : Type*} [Field k] {d m : ℕ}
    (hchar : ringChar k = 0 ∨ d < ringChar k) (hm₁ : 1 ≤ m) (hmd : m ≤ d) : (m : k) ≠ 0 := by
  intro hm0
  have hdvd : ringChar k ∣ m := (CharP.cast_eq_zero_iff k (ringChar k) m).mp hm0
  rcases hchar with h0 | hlt
  · rw [h0, zero_dvd_iff] at hdvd
    omega
  · have hle : ringChar k ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega

/-- A multivariate polynomial ring over a field `k` has the same `ringChar` as `k`. -/
theorem ringChar_mvPolynomial (σ k : Type*) [Field k] :
    ringChar (MvPolynomial σ k) = ringChar k :=
  (Algebra.ringChar_eq k (MvPolynomial σ k)).symm

/-- The fraction field `FractionRing (MvPolynomial σ k)` over a field `k` has the same `ringChar`
as `k`. -/
theorem ringChar_fractionRing (σ k : Type*) [Field k] :
    ringChar (FractionRing (MvPolynomial σ k)) = ringChar k := by
  rw [ringChar.eq_iff, ← ((algebraMap (MvPolynomial σ k)
    (FractionRing (MvPolynomial σ k))).comp C).charP_iff_charP]
  exact ringChar.charP k

/-! ### 2. Linear Changes of Variables and `GL(σ, R)` Algebra Automorphisms -/

section LinearSubstSemiring

variable {σ τ R : Type*} [CommSemiring R]

/-- `MvPolynomial.linearSubst A` fixes constant polynomials `C r`. -/
theorem linearSubst_C [Fintype σ] (A : Matrix σ σ R) (r : R) :
    linearSubst A (C r) = C r :=
  algHom_C (linearSubst A) r

/-- `MvPolynomial.linearSubst A` acts on `linearForm v` by vector-matrix multiplication:
`linearSubst A (linearForm v) = linearForm (v ᵥ* A)`. -/
@[simp, grind =]
theorem linearSubst_apply_linearForm [Fintype σ] (A : Matrix σ σ R) (v : σ → R) :
    linearSubst A (linearForm v) = linearForm (v ᵥ* A) := by
  rw [linearForm_def, linearForm_def, map_sum]
  simp only [map_mul, algHom_C, algebraMap_eq, linearSubst_X, Finset.mul_sum, Matrix.vecMul,
    dotProduct, map_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Intertwining of `linearSubst` with variable renaming along an equivalence `e : σ ≃ τ`:
`linearSubst B (rename e f) = rename e (linearSubst (B.submatrix e e) f)`. -/
theorem linearSubst_rename_equiv [Fintype σ] [Fintype τ] (e : σ ≃ τ) (B : Matrix τ τ R)
    (f : MvPolynomial σ R) :
    linearSubst B (rename e f) = rename e (linearSubst (B.submatrix e e) f) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun i ↦ ?_) f
  simp only [AlgHom.comp_apply, rename_X, linearSubst_X, map_sum, map_mul, rename_C,
    Matrix.submatrix_apply]
  exact (Equiv.sum_comp e fun k ↦ C (B (e i) k) * X k).symm

end LinearSubstSemiring

section LinearSubstGLEquiv

variable {σ R : Type*} [CommSemiring R] [Fintype σ] [DecidableEq σ]

/-- Bundled `R`-algebra automorphism of `MvPolynomial σ R` induced by an invertible matrix
`P : Matrix.GeneralLinearGroup σ R`, sending `f` to `linearSubst P.1 f` with inverse
`linearSubst (P⁻¹).1`. -/
noncomputable def linearSubstGLEquiv (P : Matrix.GeneralLinearGroup σ R) :
    MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (linearSubst P.val) (linearSubst (P⁻¹).val)
    (by rw [← linearSubst_mul, Units.inv_mul, linearSubst_one])
    (by rw [← linearSubst_mul, Units.mul_inv, linearSubst_one])

/-- Definitional expansion of `MvPolynomial.linearSubstGLEquiv`. -/
theorem linearSubstGLEquiv_def (P : Matrix.GeneralLinearGroup σ R) :
    linearSubstGLEquiv P =
      AlgEquiv.ofAlgHom (linearSubst P.val) (linearSubst (P⁻¹).val)
        (by rw [← linearSubst_mul, Units.inv_mul, linearSubst_one])
        (by rw [← linearSubst_mul, Units.mul_inv, linearSubst_one]) := rfl

@[simp, grind =]
theorem linearSubstGLEquiv_apply (P : Matrix.GeneralLinearGroup σ R) (f : MvPolynomial σ R) :
    linearSubstGLEquiv P f = linearSubst P.val f := rfl

@[simp, grind =]
theorem linearSubstGLEquiv_symm_apply (P : Matrix.GeneralLinearGroup σ R) (f : MvPolynomial σ R) :
    (linearSubstGLEquiv P).symm f = linearSubst (P⁻¹).val f := rfl

@[simp, grind =]
theorem linearSubstGLEquiv_one :
    linearSubstGLEquiv (1 : Matrix.GeneralLinearGroup σ R) = AlgEquiv.refl := by
  ext f
  simp

/-- Contravariant composition law for `linearSubstGLEquiv`:
`linearSubstGLEquiv (P * Q) = (linearSubstGLEquiv P).trans (linearSubstGLEquiv Q)`. -/
theorem linearSubstGLEquiv_mul (P Q : Matrix.GeneralLinearGroup σ R) :
    linearSubstGLEquiv (P * Q) = (linearSubstGLEquiv P).trans (linearSubstGLEquiv Q) := by
  ext f
  simp [Units.val_mul, linearSubst_mul_apply]

/-- Inversion law for `linearSubstGLEquiv`:
`linearSubstGLEquiv P⁻¹ = (linearSubstGLEquiv P).symm`. -/
theorem linearSubstGLEquiv_inv (P : Matrix.GeneralLinearGroup σ R) :
    linearSubstGLEquiv P⁻¹ = (linearSubstGLEquiv P).symm := rfl

/-- An invertible linear change of variables preserves and reflects homogeneity of degree `d`. -/
@[grind =]
theorem isHomogeneous_linearSubstGLEquiv_iff (P : Matrix.GeneralLinearGroup σ R)
    {f : MvPolynomial σ R} {d : ℕ} :
    (linearSubstGLEquiv P f).IsHomogeneous d ↔ f.IsHomogeneous d := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.linearSubst P.val⟩
  have hback := h.linearSubst (P⁻¹).val
  rwa [← linearSubstGLEquiv_symm_apply, AlgEquiv.symm_apply_apply] at hback

/-- An invertible linear change of variables preserves `totalDegree`. -/
@[grind =]
theorem totalDegree_linearSubstGLEquiv (P : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) :
    (linearSubstGLEquiv P f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_linearSubst_le P.val f) ?_
  have hback := totalDegree_linearSubst_le (P⁻¹).val (linearSubstGLEquiv P f)
  rwa [← linearSubstGLEquiv_symm_apply, AlgEquiv.symm_apply_apply] at hback

end LinearSubstGLEquiv

/-! ### 3. Hessian Chain Rule and Variable-Renaming Congruence -/

section HessianChainRule

variable {σ τ R : Type*} [CommRing R]

/-- Symmetry of the multivariate polynomial Hessian `(TauCeti.hessian pderiv f)ᵀ =
TauCeti.hessian pderiv f`, expressing commutativity of formal partial derivatives. -/
theorem transpose_hessian_pderiv (f : MvPolynomial σ R) :
    (TauCeti.hessian pderiv f)ᵀ = TauCeti.hessian pderiv f := by
  ext i j
  simp [TauCeti.hessian_apply, pderiv_comm]

/-- **Hessian congruence formula under a linear change of variables**:
`TauCeti.hessian pderiv (linearSubst A f) =
Aᵀ.map C * (TauCeti.hessian pderiv f).map (linearSubst A) * A.map C`. -/
theorem hessian_pderiv_linearSubst [Fintype σ] (A : Matrix σ σ R) (f : MvPolynomial σ R) :
    TauCeti.hessian pderiv (linearSubst A f) =
      A.transpose.map C * (TauCeti.hessian pderiv f).map (linearSubst A) * A.map C := by
  refine Matrix.ext fun i j ↦ ?_
  rw [TauCeti.hessian_apply, pderiv_linearSubst, map_sum]
  simp_rw [pderiv_C_mul, pderiv_linearSubst, Finset.mul_sum]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, TauCeti.hessian_apply,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- **Determinant transformation of the Hessian under a linear change of variables**:
`det H(linearSubst A f) = C (det A ^ 2) * linearSubst A (det H(f))`. -/
theorem det_hessian_pderiv_linearSubst [Fintype σ] [DecidableEq σ] (A : Matrix σ σ R)
    (f : MvPolynomial σ R) :
    (TauCeti.hessian pderiv (linearSubst A f)).det =
      C (A.det ^ 2) * linearSubst A (TauCeti.hessian pderiv f).det := by
  rw [hessian_pderiv_linearSubst, Matrix.det_mul, Matrix.det_mul]
  have hmapC : (A.map (C : R →+* MvPolynomial σ R)).det = C A.det :=
    (RingHom.map_det C A).symm
  have hmapC_tr : (A.transpose.map (C : R →+* MvPolynomial σ R)).det = C A.det := by
    rw [show A.transpose.map (C : R →+* MvPolynomial σ R) = (A.map C).transpose from rfl,
      Matrix.det_transpose, hmapC]
  have hmapSub : ((TauCeti.hessian pderiv f).map (linearSubst A)).det =
      linearSubst A (TauCeti.hessian pderiv f).det :=
    (RingHom.map_det (linearSubst A).toRingHom (TauCeti.hessian pderiv f)).symm
  rw [hmapC_tr, hmapSub, hmapC, pow_two, map_mul]
  ring

/-- Under `P : Matrix.GeneralLinearGroup σ R`, nonvanishing of the Hessian determinant is
invariant. -/
@[grind =]
theorem det_hessian_pderiv_linearSubstGLEquiv_ne_zero_iff [Fintype σ] [DecidableEq σ]
    (P : Matrix.GeneralLinearGroup σ R) (f : MvPolynomial σ R) :
    (TauCeti.hessian pderiv (linearSubstGLEquiv P f)).det ≠ 0 ↔
      (TauCeti.hessian pderiv f).det ≠ 0 := by
  rw [linearSubstGLEquiv_apply, det_hessian_pderiv_linearSubst]
  have hu : IsUnit (C (P.val.det ^ 2) : MvPolynomial σ R) :=
    (P.det.isUnit.pow 2).map C
  rw [ne_eq, hu.mul_right_eq_zero, ← linearSubstGLEquiv_apply,
    map_eq_zero_iff _ (linearSubstGLEquiv P).injective]

/-- Compatibility of `TauCeti.hessian pderiv` with an injective variable map `e : σ → τ`. -/
theorem hessian_pderiv_rename {e : σ → τ} (he : Function.Injective e) (f : MvPolynomial σ R) :
    (TauCeti.hessian pderiv (rename e f)).submatrix e e =
      (TauCeti.hessian pderiv f).map (rename e) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [TauCeti.hessian_apply, pderiv_rename he]

/-- Compatibility of `TauCeti.hessian pderiv` with a variable equivalence `e : σ ≃ τ`. -/
theorem hessian_pderiv_rename_equiv (e : σ ≃ τ) (f : MvPolynomial σ R) :
    TauCeti.hessian pderiv (rename e f) =
      ((TauCeti.hessian pderiv f).map (rename e)).submatrix e.symm e.symm := by
  refine Matrix.ext fun i j ↦ ?_
  simpa [TauCeti.hessian_apply] using
    congrArg (fun M ↦ M (e.symm i) (e.symm j)) (hessian_pderiv_rename e.injective f)

end HessianChainRule

/-! ### 4. Variable-Removal Nondegeneracy and First-Order Differential Criterion -/

section NondegenerateFormRing

variable {σ τ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- A multivariate polynomial `f ∈ R[X_σ]` is **nondegenerate** (cannot have a variable removed by
an invertible linear change of coordinates) if every coordinate `i : σ` belongs to
`(linearSubst P.1 f).vars` for every `P : Matrix.GeneralLinearGroup σ R`. -/
def IsNondegenerateForm (f : MvPolynomial σ R) : Prop :=
  ∀ (P : Matrix.GeneralLinearGroup σ R) (i : σ), i ∈ (linearSubst P.val f).vars

/-- Definitional expansion of `MvPolynomial.IsNondegenerateForm`. -/
theorem isNondegenerateForm_def (f : MvPolynomial σ R) :
    f.IsNondegenerateForm =
      ∀ (P : Matrix.GeneralLinearGroup σ R) (i : σ), i ∈ (linearSubst P.val f).vars := rfl

@[simp, grind =]
theorem isNondegenerateForm_iff {f : MvPolynomial σ R} :
    f.IsNondegenerateForm ↔
      ∀ (P : Matrix.GeneralLinearGroup σ R) (i : σ), i ∈ (linearSubst P.val f).vars := Iff.rfl

/-- Every coordinate `i : σ` appears in `f.vars` whenever `f` is nondegenerate. -/
theorem IsNondegenerateForm.mem_vars {f : MvPolynomial σ R} (hf : f.IsNondegenerateForm)
    (i : σ) : i ∈ f.vars := by
  simpa using hf 1 i

/-- Over a nonempty variable set, the zero polynomial is never nondegenerate. -/
theorem not_isNondegenerateForm_zero [Nonempty σ] :
    ¬ (0 : MvPolynomial σ R).IsNondegenerateForm := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  intro h
  simpa using h.mem_vars i

/-- Over a nonempty variable set, a constant polynomial `C r` is never nondegenerate. -/
theorem not_isNondegenerateForm_C [Nonempty σ] (r : R) :
    ¬ (C r : MvPolynomial σ R).IsNondegenerateForm := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  intro h
  simpa using h.mem_vars i

/-- `IsNondegenerateForm` is invariant under `GL(σ, R)` coordinate transformations. -/
theorem isNondegenerateForm_linearSubstGLEquiv_iff (P : Matrix.GeneralLinearGroup σ R)
    {f : MvPolynomial σ R} :
    (linearSubstGLEquiv P f).IsNondegenerateForm ↔ f.IsNondegenerateForm := by
  rw [isNondegenerateForm_iff, isNondegenerateForm_iff]
  refine ⟨fun h Q i ↦ ?_, fun hf Q i ↦ ?_⟩
  · have hPQ := h (P⁻¹ * Q) i
    rwa [linearSubstGLEquiv_apply, ← linearSubst_mul_apply, ← Units.val_mul,
      mul_inv_cancel_left] at hPQ
  · rw [linearSubstGLEquiv_apply, ← linearSubst_mul_apply, ← Units.val_mul]
    exact hf (P * Q) i

private lemma isNondegenerateForm_rename_of_equiv [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    {f : MvPolynomial σ R} (hf : f.IsNondegenerateForm) :
    (rename e f).IsNondegenerateForm := by
  intro Q j
  let P : Matrix.GeneralLinearGroup σ R :=
    { val := Q.val.submatrix e e
      inv := (Q⁻¹).val.submatrix e e
      val_inv := by
        refine Matrix.ext fun r s ↦ ?_
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        rw [Equiv.sum_comp e fun t ↦ Q.val (e r) t * (Q⁻¹).val t (e s),
          ← Matrix.mul_apply, Units.mul_inv]
        simp [Matrix.one_apply, e.injective.eq_iff]
      inv_val := by
        refine Matrix.ext fun r s ↦ ?_
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        rw [Equiv.sum_comp e fun t ↦ (Q⁻¹).val (e r) t * Q.val t (e s),
          ← Matrix.mul_apply, Units.inv_mul]
        simp [Matrix.one_apply, e.injective.eq_iff] }
  rw [linearSubst_rename_equiv e Q.val f]
  have hi : e.symm j ∈ (linearSubst P.val f).vars := hf P (e.symm j)
  have hback : e.symm j ∈ (rename e.symm (rename e (linearSubst P.val f))).vars := by
    rwa [rename_rename, e.symm_comp_self, rename_id, AlgHom.id_apply]
  obtain ⟨j', hj', heq⟩ := mem_vars_rename e.symm (rename e (linearSubst P.val f)) hback
  have hj_eq : j' = j := by
    simpa using congrArg e heq
  exact hj_eq ▸ hj'

/-- `IsNondegenerateForm` is invariant under renaming variables along a bijection `e : σ ≃ τ`. -/
theorem isNondegenerateForm_rename_equiv [Fintype τ] [DecidableEq τ] (e : σ ≃ τ)
    {f : MvPolynomial σ R} :
    (rename e f).IsNondegenerateForm ↔ f.IsNondegenerateForm := by
  refine ⟨fun h ↦ ?_, isNondegenerateForm_rename_of_equiv e⟩
  have hback := isNondegenerateForm_rename_of_equiv e.symm h
  rwa [rename_rename, e.symm_comp_self, rename_id, AlgHom.id_apply] at hback

/-- **Hessian determinant criterion for nondegeneracy**: if `det (TauCeti.hessian pderiv f) ≠ 0`,
then `f` is nondegenerate (`f.IsNondegenerateForm`). -/
theorem isNondegenerateForm_of_det_hessian_pderiv_ne_zero {f : MvPolynomial σ R}
    (hdet : (TauCeti.hessian pderiv f).det ≠ 0) : f.IsNondegenerateForm := by
  intro P i
  by_contra hi
  have hp0 : pderiv i (linearSubst P.val f) = 0 := pderiv_eq_zero_of_notMem_vars hi
  have hcol : ∀ r : σ, TauCeti.hessian pderiv (linearSubst P.val f) r i = 0 := fun r ↦ by
    rw [TauCeti.hessian_apply, hp0, map_zero]
  have hdetP : (TauCeti.hessian pderiv (linearSubstGLEquiv P f)).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero i hcol
  exact (det_hessian_pderiv_linearSubstGLEquiv_ne_zero_iff P f).mpr hdet hdetP

end NondegenerateFormRing

section NondegenerateFormField

variable {σ k : Type*} [Field k]

/-- Scaling by a nonzero field element preserves and reflects `IsNondegenerateForm`. -/
theorem isNondegenerateForm_smul_iff [Fintype σ] [DecidableEq σ] {c : k} (hc : c ≠ 0)
    {f : MvPolynomial σ k} :
    (c • f).IsNondegenerateForm ↔ f.IsNondegenerateForm := by
  simp only [isNondegenerateForm_iff]
  refine forall_congr' fun P ↦ forall_congr' fun i ↦ ?_
  rw [AlgHom.map_smul_of_tower, smul_eq_C_mul, vars_C_mul c hc]

/-- For a degree-`d` homogeneous polynomial `f` over a field `k` with
`ringChar k = 0 ∨ d < ringChar k`, a variable `i` appears in `f.vars` if and only if
`pderiv i f ≠ 0`. -/
theorem mem_vars_iff_pderiv_ne_zero_of_isHomogeneous {d : ℕ}
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (i : σ) : i ∈ f.vars ↔ pderiv i f ≠ 0 := by
  refine ⟨fun hi hp0 ↦ ?_, fun h ↦ by_contra fun hi ↦ h (pderiv_eq_zero_of_notMem_vars hi)⟩
  classical
  obtain ⟨α, hα_supp, hi_supp⟩ := (mem_vars_iff_mem_support i).mp hi
  have hcoeff : f.coeff α ≠ 0 := mem_support_iff.mp hα_supp
  have hαi_ne : α i ≠ 0 := Finsupp.mem_support_iff.mp hi_supp
  have hα_deg : ∑ j ∈ α.support, α j = d := (hf.degree_eq_sum_deg_support hα_supp).symm
  have hαi_le : α i ≤ d := hα_deg ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_supp
  let β : σ →₀ ℕ := α - Finsupp.single i 1
  have hβα : β + Finsupp.single i 1 = α := Finsupp.sub_add_single_one_cancel hαi_ne
  have hβi : β i + 1 = α i := by
    have h1 := DFunLike.congr_fun hβα i
    simpa using h1
  have hcast_ne : ((α i : ℕ) : k) ≠ 0 :=
    natCast_ne_zero_of_ringChar hchar (Nat.one_le_iff_ne_zero.mpr hαi_ne) hαi_le
  have hpd_coeff : (pderiv i f).coeff β ≠ 0 := by
    rw [coeff_pderiv, hβα, ← Nat.cast_add_one, hβi]
    exact mul_ne_zero hcoeff hcast_ne
  rw [hp0, AddMonoidAlgebra.coeff_zero, zero_apply] at hpd_coeff
  exact hpd_coeff rfl

/-- Construct an invertible matrix in `GL(σ, k)` whose `j₀`-th column equals a given vector
`c : σ → k` satisfying `c j₀ ≠ 0`, and whose other columns are standard basis vectors. -/
private noncomputable def colPivotGL [Fintype σ] [DecidableEq σ] (c : σ → k) (j₀ : σ)
    (hc : c j₀ ≠ 0) : Matrix.GeneralLinearGroup σ k where
  val := Matrix.of fun i j ↦ if j = j₀ then c i else if i = j then 1 else 0
  inv := Matrix.of fun i j ↦
    if j = j₀ then (if i = j₀ then (c j₀)⁻¹ else -c i * (c j₀)⁻¹)
    else if i = j then 1 else 0
  val_inv := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hs : s = j₀
    · rw [hs]
      by_cases hr : r = j₀
      · rw [hr, Finset.sum_eq_single j₀]
        · simp [mul_inv_cancel₀ hc]
        · intro t _ htj
          simp [htj, Ne.symm htj]
        · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
      · have hsub : ({j₀, r} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (Ne.symm hr)]
          simp [hr]
        · intro t _ hnot
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [hnot.1, Ne.symm hnot.2]
    · rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro t _ hts
        simp [hs, hts]
      · exact fun h ↦ False.elim (h (Finset.mem_univ s))
  inv_val := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hs : s = j₀
    · rw [hs]
      by_cases hr : r = j₀
      · rw [hr, Finset.sum_eq_single j₀]
        · simp [inv_mul_cancel₀ hc]
        · intro t _ htj
          simp [htj, Ne.symm htj]
        · exact fun h ↦ False.elim (h (Finset.mem_univ j₀))
      · have hsub : ({j₀, r} : Finset σ) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (Ne.symm hr)]
          simp only [↓reduceIte, hr, mul_assoc, inv_mul_cancel₀ hc, mul_one, one_mul,
            neg_add_cancel]
        · intro t _ hnot
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [hnot.1, Ne.symm hnot.2]
    · rw [Finset.sum_eq_single s]
      · simp [hs]
      · intro t _ hts
        simp [hs, hts]
      · exact fun h ↦ False.elim (h (Finset.mem_univ s))

/-- **First-order differential nondegeneracy criterion**: for a degree-`d` homogeneous polynomial
`f ∈ k[X_σ]` over a field `k` with `ringChar k = 0 ∨ d < ringChar k`, `f` is nondegenerate if and
only if its formal partial derivatives `(pderiv i f)_{i : σ}` are `k`-linearly independent. -/
theorem isNondegenerateForm_iff_linearIndependent_pderiv [Fintype σ] [DecidableEq σ] {d : ℕ}
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    f.IsNondegenerateForm ↔ LinearIndependent k (fun i : σ ↦ pderiv i f) := by
  have hchain (P : Matrix.GeneralLinearGroup σ k) (j : σ) :
      j ∈ (linearSubst P.val f).vars ↔ ∑ i : σ, P.val i j • pderiv i f ≠ 0 := by
    rw [mem_vars_iff_pderiv_ne_zero_of_isHomogeneous hchar (hf.linearSubst P.val) j,
      pderiv_linearSubst]
    have hsum : ∑ i : σ, C (P.val i j) * linearSubst P.val (pderiv i f) =
        linearSubstGLEquiv P (∑ i : σ, P.val i j • pderiv i f) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_C_mul, linearSubstGLEquiv_apply]
    rw [hsum, ne_eq, map_eq_zero_iff _ (linearSubstGLEquiv P).injective]
  simp only [isNondegenerateForm_iff, hchain, Fintype.linearIndependent_iff]
  refine ⟨fun h c hc j₀ ↦ ?_, fun hli P j hsum ↦ ?_⟩
  · by_contra hcj₀
    let P := colPivotGL c j₀ hcj₀
    have hPcol : ∀ i : σ, P.val i j₀ = c i := fun i ↦ by simp [P, colPivotGL]
    exact h P j₀ (by simpa only [hPcol] using hc)
  · have hcol : ∀ i : σ, P.val i j = 0 := hli (fun i ↦ P.val i j) hsum
    have hmul := congrArg (fun M : Matrix σ σ k ↦ M j j) (Units.inv_mul P)
    simp only [Matrix.mul_apply, hcol, mul_zero, Finset.sum_const_zero, Matrix.one_apply_eq] at hmul
    exact zero_ne_one hmul

end NondegenerateFormField

/-! ### 5. Concrete Benchmarks and Degree Sharpness -/

section Benchmarks

/-- **Nondegeneracy of diagonal forms**: over a field `k` with `2 ≤ d` and
`ringChar k = 0 ∨ d < ringChar k`, every diagonal form `∑ i : σ, C (c i) * X i ^ d` with
`∀ i, c i ≠ 0` is nondegenerate (`IsNondegenerateForm`). -/
theorem isNondegenerateForm_sum_C_mul_X_pow {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    {d : ℕ} (hd : 2 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {c : σ → k}
    (hc : ∀ i, c i ≠ 0) :
    (∑ i : σ, C (c i) * X i ^ d).IsNondegenerateForm := by
  have hf : (∑ i : σ, C (c i) * X i ^ d).IsHomogeneous d := by
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    simpa only [zero_add, one_mul] using (isHomogeneous_C σ (c i)).mul ((isHomogeneous_X k i).pow d)
  rw [isNondegenerateForm_iff_linearIndependent_pderiv hchar hf, Fintype.linearIndependent_iff]
  have hpd (j : σ) : pderiv j (∑ i : σ, C (c i) * X i ^ d) =
      monomial (Finsupp.single j (d - 1)) (c j * (d : k)) := by
    rw [map_sum, Finset.sum_eq_single j]
    · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, X_pow_eq_monomial,
        ← C_eq_natCast, C_mul_monomial, C_mul_monomial, mul_one]
    · intro i _ hij
      rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hij, mul_zero, mul_zero]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  have hd_ne : (d : k) ≠ 0 := natCast_ne_zero_of_ringChar hchar (by omega) le_rfl
  intro a ha j
  simp_rw [hpd, smul_monomial, smul_eq_mul] at ha
  have hcoeff := congrArg (fun p : MvPolynomial σ k ↦ p.coeff (Finsupp.single j (d - 1))) ha
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, zero_apply, Finset.sum_eq_single j] at hcoeff
  · rw [coeff_monomial, ite_eq_left rfl] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_right (mul_ne_zero (hc j) hd_ne)
  · intro i _ hij
    have hne : Finsupp.single i (d - 1) ≠ Finsupp.single j (d - 1) := fun heq ↦
      hij ((Finsupp.single_left_inj (by omega : d - 1 ≠ 0)).mp heq)
    rw [coeff_monomial, ite_eq_right hne.symm]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))

/-- **Concrete degenerate cubic benchmark**: `(X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ 3` is
degenerate (`¬ IsNondegenerateForm`), since a linear change of variables collapses `X 0 + X 1` to
a single coordinate (reflected in `pderiv 0 f = pderiv 1 f`). -/
theorem not_isNondegenerateForm_add_X_pow_fin_two :
    ¬ ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ 3).IsNondegenerateForm := by
  let f : MvPolynomial (Fin 2) ℚ := (X 0 + X 1) ^ 3
  have hf : f.IsHomogeneous 3 :=
    ((isHomogeneous_X ℚ (0 : Fin 2)).add (isHomogeneous_X ℚ 1)).pow 3
  have hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
  rw [show ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ^ 3) = f from rfl,
    isNondegenerateForm_iff_linearIndependent_pderiv hchar hf]
  intro hli
  have heq : pderiv (0 : Fin 2) f = pderiv (1 : Fin 2) f := by
    simp [f]
  exact Fin.zero_ne_one (hli.injective heq)

/-- **Sharpness of `2 ≤ d` for diagonal forms**: in degree `d = 1`, the diagonal linear form
`X 0 + X 1 : MvPolynomial (Fin 2) ℚ` has nonzero coefficients on every variable, yet is degenerate
(`¬ IsNondegenerateForm`). -/
theorem not_isNondegenerateForm_add_X_fin_two :
    ¬ (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).IsNondegenerateForm := by
  let f : MvPolynomial (Fin 2) ℚ := X 0 + X 1
  have hf : f.IsHomogeneous 1 :=
    (isHomogeneous_X ℚ (0 : Fin 2)).add (isHomogeneous_X ℚ 1)
  have hchar : ringChar ℚ = 0 ∨ 1 < ringChar ℚ := Or.inl ringChar.eq_zero
  rw [show (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = f from rfl,
    isNondegenerateForm_iff_linearIndependent_pderiv hchar hf]
  intro hli
  have heq : pderiv (0 : Fin 2) f = pderiv (1 : Fin 2) f := by
    simp [f]
  exact Fin.zero_ne_one (hli.injective heq)

end Benchmarks

end MvPolynomial
