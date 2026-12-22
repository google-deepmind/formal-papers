module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Multivariate Lagrange Implicit Systems and Good's Jacobian

This module establishes the existence and uniqueness of the formal multivariate Lagrange solution
$w = (w_i)_{i \in \sigma}$ to the implicit power series system
$w_i(X) = X_i \, \Phi_i(w(X))$ ($w_i(0) = 0$) over any commutative ring $R$ via Picard iteration,
defines Good's row-scaled and column-scaled Jacobian matrices $J_\Phi(X)$ and
$J_\Phi^{\mathrm{col}}(X)$ and proves $\det J_\Phi(X) = \det J_\Phi^{\mathrm{col}}(X)$, and
establishes the multivariable formal partial-derivative chain rule and Piola divergence identity.

## Main declarations

- `MvPowerSeries.multivariateLagrange`, `MvPowerSeries.constantCoeff_multivariateLagrange`,
  `MvPowerSeries.hasSubst_multivariateLagrange`,
  `MvPowerSeries.multivariateLagrange_eq_X_mul_subst`,
  `MvPowerSeries.eq_multivariateLagrange_iff`, `MvPowerSeries.existsUnique_eq_X_mul_subst`,
  `MvPowerSeries.map_multivariateLagrange`, `MvPowerSeries.map_multivariateLagrange_apply`:
  Picard-iteration construction, uniqueness, and functoriality of the implicit solution family.
- `MvPowerSeries.goodJacobian`, `MvPowerSeries.goodJacobian_def`,
  `MvPowerSeries.goodJacobian_apply`, `MvPowerSeries.goodJacobianCol`,
  `MvPowerSeries.goodJacobianCol_def`, `MvPowerSeries.goodJacobianCol_apply`,
  `MvPowerSeries.det_goodJacobian_eq_det_goodJacobianCol`:
  row-scaled and column-scaled Good Jacobian matrices and equality of their determinants.
- `MvPowerSeries.pderiv_mul`, `MvPowerSeries.pderiv_prod`, `MvPowerSeries.pderiv_pderiv_comm`,
  `MvPowerSeries.constantCoeff_subst_eq_of_zero`,
  `MvPowerSeries.pderiv_subst_of_constantCoeff_zero`,
  `MvPowerSeries.sum_pderiv_adjugate_pderiv`:
  multivariable partial-derivative Leibniz, symmetry, substitution, chain-rule, and Piola
  identities.

## References

* Jochem Hoogendijk, Ivan Kryven, Camillo Schenone, *Gelation and localization in multicomponent
  coagulation with multiplicative kernel through branching processes*, arXiv:2401.12844 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

open Finsupp Finset

/-! ### Picard iteration and implicit solution series -/

section Picard

private noncomputable def picardStep {σ R : Type*} [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (w : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i ↦ X i * (Φ i).subst w

private noncomputable def picardSeq {σ R : Type*} [CommRing R]
    (Φ : σ → MvPowerSeries σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | k + 1 => picardStep Φ (picardSeq Φ k)

private lemma constantCoeff_picardSeq {σ R : Type*} [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (k : ℕ) (i : σ) :
    constantCoeff (picardSeq Φ k i) = 0 := by
  cases k with
  | zero => simp [picardSeq]
  | succ k => simp [picardSeq, picardStep, map_mul, constantCoeff_X, zero_mul]

private lemma coeff_X_mul_of_le {σ R : Type*} [CommRing R] {i : σ}
    {f : MvPowerSeries σ R} {d : σ →₀ ℕ} (h : single i 1 ≤ d) :
    coeff d (X i * f) = coeff (d - single i 1) f := by
  classical
  rw [X_def, coeff_monomial_mul, ite_eq_left h, one_mul]

private lemma coeff_X_mul_of_not_le {σ R : Type*} [CommRing R] {i : σ}
    {f : MvPowerSeries σ R} {d : σ →₀ ℕ} (h : ¬ single i 1 ≤ d) :
    coeff d (X i * f) = 0 := by
  classical
  rw [X_def, coeff_monomial_mul, ite_eq_right h]

private lemma eq_zero_of_degree_le_zero {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree ≤ 0) :
    d = 0 := by
  ext i
  have hi : d i ≤ d.degree := by
    by_cases his : i ∈ d.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) his
    · rw [notMem_support_iff.mp his]
      exact Nat.zero_le _
  exact Nat.eq_zero_of_le_zero (hi.trans hd)

private lemma degree_sub_single_add_one {σ : Type*} {i : σ} {d : σ →₀ ℕ}
    (h : single i 1 ≤ d) :
    (d - single i 1).degree + 1 = d.degree := by
  have hsub : (d - single i 1) + single i 1 = d := tsub_add_cancel_of_le h
  conv_rhs => rw [← hsub, map_add, degree_single]

private lemma coeff_subst_eq_of_degree_le {σ τ R : Type*} [Finite σ] [Finite τ] [CommRing R]
    {u v : σ → MvPowerSeries τ R} (hu : ∀ s, constantCoeff (u s) = 0)
    (hv : ∀ s, constantCoeff (v s) = 0) {k : ℕ}
    (huv : ∀ s (e : τ →₀ ℕ), e.degree ≤ k → coeff e (u s) = coeff e (v s))
    (g : MvPowerSeries σ R) {d : τ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (g.subst u) = coeff d (g.subst v) := by
  have hd' : d.degree < k + 1 := Nat.lt_succ_of_le hd
  have htrunc : (fun s ↦ ((u s).truncTotal (k + 1)).toMvPowerSeries) =
      (fun s ↦ ((v s).truncTotal (k + 1)).toMvPowerSeries) := by
    funext s
    ext e
    by_cases he : e.degree < k + 1
    · simp only [MvPolynomial.coeff_coe, coeff_truncTotal _ he]
      exact huv s e (Nat.lt_succ_iff.mp he)
    · simp only [MvPolynomial.coeff_coe, coeff_truncTotal_eq_zero _ (not_lt.mp he)]
  calc
    coeff d (g.subst u) = ((g.subst u).truncTotal (k + 1)).coeff d :=
      (coeff_truncTotal _ hd').symm
    _ = (((g.truncTotal (k + 1)).toMvPowerSeries.subst
          (fun s ↦ ((u s).truncTotal (k + 1)).toMvPowerSeries)).truncTotal (k + 1)).coeff d := by
      rw [truncTotal_subst hu]
    _ = (((g.truncTotal (k + 1)).toMvPowerSeries.subst
          (fun s ↦ ((v s).truncTotal (k + 1)).toMvPowerSeries)).truncTotal (k + 1)).coeff d := by
      rw [htrunc]
    _ = ((g.subst v).truncTotal (k + 1)).coeff d := by
      rw [← truncTotal_subst hv]
    _ = coeff d (g.subst v) := coeff_truncTotal _ hd'

private lemma coeff_picardStep_eq_of_degree_le {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) {u v : σ → MvPowerSeries σ R}
    (hu : ∀ s, constantCoeff (u s) = 0) (hv : ∀ s, constantCoeff (v s) = 0) {k : ℕ}
    (huv : ∀ s (e : σ →₀ ℕ), e.degree ≤ k → coeff e (u s) = coeff e (v s))
    (i : σ) {d : σ →₀ ℕ} (hd : d.degree ≤ k + 1) :
    coeff d (picardStep Φ u i) = coeff d (picardStep Φ v i) := by
  simp only [picardStep]
  by_cases hle : single i 1 ≤ d
  · rw [coeff_X_mul_of_le hle, coeff_X_mul_of_le hle]
    have hd' : (d - single i 1).degree ≤ k := by
      have := degree_sub_single_add_one hle
      omega
    exact coeff_subst_eq_of_degree_le hu hv huv (Φ i) hd'
  · rw [coeff_X_mul_of_not_le hle, coeff_X_mul_of_not_le hle]

private lemma coeff_picardSeq_succ {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (k : ℕ) (i : σ) {d : σ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (picardSeq Φ (k + 1) i) = coeff d (picardSeq Φ k i) := by
  induction k generalizing i d with
  | zero =>
    obtain rfl := eq_zero_of_degree_le_zero hd
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_picardSeq,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_picardSeq]
  | succ k ih =>
    exact coeff_picardStep_eq_of_degree_le Φ (constantCoeff_picardSeq Φ (k + 1))
      (constantCoeff_picardSeq Φ k) (fun s _ he ↦ ih s he) i hd

private lemma coeff_picardSeq_of_le {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) {k m : ℕ} (hkm : k ≤ m) (i : σ) {d : σ →₀ ℕ}
    (hd : d.degree ≤ k) :
    coeff d (picardSeq Φ m i) = coeff d (picardSeq Φ k i) := by
  induction hkm with
  | refl => rfl
  | step h ih => exact (coeff_picardSeq_succ Φ _ i (hd.trans h)).trans ih

/-- The formal multivariate Lagrange solution family `w : σ → MvPowerSeries σ R` satisfying
`constantCoeff (w i) = 0` and `w i = X i * (Φ i).subst w` for all `i : σ`, constructed via
Picard iteration `w_[0] = 0`, `w_[k+1] i = X i * (Φ i).subst w_[k]`. -/
noncomputable def multivariateLagrange {σ R : Type*} [CommRing R]
    (Φ : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i d ↦ coeff d (picardSeq Φ d.degree i)

private lemma coeff_multivariateLagrange_eq_picardSeq {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (k : ℕ) (i : σ) {d : σ →₀ ℕ} (hd : d.degree ≤ k) :
    coeff d (multivariateLagrange Φ i) = coeff d (picardSeq Φ k i) :=
  (coeff_picardSeq_of_le Φ hd i le_rfl).symm

/-- Every component of `MvPowerSeries.multivariateLagrange Φ` has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_multivariateLagrange {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (i : σ) :
    constantCoeff (multivariateLagrange Φ i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    coeff_multivariateLagrange_eq_picardSeq Φ 0 i (by simp)]
  exact constantCoeff_picardSeq Φ 0 i

/-- The family `MvPowerSeries.multivariateLagrange Φ` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_multivariateLagrange {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) :
    HasSubst (multivariateLagrange Φ) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_multivariateLagrange Φ)

/-- Fixed-point equation `w i = X i * (Φ i).subst w` for `MvPowerSeries.multivariateLagrange`. -/
theorem multivariateLagrange_eq_X_mul_subst {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (i : σ) :
    multivariateLagrange Φ i = X i * (Φ i).subst (multivariateLagrange Φ) := by
  ext d
  rw [coeff_multivariateLagrange_eq_picardSeq Φ (d.degree + 1) i (Nat.le_succ _)]
  exact coeff_picardStep_eq_of_degree_le Φ (constantCoeff_picardSeq Φ d.degree)
    (constantCoeff_multivariateLagrange Φ)
    (fun s _ he ↦ (coeff_multivariateLagrange_eq_picardSeq Φ d.degree s he).symm) i (Nat.le_succ _)

/-- Characterization of `MvPowerSeries.multivariateLagrange Φ` as the unique solution with zero
constant coefficients to `w i = X i * (Φ i).subst w`. -/
theorem eq_multivariateLagrange_iff {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) {w : σ → MvPowerSeries σ R} :
    w = multivariateLagrange Φ ↔
      (∀ i, constantCoeff (w i) = 0) ∧ (∀ i, w i = X i * (Φ i).subst w) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨constantCoeff_multivariateLagrange Φ, multivariateLagrange_eq_X_mul_subst Φ⟩
  · rintro ⟨hw0, hweq⟩
    have hagree : ∀ (k : ℕ) (i : σ) (d : σ →₀ ℕ),
        d.degree ≤ k → coeff d (w i) = coeff d (picardSeq Φ k i) := by
      intro k
      induction k with
      | zero =>
        intro i d hd
        obtain rfl := eq_zero_of_degree_le_zero hd
        rw [coeff_zero_eq_constantCoeff_apply, hw0 i,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_picardSeq]
      | succ k ih =>
        intro i d hd
        rw [hweq i]
        exact coeff_picardStep_eq_of_degree_le Φ hw0 (constantCoeff_picardSeq Φ k) ih i hd
    ext i d
    rw [coeff_multivariateLagrange_eq_picardSeq Φ d.degree i le_rfl]
    exact hagree d.degree i d le_rfl

/-- Existence and uniqueness of the formal implicit solution to `w i = X i * (Φ i).subst w`
with `constantCoeff (w i) = 0`. -/
theorem existsUnique_eq_X_mul_subst {σ R : Type*} [Finite σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) :
    ∃! w : σ → MvPowerSeries σ R,
      (∀ i, constantCoeff (w i) = 0) ∧ (∀ i, w i = X i * (Φ i).subst w) :=
  ⟨multivariateLagrange Φ,
    ⟨constantCoeff_multivariateLagrange Φ, multivariateLagrange_eq_X_mul_subst Φ⟩,
    fun _ hw ↦ (eq_multivariateLagrange_iff Φ).2 hw⟩

/-- Applying a ring homomorphism to coefficients commutes with `MvPowerSeries.multivariateLagrange`.
-/
theorem map_multivariateLagrange {σ R S : Type*} [Finite σ] [CommRing R] [CommRing S]
    (f : R →+* S) (Φ : σ → MvPowerSeries σ R) :
    (fun i ↦ (multivariateLagrange Φ i).map f) =
      multivariateLagrange (fun i ↦ (Φ i).map f) := by
  rw [eq_multivariateLagrange_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [constantCoeff_map, constantCoeff_multivariateLagrange, map_zero]
  · rw [multivariateLagrange_eq_X_mul_subst Φ i, map_mul, map_X,
      map_subst (hasSubst_multivariateLagrange Φ)]

/-- Componentwise compatibility of `MvPowerSeries.multivariateLagrange` with coefficient ring
homomorphisms. -/
@[simp]
theorem map_multivariateLagrange_apply {σ R S : Type*} [Finite σ] [CommRing R] [CommRing S]
    (f : R →+* S) (Φ : σ → MvPowerSeries σ R) (i : σ) :
    (multivariateLagrange Φ i).map f = multivariateLagrange (fun j ↦ (Φ j).map f) i :=
  congrFun (map_multivariateLagrange f Φ) i

end Picard

/-! ### Good's Jacobian matrices -/

section GoodJacobian

/-- Good's row-scaled Jacobian matrix
$J_\Phi(X) = I_\sigma - (X_i \Phi_i(X)^{-1} \partial_{X_j} \Phi_i(X))_{i,j \in \sigma}$. -/
noncomputable def goodJacobian {σ R : Type*} [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    Matrix σ σ (MvPowerSeries σ R) :=
  1 - Matrix.of
    (fun i j ↦ X i * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
      pderiv j (Φ i))

/-- Unfolding identity for `MvPowerSeries.goodJacobian`. -/
theorem goodJacobian_def {σ R : Type*} [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    goodJacobian Φ hΦ = 1 - Matrix.of
      (fun i j ↦ X i * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
        pderiv j (Φ i)) := by
  rfl

/-- Entrywise formula for `MvPowerSeries.goodJacobian`. -/
@[simp, grind =]
theorem goodJacobian_apply {σ R : Type*} [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i j : σ) :
    goodJacobian Φ hΦ i j = (if i = j then 1 else 0) -
      X i * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
        pderiv j (Φ i) := by
  simp [goodJacobian, Matrix.one_apply]

/-- Good's column-scaled Jacobian matrix
$J_\Phi^{\mathrm{col}}(X) = I_\sigma - (X_j \Phi_i(X)^{-1} \partial_{X_j}
\Phi_i(X))_{i,j \in \sigma}$. -/
noncomputable def goodJacobianCol {σ R : Type*} [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    Matrix σ σ (MvPowerSeries σ R) :=
  1 - Matrix.of
    (fun i j ↦ X j * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
      pderiv j (Φ i))

/-- Unfolding identity for `MvPowerSeries.goodJacobianCol`. -/
theorem goodJacobianCol_def {σ R : Type*} [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    goodJacobianCol Φ hΦ = 1 - Matrix.of
      (fun i j ↦ X j * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
        pderiv j (Φ i)) := by
  rfl

/-- Entrywise formula for `MvPowerSeries.goodJacobianCol`. -/
@[simp, grind =]
theorem goodJacobianCol_apply {σ R : Type*} [DecidableEq σ] [CommRing R]
    (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) (i j : σ) :
    goodJacobianCol Φ hΦ i j = (if i = j then 1 else 0) -
      X j * (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) *
        pderiv j (Φ i) := by
  simp [goodJacobianCol, Matrix.one_apply]

/-- Equality of determinants $\det J_\Phi(X) = \det J_\Phi^{\mathrm{col}}(X)$ by Sylvester's
determinant identity $\det(I - D M) = \det(I - M D)$. -/
theorem det_goodJacobian_eq_det_goodJacobianCol {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (Φ : σ → MvPowerSeries σ R) (hΦ : ∀ i, IsUnit (constantCoeff (Φ i))) :
    (goodJacobian Φ hΦ).det = (goodJacobianCol Φ hΦ).det := by
  let D : Matrix σ σ (MvPowerSeries σ R) := Matrix.diagonal fun i ↦ X i
  let M : Matrix σ σ (MvPowerSeries σ R) :=
    Matrix.of fun i j ↦
      (↑((isUnit_iff_constantCoeff.2 (hΦ i)).unit⁻¹) : MvPowerSeries σ R) * pderiv j (Φ i)
  have hrow : goodJacobian Φ hΦ = 1 - D * M := by
    refine Matrix.ext fun i j ↦ ?_
    simp [D, M, Matrix.one_apply, mul_assoc]
  have hcol : goodJacobianCol Φ hΦ = 1 - M * D := by
    refine Matrix.ext fun i j ↦ ?_
    simp [D, M, Matrix.one_apply, mul_comm, mul_assoc]
  rw [hrow, hcol, Matrix.det_one_sub_mul_comm]

end GoodJacobian

/-! ### Multivariable partial derivatives, formal chain rule, and Piola identity -/

section MultivariableCalculus

/-- Leibniz product rule for partial derivatives on multivariate formal power series. -/
theorem pderiv_mul {σ R : Type*} [CommRing R] (i : σ) (f g : MvPowerSeries σ R) :
    pderiv i (f * g) = pderiv i f * g + f * pderiv i g := by
  rw [(pderiv i).leibniz, smul_eq_mul, smul_eq_mul, mul_comm f, mul_comm g, add_comm]

/-- Leibniz rule for partial derivatives of finite products of multivariate formal power
series. -/
theorem pderiv_prod {σ ι R : Type*} [DecidableEq ι] [CommRing R] (k : σ)
    (s : Finset ι) (f : ι → MvPowerSeries σ R) :
    pderiv k (∏ a ∈ s, f a) = ∑ a ∈ s, pderiv k (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, pderiv_mul, ih, Finset.sum_insert hx, Finset.erase_insert hx,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hyx : y ≠ x := ne_of_mem_of_not_mem hy hx
    rw [Finset.erase_insert_of_ne hyx.symm, Finset.prod_insert (by simp [hx])]
    ring

/-- Commutativity of partial derivatives $\partial_{X_i} \partial_{X_j} f =
\partial_{X_j} \partial_{X_i} f$ on multivariate formal power series. -/
theorem pderiv_pderiv_comm {σ R : Type*} [CommRing R] (i j : σ) (f : MvPowerSeries σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext d
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp only [coeff_pderiv, add_apply, Finsupp.single_apply, hij, ↓reduceIte,
      add_zero, hij.symm]
    rw [add_right_comm d (single j 1) (single i 1)]
    ring

/-- Constant-term invariance `constantCoeff (f.subst a) = constantCoeff f` when every substituted
series has zero constant term. -/
theorem constantCoeff_subst_eq_of_zero {σ τ R : Type*} [Finite σ] [CommRing R]
    {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0)
    (f : MvPowerSeries σ R) :
    constantCoeff (f.subst a) = constantCoeff f := by
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero ha), finsum_eq_single _ 0]
  · simp [Finsupp.prod]
  · intro d hd
    obtain ⟨i, hi⟩ := ne_iff.mp hd
    have hprod : constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [Finsupp.prod, map_prod]
      exact Finset.prod_eq_zero (mem_support_iff.mpr hi)
        (by rw [map_pow, ha i, zero_pow hi])
    rw [hprod, smul_zero]

private lemma truncTotal_pderiv_coeff {σ R : Type*} [Finite σ] [CommRing R]
    (j : σ) (G : MvPowerSeries σ R) (k : ℕ) {d : σ →₀ ℕ} (hd : d.degree < k) :
    (truncTotal k (pderiv j G)).coeff d =
      (MvPolynomial.pderiv j (G.truncTotal (k + 1))).coeff d := by
  rw [coeff_truncTotal _ hd, coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hd' : (d + single j 1).degree < k + 1 := by
    rw [map_add, degree_single]
    omega
  rw [coeff_truncTotal _ hd']

private lemma mvPolynomial_pderiv_aeval {σ τ R : Type*} [Fintype σ] [CommRing R]
    (Q : σ → MvPolynomial τ R) (P : MvPolynomial σ R) (j : τ) :
    MvPolynomial.pderiv j (MvPolynomial.aeval Q P) =
      ∑ i : σ, MvPolynomial.aeval Q (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (Q i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p s hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, Finset.sum_mul,
      MvPolynomial.pderiv_X, Pi.single_apply]
    have hterm : ∀ i : σ,
        MvPolynomial.aeval Q (p * (if s = i then (1 : MvPolynomial σ R) else 0)) *
          MvPolynomial.pderiv j (Q i) =
        if s = i then MvPolynomial.aeval Q p * MvPolynomial.pderiv j (Q s) else 0 := by
      intro i
      rcases eq_or_ne s i with rfl | hsi
      · simp
      · simp [hsi]
    have hright : (∑ x : σ,
        MvPolynomial.aeval Q (MvPolynomial.pderiv x p * MvPolynomial.X s +
          p * (if s = x then (1 : MvPolynomial σ R) else 0)) *
        MvPolynomial.pderiv j (Q x)) =
        (∑ x : σ, MvPolynomial.aeval Q (MvPolynomial.pderiv x p) * MvPolynomial.pderiv j (Q x) *
          Q s) + MvPolynomial.aeval Q p * MvPolynomial.pderiv j (Q s) := by
      have hadd : ∀ x : σ,
          MvPolynomial.aeval Q (MvPolynomial.pderiv x p * MvPolynomial.X s +
            p * (if s = x then (1 : MvPolynomial σ R) else 0)) *
            MvPolynomial.pderiv j (Q x) =
          MvPolynomial.aeval Q (MvPolynomial.pderiv x p) * MvPolynomial.pderiv j (Q x) * Q s +
            MvPolynomial.aeval Q (p * (if s = x then (1 : MvPolynomial σ R) else 0)) *
              MvPolynomial.pderiv j (Q x) := by
        intro x
        rw [map_add, map_mul, MvPolynomial.aeval_X, add_mul]
        ring
      simp_rw [hadd, Finset.sum_add_distrib, hterm, Finset.sum_ite_eq, Finset.mem_univ]
      simp only [↓reduceIte]
    rw [hright, add_comm]

/-- Formal multivariable chain rule for partial derivatives of substituted power series
$\partial_{X_j} (F \circ a) = \sum_{i \in \sigma} ((\partial_{X_i} F) \circ a) \,
\partial_{X_j} a_i$. -/
theorem pderiv_subst_of_constantCoeff_zero {σ τ R : Type*} [Fintype σ] [Finite τ] [CommRing R]
    {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0)
    (F : MvPowerSeries σ R) (j : τ) :
    pderiv j (F.subst a) = ∑ i : σ, (pderiv i F).subst a * pderiv j (a i) := by
  classical
  ext d
  set k := d.degree + 1
  set P : MvPolynomial σ R := F.truncTotal (k + 1)
  set Q : σ → MvPolynomial τ R := fun s ↦ (a s).truncTotal (k + 1)
  have haeval : ∀ R₀ : MvPolynomial σ R,
      ((MvPolynomial.aeval Q R₀ : MvPolynomial τ R) : MvPowerSeries τ R) =
        MvPolynomial.aeval (fun s ↦ (Q s : MvPowerSeries τ R)) R₀ := by
    intro R₀
    let f : MvPolynomial τ R →+* MvPowerSeries τ R := MvPolynomial.coeToMvPowerSeries.ringHom
    have hcomp : ∀ x : MvPolynomial σ R, (f (MvPolynomial.aeval Q x) : MvPowerSeries τ R) =
        MvPolynomial.aeval (fun s ↦ (Q s : MvPowerSeries τ R)) x := by
      intro x
      induction x using MvPolynomial.induction_on with
      | C r =>
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        change ((MvPolynomial.C r : MvPolynomial τ R) : MvPowerSeries τ R) = C r
        rw [MvPolynomial.coe_C]
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p s hp =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul, hp, map_mul, MvPolynomial.aeval_X]; rfl
    exact hcomp R₀
  have hQ0 : ∀ s, constantCoeff ((Q s : MvPolynomial τ R) : MvPowerSeries τ R) = 0 := by
    intro s
    rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, constantCoeff_truncTotal_eq_ite, ha s, ite_self]
  have hsub1 : ((F.subst a).truncTotal (k + 1)).coeff (d + single j 1) =
      (MvPolynomial.aeval Q P).coeff (d + single j 1) := by
    have hd1 : (d + single j 1).degree < k + 1 := by
      rw [map_add, degree_single]
      omega
    rw [truncTotal_subst ha, subst_coe, ← haeval, coeff_truncTotal _ hd1, MvPolynomial.coeff_coe]
  have hLHS : coeff d (pderiv j (F.subst a)) =
      ∑ i : σ, (MvPolynomial.aeval Q (MvPolynomial.pderiv i P) *
        MvPolynomial.pderiv j (Q i)).coeff d := by
    have hd1 : (d + single j 1).degree < k + 1 := by
      rw [map_add, degree_single]
      omega
    rw [coeff_pderiv, ← coeff_truncTotal _ hd1, hsub1, ← MvPolynomial.coeff_pderiv,
      mvPolynomial_pderiv_aeval, MvPolynomial.coeff_sum]
  rw [hLHS, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp12 : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
  have hp1_deg : p.1.degree < k := by
    have : p.1.degree ≤ d.degree := hp12 ▸ degree_mono le_self_add
    omega
  have hp2_deg : p.2.degree < k := by
    have : p.2.degree ≤ d.degree := hp12 ▸ degree_mono le_add_self
    omega
  congr 1
  · have htrunc_pderiv : ((MvPolynomial.pderiv i P : MvPolynomial σ R) :
        MvPowerSeries σ R).truncTotal k = (pderiv i F).truncTotal k := by
      ext e
      by_cases he : e.degree < k
      · rw [coeff_truncTotal _ he, MvPolynomial.coeff_coe, ← truncTotal_pderiv_coeff i F k he]
      · rw [coeff_truncTotal_eq_zero _ (not_lt.mp he),
          coeff_truncTotal_eq_zero _ (not_lt.mp he)]
    have hQ_self : ∀ s, ((Q s : MvPolynomial τ R) : MvPowerSeries τ R).truncTotal (k + 1) =
        Q s := fun s ↦
      (truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero k)).2
        (totalDegree_truncTotal_lt (a s) (Nat.succ_ne_zero k))
    have h1 : (MvPolynomial.aeval Q (MvPolynomial.pderiv i P)).coeff p.1 =
        ((((MvPolynomial.pderiv i P : MvPolynomial σ R) : MvPowerSeries σ R).subst
          (fun s ↦ (Q s : MvPowerSeries τ R))).truncTotal k).coeff p.1 := by
      rw [subst_coe, ← haeval, coeff_truncTotal _ hp1_deg, MvPolynomial.coeff_coe]
    rw [h1, truncTotal_subst_of_le hQ0 (fun _ ↦ Nat.le_succ k)]
    simp_rw [hQ_self, htrunc_pderiv]
    rw [← truncTotal_subst_of_le ha (fun _ ↦ Nat.le_succ k), coeff_truncTotal _ hp1_deg]
  · rw [← truncTotal_pderiv_coeff j (a i) k hp2_deg, coeff_truncTotal _ hp2_deg]

/-- Piola divergence identity $\sum_{k \in \sigma} \partial_{X_k} (\mathrm{adj}\, W)_{k, j} = 0$
for the Jacobian matrix $W_{a, b} = \partial_{X_b} w_a$ of any family of formal power series
$w : \sigma \to R\llbracket X \rrbracket$. -/
theorem sum_pderiv_adjugate_pderiv {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (w : σ → MvPowerSeries σ R) (j : σ) :
    ∑ k : σ, pderiv k (Matrix.adjugate (Matrix.of fun a b ↦ pderiv b (w a)) k j) = 0 := by
  let W : Matrix σ σ (MvPowerSeries σ R) := Matrix.of fun a b ↦ pderiv b (w a)
  change ∑ k : σ, pderiv k (Matrix.adjugate W k j) = 0
  have hadj : ∀ k : σ, Matrix.adjugate W k j = ∑ τ : Equiv.Perm σ,
      if k = τ⁻¹ j then Equiv.Perm.sign τ •
        ∏ a ∈ Finset.univ.erase (τ⁻¹ j), pderiv a (w (τ a)) else 0 := by
    intro k
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hprod : (∏ a : σ, (W.updateRow j (Pi.single k 1)) (τ a) a) =
        (if k = τ⁻¹ j then 1 else 0) *
          ∏ a ∈ Finset.univ.erase (τ⁻¹ j), pderiv a (w (τ a)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (τ⁻¹ j))]
      congr 1
      · simp [Matrix.updateRow_self, Pi.single_apply, eq_comm]
      · refine Finset.prod_congr rfl fun a ha ↦ ?_
        have hne : τ a ≠ j := fun h ↦ by
          have ha' : a ∈ Finset.univ.erase (τ⁻¹ j) := ha
          rw [← τ.symm_apply_apply a, h] at ha'
          exact Finset.notMem_erase _ _ ha'
        simp [W, Matrix.updateRow_ne hne]
    rw [hprod]
    split_ifs
    · rw [one_mul, Units.smul_def, zsmul_eq_mul]
    · simp
  have hsum1 : (∑ k : σ, pderiv k (Matrix.adjugate W k j)) =
      ∑ τ : Equiv.Perm σ, Equiv.Perm.sign τ •
        pderiv (τ⁻¹ j) (∏ a ∈ Finset.univ.erase (τ⁻¹ j), pderiv a (w (τ a))) := by
    simp_rw [hadj, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hite : ∀ k : σ,
        pderiv k (if k = τ⁻¹ j then Equiv.Perm.sign τ •
          ∏ a ∈ Finset.univ.erase (τ⁻¹ j), pderiv a (w (τ a)) else 0) =
        if k = τ⁻¹ j then Equiv.Perm.sign τ •
          pderiv k (∏ a ∈ Finset.univ.erase (τ⁻¹ j), pderiv a (w (τ a))) else 0 := by
      intro k
      split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsum1]
  have hleib : ∀ τ : Equiv.Perm σ,
      Equiv.Perm.sign τ • pderiv (τ⁻¹ j) (∏ a ∈ Finset.univ.erase (τ⁻¹ j), pderiv a (w (τ a))) =
      ∑ b : σ, if b ≠ τ⁻¹ j then Equiv.Perm.sign τ •
        (pderiv (τ⁻¹ j) (pderiv b (w (τ b))) *
          ∏ a ∈ (Finset.univ.erase (τ⁻¹ j)).erase b, pderiv a (w (τ a))) else 0 := by
    intro τ
    rw [pderiv_prod, Finset.smul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  simp_rw [hleib]
  rw [← Fintype.sum_prod_type']
  let g : Equiv.Perm σ × σ → Equiv.Perm σ × σ :=
    fun ⟨τ, b⟩ ↦ ⟨τ * Equiv.swap (τ⁻¹ j) b, τ⁻¹ j⟩
  refine Finset.sum_involution (g := fun x _ ↦ g x) (fun x _ ↦ ?_) (fun x _ hx ↦ ?_)
    (fun x _ ↦ Finset.mem_univ _) (fun x _ ↦ ?_)
  · rcases x with ⟨τ, b⟩
    dsimp only [g]
    by_cases hb : b = τ⁻¹ j
    · subst hb; simp
    · set k := τ⁻¹ j
      have hkb : k ≠ b := Ne.symm hb
      set τ' := τ * Equiv.swap k b
      have hk' : τ'⁻¹ j = b := by simp [τ', Equiv.Perm.mul_apply, k]
      have hne' : k ≠ τ'⁻¹ j := hk' ▸ hkb
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne' h), ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
      have hsign : Equiv.Perm.sign τ' = -Equiv.Perm.sign τ := by
        simp [τ', Equiv.Perm.sign_swap hkb]
      have htau_k : τ' k = τ b := by simp [τ']
      have hprod_eq :
          (∏ a ∈ (Finset.univ.erase b).erase k, pderiv a (w (τ' a))) =
          ∏ a ∈ (Finset.univ.erase k).erase b, pderiv a (w (τ a)) := by
        have herase : (Finset.univ.erase b).erase k = (Finset.univ.erase k).erase b := by
          ext a
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact and_comm
        rw [herase]
        refine Finset.prod_congr rfl fun a ha ↦ ?_
        have hab : a ≠ b := Finset.ne_of_mem_erase ha
        have hak : a ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
        simp [τ', Equiv.swap_apply_of_ne_of_ne hak hab]
      rw [hk', hsign, htau_k, hprod_eq, pderiv_pderiv_comm k b]
      simp only [Units.smul_def, Units.val_neg, neg_zsmul]
      change Equiv.Perm.sign τ • (pderiv b (pderiv k (w (τ b))) *
            ∏ a ∈ (Finset.univ.erase k).erase b, pderiv a (w (τ a))) +
          -(Equiv.Perm.sign τ • (pderiv b (pderiv k (w (τ b))) *
            ∏ a ∈ (Finset.univ.erase k).erase b, pderiv a (w (τ a)))) = 0
      exact add_neg_cancel _
  · rcases x with ⟨τ, b⟩
    dsimp only [g] at hx ⊢
    by_cases hb : b = τ⁻¹ j
    · simp [hb] at hx
    · intro hEq
      exact hb ((Prod.ext_iff.mp hEq).2).symm
  · rcases x with ⟨τ, b⟩
    dsimp only [g]
    set k := τ⁻¹ j
    have hk' : (τ * Equiv.swap k b)⁻¹ j = b := by simp [Equiv.Perm.mul_apply, k]
    ext1
    · rw [hk', mul_assoc, Equiv.swap_comm, Equiv.swap_mul_self, mul_one]
    · exact hk'

end MultivariableCalculus

end MvPowerSeries
