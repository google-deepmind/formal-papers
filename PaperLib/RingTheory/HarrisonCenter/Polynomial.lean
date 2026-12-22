module

public import PaperLib.LinearAlgebra.Multilinear.BaseChange
public import PaperLib.RingTheory.HarrisonCenter.LinearSubst
public import PaperLib.RingTheory.HarrisonCenter.Multilinear

import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Polar Symmetric Multilinear Forms and Hessian Harrison Centers

Given a commutative ring `R`, a finite variable index type `σ`, and a degree `d` with `d!`
invertible in `R`, this module develops the polarization bridge between homogeneous polynomials
`f ∈ R[X_σ]_d` and symmetric `d`-multilinear forms on `σ → R`, together with D. K. Harrison's
Hessian center `MvPolynomial.harrisonCenter` (`Z(f) ⊆ Matrix σ σ R`):

1. **Polar symmetric `d`-linear form (`MvPolynomial.polarForm`)**:
   Sending `v : Fin d → (σ → R)` to `(d!)⁻¹ * fischerBilin σ R (∏ s, linearForm (v s)) f`
   (equivalently `(d!)⁻¹ * constantCoeff (diffOp (∏ s, linearForm (v s)) f)`), yielding a
   symmetric `R`-multilinear form (`MvPolynomial.isSymmetric_polarForm`), diagonal evaluation
   (`MvPolynomial.polarForm_evalDiag`), universal base-change polynomial recovery
   (`MvPolynomial.polarForm_liftBaseChange_X`, `MvPolynomial.polarForm_liftBaseChange_aeval`),
   injectivity on degree-`d` homogeneous forms (`MvPolynomial.eq_of_polarForm_eq`), and pullback
   equivariance under `linearSubst` (`MvPolynomial.polarForm_linearSubst`).
2. **Slot radicals and nondegeneracy equivalence**:
   Characterization of `(polarForm d hu f).slotRadical s` as the space of vectors `v` satisfying
   `∑ i, C (v i) * pderiv i f = 0` (`MvPolynomial.slotRadical_polarForm`), equivalence of
   multilinear slotwise nondegeneracy with `R`-linear independence of first partial derivatives
   (`MvPolynomial.isNondegenerate_polarForm_iff_linearIndependent_pderiv`), and over a field `k`
   with `ringChar k = 0 ∨ d < ringChar k`, equivalence with variable-removal nondegeneracy
   (`MvPolynomial.isNondegenerateForm_iff_polarForm_isNondegenerate`).
3. **Hessian Harrison center (`MvPolynomial.harrisonCenter`)**:
   For `3 ≤ d`, equivalence between the matrix commutation condition
   `TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f` and
   `Matrix.mulVecLin A ∈ (polarForm d hu f).harrisonCenter`
   (`MvPolynomial.mem_harrisonCenter_polarForm_iff`), the `R`-subalgebra
   `MvPolynomial.harrisonCenter`, the canonical `R`-algebra isomorphism
   `MvPolynomial.harrisonCenterAlgEquiv`, `GL(σ, R)` conjugation transport
   (`MvPolynomial.harrisonCenterLinearSubstGLEquiv`), variable-renaming equivalence
   (`MvPolynomial.harrisonCenterRenameEquiv`), and commutativity for nondegenerate forms
   (`MvPolynomial.mul_comm_harrisonCenter_of_isNondegenerate`,
   `MvPolynomial.mul_comm_harrisonCenter`, `MvPolynomial.harrisonCenterCommRing`).
4. **Diagonal form Harrison centers and idempotent substitution collapse**:
   Identification of `harrisonCenter` of `∑ i, C (c i) * X i ^ d` with the product algebra `σ → R`
   (`MvPolynomial.harrisonCenterDiagonalAlgEquivOfIsUnit`,
   `MvPolynomial.harrisonCenterDiagonalAlgEquiv`), and idempotent diagonal collapse of `linearSubst`
   (`MvPolynomial.polarForm_linearSubst_idempotent_eq_update`,
   `MvPolynomial.sum_linearSubst_of_completeOrthogonalIdempotents`,
   `MvPolynomial.linearSubst_eq_iff_of_isIdempotentElem`,
   `MvPolynomial.linearSubst_eq_zero_iff_of_isIdempotentElem`), accompanied by concrete witnesses on
   `MvPolynomial (Fin 2) ℚ`.

## Main declarations

* `MvPolynomial.polarForm`, `MvPolynomial.polarForm_def`, `MvPolynomial.polarForm_apply`,
  `MvPolynomial.polarForm_apply_diffOp`, `MvPolynomial.isSymmetric_polarForm`,
  `MvPolynomial.polarForm_zero`, `MvPolynomial.polarForm_add`, `MvPolynomial.polarForm_neg`,
  `MvPolynomial.polarForm_sub`, `MvPolynomial.polarForm_smul`, `MvPolynomial.polarForm_sum`.
* `MvPolynomial.polarForm_evalDiag`, `MvPolynomial.polarForm_liftBaseChange_X`,
  `MvPolynomial.polarForm_liftBaseChange_aeval`, `MvPolynomial.eq_of_polarForm_eq`,
  `MvPolynomial.polarForm_linearSubst`.
* `MvPolynomial.slotRadical_polarForm`,
  `MvPolynomial.isNondegenerate_polarForm_iff_linearIndependent_pderiv`,
  `MvPolynomial.isNondegenerateForm_iff_polarForm_isNondegenerate`.
* `MvPolynomial.mem_harrisonCenter_polarForm_iff`, `MvPolynomial.harrisonCenter`,
  `MvPolynomial.harrisonCenter_def`, `MvPolynomial.mem_harrisonCenter_iff`,
  `MvPolynomial.harrisonCenterAlgEquiv`, `MvPolynomial.harrisonCenterLinearSubstGLEquiv`,
  `MvPolynomial.harrisonCenterRenameEquiv`,
  `MvPolynomial.mul_comm_harrisonCenter_of_isNondegenerate`, `MvPolynomial.mul_comm_harrisonCenter`,
  `MvPolynomial.harrisonCenterCommRing`.
* `MvPolynomial.isHomogeneous_sum_C_mul_X_pow`,
  `MvPolynomial.eq_zero_of_ne_of_mem_harrisonCenter_sum_C_mul_X_pow`,
  `MvPolynomial.harrisonCenterDiagonalAlgEquivOfIsUnit`,
  `MvPolynomial.harrisonCenterDiagonalAlgEquiv`.
* `MvPolynomial.polarForm_linearSubst_idempotent_eq_update`,
  `MvPolynomial.sum_linearSubst_of_completeOrthogonalIdempotents`,
  `MvPolynomial.linearSubst_eq_iff_of_isIdempotentElem`,
  `MvPolynomial.linearSubst_eq_zero_iff_of_isIdempotentElem`.

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace MvPolynomial

open HarrisonCenter

/-! ### 1. Polar Symmetric `d`-Linear Form and Polynomial Recovery -/

section PolarForm

variable {σ R : Type*} [CommRing R] [Fintype σ]

private lemma linearForm_add (x y : σ → R) :
    linearForm (x + y) = linearForm x + linearForm y := by
  simp only [linearForm_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
private lemma linearForm_single [DecidableEq σ] (i : σ) :
    linearForm (Pi.single i (1 : R)) = X i := by
  rw [linearForm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

omit [Fintype σ] in
private lemma fischerBilin_monomial_left (α : σ →₀ ℕ) (a : R) (f : MvPolynomial σ R) :
    fischerBilin σ R (monomial α a) f = (multiFactorial α : R) * a * f.coeff α := by
  classical
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [fischerBilin_def, support_monomial, ite_eq_right ha, Finset.sum_singleton, coeff_monomial,
      ite_eq_left rfl]

private lemma inv_factorial_unit_mul {d : ℕ} (hu : IsUnit (d.factorial : R)) :
    ((hu.unit⁻¹ : Rˣ) : R) * (d.factorial : R) = 1 := by
  calc ((hu.unit⁻¹ : Rˣ) : R) * (d.factorial : R)
      = ((hu.unit⁻¹ : Rˣ) : R) * (hu.unit : R) := by rw [hu.unit_spec]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma isUnit_factorial_le {m d : ℕ} (hm : m ≤ d) (hu : IsUnit (d.factorial : R)) :
    IsUnit (m.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hm)) hu

/-- The **polar symmetric `d`-linear form** `Θ_f : (σ → R)^d → R` associated to a polynomial
`f : MvPolynomial σ R` when `d!` is a unit in `R`, given by
`v ↦ (d!)⁻¹ * fischerBilin σ R (∏ s, linearForm (v s)) f`. -/
noncomputable def polarForm (d : ℕ) (hu : IsUnit (d.factorial : R))
    (f : MvPolynomial σ R) : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (σ → R)) R where
  toFun v := ((hu.unit⁻¹ : Rˣ) : R) * fischerBilin σ R (∏ s : Fin d, linearForm (v s)) f
  map_update_add' v s x y := by
    have hprod (z : σ → R) :
        (∏ t : Fin d, linearForm (Function.update v s z t)) =
          linearForm z * ∏ t ∈ Finset.univ.erase s, linearForm (v t) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ linearForm (Function.update v s z t))
        (Finset.mem_univ s), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hprod (x + y), hprod x, hprod y, linearForm_add, add_mul, map_add, LinearMap.add_apply,
      mul_add]
  map_update_smul' v s c x := by
    have hprod (z : σ → R) :
        (∏ t : Fin d, linearForm (Function.update v s z t)) =
          linearForm z * ∏ t ∈ Finset.univ.erase s, linearForm (v t) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun t ↦ linearForm (Function.update v s z t))
        (Finset.mem_univ s), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [hprod (c • x), hprod x, linearForm_smul, ← smul_eq_C_mul, smul_mul_assoc, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- Function-level definition of `MvPolynomial.polarForm`. -/
theorem polarForm_def (d : ℕ) (hu : IsUnit (d.factorial : R)) (f : MvPolynomial σ R) :
    (polarForm d hu f : (Fin d → (σ → R)) → R) = fun v ↦
      ((hu.unit⁻¹ : Rˣ) : R) * fischerBilin σ R (∏ s : Fin d, linearForm (v s)) f := rfl

/-- Evaluation formula for `MvPolynomial.polarForm`. -/
@[simp, grind =]
theorem polarForm_apply (d : ℕ) (hu : IsUnit (d.factorial : R)) (f : MvPolynomial σ R)
    (v : Fin d → (σ → R)) :
    polarForm d hu f v =
      ((hu.unit⁻¹ : Rˣ) : R) * fischerBilin σ R (∏ s : Fin d, linearForm (v s)) f := rfl

/-- Differential operator evaluation formula for `MvPolynomial.polarForm`. -/
theorem polarForm_apply_diffOp (d : ℕ) (hu : IsUnit (d.factorial : R))
    (f : MvPolynomial σ R) (v : Fin d → (σ → R)) :
    polarForm d hu f v =
      ((hu.unit⁻¹ : Rˣ) : R) * constantCoeff (diffOp (∏ s : Fin d, linearForm (v s)) f) := by
  rw [polarForm_apply, constantCoeff_diffOp_eq_fischerBilin]

/-- `MvPolynomial.polarForm d hu f` is a symmetric `d`-multilinear map. -/
theorem isSymmetric_polarForm (d : ℕ) (hu : IsUnit (d.factorial : R))
    (f : MvPolynomial σ R) : (polarForm d hu f).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro π v
  simp only [polarForm_apply, Function.comp_apply]
  rw [Fintype.prod_equiv π (fun s ↦ linearForm (v (π s))) (fun s ↦ linearForm (v s))
    fun _ ↦ rfl]

/-- The polar form of `0` is `0`. -/
@[simp, grind =]
theorem polarForm_zero (d : ℕ) (hu : IsUnit (d.factorial : R)) :
    polarForm d hu (0 : MvPolynomial σ R) = 0 := by
  ext v
  simp

/-- `MvPolynomial.polarForm` is additive in the polynomial argument. -/
@[simp, grind =]
theorem polarForm_add (d : ℕ) (hu : IsUnit (d.factorial : R)) (f g : MvPolynomial σ R) :
    polarForm d hu (f + g) = polarForm d hu f + polarForm d hu g := by
  ext v
  simp [mul_add]

/-- `MvPolynomial.polarForm` commutes with negation of the polynomial argument. -/
@[simp, grind =]
theorem polarForm_neg (d : ℕ) (hu : IsUnit (d.factorial : R)) (f : MvPolynomial σ R) :
    polarForm d hu (-f) = -polarForm d hu f := by
  ext v
  simp

/-- `MvPolynomial.polarForm` commutes with subtraction of polynomials. -/
@[simp, grind =]
theorem polarForm_sub (d : ℕ) (hu : IsUnit (d.factorial : R)) (f g : MvPolynomial σ R) :
    polarForm d hu (f - g) = polarForm d hu f - polarForm d hu g := by
  ext v
  simp [mul_sub]

/-- `MvPolynomial.polarForm` is `R`-linear in the polynomial argument. -/
@[simp, grind =]
theorem polarForm_smul (d : ℕ) (hu : IsUnit (d.factorial : R)) (c : R)
    (f : MvPolynomial σ R) :
    polarForm d hu (c • f) = c • polarForm d hu f := by
  ext v
  simp [mul_left_comm]

/-- `MvPolynomial.polarForm` commutes with finite sums of polynomials. -/
theorem polarForm_sum {α : Type*} (s : Finset α) (d : ℕ) (hu : IsUnit (d.factorial : R))
    (g : α → MvPolynomial σ R) :
    polarForm d hu (∑ a ∈ s, g a) = ∑ a ∈ s, polarForm d hu (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, polarForm_add, ih, Finset.sum_insert ha]

/-- **Diagonal evaluation of the polar form**: for `f` homogeneous of degree `d` and any
`v : σ → R`, `(polarForm d hu f).evalDiag v = eval v f`. -/
theorem polarForm_evalDiag {d : ℕ} (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (v : σ → R) :
    (polarForm d hu f).evalDiag v = eval v f := by
  rw [MultilinearMap.evalDiag_apply, polarForm_apply]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [fischerBilin_comm, fischerBilin_linearForm_pow v hf, ← mul_assoc,
    inv_factorial_unit_mul hu, one_mul]

omit [Fintype σ] in
private lemma prod_X_eq_monomial_sum {ι : Type*} (S : Finset ι) (idx : ι → σ) :
    (∏ s ∈ S, (X (idx s) : MvPolynomial σ R)) =
      monomial (∑ s ∈ S, Finsupp.single (idx s) 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, X, monomial_mul_monomial, one_mul]

omit [Fintype σ] in
private lemma prod_X_eq_monomial_sum_nat {ι : Type*} (S : Finset ι) (idx : ι → σ) :
    (∏ s ∈ S, (X (idx s) : MvPolynomial σ ℕ)) =
      monomial (∑ s ∈ S, Finsupp.single (idx s) 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih, X, monomial_mul_monomial, one_mul]

private lemma polarForm_liftBaseChange_expand [DecidableEq σ] {S : Type*} [CommRing S]
    [Algebra R S] {d : ℕ} (hu : IsUnit (d.factorial : R)) (f : MvPolynomial σ R)
    (u : σ → S) :
    (((Algebra.linearMap R S).compMultilinearMap (polarForm d hu f)).liftBaseChange S)
        (fun _ ↦ ∑ i : σ, u i ⊗ₜ[R] Pi.single i (1 : R)) =
      ∑ idx : Fin d → σ,
        algebraMap R S (polarForm d hu f (fun s ↦ Pi.single (idx s) (1 : R))) *
          ∏ s : Fin d, u (idx s) := by
  let F := ((Algebra.linearMap R S).compMultilinearMap (polarForm d hu f)).liftBaseChange S
  change F (fun _ ↦ ∑ i : σ, u i ⊗ₜ[R] Pi.single i (1 : R)) = _
  rw [F.map_sum (fun _ i ↦ u i ⊗ₜ[R] Pi.single i (1 : R))]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [MultilinearMap.liftBaseChange_tmul]
  simp only [LinearMap.compMultilinearMap_apply, Algebra.linearMap_apply, smul_eq_mul, mul_comm]

/-- **Universal base-change polynomial recovery**: extending `polarForm d hu f` along
`MvPolynomial σ R` and evaluating at the tautological tuple `∑ i, X i ⊗ₜ Pi.single i 1`
recovers any degree-`d` homogeneous polynomial `f`. -/
theorem polarForm_liftBaseChange_X [DecidableEq σ] {d : ℕ} (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) :
    (((Algebra.linearMap R (MvPolynomial σ R)).compMultilinearMap
        (polarForm d hu f)).liftBaseChange (MvPolynomial σ R))
      (fun _ ↦ ∑ i : σ, X i ⊗ₜ[R] Pi.single i (1 : R)) = f := by
  rw [polarForm_liftBaseChange_expand]
  let hist : (Fin d → σ) → (σ →₀ ℕ) := fun idx ↦ ∑ s : Fin d, Finsupp.single (idx s) 1
  have hterm (idx : Fin d → σ) :
      algebraMap R (MvPolynomial σ R) (polarForm d hu f (fun s ↦ Pi.single (idx s) (1 : R))) *
          ∏ s : Fin d, X (idx s) =
        monomial (hist idx)
          (((hu.unit⁻¹ : Rˣ) : R) * (multiFactorial (hist idx) : R) * f.coeff (hist idx)) := by
    simp only [hist, algebraMap_eq, polarForm_apply, linearForm_single, prod_X_eq_monomial_sum,
      fischerBilin_monomial_left, mul_one, C_mul_monomial, mul_assoc]
  simp_rw [hterm]
  have hcount (α : σ →₀ ℕ) :
      (∑ idx : Fin d → σ, if α = hist idx then (1 : ℕ) else 0) =
        if α.sum (fun _ m ↦ m) = d then α.multinomial else 0 := by
    have hpow : (∑ i : σ, X i : MvPolynomial σ ℕ) ^ d =
        ∑ idx : Fin d → σ, monomial (hist idx) (1 : ℕ) := by
      calc (∑ i : σ, X i : MvPolynomial σ ℕ) ^ d
          = ∏ _s : Fin d, ∑ i : σ, X i := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ idx : Fin d → σ, ∏ s : Fin d, X (idx s) := Fintype.prod_sum fun _ i ↦ X i
        _ = ∑ idx : Fin d → σ, monomial (hist idx) (1 : ℕ) :=
            Finset.sum_congr rfl fun idx _ ↦ prod_X_eq_monomial_sum_nat Finset.univ idx
    have hcoeff := congrArg (fun p : MvPolynomial σ ℕ ↦ p.coeff α) hpow
    rw [coeff_sum_X_pow_of_fintype, coeff_sum] at hcoeff
    simpa [coeff_monomial] using hcoeff.symm
  ext α
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  have hsum_ite :
      (∑ idx : Fin d → σ,
        if α = hist idx then
          ((hu.unit⁻¹ : Rˣ) : R) * (multiFactorial (hist idx) : R) * f.coeff (hist idx)
        else 0) =
        ((∑ idx : Fin d → σ, if α = hist idx then (1 : ℕ) else 0 : ℕ) : R) *
          (((hu.unit⁻¹ : Rˣ) : R) * (multiFactorial α : R) * f.coeff α) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs with h
    · rw [← h, one_mul]
    · rw [zero_mul]
  rw [hsum_ite, hcount α]
  by_cases hdeg : α.sum (fun _ m ↦ m) = d
  · rw [ite_eq_left hdeg]
    have hspec : multiFactorial α * α.multinomial = d.factorial := by
      rw [multiFactorial_def, Finsupp.multinomial_eq]
      change (∏ i ∈ α.support, (α i).factorial) * Nat.multinomial α.support α = d.factorial
      rw [Nat.multinomial_spec, ← hdeg]
      rfl
    have hcast : ((α.multinomial : ℕ) : R) * (multiFactorial α : R) = (d.factorial : R) := by
      have h1 : ((α.multinomial * multiFactorial α : ℕ) : R) = (d.factorial : R) :=
        congrArg Nat.cast ((mul_comm _ _).trans hspec)
      simpa [Nat.cast_mul] using h1
    calc (α.multinomial : R) * (((hu.unit⁻¹ : Rˣ) : R) * (multiFactorial α : R) * f.coeff α)
        = ((hu.unit⁻¹ : Rˣ) : R) * ((α.multinomial : R) * (multiFactorial α : R)) *
            f.coeff α := by ring
      _ = ((hu.unit⁻¹ : Rˣ) : R) * (d.factorial : R) * f.coeff α := by rw [hcast]
      _ = f.coeff α := by rw [inv_factorial_unit_mul hu, one_mul]
  · rw [ite_eq_right hdeg, Nat.cast_zero, zero_mul]
    exact (hf.coeff_eq_zero (by
      rw [Finsupp.degree_apply]
      exact hdeg)).symm

/-- **Base-change diagonal evaluation**: for any commutative `R`-algebra `S`, extending
`polarForm d hu f` to `S` and evaluating at `∑ i, u i ⊗ₜ Pi.single i 1` computes `aeval u f`. -/
theorem polarForm_liftBaseChange_aeval [DecidableEq σ] {S : Type*} [CommRing S] [Algebra R S]
    {d : ℕ} (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d)
    (u : σ → S) :
    (((Algebra.linearMap R S).compMultilinearMap (polarForm d hu f)).liftBaseChange S)
      (fun _ ↦ ∑ i : σ, u i ⊗ₜ[R] Pi.single i (1 : R)) = aeval u f := by
  rw [polarForm_liftBaseChange_expand]
  have hf_exp : f = ∑ idx : Fin d → σ,
      C (polarForm d hu f (fun s ↦ Pi.single (idx s) (1 : R))) * ∏ s : Fin d, X (idx s) := by
    have h := polarForm_liftBaseChange_X hu hf
    rw [polarForm_liftBaseChange_expand] at h
    simpa only [algebraMap_eq] using h.symm
  conv_rhs => rw [hf_exp, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  simp only [map_mul, aeval_C, map_prod, aeval_X]

/-- A homogeneous degree-`d` polynomial is uniquely determined by its polar form `polarForm d hu`
when `d!` is a unit in `R`. -/
theorem eq_of_polarForm_eq {d : ℕ} (hu : IsUnit (d.factorial : R)) {g₁ g₂ : MvPolynomial σ R}
    (hg₁ : g₁.IsHomogeneous d) (hg₂ : g₂.IsHomogeneous d)
    (h : polarForm d hu g₁ = polarForm d hu g₂) : g₁ = g₂ := by
  classical
  rw [← polarForm_liftBaseChange_X hu hg₁, ← polarForm_liftBaseChange_X hu hg₂, h]

private lemma diffOp_linearForm_linearSubst (A : Matrix σ σ R) (w : σ → R)
    (f : MvPolynomial σ R) :
    diffOp (linearForm w) (linearSubst A f) =
      linearSubst A (diffOp (linearForm (A *ᵥ w)) f) := by
  have hdiff (v : σ → R) (g : MvPolynomial σ R) :
      diffOp (linearForm v) g = ∑ j : σ, C (v j) * pderiv j g := by
    rw [linearForm_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, diffOp_C, LinearMap.smul_apply,
      one_apply_eq_self, Derivation.coeFn_coe, smul_eq_C_mul]
  rw [hdiff w (linearSubst A f), hdiff (A *ᵥ w) f, map_sum]
  simp_rw [pderiv_linearSubst, Finset.mul_sum, map_mul, linearSubst_C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma diffOp_prod_linearForm_linearSubst {ι : Type*} (S : Finset ι) (A : Matrix σ σ R)
    (v : ι → (σ → R)) (f : MvPolynomial σ R) :
    diffOp (∏ s ∈ S, linearForm (v s)) (linearSubst A f) =
      linearSubst A (diffOp (∏ s ∈ S, linearForm (A *ᵥ v s)) f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.prod_insert hs, diffOp_mul, diffOp_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, ih, diffOp_linearForm_linearSubst]

/-- **Pullback of the polar form under linear substitutions**:
`polarForm d hu (linearSubst A f)` equals `(polarForm d hu f).compLinearMap (fun _ ↦ A.mulVecLin)`.
-/
theorem polarForm_linearSubst {d : ℕ} (hu : IsUnit (d.factorial : R))
    (A : Matrix σ σ R) (f : MvPolynomial σ R) :
    polarForm d hu (linearSubst A f) =
      (polarForm d hu f).compLinearMap (fun _ ↦ Matrix.mulVecLin A) := by
  ext v
  simp only [polarForm_apply_diffOp, MultilinearMap.compLinearMap_apply, Matrix.mulVecLin_apply]
  rw [diffOp_prod_linearForm_linearSubst, constantCoeff_linearSubst]

end PolarForm

/-! ### 2. Slot Radicals and Equivalence of Nondegeneracy -/

section SlotRadicalAndNondegeneracy

private lemma eq_zero_of_forall_fischerBilin_prod_single {σ R : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {m : ℕ} (hm : IsUnit (m.factorial : R)) {g : MvPolynomial σ R}
    (hg : g.IsHomogeneous m)
    (h : ∀ idx : Fin m → σ,
      fischerBilin σ R (∏ r : Fin m, linearForm (Pi.single (idx r) (1 : R))) g = 0) :
    g = 0 := by
  rw [← polarForm_liftBaseChange_X hm hg, polarForm_liftBaseChange_expand]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [polarForm_apply, h idx, mul_zero, map_zero, zero_mul]

/-- The `s`-th slot radical of `polarForm d hu f` for a degree-`d` homogeneous polynomial `f`
(`1 ≤ d`) consists precisely of the vectors `v : σ → R` satisfying
`∑ i, C (v i) * pderiv i f = 0`. -/
theorem slotRadical_polarForm {σ R : Type*} [CommRing R] [Fintype σ] {d : ℕ} (hd : 1 ≤ d)
    (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d)
    (s : Fin d) (v : σ → R) :
    v ∈ (polarForm d hu f).slotRadical s ↔ ∑ i : σ, C (v i) * pderiv i f = 0 := by
  classical
  have hdiff (w : Fin d → (σ → R)) :
      diffOp (∏ t : Fin d, linearForm (w t)) f =
        diffOp (∏ t ∈ Finset.univ.erase s, linearForm (w t))
          (∑ i : σ, C (w s i) * pderiv i f) := by
    have hprod : (∏ t : Fin d, linearForm (w t)) =
        (∏ t ∈ Finset.univ.erase s, linearForm (w t)) * linearForm (w s) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun t ↦ linearForm (w t))
        (Finset.mem_univ s)]
    have hlin : diffOp (linearForm (w s)) f = ∑ i : σ, C (w s i) * pderiv i f := by
      rw [linearForm_def, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, diffOp_C, LinearMap.smul_apply,
        one_apply_eq_self, Derivation.coeFn_coe, smul_eq_C_mul]
    rw [hprod, diffOp_mul, mul_apply_eq_comp, hlin]
  rw [MultilinearMap.mem_slotRadical_iff]
  refine ⟨fun hrad ↦ ?_, fun hsum w hw ↦ ?_⟩
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    let g : MvPolynomial σ R := ∑ i : σ, C (v i) * pderiv i f
    have hg_eq : g = diffOp (linearForm v) f := by
      rw [linearForm_def, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [diffOp_mul, mul_apply_eq_comp, diffOp_X, diffOp_C, LinearMap.smul_apply,
        one_apply_eq_self, Derivation.coeFn_coe, smul_eq_C_mul]
    have hg_hom : g.IsHomogeneous d' := by
      simpa [hg_eq] using isHomogeneous_diffOp (isHomogeneous_linearForm v) hf hd
    refine eq_zero_of_forall_fischerBilin_prod_single
      (isUnit_factorial_le (Nat.le_succ d') hu) hg_hom fun idx ↦ ?_
    let w : Fin (d' + 1) → (σ → R) := s.insertNth v (fun r ↦ Pi.single (idx r) (1 : R))
    have hw0 := hrad w (by simp [w])
    rw [polarForm_apply_diffOp] at hw0
    have hcancel := congrArg (((d' + 1).factorial : R) * ·) hw0
    have hunit : ((d' + 1).factorial : R) * ((hu.unit⁻¹ : Rˣ) : R) = 1 := by
      rw [mul_comm, inv_factorial_unit_mul hu]
    rw [← mul_assoc, hunit, one_mul, mul_zero] at hcancel
    have hprod_w : (∏ t : Fin (d' + 1), linearForm (w t)) =
        (∏ r : Fin d', linearForm (Pi.single (idx r) (1 : R))) * linearForm v := by
      rw [Fin.prod_univ_succAbove _ s, mul_comm]
      simp [w, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [hprod_w, diffOp_mul, mul_apply_eq_comp, ← hg_eq,
      constantCoeff_diffOp_eq_fischerBilin] at hcancel
    exact hcancel
  · rw [polarForm_apply_diffOp, hdiff w, hw, hsum, map_zero, map_zero, mul_zero]

/-- For a degree-`d` homogeneous polynomial `f` (`1 ≤ d`) with `d!` invertible in `R`,
`polarForm d hu f` is slotwise nondegenerate if and only if the partial derivatives
`(pderiv i f)_{i : σ}` are `R`-linearly independent. -/
theorem isNondegenerate_polarForm_iff_linearIndependent_pderiv {σ R : Type*} [CommRing R]
    [Fintype σ] {d : ℕ} (hd : 1 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) :
    (polarForm d hu f).IsNondegenerate ↔ LinearIndependent R (fun i : σ ↦ pderiv i f) := by
  let s₀ : Fin d := ⟨0, hd⟩
  rw [(isSymmetric_polarForm d hu f).isNondegenerate_iff_isSlotNondegenerate s₀,
    MultilinearMap.isSlotNondegenerate_iff, Fintype.linearIndependent_iff]
  refine forall_congr' fun v ↦ ?_
  rw [slotRadical_polarForm hd hu hf s₀ v]
  simp only [smul_eq_C_mul]
  exact ⟨fun h hv i ↦ congrFun (h hv) i, fun h hv ↦ funext (h hv)⟩

/-- **Equivalence of polynomial and multilinear nondegeneracy**: over a field `k` with
`ringChar k = 0 ∨ d < ringChar k`, a homogeneous form `f` of degree `d ≥ 1` is nondegenerate
(`MvPolynomial.IsNondegenerateForm`) if and only if its polar form `polarForm d _ f` is slotwise
nondegenerate (`MultilinearMap.IsNondegenerate`). -/
theorem isNondegenerateForm_iff_polarForm_isNondegenerate {σ k : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] {d : ℕ} (hd : 1 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k)
    {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) :
    f.IsNondegenerateForm ↔
      (polarForm d (isUnit_factorial_iff_ringChar.mpr hchar) f).IsNondegenerate :=
  (isNondegenerateForm_iff_linearIndependent_pderiv hchar hf).trans
    (isNondegenerate_polarForm_iff_linearIndependent_pderiv hd
      (isUnit_factorial_iff_ringChar.mpr hchar) hf).symm

end SlotRadicalAndNondegeneracy

/-! ### 3. Hessian Harrison Center and Canonical `R`-Algebra Equivalence -/

section HarrisonCenter

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private lemma isHomogeneous_pderiv_pderiv {d : ℕ} (hd : 2 ≤ d) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (i j : σ) :
    (pderiv i (pderiv j f)).IsHomogeneous (d - 2) := by
  have h2 : (X i * X j : MvPolynomial σ R).IsHomogeneous 2 := by
    simpa only [one_add_one_eq_two] using (isHomogeneous_X R i).mul (isHomogeneous_X R j)
  have hdiff : diffOp (X i * X j) f = pderiv i (pderiv j f) := by
    simp [diffOp_mul]
  exact hdiff ▸ isHomogeneous_diffOp h2 hf hd

omit [Fintype σ] in
private lemma multilinear_eq_of_basis [Finite σ] {d : ℕ}
    {M₁ M₂ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (σ → R)) R}
    (h : ∀ idx : Fin d → σ,
      M₁ (fun s ↦ Pi.single (idx s) (1 : R)) = M₂ (fun s ↦ Pi.single (idx s) (1 : R))) :
    M₁ = M₂ := by
  cases nonempty_fintype σ
  have hsum (M : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (σ → R)) R) (v : Fin d → (σ → R)) :
      M v = ∑ idx : Fin d → σ,
        (∏ s : Fin d, v s (idx s)) • M (fun s ↦ Pi.single (idx s) (1 : R)) := by
    have hv : v = fun s ↦ ∑ i : σ, v s i • Pi.single i (1 : R) := by
      ext s j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [MultilinearMap.map_smul_univ, RingHom.id_apply]
  ext v
  rw [hsum M₁ v, hsum M₂ v]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [h idx]

private lemma diffOp_linearForm_mulVecLin_mul_X (A : Matrix σ σ R) (i j : σ)
    (f : MvPolynomial σ R) :
    diffOp (linearForm (Matrix.mulVecLin A (Pi.single i (1 : R))) * X j) f =
      (A.transpose.map (C : R →+* MvPolynomial σ R) * TauCeti.hessian pderiv f) i j := by
  have hcol : Matrix.mulVecLin A (Pi.single i (1 : R)) = fun k ↦ A k i := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, linearForm_def, Finset.sum_mul, map_sum, LinearMap.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, diffOp_mul, mul_apply_eq_comp, diffOp_C, LinearMap.smul_apply,
    one_apply_eq_self, diffOp_mul, mul_apply_eq_comp, diffOp_X, diffOp_X,
    Derivation.coeFn_coe, Derivation.coeFn_coe, smul_eq_C_mul, Matrix.map_apply,
    Matrix.transpose_apply, TauCeti.hessian_apply]

private lemma diffOp_X_mul_linearForm_mulVecLin (A : Matrix σ σ R) (i j : σ)
    (f : MvPolynomial σ R) :
    diffOp (X i * linearForm (Matrix.mulVecLin A (Pi.single j (1 : R)))) f =
      (TauCeti.hessian pderiv f * A.map (C : R →+* MvPolynomial σ R)) i j := by
  have hcol : Matrix.mulVecLin A (Pi.single j (1 : R)) = fun k ↦ A k j := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, linearForm_def, Finset.mul_sum, map_sum, LinearMap.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (X i) (C (A k j)), mul_assoc, diffOp_mul, mul_apply_eq_comp,
    diffOp_C, LinearMap.smul_apply, one_apply_eq_self, diffOp_mul, mul_apply_eq_comp,
    diffOp_X, diffOp_X, Derivation.coeFn_coe, Derivation.coeFn_coe, smul_eq_C_mul,
    Matrix.map_apply, TauCeti.hessian_apply, mul_comm]

omit [DecidableEq σ] in
/-- **Matrix-vs-multilinear characterization**: for a homogeneous degree-`d` polynomial `f`
(`3 ≤ d`, `d!` a unit in `R`), a matrix `A` satisfies `H(f) * A.map C = Aᵀ.map C * H(f)` if and
only if `Matrix.mulVecLin A` lies in the multilinear Harrison center of `polarForm d hu f`. -/
theorem mem_harrisonCenter_polarForm_iff {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (A : Matrix σ σ R) :
    TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f ↔
      Matrix.mulVecLin A ∈ (polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f) := by
  classical
  let s₀ : Fin d := ⟨0, by omega⟩
  let s₁ : Fin d := ⟨1, by omega⟩
  have hs₀₁ : s₀ ≠ s₁ := by simp [s₀, s₁]
  let Θ := polarForm d hu f
  let M₀ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (σ → R)) R :=
    Θ.compLinearMap (fun s ↦ if s = s₀ then Matrix.mulVecLin A else LinearMap.id)
  let M₁ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (σ → R)) R :=
    Θ.compLinearMap (fun s ↦ if s = s₁ then Matrix.mulVecLin A else LinearMap.id)
  have hM₀ (v : Fin d → (σ → R)) :
      M₀ v = Θ (Function.update v s₀ (Matrix.mulVecLin A (v s₀))) := by
    refine congrArg Θ (funext fun s ↦ ?_)
    by_cases hs : s = s₀ <;> simp [hs]
  have hM₁ (v : Fin d → (σ → R)) :
      M₁ v = Θ (Function.update v s₁ (Matrix.mulVecLin A (v s₁))) := by
    refine congrArg Θ (funext fun s ↦ ?_)
    by_cases hs : s = s₁ <;> simp [hs]
  have hmem_iff : Matrix.mulVecLin A ∈ Θ.harrisonCenter hd (isSymmetric_polarForm d hu f) ↔
      M₀ = M₁ := by
    rw [MultilinearMap.mem_harrisonCenter_iff, MultilinearMap.ext_iff]
    refine forall_congr' fun v ↦ ?_
    rw [hM₀, hM₁]
  rw [hmem_iff]
  have hbasis_iff :
      M₀ = M₁ ↔ ∀ idx : Fin d → σ,
        M₀ (fun s ↦ Pi.single (idx s) (1 : R)) = M₁ (fun s ↦ Pi.single (idx s) (1 : R)) :=
    ⟨fun h idx ↦ by rw [h], multilinear_eq_of_basis⟩
  rw [hbasis_iff]
  let rest : Finset (Fin d) := (Finset.univ.erase s₀).erase s₁
  have hs₁_erase : s₁ ∈ Finset.univ.erase s₀ :=
    Finset.mem_erase.mpr ⟨hs₀₁.symm, Finset.mem_univ _⟩
  have hs₀_rest : s₀ ∉ rest :=
    fun h ↦ Finset.notMem_erase s₀ Finset.univ (Finset.mem_of_mem_erase h)
  have hs₁_rest : s₁ ∉ rest := Finset.notMem_erase s₁ _
  have hcard_rest : rest.card = d - 2 := by
    rw [Finset.card_erase_of_mem hs₁_erase, Finset.card_erase_of_mem (Finset.mem_univ s₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have heval_M₀ (idx : Fin d → σ) :
      M₀ (fun s ↦ Pi.single (idx s) (1 : R)) =
        ((hu.unit⁻¹ : Rˣ) : R) * fischerBilin σ R (∏ s ∈ rest, X (idx s))
          ((A.transpose.map (C : R →+* MvPolynomial σ R) * TauCeti.hessian pderiv f)
            (idx s₀) (idx s₁)) := by
    have hprod :
        (∏ s : Fin d, linearForm ((if s = s₀ then Matrix.mulVecLin A else LinearMap.id)
            (Pi.single (idx s) (1 : R)))) =
          (∏ s ∈ rest, X (idx s)) *
            (linearForm (Matrix.mulVecLin A (Pi.single (idx s₀) (1 : R))) * X (idx s₁)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase (Finset.univ.erase s₀) _ hs₁_erase]
      simp only [↓reduceIte, hs₀₁.symm, LinearMap.id_apply, linearForm_single]
      have hrest :
          (∏ s ∈ rest, linearForm ((if s = s₀ then Matrix.mulVecLin A else LinearMap.id)
              (Pi.single (idx s) (1 : R)))) = ∏ s ∈ rest, X (idx s) := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hne0 : s ≠ s₀ := fun h ↦ hs₀_rest (h ▸ hs)
        simp [hne0]
      rw [hrest]
      ring
    simp only [M₀, MultilinearMap.compLinearMap_apply, Θ, polarForm_apply_diffOp]
    rw [hprod, diffOp_mul, mul_apply_eq_comp, diffOp_linearForm_mulVecLin_mul_X,
      constantCoeff_diffOp_eq_fischerBilin]
  have heval_M₁ (idx : Fin d → σ) :
      M₁ (fun s ↦ Pi.single (idx s) (1 : R)) =
        ((hu.unit⁻¹ : Rˣ) : R) * fischerBilin σ R (∏ s ∈ rest, X (idx s))
          ((TauCeti.hessian pderiv f * A.map (C : R →+* MvPolynomial σ R))
            (idx s₀) (idx s₁)) := by
    have hprod :
        (∏ s : Fin d, linearForm ((if s = s₁ then Matrix.mulVecLin A else LinearMap.id)
            (Pi.single (idx s) (1 : R)))) =
          (∏ s ∈ rest, X (idx s)) *
            (X (idx s₀) * linearForm (Matrix.mulVecLin A (Pi.single (idx s₁) (1 : R)))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase (Finset.univ.erase s₀) _ hs₁_erase]
      simp only [hs₀₁, ↓reduceIte, LinearMap.id_apply, linearForm_single]
      have hrest :
          (∏ s ∈ rest, linearForm ((if s = s₁ then Matrix.mulVecLin A else LinearMap.id)
              (Pi.single (idx s) (1 : R)))) = ∏ s ∈ rest, X (idx s) := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        have hne1 : s ≠ s₁ := fun h ↦ hs₁_rest (h ▸ hs)
        simp [hne1]
      rw [hrest]
      ring
    simp only [M₁, MultilinearMap.compLinearMap_apply, Θ, polarForm_apply_diffOp]
    rw [hprod, diffOp_mul, mul_apply_eq_comp, diffOp_X_mul_linearForm_mulVecLin,
      constantCoeff_diffOp_eq_fischerBilin]
  simp_rw [heval_M₀, heval_M₁, Units.mul_right_inj (hu.unit⁻¹)]
  refine ⟨fun h idx ↦ by rw [h], fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  let e : rest ≃ Fin (d - 2) := Fintype.equivFinOfCardEq (by simp [hcard_rest])
  have hd2 : 2 ≤ d := by omega
  have hhom_lhs :
      ((TauCeti.hessian pderiv f * A.map (C : R →+* MvPolynomial σ R) :
        Matrix σ σ (MvPolynomial σ R)) i j).IsHomogeneous (d - 2) := by
    rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    simpa only [TauCeti.hessian_apply, Matrix.map_apply, add_zero] using
      (isHomogeneous_pderiv_pderiv hd2 hf i k).mul (isHomogeneous_C σ (A k j))
  have hhom_rhs :
      ((A.transpose.map (C : R →+* MvPolynomial σ R) * TauCeti.hessian pderiv f :
        Matrix σ σ (MvPolynomial σ R)) i j).IsHomogeneous (d - 2) := by
    rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    simpa only [Matrix.map_apply, Matrix.transpose_apply, TauCeti.hessian_apply, zero_add] using
      (isHomogeneous_C σ (A k i)).mul (isHomogeneous_pderiv_pderiv hd2 hf k j)
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_fischerBilin_prod_single (m := d - 2)
    (isUnit_factorial_le (by omega) hu) (hhom_lhs.sub hhom_rhs) fun idx' ↦ ?_
  let idx : Fin d → σ := fun s ↦
    if hs0 : s = s₀ then i
    else if hs1 : s = s₁ then j
    else idx' (e ⟨s, Finset.mem_erase.mpr ⟨hs1, Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩⟩⟩)
  have hidx_s0 : idx s₀ = i := by simp [idx]
  have hidx_s1 : idx s₁ = j := by simp [idx, hs₀₁.symm]
  have hprod_idx : (∏ r : Fin (d - 2), linearForm (Pi.single (idx' r) (1 : R))) =
      ∏ s ∈ rest, X (idx s) := by
    simp_rw [linearForm_single]
    symm
    rw [← Finset.prod_coe_sort rest]
    refine Fintype.prod_equiv e (fun s : rest ↦ (X (idx s.val) : MvPolynomial σ R))
      (fun r ↦ X (idx' r)) fun s ↦ ?_
    have hs0 : s.val ≠ s₀ := fun h ↦ hs₀_rest (h ▸ s.property)
    have hs1 : s.val ≠ s₁ := fun h ↦ hs₁_rest (h ▸ s.property)
    simp [idx, hs0, hs1]
  have heq := (h idx).symm
  rw [hidx_s0, hidx_s1, ← hprod_idx] at heq
  rw [map_sub, heq, sub_self]

/-- The **Hessian Harrison center** `Z(f)` of a degree-`d` homogeneous polynomial `f` (`3 ≤ d`,
`d!` a unit in `R`), defined as the `R`-subalgebra of `Matrix σ σ R` consisting of matrices `A`
satisfying `TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f`. -/
noncomputable def harrisonCenter {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) : Subalgebra R (Matrix σ σ R) where
  carrier := {A : Matrix σ σ R |
    TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f}
  mul_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq, mem_harrisonCenter_polarForm_iff hd hu hf] at hA hB ⊢
    rw [Matrix.mulVecLin_mul, ← Module.End.mul_eq_comp]
    exact ((polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)).mul_mem hA hB
  one_mem' := by
    rw [Set.mem_ofPred_eq, mem_harrisonCenter_polarForm_iff hd hu hf, Matrix.mulVecLin_one,
      ← Module.End.one_eq_id]
    exact ((polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)).one_mem
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq, mem_harrisonCenter_polarForm_iff hd hu hf] at hA hB ⊢
    rw [Matrix.mulVecLin_add]
    exact ((polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)).add_mem hA hB
  zero_mem' := by
    rw [Set.mem_ofPred_eq, mem_harrisonCenter_polarForm_iff hd hu hf, Matrix.mulVecLin_zero]
    exact ((polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)).zero_mem
  algebraMap_mem' r := by
    rw [Set.mem_ofPred_eq, mem_harrisonCenter_polarForm_iff hd hu hf]
    have hmap : Matrix.mulVecLin (algebraMap R (Matrix σ σ R) r) =
        algebraMap R (Module.End R (σ → R)) r := by
      ext v i
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hmap]
    exact ((polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)).algebraMap_mem r

/-- Underlying carrier characterization of `MvPolynomial.harrisonCenter`. -/
theorem harrisonCenter_def {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) :
    (harrisonCenter hd hu hf : Set (Matrix σ σ R)) =
      {A : Matrix σ σ R |
        TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f} := rfl

/-- Membership criterion for `MvPolynomial.harrisonCenter`. -/
@[simp, grind =]
theorem mem_harrisonCenter_iff {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) {A : Matrix σ σ R} :
    A ∈ harrisonCenter hd hu hf ↔
      TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f := Iff.rfl

/-- Canonical `R`-algebra isomorphism `Z(f) ≃ₐ[R] Z(σ → R, Θ_f)` sending `A` to
`Matrix.mulVecLin A`. -/
noncomputable def harrisonCenterAlgEquiv {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) :
    harrisonCenter hd hu hf ≃ₐ[R]
      (polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f) where
  toFun A :=
    ⟨Matrix.mulVecLin A.val, (mem_harrisonCenter_polarForm_iff hd hu hf A.val).mp A.property⟩
  invFun φ := ⟨LinearMap.toMatrix' φ.val,
    (mem_harrisonCenter_polarForm_iff hd hu hf (LinearMap.toMatrix' φ.val)).mpr (by simp)⟩
  left_inv A := Subtype.ext (Matrix.toMatrix'_mulVecLin A.val)
  right_inv φ := Subtype.ext (LinearMap.mulVecLin_toMatrix' φ.val)
  map_mul' A B := Subtype.ext (Matrix.mulVecLin_mul A.val B.val)
  map_add' A B := Subtype.ext (Matrix.mulVecLin_add A.val B.val)
  map_smul' r A := Subtype.ext (by ext v i; simp)

/-- Underlying linear endomorphism of `MvPolynomial.harrisonCenterAlgEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterAlgEquiv_apply {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R))
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (A : harrisonCenter hd hu hf) :
    ((harrisonCenterAlgEquiv hd hu hf A :
      (polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)) :
        Module.End R (σ → R)) = Matrix.mulVecLin A.val := rfl

/-- Underlying matrix of the inverse of `MvPolynomial.harrisonCenterAlgEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterAlgEquiv_symm_apply {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d)
    (φ : (polarForm d hu f).harrisonCenter hd (isSymmetric_polarForm d hu f)) :
    (((harrisonCenterAlgEquiv hd hu hf).symm φ : harrisonCenter hd hu hf) : Matrix σ σ R) =
      LinearMap.toMatrix' φ.val := rfl

/-- Conjugating a matrix `A` by `P : Matrix.GeneralLinearGroup σ R` preserves and reflects the
Hessian commutation relation under `linearSubst P.1`. -/
theorem hessian_pderiv_linearSubst_mul_eq_iff (P : Matrix.GeneralLinearGroup σ R)
    (f : MvPolynomial σ R) (A : Matrix σ σ R) :
    TauCeti.hessian pderiv (linearSubst P.val f) * ((P⁻¹).val * A * P.val).map C =
        ((P⁻¹).val * A * P.val).transpose.map C * TauCeti.hessian pderiv (linearSubst P.val f) ↔
      TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f := by
  let H := TauCeti.hessian pderiv f
  let PC : Matrix σ σ (MvPolynomial σ R) := P.val.map C
  let PinvC : Matrix σ σ (MvPolynomial σ R) := (P⁻¹).val.map C
  let PTC : Matrix σ σ (MvPolynomial σ R) := P.val.transpose.map C
  let PinvTC : Matrix σ σ (MvPolynomial σ R) := (P⁻¹).val.transpose.map C
  have hPC_mul : PC * PinvC = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one C (map_zero C) (map_one C)]
  have hPinvC_mul : PinvC * PC = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one C (map_zero C) (map_one C)]
  have hPTC_mul : PTC * PinvTC = 1 := by
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
      Matrix.map_one C (map_zero C) (map_one C)]
  have hPinvTC_mul : PinvTC * PTC = 1 := by
    rw [← Matrix.map_mul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.map_one C (map_zero C) (map_one C)]
  have hsub_C (M : Matrix σ σ R) : (M.map C).map (linearSubst P.val) = M.map C := by
    ext i j
    simp
  have hmul_lhs : H.map (linearSubst P.val) * A.map C = (H * A.map C).map (linearSubst P.val) := by
    rw [Matrix.map_mul, hsub_C A]
  have hmul_rhs :
      A.transpose.map C * H.map (linearSubst P.val) =
        (A.transpose.map C * H).map (linearSubst P.val) := by
    rw [Matrix.map_mul, hsub_C A.transpose]
  have hlhs :
      TauCeti.hessian pderiv (linearSubst P.val f) * ((P⁻¹).val * A * P.val).map C =
        PTC * (((H * A.map C).map (linearSubst P.val)) * PC) := by
    rw [hessian_pderiv_linearSubst, Matrix.map_mul, Matrix.map_mul]
    change (PTC * H.map (linearSubst P.val) * PC) * (PinvC * A.map C * PC) = _
    rw [Matrix.mul_assoc (PTC * H.map (linearSubst P.val)) PC,
      Matrix.mul_assoc PinvC (A.map C) PC,
      ← Matrix.mul_assoc PC PinvC, hPC_mul, Matrix.one_mul,
      Matrix.mul_assoc PTC (H.map (linearSubst P.val)) (A.map C * PC),
      ← Matrix.mul_assoc (H.map (linearSubst P.val)), hmul_lhs]
  have hrhs :
      ((P⁻¹).val * A * P.val).transpose.map C * TauCeti.hessian pderiv (linearSubst P.val f) =
        PTC * (((A.transpose.map C * H).map (linearSubst P.val)) * PC) := by
    rw [hessian_pderiv_linearSubst, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.map_mul, Matrix.map_mul]
    change (PTC * (A.transpose.map C * PinvTC)) * (PTC * H.map (linearSubst P.val) * PC) = _
    rw [Matrix.mul_assoc PTC (A.transpose.map C * PinvTC),
      Matrix.mul_assoc (A.transpose.map C) PinvTC,
      Matrix.mul_assoc PTC (H.map (linearSubst P.val)) PC,
      ← Matrix.mul_assoc PinvTC PTC, hPinvTC_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (A.transpose.map C) (H.map (linearSubst P.val)) PC, hmul_rhs]
  rw [hlhs, hrhs]
  constructor
  · intro heq
    have h1 := congrArg (fun M ↦ PinvTC * M * PinvC) heq
    let M₁ := (H * A.map C).map (linearSubst P.val)
    let M₂ := (A.transpose.map C * H).map (linearSubst P.val)
    have h2 : M₁ = M₂ := by
      calc M₁ = (PinvTC * PTC) * (M₁ * (PC * PinvC)) := by
                rw [hPinvTC_mul, hPC_mul, Matrix.one_mul, Matrix.mul_one]
        _ = PinvTC * (PTC * (M₁ * PC)) * PinvC := by simp only [Matrix.mul_assoc]
        _ = PinvTC * (PTC * (M₂ * PC)) * PinvC := h1
        _ = (PinvTC * PTC) * (M₂ * (PC * PinvC)) := by simp only [Matrix.mul_assoc]
        _ = M₂ := by rw [hPinvTC_mul, hPC_mul, Matrix.one_mul, Matrix.mul_one]
    refine Matrix.ext fun i j ↦ (linearSubstGLEquiv P).injective ?_
    simpa only [M₁, M₂, Matrix.map_apply, linearSubstGLEquiv_apply] using
      congrArg (fun M : Matrix σ σ (MvPolynomial σ R) ↦ M i j) h2
  · intro heq
    rw [heq]

/-- Conjugation by `P : Matrix.GeneralLinearGroup σ R` induces an `R`-algebra isomorphism
`harrisonCenter hd hu hf ≃ₐ[R] harrisonCenter hd hu (hf.linearSubst P.1)` sending
`A ↦ (P⁻¹).1 * A * P.1`. -/
noncomputable def harrisonCenterLinearSubstGLEquiv {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) (P : Matrix.GeneralLinearGroup σ R) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) :
    harrisonCenter hd hu hf ≃ₐ[R] harrisonCenter hd hu (hf.linearSubst P.val) where
  toFun A := ⟨(P⁻¹).val * A.val * P.val, by
    rw [mem_harrisonCenter_iff, hessian_pderiv_linearSubst_mul_eq_iff]
    exact A.property⟩
  invFun B := ⟨P.val * B.val * (P⁻¹).val, by
    rw [mem_harrisonCenter_iff]
    have hB := B.property
    rw [mem_harrisonCenter_iff] at hB
    have hback := (hessian_pderiv_linearSubst_mul_eq_iff P f (P.val * B.val * (P⁻¹).val)).mp
    have hconj : (P⁻¹).val * (P.val * B.val * (P⁻¹).val) * P.val = B.val := by
      calc (P⁻¹).val * (P.val * B.val * (P⁻¹).val) * P.val
          = ((P⁻¹).val * P.val) * B.val * ((P⁻¹).val * P.val) := by simp only [Matrix.mul_assoc]
        _ = B.val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
            Matrix.mul_one]
    rw [hconj] at hback
    exact hback hB⟩
  left_inv A := Subtype.ext <| by
    calc P.val * ((P⁻¹).val * A.val * P.val) * (P⁻¹).val
        = (P.val * (P⁻¹).val) * A.val * (P.val * (P⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = A.val := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul,
          Matrix.mul_one]
  right_inv B := Subtype.ext <| by
    calc (P⁻¹).val * (P.val * B.val * (P⁻¹).val) * P.val
        = ((P⁻¹).val * P.val) * B.val * ((P⁻¹).val * P.val) := by simp only [Matrix.mul_assoc]
      _ = B.val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
          Matrix.mul_one]
  map_mul' A B := Subtype.ext <| by
    calc (P⁻¹).val * (A.val * B.val) * P.val
        = (P⁻¹).val * (A.val * (1 * B.val)) * P.val := by rw [Matrix.one_mul]
      _ = (P⁻¹).val * (A.val * ((P.val * (P⁻¹).val) * B.val)) * P.val := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = ((P⁻¹).val * A.val * P.val) * ((P⁻¹).val * B.val * P.val) := by
          simp only [Matrix.mul_assoc]
  map_add' A B := Subtype.ext <| by
    simp only [Subalgebra.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := Subtype.ext <| by
    simp only [Subalgebra.coe_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Underlying matrix of `MvPolynomial.harrisonCenterLinearSubstGLEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterLinearSubstGLEquiv_apply {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) (P : Matrix.GeneralLinearGroup σ R) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (A : harrisonCenter hd hu hf) :
    ((harrisonCenterLinearSubstGLEquiv hd hu P hf A :
      harrisonCenter hd hu (hf.linearSubst P.val)) : Matrix σ σ R) =
          (P⁻¹).val * A.val * P.val := rfl

/-- Underlying matrix of the inverse of `MvPolynomial.harrisonCenterLinearSubstGLEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterLinearSubstGLEquiv_symm_apply {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) (P : Matrix.GeneralLinearGroup σ R) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (B : harrisonCenter hd hu (hf.linearSubst P.val)) :
    (((harrisonCenterLinearSubstGLEquiv hd hu P hf).symm B :
      harrisonCenter hd hu hf) : Matrix σ σ R) = P.val * B.val * (P⁻¹).val := rfl

omit [DecidableEq σ] in
private lemma hessian_pderiv_rename_equiv_mul_eq_iff {τ : Type*} [Fintype τ]
    (e : σ ≃ τ) (f : MvPolynomial σ R) (A : Matrix σ σ R) :
    TauCeti.hessian pderiv (rename e f) * (Matrix.reindex e e A).map C =
        (Matrix.reindex e e A).transpose.map C * TauCeti.hessian pderiv (rename e f) ↔
      TauCeti.hessian pderiv f * A.map C = A.transpose.map C * TauCeti.hessian pderiv f := by
  have hsub_C (M : Matrix σ σ R) :
      (Matrix.reindex e e M).map C = Matrix.reindex e e ((M.map C).map (rename e)) := by
    ext i j
    simp [Matrix.reindex_apply]
  have hsub_tr_C (M : Matrix σ σ R) :
      (Matrix.reindex e e M).transpose.map C =
        Matrix.reindex e e ((M.transpose.map C).map (rename e)) := by
    ext i j
    simp [Matrix.reindex_apply]
  have hhess : TauCeti.hessian pderiv (rename e f) =
      Matrix.reindex e e ((TauCeti.hessian pderiv f).map (rename e)) :=
    hessian_pderiv_rename_equiv e f
  rw [hhess, hsub_C A, hsub_tr_C A]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.map_mul]
  constructor
  · intro heq
    refine Matrix.ext fun i j ↦ rename_injective e e.injective ?_
    have h1 := congrArg (fun M : Matrix τ τ (MvPolynomial τ R) ↦ M (e i) (e j)) heq
    simpa only [Matrix.submatrix_apply, e.symm_apply_apply, Matrix.map_apply] using h1
  · intro heq
    rw [heq]

/-- Reindexing matrices along a variable equivalence `e : σ ≃ τ` induces an `R`-algebra
isomorphism `harrisonCenter hd hu hf ≃ₐ[R] harrisonCenter hd hu (hf.rename_isHomogeneous)`. -/
noncomputable def harrisonCenterRenameEquiv {τ : Type*} [Fintype τ] [DecidableEq τ] {d : ℕ}
    (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R)) (e : σ ≃ τ) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) :
    harrisonCenter hd hu hf ≃ₐ[R] harrisonCenter hd hu (hf.rename_isHomogeneous (f := e)) where
  toFun A := ⟨Matrix.reindexAlgEquiv R R e A.val, by
    rw [mem_harrisonCenter_iff, Matrix.coe_reindexAlgEquiv,
      hessian_pderiv_rename_equiv_mul_eq_iff]
    exact A.property⟩
  invFun B := ⟨(Matrix.reindexAlgEquiv R R e).symm B.val, by
    rw [mem_harrisonCenter_iff, Matrix.symm_reindexAlgEquiv, Matrix.coe_reindexAlgEquiv]
    have hB := B.property
    rw [mem_harrisonCenter_iff] at hB
    have hback := (hessian_pderiv_rename_equiv_mul_eq_iff e f
      (Matrix.reindex e.symm e.symm B.val)).mp
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix,
      Equiv.symm_comp_self, Matrix.submatrix_id_id] at hback
    exact hback hB⟩
  left_inv A := Subtype.ext ((Matrix.reindexAlgEquiv R R e).left_inv A.val)
  right_inv B := Subtype.ext ((Matrix.reindexAlgEquiv R R e).right_inv B.val)
  map_mul' A B := Subtype.ext (map_mul (Matrix.reindexAlgEquiv R R e) A.val B.val)
  map_add' A B := Subtype.ext (map_add (Matrix.reindexAlgEquiv R R e) A.val B.val)
  map_smul' r A := Subtype.ext (map_smul (Matrix.reindexAlgEquiv R R e) r A.val)

/-- Underlying matrix of `MvPolynomial.harrisonCenterRenameEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterRenameEquiv_apply {τ : Type*} [Fintype τ] [DecidableEq τ] {d : ℕ}
    (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R)) (e : σ ≃ τ) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (A : harrisonCenter hd hu hf) :
    ((harrisonCenterRenameEquiv hd hu e hf A :
      harrisonCenter hd hu (hf.rename_isHomogeneous (f := e))) : Matrix τ τ R) =
      Matrix.reindex e e A.val := rfl

/-- Underlying matrix of the inverse of `MvPolynomial.harrisonCenterRenameEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterRenameEquiv_symm_apply {τ : Type*} [Fintype τ] [DecidableEq τ]
    {d : ℕ} (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R)) (e : σ ≃ τ) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (B : harrisonCenter hd hu (hf.rename_isHomogeneous (f := e))) :
    (((harrisonCenterRenameEquiv hd hu e hf).symm B :
      harrisonCenter hd hu hf) : Matrix σ σ R) = Matrix.reindex e.symm e.symm B.val := rfl

/-- Over any commutative ring `R`, `MvPolynomial.harrisonCenter` is commutative whenever
`polarForm d hu f` is slotwise nondegenerate. -/
theorem mul_comm_harrisonCenter_of_isNondegenerate {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d)
    (hnd : (polarForm d hu f).IsNondegenerate) (a b : harrisonCenter hd hu hf) :
    a * b = b * a := by
  apply (harrisonCenterAlgEquiv hd hu hf).injective
  rw [map_mul, map_mul]
  exact MultilinearMap.mul_comm_of_isNondegenerate hnd _ _

end HarrisonCenter

section HarrisonCenterField

variable {σ k : Type*} [Field k] [Fintype σ] [DecidableEq σ]

/-- **Commutativity of the Hessian Harrison center**: over a field `k` with
`ringChar k = 0 ∨ d < ringChar k`, `MvPolynomial.harrisonCenter` of a nondegenerate homogeneous
form `f` of degree `d ≥ 3` is commutative. -/
theorem mul_comm_harrisonCenter {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm)
    (a b : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) :
    a * b = b * a :=
  mul_comm_harrisonCenter_of_isNondegenerate hd (isUnit_factorial_iff_ringChar.mpr hchar) hf
    ((isNondegenerateForm_iff_polarForm_isNondegenerate (by omega) hchar hf).mp hnd) a b

/-- Canonical `CommRing` instance on `MvPolynomial.harrisonCenter` for a nondegenerate
homogeneous form over a field `k` (`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`). -/
@[instance_reducible]
noncomputable def harrisonCenterCommRing {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm) :
    CommRing (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf) :=
  { (inferInstance : Ring (harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf)) with
    mul_comm := mul_comm_harrisonCenter hd hchar hf hnd }

end HarrisonCenterField

/-! ### 4. Diagonal Form Harrison Center -/

section DiagonalCenter

/-- Any diagonal polynomial `∑ i, C (c i) * X i ^ d` is homogeneous of degree `d`. -/
theorem isHomogeneous_sum_C_mul_X_pow {σ R : Type*} [CommSemiring R] [Fintype σ] (d : ℕ)
    (c : σ → R) : (∑ i : σ, C (c i) * X i ^ d).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X_pow (c i) i d

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

private lemma hessian_pderiv_sum_C_mul_X_pow {d : ℕ} (hd : 2 ≤ d) (c : σ → R) :
    TauCeti.hessian pderiv (∑ k : σ, C (c k) * X k ^ d) =
      Matrix.diagonal (fun i ↦ C (c i * ((d * (d - 1) : ℕ) : R)) * X i ^ (d - 2)) := by
  have hp1 (j : σ) : pderiv j (∑ k : σ, C (c k) * X k ^ d) =
      C (c j * (d : R)) * X j ^ (d - 1) := by
    rw [map_sum, Finset.sum_eq_single j]
    · rw [pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← C_eq_natCast, ← mul_assoc,
        ← map_mul]
    · intro k _ hkj
      rw [pderiv_C_mul, pderiv_pow, pderiv_X_of_ne hkj, mul_zero, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  ext i j
  rw [TauCeti.hessian_apply, hp1 j]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one,
      ← C_eq_natCast, ← mul_assoc, ← map_mul, Nat.cast_mul, mul_assoc,
      show d - 1 - 1 = d - 2 from by omega]
  · rw [Matrix.diagonal_apply_ne _ hij, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hij),
      mul_zero, mul_zero]

/-- For a diagonal form `∑ k, C (c k) * X k ^ d` (`3 ≤ d`, `d!` and every `c i` units in `R`),
every matrix in `harrisonCenter` has vanishing off-diagonal entries. -/
theorem eq_zero_of_ne_of_mem_harrisonCenter_sum_C_mul_X_pow {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) {c : σ → R} (hc : ∀ i, IsUnit (c i))
    {A : Matrix σ σ R}
    (hA : A ∈ harrisonCenter hd hu (isHomogeneous_sum_C_mul_X_pow d c)) {i j : σ}
    (hij : i ≠ j) : A i j = 0 := by
  rw [mem_harrisonCenter_iff, hessian_pderiv_sum_C_mul_X_pow (by omega) c] at hA
  have hij_eq := congrArg (fun M : Matrix σ σ (MvPolynomial σ R) ↦ M i j) hA
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
    Matrix.transpose_apply] at hij_eq
  have hcoeff := congrArg (fun p : MvPolynomial σ R ↦ p.coeff (Finsupp.single i (d - 2))) hij_eq
  have hsingle_ne : Finsupp.single i (d - 2) ≠ Finsupp.single j (d - 2) := fun heq ↦
    hij ((Finsupp.single_left_inj (by omega : d - 2 ≠ 0)).mp heq)
  have hlhs :
      (C (c i * ((d * (d - 1) : ℕ) : R)) * X i ^ (d - 2) * C (A i j)).coeff
          (Finsupp.single i (d - 2)) =
        c i * ((d * (d - 1) : ℕ) : R) * A i j := by
    rw [mul_assoc, mul_comm (X i ^ (d - 2)), ← mul_assoc, ← map_mul, X_pow_eq_monomial,
      C_mul_monomial, mul_one, coeff_monomial, ite_eq_left rfl]
  have hrhs :
      (C (A j i) * (C (c j * ((d * (d - 1) : ℕ) : R)) * X j ^ (d - 2))).coeff
          (Finsupp.single i (d - 2)) = 0 := by
    rw [← mul_assoc, ← map_mul, X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial,
      ite_eq_right hsingle_ne]
  rw [hlhs, hrhs] at hcoeff
  have hd_dvd : d * (d - 1) ∣ d.factorial := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    refine ⟨m.factorial, ?_⟩
    rw [show m + 2 - 1 = m + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hdd1 : IsUnit ((d * (d - 1) : ℕ) : R) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hd_dvd) hu
  exact ((hc i).mul hdd1).mul_right_eq_zero.mp hcoeff

/-- Every diagonal matrix lies in `harrisonCenter` of any diagonal form
`∑ k, C (c k) * X k ^ d`. -/
theorem diagonal_mem_harrisonCenter_sum_C_mul_X_pow {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) (c : σ → R) (v : σ → R) :
    Matrix.diagonal v ∈ harrisonCenter hd hu (isHomogeneous_sum_C_mul_X_pow d c) := by
  rw [mem_harrisonCenter_iff, hessian_pderiv_sum_C_mul_X_pow (by omega) c]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.transpose_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm, mul_comm]

/-- Over a commutative ring `R`, when `d!` (`3 ≤ d`) and every `c i` are units in `R`, the
Hessian Harrison center of `∑ i, C (c i) * X i ^ d` is canonically `R`-algebra isomorphic to
`σ → R` via `A ↦ Matrix.diag A.1`. -/
noncomputable def harrisonCenterDiagonalAlgEquivOfIsUnit {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) {c : σ → R} (hc : ∀ i, IsUnit (c i)) :
    harrisonCenter hd hu (isHomogeneous_sum_C_mul_X_pow d c) ≃ₐ[R] (σ → R) where
  toFun A := Matrix.diag A.val
  invFun v := ⟨Matrix.diagonal v, diagonal_mem_harrisonCenter_sum_C_mul_X_pow hd hu c v⟩
  left_inv A := Subtype.ext <| Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.diagonal_apply_ne _ hij,
        eq_zero_of_ne_of_mem_harrisonCenter_sum_C_mul_X_pow hd hu hc A.property hij]
  right_inv v := Matrix.diag_diagonal v
  map_mul' A B := funext fun i ↦ by
    simp only [Matrix.diag_apply, Subalgebra.coe_mul, Matrix.mul_apply, Pi.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    rw [eq_zero_of_ne_of_mem_harrisonCenter_sum_C_mul_X_pow hd hu hc A.property hki.symm, zero_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over a field `k` (`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`), the Hessian Harrison center of
a diagonal form `∑ i, C (c i) * X i ^ d` with `∀ i, c i ≠ 0` is canonically `k`-algebra
isomorphic to `σ → k` via `A ↦ Matrix.diag A.1` and `v ↦ Matrix.diagonal v`. -/
noncomputable def harrisonCenterDiagonalAlgEquiv {k : Type*} [Field k] {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {c : σ → k} (hc : ∀ i, c i ≠ 0) :
    harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sum_C_mul_X_pow d c) ≃ₐ[k] (σ → k) :=
  harrisonCenterDiagonalAlgEquivOfIsUnit hd (isUnit_factorial_iff_ringChar.mpr hchar)
    fun i ↦ (hc i).isUnit

/-- Forward evaluation of `MvPolynomial.harrisonCenterDiagonalAlgEquiv` extracts `Matrix.diag`. -/
@[simp, grind =]
theorem harrisonCenterDiagonalAlgEquiv_apply {k : Type*} [Field k] {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {c : σ → k} (hc : ∀ i, c i ≠ 0)
    (A : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar)
      (isHomogeneous_sum_C_mul_X_pow d c)) :
    harrisonCenterDiagonalAlgEquiv hd hchar hc A = Matrix.diag A.val := rfl

/-- Underlying matrix of the inverse of `MvPolynomial.harrisonCenterDiagonalAlgEquiv`. -/
@[simp, grind =]
theorem coe_harrisonCenterDiagonalAlgEquiv_symm_apply {k : Type*} [Field k] {d : ℕ}
    (hd : 3 ≤ d) (hchar : ringChar k = 0 ∨ d < ringChar k) {c : σ → k} (hc : ∀ i, c i ≠ 0)
    (v : σ → k) :
    (((harrisonCenterDiagonalAlgEquiv hd hchar hc).symm v :
      harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar)
        (isHomogeneous_sum_C_mul_X_pow d c)) : Matrix σ σ k) = Matrix.diagonal v := rfl

end DiagonalCenter

/-! ### 5. Idempotent Substitution Collapse -/

section IdempotentCollapse

variable {σ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private lemma linearSubst_zero_of_isHomogeneous {d : ℕ} (hd : 1 ≤ d) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) : linearSubst (0 : Matrix σ σ R) f = 0 := by
  rw [linearSubst_zero]
  change C (constantCoeff f) = 0
  rw [hf.constantCoeff_eq_zero (by omega), map_zero]

/-- **Idempotent diagonal collapse for polar forms**: for any idempotent `E` in
`harrisonCenter hd hu hf`, `polarForm d hu (linearSubst E.1 f)` evaluates on `v : Fin d → (σ → R)`
as `polarForm d hu f (Function.update v 0 (Matrix.mulVecLin E.1 (v 0)))`. -/
theorem polarForm_linearSubst_idempotent_eq_update {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d)
    {E : harrisonCenter hd hu hf} (hE : IsIdempotentElem E) (v : Fin d → (σ → R)) :
    polarForm d hu (linearSubst E.val f) v =
      polarForm d hu f
        (Function.update v ⟨0, by omega⟩ (Matrix.mulVecLin E.val (v ⟨0, by omega⟩))) := by
  rw [polarForm_linearSubst, MultilinearMap.compLinearMap_apply]
  exact MultilinearMap.apply_comp_idempotent_eq_update
    (e := harrisonCenterAlgEquiv hd hu hf E)
    (hE.map (harrisonCenterAlgEquiv hd hu hf).toRingHom) v

/-- Summing `linearSubst (e a).1 f` over a `CompleteOrthogonalIdempotents` family
`e : α → harrisonCenter hd hu hf` recovers `f`. -/
theorem sum_linearSubst_of_completeOrthogonalIdempotents {α : Type*} [Fintype α] {d : ℕ}
    (hd : 3 ≤ d) (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) {e : α → harrisonCenter hd hu hf}
    (he : CompleteOrthogonalIdempotents e) :
    ∑ a : α, linearSubst (e a).val f = f := by
  have hhom : (∑ a : α, linearSubst (e a).val f).IsHomogeneous d :=
    IsHomogeneous.sum _ _ _ fun a _ ↦ hf.linearSubst (e a).val
  refine eq_of_polarForm_eq hu hhom hf ?_
  ext v
  rw [polarForm_sum, sum_apply]
  have hterm : ∀ a : α,
      polarForm d hu (linearSubst (e a).val f) v =
        polarForm d hu f (Function.update v ⟨0, by omega⟩
          (Matrix.mulVecLin (e a).val (v ⟨0, by omega⟩))) :=
    fun a ↦ polarForm_linearSubst_idempotent_eq_update hd hu hf (he.idem a) v
  simp_rw [hterm, ← MultilinearMap.map_update_sum]
  have hsum_id : ∑ a : α, Matrix.mulVecLin (e a).val (v ⟨0, by omega⟩) = v ⟨0, by omega⟩ := by
    have hcomp : ∑ a : α, (e a).val = 1 :=
      (he.map (harrisonCenter hd hu hf).val.toRingHom).complete
    have hlin : (∑ a : α, Matrix.mulVecLin (e a).val) = LinearMap.id := by
      rw [← map_sum (Matrix.mulVecBilin R R), hcomp]
      exact Matrix.mulVecLin_one
    have hpt := LinearMap.congr_fun hlin (v ⟨0, by omega⟩)
    simpa only [LinearMap.sum_apply, LinearMap.id_apply] using hpt
  rw [hsum_id, Function.update_eq_self]

/-- Over a commutative ring `R`, when `(polarForm d hu f).IsNondegenerate`, the assignment
`E ↦ linearSubst E.1 f` is injective on idempotents of `harrisonCenter hd hu hf`. -/
theorem linearSubst_eq_iff_of_isIdempotentElem_of_isNondegenerate {d : ℕ} (hd : 3 ≤ d)
    (hu : IsUnit (d.factorial : R)) {f : MvPolynomial σ R} (hf : f.IsHomogeneous d)
    (hnd : (polarForm d hu f).IsNondegenerate) {E₁ E₂ : harrisonCenter hd hu hf}
    (hE₁ : IsIdempotentElem E₁) (hE₂ : IsIdempotentElem E₂) :
    linearSubst E₁.val f = linearSubst E₂.val f ↔ E₁ = E₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  apply Subtype.ext
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun x ↦ ?_
  have hsub : Matrix.mulVecLin (E₁.val - E₂.val) =
      Matrix.mulVecLin E₁.val - Matrix.mulVecLin E₂.val :=
    map_sub (Matrix.mulVecBilin R R) E₁.val E₂.val
  have hrad :
      Matrix.mulVecLin (E₁.val - E₂.val) x ∈ (polarForm d hu f).slotRadical ⟨0, by omega⟩ := by
    rw [MultilinearMap.mem_slotRadical_iff_update]
    intro w
    let v := Function.update w ⟨0, by omega⟩ x
    have hv0 : v ⟨0, by omega⟩ = x := Function.update_self _ _ _
    have hupd : ∀ y, Function.update w ⟨0, by omega⟩ y = Function.update v ⟨0, by omega⟩ y :=
      fun y ↦ by simp [v]
    have hpol := congrArg (fun g ↦ polarForm d hu g v) h
    rw [polarForm_linearSubst_idempotent_eq_update hd hu hf hE₁ v,
      polarForm_linearSubst_idempotent_eq_update hd hu hf hE₂ v, hv0] at hpol
    rw [hsub, LinearMap.sub_apply, MultilinearMap.map_update_sub, hupd, hupd, hpol, sub_self]
  have hzero := hnd.eq_zero_of_mem_slotRadical hrad
  change Matrix.mulVecLin E₁.val x = Matrix.mulVecLin E₂.val x
  simpa only [hsub, LinearMap.sub_apply, sub_eq_zero] using hzero

/-- Over a field `k` (`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) with `f.IsNondegenerateForm`,
two idempotents `E₁, E₂` in `harrisonCenter` satisfy `linearSubst E₁.1 f = linearSubst E₂.1 f`
if and only if `E₁ = E₂`. -/
theorem linearSubst_eq_iff_of_isIdempotentElem {k : Type*} [Field k] {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm)
    {E₁ E₂ : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf}
    (hE₁ : IsIdempotentElem E₁) (hE₂ : IsIdempotentElem E₂) :
    linearSubst E₁.val f = linearSubst E₂.val f ↔ E₁ = E₂ :=
  linearSubst_eq_iff_of_isIdempotentElem_of_isNondegenerate hd
    (isUnit_factorial_iff_ringChar.mpr hchar) hf
    ((isNondegenerateForm_iff_polarForm_isNondegenerate (by omega) hchar hf).mp hnd) hE₁ hE₂

/-- Over a field `k` (`3 ≤ d`, `ringChar k = 0 ∨ d < ringChar k`) with `f.IsNondegenerateForm`,
an idempotent `E` in `harrisonCenter` satisfies `linearSubst E.1 f = 0` if and only if
`E = 0`. -/
theorem linearSubst_eq_zero_iff_of_isIdempotentElem {k : Type*} [Field k] {d : ℕ} (hd : 3 ≤ d)
    (hchar : ringChar k = 0 ∨ d < ringChar k) {f : MvPolynomial σ k} (hf : f.IsHomogeneous d)
    (hnd : f.IsNondegenerateForm)
    {E : harrisonCenter hd (isUnit_factorial_iff_ringChar.mpr hchar) hf}
    (hE : IsIdempotentElem E) :
    linearSubst E.val f = 0 ↔ E = 0 := by
  have h0 : linearSubst (0 : harrisonCenter hd
      (isUnit_factorial_iff_ringChar.mpr hchar) hf).val f = 0 :=
    linearSubst_zero_of_isHomogeneous (by omega : 1 ≤ d) hf
  simpa only [h0] using linearSubst_eq_iff_of_isIdempotentElem hd hchar hf hnd hE
    IsIdempotentElem.zero

end IdempotentCollapse

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `ℚ[X₀, X₁]` -/

section Witnesses

/-- **Joint non-vacuity witness**: for the diagonal cubic `∑ i : Fin 2, C (1 : ℚ) * X i ^ 3`,
all hypotheses of `harrisonCenter`, `harrisonCenterCommRing`, `harrisonCenterDiagonalAlgEquiv`,
and idempotent collapse are simultaneously satisfied, and the two diagonal idempotents collapse
to `X 0 ^ 3` and `X 1 ^ 3` summing to the form. -/
theorem exists_diagonal_harrisonCenter_witness_fin_two :
    let f : MvPolynomial (Fin 2) ℚ := ∑ i : Fin 2, C (1 : ℚ) * X i ^ 3
    let hchar : ringChar ℚ = 0 ∨ 3 < ringChar ℚ := Or.inl ringChar.eq_zero
    let hf : f.IsHomogeneous 3 := isHomogeneous_sum_C_mul_X_pow 3 (fun _ ↦ (1 : ℚ))
    f.IsNondegenerateForm ∧
      Nonempty (harrisonCenter (by decide) (isUnit_factorial_iff_ringChar.mpr hchar) hf ≃ₐ[ℚ]
        (Fin 2 → ℚ)) ∧
      ∃ e : Fin 2 → harrisonCenter (by decide) (isUnit_factorial_iff_ringChar.mpr hchar) hf,
        CompleteOrthogonalIdempotents e ∧
          linearSubst (e 0).val f = X 0 ^ 3 ∧ linearSubst (e 1).val f = X 1 ^ 3 ∧
          ∑ i : Fin 2, linearSubst (e i).val f = f := by
  intro f hchar hf
  have hc : ∀ i : Fin 2, (1 : ℚ) ≠ 0 := fun _ ↦ one_ne_zero
  have hnd : f.IsNondegenerateForm :=
    isNondegenerateForm_sum_C_mul_X_pow (by decide) hchar hc
  let eqv := harrisonCenterDiagonalAlgEquiv (by decide) hchar hc
  let e : Fin 2 → harrisonCenter (by decide) (isUnit_factorial_iff_ringChar.mpr hchar) hf :=
    fun i ↦ eqv.symm (Pi.single i (1 : ℚ))
  have he : CompleteOrthogonalIdempotents e := by
    have hbase :
        CompleteOrthogonalIdempotents (fun i : Fin 2 ↦ (Pi.single i (1 : ℚ) : Fin 2 → ℚ)) :=
      CompleteOrthogonalIdempotents.single (fun _ : Fin 2 ↦ ℚ)
    exact hbase.map eqv.symm.toRingHom
  have hsub0 : linearSubst (e 0).val f = X 0 ^ 3 := by
    have he0 : (e 0).val = Matrix.diagonal ![1, 0] := by
      simp only [e, eqv, coe_harrisonCenterDiagonalAlgEquiv_symm_apply]
      congr 1; ext i; fin_cases i <;> simp
    rw [he0, linearSubst_diagonal]
    simp [f, Fin.sum_univ_two]
  have hsub1 : linearSubst (e 1).val f = X 1 ^ 3 := by
    have he1 : (e 1).val = Matrix.diagonal ![0, 1] := by
      simp only [e, eqv, coe_harrisonCenterDiagonalAlgEquiv_symm_apply]
      congr 1; ext i; fin_cases i <;> simp
    rw [he1, linearSubst_diagonal]
    simp [f, Fin.sum_univ_two]
  exact ⟨hnd, ⟨eqv⟩, e, he, hsub0, hsub1,
    sum_linearSubst_of_completeOrthogonalIdempotents (by decide)
      (isUnit_factorial_iff_ringChar.mpr hchar) hf he⟩

/-- **Degenerate non-commutativity witness**: for `X 0 ^ 3 : MvPolynomial (Fin 2) ℚ`, the polar
form is degenerate and its Hessian Harrison center is noncommutative. -/
theorem exists_mul_ne_comm_harrisonCenter_X_zero_pow_fin_two :
    let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 3
    let hu : IsUnit ((3 : ℕ).factorial : ℚ) := by norm_num
    let hf : f.IsHomogeneous 3 := isHomogeneous_X_pow 0 3
    ¬ (polarForm 3 hu f).IsNondegenerate ∧
      ∃ A B : harrisonCenter (by decide) hu hf, A * B ≠ B * A := by
  intro f hu hf
  have hnd : ¬ (polarForm 3 hu f).IsNondegenerate := by
    intro h
    have hmem : (![0, 1] : Fin 2 → ℚ) ∈ (polarForm 3 hu f).slotRadical ⟨0, by decide⟩ := by
      rw [slotRadical_polarForm (by decide) hu hf ⟨0, by decide⟩ ![0, 1]]
      simp [f, Fin.sum_univ_two]
    have h0 := congrFun (h.eq_zero_of_mem_slotRadical hmem) 1
    simp at h0
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h00 : pderiv (0 : Fin 2) (pderiv (0 : Fin 2) f) = C (6 : ℚ) * X 0 := by
    rw [show f = X 0 ^ 3 from rfl, pderiv_pow, pderiv_X_self, mul_one, ← C_eq_natCast,
      pderiv_C_mul, pderiv_pow, pderiv_X_self, mul_one, ← C_eq_natCast, ← mul_assoc, ← map_mul]
    norm_num
  have h1 : pderiv (1 : Fin 2) f = 0 := by
    simp [f]
  have h10 : pderiv (1 : Fin 2) (pderiv (0 : Fin 2) f) = 0 := by
    rw [pderiv_comm, h1, map_zero]
  have hHess (i j : Fin 2) :
      TauCeti.hessian pderiv f i j = if i = 0 ∧ j = 0 then C (6 : ℚ) * X 0 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [TauCeti.hessian_apply, h00, h1, h10]
  have hA : A ∈ harrisonCenter (by decide) hu hf := by
    rw [mem_harrisonCenter_iff]
    ext i j
    simp only [Matrix.mul_apply, hHess, Matrix.map_apply, Matrix.transpose_apply, A]
    fin_cases i <;> fin_cases j <;> simp
  have hB : B ∈ harrisonCenter (by decide) hu hf := by
    rw [mem_harrisonCenter_iff]
    ext i j
    simp only [Matrix.mul_apply, hHess, Matrix.map_apply, Matrix.transpose_apply, B]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hnd, ⟨A, hA⟩, ⟨B, hB⟩, fun hEq ↦ ?_⟩
  have h10 := congrArg (fun M : harrisonCenter (by decide) hu hf ↦ M.val 1 0) hEq
  simp only [Subalgebra.coe_mul, Matrix.mul_apply, A, B, Matrix.of_apply, Fin.sum_univ_two] at h10
  norm_num at h10

end Witnesses

end MvPolynomial
