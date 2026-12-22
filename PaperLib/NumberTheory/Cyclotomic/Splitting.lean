module

public import PaperLib.NumberTheory.Cyclotomic.Automorphism
public import TauCeti.RingTheory.Cyclotomic.Lift

import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# Étale Splitting, Modular Residue Algebras, and Coprime Tensor Decompositions of Cyclotomic Rings

Over an arbitrary commutative ring `R`, the `e`-th cyclotomic polynomial `Φ_e` is invariant under
coprime power substitutions `X ↦ X ^ k` (`gcd(e, k) = 1`), and more generally `Φ_{m d}(X)` divides
`Φ_d(X ^ m)` for every nonzero `m`. When `e` is invertible in `R` and `α ∈ R` is a root of `Φ_e`,
the `φ(e)` powers `α ^ k` indexed by `TauCeti.Cyclotomic.primitiveExponent e` have pairwise unit
differences, invertible Vandermonde determinant, and factor `Φ_e` completely into linear factors
over `R` without any integral-domain assumption.

Consequently, `AdjoinRoot (cyclotomic e R)` splits canonically as the finite product `R`-algebra
`Fin e.totient → R`, and for any modulus `m` coprime to `e` with a root `α : ZMod m` of `Φ_e`, the
exact cyclotomic quotient `Cyclotomic e ⧸ Ideal.span {(m : Cyclotomic e)}` is canonically isomorphic
to `Fin e.totient → ZMod m` via `TauCeti.Cyclotomic.conjugateResidues`. Finally, for coprime nonzero
conductors `m` and `n`, `AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)` is
canonically isomorphic as an `R`-algebra to `AdjoinRoot (cyclotomic (m * n) R)`, yielding the
integral ring isomorphism `Cyclotomic m ⊗[ℤ] Cyclotomic n ≃+* Cyclotomic (m * n)`.

## Main declarations

* `PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow`: `Φ_{m * d}(X) ∣ Φ_d(X ^ m)` over any
  commutative ring for `m ≠ 0`.
* `PaperLib.Polynomial.cyclotomic_dvd_comp_X_pow_of_coprime`: `Φ_e(X) ∣ Φ_e(X ^ k)` when
  `e.Coprime k`.
* `PaperLib.Polynomial.IsRoot.pow_of_coprime_cyclotomic`: coprime powers preserve roots of `Φ_e`.
* `PaperLib.Polynomial.isUnit_pow_primitiveExponent_sub`: pairwise differences of conjugate powers
  of a root of `Φ_e` are units when `IsUnit (e : R)`.
* `PaperLib.Polynomial.isUnit_det_vandermonde_primitiveExponent`: the Vandermonde matrix of
  conjugate powers has unit determinant when `IsUnit (e : R)`.
* `PaperLib.Polynomial.cyclotomic_eq_prod_X_sub_pow_primitiveExponent`: complete linear
  factorization of `Φ_e` over any commutative ring in which `e` is invertible and `Φ_e` has a
  root.
* `PaperLib.AdjoinRoot.cyclotomicSplittingAlgEquiv`: canonical `R`-algebra isomorphism
  `AdjoinRoot (cyclotomic e R) ≃ₐ[R] (Fin e.totient → R)`.
* `PaperLib.Cyclotomic.conjugateResiduesOfIsRootRingHom`: computable ring homomorphism packaging
  `conjugateResidues` at any root of `Φ_e` in `ZMod m`.
* `PaperLib.Cyclotomic.quotientSpanNatCastEquivPiZMod`: canonical ring isomorphism
  `(Cyclotomic e ⧸ Ideal.span {(m : Cyclotomic e)}) ≃+* (Fin e.totient → ZMod m)` for
  `m.Coprime e`.
* `PaperLib.Cyclotomic.quotientSixtyFiveCyclotomicFourEquiv`: concrete composite-modulus witness
  `(Cyclotomic 4 ⧸ Ideal.span {(65 : Cyclotomic 4)}) ≃+* (Fin 2 → ZMod 65)` over the non-domain
  `ZMod 65`.
* `PaperLib.AdjoinRoot.cyclotomicCoprimeTensorAlgEquiv`: canonical `R`-algebra isomorphism
  `(AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)) ≃ₐ[R]
  AdjoinRoot (cyclotomic (m * n) R)` for coprime nonzero `m, n`.
* `PaperLib.Cyclotomic.coprimeTensorEquiv`: canonical ring isomorphism
  `(Cyclotomic m ⊗[ℤ] Cyclotomic n) ≃+* Cyclotomic (m * n)` for coprime nonzero `m, n`.
* `PaperLib.Cyclotomic.isEmpty_ringEquiv_tensor_two_two_four`: non-existence of a ring
  isomorphism `(Cyclotomic 2 ⊗[ℤ] Cyclotomic 2) ≃+* Cyclotomic 4`, witnessing necessity of
  coprimality.

## References

- S. Lang, *Algebra*, rev. 3rd ed., Graduate Texts in Mathematics **211**, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, 1997, `doi:10.1007/978-1-4612-1934-7`.
- G. J. Janusz, *Algebraic Number Fields*, 2nd ed., Graduate Studies in Mathematics **7**,
  American Mathematical Society, 1995, `doi:10.1090/gsm/007`.
-/

public section

open Polynomial
open scoped Matrix TensorProduct

namespace PaperLib.Polynomial

section Divisibility

/-- For any nonzero `m : ℕ` and any `d : ℕ`, the `(m * d)`-th cyclotomic polynomial divides
`(cyclotomic d R).comp (X ^ m)` over any commutative ring `R`. -/
theorem cyclotomic_mul_dvd_comp_X_pow {d m : ℕ} (hm : m ≠ 0) (R : Type*) [CommRing R] :
    cyclotomic (m * d) R ∣ (cyclotomic d R).comp (X ^ m) := by
  suffices hZ : cyclotomic (m * d) ℤ ∣ (cyclotomic d ℤ).comp (X ^ m) by
    simpa only [map_cyclotomic_int, map_comp, _root_.Polynomial.map_pow, map_X] using
      _root_.Polynomial.map_dvd (Int.castRingHom R) hZ
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  have hmd : 0 < m * d := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hd)
  have hprim := Complex.isPrimitiveRoot_exp (m * d) hmd.ne'
  rw [cyclotomic_eq_minpoly hprim hmd]
  refine minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hmd) ?_
  rw [aeval_comp, aeval_X_pow, aeval_def, ← eval_map, algebraMap_int_eq, map_cyclotomic_int]
  exact (hprim.pow hmd rfl).isRoot_cyclotomic (Nat.pos_of_ne_zero hd)

/-- For coprime natural numbers `e` and `k`, `cyclotomic e R` divides
`(cyclotomic e R).comp (X ^ k)` over any commutative ring `R`. -/
theorem cyclotomic_dvd_comp_X_pow_of_coprime {e k : ℕ} (hk : e.Coprime k)
    (R : Type*) [CommRing R] :
    cyclotomic e R ∣ (cyclotomic e R).comp (X ^ k) := by
  suffices hZ : cyclotomic e ℤ ∣ (cyclotomic e ℤ).comp (X ^ k) by
    simpa only [map_cyclotomic_int, map_comp, _root_.Polynomial.map_pow, map_X] using
      _root_.Polynomial.map_dvd (Int.castRingHom R) hZ
  rw [← AdjoinRoot.mk_eq_zero]
  have hzero := congrArg TauCeti.Cyclotomic.toAdjoinRootRingHom
    (TauCeti.Cyclotomic.eval₂_cyclotomic_zeta_pow hk)
  rw [map_zero, _root_.Polynomial.hom_eval₂,
    show TauCeti.Cyclotomic.toAdjoinRootRingHom.comp
      (Int.castRingHom (TauCeti.Cyclotomic e)) = AdjoinRoot.of (cyclotomic e ℤ)
      from RingHom.ext_int _ _,
    map_pow, TauCeti.Cyclotomic.toAdjoinRootRingHom_apply,
    TauCeti.Cyclotomic.toAdjoinRoot_zeta, ← AdjoinRoot.algebraMap_eq, ← aeval_def] at hzero
  rw [← AdjoinRoot.aeval_eq, aeval_comp, aeval_X_pow]
  exact hzero

/-- If `α` is a root of `cyclotomic e R` in a commutative ring `R` and `e.Coprime k`, then `α ^ k`
is also a root of `cyclotomic e R`. -/
theorem IsRoot.pow_of_coprime_cyclotomic {R : Type*} [CommRing R] {e k : ℕ} {α : R}
    (hα : (cyclotomic e R).IsRoot α) (hk : e.Coprime k) :
    (cyclotomic e R).IsRoot (α ^ k) := by
  rw [_root_.Polynomial.IsRoot.def, ← eval_X_pow (x := α) (n := k), ← eval_comp]
  exact eval_eq_zero_of_dvd_of_eval_eq_zero (cyclotomic_dvd_comp_X_pow_of_coprime hk R) hα

end Divisibility

section SeparableSplitting

variable {R : Type*} [CommRing R] {e : ℕ}

/-- When `e` is invertible in `R` and `α` is a root of `cyclotomic e R`, distinct powers
`α ^ primitiveExponent e i` and `α ^ primitiveExponent e j` differ by a unit in `R`. -/
theorem isUnit_pow_primitiveExponent_sub (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) {i j : Fin e.totient} (hij : i ≠ j) :
    IsUnit (α ^ TauCeti.Cyclotomic.primitiveExponent e i -
      α ^ TauCeti.Cyclotomic.primitiveExponent e j) := by
  by_contra hnu
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hnu
  have hprim : IsPrimitiveRoot (Ideal.Quotient.mk m α) e :=
    ((isRoot_cyclotomic_iff_forall_isPrimitiveRoot hn).mp hα).2 m hm.isPrime
  have heq : (Ideal.Quotient.mk m α) ^ TauCeti.Cyclotomic.primitiveExponent e i =
      (Ideal.Quotient.mk m α) ^ TauCeti.Cyclotomic.primitiveExponent e j := by
    rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact hij (TauCeti.Cyclotomic.primitiveExponent_injective e
    (hprim.pow_inj (TauCeti.Cyclotomic.primitiveExponent_lt e i)
      (TauCeti.Cyclotomic.primitiveExponent_lt e j) heq))

/-- When `e` is invertible in `R` and `α` is a root of `cyclotomic e R`, the Vandermonde matrix of
the conjugate powers `α ^ primitiveExponent e j` has unit determinant in `R`. -/
theorem isUnit_det_vandermonde_primitiveExponent (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) :
    IsUnit (Matrix.vandermonde fun j : Fin e.totient ↦
      α ^ TauCeti.Cyclotomic.primitiveExponent e j).det := by
  rw [Matrix.det_vandermonde, IsUnit.prod_iff]
  intro i _
  rw [IsUnit.prod_iff]
  intro j hj
  exact isUnit_pow_primitiveExponent_sub hn hα (Finset.mem_Ioi.mp hj).ne'

/-- When `e` is invertible in `R` and `α` is a root of `cyclotomic e R`, the cyclotomic polynomial
`cyclotomic e R` factors completely as `∏ j, (X - C (α ^ primitiveExponent e j))`. -/
theorem cyclotomic_eq_prod_X_sub_pow_primitiveExponent (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) :
    cyclotomic e R =
      ∏ j : Fin e.totient, (X - C (α ^ TauCeti.Cyclotomic.primitiveExponent e j)) := by
  nontriviality R
  set v : Fin e.totient → R := fun j ↦ α ^ TauCeti.Cyclotomic.primitiveExponent e j
  set P : R[X] := ∏ j : Fin e.totient, (X - C (v j))
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (v j)
  have hP_deg : P.natDegree = e.totient := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (v j)]
    simp
  set D : R[X] := cyclotomic e R - P
  have hD_coeff_ge (m : ℕ) (hm : e.totient ≤ m) : D.coeff m = 0 := by
    rcases hm.eq_or_lt with rfl | hlt
    · have hc1 : (cyclotomic e R).coeff e.totient = 1 := by
        rw [← natDegree_cyclotomic e R, (cyclotomic.monic e R).coeff_natDegree]
      have hc2 : P.coeff e.totient = 1 := by
        rw [← hP_deg, hP_monic.coeff_natDegree]
      simp [D, hc1, hc2]
    · rw [coeff_sub,
        coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_cyclotomic e R] using hlt),
        coeff_eq_zero_of_natDegree_lt (by simpa [hP_deg] using hlt), sub_zero]
  have hD_eq_sum : D = ∑ j : Fin e.totient, C (D.coeff j) * X ^ (j : ℕ) := by
    ext m
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < e.totient
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp
      · intro b _ hb
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [hD_coeff_ge m (not_lt.mp hm), eq_comm]
      exact Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (lt_of_lt_of_le b.isLt (not_lt.mp hm)))
  have hD_eval (i : Fin e.totient) : D.eval (v i) = 0 := by
    have hroot_i : (cyclotomic e R).eval (v i) = 0 :=
      IsRoot.pow_of_coprime_cyclotomic hα (TauCeti.Cyclotomic.coprime_primitiveExponent e i)
    have hP_i : P.eval (v i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp [D, hroot_i, hP_i]
  have hmulVec : Matrix.vandermonde v *ᵥ (fun j : Fin e.totient ↦ D.coeff j) = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hi := hD_eval i
    rw [hD_eq_sum, eval_finsetSum] at hi
    simpa only [Matrix.vandermonde_apply, eval_mul, eval_C, eval_pow, eval_X, mul_comm] using hi
  have hdet : IsUnit (Matrix.vandermonde v).det :=
    isUnit_det_vandermonde_primitiveExponent hn hα
  have hcoeff_zero : (fun j : Fin e.totient ↦ D.coeff j) = 0 := by
    have hadj := congrArg ((Matrix.vandermonde v).adjugate *ᵥ ·) hmulVec
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    ext j
    have hj : (Matrix.vandermonde v).det * D.coeff j = 0 := by
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hadj j
    exact hdet.mul_right_eq_zero.mp hj
  have hD_zero : D = 0 := by
    rw [hD_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [congrFun hcoeff_zero j]
  exact sub_eq_zero.mp hD_zero

end SeparableSplitting

end PaperLib.Polynomial

section AdjoinRootOpen

open AdjoinRoot

namespace PaperLib.AdjoinRoot

section Splitting

variable {R : Type*} [CommRing R] {e : ℕ}

/-- The canonical `R`-algebra homomorphism `AdjoinRoot (cyclotomic e R) →ₐ[R] (Fin e.totient → R)`
evaluating at all conjugate powers `α ^ primitiveExponent e j` of a root `α` of `cyclotomic e R`. -/
noncomputable def cyclotomicSplittingAlgHom {α : R} (hα : (cyclotomic e R).IsRoot α) :
    AdjoinRoot (cyclotomic e R) →ₐ[R] (Fin e.totient → R) :=
  AlgHom.pi fun j : Fin e.totient ↦
    _root_.AdjoinRoot.liftAlgHom (cyclotomic e R) (Algebra.ofId R R)
      (α ^ TauCeti.Cyclotomic.primitiveExponent e j)
      (by
        simpa using PaperLib.Polynomial.IsRoot.pow_of_coprime_cyclotomic hα
          (TauCeti.Cyclotomic.coprime_primitiveExponent e j))

/-- Definitional unfolding of `cyclotomicSplittingAlgHom` in terms of `AlgHom.pi` and
`AdjoinRoot.liftAlgHom`. -/
theorem cyclotomicSplittingAlgHom_def {α : R} (hα : (cyclotomic e R).IsRoot α) :
    cyclotomicSplittingAlgHom hα =
      AlgHom.pi fun j : Fin e.totient ↦
        _root_.AdjoinRoot.liftAlgHom (cyclotomic e R) (Algebra.ofId R R)
          (α ^ TauCeti.Cyclotomic.primitiveExponent e j)
          (by
            simpa using PaperLib.Polynomial.IsRoot.pow_of_coprime_cyclotomic hα
              (TauCeti.Cyclotomic.coprime_primitiveExponent e j)) := by
  rfl

/-- Evaluating `cyclotomicSplittingAlgHom` at the quotient class of a polynomial `p` and index `j`
evaluates `p` at `α ^ primitiveExponent e j`. -/
@[simp, grind =]
theorem cyclotomicSplittingAlgHom_apply_mk {α : R} (hα : (cyclotomic e R).IsRoot α)
    (p : R[X]) (j : Fin e.totient) :
    cyclotomicSplittingAlgHom hα (_root_.AdjoinRoot.mk (cyclotomic e R) p) j =
      p.eval (α ^ TauCeti.Cyclotomic.primitiveExponent e j) := by
  simp only [cyclotomicSplittingAlgHom, Algebra.ofId_self, AlgHom.pi_apply, liftAlgHom_mk,
    AlgHom.id_toRingHom, eval₂_id]

/-- Evaluating `cyclotomicSplittingAlgHom` on the canonical generator `root (cyclotomic e R)` at
index `j` yields `α ^ primitiveExponent e j`. -/
@[simp, grind =]
theorem cyclotomicSplittingAlgHom_root {α : R} (hα : (cyclotomic e R).IsRoot α)
    (j : Fin e.totient) :
    cyclotomicSplittingAlgHom hα (_root_.AdjoinRoot.root (cyclotomic e R)) j =
      α ^ TauCeti.Cyclotomic.primitiveExponent e j := by
  simp only [cyclotomicSplittingAlgHom, Algebra.ofId_self, AlgHom.pi_apply, liftAlgHom_root]

/-- When `e` is invertible in `R` and `α` is a root of `cyclotomic e R`,
`cyclotomicSplittingAlgHom hα` is bijective. -/
theorem cyclotomicSplittingAlgHom_bijective (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) :
    Function.Bijective (cyclotomicSplittingAlgHom hα) := by
  by_cases hR : Subsingleton R
  · have : Subsingleton (AdjoinRoot (cyclotomic e R)) :=
      Module.subsingleton R (AdjoinRoot (cyclotomic e R))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  let pb := _root_.AdjoinRoot.powerBasis' (cyclotomic.monic e R)
  have hdim : pb.dim = e.totient := by
    rw [_root_.AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]
  let b : Module.Basis (Fin e.totient) R (AdjoinRoot (cyclotomic e R)) :=
    pb.basis.reindex (finCongr hdim)
  have hb_apply (k : Fin e.totient) :
      b k = _root_.AdjoinRoot.root (cyclotomic e R) ^ (k : ℕ) := by
    simp [b, pb]
  set V : Matrix (Fin e.totient) (Fin e.totient) R :=
    Matrix.vandermonde fun j : Fin e.totient ↦ α ^ TauCeti.Cyclotomic.primitiveExponent e j
  have hV_det : IsUnit V.det :=
    PaperLib.Polynomial.isUnit_det_vandermonde_primitiveExponent hn hα
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr hV_det
  let eCoord : AdjoinRoot (cyclotomic e R) ≃ₗ[R] (Fin e.totient → R) :=
    b.equivFun
  have hcomp : (cyclotomicSplittingAlgHom hα).toLinearMap =
      V.mulVecLin.comp eCoord.toLinearMap := by
    apply b.ext
    intro k
    ext i
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equivFun_apply, b.repr_self,
      AlgHom.toLinearMap_apply, hb_apply, map_pow, Pi.pow_apply, cyclotomicSplittingAlgHom_root,
      Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single k]
    · simp [V]
    · intro m _ hmk
      rw [Finsupp.single_eq_of_ne hmk, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hmulVec_bij : Function.Bijective V.mulVecLin := by
    refine ⟨?_, Matrix.mulVec_surjective_iff_isUnit.mpr hV_unit⟩
    intro x y hxy
    have h0 : V *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact hxy
    have hadj := congrArg (V.adjugate *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    ext j
    have hj : V.det * (x - y) j = 0 := by
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hadj j
    exact sub_eq_zero.mp (hV_det.mul_right_eq_zero.mp hj)
  have hlin_bij : Function.Bijective (cyclotomicSplittingAlgHom hα).toLinearMap := by
    rw [hcomp]
    exact hmulVec_bij.comp eCoord.bijective
  exact hlin_bij

/-- When `e` is invertible in `R` and `α` is a root of `cyclotomic e R`, the cyclotomic algebra
`AdjoinRoot (cyclotomic e R)` splits canonically as `Fin e.totient → R`. -/
noncomputable def cyclotomicSplittingAlgEquiv (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) :
    AdjoinRoot (cyclotomic e R) ≃ₐ[R] (Fin e.totient → R) :=
  AlgEquiv.ofBijective (cyclotomicSplittingAlgHom hα) (cyclotomicSplittingAlgHom_bijective hn hα)

/-- Definitional unfolding of `cyclotomicSplittingAlgEquiv` via `AlgEquiv.ofBijective`. -/
theorem cyclotomicSplittingAlgEquiv_def (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) :
    cyclotomicSplittingAlgEquiv hn hα =
      AlgEquiv.ofBijective (cyclotomicSplittingAlgHom hα)
        (cyclotomicSplittingAlgHom_bijective hn hα) := by
  rfl

/-- Coercion of `cyclotomicSplittingAlgEquiv` to a function agrees with
`cyclotomicSplittingAlgHom`. -/
@[simp, grind =]
theorem cyclotomicSplittingAlgEquiv_apply (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) (x : AdjoinRoot (cyclotomic e R)) :
    cyclotomicSplittingAlgEquiv hn hα x = cyclotomicSplittingAlgHom hα x := by
  rfl

/-- Evaluating `cyclotomicSplittingAlgEquiv` on `root (cyclotomic e R)` at index `j` yields
`α ^ primitiveExponent e j`. -/
@[grind =]
theorem cyclotomicSplittingAlgEquiv_root (hn : IsUnit (e : R)) {α : R}
    (hα : (cyclotomic e R).IsRoot α) (j : Fin e.totient) :
    cyclotomicSplittingAlgEquiv hn hα (_root_.AdjoinRoot.root (cyclotomic e R)) j =
      α ^ TauCeti.Cyclotomic.primitiveExponent e j := by
  simp only [cyclotomicSplittingAlgEquiv_apply, cyclotomicSplittingAlgHom_root]

end Splitting

section CoprimeTensor

variable (R : Type*) [CommRing R]

/-- The canonical `R`-algebra map
`AdjoinRoot (cyclotomic m R) →ₐ[R] AdjoinRoot (cyclotomic (m * n) R)` sending
`root (cyclotomic m R)` to `root (cyclotomic (m * n) R) ^ n`. -/
noncomputable def cyclotomicTowerLeft {m n : ℕ} [NeZero n] :
    AdjoinRoot (cyclotomic m R) →ₐ[R] AdjoinRoot (cyclotomic (m * n) R) :=
  _root_.AdjoinRoot.liftAlgHom (cyclotomic m R)
    (Algebra.ofId R (AdjoinRoot (cyclotomic (m * n) R)))
    (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ n)
    (by
      change (aeval (R := R) (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ n))
        (cyclotomic m R) = 0
      rw [← aeval_X_pow (R := R), ← aeval_comp, _root_.AdjoinRoot.aeval_eq,
        _root_.AdjoinRoot.mk_eq_zero, mul_comm]
      exact PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow (NeZero.ne n) R)

/-- Definitional unfolding of `cyclotomicTowerLeft` via `AdjoinRoot.liftAlgHom`. -/
theorem cyclotomicTowerLeft_def {m n : ℕ} [NeZero n] :
    cyclotomicTowerLeft R (m := m) (n := n) =
      _root_.AdjoinRoot.liftAlgHom (cyclotomic m R)
        (Algebra.ofId R (AdjoinRoot (cyclotomic (m * n) R)))
        (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ n)
        (by
          change (aeval (R := R) (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ n))
            (cyclotomic m R) = 0
          rw [← aeval_X_pow (R := R), ← aeval_comp, _root_.AdjoinRoot.aeval_eq,
            _root_.AdjoinRoot.mk_eq_zero, mul_comm]
          exact PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow (NeZero.ne n) R) := by
  rfl

/-- Image of the canonical generator `root (cyclotomic m R)` under `cyclotomicTowerLeft`. -/
@[simp, grind =]
theorem cyclotomicTowerLeft_root {m n : ℕ} [NeZero n] :
    cyclotomicTowerLeft R (m := m) (n := n) (_root_.AdjoinRoot.root (cyclotomic m R)) =
      _root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ n := by
  simp only [cyclotomicTowerLeft, liftAlgHom_root]

/-- The canonical `R`-algebra map
`AdjoinRoot (cyclotomic n R) →ₐ[R] AdjoinRoot (cyclotomic (m * n) R)` sending
`root (cyclotomic n R)` to `root (cyclotomic (m * n) R) ^ m`. -/
noncomputable def cyclotomicTowerRight {m n : ℕ} [NeZero m] :
    AdjoinRoot (cyclotomic n R) →ₐ[R] AdjoinRoot (cyclotomic (m * n) R) :=
  _root_.AdjoinRoot.liftAlgHom (cyclotomic n R)
    (Algebra.ofId R (AdjoinRoot (cyclotomic (m * n) R)))
    (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ m)
    (by
      change (aeval (R := R) (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ m))
        (cyclotomic n R) = 0
      rw [← aeval_X_pow (R := R), ← aeval_comp, _root_.AdjoinRoot.aeval_eq,
        _root_.AdjoinRoot.mk_eq_zero]
      exact PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow (NeZero.ne m) R)

/-- Definitional unfolding of `cyclotomicTowerRight` via `AdjoinRoot.liftAlgHom`. -/
theorem cyclotomicTowerRight_def {m n : ℕ} [NeZero m] :
    cyclotomicTowerRight R (m := m) (n := n) =
      _root_.AdjoinRoot.liftAlgHom (cyclotomic n R)
        (Algebra.ofId R (AdjoinRoot (cyclotomic (m * n) R)))
        (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ m)
        (by
          change (aeval (R := R) (_root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ m))
            (cyclotomic n R) = 0
          rw [← aeval_X_pow (R := R), ← aeval_comp, _root_.AdjoinRoot.aeval_eq,
            _root_.AdjoinRoot.mk_eq_zero]
          exact PaperLib.Polynomial.cyclotomic_mul_dvd_comp_X_pow (NeZero.ne m) R) := by
  rfl

/-- Image of the canonical generator `root (cyclotomic n R)` under `cyclotomicTowerRight`. -/
@[simp, grind =]
theorem cyclotomicTowerRight_root {m n : ℕ} [NeZero m] :
    cyclotomicTowerRight R (m := m) (n := n) (_root_.AdjoinRoot.root (cyclotomic n R)) =
      _root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ m := by
  simp only [cyclotomicTowerRight, liftAlgHom_root]

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The canonical `R`-algebra homomorphism multiplying the images of `cyclotomicTowerLeft` and
`cyclotomicTowerRight` inside `AdjoinRoot (cyclotomic (m * n) R)`. -/
noncomputable def cyclotomicCoprimeTensorAlgHom :
    (AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)) →ₐ[R]
      AdjoinRoot (cyclotomic (m * n) R) :=
  Algebra.TensorProduct.lift (cyclotomicTowerLeft R) (cyclotomicTowerRight R)
    fun _ _ ↦ Commute.all _ _

/-- Definitional unfolding of `cyclotomicCoprimeTensorAlgHom` via `Algebra.TensorProduct.lift`. -/
theorem cyclotomicCoprimeTensorAlgHom_def :
    cyclotomicCoprimeTensorAlgHom R (m := m) (n := n) =
      Algebra.TensorProduct.lift (cyclotomicTowerLeft R) (cyclotomicTowerRight R)
        fun _ _ ↦ Commute.all _ _ := by
  rfl

/-- Evaluating `cyclotomicCoprimeTensorAlgHom` on a pure tensor multiplies the tower images. -/
@[simp, grind =]
theorem cyclotomicCoprimeTensorAlgHom_tmul
    (x : AdjoinRoot (cyclotomic m R)) (y : AdjoinRoot (cyclotomic n R)) :
    cyclotomicCoprimeTensorAlgHom R (x ⊗ₜ[R] y) =
      cyclotomicTowerLeft R x * cyclotomicTowerRight R y := by
  rfl

private theorem root_cyclotomic_pow_eq_one (k : ℕ) :
    _root_.AdjoinRoot.root (cyclotomic k R) ^ k = 1 := by
  have hdvd : cyclotomic k R ∣ X ^ k - 1 := cyclotomic.dvd_X_pow_sub_one k R
  rw [← _root_.AdjoinRoot.mk_eq_zero, map_sub, map_pow, _root_.AdjoinRoot.mk_X, map_one,
    sub_eq_zero] at hdvd
  exact hdvd

private theorem cyclotomicCoprimeTensorAlgHom_tmul_root_pow_of_modEq
    {a b : ℕ} (hab : n * a + m * b ≡ 1 [MOD m * n]) :
    cyclotomicCoprimeTensorAlgHom R
        ((_root_.AdjoinRoot.root (cyclotomic m R) ^ a) ⊗ₜ[R]
          (_root_.AdjoinRoot.root (cyclotomic n R) ^ b)) =
      _root_.AdjoinRoot.root (cyclotomic (m * n) R) := by
  rw [cyclotomicCoprimeTensorAlgHom_tmul, map_pow, map_pow, cyclotomicTowerLeft_root,
    cyclotomicTowerRight_root, ← pow_mul, ← pow_mul, ← pow_add]
  have hmod : n * a + m * b = (n * a + m * b) % (m * n) + (m * n) * ((n * a + m * b) / (m * n)) :=
    (Nat.mod_add_div _ _).symm
  rw [hmod, hab, pow_add, pow_mul, root_cyclotomic_pow_eq_one R (m * n), one_pow, mul_one]
  by_cases hmn1 : m * n = 1
  · have htriv : _root_.AdjoinRoot.root (cyclotomic (m * n) R) = 1 := by
      have hpow := root_cyclotomic_pow_eq_one R (m * n)
      simpa [hmn1] using hpow
    simp [hmn1, htriv]
  · have hlt : 1 < m * n :=
      lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))
        (Ne.symm hmn1)
    rw [Nat.mod_eq_of_lt hlt, pow_one]

private theorem exists_mul_add_mul_modEq_one {m n : ℕ} (hmn : m.Coprime n) :
    ∃ a b : ℕ, n * a + m * b ≡ 1 [MOD m * n] := by
  refine ⟨(n⁻¹ : ZMod m).val, (m⁻¹ : ZMod n).val, ?_⟩
  rw [Nat.modEq_iff_dvd, ← hmn.lcm_eq_mul]
  have hm : (m : ℤ) ∣ (1 : ℤ) - ↑(n * (n⁻¹ : ZMod m).val + m * (m⁻¹ : ZMod n).val) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.mul_val_inv hmn.symm, ZMod.natCast_self, zero_mul, add_zero]
  have hn : (n : ℤ) ∣ (1 : ℤ) - ↑(n * (n⁻¹ : ZMod m).val + m * (m⁻¹ : ZMod n).val) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.mul_val_inv hmn, ZMod.natCast_self, zero_mul, zero_add]
  exact Int.coe_lcm_dvd hm hn

/-- For coprime nonzero natural numbers `m` and `n`, `cyclotomicCoprimeTensorAlgHom R` is
bijective. -/
theorem cyclotomicCoprimeTensorAlgHom_bijective (hmn : m.Coprime n) :
    Function.Bijective (cyclotomicCoprimeTensorAlgHom R (m := m) (n := n)) := by
  by_cases hR : Subsingleton R
  · have : Subsingleton (AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)) :=
      Module.subsingleton R _
    have : Subsingleton (AdjoinRoot (cyclotomic (m * n) R)) :=
      Module.subsingleton R _
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have hsurj : Function.Surjective (cyclotomicCoprimeTensorAlgHom R (m := m) (n := n)) := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← _root_.AdjoinRoot.adjoinRoot_eq_top]
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    obtain ⟨a, b, hab⟩ := exists_mul_add_mul_modEq_one hmn
    exact ⟨(_root_.AdjoinRoot.root (cyclotomic m R) ^ a) ⊗ₜ[R]
        (_root_.AdjoinRoot.root (cyclotomic n R) ^ b),
      cyclotomicCoprimeTensorAlgHom_tmul_root_pow_of_modEq R hab⟩
  let pbm := _root_.AdjoinRoot.powerBasis' (cyclotomic.monic m R)
  let pbn := _root_.AdjoinRoot.powerBasis' (cyclotomic.monic n R)
  let pbmn := _root_.AdjoinRoot.powerBasis' (cyclotomic.monic (m * n) R)
  have hdim_m : pbm.dim = m.totient := by
    rw [_root_.AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]
  have hdim_n : pbn.dim = n.totient := by
    rw [_root_.AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]
  have hdim_mn : pbmn.dim = (m * n).totient := by
    rw [_root_.AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]
  let bt := pbm.basis.tensorProduct pbn.basis
  let eIdx : (Fin pbm.dim × Fin pbn.dim) ≃ Fin pbmn.dim :=
    ((finCongr hdim_m).prodCongr (finCongr hdim_n)).trans
      (finProdFinEquiv.trans (finCongr (by rw [hdim_mn, Nat.totient_mul hmn])))
  let linEquiv :
      (AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)) ≃ₗ[R]
        AdjoinRoot (cyclotomic (m * n) R) :=
    (bt.reindex eIdx).equiv pbmn.basis (Equiv.refl _)
  exact OrzechProperty.bijective_of_surjective_of_injective
    linEquiv.toLinearMap (cyclotomicCoprimeTensorAlgHom R).toLinearMap
    linEquiv.injective hsurj

/-- For coprime nonzero natural numbers `m` and `n`, the tensor product of cyclotomic algebras
`AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)` is canonically isomorphic as an
`R`-algebra to `AdjoinRoot (cyclotomic (m * n) R)`. -/
noncomputable def cyclotomicCoprimeTensorAlgEquiv (hmn : m.Coprime n) :
    (AdjoinRoot (cyclotomic m R) ⊗[R] AdjoinRoot (cyclotomic n R)) ≃ₐ[R]
      AdjoinRoot (cyclotomic (m * n) R) :=
  AlgEquiv.ofBijective (cyclotomicCoprimeTensorAlgHom R)
    (cyclotomicCoprimeTensorAlgHom_bijective R hmn)

/-- Definitional unfolding of `cyclotomicCoprimeTensorAlgEquiv` via `AlgEquiv.ofBijective`. -/
theorem cyclotomicCoprimeTensorAlgEquiv_def (hmn : m.Coprime n) :
    cyclotomicCoprimeTensorAlgEquiv R hmn =
      AlgEquiv.ofBijective (cyclotomicCoprimeTensorAlgHom R)
        (cyclotomicCoprimeTensorAlgHom_bijective R hmn) := by
  rfl

/-- Evaluating `cyclotomicCoprimeTensorAlgEquiv` on a pure tensor multiplies the tower images. -/
@[simp, grind =]
theorem cyclotomicCoprimeTensorAlgEquiv_tmul (hmn : m.Coprime n)
    (x : AdjoinRoot (cyclotomic m R)) (y : AdjoinRoot (cyclotomic n R)) :
    cyclotomicCoprimeTensorAlgEquiv R hmn (x ⊗ₜ[R] y) =
      cyclotomicTowerLeft R x * cyclotomicTowerRight R y := by
  rfl

/-- Evaluation of `cyclotomicCoprimeTensorAlgEquiv` on `root (cyclotomic m R) ⊗ₜ 1`. -/
@[grind =]
theorem cyclotomicCoprimeTensorAlgEquiv_root_tmul_one (hmn : m.Coprime n) :
    cyclotomicCoprimeTensorAlgEquiv R hmn (_root_.AdjoinRoot.root (cyclotomic m R) ⊗ₜ[R] 1) =
      _root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ n := by
  simp only [cyclotomicCoprimeTensorAlgEquiv_tmul, cyclotomicTowerLeft_root, map_one, mul_one]

/-- Evaluation of `cyclotomicCoprimeTensorAlgEquiv` on `1 ⊗ₜ root (cyclotomic n R)`. -/
@[grind =]
theorem cyclotomicCoprimeTensorAlgEquiv_one_tmul_root (hmn : m.Coprime n) :
    cyclotomicCoprimeTensorAlgEquiv R hmn (1 ⊗ₜ[R] _root_.AdjoinRoot.root (cyclotomic n R)) =
      _root_.AdjoinRoot.root (cyclotomic (m * n) R) ^ m := by
  simp only [cyclotomicCoprimeTensorAlgEquiv_tmul, map_one, cyclotomicTowerRight_root, one_mul]

/-- Explicit Bézout formula for the inverse of `cyclotomicCoprimeTensorAlgEquiv` on the canonical
generator `root (cyclotomic (m * n) R)`. -/
theorem cyclotomicCoprimeTensorAlgEquiv_symm_root_of_modEq (hmn : m.Coprime n)
    {a b : ℕ} (hab : n * a + m * b ≡ 1 [MOD m * n]) :
    (cyclotomicCoprimeTensorAlgEquiv R hmn).symm
        (_root_.AdjoinRoot.root (cyclotomic (m * n) R)) =
      (_root_.AdjoinRoot.root (cyclotomic m R) ^ a) ⊗ₜ[R]
        (_root_.AdjoinRoot.root (cyclotomic n R) ^ b) := by
  apply (cyclotomicCoprimeTensorAlgEquiv R hmn).injective
  rw [AlgEquiv.apply_symm_apply]
  exact (cyclotomicCoprimeTensorAlgHom_tmul_root_pow_of_modEq R hab).symm

end CoprimeTensor

end PaperLib.AdjoinRoot

end AdjoinRootOpen

open TauCeti (Cyclotomic)
open TauCeti.Cyclotomic
open scoped PaperLib.Cyclotomic

namespace PaperLib.Cyclotomic

section ModularSplitting

variable {e m : ℕ}

private theorem eval₂_cyclotomic_int_of_isRoot {R : Type*} [CommRing R] {r : R}
    (hr : (_root_.Polynomial.cyclotomic e R).IsRoot r) :
    (_root_.Polynomial.cyclotomic e ℤ).eval₂ (Int.castRingHom R) r = 0 := by
  rw [← _root_.Polynomial.eval_map, _root_.Polynomial.map_cyclotomic_int]
  exact hr

/-- Over any modulus `m` (not necessarily prime), `conjugateResidues α` preserves multiplication
whenever `α : ZMod m` is a root of `cyclotomic e (ZMod m)`. -/
@[scoped grind =]
theorem conjugateResidues_mul_of_isRoot {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) (x y : Cyclotomic e) :
    conjugateResidues α (x * y) = conjugateResidues α x * conjugateResidues α y := by
  funext j
  have hj : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot (conjugateRoot e α j) := by
    rw [conjugateRoot_def]
    exact PaperLib.Polynomial.IsRoot.pow_of_coprime_cyclotomic hα (coprime_primitiveExponent e j)
  have hjZ := eval₂_cyclotomic_int_of_isRoot hj
  have hred (z : Cyclotomic e) :
      reduce m (conjugateRoot e α j) z =
        evalRingHom (Int.castRingHom (ZMod m)) (conjugateRoot e α j) hjZ z := by
    rw [reduce_eq_sum, evalRingHom_eq_evalCoeffs _ _ hjZ, evalCoeffs_eq_sum]
    rfl
  simp only [conjugateResidues_apply, Pi.mul_apply, hred, map_mul]

/-- The computable ring homomorphism `Cyclotomic e →+* (Fin e.totient → ZMod m)` evaluating an
exact cyclotomic integer at all conjugate powers of a root `α : ZMod m` of `Φ_e`. -/
@[expose]
def conjugateResiduesOfIsRootRingHom {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    Cyclotomic e →+* (Fin e.totient → ZMod m) where
  toFun := conjugateResidues α
  map_zero' := conjugateResidues_zero
  map_one' := conjugateResidues_one
  map_add' := conjugateResidues_add
  map_mul' := conjugateResidues_mul_of_isRoot hα

/-- Coercion of `conjugateResiduesOfIsRootRingHom` to a function is `conjugateResidues`. -/
theorem conjugateResiduesOfIsRootRingHom_def {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    ⇑(conjugateResiduesOfIsRootRingHom hα) = conjugateResidues α := by
  rfl

/-- Pointwise evaluation of `conjugateResiduesOfIsRootRingHom` agrees with `conjugateResidues`. -/
@[simp, grind =]
theorem conjugateResiduesOfIsRootRingHom_apply {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) (x : Cyclotomic e) :
    conjugateResiduesOfIsRootRingHom hα x = conjugateResidues α x := by
  rfl

private theorem isUnit_det_conjugateVandermonde (hme : m.Coprime e) {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    IsUnit (conjugateVandermonde e α).det := by
  have he : IsUnit (e : ZMod m) := (ZMod.unitOfCoprime e hme.symm).isUnit
  have hV : conjugateVandermonde e α =
      Matrix.vandermonde fun j : Fin e.totient ↦ α ^ primitiveExponent e j := by
    ext i j
    simp
  rw [hV]
  exact PaperLib.Polynomial.isUnit_det_vandermonde_primitiveExponent he hα

/-- When `m` is coprime to `e` and `α : ZMod m` is a root of `Φ_e`, the conjugate-residue map
`conjugateResidues α : Cyclotomic e → (Fin e.totient → ZMod m)` is surjective. -/
theorem conjugateResidues_surjective (hme : m.Coprime e) {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    Function.Surjective (conjugateResidues (e := e) α) := by
  intro r
  have hunit : IsUnit (conjugateVandermonde e α) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_conjugateVandermonde hme hα)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit r
  let x : Cyclotomic e := (zetaBasis e).equivFun.symm fun j ↦ ZMod.cast (c j)
  have hx_coeff (j : Fin e.totient) : ((x.coeff j : ℤ) : ZMod m) = c j := by
    have hxj : x.coeff j = ZMod.cast (c j) := by
      rw [← zetaBasis_repr_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [hxj, ZMod.intCast_zmod_cast]
  refine ⟨x, ?_⟩
  rw [← conjugateVandermonde_mulVec]
  simpa only [hx_coeff] using hc

/-- When `m` is coprime to `e` and `α : ZMod m` is a root of `Φ_e`, the kernel of
`conjugateResiduesOfIsRootRingHom hα` is the principal ideal generated by `(m : Cyclotomic e)`. -/
theorem ker_conjugateResiduesOfIsRootRingHom (hme : m.Coprime e) {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    RingHom.ker (conjugateResiduesOfIsRootRingHom hα) = Ideal.span {(m : Cyclotomic e)} := by
  ext x
  rw [RingHom.mem_ker, conjugateResiduesOfIsRootRingHom_apply, Ideal.mem_span_singleton]
  constructor
  · intro hx
    have hmul : conjugateVandermonde e α *ᵥ (fun j : Fin e.totient ↦ (x.coeff j : ZMod m)) = 0 := by
      rw [conjugateVandermonde_mulVec, hx]
    have hdet : IsUnit (conjugateVandermonde e α).det :=
      isUnit_det_conjugateVandermonde hme hα
    have hadj := congrArg ((conjugateVandermonde e α).adjugate *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    have hdvd (j : Fin e.totient) : (m : ℤ) ∣ x.coeff j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hj : (conjugateVandermonde e α).det * (x.coeff j : ZMod m) = 0 := by
        simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hadj j
      exact hdet.mul_right_eq_zero.mp hj
    choose q hq using hdvd
    let y : Cyclotomic e := (zetaBasis e).equivFun.symm q
    refine ⟨y, ?_⟩
    ext j
    have hyj : y.coeff j = q j := by
      rw [← zetaBasis_repr_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    have hmcast : (m : Cyclotomic e) = ((m : ℤ) : Cyclotomic e) := by simp
    rw [hmcast, coeff_intCast_mul, hyj, hq j]
  · rintro ⟨y, rfl⟩
    rw [← conjugateResiduesOfIsRootRingHom_apply hα, map_mul, map_natCast]
    ext j
    simp

/-- For any modulus `m` coprime to `e` and any root `α : ZMod m` of `cyclotomic e (ZMod m)`, the
quotient `Cyclotomic e ⧸ Ideal.span {(m : Cyclotomic e)}` is canonically isomorphic as a ring to
`Fin e.totient → ZMod m`. -/
noncomputable def quotientSpanNatCastEquivPiZMod (hme : m.Coprime e) {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    (Cyclotomic e ⧸ Ideal.span {(m : Cyclotomic e)}) ≃+* (Fin e.totient → ZMod m) :=
  (Ideal.quotEquivOfEq (ker_conjugateResiduesOfIsRootRingHom hme hα).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := conjugateResiduesOfIsRootRingHom hα)
      (conjugateResidues_surjective hme hα))

/-- Definitional unfolding of `quotientSpanNatCastEquivPiZMod` via the first isomorphism theorem. -/
theorem quotientSpanNatCastEquivPiZMod_def (hme : m.Coprime e) {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) :
    quotientSpanNatCastEquivPiZMod hme hα =
      (Ideal.quotEquivOfEq (ker_conjugateResiduesOfIsRootRingHom hme hα).symm).trans
        (RingHom.quotientKerEquivOfSurjective (f := conjugateResiduesOfIsRootRingHom hα)
          (conjugateResidues_surjective hme hα)) := by
  rfl

/-- Evaluating `quotientSpanNatCastEquivPiZMod` on the residue class of `x` yields
`conjugateResidues α x`. -/
@[simp, grind =]
theorem quotientSpanNatCastEquivPiZMod_mk (hme : m.Coprime e) {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) (x : Cyclotomic e) :
    quotientSpanNatCastEquivPiZMod hme hα
        (Ideal.Quotient.mk (Ideal.span {(m : Cyclotomic e)}) x) =
      conjugateResidues α x := by
  rfl

/-- For any root `α : ZMod m` of `cyclotomic e (ZMod m)`, the `j`-th coordinate of
`conjugateResidues α x` equals `reduce m α` applied to the `j`-th coprime power substitution
`powRingHom (coprime_primitiveExponent e j) x`. -/
@[scoped grind =]
theorem conjugateResidues_apply_eq_reduce_powRingHom {α : ZMod m}
    (hα : (_root_.Polynomial.cyclotomic e (ZMod m)).IsRoot α) (x : Cyclotomic e)
    (j : Fin e.totient) :
    conjugateResidues α x j = reduce m α (powRingHom (coprime_primitiveExponent e j) x) := by
  rw [conjugateResidues_apply, conjugateRoot_def,
    ← reduce_powRingHom (coprime_primitiveExponent e j) (eval₂_cyclotomic_int_of_isRoot hα)]

/-- Over `ZMod p` for a prime `p` coprime to `e`, any root `α : ZMod p` of
`cyclotomic e (ZMod p)` is a primitive `e`-th root of unity. -/
theorem isPrimitiveRoot_of_isRoot_cyclotomic_zmod {p : ℕ} [Fact p.Prime] (hpe : p.Coprime e)
    {α : ZMod p} (hα : (_root_.Polynomial.cyclotomic e (ZMod p)).IsRoot α) :
    IsPrimitiveRoot α e := by
  have he_ne : (e : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ e := (ZMod.natCast_eq_zero_iff e p).mp h0
    exact (Fact.out : p.Prime).not_dvd_one
      (hpe.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
  have : NeZero (e : ZMod p) := ⟨he_ne⟩
  exact isRoot_cyclotomic_iff.mp hα

/-- Over `ZMod p` (`p` prime, `p.Coprime e`), Cramer inversion `liftResidues` at any root
`α : ZMod p` of `cyclotomic e (ZMod p)` recovers the reduced power-basis coordinates of `x`. -/
@[scoped grind =]
theorem liftResidues_conjugateResidues_of_isRoot {p : ℕ} [Fact p.Prime] (hpe : p.Coprime e)
    {α : ZMod p} (hα : (_root_.Polynomial.cyclotomic e (ZMod p)).IsRoot α)
    (x : Cyclotomic e) (j : Fin e.totient) :
    liftResidues e α (conjugateResidues α x) j = ((x.coeff j : ℤ) : ZMod p) :=
  liftResidues_conjugateResidues (isPrimitiveRoot_of_isRoot_cyclotomic_zmod hpe hα) x j

/-- Over `ZMod p` (`p` prime, `p.Coprime e`), balanced Vandermonde Cramer reconstruction `lift` at
any root `α : ZMod p` of `cyclotomic e (ZMod p)` uniquely recovers `x : Cyclotomic e` whenever
`2 * (x.coeff j).natAbs < p` for all `j : Fin e.totient`. -/
@[scoped grind =]
theorem lift_conjugateResidues_of_isRoot {p : ℕ} [Fact p.Prime] (hpe : p.Coprime e)
    {α : ZMod p} (hα : (_root_.Polynomial.cyclotomic e (ZMod p)).IsRoot α) {x : Cyclotomic e}
    (hx : ∀ j : Fin e.totient, 2 * (x.coeff j).natAbs < p) :
    lift e α (conjugateResidues α x) = x :=
  lift_conjugateResidues (isPrimitiveRoot_of_isRoot_cyclotomic_zmod hpe hα) hx

/-- Over `ZMod p` (`p` prime, `p.Coprime e`), two cyclotomic integers with balanced coordinates
`2 * |c_j| < p` and equal conjugate residue tuples at a root `α` of `Φ_e` are equal. -/
theorem eq_of_conjugateResidues_eq_of_isRoot {p : ℕ} [Fact p.Prime] (hpe : p.Coprime e)
    {α : ZMod p} (hα : (_root_.Polynomial.cyclotomic e (ZMod p)).IsRoot α) {x y : Cyclotomic e}
    (hx : ∀ j : Fin e.totient, 2 * (x.coeff j).natAbs < p)
    (hy : ∀ j : Fin e.totient, 2 * (y.coeff j).natAbs < p)
    (h : conjugateResidues α x = conjugateResidues α y) : x = y :=
  eq_of_conjugateResidues_eq (isPrimitiveRoot_of_isRoot_cyclotomic_zmod hpe hα) hx hy h

end ModularSplitting

section CompositeModulusWitness

/-- The composite residue ring `ZMod 65` is not an integral domain (`5 * 13 = 0` in `ZMod 65`). -/
theorem not_isDomain_zmod_sixtyFive : ¬ IsDomain (ZMod 65) := by
  intro hdom
  have hzero : (5 : ZMod 65) * (13 : ZMod 65) = 0 := by decide
  rcases mul_eq_zero.mp hzero with h5 | h13
  · exact (by decide : (5 : ZMod 65) ≠ 0) h5
  · exact (by decide : (13 : ZMod 65) ≠ 0) h13

/-- The residue `8 : ZMod 65` is a root of the fourth cyclotomic polynomial `Φ_4(X) = X^2 + 1`
over the composite ring `ZMod 65`. -/
theorem isRoot_cyclotomic_four_zmod_sixtyFive_eight :
    (_root_.Polynomial.cyclotomic 4 (ZMod 65)).IsRoot (8 : ZMod 65) := by
  have h4 : _root_.Polynomial.cyclotomic 4 (ZMod 65) = 1 + X ^ 2 := by
    simpa [show (4 : ℕ) = 2 ^ (1 + 1) from rfl, Finset.sum_range_succ, add_comm] using
      (_root_.Polynomial.cyclotomic_prime_pow_eq_geom_sum
        (R := ZMod 65) (n := 1) Nat.prime_two)
  rw [IsRoot.def, h4, eval_add, eval_one, eval_pow, eval_X]
  decide

/-- Non-domain composite-modulus instantiation of `quotientSpanNatCastEquivPiZMod`: the Gaussian
integer quotient `Cyclotomic 4 ⧸ (65)` splits as `Fin 2 → ZMod 65`. -/
noncomputable def quotientSixtyFiveCyclotomicFourEquiv :
    (Cyclotomic 4 ⧸ Ideal.span {(65 : Cyclotomic 4)}) ≃+* (Fin 2 → ZMod 65) :=
  quotientSpanNatCastEquivPiZMod (by decide : (65 : ℕ).Coprime 4)
    isRoot_cyclotomic_four_zmod_sixtyFive_eight

/-- Evaluating `quotientSixtyFiveCyclotomicFourEquiv` on the class of `x` yields
`conjugateResidues (8 : ZMod 65) x`. -/
@[simp, grind =]
theorem quotientSixtyFiveCyclotomicFourEquiv_mk (x : Cyclotomic 4) :
    quotientSixtyFiveCyclotomicFourEquiv (Ideal.Quotient.mk _ x) =
      conjugateResidues (8 : ZMod 65) x := by
  rfl

end CompositeModulusWitness

section CoprimeTensor

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- For coprime nonzero conductors `m` and `n`, the tensor product of exact cyclotomic integer rings
`Cyclotomic m ⊗[ℤ] Cyclotomic n` is canonically isomorphic to `Cyclotomic (m * n)`. -/
noncomputable def coprimeTensorEquiv (hmn : m.Coprime n) :
    (Cyclotomic m ⊗[ℤ] Cyclotomic n) ≃+* Cyclotomic (m * n) :=
  ((Algebra.TensorProduct.congr
      (AlgEquiv.ofCommutes (equivAdjoinRoot (e := m)) (fun z ↦ map_intCast _ z))
      (AlgEquiv.ofCommutes (equivAdjoinRoot (e := n)) (fun z ↦ map_intCast _ z))).trans
    (PaperLib.AdjoinRoot.cyclotomicCoprimeTensorAlgEquiv ℤ hmn)).toRingEquiv.trans
    (equivAdjoinRoot (e := m * n)).symm

/-- Definitional unfolding of `coprimeTensorEquiv` via `equivAdjoinRoot` and
`PaperLib.AdjoinRoot.cyclotomicCoprimeTensorAlgEquiv`. -/
theorem coprimeTensorEquiv_def (hmn : m.Coprime n) :
    coprimeTensorEquiv hmn =
      ((Algebra.TensorProduct.congr
          (AlgEquiv.ofCommutes (equivAdjoinRoot (e := m)) (fun z ↦ map_intCast _ z))
          (AlgEquiv.ofCommutes (equivAdjoinRoot (e := n)) (fun z ↦ map_intCast _ z))).trans
        (PaperLib.AdjoinRoot.cyclotomicCoprimeTensorAlgEquiv ℤ hmn)).toRingEquiv.trans
        (equivAdjoinRoot (e := m * n)).symm := by
  rfl

/-- Image of `zeta m ⊗ₜ 1` under `coprimeTensorEquiv`. -/
@[simp, grind =]
theorem coprimeTensorEquiv_zeta_tmul_one (hmn : m.Coprime n) :
    coprimeTensorEquiv hmn (zeta m ⊗ₜ[ℤ] 1) = zeta (m * n) ^ n := by
  simp only [coprimeTensorEquiv_def, RingEquiv.coe_trans, RingEquiv.coe_mk,
    AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe, AlgEquiv.coe_trans, Function.comp_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    map_one, PaperLib.AdjoinRoot.cyclotomicCoprimeTensorAlgEquiv_tmul, mul_one]
  change (equivAdjoinRoot (e := m * n)).symm
      (PaperLib.AdjoinRoot.cyclotomicTowerLeft ℤ (equivAdjoinRoot (zeta m))) = zeta (m * n) ^ n
  simp only [equivAdjoinRoot_apply, toAdjoinRoot_zeta,
    PaperLib.AdjoinRoot.cyclotomicTowerLeft_root, map_pow, equivAdjoinRoot_symm_root]

/-- Image of `1 ⊗ₜ zeta n` under `coprimeTensorEquiv`. -/
@[simp, grind =]
theorem coprimeTensorEquiv_one_tmul_zeta (hmn : m.Coprime n) :
    coprimeTensorEquiv hmn (1 ⊗ₜ[ℤ] zeta n) = zeta (m * n) ^ m := by
  simp only [coprimeTensorEquiv_def, RingEquiv.coe_trans, RingEquiv.coe_mk,
    AlgEquiv.toEquiv_eq_coe, EquivLike.coe_coe, AlgEquiv.coe_trans, Function.comp_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    map_one, PaperLib.AdjoinRoot.cyclotomicCoprimeTensorAlgEquiv_tmul, one_mul]
  change (equivAdjoinRoot (e := m * n)).symm
      (PaperLib.AdjoinRoot.cyclotomicTowerRight ℤ (equivAdjoinRoot (zeta n))) = zeta (m * n) ^ m
  simp only [equivAdjoinRoot_apply, toAdjoinRoot_zeta,
    PaperLib.AdjoinRoot.cyclotomicTowerRight_root, map_pow, equivAdjoinRoot_symm_root]

/-- Explicit Bézout formula for the inverse of `coprimeTensorEquiv` on `zeta (m * n)`. -/
theorem coprimeTensorEquiv_symm_zeta_of_modEq (hmn : m.Coprime n)
    {a b : ℕ} (hab : n * a + m * b ≡ 1 [MOD m * n]) :
    (coprimeTensorEquiv hmn).symm (zeta (m * n)) =
      (zeta m ^ a) ⊗ₜ[ℤ] (zeta n ^ b) := by
  apply (coprimeTensorEquiv hmn).injective
  have hpow : ((zeta m ^ a) ⊗ₜ[ℤ] (zeta n ^ b)) =
      ((zeta m ⊗ₜ[ℤ] (1 : Cyclotomic n)) ^ a) * (((1 : Cyclotomic m) ⊗ₜ[ℤ] zeta n) ^ b) := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [RingEquiv.apply_symm_apply, hpow, map_mul, map_pow, map_pow,
    coprimeTensorEquiv_zeta_tmul_one, coprimeTensorEquiv_one_tmul_zeta,
    ← pow_mul, ← pow_mul, ← pow_add]
  have hz : zeta (m * n) ^ (m * n) = 1 := by
    apply toAdjoinRoot_injective
    rw [← toAdjoinRootRingHom_apply, map_pow, toAdjoinRootRingHom_apply, toAdjoinRoot_zeta,
      toAdjoinRoot_one]
    have hdvd : cyclotomic (m * n) ℤ ∣ X ^ (m * n) - 1 :=
      cyclotomic.dvd_X_pow_sub_one (m * n) ℤ
    rwa [← _root_.AdjoinRoot.mk_eq_zero, map_sub, map_pow, _root_.AdjoinRoot.mk_X, map_one,
      sub_eq_zero] at hdvd
  have hmod : n * a + m * b = (n * a + m * b) % (m * n) + (m * n) * ((n * a + m * b) / (m * n)) :=
    (Nat.mod_add_div _ _).symm
  rw [hmod, hab, pow_add, pow_mul, hz, one_pow, mul_one]
  by_cases hmn1 : m * n = 1
  · have htriv : zeta (m * n) = 1 := by simpa [hmn1] using hz
    simp [hmn1, htriv]
  · have hlt : 1 < m * n :=
      lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.mul_pos (NeZero.pos m) (NeZero.pos n)))
        (Ne.symm hmn1)
    rw [Nat.mod_eq_of_lt hlt, pow_one]

/-- On pure tensors `x ⊗ₜ[ℤ] y`, `coprimeTensorEquiv hmn` multiplies the conductor-tower embeddings
`subringHom (dvd_mul_right m n) x` and `subringHom (dvd_mul_left n m) y`. -/
@[grind =]
theorem coprimeTensorEquiv_tmul (hmn : m.Coprime n) (x : Cyclotomic m) (y : Cyclotomic n) :
    coprimeTensorEquiv hmn (x ⊗ₜ[ℤ] y) =
      subringHom (dvd_mul_right m n) x * subringHom (dvd_mul_left n m) y := by
  have hl :
      (coprimeTensorEquiv hmn).toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom :
            Cyclotomic m →+* Cyclotomic m ⊗[ℤ] Cyclotomic n) =
        subringHom (dvd_mul_right m n) := by
    refine ringHom_ext ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeLeftRingHom_apply, coprimeTensorEquiv_zeta_tmul_one,
      subringHom_zeta, Nat.mul_div_cancel_left n (NeZero.pos m)]
  have hr :
      (coprimeTensorEquiv hmn).toRingHom.comp
          (Algebra.TensorProduct.includeRight.toRingHom :
            Cyclotomic n →+* Cyclotomic m ⊗[ℤ] Cyclotomic n) =
        subringHom (dvd_mul_left n m) := by
    refine ringHom_ext ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply,
      coprimeTensorEquiv_one_tmul_zeta, subringHom_zeta, Nat.mul_div_cancel m (NeZero.pos n)]
  have hxy : x ⊗ₜ[ℤ] y = (x ⊗ₜ[ℤ] (1 : Cyclotomic n)) * ((1 : Cyclotomic m) ⊗ₜ[ℤ] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hxy, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl x) (DFunLike.congr_fun hr y)

end CoprimeTensor

section NonCoprimeCounterexample

/-- The tensor product `Cyclotomic 2 ⊗[ℤ] Cyclotomic 2` is free of `ℤ`-rank `1`, strictly smaller
than `Module.finrank ℤ (Cyclotomic 4) = 2`. -/
theorem finrank_tensor_two_two : Module.finrank ℤ (Cyclotomic 2 ⊗[ℤ] Cyclotomic 2) = 1 := by
  have h1 : Nat.totient 2 = 1 := by decide
  let e2 : Cyclotomic 2 ≃ₗ[ℤ] ℤ :=
    ((zetaBasis 2).reindex (finCongr h1)).equivFun.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  exact ((TensorProduct.congr e2 e2).trans (TensorProduct.lid ℤ ℤ)).finrank_eq.trans
    (Module.finrank_self ℤ)

/-- Without coprimality, `Cyclotomic 2 ⊗[ℤ] Cyclotomic 2` (`ℤ`-rank `1`) is not ring-isomorphic to
`Cyclotomic 4` (`ℤ`-rank `2`). -/
theorem isEmpty_ringEquiv_tensor_two_two_four :
    IsEmpty ((Cyclotomic 2 ⊗[ℤ] Cyclotomic 2) ≃+* Cyclotomic 4) := by
  refine ⟨fun e ↦ ?_⟩
  let eLin : (Cyclotomic 2 ⊗[ℤ] Cyclotomic 2) ≃ₗ[ℤ] Cyclotomic 4 :=
    AddEquiv.toIntLinearEquiv e.toAddEquiv
  let e2 : Cyclotomic 2 ≃ₗ[ℤ] AdjoinRoot (cyclotomic 2 ℤ) :=
    AddEquiv.toIntLinearEquiv (equivAdjoinRoot (e := 2)).toAddEquiv
  let e4 : Cyclotomic 4 ≃ₗ[ℤ] AdjoinRoot (cyclotomic 4 ℤ) :=
    AddEquiv.toIntLinearEquiv (equivAdjoinRoot (e := 4)).toAddEquiv
  let eAll :
      (AdjoinRoot (cyclotomic 2 ℤ) ⊗[ℤ] AdjoinRoot (cyclotomic 2 ℤ)) ≃ₗ[ℤ]
        AdjoinRoot (cyclotomic 4 ℤ) :=
    (TensorProduct.congr e2.symm e2.symm).trans (eLin.trans e4)
  let pb2 := _root_.AdjoinRoot.powerBasis' (cyclotomic.monic 2 ℤ)
  let pb4 := _root_.AdjoinRoot.powerBasis' (cyclotomic.monic 4 ℤ)
  let bLeft := pb2.basis.tensorProduct pb2.basis
  have hcard : Fintype.card (Fin pb2.dim × Fin pb2.dim) = Fintype.card (Fin pb4.dim) :=
    Fintype.card_congr (Module.Basis.indexEquiv bLeft (pb4.basis.map eAll.symm))
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hd2 : pb2.dim = 1 := by
    rw [_root_.AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]
    decide
  have hd4 : pb4.dim = 2 := by
    rw [_root_.AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic]
    decide
  rw [hd2, hd4] at hcard
  omega

end NonCoprimeCounterexample

end PaperLib.Cyclotomic
