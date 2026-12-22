module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Thomas Polarization Identity, Hypermatrix Multilinear Forms, and Mode-`k` Congruence

This module builds characteristic-zero and torsion-free polarization lifts on top of
`TauCeti.fwdDiffList` and `MultilinearMap.IsSymmetric.fwdDiffList_ofFn_evalDiag`, together with the
multilinear form, submodule restriction, and mode-`k` matrix congruence calculus for order-`k`
hypermatrices (`Hypermatrix k V R`):

1. **Thomas's polarization identity and torsion-free diagonal rigidity (`MultilinearMap`)**:
   Thomas's integral polarization identity `MultilinearMap.thomas_polarization_smul` over arbitrary
   semirings via `TauCeti.fwdDiffList`, characteristic-zero field inversion
   `MultilinearMap.thomas_polarization` without requiring an explicit `[Module ℚ F]` instance, and
   diagonal uniqueness `MultilinearMap.eq_of_diag_eq` for symmetric multilinear maps into
   additively torsion-free codomains (including non-`ℚ`-modules such as `ℤ`).
2. **Hypermatrix multilinear forms, submodule restriction, and mode-`k` congruence
   (`Hypermatrix`)**:
   Canonical `k`-multilinear form `Hypermatrix.toMultilinearMap` for `A : Hypermatrix k V R`,
   diagonal specialization `Hypermatrix.toMultilinearMap_diag` recovering `A.eval`, symmetry
   preservation `Hypermatrix.IsSymmetric.toMultilinearMap`, algebraic linearity laws, diagonal
   uniqueness `Hypermatrix.toMultilinearMap_eq_of_eval_eq`, submodule restriction
   `Hypermatrix.restrictSubmodule` and subspace diagonal rigidity
   `Hypermatrix.toMultilinearMap_eq_on_submodule_of_eval_eq`, and mode-`k` matrix congruence
   `Hypermatrix.congruenceTransform` with functoriality under matrix identity and multiplication,
   evaluation covariance `Hypermatrix.congruenceTransform_eval`, and symmetry preservation.
3. **Positive and sharpness witnesses**:
   Explicit evaluation of Thomas's polarization identity on symmetric trilinear forms over `ℚ`/`ℝ`,
   mode-`k` congruence witness on order-`3` hypermatrices, and sharpness counterexamples showing
   failure of diagonal uniqueness when `MultilinearMap.IsSymmetric` or `Hypermatrix.IsSymmetric` is
   omitted.

## Main declarations

* `MultilinearMap.thomas_polarization_smul`, `MultilinearMap.thomas_polarization`,
  `MultilinearMap.eq_of_diag_eq`: Thomas's polarization identities and torsion-free diagonal
  recovery of symmetric multilinear maps via `TauCeti.fwdDiffList`.
* `Hypermatrix.toMultilinearMap`, `Hypermatrix.toMultilinearMap_def`,
  `Hypermatrix.toMultilinearMap_apply`, `Hypermatrix.toMultilinearMap_diag`,
  `Hypermatrix.IsSymmetric.toMultilinearMap`, `Hypermatrix.toMultilinearMap_zero`,
  `Hypermatrix.toMultilinearMap_add`, `Hypermatrix.toMultilinearMap_neg`,
  `Hypermatrix.toMultilinearMap_sub`, `Hypermatrix.toMultilinearMap_smul`,
  `Hypermatrix.toMultilinearMap_eq_of_eval_eq`: multilinear form associated to a hypermatrix and
  diagonal uniqueness.
* `Hypermatrix.restrictSubmodule`, `Hypermatrix.restrictSubmodule_def`,
  `Hypermatrix.restrictSubmodule_apply`, `Hypermatrix.restrictSubmodule_diag`,
  `Hypermatrix.IsSymmetric.restrictSubmodule`, `Hypermatrix.restrictSubmodule_eq_of_eval_eq`,
  `Hypermatrix.toMultilinearMap_eq_on_submodule_of_eval_eq`: restriction of hypermatrix multilinear
  forms to submodules and subspace diagonal uniqueness.
* `Hypermatrix.congruenceTransform`, `Hypermatrix.congruenceTransform_def`,
  `Hypermatrix.congruenceTransform_apply`, `Hypermatrix.IsSymmetric.congruenceTransform`,
  `Hypermatrix.congruenceTransform_toMultilinearMap`, `Hypermatrix.congruenceTransform_eval`,
  `Hypermatrix.congruenceTransform_one`, `Hypermatrix.congruenceTransform_mul`,
  `Hypermatrix.congruenceTransform_zero`, `Hypermatrix.congruenceTransform_add`,
  `Hypermatrix.congruenceTransform_neg`, `Hypermatrix.congruenceTransform_sub`,
  `Hypermatrix.congruenceTransform_smul`: mode-`k` matrix congruence transformation of
  hypermatrices and its covariance laws.
* `MultilinearMap.thomas_polarization_mkPiAlgebra_fin_three`,
  `MultilinearMap.thomas_polarization_allOnesTensor_fin_three_real`,
  `MultilinearMap.exists_not_isSymmetric_diag_eq_ne`,
  `Hypermatrix.exists_not_isSymmetric_eval_eq_toMultilinearMap_ne`,
  `Hypermatrix.congruenceTransform_allOnesTensor_fin_two`: positive and sharpness witnesses.

## References

* Joshua Cooper, Zhibin Du, *Determinants of Steiner Distance Hypermatrices*, arXiv:2505.10501
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace MultilinearMap

/-! ### Section 1: Thomas's polarization identity and torsion-free diagonal rigidity -/

section ThomasPolarization

/-- **Thomas's polarization identity (integral form)**: for a symmetric `k`-multilinear map `u`
over a semiring `K` and any tuple `x : Fin k → E`, `(k!) • u x` equals the multi-increment forward
difference `TauCeti.fwdDiffList (List.ofFn x) (fun y ↦ u (fun _ ↦ y)) 0`. -/
theorem thomas_polarization_smul {K E F : Type*} [Semiring K] [AddCommMonoid E] [Module K E]
    [AddCommGroup F] [Module K F] {k : ℕ} {u : MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ E) F}
    (hu : u.IsSymmetric) (x : Fin k → E) :
    (Nat.factorial k) • u x =
      TauCeti.fwdDiffList (List.ofFn x) (fun y ↦ u (fun _ ↦ y)) 0 :=
  (hu.fwdDiffList_ofFn_evalDiag x 0).symm

/-- **Thomas's polarization identity (field form)**: over a field `K` of characteristic zero, any
symmetric `k`-multilinear map `u` is recovered explicitly from its diagonal `y ↦ u (fun _ ↦ y)`
by dividing `TauCeti.fwdDiffList (List.ofFn x) (fun y ↦ u (fun _ ↦ y)) 0` by `k!`. -/
theorem thomas_polarization {K E F : Type*} [Field K] [CharZero K] [AddCommMonoid E]
    [Module K E] [AddCommGroup F] [Module K F] {k : ℕ}
    {u : MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ E) F} (hu : u.IsSymmetric) (x : Fin k → E) :
    u x = ((Nat.factorial k : K)⁻¹) •
      TauCeti.fwdDiffList (List.ofFn x) (fun y ↦ u (fun _ ↦ y)) 0 := by
  have hk : (Nat.factorial k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← thomas_polarization_smul hu x, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ hk]

/-- Two symmetric `k`-multilinear maps into an additively torsion-free module `F` that agree on
all diagonal inputs `fun _ ↦ y` are equal. -/
theorem eq_of_diag_eq {K E F : Type*} [Semiring K] [AddCommMonoid E] [Module K E]
    [AddCommGroup F] [Module K F] [IsAddTorsionFree F] {k : ℕ}
    {u₁ u₂ : MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ E) F}
    (hu₁ : u₁.IsSymmetric) (hu₂ : u₂.IsSymmetric)
    (hdiag : ∀ y : E, u₁ (fun _ ↦ y) = u₂ (fun _ ↦ y)) : u₁ = u₂ := by
  ext x
  refine (AddCommute.all (u₁ x) (u₂ x)).eq_of_nsmul_eq_nsmul (Nat.factorial_ne_zero k) ?_
  rw [thomas_polarization_smul hu₁ x, thomas_polarization_smul hu₂ x]
  simp_rw [hdiag]

end ThomasPolarization

end MultilinearMap

namespace Hypermatrix

/-! ### Section 2: Hypermatrix multilinear forms and submodule restriction -/

section MultilinearForm

private lemma prod_update_apply {k : ℕ} {V R : Type*} [CommSemiring R]
    (x : Fin k → (V → R)) (j₀ : Fin k) (w : V → R) (m : Fin k → V) :
    (∏ j : Fin k, Function.update x j₀ w j (m j)) =
      w (m j₀) * ∏ j ∈ Finset.univ.erase j₀, x j (m j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Canonical `k`-multilinear form `(V → R)^k → R` associated to `A : Hypermatrix k V R`. -/
def toMultilinearMap {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ (V → R)) R where
  toFun x := ∑ m : Fin k → V, A m * ∏ j : Fin k, x j (m j)
  map_update_add' {dec} x j₀ u v := by
    have hdec : dec = instDecidableEqFin k := Subsingleton.elim _ _
    subst hdec
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans Finset.sum_add_distrib
    rw [prod_update_apply x j₀ (u + v), prod_update_apply x j₀ u, prod_update_apply x j₀ v]
    simp [mul_add, add_mul]
  map_update_smul' {dec} x j₀ c u := by
    have hdec : dec = instDecidableEqFin k := Subsingleton.elim _ _
    subst hdec
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [prod_update_apply x j₀ (c • u), prod_update_apply x j₀ u]
    simp [mul_left_comm, mul_assoc]

/-- Underlying function-level definition of `Hypermatrix.toMultilinearMap`. -/
theorem toMultilinearMap_def {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) :
    (A.toMultilinearMap : (Fin k → (V → R)) → R) =
      fun x ↦ ∑ m : Fin k → V, A m * ∏ j : Fin k, x j (m j) := by rfl

/-- Pointwise evaluation of `Hypermatrix.toMultilinearMap`. -/
@[simp, grind =]
theorem toMultilinearMap_apply {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) (x : Fin k → (V → R)) :
    A.toMultilinearMap x = ∑ m : Fin k → V, A m * ∏ j : Fin k, x j (m j) := by rfl

/-- Evaluating `A.toMultilinearMap` on a constant tuple `fun _ ↦ x` recovers `A.eval x`. -/
theorem toMultilinearMap_diag {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) (x : V → R) :
    A.toMultilinearMap (fun _ ↦ x) = A.eval x := by
  rw [toMultilinearMap_apply, eval_def]

/-- Mode-permutation symmetry of a hypermatrix `A` implies symmetry of `A.toMultilinearMap`. -/
theorem IsSymmetric.toMultilinearMap {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    {A : Hypermatrix k V R} (hA : A.IsSymmetric) : A.toMultilinearMap.IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ x
  rw [toMultilinearMap_apply, toMultilinearMap_apply]
  let e : (Fin k → V) ≃ (Fin k → V) :=
    { toFun := fun m ↦ m ∘ σ
      invFun := fun m ↦ m ∘ σ.symm
      left_inv := fun m ↦ funext fun j ↦ by simp
      right_inv := fun m ↦ funext fun j ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hAm : A (m ∘ σ) = A m := hA σ m
  have hprod : (∏ j : Fin k, x (σ j) (m (σ j))) = ∏ j : Fin k, x j (m j) :=
    Fintype.prod_equiv σ (fun j ↦ x (σ j) (m (σ j))) (fun j ↦ x j (m j)) fun _ ↦ rfl
  simpa [e, hAm] using congrArg (A m * ·) hprod

/-- The multilinear form of the zero hypermatrix is `0`. -/
@[simp]
theorem toMultilinearMap_zero {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] :
    (0 : Hypermatrix k V R).toMultilinearMap = 0 := by
  ext x
  simp

/-- `Hypermatrix.toMultilinearMap` preserves addition. -/
theorem toMultilinearMap_add {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A B : Hypermatrix k V R) :
    (A + B).toMultilinearMap = A.toMultilinearMap + B.toMultilinearMap := by
  ext x
  simp [add_mul, Finset.sum_add_distrib]

/-- `Hypermatrix.toMultilinearMap` preserves negation over commutative rings. -/
theorem toMultilinearMap_neg {k : ℕ} {V R : Type*} [Fintype V] [CommRing R]
    (A : Hypermatrix k V R) :
    (-A).toMultilinearMap = -A.toMultilinearMap := by
  ext x
  simp

/-- `Hypermatrix.toMultilinearMap` preserves subtraction over commutative rings. -/
theorem toMultilinearMap_sub {k : ℕ} {V R : Type*} [Fintype V] [CommRing R]
    (A B : Hypermatrix k V R) :
    (A - B).toMultilinearMap = A.toMultilinearMap - B.toMultilinearMap := by
  ext x
  simp [sub_mul, Finset.sum_sub_distrib]

/-- `Hypermatrix.toMultilinearMap` preserves scalar multiplication. -/
theorem toMultilinearMap_smul {k : ℕ} {V R S : Type*} [Fintype V] [CommSemiring R]
    [Monoid S] [DistribMulAction S R] [IsScalarTower S R R] [SMulCommClass R S R]
    (c : S) (A : Hypermatrix k V R) :
    (c • A).toMultilinearMap = c • A.toMultilinearMap := by
  ext x
  simp [smul_mul_assoc, Finset.smul_sum]

/-- Two symmetric hypermatrices over an additively torsion-free commutative ring `R` whose
homogeneous forms `eval` agree on all vectors induce the same multilinear form. -/
theorem toMultilinearMap_eq_of_eval_eq {k : ℕ} {V R : Type*} [Fintype V]
    [CommRing R] [IsAddTorsionFree R] {A B : Hypermatrix k V R}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (heq : ∀ x : V → R, A.eval x = B.eval x) :
    A.toMultilinearMap = B.toMultilinearMap := by
  refine MultilinearMap.eq_of_diag_eq hA.toMultilinearMap hB.toMultilinearMap fun x ↦ ?_
  rw [toMultilinearMap_diag, toMultilinearMap_diag, heq x]

/-- Restriction of `A.toMultilinearMap` to a submodule `W ≤ V → R` in every coordinate. -/
def restrictSubmodule {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) (W : Submodule R (V → R)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ W) R :=
  A.toMultilinearMap.compLinearMap (fun _ ↦ W.subtype)

/-- Definitional unfolding of `Hypermatrix.restrictSubmodule`. -/
theorem restrictSubmodule_def {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) (W : Submodule R (V → R)) :
    A.restrictSubmodule W = A.toMultilinearMap.compLinearMap (fun _ ↦ W.subtype) := by rfl

/-- Pointwise evaluation of `Hypermatrix.restrictSubmodule`. -/
@[simp, grind =]
theorem restrictSubmodule_apply {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) (W : Submodule R (V → R)) (x : Fin k → W) :
    A.restrictSubmodule W x = A.toMultilinearMap (fun j ↦ (x j : V → R)) := by rfl

/-- Evaluating `A.restrictSubmodule W` on a constant tuple `fun _ ↦ x` recovers `A.eval x`. -/
theorem restrictSubmodule_diag {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix k V R) (W : Submodule R (V → R)) (x : W) :
    A.restrictSubmodule W (fun _ ↦ x) = A.eval (x : V → R) := by
  rw [restrictSubmodule_apply, toMultilinearMap_diag]

/-- Symmetry of `A` transfers to `A.restrictSubmodule W`. -/
theorem IsSymmetric.restrictSubmodule {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    {A : Hypermatrix k V R} (hA : A.IsSymmetric) (W : Submodule R (V → R)) :
    (A.restrictSubmodule W).IsSymmetric := by
  rw [MultilinearMap.isSymmetric_iff]
  intro σ x
  rw [restrictSubmodule_apply, restrictSubmodule_apply]
  exact hA.toMultilinearMap.apply_comp σ (fun j ↦ (x j : V → R))

/-- Two symmetric hypermatrices over an additively torsion-free commutative ring `R` whose
homogeneous forms `eval` agree on a submodule `W` induce equal restrictions to `W`. -/
theorem restrictSubmodule_eq_of_eval_eq {k : ℕ} {V R : Type*} [Fintype V]
    [CommRing R] [IsAddTorsionFree R] {A B : Hypermatrix k V R}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (W : Submodule R (V → R))
    (heq : ∀ x ∈ W, A.eval x = B.eval x) :
    A.restrictSubmodule W = B.restrictSubmodule W := by
  refine MultilinearMap.eq_of_diag_eq (hA.restrictSubmodule W) (hB.restrictSubmodule W)
    fun x ↦ ?_
  rw [restrictSubmodule_diag, restrictSubmodule_diag]
  exact heq x.val x.property

/-- If two symmetric hypermatrices `A` and `B` over an additively torsion-free commutative ring `R`
have equal homogeneous forms `A.eval x = B.eval x` for all `x ∈ W`, then `A.toMultilinearMap` and
`B.toMultilinearMap` agree on all tuples taking values in `W`. -/
theorem toMultilinearMap_eq_on_submodule_of_eval_eq {k : ℕ} {V R : Type*} [Fintype V]
    [CommRing R] [IsAddTorsionFree R] {A B : Hypermatrix k V R}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {W : Submodule R (V → R)}
    (heq : ∀ x ∈ W, A.eval x = B.eval x) (x : Fin k → V → R) (hx : ∀ j, x j ∈ W) :
    A.toMultilinearMap x = B.toMultilinearMap x := by
  have hres := DFunLike.congr_fun (restrictSubmodule_eq_of_eval_eq hA hB W heq)
    (fun j ↦ ⟨x j, hx j⟩)
  simpa [restrictSubmodule_apply] using hres

end MultilinearForm

/-! ### Section 3: Mode-`k` matrix congruence transformation -/

section Congruence

/-- Mode-`k` matrix congruence transformation of `B : Hypermatrix k W R` by `Z : Matrix W V R`,
defined entrywise by `(B.congruenceTransform Z) m = ∑ l : Fin k → W, B l * ∏ j, Z (l j) (m j)`. -/
def congruenceTransform {k : ℕ} {V W R : Type*} [Fintype W] [CommSemiring R]
    (B : Hypermatrix k W R) (Z : Matrix W V R) : Hypermatrix k V R :=
  fun m ↦ ∑ l : Fin k → W, B l * ∏ j : Fin k, Z (l j) (m j)

/-- Definitional unfolding of `Hypermatrix.congruenceTransform`. -/
theorem congruenceTransform_def {k : ℕ} {V W R : Type*} [Fintype W] [CommSemiring R]
    (B : Hypermatrix k W R) (Z : Matrix W V R) :
    B.congruenceTransform Z =
      fun m ↦ ∑ l : Fin k → W, B l * ∏ j : Fin k, Z (l j) (m j) := by rfl

/-- Entrywise evaluation of `Hypermatrix.congruenceTransform`. -/
@[simp, grind =]
theorem congruenceTransform_apply {k : ℕ} {V W R : Type*} [Fintype W] [CommSemiring R]
    (B : Hypermatrix k W R) (Z : Matrix W V R) (m : Fin k → V) :
    B.congruenceTransform Z m =
      ∑ l : Fin k → W, B l * ∏ j : Fin k, Z (l j) (m j) := by rfl

/-- Mode-`k` matrix congruence preserves hypermatrix symmetry. -/
theorem IsSymmetric.congruenceTransform {k : ℕ} {V W R : Type*} [Fintype W] [CommSemiring R]
    {B : Hypermatrix k W R} (hB : B.IsSymmetric) (Z : Matrix W V R) :
    (B.congruenceTransform Z).IsSymmetric := by
  rw [isSymmetric_iff]
  intro σ m
  rw [congruenceTransform_apply, congruenceTransform_apply]
  let e : (Fin k → W) ≃ (Fin k → W) :=
    { toFun := fun l ↦ l ∘ σ
      invFun := fun l ↦ l ∘ σ.symm
      left_inv := fun l ↦ funext fun j ↦ by simp
      right_inv := fun l ↦ funext fun j ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hBl : B (l ∘ σ) = B l := hB σ l
  have hprod : (∏ j : Fin k, Z (l (σ j)) (m (σ j))) = ∏ j : Fin k, Z (l j) (m j) :=
    Fintype.prod_equiv σ (fun j ↦ Z (l (σ j)) (m (σ j))) (fun j ↦ Z (l j) (m j)) fun _ ↦ rfl
  simpa [e, hBl] using congrArg (B l * ·) hprod

private lemma sum_prod_mul_prod {k : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (B : Hypermatrix k W R) (f : Fin k → W → V → R) (g : Fin k → V → R) :
    (∑ m : Fin k → V, (∑ l : Fin k → W, B l * ∏ j : Fin k, f j (l j) (m j)) *
        ∏ j : Fin k, g j (m j)) =
      ∑ l : Fin k → W, B l * ∏ j : Fin k, ∑ v : V, f j (l j) v * g j v := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  have hprod := (Fintype.prod_sum fun (j : Fin k) (v : V) ↦ f j (l j) v * g j v).symm
  simpa [Fintype.piFinset_univ, Finset.prod_mul_distrib] using hprod

/-- The multilinear form of `B.congruenceTransform Z` is the pullback of `B.toMultilinearMap`
along `Z.mulVecLin` in every coordinate. -/
theorem congruenceTransform_toMultilinearMap {k : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (B : Hypermatrix k W R) (Z : Matrix W V R) :
    (B.congruenceTransform Z).toMultilinearMap =
      B.toMultilinearMap.compLinearMap (fun _ ↦ Z.mulVecLin) := by
  ext x
  simp only [toMultilinearMap_apply, congruenceTransform_apply, MultilinearMap.compLinearMap_apply,
    Matrix.mulVecLin_apply]
  rw [sum_prod_mul_prod B (fun _ w v ↦ Z w v) x]
  simp only [Matrix.mulVec, dotProduct]

/-- Evaluating the homogeneous form of `B.congruenceTransform Z` at `x` equals `B.eval (Z *ᵥ x)`. -/
theorem congruenceTransform_eval {k : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (B : Hypermatrix k W R) (Z : Matrix W V R) (x : V → R) :
    (B.congruenceTransform Z).eval x = B.eval (Z *ᵥ x) := by
  rw [← toMultilinearMap_diag, congruenceTransform_toMultilinearMap,
    MultilinearMap.compLinearMap_apply, Matrix.mulVecLin_apply, toMultilinearMap_diag]

/-- Mode-`k` congruence by the identity matrix fixes every hypermatrix. -/
theorem congruenceTransform_one {k : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Hypermatrix k V R) :
    A.congruenceTransform (1 : Matrix V V R) = A := by
  funext m
  rw [congruenceTransform_apply, Finset.sum_eq_single m]
  · simp
  · intro l _ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hzero : (∏ i : Fin k, (1 : Matrix V V R) (l i) (m i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
    rw [hzero, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

/-- Mode-`k` congruence is contravariant (a right action) under matrix multiplication:
`(C.congruenceTransform Z₁).congruenceTransform Z₂ = C.congruenceTransform (Z₁ * Z₂)`. -/
theorem congruenceTransform_mul {k : ℕ} {U V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (C : Hypermatrix k W R) (Z₁ : Matrix W V R) (Z₂ : Matrix V U R) :
    (C.congruenceTransform Z₁).congruenceTransform Z₂ =
      C.congruenceTransform (Z₁ * Z₂) := by
  funext m
  simp only [congruenceTransform_apply]
  rw [sum_prod_mul_prod C (fun _ w v ↦ Z₁ w v) (fun j v ↦ Z₂ v (m j))]
  simp only [Matrix.mul_apply]

/-- Mode-`k` congruence of the zero hypermatrix is `0`. -/
@[simp]
theorem congruenceTransform_zero {k : ℕ} {V W R : Type*} [Fintype W] [CommSemiring R]
    (Z : Matrix W V R) :
    (0 : Hypermatrix k W R).congruenceTransform Z = 0 := by
  funext m
  simp

/-- Mode-`k` congruence distributes over hypermatrix addition. -/
theorem congruenceTransform_add {k : ℕ} {V W R : Type*} [Fintype W] [CommSemiring R]
    (B₁ B₂ : Hypermatrix k W R) (Z : Matrix W V R) :
    (B₁ + B₂).congruenceTransform Z =
      B₁.congruenceTransform Z + B₂.congruenceTransform Z := by
  funext m
  simp [add_mul, Finset.sum_add_distrib]

/-- Mode-`k` congruence preserves hypermatrix negation over commutative rings. -/
theorem congruenceTransform_neg {k : ℕ} {V W R : Type*} [Fintype W] [CommRing R]
    (B : Hypermatrix k W R) (Z : Matrix W V R) :
    (-B).congruenceTransform Z = -B.congruenceTransform Z := by
  funext m
  simp

/-- Mode-`k` congruence distributes over hypermatrix subtraction over commutative rings. -/
theorem congruenceTransform_sub {k : ℕ} {V W R : Type*} [Fintype W] [CommRing R]
    (B₁ B₂ : Hypermatrix k W R) (Z : Matrix W V R) :
    (B₁ - B₂).congruenceTransform Z =
      B₁.congruenceTransform Z - B₂.congruenceTransform Z := by
  funext m
  simp [sub_mul, Finset.sum_sub_distrib]

/-- Mode-`k` congruence commutes with scalar multiplication. -/
theorem congruenceTransform_smul {k : ℕ} {V W R S : Type*} [Fintype W] [CommSemiring R]
    [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    (c : S) (B : Hypermatrix k W R) (Z : Matrix W V R) :
    (c • B).congruenceTransform Z = c • B.congruenceTransform Z := by
  funext m
  simp [smul_mul_assoc, Finset.smul_sum]

end Congruence

end Hypermatrix

/-! ### Section 4: Concrete positive and sharpness witnesses -/

section Witnesses

namespace MultilinearMap

/-- Positive witness for Thomas's polarization identity on the symmetric trilinear product form
`MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ` evaluated at `![2, 3, 5]`. -/
theorem thomas_polarization_mkPiAlgebra_fin_three :
    ((Nat.factorial 3 : ℚ)⁻¹) •
        TauCeti.fwdDiffList (List.ofFn (![2, 3, 5] : Fin 3 → ℚ))
          (fun y : ℚ ↦ MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ (fun _ ↦ y)) 0 = 30 := by
  rw [← thomas_polarization (isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 3)) ![2, 3, 5]]
  norm_num [Fin.prod_univ_three]

/-- Positive witness for Thomas's polarization identity over `ℝ` on the symmetric trilinear form
associated to `Hypermatrix.allOnesTensor 3 (Fin 2)` evaluated at `![1, 2]`, `![3, 4]`, `![5, 6]`. -/
theorem thomas_polarization_allOnesTensor_fin_three_real :
    ((Nat.factorial 3 : ℝ)⁻¹) •
        TauCeti.fwdDiffList
          (List.ofFn (![ ![1, 2], ![3, 4], ![5, 6] ] : Fin 3 → Fin 2 → ℝ))
          (fun y : Fin 2 → ℝ ↦
            (Hypermatrix.allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).toMultilinearMap
              (fun _ ↦ y)) 0 = 231 := by
  let x : Fin 3 → Fin 2 → ℝ := ![ ![1, 2], ![3, 4], ![5, 6] ]
  have hsymm := (Hypermatrix.isSymmetric_allOnesTensor 3 (Fin 2) (R := ℝ)).toMultilinearMap
  rw [← thomas_polarization hsymm x]
  simp only [Hypermatrix.toMultilinearMap_apply, Hypermatrix.allOnesTensor_apply, one_mul]
  have hprod := (Fintype.prod_sum fun (j : Fin 3) (v : Fin 2) ↦ x j v).symm
  have hsum : (∑ m : Fin 3 → Fin 2, ∏ j : Fin 3, x j (m j)) =
      ∏ j : Fin 3, ∑ v : Fin 2, x j v := by
    simpa [Fintype.piFinset_univ] using hprod
  rw [hsum, Fin.prod_univ_three]
  norm_num [x, Fin.sum_univ_two]

/-- Sharpness witness: without symmetry, two bilinear maps on `ℚ²` can agree on all diagonal
inputs `fun _ ↦ y` while remaining distinct. -/
theorem exists_not_isSymmetric_diag_eq_ne :
    ∃ u₁ u₂ : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ Fin 2 → ℚ) ℚ,
      ¬ u₁.IsSymmetric ∧ u₂.IsSymmetric ∧
        (∀ y : Fin 2 → ℚ, u₁ (fun _ ↦ y) = u₂ (fun _ ↦ y)) ∧ u₁ ≠ u₂ := by
  refine ⟨asymBilinearFinTwo ℚ, (asymBilinearFinTwo ℚ).symmetrize,
    not_isSymmetric_asymBilinearFinTwo, isSymmetric_symmetrize _, fun y ↦ ?_, fun heq ↦ ?_⟩
  · have hdiag := congrFun (evalDiag_symmetrize (asymBilinearFinTwo ℚ)) y
    simp only [evalDiag_apply] at hdiag
    exact hdiag.symm
  · exact not_isSymmetric_asymBilinearFinTwo (heq ▸ isSymmetric_symmetrize _)

end MultilinearMap

namespace Hypermatrix

/-- Sharpness witness for `Hypermatrix.toMultilinearMap_eq_of_eval_eq`: without symmetry, two
order-`2` hypermatrices on `Fin 2` over `ℝ` can have identical quadratic forms `eval x` for all
`x : Fin 2 → ℝ` while inducing distinct bilinear maps. -/
theorem exists_not_isSymmetric_eval_eq_toMultilinearMap_ne :
    ∃ A B : Hypermatrix 2 (Fin 2) ℝ,
      ¬ A.IsSymmetric ∧ B.IsSymmetric ∧
        (∀ x : Fin 2 → ℝ, A.eval x = B.eval x) ∧
        A.toMultilinearMap ≠ B.toMultilinearMap := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let B : Hypermatrix 2 (Fin 2) ℝ :=
    (1 / 2 : ℝ) • (asymmNegWitness + fun m ↦ asymmNegWitness (m ∘ σ))
  have hBsymm : B.IsSymmetric := by
    rw [isSymmetric_iff]
    intro τ m
    have hτ : τ = 1 ∨ τ = σ := by revert τ; decide
    rcases hτ with rfl | rfl
    · rfl
    · simp [B, σ]
      ring
  refine ⟨asymmNegWitness, B, not_isSymmetric_asymmNegWitness, hBsymm, fun x ↦ ?_, fun heq ↦ ?_⟩
  · let e : (Fin 2 → Fin 2) ≃ (Fin 2 → Fin 2) :=
      { toFun := fun m ↦ m ∘ σ
        invFun := fun m ↦ m ∘ σ
        left_inv := fun m ↦ funext fun i ↦ by simp [σ]
        right_inv := fun m ↦ funext fun i ↦ by simp [σ] }
    have hswap : (∑ m : Fin 2 → Fin 2, asymmNegWitness (m ∘ σ) * ∏ j : Fin 2, x (m j)) =
        asymmNegWitness.eval x := by
      rw [← Equiv.sum_comp e.symm, eval_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : (e.symm m) ∘ σ = m := e.apply_symm_apply m
      have hprod : (∏ j : Fin 2, x (e.symm m j)) = ∏ j : Fin 2, x (m j) :=
        Fintype.prod_equiv σ (fun j ↦ x (m (σ j))) (fun j ↦ x (m j)) fun _ ↦ rfl
      rw [hm, hprod]
    have hBval : B.eval x =
        (1 / 2 : ℝ) * (asymmNegWitness.eval x +
          ∑ m : Fin 2 → Fin 2, asymmNegWitness (m ∘ σ) * ∏ j : Fin 2, x (m j)) := by
      rw [eval_def, eval_def]
      simp only [B, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        add_mul, Finset.sum_add_distrib]
    rw [hBval, hswap]
    ring
  · have hsymmA : asymmNegWitness.toMultilinearMap.IsSymmetric :=
      heq ▸ hBsymm.toMultilinearMap
    let v : Fin 2 → (Fin 2 → ℝ) := ![ ![1, 0], ![0, 1] ]
    have hcomp := hsymmA.apply_comp σ v
    have hlhs : asymmNegWitness.toMultilinearMap (v ∘ σ) = 0 := by
      rw [toMultilinearMap_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m 0 = 0 ∧ m 1 = 1
      · simp [Fin.prod_univ_two, v, σ, hm.1]
      · simp [asymmNegWitness_apply, hm]
    have hrhs : asymmNegWitness.toMultilinearMap v = -1 := by
      rw [toMultilinearMap_apply, Finset.sum_eq_single ![0, 1]]
      · simp [Fin.prod_univ_two, asymmNegWitness_apply, v]
      · intro m _ hne
        have hm : ¬ (m 0 = 0 ∧ m 1 = 1) := fun ⟨h0, h1⟩ ↦
          hne (funext fun i ↦ by fin_cases i <;> assumption)
        simp [asymmNegWitness_apply, hm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hlhs, hrhs] at hcomp
    norm_num at hcomp

/-- Positive congruence witness: mode-`3` congruence of `allOnesTensor 3 (Fin 2)` by the scaling
matrix `Matrix.diagonal ![2, 3]` over `ℚ` evaluates at `![1, 1]` to `125`. -/
theorem congruenceTransform_allOnesTensor_fin_two :
    ((allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℚ).congruenceTransform
      (Matrix.diagonal ![2, 3])).eval ![1, 1] = 125 := by
  rw [congruenceTransform_eval, eval_allOnesTensor]
  norm_num [Fin.sum_univ_two, Matrix.mulVec, dotProduct]

end Hypermatrix

end Witnesses
