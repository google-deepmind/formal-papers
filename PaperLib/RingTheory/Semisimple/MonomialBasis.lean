/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Semisimple.CentralIdempotent
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.TotallySplit

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Monomial Bases, Lagrange Projectors, and Commutative Semisimple Algebra Towers

This module develops monomial basis criteria via complete orthogonal idempotent families, explicit
one-layer and two-layer Lagrange interpolation projectors, canonical splitting and subalgebra tower
refinement over algebraically closed fields, and concrete witnesses and sharpness non-examples.

## Main declarations

* `Algebra.monomialEvalMatrix`, `CompleteOrthogonalIdempotents.basisMonomialsOfIsUnitDet`,
  `CompleteOrthogonalIdempotents.idem_eq_sum_inv_smul_monomial`,
  `CompleteOrthogonalIdempotents.monomial_mul_eq_sum`,
  `CompleteOrthogonalIdempotents.one_eq_sum_inv_smul_monomial`,
  `CompleteOrthogonalIdempotents.bilin_prod_pow_sum_smul`: monomial evaluation matrices and
  change-of-basis identities on Mathlib's `CompleteOrthogonalIdempotents`.
* `Algebra.lagrangeProjector`, `Algebra.lagrangeProjector_mul_idem`,
  `Algebra.lagrangeProjector_eq_idem_oneLayer`, `Algebra.lagrangeProjector_twoLayer_eq`,
  `Algebra.idem_mem_span_twoLayer`, `Algebra.basisTwoLayerMonomials`: one-layer and two-layer
  Lagrange interpolation projectors and staircase monomial span reconstruction.
* `IsSemisimpleRing.exists_algEquiv_pi_field`, `Algebra.characterEquivPrimitiveIdempotent`,
  `Subalgebra.isSemisimpleRing_of_comm_finiteDimensional`,
  `AlgHom.surjective_comp_inclusion_of_le`, `Subalgebra.primitiveIdempotent_eq_sum_fiber_of_le`,
  `Subalgebra.character_ne_of_mem_adjoin_insert`, `Subalgebra.eigenvalue_ne_of_le_adjoin_insert`:
  canonical splitting, subalgebra semisimplicity, character restriction surjectivity, primitive
  idempotent fiber splitting, and distinctness of sibling eigenvalues in simple extensions.

## References

* Garreth Kemp, Sanjaye Ramgoolam, *Gauge-string duality, monomial bases and graph
  determinants*, arXiv:2603.05259 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

/-! ### 1. Complete Orthogonal Idempotents and Monomial Evaluation Matrices -/

namespace CompleteOrthogonalIdempotents

section AlgebraOps

variable {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype ι]

theorem smul_mul_smul [DecidableEq ι] {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    (a b : R) (i j : ι) : (a • P i) * (b • P j) = if i = j then (a * b) • P i else 0 := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hP.mul_eq]
  split_ifs <;> simp

theorem mul_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P) (c : ι → R) (j : ι) :
    (∑ i, c i • P i) * P j = c j • P j := by
  classical
  rw [Finset.sum_mul]
  exact (Finset.sum_eq_single j (fun i _ hij ↦ by
    rw [Algebra.smul_mul_assoc, hP.ortho hij, smul_zero]) (by simp)).trans
    (Algebra.smul_mul_assoc _ _ _ |>.trans (by rw [(hP.idem j).eq]))

theorem sum_smul_mul {P : ι → A} (hP : CompleteOrthogonalIdempotents P) (j : ι) (c : ι → R) :
    P j * (∑ i, c i • P i) = c j • P j := by
  classical
  rw [Finset.mul_sum]
  exact (Finset.sum_eq_single j (fun i _ hij ↦ by
    rw [Algebra.mul_smul_comm, hP.ortho hij.symm, smul_zero]) (by simp)).trans
    (Algebra.mul_smul_comm _ _ _ |>.trans (by rw [(hP.idem j).eq]))

/-- Product of two `R`-linear combinations of a complete orthogonal idempotent family. -/
theorem sum_smul_mul_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    (c d : ι → R) : (∑ i, c i • P i) * (∑ i, d i • P i) = ∑ i, (c i * d i) • P i := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.smul_mul_assoc, hP.sum_smul_mul i d, smul_smul]

theorem commute_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P) (c d : ι → R) :
    Commute (∑ i, c i • P i) (∑ i, d i • P i) := by
  change (∑ i, c i • P i) * (∑ i, d i • P i) = (∑ i, d i • P i) * (∑ i, c i • P i)
  rw [hP.sum_smul_mul_sum_smul, hP.sum_smul_mul_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Power of an `R`-linear combination of a complete orthogonal idempotent family. -/
theorem sum_smul_pow {P : ι → A} (hP : CompleteOrthogonalIdempotents P) (c : ι → R) (m : ℕ) :
    (∑ i, c i • P i) ^ m = ∑ i, (c i ^ m) • P i := by
  induction m with
  | zero => simp only [pow_zero, one_smul, hP.complete]
  | succ m ih =>
    rw [pow_succ, ih, hP.sum_smul_mul_sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]

/-- Noncommutative product of `R`-linear combinations of a complete orthogonal idempotent
family over an arbitrary `R`-algebra. -/
theorem noncommProd_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    {σ : Type*} (s : Finset σ) (f : σ → ι → R) :
    s.noncommProd (fun k ↦ ∑ i, f k i • P i) (fun _ _ _ _ _ ↦ hP.commute_sum_smul _ _) =
      ∑ i, (∏ k ∈ s, f k i) • P i := by
  have hgen : ∀ (t : Finset σ)
      (comm : (t : Set σ).Pairwise (Function.onFun Commute fun k ↦ ∑ i, f k i • P i)),
      t.noncommProd (fun k ↦ ∑ i, f k i • P i) comm = ∑ i, (∏ k ∈ t, f k i) • P i := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _; change 1 = _; simp [hP.complete]
    | cons k t hk ih =>
      intro comm; rw [Finset.noncommProd_cons, ih, hP.sum_smul_mul_sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.prod_cons]
  exact hgen s _

/-- Noncommutative monomial product of powers of `R`-linear combinations of a complete orthogonal
idempotent family. -/
theorem noncommProd_pow_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    (L : ℕ) (x : Fin L → ι → R) (m : Fin L → ℕ) :
    Finset.univ.noncommProd (fun k ↦ (∑ i, x k i • P i) ^ m k)
      (fun k₁ _ k₂ _ _ ↦ (hP.commute_sum_smul (x k₁) (x k₂)).pow_left _ |>.pow_right _) =
      ∑ i, (∏ k, x k i ^ m k) • P i := by
  have hcongr :
      Finset.univ.noncommProd (fun k ↦ (∑ i, x k i • P i) ^ m k)
        (fun k₁ _ k₂ _ _ ↦ (hP.commute_sum_smul (x k₁) (x k₂)).pow_left _ |>.pow_right _) =
      Finset.univ.noncommProd (fun k ↦ ∑ i, (x k i ^ m k) • P i)
        (fun _ _ _ _ _ ↦ hP.commute_sum_smul _ _) :=
    Finset.noncommProd_congr rfl (fun k _ ↦ hP.sum_smul_pow (x k) (m k)) _
  exact hcongr.trans (hP.noncommProd_sum_smul _ _)

end AlgebraOps

section CommMonomials

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]

/-- Product of `R`-linear combinations of a complete orthogonal idempotent family in a
commutative `R`-algebra. -/
theorem prod_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    {σ : Type*} (s : Finset σ) (f : σ → ι → R) :
    ∏ k ∈ s, (∑ i, f k i • P i) = ∑ i, (∏ k ∈ s, f k i) • P i :=
  (Finset.noncommProd_eq_prod _ _).symm.trans (hP.noncommProd_sum_smul s f)

/-- Monomial product of powers of `R`-linear combinations of a complete orthogonal idempotent
family in a commutative `R`-algebra. -/
theorem prod_pow_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    (L : ℕ) (x : Fin L → ι → R) (m : Fin L → ℕ) :
    ∏ k, (∑ i, x k i • P i) ^ m k = ∑ i, (∏ k, x k i ^ m k) • P i :=
  (Finset.noncommProd_eq_prod _ _).symm.trans (hP.noncommProd_pow_sum_smul L x m)

end CommMonomials

end CompleteOrthogonalIdempotents

section EvalMatrixAndBasis

namespace Algebra

/-- The monomial evaluation matrix `M i j = ∏ k, x k i ^ E (e j) k` attached to eigenvalue
vectors `x : Fin L → ι → R`, exponent tuples `E : κ → Fin L → ℕ`, and index equivalence
`e : ι ≃ κ`. -/
@[expose] def monomialEvalMatrix {R ι κ : Type*} [CommRing R] {L : ℕ}
    (x : Fin L → ι → R) (E : κ → Fin L → ℕ) (e : ι ≃ κ) : Matrix ι ι R :=
  Matrix.of fun i j ↦ ∏ k, x k i ^ E (e j) k

@[simp, grind =]
theorem monomialEvalMatrix_apply {R ι κ : Type*} [CommRing R] {L : ℕ}
    (x : Fin L → ι → R) (E : κ → Fin L → ℕ) (e : ι ≃ κ) (i j : ι) :
    monomialEvalMatrix x E e i j = ∏ k, x k i ^ E (e j) k := rfl

end Algebra

namespace CompleteOrthogonalIdempotents

open Algebra (monomialEvalMatrix monomialEvalMatrix_apply)

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma monomial_eq_sum_evalMatrix {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    {L : ℕ} (x : Fin L → ι → R) (E : κ → Fin L → ℕ) (e : ι ≃ κ) (j : κ) :
    (∏ k, (∑ i, x k i • P i) ^ E j k) = ∑ i : ι, monomialEvalMatrix x E e i (e.symm j) • P i := by
  rw [hP.prod_pow_sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [monomialEvalMatrix_apply]

/-- Given a basis `bP` of `A` formed by a complete orthogonal idempotent family `P`, if the
monomial evaluation matrix `M = monomialEvalMatrix x E e` has unit determinant, then the
monomials `j ↦ ∏ k, (∑ i, x k i • P i) ^ E j k` form an `R`-basis of `A`. -/
@[expose] noncomputable def basisMonomialsOfIsUnitDet [Fintype κ] {P : ι → A}
    (hP : CompleteOrthogonalIdempotents P) (bP : Module.Basis ι R A) (hbP : ∀ i, bP i = P i)
    {L : ℕ} (x : Fin L → ι → R) (E : κ → Fin L → ℕ) (e : ι ≃ κ)
    (hdet : IsUnit (monomialEvalMatrix x E e).det) : Module.Basis κ R A := by
  classical
  let M : Matrix ι ι R := monomialEvalMatrix x E e
  let mon : κ → A := fun j ↦ ∏ k, (∑ i, x k i • P i) ^ E j k
  refine Module.Basis.ofEquivFun
    { toFun := fun a j ↦ ∑ i : ι, M⁻¹ (e.symm j) i * bP.repr a i
      invFun := fun f ↦ ∑ j : κ, f j • mon j
      map_add' := fun a b ↦ funext fun j ↦ by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ funext fun j ↦ by
        simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
      left_inv := fun a ↦ by
        dsimp only [mon]
        simp_rw [hP.monomial_eq_sum_evalMatrix x E e, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hcoord : ∀ i' : ι,
            (∑ j : κ, (∑ i : ι, M⁻¹ (e.symm j) i * bP.repr a i) * M i' (e.symm j)) =
              bP.repr a i' := fun i' ↦ by
          calc
            (∑ j : κ, (∑ i : ι, M⁻¹ (e.symm j) i * bP.repr a i) * M i' (e.symm j))
                = ∑ j : κ, ∑ i : ι, (M i' (e.symm j) * M⁻¹ (e.symm j) i) * bP.repr a i := by
                    simp_rw [Finset.sum_mul, mul_right_comm _ (bP.repr a _), mul_comm (M⁻¹ _ _)]
            _ = ∑ i : ι, (M * M⁻¹) i' i * bP.repr a i := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun i _ ↦ by
                      rw [← Finset.sum_mul, Matrix.mul_apply,
                        ← e.symm.sum_comp fun j' ↦ M i' j' * M⁻¹ j' i]
            _ = bP.repr a i' := by rw [Matrix.mul_nonsing_inv M hdet]; simp [Matrix.one_apply]
        exact (Finset.sum_congr rfl fun y _ ↦ by
          rw [← Finset.sum_smul, hcoord y, hbP y]).trans (bP.sum_repr a)
      right_inv := fun f ↦ funext fun j₀ ↦ by
        have hsumκ : ∀ (s : Finset κ) (g : κ → ι →₀ R) (i : ι), (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i :=
          fun s g i ↦ by induction s using Finset.cons_induction <;> simp
        have hsumι : ∀ (s : Finset ι) (g : ι → ι →₀ R) (i : ι), (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i :=
          fun s g i ↦ by induction s using Finset.cons_induction <;> simp
        have hrepr : ∀ i : ι, bP.repr (∑ j : κ, f j • mon j) i =
            ∑ j : κ, f j * M i (e.symm j) := fun i ↦ by
          dsimp only [mon]; rw [map_sum, hsumκ]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            hP.monomial_eq_sum_evalMatrix x E e j, map_sum, hsumι]
          simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [← hbP i', Ne.symm hi']) (by simp)]
          simp [← hbP i, mul_comm, M, monomialEvalMatrix_apply]
        simp_rw [hrepr, Finset.mul_sum]; rw [Finset.sum_comm]
        calc
          (∑ j : κ, ∑ i : ι, M⁻¹ (e.symm j₀) i * (f j * M i (e.symm j)))
              = ∑ j : κ, f j * (M⁻¹ * M) (e.symm j₀) (e.symm j) :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [Matrix.mul_apply, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
          _ = f j₀ := by
                  rw [Matrix.nonsing_inv_mul M hdet]
                  simp [Matrix.one_apply, e.symm.apply_eq_iff_eq] }

@[simp, grind =]
theorem basisMonomialsOfIsUnitDet_apply [Fintype κ] {P : ι → A}
    (hP : CompleteOrthogonalIdempotents P) (bP : Module.Basis ι R A) (hbP : ∀ i, bP i = P i)
    {L : ℕ} (x : Fin L → ι → R) (E : κ → Fin L → ℕ) (e : ι ≃ κ)
    (hdet : IsUnit (monomialEvalMatrix x E e).det) (j : κ) :
    hP.basisMonomialsOfIsUnitDet bP hbP x E e hdet j = ∏ k, (∑ i, x k i • P i) ^ E j k := by
  classical simp [basisMonomialsOfIsUnitDet]

theorem basisMonomialsOfIsUnitDet_repr_apply [Fintype κ] {P : ι → A}
    (hP : CompleteOrthogonalIdempotents P) (bP : Module.Basis ι R A) (hbP : ∀ i, bP i = P i)
    {L : ℕ} (x : Fin L → ι → R) (E : κ → Fin L → ℕ) (e : ι ≃ κ)
    (hdet : IsUnit (monomialEvalMatrix x E e).det) (a : A) (j : κ) :
    (hP.basisMonomialsOfIsUnitDet bP hbP x E e hdet).repr a j =
      ∑ i : ι, (monomialEvalMatrix x E e)⁻¹ (e.symm j) i * bP.repr a i := by
  classical simp [basisMonomialsOfIsUnitDet]

/-- Express each orthogonal idempotent `P i` as an explicit `R`-linear combination of monomials
via the inverse evaluation matrix `M⁻¹`. -/
theorem idem_eq_sum_inv_smul_monomial [Fintype κ] {P : ι → A}
    (hP : CompleteOrthogonalIdempotents P) {L : ℕ} (x : Fin L → ι → R)
    (E : κ → Fin L → ℕ) (e : ι ≃ κ) (hdet : IsUnit (monomialEvalMatrix x E e).det) (i : ι) :
    P i = ∑ j : κ, (monomialEvalMatrix x E e)⁻¹ (e.symm j) i •
      ∏ k, (∑ i', x k i' • P i') ^ E j k := by
  let M : Matrix ι ι R := monomialEvalMatrix x E e
  simp_rw [hP.monomial_eq_sum_evalMatrix x E e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcol : ∀ i' : ι, (∑ j : κ, M⁻¹ (e.symm j) i * M i' (e.symm j)) = (M * M⁻¹) i' i :=
    fun i' ↦ by
      rw [Matrix.mul_apply, ← e.symm.sum_comp fun j' ↦ M i' j' * M⁻¹ j' i]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  calc
    P i = ∑ i' : ι, (1 : Matrix ι ι R) i' i • P i' := by simp [Matrix.one_apply]
    _ = ∑ i' : ι, (M * M⁻¹) i' i • P i' := by rw [Matrix.mul_nonsing_inv M hdet]
    _ = ∑ i' : ι, ∑ j : κ, (M⁻¹ (e.symm j) i * M i' (e.symm j)) • P i' :=
          Finset.sum_congr rfl fun i' _ ↦ by rw [← hcol i', Finset.sum_smul]

/-- Structure-constant expansion of a product of two monomials in the monomial basis via `M` and
`M⁻¹`. -/
theorem monomial_mul_eq_sum [Fintype κ] {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    {L : ℕ} (x : Fin L → ι → R) (E : κ → Fin L → ℕ)
    (e : ι ≃ κ) (hdet : IsUnit (monomialEvalMatrix x E e).det) (j₁ j₂ : κ) :
    (∏ k, (∑ i, x k i • P i) ^ E j₁ k) * (∏ k, (∑ i, x k i • P i) ^ E j₂ k) =
      ∑ i : ι, ∑ j₃ : κ,
        (monomialEvalMatrix x E e i (e.symm j₁) * monomialEvalMatrix x E e i (e.symm j₂) *
          (monomialEvalMatrix x E e)⁻¹ (e.symm j₃) i) •
          ∏ k, (∑ i', x k i' • P i') ^ E j₃ k := by
  rw [hP.monomial_eq_sum_evalMatrix x E e j₁, hP.monomial_eq_sum_evalMatrix x E e j₂,
    hP.sum_smul_mul_sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; rw [hP.idem_eq_sum_inv_smul_monomial x E e hdet i]
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j₃ _ ↦ smul_smul _ _ _

/-- Expansion of the multiplicative identity `1` in the monomial basis via column sums of `M⁻¹`. -/
theorem one_eq_sum_inv_smul_monomial [Fintype κ] {P : ι → A}
    (hP : CompleteOrthogonalIdempotents P) {L : ℕ} (x : Fin L → ι → R) (E : κ → Fin L → ℕ)
    (e : ι ≃ κ) (hdet : IsUnit (monomialEvalMatrix x E e).det) :
    (1 : A) = ∑ j : κ, (∑ i : ι, (monomialEvalMatrix x E e)⁻¹ (e.symm j) i) •
      ∏ k, (∑ i, x k i • P i) ^ E j k := by
  rw [← hP.complete]
  conv_lhs => arg 2; ext i; rw [hP.idem_eq_sum_inv_smul_monomial x E e hdet i]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul]

/-- Bilinear pairing of two monomials under an `R`-bilinear form diagonalized by `P`. -/
theorem bilin_prod_pow_sum_smul {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    {L : ℕ} (x : Fin L → ι → R) (m₁ m₂ : Fin L → ℕ)
    (B : A →ₗ[R] A →ₗ[R] R) (hB : ∀ i i', B (P i) (P i') = if i = i' then 1 else 0) :
    B (∏ k, (∑ i, x k i • P i) ^ m₁ k) (∏ k, (∑ i, x k i • P i) ^ m₂ k) =
      ∑ i : ι, (∏ k, x k i ^ m₁ k) * (∏ k, x k i ^ m₂ k) := by
  rw [hP.prod_pow_sum_smul, hP.prod_pow_sum_smul]
  simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hB]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]; simp [mul_comm]

end CompleteOrthogonalIdempotents

end EvalMatrixAndBasis

/-! ### 2. Lagrange Interpolation Projectors for 1-Layer and 2-Layer Semisimple Algebras -/

namespace Algebra

section LagrangeProjector

private lemma commute_lagrangeFactor {α K A : Type*} [Field K] [Ring A] [Algebra K A]
    (a : α) (x : α → K) (C : A) :
    Pairwise (Function.onFun Commute fun a' ↦ (x a - x a')⁻¹ • (C - algebraMap K A (x a'))) := by
  intro u v _; dsimp only [Function.onFun]
  have h1 : Commute C (algebraMap K A (x v)) := (Algebra.commutes (x v) C).symm
  have h2 : Commute (algebraMap K A (x u)) C := Algebra.commutes (x u) C
  have h3 : Commute (algebraMap K A (x u)) (algebraMap K A (x v)) := Algebra.commutes (x u) _
  exact (((Commute.refl C).sub_right h1).sub_left (h2.sub_right h3)).smul_left _ |>.smul_right _

section General

variable {α K A : Type*} [Field K] [Ring A] [Algebra K A] [DecidableEq α]

/-- The Lagrange interpolation projector
`∏ a' ∈ S.erase a, (x a - x a')⁻¹ • (C - algebraMap K A (x a'))`. -/
def lagrangeProjector (S : Finset α) (a : α) (x : α → K) (C : A) : A :=
  (S.erase a).noncommProd (fun a' ↦ (x a - x a')⁻¹ • (C - algebraMap K A (x a')))
    (fun _ _ _ _ h ↦ commute_lagrangeFactor a x C h)

@[simp, grind =]
theorem lagrangeProjector_empty (a : α) (x : α → K) (C : A) :
    lagrangeProjector (∅ : Finset α) a x C = 1 := by simp [lagrangeProjector]

@[simp, grind =]
theorem lagrangeProjector_singleton (a : α) (x : α → K) (C : A) :
    lagrangeProjector ({a} : Finset α) a x C = 1 := by simp [lagrangeProjector]

theorem lagrangeProjector_eq_prod {B : Type*} [CommRing B] [Algebra K B]
    (S : Finset α) (a : α) (x : α → K) (C : B) :
    lagrangeProjector S a x C =
      ∏ a' ∈ S.erase a, (x a - x a')⁻¹ • (C - algebraMap K B (x a')) :=
  Finset.noncommProd_eq_prod _ _

private lemma noncommProd_mul_idem_aux {ι : Type*} (s : Finset ι) (g : ι → A)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute g)) (c : ι → K) (y : A)
    (hy : ∀ u ∈ s, g u * y = c u • y) : s.noncommProd g comm * y = (∏ u ∈ s, c u) • y := by
  induction s using Finset.cons_induction with
  | empty => change 1 * y = _; simp
  | cons u s hu ih =>
    rw [Finset.noncommProd_cons, mul_assoc, ih _ (fun v hv ↦ hy v (Finset.mem_cons_of_mem hv)),
      Algebra.mul_smul_comm, hy u (Finset.mem_cons_self u s), smul_smul, Finset.prod_cons,
      mul_comm]

private lemma idem_mul_noncommProd_aux {ι : Type*} (s : Finset ι) (g : ι → A)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute g)) (c : ι → K) (y : A)
    (hy : ∀ u ∈ s, y * g u = c u • y) : y * s.noncommProd g comm = (∏ u ∈ s, c u) • y := by
  induction s using Finset.cons_induction with
  | empty => change y * 1 = _; simp
  | cons u s hu ih =>
    rw [Finset.noncommProd_cons', ← mul_assoc, ih _ (fun v hv ↦ hy v (Finset.mem_cons_of_mem hv)),
      Algebra.smul_mul_assoc, hy u (Finset.mem_cons_self u s), smul_smul, Finset.prod_cons,
      mul_comm]

/-- Action of a Lagrange projector on an eigen-idempotent `P b` (`b ∈ T`) of
`C = ∑ i ∈ T, x i • P i`. -/
theorem lagrangeProjector_mul_idem_eq {ι : Type*} (T : Finset ι) (P : ι → A)
    (hidem : ∀ i ∈ T, P i * P i = P i) (horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → P i * P j = 0)
    (x : ι → K) (C : A) (hC : C = ∑ i ∈ T, x i • P i)
    (S : Finset ι) [DecidableEq ι] (a b : ι) (hb : b ∈ T) :
    lagrangeProjector S a x C * P b =
      (∏ a' ∈ S.erase a, (x a - x a')⁻¹ * (x b - x a')) • P b := by
  refine noncommProd_mul_idem_aux (S.erase a) _
    (fun _ _ _ _ h ↦ commute_lagrangeFactor a x C h)
    (fun a' ↦ (x a - x a')⁻¹ * (x b - x a')) (P b) fun a' _ ↦ ?_
  have hCb : C * P b = x b • P b := by
    rw [hC, Finset.sum_mul, Finset.sum_eq_single b
      (fun i hi hib ↦ by rw [Algebra.smul_mul_assoc, horth i hi b hb hib, smul_zero])
      (fun h ↦ absurd hb h), Algebra.smul_mul_assoc, hidem b hb]
  rw [Algebra.smul_mul_assoc, sub_mul, hCb, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
    one_mul, ← sub_smul, smul_smul]

/-- Right action of an eigen-idempotent `P b` (`b ∈ T`) on a Lagrange projector for
`C = ∑ i ∈ T, x i • P i`. -/
theorem idem_mul_lagrangeProjector_eq {ι : Type*} (T : Finset ι) (P : ι → A)
    (hidem : ∀ i ∈ T, P i * P i = P i) (horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → P i * P j = 0)
    (x : ι → K) (C : A) (hC : C = ∑ i ∈ T, x i • P i)
    (S : Finset ι) [DecidableEq ι] (a b : ι) (hb : b ∈ T) :
    P b * lagrangeProjector S a x C =
      (∏ a' ∈ S.erase a, (x a - x a')⁻¹ * (x b - x a')) • P b := by
  refine idem_mul_noncommProd_aux (S.erase a) _
    (fun _ _ _ _ h ↦ commute_lagrangeFactor a x C h)
    (fun a' ↦ (x a - x a')⁻¹ * (x b - x a')) (P b) fun a' _ ↦ ?_
  have hbC : P b * C = x b • P b := by
    rw [hC, Finset.mul_sum, Finset.sum_eq_single b
      (fun i hi hib ↦ by rw [Algebra.mul_smul_comm, horth b hb i hi hib.symm, smul_zero])
      (fun h ↦ absurd hb h), Algebra.mul_smul_comm, hidem b hb]
  rw [Algebra.mul_smul_comm, mul_sub, hbC, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
    mul_one, ← sub_smul, smul_smul]

/-- Orthogonality of a Lagrange projector `lagrangeProjector S a x C` against `P b` for `b ∈ S`
when `x a ≠ x a'` for all `a' ∈ S.erase a`. -/
theorem lagrangeProjector_mul_idem {ι : Type*} (T : Finset ι) (P : ι → A)
    (hidem : ∀ i ∈ T, P i * P i = P i) (horth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → P i * P j = 0)
    (x : ι → K) (C : A) (hC : C = ∑ i ∈ T, x i • P i)
    (S : Finset ι) [DecidableEq ι] (a : ι) (hST : S ⊆ T)
    (hx : ∀ a' ∈ S.erase a, x a ≠ x a') (b : ι) (hb : b ∈ S) :
    lagrangeProjector S a x C * P b = if b = a then P a else 0 := by
  rw [lagrangeProjector_mul_idem_eq T P hidem horth x C hC S a b (hST hb)]
  split_ifs with hba
  · subst hba
    rw [Finset.prod_eq_one fun a' ha' ↦ inv_mul_cancel₀ (sub_ne_zero.mpr (hx a' ha')), one_smul]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, hb⟩) (by simp), zero_smul]

/-- Every Lagrange projector `lagrangeProjector S a x C` lies in the `K`-span of powers
`C ^ m` with `m ≤ (S.erase a).card`. -/
theorem lagrangeProjector_mem_span_pow (S : Finset α) (a : α) (x : α → K) (C : A) :
    lagrangeProjector S a x C ∈
      Submodule.span K { y : A | ∃ m ≤ (S.erase a).card, y = C ^ m } := by
  set f : α → A := fun a' ↦ (x a - x a')⁻¹ • (C - algebraMap K A (x a'))
  have hgen : ∀ (s : Finset α) (comm : (s : Set α).Pairwise (Function.onFun Commute f)),
      s.noncommProd f comm ∈ Submodule.span K { y : A | ∃ m ≤ s.card, y = C ^ m } := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _; change (1 : A) ∈ _; exact Submodule.subset_span ⟨0, le_rfl, (pow_zero C).symm⟩
    | cons u s hu ih =>
      intro comm; rw [Finset.noncommProd_cons, Finset.card_cons]
      set prodS := s.noncommProd f _
      have hprodS : prodS ∈ Submodule.span K { y : A | ∃ m ≤ s.card + 1, y = C ^ m } :=
        Submodule.span_mono (fun y hy ↦ by
          obtain ⟨m, hm, hy⟩ := hy; exact ⟨m, Nat.le_succ_of_le hm, hy⟩) (ih _)
      have hCprodS : C * prodS ∈ Submodule.span K { y : A | ∃ m ≤ s.card + 1, y = C ^ m } := by
        have hmap : C * prodS ∈
            (Submodule.span K { y : A | ∃ m ≤ s.card, y = C ^ m }).map (LinearMap.mulLeft K C) :=
          Submodule.mem_map_of_mem (ih _)
        rw [Submodule.map_span] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨y, hy, rfl⟩; obtain ⟨m, hm, rfl⟩ := hy
        exact ⟨m + 1, Nat.succ_le_succ hm, (pow_succ' C m).symm⟩
      rw [show f u * prodS = (x a - x u)⁻¹ • (C * prodS) - ((x a - x u)⁻¹ * x u) • prodS by
        simp only [f, Algebra.smul_mul_assoc, sub_mul, Algebra.algebraMap_eq_smul_one, one_mul,
          smul_sub, smul_smul]]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hCprodS) (Submodule.smul_mem _ _ hprodS)
  exact hgen (S.erase a) _

end General

section OneAndTwoLayer

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- One-layer Lagrange reconstruction: when `P : ι → A` is a complete orthogonal idempotent
family and `C = ∑ i, x i • P i` has pairwise distinct eigenvalues `x i`, the Lagrange projector
on `Finset.univ` equals `P a`. -/
theorem lagrangeProjector_eq_idem_oneLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    (x : ι → K) (hx : Pairwise (fun i j ↦ x i ≠ x j))
    (C : A) (hC : C = ∑ i, x i • P i) (a : ι) :
    lagrangeProjector Finset.univ a x C = P a := by
  rw [← mul_one (lagrangeProjector Finset.univ a x C), ← hP.complete, Finset.mul_sum,
    Finset.sum_congr rfl fun b _ ↦ lagrangeProjector_mul_idem Finset.univ P
      (fun i _ ↦ (hP.idem i).eq) (fun i _ j _ hij ↦ hP.ortho hij) x C hC Finset.univ a
      Finset.Subset.rfl (fun a' ha' ↦ hx (Finset.ne_of_mem_erase ha').symm) b (Finset.mem_univ b)]
  simp

/-- In the one-layer setting, every atomic idempotent `P a` lies in the `K`-span of
`{ C ^ m | m < Fintype.card ι }`. -/
theorem idem_mem_span_oneLayer {ι : Type*} [Fintype ι]
    {P : ι → A} (hP : CompleteOrthogonalIdempotents P)
    (x : ι → K) (hx : Pairwise (fun i j ↦ x i ≠ x j))
    (C : A) (hC : C = ∑ i, x i • P i) (a : ι) :
    P a ∈ Submodule.span K { y : A | ∃ m < Fintype.card ι, y = C ^ m } := by
  classical
  have : Nonempty ι := ⟨a⟩
  rw [← lagrangeProjector_eq_idem_oneLayer hP x hx C hC a]
  have hmem := lagrangeProjector_mem_span_pow Finset.univ a x C
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ] at hmem
  exact Submodule.span_mono
    (by rintro y ⟨m, hm, rfl⟩; exact ⟨m, Nat.lt_of_le_pred Fintype.card_pos hm, rfl⟩) hmem

private lemma commute_twoLayer_generators {α β : Type*} [Fintype α] [Fintype β]
    {P₁ : α → A} {P₂ : β → A} (hP₂ : CompleteOrthogonalIdempotents P₂)
    (B : α → Finset β) (hpart : ∀ a, P₁ a = ∑ b ∈ B a, P₂ b)
    (x₁ : α → K) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
    (x₂ : β → K) (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b) :
    Commute C₁ C₂ := by
  have hP₁P₂ : ∀ a b, Commute (P₁ a) (P₂ b) := fun a b ↦ by
    change P₁ a * P₂ b = P₂ b * P₁ a
    rw [hpart a, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    by_cases hbb' : b' = b
    · subst hbb'; rfl
    · rw [hP₂.ortho hbb', hP₂.ortho (Ne.symm hbb')]
  rw [hC₁, hC₂]
  change (∑ a, x₁ a • P₁ a) * (∑ b, x₂ b • P₂ b) = (∑ b, x₂ b • P₂ b) * (∑ a, x₁ a • P₁ a)
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    rw [smul_comm (x₁ a) (x₂ b), hP₁P₂ a b]

/-- Two-layer Lagrange projector identity: for a two-layer partition `B : α → Finset β` with
`P₁ a = ∑ b ∈ B a, P₂ b`, `C₁ = ∑ a, x₁ a • P₁ a`, and `C₂ = ∑ b, x₂ b • P₂ b`, each fine
idempotent `P₂ b` (`b ∈ B a`, `d := (B a).card`) equals the product of the block-level and
fiber-level Lagrange projectors minus the lower-cardinality remainder sum. -/
theorem lagrangeProjector_twoLayer_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {P₁ : α → A} {P₂ : β → A}
    (hP₁ : CompleteOrthogonalIdempotents P₁) (hP₂ : CompleteOrthogonalIdempotents P₂)
    (B : α → Finset β) (hpart : ∀ a, P₁ a = ∑ b ∈ B a, P₂ b)
    (x₁ : α → K) (hx₁ : Pairwise (fun a a' ↦ x₁ a ≠ x₁ a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
    (x₂ : β → K) (hx₂ : ∀ a, (B a : Set β).Pairwise (fun b b' ↦ x₂ b ≠ x₂ b'))
    (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b) (a : α) (b : β) (hb : b ∈ B a) :
    let S₁ : ℕ → Finset α := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
    let d : ℕ := (B a).card
    P₂ b = lagrangeProjector (B a) b x₂ C₂ * lagrangeProjector (S₁ d) a x₁ C₁ -
      ∑ a' ∈ Finset.univ \ S₁ d, ∑ b' ∈ B a',
        ((∏ u ∈ (S₁ d).erase a, (x₁ a - x₁ u)⁻¹ * (x₁ a' - x₁ u)) *
          (∏ v ∈ (B a).erase b, (x₂ b - x₂ v)⁻¹ * (x₂ b' - x₂ v))) • P₂ b' := by
  intro S₁ d
  have haS₁ : a ∈ S₁ d := Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl⟩
  let L₁ : A := lagrangeProjector (S₁ d) a x₁ C₁
  let L₂ : A := lagrangeProjector (B a) b x₂ C₂
  have h1 : (1 : A) = (∑ a' ∈ S₁ d, P₁ a') + (∑ a' ∈ Finset.univ \ S₁ d, P₁ a') := by
    rw [← hP₁.complete,
      ← Finset.sum_sdiff (Finset.filter_subset (fun a' ↦ d ≤ (B a').card) Finset.univ), add_comm]
  have hL₁_in : ∑ a' ∈ S₁ d, L₁ * P₁ a' = P₁ a := by
    rw [Finset.sum_congr rfl fun a' ha' ↦ lagrangeProjector_mul_idem Finset.univ P₁
      (fun u _ ↦ (hP₁.idem u).eq) (fun u _ v _ huv ↦ hP₁.ortho huv) x₁ C₁ hC₁ (S₁ d) a
      (Finset.filter_subset _ Finset.univ) (fun u hu ↦ hx₁ (Finset.ne_of_mem_erase hu).symm) a' ha']
    simp [haS₁]
  have hL₁_out : ∀ a' ∈ Finset.univ \ S₁ d,
      L₁ * P₁ a' = (∏ u ∈ (S₁ d).erase a, (x₁ a - x₁ u)⁻¹ * (x₁ a' - x₁ u)) • P₁ a' :=
    fun a' _ ↦ lagrangeProjector_mul_idem_eq Finset.univ P₁ (fun u _ ↦ (hP₁.idem u).eq)
      (fun u _ v _ huv ↦ hP₁.ortho huv) x₁ C₁ hC₁ (S₁ d) a a' (Finset.mem_univ a')
  have hL₁ : L₁ = (∑ b' ∈ B a, P₂ b') +
      ∑ a' ∈ Finset.univ \ S₁ d, ∑ b' ∈ B a',
        (∏ u ∈ (S₁ d).erase a, (x₁ a - x₁ u)⁻¹ * (x₁ a' - x₁ u)) • P₂ b' := by
    conv_lhs => rw [← mul_one L₁, h1, mul_add, Finset.mul_sum, Finset.mul_sum]
    rw [hL₁_in, hpart a]
    exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
      rw [hL₁_out a' ha', hpart a', Finset.smul_sum])
  have hL₂_in : L₂ * (∑ b' ∈ B a, P₂ b') = P₂ b := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun b' hb' ↦ lagrangeProjector_mul_idem Finset.univ P₂
      (fun u _ ↦ (hP₂.idem u).eq) (fun u _ v _ huv ↦ hP₂.ortho huv) x₂ C₂ hC₂ (B a) b
      (Finset.subset_univ _)
      (fun v hv ↦ hx₂ a hb (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm) b' hb']
    simp [hb]
  have hL₂_out : ∀ b' : β,
      L₂ * P₂ b' = (∏ v ∈ (B a).erase b, (x₂ b - x₂ v)⁻¹ * (x₂ b' - x₂ v)) • P₂ b' :=
    fun b' ↦ lagrangeProjector_mul_idem_eq Finset.univ P₂ (fun u _ ↦ (hP₂.idem u).eq)
      (fun u _ v _ huv ↦ hP₂.ortho huv) x₂ C₂ hC₂ (B a) b b' (Finset.mem_univ b')
  have hprod : L₂ * L₁ = P₂ b +
      ∑ a' ∈ Finset.univ \ S₁ d, ∑ b' ∈ B a',
        ((∏ u ∈ (S₁ d).erase a, (x₁ a - x₁ u)⁻¹ * (x₁ a' - x₁ u)) *
          (∏ v ∈ (B a).erase b, (x₂ b - x₂ v)⁻¹ * (x₂ b' - x₂ v))) • P₂ b' := by
    conv_lhs => rw [hL₁]
    rw [mul_add, hL₂_in]; congr 1
    simp_rw [Finset.mul_sum, Algebra.mul_smul_comm, hL₂_out, smul_smul]
  exact eq_sub_of_add_eq hprod.symm

/-- Every fine idempotent `P₂ b` (`b ∈ B a`) in a two-layer system lies in the staircase
monomial span `Submodule.span K { C₁ ^ m₁ * C₂ ^ m₂ | m₁ < (S₁ (m₂ + 1)).card }`. -/
theorem idem_mem_span_twoLayer {α β : Type*} [Fintype α] [Fintype β]
    {P₁ : α → A} {P₂ : β → A}
    (hP₁ : CompleteOrthogonalIdempotents P₁) (hP₂ : CompleteOrthogonalIdempotents P₂)
    (B : α → Finset β) (hpart : ∀ a, P₁ a = ∑ b ∈ B a, P₂ b)
    (x₁ : α → K) (hx₁ : Pairwise (fun a a' ↦ x₁ a ≠ x₁ a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
    (x₂ : β → K) (hx₂ : ∀ a, (B a : Set β).Pairwise (fun b b' ↦ x₂ b ≠ x₂ b'))
    (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b) :
    let S₁ : ℕ → Finset α := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
    ∀ a : α, ∀ b ∈ B a,
      P₂ b ∈
        Submodule.span K { y : A | ∃ m₁ m₂, m₁ < (S₁ (m₂ + 1)).card ∧ y = C₁ ^ m₁ * C₂ ^ m₂ } := by
  classical
  intro S₁
  let target : Submodule K A :=
    Submodule.span K { y : A | ∃ m₁ m₂, m₁ < (S₁ (m₂ + 1)).card ∧ y = C₁ ^ m₁ * C₂ ^ m₂ }
  have hcomm : Commute C₁ C₂ := commute_twoLayer_generators hP₂ B hpart x₁ C₁ hC₁ x₂ C₂ hC₂
  suffices hstrong : ∀ d : ℕ, ∀ a : α, (B a).card = d → ∀ b ∈ B a, P₂ b ∈ target from
    fun a b hb ↦ hstrong (B a).card a rfl b hb
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a hd b hb
    have hd_pos : 0 < d := hd ▸ Finset.card_pos.mpr ⟨b, hb⟩
    have haS₁ : a ∈ S₁ d := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hd.ge⟩
    have hL₁_pow : lagrangeProjector (S₁ d) a x₁ C₁ ∈
        Submodule.span K { y : A | ∃ m₁ < (S₁ d).card, y = C₁ ^ m₁ } := by
      refine Submodule.span_mono (fun y hy ↦ ?_) (lagrangeProjector_mem_span_pow (S₁ d) a x₁ C₁)
      obtain ⟨m₁, hm₁, rfl⟩ := hy; rw [Finset.card_erase_of_mem haS₁] at hm₁
      exact ⟨m₁, Nat.lt_of_le_pred (Finset.card_pos.mpr ⟨a, haS₁⟩) hm₁, rfl⟩
    have hL₂_pow : lagrangeProjector (B a) b x₂ C₂ ∈
        Submodule.span K { y : A | ∃ m₂ < d, y = C₂ ^ m₂ } := by
      refine Submodule.span_mono (fun y hy ↦ ?_) (lagrangeProjector_mem_span_pow (B a) b x₂ C₂)
      obtain ⟨m₂, hm₂, rfl⟩ := hy; rw [Finset.card_erase_of_mem hb, hd] at hm₂
      exact ⟨m₂, Nat.lt_of_le_pred hd_pos hm₂, rfl⟩
    have hL₂L₁ : lagrangeProjector (B a) b x₂ C₂ * lagrangeProjector (S₁ d) a x₁ C₁ ∈ target := by
      refine Submodule.span_induction (p := fun u _ ↦
        u * lagrangeProjector (S₁ d) a x₁ C₁ ∈ target) ?_ ?_ ?_ ?_ hL₂_pow
      · rintro _ ⟨m₂, hm₂, rfl⟩
        refine Submodule.span_induction (p := fun v _ ↦ C₂ ^ m₂ * v ∈ target)
          ?_ ?_ ?_ ?_ hL₁_pow
        · rintro _ ⟨m₁, hm₁, rfl⟩
          have hsub : S₁ d ⊆ S₁ (m₂ + 1) := fun a' ha' ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ a',
              Nat.le_trans hm₂ (Finset.mem_filter.mp ha').2⟩
          rw [← (hcomm.pow_left m₁).pow_right m₂]
          exact Submodule.subset_span ⟨m₁, m₂, lt_of_lt_of_le hm₁ (Finset.card_le_card hsub), rfl⟩
        · rw [mul_zero]; exact target.zero_mem
        · intro v₁ v₂ _ _ hv₁ hv₂; rw [mul_add]; exact target.add_mem hv₁ hv₂
        · intro r v _ hv; rw [Algebra.mul_smul_comm]; exact target.smul_mem r hv
      · rw [zero_mul]; exact target.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂; rw [add_mul]; exact target.add_mem hu₁ hu₂
      · intro r u _ hu; rw [Algebra.smul_mul_assoc]; exact target.smul_mem r hu
    have hrem : (∑ a' ∈ Finset.univ \ S₁ d, ∑ b' ∈ B a',
        ((∏ u ∈ (S₁ d).erase a, (x₁ a - x₁ u)⁻¹ * (x₁ a' - x₁ u)) *
          (∏ v ∈ (B a).erase b, (x₂ b - x₂ v)⁻¹ * (x₂ b' - x₂ v))) • P₂ b') ∈ target :=
      target.sum_mem fun a' ha' ↦ target.sum_mem fun b' hb' ↦ target.smul_mem _ <|
        ih (B a').card (lt_of_not_ge fun hle ↦ (Finset.mem_sdiff.mp ha').2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hle⟩)) a' rfl b' hb'
    have hid := lagrangeProjector_twoLayer_eq hP₁ hP₂ B hpart x₁ hx₁ C₁ hC₁ x₂ hx₂ C₂ hC₂ a b hb
    dsimp only at hid; rw [hd] at hid; rw [hid]; exact target.sub_mem hL₂L₁ hrem

/-- In a two-layer system, every fine idempotent `P₂ b` (`b : β`) lies in the staircase
monomial span (even if `b` belongs to no `B a`, in which case `P₂ b = 0`). -/
theorem idem_mem_span_twoLayer_all {α β : Type*} [Fintype α] [Fintype β]
    {P₁ : α → A} {P₂ : β → A}
    (hP₁ : CompleteOrthogonalIdempotents P₁) (hP₂ : CompleteOrthogonalIdempotents P₂)
    (B : α → Finset β) (hpart : ∀ a, P₁ a = ∑ b ∈ B a, P₂ b)
    (x₁ : α → K) (hx₁ : Pairwise (fun a a' ↦ x₁ a ≠ x₁ a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
    (x₂ : β → K) (hx₂ : ∀ a, (B a : Set β).Pairwise (fun b b' ↦ x₂ b ≠ x₂ b'))
    (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b) (b : β) :
    let S₁ : ℕ → Finset α := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
    P₂ b ∈
      Submodule.span K { y : A | ∃ m₁ m₂, m₁ < (S₁ (m₂ + 1)).card ∧ y = C₁ ^ m₁ * C₂ ^ m₂ } := by
  by_cases hex : ∃ a, b ∈ B a
  · obtain ⟨a, ha⟩ := hex
    exact idem_mem_span_twoLayer hP₁ hP₂ B hpart x₁ hx₁ C₁ hC₁ x₂ hx₂ C₂ hC₂ a b ha
  · have hb0 : P₂ b = 0 := by
      calc
        P₂ b = (∑ a, P₁ a) * P₂ b := by rw [hP₁.complete, one_mul]
        _ = ∑ a, ∑ b' ∈ B a, P₂ b' * P₂ b := by simp_rw [hpart, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b' hb' ↦
            hP₂.ortho fun hbb' ↦ hex ⟨a, hbb' ▸ hb'⟩
    rw [hb0]; exact Submodule.zero_mem _

/-- When `P₂` forms a `K`-basis of `A`, the two-layer staircase monomials span all of `A`. -/
theorem span_twoLayer_eq_top {α β : Type*} [Fintype α] [Fintype β]
    {P₁ : α → A} {P₂ : β → A}
    (hP₁ : CompleteOrthogonalIdempotents P₁) (hP₂ : CompleteOrthogonalIdempotents P₂)
    (bP₂ : Module.Basis β K A) (hbP₂ : ∀ b, bP₂ b = P₂ b)
    (B : α → Finset β) (hpart : ∀ a, P₁ a = ∑ b ∈ B a, P₂ b)
    (x₁ : α → K) (hx₁ : Pairwise (fun a a' ↦ x₁ a ≠ x₁ a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
    (x₂ : β → K) (hx₂ : ∀ a, (B a : Set β).Pairwise (fun b b' ↦ x₂ b ≠ x₂ b'))
    (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b) :
    let S₁ : ℕ → Finset α := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
    Submodule.span K { y : A | ∃ m₁ m₂, m₁ < (S₁ (m₂ + 1)).card ∧ y = C₁ ^ m₁ * C₂ ^ m₂ } = ⊤ := by
  refine le_antisymm le_top (bP₂.span_eq ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨b, rfl⟩; rw [hbP₂ b]
  exact idem_mem_span_twoLayer_all hP₁ hP₂ B hpart x₁ hx₁ C₁ hC₁ x₂ hx₂ C₂ hC₂ b

private lemma card_staircase_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (B : α → Finset β) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcover : Finset.univ.biUnion B = Finset.univ)
    [Fintype
      { p : ℕ × ℕ // p.1 < (Finset.univ.filter fun a' ↦ p.2 + 1 ≤ (B a').card).card }] :
    Fintype.card
      { p : ℕ × ℕ // p.1 < (Finset.univ.filter fun a' ↦ p.2 + 1 ≤ (B a').card).card } =
      Fintype.card β := by
  let S₁ : ℕ → Finset α := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
  let M₂ : ℕ := Finset.univ.sup fun a ↦ (B a).card
  let σ := Σ m₂ : Fin M₂, Fin (S₁ (m₂.val + 1)).card
  have heq : { p : ℕ × ℕ // p.1 < (S₁ (p.2 + 1)).card } ≃ σ :=
    { toFun := fun ⟨⟨m₁, m₂⟩, hm⟩ ↦ ⟨⟨m₂, by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hm)
        exact lt_of_lt_of_le (Finset.mem_filter.mp ha).2
          (Finset.le_sup (f := fun a ↦ (B a).card) (Finset.mem_univ a))⟩, ⟨m₁, hm⟩⟩
      invFun := fun ⟨⟨m₂, _⟩, ⟨m₁, hm⟩⟩ ↦ ⟨⟨m₁, m₂⟩, hm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun m₂ ↦ (S₁ (m₂ + 1)).card)]
  simp_rw [show ∀ m₂ : ℕ, (S₁ (m₂ + 1)).card = ∑ a : α, if m₂ < (B a).card then 1 else 0 from
    fun m₂ ↦ by simp only [S₁, Finset.card_filter, Nat.succ_le_iff]]
  rw [Finset.sum_comm]
  have hsum_a : ∀ a : α, (∑ m₂ ∈ Finset.range M₂, if m₂ < (B a).card then 1 else 0) =
      (B a).card := fun a ↦ by
    have hfilt : (Finset.range M₂).filter (fun m₂ ↦ m₂ < (B a).card) =
        Finset.range (B a).card := by
      ext m₂; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hm₂ ↦
        lt_of_lt_of_le hm₂ (Finset.le_sup (f := fun a ↦ (B a).card) (Finset.mem_univ a))
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  simp_rw [hsum_a]
  rw [← Finset.card_biUnion (fun a _ a' _ haa' ↦ hdisj haa'), hcover, Finset.card_univ]

/-- When `B : α → Finset β` partitions `β` into disjoint blocks and `P₂` is a `K`-basis of `A`,
the two-layer staircase monomials `{ C₁ ^ m₁ * C₂ ^ m₂ | m₁ < (S₁ (m₂ + 1)).card }` form a
`K`-basis of `A`. -/
noncomputable def basisTwoLayerMonomials {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq β] {P₁ : α → A} {P₂ : β → A}
    (hP₁ : CompleteOrthogonalIdempotents P₁) (hP₂ : CompleteOrthogonalIdempotents P₂)
    (bP₂ : Module.Basis β K A) (hbP₂ : ∀ b, bP₂ b = P₂ b)
    (B : α → Finset β) (hpart : ∀ a, P₁ a = ∑ b ∈ B a, P₂ b)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcover : Finset.univ.biUnion B = Finset.univ)
    (x₁ : α → K) (hx₁ : Pairwise (fun a a' ↦ x₁ a ≠ x₁ a')) (C₁ : A) (hC₁ : C₁ = ∑ a, x₁ a • P₁ a)
    (x₂ : β → K) (hx₂ : ∀ a, (B a : Set β).Pairwise (fun b b' ↦ x₂ b ≠ x₂ b'))
    (C₂ : A) (hC₂ : C₂ = ∑ b, x₂ b • P₂ b) :
    Module.Basis
      { p : ℕ × ℕ // p.1 < (Finset.univ.filter fun a' ↦ p.2 + 1 ≤ (B a').card).card } K A := by
  classical
  let S₁ : ℕ → Finset α := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
  let M₂ : ℕ := Finset.univ.sup fun a ↦ (B a).card
  let κ := { p : ℕ × ℕ // p.1 < (S₁ (p.2 + 1)).card }
  have hfin : Finite κ := Finite.of_injective
    (fun p : κ ↦ (⟨⟨p.val.1, lt_of_lt_of_le p.property (Finset.card_filter_le _ _)⟩, ⟨p.val.2, by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt p.property)
      exact lt_of_lt_of_le (Finset.mem_filter.mp ha).2
        (Finset.le_sup (f := fun a ↦ (B a).card) (Finset.mem_univ a))⟩⟩ :
      Fin (Fintype.card α) × Fin M₂)) fun ⟨⟨m₁, m₂⟩, hm⟩ ⟨⟨m₁', m₂'⟩, hm'⟩ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain rfl : m₁ = m₁' := Fin.mk.inj h1; obtain rfl : m₂ = m₂' := Fin.mk.inj h2; rfl
  let : Fintype κ := Fintype.ofFinite κ
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun p : κ ↦ C₁ ^ p.val.1 * C₂ ^ p.val.2) := by
    rw [show Set.range (fun p : κ ↦ C₁ ^ p.val.1 * C₂ ^ p.val.2) =
        { y : A | ∃ m₁ m₂, m₁ < (S₁ (m₂ + 1)).card ∧ y = C₁ ^ m₁ * C₂ ^ m₂ } by
      ext y; simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨⟨m₁, m₂⟩, hm⟩, hy⟩ ↦ ⟨m₁, m₂, hm, hy.symm⟩,
        fun ⟨m₁, m₂, hm, hy⟩ ↦ ⟨⟨⟨m₁, m₂⟩, hm⟩, hy.symm⟩⟩,
      span_twoLayer_eq_top hP₁ hP₂ bP₂ hbP₂ B hpart x₁ hx₁ C₁ hC₁ x₂ hx₂ C₂ hC₂]
  exact basisOfTopLeSpanOfCardEqFinrank (fun p : κ ↦ C₁ ^ p.val.1 * C₂ ^ p.val.2) hspan
    ((card_staircase_eq B hdisj hcover).trans (Module.finrank_eq_card_basis bP₂).symm)

end OneAndTwoLayer

end LagrangeProjector

end Algebra

/-! ### 3. Canonical Splitting and Subalgebra Tower Refinement over an Algebraically Closed Field -/

section CanonicalSplittingAndTowers

namespace IsSemisimpleRing

/-- Over an algebraically closed field `K`, every finite-dimensional commutative semisimple
`K`-algebra `A` is isomorphic as a `K`-algebra to `Fin n → K` with `n = Module.finrank K A`. -/
theorem exists_algEquiv_pi_field (K A : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [FiniteDimensional K A] [IsSemisimpleRing A] :
    ∃ (n : ℕ) (_ : A ≃ₐ[K] (Fin n → K)), n = Module.finrank K A := by
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K A
  have hd1 : ∀ i : Fin n, d i = 1 := fun i ↦ by
    have hpos : 0 < d i := (hd i).pos
    by_contra hne
    have hge : 2 ≤ d i := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hpos (Ne.symm hne))
    let j₀ : Fin (d i) := ⟨0, hpos⟩; let j₁ : Fin (d i) := ⟨1, hge⟩
    have hj : j₀ ≠ j₁ := by simp [j₀, j₁]
    let E₀₀ : Matrix (Fin (d i)) (Fin (d i)) K := Matrix.single j₀ j₀ 1
    let E₀₁ : Matrix (Fin (d i)) (Fin (d i)) K := Matrix.single j₀ j₁ 1
    have hmul : E₀₀ * E₀₁ ≠ E₀₁ * E₀₀ := fun hcomm ↦ by
      have h01 : (E₀₀ * E₀₁) j₀ j₁ = 1 := by simp [E₀₀, E₀₁, Matrix.mul_apply, Matrix.single]
      have h10 : (E₀₁ * E₀₀) j₀ j₁ = 0 := by simp [E₀₀, E₀₁, Matrix.mul_apply, Matrix.single, hj]
      rw [hcomm, h10] at h01; exact zero_ne_one h01
    have hpi : (Pi.single i E₀₀ : Π k, Matrix (Fin (d k)) (Fin (d k)) K) *
        Pi.single i E₀₁ = Pi.single i E₀₁ * Pi.single i E₀₀ := by
      simpa [map_mul] using congrArg e (mul_comm (e.symm (Pi.single i E₀₀))
        (e.symm (Pi.single i E₀₁)))
    exact hmul (Pi.single_injective (M := fun k ↦ Matrix (Fin (d k)) (Fin (d k)) K) i
      (by simpa [Pi.single_mul] using hpi))
  let blockEquiv : ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) K ≃ₐ[K] K := fun i ↦
    (AlgEquiv.mapMatrix (AlgEquiv.refl : K ≃ₐ[K] K)).trans
      ((Matrix.reindexAlgEquiv K K (finCongr (hd1 i))).trans (Matrix.finOneAlgEquiv K K).symm)
  let φ : A ≃ₐ[K] (Fin n → K) := e.trans (AlgEquiv.piCongrRight blockEquiv)
  refine ⟨n, φ, ?_⟩
  rw [φ.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Over an algebraically closed field `K`, every finite-dimensional commutative semisimple
`K`-algebra is totally split (`Algebra.IsFiniteSplit K A`). -/
theorem isFiniteSplit_of_comm_isAlgClosed (K A : Type*) [Field K]
    [IsAlgClosed K] [CommRing A] [Algebra K A] [FiniteDimensional K A] [IsSemisimpleRing A] :
    Algebra.IsFiniteSplit K A := by
  rcases IsSemisimpleRing.exists_algEquiv_pi_field K A with ⟨n, φ, _hn⟩; exact ⟨n, ⟨φ⟩⟩

end IsSemisimpleRing

private lemma eq_zero_or_one_of_mul_self {K : Type*} [Field K] {c : K} (h : c * c = c) :
    c = 0 ∨ c = 1 := by
  by_cases hc : c = 0
  · exact Or.inl hc
  · exact Or.inr (mul_left_cancel₀ hc (by simpa using h))

namespace Algebra

section CharacterAndPrimitiveIdempotent

variable (K A : Type*) [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
variable [FiniteDimensional K A] [IsSemisimpleRing A]

/-- Canonical `K`-algebra isomorphism identifying `A` with the algebra of `K`-valued functions
on its characters `A →ₐ[K] K`. -/
@[expose] noncomputable def characterEvalAlgEquiv : A ≃ₐ[K] ((A →ₐ[K] K) → K) :=
  have : Algebra.IsFiniteSplit K A := IsSemisimpleRing.isFiniteSplit_of_comm_isAlgClosed K A
  AlgEquiv.ofBijective (AlgHom.pi fun χ : A →ₐ[K] K ↦ χ) Algebra.IsFiniteSplit.pi_id_bijective

@[simp]
theorem characterEvalAlgEquiv_apply (a : A) (χ : A →ₐ[K] K) :
    characterEvalAlgEquiv K A a χ = χ a := rfl

/-- The unique primitive idempotent of `A` corresponding to a character `χ : A →ₐ[K] K`. -/
@[expose] noncomputable def primitiveIdempotentOfCharacter (χ : A →ₐ[K] K) : A := by
  classical
  have : Finite (A →ₐ[K] K) := Finite.algHom K A K
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite (A →ₐ[K] K)
  exact (characterEvalAlgEquiv K A).symm (Pi.single χ (1 : K))

@[simp]
theorem apply_primitiveIdempotentOfCharacter_self (χ : A →ₐ[K] K) :
    χ (primitiveIdempotentOfCharacter K A χ) = 1 := by
  classical
  change characterEvalAlgEquiv K A ((characterEvalAlgEquiv K A).symm _) χ = 1
  rw [(characterEvalAlgEquiv K A).apply_symm_apply, Pi.single_eq_same]

@[simp]
theorem apply_primitiveIdempotentOfCharacter_ne {ψ χ : A →ₐ[K] K} (h : ψ ≠ χ) :
    ψ (primitiveIdempotentOfCharacter K A χ) = 0 := by
  classical
  change characterEvalAlgEquiv K A ((characterEvalAlgEquiv K A).symm _) ψ = 0
  rw [(characterEvalAlgEquiv K A).apply_symm_apply, Pi.single_eq_of_ne h]

theorem apply_primitiveIdempotentOfCharacter [DecidableEq (A →ₐ[K] K)] (ψ χ : A →ₐ[K] K) :
    ψ (primitiveIdempotentOfCharacter K A χ) = if ψ = χ then 1 else 0 := by
  split_ifs with h
  · subst h; exact apply_primitiveIdempotentOfCharacter_self K A ψ
  · exact apply_primitiveIdempotentOfCharacter_ne K A h

theorem mul_primitiveIdempotentOfCharacter (a : A) (χ : A →ₐ[K] K) :
    a * primitiveIdempotentOfCharacter K A χ = χ a • primitiveIdempotentOfCharacter K A χ := by
  apply (characterEvalAlgEquiv K A).injective; ext ψ
  simp only [characterEvalAlgEquiv_apply, map_mul, map_smul, smul_eq_mul]
  by_cases hψ : ψ = χ <;> simp [hψ]

theorem isPrimitiveIdempotent_primitiveIdempotentOfCharacter (χ : A →ₐ[K] K) :
    TauCeti.IsPrimitiveIdempotent (primitiveIdempotentOfCharacter K A χ) := by
  let e := primitiveIdempotentOfCharacter K A χ
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq ?_ ?_ fun f hf hef _ ↦ ?_
  · change e * e = e
    rw [mul_primitiveIdempotentOfCharacter, apply_primitiveIdempotentOfCharacter_self, one_smul]
  · intro he0
    have h1 := apply_primitiveIdempotentOfCharacter_self K A χ
    rw [he0, map_zero] at h1; exact zero_ne_one h1
  · have hidemK : χ f * χ f = χ f := by rw [← map_mul, hf.eq]
    rcases eq_zero_or_one_of_mul_self hidemK with h0 | h1
    · left; apply (characterEvalAlgEquiv K A).injective; ext ψ
      rw [characterEvalAlgEquiv_apply, map_zero]
      by_cases hψ : ψ = χ
      · subst hψ; exact h0
      · have hmul : ψ e * ψ f = ψ f := by rw [← map_mul, hef]
        rw [apply_primitiveIdempotentOfCharacter_ne K A hψ, zero_mul] at hmul; exact hmul.symm
    · right; apply (characterEvalAlgEquiv K A).injective; ext ψ
      by_cases hψ : ψ = χ
      · subst hψ; rw [characterEvalAlgEquiv_apply, h1]
        exact (apply_primitiveIdempotentOfCharacter_self K A ψ).symm
      · have hmul : ψ e * ψ f = ψ f := by rw [← map_mul, hef]
        rw [apply_primitiveIdempotentOfCharacter_ne K A hψ, zero_mul] at hmul
        rw [characterEvalAlgEquiv_apply, ← hmul]
        exact (apply_primitiveIdempotentOfCharacter_ne K A hψ).symm

/-- The family of primitive idempotents indexed by characters `A →ₐ[K] K` forms a
`CompleteOrthogonalIdempotents` family. -/
theorem completeOrthogonalIdempotents_primitiveIdempotentOfCharacter [Fintype (A →ₐ[K] K)] :
    CompleteOrthogonalIdempotents (primitiveIdempotentOfCharacter K A) where
  idem χ := by
    change primitiveIdempotentOfCharacter K A χ * primitiveIdempotentOfCharacter K A χ =
      primitiveIdempotentOfCharacter K A χ
    rw [mul_primitiveIdempotentOfCharacter, apply_primitiveIdempotentOfCharacter_self, one_smul]
  ortho χ ψ hne := by
    change primitiveIdempotentOfCharacter K A χ * primitiveIdempotentOfCharacter K A ψ = 0
    rw [mul_primitiveIdempotentOfCharacter, apply_primitiveIdempotentOfCharacter_ne K A hne.symm,
      zero_smul]
  complete := by
    classical
    apply (characterEvalAlgEquiv K A).injective; ext ψ
    simp only [characterEvalAlgEquiv_apply, map_sum, apply_primitiveIdempotentOfCharacter, map_one]
    simp

/-- Every primitive idempotent of `A` arises from a unique character `χ : A →ₐ[K] K`. -/
theorem exists_character_of_isPrimitiveIdempotent {e : A}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    ∃! χ : A →ₐ[K] K, primitiveIdempotentOfCharacter K A χ = e := by
  classical
  have : Finite (A →ₐ[K] K) := Finite.algHom K A K
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite (A →ₐ[K] K)
  have hfam := completeOrthogonalIdempotents_primitiveIdempotentOfCharacter K A
  have hesum : e = ∑ χ : A →ₐ[K] K, χ e • primitiveIdempotentOfCharacter K A χ := by
    rw [← Finset.sum_congr rfl fun χ _ ↦ mul_primitiveIdempotentOfCharacter K A e χ,
      ← Finset.mul_sum, hfam.complete, mul_one]
  have hex : ∃ χ : A →ₐ[K] K, χ e = 1 := by
    by_contra! hne
    have h0 : ∀ χ : A →ₐ[K] K, χ e = 0 := fun χ ↦
      (eq_zero_or_one_of_mul_self (by rw [← map_mul, he.isIdempotentElem.eq])).resolve_right
        (hne χ)
    exact he.ne_zero (by rw [hesum]; exact Finset.sum_eq_zero fun χ _ ↦ by rw [h0 χ, zero_smul])
  obtain ⟨χ, hχ⟩ := hex
  have hmul : e * primitiveIdempotentOfCharacter K A χ = primitiveIdempotentOfCharacter K A χ := by
    rw [mul_primitiveIdempotentOfCharacter, hχ, one_smul]
  have hexist : primitiveIdempotentOfCharacter K A χ = e :=
    (he.eq_zero_or_eq (hfam.idem χ) hmul ((mul_comm _ _).trans hmul)).resolve_left
      (isPrimitiveIdempotent_primitiveIdempotentOfCharacter K A χ).ne_zero
  refine ⟨χ, hexist, fun ψ hψ ↦ ?_⟩
  by_contra hne
  have h0 := apply_primitiveIdempotentOfCharacter_ne K A (Ne.symm hne)
  rw [← hψ] at hχ; exact one_ne_zero (hχ.symm.trans h0)

/-- Canonical bijection between characters `A →ₐ[K] K` and primitive idempotents of `A`. -/
@[expose] noncomputable def characterEquivPrimitiveIdempotent :
    (A →ₐ[K] K) ≃ { e : A // TauCeti.IsPrimitiveIdempotent e } where
  toFun χ := ⟨primitiveIdempotentOfCharacter K A χ,
    isPrimitiveIdempotent_primitiveIdempotentOfCharacter K A χ⟩
  invFun e := Classical.choose (exists_character_of_isPrimitiveIdempotent K A e.property)
  left_inv χ := ((Classical.choose_spec (exists_character_of_isPrimitiveIdempotent K A
    (isPrimitiveIdempotent_primitiveIdempotentOfCharacter K A χ))).2 χ rfl).symm
  right_inv e :=
    Subtype.ext (Classical.choose_spec (exists_character_of_isPrimitiveIdempotent K A e.property)).1

@[simp]
theorem coe_characterEquivPrimitiveIdempotent_apply (χ : A →ₐ[K] K) :
    (characterEquivPrimitiveIdempotent K A χ : A) = primitiveIdempotentOfCharacter K A χ := rfl

theorem apply_characterEquivPrimitiveIdempotent_symm
    (e : { e : A // TauCeti.IsPrimitiveIdempotent e }) :
    (characterEquivPrimitiveIdempotent K A).symm e (e : A) = 1 := by
  have hχ : primitiveIdempotentOfCharacter K A
      ((characterEquivPrimitiveIdempotent K A).symm e) = (e : A) :=
    (Classical.choose_spec (exists_character_of_isPrimitiveIdempotent K A e.property)).1
  rw [← hχ]; exact apply_primitiveIdempotentOfCharacter_self K A _

theorem eq_character_of_apply_primitiveIdempotent_eq_one {ψ χ : A →ₐ[K] K}
    (h : ψ (primitiveIdempotentOfCharacter K A χ) = 1) : ψ = χ := by
  by_contra hne; rw [apply_primitiveIdempotentOfCharacter_ne K A hne] at h; exact zero_ne_one h

/-- Canonical `Fin n` enumeration of the characters `A →ₐ[K] K`, where `n = Module.finrank K A`. -/
theorem exists_fin_equiv_algHom :
    ∃ (n : ℕ) (_ : n = Module.finrank K A), Nonempty (Fin n ≃ (A →ₐ[K] K)) :=
  let ⟨n, φ, hn⟩ := IsSemisimpleRing.exists_algEquiv_pi_field K A
  ⟨n, hn, ⟨(Pi.evalAlgHomEquiv K (Fin n)).trans (φ.arrowCongr AlgEquiv.refl).symm⟩⟩

/-- Canonical `Fin n` enumeration of the primitive idempotents of `A`, where
`n = Module.finrank K A`. -/
theorem exists_fin_equiv_primitiveIdempotent :
    ∃ (n : ℕ) (_ : n = Module.finrank K A),
      Nonempty (Fin n ≃ { e : A // TauCeti.IsPrimitiveIdempotent e }) :=
  let ⟨n, hn, ⟨e⟩⟩ := exists_fin_equiv_algHom K A
  ⟨n, hn, ⟨e.trans (characterEquivPrimitiveIdempotent K A)⟩⟩

/-- The primitive idempotents of `A` form a canonical `K`-basis of `A`. -/
noncomputable def primitiveIdempotentBasis :
    Module.Basis { e : A // TauCeti.IsPrimitiveIdempotent e } K A := by
  classical
  have : Finite (A →ₐ[K] K) := Finite.algHom K A K
  let : Fintype (A →ₐ[K] K) := Fintype.ofFinite (A →ₐ[K] K)
  exact ((Pi.basisFun K (A →ₐ[K] K)).map (characterEvalAlgEquiv K A).symm.toLinearEquiv).reindex
    (characterEquivPrimitiveIdempotent K A)

@[simp]
theorem primitiveIdempotentBasis_apply (e : { e : A // TauCeti.IsPrimitiveIdempotent e }) :
    primitiveIdempotentBasis K A e = (e : A) := by
  classical
  simp only [primitiveIdempotentBasis, Module.Basis.reindex_apply, Module.Basis.map_apply,
    Pi.basisFun_apply]
  exact (Classical.choose_spec (exists_character_of_isPrimitiveIdempotent K A e.property)).1

end CharacterAndPrimitiveIdempotent

end Algebra

namespace Subalgebra

/-- Every `K`-subalgebra of a commutative semisimple ring is reduced. -/
theorem isReduced_of_comm_isSemisimpleRing
    {K : Type*} {A : Type u} [Field K] [CommRing A] [Algebra K A] [IsSemisimpleRing A]
    (S : Subalgebra K A) : IsReduced S := by
  have hiff : IsSemisimpleRing A ↔ IsArtinianRing A ∧ IsReduced A :=
    (CommRing.isSemisimpleRing_tfae A).out 1 2
  have : IsReduced A := (hiff.mp inferInstance).2
  exact ⟨fun x ⟨n, hn⟩ ↦
    Subtype.ext (IsReduced.eq_zero (x : A) ⟨n, by simpa using congrArg S.val hn⟩)⟩

/-- Every `K`-subalgebra `S` of a finite-dimensional commutative semisimple `K`-algebra `A` is
semisimple. -/
theorem isSemisimpleRing_of_comm_finiteDimensional
    {K : Type*} {A : Type u} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsSemisimpleRing A] (S : Subalgebra K A) :
    IsSemisimpleRing S :=
  ((CommRing.isSemisimpleRing_tfae S).out 2 1 :
    IsArtinianRing S ∧ IsReduced S ↔ IsSemisimpleRing S).mp
      ⟨IsArtinianRing.of_finite K S, S.isReduced_of_comm_isSemisimpleRing⟩

end Subalgebra

namespace AlgHom

open Algebra (primitiveIdempotentOfCharacter isPrimitiveIdempotent_primitiveIdempotentOfCharacter
  completeOrthogonalIdempotents_primitiveIdempotentOfCharacter mul_primitiveIdempotentOfCharacter
  eq_character_of_apply_primitiveIdempotent_eq_one)

/-- For any nested pair `S₁ ≤ S₂` of `K`-subalgebras of a finite-dimensional commutative semisimple
algebra `A` over an algebraically closed field `K`, the character restriction map
`(S₂ →ₐ[K] K) → (S₁ →ₐ[K] K)` is surjective. -/
theorem surjective_comp_inclusion_of_le
    {K : Type*} {A : Type u} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [IsSemisimpleRing A] {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) :
    Function.Surjective fun χ : S₂ →ₐ[K] K ↦ χ.comp (Subalgebra.inclusion hS) := by
  classical
  have : IsSemisimpleRing S₁ := S₁.isSemisimpleRing_of_comm_finiteDimensional
  have : IsSemisimpleRing S₂ := S₂.isSemisimpleRing_of_comm_finiteDimensional
  have := Finite.algHom K S₂ K
  let : Fintype (S₂ →ₐ[K] K) := Fintype.ofFinite (S₂ →ₐ[K] K)
  intro χ₁
  let ι : S₁ →ₐ[K] S₂ := Subalgebra.inclusion hS
  let e₁ : S₁ := primitiveIdempotentOfCharacter K S₁ χ₁
  have he₁_prim : TauCeti.IsPrimitiveIdempotent e₁ :=
    isPrimitiveIdempotent_primitiveIdempotentOfCharacter K S₁ χ₁
  have hιe₁_ne : ι e₁ ≠ 0 := fun h0 ↦
    he₁_prim.ne_zero (Subalgebra.inclusion_injective hS (h0.trans (map_zero ι).symm))
  have hfam₂ := completeOrthogonalIdempotents_primitiveIdempotentOfCharacter K S₂
  have hsum : ι e₁ = ∑ χ₂ : S₂ →ₐ[K] K, χ₂ (ι e₁) • primitiveIdempotentOfCharacter K S₂ χ₂ := by
    rw [← Finset.sum_congr rfl fun χ₂ _ ↦ mul_primitiveIdempotentOfCharacter K S₂ (ι e₁) χ₂,
      ← Finset.mul_sum, hfam₂.complete, mul_one]
  obtain ⟨χ₂, hχ₂_ne⟩ : ∃ χ₂ : S₂ →ₐ[K] K, χ₂ (ι e₁) ≠ 0 := by
    by_contra! h0
    exact hιe₁_ne (by rw [hsum]; exact Finset.sum_eq_zero fun χ₂ _ ↦ by rw [h0 χ₂, zero_smul])
  have hsq : χ₂ (ι e₁) * χ₂ (ι e₁) = χ₂ (ι e₁) := by
    rw [← map_mul, ← map_mul, he₁_prim.isIdempotentElem.eq]
  exact ⟨χ₂, eq_character_of_apply_primitiveIdempotent_eq_one K S₁
    ((eq_zero_or_one_of_mul_self hsq).resolve_left hχ₂_ne)⟩

end AlgHom

namespace Subalgebra

open Algebra (primitiveIdempotentOfCharacter isPrimitiveIdempotent_primitiveIdempotentOfCharacter
  completeOrthogonalIdempotents_primitiveIdempotentOfCharacter mul_primitiveIdempotentOfCharacter
  eq_character_of_apply_primitiveIdempotent_eq_one exists_character_of_isPrimitiveIdempotent
  characterEquivPrimitiveIdempotent apply_primitiveIdempotentOfCharacter_self
  apply_primitiveIdempotentOfCharacter_ne)

section TowerRefinement

variable {K : Type*} {A : Type u} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
variable [FiniteDimensional K A] [IsSemisimpleRing A]

omit [IsAlgClosed K] [FiniteDimensional K A] [IsSemisimpleRing A] in
/-- In a nested pair `S₁ ≤ S₂`, every primitive idempotent `e` of `S₁` and every primitive
idempotent `f` of `S₂` satisfy `(e : A) * (f : A) = (f : A)` or `(e : A) * (f : A) = 0`. -/
theorem mul_primitiveIdempotent_eq_self_or_zero_of_le
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e)
    {f : S₂} (hf : TauCeti.IsPrimitiveIdempotent f) :
    (e : A) * (f : A) = (f : A) ∨ (e : A) * (f : A) = 0 := by
  let ι : S₁ →ₐ[K] S₂ := Subalgebra.inclusion hS
  have hidem : IsIdempotentElem (ι e * f) := (he.isIdempotentElem.map ι).mul hf.isIdempotentElem
  have hleft : f * (ι e * f) = ι e * f := by
    rw [mul_comm f (ι e * f), mul_assoc, hf.isIdempotentElem.eq]
  rcases hf.eq_zero_or_eq hidem hleft (by rw [mul_assoc, hf.isIdempotentElem.eq]) with h0 | h1
  · right; simpa [ι] using congrArg S₂.val h0
  · left; simpa [ι] using congrArg S₂.val h1

/-- Every primitive idempotent `e` of `S₁` lies above at least one primitive idempotent `f` of
`S₂` (`(e : A) * (f : A) = (f : A)`). -/
theorem exists_primitiveIdempotent_fiber_of_le
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e) :
    ∃ f : S₂, TauCeti.IsPrimitiveIdempotent f ∧ (e : A) * (f : A) = (f : A) := by
  have : IsSemisimpleRing S₁ := S₁.isSemisimpleRing_of_comm_finiteDimensional
  have : IsSemisimpleRing S₂ := S₂.isSemisimpleRing_of_comm_finiteDimensional
  obtain ⟨χ₁, hχ₁, _⟩ := exists_character_of_isPrimitiveIdempotent K S₁ he; subst hχ₁
  obtain ⟨χ₂, hχ₂⟩ := AlgHom.surjective_comp_inclusion_of_le hS χ₁
  let f : S₂ := primitiveIdempotentOfCharacter K S₂ χ₂
  refine ⟨f, isPrimitiveIdempotent_primitiveIdempotentOfCharacter K S₂ χ₂, ?_⟩
  have hmul : Subalgebra.inclusion hS (primitiveIdempotentOfCharacter K S₁ χ₁) * f = f := by
    rw [mul_primitiveIdempotentOfCharacter,
      show χ₂ (Subalgebra.inclusion hS (primitiveIdempotentOfCharacter K S₁ χ₁)) = 1 by
        simpa using DFunLike.congr_fun hχ₂ (primitiveIdempotentOfCharacter K S₁ χ₁),
      one_smul]
  simpa using congrArg S₂.val hmul

/-- Every primitive idempotent `e` of `S₁` splits in `A` as the sum of the primitive idempotents
`f` of `S₂` lying in its fiber (`(e : A) * (f : A) = (f : A)`). -/
theorem primitiveIdempotent_eq_sum_fiber_of_le
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) [Fintype { f : S₂ // TauCeti.IsPrimitiveIdempotent f }]
    {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e)
    [DecidablePred fun f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f } ↦
      (e : A) * (f.val : A) = (f.val : A)] :
    (e : A) = ∑ f ∈ Finset.univ.filter (fun f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f } ↦
      (e : A) * (f.val : A) = (f.val : A)), (f.val : A) := by
  have : IsSemisimpleRing S₁ := S₁.isSemisimpleRing_of_comm_finiteDimensional
  have : IsSemisimpleRing S₂ := S₂.isSemisimpleRing_of_comm_finiteDimensional
  have : Finite (S₂ →ₐ[K] K) := Finite.algHom K S₂ K
  let : Fintype (S₂ →ₐ[K] K) := Fintype.ofFinite (S₂ →ₐ[K] K)
  have hsum_all : (∑ f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f }, f.val) = (1 : S₂) := by
    rw [← (characterEquivPrimitiveIdempotent K S₂).sum_comp
      (fun f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f } ↦ f.val)]
    exact (completeOrthogonalIdempotents_primitiveIdempotentOfCharacter K S₂).complete
  let ι : S₁ →ₐ[K] S₂ := Subalgebra.inclusion hS
  have hιe : ι e = ∑ f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f }, ι e * f.val := by
    rw [← Finset.mul_sum, hsum_all, mul_one]
  have hA : (e : A) =
      ∑ f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f }, (e : A) * (f.val : A) := by
    simpa [ι, map_sum, map_mul] using congrArg S₂.val hιe
  conv_lhs => rw [hA]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f } ↦ (e : A) * (f.val : A) = (f.val : A)),
    Finset.sum_congr rfl (fun f hf ↦ (Finset.mem_filter.mp hf).2),
    Finset.sum_eq_zero (fun f hf ↦
      (Subalgebra.mul_primitiveIdempotent_eq_self_or_zero_of_le hS he f.property).resolve_left
        (Finset.mem_filter.mp hf).2),
    add_zero]

/-- The fiber of primitive idempotents of `S₂` lying over any primitive idempotent `e` of `S₁`
is nonempty. -/
theorem fiber_nonempty_of_le
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) [Fintype { f : S₂ // TauCeti.IsPrimitiveIdempotent f }]
    {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e)
    [DecidablePred fun f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f } ↦
      (e : A) * (f.val : A) = (f.val : A)] :
    (Finset.univ.filter (fun f : { f : S₂ // TauCeti.IsPrimitiveIdempotent f } ↦
      (e : A) * (f.val : A) = (f.val : A))).Nonempty := by
  obtain ⟨f, hf, hmul⟩ := Subalgebra.exists_primitiveIdempotent_fiber_of_le hS he
  exact ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul⟩⟩

omit [FiniteDimensional K A] [IsSemisimpleRing A] in
private lemma character_apply_of_fiber {S₁ S₂ : Subalgebra K A}
    [FiniteDimensional K S₁] [IsSemisimpleRing S₁]
    {e : S₁} (_he : TauCeti.IsPrimitiveIdempotent e) {f : S₂} (hmul : (e : A) * (f : A) = (f : A))
    {ψ₁ : S₁ →ₐ[K] K} (hψ₁ : primitiveIdempotentOfCharacter K S₁ ψ₁ = e)
    {χ₂ : S₂ →ₐ[K] K} (hχ₂ : χ₂ f = 1) {x : A} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    χ₂ ⟨x, hx₂⟩ = ψ₁ ⟨x, hx₁⟩ := by
  have hmul₁ : (⟨x, hx₁⟩ : S₁) * e = ψ₁ ⟨x, hx₁⟩ • e := by
    rw [← hψ₁, mul_primitiveIdempotentOfCharacter]
  have hmul₂ : (⟨x, hx₂⟩ : S₂) * f = ψ₁ ⟨x, hx₁⟩ • f := Subtype.ext <| by
    change x * (f : A) = ψ₁ ⟨x, hx₁⟩ • (f : A)
    rw [← hmul, ← mul_assoc,
      show x * (e : A) = ψ₁ ⟨x, hx₁⟩ • (e : A) from congrArg S₁.val hmul₁,
      Algebra.smul_mul_assoc, hmul]
  have hmap := congrArg χ₂ hmul₂
  rwa [map_mul, map_smul, smul_eq_mul, hχ₂, mul_one, mul_one] at hmap

omit [FiniteDimensional K A] [IsSemisimpleRing A] in
private lemma false_of_distinct_primIdem_character_eq {S₂ : Subalgebra K A}
    [FiniteDimensional K S₂] [IsSemisimpleRing S₂]
    {f₁ f₂ : S₂} (hf₁ : TauCeti.IsPrimitiveIdempotent f₁) (hf₂ : TauCeti.IsPrimitiveIdempotent f₂)
    (hne : f₁ ≠ f₂) {χ₂ : S₂ →ₐ[K] K} (hχ₂f₂ : χ₂ f₂ = 1) (hχ₂f₁ : χ₂ f₁ = 1) : False := by
  obtain ⟨φ₂, hφ₂⟩ := exists_character_of_isPrimitiveIdempotent K S₂ hf₂
  have hχ₂_eq : χ₂ = φ₂ := eq_character_of_apply_primitiveIdempotent_eq_one K S₂ (by rwa [hφ₂.1])
  obtain ⟨φ₁, hφ₁⟩ := exists_character_of_isPrimitiveIdempotent K S₂ hf₁
  have hφ_ne : φ₁ ≠ φ₂ := fun h ↦ hne (hφ₁.1.symm.trans (h ▸ hφ₂.1))
  have h0 := apply_primitiveIdempotentOfCharacter_ne K S₂ hφ_ne.symm
  rw [hφ₁.1, ← hχ₂_eq, hχ₂f₁] at h0; exact one_ne_zero h0

/-- If `S₁ ≤ S₂ ≤ Algebra.adjoin K (insert (g : A) (S₁ : Set A))` for `g : S₂`, then any two
distinct primitive idempotents `f₁ ≠ f₂` of `S₂` over the same primitive idempotent `e` of `S₁`
have distinct character values `χ₁ g ≠ χ₂ g`. -/
theorem character_ne_of_mem_adjoin_insert
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) {g : S₂}
    (hadj : S₂ ≤ Algebra.adjoin K (insert (g : A) (S₁ : Set A)))
    {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e) {f₁ f₂ : S₂}
    (hf₁ : TauCeti.IsPrimitiveIdempotent f₁) (hf₂ : TauCeti.IsPrimitiveIdempotent f₂)
    (hne : f₁ ≠ f₂) (hmul₁ : (e : A) * (f₁ : A) = (f₁ : A))
    (hmul₂ : (e : A) * (f₂ : A) = (f₂ : A))
    {χ₁ χ₂ : S₂ →ₐ[K] K} (hχ₁ : χ₁ f₁ = 1) (hχ₂ : χ₂ f₂ = 1) : χ₁ g ≠ χ₂ g := by
  have : IsSemisimpleRing S₁ := S₁.isSemisimpleRing_of_comm_finiteDimensional
  have : IsSemisimpleRing S₂ := S₂.isSemisimpleRing_of_comm_finiteDimensional
  intro hg_eq
  obtain ⟨ψ₁, hψ₁⟩ := exists_character_of_isPrimitiveIdempotent K S₁ he
  have hle_eq : Algebra.adjoin K (insert (g : A) (S₁ : Set A)) ≤
      (AlgHom.equalizer χ₁ χ₂).map S₂.val := by
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact ⟨g, hg_eq, rfl⟩
    · refine ⟨⟨x, hS hx⟩, ?_, rfl⟩
      change χ₁ ⟨x, hS hx⟩ = χ₂ ⟨x, hS hx⟩
      rw [character_apply_of_fiber he hmul₁ hψ₁.1 hχ₁ hx (hS hx),
        character_apply_of_fiber he hmul₂ hψ₁.1 hχ₂ hx (hS hx)]
  obtain ⟨y, hy, hyf⟩ := hle_eq (hadj f₁.property); obtain rfl : y = f₁ := Subtype.ext hyf
  exact false_of_distinct_primIdem_character_eq hf₁ hf₂ hne hχ₂ (hy.symm.trans hχ₁)

/-- Eigenvalue form of distinctness in a simple subalgebra extension: if
`S₁ ≤ S₂ ≤ Algebra.adjoin K (insert g (S₁ : Set A))` with `hg : g ∈ S₂`, and distinct primitive
idempotents `f₁ ≠ f₂` of `S₂` over `e` satisfy `g * (f₁ : A) = c₁ • (f₁ : A)` and
`g * (f₂ : A) = c₂ • (f₂ : A)`, then `c₁ ≠ c₂`. -/
theorem eigenvalue_ne_of_le_adjoin_insert
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) {g : A} (hg : g ∈ S₂)
    (hadj : S₂ ≤ Algebra.adjoin K (insert g (S₁ : Set A)))
    {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e) {f₁ f₂ : S₂}
    (hf₁ : TauCeti.IsPrimitiveIdempotent f₁) (hf₂ : TauCeti.IsPrimitiveIdempotent f₂)
    (hne : f₁ ≠ f₂) (hmul₁ : (e : A) * (f₁ : A) = (f₁ : A))
    (hmul₂ : (e : A) * (f₂ : A) = (f₂ : A))
    {c₁ c₂ : K} (heig₁ : g * (f₁ : A) = c₁ • (f₁ : A))
    (heig₂ : g * (f₂ : A) = c₂ • (f₂ : A)) : c₁ ≠ c₂ := by
  have : IsSemisimpleRing S₂ := S₂.isSemisimpleRing_of_comm_finiteDimensional
  obtain ⟨χ₁, hχ₁⟩ := exists_character_of_isPrimitiveIdempotent K S₂ hf₁
  obtain ⟨χ₂, hχ₂⟩ := exists_character_of_isPrimitiveIdempotent K S₂ hf₂
  have hχ₁_one : χ₁ f₁ = 1 := by rw [← hχ₁.1, apply_primitiveIdempotentOfCharacter_self]
  have hχ₂_one : χ₂ f₂ = 1 := by rw [← hχ₂.1, apply_primitiveIdempotentOfCharacter_self]
  have hc₁ : χ₁ ⟨g, hg⟩ = c₁ := by
    have hmap := congrArg χ₁ (Subtype.ext heig₁ : (⟨g, hg⟩ : S₂) * f₁ = c₁ • f₁)
    rwa [map_mul, map_smul, smul_eq_mul, hχ₁_one, mul_one, mul_one] at hmap
  have hc₂ : χ₂ ⟨g, hg⟩ = c₂ := by
    have hmap := congrArg χ₂ (Subtype.ext heig₂ : (⟨g, hg⟩ : S₂) * f₂ = c₂ • f₂)
    rwa [map_mul, map_smul, smul_eq_mul, hχ₂_one, mul_one, mul_one] at hmap
  rw [← hc₁, ← hc₂]
  exact Subalgebra.character_ne_of_mem_adjoin_insert hS (g := ⟨g, hg⟩) hadj he hf₁ hf₂ hne
    hmul₁ hmul₂ hχ₁_one hχ₂_one

/-- Ambient-character form of distinctness in a simple subalgebra extension: for any `g : A`
(not necessarily in `S₂`) with `S₁ ≤ S₂ ≤ Algebra.adjoin K (insert g (S₁ : Set A))`, any two
characters `ψ₁, ψ₂ : A →ₐ[K] K` extending distinct primitive idempotents `f₁ ≠ f₂` of `S₂`
over `e` satisfy `ψ₁ g ≠ ψ₂ g`. -/
theorem algHom_ne_of_le_adjoin_insert
    {S₁ S₂ : Subalgebra K A} (hS : S₁ ≤ S₂) {g : A}
    (hadj : S₂ ≤ Algebra.adjoin K (insert g (S₁ : Set A)))
    {e : S₁} (he : TauCeti.IsPrimitiveIdempotent e) {f₁ f₂ : S₂}
    (hf₁ : TauCeti.IsPrimitiveIdempotent f₁) (hf₂ : TauCeti.IsPrimitiveIdempotent f₂)
    (hne : f₁ ≠ f₂) (hmul₁ : (e : A) * (f₁ : A) = (f₁ : A))
    (hmul₂ : (e : A) * (f₂ : A) = (f₂ : A))
    {ψ₁ ψ₂ : A →ₐ[K] K} (hψ₁ : ψ₁ (f₁ : A) = 1) (hψ₂ : ψ₂ (f₂ : A) = 1) : ψ₁ g ≠ ψ₂ g := by
  have : IsSemisimpleRing S₁ := S₁.isSemisimpleRing_of_comm_finiteDimensional
  have : IsSemisimpleRing S₂ := S₂.isSemisimpleRing_of_comm_finiteDimensional
  intro hg_eq
  obtain ⟨φ₁, hφ₁⟩ := exists_character_of_isPrimitiveIdempotent K S₁ he
  have hle_eq : Algebra.adjoin K (insert g (S₁ : Set A)) ≤ AlgHom.equalizer ψ₁ ψ₂ := by
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | hx)
    · exact hg_eq
    · change (ψ₁.comp S₂.val) ⟨x, hS hx⟩ = (ψ₂.comp S₂.val) ⟨x, hS hx⟩
      rw [character_apply_of_fiber he hmul₁ hφ₁.1 hψ₁ hx (hS hx),
        character_apply_of_fiber he hmul₂ hφ₁.1 hψ₂ hx (hS hx)]
  exact false_of_distinct_primIdem_character_eq hf₁ hf₂ hne (χ₂ := ψ₂.comp S₂.val) hψ₂
    ((hle_eq (hadj f₁.property)).symm.trans hψ₁)

end TowerRefinement

end Subalgebra

end CanonicalSplittingAndTowers

/-! ### 4. Concrete Witnesses and Sharpness Non-Examples -/

namespace Algebra

section WitnessesAndNonExamples

/-- Standard coordinate idempotent family on `Fin 3 → ℚ`. -/
def witnessIdem3 : Fin 3 → (Fin 3 → ℚ) := fun i ↦ Pi.single i (1 : ℚ)

theorem witnessIdem3_complete : CompleteOrthogonalIdempotents witnessIdem3 :=
  CompleteOrthogonalIdempotents.single fun _ : Fin 3 ↦ ℚ

/-- One-layer witness on `Fin 3 → ℚ`: for `C = ![1, 2, 3]`, `lagrangeProjector Finset.univ i x C`
reconstructs each coordinate idempotent `Pi.single i 1`, and the Vandermonde evaluation matrix
has determinant `2 ≠ 0`. -/
theorem oneLayer_witness_fin3_rat :
    let x : Fin 3 → ℚ := ![1, 2, 3]
    let C : Fin 3 → ℚ := ∑ i : Fin 3, x i • witnessIdem3 i
    (∀ i : Fin 3, lagrangeProjector Finset.univ i x C = witnessIdem3 i) ∧
      IsUnit (monomialEvalMatrix (fun _ : Fin 1 ↦ x) (fun j _ ↦ j.val)
        (Equiv.refl (Fin 3))).det := by
  intro x C
  have hx : Pairwise (fun i j : Fin 3 ↦ x i ≠ x j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x]
  refine ⟨fun i ↦ lagrangeProjector_eq_idem_oneLayer witnessIdem3_complete x hx C rfl i, ?_⟩
  rw [show (monomialEvalMatrix (fun _ : Fin 1 ↦ x) (fun j _ ↦ j.val)
      (Equiv.refl (Fin 3))).det = 2 by simp [Matrix.det_fin_three, x]; norm_num]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Two-layer witness on `Fin 3 → ℚ` with blocks `B 0 = {0, 1}` and `B 1 = {2}`, coarse generator
`C₁ = ![10, 10, 20]`, and fine generator `C₂ = ![1, 2, 1]` (whose eigenvalues `x₂ 0 = x₂ 2 = 1`
coincide across distinct blocks): every fine idempotent `Pi.single b 1` lies in the staircase
span `Submodule.span ℚ { C₁ ^ m₁ * C₂ ^ m₂ | m₁ < (S₁ (m₂ + 1)).card }` (spanned by
`{1, C₁, C₂}`). -/
theorem twoLayer_witness_fin3_rat :
    let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {2}]
    let P₁ : Fin 2 → (Fin 3 → ℚ) := fun a ↦ ∑ b ∈ B a, witnessIdem3 b
    let x₁ : Fin 2 → ℚ := ![10, 20]
    let C₁ : Fin 3 → ℚ := ∑ a : Fin 2, x₁ a • P₁ a
    let x₂ : Fin 3 → ℚ := ![1, 2, 1]
    let C₂ : Fin 3 → ℚ := ∑ b : Fin 3, x₂ b • witnessIdem3 b
    let S₁ : ℕ → Finset (Fin 2) := fun d ↦ Finset.univ.filter fun a' ↦ d ≤ (B a').card
    (∀ b : Fin 3, witnessIdem3 b ∈
      Submodule.span ℚ { y : Fin 3 → ℚ |
        ∃ m₁ m₂, m₁ < (S₁ (m₂ + 1)).card ∧ y = C₁ ^ m₁ * C₂ ^ m₂ }) ∧
      (∀ b : Fin 3, witnessIdem3 b ∈ Submodule.span ℚ ({1, C₁, C₂} : Set (Fin 3 → ℚ))) := by
  intro B P₁ x₁ C₁ x₂ C₂ S₁
  have hP₁ : CompleteOrthogonalIdempotents P₁ := by
    refine ⟨⟨fun a ↦ ?_, fun a a' haa' ↦ ?_⟩, ?_⟩
    · change P₁ a * P₁ a = P₁ a
      fin_cases a <;> ext i <;> fin_cases i <;> simp [P₁, B, witnessIdem3]
    · fin_cases a <;> fin_cases a' <;>
        first | exact absurd rfl haa' | (ext i; fin_cases i <;> simp [P₁, B, witnessIdem3])
    · rw [Fin.sum_univ_two]; ext i; fin_cases i <;> simp [P₁, B, witnessIdem3]
  have hx₁ : Pairwise (fun a a' : Fin 2 ↦ x₁ a ≠ x₁ a') := fun a a' haa' ↦ by
    fin_cases a <;> fin_cases a' <;> simp_all [x₁]
  have hx₂ : ∀ a : Fin 2, (B a : Set (Fin 3)).Pairwise (fun b b' ↦ x₂ b ≠ x₂ b') :=
    fun a b hb b' hb' hbb' ↦ by fin_cases a <;> fin_cases b <;> fin_cases b' <;> simp_all [B, x₂]
  have hspan := idem_mem_span_twoLayer_all hP₁ witnessIdem3_complete B (fun _ ↦ rfl)
    x₁ hx₁ C₁ rfl x₂ hx₂ C₂ rfl
  refine ⟨hspan, fun b ↦ (Submodule.span_le.mpr ?_) (hspan b)⟩
  rintro y ⟨m₁, m₂, hm, rfl⟩
  have hS1 : (S₁ 1).card = 2 := by decide
  have hS2 : (S₁ 2).card = 1 := by decide
  rcases m₂ with _ | _ | k
  · rw [hS1] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm0 | rfl
    · obtain rfl : m₁ = 0 := Nat.lt_one_iff.mp hm0
      simp only [pow_zero, mul_one]; exact Submodule.subset_span (Set.mem_insert 1 _)
    · simp only [pow_one, pow_zero, mul_one]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert C₁ _))
  · rw [hS2] at hm
    obtain rfl : m₁ = 0 := Nat.lt_one_iff.mp hm
    simp only [pow_zero, one_mul]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (by simp)))
  · have hS3 : (S₁ (k + 3)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro a _; fin_cases a <;> simp [B]
    rw [hS3] at hm; exact absurd hm (Nat.not_lt_zero m₁)

/-- Sharpness non-example 1: when two eigenvalues coincide (`x = ![1, 1, 2]`), the Vandermonde
evaluation matrix has determinant `0` and is not a unit. -/
theorem not_isUnit_det_of_coinciding_eigenvalues :
    let x : Fin 3 → ℚ := ![1, 1, 2]
    ¬ IsUnit
      (monomialEvalMatrix (fun _ : Fin 1 ↦ x) (fun j _ ↦ j.val) (Equiv.refl (Fin 3))).det := by
  intro x
  rw [show (monomialEvalMatrix (fun _ : Fin 1 ↦ x) (fun j _ ↦ j.val) (Equiv.refl (Fin 3))).det =
      0 by simp [Matrix.det_fin_three, x], isUnit_iff_ne_zero]
  simp

/-- Sharpness non-example 2: over an algebraically closed field `K = AlgebraicClosure ℚ`, if
`S₁` is generated by `![1, 1, 0]` in `A = Fin 3 → K`, and `g = ![5, 5, 7]` has coinciding
eigenvalues `5 = 5` on the two distinct primitive idempotents `Pi.single 0 1` and `Pi.single 1 1`
in the fiber over `![1, 1, 0]`, then `⊤` is not contained in
`Algebra.adjoin K (insert g (S₁ : Set (Fin 3 → K)))`. -/
theorem not_le_adjoin_of_coinciding_sibling_eigenvalues :
    let K := AlgebraicClosure ℚ
    let A := Fin 3 → K
    let e0 : A := ![1, 1, 0]
    let S₁ : Subalgebra K A := Algebra.adjoin K {e0}
    let g : A := ![5, 5, 7]
    ¬ (⊤ ≤ Algebra.adjoin K (insert g (S₁ : Set A))) := by
  intro K A e0 S₁ g hle
  let eqSub : Subalgebra K A :=
    { carrier := { y : A | y 0 = y 1 }
      mul_mem' := fun {a b} ha hb ↦ by change a 0 * b 0 = a 1 * b 1; rw [ha, hb]
      one_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by change a 0 + b 0 = a 1 + b 1; rw [ha, hb]
      zero_mem' := rfl
      algebraMap_mem' := fun _ ↦ rfl }
  have hsub : Algebra.adjoin K (insert g (S₁ : Set A)) ≤ eqSub :=
    Algebra.adjoin_le_iff.mpr fun y hy ↦ hy.elim (fun h ↦ h ▸ rfl)
      ((Algebra.adjoin_le_iff (R := K) (S := eqSub)).mpr (fun z hz ↦ by subst hz; rfl) ·)
  have heq : (Pi.single 0 (1 : K) : A) 0 = (Pi.single 0 (1 : K) : A) 1 := hsub (hle trivial)
  simp at heq

end WitnessesAndNonExamples

end Algebra
