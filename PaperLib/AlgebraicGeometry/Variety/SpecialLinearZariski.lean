/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.LinearAlgebra.Permanent.Glynn

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Logic.Equiv.Option
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim

/-!
# Zariski Topology, Irreducibility, and Dimension of the Special Linear Locus

This module establishes the classical affine Zariski geometry of the special linear locus
`AlgebraicGeometry.specialLinearSet K n = {M : Fin n × Fin n → K | det M = 1}` inside affine
matrix space `Fin n × Fin n → K` under standard Lean axioms:

1. **Irreducibility and primality of the shifted generic determinant polynomial**: for `n ≥ 1`,
   `Matrix.detPoly R n - 1` is irreducible over any commutative integral domain `R` and prime
   over any unique factorization domain `R`. Expanding along entry `(0, 0)` expresses
   `Matrix.detPoly R n - 1` as a degree-one polynomial `c * X (0, 0) + (d - 1)` over the
   polynomial ring in the remaining `n ^ 2 - 1` matrix variables, where `c` involves only rows
   `i ≥ 1` while specializing all off-diagonal row-`0` variables to `0` sends `d - 1` to `-1`.
2. **Zariski closedness and irreducibility**: over any field `K`, `specialLinearSet K n` is the
   zero locus of `Ideal.span {Matrix.detPoly K n - 1}` and hence Zariski closed; over an
   algebraically closed field `K` and `n ≥ 1`, Hilbert's Nullstellensatz together with primality
   of `Matrix.detPoly K n - 1` implies that `specialLinearSet K n` is Zariski irreducible.
3. **Topological Krull dimension**: over any infinite field `K` and `n ≥ 1`, multiplying the
   `n ^ 2 - 1` off-diagonal elementary transvections and `2 × 2` unit-determinant Cartan factors
   produces a polynomial map `(S → K) → (Fin n × Fin n → K)` (`S = {p | p ≠ (0, 0)}`) landing in
   `specialLinearSet K n` whose `(n ^ 2 - 1) × (n ^ 2 - 1)` Jacobian minor at `0` is nonsingular.
   Combined with the proper-closed-subset upper bound inside irreducible `n ^ 2`-dimensional
   affine matrix space, `specialLinearSet K n` has exact Zariski topological Krull dimension
   `n ^ 2 - 1`.

## Main definitions

* `AlgebraicGeometry.specialLinearSet`: the special linear locus
  `{M : Fin n × Fin n → K | det M = 1}` in affine matrix space, with
  `AlgebraicGeometry.specialLinearSet_def` and `AlgebraicGeometry.mem_specialLinearSet_iff`.

## Main results

* `Matrix.irreducible_detPoly_sub_one`, `Matrix.prime_detPoly_sub_one`,
  `Matrix.not_irreducible_detPoly_zero_sub_one`: irreducibility and primality of
  `Matrix.detPoly R n - 1` for `1 ≤ n`, and sharpness at `n = 0`.
* `AlgebraicGeometry.specialLinearSet_eq_zeroLocus`,
  `AlgebraicGeometry.isClosed_affineZariski_specialLinearSet`,
  `AlgebraicGeometry.isIrreducible_affineZariski_specialLinearSet`: principal zero-locus
  representation, Zariski closedness over arbitrary fields, and Zariski irreducibility over
  algebraically closed fields for `1 ≤ n`.
* `AlgebraicGeometry.le_topologicalKrullDim_specialLinearSet`,
  `AlgebraicGeometry.topologicalKrullDim_specialLinearSet_le`,
  `AlgebraicGeometry.topologicalKrullDim_specialLinearSet`: lower bound, upper bound, and exact
  formula `n ^ 2 - 1` for the subspace Zariski Krull dimension over infinite fields (`1 ≤ n`).
* `AlgebraicGeometry.mem_specialLinearSet_one`,
  `AlgebraicGeometry.not_mem_specialLinearSet_zero_of_one_le`,
  `AlgebraicGeometry.specialLinearSet_zero_eq_univ`,
  `AlgebraicGeometry.isIrreducible_affineZariski_specialLinearSet_zero`,
  `AlgebraicGeometry.specialLinearSet_one_eq_singleton`: non-vacuity and low-dimensional
  boundary witnesses.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics, vol. 126,
  Springer-Verlag, New York, 1991.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics, vol. 21,
  Springer-Verlag, New York, 1975.
* I. R. Shafarevich, *Basic Algebraic Geometry 1: Varieties in Projective Space*, 3rd ed.,
  Springer, Heidelberg, 2013.
* Zbigniew Jelonek, *On mappings with Jacobian one*, arXiv:2607.20597 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Order Set TopologicalSpace Topology

/-! ### 1. Irreducibility and primality of the shifted generic determinant polynomial -/

namespace Matrix

private abbrev NonOriginEntry (m : ℕ) : Type :=
  {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)}

private noncomputable def detOriginEquiv (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) R ≃ₐ[R]
      Polynomial (MvPolynomial (NonOriginEntry m) R) :=
  (MvPolynomial.renameEquiv R
      (Equiv.optionSubtypeNe ((0 : Fin (m + 1)), (0 : Fin (m + 1)))).symm).trans
    (MvPolynomial.optionEquivLeft R (NonOriginEntry m))

private lemma detOriginEquiv_X_zero (R : Type*) [CommRing R] (m : ℕ) :
    detOriginEquiv R m (MvPolynomial.X (0, 0)) = Polynomial.X := by
  simp [detOriginEquiv]

private lemma detOriginEquiv_X_of_ne (R : Type*) [CommRing R] (m : ℕ)
    {p : Fin (m + 1) × Fin (m + 1)} (hp : p ≠ (0, 0)) :
    detOriginEquiv R m (MvPolynomial.X p) = Polynomial.C (MvPolynomial.X ⟨p, hp⟩) := by
  simp [detOriginEquiv, Equiv.optionSubtypeNe_symm_of_ne hp]

private noncomputable def cofactorMinorPoly (R : Type*) [CommRing R] (m : ℕ)
    (colMap : Fin m → Fin (m + 1)) : MvPolynomial (NonOriginEntry m) R :=
  (Matrix.of fun i k : Fin m ↦
    MvPolynomial.X (⟨(i.succ, colMap k), fun h ↦ Fin.succ_ne_zero i (Prod.ext_iff.mp h).1⟩ :
      NonOriginEntry m)).det

private lemma detOriginEquiv_submatrix_succ (R : Type*) [CommRing R] (m : ℕ)
    (colMap : Fin m → Fin (m + 1)) :
    detOriginEquiv R m
        (((Matrix.of fun i j : Fin (m + 1) ↦ MvPolynomial.X (i, j)).submatrix
          Fin.succ colMap).det) =
      Polynomial.C (cofactorMinorPoly R m colMap) := by
  change (detOriginEquiv R m).toRingHom
      (((Matrix.of fun i j : Fin (m + 1) ↦ MvPolynomial.X (i, j)).submatrix
        Fin.succ colMap).det) =
    (Polynomial.C : MvPolynomial (NonOriginEntry m) R →+* _) (cofactorMinorPoly R m colMap)
  rw [cofactorMinorPoly, RingHom.map_det, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i k ↦ ?_
  exact detOriginEquiv_X_of_ne R m (p := (i.succ, colMap k))
    (fun h ↦ Fin.succ_ne_zero i (Prod.ext_iff.mp h).1)

private lemma cofactorMinorPoly_succ_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (m : ℕ) :
    cofactorMinorPoly R m Fin.succ ≠ 0 := by
  intro hzero
  have heval : MvPolynomial.eval (fun s : NonOriginEntry m ↦
      if s.val.1 = s.val.2 then (1 : R) else 0) (cofactorMinorPoly R m Fin.succ) = 1 := by
    rw [cofactorMinorPoly, RingHom.map_det]
    have hmat : ((MvPolynomial.eval fun s : NonOriginEntry m ↦
          if s.val.1 = s.val.2 then (1 : R) else 0).mapMatrix
        (Matrix.of fun i k : Fin m ↦
          MvPolynomial.X (⟨(i.succ, k.succ),
            fun h ↦ Fin.succ_ne_zero i (Prod.ext_iff.mp h).1⟩ : NonOriginEntry m))) = 1 := by
      ext i k
      simp [Matrix.one_apply, Fin.succ_inj]
    rw [hmat, Matrix.det_one]
  rw [hzero, map_zero] at heval
  exact zero_ne_one heval

private lemma degreeOf_cofactorMinorPoly_succ_eq_zero {R : Type*} [CommRing R] {m : ℕ}
    {s : NonOriginEntry m} (hs : s.val.1 = 0) :
    MvPolynomial.degreeOf s (cofactorMinorPoly R m Fin.succ) = 0 := by
  classical
  rw [cofactorMinorPoly, Matrix.det_apply]
  refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le s _ _).trans ?_)
  rw [Finset.sup_le_iff]
  intro σ _
  let factor (i : Fin m) : MvPolynomial (NonOriginEntry m) R :=
    MvPolynomial.X ⟨((σ i).succ, i.succ),
      fun h ↦ Fin.succ_ne_zero (σ i) (Prod.ext_iff.mp h).1⟩
  have hprod : MvPolynomial.degreeOf s (∏ i : Fin m, factor i) = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le s Finset.univ factor).trans ?_)
    have hsum_zero : (∑ i : Fin m, MvPolynomial.degreeOf s (factor i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases subsingleton_or_nontrivial R with hsub | hnt
      · rw [Subsingleton.elim (factor i) 0, MvPolynomial.degreeOf_zero]
      · have hne : s ≠ ⟨((σ i).succ, i.succ),
            fun h ↦ Fin.succ_ne_zero (σ i) (Prod.ext_iff.mp h).1⟩ := by
          intro heq
          have h0 : s.val.1 = (σ i).succ := congrArg (fun x : NonOriginEntry m ↦ x.val.1) heq
          exact Fin.succ_ne_zero (σ i) (hs.symm.trans h0).symm
        simp [factor, MvPolynomial.degreeOf_X, hne]
    rw [hsum_zero]
  change MvPolynomial.degreeOf s (Equiv.Perm.sign σ • ∏ i : Fin m, factor i) ≤ 0
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · simp [hsign, hprod]
  · have hsmul : Equiv.Perm.sign σ • (∏ i : Fin m, factor i) =
        MvPolynomial.C (-1 : R) * ∏ i : Fin m, factor i := by
      simp [hsign]
    rw [hsmul]
    exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
      (by rw [MvPolynomial.degreeOf_C, hprod, zero_add])

private lemma evalRowZeroZero_eq_self_of_dvd_cofactorMinorPoly {R : Type*} [CommRing R]
    [IsDomain R] {m : ℕ} {a : MvPolynomial (NonOriginEntry m) R}
    (hdvd : a ∣ cofactorMinorPoly R m Fin.succ) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun s : NonOriginEntry m ↦ if s.val.1 = 0 then 0 else MvPolynomial.X s) a = a := by
  classical
  obtain ⟨b, hb⟩ := hdvd
  have hc_ne : cofactorMinorPoly R m Fin.succ ≠ 0 := cofactorMinorPoly_succ_ne_zero R m
  have ha_ne : a ≠ 0 := by rintro rfl; rw [zero_mul] at hb; exact hc_ne hb
  have hb_ne : b ≠ 0 := by rintro rfl; rw [mul_zero] at hb; exact hc_ne hb
  have hdeg_zero : ∀ s : NonOriginEntry m, s.val.1 = 0 → MvPolynomial.degreeOf s a = 0 := by
    intro s hs
    have hsum : MvPolynomial.degreeOf s a + MvPolynomial.degreeOf s b = 0 := by
      rw [← MvPolynomial.degreeOf_mul_eq ha_ne hb_ne, ← hb,
        degreeOf_cofactorMinorPoly_succ_eq_zero hs]
    omega
  change MvPolynomial.eval₂ MvPolynomial.C
      (fun s : NonOriginEntry m ↦ if s.val.1 = 0 then 0 else MvPolynomial.X s) a = a
  rw [MvPolynomial.eval₂_eq']
  conv_rhs => rw [← MvPolynomial.eval₂_eta a, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun μ hμ ↦ congrArg (MvPolynomial.C (a.coeff μ) * ·) ?_
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  by_cases hμs : μ s = 0
  · simp [hμs]
  · have hs_ne : s.val.1 ≠ 0 := by
      intro hs0
      have hle := MvPolynomial.le_degreeOf_of_mem_support s hμ
      rw [hdeg_zero s hs0] at hle
      exact hμs (Nat.eq_zero_of_le_zero hle)
    simp [hs_ne]

/-- Over any commutative integral domain `R` and any dimension `n ≥ 1`, the shifted generic
determinant polynomial `Matrix.detPoly R n - 1` is irreducible in
`MvPolynomial (Fin n × Fin n) R`. -/
theorem irreducible_detPoly_sub_one {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (Matrix.detPoly R n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let c : MvPolynomial (NonOriginEntry m) R := cofactorMinorPoly R m Fin.succ
  let rowZeroVar (j : Fin m) : NonOriginEntry m :=
    ⟨(0, j.succ), fun h ↦ Fin.succ_ne_zero j (Prod.ext_iff.mp h).2⟩
  let d : MvPolynomial (NonOriginEntry m) R :=
    ∑ j : Fin m, (-1 : MvPolynomial (NonOriginEntry m) R) ^ (j.succ : ℕ) *
      MvPolynomial.X (rowZeroVar j) * cofactorMinorPoly R m j.succ.succAbove
  let P : Polynomial (MvPolynomial (NonOriginEntry m) R) :=
    Polynomial.C c * Polynomial.X + Polynomial.C (d - 1)
  have hmap : detOriginEquiv R m (Matrix.detPoly R (m + 1) - 1) = P := by
    rw [Matrix.detPoly_def, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Matrix.of_apply,
      map_sub, map_add, map_sum, map_mul, map_pow, map_neg, map_one,
      detOriginEquiv_X_zero, detOriginEquiv_submatrix_succ]
    have hsum : (∑ x : Fin m, (-1 : Polynomial (MvPolynomial (NonOriginEntry m) R)) ^ (x.succ : ℕ) *
        detOriginEquiv R m (MvPolynomial.X (0, x.succ)) *
        Polynomial.C (cofactorMinorPoly R m x.succ.succAbove)) = Polynomial.C d := by
      dsimp only [d]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [detOriginEquiv_X_of_ne R m (p := (0, j.succ))
        (fun h ↦ Fin.succ_ne_zero j (Prod.ext_iff.mp h).2)]
      simp [rowZeroVar]
    rw [hsum, mul_comm Polynomial.X (Polynomial.C c)]
    simp [P, sub_eq_add_neg, add_assoc]
  refine (MulEquiv.irreducible_iff (detOriginEquiv R m)).mp ?_
  rw [hmap]
  have hc_ne : c ≠ 0 := cofactorMinorPoly_succ_ne_zero R m
  have hcoeff0 : P.coeff 0 = d - 1 := by simp [P]
  have hcoeff1 : P.coeff 1 = c := by
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]
  have hdeg : P.degree = 1 := by
    refine le_antisymm ?_ (Polynomial.le_degree_of_ne_zero (hcoeff1 ▸ hc_ne))
    refine (Polynomial.degree_add_le _ _).trans (max_le (Polynomial.degree_C_mul_X_le c) ?_)
    exact Polynomial.degree_C_le.trans (by decide)
  refine Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff hdeg ?_
  rw [hcoeff0, hcoeff1]
  intro a ha_d ha_c
  let ψ : MvPolynomial (NonOriginEntry m) R →+* MvPolynomial (NonOriginEntry m) R :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun s : NonOriginEntry m ↦ if s.val.1 = 0 then 0 else MvPolynomial.X s)
  have hψ_a : ψ a = a := evalRowZeroZero_eq_self_of_dvd_cofactorMinorPoly ha_c
  have hψ_d : ψ d = 0 := by
    simp only [d, map_sum, map_mul, map_pow, map_neg, map_one]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hX : ψ (MvPolynomial.X (rowZeroVar j)) = 0 := by
      simp [ψ, rowZeroVar]
    rw [hX, mul_zero, zero_mul]
  obtain ⟨q, hq⟩ := ha_d
  have hunit_eq : a * (-ψ q) = 1 := by
    have h1 : ψ (d - 1) = a * ψ q := by
      rw [hq, map_mul, hψ_a]
    rw [map_sub, hψ_d, zero_sub, map_one] at h1
    rw [mul_neg, ← h1, neg_neg]
  exact IsUnit.of_mul_eq_one (-ψ q) hunit_eq

/-- Over any unique factorization domain `R` and any dimension `n ≥ 1`, the shifted generic
determinant polynomial `Matrix.detPoly R n - 1` is prime in `MvPolynomial (Fin n × Fin n) R`. -/
theorem prime_detPoly_sub_one {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {n : ℕ} (hn : 1 ≤ n) :
    Prime (Matrix.detPoly R n - 1) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_detPoly_sub_one hn)

/-- At `n = 0`, `Matrix.detPoly R 0 - 1 = 0`, showing that the hypothesis `1 ≤ n` in
`Matrix.irreducible_detPoly_sub_one` cannot be dropped. -/
theorem not_irreducible_detPoly_zero_sub_one (R : Type*) [CommRing R] :
    ¬ Irreducible (Matrix.detPoly R 0 - 1) := by
  have hzero : Matrix.detPoly R 0 - 1 = 0 := by
    simp [Matrix.detPoly_def]
  rw [hzero]
  exact not_irreducible_zero

end Matrix

/-! ### 2. Zariski closedness and irreducibility of the special linear locus -/

namespace AlgebraicGeometry

/-- The special linear locus `{M : Fin n × Fin n → K | det M = 1}` in affine matrix space
`Fin n × Fin n → K`. -/
def specialLinearSet (K : Type*) [CommRing K] (n : ℕ) : Set (Fin n × Fin n → K) :=
  {M | (Matrix.of fun i j ↦ M (i, j)).det = 1}

/-- Definitional expansion of `AlgebraicGeometry.specialLinearSet`. -/
theorem specialLinearSet_def (K : Type*) [CommRing K] (n : ℕ) :
    specialLinearSet K n = {M | (Matrix.of fun i j ↦ M (i, j)).det = 1} := by
  rfl

/-- A matrix entry map belongs to `AlgebraicGeometry.specialLinearSet K n` if and only if the
corresponding `n × n` matrix has determinant `1`. -/
@[simp, grind =]
theorem mem_specialLinearSet_iff {K : Type*} [CommRing K] {n : ℕ} {M : Fin n × Fin n → K} :
    M ∈ specialLinearSet K n ↔ (Matrix.of fun i j ↦ M (i, j)).det = 1 := by
  rfl

/-- Over a field `K`, `AlgebraicGeometry.specialLinearSet K n` is the affine zero locus of the
principal ideal generated by `Matrix.detPoly K n - 1`. -/
theorem specialLinearSet_eq_zeroLocus (K : Type*) [Field K] (n : ℕ) :
    specialLinearSet K n =
      MvPolynomial.zeroLocus K (Ideal.span {Matrix.detPoly K n - 1}) := by
  ext M
  rw [mem_specialLinearSet_iff, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, map_sub, map_one, sub_eq_zero]
  have heval : MvPolynomial.aeval M (Matrix.detPoly K n) =
      (Matrix.of fun i j ↦ M (i, j)).det :=
    Matrix.eval_detPoly (Matrix.of fun i j ↦ M (i, j))
  rw [heval]

/-- For every field `K` and dimension `n`, `AlgebraicGeometry.specialLinearSet K n` is closed in
the classical affine Zariski topology on `Fin n × Fin n → K`. -/
theorem isClosed_affineZariski_specialLinearSet (K : Type*) [Field K] (n : ℕ) :
    @IsClosed (Fin n × Fin n → K) (affineZariskiTopology K (Fin n × Fin n))
      (specialLinearSet K n) := by
  rw [specialLinearSet_eq_zeroLocus]
  exact isClosed_affineZariski_zeroLocus _

/-- Over an algebraically closed field `K` and `n ≥ 1`, `AlgebraicGeometry.specialLinearSet K n`
is Zariski irreducible in `Fin n × Fin n → K`. -/
theorem isIrreducible_affineZariski_specialLinearSet (K : Type*) [Field K] [IsAlgClosed K]
    {n : ℕ} (hn : 1 ≤ n) :
    @IsIrreducible (Fin n × Fin n → K) (affineZariskiTopology K (Fin n × Fin n))
      (specialLinearSet K n) := by
  rw [specialLinearSet_eq_zeroLocus]
  have hprime : Prime (Matrix.detPoly K n - 1) := Matrix.prime_detPoly_sub_one hn
  have hP : (Ideal.span {Matrix.detPoly K n - 1}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  exact isIrreducible_affineZariski_of_zeroLocus_isPrime hP
    (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _)

/-! ### 3. Transvection-Cartan parameterization and Krull dimension -/

section KrullDimension

open scoped Matrix

private abbrev NonOriginMatIdx (n : ℕ) [NeZero n] : Type :=
  {p : Fin n × Fin n // p ≠ (0, 0)}

private def slFactor (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (s : NonOriginMatIdx n) (t : R) : Matrix (Fin n) (Fin n) R :=
  if s.val.1 ≠ s.val.2 then
    Matrix.transvection s.val.1 s.val.2 t
  else
    Matrix.transvection s.val.1 0 (-1) * Matrix.transvection 0 s.val.1 t *
      Matrix.transvection s.val.1 0 1

private def slTangent (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (s : NonOriginMatIdx n) : Matrix (Fin n) (Fin n) R :=
  if s.val.1 ≠ s.val.2 then
    Matrix.single s.val.1 s.val.2 1
  else
    Matrix.single 0 0 1 + Matrix.single 0 s.val.1 1 -
      Matrix.single s.val.1 0 1 - Matrix.single s.val.1 s.val.1 1

private lemma slTangent_of_ne {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {s : NonOriginMatIdx n} (hs : s.val.1 ≠ s.val.2) :
    slTangent R n s = Matrix.single s.val.1 s.val.2 1 := by
  rw [slTangent, ite_eq_left_iff.mpr (fun hc ↦ absurd hs hc)]

private lemma slTangent_of_eq {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {s : NonOriginMatIdx n} (hs : s.val.1 = s.val.2) :
    slTangent R n s = Matrix.single 0 0 1 + Matrix.single 0 s.val.1 1 -
      Matrix.single s.val.1 0 1 - Matrix.single s.val.1 s.val.1 1 := by
  rw [slTangent, ite_eq_right_iff.mpr (fun hc ↦ absurd hs hc)]

private lemma det_slFactor (R : Type*) [CommRing R] (n : ℕ) [NeZero n]
    (s : NonOriginMatIdx n) (t : R) :
    (slFactor R n s t).det = 1 := by
  unfold slFactor
  split_ifs with hij
  · exact Matrix.det_transvection_of_ne s.val.1 s.val.2 hij t
  · push Not at hij
    have hk : s.val.1 ≠ 0 := by
      intro h0
      exact s.property (Prod.ext h0 (hij.symm.trans h0))
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transvection_of_ne s.val.1 0 hk (-1),
      Matrix.det_transvection_of_ne 0 s.val.1 hk.symm t,
      Matrix.det_transvection_of_ne s.val.1 0 hk 1, mul_one, mul_one]

private lemma mapMatrix_slFactor {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (n : ℕ) [NeZero n] (s : NonOriginMatIdx n) (t : R) :
    f.mapMatrix (slFactor R n s t) = slFactor R' n s (f t) := by
  have htr : ∀ (i j : Fin n) (c : R),
      f.mapMatrix (Matrix.transvection i j c) = Matrix.transvection i j (f c) := by
    intro i j c
    ext a b
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, apply_ite f]
  unfold slFactor
  split_ifs with hij
  · exact htr _ _ _
  · simp [map_mul, htr]

private lemma slFactor_eq_one_add_smul {R : Type*} [CommRing R] (n : ℕ) [NeZero n]
    (s : NonOriginMatIdx n) (t : R) :
    slFactor R n s t = 1 + t • slTangent R n s := by
  unfold slFactor slTangent
  split_ifs with hij
  · ext a b
    simp [Matrix.transvection, Matrix.single_apply]
  · push Not at hij
    have hk : s.val.1 ≠ 0 := by
      intro h0
      exact s.property (Prod.ext h0 (hij.symm.trans h0))
    let k : Fin n := s.val.1
    let z : Fin n := 0
    change Matrix.transvection k z (-1) * Matrix.transvection z k t * Matrix.transvection k z 1 =
      1 + t • (Matrix.single z z 1 + Matrix.single z k 1 -
        Matrix.single k z 1 - Matrix.single k k 1)
    simp only [Matrix.transvection]
    have hzk : z ≠ k := hk.symm
    have hE_kk0 : Matrix.single k z (1 : R) * Matrix.single k z (1 : R) = 0 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj
        simp [hzk]
      · simp [hkj]
    have hE_neg : Matrix.single k z (-1 : R) = -Matrix.single k z (1 : R) := by
      ext a b
      by_cases h : k = a ∧ z = b <;> simp [h]
    have hE_0k_k0 : Matrix.single z k t * Matrix.single k z (1 : R) =
        Matrix.single z z t := by
      simp
    have hE_k0_0k : Matrix.single k z (1 : R) * Matrix.single z k t =
        Matrix.single k k t := by
      simp
    have hE_k0_00 : Matrix.single k z (1 : R) * Matrix.single z z t =
        Matrix.single k z t := by
      simp
    rw [hE_neg]
    calc
      (1 + -Matrix.single k z (1 : R)) * (1 + Matrix.single z k t) *
          (1 + Matrix.single k z (1 : R))
        = (1 + -Matrix.single k z (1 : R)) *
            (1 + Matrix.single k z (1 : R) + Matrix.single z k t +
              Matrix.single z k t * Matrix.single k z (1 : R)) := by
          noncomm_ring
      _ = (1 + -Matrix.single k z (1 : R)) *
            (1 + Matrix.single k z (1 : R) + Matrix.single z k t +
              Matrix.single z z t) := by
          rw [hE_0k_k0]
      _ = 1 - Matrix.single k z (1 : R) * Matrix.single k z (1 : R) +
            Matrix.single z k t + Matrix.single z z t -
            Matrix.single k z (1 : R) * Matrix.single z k t -
            Matrix.single k z (1 : R) * Matrix.single z z t := by
          noncomm_ring
      _ = 1 + t • (Matrix.single z z (1 : R) + Matrix.single z k (1 : R) -
            Matrix.single k z (1 : R) - Matrix.single k k (1 : R)) := by
          rw [hE_kk0, hE_k0_0k, hE_k0_00]
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
            Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
          split_ifs <;> ring

private lemma slTangent_trivSqZeroExt {K : Type*} [CommRing K] {n : ℕ} [NeZero n]
    (s : NonOriginMatIdx n) :
    slTangent (TrivSqZeroExt K K) n s = (slTangent K n s).map TrivSqZeroExt.inl := by
  unfold slTangent
  split_ifs <;>
    ext a b <;>
      simp [Matrix.single_apply, apply_ite TrivSqZeroExt.fst, apply_ite TrivSqZeroExt.snd]

private lemma list_prod_one_add_inr {K : Type*} [CommRing K] {n : ℕ}
    (L : List (Matrix (Fin n) (Fin n) K)) :
    (L.map fun A ↦ (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
        A.map TrivSqZeroExt.inr).prod =
      1 + L.sum.map TrivSqZeroExt.inr := by
  induction L with
  | nil =>
    ext i j <;> simp [Matrix.one_apply]
  | cons A tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    have hmul : A.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) *
        tl.sum.map TrivSqZeroExt.inr = 0 := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ TrivSqZeroExt.inr_mul_inr K (A i k) (tl.sum k j)
    have hadd : (A + tl.sum).map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K) =
        A.map TrivSqZeroExt.inr + tl.sum.map TrivSqZeroExt.inr := by
      ext i j <;> simp
    rw [hadd]
    calc
      (1 + A.map (TrivSqZeroExt.inr : K → TrivSqZeroExt K K)) *
          (1 + tl.sum.map TrivSqZeroExt.inr)
        = 1 + (A.map TrivSqZeroExt.inr + tl.sum.map TrivSqZeroExt.inr) +
            A.map TrivSqZeroExt.inr * tl.sum.map TrivSqZeroExt.inr := by
          noncomm_ring
      _ = 1 + (A.map TrivSqZeroExt.inr + tl.sum.map TrivSqZeroExt.inr) := by
          rw [hmul, add_zero]

private lemma sum_slTangent_eq_zero_imp {K : Type*} [CommRing K] {n : ℕ} [NeZero n]
    {w : NonOriginMatIdx n → K}
    (hsum : ∀ s : NonOriginMatIdx n,
      (∑ t : NonOriginMatIdx n, w t • slTangent K n t) s.val.1 s.val.2 = 0) :
    w = 0 := by
  have hdiag : ∀ t : NonOriginMatIdx n, t.val.1 = t.val.2 → w t = 0 := by
    intro t ht
    have hk : t.val.1 ≠ 0 := by
      intro h0
      exact t.property (Prod.ext h0 (ht.symm.trans h0))
    have hzk : (0 : Fin n) ≠ t.val.1 := hk.symm
    have hval := hsum t
    rw [← ht] at hval
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hval
    have hterm : ∀ u : NonOriginMatIdx n,
        w u * slTangent K n u t.val.1 t.val.1 = if u = t then -w t else 0 := by
      intro u
      by_cases hut : u = t
      · subst hut
        simp only [↓reduceIte]
        rw [slTangent_of_eq ht]
        simp [hzk]
      · simp only [hut, ↓reduceIte]
        by_cases hu : u.val.1 = u.val.2
        · rw [slTangent_of_eq hu]
          have huk : u.val.1 ≠ t.val.1 := by
            intro heq
            exact hut (Subtype.ext (Prod.ext heq (hu.symm.trans (heq.trans ht))))
          simp [hzk, huk]
        · rw [slTangent_of_ne hu]
          have hne_diag : ¬(u.val.1 = t.val.1 ∧ u.val.2 = t.val.1) := by
            rintro ⟨h1, h2⟩
            exact hu (h1.trans h2.symm)
          simp [hne_diag]
    simp_rw [hterm] at hval
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hval
    exact hval
  ext s
  by_cases hs : s.val.1 = s.val.2
  · exact hdiag s hs
  · have hval := hsum s
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hval
    have hterm : ∀ u : NonOriginMatIdx n,
        w u * slTangent K n u s.val.1 s.val.2 = if u = s then w s else 0 := by
      intro u
      by_cases hu : u.val.1 = u.val.2
      · have hwu : w u = 0 := hdiag u hu
        have hus : u ≠ s := fun heq ↦ hs (heq ▸ hu)
        simp [hwu, hus]
      · rw [slTangent_of_ne hu]
        by_cases hus : u = s
        · subst hus
          simp
        · have hpair : ¬(u.val.1 = s.val.1 ∧ u.val.2 = s.val.2) := by
            rintro ⟨h1, h2⟩
            exact hus (Subtype.ext (Prod.ext h1 h2))
          simp [hus, hpair]
    simp_rw [hterm] at hval
    simpa using hval

private noncomputable def slParamMatrix (K : Type*) [CommRing K] (n : ℕ) [NeZero n]
    {d : ℕ} (enumS : Fin d ≃ NonOriginMatIdx n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (NonOriginMatIdx n) K) :=
  ((List.finRange d).map fun l ↦
    slFactor (MvPolynomial (NonOriginMatIdx n) K) n (enumS l) (MvPolynomial.X (enumS l))).prod

private lemma det_slParamMatrix (K : Type*) [CommRing K] (n : ℕ) [NeZero n]
    {d : ℕ} (enumS : Fin d ≃ NonOriginMatIdx n) :
    (slParamMatrix K n enumS).det = 1 := by
  change Matrix.detMonoidHom (slParamMatrix K n enumS) = 1
  rw [slParamMatrix, map_list_prod, List.map_map]
  refine List.prod_eq_one fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨l, _, rfl⟩
  exact det_slFactor _ n _ _

private lemma det_submatrix_jacobiMatrixAt_slParam_ne_zero (K : Type*) [Field K] (n : ℕ)
    [NeZero n] {d : ℕ} (enumS : Fin d ≃ NonOriginMatIdx n) :
    let P : (Fin n × Fin n) → MvPolynomial (NonOriginMatIdx n) K :=
      fun p ↦ slParamMatrix K n enumS p.1 p.2
    let rIdx : Fin d ↪ Fin n × Fin n := enumS.toEmbedding.trans (Function.Embedding.subtype _)
    let cIdx : Fin d ↪ NonOriginMatIdx n := enumS.toEmbedding
    ((TauCeti.jacobiMatrixAt P (0 : NonOriginMatIdx n → K)).submatrix rIdx cIdx).det ≠ 0 := by
  intro P rIdx cIdx hdet0
  -- Step 1: Extract a nonzero kernel vector `w` of the `S × S` Jacobian minor.
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let w : NonOriginMatIdx n → K := fun s ↦ u (enumS.symm s)
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hu_ne
    ext l
    simpa [w] using congrFun hw0 (enumS l)
  -- Step 2: Translate `(submatrix.mulVec u) = 0` to `(jacobiMatrixAt P 0 *ᵥ w) s.1 = 0`.
  have hJw : ∀ s : NonOriginMatIdx n, (TauCeti.jacobiMatrixAt P (0 : NonOriginMatIdx n → K) *ᵥ w)
      s.val = 0 := by
    intro s
    have hrow := congrFun hu_mul (enumS.symm s)
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at hrow
    have hsum_eq : (∑ l : Fin d,
        TauCeti.jacobiMatrixAt P (0 : NonOriginMatIdx n → K) (rIdx (enumS.symm s)) (cIdx l) *
          u l) =
        ∑ t : NonOriginMatIdx n,
          TauCeti.jacobiMatrixAt P (0 : NonOriginMatIdx n → K) s.val t * w t := by
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans
        (Equiv.sum_comp enumS fun t ↦
          TauCeti.jacobiMatrixAt P (0 : NonOriginMatIdx n → K) s.val t * w t)
      have hr : rIdx (enumS.symm s) = s.val :=
        congrArg Subtype.val (enumS.apply_symm_apply s)
      have hc : cIdx l = enumS l := rfl
      have hw_l : u l = w (enumS l) := by simp [w]
      rw [hr, hc, hw_l]
    rw [hsum_eq] at hrow
    exact hrow
  -- Step 3: Evaluate at `0 + ε w` in `TrivSqZeroExt K K` to compute the directional derivative.
  have hsum_tangent : ∀ s : NonOriginMatIdx n,
      (∑ t : NonOriginMatIdx n, w t • slTangent K n t) s.val.1 s.val.2 = 0 := by
    intro s
    have h1 := hJw s
    rw [TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval] at h1
    let φ : MvPolynomial (NonOriginMatIdx n) K →+* TrivSqZeroExt K K :=
      (MvPolynomial.aeval fun t : NonOriginMatIdx n ↦
        TrivSqZeroExt.inl ((0 : NonOriginMatIdx n → K) t) + TrivSqZeroExt.inr (w t)).toRingHom
    change (φ (slParamMatrix K n enumS s.val.1 s.val.2)).snd = 0 at h1
    let L : List (Matrix (Fin n) (Fin n) K) :=
      (List.finRange d).map fun l ↦ w (enumS l) • slTangent K n (enumS l)
    have hφ_M : φ.mapMatrix (slParamMatrix K n enumS) = 1 + L.sum.map TrivSqZeroExt.inr := by
      have hmap_prod : φ.mapMatrix (slParamMatrix K n enumS) =
          (L.map fun A ↦
            (1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) +
              A.map TrivSqZeroExt.inr).prod := by
        dsimp only [slParamMatrix, L]
        rw [map_list_prod, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun l _ ↦ ?_
        simp only [Function.comp_apply]
        change φ.mapMatrix (slFactor (MvPolynomial (NonOriginMatIdx n) K) n (enumS l)
            (MvPolynomial.X (enumS l))) = _
        rw [mapMatrix_slFactor, slFactor_eq_one_add_smul, slTangent_trivSqZeroExt]
        have hφX : φ (MvPolynomial.X (enumS l)) = TrivSqZeroExt.inr (w (enumS l)) := by
          simp [φ]
        rw [hφX]
        ext a b <;> simp [Matrix.smul_apply, smul_eq_mul]
      rw [hmap_prod, list_prod_one_add_inr]
    have hentry : φ (slParamMatrix K n enumS s.val.1 s.val.2) =
        (φ.mapMatrix (slParamMatrix K n enumS)) s.val.1 s.val.2 := rfl
    rw [hentry, hφ_M] at h1
    have hsnd1 : ((1 : Matrix (Fin n) (Fin n) (TrivSqZeroExt K K)) s.val.1 s.val.2).snd = 0 := by
      by_cases hdiag : s.val.1 = s.val.2 <;> simp [Matrix.one_apply, hdiag]
    simp only [Matrix.add_apply, TrivSqZeroExt.snd_add, hsnd1, zero_add, Matrix.map_apply,
      TrivSqZeroExt.snd_inr] at h1
    have hlist_sum : L.sum = ∑ t : NonOriginMatIdx n, w t • slTangent K n t := by
      dsimp only [L]
      rw [← Fin.sum_univ_def]
      exact Equiv.sum_comp enumS (fun t ↦ w t • slTangent K n t)
    rwa [hlist_sum] at h1
  exact hw_ne (sum_slTangent_eq_zero_imp hsum_tangent)

/-- Over any infinite field `K` and `n ≥ 1`, the subspace Zariski topological Krull dimension of
`AlgebraicGeometry.specialLinearSet K n` is at least `n ^ 2 - 1`. -/
theorem le_topologicalKrullDim_specialLinearSet (K : Type*) [Field K] [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) :
    ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) ≤
      @topologicalKrullDim {M // M ∈ specialLinearSet K n}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n × Fin n))) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let S := NonOriginMatIdx n
  let d := Fintype.card S
  have hd : d = n ^ 2 - 1 := by
    change Fintype.card {p : Fin n × Fin n // p ≠ (0, 0)} = n ^ 2 - 1
    rw [Fintype.card_subtype_compl]
    have hcard_eq : Fintype.card {p : Fin n × Fin n // p = (0, 0)} = 1 :=
      Fintype.card_unique
    have hcard_prod : Fintype.card (Fin n × Fin n) = n ^ 2 := by
      simp [sq]
    rw [hcard_eq, hcard_prod]
  let enumS : Fin d ≃ S := (Fintype.equivFin S).symm
  let P : (Fin n × Fin n) → MvPolynomial S K := fun p ↦ slParamMatrix K n enumS p.1 p.2
  have himg : (fun (x : S → K) (p : Fin n × Fin n) ↦ MvPolynomial.aeval x (P p)) '' Set.univ ⊆
      specialLinearSet K n := by
    rintro _ ⟨x, -, rfl⟩
    rw [mem_specialLinearSet_iff]
    change ((MvPolynomial.aeval x).toRingHom.mapMatrix (slParamMatrix K n enumS)).det = 1
    rw [← RingHom.map_det, det_slParamMatrix, map_one]
  let rIdx : Fin d ↪ Fin n × Fin n := enumS.toEmbedding.trans (Function.Embedding.subtype _)
  let cIdx : Fin d ↪ S := enumS.toEmbedding
  have hdet_jac : ((TauCeti.jacobiMatrixAt P (0 : S → K)).submatrix rIdx cIdx).det ≠ 0 :=
    det_submatrix_jacobiMatrixAt_slParam_ne_zero K n enumS
  rw [← hd]
  refine (le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero P
    (@isOpen_univ _ (affineZariskiTopology K S)) (Set.mem_univ (0 : S → K)) rIdx cIdx
    hdet_jac).trans ?_
  let _ : TopologicalSpace (Fin n × Fin n → K) := affineZariskiTopology K (Fin n × Fin n)
  exact topologicalKrullDim_subspace_mono himg

/-- Over any infinite field `K` and `n ≥ 1`, the subspace Zariski topological Krull dimension of
`AlgebraicGeometry.specialLinearSet K n` is at most `n ^ 2 - 1`. -/
theorem topologicalKrullDim_specialLinearSet_le (K : Type*) [Field K] [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) :
    @topologicalKrullDim {M // M ∈ specialLinearSet K n}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n × Fin n))) ≤
      ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n × Fin n → K) := affineZariskiTopology K (Fin n × Fin n)
  let _ : T1Space (Fin n × Fin n → K) := t1Space_affineZariski (K := K) (σ := Fin n × Fin n)
  let Z := specialLinearSet K n
  have hZ_closed : IsClosed Z := isClosed_affineZariski_specialLinearSet K n
  have h0_notMem : (0 : Fin n × Fin n → K) ∉ Z := by
    rw [mem_specialLinearSet_iff]
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hzero_mat : (Matrix.of fun i j : Fin n ↦ (0 : Fin n × Fin n → K) (i, j)) = 0 := by
      ext i j; rfl
    rw [hzero_mat, Matrix.det_zero]
    exact zero_ne_one
  have huniv_irr : IsIrreducible (Set.univ : Set (Fin n × Fin n → K)) := by
    simpa using isIrreducible_affineZariski_submodule (⊤ : Submodule K (Fin n × Fin n → K))
  have hX_dim : topologicalKrullDim (Fin n × Fin n → K) = ((n ^ 2 : ℕ) : WithBot ℕ∞) := by
    rw [topologicalKrullDim_affineZariski_eq]
    simp [sq]
  let idMat : Fin n × Fin n → K := fun p ↦ (1 : Matrix (Fin n) (Fin n) K) p.1 p.2
  have hid_mem : idMat ∈ Z := by
    rw [mem_specialLinearSet_iff]
    have hmat : (Matrix.of fun i j ↦ idMat (i, j)) = 1 := by ext i j; rfl
    rw [hmat, Matrix.det_one]
  let ptIC : IrreducibleCloseds {M // M ∈ Z} :=
    ⟨{⟨idMat, hid_mem⟩}, isIrreducible_singleton, isClosed_singleton⟩
  have : Nonempty (IrreducibleCloseds {M // M ∈ Z}) := ⟨ptIC⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_length]
  change (↑(⨆ s : LTSeries (IrreducibleCloseds {M // M ∈ Z}),
    (s.length : ℕ∞)) : WithBot ℕ∞) ≤ ↑((n ^ 2 - 1 : ℕ) : ℕ∞)
  rw [WithBot.coe_le_coe]
  refine iSup_le fun s ↦ ?_
  let liftIC : IrreducibleCloseds {M // M ∈ Z} → IrreducibleCloseds (Fin n × Fin n → K) :=
    TopologicalSpace.IrreducibleCloseds.map Subtype.val continuous_subtypeVal
  have hlift_strict : StrictMono liftIC :=
    TopologicalSpace.IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
  let topIC : IrreducibleCloseds (Fin n × Fin n → K) :=
    ⟨Set.univ, huniv_irr, isClosed_univ⟩
  let sLift : LTSeries (IrreducibleCloseds (Fin n × Fin n → K)) :=
    ⟨s.length, fun i ↦ liftIC (s i), fun i ↦ hlift_strict (s.step i)⟩
  have hlast_sub : (sLift.last : Set (Fin n × Fin n → K)) ⊆ Z := by
    change closure (Subtype.val '' (s (Fin.last s.length) : Set {M // M ∈ Z})) ⊆ Z
    refine closure_minimal ?_ hZ_closed
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  have hlast_lt : sLift.last < topIC := by
    refine lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ h0_notMem (hlast_sub ?_)
    have hcoe : (sLift.last : Set (Fin n × Fin n → K)) = Set.univ := congrArg SetLike.coe heq
    rw [hcoe]
    exact Set.mem_univ _
  let sExt : LTSeries (IrreducibleCloseds (Fin n × Fin n → K)) :=
    sLift.append (RelSeries.singleton _ topIC) hlast_lt
  have hlen : ((sExt.length : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (Fin n × Fin n → K) :=
    Order.LTSeries.length_le_krullDim sExt
  have hsExt_len : sExt.length = s.length + 1 := rfl
  rw [hsExt_len, hX_dim] at hlen
  have hlen_nat : s.length + 1 ≤ n ^ 2 := by
    exact_mod_cast hlen
  have hle_sub : s.length ≤ n ^ 2 - 1 := by omega
  exact_mod_cast hle_sub

/-- Over any infinite field `K` and `n ≥ 1`, the subspace Zariski topological Krull dimension of
`AlgebraicGeometry.specialLinearSet K n` is `n ^ 2 - 1`. -/
theorem topologicalKrullDim_specialLinearSet (K : Type*) [Field K] [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) :
    @topologicalKrullDim {M // M ∈ specialLinearSet K n}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K (Fin n × Fin n))) =
      ((n ^ 2 - 1 : ℕ) : WithBot ℕ∞) :=
  le_antisymm (topologicalKrullDim_specialLinearSet_le K hn)
    (le_topologicalKrullDim_specialLinearSet K hn)

end KrullDimension

/-! ### 4. Non-vacuity and boundary witnesses -/

section Witnesses

/-- The identity matrix belongs to `AlgebraicGeometry.specialLinearSet K n` for every commutative
ring `K` and every `n : ℕ`. -/
theorem mem_specialLinearSet_one (K : Type*) [CommRing K] (n : ℕ) :
    (fun p : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) p.1 p.2) ∈
      specialLinearSet K n := by
  rw [mem_specialLinearSet_iff]
  have hmat : (Matrix.of fun i j : Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) i j) = 1 := by
    ext i j; rfl
  rw [hmat, Matrix.det_one]

/-- Over any nontrivial commutative ring `K` and `n ≥ 1`, the zero matrix does not belong to
`AlgebraicGeometry.specialLinearSet K n`. -/
theorem not_mem_specialLinearSet_zero_of_one_le (K : Type*) [CommRing K] [Nontrivial K]
    {n : ℕ} (hn : 1 ≤ n) :
    (0 : Fin n × Fin n → K) ∉ specialLinearSet K n := by
  rw [mem_specialLinearSet_iff]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmat : (Matrix.of fun i j : Fin n ↦ (0 : Fin n × Fin n → K) (i, j)) = 0 := by
    ext i j; rfl
  rw [hmat, Matrix.det_zero]
  exact zero_ne_one

/-- At `n = 0`, the empty matrix has determinant `1`, so `specialLinearSet K 0 = Set.univ`. -/
theorem specialLinearSet_zero_eq_univ (K : Type*) [CommRing K] :
    specialLinearSet K 0 = Set.univ := by
  ext M
  simp [mem_specialLinearSet_iff]

/-- Over any field `K`, `specialLinearSet K 0 = Set.univ` is a singleton and hence Zariski
irreducible even without algebraic closure. -/
theorem isIrreducible_affineZariski_specialLinearSet_zero (K : Type*) [Field K] :
    @IsIrreducible (Fin 0 × Fin 0 → K) (affineZariskiTopology K (Fin 0 × Fin 0))
      (specialLinearSet K 0) := by
  let _ : TopologicalSpace (Fin 0 × Fin 0 → K) := affineZariskiTopology K (Fin 0 × Fin 0)
  have hsing : specialLinearSet K 0 = {(0 : Fin 0 × Fin 0 → K)} := by
    ext M
    simp [specialLinearSet_zero_eq_univ, Subsingleton.elim M 0]
  rw [hsing]
  exact isIrreducible_singleton

/-- At `n = 1`, `specialLinearSet K 1` consists solely of the constant function `1`. -/
theorem specialLinearSet_one_eq_singleton (K : Type*) [CommRing K] :
    specialLinearSet K 1 = {(1 : Fin 1 × Fin 1 → K)} := by
  ext M
  rw [mem_specialLinearSet_iff, Set.mem_singleton_iff]
  simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.of_apply]
  constructor
  · intro h
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j
    exact h
  · intro h
    simpa using congrFun h (0, 0)

end Witnesses

end AlgebraicGeometry
