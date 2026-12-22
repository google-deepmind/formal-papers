/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.NumberTheory.NumberField.Index.Basic

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Index Forms, Fundamental Forms, and Hensel's Discriminant–Index Identity

Let $O$ be a commutative ring equipped with a finite-rank $\mathbb{Z}$-basis
$b = (b_0, \ldots, b_{n-1})$. For any coordinate vector $x \in \mathbb{Z}^n$ defining
$\alpha = \sum_{i} x_i b_i \in O$, the **index form** evaluates the basis-change determinant
$$
I_b(x) = \det_b(1, \alpha, \alpha^2, \ldots, \alpha^{n-1}) \in \mathbb{Z}.
$$
This module develops the general algebraic theory of index forms over arbitrary finite-rank
integral algebras and specializes it to rings of integers $\mathcal{O}_K$ of number fields $K$:

1. **Hensel's discriminant–index identity**: for any full-rank $\mathbb{Z}$-linearly independent
   family $\alpha : \iota \to \mathcal{O}_K$, the rational discriminant equals the squared lattice
   index times the field discriminant, and for any complex embedding bijection
   $e : \iota \simeq (K \to+* \mathbb{C})$ the discriminant equals the squared embedding-matrix
   determinant.
2. **General index form on a rank-$n$ integral algebra basis**: `powerTuple`, `indexForm`,
   translation invariance when $b_0 = 1$, negation and scaling laws of degree $n(n-1)/2$, and the
   exact discriminant factorization
   $\mathrm{disc}_{\mathbb{Z}}(1, \alpha, \ldots, \alpha^{n-1}) = I_b(x)^2 \mathrm{disc}(b)$.
3. **Multivariate polynomial index form, Fundamentalform, and Fundamentaldiskriminante**:
   recursive coordinate polynomials `powCoord`, the homogeneous multivariate index form
   `indexFormPoly` of degree $n(n-1)/2$, independence of the $0$-th coordinate when $b_0 = 1$, and
   Hensel's polynomial identity
   $D_{K/\mathbb{Q}}(L(\mathbf{X})) = I_\omega(\mathbf{X})^2 D_K$ in
   $\mathbb{C}[X_0, \ldots, X_{n-1}]$.
4. **Bridge to `IntegralPrimitiveElement.index` and cubic specialization**: the identity
   $|I_\omega(\omega.\mathrm{repr}\;\theta)| = [\mathcal{O}_K : \mathbb{Z}[\theta]]$, the
   explicit binary cubic formula for $n = 3$ with $\omega_0 = 1$, and concrete nontrivial
   witnesses on $\mathbb{Z}[i]$.

## Main declarations

- `PaperLib.NumberField.discr_eq_det_embeddingsMatrix_sq`: embedding-matrix determinant formula for
  the rational discriminant of a family in a number field $K$.
- `PaperLib.NumberField.discr_eq_cardQuot_sq_mul_discr_of_linearIndependent`: Hensel's
  discriminant–index identity for any full-rank $\mathbb{Z}$-linearly independent tuple in
  $\mathcal{O}_K$.
- `PaperLib.NumberField.powerTuple`, `PaperLib.NumberField.powerTuple_apply`: the $n$-tuple of
  powers $(1, x, \ldots, x^{n-1})$.
- `PaperLib.NumberField.indexForm`, `PaperLib.NumberField.indexForm_def`,
  `PaperLib.NumberField.indexForm_eq_det_toMatrix`,
  `PaperLib.NumberField.indexForm_add_intCast`, `PaperLib.NumberField.indexForm_smul`,
  `PaperLib.NumberField.indexForm_neg`, `PaperLib.NumberField.natAbs_indexForm_neg`,
  `PaperLib.NumberField.discr_powerTuple_eq_indexForm_sq_mul_discr`: the index form of a rank-$n$
  $\mathbb{Z}$-basis and its algebraic identities.
- `PaperLib.NumberField.powCoord`, `PaperLib.NumberField.indexFormPoly`,
  `PaperLib.NumberField.eval_indexFormPoly`, `PaperLib.NumberField.isHomogeneous_indexFormPoly`,
  `PaperLib.NumberField.eval_update_zero_indexFormPoly`: multivariate polynomial index form and
  its homogeneity and translation invariance.
- `PaperLib.NumberField.fundamentalForm`, `PaperLib.NumberField.fundamentalDiscriminant`,
  `PaperLib.NumberField.fundamentalDiscriminant_eq_indexFormPoly_sq_mul_discr`: Kronecker–Hensel
  Fundamentalform and Fundamentaldiskriminante identity.
- `PaperLib.NumberField.natAbs_indexForm_eq_index`: equality between $|I_\omega(x)|$ and
  `IntegralPrimitiveElement.index`.
- `PaperLib.NumberField.indexForm_cubic_eq_binaryCubic`: explicit binary cubic formula for
  $n = 3$ and $b_0 = 1$.
-/

public section

open Matrix Module NumberField
open scoped NumberField

namespace PaperLib.NumberField

/-! ### 1. Hensel's discriminant–index identity -/

section HenselDiscriminant

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Embedding-matrix formula for the discriminant.** For any family `α : ι → K` and any
bijection `e : ι ≃ (K →+* ℂ)` enumerating the complex embeddings of `K`, the rational discriminant
of `α` (cast to `ℂ`) equals the square of the determinant of the matrix `(e j (α i))_{i, j}`. -/
theorem discr_eq_det_embeddingsMatrix_sq (α : ι → K) (e : ι ≃ (K →+* ℂ)) :
    (Algebra.discr ℚ α : ℂ) =
      (Matrix.of fun i j : ι ↦ e j (α i)).det ^ 2 := by
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ α
    (e.trans (RingHom.equivRatAlgHom K ℂ))
  have hmat : Algebra.embeddingsMatrixReindex ℚ ℂ α (e.trans (RingHom.equivRatAlgHom K ℂ)) =
      Matrix.of fun i j : ι ↦ e j (α i) := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
  simpa [hmat] using h

/-- **Hensel's discriminant–index identity.** For any full-rank `ℤ`-linearly independent tuple
`α : ι → 𝓞 K`, letting `M = Submodule.span ℤ (Set.range α)`, the rational discriminant of the
images `(α i : K)` equals `[𝓞 K : M]^2 · d_K`. -/
theorem discr_eq_cardQuot_sq_mul_discr_of_linearIndependent (α : ι → 𝓞 K)
    (hli : LinearIndependent ℤ α) (hcard : Fintype.card ι = Module.finrank ℤ (𝓞 K)) :
    Algebra.discr ℚ (fun i ↦ (α i : K)) =
      ((Submodule.span ℤ (Set.range α)).cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  have h := Submodule.discr_eq_cardQuot_sq_mul_discr
    (Submodule.span ℤ (Set.range α)) (Module.Basis.span hli) hcard
  convert h using 2
  ext i
  simp

private lemma discr_rat_coe_eq_intCast (α : ι → 𝓞 K) :
    Algebra.discr ℚ (fun i ↦ (α i : K)) = (Algebra.discr ℤ α : ℚ) := by
  rw [Algebra.discr_def, Algebra.discr_def, ← eq_intCast (algebraMap ℤ ℚ), RingHom.map_det]
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul]
  exact Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (α i * α j)

end HenselDiscriminant

/-! ### 2. General index form of a rank-$n$ integral algebra basis -/

section IndexForm

variable {O : Type*} [CommRing O]

/-- The $n$-tuple of consecutive powers `k ↦ x ^ (k : ℕ)` in a commutative ring `O`. -/
def powerTuple (n : ℕ) (x : O) : Fin n → O :=
  fun k ↦ x ^ (k : ℕ)

@[simp, grind =]
theorem powerTuple_apply (n : ℕ) (x : O) (k : Fin n) :
    powerTuple n x k = x ^ (k : ℕ) := by
  rfl

/-- The **index form** attached to a rank-$n$ `ℤ`-basis `b` of a commutative ring `O`: for a
coordinate vector `x : Fin n → ℤ` defining `α = ∑ i, x i • b i`, it returns the determinant of the
power tuple `(1, α, …, α^{n-1})` with respect to `b`. -/
noncomputable def indexForm {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (x : Fin n → ℤ) : ℤ :=
  b.det (powerTuple n (∑ i, x i • b i))

/-- Definitional unfolding of `indexForm`. -/
theorem indexForm_def {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (x : Fin n → ℤ) :
    indexForm b x = b.det (powerTuple n (∑ i, x i • b i)) := by
  rfl

/-- `indexForm b x` equals the determinant of `b.toMatrix (powerTuple n α)`. -/
theorem indexForm_eq_det_toMatrix {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (x : Fin n → ℤ) :
    indexForm b x = (b.toMatrix (powerTuple n (∑ i, x i • b i))).det := by
  rw [indexForm_def, Module.Basis.det_apply]

private lemma sum_fin_val (n : ℕ) :
    ∑ k : Fin n, (k : ℕ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id]

/-- Scaling the coordinate vector by `t : ℤ` scales `indexForm b x` by `t ^ (n * (n - 1) / 2)`. -/
theorem indexForm_smul {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (t : ℤ) (x : Fin n → ℤ) :
    indexForm b (t • x) = t ^ (n * (n - 1) / 2) * indexForm b x := by
  rw [indexForm_eq_det_toMatrix, indexForm_eq_det_toMatrix]
  have hsum : ∑ i : Fin n, (t • x) i • b i = t • ∑ i : Fin n, x i • b i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Pi.smul_apply, mul_smul]
  have hmat : b.toMatrix (powerTuple n (∑ i, (t • x) i • b i)) =
      Matrix.of fun i j : Fin n ↦
        t ^ (j : ℕ) * b.toMatrix (powerTuple n (∑ k, x k • b k)) i j := by
    ext i j
    have hpow : (t • ∑ k : Fin n, x k • b k) ^ (j : ℕ) =
        (t ^ (j : ℕ)) • (∑ k : Fin n, x k • b k) ^ (j : ℕ) := by
      rw [zsmul_eq_mul, mul_pow, ← Int.cast_pow, ← zsmul_eq_mul]
    simp only [hsum, Module.Basis.toMatrix_apply, powerTuple_apply, Matrix.of_apply, hpow,
      map_zsmul, smul_apply, smul_eq_mul]
  rw [hmat, Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum, sum_fin_val]

/-- Negating the coordinate vector multiplies `indexForm b x` by `(-1) ^ (n * (n - 1) / 2)`. -/
theorem indexForm_neg {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (x : Fin n → ℤ) :
    indexForm b (-x) = (-1) ^ (n * (n - 1) / 2) * indexForm b x := by
  have hneg : (-x : Fin n → ℤ) = (-1 : ℤ) • x := by
    ext i
    simp
  rw [hneg, indexForm_smul]

/-- Negating the coordinate vector preserves `(indexForm b x).natAbs`. -/
@[simp]
theorem natAbs_indexForm_neg {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (x : Fin n → ℤ) :
    (indexForm b (-x)).natAbs = (indexForm b x).natAbs := by
  rw [indexForm_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul]

/-- The Pascal-type upper-triangular matrix `P i j = (j.val.choose i.val) * a ^ (j.val - i.val)`
expressing `((α + a)^j)` in terms of `(α^i)`. -/
private def pascalUpper (n : ℕ) (a : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ ((j : ℕ).choose (i : ℕ) : ℤ) * a ^ ((j : ℕ) - (i : ℕ))

private lemma det_pascalUpper (n : ℕ) (a : ℤ) : (pascalUpper n a).det = 1 := by
  have hut : (pascalUpper n a).IsUpperTriangular := by
    intro i j hij
    change ((j : ℕ).choose (i : ℕ) : ℤ) * a ^ ((j : ℕ) - (i : ℕ)) = 0
    have hlt : (j : ℕ) < (i : ℕ) := hij
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [Matrix.det_of_isUpperTriangular hut]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simp [pascalUpper]

/-- When `b 0 = 1`, translating the `0`-th coordinate of `x` by `a : ℤ` (i.e., replacing `α` by
`α + a`) leaves `indexForm b x` unchanged. -/
theorem indexForm_add_intCast {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) ℤ O) (hb0 : b 0 = 1)
    (x : Fin n → ℤ) (a : ℤ) :
    indexForm b (Function.update x 0 (x 0 + a)) = indexForm b x := by
  rw [indexForm_eq_det_toMatrix, indexForm_eq_det_toMatrix]
  set α : O := ∑ i : Fin n, x i • b i with hα
  have hsum : ∑ i : Fin n, Function.update x 0 (x 0 + a) i • b i = α + (a : O) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)), hα,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin n), Function.update x 0 (x 0 + a) i • b i =
        ∑ i ∈ Finset.univ.erase (0 : Fin n), x i • b i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest, Function.update_self, add_smul, hb0, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one]
    abel
  have hmat : b.toMatrix (powerTuple n (α + (a : O))) =
      b.toMatrix (powerTuple n α) * pascalUpper n a := by
    ext i j
    rw [Module.Basis.toMatrix_apply, powerTuple_apply, Matrix.mul_apply]
    have hbinom : (α + (a : O)) ^ (j : ℕ) =
        ∑ k : Fin n, (((j : ℕ).choose (k : ℕ) : ℤ) * a ^ ((j : ℕ) - (k : ℕ))) • α ^ (k : ℕ) := by
      rw [add_pow]
      have hsub : Finset.range ((j : ℕ) + 1) ⊆ Finset.range n :=
        Finset.range_mono (Nat.succ_le_of_lt j.isLt)
      rw [Finset.sum_subset hsub]
      · rw [← Fin.sum_univ_eq_sum_range
          (fun k ↦ α ^ k * (a : O) ^ ((j : ℕ) - k) * ((j : ℕ).choose k : O))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
        ring
      · intro k _ hnot
        have hlt : (j : ℕ) < k := by
          rw [Finset.mem_range] at hnot
          omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    rw [hbinom, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_zsmul, smul_apply, smul_eq_mul, Module.Basis.toMatrix_apply,
      powerTuple_apply, pascalUpper, Matrix.of_apply, mul_comm]
  rw [hsum, hmat, Matrix.det_mul, det_pascalUpper, mul_one]

/-- **Discriminant of the power tuple.** For any rank-$n$ `ℤ`-basis `b` of `O` and any coordinate
vector `x : Fin n → ℤ`, letting `α = ∑ i, x i • b i`,
`Algebra.discr ℤ (powerTuple n α) = (indexForm b x)^2 · Algebra.discr ℤ b`. -/
theorem discr_powerTuple_eq_indexForm_sq_mul_discr {n : ℕ} (b : Module.Basis (Fin n) ℤ O)
    (x : Fin n → ℤ) :
    Algebra.discr ℤ (powerTuple n (∑ i, x i • b i)) =
      (indexForm b x) ^ 2 * Algebra.discr ℤ b := by
  have hv : powerTuple n (∑ i, x i • b i) =
      (b : Fin n → O) ᵥ*
        (b.toMatrix (powerTuple n (∑ i, x i • b i))).map (algebraMap ℤ O) :=
    (b.toMatrix_map_vecMul (powerTuple n (∑ i, x i • b i))).symm
  rw [hv, Algebra.discr_of_matrix_vecMul, indexForm_eq_det_toMatrix]

end IndexForm

/-! ### 3. Multivariate polynomial index form, Fundamentalform, and Fundamentaldiskriminante
-/

section IndexFormPoly

variable {O : Type*} [CommRing O]

/-- Coordinate polynomial of the $k$-th power `(∑ i, X i • b i) ^ k` along the basis element `b j`,
defined recursively in `k` using the multiplication table of the `ℤ`-basis `b`. -/
noncomputable def powCoord {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    ℕ → Fin n → MvPolynomial (Fin n) ℤ
  | 0, j => MvPolynomial.C (b.repr 1 j)
  | k + 1, j =>
      ∑ r : Fin n, ∑ s : Fin n,
        MvPolynomial.C (b.repr (b r * b s) j) * powCoord b k r * MvPolynomial.X s

@[simp]
theorem powCoord_zero {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (j : Fin n) :
    powCoord b 0 j = MvPolynomial.C (b.repr 1 j) := by
  rfl

@[simp]
theorem powCoord_succ {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (k : ℕ) (j : Fin n) :
    powCoord b (k + 1) j =
      ∑ r : Fin n, ∑ s : Fin n,
        MvPolynomial.C (b.repr (b r * b s) j) * powCoord b k r * MvPolynomial.X s := by
  rfl

/-- Evaluating `powCoord b k j` at `x : Fin n → ℤ` gives the `j`-th basis coordinate of
`(∑ i, x i • b i) ^ k`. -/
theorem eval_powCoord {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (k : ℕ) (j : Fin n)
    (x : Fin n → ℤ) :
    MvPolynomial.eval x (powCoord b k j) = b.repr ((∑ i, x i • b i) ^ k) j := by
  induction k generalizing j with
  | zero =>
    simp [powCoord_zero]
  | succ k ih =>
    set α : O := ∑ i : Fin n, x i • b i
    have hpow : α ^ (k + 1) =
        ∑ r : Fin n, ∑ s : Fin n, (b.repr (α ^ k) r * x s) • (b r * b s) := by
      have hdecomp : α ^ k = ∑ r : Fin n, b.repr (α ^ k) r • b r := (b.sum_repr (α ^ k)).symm
      rw [pow_succ]
      conv_lhs => rw [hdecomp]
      change (∑ r : Fin n, b.repr (α ^ k) r • b r) * (∑ s : Fin n, x s • b s) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_mul_smul_comm]
    rw [powCoord_succ, map_sum, hpow, map_sum]
    change ∑ r : Fin n, _ = (∑ r : Fin n, b.repr (∑ s : Fin n, _)) j
    rw [sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, ih r, map_zsmul,
      smul_apply, smul_eq_mul]
    ring

/-- Each coordinate polynomial `powCoord b k j` is homogeneous of degree `k`. -/
theorem isHomogeneous_powCoord {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (k : ℕ) (j : Fin n) :
    (powCoord b k j).IsHomogeneous k := by
  induction k generalizing j with
  | zero =>
    exact MvPolynomial.isHomogeneous_C _ _
  | succ k ih =>
    rw [powCoord_succ]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ ↦
      MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ ?_
    exact ((ih r).C_mul _).mul (MvPolynomial.isHomogeneous_X ℤ s)

/-- The **multivariate index form polynomial** `indexFormPoly b ∈ ℤ[X_0, …, X_{n-1}]` attached to
a rank-$n$ `ℤ`-basis `b` of `O`, defined as the determinant of the polynomial coordinate matrix
`(powCoord b j i)_{i, j}`. -/
noncomputable def indexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    MvPolynomial (Fin n) ℤ :=
  (Matrix.of fun i j : Fin n ↦ powCoord b (j : ℕ) i).det

/-- Definitional unfolding of `indexFormPoly`. -/
theorem indexFormPoly_def {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    indexFormPoly b = (Matrix.of fun i j : Fin n ↦ powCoord b (j : ℕ) i).det := by
  rfl

/-- Evaluating `indexFormPoly b` at `x : Fin n → ℤ` recovers `indexForm b x`. -/
@[simp, grind =]
theorem eval_indexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O) (x : Fin n → ℤ) :
    MvPolynomial.eval x (indexFormPoly b) = indexForm b x := by
  rw [indexFormPoly_def, indexForm_eq_det_toMatrix, RingHom.map_det]
  congr 1
  ext i j
  simp [eval_powCoord, Module.Basis.toMatrix_apply, powerTuple_apply]

/-- `indexFormPoly b` is a homogeneous polynomial of degree `n * (n - 1) / 2`. -/
theorem isHomogeneous_indexFormPoly {n : ℕ} (b : Module.Basis (Fin n) ℤ O) :
    (indexFormPoly b).IsHomogeneous (n * (n - 1) / 2) := by
  rw [indexFormPoly_def, Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ j : Fin n, powCoord b (j : ℕ) (σ j)).IsHomogeneous (n * (n - 1) / 2) := by
    rw [← sum_fin_val n]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j : Fin n ↦ powCoord b (j : ℕ) (σ j)) (fun j : Fin n ↦ (j : ℕ))
      fun j _ ↦ isHomogeneous_powCoord b (j : ℕ) (σ j)
  have hC : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) ℤ) =
      MvPolynomial.C (Equiv.Perm.sign σ : ℤ) :=
    (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) (Equiv.Perm.sign σ : ℤ)).symm
  simpa only [Matrix.of_apply, hC] using hprod.C_mul (Equiv.Perm.sign σ : ℤ)

/-- When `b 0 = 1`, evaluating `indexFormPoly b` does not depend on the `0`-th coordinate. -/
theorem eval_update_zero_indexFormPoly {n : ℕ} [NeZero n] (b : Module.Basis (Fin n) ℤ O)
    (hb0 : b 0 = 1) (x : Fin n → ℤ) (a : ℤ) :
    MvPolynomial.eval (Function.update x 0 a) (indexFormPoly b) =
      MvPolynomial.eval x (indexFormPoly b) := by
  have hupd : Function.update x 0 a = Function.update x 0 (x 0 + (a - x 0)) := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi]
  rw [hupd, eval_indexFormPoly, eval_indexFormPoly, indexForm_add_intCast b hb0]

end IndexFormPoly

section FundamentalForms

variable {K : Type*} [Field K]

/-- The Kronecker–Hensel **Fundamentalform** `L^{(σ)}(X) = ∑ i, σ(ω_i) X_i ∈ ℂ[X_0, …, X_{n-1}]`
associated to an integral basis `ω` of `𝓞 K` and a complex embedding `σ : K →+* ℂ`. -/
noncomputable def fundamentalForm {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K))
    (σ : K →+* ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ i : Fin n, MvPolynomial.C (σ (ω i : K)) * MvPolynomial.X i

/-- Definitional unfolding of `fundamentalForm`. -/
theorem fundamentalForm_def {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K)) (σ : K →+* ℂ) :
    fundamentalForm ω σ = ∑ i : Fin n, MvPolynomial.C (σ (ω i : K)) * MvPolynomial.X i := by
  rfl

/-- Evaluating `fundamentalForm ω σ` at a complex vector `z` gives `∑ i, σ(ω_i) · z_i`. -/
@[simp, grind =]
theorem eval_fundamentalForm {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K))
    (σ : K →+* ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (fundamentalForm ω σ) = ∑ i : Fin n, σ (ω i : K) * z i := by
  simp [fundamentalForm_def]

/-- Evaluating `fundamentalForm ω σ` at integer coordinates `x : Fin n → ℤ` gives
`σ(∑ i, x_i • ω_i)`. -/
theorem eval_intCast_fundamentalForm {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K))
    (σ : K →+* ℂ) (x : Fin n → ℤ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (fundamentalForm ω σ) =
      σ ((∑ i : Fin n, x i • ω i : 𝓞 K) : K) := by
  rw [eval_fundamentalForm, NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, zsmul_eq_mul, map_mul, map_intCast, NumberField.RingOfIntegers.coe_eq_algebraMap,
    mul_comm]

/-- The Kronecker–Hensel **Fundamentaldiskriminante**
`∏_{i < j} (L^{(e i)}(X) - L^{(e j)}(X))^2 ∈ ℂ[X_0, …, X_{n-1}]` associated to an integral basis
`ω` of `𝓞 K` and an enumeration `e : Fin n ≃ (K →+* ℂ)` of the complex embeddings of `K`. -/
noncomputable def fundamentalDiscriminant {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K))
    (e : Fin n ≃ (K →+* ℂ)) : MvPolynomial (Fin n) ℂ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
    (fundamentalForm ω (e p.1) - fundamentalForm ω (e p.2)) ^ 2

/-- Definitional unfolding of `fundamentalDiscriminant`. -/
theorem fundamentalDiscriminant_def {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K))
    (e : Fin n ≃ (K →+* ℂ)) :
    fundamentalDiscriminant ω e =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (fundamentalForm ω (e p.1) - fundamentalForm ω (e p.2)) ^ 2 := by
  rfl

end FundamentalForms

section FundamentalDiscriminant

variable {K : Type*} [Field K] [NumberField K]

private lemma prod_filter_lt_eq_det_vandermonde_sq {n : ℕ} {R : Type*} [CommRing R]
    (v : Fin n → R) :
    ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (v p.1 - v p.2) ^ 2 =
      (Matrix.vandermonde v).det ^ 2 := by
  rw [Matrix.det_vandermonde, ← Finset.prod_pow]
  have h1 : ∏ i : Fin n, (∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) ^ 2 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [Finset.mem_sigma, Finset.mem_Ioi, hp]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs
    exact ⟨(s.1, s.2), by simp [hs], rfl⟩
  · intro _ _; rfl

/-- Hensel's Fundamentaldiskriminante identity: for any integral basis
`ω : Module.Basis (Fin n) ℤ (𝓞 K)` of a number field `K` and any enumeration
`e : Fin n ≃ (K →+* ℂ)` of its complex embeddings,
`fundamentalDiscriminant ω e = (map (Int.castRingHom ℂ) (indexFormPoly ω)) ^ 2 * C (discr K)`. -/
theorem fundamentalDiscriminant_eq_indexFormPoly_sq_mul_discr {n : ℕ}
    (ω : Module.Basis (Fin n) ℤ (𝓞 K)) (e : Fin n ≃ (K →+* ℂ)) :
    fundamentalDiscriminant ω e =
      (MvPolynomial.map (Int.castRingHom ℂ) (indexFormPoly ω)) ^ 2 *
        MvPolynomial.C (NumberField.discr K : ℂ) := by
  have hint_inf : (Set.range (Int.cast : ℤ → ℂ)).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  refine MvPolynomial.funext_set (fun _ ↦ Set.range (Int.cast : ℤ → ℂ)) (fun _ ↦ hint_inf) ?_
  intro z hz
  have hx : ∀ i : Fin n, ∃ m : ℤ, (m : ℂ) = z i := fun i ↦ hz i (Set.mem_univ i)
  choose x hx using hx
  have hz_eq : z = fun i ↦ (x i : ℂ) := funext fun i ↦ (hx i).symm
  rw [hz_eq]
  set α : 𝓞 K := ∑ i : Fin n, x i • ω i
  have hlhs : MvPolynomial.eval (fun i ↦ (x i : ℂ)) (fundamentalDiscriminant ω e) =
      (Algebra.discr ℚ (fun k : Fin n ↦ ((powerTuple n α k : 𝓞 K) : K)) : ℂ) := by
    rw [fundamentalDiscriminant_def, map_prod]
    have hterm :
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          MvPolynomial.eval (fun i ↦ (x i : ℂ))
            ((fundamentalForm ω (e p.1) - fundamentalForm ω (e p.2)) ^ 2) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (e p.1 (α : K) - e p.2 (α : K)) ^ 2 := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [map_pow, map_sub, eval_intCast_fundamentalForm, eval_intCast_fundamentalForm]
    rw [hterm, prod_filter_lt_eq_det_vandermonde_sq (fun i ↦ e i (α : K)),
      discr_eq_det_embeddingsMatrix_sq _ e, ← Matrix.det_transpose]
    congr 2
    ext i j
    simp [Matrix.vandermonde_apply, powerTuple_apply, map_pow]
  rw [hlhs, discr_rat_coe_eq_intCast, discr_powerTuple_eq_indexForm_sq_mul_discr ω x,
    NumberField.discr_eq_discr K ω]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, Int.cast_mul, Int.cast_pow,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast]
  rw [MvPolynomial.eval_map, ← eval_indexFormPoly ω x]
  have heval : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i ↦ (x i : ℂ)) (indexFormPoly ω) =
      (MvPolynomial.eval x (indexFormPoly ω) : ℂ) := by
    have h := (MvPolynomial.hom_eval₂ (indexFormPoly ω) (RingHom.id ℤ) (Int.castRingHom ℂ) x).symm
    change MvPolynomial.eval₂ ((Int.castRingHom ℂ).comp (RingHom.id ℤ))
      ((Int.castRingHom ℂ) ∘ x) (indexFormPoly ω) = _
    exact h
  rw [heval]

end FundamentalDiscriminant

/-! ### 4. Bridge to `IntegralPrimitiveElement.index` and cubic specialization
-/

section PrimitiveElementBridge

variable {K : Type*} [Field K] [NumberField K]

/-- Equality of the index form and the primitive-element index: for any integral basis
`ω : Module.Basis (Fin n) ℤ (𝓞 K)` of `𝓞 K` and any integral primitive element
`θ : TauCeti.NumberField.IntegralPrimitiveElement K`, letting `x = fun i ↦ ω.repr θ.1 i`,
we have `(indexForm ω x).natAbs = θ.index`. -/
theorem natAbs_indexForm_eq_index {n : ℕ} (ω : Module.Basis (Fin n) ℤ (𝓞 K))
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    (indexForm ω (fun i ↦ ω.repr θ.val i)).natAbs = θ.index := by
  have hsum : ∑ i : Fin n, ω.repr θ.val i • ω i = θ.val := ω.sum_repr θ.val
  have hn : n = Module.finrank ℚ K := by
    have h1 := Module.finrank_eq_card_basis ω
    rw [Fintype.card_fin, NumberField.RingOfIntegers.rank K] at h1
    exact h1.symm
  have hdim : θ.powerBasis.dim = n := by
    rw [← θ.powerBasis.finrank, hn]
  have hpow : Algebra.discr ℚ (fun k : Fin n ↦ ((powerTuple n θ.val k : 𝓞 K) : K)) =
      Algebra.discr ℚ θ.powerBasis.basis := by
    rw [← Algebra.discr_reindex ℚ θ.powerBasis.basis (finCongr hdim)]
    congr 1
    ext k
    simp [powerTuple_apply, map_pow]
  have hsq_int :
      (indexForm ω (fun i ↦ ω.repr θ.val i)) ^ 2 * NumberField.discr K =
        (θ.index : ℤ) ^ 2 * NumberField.discr K := by
    apply Int.cast_injective (α := ℚ)
    have h1 := discr_powerTuple_eq_indexForm_sq_mul_discr ω (fun i ↦ ω.repr θ.val i)
    rw [hsum, NumberField.discr_eq_discr K ω] at h1
    have h2 := θ.discr_powerBasis_eq_minpoly_discr
    rw [θ.discr_minpoly_eq_index_sq_mul_discr] at h2
    have h3 : (Algebra.discr ℤ (powerTuple n θ.val) : ℚ) =
        (((θ.index : ℤ) ^ 2 * NumberField.discr K : ℤ) : ℚ) := by
      rw [← discr_rat_coe_eq_intCast, hpow, h2, eq_intCast]
    rwa [h1] at h3
  have hsq : (indexForm ω (fun i ↦ ω.repr θ.val i)) ^ 2 = (θ.index : ℤ) ^ 2 :=
    mul_right_cancel₀ (NumberField.discr_ne_zero K) hsq_int
  have hnat : ((indexForm ω (fun i ↦ ω.repr θ.val i)).natAbs : ℤ) ^ 2 = (θ.index : ℤ) ^ 2 := by
    rw [Int.natAbs_sq, hsq]
  exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast hnat)

end PrimitiveElementBridge

section CubicSpecialization

variable {O : Type*} [CommRing O]

/-- **Cubic index form formula.** For any rank-$3$ `ℤ`-basis `b : Module.Basis (Fin 3) ℤ O` with
`b 0 = 1`, writing `c_{ij}^{(k)} = b.repr (b i * b j) k` for the structure constants,
`indexForm b ![x₀, x₁, x₂]` is the explicit homogeneous binary cubic polynomial in `(x₁, x₂)`
independent of `x₀`:
$$
I_b(x_0, x_1, x_2)
  = c_{11}^{(2)}\, x_1^3
  + \bigl(2 c_{12}^{(2)} - c_{11}^{(1)}\bigr)\, x_1^2 x_2
  + \bigl(c_{22}^{(2)} - 2 c_{12}^{(1)}\bigr)\, x_1 x_2^2
  - c_{22}^{(1)}\, x_2^3.
$$ -/
theorem indexForm_cubic_eq_binaryCubic (b : Module.Basis (Fin 3) ℤ O) (hb0 : b 0 = 1)
    (x₀ x₁ x₂ : ℤ) :
    indexForm b ![x₀, x₁, x₂] =
      b.repr (b 1 * b 1) 2 * x₁ ^ 3
        + (2 * b.repr (b 1 * b 2) 2 - b.repr (b 1 * b 1) 1) * x₁ ^ 2 * x₂
        + (b.repr (b 2 * b 2) 2 - 2 * b.repr (b 1 * b 2) 1) * x₁ * x₂ ^ 2
        - b.repr (b 2 * b 2) 1 * x₂ ^ 3 := by
  have hshift : indexForm b ![x₀, x₁, x₂] = indexForm b ![0, x₁, x₂] := by
    have hupd : Function.update (![x₀, x₁, x₂] : Fin 3 → ℤ) 0
        ((![x₀, x₁, x₂] : Fin 3 → ℤ) 0 + (-x₀)) = ![0, x₁, x₂] := by
      ext i
      fin_cases i <;> simp
    rw [← hupd, indexForm_add_intCast b hb0]
  rw [hshift, indexForm_eq_det_toMatrix, Matrix.det_fin_three]
  set α : O := x₁ • b 1 + x₂ • b 2
  have hsum : ∑ i : Fin 3, (![0, x₁, x₂] : Fin 3 → ℤ) i • b i = α := by
    simp [Fin.sum_univ_three, α]
  rw [hsum]
  have hα0 : b.repr (powerTuple 3 α 0) 0 = 1 := by
    simp [powerTuple_apply, ← hb0]
  have hα01 : b.repr (powerTuple 3 α 0) 1 = 0 := by
    simp [powerTuple_apply, ← hb0]
  have hα02 : b.repr (powerTuple 3 α 0) 2 = 0 := by
    simp [powerTuple_apply, ← hb0]
  have hα11 : b.repr (powerTuple 3 α 1) 1 = x₁ := by
    simp only [powerTuple_apply, Fin.val_one, pow_one, α, map_add, map_zsmul, add_apply,
      smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp
  have hα12 : b.repr (powerTuple 3 α 1) 2 = x₂ := by
    simp only [powerTuple_apply, Fin.val_one, pow_one, α, map_add, map_zsmul, add_apply,
      smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    simp
  have hαsq : α ^ 2 =
      (x₁ ^ 2) • (b 1 * b 1) + (2 * x₁ * x₂) • (b 1 * b 2) + (x₂ ^ 2) • (b 2 * b 2) := by
    simp only [α, zsmul_eq_mul, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    ring
  have hα21 : b.repr (powerTuple 3 α 2) 1 =
      x₁ ^ 2 * b.repr (b 1 * b 1) 1 + 2 * x₁ * x₂ * b.repr (b 1 * b 2) 1 +
        x₂ ^ 2 * b.repr (b 2 * b 2) 1 := by
    simp only [powerTuple_apply, Fin.val_two, hαsq, map_add, map_zsmul, add_apply,
      smul_apply, smul_eq_mul]
  have hα22 : b.repr (powerTuple 3 α 2) 2 =
      x₁ ^ 2 * b.repr (b 1 * b 1) 2 + 2 * x₁ * x₂ * b.repr (b 1 * b 2) 2 +
        x₂ ^ 2 * b.repr (b 2 * b 2) 2 := by
    simp only [powerTuple_apply, Fin.val_two, hαsq, map_add, map_zsmul, add_apply,
      smul_apply, smul_eq_mul]
  simp only [Module.Basis.toMatrix_apply, hα0, hα01, hα02, hα11, hα12, hα21, hα22]
  ring

end CubicSpecialization

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Standard `ℤ`-basis `(1, i)` of the Gaussian integers `GaussianInt`. -/
noncomputable def gaussianIntBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun
    { toFun := fun z ↦ ![z.re, z.im]
      invFun := fun f ↦ ⟨f 0, f 1⟩
      map_add' := fun z w ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c z ↦ by ext k; fin_cases k <;> simp
      left_inv := fun z ↦ by cases z; rfl
      right_inv := fun f ↦ by ext k; fin_cases k <;> simp }

@[simp]
theorem gaussianIntBasis_zero : gaussianIntBasis 0 = 1 := by
  ext <;> simp [gaussianIntBasis]

@[simp]
theorem gaussianIntBasis_one : gaussianIntBasis 1 = ⟨0, 1⟩ := by
  ext <;> simp [gaussianIntBasis]

@[simp]
theorem gaussianIntBasis_repr_apply (z : GaussianInt) (k : Fin 2) :
    gaussianIntBasis.repr z k = ![z.re, z.im] k := by
  simp [gaussianIntBasis]

/-- Explicit index form of the Gaussian integer basis `(1, i)`: `I(x₀, x₁) = x₁`. -/
theorem indexForm_gaussianIntBasis (x₀ x₁ : ℤ) :
    indexForm gaussianIntBasis ![x₀, x₁] = x₁ := by
  rw [indexForm_eq_det_toMatrix, Matrix.det_fin_two]
  have hsum : ∑ i : Fin 2, (![x₀, x₁] : Fin 2 → ℤ) i • gaussianIntBasis i = ⟨x₀, x₁⟩ := by
    ext <;> simp [Fin.sum_univ_two]
  rw [hsum]
  simp [Module.Basis.toMatrix_apply, powerTuple_apply, gaussianIntBasis_repr_apply]

/-- Concrete witness of both nonzero and zero index form values on the nontrivial ring
`GaussianInt`: `indexForm gaussianIntBasis ![a, 1] = 1 ≠ 0` while
`indexForm gaussianIntBasis ![a, 0] = 0`. -/
theorem exists_indexForm_ne_zero_and_eq_zero_gaussianInt :
    (∃ x : Fin 2 → ℤ, indexForm gaussianIntBasis x ≠ 0) ∧
      (∃ y : Fin 2 → ℤ, y ≠ 0 ∧ indexForm gaussianIntBasis y = 0) :=
  ⟨⟨![3, 1], by simp [indexForm_gaussianIntBasis]⟩,
    ⟨![3, 0], fun h ↦ by simpa using congrFun h 0, by simp [indexForm_gaussianIntBasis]⟩⟩

end Witnesses

end PaperLib.NumberField
