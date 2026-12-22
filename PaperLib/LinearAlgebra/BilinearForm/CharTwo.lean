module

public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-!
# Symmetric and Alternating Bilinear Forms in Characteristic Two

This module develops normal forms, the Frobenius characteristic vector, and totally isotropic
orthonormal extension theory for nondegenerate symmetric bilinear forms over fields of
characteristic `2` in which every element is a square (such as algebraically closed or finite fields
of characteristic `2`).

## Main declarations

### Block-hyperbolic normal form matrix
* `Matrix.finSumEquivTwoMul`, `Matrix.finSumEquivTwoMul_inl`, `Matrix.finSumEquivTwoMul_inr`,
  `Matrix.finSumEquivTwoMul_symm_apply`: pairing-wise reindexing `Fin m ⊕ Fin m ≃ Fin (2 * m)`
  interleaving `(inl k, inr k)` as `(2 * k, 2 * k + 1)`.
* `Matrix.blockHyperbolic`, `Matrix.blockHyperbolic_def`, `Matrix.blockHyperbolic_apply`,
  `Matrix.isSymm_blockHyperbolic`, `Matrix.blockHyperbolic_mul_self`,
  `Matrix.isUnit_blockHyperbolic`, `Matrix.toBilin'_blockHyperbolic_apply`,
  `Matrix.isAlt_toBilin'_blockHyperbolic`, `Matrix.nondegenerate_toBilin'_blockHyperbolic`,
  `Matrix.reindex_J_eq_blockHyperbolic`: the `(2 * m) × (2 * m)` block-diagonal matrix of `2 × 2`
  hyperbolic blocks `[[0, 1], [1, 0]]`, its symmetry, involutivity, nondegeneracy, alternation
  when `2 = 0`, and reindexing equivalence with `Matrix.J (Fin m) R`.

### Frobenius characteristic vector in characteristic `2`
* `LinearMap.BilinForm.IsSymm.existsUnique_apply_self_eq_sq`: existence and uniqueness of the
  characteristic vector `w` satisfying `B x x = (B w x) ^ 2` for all `x`.
* `LinearMap.BilinForm.IsSymm.charVector`, `IsSymm.charVector_spec`, `IsSymm.charVector_eq`,
  `IsSymm.charVector_eq_zero_iff_isAlt`, `IsSymm.apply_self_eq_zero_iff_apply_charVector_eq_zero`,
  `IsSymm.charVector_eq_sum_of_toMatrix_eq_one`, `IsSymm.isometryEquiv_map_charVector`: API for
  the canonical characteristic vector.

### Classification and isotropic orthonormal extension
* `LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_one_or_blockHyperbolic`: over a field of
  characteristic `2` where every element is a square, a finite-dimensional nondegenerate symmetric
  form has either an orthonormal basis (when non-alternating) or even dimension and a
  `Matrix.blockHyperbolic` basis (when alternating).
* `LinearMap.BilinForm.IsSymm.exists_orthonormal_pair_spanning_isotropic`: unconditional partial
  orthonormal embedding of any totally isotropic subspace `W` of dimension `h` via pairwise sums
  `u (2 * k) + u (2 * k + 1)`.
* `LinearMap.BilinForm.IsSymm.isAlt_and_even_finrank_orthogonal_of_charVector_mem`,
  `LinearMap.BilinForm.IsSymm.exists_orthonormal_basis_extending_isotropic_iff`: sharp global
  orthonormal extension criterion: completion to an orthonormal basis of `V` holds iff
  `charVector ∉ W ∨ 2 * finrank K W = finrank K V`; when `charVector ∈ W` and
  `2 * finrank K W < finrank K V`, the orthogonal complement of the `2 * h`-dimensional orthonormal
  subspace is alternating of even positive dimension `finrank K V - 2 * finrank K W`.

### Explicit `ZMod 2` witnesses
* `LinearMap.BilinForm.not_isAlt_charTwoDotForm`, `LinearMap.BilinForm.charVector_charTwoDotForm`,
  `LinearMap.BilinForm.not_exists_orthonormal_basis_extending_charTwoIsotropicVec₂`,
  `LinearMap.BilinForm.exists_orthonormal_basis_extending_charTwoIsotropicVec₁`: explicit
  `[Nontrivial]` counterexample on `Fin 4 → ZMod 2` refuting unrestricted global orthonormal
  extension when `charVector ∈ W`, paired with a positive extension witness.

## References

* Stéphane Bijakowski, Valentin Hernandez, *On the geometry of the Pappas-Rapoport models in the
  (AR) case*, arXiv:2302.08295 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Part 1: Block-hyperbolic matrix and equivalence with `Matrix.J` -/

namespace Matrix

/-- Reindexing equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` pairing `inl k` with `2 * k` and
`inr k` with `2 * k + 1`. -/
def finSumEquivTwoMul (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by omega⟩) (fun k ↦ ⟨2 * k.val + 1, by omega⟩)
  invFun i := if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp
    · simp only [Sum.elim_inr]
      have hmod : (2 * k.val + 1) % 2 = 1 := by omega
      simp [hmod, Fin.ext_iff]; omega
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp [h, Fin.ext_iff]; omega
    · simp [h, Fin.ext_iff]; omega

@[simp, grind =]
theorem finSumEquivTwoMul_inl (m : ℕ) (k : Fin m) :
    finSumEquivTwoMul m (Sum.inl k) = ⟨2 * k.val, by omega⟩ := rfl

@[simp, grind =]
theorem finSumEquivTwoMul_inr (m : ℕ) (k : Fin m) :
    finSumEquivTwoMul m (Sum.inr k) = ⟨2 * k.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem finSumEquivTwoMul_symm_apply (m : ℕ) (i : Fin (2 * m)) :
    (finSumEquivTwoMul m).symm i =
      if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩ else Sum.inr ⟨i.val / 2, by omega⟩ := rfl

private def flipParity {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨2 * (i.val / 2) + (1 - i.val % 2), by omega⟩

private lemma flipParity_involutive {m : ℕ} (i : Fin (2 * m)) :
    flipParity (flipParity i) = i := by
  ext; dsimp [flipParity]; omega

private lemma flipParity_ne {m : ℕ} (i : Fin (2 * m)) : flipParity i ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  dsimp [flipParity] at h1
  omega

private lemma flipParity_div_two {m : ℕ} (i : Fin (2 * m)) :
    (flipParity i : ℕ) / 2 = (i : ℕ) / 2 := by
  dsimp [flipParity]; omega

private lemma div_two_and_ne_iff_eq_flipParity {m : ℕ} (i j : Fin (2 * m)) :
    ((i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j) ↔ j = flipParity i := by
  constructor
  · rintro ⟨hdiv, hne⟩
    ext
    have hne' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h)
    dsimp [flipParity]
    omega
  · rintro rfl
    exact ⟨(flipParity_div_two i).symm, (flipParity_ne i).symm⟩

/-- The `(2 * m) × (2 * m)` block-diagonal matrix consisting of `m` diagonal `2 × 2` hyperbolic
blocks `[[0, 1], [1, 0]]`. -/
def blockHyperbolic (R : Type*) [Zero R] [One R] (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun i j ↦ if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0

/-- Explicit matrix definition of `Matrix.blockHyperbolic`. -/
theorem blockHyperbolic_def (R : Type*) [Zero R] [One R] (m : ℕ) :
    blockHyperbolic R m =
      Matrix.of fun i j : Fin (2 * m) ↦ if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0 :=
  rfl

/-- Entry evaluation of `Matrix.blockHyperbolic`. -/
@[simp, grind =]
theorem blockHyperbolic_apply (R : Type*) [Zero R] [One R] (m : ℕ) (i j : Fin (2 * m)) :
    blockHyperbolic R m i j = if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j then 1 else 0 := rfl

private lemma blockHyperbolic_apply_eq_ite_flipParity (R : Type*) [Zero R] [One R] (m : ℕ)
    (i j : Fin (2 * m)) :
    blockHyperbolic R m i j = if j = flipParity i then 1 else 0 := by
  simp only [blockHyperbolic_apply, div_two_and_ne_iff_eq_flipParity]

/-- `Matrix.blockHyperbolic R m` is symmetric. -/
theorem isSymm_blockHyperbolic (R : Type*) [Zero R] [One R] (m : ℕ) :
    (blockHyperbolic R m).IsSymm := by
  ext i j
  simp only [transpose_apply, blockHyperbolic_apply, eq_comm, ne_comm]

/-- `Matrix.blockHyperbolic R m` is an involution (`A * A = 1`). -/
theorem blockHyperbolic_mul_self (R : Type*) [Semiring R] (m : ℕ) :
    blockHyperbolic R m * blockHyperbolic R m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [blockHyperbolic_apply_eq_ite_flipParity]
  rw [Finset.sum_eq_single (flipParity i)]
  · simp only [↓reduceIte, one_mul]
    by_cases h : i = j
    · subst h; simp [flipParity_involutive]
    · have hne : j ≠ flipParity (flipParity i) := by rwa [flipParity_involutive, ne_comm]
      simp [hne, h]
  · intro k _ hk; simp [hk]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- `Matrix.blockHyperbolic R m` is invertible over any ring. -/
theorem isUnit_blockHyperbolic (R : Type*) [Ring R] (m : ℕ) : IsUnit (blockHyperbolic R m) :=
  ⟨⟨blockHyperbolic R m, blockHyperbolic R m, blockHyperbolic_mul_self R m,
    blockHyperbolic_mul_self R m⟩, rfl⟩

/-- Explicit pair-sum evaluation of the bilinear form `Matrix.toBilin' (blockHyperbolic R m)`. -/
theorem toBilin'_blockHyperbolic_apply {R : Type*} [CommSemiring R] (m : ℕ)
    (x y : Fin (2 * m) → R) :
    (blockHyperbolic R m).toBilin' x y =
      ∑ k : Fin m,
        (x ⟨2 * k.val, by omega⟩ * y ⟨2 * k.val + 1, by omega⟩ +
         x ⟨2 * k.val + 1, by omega⟩ * y ⟨2 * k.val, by omega⟩) := by
  rw [toBilin'_apply']
  simp only [dotProduct, mulVec]
  have hrow (i : Fin (2 * m)) :
      (∑ j : Fin (2 * m), blockHyperbolic R m i j * y j) = y (flipParity i) := by
    simp only [blockHyperbolic_apply_eq_ite_flipParity, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hrow]
  rw [← Equiv.sum_comp (finSumEquivTwoMul m), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : flipParity (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = ⟨2 * k.val + 1, by omega⟩ := by
    ext; dsimp [flipParity]; omega
  have h2 : flipParity (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * k.val, by omega⟩ := by
    ext; dsimp [flipParity]; omega
  simp [h1, h2]

/-- Over a commutative semiring with `2 = 0`, `Matrix.toBilin' (blockHyperbolic R m)` is
alternating. -/
theorem isAlt_toBilin'_blockHyperbolic {R : Type*} [CommSemiring R] (h2 : (2 : R) = 0) (m : ℕ) :
    (blockHyperbolic R m).toBilin'.IsAlt := by
  intro x
  rw [toBilin'_blockHyperbolic_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mul_comm (x ⟨2 * k.val + 1, _⟩), ← two_mul, h2, zero_mul]

/-- Over any field, `Matrix.toBilin' (blockHyperbolic K m)` is nondegenerate. -/
theorem nondegenerate_toBilin'_blockHyperbolic (K : Type*) [Field K] (m : ℕ) :
    (blockHyperbolic K m).toBilin'.Nondegenerate := by
  have hdet : (blockHyperbolic K m).det ≠ 0 := by
    intro h0
    have hmul := congrArg Matrix.det (blockHyperbolic_mul_self K m)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hmul
    exact one_ne_zero hmul.symm
  exact LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ hdet

/-- Over a commutative ring with `2 = 0`, reindexing `Matrix.J (Fin m) R` by `finSumEquivTwoMul m`
equals `Matrix.blockHyperbolic R m`. -/
theorem reindex_J_eq_blockHyperbolic {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (m : ℕ) :
    Matrix.reindex (finSumEquivTwoMul m) (finSumEquivTwoMul m) (Matrix.J (Fin m) R) =
      blockHyperbolic R m := by
  have hneg1 : (-1 : R) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])
  ext i j
  rw [reindex_apply, submatrix_apply, blockHyperbolic_apply]
  rcases hsi : (finSumEquivTwoMul m).symm i with k | k <;>
    rcases hsj : (finSumEquivTwoMul m).symm j with l | l <;>
    have hi := congrArg Fin.val (congrArg (finSumEquivTwoMul m) hsi) <;>
    have hj := congrArg Fin.val (congrArg (finSumEquivTwoMul m) hsj) <;>
    simp only [Equiv.apply_symm_apply, finSumEquivTwoMul_inl, finSumEquivTwoMul_inr] at hi hj
  · have hnot : ¬ ((i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j) := fun ⟨_, hne⟩ ↦ hne (by ext; omega)
    simp [J, hnot]
  · have hiff : ((i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j) ↔ k = l :=
      ⟨fun ⟨_, _⟩ ↦ by ext; omega, fun h ↦ by
        subst h; exact ⟨by omega, fun h' ↦ by have := congrArg Fin.val h'; omega⟩⟩
    simp only [J, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply, hiff]
    split_ifs <;> simp_all
  · have hiff : ((i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j) ↔ k = l :=
      ⟨fun ⟨_, _⟩ ↦ by ext; omega, fun h ↦ by
        subst h; exact ⟨by omega, fun h' ↦ by have := congrArg Fin.val h'; omega⟩⟩
    simp only [J, fromBlocks_apply₂₁, Matrix.one_apply, hiff]
  · have hnot : ¬ ((i : ℕ) / 2 = (j : ℕ) / 2 ∧ i ≠ j) := fun ⟨_, hne⟩ ↦ hne (by ext; omega)
    simp [J, hnot]

end Matrix

/-! ### Part 2: Frobenius characteristic vector in characteristic `2` -/

namespace LinearMap.BilinForm

open Module

section CharVector

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

private lemma apply_add_self_charTwo (hB : B.IsSymm) (x y : V) :
    B (x + y) (x + y) = B x x + B y y := by
  have hpol : B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
    simp only [map_add, LinearMap.add_apply, hB.eq y x]
    ring
  rw [hpol, show (2 : K) = 0 from CharTwo.two_eq_zero, zero_mul, add_zero]

private lemma sq_inj_charTwo {a b : K} : a ^ 2 = b ^ 2 ↔ a = b := by
  simpa only [sq] using (CharTwo.mul_self_inj : a * a = b * b ↔ a = b)

variable [FiniteDimensional K V]

/-- Over a field of characteristic `2` in which every element is a square, a finite-dimensional
nondegenerate symmetric bilinear form `B` admits a unique characteristic vector `w` satisfying
`B x x = (B w x) ^ 2` for every `x`. -/
theorem IsSymm.existsUnique_apply_self_eq_sq (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) : ∃! w : V, ∀ x : V, B x x = (B w x) ^ 2 := by
  classical
  let rt : K → K := fun a ↦ Classical.choose (hsq a)
  have hrt : ∀ a : K, (rt a) ^ 2 = a := fun a ↦ by
    have h := Classical.choose_spec (hsq a)
    simpa [rt, sq] using h.symm
  let φ : Module.Dual K V :=
    { toFun := fun x ↦ rt (B x x)
      map_add' := fun x y ↦ sq_inj_charTwo.mp <| by
        rw [hrt, apply_add_self_charTwo hB, add_sq', show (2 : K) = 0 from CharTwo.two_eq_zero]
        simp [hrt]
      map_smul' := fun c x ↦ sq_inj_charTwo.mp <| by
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hrt, mul_pow, hrt]; ring }
  let w : V := (B.toDual hnd).symm φ
  refine ⟨w, fun x ↦ ?_, fun w' hw' ↦ ?_⟩
  · have hwx : B w x = rt (B x x) := apply_toDual_symm_apply (B := B) (hB := hnd) φ x
    rw [hwx, hrt]
  · refine eq_of_sub_eq_zero (hnd.1 (w' - w) fun x ↦ ?_)
    have hwx : B w x = rt (B x x) := apply_toDual_symm_apply (B := B) (hB := hnd) φ x
    apply sq_inj_charTwo.mp
    rw [map_sub, LinearMap.sub_apply, sub_sq', show (2 : K) = 0 from CharTwo.two_eq_zero]
    simp [← hw' x, hwx, hrt, CharTwo.add_self_eq_zero]

/-- The canonical Frobenius characteristic vector `w` of a finite-dimensional nondegenerate
symmetric bilinear form in characteristic `2` (when every scalar is a square), satisfying
`B x x = (B w x) ^ 2` for all `x`. -/
noncomputable def IsSymm.charVector (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) : V :=
  (hB.existsUnique_apply_self_eq_sq hnd hsq).choose

/-- Characteristic identity of `IsSymm.charVector`: `B x x = (B (hB.charVector hnd hsq) x) ^ 2`. -/
theorem IsSymm.charVector_spec (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) (x : V) :
    B x x = (B (hB.charVector hnd hsq) x) ^ 2 :=
  (hB.existsUnique_apply_self_eq_sq hnd hsq).choose_spec.1 x

/-- Uniqueness of `IsSymm.charVector`: any vector `w` with `∀ x, B x x = (B w x) ^ 2` equals
`hB.charVector hnd hsq`. -/
theorem IsSymm.charVector_eq (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) {w : V} (hw : ∀ x : V, B x x = (B w x) ^ 2) :
    w = hB.charVector hnd hsq :=
  (hB.existsUnique_apply_self_eq_sq hnd hsq).choose_spec.2 w hw

/-- The characteristic vector of a finite-dimensional nondegenerate symmetric bilinear form in
characteristic `2` vanishes if and only if the form is alternating. -/
@[simp, grind =]
theorem IsSymm.charVector_eq_zero_iff_isAlt (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) :
    hB.charVector hnd hsq = 0 ↔ B.IsAlt := by
  refine ⟨fun h0 x ↦ ?_, fun halt ↦ (hB.charVector_eq hnd hsq fun x ↦ ?_).symm⟩
  · rw [hB.charVector_spec hnd hsq x, h0, map_zero, LinearMap.zero_apply, zero_pow two_ne_zero]
  · rw [halt x, map_zero, LinearMap.zero_apply, zero_pow two_ne_zero]

/-- In characteristic `2` (when every scalar is a square), a vector `x` is isotropic for `B` if and
only if it is orthogonal to the characteristic vector `hB.charVector hnd hsq`. -/
@[simp, grind =]
theorem IsSymm.apply_self_eq_zero_iff_apply_charVector_eq_zero (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hsq : ∀ a : K, IsSquare a) (x : V) :
    B x x = 0 ↔ B (hB.charVector hnd hsq) x = 0 := by
  rw [hB.charVector_spec hnd hsq x, sq_eq_zero_iff]

/-- In any orthonormal basis `b` (`B.toMatrix b = 1`), the characteristic vector is the sum
`∑ i, b i`. -/
theorem IsSymm.charVector_eq_sum_of_toMatrix_eq_one (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K V)
    (hb : B.toMatrix b = 1) :
    hB.charVector hnd hsq = ∑ i, b i := by
  refine (hB.charVector_eq hnd hsq fun x ↦ ?_).symm
  have hbij : ∀ i j : ι, B (b i) (b j) = if i = j then 1 else 0 := fun i j ↦ by
    have h := congrArg (fun M ↦ M i j) hb
    simpa [toMatrix_apply, Matrix.one_apply] using h
  have hrow : ∀ i : ι, (∑ j : ι, b.repr x j * B (b i) (b j)) = b.repr x i := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hbij i j, hji.symm]) (by simp),
      hbij i i, ite_eq_left rfl, mul_one]
  have hsum : B (∑ i, b i) x = ∑ i, b.repr x i := by
    calc B (∑ i, b i) x
        = ∑ i, B (b i) x := by simp only [map_sum, LinearMap.sum_apply]
      _ = ∑ i, B (b i) (∑ j, b.repr x j • b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← b.sum_repr x]
      _ = ∑ i, ∑ j, b.repr x j * B (b i) (b j) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ i, b.repr x i := Finset.sum_congr rfl fun i _ ↦ hrow i
  rw [hsum]
  calc B x x
      = B (∑ i, b.repr x i • b i) x := by nth_rw 1 [← b.sum_repr x]
    _ = ∑ i, b.repr x i * B (b i) x := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = ∑ i, b.repr x i * B (b i) (∑ j, b.repr x j • b j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        nth_rw 2 [← b.sum_repr x]
    _ = ∑ i, b.repr x i * b.repr x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_sum, map_smul, smul_eq_mul, hrow i]
    _ = (∑ i, b.repr x i) ^ 2 := by rw [← CharTwo.sum_mul_self, sq]

/-- Every self-isometry of `B` fixes the characteristic vector `hB.charVector hnd hsq`. -/
@[simp, grind =]
theorem IsSymm.isometryEquiv_map_charVector (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (hsq : ∀ a : K, IsSquare a) (Φ : B.IsometryEquiv B) :
    Φ (hB.charVector hnd hsq) = hB.charVector hnd hsq := by
  refine hB.charVector_eq hnd hsq fun x ↦ ?_
  calc B x x = B (Φ.symm x) (Φ.symm x) := (Φ.symm.map_app x x).symm
    _ = (B (hB.charVector hnd hsq) (Φ.symm x)) ^ 2 := hB.charVector_spec hnd hsq (Φ.symm x)
    _ = (B (Φ (hB.charVector hnd hsq)) x) ^ 2 := by
      have h := Φ.map_app (hB.charVector hnd hsq) (Φ.symm x)
      rw [Φ.apply_symm_apply] at h
      rw [hB.eq _ (Φ.symm x), ← h, hB.eq]

end CharVector

/-! ### Part 3: Classification of nondegenerate symmetric forms in characteristic `2` -/

section Classification

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

/-- **Normal-form classification in characteristic `2`.** Over a field of characteristic `2` in
which every element is a square, a finite-dimensional nondegenerate symmetric bilinear form `B`
falls into exactly one of two cases:
1. `B` is not alternating, and admits an orthonormal basis (`B.toMatrix b = 1`);
2. `B` is alternating, `finrank K V = 2 * m` is even, and `B` admits a basis with Gram matrix
   `Matrix.blockHyperbolic K m`. -/
theorem IsSymm.exists_basis_toMatrix_eq_one_or_blockHyperbolic
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hsq : ∀ a : K, IsSquare a) :
    (¬ B.IsAlt ∧ ∃ b : Basis (Fin (Module.finrank K V)) K V, B.toMatrix b = 1) ∨
      (B.IsAlt ∧ Even (Module.finrank K V) ∧
        ∀ m, Module.finrank K V = 2 * m →
          ∃ b : Basis (Fin (2 * m)) K V, B.toMatrix b = Matrix.blockHyperbolic K m) := by
  by_cases halt : B.IsAlt
  · refine Or.inr ⟨halt, halt.even_finrank hnd, fun m hm ↦ ?_⟩
    obtain ⟨m', b', hb'⟩ := halt.exists_basis_toMatrix_eq_J hnd
    have hm' : m' = m := by
      have hcard := finrank_eq_card_basis b'
      rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, hm] at hcard
      omega
    subst m'
    refine ⟨b'.reindex (Matrix.finSumEquivTwoMul m), ?_⟩
    have hmat : B.toMatrix (b'.reindex (Matrix.finSumEquivTwoMul m)) =
        Matrix.reindex (Matrix.finSumEquivTwoMul m) (Matrix.finSumEquivTwoMul m)
          (B.toMatrix b') := by ext i j; simp
    rw [hmat, hb', Matrix.reindex_J_eq_blockHyperbolic CharTwo.two_eq_zero m]
  · exact Or.inl ⟨halt, hB.exists_basis_toMatrix_eq_one hsq hnd fun h ↦ (halt h).elim⟩

end Classification

/-! ### Part 4: Partial orthonormal embedding and sharp global extension criterion -/

section IsotropicOrthonormalExtension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V}

private lemma linearIndependent_of_orthonormal {n : ℕ} {u : Fin n → V}
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0) : LinearIndependent K u := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h := congrArg (B · (u i)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply, hu] at h
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)] at h
  simpa using h

variable [CharP K 2]

private lemma orthonormal_pair_from_isotropic [FiniteDimensional K V]
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hnalt : ¬ B.IsAlt) (hsq : ∀ a : K, IsSquare a)
    {f : V} (hf0 : f ≠ 0) (hff : B f f = 0)
    (hfw : f ∉ K ∙ hB.charVector hnd hsq ∨ f = hB.charVector hnd hsq) :
    ∃ u₀ u₁ : V, B u₀ u₀ = 1 ∧ B u₁ u₁ = 1 ∧ B u₀ u₁ = 0 ∧ u₀ + u₁ = f := by
  have hBnd_left : ∃ g : V, B g f = 1 := by
    by_contra! h
    have hfzero : ∀ g : V, B g f = 0 := fun g ↦ by
      by_contra hgf
      exact h ((B g f)⁻¹ • g)
        (by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hgf])
    exact hf0 (hnd.2 f hfzero)
  obtain ⟨g, hgf⟩ := hBnd_left
  rcases hfw with hnotw | rfl
  · have hw_not_kf : hB.charVector hnd hsq ∉ K ∙ f := by
      intro hwmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwmem
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hnalt ((hB.charVector_eq_zero_iff_isAlt hnd hsq).mp hc.symm)
      exact hnotw (Submodule.mem_span_singleton.mpr
        ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩)
    have hv₀ : ∃ v₀ ∈ B.orthogonal (K ∙ f), B v₀ v₀ ≠ 0 := by
      by_contra! hv
      have hw_orth : hB.charVector hnd hsq ∈ B.orthogonal (B.orthogonal (K ∙ f)) :=
        mem_orthogonal_iff.mpr fun v hv_mem ↦
          hB.isRefl.eq_zero ((hB.apply_self_eq_zero_iff_apply_charVector_eq_zero hnd hsq v).mp
            (hv v hv_mem))
      rw [orthogonal_orthogonal hnd hB.isRefl (K ∙ f)] at hw_orth
      exact hw_not_kf hw_orth
    obtain ⟨v₀, hv₀_orth, hv₀_ne⟩ := hv₀
    have hv₀f : B v₀ f = 0 :=
      hB.isRefl.eq_zero (mem_orthogonal_iff.mp hv₀_orth f (Submodule.mem_span_singleton_self f))
    obtain ⟨s, hs⟩ := hsq ((1 + B g g) * (B v₀ v₀)⁻¹)
    let u₁ : V := g + s • v₀
    let u₀ : V := f + u₁
    have hu₁f : B u₁ f = 1 := by simp [u₁, hgf, hv₀f]
    have hu₁u₁ : B u₁ u₁ = 1 := by
      have hs2 : s * s = (1 + B g g) * (B v₀ v₀)⁻¹ := hs.symm
      rw [apply_add_self_charTwo hB g (s • v₀), map_smul, smul_eq_mul,
        map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, hs2, mul_assoc,
        inv_mul_cancel₀ hv₀_ne, mul_one, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    have hu₀u₀ : B u₀ u₀ = 1 := by
      rw [apply_add_self_charTwo hB f u₁, hff, hu₁u₁, zero_add]
    have hu₀u₁ : B u₀ u₁ = 0 := by
      simp [u₀, hB.eq f u₁, hu₁f, hu₁u₁, CharTwo.add_self_eq_zero]
    have hsum : u₀ + u₁ = f := by
      simp only [u₀, add_assoc]
      rw [← two_smul K u₁, show (2 : K) = 0 from CharTwo.two_eq_zero, zero_smul, add_zero]
    exact ⟨u₀, u₁, hu₀u₀, hu₁u₁, hu₀u₁, hsum⟩
  · set w := hB.charVector hnd hsq
    have hwg : B w g = 1 := (hB.eq w g).trans hgf
    have hgg : B g g = 1 := by
      rw [hB.charVector_spec hnd hsq g, hwg, one_pow]
    let u₁ : V := g
    let u₀ : V := w + g
    have hu₀u₀ : B u₀ u₀ = 1 := by
      rw [apply_add_self_charTwo hB w g, hff, hgg, zero_add]
    have hu₀u₁ : B u₀ u₁ = 0 := by
      simp [u₀, u₁, hwg, hgg, CharTwo.add_self_eq_zero]
    have hsum : u₀ + u₁ = w := by
      simp only [u₀, u₁, add_assoc]
      rw [← two_smul K g, show (2 : K) = 0 from CharTwo.two_eq_zero, zero_smul, add_zero]
    exact ⟨u₀, u₁, hu₀u₀, hgg, hu₀u₁, hsum⟩

private lemma exists_orthonormal_pair_spanning_isotropic_aux (h : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : LinearMap.BilinForm K V), B.IsSymm → B.Nondegenerate → ¬ B.IsAlt →
      (∀ a : K, IsSquare a) → ∀ W : Submodule K V, W ≤ B.orthogonal W →
      Module.finrank K W = h →
      ∃ u : Fin (2 * h) → V,
        (∀ i j, B (u i) (u j) = if i = j then 1 else 0) ∧
        W = Submodule.span K (Set.range fun k : Fin h ↦
          u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩) := by
  induction h with
  | zero =>
    intro V _ _ _ B _ _ _ _ W _ hWdim
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hWdim
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [hWbot, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨k, _⟩
    exact k.elim0
  | succ h' ih =>
    intro V _ _ _ B hB hnd hnalt hsq W hW hWdim
    set w := hB.charVector hnd hsq
    have hw0 : w ≠ 0 := fun h ↦ hnalt ((hB.charVector_eq_zero_iff_isAlt hnd hsq).mp h)
    have hWne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hWdim
      omega
    have hf_choice : ∃ f ∈ W, f ≠ 0 ∧ (f ∉ K ∙ w ∨ (h' = 0 ∧ f = w)) := by
      by_cases hle : W ≤ K ∙ w
      · have hh'0 : h' = 0 := by
          have h1 := Submodule.finrank_mono hle
          rw [finrank_span_singleton hw0] at h1
          omega
        obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle hfW)
        have hc0 : c ≠ 0 := by rintro rfl; exact hf0 (by simp [← hc])
        have hwW : w ∈ W := by
          have : c⁻¹ • f ∈ W := W.smul_mem c⁻¹ hfW
          rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
        exact ⟨w, hwW, hw0, Or.inr ⟨hh'0, rfl⟩⟩
      · obtain ⟨f, hfW, hfnot⟩ := not_le_iff_exists_mem_notMem.mp hle
        exact ⟨f, hfW, fun h0 ↦ hfnot (h0 ▸ Submodule.zero_mem _), Or.inl hfnot⟩
    obtain ⟨f, hfW, hf0, hfw⟩ := hf_choice
    have hff : B f f = 0 := mem_orthogonal_iff.mp (hW hfW) f hfW
    obtain ⟨u₀, u₁, hu₀₀, hu₁₁, hu₀₁, hsum⟩ :=
      orthonormal_pair_from_isotropic hB hnd hnalt hsq hf0 hff (hfw.imp_right And.right)
    have hu₁₀ : B u₁ u₀ = 0 := (hB.eq u₁ u₀).trans hu₀₁
    let pair : Fin 2 → V := ![u₀, u₁]
    have hpair : ∀ i j : Fin 2, B (pair i) (pair j) = if i = j then 1 else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [pair, hu₀₀, hu₀₁, hu₁₀, hu₁₁]
    have hpair_li : LinearIndependent K pair := linearIndependent_of_orthonormal hpair
    let P : Submodule K V := Submodule.span K (Set.range pair)
    let bP : Basis (Fin 2) K P := Basis.span hpair_li
    have hbP : ∀ i, (bP i : V) = pair i := fun i ↦ Basis.coe_span_apply hpair_li i
    have hPnd : (B.restrict P).Nondegenerate := by
      refine (nondegenerate_iff_det_ne_zero bP).mpr ?_
      have hM : (B.restrict P).toMatrix bP = 1 := by
        ext i j
        simp only [toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply, hbP, hpair,
          Matrix.one_apply]
      rw [hM, Matrix.det_one]
      exact one_ne_zero
    have hcomplP : IsCompl P (B.orthogonal P) :=
      B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hPnd
    let V' : Submodule K V := B.orthogonal P
    have hV'nd : (B.restrict V').Nondegenerate :=
      B.nondegenerate_restrict_orthogonal_of_sup_eq_top hB.isRefl hnd.2 hcomplP.sup_eq_top
    have hV'symm : (B.restrict V').IsSymm := hB.restrict V'
    let W' : Submodule K V' := (W ⊓ V').comap V'.subtype
    have hW'_iso : W' ≤ (B.restrict V').orthogonal W' := by
      intro x hx y hy
      exact mem_orthogonal_iff.mp (hW hx.1) y hy.1
    have hu₀_P : u₀ ∈ P := Submodule.subset_span ⟨0, rfl⟩
    have hu₁_P : u₁ ∈ P := Submodule.subset_span ⟨1, rfl⟩
    have hP_eq : P = Submodule.span K ({u₀, u₁} : Set V) := by
      have hrange : Set.range pair = ({u₀, u₁} : Set V) := by
        ext z; simp [pair, or_comm]
      rw [← hrange]
    have hW_split : W = (K ∙ f) ⊔ (W ⊓ V') := by
      apply le_antisymm
      · intro x hxW
        have hfx : B f x = 0 := hB.isRefl.eq_zero (mem_orthogonal_iff.mp (hW hfW) x hxW)
        have hu01_eq : B u₀ x = B u₁ x := by
          rw [← hsum, map_add, LinearMap.add_apply] at hfx
          exact CharTwo.add_eq_zero.mp hfx
        let c := B u₀ x
        have hcxW : x + c • f ∈ W := W.add_mem hxW (W.smul_mem c hfW)
        have hx'_orth : x + c • f ∈ V' := by
          rw [mem_orthogonal_iff]
          intro p hp
          rw [hP_eq] at hp
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hp
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            ← hsum, hu₀₀, hu₁₁, hu₀₁, hu₁₀, mul_one, mul_zero, add_zero, zero_add]
          rw [← hu01_eq]
          dsimp only [c]
          have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
          calc a * B u₀ x + b * B u₀ x + B u₀ x * (a + b)
              = 2 * ((a + b) * B u₀ x) := by ring
            _ = 0 := by rw [h2, zero_mul]
        have hsub : x = c • f + (x + c • f) := by
          rw [add_comm (c • f), add_assoc, ← two_smul K (c • f),
            show (2 : K) = 0 from CharTwo.two_eq_zero, zero_smul, add_zero]
        rw [hsub]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f))
          ⟨hcxW, hx'_orth⟩
      · exact sup_le ((Submodule.span_singleton_le_iff_mem f W).mpr hfW) inf_le_left
    have hW_disj : Disjoint (K ∙ f) (W ⊓ V') := by
      rw [Submodule.disjoint_def]
      rintro _ h1 ⟨_, h2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
      have h0 : B u₀ (c • f) = 0 := mem_orthogonal_iff.mp h2 u₀ hu₀_P
      rw [map_smul, smul_eq_mul, ← hsum, map_add, hu₀₀, hu₀₁, add_zero, mul_one] at h0
      rw [h0, zero_smul]
    have hW'dim : Module.finrank K W' = h' := by
      have hdim_sub : Module.finrank K W' = Module.finrank K ↥(W ⊓ V') :=
        (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ f) (W ⊓ V')
      rw [← hW_split, hW_disj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hf0,
        hWdim] at hdim_sup
      omega
    rcases Nat.eq_zero_or_pos h' with rfl | hh'_pos
    · refine ⟨pair, hpair, ?_⟩
      have hbot : W ⊓ V' = ⊥ := Submodule.finrank_eq_zero.mp (by
        rwa [← (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq])
      rw [hW_split, hbot, sup_bot_eq]
      congr 1
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro rfl; exact ⟨0, by simp [pair, hsum]⟩
      · rintro ⟨_, rfl⟩; simp [pair, hsum]
    · have hf_ne_w : f ≠ w := by
        rcases hfw with hnot | ⟨rfl, _⟩
        · exact fun h ↦ hnot (by rw [h]; exact Submodule.mem_span_singleton_self w)
        · omega
      have hV'nalt : ¬ (B.restrict V').IsAlt := by
        intro hV'alt
        have hw_orth : w ∈ B.orthogonal V' := mem_orthogonal_iff.mpr fun v hv ↦
          hB.isRefl.eq_zero
            ((hB.apply_self_eq_zero_iff_apply_charVector_eq_zero hnd hsq v).mp (hV'alt ⟨v, hv⟩))
        rw [orthogonal_orthogonal hnd hB.isRefl P, hP_eq] at hw_orth
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw_orth
        have ha : a = 1 := sq_inj_charTwo.mp <| by
          have h0 : B w u₀ = a := by
            rw [← hab, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hu₀₀, hu₁₀, mul_one, mul_zero,
              add_zero]
          rw [← h0, ← hB.charVector_spec hnd hsq u₀, hu₀₀, one_pow]
        have hb : b = 1 := sq_inj_charTwo.mp <| by
          have h1 : B w u₁ = b := by
            rw [← hab, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hu₀₁, hu₁₁, mul_zero, mul_one,
              zero_add]
          rw [← h1, ← hB.charVector_spec hnd hsq u₁, hu₁₁, one_pow]
        rw [ha, hb, one_smul, one_smul, hsum] at hab
        exact hf_ne_w hab
      obtain ⟨u', hu', hW'span⟩ :=
        ih V' (B.restrict V') hV'symm hV'nd hV'nalt hsq W' hW'_iso hW'dim
      let u : Fin (2 * (h' + 1)) → V := fun i ↦
        if i.val = 0 then u₀ else if i.val = 1 then u₁ else (u' ⟨i.val - 2, by omega⟩ : V)
      have hu0 : ∀ h0 : 0 < 2 * (h' + 1), u ⟨0, h0⟩ = u₀ := fun _ ↦ rfl
      have hu1 : ∀ h1 : 1 < 2 * (h' + 1), u ⟨1, h1⟩ = u₁ := fun _ ↦ by
        dsimp only [u]
        rw [ite_eq_right (by omega), ite_eq_left rfl]
      have hu_rest : ∀ (k : ℕ) (hk : k + 2 < 2 * (h' + 1)),
          u ⟨k + 2, hk⟩ = (u' ⟨k, by omega⟩ : V) := fun k hk ↦ by
        dsimp only [u]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 2
      have hu_orth : ∀ i j, B (u i) (u j) = if i = j then 1 else 0 := by
        intro i j
        rcases i with ⟨_ | _ | ki, hi⟩ <;> rcases j with ⟨_ | _ | kj, hj⟩
        · rw [hu0, ite_eq_left rfl, hu₀₀]
        · have hij : (⟨0, hi⟩ : Fin (2 * (h' + 1))) ≠ ⟨1, hj⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hu0, hu1, ite_eq_right hij, hu₀₁]
        · have hij : (⟨0, hi⟩ : Fin (2 * (h' + 1))) ≠ ⟨kj + 2, hj⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hu0, hu_rest, ite_eq_right hij]
          exact mem_orthogonal_iff.mp (u' ⟨kj, by omega⟩).property u₀ hu₀_P
        · have hij : (⟨1, hi⟩ : Fin (2 * (h' + 1))) ≠ ⟨0, hj⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hu1, hu0, ite_eq_right hij, hu₁₀]
        · rw [hu1, ite_eq_left rfl, hu₁₁]
        · have hij : (⟨1, hi⟩ : Fin (2 * (h' + 1))) ≠ ⟨kj + 2, hj⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hu1, hu_rest, ite_eq_right hij]
          exact mem_orthogonal_iff.mp (u' ⟨kj, by omega⟩).property u₁ hu₁_P
        · have hij : (⟨ki + 2, hi⟩ : Fin (2 * (h' + 1))) ≠ ⟨0, hj⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hu_rest, hu0, ite_eq_right hij]
          exact hB.isRefl.eq_zero (mem_orthogonal_iff.mp (u' ⟨ki, by omega⟩).property u₀ hu₀_P)
        · have hij : (⟨ki + 2, hi⟩ : Fin (2 * (h' + 1))) ≠ ⟨1, hj⟩ :=
            Fin.ne_of_val_ne (by simp)
          rw [hu_rest, hu1, ite_eq_right hij]
          exact hB.isRefl.eq_zero (mem_orthogonal_iff.mp (u' ⟨ki, by omega⟩).property u₁ hu₁_P)
        · have hsub := hu' ⟨ki, by omega⟩ ⟨kj, by omega⟩
          have hfin : (⟨ki, by omega⟩ : Fin (2 * h')) = ⟨kj, by omega⟩ ↔
              (⟨ki + 2, hi⟩ : Fin (2 * (h' + 1))) = ⟨kj + 2, hj⟩ := by
            simp only [Fin.ext_iff]; omega
          rw [hu_rest, hu_rest]
          simpa only [restrict_apply, LinearMap.domRestrict_apply, hfin] using hsub
      refine ⟨u, hu_orth, ?_⟩
      have hW_map : W ⊓ V' = W'.map V'.subtype := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm V', inf_right_idem]
      have hmap_span : W'.map V'.subtype =
          Submodule.span K (Set.range fun k : Fin h' ↦
            u ⟨2 * k.succ.val, by omega⟩ + u ⟨2 * k.succ.val + 1, by omega⟩) := by
        rw [hW'span, Submodule.map_span, ← Set.range_comp]
        refine congrArg (Submodule.span K) (congrArg Set.range (funext fun k ↦ ?_))
        have h1 : 2 * k.succ.val = 2 * k.val + 2 := by simp [Fin.val_succ]; omega
        have h2 : 2 * k.succ.val + 1 = (2 * k.val + 1) + 2 := by simp [Fin.val_succ]; omega
        have h01 : u ⟨2 * k.succ.val, by omega⟩ = (u' ⟨2 * k.val, by omega⟩ : V) := by
          have : (⟨2 * k.succ.val, by omega⟩ : Fin (2 * (h' + 1))) = ⟨2 * k.val + 2, by omega⟩ := by
            ext; exact h1
          rw [this, hu_rest]
        have h02 : u ⟨2 * k.succ.val + 1, by omega⟩ = (u' ⟨2 * k.val + 1, by omega⟩ : V) := by
          have : (⟨2 * k.succ.val + 1, by omega⟩ : Fin (2 * (h' + 1))) =
              ⟨(2 * k.val + 1) + 2, by omega⟩ := by
            ext; exact h2
          rw [this, hu_rest]
        rw [h01, h02]
        rfl
      have h0 : u ⟨2 * (0 : Fin (h' + 1)).val, by omega⟩ = u₀ := rfl
      have h1 : u ⟨2 * (0 : Fin (h' + 1)).val + 1, by omega⟩ = u₁ := hu1 (by omega)
      have hkf : K ∙ f = Submodule.span K
          {u ⟨2 * (0 : Fin (h' + 1)).val, by omega⟩ +
            u ⟨2 * (0 : Fin (h' + 1)).val + 1, by omega⟩} := by
        rw [h0, h1, hsum]
      rw [hW_split, hW_map, hmap_span, hkf, ← Submodule.span_union]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨k.succ, rfl⟩
      · rintro ⟨k, rfl⟩
        induction k using Fin.cases with
        | zero => exact Or.inl rfl
        | succ k' => exact Or.inr ⟨k', rfl⟩

/-- **Unconditional partial orthonormal embedding of totally isotropic subspaces.** Over a field
`K` of characteristic `2` where every element is a square, for any finite-dimensional nondegenerate
symmetric non-alternating bilinear space `(V, B)` and any totally isotropic subspace `W ≤ V` of
dimension `h := Module.finrank K W`, there exists a linearly independent orthonormal family
`u : Fin (2 * h) → V` (`B (u i) (u j) = if i = j then 1 else 0`) spanning `W` via its pairwise
sums `u (2 * k) + u (2 * k + 1)`. -/
theorem IsSymm.exists_orthonormal_pair_spanning_isotropic [FiniteDimensional K V]
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hnalt : ¬ B.IsAlt) (hsq : ∀ a : K, IsSquare a)
    {W : Submodule K V} (hW : W ≤ B.orthogonal W) :
    ∃ u : Fin (2 * Module.finrank K W) → V,
      LinearIndependent K u ∧
      (∀ i j, B (u i) (u j) = if i = j then 1 else 0) ∧
      W = Submodule.span K (Set.range fun k : Fin (Module.finrank K W) ↦
        u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩) := by
  obtain ⟨u, hu, hWspan⟩ := exists_orthonormal_pair_spanning_isotropic_aux
    (Module.finrank K W) V B hB hnd hnalt hsq W hW rfl
  exact ⟨u, linearIndependent_of_orthonormal hu, hu, hWspan⟩

private lemma orthonormal_subspace_facts [FiniteDimensional K V]
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hsq : ∀ a : K, IsSquare a)
    {h : ℕ} {u : Fin (2 * h) → V}
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0) :
    let U := Submodule.span K (Set.range u)
    let W := Submodule.span K (Set.range fun k : Fin h ↦
      u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩)
    (B.restrict U).Nondegenerate ∧ IsCompl U (B.orthogonal U) ∧
      (B.restrict (B.orthogonal U)).Nondegenerate ∧
      Module.finrank K U = 2 * h ∧
      Module.finrank K (B.orthogonal U) = Module.finrank K V - 2 * h ∧
      (hB.charVector hnd hsq ∈ U ↔ hB.charVector hnd hsq ∈ W) ∧
      ((B.restrict (B.orthogonal U)).IsAlt ↔ hB.charVector hnd hsq ∈ W) := by
  intro U W
  have hli : LinearIndependent K u := linearIndependent_of_orthonormal hu
  let bU : Basis (Fin (2 * h)) K U := Basis.span hli
  have hbU : ∀ i, (bU i : V) = u i := fun i ↦ Basis.coe_span_apply hli i
  have hM : (B.restrict U).toMatrix bU = 1 := by
    ext i j
    simp only [toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply, hbU, hu,
      Matrix.one_apply]
  have hUnd : (B.restrict U).Nondegenerate :=
    (nondegenerate_iff_det_ne_zero bU).mpr (by rw [hM, Matrix.det_one]; exact one_ne_zero)
  have hcompl : IsCompl U (B.orthogonal U) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hUnd
  have hOthnd : (B.restrict (B.orthogonal U)).Nondegenerate :=
    B.nondegenerate_restrict_orthogonal_of_sup_eq_top hB.isRefl hnd.2 hcompl.sup_eq_top
  have hUdim : Module.finrank K U = 2 * h := by
    rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
  have hOthdim : Module.finrank K (B.orthogonal U) = Module.finrank K V - 2 * h := by
    have h1 := B.finrank_orthogonal hnd U
    omega
  have hWU : W ≤ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact U.add_mem (Submodule.subset_span ⟨⟨2 * k.val, by omega⟩, rfl⟩)
      (Submodule.subset_span ⟨⟨2 * k.val + 1, by omega⟩, rfl⟩)
  have hchar_iff : hB.charVector hnd hsq ∈ U ↔ hB.charVector hnd hsq ∈ W := by
    refine ⟨fun hwU ↦ ?_, fun hwW ↦ hWU hwW⟩
    set w := hB.charVector hnd hsq
    let wU : U := ⟨w, hwU⟩
    have hwU_eq : wU = ∑ i : Fin (2 * h), bU i := by
      apply bU.repr.injective
      ext i
      have hcoord : bU.repr wU i = B (bU i) w := by
        calc bU.repr wU i
            = (B.restrict U) (bU i) wU := by
              conv_rhs => rw [← bU.sum_repr wU]
              simp only [map_sum, map_smul, smul_eq_mul, restrict_apply,
                LinearMap.domRestrict_apply, hbU, hu]
              rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
              simp
          _ = B (bU i) w := rfl
      have hsum_i :
          (∑ x : Fin (2 * h), bU.repr (bU x)) i = ∑ x : Fin (2 * h), bU.repr (bU x) i := by
        change (FunLike.evalAddMonoidHom _ i) (∑ x : Fin (2 * h), bU.repr (bU x)) = _
        rw [map_sum]
        rfl
      rw [map_sum, hsum_i]
      simp only [Basis.repr_self, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hcoord, hbU, hB.eq (u i) w]
      apply sq_inj_charTwo.mp
      rw [← hB.charVector_spec hnd hsq (u i), hu i i, ite_eq_left rfl, one_pow]
    have hw_sum : w = ∑ i : Fin (2 * h), u i := by
      have := congrArg Subtype.val hwU_eq
      simpa only [wU, Submodule.coe_sum, hbU] using this
    have hsum_pairs : (∑ i : Fin (2 * h), u i) =
        ∑ k : Fin h, (u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩) := by
      rw [← Equiv.sum_comp (Matrix.finSumEquivTwoMul h), Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      rfl
    rw [hw_sum, hsum_pairs]
    exact Submodule.sum_mem W fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩
  have halt_iff : (B.restrict (B.orthogonal U)).IsAlt ↔ hB.charVector hnd hsq ∈ W := by
    rw [← hchar_iff]
    constructor
    · intro hAlt
      have hw_orth : hB.charVector hnd hsq ∈ B.orthogonal (B.orthogonal U) :=
        mem_orthogonal_iff.mpr fun z hz ↦
          hB.isRefl.eq_zero ((hB.apply_self_eq_zero_iff_apply_charVector_eq_zero hnd hsq z).mp
            (hAlt ⟨z, hz⟩))
      rwa [orthogonal_orthogonal hnd hB.isRefl U] at hw_orth
    · intro hwU ⟨z, hz⟩
      rw [restrict_apply, LinearMap.domRestrict_apply]
      change B z z = 0
      rw [hB.apply_self_eq_zero_iff_apply_charVector_eq_zero hnd hsq]
      exact mem_orthogonal_iff.mp hz _ hwU
  exact ⟨hUnd, hcompl, hOthnd, hUdim, hOthdim, hchar_iff, halt_iff⟩

/-- **Alternating orthogonal complement obstruction.** Given an orthonormal family
`u : Fin (2 * h) → V` whose pairwise sums `u (2 * k) + u (2 * k + 1)` span `W`, whenever
`hB.charVector hnd hsq ∈ W` and `2 * h < Module.finrank K V`, the restriction of `B` to
`B.orthogonal (Submodule.span K (Set.range u))` is nondegenerate and alternating of positive even
dimension `Module.finrank K V - 2 * h` (hence admits no orthonormal basis). -/
theorem IsSymm.isAlt_and_even_finrank_orthogonal_of_charVector_mem [FiniteDimensional K V]
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hsq : ∀ a : K, IsSquare a)
    {W : Submodule K V} (u : Fin (2 * Module.finrank K W) → V)
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0)
    (hWspan : W = Submodule.span K (Set.range fun k : Fin (Module.finrank K W) ↦
      u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩))
    (hwW : hB.charVector hnd hsq ∈ W) (hlt : 2 * Module.finrank K W < Module.finrank K V) :
    let U := Submodule.span K (Set.range u)
    (B.restrict (B.orthogonal U)).IsAlt ∧
      (B.restrict (B.orthogonal U)).Nondegenerate ∧
      Module.finrank K (B.orthogonal U) = Module.finrank K V - 2 * Module.finrank K W ∧
      0 < Module.finrank K (B.orthogonal U) ∧
      Even (Module.finrank K V - 2 * Module.finrank K W) := by
  have ⟨_, _, hOthnd, _, hOthdim, _, halt_iff⟩ :=
    orthonormal_subspace_facts hB hnd hsq hu
  rw [← hWspan] at halt_iff
  have hAlt : (B.restrict (B.orthogonal (Submodule.span K (Set.range u)))).IsAlt :=
    halt_iff.mpr hwW
  have hpos : 0 < Module.finrank K (B.orthogonal (Submodule.span K (Set.range u))) := by
    rw [hOthdim]; omega
  have heven : Even (Module.finrank K V - 2 * Module.finrank K W) := by
    rw [← hOthdim]
    exact hAlt.even_finrank hOthnd
  exact ⟨hAlt, hOthnd, hOthdim, hpos, heven⟩

private lemma exists_orthonormal_basis_extending_of_orthonormal [FiniteDimensional K V]
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hsq : ∀ a : K, IsSquare a)
    {W : Submodule K V} (u : Fin (2 * Module.finrank K W) → V)
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else 0)
    (hWspan : W = Submodule.span K (Set.range fun k : Fin (Module.finrank K W) ↦
      u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩))
    (hcrit : hB.charVector hnd hsq ∉ W ∨ 2 * Module.finrank K W = Module.finrank K V) :
    ∃ e : Basis (Fin (Module.finrank K V)) K V,
      B.toMatrix e = 1 ∧
      W = Submodule.span K (Set.range fun k : Fin (Module.finrank K W) ↦
        e ⟨2 * k.val, lt_of_lt_of_le (b := 2 * Module.finrank K W)
          (by have := k.isLt; omega)
          (by simpa [Fintype.card_fin] using
            (linearIndependent_of_orthonormal hu).fintype_card_le_finrank)⟩ +
        e ⟨2 * k.val + 1, lt_of_lt_of_le (b := 2 * Module.finrank K W)
          (by have := k.isLt; omega)
          (by simpa [Fintype.card_fin] using
            (linearIndependent_of_orthonormal hu).fintype_card_le_finrank)⟩) := by
  have ⟨_, hcompl, hOthnd, hUdim, hOthdim, _, halt_iff⟩ :=
    orthonormal_subspace_facts hB hnd hsq hu
  rw [← hWspan] at halt_iff
  let h := Module.finrank K W
  let U := Submodule.span K (Set.range u)
  have hle : 2 * h ≤ Module.finrank K V := by rw [← hUdim]; exact Submodule.finrank_le U
  by_cases heq : 2 * h = Module.finrank K V
  · have htop : Submodule.span K (Set.range u) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hUdim, heq])
    let e : Basis (Fin (Module.finrank K V)) K V :=
      (Basis.mk (linearIndependent_of_orthonormal hu) htop.ge).reindex (finCongr heq)
    have he_apply : ∀ i : Fin (2 * h), e ⟨i.val, by omega⟩ = u i := fun i ↦ by
      have hidx : (finCongr heq).symm ⟨i.val, by omega⟩ = i := by ext; rfl
      dsimp only [e]
      rw [Basis.reindex_apply, hidx, Basis.coe_mk]
    refine ⟨e, ?_, ?_⟩
    · ext i j
      have hi : e i = u ⟨i.val, by omega⟩ := by
        simpa [Fin.ext_iff] using he_apply ⟨i.val, by omega⟩
      have hj : e j = u ⟨j.val, by omega⟩ := by
        simpa [Fin.ext_iff] using he_apply ⟨j.val, by omega⟩
      have hij : (⟨i.val, by omega⟩ : Fin (2 * h)) = ⟨j.val, by omega⟩ ↔ i = j := by
        simp [Fin.ext_iff]
      simp [toMatrix_apply, hi, hj, hu, hij, Matrix.one_apply]
    · refine Eq.trans hWspan ?_
      congr 1; ext x
      simp only [Set.mem_range]
      refine exists_congr fun k ↦ ?_
      rw [he_apply ⟨2 * k.val, by omega⟩, he_apply ⟨2 * k.val + 1, by omega⟩]
  · have hnotW : hB.charVector hnd hsq ∉ W := hcrit.resolve_right heq
    have hOth_nalt : ¬ (B.restrict (B.orthogonal U)).IsAlt := fun hA ↦ hnotW (halt_iff.mp hA)
    obtain ⟨c, hc⟩ := (hB.restrict (B.orthogonal U)).exists_basis_toMatrix_eq_one hsq hOthnd
      fun hA ↦ (hOth_nalt hA).elim
    let hli := linearIndependent_of_orthonormal hu
    let bU : Basis (Fin (2 * h)) K U := Basis.span hli
    have hbU : ∀ i, (bU i : V) = u i := fun i ↦ Basis.coe_span_apply hli i
    let pEquiv := U.prodEquivOfIsCompl (B.orthogonal U) hcompl
    have hsum_dim : 2 * h + Module.finrank K (B.orthogonal U) = Module.finrank K V := by
      rw [hOthdim]; omega
    let idxEquiv : Fin (2 * h) ⊕ Fin (Module.finrank K (B.orthogonal U)) ≃
        Fin (Module.finrank K V) :=
      finSumFinEquiv.trans (finCongr hsum_dim)
    let e : Basis (Fin (Module.finrank K V)) K V := ((bU.prod c).map pEquiv).reindex idxEquiv
    have he_inl : ∀ i : Fin (2 * h), e ⟨i.val, by omega⟩ = u i := fun i ↦ by
      have hidx : idxEquiv.symm ⟨i.val, by omega⟩ = Sum.inl i := by
        apply idxEquiv.injective
        simp [idxEquiv, Fin.ext_iff]
      simp only [e, Basis.reindex_apply, hidx, Basis.map_apply, pEquiv,
        Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd,
        ZeroMemClass.coe_zero, add_zero, hbU]
    have he_M : B.toMatrix e = 1 := by
      ext i j
      rw [toMatrix_apply, Matrix.one_apply]
      obtain ⟨si | si, hsi⟩ := idxEquiv.surjective i <;>
        obtain ⟨sj | sj, hsj⟩ := idxEquiv.surjective j <;>
        subst hsi hsj
      · have hij : idxEquiv (Sum.inl si) = idxEquiv (Sum.inl sj) ↔ si = sj :=
          idxEquiv.injective.eq_iff.trans Sum.inl.inj_iff
        simp only [e, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, pEquiv,
          Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd,
          ZeroMemClass.coe_zero, add_zero, hbU, hu, hij]
      · have hij : idxEquiv (Sum.inl si) ≠ idxEquiv (Sum.inr sj) :=
          idxEquiv.injective.ne (by simp)
        have h0 : B (u si) (c sj : V) = 0 :=
          mem_orthogonal_iff.mp (c sj).property (u si) (Submodule.subset_span ⟨si, rfl⟩)
        simp only [e, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, pEquiv,
          Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd,
          Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, ZeroMemClass.coe_zero, add_zero,
          zero_add, hbU, h0, hij, ↓reduceIte]
      · have hij : idxEquiv (Sum.inr si) ≠ idxEquiv (Sum.inl sj) :=
          idxEquiv.injective.ne (by simp)
        have h0 : B (c si : V) (u sj) = 0 :=
          hB.isRefl.eq_zero
            (mem_orthogonal_iff.mp (c si).property (u sj) (Submodule.subset_span ⟨sj, rfl⟩))
        simp only [e, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, pEquiv,
          Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd,
          Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, ZeroMemClass.coe_zero, add_zero,
          zero_add, hbU, h0, hij, ↓reduceIte]
      · have hij : idxEquiv (Sum.inr si) = idxEquiv (Sum.inr sj) ↔ si = sj :=
          idxEquiv.injective.eq_iff.trans Sum.inr.inj_iff
        have hcc : B (c si : V) (c sj : V) = if si = sj then 1 else 0 := by
          have h := congrArg (fun M ↦ M si sj) hc
          simpa [toMatrix_apply, Matrix.one_apply] using h
        simp only [e, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, pEquiv,
          Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd,
          ZeroMemClass.coe_zero, zero_add, hcc, hij]
    refine ⟨e, he_M, ?_⟩
    refine Eq.trans hWspan ?_
    congr 1; ext x
    simp only [Set.mem_range]
    refine exists_congr fun k ↦ ?_
    rw [he_inl ⟨2 * k.val, by omega⟩, he_inl ⟨2 * k.val + 1, by omega⟩]

/-- **Sharp global orthonormal extension criterion for totally isotropic subspaces in
characteristic `2`.** Over a field `K` of characteristic `2` where every element is a square, let
`(V, B)` be finite-dimensional, nondegenerate, symmetric, and non-alternating, and let `W ≤ V` be a
totally isotropic subspace of dimension `h := Module.finrank K W`. Then `V` admits an orthonormal
basis `(e_0, ..., e_{n-1})` such that `W = span {e_{2k} + e_{2k+1} : k < h}` if and only if
either `hB.charVector hnd hsq ∉ W` or `2 * h = Module.finrank K V`. -/
theorem IsSymm.exists_orthonormal_basis_extending_isotropic_iff [FiniteDimensional K V]
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hnalt : ¬ B.IsAlt) (hsq : ∀ a : K, IsSquare a)
    {W : Submodule K V} (hW : W ≤ B.orthogonal W) :
    (∃ e : Basis (Fin (Module.finrank K V)) K V,
      B.toMatrix e = 1 ∧
      W = Submodule.span K (Set.range fun k : Fin (Module.finrank K W) ↦
        e ⟨2 * k.val, lt_of_lt_of_le (b := 2 * Module.finrank K W) (by have := k.isLt; omega)
          (two_mul_finrank_le_finrank_of_le_orthogonal hnd hW)⟩ +
        e ⟨2 * k.val + 1, lt_of_lt_of_le (b := 2 * Module.finrank K W) (by have := k.isLt; omega)
          (two_mul_finrank_le_finrank_of_le_orthogonal hnd hW)⟩)) ↔
      hB.charVector hnd hsq ∉ W ∨ 2 * Module.finrank K W = Module.finrank K V := by
  have hle : 2 * Module.finrank K W ≤ Module.finrank K V :=
    two_mul_finrank_le_finrank_of_le_orthogonal hnd hW
  constructor
  · rintro ⟨e, heM, hWspan⟩
    by_cases hwW : hB.charVector hnd hsq ∈ W
    · right
      have hw_sum : hB.charVector hnd hsq = ∑ i : Fin (Module.finrank K V), e i :=
        hB.charVector_eq_sum_of_toMatrix_eq_one hnd hsq e heM
      have hzero_tail : ∀ z ∈ W, ∀ j : Fin (Module.finrank K V),
          2 * Module.finrank K W ≤ j.val → e.repr z j = 0 := by
        intro z hz j hj
        rw [hWspan] at hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨k, rfl⟩ := hy
          have hk0 : (⟨2 * k.val, lt_of_lt_of_le (b := 2 * Module.finrank K W)
              (by have := k.isLt; omega) hle⟩ : Fin (Module.finrank K V)) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := k.isLt; omega
          have hk1 : (⟨2 * k.val + 1, lt_of_lt_of_le (b := 2 * Module.finrank K W)
              (by have := k.isLt; omega) hle⟩ : Fin (Module.finrank K V)) ≠ j := by
            intro h; have := congrArg Fin.val h; dsimp at this; have := k.isLt; omega
          simp [map_add, Basis.repr_self, hk0, hk1]
        | zero => simp
        | add a b _ _ ha hb => simp [map_add, ha, hb]
        | smul c a _ ha => simp [map_smul, ha]
      by_contra hne
      let j : Fin (Module.finrank K V) := ⟨2 * Module.finrank K W, by omega⟩
      have hj0 : e.repr (hB.charVector hnd hsq) j = 0 := hzero_tail _ hwW j le_rfl
      have hj1 : e.repr (hB.charVector hnd hsq) j = 1 := by
        rw [hw_sum]
        change e.coord j (∑ i : Fin (Module.finrank K V), e i) = 1
        rw [map_sum]
        simp [Basis.coord_apply, Basis.repr_self]
      exact one_ne_zero (hj1.symm.trans hj0)
    · exact Or.inl hwW
  · intro hcrit
    obtain ⟨u, _, hu, hWspan⟩ :=
      hB.exists_orthonormal_pair_spanning_isotropic hnd hnalt hsq hW
    obtain ⟨e, heM, hespan⟩ :=
      exists_orthonormal_basis_extending_of_orthonormal hB hnd hsq u hu hWspan hcrit
    refine ⟨e, heM, ?_⟩
    convert hespan

end IsotropicOrthonormalExtension

/-! ### Part 5: Explicit `ZMod 2` counterexample and positive witness on `Fin 4 → ZMod 2` -/

section ZModTwoWitnesses

/-- The standard dot-product form `charTwoDotForm` on `Fin 4 → ZMod 2` is not alternating. -/
theorem not_isAlt_charTwoDotForm : ¬ charTwoDotForm.IsAlt := by
  intro hAlt
  have h1 := hAlt (Pi.single 0 1)
  simp only [charTwoDotForm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
  exact one_ne_zero h1

/-- Over `ZMod 2`, the Frobenius characteristic vector of `charTwoDotForm` on `Fin 4 → ZMod 2`
equals `charTwoIsotropicVec₂ = ![1, 1, 1, 1]`. -/
theorem charVector_charTwoDotForm :
    isSymm_charTwoDotForm.charVector nondegenerate_charTwoDotForm
      (fun a ↦ isSquare_of_charTwo' a) = charTwoIsotropicVec₂ := by
  symm
  refine isSymm_charTwoDotForm.charVector_eq nondegenerate_charTwoDotForm _ fun x ↦ ?_
  rw [charTwoDotForm_self_eq_pair_vec₂ x, isSymm_charTwoDotForm.eq x charTwoIsotropicVec₂]
  have hsq2 : ∀ a : ZMod 2, a = a ^ 2 := by decide
  exact hsq2 _

/-- **Characteristic-vector obstruction counterexample.** On `Fin 4 → ZMod 2` with
`charTwoDotForm`, the `1`-dimensional totally isotropic subspace
`W = span {![1, 1, 1, 1]}` contains the characteristic vector (`charVector ∈ W`) and satisfies
`2 * dim W = 2 < 4`, so:
1. `W` admits a `2`-element orthonormal family spanning it via `u 0 + u 1`;
2. its orthogonal complement is `2`-dimensional and alternating (never orthonormalizable); and
3. `W` admits **no** global extension to an orthonormal basis `(e₀, e₁, e₂, e₃)` of
   `Fin 4 → ZMod 2` with `W = span {e₀ + e₁}`. -/
theorem not_exists_orthonormal_basis_extending_charTwoIsotropicVec₂ :
    let W := Submodule.span (ZMod 2) {charTwoIsotropicVec₂}
    W ≤ charTwoDotForm.orthogonal W ∧
      Module.finrank (ZMod 2) W = 1 ∧
      isSymm_charTwoDotForm.charVector nondegenerate_charTwoDotForm
        (fun a ↦ isSquare_of_charTwo' a) ∈ W ∧
      (∃ u : Fin (2 * Module.finrank (ZMod 2) W) → (Fin 4 → ZMod 2),
        LinearIndependent (ZMod 2) u ∧
        (∀ i j, charTwoDotForm (u i) (u j) = if i = j then 1 else 0) ∧
        W = Submodule.span (ZMod 2) (Set.range fun k : Fin (Module.finrank (ZMod 2) W) ↦
          u ⟨2 * k.val, by omega⟩ + u ⟨2 * k.val + 1, by omega⟩)) ∧
      ¬ ∃ e : Basis (Fin (Module.finrank (ZMod 2) (Fin 4 → ZMod 2))) (ZMod 2) (Fin 4 → ZMod 2),
        charTwoDotForm.toMatrix e = 1 ∧
        W = Submodule.span (ZMod 2) (Set.range fun k : Fin (Module.finrank (ZMod 2) W) ↦
          e ⟨2 * k.val, by
              have hk : k.val < 1 :=
                (finrank_span_singleton (K := ZMod 2) charTwoIsotropicVec₂_ne_zero) ▸ k.isLt
              rw [Module.finrank_fin_fun]
              omega⟩ +
          e ⟨2 * k.val + 1, by
              have hk : k.val < 1 :=
                (finrank_span_singleton (K := ZMod 2) charTwoIsotropicVec₂_ne_zero) ▸ k.isLt
              rw [Module.finrank_fin_fun]
              omega⟩) := by
  intro W
  have hW : W ≤ charTwoDotForm.orthogonal W := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, charTwoDotForm_vec₂_self, mul_zero]
  have hdim : Module.finrank (ZMod 2) W = 1 := finrank_span_singleton charTwoIsotropicVec₂_ne_zero
  have hwW : isSymm_charTwoDotForm.charVector nondegenerate_charTwoDotForm
      (fun a ↦ isSquare_of_charTwo' a) ∈ W := by
    rw [charVector_charTwoDotForm]
    exact Submodule.mem_span_singleton_self _
  have hpart := isSymm_charTwoDotForm.exists_orthonormal_pair_spanning_isotropic
    nondegenerate_charTwoDotForm not_isAlt_charTwoDotForm (fun a ↦ isSquare_of_charTwo' a) hW
  have hnoext : ¬ ∃ e : Basis (Fin (Module.finrank (ZMod 2) (Fin 4 → ZMod 2))) (ZMod 2)
      (Fin 4 → ZMod 2), charTwoDotForm.toMatrix e = 1 ∧
      W = Submodule.span (ZMod 2) (Set.range fun k : Fin (Module.finrank (ZMod 2) W) ↦
        e ⟨2 * k.val, by have hk : k.val < 1 := hdim ▸ k.isLt; rw [Module.finrank_fin_fun]; omega⟩ +
        e ⟨2 * k.val + 1, by
            have hk : k.val < 1 := hdim ▸ k.isLt; rw [Module.finrank_fin_fun]; omega⟩) := by
    have hiff := isSymm_charTwoDotForm.exists_orthonormal_basis_extending_isotropic_iff
      nondegenerate_charTwoDotForm not_isAlt_charTwoDotForm (fun a ↦ isSquare_of_charTwo' a) hW
    intro hex
    have hcrit := hiff.mp (by
      obtain ⟨e, heM, hespan⟩ := hex
      refine ⟨e, heM, ?_⟩
      convert hespan)
    rcases hcrit with hnot | heq
    · exact hnot hwW
    · rw [hdim, Module.finrank_fin_fun] at heq; omega
  exact ⟨hW, hdim, hwW, hpart, hnoext⟩

/-- **Positive global orthonormal extension witness on `Fin 4 → ZMod 2`.** For the `1`-dimensional
totally isotropic subspace `W' = span {![1, 1, 0, 0]}` (not containing the characteristic vector
`![1, 1, 1, 1]`), `W'` extends to an orthonormal basis of `Fin 4 → ZMod 2`. -/
theorem exists_orthonormal_basis_extending_charTwoIsotropicVec₁ :
    let W' := Submodule.span (ZMod 2) {charTwoIsotropicVec₁}
    W' ≤ charTwoDotForm.orthogonal W' ∧
      Module.finrank (ZMod 2) W' = 1 ∧
      isSymm_charTwoDotForm.charVector nondegenerate_charTwoDotForm
        (fun a ↦ isSquare_of_charTwo' a) ∉ W' ∧
      ∃ e : Basis (Fin (Module.finrank (ZMod 2) (Fin 4 → ZMod 2))) (ZMod 2) (Fin 4 → ZMod 2),
        charTwoDotForm.toMatrix e = 1 ∧
        W' = Submodule.span (ZMod 2) (Set.range fun k : Fin (Module.finrank (ZMod 2) W') ↦
          e ⟨2 * k.val, by
              have hk : k.val < 1 :=
                (finrank_span_singleton (K := ZMod 2) charTwoIsotropicVec₁_ne_zero) ▸ k.isLt
              rw [Module.finrank_fin_fun]
              omega⟩ +
          e ⟨2 * k.val + 1, by
              have hk : k.val < 1 :=
                (finrank_span_singleton (K := ZMod 2) charTwoIsotropicVec₁_ne_zero) ▸ k.isLt
              rw [Module.finrank_fin_fun]
              omega⟩) := by
  intro W'
  have hW' : W' ≤ charTwoDotForm.orthogonal W' := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, charTwoDotForm_vec₁_self, mul_zero]
  have hdim : Module.finrank (ZMod 2) W' = 1 := finrank_span_singleton charTwoIsotropicVec₁_ne_zero
  have hw_not_W' : isSymm_charTwoDotForm.charVector nondegenerate_charTwoDotForm
      (fun a ↦ isSquare_of_charTwo' a) ∉ W' := by
    rw [charVector_charTwoDotForm]
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h2 : (c • charTwoIsotropicVec₁) 2 = charTwoIsotropicVec₂ 2 := congrFun hc 2
    simp only [Pi.smul_apply, smul_eq_mul, charTwoIsotropicVec₁_apply, charTwoIsotropicVec₂_apply,
      Fin.isValue] at h2
    fin_cases c <;> revert h2 <;> decide
  have hext := (isSymm_charTwoDotForm.exists_orthonormal_basis_extending_isotropic_iff
    nondegenerate_charTwoDotForm not_isAlt_charTwoDotForm (fun a ↦ isSquare_of_charTwo' a)
    hW').mpr (Or.inl hw_not_W')
  refine ⟨hW', hdim, hw_not_W', ?_⟩
  obtain ⟨e, heM, hespan⟩ := hext
  refine ⟨e, heM, ?_⟩
  convert hespan

end ZModTwoWitnesses

end LinearMap.BilinForm
