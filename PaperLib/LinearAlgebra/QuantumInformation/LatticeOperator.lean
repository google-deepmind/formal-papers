module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-!
# Multi-Site Lattice Matrix Operators, Product Bases, and Periodic Support Length

This module develops lattice operator algebra on a finite lattice of sites `ι` with single-site
configuration space `σ` over `Matrix.piKronecker` and `Matrix.subsystemLift` (from
`PaperLib.InformationTheory.QuantumEntropy.Multipartite`), together with product operator bases
and the intrinsic periodic support length functional on a cyclic ring `ZMod N` under standard Lean
axioms.

## Main declarations

- `QuantumInformation.piKronecker_transpose`, `QuantumInformation.piKronecker_eq_zero_of_eq_zero`,
  `QuantumInformation.piKronecker_update_zero`, `QuantumInformation.piKronecker_update_add`,
  `QuantumInformation.piKronecker_update_smul`: multilinearity, vanishing, and transpose
  extensions for `Matrix.piKronecker`.
- `QuantumInformation.subsystemLift_eq_piKronecker_update`,
  `QuantumInformation.subsystemLiftAlgHom`, `QuantumInformation.subsystemLift_commutator`,
  `QuantumInformation.commutator_subsystemLift_of_ne`, `QuantumInformation.bondOp`: single-site
  algebra homomorphisms, Lie commutator identities, and two-site bond operator embeddings built
  over `Matrix.subsystemLift` and `Matrix.piKronecker`.
- `QuantumInformation.translateOp`, `QuantumInformation.translateAlgEquiv`: cyclic lattice
  translation automorphisms on `ZMod N → σ`.
- `QuantumInformation.piKroneckerBasis`: the product `Module.Basis (ι → κ) R` of
  `Matrix (ι → σ) (ι → σ) R` induced by any single-site matrix basis `b`.
- `QuantumInformation.stringSupport`, `QuantumInformation.periodicArc`,
  `QuantumInformation.stringLen`, `QuantumInformation.opLen`: basis-string support, periodic
  contiguous arcs on `ZMod N`, intrinsic string support length, operator support length, and
  starting-site uniqueness theorems when `2 * l ≤ N`.

## References

* Shunsuke Sengoku, Haruki Watanabe, *Absence of nontrivial local conserved quantities in a
  class of $U(1)$-symmetric spin-1 chains*, arXiv:2608.17548 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace QuantumInformation

open scoped Matrix

section PiKronecker

/-- Transposition of a multi-site Kronecker product `Matrix.piKronecker` acts sitewise. -/
theorem piKronecker_transpose {ι R : Type*} {α : ι → Type*} [Fintype ι] [CommMonoid R]
    (f : ∀ i, Matrix (α i) (α i) R) :
    (Matrix.piKronecker f)ᵀ = Matrix.piKronecker fun i ↦ (f i)ᵀ := by
  ext x y
  simp [Matrix.transpose_apply]

/-- If any factor of `f` vanishes, `Matrix.piKronecker f` vanishes. -/
theorem piKronecker_eq_zero_of_eq_zero {ι R : Type*} {α : ι → Type*} [Fintype ι]
    [CommMonoidWithZero R] {f : ∀ i, Matrix (α i) (α i) R} (i : ι) (hi : f i = 0) :
    Matrix.piKronecker f = 0 := by
  ext x y
  simp only [Matrix.piKronecker_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Updating any site factor of `Matrix.piKronecker` with `0` yields the zero matrix. -/
theorem piKronecker_update_zero {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoidWithZero R] (f : ∀ i, Matrix (α i) (α i) R) (i : ι) :
    Matrix.piKronecker (Function.update f i 0) = 0 :=
  piKronecker_eq_zero_of_eq_zero i (Function.update_self i 0 f)

/-- Multi-site Kronecker products `Matrix.piKronecker` are additive in each site slot. -/
theorem piKronecker_update_add {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (f : ∀ i, Matrix (α i) (α i) R) (i : ι) (A B : Matrix (α i) (α i) R) :
    Matrix.piKronecker (Function.update f i (A + B)) =
      Matrix.piKronecker (Function.update f i A) + Matrix.piKronecker (Function.update f i B) := by
  ext x y
  simp only [Matrix.piKronecker_apply, Matrix.add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod :
      (∏ j ∈ Finset.univ.erase i, Function.update f i (A + B) j (x j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, f j (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprodA :
      (∏ j ∈ Finset.univ.erase i, Function.update f i A j (x j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, f j (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprodB :
      (∏ j ∈ Finset.univ.erase i, Function.update f i B j (x j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, f j (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, hprodA, hprodB, Function.update_self, Function.update_self, Function.update_self,
    Matrix.add_apply, add_mul]

/-- Multi-site Kronecker products `Matrix.piKronecker` are scalar-linear in each site slot. -/
theorem piKronecker_update_smul {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (f : ∀ i, Matrix (α i) (α i) R) (i : ι) (c : R)
    (A : Matrix (α i) (α i) R) :
    Matrix.piKronecker (Function.update f i (c • A)) =
      c • Matrix.piKronecker (Function.update f i A) := by
  ext x y
  simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hprod1 :
      (∏ j ∈ Finset.univ.erase i, Function.update f i (c • A) j (x j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, f j (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod2 :
      (∏ j ∈ Finset.univ.erase i, Function.update f i A j (x j) (y j)) =
        ∏ j ∈ Finset.univ.erase i, f j (x j) (y j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod1, hprod2, Function.update_self, Function.update_self, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

end PiKronecker

section SubsystemLiftAndBond

/-- Identification of single-site lift `Matrix.subsystemLift i A` as the `Matrix.piKronecker`
product updating the identity family at site `i` to `A`. -/
theorem subsystemLift_eq_piKronecker_update {ι R : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)] [CommMonoidWithZero R]
    (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun j ↦ (1 : Matrix (α j) (α j) R)) i A) := by
  ext x y
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  split_ifs with hxy
  · rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hji
      rw [Function.update_of_ne hji, hxy j hji, Matrix.one_apply_eq]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · push Not at hxy
    obtain ⟨j, hji, hne⟩ := hxy
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hne]

/-- Bundled `R`-algebra homomorphism embedding single-site matrices at site `i` via
`Matrix.subsystemLift`. -/
def subsystemLiftAlgHom {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι) :
    Matrix (α i) (α i) R →ₐ[R] Matrix (∀ j, α j) (∀ j, α j) R where
  toFun := Matrix.subsystemLift i
  map_one' := Matrix.subsystemLift_one i
  map_mul' := Matrix.subsystemLift_mul i
  map_zero' := Matrix.subsystemLift_zero i
  map_add' := Matrix.subsystemLift_add i
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.subsystemLift_smul, Matrix.subsystemLift_one]

@[simp]
theorem subsystemLiftAlgHom_apply {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    subsystemLiftAlgHom i A = Matrix.subsystemLift i A := by rfl

theorem subsystemLift_commutator {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommRing R]
    (i : ι) (A B : Matrix (α i) (α i) R) :
    ⁅Matrix.subsystemLift i A, Matrix.subsystemLift i B⁆ = Matrix.subsystemLift i ⁅A, B⁆ := by
  simp only [Ring.lie_def, ← Matrix.subsystemLift_mul, Matrix.subsystemLift_sub]

theorem commutator_subsystemLift_of_ne {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommRing R] {i j : ι}
    (hij : i ≠ j) (A : Matrix (α i) (α i) R) (B : Matrix (α j) (α j) R) :
    ⁅Matrix.subsystemLift i A, Matrix.subsystemLift j B⁆ = 0 := by
  rw [Ring.lie_def, (Matrix.commute_subsystemLift_of_ne hij A B).eq, sub_self]

/-- Two-site operator placing `A` at site `i` and `B` at site `j` on a uniform lattice `ι → σ`. -/
def bondOp {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (i j : ι) (A B : Matrix σ σ R) : Matrix (ι → σ) (ι → σ) R :=
  Matrix.subsystemLift i A * Matrix.subsystemLift j B

theorem bondOp_def {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (i j : ι) (A B : Matrix σ σ R) :
    bondOp i j A B = Matrix.subsystemLift i A * Matrix.subsystemLift j B := by rfl

@[simp]
theorem bondOp_conjTranspose {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [CommSemiring R] [StarRing R] {i j : ι} (hij : i ≠ j)
    (A B : Matrix σ σ R) :
    (bondOp i j A B)ᴴ = bondOp i j Aᴴ Bᴴ := by
  rw [bondOp_def, bondOp_def, Matrix.conjTranspose_mul, ← Matrix.subsystemLift_conjTranspose,
    ← Matrix.subsystemLift_conjTranspose,
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hij.symm Bᴴ Aᴴ).eq]

/-- Bond operators on disjoint pairs of sites commute. -/
theorem commutator_bondOp_of_disjoint {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [CommRing R] {i j k l : ι}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (A B C D : Matrix σ σ R) :
    ⁅bondOp i j A B, bondOp k l C D⁆ = 0 := by
  have hc : Commute
      (Matrix.subsystemLift (α := fun _ ↦ σ) i A * Matrix.subsystemLift j B)
      (Matrix.subsystemLift (α := fun _ ↦ σ) k C * Matrix.subsystemLift l D) :=
    ((Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hik A C).mul_right
        (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hil A D)).mul_left
      ((Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hjk B C).mul_right
        (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hjl B D))
  rw [bondOp_def, bondOp_def, Ring.lie_def, hc.eq, sub_self]

/-- Commutator of two bond operators overlapping only at the middle site `j` (`(i, j)` with
`(j, k)`). -/
theorem commutator_bondOp_right_overlap {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [CommRing R] {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (A B C D : Matrix σ σ R) :
    ⁅bondOp i j A B, bondOp j k C D⁆ =
      Matrix.subsystemLift i A * Matrix.subsystemLift j ⁅B, C⁆ * Matrix.subsystemLift k D := by
  rw [bondOp_def, bondOp_def, Ring.lie_def, ← subsystemLift_commutator (α := fun _ ↦ σ)]
  let S : ι → Matrix σ σ R → Matrix (ι → σ) (ι → σ) R := Matrix.subsystemLift
  change (S i A * S j B) * (S j C * S k D) - (S j C * S k D) * (S i A * S j B) =
    S i A * (S j B * S j C - S j C * S j B) * S k D
  rw [mul_sub, sub_mul]
  congr 1
  · simp [mul_assoc]
  · calc
      S j C * S k D * (S i A * S j B)
        = S j C * (S k D * S i A) * S j B := by simp [mul_assoc]
      _ = S j C * (S i A * S k D) * S j B := by
          rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hik.symm D A).eq]
      _ = (S j C * S i A) * (S k D * S j B) := by simp [mul_assoc]
      _ = (S i A * S j C) * (S j B * S k D) := by
          rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hij.symm C A).eq,
            (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hjk.symm D B).eq]
      _ = S i A * (S j C * S j B) * S k D := by simp [mul_assoc]

/-- Commutator of two bond operators overlapping at the left site (`(j, k)` with `(i, j)`). -/
theorem commutator_bondOp_left_overlap {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [CommRing R] {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (A B C D : Matrix σ σ R) :
    ⁅bondOp j k C D, bondOp i j A B⁆ =
      -(Matrix.subsystemLift i A * Matrix.subsystemLift j ⁅B, C⁆ * Matrix.subsystemLift k D) := by
  rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, commutator_bondOp_right_overlap hij hjk hik]

/-- Double-overlap commutator identity on a single bond `(i, j)`:
`2 [A ⊗ B, C ⊗ D] = [A, C] ⊗ {B, D} + {A, C} ⊗ [B, D]`. -/
theorem two_smul_commutator_bondOp_same {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
    [DecidableEq σ] [CommRing R] {i j : ι} (hij : i ≠ j) (A B C D : Matrix σ σ R) :
    (2 : R) • ⁅bondOp i j A B, bondOp i j C D⁆ =
      bondOp i j ⁅A, C⁆ (B * D + D * B) + bondOp i j (A * C + C * A) ⁅B, D⁆ := by
  let S : ι → Matrix σ σ R → Matrix (ι → σ) (ι → σ) R := Matrix.subsystemLift
  have h1 : bondOp i j A B * bondOp i j C D = bondOp i j (A * C) (B * D) := by
    rw [bondOp_def, bondOp_def, bondOp_def, Matrix.subsystemLift_mul, Matrix.subsystemLift_mul]
    change S i A * S j B * (S i C * S j D) = S i A * S i C * (S j B * S j D)
    calc
      S i A * S j B * (S i C * S j D)
        = S i A * (S j B * S i C) * S j D := by simp [mul_assoc]
      _ = S i A * (S i C * S j B) * S j D := by
          rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hij.symm B C).eq]
      _ = S i A * S i C * (S j B * S j D) := by simp [mul_assoc]
  have h2 : bondOp i j C D * bondOp i j A B = bondOp i j (C * A) (D * B) := by
    rw [bondOp_def, bondOp_def, bondOp_def, Matrix.subsystemLift_mul, Matrix.subsystemLift_mul]
    change S i C * S j D * (S i A * S j B) = S i C * S i A * (S j D * S j B)
    calc
      S i C * S j D * (S i A * S j B)
        = S i C * (S j D * S i A) * S j B := by simp [mul_assoc]
      _ = S i C * (S i A * S j D) * S j B := by
          rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ σ) hij.symm D A).eq]
      _ = S i C * S i A * (S j D * S j B) := by simp [mul_assoc]
  rw [Ring.lie_def, h1, h2]
  simp only [bondOp_def, Ring.lie_def, Matrix.subsystemLift_add, Matrix.subsystemLift_sub, two_smul]
  noncomm_ring

end SubsystemLiftAndBond

section Translation

/-- Cyclic lattice translation of an `N`-site operator by `r : ZMod N`, sending
`Matrix.subsystemLift i A` to `Matrix.subsystemLift (i + r) A`. -/
def translateOp {N : ℕ} {σ R : Type*} (r : ZMod N)
    (M : Matrix (ZMod N → σ) (ZMod N → σ) R) : Matrix (ZMod N → σ) (ZMod N → σ) R :=
  M.submatrix (fun x j ↦ x (j + r)) (fun y j ↦ y (j + r))

theorem translateOp_def {N : ℕ} {σ R : Type*} (r : ZMod N)
    (M : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    translateOp r M = M.submatrix (fun x j ↦ x (j + r)) (fun y j ↦ y (j + r)) := by rfl

/-- Bundled `R`-algebra automorphism of `Matrix (ZMod N → σ) (ZMod N → σ) R` induced by cyclic
lattice translation by `r : ZMod N`. -/
def translateAlgEquiv (N : ℕ) [NeZero N] {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (r : ZMod N) :
    Matrix (ZMod N → σ) (ZMod N → σ) R ≃ₐ[R] Matrix (ZMod N → σ) (ZMod N → σ) R :=
  Matrix.reindexAlgEquiv R R
    { toFun := fun x j ↦ x (j - r)
      invFun := fun x j ↦ x (j + r)
      left_inv := fun x ↦ by funext j; simp
      right_inv := fun x ↦ by funext j; simp }

@[simp]
theorem translateAlgEquiv_apply (N : ℕ) [NeZero N] {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (r : ZMod N) (M : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    translateAlgEquiv N r M = translateOp r M := by rfl

theorem translateOp_piKronecker {N : ℕ} [NeZero N] {σ R : Type*} [CommMonoid R]
    (r : ZMod N) (f : ZMod N → Matrix σ σ R) :
    translateOp r (Matrix.piKronecker f) = Matrix.piKronecker (fun j ↦ f (j - r)) := by
  ext x y
  simp only [translateOp_def, Matrix.submatrix_apply, Matrix.piKronecker_apply]
  exact Fintype.prod_equiv (Equiv.addRight r)
    (fun j ↦ f j (x (j + r)) (y (j + r)))
    (fun k ↦ f (k - r) (x k) (y k))
    (fun j ↦ by simp)

@[simp]
theorem translateOp_subsystemLift {N : ℕ} [NeZero N] {σ R : Type*} [DecidableEq σ]
    [CommMonoidWithZero R] (r i : ZMod N) (A : Matrix σ σ R) :
    translateOp r (Matrix.subsystemLift (α := fun _ ↦ σ) i A) =
      Matrix.subsystemLift (α := fun _ ↦ σ) (i + r) A := by
  rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    translateOp_piKronecker]
  congr 1
  funext j
  by_cases hj : j = i + r
  · subst hj
    simp
  · have hj' : j - r ≠ i := fun h ↦ hj (eq_add_of_sub_eq h)
    simp [hj, hj']

@[simp]
theorem translateOp_bondOp {N : ℕ} [NeZero N] {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] (r i j : ZMod N) (A B : Matrix σ σ R) :
    translateOp r (bondOp i j A B) = bondOp (i + r) (j + r) A B := by
  rw [bondOp_def, bondOp_def, ← translateAlgEquiv_apply N, map_mul, translateAlgEquiv_apply,
    translateAlgEquiv_apply, translateOp_subsystemLift, translateOp_subsystemLift]

end Translation

section ProductBasis

private lemma matrix_single_eq_piKronecker {ι σ R : Type*} [Fintype ι] [DecidableEq σ]
    [CommSemiring R] (x y : ι → σ) :
    Matrix.single x y (1 : R) = Matrix.piKronecker (fun i ↦ Matrix.single (x i) (y i) (1 : R)) := by
  classical
  ext u v
  simp only [Matrix.single, Matrix.of_apply, Matrix.piKronecker_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hne : ∃ i : ι, ¬ (x i = u i ∧ y i = v i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hne
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun hc ↦ (hi hc).elim)).symm

private lemma piKronecker_sum_basis {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing R] (b : Module.Basis κ R (Matrix σ σ R)) (f : ι → Matrix σ σ R) :
    Matrix.piKronecker f =
      ∑ α : ι → κ, (∏ i : ι, b.repr (f i) (α i)) • Matrix.piKronecker (fun i ↦ b (α i)) := by
  ext x y
  simp only [Matrix.piKronecker_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∏ i : ι, f i (x i) (y i)
      = ∏ i : ι, ∑ k : κ, b.repr (f i) k * b k (x i) (y i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← b.sum_repr (f i)]
          simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    _ = ∑ α : ι → κ, ∏ i : ι, (b.repr (f i) (α i) * b (α i) (x i) (y i)) :=
          Fintype.prod_sum _
    _ = ∑ α : ι → κ, (∏ i : ι, b.repr (f i) (α i)) * ∏ i : ι, b (α i) (x i) (y i) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.prod_mul_distrib]

private noncomputable def piKroneckerCoord {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R))
    (M : Matrix (ι → σ) (ι → σ) R) (α : ι → κ) : R :=
  ∑ x : ι → σ, ∑ y : ι → σ,
    M x y * ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i)

private lemma piKroneckerCoord_left_inv {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R)) (M : Matrix (ι → σ) (ι → σ) R) :
    (∑ α : ι → κ, piKroneckerCoord b M α • Matrix.piKronecker (fun i ↦ b (α i))) = M := by
  unfold piKroneckerCoord
  calc
    (∑ α : ι → κ,
        (∑ x : ι → σ, ∑ y : ι → σ,
          M x y * ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i)) •
          Matrix.piKronecker (fun i ↦ b (α i)))
      = ∑ x : ι → σ, ∑ y : ι → σ, M x y •
          ∑ α : ι → κ,
            (∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i)) •
              Matrix.piKronecker (fun i ↦ b (α i)) := by
          simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
    _ = ∑ x : ι → σ, ∑ y : ι → σ, M x y • Matrix.single x y (1 : R) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← piKronecker_sum_basis b, ← matrix_single_eq_piKronecker]
    _ = M := by
          ext u v
          rw [Matrix.sum_apply]
          rw [Finset.sum_eq_single u]
          · rw [Matrix.sum_apply, Finset.sum_eq_single v]
            · simp [Matrix.single]
            · intro y _ hy
              simp [Matrix.single, hy]
            · simp
          · intro x _ hx
            rw [Matrix.sum_apply]
            exact Finset.sum_eq_zero fun y _ ↦ by simp [Matrix.single, hx]
          · simp

private lemma piKroneckerCoord_basis {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [DecidableEq κ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R)) (β α : ι → κ) :
    piKroneckerCoord b (Matrix.piKronecker (fun i ↦ b (β i))) α = if β = α then 1 else 0 := by
  unfold piKroneckerCoord
  simp only [Matrix.piKronecker_apply]
  calc
    (∑ x : ι → σ, ∑ y : ι → σ,
        (∏ i : ι, b (β i) (x i) (y i)) *
          ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i))
      = ∑ p : ι → σ × σ,
          ∏ i : ι, (b (β i) (p i).1 (p i).2 *
            b.repr (Matrix.single (p i).1 (p i).2 (1 : R)) (α i)) := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv
            { toFun := fun q i ↦ (q.1 i, q.2 i)
              invFun := fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } _ _ fun q ↦ ?_
          exact (Finset.prod_mul_distrib).symm
    _ = ∏ i : ι, ∑ q : σ × σ,
          b (β i) q.1 q.2 * b.repr (Matrix.single q.1 q.2 (1 : R)) (α i) :=
          (Fintype.prod_sum fun i (q : σ × σ) ↦
            b (β i) q.1 q.2 * b.repr (Matrix.single q.1 q.2 (1 : R)) (α i)).symm
    _ = ∏ i : ι, b.repr (b (β i)) (α i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hm : b (β i) = ∑ q : σ × σ,
              b (β i) q.1 q.2 • Matrix.single q.1 q.2 (1 : R) := by
            ext u v
            rw [Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_eq_single u]
            · rw [Matrix.sum_apply, Finset.sum_eq_single v]
              · simp [Matrix.single]
              · intro y _ hy
                simp [Matrix.single, hy]
              · simp
            · intro x _ hx
              rw [Matrix.sum_apply]
              exact Finset.sum_eq_zero fun y _ ↦ by simp [Matrix.single, hx]
            · simp
          conv_rhs => rw [hm]
          rw [map_sum]
          change _ = (FunLike.evalLinearMap R (κ →₀ R) (α i)) _
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [FunLike.evalLinearMap_apply, map_smul, smul_eq_mul]
    _ = ∏ i : ι, (if β i = α i then (1 : R) else 0) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    _ = if β = α then 1 else 0 := by
          split_ifs with hβα
          · subst hβα
            simp
          · have hne : ∃ i : ι, β i ≠ α i := by
              by_contra hall
              exact hβα (funext fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩)
            obtain ⟨i, hi⟩ := hne
            exact Finset.prod_eq_zero (Finset.mem_univ i)
              (ite_eq_right_iff.mpr fun h ↦ (hi h).elim)

private lemma piKroneckerCoord_right_inv {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R)) (c : (ι → κ) → R) :
    piKroneckerCoord b (∑ β : ι → κ, c β • Matrix.piKronecker (fun i ↦ b (β i))) = c := by
  classical
  funext α
  have hadd : piKroneckerCoord b (∑ β : ι → κ, c β • Matrix.piKronecker (fun i ↦ b (β i))) α =
      ∑ β : ι → κ, c β * piKroneckerCoord b (Matrix.piKronecker (fun i ↦ b (β i))) α := by
    unfold piKroneckerCoord
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.piKronecker_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
    calc
      (∑ x : ι → σ, ∑ y : ι → σ, ∑ β : ι → κ,
          c β * ((∏ i : ι, b (β i) (x i) (y i)) *
            ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i)))
        = ∑ x : ι → σ, ∑ β : ι → κ, ∑ y : ι → σ,
            c β * ((∏ i : ι, b (β i) (x i) (y i)) *
              ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
      _ = ∑ β : ι → κ, ∑ x : ι → σ, ∑ y : ι → σ,
            c β * ((∏ i : ι, b (β i) (x i) (y i)) *
              ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i)) := by
            rw [Finset.sum_comm]
      _ = ∑ β : ι → κ, c β * ∑ x : ι → σ, ∑ y : ι → σ,
            (∏ i : ι, b (β i) (x i) (y i)) *
              ∏ i : ι, b.repr (Matrix.single (x i) (y i) (1 : R)) (α i) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp only [Finset.mul_sum]
  rw [hadd]
  simp [piKroneckerCoord_basis]

/-- Canonical product basis of the multi-site operator space `Matrix (ι → σ) (ι → σ) R` induced
by a single-site matrix basis `b : Module.Basis κ R (Matrix σ σ R)`. -/
noncomputable def piKroneckerBasis {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R)) :
    Module.Basis (ι → κ) R (Matrix (ι → σ) (ι → σ) R) :=
  Module.Basis.ofEquivFun
    { toFun := piKroneckerCoord b
      map_add' := fun M N ↦ by
        funext α
        simp [piKroneckerCoord, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M ↦ by
        funext α
        simp [piKroneckerCoord, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
      invFun := fun c ↦ ∑ α : ι → κ, c α • Matrix.piKronecker (fun i ↦ b (α i))
      left_inv := piKroneckerCoord_left_inv b
      right_inv := piKroneckerCoord_right_inv b }

@[simp]
theorem piKroneckerBasis_apply {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R)) (α : ι → κ) :
    piKroneckerBasis b α = Matrix.piKronecker (fun i ↦ b (α i)) := by
  classical
  rw [piKroneckerBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβ
    simp [Pi.single_eq_of_ne hβ]
  · simp

@[simp]
theorem piKroneckerBasis_repr_piKronecker {ι σ κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [CommRing R]
    (b : Module.Basis κ R (Matrix σ σ R)) (f : ι → Matrix σ σ R) (α : ι → κ) :
    (piKroneckerBasis b).repr (Matrix.piKronecker f) α = ∏ i : ι, b.repr (f i) (α i) := by
  classical
  have hexp : Matrix.piKronecker f =
      ∑ β : ι → κ, (∏ i : ι, b.repr (f i) (β i)) • piKroneckerBasis b β := by
    simpa only [piKroneckerBasis_apply] using piKronecker_sum_basis b f
  have happ := map_sum (FunLike.evalLinearMap R ((ι → κ) →₀ R) α)
    (fun β : ι → κ ↦ (piKroneckerBasis b).repr
      ((∏ i : ι, b.repr (f i) (β i)) • piKroneckerBasis b β))
    Finset.univ
  rw [hexp, map_sum]
  change (FunLike.evalLinearMap R ((ι → κ) →₀ R) α) _ = _
  rw [happ, Finset.sum_eq_single α]
  · simp only [FunLike.evalLinearMap_apply, map_smul, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro β _ hβ
    simp only [FunLike.evalLinearMap_apply, map_smul, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hβ.symm, smul_eq_mul, mul_zero]
  · simp

/-- For a unital single-site basis `b` over a characteristic-zero field whose `some a` elements
are traceless, any traceless matrix has zero `none` (identity) coordinate. -/
theorem repr_none_eq_zero_of_trace_eq_zero {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Finite τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {M : Matrix σ σ 𝕜} (hM : M.trace = 0) :
    b.repr M none = 0 := by
  classical
  cases nonempty_fintype τ
  have hsum := b.sum_repr M
  have htr : M.trace = b.repr M none * (Fintype.card σ : 𝕜) := by
    conv_lhs => rw [← hsum]
    rw [Matrix.trace_sum, Fintype.sum_option]
    simp [Matrix.trace_smul, hb_one, hb_tr]
  rw [hM] at htr
  have hcard : (Fintype.card σ : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp htr.symm).resolve_right hcard

/-- Every single-site commutator has zero `none` (identity) coordinate in a unital traceless
basis over a characteristic-zero field. -/
theorem repr_commutator_none_eq_zero {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] [Finite τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    (X Y : Matrix σ σ 𝕜) :
    b.repr ⁅X, Y⁆ none = 0 := by
  apply repr_none_eq_zero_of_trace_eq_zero b hb_one hb_tr
  rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end ProductBasis

section PeriodicSupportLength

/-- The non-identity support of a basis string `α : ι → Option τ`. -/
def stringSupport {ι τ : Type*} [Fintype ι]
    (α : ι → Option τ) : Finset ι :=
  Finset.univ.filter fun i ↦ α i ≠ none

@[simp]
theorem mem_stringSupport_iff {ι τ : Type*} [Fintype ι]
    (α : ι → Option τ) (i : ι) :
    i ∈ stringSupport α ↔ α i ≠ none := by
  simp [stringSupport]

/-- The contiguous arc `{i, i + 1, ..., i + (l - 1)}` of `l` consecutive sites starting at `i`
on the periodic ring `ZMod N`. -/
def periodicArc (N : ℕ) (i : ZMod N) (l : ℕ) : Finset (ZMod N) :=
  (Finset.range l).image fun r : ℕ ↦ i + (r : ZMod N)

@[simp]
theorem mem_periodicArc_iff {N : ℕ} {i x : ZMod N} {l : ℕ} :
    x ∈ periodicArc N i l ↔ ∃ r < l, i + (r : ZMod N) = x := by
  simp [periodicArc]

theorem periodicArc_mono {N : ℕ} (i : ZMod N) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    periodicArc N i l₁ ⊆ periodicArc N i l₂ :=
  Finset.image_subset_image (Finset.range_mono h)

@[simp]
theorem periodicArc_zero (N : ℕ) (i : ZMod N) :
    periodicArc N i 0 = ∅ := by
  simp [periodicArc]

theorem periodicArc_N_eq_univ (N : ℕ) [NeZero N] (i : ZMod N) :
    periodicArc N i N = Finset.univ := by
  ext x
  simp only [mem_periodicArc_iff, Finset.mem_univ, iff_true]
  refine ⟨(x - i).val, ZMod.val_lt (x - i), ?_⟩
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

theorem card_periodicArc_le (N : ℕ) (i : ZMod N) (l : ℕ) :
    (periodicArc N i l).card ≤ l :=
  (Finset.card_image_le).trans (by simp)

/-- Intrinsic periodic support length of a basis string `α : ZMod N → Option τ`: the smallest
`l ∈ {0, ..., N}` such that `stringSupport α` is contained in `periodicArc N i l` for some `i`. -/
def stringLen {N : ℕ} [NeZero N] {τ : Type*}
    (α : ZMod N → Option τ) : ℕ :=
  ((Finset.range (N + 1)).filter fun l ↦ ∃ i : ZMod N, stringSupport α ⊆ periodicArc N i l).min'
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N),
      0, by rw [periodicArc_N_eq_univ]; exact Finset.subset_univ _⟩⟩

/-- Unconditional upper-bound characterization of `stringLen`: `stringLen α ≤ l` holds if and only
if `stringSupport α` is contained in some arc of length `l` on `ZMod N`. -/
@[simp]
theorem stringLen_le_iff {N : ℕ} [NeZero N] {τ : Type*}
    (α : ZMod N → Option τ) (l : ℕ) :
    stringLen α ≤ l ↔ ∃ i : ZMod N, stringSupport α ⊆ periodicArc N i l := by
  constructor
  · intro hl
    have hmem := Finset.min'_mem
      ((Finset.range (N + 1)).filter fun m ↦
        ∃ i : ZMod N, stringSupport α ⊆ periodicArc N i m)
      ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N),
        0, by rw [periodicArc_N_eq_univ]; exact Finset.subset_univ _⟩⟩
    obtain ⟨_, i, hi⟩ := Finset.mem_filter.mp hmem
    exact ⟨i, hi.trans (periodicArc_mono i hl)⟩
  · intro ⟨i, hi⟩
    by_cases hlN : l ≤ N
    · exact Finset.min'_le _ l
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlN), i, hi⟩)
    · have hleN : stringLen α ≤ N :=
        Finset.min'_le _ N (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N),
          0, by rw [periodicArc_N_eq_univ]; exact Finset.subset_univ _⟩)
      omega

@[simp]
theorem stringLen_none {N : ℕ} [NeZero N] {τ : Type*} :
    stringLen (fun _ : ZMod N ↦ (none : Option τ)) = 0 := by
  rw [← Nat.le_zero, stringLen_le_iff]
  exact ⟨0, by simp [stringSupport]⟩

theorem stringLen_eq_zero_iff {N : ℕ} [NeZero N] {τ : Type*}
    (α : ZMod N → Option τ) :
    stringLen α = 0 ↔ α = fun _ ↦ none := by
  rw [← Nat.le_zero, stringLen_le_iff]
  simp only [periodicArc_zero, Finset.subset_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_true_left, not_not, exists_const, stringSupport]
  exact funext_iff.symm

theorem stringLen_le_card (N : ℕ) [NeZero N] {τ : Type*}
    (α : ZMod N → Option τ) :
    stringLen α ≤ N := by
  rw [stringLen_le_iff]
  exact ⟨0, by rw [periodicArc_N_eq_univ]; exact Finset.subset_univ _⟩

/-- Support length `len(Q)` of an operator `Q` on a periodic `N`-site chain with respect to a
single-site basis `b` indexed by `Option τ`. -/
noncomputable def opLen {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R))
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) R) : ℕ :=
  ((piKroneckerBasis b).repr Q).support.sup stringLen

theorem opLen_le_iff {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R))
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) R) (l : ℕ) :
    opLen b Q ≤ l ↔ ∀ α, (piKroneckerBasis b).repr Q α ≠ 0 → stringLen α ≤ l := by
  rw [opLen, Finset.sup_le_iff]
  simp only [Finsupp.mem_support_iff]

@[simp]
theorem opLen_zero {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) :
    opLen b (0 : Matrix (ZMod N → σ) (ZMod N → σ) R) = 0 := by
  simp [opLen]

theorem opLen_eq_zero_iff {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    opLen b Q = 0 ↔ ∃ c : R, Q = c • 1 := by
  classical
  rw [← Nat.le_zero, opLen_le_iff]
  constructor
  · intro h
    refine ⟨(piKroneckerBasis b).repr Q (fun _ ↦ none), ?_⟩
    conv_lhs => rw [← (piKroneckerBasis b).sum_repr Q]
    rw [Finset.sum_eq_single (fun _ ↦ none)]
    · simp [hb_one]
    · intro α _ hα
      have h0 : (piKroneckerBasis b).repr Q α = 0 := by
        by_contra hnz
        have hlen := h α hnz
        rw [Nat.le_zero, stringLen_eq_zero_iff] at hlen
        exact hα hlen
      rw [h0, zero_smul]
    · simp
  · rintro ⟨c, rfl⟩
    intro α hnz
    have hc1 : (c • (1 : Matrix (ZMod N → σ) (ZMod N → σ) R)) =
        c • piKroneckerBasis b (fun _ ↦ none) := by
      simp [hb_one]
    rw [hc1, map_smul, Module.Basis.repr_self, Finsupp.smul_single, Finsupp.single_apply] at hnz
    by_cases hα : α = fun _ : ZMod N ↦ (none : Option τ)
    · subst hα
      simp
    · simp [hα] at hnz

theorem opLen_add_le {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R))
    (Q₁ Q₂ : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    opLen b (Q₁ + Q₂) ≤ max (opLen b Q₁) (opLen b Q₂) := by
  rw [opLen_le_iff]
  intro α hnz
  rw [map_add, add_apply] at hnz
  by_cases h1 : (piKroneckerBasis b).repr Q₁ α = 0
  · rw [h1, zero_add] at hnz
    exact le_trans ((opLen_le_iff b Q₂ _).mp le_rfl α hnz) (le_max_right _ _)
  · exact le_trans ((opLen_le_iff b Q₁ _).mp le_rfl α h1) (le_max_left _ _)

theorem opLen_smul_le {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (c : R)
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    opLen b (c • Q) ≤ opLen b Q := by
  rw [opLen_le_iff]
  intro α hnz
  rw [map_smul, smul_apply, smul_eq_mul] at hnz
  exact (opLen_le_iff b Q _).mp le_rfl α (right_ne_zero_of_mul hnz)

@[simp]
theorem opLen_smul {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [Field 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) {c : 𝕜} (hc : c ≠ 0)
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) :
    opLen b (c • Q) = opLen b Q :=
  le_antisymm (opLen_smul_le b c Q)
    (by simpa [inv_smul_smul₀ hc] using opLen_smul_le b c⁻¹ (c • Q))

@[simp]
theorem opLen_translateOp {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (r : ZMod N)
    (Q : Matrix (ZMod N → σ) (ZMod N → σ) R) :
    opLen b (translateOp r Q) = opLen b Q := by
  classical
  have hshift_len (α : ZMod N → Option τ) : stringLen (fun j ↦ α (j - r)) = stringLen α := by
    apply le_antisymm
    · rw [stringLen_le_iff]
      obtain ⟨i, hi⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
      refine ⟨i + r, fun j hj ↦ ?_⟩
      rw [mem_stringSupport_iff] at hj
      have hj' : j - r ∈ periodicArc N i (stringLen α) := hi (by simpa using hj)
      rw [mem_periodicArc_iff] at hj' ⊢
      obtain ⟨m, hm, hmr⟩ := hj'
      exact ⟨m, hm, by linear_combination hmr⟩
    · rw [stringLen_le_iff]
      obtain ⟨i, hi⟩ :=
        (stringLen_le_iff (fun j ↦ α (j - r)) (stringLen (fun j ↦ α (j - r)))).mp le_rfl
      refine ⟨i - r, fun j hj ↦ ?_⟩
      rw [mem_stringSupport_iff] at hj
      have hj' : j + r ∈ periodicArc N i (stringLen (fun j ↦ α (j - r))) :=
        hi (by simpa using hj)
      rw [mem_periodicArc_iff] at hj' ⊢
      obtain ⟨m, hm, hmr⟩ := hj'
      exact ⟨m, hm, by linear_combination hmr⟩
  have hrepr (α : ZMod N → Option τ) :
      (piKroneckerBasis b).repr (translateOp r Q) α =
        (piKroneckerBasis b).repr Q (fun j ↦ α (j + r)) := by
    conv_lhs => rw [← (piKroneckerBasis b).sum_repr Q]
    rw [← translateAlgEquiv_apply N, map_sum, map_sum]
    have happ := map_sum (FunLike.evalLinearMap R ((ZMod N → Option τ) →₀ R) α)
      (fun β : ZMod N → Option τ ↦
        (piKroneckerBasis b).repr
          (translateAlgEquiv N r ((piKroneckerBasis b).repr Q β • piKroneckerBasis b β)))
      Finset.univ
    change (FunLike.evalLinearMap R ((ZMod N → Option τ) →₀ R) α) _ = _
    rw [happ]
    calc
      ∑ β : ZMod N → Option τ,
          (FunLike.evalLinearMap R ((ZMod N → Option τ) →₀ R) α)
            ((piKroneckerBasis b).repr
              (translateAlgEquiv N r ((piKroneckerBasis b).repr Q β • piKroneckerBasis b β)))
        = ∑ β : ZMod N → Option τ, (piKroneckerBasis b).repr Q β *
            (if (fun i ↦ β (i - r)) = α then 1 else 0) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            simp only [FunLike.evalLinearMap_apply, map_smul, translateAlgEquiv_apply,
              piKroneckerBasis_apply, translateOp_piKronecker,
              piKroneckerBasis_repr_piKronecker, smul_eq_mul, Module.Basis.repr_self,
              Finsupp.single_apply]
            congr 1
            split_ifs with hβα
            · subst hβα
              simp
            · have hne : ∃ i : ZMod N, β (i - r) ≠ α i := by
                by_contra hall
                exact hβα (funext fun i ↦ by by_contra hi; exact hall ⟨i, hi⟩)
              obtain ⟨i, hi⟩ := hne
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (ite_eq_right_iff.mpr fun h ↦ (hi h.symm).elim)
      _ = (piKroneckerBasis b).repr Q (fun j ↦ α (j + r)) := by
            rw [Finset.sum_eq_single (fun j ↦ α (j + r))]
            · simp
            · intro β _ hβ
              have hne : (fun i ↦ β (i - r)) ≠ α := fun h ↦
                hβ (funext fun j ↦ by simpa using congrFun h (j + r))
              simp [hne]
            · simp
  apply le_antisymm
  · rw [opLen_le_iff]
    intro α hnz
    rw [hrepr] at hnz
    have hle := (opLen_le_iff b Q _).mp le_rfl (fun j ↦ α (j + r)) hnz
    have hα : (fun j ↦ (fun k ↦ α (k + r)) (j - r)) = α := by funext j; simp
    simpa [hα] using (hshift_len (fun k ↦ α (k + r))).trans_le hle
  · rw [opLen_le_iff]
    intro α hnz
    have hnz' : (piKroneckerBasis b).repr (translateOp r Q) (fun j ↦ α (j - r)) ≠ 0 := by
      rw [hrepr]
      simpa using hnz
    have hle := (opLen_le_iff b (translateOp r Q) _).mp le_rfl (fun j ↦ α (j - r)) hnz'
    rwa [hshift_len] at hle

private lemma val_sub_shift_add_nat {N : ℕ} [NeZero N] {x i : ZMod N} {l : ℕ}
    (hx : x ∉ periodicArc N i l) {r : ℕ} (hr : r < l) :
    (i + (r : ZMod N) - (x + 1)).val = (i - (x + 1)).val + r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m < l := Nat.lt_of_succ_lt hr
    have ihm := ih hm
    have hmem : i + (m : ZMod N) ∈ periodicArc N i l :=
      mem_periodicArc_iff.mpr ⟨m, hm, rfl⟩
    have hne : i + (m : ZMod N) ≠ x := fun h ↦ hx (h ▸ hmem)
    have hval_ne : (i + (m : ZMod N) - (x + 1)).val ≠ N - 1 := by
      intro hv
      apply hne
      have h1 : ((i + (m : ZMod N) - (x + 1)).val : ZMod N) = ((N - 1 : ℕ) : ZMod N) :=
        congrArg Nat.cast hv
      have hpos : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
      rw [ZMod.natCast_zmod_val, Nat.cast_sub hpos, ZMod.natCast_self, zero_sub] at h1
      linear_combination h1
    have hlt_N : (i + (m : ZMod N) - (x + 1)).val + 1 < N := by
      have hlt := ZMod.val_lt (i + (m : ZMod N) - (x + 1))
      omega
    have hstep : i + ((m + 1 : ℕ) : ZMod N) - (x + 1) =
        (i + (m : ZMod N) - (x + 1)) + 1 := by
      push_cast
      ring
    rw [hstep]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))) with hN1 | hN2
    · omega
    · have : Fact (1 < N) := ⟨hN2⟩
      rw [ZMod.val_add_of_lt (by simpa [ZMod.val_one] using hlt_N), ZMod.val_one, ihm]
      ring

/-- If two periodic arcs `periodicArc N i₁ l₁` and `periodicArc N i₂ l₂` (`1 ≤ l₁`, `l₂ ≤ l₁`)
do not cover all of `ZMod N`, and `periodicArc N i₂ l₂` contains both endpoints `i₁` and
`i₁ + (l₁ - 1)` of the first arc, then `l₂ = l₁` and `i₂ = i₁`. -/
theorem periodicArc_eq_of_subset_of_not_univ {N : ℕ} [NeZero N] {i₁ i₂ : ZMod N} {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂₁ : l₂ ≤ l₁)
    (hleft : i₁ ∈ periodicArc N i₂ l₂)
    (hright : i₁ + ((l₁ - 1 : ℕ) : ZMod N) ∈ periodicArc N i₂ l₂)
    (hnot_univ : periodicArc N i₁ l₁ ∪ periodicArc N i₂ l₂ ≠ Finset.univ) :
    l₂ = l₁ ∧ i₂ = i₁ := by
  have hx_ex : ∃ x : ZMod N, x ∉ periodicArc N i₁ l₁ ∪ periodicArc N i₂ l₂ := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨x, hx⟩ := hx_ex
  rw [Finset.mem_union, not_or] at hx
  rcases hx with ⟨hx₁, hx₂⟩
  obtain ⟨rL, hrL, heqL⟩ := mem_periodicArc_iff.mp hleft
  obtain ⟨rR, hrR, heqR⟩ := mem_periodicArc_iff.mp hright
  have hvL := val_sub_shift_add_nat hx₂ hrL
  have hvR := val_sub_shift_add_nat hx₂ hrR
  have hv1 := val_sub_shift_add_nat hx₁ (by omega : l₁ - 1 < l₁)
  rw [heqL] at hvL
  rw [heqR, hv1] at hvR
  have hr_eq : l₂ = l₁ ∧ rL = 0 := by omega
  refine ⟨hr_eq.1, ?_⟩
  rw [hr_eq.2, Nat.cast_zero, add_zero] at heqL
  exact heqL

/-- When `1 ≤ l` and `2 * l ≤ N`, any basis string supported inside `periodicArc N i l` and
non-identity at both endpoints `i` and `i + (l - 1)` has exact `stringLen α = l` and unique
starting site `i` among all arcs of length `≤ l`. -/
theorem stringLen_eq_and_start_unique_of_two_mul_le {N : ℕ} [NeZero N] {τ : Type*}
    {α : ZMod N → Option τ} {i : ZMod N} {l : ℕ}
    (hl1 : 1 ≤ l) (hlN : 2 * l ≤ N)
    (hsub : stringSupport α ⊆ periodicArc N i l)
    (hleft : α i ≠ none) (hright : α (i + ((l - 1 : ℕ) : ZMod N)) ≠ none) :
    stringLen α = l ∧
      ∀ (i' : ZMod N) (l' : ℕ), l' ≤ l → stringSupport α ⊆ periodicArc N i' l' →
        l' = l ∧ i' = i := by
  have hunique : ∀ (i' : ZMod N) (l' : ℕ), l' ≤ l → stringSupport α ⊆ periodicArc N i' l' →
      l' = l ∧ i' = i := by
    intro i' l' hl' hsub'
    have hiL : i ∈ stringSupport α := (mem_stringSupport_iff α i).mpr hleft
    have hiR : i + ((l - 1 : ℕ) : ZMod N) ∈ stringSupport α :=
      (mem_stringSupport_iff α _).mpr hright
    rcases eq_or_lt_of_le hl1 with rfl | hl2
    · have hl'1 : l' = 1 := by
        rcases Nat.eq_zero_or_pos l' with rfl | hpos
        · simp only [periodicArc_zero, Finset.subset_empty] at hsub'
          simp [hsub'] at hiL
        · omega
      subst hl'1
      have hmem' := hsub' hiL
      rw [mem_periodicArc_iff] at hmem'
      obtain ⟨r, hr, hri⟩ := hmem'
      have hr0 : r = 0 := by omega
      rw [hr0, Nat.cast_zero, add_zero] at hri
      exact ⟨rfl, hri⟩
    · apply periodicArc_eq_of_subset_of_not_univ hl1 hl' (hsub' hiL) (hsub' hiR)
      intro huniv
      have hcard_inter : 2 ≤ (periodicArc N i l ∩ periodicArc N i' l').card := by
        have hne_end : i ≠ i + ((l - 1 : ℕ) : ZMod N) := by
          intro heq
          have h0 : ((l - 1 : ℕ) : ZMod N) = 0 := by linear_combination -heq
          have hdvd := (ZMod.natCast_eq_zero_iff (l - 1) N).mp h0
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hpair : ({i, i + ((l - 1 : ℕ) : ZMod N)} : Finset (ZMod N)) ⊆
            periodicArc N i l ∩ periodicArc N i' l' := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hsub hiL, hsub' hiL⟩
          · exact Finset.mem_inter.mpr ⟨hsub hiR, hsub' hiR⟩
        exact (by simp [hne_end] :
          ({i, i + ((l - 1 : ℕ) : ZMod N)} : Finset (ZMod N)).card = 2) ▸
            Finset.card_le_card hpair
      have hcard_union := Finset.card_union_add_card_inter
        (periodicArc N i l) (periodicArc N i' l')
      rw [huniv, Finset.card_univ, ZMod.card] at hcard_union
      have hc1 := card_periodicArc_le N i l
      have hc2 := card_periodicArc_le N i' l'
      omega
  refine ⟨?_, hunique⟩
  have hle : stringLen α ≤ l := (stringLen_le_iff α l).mpr ⟨i, hsub⟩
  obtain ⟨i', hi'⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
  exact (hunique i' (stringLen α) hle hi').1

/-- When `2 ≤ l` and `2 * l ≤ N`, any basis string supported inside `periodicArc N i (l + 1)`,
non-identity at both endpoints `i` and `i + l`, and having at least `3` non-identity sites has
exact `stringLen α = l + 1` and unique starting site `i` among all arcs of length `≤ l + 1`. -/
theorem stringLen_succ_eq_and_start_unique_of_card_three {N : ℕ} [NeZero N] {τ : Type*}
    {α : ZMod N → Option τ} {i : ZMod N} {l : ℕ}
    (hl2 : 2 ≤ l) (hlN : 2 * l ≤ N)
    (hsub : stringSupport α ⊆ periodicArc N i (l + 1))
    (hleft : α i ≠ none) (hright : α (i + (l : ZMod N)) ≠ none)
    (hcard3 : 3 ≤ (stringSupport α).card) :
    stringLen α = l + 1 ∧
      ∀ (i' : ZMod N) (l' : ℕ), l' ≤ l + 1 → stringSupport α ⊆ periodicArc N i' l' →
        l' = l + 1 ∧ i' = i := by
  have hunique : ∀ (i' : ZMod N) (l' : ℕ), l' ≤ l + 1 → stringSupport α ⊆ periodicArc N i' l' →
      l' = l + 1 ∧ i' = i := by
    intro i' l' hl' hsub'
    have hiL : i ∈ stringSupport α := (mem_stringSupport_iff α i).mpr hleft
    have hiR : i + (l : ZMod N) ∈ stringSupport α := (mem_stringSupport_iff α _).mpr hright
    apply periodicArc_eq_of_subset_of_not_univ (by omega : 1 ≤ l + 1) hl' (hsub' hiL)
      (by simpa using hsub' hiR)
    intro huniv
    have hcard_inter : 3 ≤ (periodicArc N i (l + 1) ∩ periodicArc N i' l').card :=
      hcard3.trans (Finset.card_le_card (Finset.subset_inter hsub hsub'))
    have hcard_union := Finset.card_union_add_card_inter
      (periodicArc N i (l + 1)) (periodicArc N i' l')
    rw [huniv, Finset.card_univ, ZMod.card] at hcard_union
    have hc1 := card_periodicArc_le N i (l + 1)
    have hc2 := card_periodicArc_le N i' l'
    omega
  refine ⟨?_, hunique⟩
  have hle : stringLen α ≤ l + 1 := (stringLen_le_iff α (l + 1)).mpr ⟨i, hsub⟩
  obtain ⟨i', hi'⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
  exact (hunique i' (stringLen α) hle hi').1

end PeriodicSupportLength

end QuantumInformation

end
