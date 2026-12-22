module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Abstract Cocyclic Cochain Complexes

Abstract, paper-independent theory of cocyclic cochain complexes over a commutative semiring `R`
(and commutative ring `R` for categorical complexes and cohomology), generalizing multilinear
cochains to arbitrary `ℕ`-graded `R`-modules `(cochain : ℕ → Type v)`.

## Main declarations
- `Homology.CocyclicCochainComplex`, `coboundary`, `barCoboundary`, `cyclicNorm`, `cyclicCochains`,
  `cyclicCoboundary`, `cyclicAverage`, `cyclicRowHomotopy`, `ExtraDegeneracy`,
  `ExtraDegeneracy.connesB`: cocyclic bicomplex operators, row exactness, and `(b, B)` laws.
- `hochschildComplex`, `hochschildCohomology`, `cyclicComplex`, `cyclicCohomology`,
  `cyclicComplexι`, `toHochschild`, `ExtraDegeneracy.connesBMap`, `constComplex`,
  `constExtraDegeneracy`: cohomology, SBI maps `I` and `B`, and constant-module witness.

## References

* Kylie Bennett, Elizabeth Heil, Jacob Laubacher, *Secondary Hochschild cohomology and
  derivations*, arXiv:2302.11620 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open CategoryTheory
universe u v
namespace Homology

/-! ### 1. Abstract cocyclic cochain complexes -/
/-- An abstract cocyclic cochain complex over a commutative semiring `R`: an `ℕ`-graded family
of `R`-modules with coface maps `δⁱ : Cⁿ → Cⁿ⁺¹` (`0 ≤ i ≤ n + 1`) and cyclic maps `λ : Cⁿ → Cⁿ`. -/
structure CocyclicCochainComplex (R : Type u) [CommSemiring R] where
  /-- The `R`-module of `n`-cochains. -/
  cochain : ℕ → Type v
  /-- Additive commutative group structure on `cochain n`. -/
  addCommGroup : ∀ n, AddCommGroup (cochain n)
  /-- `R`-module structure on `cochain n`. -/
  module : ∀ n, Module R (cochain n)
  /-- The `i`-th coface operator `δⁱ : Cⁿ → Cⁿ⁺¹`. -/
  coface (n : ℕ) (i : Fin (n + 2)) : cochain n →ₗ[R] cochain (n + 1)
  /-- The cyclic operator `λ : Cⁿ → Cⁿ`. -/
  cyclicOp (n : ℕ) : Module.End R (cochain n)
  /-- The cosimplicial identity `δ^{j+1} ∘ δ^i = δ^i ∘ δ^j` for `i ≤ j`. -/
  coface_comp_coface {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    coface (n + 1) j.succ ∘ₗ coface n i = coface (n + 1) i.castSucc ∘ₗ coface n j
  /-- The cyclic operator has order dividing `n + 1`: `λ^{n+1} = 1`. -/
  cyclicOp_pow (n : ℕ) : cyclicOp n ^ (n + 1) = 1
  /-- `λ ∘ δ⁰ = (-1)^{n+1} δ^{n+1}`. -/
  cyclicOp_coface_zero (n : ℕ) :
    cyclicOp (n + 1) ∘ₗ coface n 0 = (-1 : ℤ) ^ (n + 1) • coface n (Fin.last (n + 1))
  /-- `λ ∘ δ^{i+1} = - (δ^i ∘ λ)`. -/
  cyclicOp_coface_succ (n : ℕ) (i : Fin (n + 1)) :
    cyclicOp (n + 1) ∘ₗ coface n i.succ = -(coface n i.castSucc ∘ₗ cyclicOp n)

namespace CocyclicCochainComplex
section Semiring
variable {R : Type u} [CommSemiring R]
/-- Additive commutative group instance on the degree-`n` cochain module. -/
instance instAddCommGroupCochain (C : CocyclicCochainComplex R) (n : ℕ) :
    AddCommGroup (C.cochain n) := C.addCommGroup n

/-- `R`-module instance on the degree-`n` cochain module. -/
instance instModuleCochain (C : CocyclicCochainComplex R) (n : ℕ) :
    Module R (C.cochain n) := C.module n
variable (C : CocyclicCochainComplex R)

/-! ### 2. Derived cochain operators and cyclic bicomplex relations -/
/-- The coboundary operator `b : Cⁿ → Cⁿ⁺¹`, the alternating sum of all cofaces. -/
def coboundary (n : ℕ) : C.cochain n →ₗ[R] C.cochain (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • C.coface n i

theorem coboundary_def (n : ℕ) :
    C.coboundary n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • C.coface n i := by rfl

theorem coboundary_apply (n : ℕ) (x : C.cochain n) :
    C.coboundary n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • C.coface n i x := by
  simp [coboundary_def]

/-- The bar coboundary `b' : Cⁿ → Cⁿ⁺¹`, the alternating sum of all cofaces except the last. -/
def barCoboundary (n : ℕ) : C.cochain n →ₗ[R] C.cochain (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • C.coface n i.castSucc

theorem barCoboundary_def (n : ℕ) :
    C.barCoboundary n = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • C.coface n i.castSucc := by rfl

theorem barCoboundary_apply (n : ℕ) (x : C.cochain n) :
    C.barCoboundary n x = ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • C.coface n i.castSucc x := by
  simp [barCoboundary_def]

/-- The cyclic norm `N = 1 + λ + ⋯ + λⁿ` on `n`-cochains. -/
def cyclicNorm (n : ℕ) : Module.End R (C.cochain n) :=
  ∑ k ∈ Finset.range (n + 1), C.cyclicOp n ^ k

theorem cyclicNorm_def (n : ℕ) :
    C.cyclicNorm n = ∑ k ∈ Finset.range (n + 1), C.cyclicOp n ^ k := by rfl

theorem cyclicNorm_apply (n : ℕ) (x : C.cochain n) :
    C.cyclicNorm n x = ∑ k ∈ Finset.range (n + 1), (C.cyclicOp n ^ k) x := by
  simp [cyclicNorm_def]

/-- The submodule of cyclic `n`-cochains, the kernel of `1 - λ`. -/
def cyclicCochains (n : ℕ) : Submodule R (C.cochain n) := LinearMap.ker (1 - C.cyclicOp n)

variable {C} in
@[simp] theorem mem_cyclicCochains_iff {n : ℕ} {x : C.cochain n} :
    x ∈ C.cyclicCochains n ↔ C.cyclicOp n x = x := by
  rw [cyclicCochains, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    eq_comm]

theorem ker_one_sub_cyclicOp (n : ℕ) :
    LinearMap.ker (1 - C.cyclicOp n) = C.cyclicCochains n := by rfl

theorem cyclicOp_zero_eq_one : C.cyclicOp 0 = 1 := by simpa using C.cyclicOp_pow 0

theorem cyclicNorm_zero_eq_one : C.cyclicNorm 0 = 1 := by simp [cyclicNorm_def]

@[simp] theorem cyclicCochains_zero : C.cyclicCochains 0 = ⊤ := by
  rw [← ker_one_sub_cyclicOp, cyclicOp_zero_eq_one, sub_self, LinearMap.ker_zero]

/-- The coboundary is the bar coboundary plus the signed last coface. -/
theorem coboundary_eq_barCoboundary_add (n : ℕ) (x : C.cochain n) :
    C.coboundary n x =
      C.barCoboundary n x + (-1 : ℤ) ^ (n + 1) • C.coface n (Fin.last (n + 1)) x := by
  rw [coboundary_apply, Fin.sum_univ_castSucc, barCoboundary_apply]; simp

/-- The coboundary operator squares to zero (`b² = 0`). -/
@[simp] theorem coboundary_coboundary {n : ℕ} (x : C.cochain n) :
    C.coboundary (n + 1) (C.coboundary n x) = 0 := by
  rw [C.coboundary_apply (n + 1), C.coboundary_apply n]; simp only [map_sum, map_zsmul]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ C.coface (n + 1) i (C.coface n j x)) fun i j hij ↦ by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (C.coface_comp_coface hij) x

theorem coboundary_comp_coboundary (n : ℕ) : C.coboundary (n + 1) ∘ₗ C.coboundary n = 0 :=
  LinearMap.ext fun x ↦ C.coboundary_coboundary x

/-- The bar coboundary squares to zero (`b'² = 0`). -/
@[simp] theorem barCoboundary_barCoboundary {n : ℕ} (x : C.cochain n) :
    C.barCoboundary (n + 1) (C.barCoboundary n x) = 0 := by
  rw [C.barCoboundary_apply (n + 1), C.barCoboundary_apply n]; simp only [map_sum, map_zsmul]
  cases n with
  | zero =>
    have h := LinearMap.congr_fun (C.coface_comp_coface (le_refl (0 : Fin 2))) x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
      pow_zero, one_smul, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
      LinearMap.comp_apply] at h ⊢
    rw [h, pow_one, neg_one_smul, add_neg_cancel]
  | succ m =>
    exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ C.coface (m + 2) i.castSucc (C.coface (m + 1) j.castSucc x)) fun i j hij ↦ by
        rw [← Fin.succ_castSucc]
        simpa only [LinearMap.comp_apply] using
          LinearMap.congr_fun (C.coface_comp_coface (Fin.castSucc_le_castSucc_iff.2 hij)) x

theorem barCoboundary_comp_barCoboundary (n : ℕ) :
    C.barCoboundary (n + 1) ∘ₗ C.barCoboundary n = 0 :=
  LinearMap.ext fun x ↦ C.barCoboundary_barCoboundary x

/-- Moving powers of `λ` past cofaces: `λᵏ (δᵏ x) = (-1)ᵏ δ⁰ (λᵏ x)`. -/
theorem cyclicOp_pow_coface (n k : ℕ) (hk : k < n + 2) (x : C.cochain n) :
    (C.cyclicOp (n + 1) ^ k) (C.coface n ⟨k, hk⟩ x) =
      (-1 : ℤ) ^ k • C.coface n 0 ((C.cyclicOp n ^ k) x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h := LinearMap.congr_fun (C.cyclicOp_coface_succ n ⟨k, by omega⟩) x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Fin.succ_mk, Fin.castSucc_mk] at h
    rw [pow_succ, mul_apply_eq_comp, h, map_neg, ih (Nat.lt_of_succ_lt hk),
      ← mul_apply_eq_comp _ (C.cyclicOp n), ← pow_succ, pow_succ (-1 : ℤ), mul_neg_one, neg_smul]

@[simp] theorem cyclicOp_mul_cyclicNorm (n : ℕ) :
    C.cyclicOp n * C.cyclicNorm n = C.cyclicNorm n := by
  have h := (Finset.sum_range_succ' (fun k ↦ C.cyclicOp n ^ k) (n + 1)).symm.trans
    (Finset.sum_range_succ (fun k ↦ C.cyclicOp n ^ k) (n + 1))
  rw [C.cyclicOp_pow n, pow_zero, add_left_inj] at h
  rw [cyclicNorm_def, Finset.mul_sum]; simp_rw [← pow_succ']; exact h

@[simp] theorem cyclicNorm_mul_cyclicOp (n : ℕ) :
    C.cyclicNorm n * C.cyclicOp n = C.cyclicNorm n :=
  (Commute.sum_left _ _ _ fun k _ ↦ (Commute.self_pow _ k).symm).eq.trans
    (C.cyclicOp_mul_cyclicNorm n)

@[simp] theorem cyclicOp_pow_mul_cyclicNorm (n k : ℕ) :
    C.cyclicOp n ^ k * C.cyclicNorm n = C.cyclicNorm n := by
  induction k <;> simp [pow_succ, mul_assoc, *]

@[simp] theorem cyclicNorm_mul_cyclicOp_pow (n k : ℕ) :
    C.cyclicNorm n * C.cyclicOp n ^ k = C.cyclicNorm n := by
  induction k <;> simp [pow_succ', ← mul_assoc, *]

/-- The cyclic norm of any `n`-cochain is a cyclic `n`-cochain. -/
theorem cyclicNorm_mem_cyclicCochains {n : ℕ} (x : C.cochain n) :
    C.cyclicNorm n x ∈ C.cyclicCochains n := by
  rw [mem_cyclicCochains_iff, ← mul_apply_eq_comp, C.cyclicOp_mul_cyclicNorm]

/-- On a cyclic `n`-cochain, the cyclic norm acts as multiplication by `n + 1`. -/
theorem cyclicNorm_apply_of_mem_cyclicCochains {n : ℕ} {x : C.cochain n}
    (hx : x ∈ C.cyclicCochains n) : C.cyclicNorm n x = (n + 1 : R) • x := by
  simp only [cyclicNorm_def, LinearMap.sum_apply, pow_apply_eq_iterate,
    Function.iterate_fixed (mem_cyclicCochains_iff.1 hx)]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R, Nat.cast_add, Nat.cast_one]

/-- Conjugating `b` by `λ` gives `λ (b x) = b' (λ x) + (-1)ⁿ⁺¹ δⁿ⁺¹ x`. -/
theorem cyclicOp_coboundary (n : ℕ) (x : C.cochain n) :
    C.cyclicOp (n + 1) (C.coboundary n x) =
      C.barCoboundary n (C.cyclicOp n x) +
        (-1 : ℤ) ^ (n + 1) • C.coface n (Fin.last (n + 1)) x := by
  rw [coboundary_apply, map_sum, Fin.sum_univ_succ, map_zsmul, Fin.val_zero, pow_zero, one_smul,
    ← LinearMap.comp_apply, C.cyclicOp_coface_zero, LinearMap.smul_apply]
  refine (add_comm _ _).trans ?_; congr 1; rw [barCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, ← LinearMap.comp_apply, C.cyclicOp_coface_succ, LinearMap.neg_apply,
    LinearMap.comp_apply, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg]

/-- The first commutation relation of the cyclic bicomplex: `(1 - λ) b = b' (1 - λ)`. -/
theorem one_sub_cyclicOp_comp_coboundary (n : ℕ) :
    (1 - C.cyclicOp (n + 1)) ∘ₗ C.coboundary n = C.barCoboundary n ∘ₗ (1 - C.cyclicOp n) := by
  ext x; simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self]
  rw [C.cyclicOp_coboundary, C.coboundary_eq_barCoboundary_add, map_sub, add_sub_add_right_eq_sub]

private theorem cyclicNorm_barCoboundary (n : ℕ) (x : C.cochain n) :
    C.cyclicNorm (n + 1) (C.barCoboundary n x) =
      C.cyclicNorm (n + 1) (C.coface n 0 (C.cyclicNorm n x)) := by
  have hface (i : Fin (n + 1)) :
      (-1 : ℤ) ^ (i : ℕ) • C.cyclicNorm (n + 1) (C.coface n i.castSucc x) =
        C.cyclicNorm (n + 1) (C.coface n 0 ((C.cyclicOp n ^ (i : ℕ)) x)) := by
    rcases i with ⟨i, hi⟩
    conv_lhs => rw [← C.cyclicNorm_mul_cyclicOp_pow (n + 1) i]
    rw [mul_apply_eq_comp, Fin.castSucc_mk, C.cyclicOp_pow_coface, map_zsmul, smul_smul,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [barCoboundary_apply, map_sum]; simp only [map_zsmul, hface]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ C.cyclicNorm (n + 1)
    (C.coface n 0 ((C.cyclicOp n ^ i) x))), ← map_sum, ← map_sum]
  congr 2; rw [cyclicNorm_apply]

private theorem coboundary_cyclicNorm (n : ℕ) (x : C.cochain n) :
    C.coboundary n (C.cyclicNorm n x) =
      C.cyclicNorm (n + 1) (C.coface n 0 (C.cyclicNorm n x)) := by
  have hface (i : Fin (n + 2)) :
      (-1 : ℤ) ^ (i : ℕ) • C.coface n i (C.cyclicNorm n x) =
        (C.cyclicOp (n + 1) ^ (n + 1 - i + 1)) (C.coface n 0 (C.cyclicNorm n x)) := by
    rcases i with ⟨i, hi⟩
    have hpow : C.cyclicOp (n + 1) ^ (n + 1 - i + 1) * C.cyclicOp (n + 1) ^ i = 1 := by
      rw [← pow_add, show n + 1 - i + 1 + i = n + 1 + 1 by omega, C.cyclicOp_pow (n + 1)]
    conv_lhs =>
      rw [← one_apply_eq_self (F := Module.End R (C.cochain (n + 1)))
        (C.coface n ⟨i, hi⟩ (C.cyclicNorm n x)), ← hpow]
    rw [mul_apply_eq_comp, C.cyclicOp_pow_coface, ← mul_apply_eq_comp _ (C.cyclicNorm n),
      C.cyclicOp_pow_mul_cyclicNorm, map_zsmul, smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul]
  have hsum : ∑ i ∈ Finset.range (n + 2), C.cyclicOp (n + 1) ^ (n + 1 - i + 1) =
      C.cyclicNorm (n + 1) := by
    rw [← Finset.sum_range_reflect, ← C.cyclicOp_mul_cyclicNorm (n + 1), cyclicNorm_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← pow_succ', show n + 1 - (n + 2 - 1 - j) = j by have := Finset.mem_range.1 hj; omega]
  rw [coboundary_apply, Finset.sum_congr rfl fun i _ ↦ hface i,
    Fin.sum_univ_eq_sum_range (fun i ↦ (C.cyclicOp (n + 1) ^ (n + 1 - i + 1))
      (C.coface n 0 (C.cyclicNorm n x))), ← LinearMap.sum_apply, hsum]

/-- The second commutation relation of the cyclic bicomplex: `b N = N b'`. -/
theorem coboundary_comp_cyclicNorm (n : ℕ) :
    C.coboundary n ∘ₗ C.cyclicNorm n = C.cyclicNorm (n + 1) ∘ₗ C.barCoboundary n := by
  ext x; rw [LinearMap.comp_apply, LinearMap.comp_apply, C.coboundary_cyclicNorm,
    C.cyclicNorm_barCoboundary]

/-- The coboundary sends cyclic `n`-cochains into cyclic `(n + 1)`-cochains. -/
theorem coboundary_mem_cyclicCochains {n : ℕ} {x : C.cochain n} (hx : x ∈ C.cyclicCochains n) :
    C.coboundary n x ∈ C.cyclicCochains (n + 1) := by
  rw [← ker_one_sub_cyclicOp, LinearMap.mem_ker, ← LinearMap.comp_apply,
    C.one_sub_cyclicOp_comp_coboundary, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]

/-- The coboundary restricted to cyclic cochains, `C_λⁿ → C_λⁿ⁺¹`. -/
def cyclicCoboundary (n : ℕ) : C.cyclicCochains n →ₗ[R] C.cyclicCochains (n + 1) :=
  (C.coboundary n).restrict fun _ hx ↦ C.coboundary_mem_cyclicCochains hx

@[simp] theorem coe_cyclicCoboundary_apply (n : ℕ) (x : C.cyclicCochains n) :
    (C.cyclicCoboundary n x : C.cochain (n + 1)) = C.coboundary n x := by rfl

@[simp] theorem cyclicCoboundary_cyclicCoboundary {n : ℕ} (x : C.cyclicCochains n) :
    C.cyclicCoboundary (n + 1) (C.cyclicCoboundary n x) = 0 := by ext1; simp

theorem cyclicCoboundary_comp_cyclicCoboundary (n : ℕ) :
    C.cyclicCoboundary (n + 1) ∘ₗ C.cyclicCoboundary n = 0 :=
  LinearMap.ext fun x ↦ C.cyclicCoboundary_cyclicCoboundary x

/-! ### 3. Row exactness of the cyclic bicomplex -/
section RowExactness
variable (n : ℕ) [Invertible (n + 1 : R)]
/-- Averaging over cyclic rotations projects onto the cyclic `n`-cochains. -/
def cyclicAverage : Module.End R (C.cochain n) := ⅟(n + 1 : R) • C.cyclicNorm n

theorem cyclicAverage_apply (x : C.cochain n) :
    C.cyclicAverage n x = ⅟(n + 1 : R) • C.cyclicNorm n x := by rfl

theorem cyclicAverage_mem_cyclicCochains (x : C.cochain n) :
    C.cyclicAverage n x ∈ C.cyclicCochains n :=
  (C.cyclicCochains n).smul_mem _ (C.cyclicNorm_mem_cyclicCochains x)

theorem cyclicAverage_apply_of_mem_cyclicCochains {x : C.cochain n}
    (hx : x ∈ C.cyclicCochains n) : C.cyclicAverage n x = x := by
  rw [cyclicAverage_apply, C.cyclicNorm_apply_of_mem_cyclicCochains hx, invOf_smul_smul]

@[simp] theorem cyclicAverage_cyclicAverage (x : C.cochain n) :
    C.cyclicAverage n (C.cyclicAverage n x) = C.cyclicAverage n x :=
  C.cyclicAverage_apply_of_mem_cyclicCochains n (C.cyclicAverage_mem_cyclicCochains n x)

theorem isIdempotentElem_cyclicAverage : IsIdempotentElem (C.cyclicAverage n) :=
  LinearMap.ext (C.cyclicAverage_cyclicAverage n)

@[simp] theorem cyclicOp_mul_cyclicAverage :
    C.cyclicOp n * C.cyclicAverage n = C.cyclicAverage n := by
  rw [cyclicAverage, mul_smul_comm, C.cyclicOp_mul_cyclicNorm]

@[simp] theorem cyclicAverage_mul_cyclicOp :
    C.cyclicAverage n * C.cyclicOp n = C.cyclicAverage n := by
  rw [cyclicAverage, smul_mul_assoc, C.cyclicNorm_mul_cyclicOp]

theorem range_cyclicAverage : LinearMap.range (C.cyclicAverage n) = C.cyclicCochains n :=
  LinearMap.IsProj.range ⟨C.cyclicAverage_mem_cyclicCochains n,
    fun _ hx ↦ C.cyclicAverage_apply_of_mem_cyclicCochains n hx⟩

/-- The cyclic row homotopy `H = (n + 1)⁻¹ ∑ j ≤ n, ∑ k < j, λᵏ`. -/
def cyclicRowHomotopy : Module.End R (C.cochain n) :=
  ⅟(n + 1 : R) • ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j, C.cyclicOp n ^ k

theorem cyclicRowHomotopy_def :
    C.cyclicRowHomotopy n =
      ⅟(n + 1 : R) • ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range j, C.cyclicOp n ^ k := by rfl

/-- The row homotopy splits `1 - λ` on the left up to `P`: `(1 - λ) H = 1 - P`. -/
theorem one_sub_cyclicOp_mul_cyclicRowHomotopy :
    (1 - C.cyclicOp n) * C.cyclicRowHomotopy n = 1 - C.cyclicAverage n := by
  rw [cyclicRowHomotopy_def, mul_smul_comm, Finset.mul_sum]
  simp only [mul_neg_geom_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← cyclicNorm_def]
  simp [smul_sub, ← Nat.cast_smul_eq_nsmul R, cyclicAverage]

/-- The row homotopy splits `1 - λ` on the right up to `P`: `H (1 - λ) = 1 - P`. -/
theorem cyclicRowHomotopy_mul_one_sub_cyclicOp :
    C.cyclicRowHomotopy n * (1 - C.cyclicOp n) = 1 - C.cyclicAverage n := by
  rw [cyclicRowHomotopy_def, smul_mul_assoc, Finset.sum_mul]
  simp only [geom_sum_mul_neg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← cyclicNorm_def]
  simp [smul_sub, ← Nat.cast_smul_eq_nsmul R, cyclicAverage]

/-- The cyclic norm surjects onto the cyclic cochains when `n + 1` is invertible. -/
theorem range_cyclicNorm : LinearMap.range (C.cyclicNorm n) = C.cyclicCochains n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩; exact C.cyclicNorm_mem_cyclicCochains x
  · intro x hx; refine ⟨⅟(n + 1 : R) • x, ?_⟩
    rw [map_smul, C.cyclicNorm_apply_of_mem_cyclicCochains hx, invOf_smul_smul]

/-- Exactness of the cyclic bicomplex row at `N`: `range N = ker (1 - λ)`. -/
theorem range_cyclicNorm_eq_ker_one_sub_cyclicOp :
    LinearMap.range (C.cyclicNorm n) = LinearMap.ker (1 - C.cyclicOp n) := by
  rw [C.range_cyclicNorm n, ker_one_sub_cyclicOp]

/-- Exactness of the cyclic bicomplex row at `1 - λ`: `range (1 - λ) = ker N`. -/
theorem range_one_sub_cyclicOp_eq_ker_cyclicNorm :
    LinearMap.range (1 - C.cyclicOp n) = LinearMap.ker (C.cyclicNorm n) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, map_sub]
    rw [← mul_apply_eq_comp, C.cyclicNorm_mul_cyclicOp, sub_self]
  · intro x hx; refine ⟨C.cyclicRowHomotopy n x, ?_⟩
    rw [← mul_apply_eq_comp, C.one_sub_cyclicOp_mul_cyclicRowHomotopy, LinearMap.sub_apply,
      one_apply_eq_self, cyclicAverage_apply, LinearMap.mem_ker.1 hx, smul_zero, sub_zero]
end RowExactness

/-! ### 4. Extra degeneracy and Connes' operator `B` -/
/-- An extra degeneracy on `C`: linear maps `s : Cⁿ⁺¹ → Cⁿ` contracting the bar complex. -/
structure ExtraDegeneracy (C : CocyclicCochainComplex R) where
  /-- The contracting homotopy `s : Cⁿ⁺¹ → Cⁿ`. -/
  barContraction (n : ℕ) : C.cochain (n + 1) →ₗ[R] C.cochain n
  /-- `s ∘ δ⁰ = id`. -/
  barContraction_comp_coface_zero (n : ℕ) : barContraction n ∘ₗ C.coface n 0 = LinearMap.id
  /-- `s ∘ δ^{i+1} = δ^i ∘ s` for `i ≤ n`. -/
  barContraction_comp_coface_succ (n : ℕ) (i : Fin (n + 1)) :
    barContraction (n + 1) ∘ₗ C.coface (n + 1) i.succ.castSucc =
      C.coface n i.castSucc ∘ₗ barContraction n

namespace ExtraDegeneracy
variable {C}
/-- Connes' operator `B = N s (1 - λ) : Cⁿ⁺¹ → Cⁿ` associated to an extra degeneracy `s`. -/
def connesB (s : C.ExtraDegeneracy) (n : ℕ) : C.cochain (n + 1) →ₗ[R] C.cochain n :=
  C.cyclicNorm n ∘ₗ s.barContraction n ∘ₗ (1 - C.cyclicOp (n + 1))

theorem connesB_def (s : C.ExtraDegeneracy) (n : ℕ) :
    s.connesB n = C.cyclicNorm n ∘ₗ s.barContraction n ∘ₗ (1 - C.cyclicOp (n + 1)) := by rfl

theorem connesB_apply (s : C.ExtraDegeneracy) (n : ℕ) (x : C.cochain (n + 1)) :
    s.connesB n x = C.cyclicNorm n (s.barContraction n (x - C.cyclicOp (n + 1) x)) := by rfl

/-- The contraction `s` contracts the bar complex in degree zero: `s (b' x) = x`. -/
@[simp] theorem barContraction_barCoboundary_zero (s : C.ExtraDegeneracy) (x : C.cochain 0) :
    s.barContraction 0 (C.barCoboundary 0 x) = x := by
  rw [barCoboundary_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    Fin.castSucc_zero, ← LinearMap.comp_apply, s.barContraction_comp_coface_zero 0,
    LinearMap.id_apply]

/-- Contracting homotopy identity for the bar complex: `b' (s x) + s (b' x) = x`. -/
theorem barCoboundary_barContraction_add_barContraction_barCoboundary
    (s : C.ExtraDegeneracy) (n : ℕ) (x : C.cochain (n + 1)) :
    C.barCoboundary n (s.barContraction n x) +
      s.barContraction (n + 1) (C.barCoboundary (n + 1) x) = x := by
  rw [barCoboundary_apply, barCoboundary_apply, map_sum, Fin.sum_univ_succ (n := n + 1),
    map_zsmul, Fin.val_zero, pow_zero, one_smul, Fin.castSucc_zero, ← LinearMap.comp_apply,
    s.barContraction_comp_coface_zero (n + 1), LinearMap.id_apply]
  have hsum :
      ∑ i : Fin (n + 1), s.barContraction (n + 1)
          ((-1 : ℤ) ^ (i.succ : ℕ) • C.coface (n + 1) i.succ.castSucc x) =
        -(∑ i : Fin (n + 1),
          (-1 : ℤ) ^ (i : ℕ) • C.coface n i.castSucc (s.barContraction n x)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, ← LinearMap.comp_apply, s.barContraction_comp_coface_succ n i,
      LinearMap.comp_apply, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [hsum, add_comm x, ← add_assoc, add_neg_cancel, zero_add]

/-- Connes' operator `B` takes values in the cyclic cochains. -/
theorem connesB_mem_cyclicCochains (s : C.ExtraDegeneracy) {n : ℕ} (x : C.cochain (n + 1)) :
    s.connesB n x ∈ C.cyclicCochains n := C.cyclicNorm_mem_cyclicCochains _

/-- Connes' operator `B` vanishes on cyclic cochains. -/
theorem connesB_eq_zero_of_mem_cyclicCochains (s : C.ExtraDegeneracy) {n : ℕ}
    {x : C.cochain (n + 1)} (hx : x ∈ C.cyclicCochains (n + 1)) : s.connesB n x = 0 := by
  rw [connesB_apply, mem_cyclicCochains_iff.1 hx, sub_self, map_zero, map_zero]

@[simp] theorem connesB_connesB (s : C.ExtraDegeneracy) {n : ℕ} (x : C.cochain (n + 2)) :
    s.connesB n (s.connesB (n + 1) x) = 0 :=
  s.connesB_eq_zero_of_mem_cyclicCochains (s.connesB_mem_cyclicCochains x)

/-- Connes' operator `B` squares to zero (`B² = 0`). -/
theorem connesB_comp_connesB (s : C.ExtraDegeneracy) (n : ℕ) :
    s.connesB n ∘ₗ s.connesB (n + 1) = 0 := LinearMap.ext fun x ↦ s.connesB_connesB x

/-- Connes' operator `B` anticommutes with the coboundary: `b (B x) + B (b x) = 0`. -/
theorem coboundary_connesB_add_connesB_coboundary (s : C.ExtraDegeneracy) (n : ℕ)
    (x : C.cochain (n + 1)) :
    C.coboundary n (s.connesB n x) + s.connesB (n + 1) (C.coboundary (n + 1) x) = 0 := by
  have hN := LinearMap.congr_fun (C.coboundary_comp_cyclicNorm n)
    (s.barContraction n ((1 - C.cyclicOp (n + 1)) x))
  have hcyc := LinearMap.congr_fun (C.one_sub_cyclicOp_comp_coboundary (n + 1)) x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self] at hN hcyc
  rw [connesB_apply, connesB_apply, hN, hcyc, ← map_add,
    s.barCoboundary_barContraction_add_barContraction_barCoboundary, map_sub,
    ← mul_apply_eq_comp, C.cyclicNorm_mul_cyclicOp, sub_self]

theorem coboundary_comp_connesB_add_connesB_comp_coboundary (s : C.ExtraDegeneracy) (n : ℕ) :
    C.coboundary n ∘ₗ s.connesB n + s.connesB (n + 1) ∘ₗ C.coboundary (n + 1) = 0 :=
  LinearMap.ext fun x ↦ s.coboundary_connesB_add_connesB_coboundary n x

@[simp] theorem connesB_coboundary_zero (s : C.ExtraDegeneracy) (x : C.cochain 0) :
    s.connesB 0 (C.coboundary 0 x) = 0 :=
  s.connesB_eq_zero_of_mem_cyclicCochains (C.coboundary_mem_cyclicCochains (by simp))
end ExtraDegeneracy

/-! ### 5. Cocycles, coboundaries, cochain complexes, and cohomology -/
/-- The Hochschild `n`-cocycles: `n`-cochains killed by the coboundary `b`. -/
def hochschildCocycles (n : ℕ) : Submodule R (C.cochain n) := LinearMap.ker (C.coboundary n)

variable {C} in
@[simp] theorem mem_hochschildCocycles_iff {n : ℕ} {x : C.cochain n} :
    x ∈ C.hochschildCocycles n ↔ C.coboundary n x = 0 := LinearMap.mem_ker

/-- The Hochschild `n`-coboundaries: `⊥` in degree zero and `range (b_{n-1})` in degree `n`. -/
def hochschildCoboundaries : (n : ℕ) → Submodule R (C.cochain n)
  | 0 => ⊥ | n + 1 => LinearMap.range (C.coboundary n)

@[simp] theorem hochschildCoboundaries_zero : C.hochschildCoboundaries 0 = ⊥ := by rfl

theorem hochschildCoboundaries_succ (n : ℕ) :
    C.hochschildCoboundaries (n + 1) = LinearMap.range (C.coboundary n) := by rfl

variable {C} in
@[simp] theorem mem_hochschildCoboundaries_succ_iff {n : ℕ} {x : C.cochain (n + 1)} :
    x ∈ C.hochschildCoboundaries (n + 1) ↔ ∃ y, C.coboundary n y = x := LinearMap.mem_range

theorem hochschildCoboundaries_le_hochschildCocycles (n : ℕ) :
    C.hochschildCoboundaries n ≤ C.hochschildCocycles n := by
  cases n
  · simp
  · exact LinearMap.range_le_ker_iff.2 (C.coboundary_comp_coboundary _)

/-- The cyclic `n`-cocycles: cyclic `n`-cochains killed by the cyclic coboundary. -/
def cyclicCocycles (n : ℕ) : Submodule R (C.cyclicCochains n) :=
  LinearMap.ker (C.cyclicCoboundary n)

variable {C} in
@[simp] theorem mem_cyclicCocycles_iff {n : ℕ} {x : C.cyclicCochains n} :
    x ∈ C.cyclicCocycles n ↔ C.coboundary n x = 0 := by
  rw [cyclicCocycles, LinearMap.mem_ker, ← Subtype.coe_inj, coe_cyclicCoboundary_apply,
    ZeroMemClass.coe_zero]

/-- The cyclic `n`-coboundaries: `⊥` in degree zero and `range (cyclicCoboundary n)`. -/
def cyclicCoboundaries : (n : ℕ) → Submodule R (C.cyclicCochains n)
  | 0 => ⊥ | n + 1 => LinearMap.range (C.cyclicCoboundary n)

@[simp] theorem cyclicCoboundaries_zero : C.cyclicCoboundaries 0 = ⊥ := by rfl

theorem cyclicCoboundaries_succ (n : ℕ) :
    C.cyclicCoboundaries (n + 1) = LinearMap.range (C.cyclicCoboundary n) := by rfl

variable {C} in
@[simp] theorem mem_cyclicCoboundaries_succ_iff {n : ℕ} {x : C.cyclicCochains (n + 1)} :
    x ∈ C.cyclicCoboundaries (n + 1) ↔ ∃ y : C.cyclicCochains n, C.cyclicCoboundary n y = x :=
  LinearMap.mem_range

theorem cyclicCoboundaries_le_cyclicCocycles (n : ℕ) :
    C.cyclicCoboundaries n ≤ C.cyclicCocycles n := by
  cases n
  · simp
  · exact LinearMap.range_le_ker_iff.2 (C.cyclicCoboundary_comp_cyclicCoboundary _)

variable {C} in
/-- A cyclic cocycle is a Hochschild cocycle. -/
theorem mem_hochschildCocycles_of_mem_cyclicCocycles {n : ℕ} {x : C.cyclicCochains n}
    (hx : x ∈ C.cyclicCocycles n) : (x : C.cochain n) ∈ C.hochschildCocycles n :=
  mem_hochschildCocycles_iff.2 (mem_cyclicCocycles_iff.1 hx)

namespace ExtraDegeneracy
variable {C}
/-- Connes' operator `B` sends a Hochschild `(n + 1)`-cocycle to a cyclic `n`-cocycle. -/
theorem connesB_mem_cyclicCocycles (s : C.ExtraDegeneracy) {n : ℕ} {x : C.cochain (n + 1)}
    (hx : x ∈ C.hochschildCocycles (n + 1)) :
    (⟨s.connesB n x, s.connesB_mem_cyclicCochains x⟩ : C.cyclicCochains n) ∈
      C.cyclicCocycles n := by
  have h := s.coboundary_connesB_add_connesB_coboundary n x
  rw [mem_hochschildCocycles_iff.1 hx, map_zero, add_zero] at h
  exact mem_cyclicCocycles_iff.2 h

/-- Connes' operator `B` sends a Hochschild `(n + 1)`-coboundary to a cyclic `n`-coboundary. -/
theorem connesB_mem_cyclicCoboundaries (s : C.ExtraDegeneracy) {n : ℕ} {x : C.cochain (n + 1)}
    (hx : x ∈ C.hochschildCoboundaries (n + 1)) :
    (⟨s.connesB n x, s.connesB_mem_cyclicCochains x⟩ : C.cyclicCochains n) ∈
      C.cyclicCoboundaries n := by
  obtain ⟨y, rfl⟩ := mem_hochschildCoboundaries_succ_iff.1 hx
  cases n with
  | zero => simp
  | succ n =>
    refine mem_cyclicCoboundaries_succ_iff.2
      ⟨⟨s.connesB n (-y), s.connesB_mem_cyclicCochains _⟩, Subtype.ext ?_⟩
    simpa only [coe_cyclicCoboundary_apply, Subtype.coe_mk, map_neg, neg_eq_iff_add_eq_zero]
      using s.coboundary_connesB_add_connesB_coboundary n y
end ExtraDegeneracy
end Semiring

section Ring
variable {R : Type u} [CommRing R] (C : CocyclicCochainComplex R)
/-- The Hochschild cochain complex of `C` in `ModuleCat R`. -/
def hochschildComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (C.cochain n))
    (fun n ↦ ModuleCat.ofHom (C.coboundary n))
    fun _ ↦ ModuleCat.hom_ext (C.coboundary_comp_coboundary _)

/-- Identification of the degree-`n` term of `hochschildComplex` with `C.cochain n`. -/
def hochschildComplexXIso (n : ℕ) : C.hochschildComplex.X n ≅ ModuleCat.of R (C.cochain n) :=
  Iso.refl _

@[reassoc, elementwise] theorem hochschildComplex_d (n : ℕ) :
    C.hochschildComplex.d n (n + 1) ≫ (C.hochschildComplexXIso (n + 1)).hom =
      (C.hochschildComplexXIso n).hom ≫ ModuleCat.ofHom (C.coboundary n) := by
  simp [hochschildComplex, hochschildComplexXIso]

/-- The degree-`n` Hochschild cohomology module of `C`. -/
abbrev hochschildCohomology (n : ℕ) : ModuleCat R := C.hochschildComplex.homology n

private theorem mem_hochschildCocycles_iff_complex (n : ℕ) (x : C.cochain n) :
    x ∈ C.hochschildCocycles n ↔
      C.hochschildComplex.d n (n + 1) ((C.hochschildComplexXIso n).inv x) = 0 := by
  rw [mem_hochschildCocycles_iff,
    C.hochschildComplex.moduleCat_d_inv_eq_zero_iff C.coboundary C.hochschildComplex_d]

private theorem mem_hochschildCoboundaries_iff_complex (n : ℕ) (x : C.cochain n) :
    x ∈ C.hochschildCoboundaries n ↔
      ∃ y, C.hochschildComplex.d ((ComplexShape.up ℕ).prev n) n y =
        (C.hochschildComplexXIso n).inv x :=
  C.hochschildComplex.moduleCat_mem_iff_exists_d_eq_inv C.hochschildCoboundaries C.coboundary
    C.hochschildComplex_d C.hochschildCoboundaries_zero C.hochschildCoboundaries_succ n x

namespace hochschildCohomology
/-- The Hochschild cohomology class of a Hochschild cocycle. -/
def mk (C : CocyclicCochainComplex R) (n : ℕ) :
    C.hochschildCocycles n →ₗ[R] C.hochschildCohomology n :=
  C.hochschildComplex.moduleCatCohomologyClassOfIso C.cochain C.hochschildCocycles
    C.hochschildComplexXIso C.mem_hochschildCocycles_iff_complex n

theorem mk_eq_homologyπ {C : CocyclicCochainComplex R} {n : ℕ} (x : C.hochschildCocycles n)
    (z : C.hochschildComplex.cycles n)
    (hz : (C.hochschildComplexXIso n).hom (C.hochschildComplex.iCycles n z) = x) :
    mk C n x = C.hochschildComplex.homologyπ n z :=
  C.hochschildComplex.moduleCatCohomologyClassOfIso_eq_homologyπ C.cochain C.hochschildCocycles
    C.hochschildComplexXIso C.mem_hochschildCocycles_iff_complex x z hz

theorem mk_surjective (C : CocyclicCochainComplex R) (n : ℕ) : Function.Surjective (mk C n) :=
  C.hochschildComplex.moduleCatCohomologyClassOfIso_surjective C.cochain C.hochschildCocycles
    C.hochschildComplexXIso C.mem_hochschildCocycles_iff_complex n

@[simp] theorem mk_eq_zero_iff {C : CocyclicCochainComplex R} (n : ℕ) (x : C.hochschildCocycles n) :
    mk C n x = 0 ↔ (x : C.cochain n) ∈ C.hochschildCoboundaries n :=
  C.hochschildComplex.moduleCatCohomologyClassOfIso_eq_zero_iff C.cochain C.hochschildCocycles
    C.hochschildCoboundaries C.hochschildComplexXIso C.mem_hochschildCocycles_iff_complex
    C.mem_hochschildCoboundaries_iff_complex n x

theorem mk_eq_mk_iff {C : CocyclicCochainComplex R} (n : ℕ) (x y : C.hochschildCocycles n) :
    mk C n x = mk C n y ↔ (x : C.cochain n) - y ∈ C.hochschildCoboundaries n :=
  C.hochschildComplex.moduleCatCohomologyClassOfIso_eq_iff C.cochain C.hochschildCocycles
    C.hochschildCoboundaries C.hochschildComplexXIso C.mem_hochschildCocycles_iff_complex
    C.mem_hochschildCoboundaries_iff_complex n x y

/-- Identification of degree-zero Hochschild cohomology with `0`-cocycles. -/
def zeroEquiv (C : CocyclicCochainComplex R) :
    C.hochschildCocycles 0 ≃ₗ[R] C.hochschildCohomology 0 :=
  LinearEquiv.ofBijective (mk C 0)
    ⟨(injective_iff_map_eq_zero _).2 fun _ hx ↦ Subtype.ext <| by
      simpa [hochschildCoboundaries_zero] using hx, mk_surjective C 0⟩

@[simp] theorem zeroEquiv_apply (C : CocyclicCochainComplex R) (x : C.hochschildCocycles 0) :
    zeroEquiv C x = mk C 0 x := by rfl
variable {C} {N : Type*} [AddCommGroup N] [Module R N]
@[ext] theorem linearMap_ext {n : ℕ} {f g : C.hochschildCohomology n →ₗ[R] N}
    (h : f ∘ₗ mk C n = g ∘ₗ mk C n) : f = g :=
  LinearMap.ext fun z ↦ by obtain ⟨x, rfl⟩ := mk_surjective C n z; exact LinearMap.congr_fun h x

/-- A linear map on Hochschild cocycles vanishing on coboundaries descends to cohomology. -/
def desc (n : ℕ) (f : C.hochschildCocycles n →ₗ[R] N)
    (hf : ∀ x : C.hochschildCocycles n,
      (x : C.cochain n) ∈ C.hochschildCoboundaries n → f x = 0) :
    C.hochschildCohomology n →ₗ[R] N :=
  (mk C n).liftOfSurjective (mk_surjective C n)
    ⟨f, fun x hx ↦ LinearMap.mem_ker.2 (hf x ((mk_eq_zero_iff n x).1 (LinearMap.mem_ker.1 hx)))⟩

@[simp] theorem desc_mk (n : ℕ) (f : C.hochschildCocycles n →ₗ[R] N)
    (hf : ∀ x : C.hochschildCocycles n,
      (x : C.cochain n) ∈ C.hochschildCoboundaries n → f x = 0)
    (x : C.hochschildCocycles n) : desc n f hf (mk C n x) = f x :=
  LinearMap.equivOfSurjective_apply _ _

@[simp] theorem desc_comp_mk (n : ℕ) (f : C.hochschildCocycles n →ₗ[R] N)
    (hf : ∀ x : C.hochschildCocycles n,
      (x : C.cochain n) ∈ C.hochschildCoboundaries n → f x = 0) :
    desc n f hf ∘ₗ mk C n = f := LinearMap.ext (desc_mk n f hf)
end hochschildCohomology

/-- The cyclic cochain complex of `C` in `ModuleCat R`. -/
def cyclicComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (C.cyclicCochains n))
    (fun n ↦ ModuleCat.ofHom (C.cyclicCoboundary n))
    fun _ ↦ ModuleCat.hom_ext (C.cyclicCoboundary_comp_cyclicCoboundary _)

/-- Identification of the degree-`n` term of `cyclicComplex` with `C.cyclicCochains n`. -/
def cyclicComplexXIso (n : ℕ) : C.cyclicComplex.X n ≅ ModuleCat.of R (C.cyclicCochains n) :=
  Iso.refl _

@[reassoc, elementwise] theorem cyclicComplex_d (n : ℕ) :
    C.cyclicComplex.d n (n + 1) ≫ (C.cyclicComplexXIso (n + 1)).hom =
      (C.cyclicComplexXIso n).hom ≫ ModuleCat.ofHom (C.cyclicCoboundary n) := by
  simp [cyclicComplex, cyclicComplexXIso]

/-- The degree-`n` cyclic cohomology module of `C`. -/
abbrev cyclicCohomology (n : ℕ) : ModuleCat R := C.cyclicComplex.homology n

private theorem mem_cyclicCocycles_iff_complex (n : ℕ) (x : C.cyclicCochains n) :
    x ∈ C.cyclicCocycles n ↔
      C.cyclicComplex.d n (n + 1) ((C.cyclicComplexXIso n).inv x) = 0 := by
  rw [cyclicCocycles, LinearMap.mem_ker,
    C.cyclicComplex.moduleCat_d_inv_eq_zero_iff C.cyclicCoboundary C.cyclicComplex_d]

private theorem mem_cyclicCoboundaries_iff_complex (n : ℕ) (x : C.cyclicCochains n) :
    x ∈ C.cyclicCoboundaries n ↔
      ∃ y, C.cyclicComplex.d ((ComplexShape.up ℕ).prev n) n y = (C.cyclicComplexXIso n).inv x :=
  C.cyclicComplex.moduleCat_mem_iff_exists_d_eq_inv C.cyclicCoboundaries C.cyclicCoboundary
    C.cyclicComplex_d C.cyclicCoboundaries_zero C.cyclicCoboundaries_succ n x

namespace cyclicCohomology
/-- The cyclic cohomology class of a cyclic cocycle. -/
def mk (C : CocyclicCochainComplex R) (n : ℕ) :
    C.cyclicCocycles n →ₗ[R] C.cyclicCohomology n :=
  C.cyclicComplex.moduleCatCohomologyClassOfIso (fun n ↦ C.cyclicCochains n) C.cyclicCocycles
    C.cyclicComplexXIso C.mem_cyclicCocycles_iff_complex n

theorem mk_eq_homologyπ {C : CocyclicCochainComplex R} {n : ℕ} (x : C.cyclicCocycles n)
    (z : C.cyclicComplex.cycles n)
    (hz : (C.cyclicComplexXIso n).hom (C.cyclicComplex.iCycles n z) = x) :
    mk C n x = C.cyclicComplex.homologyπ n z :=
  C.cyclicComplex.moduleCatCohomologyClassOfIso_eq_homologyπ (fun n ↦ C.cyclicCochains n)
    C.cyclicCocycles C.cyclicComplexXIso C.mem_cyclicCocycles_iff_complex x z hz

theorem mk_surjective (C : CocyclicCochainComplex R) (n : ℕ) : Function.Surjective (mk C n) :=
  C.cyclicComplex.moduleCatCohomologyClassOfIso_surjective (fun n ↦ C.cyclicCochains n)
    C.cyclicCocycles C.cyclicComplexXIso C.mem_cyclicCocycles_iff_complex n

@[simp] theorem mk_eq_zero_iff {C : CocyclicCochainComplex R} (n : ℕ) (x : C.cyclicCocycles n) :
    mk C n x = 0 ↔ (x : C.cyclicCochains n) ∈ C.cyclicCoboundaries n :=
  C.cyclicComplex.moduleCatCohomologyClassOfIso_eq_zero_iff (fun n ↦ C.cyclicCochains n)
    C.cyclicCocycles C.cyclicCoboundaries C.cyclicComplexXIso C.mem_cyclicCocycles_iff_complex
    C.mem_cyclicCoboundaries_iff_complex n x

theorem mk_eq_mk_iff {C : CocyclicCochainComplex R} (n : ℕ) (x y : C.cyclicCocycles n) :
    mk C n x = mk C n y ↔ (x : C.cyclicCochains n) - y ∈ C.cyclicCoboundaries n :=
  C.cyclicComplex.moduleCatCohomologyClassOfIso_eq_iff (fun n ↦ C.cyclicCochains n)
    C.cyclicCocycles C.cyclicCoboundaries C.cyclicComplexXIso C.mem_cyclicCocycles_iff_complex
    C.mem_cyclicCoboundaries_iff_complex n x y

/-- Identification of degree-zero cyclic cohomology with cyclic `0`-cocycles. -/
def zeroEquiv (C : CocyclicCochainComplex R) : C.cyclicCocycles 0 ≃ₗ[R] C.cyclicCohomology 0 :=
  LinearEquiv.ofBijective (mk C 0)
    ⟨(injective_iff_map_eq_zero _).2 fun _ hx ↦ Subtype.ext <| by
      simpa [cyclicCoboundaries_zero] using hx, mk_surjective C 0⟩

@[simp] theorem zeroEquiv_apply (C : CocyclicCochainComplex R) (x : C.cyclicCocycles 0) :
    zeroEquiv C x = mk C 0 x := by rfl
variable {C} {N : Type*} [AddCommGroup N] [Module R N]
@[ext] theorem linearMap_ext {n : ℕ} {f g : C.cyclicCohomology n →ₗ[R] N}
    (h : f ∘ₗ mk C n = g ∘ₗ mk C n) : f = g :=
  LinearMap.ext fun z ↦ by obtain ⟨x, rfl⟩ := mk_surjective C n z; exact LinearMap.congr_fun h x

/-- A linear map on cyclic cocycles vanishing on cyclic coboundaries descends to cohomology. -/
def desc (n : ℕ) (f : C.cyclicCocycles n →ₗ[R] N)
    (hf : ∀ x : C.cyclicCocycles n,
      (x : C.cyclicCochains n) ∈ C.cyclicCoboundaries n → f x = 0) :
    C.cyclicCohomology n →ₗ[R] N :=
  (mk C n).liftOfSurjective (mk_surjective C n)
    ⟨f, fun x hx ↦ LinearMap.mem_ker.2 (hf x ((mk_eq_zero_iff n x).1 (LinearMap.mem_ker.1 hx)))⟩

@[simp] theorem desc_mk (n : ℕ) (f : C.cyclicCocycles n →ₗ[R] N)
    (hf : ∀ x : C.cyclicCocycles n,
      (x : C.cyclicCochains n) ∈ C.cyclicCoboundaries n → f x = 0)
    (x : C.cyclicCocycles n) : desc n f hf (mk C n x) = f x :=
  LinearMap.equivOfSurjective_apply _ _

@[simp] theorem desc_comp_mk (n : ℕ) (f : C.cyclicCocycles n →ₗ[R] N)
    (hf : ∀ x : C.cyclicCocycles n,
      (x : C.cyclicCochains n) ∈ C.cyclicCoboundaries n → f x = 0) :
    desc n f hf ∘ₗ mk C n = f := LinearMap.ext (desc_mk n f hf)
end cyclicCohomology

/-- Inclusion of the cyclic cochain complex into the Hochschild cochain complex. -/
def cyclicComplexι : C.cyclicComplex ⟶ C.hochschildComplex where
  f n := (C.cyclicComplexXIso n).hom ≫ ModuleCat.ofHom (C.cyclicCochains n).subtype ≫
    (C.hochschildComplexXIso n).inv
  comm' := by
    rintro n _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    apply (ModuleCat.mono_iff_injective (C.hochschildComplexXIso (n + 1)).hom).1 inferInstance
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hochschildComplex_d_apply,
      Iso.inv_hom_id_apply, cyclicComplex_d_apply, ModuleCat.hom_ofHom, Submodule.subtype_apply]
    exact (C.coe_cyclicCoboundary_apply n x).symm

@[reassoc, elementwise] theorem cyclicComplexι_f (n : ℕ) :
    C.cyclicComplexι.f n ≫ (C.hochschildComplexXIso n).hom =
      (C.cyclicComplexXIso n).hom ≫ ModuleCat.ofHom (C.cyclicCochains n).subtype := by
  simp [cyclicComplexι]

/-- The map `I : HCⁿ(C) → HHⁿ(C)` induced on cohomology by `cyclicComplexι`. -/
def toHochschild (n : ℕ) : C.cyclicCohomology n ⟶ C.hochschildCohomology n :=
  HomologicalComplex.homologyMap C.cyclicComplexι n

theorem toHochschild_def (n : ℕ) :
    C.toHochschild n = HomologicalComplex.homologyMap C.cyclicComplexι n := by rfl

@[simp] theorem toHochschild_mk {n : ℕ} (x : C.cyclicCocycles n) :
    C.toHochschild n (cyclicCohomology.mk C n x) =
      hochschildCohomology.mk C n ⟨x, mem_hochschildCocycles_of_mem_cyclicCocycles x.property⟩ := by
  have hx := (C.mem_cyclicCocycles_iff_complex n x.val).1 x.property
  rw [toHochschild, cyclicCohomology.mk_eq_homologyπ x
    (C.cyclicComplex.moduleCatCyclesMk _ (n + 1) (CochainComplex.next ℕ n) hx)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply])]
  refine (HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk _ _ _ _ hx).trans
    (hochschildCohomology.mk_eq_homologyπ _ _ ?_).symm
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk, cyclicComplexι_f_apply, Iso.inv_hom_id_apply]

/-- In degree zero, `toHochschild` is an isomorphism. -/
instance isIso_toHochschild_zero : IsIso (C.toHochschild 0) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := cyclicCohomology.mk_surjective C 0 x
    obtain ⟨y, rfl⟩ := cyclicCohomology.mk_surjective C 0 y
    rw [toHochschild_mk, toHochschild_mk, hochschildCohomology.mk_eq_mk_iff,
      hochschildCoboundaries_zero, Submodule.mem_bot, sub_eq_zero] at hxy
    rw [cyclicCohomology.mk_eq_mk_iff, cyclicCoboundaries_zero, Submodule.mem_bot, sub_eq_zero]
    exact Subtype.ext hxy
  · obtain ⟨x, rfl⟩ := hochschildCohomology.mk_surjective C 0 x
    refine ⟨cyclicCohomology.mk C 0 ⟨⟨x, by simp⟩,
      mem_cyclicCocycles_iff.2 (mem_hochschildCocycles_iff.1 x.property)⟩, by rw [toHochschild_mk]⟩

/-- In degree one, `toHochschild` is injective. -/
theorem injective_toHochschild_one : Function.Injective (C.toHochschild 1) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := cyclicCohomology.mk_surjective C 1 x
  rw [toHochschild_mk, hochschildCohomology.mk_eq_zero_iff,
    mem_hochschildCoboundaries_succ_iff] at hx
  obtain ⟨y, hy⟩ := hx
  rw [cyclicCohomology.mk_eq_zero_iff, mem_cyclicCoboundaries_succ_iff]
  exact ⟨⟨y, by simp⟩, Subtype.ext (by rw [coe_cyclicCoboundary_apply, hy])⟩

namespace ExtraDegeneracy
variable {C}
private def connesBCocycles (s : C.ExtraDegeneracy) (n : ℕ) :
    C.hochschildCocycles (n + 1) →ₗ[R] C.cyclicCocycles n :=
  LinearMap.codRestrict _
    (LinearMap.codRestrict _ (s.connesB n) s.connesB_mem_cyclicCochains ∘ₗ
      (C.hochschildCocycles (n + 1)).subtype)
    fun x ↦ s.connesB_mem_cyclicCocycles x.property

/-- The map `B : HHⁿ⁺¹(C) → HCⁿ(C)` induced on cohomology by Connes' operator `B`. -/
def connesBMap (s : C.ExtraDegeneracy) (n : ℕ) :
    C.hochschildCohomology (n + 1) ⟶ C.cyclicCohomology n :=
  ModuleCat.ofHom (X := C.hochschildCohomology (n + 1)) (Y := C.cyclicCohomology n) <|
    hochschildCohomology.desc (n + 1) (cyclicCohomology.mk C n ∘ₗ s.connesBCocycles n)
      fun _ hx ↦ (cyclicCohomology.mk_eq_zero_iff n _).2 (s.connesB_mem_cyclicCoboundaries hx)

@[simp] theorem connesBMap_mk (s : C.ExtraDegeneracy) {n : ℕ} (x : C.hochschildCocycles (n + 1)) :
    s.connesBMap n (hochschildCohomology.mk C (n + 1) x) =
      cyclicCohomology.mk C n
        ⟨⟨s.connesB n x, s.connesB_mem_cyclicCochains _⟩,
          s.connesB_mem_cyclicCocycles x.property⟩ := by
  rw [connesBMap]
  exact hochschildCohomology.desc_mk (n + 1) _
    (fun _ hx ↦ (cyclicCohomology.mk_eq_zero_iff n _).2 (s.connesB_mem_cyclicCoboundaries hx)) x

/-- The composite `B ∘ I : HCⁿ⁺¹(C) → HHⁿ⁺¹(C) → HCⁿ(C)` vanishes. -/
@[reassoc (attr := simp)] theorem toHochschild_comp_connesBMap (s : C.ExtraDegeneracy) (n : ℕ) :
    C.toHochschild (n + 1) ≫ s.connesBMap n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  obtain ⟨x, rfl⟩ := cyclicCohomology.mk_surjective C (n + 1) z
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, toHochschild_mk, connesBMap_mk,
    ModuleCat.hom_zero, LinearMap.zero_apply, cyclicCohomology.mk_eq_zero_iff]
  convert Submodule.zero_mem _; ext1; exact s.connesB_eq_zero_of_mem_cyclicCochains x.val.property
end ExtraDegeneracy
end Ring

/-! ### 6. Constant ground-module witness -/
section Witness
/-- The constant cocyclic cochain complex associated to an `R`-module `M`, with `Cⁿ = M`,
coface operators `δⁱ = id`, and cyclic operators `λ = (-1)ⁿ • id`. -/
def constComplex (R : Type u) (M : Type v) [CommSemiring R] [AddCommGroup M] [Module R M] :
    CocyclicCochainComplex R where
  cochain _ := M
  addCommGroup _ := inferInstance
  module _ := inferInstance
  coface _ _ := LinearMap.id
  cyclicOp n := (-1 : ℤ) ^ n • (1 : Module.End R M)
  coface_comp_coface _ := rfl
  cyclicOp_pow n := by
    rw [smul_pow, one_pow, ← pow_mul, (Nat.even_mul_succ_self n).neg_one_pow, one_smul]
  cyclicOp_coface_zero n := by ext x; simp
  cyclicOp_coface_succ n i := by ext x; simp [pow_succ, neg_smul]

/-- The canonical extra degeneracy on `constComplex R M` given by `s = id`. -/
def constExtraDegeneracy (R : Type u) (M : Type v) [CommSemiring R] [AddCommGroup M]
    [Module R M] : (constComplex R M).ExtraDegeneracy where
  barContraction _ := LinearMap.id
  barContraction_comp_coface_zero _ := rfl
  barContraction_comp_coface_succ _ _ := rfl
end Witness

end CocyclicCochainComplex
end Homology
