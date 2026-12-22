module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Analysis.Toeplitz.TorusFourier

import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Multilevel Kronecker Products, Anti-Identities, and Multilevel Toeplitz Matrices

This module develops multilevel index flattening, multilevel Kronecker products of matrices,
shift and anti-identity (exchange) matrices, and multilevel Toeplitz matrices over `ℂ` and `ℝ`,
including their Kronecker tensor factorization, real symmetrization, and Schatten-1 (trace-norm)
$L^1$ bound.

## Main declarations

* **Multilevel indexing and Kronecker products (`Matrix`)**: `Matrix.multiIdxEquivFin`,
  `Matrix.multiIdxEquivFin_rev`, `Matrix.kronProd`, `Matrix.kronProd_def`,
  `Matrix.kronProd_apply_multiIdxEquivFin`, `Matrix.kronProd_mul`, `Matrix.kronProd_one`,
  `Matrix.kronProd_transpose`, `Matrix.kronProd_conjTranspose`, `Matrix.kronProd_fin_one`, and
  `Matrix.kronProd_fin_two`.
* **Shift and anti-identity matrices (`Matrix`)**: `Matrix.shiftMatrix`,
  `Matrix.shiftMatrix_def`, `Matrix.shiftMatrix_apply`, `Matrix.shiftMatrix_zero`,
  `Matrix.antiIdentity`, `Matrix.antiIdentity_def`, `Matrix.antiIdentity_apply`,
  `Matrix.antiIdentity_transpose`, `Matrix.antiIdentity_mul_self`,
  `Matrix.antiIdentity_mul_apply`, `Matrix.mul_antiIdentity_apply`,
  `Matrix.antiIdentity_mem_orthogonalGroup`, `Matrix.antiIdentity_complex_transpose`,
  `Matrix.isHermitian_antiIdentity_complex`, `Matrix.antiIdentity_complex_mul_self`,
  `Matrix.antiIdentity_complex_mul_apply`, `Matrix.mul_antiIdentity_complex_apply`,
  `Matrix.antiIdentity_complex_mem_unitaryGroup`, and `Matrix.kronProd_antiIdentity`.
* **Multilevel Toeplitz and symmetrized Toeplitz matrices (`Matrix`)**:
  `Matrix.multilevelToeplitz`, `Matrix.multilevelToeplitz_def`,
  `Matrix.multilevelToeplitz_apply_multiIdxEquivFin`, `Matrix.toeplitz1D`,
  `Matrix.toeplitz1D_def`, `Matrix.toeplitz1D_apply`, `Matrix.multilevelToeplitz_eq_sum_shift`,
  `Matrix.multilevelToeplitz_kronProd`, `Matrix.multilevelToeplitz_zero`,
  `Matrix.multilevelToeplitz_add`, `Matrix.multilevelToeplitz_smul`,
  `Matrix.multilevelToeplitz_sub`, `Matrix.isHermitian_multilevelToeplitz_of_real`,
  `Matrix.realSymmetrizedToeplitz`, `Matrix.realSymmetrizedToeplitz_def`,
  `Matrix.isSymm_realSymmetrizedToeplitz`, `Matrix.map_ofReal_realSymmetrizedToeplitz`,
  `Matrix.isHermitian_antiIdentity_mul_multilevelToeplitz`, and
  `Matrix.schattenNorm_one_multilevelToeplitz_le`.

## References

* Paola Ferrari, Isabella Furci, Stefano Serra-Capizzano, *Multilevel symmetrized Toeplitz
  structures and spectral distribution results for the related matrix-sequences*,
  arXiv:2011.10835 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal Kronecker Matrix

namespace Matrix

/-! ### 1. Multilevel Indexing and Kronecker Products -/

section MultiIdxAndKron

/-- Canonical recursive equivalence between multi-indices `∀ i : Fin k, Fin (n i)` and flat
indices `Fin (∏ i : Fin k, n i)` via `Fin.cons` and `finProdFinEquiv`. -/
@[expose] def multiIdxEquivFin :
    {k : ℕ} → (n : Fin k → ℕ) → (∀ i : Fin k, Fin (n i)) ≃ Fin (∏ i : Fin k, n i)
  | 0, n =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun i ↦ Fin.ext (Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (by simpa [Fin.prod_univ_zero] using i.isLt))).symm }
  | k + 1, n =>
    let eHead : (∀ i : Fin (k + 1), Fin (n i)) ≃ Fin (n 0) × (∀ j : Fin k, Fin (n j.succ)) :=
      { toFun := fun a ↦ (a 0, fun j ↦ a j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun a ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl }
    let eRec : Fin (n 0) × (∀ j : Fin k, Fin (n j.succ)) ≃
        Fin (n 0) × Fin (∏ j : Fin k, n j.succ) :=
      Equiv.prodCongr (Equiv.refl _) (multiIdxEquivFin fun j ↦ n j.succ)
    let eProd : Fin (n 0) × Fin (∏ j : Fin k, n j.succ) ≃ Fin (∏ i : Fin (k + 1), n i) :=
      finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ n).symm)
    (eHead.trans eRec).trans eProd

private lemma val_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = (j : ℕ) + n * (i : ℕ) := rfl

private lemma val_multiIdxEquivFin_zero (n : Fin 0 → ℕ) (a : ∀ i : Fin 0, Fin (n i)) :
    (multiIdxEquivFin n a).val = 0 := rfl

private lemma val_multiIdxEquivFin_succ {k : ℕ} (n : Fin (k + 1) → ℕ)
    (a : ∀ i : Fin (k + 1), Fin (n i)) :
    (multiIdxEquivFin n a).val =
      (multiIdxEquivFin (fun j ↦ n j.succ) (fun j ↦ a j.succ)).val +
        (∏ j : Fin k, n j.succ) * (a 0).val := rfl

private lemma finProdFinEquiv_rev {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).rev = finProdFinEquiv (i.rev, j.rev) := by
  ext
  simp only [Fin.val_rev, val_finProdFinEquiv]
  have hi := i.isLt; have hj := j.isLt
  have hlt : (j : ℕ) + n * (i : ℕ) < m * n := (finProdFinEquiv (i, j)).isLt
  zify
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

/-- Reversal `Fin.rev` commutes with `Matrix.multiIdxEquivFin`. -/
theorem multiIdxEquivFin_rev {k : ℕ} (n : Fin k → ℕ) (a : ∀ i : Fin k, Fin (n i)) :
    (multiIdxEquivFin n a).rev = multiIdxEquivFin n (fun i ↦ (a i).rev) := by
  induction k with
  | zero => ext; simp [val_multiIdxEquivFin_zero]
  | succ k ih =>
    ext
    simp only [Fin.val_rev, val_multiIdxEquivFin_succ]
    have hrec := congrArg Fin.val (ih (fun j ↦ n j.succ) (fun j ↦ a j.succ))
    simp only [Fin.val_rev] at hrec
    have hfp := congrArg Fin.val
      (finProdFinEquiv_rev (a 0) (multiIdxEquivFin (fun j ↦ n j.succ) (fun j ↦ a j.succ)))
    simp only [Fin.val_rev, val_finProdFinEquiv] at hfp
    rw [Fin.prod_univ_succ, hfp, hrec]

/-- Multilevel Kronecker product of square matrices `A i : Matrix (Fin (n i)) (Fin (n i)) R`,
flattened to `Fin (∏ i, n i)` via `Matrix.multiIdxEquivFin`. -/
def kronProd {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) R :=
  (Matrix.of fun a b ↦ ∏ i : Fin k, A i (a i) (b i)).reindex
    (multiIdxEquivFin n) (multiIdxEquivFin n)

theorem kronProd_def {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    kronProd A = (Matrix.of fun a b ↦ ∏ i : Fin k, A i (a i) (b i)).reindex
      (multiIdxEquivFin n) (multiIdxEquivFin n) := by rfl

@[simp]
theorem kronProd_apply_multiIdxEquivFin {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) (a b : ∀ i : Fin k, Fin (n i)) :
    kronProd A (multiIdxEquivFin n a) (multiIdxEquivFin n b) = ∏ i : Fin k, A i (a i) (b i) := by
  simp [kronProd_def]

/-- Mixed-product property for `Matrix.kronProd`. -/
theorem kronProd_mul {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A B : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    kronProd (fun i ↦ A i * B i) = kronProd A * kronProd B := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [kronProd_apply_multiIdxEquivFin, Matrix.mul_apply, ← (multiIdxEquivFin n).sum_comp]
  simp only [kronProd_apply_multiIdxEquivFin]
  calc ∏ i : Fin k, (A i * B i) (a i) (b i)
      = ∏ i : Fin k, ∑ c : Fin (n i), A i (a i) c * B i c (b i) :=
        Finset.prod_congr rfl fun i _ ↦ Matrix.mul_apply
    _ = ∑ g : (∀ i : Fin k, Fin (n i)), ∏ i : Fin k, A i (a i) (g i) * B i (g i) (b i) :=
        (Fintype.prod_sum fun i c ↦ A i (a i) c * B i c (b i))
    _ = ∑ g : (∀ i : Fin k, Fin (n i)),
          (∏ i : Fin k, A i (a i) (g i)) * ∏ i : Fin k, B i (g i) (b i) :=
        Finset.sum_congr rfl fun g _ ↦ Finset.prod_mul_distrib

@[simp]
theorem kronProd_one {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R] :
    kronProd (fun i : Fin k ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) R)) = 1 := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [kronProd_apply_multiIdxEquivFin, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : multiIdxEquivFin n a ≠ multiIdxEquivFin n b := (multiIdxEquivFin n).injective.ne hab
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

@[simp]
theorem kronProd_transpose {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    (kronProd A)ᵀ = kronProd (fun i ↦ (A i)ᵀ) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [transpose_apply]

@[simp]
theorem kronProd_conjTranspose {k : ℕ} {n : Fin k → ℕ} {R : Type*} [CommRing R] [StarRing R]
    (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    (kronProd A)ᴴ = kronProd (fun i ↦ (A i)ᴴ) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [conjTranspose_apply, star_prod]

/-- Mapping a ring homomorphism entrywise commutes with `Matrix.kronProd`. -/
theorem kronProd_map {k : ℕ} {n : Fin k → ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : ∀ i : Fin k, Matrix (Fin (n i)) (Fin (n i)) R) :
    (kronProd A).map f = kronProd (fun i ↦ (A i).map f) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [map_prod]

/-- On `Fin 1`, `Matrix.kronProd` agrees with `A 0` under `finCongr (Fin.prod_univ_one n)`. -/
theorem kronProd_fin_one {n : Fin 1 → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin 1, Matrix (Fin (n i)) (Fin (n i)) R) :
    (kronProd A).reindex (finCongr (Fin.prod_univ_one n)) (finCongr (Fin.prod_univ_one n)) =
      A 0 := by
  ext i j
  let a : ∀ l : Fin 1, Fin (n l) := fun l ↦ Fin.cast (congrArg n (Fin.eq_zero l).symm) i
  let b : ∀ l : Fin 1, Fin (n l) := fun l ↦ Fin.cast (congrArg n (Fin.eq_zero l).symm) j
  have ha0 : a 0 = i := by simp [a]
  have hb0 : b 0 = j := by simp [b]
  have hmi (u : ∀ l : Fin 1, Fin (n l)) :
      finCongr (Fin.prod_univ_one n) (multiIdxEquivFin n u) = u 0 := by
    ext
    rw [finCongr_apply, Fin.val_cast, val_multiIdxEquivFin_succ]
    have h0 : (multiIdxEquivFin (fun j : Fin 0 ↦ n j.succ) (fun j : Fin 0 ↦ u j.succ)).val = 0 :=
      rfl
    rw [h0, Fin.prod_univ_zero, one_mul, zero_add]
  have hai : (finCongr (Fin.prod_univ_one n)).symm i = multiIdxEquivFin n a :=
    (Equiv.symm_apply_eq _).mpr (by rw [hmi a, ha0])
  have hbj : (finCongr (Fin.prod_univ_one n)).symm j = multiIdxEquivFin n b :=
    (Equiv.symm_apply_eq _).mpr (by rw [hmi b, hb0])
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hai, hbj, kronProd_apply_multiIdxEquivFin,
    Fin.prod_univ_one, ha0, hb0]

/-- On `Fin 2`, `Matrix.kronProd` agrees with
`(A 0 ⊗ₖ A 1).reindex finProdFinEquiv finProdFinEquiv`. -/
theorem kronProd_fin_two {n : Fin 2 → ℕ} {R : Type*} [CommRing R]
    (A : ∀ i : Fin 2, Matrix (Fin (n i)) (Fin (n i)) R) :
    (kronProd A).reindex (finCongr (Fin.prod_univ_two n)) (finCongr (Fin.prod_univ_two n)) =
      (A 0 ⊗ₖ A 1).reindex finProdFinEquiv finProdFinEquiv := by
  ext x y
  obtain ⟨⟨i₀, i₁⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j₀, j₁⟩, rfl⟩ := finProdFinEquiv.surjective y
  let a : ∀ l : Fin 2, Fin (n l) := fun l ↦ match l with | 0 => i₀ | 1 => i₁
  let b : ∀ l : Fin 2, Fin (n l) := fun l ↦ match l with | 0 => j₀ | 1 => j₁
  have hmi (u : ∀ l : Fin 2, Fin (n l)) :
      finCongr (Fin.prod_univ_two n) (multiIdxEquivFin n u) = finProdFinEquiv (u 0, u 1) := by
    ext
    rw [finCongr_apply, Fin.val_cast, val_finProdFinEquiv, val_multiIdxEquivFin_succ,
      val_multiIdxEquivFin_succ]
    have h0 :
        (multiIdxEquivFin (fun j : Fin 0 ↦ n j.succ.succ) (fun j : Fin 0 ↦ u j.succ.succ)).val =
          0 := rfl
    rw [h0, Fin.prod_univ_one, Fin.prod_univ_zero, one_mul, zero_add]
    rfl
  have ha0 : (finCongr (Fin.prod_univ_two n)).symm (finProdFinEquiv (i₀, i₁)) =
      multiIdxEquivFin n a := (Equiv.symm_apply_eq _).mpr (by rw [hmi a])
  have hb0 : (finCongr (Fin.prod_univ_two n)).symm (finProdFinEquiv (j₀, j₁)) =
      multiIdxEquivFin n b := (Equiv.symm_apply_eq _).mpr (by rw [hmi b])
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, ha0, hb0, kronProd_apply_multiIdxEquivFin,
    Fin.prod_univ_two, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Matrix.kronecker_apply]

end MultiIdxAndKron

/-! ### 2. Shift and Anti-Identity Matrices -/

section ShiftAndAntiIdentity

/-- The `n × n` Toeplitz shift matrix at lag `j : ℤ`. -/
def shiftMatrix (n : ℕ) (j : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun l h ↦ if (l.val : ℤ) - (h.val : ℤ) = j then 1 else 0

theorem shiftMatrix_def (n : ℕ) (j : ℤ) :
    shiftMatrix n j = Matrix.of fun l h ↦ if (l.val : ℤ) - (h.val : ℤ) = j then 1 else 0 := by rfl

@[simp, grind =]
theorem shiftMatrix_apply (n : ℕ) (j : ℤ) (l h : Fin n) :
    shiftMatrix n j l h = if (l.val : ℤ) - (h.val : ℤ) = j then 1 else 0 := by rfl

@[simp]
theorem shiftMatrix_zero (n : ℕ) : shiftMatrix n 0 = 1 := by
  ext l h; simp only [shiftMatrix_apply, Matrix.one_apply, sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]

/-- The `n × n` real anti-identity (exchange) matrix with `1` at `(h, l)` iff `h = l.rev`. -/
def antiIdentity (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h l ↦ if h = l.rev then 1 else 0

theorem antiIdentity_def (n : ℕ) :
    antiIdentity n = Matrix.of fun h l ↦ if h = l.rev then 1 else 0 := by rfl

@[simp, grind =]
theorem antiIdentity_apply (n : ℕ) (h l : Fin n) :
    antiIdentity n h l = if h = l.rev then 1 else 0 := by rfl

@[simp, grind =]
theorem antiIdentity_transpose (n : ℕ) : (antiIdentity n)ᵀ = antiIdentity n := by
  ext h l; simp only [transpose_apply, antiIdentity_apply]
  have hiff : l = h.rev ↔ h = l.rev := by rw [← Fin.rev_eq_iff, eq_comm]
  simp [hiff]

@[simp]
theorem antiIdentity_mul_self (n : ℕ) : antiIdentity n * antiIdentity n = 1 := by
  ext h l
  simp only [Matrix.mul_apply, antiIdentity_apply, ite_mul, one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_eq_single h.rev]
  · simp [Fin.rev_rev]
  · intro m _ hm; simp [show h ≠ m.rev from fun heq ↦ hm (by rw [heq, Fin.rev_rev])]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `Matrix.antiIdentity n` belongs to the real orthogonal group `O(n)`. -/
theorem antiIdentity_mem_orthogonalGroup (n : ℕ) :
    antiIdentity n ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff', antiIdentity_transpose, antiIdentity_mul_self]

/-- Left multiplication by `Matrix.antiIdentity m` reverses the row index via `Fin.rev`. -/
theorem antiIdentity_mul_apply {m : ℕ} {κ : Type*} (A : Matrix (Fin m) κ ℝ)
    (h : Fin m) (l : κ) : (antiIdentity m * A) h l = A h.rev l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single h.rev]
  · simp [antiIdentity_apply]
  · intro r _ hr
    simp [antiIdentity_apply, show h ≠ r.rev from fun heq ↦ hr (by rw [heq, Fin.rev_rev])]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Right multiplication by `Matrix.antiIdentity m` reverses the column index via `Fin.rev`. -/
theorem mul_antiIdentity_apply {m : ℕ} {ι : Type*} (A : Matrix ι (Fin m) ℝ)
    (h : ι) (l : Fin m) : (A * antiIdentity m) h l = A h l.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l.rev]
  · simp [antiIdentity_apply]
  · intro r _ hr
    simp [antiIdentity_apply, hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The complexification of `Matrix.antiIdentity n` is symmetric. -/
theorem antiIdentity_complex_transpose (n : ℕ) :
    ((antiIdentity n).map Complex.ofReal)ᵀ = (antiIdentity n).map Complex.ofReal := by
  rw [← Matrix.transpose_map, antiIdentity_transpose]

/-- The complexification of `Matrix.antiIdentity n` is Hermitian. -/
theorem isHermitian_antiIdentity_complex (n : ℕ) :
    ((antiIdentity n).map Complex.ofReal).IsHermitian := by
  ext h l
  simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal,
    antiIdentity_apply]
  have hiff : l = h.rev ↔ h = l.rev := by rw [← Fin.rev_eq_iff, eq_comm]
  simp [hiff]

/-- The complexification of `Matrix.antiIdentity n` is an involution under multiplication. -/
theorem antiIdentity_complex_mul_self (n : ℕ) :
    (antiIdentity n).map Complex.ofReal * (antiIdentity n).map Complex.ofReal = 1 := by
  rw [show (antiIdentity n).map Complex.ofReal =
      (antiIdentity n).map Complex.ofRealHom from rfl,
    ← Matrix.map_mul, antiIdentity_mul_self,
    Matrix.map_one Complex.ofRealHom (RingHom.map_zero _) (RingHom.map_one _)]

/-- Left multiplication by the complexified `Matrix.antiIdentity m` reverses the row index via
`Fin.rev`. -/
theorem antiIdentity_complex_mul_apply {m : ℕ} {κ : Type*} (A : Matrix (Fin m) κ ℂ)
    (h : Fin m) (l : κ) : ((antiIdentity m).map Complex.ofReal * A) h l = A h.rev l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single h.rev]
  · simp [antiIdentity_apply]
  · intro r _ hr
    simp [antiIdentity_apply, show h ≠ r.rev from fun heq ↦ hr (by rw [heq, Fin.rev_rev])]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Right multiplication by the complexified `Matrix.antiIdentity m` reverses the column index via
`Fin.rev`. -/
theorem mul_antiIdentity_complex_apply {m : ℕ} {ι : Type*} (A : Matrix ι (Fin m) ℂ)
    (h : ι) (l : Fin m) : (A * (antiIdentity m).map Complex.ofReal) h l = A h l.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l.rev]
  · simp [antiIdentity_apply]
  · intro r _ hr
    simp [antiIdentity_apply, hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The complexification of `Matrix.antiIdentity n` belongs to the unitary group `U(n)`. -/
theorem antiIdentity_complex_mem_unitaryGroup (n : ℕ) :
    (antiIdentity n).map Complex.ofReal ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (isHermitian_antiIdentity_complex n).eq, antiIdentity_complex_mul_self]

/-- The multilevel Kronecker product of anti-identity matrices equals the product-size
anti-identity matrix. -/
theorem kronProd_antiIdentity {k : ℕ} (n : Fin k → ℕ) :
    kronProd (fun i : Fin k ↦ antiIdentity (n i)) = antiIdentity (∏ i, n i) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [kronProd_apply_multiIdxEquivFin, antiIdentity_apply, multiIdxEquivFin_rev]
  by_cases hab : a = fun i ↦ (b i).rev
  · simp [hab]
  · have hne : multiIdxEquivFin n a ≠ multiIdxEquivFin n (fun i ↦ (b i).rev) :=
      (multiIdxEquivFin n).injective.ne hab
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [antiIdentity_apply, hi])

end ShiftAndAntiIdentity

/-! ### 3. Multilevel Toeplitz Matrices and Schatten-1 Trace-Norm Bound -/

section MultilevelToeplitz

/-- Multilevel Toeplitz matrix `T_n(f)` of dimension `(∏ i, n i) × (∏ i, n i)` generated by
`f : (Fin k → ℝ) → ℂ`, with multi-indexed entry `(a, b) ↦ torusFourierCoeff f (a - b)`. -/
def multilevelToeplitz {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℂ :=
  (Matrix.of fun a b : (∀ i : Fin k, Fin (n i)) ↦
      MeasureTheory.torusFourierCoeff f (fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ))).reindex
    (multiIdxEquivFin n) (multiIdxEquivFin n)

theorem multilevelToeplitz_def {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    multilevelToeplitz n f = (Matrix.of fun a b : (∀ i : Fin k, Fin (n i)) ↦
      MeasureTheory.torusFourierCoeff f (fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ))).reindex
        (multiIdxEquivFin n) (multiIdxEquivFin n) := by rfl

@[simp]
theorem multilevelToeplitz_apply_multiIdxEquivFin {k : ℕ} (n : Fin k → ℕ)
    (f : (Fin k → ℝ) → ℂ) (a b : ∀ i : Fin k, Fin (n i)) :
    multilevelToeplitz n f (multiIdxEquivFin n a) (multiIdxEquivFin n b) =
      MeasureTheory.torusFourierCoeff f (fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)) := by
  simp [multilevelToeplitz_def]

/-- One-dimensional `m × m` Toeplitz matrix generated by `g : ℝ → ℂ`. -/
def toeplitz1D (m : ℕ) (g : ℝ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun h l : Fin m ↦ MeasureTheory.fourierCoeff1D g ((h.val : ℤ) - (l.val : ℤ))

theorem toeplitz1D_def (m : ℕ) (g : ℝ → ℂ) :
    toeplitz1D m g =
      Matrix.of fun h l : Fin m ↦ MeasureTheory.fourierCoeff1D g ((h.val : ℤ) - (l.val : ℤ)) := by
  rfl

@[simp, grind =]
theorem toeplitz1D_apply (m : ℕ) (g : ℝ → ℂ) (h l : Fin m) :
    toeplitz1D m g h l = MeasureTheory.fourierCoeff1D g ((h.val : ℤ) - (l.val : ℤ)) := by rfl

/-- Shift-matrix expansion of `Matrix.multilevelToeplitz n f` over `MeasureTheory.boxFreqSet n`. -/
theorem multilevelToeplitz_eq_sum_shift {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    multilevelToeplitz n f = ∑ j ∈ MeasureTheory.boxFreqSet n,
      MeasureTheory.torusFourierCoeff f j • kronProd (fun i ↦ shiftMatrix (n i) (j i)) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp only [multilevelToeplitz_apply_multiIdxEquivFin, Matrix.sum_apply, Matrix.smul_apply,
    kronProd_apply_multiIdxEquivFin, shiftMatrix_apply, smul_eq_mul]
  let j₀ : Fin k → ℤ := fun i ↦ ((a i).val : ℤ) - ((b i).val : ℤ)
  have hj₀ : j₀ ∈ MeasureTheory.boxFreqSet n := by
    rw [MeasureTheory.mem_boxFreqSet_iff]
    intro i; have ha := (a i).isLt; have hb := (b i).isLt; dsimp only [j₀]; omega
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hj)
    have hprod : ∏ r : Fin k,
        (if ((a r).val : ℤ) - ((b r).val : ℤ) = j r then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [j₀, hi])
    rw [hprod, mul_zero]
  · intro hmem; exact absurd hj₀ hmem

/-- The multilevel Toeplitz matrix of a tensor product equals the Kronecker product of 1D Toeplitz
matrices. -/
theorem multilevelToeplitz_kronProd {k : ℕ} (n : Fin k → ℕ) (fs : ∀ _ : Fin k, ℝ → ℂ) :
    multilevelToeplitz n (MeasureTheory.tensorProdFun fs) =
      kronProd (fun i ↦ toeplitz1D (n i) (fs i)) := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [MeasureTheory.torusFourierCoeff_tensorProdFun]

@[simp]
theorem multilevelToeplitz_zero {k : ℕ} (n : Fin k → ℕ) :
    multilevelToeplitz n (0 : (Fin k → ℝ) → ℂ) = 0 := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y; simp

theorem multilevelToeplitz_add {k : ℕ} (n : Fin k → ℕ) {f g : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hg : IntegrableOn g (MeasureTheory.symmPiBox k) volume) :
    multilevelToeplitz n (f + g) = multilevelToeplitz n f + multilevelToeplitz n g := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [MeasureTheory.torusFourierCoeff_add hf hg]

theorem multilevelToeplitz_smul {k : ℕ} (n : Fin k → ℕ) (c : ℂ) (f : (Fin k → ℝ) → ℂ) :
    multilevelToeplitz n (c • f) = c • multilevelToeplitz n f := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [MeasureTheory.torusFourierCoeff_smul]

theorem multilevelToeplitz_sub {k : ℕ} (n : Fin k → ℕ) {f g : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (hg : IntegrableOn g (MeasureTheory.symmPiBox k) volume) :
    multilevelToeplitz n (f - g) = multilevelToeplitz n f - multilevelToeplitz n g := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp [MeasureTheory.torusFourierCoeff_sub hf hg]

/-- A symbol real-valued on `MeasureTheory.symmPiBox k` generates a Hermitian multilevel Toeplitz
matrix. -/
theorem isHermitian_multilevelToeplitz_of_real {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf : ∀ θ ∈ MeasureTheory.symmPiBox k, (f θ).im = 0) :
    (multilevelToeplitz n f).IsHermitian := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [conjTranspose_apply, multilevelToeplitz_apply_multiIdxEquivFin,
    multilevelToeplitz_apply_multiIdxEquivFin, MeasureTheory.torusFourierCoeff_def,
    MeasureTheory.torusFourierCoeff_def, Complex.star_def, map_mul,
    show starRingEnd ℂ (((2 * Real.pi) ^ k : ℂ)⁻¹) = ((2 * Real.pi) ^ k : ℂ)⁻¹ by
      simp [Complex.conj_ofReal, map_ofNat], ← integral_conj]
  congr 1
  refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox k) fun θ hθ ↦ ?_
  have hfθ : starRingEnd ℂ (f θ) = f θ := Complex.conj_eq_iff_im.mpr (hf θ hθ)
  have hexp : starRingEnd ℂ (Complex.exp (-Complex.I * ∑ i : Fin k,
      ((((b i).val : ℤ) - ((a i).val : ℤ) : ℤ) : ℂ) * θ i)) =
      Complex.exp (-Complex.I * ∑ i : Fin k,
        ((((a i).val : ℤ) - ((b i).val : ℤ) : ℤ) : ℂ) * θ i) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, Complex.conj_ofReal,
      map_intCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [map_mul, hfθ, hexp]

/-- The real symmetrized multilevel Toeplitz matrix `J * Re(T_n(f))`. -/
def realSymmetrizedToeplitz {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℝ :=
  antiIdentity (∏ i, n i) * (multilevelToeplitz n f).map Complex.re

theorem realSymmetrizedToeplitz_def {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    realSymmetrizedToeplitz n f =
      antiIdentity (∏ i, n i) * (multilevelToeplitz n f).map Complex.re := by rfl

/-- `Matrix.realSymmetrizedToeplitz n f` is always a real symmetric matrix. -/
theorem isSymm_realSymmetrizedToeplitz {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℝ) → ℂ) :
    (realSymmetrizedToeplitz n f).IsSymm := by
  ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  rw [transpose_apply, realSymmetrizedToeplitz_def, antiIdentity_mul_apply,
    antiIdentity_mul_apply, Matrix.map_apply, Matrix.map_apply, multiIdxEquivFin_rev,
    multiIdxEquivFin_rev, multilevelToeplitz_apply_multiIdxEquivFin,
    multilevelToeplitz_apply_multiIdxEquivFin]
  congr 2 with i; simp only [Fin.val_rev]
  have ha := (a i).isLt; have hb := (b i).isLt; omega

/-- Complexifying `Matrix.realSymmetrizedToeplitz n f` when `f` has real Fourier coefficients. -/
theorem map_ofReal_realSymmetrizedToeplitz {k : ℕ} (n : Fin k → ℕ) {f : (Fin k → ℝ) → ℂ}
    (hf : MeasureTheory.HasRealFourierCoeffs f) :
    (realSymmetrizedToeplitz n f).map Complex.ofReal =
      (antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f := by
  rw [realSymmetrizedToeplitz_def,
    show ∀ M : Matrix (Fin (∏ i, n i)) (Fin (∏ i, n i)) ℝ,
      M.map Complex.ofReal = M.map Complex.ofRealHom from fun _ ↦ rfl,
    Matrix.map_mul]
  congr 1; ext x y
  obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
  obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, multilevelToeplitz_apply_multiIdxEquivFin]
  exact Complex.ext rfl (hf _).symm

/-- When `f` has real Fourier coefficients, `(antiIdentity (∏ i, n i)).map Complex.ofReal *
multilevelToeplitz n f` is Hermitian. -/
theorem isHermitian_antiIdentity_mul_multilevelToeplitz {k : ℕ} (n : Fin k → ℕ)
    {f : (Fin k → ℝ) → ℂ} (hf : MeasureTheory.HasRealFourierCoeffs f) :
    ((antiIdentity (∏ i, n i)).map Complex.ofReal * multilevelToeplitz n f).IsHermitian := by
  rw [← map_ofReal_realSymmetrizedToeplitz n hf]
  ext x y
  rw [conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  exact congrArg Complex.ofReal
    (congrFun (congrFun (isSymm_realSymmetrizedToeplitz n f).eq x) y)

private lemma sum_norm_sq_unitary_mulVec {N : ℕ} (W : Matrix.unitaryGroup (Fin N) ℂ)
    (z : Fin N → ℂ) :
    ∑ r : Fin N, ‖((W : Matrix (Fin N) (Fin N) ℂ) *ᵥ z) r‖ ^ 2 = ∑ x : Fin N, ‖z x‖ ^ 2 := by
  have hU := Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) W.property
  have hnorm := ContinuousLinearMap.norm_map_of_mem_unitary hU (WithLp.toLp 2 z)
  have hsq := congrArg (· ^ 2) hnorm
  simpa [EuclideanSpace.norm_sq_eq, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hsq

private lemma trace_unitary_mul_toeplitz {k : ℕ} (n : Fin k → ℕ) {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume)
    (W₁ W₂ : Matrix.unitaryGroup (Fin (∏ i, n i)) ℂ) :
    let N := ∏ i, n i
    let e : (Fin k → ℝ) → Fin N → ℂ := fun θ x ↦
      Complex.exp (-Complex.I * ∑ i : Fin k, (((multiIdxEquivFin n).symm x i).val : ℂ) * θ i)
    ((W₁ : Matrix (Fin N) (Fin N) ℂ) * multilevelToeplitz n f *
        (W₂ : Matrix (Fin N) (Fin N) ℂ)).trace =
      ((2 * Real.pi) ^ k : ℂ)⁻¹ * ∫ θ in MeasureTheory.symmPiBox k, f θ * ∑ r : Fin N,
        (∑ x : Fin N, (W₁ : Matrix (Fin N) (Fin N) ℂ) r x * e θ x) *
          (∑ y : Fin N, star (e θ y) * (W₂ : Matrix (Fin N) (Fin N) ℂ) y r) := by
  intro N e
  have he_norm (θ : Fin k → ℝ) (x : Fin N) : ‖e θ x‖ = 1 := by
    have harg : -Complex.I * ∑ i : Fin k, (((multiIdxEquivFin n).symm x i).val : ℂ) * θ i =
        ((-(∑ i : Fin k, (((multiIdxEquivFin n).symm x i).val : ℝ) * θ i) : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [show e θ x = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have he_cont (x : Fin N) : Continuous fun θ : Fin k → ℝ ↦ e θ x :=
    Complex.continuous_exp.comp <| continuous_const.mul <|
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (Complex.continuous_ofReal.comp (@continuous_apply (Fin k) _ _ i))
  have hT_entry (x y : Fin N) : multilevelToeplitz n f x y = ((2 * Real.pi) ^ k : ℂ)⁻¹ *
      ∫ θ in MeasureTheory.symmPiBox k, f θ * (e θ x * star (e θ y)) := by
    obtain ⟨a, rfl⟩ := (multiIdxEquivFin n).surjective x
    obtain ⟨b, rfl⟩ := (multiIdxEquivFin n).surjective y
    rw [multilevelToeplitz_apply_multiIdxEquivFin, MeasureTheory.torusFourierCoeff_def]
    congr 1; refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox k) fun θ _ ↦ ?_
    congr 1
    have hstar : star (e θ (multiIdxEquivFin n b)) =
        Complex.exp (Complex.I * ∑ i : Fin k, ((b i).val : ℂ) * θ i) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [Equiv.symm_apply_apply, map_mul, map_neg, Complex.conj_I, neg_neg,
        map_sum, map_natCast, Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add]
    have ha_idx : (multiIdxEquivFin n).symm (multiIdxEquivFin n a) = a :=
      Equiv.symm_apply_apply _ _
    simp only [ha_idx]; congr 1
    push_cast; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_prod (x y : Fin N) : IntegrableOn
      (fun θ ↦ f θ * (e θ x * star (e θ y))) (MeasureTheory.symmPiBox k) volume :=
    hf.norm.mono' (hf.aestronglyMeasurable.mul
      ((he_cont x).mul (Complex.continuous_conj.comp (he_cont y))).aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, norm_mul, norm_star, he_norm, he_norm, mul_one, mul_one])
  have hsum_eq : ∫ θ in MeasureTheory.symmPiBox k, f θ * ∑ r : Fin N,
      (∑ x : Fin N, (W₁ : Matrix (Fin N) (Fin N) ℂ) r x * e θ x) *
        (∑ y : Fin N, star (e θ y) * (W₂ : Matrix (Fin N) (Fin N) ℂ) y r) =
      ∑ p : Fin N × Fin N × Fin N,
        ((W₁ : Matrix (Fin N) (Fin N) ℂ) p.1 p.2.1 * (W₂ : Matrix (Fin N) (Fin N) ℂ) p.2.2 p.1) *
          ∫ θ in MeasureTheory.symmPiBox k, f θ * (e θ p.2.1 * star (e θ p.2.2)) := by
    have hk : (fun θ ↦ f θ * ∑ r : Fin N,
        (∑ x : Fin N, (W₁ : Matrix (Fin N) (Fin N) ℂ) r x * e θ x) *
          (∑ y : Fin N, star (e θ y) * (W₂ : Matrix (Fin N) (Fin N) ℂ) y r)) =
        fun θ ↦ ∑ p : Fin N × Fin N × Fin N,
          ((W₁ : Matrix (Fin N) (Fin N) ℂ) p.1 p.2.1 *
            (W₂ : Matrix (Fin N) (Fin N) ℂ) p.2.2 p.1) *
            (f θ * (e θ p.2.1 * star (e θ p.2.2))) := by
      ext θ
      simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hk, integral_finsetSum Finset.univ fun p _ ↦ (hint_prod p.2.1 p.2.2).const_mul _]
    exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
  rw [hsum_eq, Fintype.sum_prod_type, Finset.mul_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Fintype.sum_prod_type, Matrix.diag_apply, Matrix.mul_apply, hT_entry,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Trace-norm ($S^1$) bound for multilevel Toeplitz matrices**: for any symbol
`f ∈ L¹([-π, π]^k)`, `‖T_n(f)‖_{S^1} ≤ ((∏ i, n i) / (2π)^k) * ∫_{[-π, π]^k} ‖f(θ)‖ dθ`. -/
theorem schattenNorm_one_multilevelToeplitz_le {k : ℕ} (n : Fin k → ℕ) {f : (Fin k → ℝ) → ℂ}
    (hf : IntegrableOn f (MeasureTheory.symmPiBox k) volume) :
    Matrix.schattenNorm 1 (multilevelToeplitz n f) ≤
      ((∏ i, n i : ℝ) / (2 * Real.pi) ^ k) * ∫ θ in MeasureTheory.symmPiBox k, ‖f θ‖ := by
  let N : ℕ := ∏ i, n i
  let T : Matrix (Fin N) (Fin N) ℂ := multilevelToeplitz n f
  obtain ⟨U, V, hUV⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary T
  let d : Fin N → ℂ := fun r ↦ (T.toEuclideanLin.singularValues r : ℂ)
  have hUV' : T = (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      (V : Matrix (Fin N) (Fin N) ℂ) := hUV
  let W₁ : Matrix.unitaryGroup (Fin N) ℂ := star U
  let W₂ : Matrix.unitaryGroup (Fin N) ℂ := star V
  have hU_mul : (W₁ : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.star_mul_self_of_mem U.property
  have hV_mul : (V : Matrix (Fin N) (Fin N) ℂ) * (W₂ : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem V.property
  have hdiag : (W₁ : Matrix (Fin N) (Fin N) ℂ) * T * (W₂ : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal d := by
    rw [hUV', Matrix.mul_assoc, Matrix.mul_assoc, hV_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      hU_mul, Matrix.one_mul]
  have hschatten_eq : (Matrix.schattenNorm 1 T : ℂ) =
      ((W₁ : Matrix (Fin N) (Fin N) ℂ) * T * (W₂ : Matrix (Fin N) (Fin N) ℂ)).trace := by
    rw [hdiag, Matrix.trace_diagonal, Matrix.schattenNorm_one, Complex.ofReal_sum]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin N))
      (fun r : Fin (Fintype.card (Fin N)) ↦ (T.toEuclideanLin.singularValues r : ℂ)) d
      fun _ ↦ rfl
  let e : (Fin k → ℝ) → Fin N → ℂ := fun θ x ↦
    Complex.exp (-Complex.I * ∑ i : Fin k, (((multiIdxEquivFin n).symm x i).val : ℂ) * θ i)
  have he_norm (θ : Fin k → ℝ) (x : Fin N) : ‖e θ x‖ = 1 := by
    have harg : -Complex.I * ∑ i : Fin k, (((multiIdxEquivFin n).symm x i).val : ℂ) * θ i =
        ((-(∑ i : Fin k, (((multiIdxEquivFin n).symm x i).val : ℝ) * θ i) : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
    rw [show e θ x = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  let kern : (Fin k → ℝ) → ℂ := fun θ ↦ ∑ r : Fin N,
    (∑ x : Fin N, (W₁ : Matrix (Fin N) (Fin N) ℂ) r x * e θ x) *
      (∑ y : Fin N, star (e θ y) * (W₂ : Matrix (Fin N) (Fin N) ℂ) y r)
  have hkern_bound (θ : Fin k → ℝ) : ‖kern θ‖ ≤ (N : ℝ) := by
    let u : Fin N → ℂ := (W₁ : Matrix (Fin N) (Fin N) ℂ) *ᵥ e θ
    let v : Fin N → ℂ := fun r ↦ ∑ y : Fin N, star (e θ y) * (W₂ : Matrix (Fin N) (Fin N) ℂ) y r
    have hu_sq : ∑ r : Fin N, ‖u r‖ ^ 2 = (N : ℝ) := by
      rw [sum_norm_sq_unitary_mulVec W₁ (e θ)]; simp [he_norm]
    have hv_sq : ∑ r : Fin N, ‖v r‖ ^ 2 = (N : ℝ) := by
      have hv_eq (r : Fin N) : star (v r) = ((star W₂ : Matrix (Fin N) (Fin N) ℂ) *ᵥ e θ) r := by
        simp only [v, star_sum, star_mul', star_star, mulVec, dotProduct, mul_comm]; rfl
      calc ∑ r : Fin N, ‖v r‖ ^ 2
          = ∑ r : Fin N, ‖((star W₂ : Matrix (Fin N) (Fin N) ℂ) *ᵥ e θ) r‖ ^ 2 :=
            Finset.sum_congr rfl fun r _ ↦ by rw [← hv_eq r, norm_star]
        _ = ∑ y : Fin N, ‖e θ y‖ ^ 2 := sum_norm_sq_unitary_mulVec (star W₂) (e θ)
        _ = (N : ℝ) := by simp [he_norm]
    have h2 : 2 * ‖kern θ‖ ≤ 2 * (N : ℝ) := by
      calc 2 * ‖kern θ‖ ≤ 2 * ∑ r : Fin N, ‖u r‖ * ‖v r‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
              change ‖u r * v r‖ ≤ _; rw [norm_mul])) (by positivity)
        _ = ∑ r : Fin N, 2 * (‖u r‖ * ‖v r‖) := Finset.mul_sum _ _ _
        _ ≤ ∑ r : Fin N, (‖u r‖ ^ 2 + ‖v r‖ ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ by linarith [sq_nonneg (‖u r‖ - ‖v r‖)]
        _ = (∑ r : Fin N, ‖u r‖ ^ 2) + ∑ r : Fin N, ‖v r‖ ^ 2 := Finset.sum_add_distrib
        _ = 2 * (N : ℝ) := by rw [hu_sq, hv_sq]; ring
    linarith
  have hnorm_eq : Matrix.schattenNorm 1 T =
      ‖((W₁ : Matrix (Fin N) (Fin N) ℂ) * T * (W₂ : Matrix (Fin N) (Fin N) ℂ)).trace‖ := by
    rw [← hschatten_eq, Complex.norm_real, Real.norm_of_nonneg (Matrix.schattenNorm_nonneg 1 T)]
  have hnorm_2pi : ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by simp
  rw [hnorm_eq, trace_unitary_mul_toeplitz n hf W₁ W₂, norm_mul, norm_inv, norm_pow, hnorm_2pi]
  calc ((2 * Real.pi) ^ k)⁻¹ * ‖∫ θ in MeasureTheory.symmPiBox k, f θ * kern θ‖
      ≤ ((2 * Real.pi) ^ k)⁻¹ * ∫ θ in MeasureTheory.symmPiBox k, ‖f θ * kern θ‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ ((2 * Real.pi) ^ k)⁻¹ * ∫ θ in MeasureTheory.symmPiBox k, (N : ℝ) * ‖f θ‖ := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.norm.const_mul (N : ℝ))
          (Eventually.of_forall fun θ ↦ ?_)) (by positivity)
        dsimp only; rw [norm_mul, mul_comm (N : ℝ)]
        exact mul_le_mul_of_nonneg_left (hkern_bound θ) (norm_nonneg _)
    _ = ((∏ i, n i : ℝ) / (2 * Real.pi) ^ k) * ∫ θ in MeasureTheory.symmPiBox k, ‖f θ‖ := by
        rw [integral_const_mul]; dsimp only [N]; push_cast; ring

end MultilevelToeplitz

end Matrix
