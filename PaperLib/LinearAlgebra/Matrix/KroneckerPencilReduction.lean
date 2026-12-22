module

public import PaperLib.LinearAlgebra.Matrix.KroneckerCanonicalForm
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Kronecker Canonical Form for Arbitrary Matrix Pencils

This module proves the full Kronecker canonical form (KCF) for arbitrary rectangular matrix
pencils `(E, A) : Matrix (Fin m) (Fin n) K` over an algebraically closed field `K`
(F. R. Gantmacher, *The Theory of Matrices*, Vol. 2, Ch. XII), building on the elementary
Kronecker blocks and Weierstrass canonical form in
`PaperLib.LinearAlgebra.Matrix.KroneckerCanonicalForm`.

## Main results

- `Matrix.exists_kroneckerCanonicalForm`: every `m × n` matrix pencil `(E, A)` over an
  algebraically closed field `K` is strictly equivalent to a four-block diagonal pencil
  `(blockDiag4 hm hn E_ε I J_σ E_η, blockDiag4 hm hn A_ε J_f I A_η)` consisting of
  right-singular (`ε`) blocks, finite Jordan blocks, infinite Jordan blocks, and left-singular
  (`η`) blocks.
- `Matrix.isRegularRectPencil_iff_kronecker_no_singular_blocks`: a matrix pencil `(E, A)` is
  regular if and only if any Kronecker canonical form decomposition has no singular blocks
  (`pε = 0 ∧ pη = 0`), reducing KCF to Weierstrass canonical form in the regular case.

## Implementation notes

The proof proceeds by strong induction on `m + n` following Gantmacher's minimal-index reduction
for right and left polynomial kernels, eliminating off-diagonal coupling blocks via finite-
dimensional duality and finishing the kernel-free case by regularity over `FractionRing K[X]` and
`Matrix.exists_weierstrassCanonicalForm`. All proofs use standard Lean axioms.
-/

public section

namespace Matrix

open scoped Polynomial

/-! ### 1. Polynomial pencils and right kernel chains -/

section PolynomialKernels

private theorem coeff_finset_sum {ι R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private noncomputable def polyPencil {m n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin n) K[X] :=
  (Polynomial.X : K[X]) • E.map Polynomial.C - A.map Polynomial.C

private theorem polyPencil_apply {m n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin m) (Fin n) K) (i : Fin m) (j : Fin n) :
    polyPencil E A i j = Polynomial.X * Polynomial.C (E i j) - Polynomial.C (A i j) := by
  simp [polyPencil]

private theorem polyPencil_mul_left_right {m k l n : ℕ} {K : Type*} [CommRing K]
    (P : Matrix (Fin m) (Fin k) K) (E A : Matrix (Fin k) (Fin l) K)
    (Q : Matrix (Fin l) (Fin n) K) :
    polyPencil (P * E * Q) (P * A * Q) =
      P.map Polynomial.C * polyPencil E A * Q.map Polynomial.C := by
  have hmap : ∀ (M : Matrix (Fin k) (Fin l) K),
      (P * M * Q).map Polynomial.C =
        P.map Polynomial.C * M.map Polynomial.C * Q.map Polynomial.C := fun M ↦ by
    ext i j
    simp [Matrix.mul_apply, map_sum, Finset.sum_mul, mul_assoc]
  simp only [polyPencil, hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- A right polynomial kernel chain of degree `≤ d` for `(E, A)`. -/
private def IsRightKernelChain {m n d : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin m) (Fin n) K) (x : Fin (d + 1) → Fin n → K) : Prop :=
  (∃ r, x r ≠ 0) ∧ A *ᵥ x 0 = 0 ∧
    (∀ i : Fin d, E *ᵥ x i.castSucc = A *ᵥ x i.succ) ∧ E *ᵥ x (Fin.last d) = 0

private def HasRightKernelOfDeg {m n : ℕ} {K : Type*} [CommRing K]
    (E A : Matrix (Fin m) (Fin n) K) (d : ℕ) : Prop :=
  ∃ x : Fin (d + 1) → Fin n → K, IsRightKernelChain E A x

private theorem hasRightKernelOfDeg_of_isStrictlyEquivPencil {m n d : ℕ} {K : Type*} [Field K]
    {E A E' A' : Matrix (Fin m) (Fin n) K} (heq : IsStrictlyEquivPencil E A E' A') :
    HasRightKernelOfDeg E A d ↔ HasRightKernelOfDeg E' A' d := by
  suffices h : ∀ {E₁ A₁ E₂ A₂ : Matrix (Fin m) (Fin n) K},
      IsStrictlyEquivPencil E₁ A₁ E₂ A₂ →
      HasRightKernelOfDeg E₁ A₁ d → HasRightKernelOfDeg E₂ A₂ d from
    ⟨h heq, h heq.symm⟩
  intro E₁ A₁ E₂ A₂ h12 hx
  obtain ⟨P, Q, ⟨uP, rfl⟩, ⟨uQ, rfl⟩, hE, hA⟩ := (isStrictlyEquivPencil_iff _ _ _ _).mp h12
  rcases hx with ⟨x, ⟨r₀, hr₀⟩, h0, hstep, hlast⟩
  have hact : ∀ (M₁ M₂ : Matrix (Fin m) (Fin n) K) (v : Fin n → K),
      uP.val * M₁ * uQ.val = M₂ → M₂ *ᵥ (uQ.inv *ᵥ v) = uP.val *ᵥ (M₁ *ᵥ v) := by
    intro M₁ M₂ v hM
    rw [← hM, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, uQ.val_inv, Matrix.mul_one,
      ← mulVec_mulVec]
  refine ⟨fun r ↦ uQ.inv *ᵥ x r, ⟨r₀, fun h ↦ hr₀ ?_⟩, ?_, ?_, ?_⟩
  · simpa [mulVec_mulVec, uQ.val_inv] using congrArg (uQ.val *ᵥ ·) h
  · rw [hact A₁ A₂ (x 0) hA, h0, mulVec_zero]
  · intro i; rw [hact E₁ E₂ _ hE, hact A₁ A₂ _ hA, hstep i]
  · rw [hact E₁ E₂ _ hE, hlast, mulVec_zero]

private theorem coeff_X_C_mul {K : Type*} [CommRing K] (c : K) (p : K[X]) (k : ℕ) :
    (Polynomial.X * Polynomial.C c * p).coeff k =
      c * (match k with | 0 => 0 | k' + 1 => p.coeff k') := by
  rw [mul_assoc]
  cases k with
  | zero => simp
  | succ k' => rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

/-- Convert a polynomial vector of degree `≤ d` in `ker(polyPencil E A)` to a right kernel chain. -/
private theorem isRightKernelChain_of_polyVec {m n d : ℕ} {K : Type*} [CommRing K]
    {E A : Matrix (Fin m) (Fin n) K} {v : Fin n → K[X]}
    (hv_ne : v ≠ 0) (hv_deg : ∀ j k, d < k → (v j).coeff k = 0)
    (hv_ker : polyPencil E A *ᵥ v = 0) :
    IsRightKernelChain E A (fun (r : Fin (d + 1)) (j : Fin n) ↦ (v j).coeff r.val) := by
  have hcoeff : ∀ (i : Fin m) (k : ℕ),
      (∑ j : Fin n, E i j * (match k with | 0 => 0 | k' + 1 => (v j).coeff k')) -
        (∑ j : Fin n, A i j * (v j).coeff k) = 0 := fun i k ↦ by
    have hi : ((polyPencil E A *ᵥ v) i).coeff k = 0 := by rw [hv_ker]; simp
    simpa only [mulVec, dotProduct, polyPencil_apply, sub_mul, Finset.sum_sub_distrib,
      Polynomial.coeff_sub, coeff_finset_sum, coeff_X_C_mul, Polynomial.coeff_C_mul] using hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hzero; push Not at hzero
    apply hv_ne; funext j; ext k
    by_cases hk : k ≤ d
    · simpa using congrFun (hzero ⟨k, Nat.lt_succ_of_le hk⟩) j
    · exact hv_deg j k (by omega)
  · ext i
    have hi := hcoeff i 0
    simp only [mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero] at hi
    simpa [mulVec, dotProduct] using hi
  · intro r; ext i; exact sub_eq_zero.mp (hcoeff i (r.val + 1))
  · ext i
    have hi := hcoeff i (d + 1)
    have h2 : ∀ j, (v j).coeff (d + 1) = 0 := fun j ↦ hv_deg j (d + 1) (Nat.lt_succ_self d)
    simp only [h2, mul_zero, Finset.sum_const_zero, sub_zero] at hi
    simpa [mulVec, dotProduct, Fin.last] using hi

/-- Convert a right kernel chain of degree `≤ d` into a polynomial vector in `ker(polyPencil)`. -/
private noncomputable def polyVecOfChain {n d : ℕ} {K : Type*} [CommRing K]
    (x : Fin (d + 1) → Fin n → K) : Fin n → K[X] :=
  fun j ↦ ∑ r : Fin (d + 1), Polynomial.C (x r j) * Polynomial.X ^ r.val

private theorem polyVecOfChain_coeff {n d : ℕ} {K : Type*} [CommRing K]
    (x : Fin (d + 1) → Fin n → K) (j : Fin n) (k : ℕ) :
    (polyVecOfChain x j).coeff k =
      if h : k ≤ d then x ⟨k, Nat.lt_succ_of_le h⟩ j else 0 := by
  simp only [polyVecOfChain, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le h⟩
      (fun r _ hr ↦ by have : k ≠ r.val := fun heq ↦ hr (Fin.ext heq.symm); simp [this])
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]; simp
  · exact Finset.sum_eq_zero fun r _ ↦ by have hne : k ≠ r.val := (by omega); simp [hne]

private theorem polyVecOfChain_ne_zero {n d : ℕ} {K : Type*} [CommRing K]
    {x : Fin (d + 1) → Fin n → K} (hx : ∃ r, x r ≠ 0) : polyVecOfChain x ≠ 0 := by
  rcases hx with ⟨r, hr⟩; intro h0; apply hr; funext j
  have hc := congrArg (fun p : K[X] ↦ p.coeff r.val) (congrFun h0 j)
  rw [polyVecOfChain_coeff] at hc; simpa [Nat.lt_succ_iff.mp r.isLt] using hc

private theorem polyPencil_mulVec_polyVecOfChain {m n d : ℕ} {K : Type*} [CommRing K]
    {E A : Matrix (Fin m) (Fin n) K} {x : Fin (d + 1) → Fin n → K}
    (hx : IsRightKernelChain E A x) :
    polyPencil E A *ᵥ polyVecOfChain x = 0 := by
  rcases hx with ⟨_, h0, hstep, hlast⟩; funext i; ext k
  simp only [mulVec, dotProduct, polyPencil_apply, sub_mul, Finset.sum_sub_distrib,
    Polynomial.coeff_sub, coeff_finset_sum, coeff_X_C_mul, Polynomial.coeff_C_mul,
    Pi.zero_apply, Polynomial.coeff_zero]
  cases k with
  | zero =>
    simp only [mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero,
      polyVecOfChain_coeff, Nat.zero_le]
    exact congrFun h0 i
  | succ k' =>
    simp only [polyVecOfChain_coeff]
    by_cases hk : k' < d
    · have hk1 : k' ≤ d := le_of_lt hk; have hk2 : k' + 1 ≤ d := hk
      simp only [hk1, hk2, ↓reduceDIte]; exact sub_eq_zero.mpr (congrFun (hstep ⟨k', hk⟩) i)
    · by_cases hkeq : k' = d
      · subst hkeq; have hlt : ¬(k' + 1 ≤ k') := (by omega)
        simp only [le_refl, ↓reduceDIte, hlt, mul_zero, Finset.sum_const_zero, sub_zero]
        exact congrFun hlast i
      · have h1' : ¬(k' ≤ d) := (by omega); have h2' : ¬(k' + 1 ≤ d) := (by omega); simp [h1', h2']

end PolynomialKernels

/-! ### 2. Block-diagonal reindexing and merging helpers -/

section BlockHelpers

private theorem blockDiag2_apply {m₁ m₂ n₁ n₂ m n : ℕ} {R : Type*} [Zero R]
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (i : Fin m) (j : Fin n) :
    blockDiag2 hm hn A B i j =
      if hi : (i : ℕ) < m₁ then
        if hj : (j : ℕ) < n₁ then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < n₁ then 0 else B ⟨i - m₁, by omega⟩ ⟨j - n₁, by omega⟩ := by
  have hi_eq : (finSumFinEquiv.trans (finCongr hm)).symm i =
      if hi : (i : ℕ) < m₁ then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i - m₁, by omega⟩ := by
    apply (finSumFinEquiv.trans (finCongr hm)).injective
    rw [Equiv.apply_symm_apply]
    split_ifs with hi
    · ext; simp [finSumFinEquiv_apply_left]
    · ext; simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd]; omega
  have hj_eq : (finSumFinEquiv.trans (finCongr hn)).symm j =
      if hj : (j : ℕ) < n₁ then Sum.inl ⟨j, hj⟩ else Sum.inr ⟨j - n₁, by omega⟩ := by
    apply (finSumFinEquiv.trans (finCongr hn)).injective
    rw [Equiv.apply_symm_apply]
    split_ifs with hj
    · ext; simp [finSumFinEquiv_apply_left]
    · ext; simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd]; omega
  rw [blockDiag2_def, reindex_apply, submatrix_apply, hi_eq, hj_eq]
  split_ifs <;> rfl

private theorem blockDiag2_comm {m₁ m₂ n₁ n₂ m n : ℕ} {R : Type*} [Semiring R]
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n) (hm' : m₂ + m₁ = m) (hn' : n₂ + n₁ = n)
    (E₁ A₁ : Matrix (Fin m₁) (Fin n₁) R) (E₂ A₂ : Matrix (Fin m₂) (Fin n₂) R) :
    IsStrictlyEquivPencil (blockDiag2 hm hn E₁ E₂) (blockDiag2 hm hn A₁ A₂)
      (blockDiag2 hm' hn' E₂ E₁) (blockDiag2 hm' hn' A₂ A₁) := by
  let eM : Fin m ≃ Fin m :=
    (finSumFinEquiv.trans (finCongr hm)).symm.trans
      ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr hm')))
  let eN : Fin n ≃ Fin n :=
    (finSumFinEquiv.trans (finCongr hn)).symm.trans
      ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr hn')))
  have hre : ∀ (M₁ : Matrix (Fin m₁) (Fin n₁) R) (M₂ : Matrix (Fin m₂) (Fin n₂) R),
      (blockDiag2 hm hn M₁ M₂).reindex eM eN = blockDiag2 hm' hn' M₂ M₁ := fun M₁ M₂ ↦ by
    ext i j
    obtain ⟨u, rfl⟩ := (finSumFinEquiv.trans (finCongr hm')).surjective i
    obtain ⟨v, rfl⟩ := (finSumFinEquiv.trans (finCongr hn')).surjective j
    simp only [blockDiag2_def, reindex_apply, submatrix_apply, eM, eN, Equiv.symm_trans_apply,
      Equiv.trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.sumComm_symm]
    rcases u with a | a <;> rcases v with b | b <;> rfl
  rw [← hre E₁ E₂, ← hre A₁ A₂]
  exact IsStrictlyEquivPencil.reindex eM eN _ _

private theorem blockDiag2_assoc_eq {m₁ m₂ m₃ m₁₂ m₂₃ m n₁ n₂ n₃ n₁₂ n₂₃ n : ℕ}
    {R : Type*} [Zero R]
    (hm₁₂ : m₁ + m₂ = m₁₂) (hm₂₃ : m₂ + m₃ = m₂₃) (hmL : m₁₂ + m₃ = m) (hmR : m₁ + m₂₃ = m)
    (hn₁₂ : n₁ + n₂ = n₁₂) (hn₂₃ : n₂ + n₃ = n₂₃) (hnL : n₁₂ + n₃ = n) (hnR : n₁ + n₂₃ = n)
    (M₁ : Matrix (Fin m₁) (Fin n₁) R) (M₂ : Matrix (Fin m₂) (Fin n₂) R)
    (M₃ : Matrix (Fin m₃) (Fin n₃) R) :
    blockDiag2 hmR hnR M₁ (blockDiag2 hm₂₃ hn₂₃ M₂ M₃) =
      blockDiag2 hmL hnL (blockDiag2 hm₁₂ hn₁₂ M₁ M₂) M₃ := by
  ext i j; simp only [blockDiag2_apply]
  split_ifs <;> first | rfl | omega | (congr 1 <;> (ext; dsimp; omega))

private theorem blockDiag4_zero_ends {m₂ m₃ n₂ n₃ m n : ℕ} {R : Type*} [Zero R]
    (hm : 0 + m₂ + m₃ + 0 = m) (hn : 0 + n₂ + n₃ + 0 = n)
    (hm' : m₂ + m₃ = m) (hn' : n₂ + n₃ = n)
    (A₁ : Matrix (Fin 0) (Fin 0) R) (A₂ : Matrix (Fin m₂) (Fin n₂) R)
    (A₃ : Matrix (Fin m₃) (Fin n₃) R) (A₄ : Matrix (Fin 0) (Fin 0) R) :
    blockDiag4 hm hn A₁ A₂ A₃ A₄ = blockDiag2 hm' hn' A₂ A₃ := by
  ext i j; simp only [blockDiag4_def, blockDiag2_apply]
  split_ifs <;> first | rfl | omega | (congr 1 <;> (ext; dsimp; omega))

private def consSigmaEquiv {p : ℕ} (k : ℕ) (f : Fin p → ℕ) (f' : Fin (p + 1) → ℕ)
    (hf0 : f' 0 = k) (hfs : ∀ i, f' i.succ = f i) :
    Fin k ⊕ (Σ i : Fin p, Fin (f i)) ≃ Σ j : Fin (p + 1), Fin (f' j) where
  toFun
    | Sum.inl a => ⟨0, Fin.cast hf0.symm a⟩
    | Sum.inr ⟨i, a⟩ => ⟨i.succ, Fin.cast (hfs i).symm a⟩
  invFun
    | ⟨j, a⟩ => Fin.cases (motive := fun j ↦ Fin (f' j) → Fin k ⊕ (Σ i : Fin p, Fin (f i)))
        (fun a ↦ Sum.inl (Fin.cast hf0 a))
        (fun i a ↦ Sum.inr ⟨i, Fin.cast (hfs i) a⟩) j a
  left_inv
    | Sum.inl a => by simp
    | Sum.inr ⟨i, a⟩ => by simp
  right_inv := by
    rintro ⟨j, a⟩; revert a
    refine Fin.cases (fun a ↦ ?_) (fun i a ↦ ?_) j <;> simp

private def prependSigmaEquiv {p s₀ s₁ s : ℕ} (f : Fin p → ℕ) (f' : Fin (p + 1) → ℕ)
    (hf0 : f' 0 = s₀) (hfs : ∀ i, f' i.succ = f i)
    (hs₁ : ∑ i, f i = s₁) (hs : s₀ + s₁ = s) (hs' : ∑ j, f' j = s) :
    Fin s ≃ Fin s :=
  (finSumFinEquiv.trans (finCongr hs)).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (finSigmaFinEquiv.trans (finCongr hs₁)).symm).trans
      ((consSigmaEquiv s₀ f f' hf0 hfs).trans (finSigmaFinEquiv.trans (finCongr hs'))))

private theorem reindex_blockDiag2_prepend_sigmaRectBlockDiag
    {p rm₀ rn₀ m₁ n₁ m n : ℕ} {R : Type*} [Zero R]
    (rm rn : Fin p → ℕ) (rm' rn' : Fin (p + 1) → ℕ)
    (hrm0 : rm' 0 = rm₀) (hrms : ∀ i, rm' i.succ = rm i)
    (hrn0 : rn' 0 = rn₀) (hrns : ∀ i, rn' i.succ = rn i)
    (hm₁ : ∑ i, rm i = m₁) (hn₁ : ∑ i, rn i = n₁)
    (hm : rm₀ + m₁ = m) (hn : rn₀ + n₁ = n)
    (hm' : ∑ j, rm' j = m) (hn' : ∑ j, rn' j = n)
    (B₀ : Matrix (Fin rm₀) (Fin rn₀) R)
    (B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) R)
    (B' : ∀ j, Matrix (Fin (rm' j)) (Fin (rn' j)) R)
    (hB₀ : ∀ a b, B' 0 (Fin.cast hrm0.symm a) (Fin.cast hrn0.symm b) = B₀ a b)
    (hB : ∀ i a b, B' i.succ (Fin.cast (hrms i).symm a) (Fin.cast (hrns i).symm b) = B i a b) :
    (blockDiag2 hm hn B₀ (sigmaRectBlockDiag rm rn hm₁ hn₁ B)).reindex
        (prependSigmaEquiv rm rm' hrm0 hrms hm₁ hm hm')
        (prependSigmaEquiv rn rn' hrn0 hrns hn₁ hn hn') =
      sigmaRectBlockDiag rm' rn' hm' hn' B' := by
  let gM := finSumFinEquiv.trans (finCongr hm)
  let gN := finSumFinEquiv.trans (finCongr hn)
  let fM₁ := finSigmaFinEquiv.trans (finCongr hm₁)
  let fN₁ := finSigmaFinEquiv.trans (finCongr hn₁)
  let fM' := finSigmaFinEquiv.trans (finCongr hm')
  let fN' := finSigmaFinEquiv.trans (finCongr hn')
  let eM := prependSigmaEquiv rm rm' hrm0 hrms hm₁ hm hm'
  let eN := prependSigmaEquiv rn rn' hrn0 hrns hn₁ hn hn'
  ext i j
  obtain ⟨u, rfl⟩ := ((consSigmaEquiv rm₀ rm rm' hrm0 hrms).trans fM').surjective i
  obtain ⟨v, rfl⟩ := ((consSigmaEquiv rn₀ rn rn' hrn0 hrns).trans fN').surjective j
  have hu : eM.symm (fM' (consSigmaEquiv rm₀ rm rm' hrm0 hrms u)) =
      gM ((Equiv.sumCongr (Equiv.refl _) fM₁) u) := by simp [eM, prependSigmaEquiv, gM, fM₁, fM']
  have hv : eN.symm (fN' (consSigmaEquiv rn₀ rn rn' hrn0 hrns v)) =
      gN ((Equiv.sumCongr (Equiv.refl _) fN₁) v) := by simp [eN, prependSigmaEquiv, gN, fN₁, fN']
  simp only [reindex_apply, submatrix_apply, Equiv.trans_apply] at *
  rw [hu, hv]; simp only [blockDiag2_def, sigmaRectBlockDiag_def, reindex_apply, submatrix_apply]
  change fromBlocks B₀ 0 0 ((blockDiagonal' B).submatrix fM₁.symm fN₁.symm)
      (gM.symm (gM ((Equiv.sumCongr (Equiv.refl _) fM₁) u)))
      (gN.symm (gN ((Equiv.sumCongr (Equiv.refl _) fN₁) v))) =
    blockDiagonal' B' (fM'.symm (fM' (consSigmaEquiv rm₀ rm rm' hrm0 hrms u)))
      (fN'.symm (fN' (consSigmaEquiv rn₀ rn rn' hrn0 hrns v)))
  rw [gM.symm_apply_apply, gN.symm_apply_apply, fM'.symm_apply_apply, fN'.symm_apply_apply]
  rcases u with a | ⟨p₁, a⟩ <;> rcases v with b | ⟨p₂, b⟩
  · change B₀ a b = blockDiagonal' B' ⟨0, Fin.cast hrm0.symm a⟩ ⟨0, Fin.cast hrn0.symm b⟩
    rw [blockDiagonal'_apply_eq, hB₀]
  · change (0 : R) = blockDiagonal' B' ⟨0, Fin.cast hrm0.symm a⟩
      ⟨p₂.succ, Fin.cast (hrns p₂).symm b⟩
    rw [blockDiagonal'_apply_ne _ _ _ (Fin.succ_ne_zero p₂).symm]
  · change (0 : R) = blockDiagonal' B' ⟨p₁.succ, Fin.cast (hrms p₁).symm a⟩
      ⟨0, Fin.cast hrn0.symm b⟩
    rw [blockDiagonal'_apply_ne _ _ _ (Fin.succ_ne_zero p₁)]
  · change blockDiagonal' B (fM₁.symm (fM₁ ⟨p₁, a⟩)) (fN₁.symm (fN₁ ⟨p₂, b⟩)) =
      blockDiagonal' B' ⟨p₁.succ, Fin.cast (hrms p₁).symm a⟩
        ⟨p₂.succ, Fin.cast (hrns p₂).symm b⟩
    rw [fM₁.symm_apply_apply, fN₁.symm_apply_apply]
    by_cases hp : p₁ = p₂
    · subst hp; rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, hB]
    · rw [blockDiagonal'_apply_ne _ _ _ hp,
        blockDiagonal'_apply_ne _ _ _ fun h ↦ hp (Fin.succ_injective _ h)]

private theorem isStrictlyEquivPencil_prepend_kroneckerEpsBlock
    {p m₁ n₁ m n : ℕ} {R : Type*} [Semiring R]
    (k : ℕ) (ε : Fin p → ℕ)
    (hm₁ : ∑ i, ε i = m₁) (hn₁ : ∑ i, (ε i + 1) = n₁)
    (hm : k + m₁ = m) (hn : (k + 1) + n₁ = n)
    (hm' : ∑ j, Fin.cons k ε j = m) (hn' : ∑ j, (Fin.cons k ε j + 1) = n) :
    IsStrictlyEquivPencil
      (blockDiag2 hm hn (kroneckerEpsBlockE (R := R) k) (kroneckerEpsPencilE ε hm₁ hn₁))
      (blockDiag2 hm hn (kroneckerEpsBlockA (R := R) k) (kroneckerEpsPencilA ε hm₁ hn₁))
      (kroneckerEpsPencilE (Fin.cons k ε) hm' hn')
      (kroneckerEpsPencilA (Fin.cons k ε) hm' hn') := by
  let rm' : Fin (p + 1) → ℕ := Fin.cons k ε
  let rn' : Fin (p + 1) → ℕ := fun j ↦ rm' j + 1
  have hrn0 : rn' 0 = k + 1 := rfl
  have hrns : ∀ i : Fin p, rn' i.succ = ε i + 1 := fun _ ↦ rfl
  let eM := prependSigmaEquiv ε rm' rfl (fun _ ↦ rfl) hm₁ hm hm'
  let eN := prependSigmaEquiv (fun i ↦ ε i + 1) rn' hrn0 hrns hn₁ hn hn'
  have hE : (blockDiag2 hm hn (kroneckerEpsBlockE (R := R) k)
      (kroneckerEpsPencilE ε hm₁ hn₁)).reindex eM eN =
      kroneckerEpsPencilE (Fin.cons k ε) hm' hn' := by
    rw [kroneckerEpsPencilE_def, kroneckerEpsPencilE_def]
    exact reindex_blockDiag2_prepend_sigmaRectBlockDiag ε (fun i ↦ ε i + 1) rm' rn'
      rfl (fun _ ↦ rfl) hrn0 hrns hm₁ hn₁ hm hn hm' hn'
      (kroneckerEpsBlockE (R := R) k) (fun i ↦ kroneckerEpsBlockE (ε i))
      (fun j ↦ kroneckerEpsBlockE (rm' j)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hA : (blockDiag2 hm hn (kroneckerEpsBlockA (R := R) k)
      (kroneckerEpsPencilA ε hm₁ hn₁)).reindex eM eN =
      kroneckerEpsPencilA (Fin.cons k ε) hm' hn' := by
    rw [kroneckerEpsPencilA_def, kroneckerEpsPencilA_def]
    exact reindex_blockDiag2_prepend_sigmaRectBlockDiag ε (fun i ↦ ε i + 1) rm' rn'
      rfl (fun _ ↦ rfl) hrn0 hrns hm₁ hn₁ hm hn hm' hn'
      (kroneckerEpsBlockA (R := R) k) (fun i ↦ kroneckerEpsBlockA (ε i))
      (fun j ↦ kroneckerEpsBlockA (rm' j)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  rw [← hE, ← hA]
  exact IsStrictlyEquivPencil.reindex eM eN _ _

private theorem isStrictlyEquivPencil_prepend_kroneckerEtaBlock
    {p m₁ n₁ m n : ℕ} {R : Type*} [CommSemiring R]
    (k : ℕ) (η : Fin p → ℕ)
    (hm₁ : ∑ i, (η i + 1) = m₁) (hn₁ : ∑ i, η i = n₁)
    (hm : (k + 1) + m₁ = m) (hn : k + n₁ = n)
    (hm' : ∑ j, (Fin.cons k η j + 1) = m) (hn' : ∑ j, Fin.cons k η j = n) :
    IsStrictlyEquivPencil
      (blockDiag2 hm hn (kroneckerEtaBlockE (R := R) k) (kroneckerEtaPencilE η hm₁ hn₁))
      (blockDiag2 hm hn (kroneckerEtaBlockA (R := R) k) (kroneckerEtaPencilA η hm₁ hn₁))
      (kroneckerEtaPencilE (Fin.cons k η) hm' hn')
      (kroneckerEtaPencilA (Fin.cons k η) hm' hn') := by
  have h := (isStrictlyEquivPencil_prepend_kroneckerEpsBlock (R := R) k η hn₁ hm₁ hn hm hn'
    hm').transpose
  simpa only [transpose_blockDiag2, transpose_kroneckerEpsBlockE, transpose_kroneckerEpsBlockA,
    transpose_kroneckerEpsPencilE, transpose_kroneckerEpsPencilA] using h

end BlockHelpers

/-! ### 3. Minimal right-kernel splitting and coupling elimination -/

section MinimalRightKernel

/-- Extend a linearly independent family `v : Fin k → Fin d → K` to an invertible `d × d` matrix
whose first `k` columns (under `finSumFinEquiv.trans (finCongr hd)`) are `v`. -/
private theorem exists_unit_matrix_with_first_cols {k d d' : ℕ} {K : Type*} [Field K]
    (v : Fin k → Fin d → K) (hv : LinearIndependent K v) (hd : k + d' = d) :
    ∃ Q : Matrix (Fin d) (Fin d) K, IsUnit Q ∧
      ∀ i : Fin k, Q *ᵥ Pi.single ((finSumFinEquiv.trans (finCongr hd)) (Sum.inl i)) 1 = v i := by
  classical
  let S := Submodule.span K (Set.range v)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  have hfinW : Module.finrank K W = d' := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_eq_card hv, Fintype.card_fin, Module.finrank_fin_fun] at hadd; omega
  let bW : Module.Basis (Fin d') K W := (Module.finBasis K W).reindex (finCongr hfinW)
  let eD : Fin k ⊕ Fin d' ≃ Fin d := finSumFinEquiv.trans (finCongr hd)
  let cols : Fin d → Fin d → K := fun j ↦ match eD.symm j with
    | Sum.inl i => v i | Sum.inr r => (bW r : Fin d → K)
  have hli : LinearIndependent K cols := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsplit : ∑ i : Fin k, c (eD (Sum.inl i)) • v i +
        ∑ r : Fin d', c (eD (Sum.inr r)) • (bW r : Fin d → K) = 0 := by
      rw [← eD.sum_comp, Fintype.sum_sum_type] at hc; simpa [cols] using hc
    have hS0 : ∑ i : Fin k, c (eD (Sum.inl i)) • v i = 0 := by
      have hmem : ∑ i : Fin k, c (eD (Sum.inl i)) • v i ∈ S ⊓ W :=
        ⟨Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
          eq_neg_of_add_eq_zero_left hsplit ▸ Submodule.neg_mem W
            (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (bW r).property)⟩
      rw [hW.inf_eq_bot] at hmem; exact hmem
    have hW0 : ∑ r : Fin d', c (eD (Sum.inr r)) • (bW r : Fin d → K) = 0 := by
      rw [hS0, zero_add] at hsplit; exact hsplit
    intro j; obtain ⟨u, rfl⟩ := eD.surjective j
    cases u with
    | inl i => exact Fintype.linearIndependent_iff.mp hv _ hS0 i
    | inr r =>
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent _
        (Subtype.ext (by simpa using hW0)) r
  let Q : Matrix (Fin d) (Fin d) K := Matrix.of fun a b ↦ cols b a
  have hinj : Function.Injective Q.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hsum : ∑ b : Fin d, c b • cols b = 0 := funext fun a ↦ by
      simpa [Q, mulVecLin_apply, mulVec, dotProduct, mul_comm] using congrFun hc a
    funext b; exact Fintype.linearIndependent_iff.mp hli c hsum b
  have hunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr <|
    isUnit_iff_ne_zero.mpr fun h0 ↦ by
      obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hw0 (hinj (by simpa [mulVecLin_apply] using hw))
  refine ⟨Q, hunit, fun i ↦ funext fun a ↦ ?_⟩
  change (Q *ᵥ Pi.single (eD (Sum.inl i)) 1) a = v i a
  simp [Q, mulVec, dotProduct, Pi.single_apply, cols]

/-- For a minimal-degree nonzero right kernel chain `x` of degree `ε`, both
`y i := E *ᵥ x i.castSucc` and `x` are linearly independent over `K`. -/
private theorem minimal_rightKernel_linearIndependent {m n ε : ℕ} {K : Type*} [Field K]
    {E A : Matrix (Fin m) (Fin n) K} {x : Fin (ε + 1) → Fin n → K}
    (hx : IsRightKernelChain E A x) (hmin : ∀ d < ε, ¬HasRightKernelOfDeg E A d) :
    LinearIndependent K (fun i : Fin ε ↦ E *ᵥ x i.castSucc) ∧ LinearIndependent K x := by
  classical
  rcases hx with ⟨⟨r₀, hr₀⟩, h0, hstep, hlast⟩
  cases ε with
  | zero =>
    refine ⟨linearIndependent_empty_type, Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    have hr0 : r₀ = 0 := Fin.ext (by omega)
    subst hj0; subst hr0
    exact (smul_eq_zero.mp (by simpa using hc)).resolve_right hr₀
  | succ ε' =>
    have hx0 : x 0 ≠ 0 := fun hzero ↦ hmin ε' (Nat.lt_succ_self ε') <| by
      refine ⟨fun i ↦ x i.succ, ?_, ?_, fun i ↦ hstep i.succ, hlast⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (show r₀ ≠ 0 from fun h ↦ hr₀ (h ▸ hzero))
        exact ⟨i, hr₀⟩
      · rw [← hstep 0]; simp [hzero]
    have hxlast : x (Fin.last (ε' + 1)) ≠ 0 := fun hzero ↦ hmin ε' (Nat.lt_succ_self ε') <| by
      refine ⟨fun i ↦ x i.castSucc, ?_, h0, fun i ↦ hstep i.castSucc, ?_⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr
          (show r₀ ≠ Fin.last (ε' + 1) from fun h ↦ hr₀ (h ▸ hzero))
        exact ⟨i, hr₀⟩
      · rw [hstep (Fin.last ε')]; simpa [Fin.succ_last] using congrArg (A *ᵥ ·) hzero
    have hli_y : LinearIndependent K (fun i : Fin (ε' + 1) ↦ E *ᵥ x i.castSucc) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      by_contra hne; push Not at hne
      let S : Finset (Fin (ε' + 1)) := Finset.univ.filter (fun i ↦ c i ≠ 0)
      have hSne : S.Nonempty := by
        rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let k : Fin (ε' + 1) := S.max' hSne
      have hck : c k ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hgt : ∀ i : Fin (ε' + 1), k < i → c i = 0 := fun i hi ↦ by
        by_contra hci
        exact not_le_of_gt hi (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩))
      apply hmin k.val k.isLt
      let v : Fin (k.val + 1) → Fin n → K := fun r ↦
        ∑ j : Fin (r.val + 1), c ⟨k.val - r.val + j.val, by omega⟩ • x ⟨j.val, by omega⟩
      have hv0 : v 0 = c k • x 0 := by
        change ∑ j : Fin 1, c ⟨k.val - 0 + j.val, by omega⟩ • x ⟨j.val, by omega⟩ = c k • x 0
        rw [Fin.sum_univ_one]; rfl
      refine ⟨v, ⟨0, hv0 ▸ smul_ne_zero hck hx0⟩, by rw [hv0, mulVec_smul, h0, smul_zero], ?_, ?_⟩
      · intro r
        simp only [v, mulVec_sum, mulVec_smul]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero]
        have hterm0 : c ⟨k.val - (r.val + 1) + 0, by omega⟩ • (A *ᵥ x ⟨0, by omega⟩) = 0 := by
          change c _ • (A *ᵥ x 0) = 0; rw [h0, smul_zero]
        rw [hterm0, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦
          congrArg₂ (· • ·) (congrArg c (Fin.ext (by dsimp; omega))) (hstep ⟨j.val, by omega⟩)
      · simp only [v, Fin.val_last, Nat.sub_self, zero_add, mulVec_sum, mulVec_smul]
        have hsum_eq : ∑ j : Fin (k.val + 1), c ⟨j.val, by omega⟩ • (E *ᵥ x ⟨j.val, by omega⟩) =
            ∑ i : Fin (ε' + 1), c i • (E *ᵥ x i.castSucc) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
            (fun j : Fin (k.val + 1) ↦ (⟨j.val, by omega⟩ : Fin (ε' + 1)))))]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))]; rfl
          · intro i _ hi
            have hki : k < i := by
              by_contra hle; apply hi
              exact Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            rw [hgt i hki, zero_smul]
        rw [hsum_eq, hc]
    refine ⟨hli_y, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
    have hE0 : ∑ i : Fin (ε' + 1), c i.castSucc • (E *ᵥ x i.castSucc) = 0 := by
      have := congrArg (E *ᵥ ·) hc
      rw [mulVec_zero, mulVec_sum, Fin.sum_univ_castSucc] at this
      simpa [mulVec_smul, hlast] using this
    have hc_init : ∀ i : Fin (ε' + 1), c i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hli_y _ hE0
    have hc_last : c (Fin.last (ε' + 1)) = 0 := by
      rw [Fin.sum_univ_castSucc] at hc
      simp only [hc_init, zero_smul, Finset.sum_const_zero, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right hxlast
    exact fun j ↦ Fin.lastCases hc_last hc_init j

/-- Minimality transfer: if `(fromBlocks E_ε B_E 0 E', fromBlocks A_ε B_A 0 A')` has no nonzero
right kernel chain of degree `< ε`, then `(E', A')` has no nonzero right kernel chain of degree
`≤ ε - 2`. -/
private theorem no_rightKernel_bottomRight_of_minimal {ε m' n' m n d : ℕ} {K : Type*} [Field K]
    (hm : ε + m' = m) (hn : (ε + 1) + n' = n)
    (B_E B_A : Matrix (Fin ε) (Fin n') K) (E' A' : Matrix (Fin m') (Fin n') K)
    (hd : d + 2 ≤ ε)
    (hmin : ∀ k < ε, ¬HasRightKernelOfDeg
      ((fromBlocks (kroneckerEpsBlockE ε) B_E 0 E').reindex
        (finSumFinEquiv.trans (finCongr hm)) (finSumFinEquiv.trans (finCongr hn)))
      ((fromBlocks (kroneckerEpsBlockA ε) B_A 0 A').reindex
        (finSumFinEquiv.trans (finCongr hm)) (finSumFinEquiv.trans (finCongr hn))) k) :
    ¬HasRightKernelOfDeg E' A' d := by
  rintro ⟨u_chain, hu_chain⟩
  let u : Fin n' → K[X] := polyVecOfChain u_chain
  have hu_ne : u ≠ 0 := polyVecOfChain_ne_zero hu_chain.1
  have hu_ker : polyPencil E' A' *ᵥ u = 0 := polyPencil_mulVec_polyVecOfChain hu_chain
  have hu_deg : ∀ j k, d < k → (u j).coeff k = 0 := fun j k hk ↦ by
    rw [polyVecOfChain_coeff]; split_ifs with h <;> [omega; rfl]
  let f : Fin ε → K[X] := -(polyPencil B_E B_A *ᵥ u)
  have hf_deg : ∀ i k, ε ≤ k → (f i).coeff k = 0 := fun i k hk ↦ by
    simp only [f, Pi.neg_apply, Polynomial.coeff_neg, neg_eq_zero, mulVec, dotProduct,
      polyPencil_apply, sub_mul, Finset.sum_sub_distrib, Polynomial.coeff_sub,
      coeff_finset_sum, coeff_X_C_mul, Polynomial.coeff_C_mul]
    have h1 : ∀ j, (match k with | 0 => 0 | k' + 1 => (u j).coeff k') = 0 := fun j ↦ by
      cases k with | zero => omega | succ k' => exact hu_deg j k' (by omega)
    simp [h1, fun j ↦ hu_deg j k (by omega)]
  let P : K[X] := ∑ i : Fin ε, Polynomial.X ^ (ε - 1 - i.val) * f i
  let q : K[X] := ∑ k ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (P.coeff (k + ε)) * Polynomial.X ^ k
  let r : K[X] := ∑ k : Fin ε, Polynomial.C (P.coeff k.val) * Polynomial.X ^ k.val
  have hr_deg : ∀ k, ε ≤ k → r.coeff k = 0 := fun k hk ↦ by
    simp only [r, coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hne : k ≠ i.val := by omega
      simp [hne]
  have hP_split : P = Polynomial.X ^ ε * q + r := by
    ext k; rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
    by_cases hk : k < ε
    · have hlt : ¬(ε ≤ k) := by omega
      simp only [hlt, ↓reduceIte, zero_add, r, coeff_finset_sum, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi; have : k ≠ i.val := fun h ↦ hi (Fin.ext h.symm); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hge : ε ≤ k := by omega
      simp only [hge, ↓reduceIte, hr_deg k hge, add_zero, q, coeff_finset_sum,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hdeg : k - ε ∈ Finset.range (P.natDegree + 1)
      · rw [Finset.sum_eq_single (k - ε)]
        · simp [Nat.sub_add_cancel hge]
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd hdeg h
      · have hgt : P.natDegree < k := by simp only [Finset.mem_range, not_lt] at hdeg; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        symm; exact Finset.sum_eq_zero fun b hb ↦ by
          have : k - ε ≠ b := fun h ↦ hdeg (h ▸ hb); simp [this]
  let w : Fin (ε + 1) → K[X] := fun j ↦
    Polynomial.X ^ j.val * q -
      ∑ i : Fin ε, if i.val < j.val then Polynomial.X ^ (j.val - 1 - i.val) * f i else 0
  have hw_step : ∀ i : Fin ε, Polynomial.X * w i.castSucc - w i.succ = f i := fun i ↦ by
    simp only [w, Fin.val_castSucc, Fin.val_succ, mul_sub, Finset.mul_sum]
    have hX : Polynomial.X * (Polynomial.X ^ i.val * q) = Polynomial.X ^ (i.val + 1) * q := by
      rw [← mul_assoc, ← pow_succ']
    rw [hX]
    have hsub : ∀ t : Fin ε,
        (if t.val < i.val + 1 then Polynomial.X ^ (i.val + 1 - 1 - t.val) * f t else 0) -
          Polynomial.X *
            (if t.val < i.val then Polynomial.X ^ (i.val - 1 - t.val) * f t else 0) =
        if t = i then f i else 0 := fun t ↦ by
      by_cases hti : t = i
      · subst hti; simp
      · have hne : t.val ≠ i.val := fun h ↦ hti (Fin.ext h)
        by_cases hlt : t.val < i.val
        · have hlt' : t.val < i.val + 1 := by omega
          simp only [hlt, hlt', hti, ↓reduceIte, Nat.add_sub_cancel]
          rw [show i.val - t.val = (i.val - 1 - t.val) + 1 by omega, pow_succ', mul_assoc,
            sub_self]
        · have hlt' : ¬(t.val < i.val + 1) := by omega
          simp [hlt, hlt', hti]
    calc Polynomial.X ^ (i.val + 1) * q -
          ∑ t : Fin ε, Polynomial.X *
            (if t.val < i.val then Polynomial.X ^ (i.val - 1 - t.val) * f t else 0) -
          (Polynomial.X ^ (i.val + 1) * q -
            ∑ t : Fin ε,
              if t.val < i.val + 1 then Polynomial.X ^ (i.val + 1 - 1 - t.val) * f t else 0)
        = ∑ t : Fin ε,
            ((if t.val < i.val + 1 then Polynomial.X ^ (i.val + 1 - 1 - t.val) * f t else 0) -
            Polynomial.X *
              (if t.val < i.val then Polynomial.X ^ (i.val - 1 - t.val) * f t else 0)) := by
          rw [Finset.sum_sub_distrib]; ring
      _ = ∑ t : Fin ε, if t = i then f i else 0 := Finset.sum_congr rfl fun t _ ↦ hsub t
      _ = f i := by simp
  have hw_deg : ∀ j k, ε ≤ k → (w j).coeff k = 0 := fun j k hk ↦ by
    have hmul : Polynomial.X ^ (ε - j.val) * w j =
        (∑ i : Fin ε,
          if j.val ≤ i.val then Polynomial.X ^ (ε - 1 - i.val) * f i else 0) - r := by
      have h1 :
          Polynomial.X ^ (ε - j.val) * (Polynomial.X ^ j.val * q) = Polynomial.X ^ ε * q := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.isLt)]
      have h2 : Polynomial.X ^ (ε - j.val) *
            ∑ i : Fin ε,
              (if i.val < j.val then Polynomial.X ^ (j.val - 1 - i.val) * f i else 0) =
          ∑ i : Fin ε, if i.val < j.val then Polynomial.X ^ (ε - 1 - i.val) * f i else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hij
        · rw [← mul_assoc, ← pow_add,
            show (ε - j.val) + (j.val - 1 - i.val) = ε - 1 - i.val by omega]
        · simp
      have hPsplit : P - ∑ i : Fin ε,
            (if i.val < j.val then Polynomial.X ^ (ε - 1 - i.val) * f i else 0) =
          ∑ i : Fin ε, if j.val ≤ i.val then Polynomial.X ^ (ε - 1 - i.val) * f i else 0 := by
        simp only [P, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : i.val < j.val
        · have hnot : ¬(j.val ≤ i.val) := by omega
          simp [hij, hnot]
        · have hle : j.val ≤ i.val := by omega
          simp [hij, hle]
      calc Polynomial.X ^ (ε - j.val) * w j
          = (P - ∑ i : Fin ε,
              (if i.val < j.val then Polynomial.X ^ (ε - 1 - i.val) * f i else 0)) - r := by
            simp only [w, mul_sub, h1, h2, eq_sub_of_add_eq hP_split.symm]; ring
        _ = _ := by rw [hPsplit]
    have hc := congrArg (fun p : K[X] ↦ p.coeff (k + (ε - j.val))) hmul
    have hlhs :
        (Polynomial.X ^ (ε - j.val) * w j).coeff (k + (ε - j.val)) = (w j).coeff k := by
      rw [Polynomial.coeff_X_pow_mul']; simp
    rw [hlhs] at hc
    conv_rhs at hc => rw [Polynomial.coeff_sub, hr_deg _ (by omega), sub_zero, coeff_finset_sum]
    rw [hc]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hij
    · rw [Polynomial.coeff_X_pow_mul']
      have hge : ε - 1 - i.val ≤ k + (ε - j.val) := by omega
      simp only [hge, ↓reduceIte]; exact hf_deg i _ (by omega)
    · simp
  let eM : Fin ε ⊕ Fin m' ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let eN : Fin (ε + 1) ⊕ Fin n' ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  let z : Fin n → K[X] := fun c ↦ match eN.symm c with | Sum.inl j => w j | Sum.inr j' => u j'
  have hz_ne : z ≠ 0 := fun h0 ↦ hu_ne <| funext fun j' ↦ by
    simpa [z] using congrFun h0 (eN (Sum.inr j'))
  have hz_deg : ∀ c k, ε - 1 < k → (z c).coeff k = 0 := fun c k hk ↦ by
    dsimp only [z]; cases eN.symm c with
    | inl j => exact hw_deg j k (by omega) | inr j' => exact hu_deg j' k (by omega)
  let E₁ := (fromBlocks (kroneckerEpsBlockE ε) B_E 0 E').reindex eM eN
  let A₁ := (fromBlocks (kroneckerEpsBlockA ε) B_A 0 A').reindex eM eN
  have hz_ker : polyPencil E₁ A₁ *ᵥ z = 0 := by
    funext a; obtain ⟨u_row, rfl⟩ := eM.surjective a
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← eN.sum_comp, Fintype.sum_sum_type]
    cases u_row with
    | inl i =>
      have hleft : ∑ j : Fin (ε + 1),
          polyPencil E₁ A₁ (eM (Sum.inl i)) (eN (Sum.inl j)) * z (eN (Sum.inl j)) =
          Polynomial.X * w i.castSucc - w i.succ := by
        have hterm : ∀ j : Fin (ε + 1),
            polyPencil E₁ A₁ (eM (Sum.inl i)) (eN (Sum.inl j)) * z (eN (Sum.inl j)) =
            (if (i : ℕ) = (j : ℕ) then Polynomial.X * w j else 0) -
              (if (i : ℕ) + 1 = (j : ℕ) then w j else 0) := fun j ↦ by
          simp only [E₁, A₁, z, polyPencil_apply, reindex_apply, submatrix_apply,
            Equiv.symm_apply_apply, fromBlocks_apply₁₁, kroneckerEpsBlockE_apply,
            kroneckerEpsBlockA_apply]
          split_ifs <;> simp [sub_mul]
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i.castSucc (fun j _ hj ↦ by
              have : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single i.succ (fun j _ hj ↦ by
              have : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [this])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      have hright : ∑ j' : Fin n',
          polyPencil E₁ A₁ (eM (Sum.inl i)) (eN (Sum.inr j')) * z (eN (Sum.inr j')) = -f i := by
        simp only [f, Pi.neg_apply, neg_neg, mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j' _ ↦ by simp [E₁, A₁, z, polyPencil_apply]
      rw [hleft, hright, hw_step i, add_neg_cancel]
    | inr i' =>
      have hleft : ∑ j : Fin (ε + 1),
          polyPencil E₁ A₁ (eM (Sum.inr i')) (eN (Sum.inl j)) * z (eN (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [E₁, A₁, polyPencil_apply]
      have hright : ∑ j' : Fin n',
          polyPencil E₁ A₁ (eM (Sum.inr i')) (eN (Sum.inr j')) * z (eN (Sum.inr j')) =
          (polyPencil E' A' *ᵥ u) i' :=
        Finset.sum_congr rfl fun j' _ ↦ by simp [E₁, A₁, z, polyPencil_apply]
      rw [hleft, zero_add, hright, hu_ker]; rfl
  exact hmin (ε - 1) (by omega) ⟨_, isRightKernelChain_of_polyVec hz_ne hz_deg hz_ker⟩

/-- Existence of coupling-elimination matrices `X, Y` solving
`kroneckerEpsBlockE ε * Y + X * E' = B_E` and `kroneckerEpsBlockA ε * Y + X * A' = B_A`
when `(E', A')` has no right kernel chain of degree `ε - 2` (for `ε ≥ 2`). -/
private theorem exists_coupling_elim {ε m' n' : ℕ} {K : Type*} [Field K]
    (B_E B_A : Matrix (Fin ε) (Fin n') K) (E' A' : Matrix (Fin m') (Fin n') K)
    (hno : ∀ d, d + 2 = ε → ¬HasRightKernelOfDeg E' A' d) :
    ∃ (X : Matrix (Fin ε) (Fin m') K) (Y : Matrix (Fin (ε + 1)) (Fin n') K),
      kroneckerEpsBlockE ε * Y + X * E' = B_E ∧
      kroneckerEpsBlockA ε * Y + X * A' = B_A := by
  classical
  cases ε with
  | zero => exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ ε₁ =>
    cases ε₁ with
    | zero =>
      refine ⟨0, Matrix.of fun j c ↦ if j = 0 then B_E 0 c else B_A 0 c, ?_, ?_⟩ <;>
      · ext i c; have hi : i = 0 := Fin.ext (by omega); subst hi
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    | succ d =>
      let T : (Fin (d + 2) → Fin m' → K) →ₗ[K] (Fin (d + 1) → Fin n' → K) :=
        { toFun := fun X t ↦ X t.castSucc ᵥ* A' - X t.succ ᵥ* E'
          map_add' := fun X₁ X₂ ↦ funext fun t ↦ funext fun c ↦ by
            simp [vecMul, dotProduct, add_mul, Finset.sum_add_distrib]; ring
          map_smul' := fun r X ↦ funext fun t ↦ funext fun c ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, RingHom.id_apply, vecMul,
              dotProduct, mul_assoc]
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring }
      have hsurj : Function.Surjective T := by
        rw [← LinearMap.range_eq_top]; by_contra hne
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range T)
        have hWne : W ≠ ⊥ := fun hbot ↦ hne (by simpa [hbot] using hW.sup_eq_top)
        obtain ⟨w₀, hw₀W, hw₀ne⟩ : ∃ w ∈ W, w ≠ 0 := by
          by_contra hall; push Not at hall; exact hWne ((Submodule.eq_bot_iff W).mpr hall)
        let bW := Module.finBasis K W
        have hrepr_ne : bW.repr ⟨w₀, hw₀W⟩ ≠ 0 := fun h0 ↦
          hw₀ne (congrArg Subtype.val (bW.repr.injective (h0.trans (map_zero bW.repr).symm)))
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, bW.repr ⟨w₀, hw₀W⟩ i₀ ≠ 0 := by
          by_contra hall; push Not at hall; exact hrepr_ne (Finsupp.ext hall)
        let φ : (Fin (d + 1) → Fin n' → K) →ₗ[K] K :=
          (bW.coord i₀).comp (Submodule.projectionOnto W (LinearMap.range T) hW.symm)
        have hφ_ker : ∀ X, φ (T X) = 0 := fun X ↦ by
          simp [φ, Submodule.projectionOnto_apply_right hW.symm ⟨T X, ⟨X, rfl⟩⟩]
        have hφ_ne : φ ≠ 0 := fun h0 ↦ hi₀ (by
          have := congrArg (fun f : _ →ₗ[K] K ↦ f w₀) h0
          simpa [φ, Submodule.projectionOnto_apply_left hW.symm ⟨w₀, hw₀W⟩] using this)
        let u : Fin (d + 1) → Fin n' → K := fun t c ↦ φ (Pi.single t (Pi.single c 1))
        have hφ_eq : ∀ w : Fin (d + 1) → Fin n' → K,
            φ w = ∑ t : Fin (d + 1), dotProduct (w t) (u t) := fun w ↦ by
          have hw_decomp : w = ∑ t : Fin (d + 1), ∑ c : Fin n',
              w t c • Pi.single t (Pi.single c (1 : K)) := by
            funext t c
            rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single t]
            · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
              · simp
              · intro c' _ hc'; simp [Pi.single_eq_of_ne (Ne.symm hc')]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro t' _ ht'; simp [Pi.single_eq_of_ne (Ne.symm ht')]
            · intro h; exact absurd (Finset.mem_univ _) h
          conv_lhs => rw [hw_decomp]
          simp [map_sum, map_smul, dotProduct, u]
        have hu_ne : ∃ t, u t ≠ 0 := by
          by_contra hall; push Not at hall
          apply hφ_ne; apply LinearMap.ext; intro w; rw [hφ_eq]; simp [hall]
        have hrow : ∀ (r : Fin (d + 2)) (a : Fin m'),
            ∑ t : Fin (d + 1),
              ((if t.castSucc = r then (A' *ᵥ u t) a else 0) -
                (if t.succ = r then (E' *ᵥ u t) a else 0)) = 0 := fun r a ↦ by
          let E_ra : Fin (d + 2) → Fin m' → K := Pi.single r (Pi.single a 1)
          have hdot : ∀ (s : Fin (d + 2)) (M : Matrix (Fin m') (Fin n') K) (v : Fin n' → K),
              dotProduct (E_ra s ᵥ* M) v = if s = r then (M *ᵥ v) a else 0 := fun s M v ↦ by
            by_cases ht : s = r
            · subst ht; simp [E_ra, Pi.single_eq_same, dotProduct, vecMul, mulVec, Pi.single_apply]
            · simp [E_ra, ht]
          have hsum : ∑ t : Fin (d + 1),
              ((if t.castSucc = r then (A' *ᵥ u t) a else 0) -
                (if t.succ = r then (E' *ᵥ u t) a else 0)) =
              ∑ t : Fin (d + 1), dotProduct (T E_ra t) (u t) :=
            Finset.sum_congr rfl fun t _ ↦ by
              simp only [T, LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, hdot]
          rw [hsum, ← hφ_eq, hφ_ker]
        apply hno d rfl
        refine ⟨u, hu_ne, ?_, ?_, ?_⟩
        · ext a
          have hr := hrow 0 a
          simp only [Fin.succ_ne_zero, ↓reduceIte, sub_zero] at hr
          rw [Finset.sum_eq_single (0 : Fin (d + 1)) (fun t _ ht ↦ by
            have hne : t.castSucc ≠ (0 : Fin (d + 2)) := fun h ↦ ht (Fin.ext (by
              have := congrArg Fin.val h; simpa using this))
            simp only [hne, ↓reduceIte]) (fun h ↦ absurd (Finset.mem_univ _) h)] at hr
          simpa using hr
        · intro s; ext a
          have hr := hrow s.succ.castSucc a
          rw [Finset.sum_sub_distrib,
            Finset.sum_eq_single s.succ (fun t _ ht ↦ by
              have hne : t.castSucc ≠ s.succ.castSucc := fun h ↦ ht (Fin.castSucc_injective _ h)
              simp only [hne, ↓reduceIte]) (fun h ↦ absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single s.castSucc (fun t _ ht ↦ by
              have hne : t.succ ≠ s.succ.castSucc := fun h ↦ ht (Fin.ext (by
                have := congrArg Fin.val h
                simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega))
              simp only [hne, ↓reduceIte]) (fun h ↦ absurd (Finset.mem_univ _) h)] at hr
          have hts : s.castSucc.succ = s.succ.castSucc := Fin.ext rfl
          simp only [↓reduceIte, hts] at hr
          exact (sub_eq_zero.mp hr).symm
        · ext a
          have hr := hrow (Fin.last (d + 1)) a
          have hcs_ne : ∀ t : Fin (d + 1), t.castSucc ≠ Fin.last (d + 1) :=
            fun t ↦ (Fin.castSucc_lt_last t).ne
          simp only [hcs_ne, ↓reduceIte, zero_sub, Finset.sum_neg_distrib, neg_eq_zero] at hr
          rw [Finset.sum_eq_single (Fin.last d) (fun t _ ht ↦ by
            have hne : t.succ ≠ Fin.last (d + 1) := fun h ↦ ht (Fin.ext (by
              have := congrArg Fin.val h
              simp only [Fin.val_succ, Fin.val_last] at this ⊢; omega))
            simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)] at hr
          simpa [Fin.succ_last] using hr
      obtain ⟨Xfun, hXfun⟩ := hsurj (fun t ↦ B_A t.castSucc - B_E t.succ)
      let X : Matrix (Fin (d + 2)) (Fin m') K := Matrix.of Xfun
      let Y : Matrix (Fin (d + 3)) (Fin n') K := Matrix.of fun j c ↦
        Fin.cases (B_E 0 c - (X 0 ᵥ* E') c) (fun i ↦ B_A i c - (X i ᵥ* A') c) j
      have hY_cs : ∀ i : Fin (d + 2), ∀ c, Y i.castSucc c = B_E i c - (X i ᵥ* E') c := fun i c ↦ by
        refine Fin.cases (by simp [Y]) (fun t ↦ ?_) i
        have hcompat := congrFun (congrFun hXfun t) c
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at hcompat
        rw [show t.succ.castSucc = t.castSucc.succ from Fin.ext rfl]
        change B_A t.castSucc c - (Xfun t.castSucc ᵥ* A') c =
          B_E t.succ c - (Xfun t.succ ᵥ* E') c
        linear_combination -hcompat
      refine ⟨X, Y, ?_, ?_⟩
      · ext i c
        simp only [Matrix.add_apply, Matrix.mul_apply, kroneckerEpsBlockE_apply]
        rw [Finset.sum_eq_single i.castSucc (fun j _ hj ↦ by
          have : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [this])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [Fin.val_castSucc, ↓reduceIte, one_mul, hY_cs i c]
        change B_E i c - (∑ j, X i j * E' j c) + (∑ j, X i j * E' j c) = B_E i c; ring
      · ext i c
        simp only [Matrix.add_apply, Matrix.mul_apply, kroneckerEpsBlockA_apply]
        rw [Finset.sum_eq_single i.succ (fun j _ hj ↦ by
          have : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm); simp [this])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [Fin.val_succ, ↓reduceIte, one_mul, Y, of_apply, Fin.cases_succ]
        change B_A i c - (∑ j, X i j * A' j c) + (∑ j, X i j * A' j c) = B_A i c; ring

/-- If `(E, A)` has a nonzero right polynomial kernel, it splits off a direct-summand `ε`-block
`kroneckerEpsBlockE ε` (`ε × (ε + 1)`) strictly equivalently. -/
private theorem split_off_kroneckerEpsBlock {m n : ℕ} {K : Type*} [Field K]
    (E A : Matrix (Fin m) (Fin n) K) (hker : ∃ d, HasRightKernelOfDeg E A d) :
    ∃ (ε m' n' : ℕ) (hm : ε + m' = m) (hn : (ε + 1) + n' = n)
      (E' A' : Matrix (Fin m') (Fin n') K),
      IsStrictlyEquivPencil E A
        (blockDiag2 hm hn (kroneckerEpsBlockE ε) E')
        (blockDiag2 hm hn (kroneckerEpsBlockA ε) A') := by
  classical
  let ε : ℕ := Nat.find hker
  obtain ⟨x, hx⟩ := Nat.find_spec hker
  have hmin : ∀ d < ε, ¬HasRightKernelOfDeg E A d := fun d hd ↦ Nat.find_min hker hd
  obtain ⟨hli_y, hli_x⟩ := minimal_rightKernel_linearIndependent hx hmin
  have hε_le_m : ε ≤ m := by
    have h := hli_y.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h; exact h
  have hε1_le_n : ε + 1 ≤ n := by
    have h := hli_x.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h; exact h
  let m' : ℕ := m - ε
  let n' : ℕ := n - (ε + 1)
  have hm : ε + m' = m := by omega
  have hn : (ε + 1) + n' = n := by omega
  let eM : Fin ε ⊕ Fin m' ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let eN : Fin (ε + 1) ⊕ Fin n' ≃ Fin n := finSumFinEquiv.trans (finCongr hn)
  obtain ⟨R, ⟨uR, rfl⟩, hR⟩ := exists_unit_matrix_with_first_cols
    (fun i : Fin ε ↦ E *ᵥ x i.castSucc) hli_y hm
  obtain ⟨Q₁, hQ₁, hQ₁_cols⟩ := exists_unit_matrix_with_first_cols x hli_x hn
  let P₁ : Matrix (Fin m) (Fin m) K := uR.inv
  have hP₁ : IsUnit P₁ := uR⁻¹.isUnit
  have hP₁_y : ∀ i : Fin ε, P₁ *ᵥ (E *ᵥ x i.castSucc) = Pi.single (eM (Sum.inl i)) 1 := fun i ↦ by
    calc P₁ *ᵥ (E *ᵥ x i.castSucc)
        = uR.inv *ᵥ (uR.val *ᵥ Pi.single (eM (Sum.inl i)) 1) := by rw [hR i]
      _ = Pi.single (eM (Sum.inl i)) 1 := by rw [mulVec_mulVec, uR.inv_val, one_mulVec]
  let E₁ := P₁ * E * Q₁
  let A₁ := P₁ * A * Q₁
  let B_E : Matrix (Fin ε) (Fin n') K := Matrix.of fun i j ↦ E₁ (eM (Sum.inl i)) (eN (Sum.inr j))
  let B_A : Matrix (Fin ε) (Fin n') K := Matrix.of fun i j ↦ A₁ (eM (Sum.inl i)) (eN (Sum.inr j))
  let E' : Matrix (Fin m') (Fin n') K := Matrix.of fun i j ↦ E₁ (eM (Sum.inr i)) (eN (Sum.inr j))
  let A' : Matrix (Fin m') (Fin n') K := Matrix.of fun i j ↦ A₁ (eM (Sum.inr i)) (eN (Sum.inr j))
  have hE₁_eq : E₁ = (fromBlocks (kroneckerEpsBlockE ε) B_E 0 E').reindex eM eN := by
    ext a b; obtain ⟨u, rfl⟩ := eM.surjective a; obtain ⟨v, rfl⟩ := eN.surjective b
    cases v with
    | inl j =>
      have hcol : E₁ *ᵥ Pi.single (eN (Sum.inl j)) 1 = P₁ *ᵥ (E *ᵥ x j) := by
        simp only [E₁, ← mulVec_mulVec]; exact congrArg (P₁ *ᵥ ·) (congrArg (E *ᵥ ·) (hQ₁_cols j))
      have hent : E₁ (eM u) (eN (Sum.inl j)) = (P₁ *ᵥ (E *ᵥ x j)) (eM u) := by
        simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hcol (eM u)
      rw [hent]; refine Fin.lastCases ?_ ?_ j
      · rw [hx.2.2.2, mulVec_zero, Pi.zero_apply]
        cases u with
        | inl i =>
          simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁,
            kroneckerEpsBlockE_apply, Fin.val_last]; simp [Nat.ne_of_lt i.isLt]
        | inr i' => simp
      · intro k; rw [hP₁_y k]
        cases u with
        | inl i =>
          simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁,
            kroneckerEpsBlockE_apply, Fin.val_castSucc, Pi.single_apply, eM.apply_eq_iff_eq,
            Sum.inl.injEq, Fin.ext_iff]
        | inr i' =>
          have hne : eM (Sum.inr i') ≠ eM (Sum.inl k) := fun h ↦ by cases eM.injective h
          simp [hne]
    | inr j' => cases u <;> simp [B_E, E']
  have hA₁_eq : A₁ = (fromBlocks (kroneckerEpsBlockA ε) B_A 0 A').reindex eM eN := by
    ext a b; obtain ⟨u, rfl⟩ := eM.surjective a; obtain ⟨v, rfl⟩ := eN.surjective b
    cases v with
    | inl j =>
      have hcol : A₁ *ᵥ Pi.single (eN (Sum.inl j)) 1 = P₁ *ᵥ (A *ᵥ x j) := by
        simp only [A₁, ← mulVec_mulVec]; exact congrArg (P₁ *ᵥ ·) (congrArg (A *ᵥ ·) (hQ₁_cols j))
      have hent : A₁ (eM u) (eN (Sum.inl j)) = (P₁ *ᵥ (A *ᵥ x j)) (eM u) := by
        simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hcol (eM u)
      rw [hent]; refine Fin.cases ?_ ?_ j
      · rw [hx.2.1, mulVec_zero, Pi.zero_apply]
        cases u with
        | inl i =>
          simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁,
            kroneckerEpsBlockA_apply, Fin.val_zero]; simp
        | inr i' => simp
      · intro k; rw [← hx.2.2.1 k, hP₁_y k]
        cases u with
        | inl i =>
          simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁,
            kroneckerEpsBlockA_apply, Fin.val_succ, Nat.add_right_cancel_iff, Pi.single_apply,
            eM.apply_eq_iff_eq, Sum.inl.injEq, Fin.ext_iff]
        | inr i' =>
          have hne : eM (Sum.inr i') ≠ eM (Sum.inl k) := fun h ↦ by cases eM.injective h
          simp [hne]
    | inr j' => cases u <;> simp [B_A, A']
  have heq₁ : IsStrictlyEquivPencil E A E₁ A₁ :=
    (isStrictlyEquivPencil_iff _ _ _ _).mpr ⟨P₁, Q₁, hP₁, hQ₁, rfl, rfl⟩
  have hmin₁ : ∀ k < ε, ¬HasRightKernelOfDeg
      ((fromBlocks (kroneckerEpsBlockE ε) B_E 0 E').reindex eM eN)
      ((fromBlocks (kroneckerEpsBlockA ε) B_A 0 A').reindex eM eN) k := fun k hk ↦ by
    rw [← hE₁_eq, ← hA₁_eq, ← hasRightKernelOfDeg_of_isStrictlyEquivPencil heq₁]
    exact hmin k hk
  obtain ⟨X, Y, hXE, hXA⟩ := exists_coupling_elim B_E B_A E' A' fun d hd ↦
    no_rightKernel_bottomRight_of_minimal hm hn B_E B_A E' A' (le_of_eq hd) hmin₁
  let P₂ : Matrix (Fin m) (Fin m) K := (fromBlocks 1 (-X) 0 1).reindex eM eM
  let Q₂ : Matrix (Fin n) (Fin n) K := (fromBlocks 1 (-Y) 0 1).reindex eN eN
  have hP₂ : IsUnit P₂ := by
    refine ⟨⟨P₂, (fromBlocks 1 X 0 1).reindex eM eM, ?_, ?_⟩, rfl⟩ <;>
    · simp only [P₂, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
      ext i j; simp [Matrix.one_apply]
  have hQ₂ : IsUnit Q₂ := by
    refine ⟨⟨Q₂, (fromBlocks 1 Y 0 1).reindex eN eN, ?_, ?_⟩, rfl⟩ <;>
    · simp only [Q₂, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
      ext i j; simp [Matrix.one_apply]
  have hP₂_elim : ∀ (D : Matrix (Fin ε) (Fin (ε + 1)) K) (B : Matrix (Fin ε) (Fin n') K)
      (M' : Matrix (Fin m') (Fin n') K), D * Y + X * M' = B →
      P₂ * ((fromBlocks D B 0 M').reindex eM eN) * Q₂ = blockDiag2 hm hn D M' := by
    intro D B M' hBM; rw [blockDiag2_def]
    simp only [P₂, Q₂, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    have hblk : D * -Y + (B + -X * M') = 0 := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
      calc -(D * Y) + (B + -(X * M')) = B - (D * Y + X * M') := by abel
        _ = 0 := by rw [hBM, sub_self]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hblk]; rfl
  exact ⟨ε, m', n', hm, hn, E', A', heq₁.trans ((isStrictlyEquivPencil_iff _ _ _ _).mpr
    ⟨P₂, Q₂, hP₂, hQ₂, hE₁_eq ▸ hP₂_elim _ _ _ hXE, hA₁_eq ▸ hP₂_elim _ _ _ hXA⟩)⟩

end MinimalRightKernel

/-! ### 4. Kernel-free case implies regularity -/

section KernelFreeRegular

private theorem mulVec_injective_fractionRing_of_no_rightKernel {m n : ℕ} {K : Type*} [Field K]
    (E A : Matrix (Fin m) (Fin n) K) (hno : ∀ d, ¬HasRightKernelOfDeg E A d) :
    Function.Injective
      ((polyPencil E A).map (algebraMap K[X] (FractionRing K[X]))).mulVecLin := by
  classical
  let F := FractionRing K[X]
  let ι : K[X] →+* F := algebraMap K[X] F
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hv_ne
  have hv' : ((polyPencil E A).map ι *ᵥ v) = 0 := hv
  choose frac hfrac using fun j : Fin n ↦
    IsLocalization.mk'_surjective (nonZeroDivisors K[X]) (v j)
  let num : Fin n → K[X] := fun j ↦ (frac j).1
  let den : Fin n → nonZeroDivisors K[X] := fun j ↦ (frac j).2
  let D : K[X] := ∏ j : Fin n, (den j : K[X])
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (den j).property
  have hιD_ne : ι D ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective K[X] F)).mpr hD_ne
  let w : Fin n → K[X] := fun j ↦ num j * ∏ k ∈ Finset.univ.erase j, (den k : K[X])
  have hιw : ∀ j, ι (w j) = ι D * v j := fun j ↦ by
    have hD_eq : D = (den j : K[X]) * ∏ k ∈ Finset.univ.erase j, (den k : K[X]) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ (den k : K[X])) (Finset.mem_univ j)).symm
    have hmk : ι (den j : K[X]) * v j = ι (num j) := by
      rw [← hfrac j]; exact IsLocalization.mk'_spec' F (num j) (den j)
    calc ι (w j) = ι (num j) * ι (∏ k ∈ Finset.univ.erase j, (den k : K[X])) := by simp [w]
      _ = (ι (den j : K[X]) * v j) * ι (∏ k ∈ Finset.univ.erase j, (den k : K[X])) := by rw [hmk]
      _ = (ι (den j : K[X]) * ι (∏ k ∈ Finset.univ.erase j, (den k : K[X]))) * v j := by ring
      _ = ι D * v j := by rw [← map_mul, ← hD_eq]
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne <| funext fun j ↦ by
    have := hιw j; rw [congrFun h0 j, Pi.zero_apply, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hιD_ne
  have hw_ker : polyPencil E A *ᵥ w = 0 := by
    funext i; apply IsFractionRing.injective K[X] F; rw [Pi.zero_apply, map_zero]
    have hi : ι ((polyPencil E A *ᵥ w) i) = ι D * (((polyPencil E A).map ι *ᵥ v) i) := by
      simp [mulVec, dotProduct, map_sum, hιw, Finset.mul_sum, mul_left_comm]
    rw [hi, congrFun hv' i, Pi.zero_apply, mul_zero]
  let d : ℕ := Finset.univ.sup fun j : Fin n ↦ (w j).natDegree
  have hw_deg : ∀ j k, d < k → (w j).coeff k = 0 := fun j k hk ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      (Finset.le_sup (f := fun j : Fin n ↦ (w j).natDegree) (Finset.mem_univ j)) hk)
  exact hno d ⟨_, isRightKernelChain_of_polyVec hw_ne hw_deg hw_ker⟩

private theorem isRegularRectPencil_of_no_kernels {m n : ℕ} {K : Type*} [Field K]
    (E A : Matrix (Fin m) (Fin n) K)
    (hR : ∀ d, ¬HasRightKernelOfDeg E A d) (hL : ∀ d, ¬HasRightKernelOfDeg Eᵀ Aᵀ d) :
    ∃ h : m = n,
      IsRegularSquarePencil (E.submatrix id (Fin.cast h)) (A.submatrix id (Fin.cast h)) := by
  let F := FractionRing K[X]
  let ι : K[X] →+* F := algebraMap K[X] F
  have hinjR := mulVec_injective_fractionRing_of_no_rightKernel E A hR
  have hinjL := mulVec_injective_fractionRing_of_no_rightKernel Eᵀ Aᵀ hL
  have hle1 : n ≤ m := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinjR
  have hle2 : m ≤ n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinjL
  have hmn : m = n := le_antisymm hle2 hle1
  subst hmn; refine ⟨rfl, ?_⟩
  rw [isRegularSquarePencil_iff]; change (polyPencil E A).det ≠ 0; intro hdet0
  have hdetF : ((polyPencil E A).map ι).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetF
  exact hv_ne (hinjR (by simpa [mulVecLin_apply] using hv0))

end KernelFreeRegular

/-! ### 5. Main Kronecker Canonical Form theorem and regularity characterization -/

section MainResults

/-- Strong induction statement for Kronecker Canonical Form, parameterized by `s = m + n`. -/
private theorem exists_kroneckerCanonicalForm_aux {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ s : ℕ, ∀ {m n : ℕ}, m + n = s → ∀ (E A : Matrix (Fin m) (Fin n) K),
    ∃ (pε mε nε nf nσ pf pσ pη mη nη : ℕ)
      (ε : Fin pε → ℕ) (hmε : ∑ i, ε i = mε) (hnε : ∑ i, (ε i + 1) = nε)
      (rf : Fin pf → ℕ) (μf : Fin pf → K) (hsum_f : ∑ i, rf i = nf)
      (rσ : Fin pσ → ℕ) (hsum_σ : ∑ i, rσ i = nσ)
      (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
      (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n),
      (∀ i, 0 < rf i) ∧ (∀ i, 0 < rσ i) ∧
      IsStrictlyEquivPencil E A
        (blockDiag4 hm hn (kroneckerEpsPencilE ε hmε hnε) (1 : Matrix (Fin nf) (Fin nf) K)
          (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) (kroneckerEtaPencilE η hmη hnη))
        (blockDiag4 hm hn (kroneckerEpsPencilA ε hmε hnε) (jordanNormalMatrix rf μf hsum_f)
          (1 : Matrix (Fin nσ) (Fin nσ) K) (kroneckerEtaPencilA η hmη hnη)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hmn E A
    by_cases hR : ∃ d, HasRightKernelOfDeg E A d
    · obtain ⟨k, m', n', hmk, hnk, E', A', hsplit⟩ := split_off_kroneckerEpsBlock E A hR
      obtain ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, ε, hmε, hnε, rf, μf, hsum_f, rσ, hsum_σ,
        η, hmη, hnη, hm', hn', hrf, hrσ, heq'⟩ := ih (m' + n') (by omega) rfl E' A'
      have hsum_mε' : ∑ j, Fin.cons k ε j = k + mε := by rw [Fin.sum_univ_succ]; simp [hmε]
      have hsum_nε' : ∑ j, (Fin.cons k ε j + 1) = (k + 1) + nε := by
        rw [Fin.sum_univ_succ]; simp [hnε]
      have hm_new : (k + mε) + nf + nσ + mη = m := by omega
      have hn_new : ((k + 1) + nε) + nf + nσ + nη = n := by omega
      have hm1 : k + (mε + nf + nσ) = (k + mε) + nf + nσ := by omega
      have hn1 : (k + 1) + (nε + nf + nσ) = ((k + 1) + nε) + nf + nσ := by omega
      have hm2 : k + (mε + nf) = (k + mε) + nf := by omega
      have hn2 : (k + 1) + (nε + nf) = ((k + 1) + nε) + nf := by omega
      let E_eps := kroneckerEpsPencilE (R := K) ε hmε hnε
      let A_eps := kroneckerEpsPencilA (R := K) ε hmε hnε
      let E_eta := kroneckerEtaPencilE (R := K) η hmη hnη
      let A_eta := kroneckerEtaPencilA (R := K) η hmη hnη
      let Jf : Matrix (Fin nf) (Fin nf) K := jordanNormalMatrix rf μf hsum_f
      let Jσ : Matrix (Fin nσ) (Fin nσ) K := jordanNormalMatrix rσ (fun _ ↦ (0 : K)) hsum_σ
      have hstep1 := hsplit.trans ((IsStrictlyEquivPencil.refl _ _).blockDiag2 hmk hnk heq')
      have hassoc : ∀ (M0 : Matrix (Fin k) (Fin (k + 1)) K) (M1 : Matrix (Fin mε) (Fin nε) K)
          (M2 : Matrix (Fin nf) (Fin nf) K) (M3 : Matrix (Fin nσ) (Fin nσ) K)
          (M4 : Matrix (Fin mη) (Fin nη) K),
          blockDiag2 hmk hnk M0 (blockDiag4 hm' hn' M1 M2 M3 M4) =
            blockDiag4 hm_new hn_new (blockDiag2 rfl rfl M0 M1) M2 M3 M4 := fun M0 M1 M2 M3 M4 ↦ by
        rw [blockDiag4_def, blockDiag4_def,
          blockDiag2_assoc_eq hm1 hm' hm_new hmk hn1 hn' hn_new hnk M0 _ M4,
          blockDiag2_assoc_eq hm2 rfl rfl hm1 hn2 rfl rfl hn1 M0 _ M3,
          blockDiag2_assoc_eq rfl rfl rfl hm2 rfl rfl rfl hn2 M0 M1 M2]
      have hmerge := isStrictlyEquivPencil_prepend_kroneckerEpsBlock (R := K) k ε hmε hnε
        rfl rfl hsum_mε' hsum_nε'
      have hstep3 : IsStrictlyEquivPencil
          (blockDiag4 hm_new hn_new
            (blockDiag2 rfl rfl (kroneckerEpsBlockE k) E_eps) 1 Jσ E_eta)
          (blockDiag4 hm_new hn_new
            (blockDiag2 rfl rfl (kroneckerEpsBlockA k) A_eps) Jf 1 A_eta)
          (blockDiag4 hm_new hn_new
            (kroneckerEpsPencilE (Fin.cons k ε) hsum_mε' hsum_nε') 1 Jσ E_eta)
          (blockDiag4 hm_new hn_new
            (kroneckerEpsPencilA (Fin.cons k ε) hsum_mε' hsum_nε') Jf 1 A_eta) := by
        rw [blockDiag4_def, blockDiag4_def, blockDiag4_def, blockDiag4_def]
        exact (((hmerge.blockDiag2 rfl rfl (IsStrictlyEquivPencil.refl _ _)).blockDiag2 rfl rfl
          (IsStrictlyEquivPencil.refl _ _)).blockDiag2 hm_new hn_new
          (IsStrictlyEquivPencil.refl _ _))
      rw [hassoc, hassoc] at hstep1
      exact ⟨pε + 1, k + mε, (k + 1) + nε, nf, nσ, pf, pσ, pη, mη, nη,
        Fin.cons k ε, hsum_mε', hsum_nε', rf, μf, hsum_f, rσ, hsum_σ, η, hmη, hnη,
        hm_new, hn_new, hrf, hrσ, hstep1.trans hstep3⟩
    · by_cases hL : ∃ d, HasRightKernelOfDeg Eᵀ Aᵀ d
      · obtain ⟨k, n', m', hnk, hmk, E'', A'', hsplitT⟩ := split_off_kroneckerEpsBlock Eᵀ Aᵀ hL
        have hsplit : IsStrictlyEquivPencil E A
            (blockDiag2 hmk hnk (kroneckerEtaBlockE k) E''ᵀ)
            (blockDiag2 hmk hnk (kroneckerEtaBlockA k) A''ᵀ) := by
          simpa only [transpose_transpose, transpose_blockDiag2, transpose_kroneckerEpsBlockE,
            transpose_kroneckerEpsBlockA] using hsplitT.transpose
        obtain ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, ε, hmε, hnε, rf, μf, hsum_f, rσ, hsum_σ,
          η, hmη, hnη, hm', hn', hrf, hrσ, heq'⟩ := ih (m' + n') (by omega) rfl E''ᵀ A''ᵀ
        have hsum_mη' : ∑ j, (Fin.cons k η j + 1) = (k + 1) + mη := by
          rw [Fin.sum_univ_succ]; simp [hmη]
        have hsum_nη' : ∑ j, Fin.cons k η j = k + nη := by rw [Fin.sum_univ_succ]; simp [hnη]
        have hm_new : mε + nf + nσ + ((k + 1) + mη) = m := by omega
        have hn_new : nε + nf + nσ + (k + nη) = n := by omega
        have hm_sw : m' + (k + 1) = m := by omega
        have hn_sw : n' + k = n := by omega
        have h_mη_sw : mη + (k + 1) = (k + 1) + mη := by omega
        have h_nη_sw : nη + k = k + nη := by omega
        let E_eps := kroneckerEpsPencilE (R := K) ε hmε hnε
        let A_eps := kroneckerEpsPencilA (R := K) ε hmε hnε
        let E_eta := kroneckerEtaPencilE (R := K) η hmη hnη
        let A_eta := kroneckerEtaPencilA (R := K) η hmη hnη
        let Jf : Matrix (Fin nf) (Fin nf) K := jordanNormalMatrix rf μf hsum_f
        let Jσ : Matrix (Fin nσ) (Fin nσ) K := jordanNormalMatrix rσ (fun _ ↦ (0 : K)) hsum_σ
        have hstep1 := (hsplit.trans
          ((IsStrictlyEquivPencil.refl _ _).blockDiag2 hmk hnk heq')).trans
          (blockDiag2_comm hmk hnk hm_sw hn_sw
            (kroneckerEtaBlockE (R := K) k) (kroneckerEtaBlockA k)
            (blockDiag4 hm' hn' E_eps 1 Jσ E_eta) (blockDiag4 hm' hn' A_eps Jf 1 A_eta))
        have hassoc : ∀ (M1 : Matrix (Fin mε) (Fin nε) K) (M2 : Matrix (Fin nf) (Fin nf) K)
            (M3 : Matrix (Fin nσ) (Fin nσ) K) (M4 : Matrix (Fin mη) (Fin nη) K)
            (M5 : Matrix (Fin (k + 1)) (Fin k) K),
            blockDiag2 hm_sw hn_sw (blockDiag4 hm' hn' M1 M2 M3 M4) M5 =
              blockDiag4 hm_new hn_new M1 M2 M3 (blockDiag2 h_mη_sw h_nη_sw M4 M5) :=
          fun M1 M2 M3 M4 M5 ↦ by
            rw [blockDiag4_def, blockDiag4_def,
              blockDiag2_assoc_eq hm' h_mη_sw hm_sw hm_new hn' h_nη_sw hn_sw hn_new]
        rw [hassoc, hassoc] at hstep1
        have hcomm2 := blockDiag2_comm h_mη_sw h_nη_sw rfl rfl
          E_eta A_eta (kroneckerEtaBlockE (R := K) k) (kroneckerEtaBlockA k)
        have hmerge := isStrictlyEquivPencil_prepend_kroneckerEtaBlock (R := K) k η hmη hnη
          rfl rfl hsum_mη' hsum_nη'
        have htail : IsStrictlyEquivPencil
            (blockDiag4 hm_new hn_new E_eps 1 Jσ
              (blockDiag2 h_mη_sw h_nη_sw E_eta (kroneckerEtaBlockE k)))
            (blockDiag4 hm_new hn_new A_eps Jf 1
              (blockDiag2 h_mη_sw h_nη_sw A_eta (kroneckerEtaBlockA k)))
            (blockDiag4 hm_new hn_new E_eps 1 Jσ
              (kroneckerEtaPencilE (Fin.cons k η) hsum_mη' hsum_nη'))
            (blockDiag4 hm_new hn_new A_eps Jf 1
              (kroneckerEtaPencilA (Fin.cons k η) hsum_mη' hsum_nη')) := by
          rw [blockDiag4_def, blockDiag4_def, blockDiag4_def, blockDiag4_def]
          exact (IsStrictlyEquivPencil.refl _ _).blockDiag2 hm_new hn_new (hcomm2.trans hmerge)
        exact ⟨pε, mε, nε, nf, nσ, pf, pσ, pη + 1, (k + 1) + mη, k + nη,
          ε, hmε, hnε, rf, μf, hsum_f, rσ, hsum_σ, Fin.cons k η, hsum_mη', hsum_nη',
          hm_new, hn_new, hrf, hrσ, hstep1.trans htail⟩
      · push Not at hR hL
        obtain ⟨heq_dim, hreg⟩ := isRegularRectPencil_of_no_kernels E A hR hL
        subst heq_dim
        obtain ⟨nf, nσ, pf, pσ, rf, μf, rσ, hsum_f, hsum_σ, hdim, P, Q, hrf, hrσ, hP, hQ,
          hE, hA⟩ := exists_weierstrassCanonicalForm E A hreg
        have hm0 : 0 + nf + nσ + 0 = m := by omega
        refine ⟨0, 0, 0, nf, nσ, pf, pσ, 0, 0, 0,
          Fin.elim0, rfl, rfl, rf, μf, hsum_f, rσ, hsum_σ, Fin.elim0, rfl, rfl, hm0, hm0,
          hrf, hrσ, (isStrictlyEquivPencil_iff _ _ _ _).mpr ⟨P, Q, hP, hQ, ?_, ?_⟩⟩
        · rw [hE, blockDiag4_zero_ends hm0 hm0 hdim hdim]
        · rw [hA, blockDiag4_zero_ends hm0 hm0 hdim hdim]

/-- **Kronecker Canonical Form (KCF)**: every rectangular matrix pencil `(E, A)` of size `m × n`
over an algebraically closed field `K` is strictly equivalent (`P * E * Q`, `P * A * Q` with
invertible `P, Q`) to a four-block diagonal canonical pencil consisting of right-singular (`ε`)
blocks, finite Jordan blocks `(I, J_f)`, infinite Jordan blocks `(J_σ, I)`, and left-singular
(`η`) blocks. -/
theorem exists_kroneckerCanonicalForm {m n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    (E A : Matrix (Fin m) (Fin n) K) :
    ∃ (pε mε nε nf nσ pf pσ pη mη nη : ℕ)
      (ε : Fin pε → ℕ) (hmε : ∑ i, ε i = mε) (hnε : ∑ i, (ε i + 1) = nε)
      (rf : Fin pf → ℕ) (μf : Fin pf → K) (hsum_f : ∑ i, rf i = nf)
      (rσ : Fin pσ → ℕ) (hsum_σ : ∑ i, rσ i = nσ)
      (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη)
      (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
      (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K),
      (∀ i, 0 < rf i) ∧ (∀ i, 0 < rσ i) ∧ IsUnit P ∧ IsUnit Q ∧
      P * E * Q = blockDiag4 hm hn
        (kroneckerEpsPencilE ε hmε hnε)
        (1 : Matrix (Fin nf) (Fin nf) K)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
        (kroneckerEtaPencilE η hmη hnη) ∧
      P * A * Q = blockDiag4 hm hn
        (kroneckerEpsPencilA ε hmε hnε)
        (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) K)
        (kroneckerEtaPencilA η hmη hnη) := by
  obtain ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, ε, hmε, hnε, rf, μf, hsum_f, rσ, hsum_σ,
    η, hmη, hnη, hm, hn, hrf, hrσ, heq⟩ :=
    exists_kroneckerCanonicalForm_aux (m + n) rfl E A
  obtain ⟨P, Q, hP, hQ, hE, hA⟩ := (isStrictlyEquivPencil_iff _ _ _ _).mp heq
  exact ⟨pε, mε, nε, nf, nσ, pf, pσ, pη, mη, nη, ε, hmε, hnε, rf, μf, hsum_f, rσ, hsum_σ,
    η, hmη, hnη, hm, hn, P, Q, hrf, hrσ, hP, hQ, hE, hA⟩

private theorem isRegularRectPencil_iff_of_isStrictlyEquivPencil {m n : ℕ} {K : Type*} [Field K]
    {E A E' A' : Matrix (Fin m) (Fin n) K} (heq : IsStrictlyEquivPencil E A E' A') :
    IsRegularRectPencil E A ↔ IsRegularRectPencil E' A' := by
  suffices h : ∀ {E₁ A₁ E₂ A₂ : Matrix (Fin m) (Fin n) K},
      IsStrictlyEquivPencil E₁ A₁ E₂ A₂ → IsRegularRectPencil E₁ A₁ → IsRegularRectPencil E₂ A₂ from
    ⟨h heq, h heq.symm⟩
  intro E₁ A₁ E₂ A₂ h12 hreg1
  obtain ⟨P, Q, hP, hQ, hE, hA⟩ := (isStrictlyEquivPencil_iff _ _ _ _).mp h12
  obtain ⟨hmn, hreg⟩ := (isRegularRectPencil_iff _ _).mp hreg1
  subst hmn; refine (isRegularRectPencil_iff _ _).mpr ⟨rfl, ?_⟩
  rw [isRegularSquarePencil_iff] at hreg ⊢; change (polyPencil E₂ A₂).det ≠ 0
  have hreg' : (polyPencil E₁ A₁).det ≠ 0 := by simpa [polyPencil] using hreg
  rw [← hE, ← hA, polyPencil_mul_left_right, Matrix.det_mul, Matrix.det_mul]
  have hPdet : (P.map Polynomial.C).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Polynomial.C_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp hP))
  have hQdet : (Q.map Polynomial.C).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Polynomial.C_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp hQ))
  exact mul_ne_zero (mul_ne_zero hPdet hreg') hQdet

private theorem det_polyPencil_one_upperJordanBlock_ne_zero {k : ℕ} {K : Type*} [Field K] (μ : K) :
    (polyPencil (1 : Matrix (Fin k) (Fin k) K) (upperJordanBlock k μ)).det ≠ 0 := by
  have htri : (polyPencil (1 : Matrix (Fin k) (Fin k) K)
      (upperJordanBlock k μ)).IsUpperTriangular := fun i j hij ↦ by
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by have : (j : ℕ) < (i : ℕ) := hij; omega
    rw [polyPencil_apply, Matrix.one_apply_ne h1, upperJordanBlock_apply_of_ne k μ h1 h2]; simp
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hdiag : polyPencil (1 : Matrix (Fin k) (Fin k) K) (upperJordanBlock k μ) i i =
      Polynomial.X - Polynomial.C μ := by
    rw [polyPencil_apply, Matrix.one_apply_eq, upperJordanBlock_apply_diag]; simp
  rw [hdiag]; exact Polynomial.X_sub_C_ne_zero μ

private theorem det_polyPencil_upperJordanBlock_zero_one_ne_zero {k : ℕ} {K : Type*} [Field K] :
    (polyPencil (upperJordanBlock k (0 : K)) (1 : Matrix (Fin k) (Fin k) K)).det ≠ 0 := by
  have htri : (polyPencil (upperJordanBlock k (0 : K))
      (1 : Matrix (Fin k) (Fin k) K)).IsUpperTriangular := fun i j hij ↦ by
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by have : (j : ℕ) < (i : ℕ) := hij; omega
    rw [polyPencil_apply, Matrix.one_apply_ne h1, upperJordanBlock_apply_of_ne k (0 : K) h1 h2]
    simp
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  have hdiag : polyPencil (upperJordanBlock k (0 : K)) (1 : Matrix (Fin k) (Fin k) K) i i = -1 := by
    rw [polyPencil_apply, Matrix.one_apply_eq, upperJordanBlock_apply_diag]; simp
  rw [hdiag]; exact neg_ne_zero.mpr one_ne_zero

private theorem polyPencil_blockDiag2 {m₁ m₂ n₁ n₂ m n : ℕ} {K : Type*} [CommRing K]
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (E₁ A₁ : Matrix (Fin m₁) (Fin n₁) K) (E₂ A₂ : Matrix (Fin m₂) (Fin n₂) K) :
    polyPencil (blockDiag2 hm hn E₁ E₂) (blockDiag2 hm hn A₁ A₂) =
      blockDiag2 hm hn (polyPencil E₁ A₁) (polyPencil E₂ A₂) := by
  ext i j; simp only [polyPencil_apply, blockDiag2_apply]; split_ifs <;> simp

private theorem polyPencil_sigmaBlockDiag {p n : ℕ} {K : Type*} [CommRing K]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    (E B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K) :
    polyPencil (sigmaBlockDiag r hsum E) (sigmaBlockDiag r hsum B) =
      sigmaBlockDiag r hsum (fun i ↦ polyPencil (E i) (B i)) := by
  ext a b
  obtain ⟨⟨k₁, i⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective a
  obtain ⟨⟨k₂, j⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr hsum)).surjective b
  simp only [polyPencil_apply, sigmaBlockDiag_def, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  by_cases hk : k₁ = k₂
  · subst hk; simp [blockDiagonal'_apply_eq, polyPencil_apply]
  · simp [blockDiagonal'_apply_ne _ _ _ hk]

private theorem hasRightKernel_kroneckerEpsBlock {k : ℕ} {K : Type*} [Field K] :
    HasRightKernelOfDeg (kroneckerEpsBlockE (R := K) k) (kroneckerEpsBlockA k) k := by
  classical
  refine ⟨fun (r : Fin (k + 1)) ↦ Pi.single r (1 : K), ⟨(0 : Fin (k + 1)), fun h ↦ ?_⟩,
    ?_, ?_, ?_⟩
  · have h0 : (Pi.single (0 : Fin (k + 1)) (1 : K) : Fin (k + 1) → K) 0 = 0 := congrFun h 0
    simp at h0
  · ext i; simp [mulVec, dotProduct, Pi.single_apply]
  · intro i; ext a; simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single i.castSucc (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single i.succ (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · ext i; simp [mulVec, dotProduct, Pi.single_apply, Nat.ne_of_lt i.isLt]

private theorem hasRightKernel_sigmaRectBlockDiag {p m n d : ℕ} {K : Type*} [Field K]
    (rm rn : Fin p → ℕ) (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n)
    (E B : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) K) (i₀ : Fin p)
    (hker : HasRightKernelOfDeg (E i₀) (B i₀) d) :
    HasRightKernelOfDeg (sigmaRectBlockDiag rm rn hm hn E)
      (sigmaRectBlockDiag rm rn hm hn B) d := by
  classical
  rcases hker with ⟨x, ⟨r₀, hr₀⟩, h0, hstep, hlast⟩
  let eM := finSigmaFinEquiv.trans (finCongr hm)
  let eN := finSigmaFinEquiv.trans (finCongr hn)
  let lift : (Fin (rn i₀) → K) → (Fin n → K) := fun v c ↦
    let idx := eN.symm c
    if h : idx.1 = i₀ then v (Fin.cast (congrArg rn h) idx.2) else 0
  have hlift_same : ∀ (v : Fin (rn i₀) → K) (j : Fin (rn i₀)), lift v (eN ⟨i₀, j⟩) = v j :=
    fun v j ↦ by
      dsimp only [lift]
      generalize hp : eN.symm (eN ⟨i₀, j⟩) = q
      rw [eN.symm_apply_apply] at hp; subst hp; simp
  have hmul : ∀ (M : ∀ i, Matrix (Fin (rm i)) (Fin (rn i)) K) (v : Fin (rn i₀) → K)
      (l : Fin p) (r : Fin (rm l)),
      (sigmaRectBlockDiag rm rn hm hn M *ᵥ lift v) (eM ⟨l, r⟩) =
        if h : l = i₀ then (M i₀ *ᵥ v) (Fin.cast (congrArg rm h) r) else 0 := by
    intro M v l r; simp only [mulVec, dotProduct]
    rw [← eN.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i₀]
    · by_cases hl : l = i₀
      · subst hl; simp only [↓reduceDIte, Fin.cast_refl]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hlift_same]; simp [eM, eN]
      · simp only [hl, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have h0' : sigmaRectBlockDiag rm rn hm hn M (eM ⟨l, r⟩) (eN ⟨i₀, j⟩) = 0 := by
            simp [sigmaRectBlockDiag_def, eM, eN, blockDiagonal'_apply_ne _ _ _ hl]
          rw [h0', zero_mul]
    · intro l' _ hl'
      exact Finset.sum_eq_zero fun j _ ↦ by
        have h := eN.symm_apply_apply ⟨l', j⟩
        have h0' : lift v (eN ⟨l', j⟩) = 0 := by simp only [lift, h, hl', ↓reduceDIte]
        rw [h0', mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun r ↦ lift (x r), ⟨r₀, fun h ↦ hr₀ (funext fun j ↦ ?_)⟩, ?_, ?_, ?_⟩
  · simpa [hlift_same] using congrFun h (eN ⟨i₀, j⟩)
  · ext a; obtain ⟨⟨l, r⟩, rfl⟩ := eM.surjective a; rw [hmul B (x 0) l r, h0]; simp
  · intro i; ext a; obtain ⟨⟨l, r⟩, rfl⟩ := eM.surjective a
    rw [hmul E _ l r, hmul B _ l r, hstep i]
  · ext a; obtain ⟨⟨l, r⟩, rfl⟩ := eM.surjective a; rw [hmul E _ l r, hlast]; simp

private theorem hasRightKernel_blockDiag2_left {m₁ m₂ n₁ n₂ m n d : ℕ} {K : Type*} [Field K]
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (E₁ A₁ : Matrix (Fin m₁) (Fin n₁) K) (E₂ A₂ : Matrix (Fin m₂) (Fin n₂) K)
    (hker : HasRightKernelOfDeg E₁ A₁ d) :
    HasRightKernelOfDeg (blockDiag2 hm hn E₁ E₂) (blockDiag2 hm hn A₁ A₂) d := by
  rcases hker with ⟨x, ⟨r₀, hr₀⟩, h0, hstep, hlast⟩
  let eM := finSumFinEquiv.trans (finCongr hm)
  let eN := finSumFinEquiv.trans (finCongr hn)
  let lift : (Fin n₁ → K) → (Fin n → K) := fun v c ↦ match eN.symm c with
    | Sum.inl j => v j | Sum.inr _ => 0
  have hmul : ∀ (M₁ : Matrix (Fin m₁) (Fin n₁) K) (M₂ : Matrix (Fin m₂) (Fin n₂) K)
      (v : Fin n₁ → K) (a : Fin m),
      (blockDiag2 hm hn M₁ M₂ *ᵥ lift v) a =
        match eM.symm a with | Sum.inl i => (M₁ *ᵥ v) i | Sum.inr _ => 0 := by
    intro M₁ M₂ v a; obtain ⟨u, rfl⟩ := eM.surjective a
    simp only [mulVec, dotProduct, eM.symm_apply_apply]; rw [← eN.sum_comp, Fintype.sum_sum_type]
    cases u with
    | inl i =>
      have h2 : ∑ j : Fin n₂, blockDiag2 hm hn M₁ M₂ (eM (Sum.inl i)) (eN (Sum.inr j)) *
          lift v (eN (Sum.inr j)) = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [lift]
      rw [h2, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ by simp [lift, eM, eN]
    | inr i' =>
      have h1 : ∑ j : Fin n₁, blockDiag2 hm hn M₁ M₂ (eM (Sum.inr i')) (eN (Sum.inl j)) *
          lift v (eN (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [blockDiag2_def, eM, eN]
      have h2 : ∑ j : Fin n₂, blockDiag2 hm hn M₁ M₂ (eM (Sum.inr i')) (eN (Sum.inr j)) *
          lift v (eN (Sum.inr j)) = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [lift]
      rw [h1, h2, add_zero]
  refine ⟨fun r ↦ lift (x r), ⟨r₀, fun h ↦ hr₀ (funext fun j ↦ ?_)⟩, ?_, ?_, ?_⟩
  · simpa [lift] using congrFun h (eN (Sum.inl j))
  · ext a; rw [hmul A₁ A₂ _ a, h0]; cases eM.symm a <;> rfl
  · intro i; ext a; rw [hmul E₁ E₂ _ a, hmul A₁ A₂ _ a, hstep i]
  · ext a; rw [hmul E₁ E₂ _ a, hlast]; cases eM.symm a <;> rfl

/-- A matrix pencil `(E, A)` over a field `K` is regular if and only if any Kronecker canonical
form decomposition of `(E, A)` has no right-singular (`ε`) blocks and no left-singular (`η`)
blocks (`pε = 0 ∧ pη = 0`), in which case the Kronecker canonical form reduces to the Weierstrass
canonical form. -/
theorem isRegularRectPencil_iff_kronecker_no_singular_blocks
    {m n pε mε nε nf nσ pf pσ pη mη nη : ℕ} {K : Type*} [Field K]
    {E A : Matrix (Fin m) (Fin n) K}
    {ε : Fin pε → ℕ} {hmε : ∑ i, ε i = mε} {hnε : ∑ i, (ε i + 1) = nε}
    {rf : Fin pf → ℕ} {μf : Fin pf → K} {hsum_f : ∑ i, rf i = nf}
    {rσ : Fin pσ → ℕ} {hsum_σ : ∑ i, rσ i = nσ}
    {η : Fin pη → ℕ} {hmη : ∑ i, (η i + 1) = mη} {hnη : ∑ i, η i = nη}
    {hm : mε + nf + nσ + mη = m} {hn : nε + nf + nσ + nη = n}
    {P : Matrix (Fin m) (Fin m) K} {Q : Matrix (Fin n) (Fin n) K}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hE : P * E * Q = blockDiag4 hm hn
      (kroneckerEpsPencilE ε hmε hnε)
      (1 : Matrix (Fin nf) (Fin nf) K)
      (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
      (kroneckerEtaPencilE η hmη hnη))
    (hA : P * A * Q = blockDiag4 hm hn
      (kroneckerEpsPencilA ε hmε hnε)
      (jordanNormalMatrix rf μf hsum_f)
      (1 : Matrix (Fin nσ) (Fin nσ) K)
      (kroneckerEtaPencilA η hmη hnη)) :
    IsRegularRectPencil E A ↔ pε = 0 ∧ pη = 0 := by
  let E_kcf := blockDiag4 hm hn (kroneckerEpsPencilE (R := K) ε hmε hnε)
    (1 : Matrix (Fin nf) (Fin nf) K) (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ)
    (kroneckerEtaPencilE η hmη hnη)
  let A_kcf := blockDiag4 hm hn (kroneckerEpsPencilA (R := K) ε hmε hnε)
    (jordanNormalMatrix rf μf hsum_f) (1 : Matrix (Fin nσ) (Fin nσ) K)
    (kroneckerEtaPencilA η hmη hnη)
  rw [isRegularRectPencil_iff_of_isStrictlyEquivPencil
    ((isStrictlyEquivPencil_iff _ _ _ _).mpr ⟨P, Q, hP, hQ, hE, hA⟩)]
  have hε_dim : mε + pε = nε := by
    rw [← hmε, ← hnε, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hη_dim : nη + pη = mη := by
    rw [← hmη, ← hnη, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  constructor
  · intro hreg_kcf
    obtain ⟨hmn, hreg⟩ := (isRegularRectPencil_iff _ _).mp hreg_kcf
    have hp_eq : pε = pη := by omega
    suffices hpε : pε = 0 from ⟨hpε, hp_eq ▸ hpε⟩
    by_contra hpε_ne; subst hmn
    let i₀ : Fin pε := ⟨0, Nat.pos_of_ne_zero hpε_ne⟩
    have hker_eps : HasRightKernelOfDeg
        (kroneckerEpsPencilE (R := K) ε hmε hnε) (kroneckerEpsPencilA ε hmε hnε) (ε i₀) := by
      rw [kroneckerEpsPencilE_def, kroneckerEpsPencilA_def]
      exact hasRightKernel_sigmaRectBlockDiag ε (fun i ↦ ε i + 1) hmε hnε
        (fun i ↦ kroneckerEpsBlockE (ε i)) (fun i ↦ kroneckerEpsBlockA (ε i)) i₀
        hasRightKernel_kroneckerEpsBlock
    obtain ⟨x, hx⟩ : HasRightKernelOfDeg E_kcf A_kcf (ε i₀) := by
      dsimp only [E_kcf, A_kcf]; rw [blockDiag4_def, blockDiag4_def]
      exact hasRightKernel_blockDiag2_left hm hn _ _ _ _
        (hasRightKernel_blockDiag2_left rfl rfl _ _ _ _
          (hasRightKernel_blockDiag2_left rfl rfl _ _ _ _ hker_eps))
    let v : Fin m → K[X] := polyVecOfChain x
    have hv_ker : polyPencil E_kcf A_kcf *ᵥ v = 0 := polyPencil_mulVec_polyVecOfChain hx
    have hdet_ne : (polyPencil E_kcf A_kcf).det ≠ 0 := by
      rw [isRegularSquarePencil_iff] at hreg; simpa [polyPencil] using hreg
    have hadj : (polyPencil E_kcf A_kcf).det • v = 0 := by
      calc (polyPencil E_kcf A_kcf).det • v
          = ((polyPencil E_kcf A_kcf).det • (1 : Matrix (Fin m) (Fin m) K[X])) *ᵥ v := by
            simp [smul_mulVec]
        _ = (polyPencil E_kcf A_kcf).adjugate *ᵥ (polyPencil E_kcf A_kcf *ᵥ v) := by
            rw [← Matrix.adjugate_mul, mulVec_mulVec]
        _ = 0 := by rw [hv_ker, mulVec_zero]
    exact polyVecOfChain_ne_zero hx.1 <| funext fun c ↦
      (mul_eq_zero.mp (congrFun hadj c)).resolve_left hdet_ne
  · rintro ⟨rfl, rfl⟩
    have hmε0 : mε = 0 := by simpa using hmε.symm
    have hnε0 : nε = 0 := by simpa using hnε.symm
    have hmη0 : mη = 0 := by simpa using hmη.symm
    have hnη0 : nη = 0 := by simpa using hnη.symm
    subst hmε0; subst hnε0; subst hmη0; subst hnη0
    have hmn : m = n := by omega
    subst hmn; have hdim : nf + nσ = m := by omega
    refine (isRegularRectPencil_iff _ _).mpr ⟨rfl, ?_⟩
    rw [isRegularSquarePencil_iff]; change (polyPencil E_kcf A_kcf).det ≠ 0
    have hE2 : E_kcf = blockDiag2 hdim hdim (1 : Matrix (Fin nf) (Fin nf) K)
        (jordanNormalMatrix rσ (fun _ ↦ 0) hsum_σ) := blockDiag4_zero_ends hm hn hdim hdim _ _ _ _
    have hA2 : A_kcf = blockDiag2 hdim hdim (jordanNormalMatrix rf μf hsum_f)
        (1 : Matrix (Fin nσ) (Fin nσ) K) := blockDiag4_zero_ends hm hn hdim hdim _ _ _ _
    rw [hE2, hA2, polyPencil_blockDiag2, blockDiag2_def, det_reindex_self, det_fromBlocks_zero₂₁]
    refine mul_ne_zero ?_ ?_
    · rw [← sigmaBlockDiag_one rf hsum_f, jordanNormalMatrix_def, polyPencil_sigmaBlockDiag,
        sigmaBlockDiag_def, det_reindex_self, Matrix.det_blockDiagonal']
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ det_polyPencil_one_upperJordanBlock_ne_zero (μf i)
    · rw [← sigmaBlockDiag_one rσ hsum_σ, jordanNormalMatrix_def, polyPencil_sigmaBlockDiag,
        sigmaBlockDiag_def, det_reindex_self, Matrix.det_blockDiagonal']
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ det_polyPencil_upperJordanBlock_zero_one_ne_zero

end MainResults

end Matrix
