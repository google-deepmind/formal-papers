module

public import PaperLib.Algebra.Lie.JordanKronecker
public import PaperLib.Algebra.Lie.SpecialLinearSemidirect

import PaperLib.Algebra.Lie.SemidirectRemOne
import PaperLib.Algebra.Lie.SemidirectRemPred
import PaperLib.Algebra.Lie.SemidirectZariski
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Jordan–Kronecker Invariants of $\mathfrak{sl}_n(K) \ltimes (K^n)^k$

This module establishes the Kronecker-type Jordan–Kronecker theory for
`SpecialLinearSemidirect (Fin n) (Fin k) K` under standard Lean axioms:

1. **Vorushilov's Kronecker-type theorem (`vorushilov_isKroneckerType_specialLinearSemidirect`)**:
   proved directly from the pure-Kronecker pencil theorem and the Zariski-open Krylov density
   results for `1 ≤ n`, `1 ≤ k`, and
   `k = 1 ∨ n < k ∨ ∃ d r, k < n ∧ n = k * d + r ∧ (r = 1 ∨ r = k - 1)`,
   with its three standard specializations.
2. **Base cases and sharpness counterexample**:
   - `n = 1` over any infinite field `K`
     (`hasJordanKroneckerInvariants_specialLinearSemidirect_fin_one`,
     `isKroneckerType_specialLinearSemidirect_fin_one`);
   - `n = 2, k = 1` over any infinite field `K` via explicit `5 × 5` congruence to `.kronecker 2`
     (`hasJordanKroneckerInvariants_specialLinearSemidirect_fin_two_one`,
     `isKroneckerType_specialLinearSemidirect_fin_two_one`);
   - `k = n ≥ 2` sharpness counterexample (`not_isKroneckerType_specialLinearSemidirect_self`).
3. **Open intermediate-remainder conjecture (`SpecialLinearSemidirectKroneckerConjecture`)**:
   canonical statement over algebraically closed fields of characteristic zero for `k < n`,
   `n = k * d + r`, `1 < r < k - 1`, parameter sanity theorems, and conditional Kronecker-type
   corollary.

## References

* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra
open LinearMap (BilinForm)
open scoped Matrix

/-! ### 1. Base Case `n = 1` and Vorushilov's Kronecker-Type Theorem -/

section Vorushilov

/-- Base case `n = 1` over an infinite field `K`: `SpecialLinearSemidirect (Fin 1) (Fin k) K`
is isomorphic to the `k`-dimensional abelian Lie algebra `Fin k → K`, and therefore has generic
Jordan–Kronecker invariants `⟨Multiset.replicate k 1, 0⟩`. -/
theorem hasJordanKroneckerInvariants_specialLinearSemidirect_fin_one
    (K : Type*) [Field K] [Infinite K] (k : ℕ) :
    HasJordanKroneckerInvariants K (SpecialLinearSemidirect (Fin 1) (Fin k) K)
      ⟨Multiset.replicate k 1, 0⟩ := by
  let _instLR : LieRing (Fin k → K) := LieRing.ofAssociativeRing
  let _instLA : LieAlgebra K (Fin k → K) := LieAlgebra.ofAssociativeAlgebra
  have _instAb : IsLieAbelian (Fin k → K) := ⟨fun x y ↦ by
    ext i; change x i * y i - y i * x i = 0; ring⟩
  have hAb := hasJordanKroneckerInvariants_of_isLieAbelian (K := K) (L := Fin k → K)
  rw [Module.finrank_pi, Fintype.card_fin] at hAb
  exact hAb.congr (SpecialLinearSemidirect.lieEquivPiOfSubsingleton (Fin 1) (Fin k) K).symm

/-- Base case `n = 1` over an infinite field `K`: `SpecialLinearSemidirect (Fin 1) (Fin k) K`
is of Kronecker type. -/
theorem isKroneckerType_specialLinearSemidirect_fin_one (K : Type*) [Field K] [Infinite K]
    (k : ℕ) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin 1) (Fin k) K) :=
  HasJordanKroneckerInvariants.isKroneckerType_of_jordanSegre_eq_zero
    (hasJordanKroneckerInvariants_specialLinearSemidirect_fin_one K k) rfl

/-- **Vorushilov's Kronecker-type theorem** for $\mathfrak{sl}_n(K) \ltimes (K^n)^k$: over an
algebraically closed field $K$ of characteristic zero, for all $n \ge 1$ and $k \ge 1$ with
$k = 1$, $n < k$, or $k < n$ and $n = kd + r$ with $r \in \{1, k - 1\}$, the Jordan–Kronecker
invariants of `SpecialLinearSemidirect (Fin n) (Fin k) K` are purely of Kronecker type (no Jordan
blocks).

Published source: K. S. Vorushilov, "Jordan–Kronecker invariants of semidirect sums of the form
$\mathrm{sl}(n) + (\mathbb{R}^n)^k$ and $\mathrm{gl}(n) + (\mathbb{R}^n)^k$",
*Fundam. Prikl. Mat.* **22**:6 (2019), 3–18 (*J. Math. Sci. (N.Y.)* **262**:5 (2022),
602–612), Theorem 1 & Theorem 3. -/
theorem vorushilov_isKroneckerType_specialLinearSemidirect
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hcase : k = 1 ∨ n < k ∨ ∃ d r : ℕ, k < n ∧ n = k * d + r ∧ (r = 1 ∨ r = k - 1)) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) := by
  by_cases hn1 : n = 1
  · subst hn1
    exact isKroneckerType_specialLinearSemidirect_fin_one K k
  · rcases hcase with rfl | hlt | ⟨d, r, hkn, hneq, hr⟩
    · exact PaperLib.SemidirectKronecker.isKroneckerType_of_rem_one_zariski K le_rfl
        (by omega : 1 ≤ n - 1) (by omega : n = 1 * (n - 1) + 1)
    · exact PaperLib.SemidirectKronecker.isKroneckerType_of_lt_zariski K hn hlt
    · rcases hr with rfl | rfl
      · exact PaperLib.SemidirectKronecker.isKroneckerType_of_rem_one_zariski K hk
          (Nat.pos_of_ne_zero fun hd0 ↦ by subst hd0; simp at hneq; omega) hneq
      · by_cases hk1 : k = 1
        · subst hk1
          exact PaperLib.SemidirectKronecker.isKroneckerType_of_rem_one_zariski K le_rfl
            (by omega : 1 ≤ n - 1) (by omega : n = 1 * (n - 1) + 1)
        · exact PaperLib.SemidirectKronecker.isKroneckerType_of_rem_pred_zariski K
            (by omega : 2 ≤ k)
            (Nat.pos_of_ne_zero fun hd0 ↦ by subst hd0; simp at hneq; omega) hneq

/-- Specialization of Vorushilov's theorem to the single-copy special affine Lie algebra
`k = 1`. -/
theorem isKroneckerType_specialLinearSemidirect_one
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin 1) K) :=
  vorushilov_isKroneckerType_specialLinearSemidirect K hn le_rfl (Or.inl rfl)

/-- Vorushilov's Theorem 1: when `1 ≤ n < k`,
`SpecialLinearSemidirect (Fin n) (Fin k) K` is of Kronecker type. -/
theorem isKroneckerType_specialLinearSemidirect_of_lt
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] {n k : ℕ}
    (hn : 1 ≤ n) (hlnk : n < k) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  vorushilov_isKroneckerType_specialLinearSemidirect K hn (by omega) (Or.inr (Or.inl hlnk))

/-- Vorushilov's Theorem 3 boundary remainders: for `0 < k < n` and `n = k * d + r` with
`r = 1` or `r = k - 1`, `SpecialLinearSemidirect (Fin n) (Fin k) K` is of Kronecker type. -/
theorem isKroneckerType_specialLinearSemidirect_of_rem_one_or_pred
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] {n k d r : ℕ}
    (hk : 0 < k) (hkn : k < n) (hn : n = k * d + r) (hr : r = 1 ∨ r = k - 1) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  vorushilov_isKroneckerType_specialLinearSemidirect K (by omega) hk
    (Or.inr (Or.inr ⟨d, r, hkn, hn, hr⟩))

end Vorushilov

/-! ### 2. Additional Base Cases and Sharpness Counterexample -/

section BaseCasesAndSharpness

private lemma inl_single_basis_eval {K : Type*} [Field K]
    (x : Module.Dual K (SpecialLinearSemidirect (Fin 2) (Fin 1) K)) (v : Fin 2 → K) :
    x (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v)) = dotProduct
      (fun i ↦ x (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single i 1))) v := by
  have hv : (fun _ : Fin 1 ↦ v) = v 0 • (fun _ ↦ Pi.single (0 : Fin 2) (1 : K)) +
      v 1 • (fun _ ↦ Pi.single (1 : Fin 2) (1 : K)) := by
    ext _ i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    dotProduct, Fin.sum_univ_two]
  ring

private lemma bilin_eq_of_isAlt_of_lt {K : Type*} [Field K]
    (B₁ B₂ : BilinForm K (BilinForm.SkewPencilCarrier K [.kronecker 2]))
    (h₁ : B₁.IsAlt) (h₂ : B₂.IsAlt)
    (hlt : ∀ i j : Fin 5, i.val < j.val →
      B₁ (fun _ k ↦ if k.val = i.val then 1 else 0) (fun _ k ↦ if k.val = j.val then 1 else 0) =
      B₂ (fun _ k ↦ if k.val = i.val then 1 else 0) (fun _ k ↦ if k.val = j.val then 1 else 0)) :
    B₁ = B₂ := by
  let e : Fin 5 → BilinForm.SkewPencilCarrier K [.kronecker 2] :=
    fun i _ k ↦ if k.val = i.val then 1 else 0
  have hswap (B : BilinForm K (BilinForm.SkewPencilCarrier K [.kronecker 2])) (hB : B.IsAlt)
      (a b : BilinForm.SkewPencilCarrier K [.kronecker 2]) : B a b = -B b a := by
    have hz := hB (a + b)
    simp only [map_add, LinearMap.add_apply, hB a, hB b, zero_add, add_zero] at hz
    exact eq_neg_of_add_eq_zero_right hz
  have heq : ∀ i j : Fin 5, B₁ (e i) (e j) = B₂ (e i) (e j) := by
    intro i j
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact hlt i j hij
    · have hij' : i = j := Fin.ext hij; subst hij'; rw [h₁ (e i), h₂ (e i)]
    · rw [hswap B₁ h₁ (e i) (e j), hswap B₂ h₂ (e i) (e j), hlt j i hij]
  have expand (u : BilinForm.SkewPencilCarrier K [.kronecker 2]) :
      u = ∑ i : Fin 5, u 0 ⟨i.val, i.isLt⟩ • e i := by
    ext p k
    have hp : p = 0 := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    subst hp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
    rw [Finset.sum_eq_single ⟨k.val, k.isLt⟩]
    · simp only [↓reduceIte, mul_one]
    · intro b _ hb; simp [show k.val ≠ b.val from fun h ↦ hb (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
  conv_lhs => rw [expand u, expand v]
  conv_rhs => rw [expand u, expand v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, heq]

private lemma linearComb_canonicalPencil_kroneckerTwo_single {K : Type*} [Field K]
    (μ lam : K) (i j : Fin 5) (hij : i.val < j.val) :
    μ * BilinForm.canonicalPencilA [.kronecker 2]
        (fun _ k ↦ if k.val = i.val then (1 : K) else 0)
        (fun _ k ↦ if k.val = j.val then (1 : K) else 0) +
      lam * BilinForm.canonicalPencilB [.kronecker 2]
        (fun _ k ↦ if k.val = i.val then (1 : K) else 0)
        (fun _ k ↦ if k.val = j.val then (1 : K) else 0) =
      μ * (if i.val = 0 ∧ j.val = 3 then 1 else if i.val = 1 ∧ j.val = 4 then 1 else 0) +
        lam * (if i.val = 1 ∧ j.val = 3 then 1 else if i.val = 2 ∧ j.val = 4 then 1 else 0) := by
  let blk : BilinForm.SkewPencilBlock K := .kronecker 2
  have hdot (M : Matrix (Fin blk.dim) (Fin blk.dim) K) :
      dotProduct (fun k : Fin blk.dim ↦ if k.val = i.val then (1 : K) else 0)
        (M *ᵥ (fun k ↦ if k.val = j.val then (1 : K) else 0)) =
        (M *ᵥ (fun k ↦ if k.val = j.val then (1 : K) else 0)) ⟨i.val, i.isLt⟩ := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single ⟨i.val, i.isLt⟩]
    · simp
    · intro k _ hk; simp [show k.val ≠ i.val from fun h ↦ hk (Fin.ext h)]
    · exact fun hi ↦ absurd (Finset.mem_univ _) hi
  have hsumA : BilinForm.canonicalPencilA [blk]
      (fun _ k ↦ if k.val = i.val then (1 : K) else 0)
      (fun _ k ↦ if k.val = j.val then (1 : K) else 0) =
      (blk.matA *ᵥ (fun k ↦ if k.val = j.val then (1 : K) else 0)) ⟨i.val, i.isLt⟩ := by
    rw [BilinForm.canonicalPencilA_apply, Finset.sum_eq_single ⟨0, by simp⟩]
    · exact hdot blk.matA
    · intro p _ hp; exact absurd (Fin.ext (Nat.lt_one_iff.mp p.isLt)) hp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hsumB : BilinForm.canonicalPencilB [blk]
      (fun _ k ↦ if k.val = i.val then (1 : K) else 0)
      (fun _ k ↦ if k.val = j.val then (1 : K) else 0) =
      (blk.matB *ᵥ (fun k ↦ if k.val = j.val then (1 : K) else 0)) ⟨i.val, i.isLt⟩ := by
    rw [BilinForm.canonicalPencilB_apply, Finset.sum_eq_single ⟨0, by simp⟩]
    · exact hdot blk.matB
    · intro p _ hp; exact absurd (Fin.ext (Nat.lt_one_iff.mp p.isLt)) hp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hcomb : μ * (blk.matA *ᵥ (fun k ↦ if k.val = j.val then (1 : K) else 0)) ⟨i.val, i.isLt⟩ +
      lam * (blk.matB *ᵥ (fun k ↦ if k.val = j.val then (1 : K) else 0)) ⟨i.val, i.isLt⟩ =
      ((μ • blk.matA + lam • blk.matB) *ᵥ
        (fun k ↦ if k.val = j.val then (1 : K) else 0)) ⟨i.val, i.isLt⟩ := by
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hsumA, hsumB, hcomb]
  by_cases hi2 : i.val ≤ 2
  · rw [BilinForm.SkewPencilBlock.kronecker_mulVec_first μ lam _ i.val hi2]
    fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
      first | exact absurd hij (by omega) | simp at hij ⊢
  · have hi3 : i.val = 3 := by omega
    have hj4 : j.val = 4 := by omega
    have heq : (⟨i.val, i.isLt⟩ : Fin blk.dim) = ⟨2 + 1 + 0, by simp [blk]⟩ := Fin.ext hi3
    rw [heq, BilinForm.SkewPencilBlock.kronecker_mulVec_last μ lam _ 0 (by omega)]
    simp [hi3, hj4]

private lemma outer_mulVec_two {K : Type*} [CommRing K] (p q w : Fin 2 → K) :
    (Matrix.of fun i j ↦ p i * q j) *ᵥ w = dotProduct q w • p := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private def finTwoOneSl0 {K : Type*} [CommRing K] (v₀ u₁ : Fin 2 → K)
    (h10 : dotProduct u₁ v₀ = 0) : SpecialLinear.sl (Fin 2) K :=
  ⟨Matrix.of fun i j ↦ v₀ i * u₁ j, by
    change (Matrix.of fun i j ↦ v₀ i * u₁ j).trace = 0
    rw [← h10]; simp [Matrix.trace, Matrix.diag, dotProduct, Fin.sum_univ_two]; ring⟩

private def finTwoOneSl1 {K : Type*} [CommRing K] (u₀ u₁ v₀ v₁ : Fin 2 → K)
    (h00 : dotProduct u₀ v₀ = 1) (h11 : dotProduct u₁ v₁ = 1) : SpecialLinear.sl (Fin 2) K :=
  ⟨Matrix.of fun i j ↦ v₁ i * u₁ j - v₀ i * u₀ j, by
    change (Matrix.of fun i j ↦ v₁ i * u₁ j - v₀ i * u₀ j).trace = 0
    have htr : (Matrix.of fun i j ↦ v₁ i * u₁ j - v₀ i * u₀ j).trace =
        dotProduct u₁ v₁ - dotProduct u₀ v₀ := by
      simp [Matrix.trace, Matrix.diag, dotProduct, Fin.sum_univ_two]; ring
    rw [htr, h11, h00, sub_self]⟩

private def finTwoOneSl2 {K : Type*} [CommRing K] (v₁ u₀ : Fin 2 → K)
    (h01 : dotProduct u₀ v₁ = 0) : SpecialLinear.sl (Fin 2) K :=
  ⟨Matrix.of fun i j ↦ -(v₁ i * u₀ j), by
    change (Matrix.of fun i j ↦ -(v₁ i * u₀ j)).trace = 0
    rw [← neg_zero, ← h01]; simp [Matrix.trace, Matrix.diag, dotProduct, Fin.sum_univ_two]; ring⟩

private lemma finTwoOneSl0_mulVec_v1 {K : Type*} [CommRing K] {v₀ u₁ v₁ : Fin 2 → K}
    (h10 : dotProduct u₁ v₀ = 0) (h11 : dotProduct u₁ v₁ = 1) :
    (finTwoOneSl0 v₀ u₁ h10).val *ᵥ v₁ = v₀ := by
  change (Matrix.of fun i j ↦ v₀ i * u₁ j) *ᵥ v₁ = v₀
  rw [outer_mulVec_two, h11, one_smul]

private lemma finTwoOneSl0_mulVec_neg_v0 {K : Type*} [CommRing K] {v₀ u₁ : Fin 2 → K}
    (h10 : dotProduct u₁ v₀ = 0) :
    (finTwoOneSl0 v₀ u₁ h10).val *ᵥ (-v₀) = 0 := by
  change (Matrix.of fun i j ↦ v₀ i * u₁ j) *ᵥ (-v₀) = 0
  rw [outer_mulVec_two, dotProduct_neg, h10, neg_zero, zero_smul]

private lemma finTwoOneSl1_mulVec_v1 {K : Type*} [CommRing K] {u₀ u₁ v₀ v₁ : Fin 2 → K}
    (h00 : dotProduct u₀ v₀ = 1) (h01 : dotProduct u₀ v₁ = 0) (h11 : dotProduct u₁ v₁ = 1) :
    (finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11).val *ᵥ v₁ = v₁ := by
  have hs : (finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11).val =
      (Matrix.of fun i j ↦ v₁ i * u₁ j) - (Matrix.of fun i j ↦ v₀ i * u₀ j) := by
    ext i j; rfl
  rw [hs, Matrix.sub_mulVec, outer_mulVec_two, outer_mulVec_two, h11, h01,
    one_smul, zero_smul, sub_zero]

private lemma finTwoOneSl1_mulVec_neg_v0 {K : Type*} [CommRing K] {u₀ u₁ v₀ v₁ : Fin 2 → K}
    (h00 : dotProduct u₀ v₀ = 1) (h10 : dotProduct u₁ v₀ = 0) (h11 : dotProduct u₁ v₁ = 1) :
    (finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11).val *ᵥ (-v₀) = v₀ := by
  have hs : (finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11).val =
      (Matrix.of fun i j ↦ v₁ i * u₁ j) - (Matrix.of fun i j ↦ v₀ i * u₀ j) := by
    ext i j; rfl
  rw [hs, Matrix.sub_mulVec, outer_mulVec_two, outer_mulVec_two, dotProduct_neg, dotProduct_neg,
    h10, h00, neg_zero, zero_smul, zero_sub, neg_one_smul, neg_neg]

private lemma finTwoOneSl2_mulVec_v1 {K : Type*} [CommRing K] {v₁ u₀ : Fin 2 → K}
    (h01 : dotProduct u₀ v₁ = 0) :
    (finTwoOneSl2 v₁ u₀ h01).val *ᵥ v₁ = 0 := by
  have hn : (finTwoOneSl2 v₁ u₀ h01).val = -(Matrix.of fun i j ↦ v₁ i * u₀ j) := by ext i j; rfl
  rw [hn, Matrix.neg_mulVec, outer_mulVec_two, h01, zero_smul, neg_zero]

private lemma finTwoOneSl2_mulVec_neg_v0 {K : Type*} [CommRing K] {v₀ v₁ u₀ : Fin 2 → K}
    (h00 : dotProduct u₀ v₀ = 1) (h01 : dotProduct u₀ v₁ = 0) :
    (finTwoOneSl2 v₁ u₀ h01).val *ᵥ (-v₀) = v₁ := by
  have hn : (finTwoOneSl2 v₁ u₀ h01).val = -(Matrix.of fun i j ↦ v₁ i * u₀ j) := by ext i j; rfl
  rw [hn, Matrix.neg_mulVec, outer_mulVec_two, dotProduct_neg, h00, neg_one_smul, neg_neg]

private def finTwoOneVec {K : Type*} [Field K]
    (x a : Module.Dual K (SpecialLinearSemidirect (Fin 2) (Fin 1) K))
    (u₀ u₁ v₀ v₁ : Fin 2 → K) (h00 : dotProduct u₀ v₀ = 1)
    (h01 : dotProduct u₀ v₁ = 0) (h10 : dotProduct u₁ v₀ = 0) (h11 : dotProduct u₁ v₁ = 1) :
    Fin 5 → SpecialLinearSemidirect (Fin 2) (Fin 1) K :=
  let g₀ := SpecialLinearSemidirect.inr (Fin 2) (Fin 1) K (finTwoOneSl0 v₀ u₁ h10)
  let g₁ := SpecialLinearSemidirect.inr (Fin 2) (Fin 1) K (finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11)
  let g₂ := SpecialLinearSemidirect.inr (Fin 2) (Fin 1) K (finTwoOneSl2 v₁ u₀ h01)
  let f₃ := SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v₁)
  let f₄ := SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ -v₀)
  fun
    | 0 => g₀ + a ⁅g₀, g₁⁆ • f₃ + a ⁅g₀, g₂⁆ • f₄
    | 1 => g₁ + (a ⁅g₀, g₂⁆ - x ⁅g₀, g₁⁆) • f₃ + (a ⁅g₁, g₂⁆ - x ⁅g₀, g₂⁆) • f₄
    | 2 => g₂ + (-x ⁅g₀, g₂⁆) • f₃ + (-x ⁅g₁, g₂⁆) • f₄
    | 3 => f₃
    | 4 => f₄

private lemma finTwoOneVec_linearIndependent {K : Type*} [Field K]
    (x a : Module.Dual K (SpecialLinearSemidirect (Fin 2) (Fin 1) K))
    (u₀ u₁ v₀ v₁ : Fin 2 → K) (h00 : dotProduct u₀ v₀ = 1)
    (h01 : dotProduct u₀ v₁ = 0) (h10 : dotProduct u₁ v₀ = 0) (h11 : dotProduct u₁ v₁ = 1) :
    LinearIndependent K (finTwoOneVec x a u₀ u₁ v₀ v₁ h00 h01 h10 h11) := by
  let M₀ := finTwoOneSl0 v₀ u₁ h10
  let M₁ := finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11
  let M₂ := finTwoOneSl2 v₁ u₀ h01
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hproj : c 0 • M₀.val + c 1 • M₁.val + c 2 • M₂.val = 0 := by
    have h1 := congrArg (fun z : SpecialLinearSemidirect (Fin 2) (Fin 1) K ↦
      (SpecialLinearSemidirect.projSl (Fin 2) (Fin 1) K z).val) hc
    simp only [Fin.sum_univ_five, map_add, map_smul, map_zero, AddMemClass.coe_add,
      SetLike.val_smul, ZeroMemClass.coe_zero] at h1
    change c 0 • M₀.val + c 1 • M₁.val + c 2 • M₂.val = 0
    simpa [finTwoOneVec, M₀, M₁, M₂, SpecialLinearSemidirect.projSl_apply,
      SpecialLinearSemidirect.inr_right, SpecialLinearSemidirect.inl_right] using h1
  have hv1_zero := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M *ᵥ v₁) hproj
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, M₀, M₁, M₂, finTwoOneSl0_mulVec_v1 h10 h11,
    finTwoOneSl1_mulVec_v1 h00 h01 h11, finTwoOneSl2_mulVec_v1 h01, smul_zero, add_zero,
    Matrix.zero_mulVec] at hv1_zero
  have hc0 : c 0 = 0 := by
    simpa [dotProduct_add, dotProduct_smul, h00, h01] using congrArg (dotProduct u₀) hv1_zero
  have hc1 : c 1 = 0 := by
    simpa [dotProduct_add, dotProduct_smul, h10, h11] using congrArg (dotProduct u₁) hv1_zero
  have hv0_zero := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M *ᵥ (-v₀)) hproj
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, M₀, M₁, M₂, finTwoOneSl0_mulVec_neg_v0 h10,
    finTwoOneSl1_mulVec_neg_v0 h00 h10 h11, finTwoOneSl2_mulVec_neg_v0 h00 h01, smul_zero,
    zero_add, Matrix.zero_mulVec, hc1] at hv0_zero
  have hc2 : c 2 = 0 := by
    simpa [dotProduct_smul, h11] using congrArg (dotProduct u₁) hv0_zero
  have hleft := congrArg (fun z : SpecialLinearSemidirect (Fin 2) (Fin 1) K ↦
    SpecialLinearSemidirect.projVec (Fin 2) (Fin 1) K z 0) hc
  simp only [Fin.sum_univ_five, finTwoOneVec, hc0, hc1, hc2, zero_smul, zero_add, map_add,
    map_smul, map_zero, SpecialLinearSemidirect.projVec_apply, SpecialLinearSemidirect.inl_left,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hleft
  have hc3 : c 3 = 0 := by
    simpa [dotProduct_add, dotProduct_smul, dotProduct_neg, h10, h11] using
      congrArg (dotProduct u₁) hleft
  have hc4 : c 4 = 0 := by
    simpa [dotProduct_add, dotProduct_smul, dotProduct_neg, h00, h01] using
      congrArg (dotProduct u₀) hleft
  intro i; fin_cases i <;> assumption

private lemma finTwoOneVec_pair_eval {K : Type*} [Field K]
    (x a : Module.Dual K (SpecialLinearSemidirect (Fin 2) (Fin 1) K))
    (u₀ u₁ v₀ v₁ : Fin 2 → K) (h00 : dotProduct u₀ v₀ = 1)
    (h01 : dotProduct u₀ v₁ = 0) (h10 : dotProduct u₁ v₀ = 0) (h11 : dotProduct u₁ v₁ = 1)
    (hx_ev : ∀ w : Fin 2 → K,
      x (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ w)) = dotProduct u₀ w)
    (ha_ev : ∀ w : Fin 2 → K,
      a (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ w)) = dotProduct u₁ w)
    (i j : Fin 5) (hij : i.val < j.val) :
    let vec := finTwoOneVec x a u₀ u₁ v₀ v₁ h00 h01 h10 h11
    x ⁅vec i, vec j⁆ =
      (if i.val = 0 ∧ j.val = 3 then (1 : K) else if i.val = 1 ∧ j.val = 4 then 1 else 0) ∧
    a ⁅vec i, vec j⁆ =
      (if i.val = 1 ∧ j.val = 3 then (1 : K) else if i.val = 2 ∧ j.val = 4 then 1 else 0) := by
  let L := SpecialLinearSemidirect (Fin 2) (Fin 1) K
  let g₀ : L := SpecialLinearSemidirect.inr (Fin 2) (Fin 1) K (finTwoOneSl0 v₀ u₁ h10)
  let g₁ : L := SpecialLinearSemidirect.inr (Fin 2) (Fin 1) K (finTwoOneSl1 u₀ u₁ v₀ v₁ h00 h11)
  let g₂ : L := SpecialLinearSemidirect.inr (Fin 2) (Fin 1) K (finTwoOneSl2 v₁ u₀ h01)
  let f₃ : L := SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v₁)
  let f₄ : L := SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ -v₀)
  have hbr_g0_f3 : ⁅g₀, f₃⁆ = SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v₀) := by
    dsimp only [g₀, f₃]
    rw [SpecialLinearSemidirect.lie_inr_inl, finTwoOneSl0_mulVec_v1 h10 h11]
  have hbr_g0_f4 : ⁅g₀, f₄⁆ = 0 := by
    dsimp only [g₀, f₄]
    rw [SpecialLinearSemidirect.lie_inr_inl, finTwoOneSl0_mulVec_neg_v0 h10]; exact map_zero _
  have hbr_g1_f3 : ⁅g₁, f₃⁆ = SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v₁) := by
    dsimp only [g₁, f₃]
    rw [SpecialLinearSemidirect.lie_inr_inl, finTwoOneSl1_mulVec_v1 h00 h01 h11]
  have hbr_g1_f4 : ⁅g₁, f₄⁆ = SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v₀) := by
    dsimp only [g₁, f₄]
    rw [SpecialLinearSemidirect.lie_inr_inl, finTwoOneSl1_mulVec_neg_v0 h00 h10 h11]
  have hbr_g2_f3 : ⁅g₂, f₃⁆ = 0 := by
    dsimp only [g₂, f₃]
    rw [SpecialLinearSemidirect.lie_inr_inl, finTwoOneSl2_mulVec_v1 h01]; exact map_zero _
  have hbr_g2_f4 : ⁅g₂, f₄⁆ = SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v₁) := by
    dsimp only [g₂, f₄]
    rw [SpecialLinearSemidirect.lie_inr_inl, finTwoOneSl2_mulVec_neg_v0 h00 h01]
  have hff34 : ⁅f₃, f₄⁆ = 0 := SpecialLinearSemidirect.lie_inl_inl (fun _ ↦ v₁) (fun _ ↦ -v₀)
  have hff43 : ⁅f₄, f₃⁆ = 0 := SpecialLinearSemidirect.lie_inl_inl (fun _ ↦ -v₀) (fun _ ↦ v₁)
  have hshift_f (g : L) (α β : K) (f : L) (hf3 : ⁅f₃, f⁆ = 0) (hf4 : ⁅f₄, f⁆ = 0) :
      ⁅g + α • f₃ + β • f₄, f⁆ = ⁅g, f⁆ := by
    simp only [add_lie, smul_lie, hf3, hf4, smul_zero, add_zero]
  have hshift_pair (g g' : L) (α β α' β' : K) :
      ⁅g + α • f₃ + β • f₄, g' + α' • f₃ + β' • f₄⁆ =
        ⁅g, g'⁆ + α' • ⁅g, f₃⁆ + β' • ⁅g, f₄⁆ - α • ⁅g', f₃⁆ - β • ⁅g', f₄⁆ := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hff34, hff43, smul_zero, add_zero,
      ← lie_skew f₃ g', ← lie_skew f₄ g', smul_neg]
    abel
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;>
    first
    | exact absurd hij (by omega)
    | (simp only [Nat.reduceEqDiff, and_false, and_true, and_self, ite_true, ite_false]
       dsimp only [finTwoOneVec]; change _ ∧ _)
  · rw [hshift_pair, hbr_g0_f3, hbr_g0_f4, hbr_g1_f3, hbr_g1_f4]
    simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul, hx_ev, ha_ev, h00, h01, h10,
      h11]; constructor <;> ring
  · rw [hshift_pair, hbr_g0_f3, hbr_g0_f4, hbr_g2_f3, hbr_g2_f4]
    simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul, hx_ev, ha_ev, h00, h01, h10,
      h11]; constructor <;> ring
  · rw [hshift_f g₀ _ _ f₃ (lie_self f₃) hff43, hbr_g0_f3, hx_ev, ha_ev, h00, h10]
    exact ⟨rfl, rfl⟩
  · rw [hshift_f g₀ _ _ f₄ hff34 (lie_self f₄), hbr_g0_f4, map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · rw [hshift_pair, hbr_g1_f3, hbr_g1_f4, hbr_g2_f3, hbr_g2_f4]
    simp only [map_add, map_sub, map_smul, map_zero, smul_eq_mul, hx_ev, ha_ev, h00, h01, h10,
      h11]; constructor <;> ring
  · rw [hshift_f g₁ _ _ f₃ (lie_self f₃) hff43, hbr_g1_f3, hx_ev, ha_ev, h01, h11]
    exact ⟨rfl, rfl⟩
  · rw [hshift_f g₁ _ _ f₄ hff34 (lie_self f₄), hbr_g1_f4, hx_ev, ha_ev, h00, h10]
    exact ⟨rfl, rfl⟩
  · rw [hshift_f g₂ _ _ f₃ (lie_self f₃) hff43, hbr_g2_f3, map_zero, map_zero]; exact ⟨rfl, rfl⟩
  · rw [hshift_f g₂ _ _ f₄ hff34 (lie_self f₄), hbr_g2_f4, hx_ev, ha_ev, h01, h11]
    exact ⟨rfl, rfl⟩
  · rw [hff34, map_zero, map_zero]; exact ⟨rfl, rfl⟩

private noncomputable def finTwoOnePencilEquiv_of_dualBasis {K : Type*} [Field K]
    (x a : Module.Dual K (SpecialLinearSemidirect (Fin 2) (Fin 1) K))
    (u₀ u₁ v₀ v₁ : Fin 2 → K) (h00 : dotProduct u₀ v₀ = 1)
    (h01 : dotProduct u₀ v₁ = 0) (h10 : dotProduct u₁ v₀ = 0) (h11 : dotProduct u₁ v₁ = 1)
    (hx_ev : ∀ w : Fin 2 → K,
      x (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ w)) = dotProduct u₀ w)
    (ha_ev : ∀ w : Fin 2 → K,
      a (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ w)) = dotProduct u₁ w) :
    BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
      (BilinForm.canonicalPencilA [.kronecker 2])
      (BilinForm.canonicalPencilB [.kronecker 2]) := by
  let L := SpecialLinearSemidirect (Fin 2) (Fin 1) K
  let vec := finTwoOneVec x a u₀ u₁ v₀ v₁ h00 h01 h10 h11
  have hli := finTwoOneVec_linearIndependent x a u₀ u₁ v₀ v₁ h00 h01 h10 h11
  let Ψ : BilinForm.SkewPencilCarrier K [.kronecker 2] →ₗ[K] L :=
    { toFun := fun w ↦ ∑ j : Fin 5, w 0 ⟨j.val, j.isLt⟩ • vec j
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum] }
  have hΨ_inj : Function.Injective Ψ := (LinearMap.ker_eq_bot).mp <| by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hzero := (Fintype.linearIndependent_iff.mp hli) (fun j ↦ w 0 ⟨j.val, j.isLt⟩) hw
    ext p k
    have hp : p = 0 := Fin.ext (Nat.lt_one_iff.mp p.isLt)
    subst hp; exact hzero ⟨k.val, k.isLt⟩
  have hfin : Module.finrank K (BilinForm.SkewPencilCarrier K [.kronecker 2]) =
      Module.finrank K L := by
    rw [BilinForm.finrank_skewPencilCarrier, SpecialLinearSemidirect.finrank_eq]
    simp [BilinForm.SkewPencilBlock.dim_kronecker]
  let Φ : BilinForm.SkewPencilCarrier K [.kronecker 2] ≃ₗ[K] L :=
    LinearEquiv.ofBijective Ψ
      ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΨ_inj⟩
  have hΦ_single (i : Fin 5) : Φ (fun _ k ↦ if k.val = i.val then 1 else 0) = vec i := by
    change (∑ j : Fin 5, (if j.val = i.val then (1 : K) else 0) • vec j) = vec i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [show j.val ≠ i.val from fun h ↦ hj (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hx_eq : x.kirillovForm.comp Φ.toLinearMap Φ.toLinearMap =
      BilinForm.canonicalPencilA [.kronecker 2] := by
    refine bilin_eq_of_isAlt_of_lt _ _
      (fun u ↦ by
        rw [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]; exact x.isAlt_kirillovForm _)
      (BilinForm.isAlt_canonicalPencilA [.kronecker 2]) fun i j hij ↦ ?_
    have hpair := finTwoOneVec_pair_eval x a u₀ u₁ v₀ v₁ h00 h01 h10 h11 hx_ev ha_ev i j hij
    rw [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, Module.Dual.kirillovForm_apply,
      hΦ_single i, hΦ_single j, hpair.1]
    simpa using (linearComb_canonicalPencil_kroneckerTwo_single (K := K) 1 0 i j hij).symm
  have ha_eq : a.kirillovForm.comp Φ.toLinearMap Φ.toLinearMap =
      BilinForm.canonicalPencilB [.kronecker 2] := by
    refine bilin_eq_of_isAlt_of_lt _ _
      (fun u ↦ by
        rw [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap]; exact a.isAlt_kirillovForm _)
      (BilinForm.isAlt_canonicalPencilB [.kronecker 2]) fun i j hij ↦ ?_
    have hpair := finTwoOneVec_pair_eval x a u₀ u₁ v₀ v₁ h00 h01 h10 h11 hx_ev ha_ev i j hij
    rw [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, Module.Dual.kirillovForm_apply,
      hΦ_single i, hΦ_single j, hpair.2]
    simpa using (linearComb_canonicalPencil_kroneckerTwo_single (K := K) 0 1 i j hij).symm
  exact ({ toLinearEquiv := Φ
           map_first' := fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun hx_eq u) v
           map_second' := fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun ha_eq u) v } :
    BilinForm.SkewPencilEquiv (BilinForm.canonicalPencilA [.kronecker 2])
      (BilinForm.canonicalPencilB [.kronecker 2]) x.kirillovForm a.kirillovForm).symm

private noncomputable def finTwoOnePencilEquiv {K : Type*} [Field K]
    (x a : Module.Dual K (SpecialLinearSemidirect (Fin 2) (Fin 1) K))
    (hd :
      let u₀ : Fin 2 → K := fun i ↦
        x (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single i 1))
      let u₁ : Fin 2 → K := fun i ↦
        a (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single i 1))
      u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 ≠ 0) :
    BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
      (BilinForm.canonicalPencilA [.kronecker 2])
      (BilinForm.canonicalPencilB [.kronecker 2]) := by
  let u₀ : Fin 2 → K := fun i ↦
    x (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single i 1))
  let u₁ : Fin 2 → K := fun i ↦
    a (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single i 1))
  let d : K := u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0
  have hd' : d ≠ 0 := hd
  let v₀ : Fin 2 → K := ![u₁ 1 / d, -(u₁ 0) / d]
  let v₁ : Fin 2 → K := ![-(u₀ 1) / d, u₀ 0 / d]
  have h00 : dotProduct u₀ v₀ = 1 := by
    simp [dotProduct, Fin.sum_univ_two, v₀]; field_simp [hd']; dsimp [d]; ring
  have h01 : dotProduct u₀ v₁ = 0 := by
    simp [dotProduct, Fin.sum_univ_two, v₁]; field_simp [hd']; ring
  have h10 : dotProduct u₁ v₀ = 0 := by
    simp [dotProduct, Fin.sum_univ_two, v₀]; field_simp [hd']; ring
  have h11 : dotProduct u₁ v₁ = 1 := by
    simp [dotProduct, Fin.sum_univ_two, v₁]; field_simp [hd']; dsimp [d]; ring
  exact finTwoOnePencilEquiv_of_dualBasis x a u₀ u₁ v₀ v₁ h00 h01 h10 h11
    (inl_single_basis_eval x) (inl_single_basis_eval a)

/-- Base case `n = 2, k = 1` over an infinite field `K` (proved under standard Lean axioms):
the `5`-dimensional special affine Lie algebra $\mathfrak{sl}_2(K) \ltimes K^2$ has generic
Jordan–Kronecker invariants `⟨{5}, 0⟩`, corresponding to a single `5 × 5` Kronecker block. -/
theorem hasJordanKroneckerInvariants_specialLinearSemidirect_fin_two_one
    (K : Type*) [Field K] [Infinite K] :
    HasJordanKroneckerInvariants K (SpecialLinearSemidirect (Fin 2) (Fin 1) K) ⟨{5}, 0⟩ := by
  let L := SpecialLinearSemidirect (Fin 2) (Fin 1) K
  let e₀ : L := SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single 0 1)
  let e₁ : L := SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ Pi.single 1 1)
  let Q : SymmetricAlgebra K (L × L) :=
    SymmetricAlgebra.ι K (L × L) (e₀, 0) * SymmetricAlgebra.ι K (L × L) (0, e₁) -
      SymmetricAlgebra.ι K (L × L) (e₁, 0) * SymmetricAlgebra.ι K (L × L) (0, e₀)
  have hQ_eval (x a : Module.Dual K L) :
      SymmetricAlgebra.lift (x.coprod a) Q = x e₀ * a e₁ - x e₁ * a e₀ := by
    simp [Q, map_sub, map_mul, SymmetricAlgebra.lift_ι_apply, LinearMap.coprod_apply]
  have hQ : Q ≠ 0 := by
    let x₀ : Module.Dual K L :=
      SpecialLinearSemidirect.dualPairing 0 (fun _ ↦ Pi.single (0 : Fin 2) (1 : K))
    let a₀ : Module.Dual K L :=
      SpecialLinearSemidirect.dualPairing 0 (fun _ ↦ Pi.single (1 : Fin 2) (1 : K))
    have hev (u v : Fin 2 → K) :
        SpecialLinearSemidirect.dualPairing (0 : SpecialLinear.sl (Fin 2) K) (fun _ ↦ u)
          (SpecialLinearSemidirect.inl (Fin 2) (Fin 1) K (fun _ ↦ v)) = dotProduct u v := by
      rw [SpecialLinearSemidirect.dualPairing_apply]; simp
    intro h0; have h1 := hQ_eval x₀ a₀
    simp only [h0, map_zero, x₀, a₀, e₀, e₁, hev, dotProduct, Fin.sum_univ_two,
      Pi.single_apply] at h1
    norm_num at h1
  rw [hasJordanKroneckerInvariants_def]
  refine ⟨Q, hQ, fun x a hxa ↦ ⟨[.kronecker 2], ?_, ⟨finTwoOnePencilEquiv x a ?_⟩⟩⟩
  · simpa [List.replicate_one, Multiset.replicate_one] using
      BilinForm.jordanKroneckerInvariantsOfBlocks_replicate_kronecker (K := K) 1 2
  · rw [hQ_eval] at hxa; exact hxa

/-- Base case `n = 2, k = 1` over an infinite field `K` (proved under standard Lean axioms):
`SpecialLinearSemidirect (Fin 2) (Fin 1) K` is of Kronecker type. -/
theorem isKroneckerType_specialLinearSemidirect_fin_two_one (K : Type*) [Field K] [Infinite K] :
    IsKroneckerType K (SpecialLinearSemidirect (Fin 2) (Fin 1) K) :=
  HasJordanKroneckerInvariants.isKroneckerType_of_jordanSegre_eq_zero
    (hasJordanKroneckerInvariants_specialLinearSemidirect_fin_two_one K) rfl

/-- **Sharpness counterexample** for Vorushilov's hypothesis `hcase` (proved under standard Lean
axioms): when `2 ≤ n` and `k = n` (`k ∣ n` with `k ≠ 1`),
`SpecialLinearSemidirect (Fin n) (Fin n) K` is **not** of Kronecker type over an algebraically
closed field of characteristic zero. -/
theorem not_isKroneckerType_specialLinearSemidirect_self
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin n) K) := by
  apply not_isKroneckerType_of_forall_exists_functionalIndex_gt_index
  intro x a
  obtain ⟨p, hp, hle⟩ :=
    SpecialLinearSemidirect.exists_ne_zero_functionalIndex_ge_self (by omega : 1 ≤ n) x a
  refine ⟨p, hp, ?_⟩
  rw [SpecialLinearSemidirect.index_self_eq_one (by omega : 1 ≤ n)]
  omega

end BaseCasesAndSharpness

/-! ### 3. Open Intermediate-Remainder Conjecture and Sanity Lemmas -/

section IntermediateRemainderConjecture

/-- **Open conjecture** (Kozlov 2024) on the Jordan–Kronecker invariants of
$\mathfrak{g} = \mathfrak{sl}_n(K) \ltimes (K^n)^k$ over an algebraically closed field $K$ of
characteristic zero in the intermediate-remainder regime $k < n$, $n = kd + r$, $1 < r < k - 1$:
$\mathrm{ind}\,\mathfrak{g} = kr - r^2 + 1$, and the Jordan–Kronecker invariants consist purely
of Kronecker blocks (`jordanSegre = 0`), namely $b$ blocks of size $2l + 1$ and
$\mathrm{ind}\,\mathfrak{g} - b$ blocks of size $2l - 1$, where
$\frac{1}{2}(\dim \mathfrak{g} + \mathrm{ind}\,\mathfrak{g}) = l \cdot \mathrm{ind}\,\mathfrak{g}
  + b$
with $0 \le b < \mathrm{ind}\,\mathfrak{g}$. -/
def SpecialLinearSemidirectKroneckerConjecture
    (K : Type u) [Field K] : Prop :=
  ∀ [IsAlgClosed K] [CharZero K] (n k d r : ℕ),
    k < n → n = k * d + r → 1 < r → r < k - 1 →
      let g := SpecialLinearSemidirect (Fin n) (Fin k) K
      let ind := k * r - r ^ 2 + 1
      let half := (Module.finrank K g + ind) / 2
      _root_.LieAlgebra.index K g = ind ∧
        HasJordanKroneckerInvariants K g
          ⟨Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
            Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1), 0⟩

/-- Unfolding of `SpecialLinearSemidirectKroneckerConjecture`. -/
theorem specialLinearSemidirectKroneckerConjecture_iff
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    SpecialLinearSemidirectKroneckerConjecture K ↔
      ∀ (n k d r : ℕ), k < n → n = k * d + r → 1 < r → r < k - 1 →
        let g := SpecialLinearSemidirect (Fin n) (Fin k) K
        let ind := k * r - r ^ 2 + 1
        let half := (Module.finrank K g + ind) / 2
        _root_.LieAlgebra.index K g = ind ∧ HasJordanKroneckerInvariants K g
          ⟨Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
            Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1), 0⟩ :=
  ⟨fun h ↦ h, fun h _ _ ↦ h⟩

/-- In the intermediate-remainder regime `1 < r` and `r < k - 1`, `k * r - r ^ 2 + 1 ≥ 5`. -/
theorem five_le_conjectureIndex_specialLinearSemidirect {k r : ℕ}
    (hr1 : 1 < r) (hrk : r < k - 1) : 5 ≤ k * r - r ^ 2 + 1 := by
  have hrle : r + 2 ≤ k := by omega
  have hsq : r ^ 2 + 4 ≤ k * r := by nlinarith
  omega

/-- Positivity of `k * r - r ^ 2 + 1` in the intermediate-remainder regime. -/
theorem one_le_conjectureIndex_specialLinearSemidirect {k r : ℕ}
    (hr1 : 1 < r) (hrk : r < k - 1) : 1 ≤ k * r - r ^ 2 + 1 :=
  le_trans (by omega) (five_le_conjectureIndex_specialLinearSemidirect hr1 hrk)

/-- Parity sanity: when `1 ≤ r ≤ k` and `n = k * d + r`,
`finrank K (SpecialLinearSemidirect (Fin n) (Fin k) K) + (k * r - r ^ 2 + 1)` is always even. -/
theorem even_finrank_add_conjectureIndex_specialLinearSemidirect (K : Type*) [Field K]
    {n k d r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (hn : n = k * d + r) :
    Even (Module.finrank K (SpecialLinearSemidirect (Fin n) (Fin k) K) + (k * r - r ^ 2 + 1)) := by
  rw [SpecialLinearSemidirect.finrank_eq, Fintype.card_fin, Fintype.card_fin]
  subst hn
  have hn1 : 1 ≤ k * d + r := by omega
  have hnsq : 1 ≤ (k * d + r) ^ 2 := by nlinarith
  have hrsq : r ^ 2 ≤ k * r := by nlinarith
  have hsum : k * (k * d + r) + ((k * d + r) ^ 2 - 1) + (k * r - r ^ 2 + 1) =
      k * (d + 1) * (k * d + 2 * r) := by zify [hnsq, hrsq]; ring
  rw [hsum]
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨a * (d + 1) * ((a + a) * d + 2 * r), by ring⟩
  · rcases Nat.even_or_odd d with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨(2 * a + 1) * (b + b + 1) * ((2 * a + 1) * b + r), by ring⟩
    · exact ⟨(2 * a + 1) * (b + 1) * ((2 * a + 1) * (2 * b + 1) + 2 * r), by ring⟩

/-- Half-block parameter lower bound: in the intermediate-remainder regime, `1 ≤ halfSum / ind`,
so `2 * l - 1 ≥ 1` has zero `ℕ`-truncation pathology. -/
theorem one_le_conjectureBlockHalf_specialLinearSemidirect (K : Type*) [Field K]
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr1 : 1 < r) (hrk : r < k - 1) :
    let g := SpecialLinearSemidirect (Fin n) (Fin k) K
    let ind := k * r - r ^ 2 + 1
    let halfSum := (Module.finrank K g + ind) / 2
    1 ≤ halfSum / ind := by
  dsimp only; set ind := k * r - r ^ 2 + 1
  have hind : 1 ≤ ind := one_le_conjectureIndex_specialLinearSemidirect hr1 hrk
  refine (Nat.le_div_iff_mul_le hind).mpr ?_
  rw [one_mul]; refine (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr ?_
  rw [SpecialLinearSemidirect.finrank_eq, Fintype.card_fin, Fintype.card_fin]
  have hrle : r ≤ k := by omega
  have hkr : k * r ≤ k * n := Nat.mul_le_mul_left k (by omega)
  have hnsq : 2 ≤ n ^ 2 := by nlinarith
  have hrsq : r ^ 2 ≤ k * r := by nlinarith
  omega

/-- Block count identity for `SpecialLinearSemidirectKroneckerConjecture`: the total number of
Kronecker blocks in the conjectured profile equals `ind = k * r - r ^ 2 + 1`. -/
theorem card_conjectureBlocks_specialLinearSemidirect (K : Type*) [Field K]
    {n k r : ℕ} (hr1 : 1 < r) (hrk : r < k - 1) :
    let ind := k * r - r ^ 2 + 1
    let half := (Module.finrank K (SpecialLinearSemidirect (Fin n) (Fin k) K) + ind) / 2
    (Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
      Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1)).card = ind := by
  dsimp only; set ind := k * r - r ^ 2 + 1
  have hind : 0 < ind := one_le_conjectureIndex_specialLinearSemidirect hr1 hrk
  have hb : (Module.finrank K (SpecialLinearSemidirect (Fin n) (Fin k) K) + ind) / 2 % ind <
      ind := Nat.mod_lt _ hind
  rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega

/-- Dimension-sum identity for `SpecialLinearSemidirectKroneckerConjecture`: the sum of the
conjectured Kronecker block sizes equals `Module.finrank K g`. -/
theorem sum_conjectureBlocks_specialLinearSemidirect (K : Type*) [Field K]
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr1 : 1 < r) (hrk : r < k - 1) :
    let g := SpecialLinearSemidirect (Fin n) (Fin k) K
    let ind := k * r - r ^ 2 + 1
    let half := (Module.finrank K g + ind) / 2
    (Multiset.replicate (half % ind) (2 * (half / ind) + 1) +
      Multiset.replicate (ind - half % ind) (2 * (half / ind) - 1)).sum =
      Module.finrank K g := by
  dsimp only
  set g := SpecialLinearSemidirect (Fin n) (Fin k) K
  set ind := k * r - r ^ 2 + 1
  set half := (Module.finrank K g + ind) / 2
  set l := half / ind
  set b := half % ind
  have hind : 0 < ind := one_le_conjectureIndex_specialLinearSemidirect hr1 hrk
  have hl : 1 ≤ l := one_le_conjectureBlockHalf_specialLinearSemidirect K hkn hn hr1 hrk
  have hl2 : 1 ≤ 2 * l := by omega
  have hb : b ≤ ind := (Nat.mod_lt half hind).le
  have h2half : 2 * half = Module.finrank K g + ind := by
    obtain ⟨m, hm⟩ := even_finrank_add_conjectureIndex_specialLinearSemidirect K (by omega)
      (by omega) hn
    have hm' : Module.finrank K g + ind = m + m := hm
    dsimp only [half]; rw [hm']; omega
  have hdiv : ind * l + b = half := Nat.div_add_mod half ind
  rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul]
  zify [hb, hl2]
  have hdiv_z : (ind : ℤ) * (l : ℤ) + (b : ℤ) = (half : ℤ) := by exact_mod_cast hdiv
  have h2half_z : 2 * (half : ℤ) = (Module.finrank K g : ℤ) + (ind : ℤ) := by
    exact_mod_cast h2half
  calc (b : ℤ) * (2 * (l : ℤ) + 1) + ((ind : ℤ) - (b : ℤ)) * (2 * (l : ℤ) - 1)
      = 2 * ((ind : ℤ) * (l : ℤ) + (b : ℤ)) - (ind : ℤ) := by ring
    _ = 2 * (half : ℤ) - (ind : ℤ) := by rw [hdiv_z]
    _ = (Module.finrank K g : ℤ) := by rw [h2half_z]; ring

/-- Conditional corollary under standard Lean axioms: assuming
`SpecialLinearSemidirectKroneckerConjecture K`, `SpecialLinearSemidirect (Fin n) (Fin k) K` is of
Kronecker type in the intermediate-remainder regime `k < n`, `n = k * d + r`, `1 < r < k - 1`. -/
theorem isKroneckerType_specialLinearSemidirect_of_conjecture
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hconj : SpecialLinearSemidirectKroneckerConjecture K)
    {n k d r : ℕ} (hkn : k < n) (hn : n = k * d + r) (hr1 : 1 < r) (hrk : r < k - 1) :
    IsKroneckerType K (SpecialLinearSemidirect (Fin n) (Fin k) K) :=
  HasJordanKroneckerInvariants.isKroneckerType_of_jordanSegre_eq_zero
    (hconj n k d r hkn hn hr1 hrk).2 rfl

end IntermediateRemainderConjecture

end PaperLib.LieAlgebra
