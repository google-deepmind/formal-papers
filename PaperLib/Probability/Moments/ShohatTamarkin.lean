module

public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Shohat–Tamarkin Hankel Determinant Characterizations of the Hamburger Moment Problem

This module establishes the classical Shohat–Tamarkin Hankel determinant theorem for the Hamburger
moment problem on $\mathbb{R}$ (Shohat and Tamarkin, *The Problem of Moments*, 1943, Ch. 1;
Akhiezer, *The Classical Moment Problem*, 1965, Ch. 1), refining `IsHankelPosSemidef` and
`IsHamburgerMomentSeq` into exact characterizations of infinite-support and finite $k$-point
support representing measures:

1. **Hankel positive-definiteness orders**: `IsHankelPosDefInfiniteOrder` ($\det H_n(s) > 0$ for all
   $n \ge 1$), `IsHankelPosDefOfOrder` ($\det H_n(s) > 0$ for $1 \le n \le k$ and $\det H_n(s) = 0$
   for $n > k$), anti-diagonal determinants via `Fin.revPerm`, Sylvester and $L_s(P^2) > 0$
   equivalences, order-$0$ zero-sequence equivalence, and order uniqueness.
2. **Infinite-support Shohat–Tamarkin theorem**: `(Measure.support μ).Infinite` for a representing
   measure $\mu$ holds if and only if `IsHankelPosDefInfiniteOrder s`.
3. **Finite $k$-point support theorem and determinacy**: equivalence between existence of a
   representing measure with `(Measure.support μ).Finite` of cardinality $k$ and
   `IsHankelPosDefOfOrder s k` via unit lower-triangular row reduction along the orthogonal kernel
   polynomial $P_k$, automatic moment determinacy `∃! μ, RepresentsHamburgerMoment μ s`, exhaustive
   Hankel dichotomy, and probability-measure specializations.
4. **Witnesses and sharpness**: Gaussian infinite-order positivity, $k$-point Dirac sums, and the
   sequence $(1, 0, 0, 1, 0, \dots)$ separating $\det H_2 = 0$ from `IsHamburgerMomentSeq`.

## Main declarations

- `MeasureTheory.IsHankelPosDefInfiniteOrder`,
  `MeasureTheory.isHankelPosDefInfiniteOrder_iff_forall_posDef`,
  `MeasureTheory.IsHankelPosDefInfiniteOrder.isHankelPosSemidef`,
  `MeasureTheory.isHankelPosDefInfiniteOrder_iff_momentLinearMap_sq_pos`.
- `MeasureTheory.IsHankelPosDefOfOrder`, `MeasureTheory.isHankelPosDefOfOrder_zero_iff`,
  `MeasureTheory.IsHankelPosDefOfOrder.eq_of_isHankelPosDefOfOrder`,
  `MeasureTheory.IsHankelPosDefOfOrder.not_isHankelPosDefInfiniteOrder`.
- `MeasureTheory.RepresentsHamburgerMoment.integrable_eval`,
  `MeasureTheory.RepresentsHamburgerMoment.integral_eval_eq`,
  `MeasureTheory.RepresentsHamburgerMoment.isHankelPosDefInfiniteOrder_of_infinite_support`,
  `MeasureTheory.RepresentsHamburgerMoment.infinite_support_of_isHankelPosDefInfiniteOrder`,
  `MeasureTheory.exists_representsHamburgerMoment_infinite_support_of_isHankelPosDefInfiniteOrder`,
  `MeasureTheory.exists_representsHamburgerMoment_infinite_support_iff`.
- `MeasureTheory.RepresentsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq`,
  `MeasureTheory.IsHankelPosDefOfOrder.isHankelPosSemidef`,
  `MeasureTheory.RepresentsHamburgerMoment.finite_and_ncard_support_of_isHankelPosDefOfOrder`,
  `MeasureTheory.exists_representsHamburgerMoment_ncard_support_eq_of_isHankelPosDefOfOrder`,
  `MeasureTheory.exists_representsHamburgerMoment_ncard_support_eq_iff`,
  `MeasureTheory.existsUnique_representsHamburgerMoment_of_isHankelPosDefOfOrder`,
  `MeasureTheory.isHamburgerMomentSeq_iff_infiniteOrder_or_exists_ofOrder`,
  `ProbabilityTheory.exists_isProbabilityMeasure_representsHamburgerMoment_infinite_support_iff`,
  `ProbabilityTheory.exists_isProbabilityMeasure_representsHamburgerMoment_ncard_support_eq_iff`.
- `MeasureTheory.isHankelPosDefInfiniteOrder_gaussianReal`,
  `MeasureTheory.isHankelPosDefInfiniteOrder_gaussianReal_zero_one`,
  `MeasureTheory.isHankelPosDefOfOrder_sum_range_pow`, `MeasureTheory.oneZeroZeroOneSeq`,
  `MeasureTheory.not_isHamburgerMomentSeq_oneZeroZeroOneSeq`,
  `MeasureTheory.exists_det_pos_det_zero_and_not_isHamburgerMomentSeq`.

## References

* Héctor Pijeira-Cabrera, Laura Decalo-Salgado, Ignacio Pérez-Yzquierdo, *Hessenberg-Sobolev
  Matrices and Favard type theorems*, arXiv:2206.05612 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ENNReal NNReal

section AntidiagonalDeterminant

namespace Matrix

/-- For an $(M + 1) \times (M + 1)$ matrix $A$ over a commutative ring $R$ whose entries vanish
whenever $i + j < M$, the determinant equals the sign of the order-reversing permutation
`Fin.revPerm` times the anti-diagonal product $\prod_{i=0}^M A_{M - i, i}$. -/
theorem det_eq_sign_revPerm_mul_prod_antidiag {R : Type*} [CommRing R] {M : ℕ}
    {A : Matrix (Fin (M + 1)) (Fin (M + 1)) R}
    (hzero : ∀ i j : Fin (M + 1), (i : ℕ) + (j : ℕ) < M → A i j = 0) :
    A.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (M + 1))) : R) *
      ∏ i : Fin (M + 1), A i.rev i := by
  let σ : Equiv.Perm (Fin (M + 1)) := Fin.revPerm
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) R := A.submatrix σ id
  have hB_upper : B.IsUpperTriangular := fun i j hij ↦ by
    change A i.rev j = 0
    refine hzero i.rev j ?_
    have hi := i.isLt
    have hj : (j : ℕ) < (i : ℕ) := hij
    rw [Fin.val_rev]; omega
  have hB_det : B.det = ∏ i : Fin (M + 1), A i.rev i := by
    rw [det_of_isUpperTriangular hB_upper]; rfl
  have hperm : B.det = (Equiv.Perm.sign σ : R) * A.det := det_permute σ A
  have hsign_sq : (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc A.det = ((Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R)) * A.det := by
          rw [hsign_sq, one_mul]
    _ = (Equiv.Perm.sign σ : R) * B.det := by rw [mul_assoc, ← hperm]
    _ = (Equiv.Perm.sign σ : R) * ∏ i : Fin (M + 1), A i.rev i := by rw [hB_det]

/-- Over a domain $R$, an $(M + 1) \times (M + 1)$ matrix $A$ that vanishes for $i + j < M$ and
has nonvanishing anti-diagonal entries $A_{M - i, i} \ne 0$ has nonzero determinant. -/
theorem det_ne_zero_of_eq_zero_below_antidiag {R : Type*} [CommRing R] [IsDomain R] {M : ℕ}
    {A : Matrix (Fin (M + 1)) (Fin (M + 1)) R}
    (hzero : ∀ i j : Fin (M + 1), (i : ℕ) + (j : ℕ) < M → A i j = 0)
    (hanti : ∀ i : Fin (M + 1), A i.rev i ≠ 0) :
    A.det ≠ 0 := by
  rw [det_eq_sign_revPerm_mul_prod_antidiag hzero]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hanti i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (M + 1)))) with h | h
    <;> simp [h]

end Matrix

end AntidiagonalDeterminant

section HankelPosDefOrders

namespace MeasureTheory

open Polynomial

private lemma leadingPrincipalSubmatrix_hankelMatrix (s : ℕ → ℝ) {n p : ℕ} (hp : p ≤ n) :
    (hankelMatrix s n).leadingPrincipalSubmatrix hp = hankelMatrix s p := by
  ext i j; simp [Matrix.leadingPrincipalSubmatrix_apply]

private lemma leadingPrincipalMinor_hankelMatrix (s : ℕ → ℝ) {n p : ℕ} (hp : p ≤ n) :
    (hankelMatrix s n).leadingPrincipalMinor hp = (hankelMatrix s p).det := by
  rw [Matrix.leadingPrincipalMinor_def, leadingPrincipalSubmatrix_hankelMatrix]

private lemma dotProduct_hankelMatrix_mulVec_eq_momentLinearMap_sq (s : ℕ → ℝ) {n : ℕ}
    (c : Fin n → ℝ) :
    star c ⬝ᵥ (hankelMatrix s n *ᵥ c) =
      momentLinearMap s ((∑ j : Fin n, C (c j) * X ^ (j : ℕ)) ^ 2) := by
  have hsq : (∑ j : Fin n, C (c j) * X ^ (j : ℕ)) ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, C (c j * c k) * X ^ ((j : ℕ) + (k : ℕ)) := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [C.map_mul, pow_add]; ring
  rw [hsq, map_sum]
  simp only [dotProduct, Matrix.mulVec, hankelMatrix_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul]; ring

private lemma coeff_sum_fin_C_mul_X_pow {n : ℕ} (c : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, C (c j) * X ^ (j : ℕ)).coeff (i : ℕ) = c i := by
  have hmap := map_sum (Polynomial.lcoeff ℝ (i : ℕ))
    (fun j : Fin n ↦ C (c j) * X ^ (j : ℕ)) Finset.univ
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow] at hmap
  rw [hmap, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hji (Fin.ext h.symm)
    simp [hval]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is *Hankel positive definite of infinite order* if
every leading Hankel determinant $\det H_n(s)$ ($n \ge 1$) is strictly positive. -/
def IsHankelPosDefInfiniteOrder (s : ℕ → ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → 0 < (hankelMatrix s n).det

lemma isHankelPosDefInfiniteOrder_def (s : ℕ → ℝ) :
    IsHankelPosDefInfiniteOrder s = (∀ n : ℕ, 1 ≤ n → 0 < (hankelMatrix s n).det) := rfl

@[simp, grind =] theorem isHankelPosDefInfiniteOrder_iff {s : ℕ → ℝ} :
    IsHankelPosDefInfiniteOrder s ↔ ∀ n : ℕ, 1 ≤ n → 0 < (hankelMatrix s n).det := Iff.rfl

/-- **Sylvester characterization of infinite-order Hankel positive definiteness**: a sequence $s$
satisfies $\det H_n(s) > 0$ for all $n \ge 1$ if and only if $H_n(s)$ is positive definite for
every $n \in \mathbb{N}$. -/
theorem isHankelPosDefInfiniteOrder_iff_forall_posDef {s : ℕ → ℝ} :
    IsHankelPosDefInfiniteOrder s ↔ ∀ n : ℕ, (hankelMatrix s n).PosDef := by
  refine ⟨fun hs n ↦ ?_, fun hpd n _ ↦ (hpd n).det_pos⟩
  rw [(isHermitian_hankelMatrix s n).posDef_iff_leadingPrincipalMinor_pos]
  intro p hp; rw [leadingPrincipalMinor_hankelMatrix s hp]
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp
  · exact hs p hp_pos

/-- Every finite Hankel matrix of an infinite-order Hankel positive definite sequence is positive
definite. -/
theorem IsHankelPosDefInfiniteOrder.posDef_hankelMatrix {s : ℕ → ℝ}
    (hs : IsHankelPosDefInfiniteOrder s) (n : ℕ) : (hankelMatrix s n).PosDef :=
  isHankelPosDefInfiniteOrder_iff_forall_posDef.mp hs n

/-- Every sequence that is Hankel positive definite of infinite order is Hankel positive
semidefinite. -/
theorem IsHankelPosDefInfiniteOrder.isHankelPosSemidef {s : ℕ → ℝ}
    (hs : IsHankelPosDefInfiniteOrder s) : IsHankelPosSemidef s :=
  isHankelPosSemidef_iff_posSemidef_hankelMatrix.mpr fun n ↦ (hs.posDef_hankelMatrix n).posSemidef

/-- A real sequence $s$ is Hankel positive definite of infinite order if and only if the moment
linear functional $L_s$ is strictly positive on $P^2$ for every nonzero polynomial
$P \in \mathbb{R}[X]$. -/
theorem isHankelPosDefInfiniteOrder_iff_momentLinearMap_sq_pos {s : ℕ → ℝ} :
    IsHankelPosDefInfiniteOrder s ↔ ∀ P : ℝ[X], P ≠ 0 → 0 < momentLinearMap s (P ^ 2) := by
  rw [isHankelPosDefInfiniteOrder_iff_forall_posDef]
  refine ⟨fun hpd P hP ↦ ?_, fun hpos n ↦ ?_⟩
  · let n : ℕ := P.natDegree + 1
    let c : Fin n → ℝ := fun j ↦ P.coeff (j : ℕ)
    have hP_eq : P = ∑ j : Fin n, C (c j) * X ^ (j : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ C (P.coeff m) * X ^ m) n]
      exact P.as_sum_range_C_mul_X_pow
    have hc_ne : c ≠ 0 := fun hc0 ↦ hP (by simp [hP_eq, hc0])
    rw [hP_eq, ← dotProduct_hankelMatrix_mulVec_eq_momentLinearMap_sq]
    exact (hpd n).dotProduct_mulVec_pos hc_ne
  · refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_hankelMatrix s n, fun c hc ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, c i ≠ 0 := Function.ne_iff.mp hc
    let P : ℝ[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)
    have hP_ne : P ≠ 0 := fun h0 ↦ hi <| by
      have hc0 := congrArg (fun Q : ℝ[X] ↦ Q.coeff (i : ℕ)) h0
      rwa [coeff_zero, coeff_sum_fin_C_mul_X_pow] at hc0
    rw [dotProduct_hankelMatrix_mulVec_eq_momentLinearMap_sq]; exact hpos P hP_ne

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is *Hankel positive definite of order $k$*
($k \in \mathbb{N}$) if $\det H_n(s) > 0$ for all $1 \le n \le k$ and $\det H_n(s) = 0$ for all
$n > k$. -/
def IsHankelPosDefOfOrder (s : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < (hankelMatrix s n).det) ∧
    ∀ n : ℕ, k < n → (hankelMatrix s n).det = 0

lemma isHankelPosDefOfOrder_def (s : ℕ → ℝ) (k : ℕ) :
    IsHankelPosDefOfOrder s k =
      ((∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < (hankelMatrix s n).det) ∧
        ∀ n : ℕ, k < n → (hankelMatrix s n).det = 0) := rfl

@[simp, grind =] theorem isHankelPosDefOfOrder_iff {s : ℕ → ℝ} {k : ℕ} :
    IsHankelPosDefOfOrder s k ↔
      (∀ n : ℕ, 1 ≤ n → n ≤ k → 0 < (hankelMatrix s n).det) ∧
        ∀ n : ℕ, k < n → (hankelMatrix s n).det = 0 := Iff.rfl

/-- Positivity of $\det H_n(s)$ for $1 \le n \le k$ when $s$ has Hankel order $k$. -/
theorem IsHankelPosDefOfOrder.det_pos {s : ℕ → ℝ} {k n : ℕ}
    (hs : IsHankelPosDefOfOrder s k) (h1 : 1 ≤ n) (hn : n ≤ k) :
    0 < (hankelMatrix s n).det := hs.1 n h1 hn

/-- Vanishing of $\det H_n(s)$ for $n > k$ when $s$ has Hankel order $k$. -/
theorem IsHankelPosDefOfOrder.det_eq_zero {s : ℕ → ℝ} {k n : ℕ}
    (hs : IsHankelPosDefOfOrder s k) (hn : k < n) :
    (hankelMatrix s n).det = 0 := hs.2 n hn

/-- For a sequence $s$ that is Hankel positive definite of order $k$, every Hankel matrix $H_n(s)$
of order $n \le k$ is positive definite. -/
theorem IsHankelPosDefOfOrder.posDef_hankelMatrix {s : ℕ → ℝ} {k n : ℕ}
    (hs : IsHankelPosDefOfOrder s k) (hn : n ≤ k) : (hankelMatrix s n).PosDef := by
  rw [(isHermitian_hankelMatrix s n).posDef_iff_leadingPrincipalMinor_pos]
  intro p hp; rw [leadingPrincipalMinor_hankelMatrix s hp]
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp
  · exact hs.det_pos hp_pos (hp.trans hn)

/-- A sequence $s : \mathbb{N} \to \mathbb{R}$ is Hankel positive definite of order $0$ if and only
if $s = 0$. -/
theorem isHankelPosDefOfOrder_zero_iff {s : ℕ → ℝ} : IsHankelPosDefOfOrder s 0 ↔ s = 0 := by
  refine ⟨fun hs ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne; classical
    have hex : ∃ m : ℕ, s m ≠ 0 := Function.ne_iff.mp hne
    let N : ℕ := Nat.find hex
    have hdet_ne : (hankelMatrix s (N + 1)).det ≠ 0 := by
      refine Matrix.det_ne_zero_of_eq_zero_below_antidiag
        (fun i j hij ↦ by rw [hankelMatrix_apply]; exact not_not.mp (Nat.find_min hex hij))
        (fun i ↦ ?_)
      rw [hankelMatrix_apply, show (i.rev : ℕ) + (i : ℕ) = N by
        have := i.isLt; rw [Fin.val_rev]; omega]
      exact Nat.find_spec hex
    exact hdet_ne (hs.det_eq_zero (Nat.succ_pos N))
  · subst h0; refine ⟨fun n h1 hn ↦ by omega, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    have hzero_mat : hankelMatrix (0 : ℕ → ℝ) (m + 1) = 0 := by ext i j; simp
    have : Nonempty (Fin (m + 1)) := ⟨0⟩
    rw [hzero_mat, Matrix.det_zero]

/-- Finite-order and infinite-order Hankel positive definiteness are mutually exclusive. -/
theorem IsHankelPosDefOfOrder.not_isHankelPosDefInfiniteOrder {s : ℕ → ℝ} {k : ℕ}
    (hs : IsHankelPosDefOfOrder s k) : ¬ IsHankelPosDefInfiniteOrder s := fun hinf ↦
  (hinf (k + 1) (by omega)).ne' (hs.det_eq_zero (Nat.lt_succ_self k))

/-- **Uniqueness of Hankel positive-definiteness order**: if $s$ is Hankel positive definite of
order $k_1$ and of order $k_2$, then $k_1 = k_2$. -/
theorem IsHankelPosDefOfOrder.eq_of_isHankelPosDefOfOrder {s : ℕ → ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsHankelPosDefOfOrder s k₁) (h₂ : IsHankelPosDefOfOrder s k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (h₁.det_eq_zero hlt) (h₂.det_pos (by omega) le_rfl).ne'
  · rfl
  · exact absurd (h₂.det_eq_zero hgt) (h₁.det_pos (by omega) le_rfl).ne'
end MeasureTheory
end HankelPosDefOrders

section InfiniteSupportShohatTamarkin

namespace MeasureTheory

open Polynomial Set

/-- Every polynomial $P \in \mathbb{R}[X]$ is integrable with respect to a measure representing a
Hamburger moment sequence. -/
theorem RepresentsHamburgerMoment.integrable_eval {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x) μ := by
  have hfun : (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ ∑ m ∈ P.support, P.coeff m * x ^ m := by
    ext x; rw [eval_eq_sum, sum_def]
  rw [hfun]
  exact integrable_finsetSum P.support fun m _ ↦ (hμ.integrable_pow m).const_mul (P.coeff m)

/-- For a measure $\mu$ representing $s$ on $\mathbb{R}$ and any polynomial $P \in \mathbb{R}[X]$,
$\int_{\mathbb{R}} P(x)\,d\mu(x)$ equals `momentLinearMap s P`. -/
theorem RepresentsHamburgerMoment.integral_eval_eq {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) (P : ℝ[X]) :
    ∫ x : ℝ, P.eval x ∂μ = momentLinearMap s P := by
  have hfun : (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ ∑ m ∈ P.support, P.coeff m * x ^ m := by
    ext x; rw [eval_eq_sum, sum_def]
  rw [hfun, integral_finsetSum P.support fun m _ ↦ (hμ.integrable_pow m).const_mul (P.coeff m),
    momentLinearMap_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, hμ.integral_pow_eq m]

/-- A continuous nonnegative $\mu$-integrable function on $\mathbb{R}$ has zero integral if and
only if it vanishes at every point of `Measure.support μ`. -/
theorem integral_eq_zero_iff_forall_mem_support {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x : ℝ, 0 ≤ g x) (hg_int : Integrable g μ) :
    ∫ x : ℝ, g x ∂μ = 0 ↔ ∀ x ∈ μ.support, g x = 0 := by
  rw [integral_eq_zero_iff_of_nonneg hg_nn hg_int]
  refine ⟨fun hae x hx ↦ ?_, fun hsupp ↦ ?_⟩
  · exact Measure.support_subset_of_isClosed (isClosed_singleton.preimage hg_cont) hae hx
  · rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) μ.measure_compl_support
    exact fun hx_supp ↦ hx (hsupp x hx_supp)

/-- **Shohat–Tamarkin infinite-support theorem (forward direction)**: if a finite Borel measure
$\mu$ on $\mathbb{R}$ represents $s$ and `Measure.support μ` is infinite, then $s$ is Hankel
positive definite of infinite order. -/
theorem RepresentsHamburgerMoment.isHankelPosDefInfiniteOrder_of_infinite_support
    {μ : Measure ℝ} {s : ℕ → ℝ} (hμ : RepresentsHamburgerMoment μ s)
    (hinf : (Measure.support μ).Infinite) : IsHankelPosDefInfiniteOrder s := by
  rw [isHankelPosDefInfiniteOrder_iff_momentLinearMap_sq_pos]; intro P hP
  have hint_sq : Integrable (fun x : ℝ ↦ (P ^ 2).eval x) μ := hμ.integrable_eval (P ^ 2)
  have heq : momentLinearMap s (P ^ 2) = ∫ x : ℝ, (P.eval x) ^ 2 ∂μ :=
    (hμ.integral_eval_eq (P ^ 2)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp))
  rw [heq]
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg (P.eval x)) fun hzero ↦ ?_
  have hsq_int : Integrable (fun x : ℝ ↦ (P.eval x) ^ 2) μ := by simpa only [eval_pow] using hint_sq
  have hvanish : ∀ x ∈ μ.support, (P.eval x) ^ 2 = 0 :=
    (integral_eq_zero_iff_forall_mem_support (P.continuous.pow 2)
      (fun x ↦ sq_nonneg _) hsq_int).mp hzero.symm
  refine hinf (P.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  exact sq_eq_zero_iff.mp (hvanish x hx)

/-- **Shohat–Tamarkin infinite-support theorem (converse for a given measure)**: if $\mu$ represents
$s$ on $\mathbb{R}$ and $s$ is Hankel positive definite of infinite order, then `Measure.support μ`
is infinite. -/
theorem RepresentsHamburgerMoment.infinite_support_of_isHankelPosDefInfiniteOrder
    {μ : Measure ℝ} {s : ℕ → ℝ} (hμ : RepresentsHamburgerMoment μ s)
    (hs : IsHankelPosDefInfiniteOrder s) : (Measure.support μ).Infinite := by
  intro hfin; classical
  let Z : Finset ℝ := hfin.toFinset
  let Q : ℝ[X] := ∏ z ∈ Z, (X - C z)
  have hQ_monic : Q.Monic := monic_prod_of_monic Z (fun z ↦ X - C z) fun z _ ↦ monic_X_sub_C z
  have hQ_pos : 0 < momentLinearMap s (Q ^ 2) :=
    (isHankelPosDefInfiniteOrder_iff_momentLinearMap_sq_pos.mp hs) Q hQ_monic.ne_zero
  have hQ_int_zero : ∫ x : ℝ, (Q ^ 2).eval x ∂μ = 0 :=
    (integral_eq_zero_iff_forall_mem_support (Q ^ 2).continuous
      (fun x ↦ by rw [eval_pow]; exact sq_nonneg _) (hμ.integrable_eval (Q ^ 2))).mpr fun x hx ↦ by
      rw [eval_pow, eval_prod, Finset.prod_eq_zero (hfin.mem_toFinset.mpr hx) (by simp),
        zero_pow two_ne_zero]
  exact hQ_pos.ne' ((hμ.integral_eval_eq (Q ^ 2)).symm.trans hQ_int_zero)

/-- For any finite Borel measure $\mu$ on $\mathbb{R}$ representing $s$, `Measure.support μ` is
infinite if and only if $s$ is Hankel positive definite of infinite order. -/
theorem RepresentsHamburgerMoment.infinite_support_iff_isHankelPosDefInfiniteOrder
    {μ : Measure ℝ} {s : ℕ → ℝ} (hμ : RepresentsHamburgerMoment μ s) :
    (Measure.support μ).Infinite ↔ IsHankelPosDefInfiniteOrder s :=
  ⟨hμ.isHankelPosDefInfiniteOrder_of_infinite_support,
    hμ.infinite_support_of_isHankelPosDefInfiniteOrder⟩

/-- Every sequence $s$ that is Hankel positive definite of infinite order admits a representing
finite Borel measure on $\mathbb{R}$ with infinite topological support. -/
theorem exists_representsHamburgerMoment_infinite_support_of_isHankelPosDefInfiniteOrder
    {s : ℕ → ℝ} (hs : IsHankelPosDefInfiniteOrder s) :
    ∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s ∧ (Measure.support μ).Infinite := by
  obtain ⟨μ, hμ⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef hs.isHankelPosSemidef
  exact ⟨μ, hμ, hμ.infinite_support_of_isHankelPosDefInfiniteOrder hs⟩

/-- **Shohat–Tamarkin theorem (infinite-support characterization)**: a real sequence $s$ is
represented on $\mathbb{R}$ by a finite Borel measure of infinite topological support if and only
if $\det H_n(s) > 0$ for every $n \ge 1$. -/
theorem exists_representsHamburgerMoment_infinite_support_iff {s : ℕ → ℝ} :
    (∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s ∧ (Measure.support μ).Infinite) ↔
      IsHankelPosDefInfiniteOrder s :=
  ⟨fun ⟨_, hμ, hinf⟩ ↦ hμ.isHankelPosDefInfiniteOrder_of_infinite_support hinf,
    exists_representsHamburgerMoment_infinite_support_of_isHankelPosDefInfiniteOrder⟩
end MeasureTheory
end InfiniteSupportShohatTamarkin

section FiniteSupportShohatTamarkin

namespace MeasureTheory

open Polynomial Set

private lemma measure_singleton_pos_of_mem_finite_support {μ : Measure ℝ}
    (hfin : (Measure.support μ).Finite) {z : ℝ} (hz : z ∈ μ.support) : 0 < μ {z} := by
  classical
  let Z : Finset ℝ := hfin.toFinset
  let U : Set ℝ := ((Z.erase z : Finset ℝ) : Set ℝ)ᶜ
  have hU_open : IsOpen U := (Z.erase z).finite_toSet.isClosed.isOpen_compl
  have hU_pos : 0 < μ U :=
    (Measure.mem_support_iff_forall z).mp hz U (hU_open.mem_nhds (by simp [U]))
  have hU_sub : U ⊆ {z} ∪ μ.supportᶜ := fun x hxU ↦ by
    by_cases hx_supp : x ∈ μ.support
    · left
      by_contra hxz
      exact hxU (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxz, hfin.mem_toFinset.mpr hx_supp⟩))
    · exact Or.inr hx_supp
  exact hU_pos.trans_le ((measure_mono hU_sub).trans
    ((measure_union_le {z} μ.supportᶜ).trans (by simp)))

private lemma momentLinearMap_eq_sum_finite_support {μ : Measure ℝ} {s : ℕ → ℝ}
    (hμ : RepresentsHamburgerMoment μ s) (hfin : (Measure.support μ).Finite) (P : ℝ[X]) :
    momentLinearMap s P = ∑ z ∈ hfin.toFinset, μ.real {z} * P.eval z := by
  have := hμ.isFiniteMeasure
  let Z : Finset ℝ := hfin.toFinset
  have hcompl : μ (Z : Set ℝ)ᶜ = 0 := by simp [Z]
  have hint_Z : IntegrableOn (fun x : ℝ ↦ P.eval x) (Z : Set ℝ) μ :=
    P.continuous.continuousOn.integrableOn_compact Z.finite_toSet.isCompact
  rw [← hμ.integral_eval_eq P]
  calc ∫ x : ℝ, P.eval x ∂μ
    _ = ∫ x in (Z : Set ℝ), P.eval x ∂μ := by
          rw [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)]
    _ = ∑ z ∈ Z, μ.real {z} • P.eval z := setIntegral_finset Z hint_Z
    _ = ∑ z ∈ Z, μ.real {z} * P.eval z := by simp [smul_eq_mul]

/-- **Shohat–Tamarkin finite-support theorem (forward direction)**: if a finite Borel measure $\mu$
on $\mathbb{R}$ represents $s$ and `Measure.support μ` is finite of cardinality $k$, then $s$ is
Hankel positive definite of order $k$. -/
theorem RepresentsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq
    {μ : Measure ℝ} {s : ℕ → ℝ} {k : ℕ} (hμ : RepresentsHamburgerMoment μ s)
    (hfin : (Measure.support μ).Finite) (hcard : (Measure.support μ).ncard = k) :
    IsHankelPosDefOfOrder s k := by
  have := hμ.isFiniteMeasure
  classical
  let Z : Finset ℝ := hfin.toFinset
  have hZ_card : Z.card = k := by rw [← hcard, ← Set.ncard_coe_finset Z]; simp [Z]
  have hw_pos : ∀ z ∈ Z, 0 < μ.real {z} := fun z hz ↦
    ENNReal.toReal_pos (measure_singleton_pos_of_mem_finite_support hfin
      (hfin.mem_toFinset.mp hz)).ne' (measure_ne_top μ {z})
  refine ⟨fun n h1 hn ↦ ?_, fun n hn ↦ ?_⟩
  · suffices hpd : (hankelMatrix s n).PosDef from hpd.det_pos
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_hankelMatrix s n, fun c hc ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, c i ≠ 0 := Function.ne_iff.mp hc
    let P : ℝ[X] := ∑ j : Fin n, C (c j) * X ^ (j : ℕ)
    have hP_ne : P ≠ 0 := fun h0 ↦ hi₀ <| by
      have hc0 := congrArg (fun Q : ℝ[X] ↦ Q.coeff (i₀ : ℕ)) h0
      rwa [coeff_zero, coeff_sum_fin_C_mul_X_pow] at hc0
    have hP_deg : P.natDegree < Z.card := by
      have hle : P.natDegree ≤ n - 1 := by
        refine (natDegree_sum_le Finset.univ _).trans ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun j _ ↦
          (natDegree_C_mul_X_pow_le (c j) (j : ℕ)).trans (by have := j.isLt; omega)⟩
      omega
    have hnot_all_zero : ¬ ∀ z ∈ Z, P.eval z = 0 := fun hall ↦
      hP_ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P Z hall hP_deg)
    push Not at hnot_all_zero
    obtain ⟨z₀, hz₀, hPz₀⟩ := hnot_all_zero
    rw [dotProduct_hankelMatrix_mulVec_eq_momentLinearMap_sq,
      momentLinearMap_eq_sum_finite_support hμ hfin (P ^ 2)]
    change 0 < ∑ z ∈ Z, μ.real {z} * (P ^ 2).eval z
    refine lt_of_lt_of_le (mul_pos (hw_pos z₀ hz₀) (by rw [eval_pow]; exact sq_pos_of_ne_zero hPz₀))
      (Finset.single_le_sum (fun z hz ↦ mul_nonneg (hw_pos z hz).le
        (by rw [eval_pow]; exact sq_nonneg _)) hz₀)
  · let Q : ℝ[X] := ∏ z ∈ Z, (X - C z)
    have hQ_monic : Q.Monic := monic_prod_of_monic Z (fun z ↦ X - C z) fun z _ ↦ monic_X_sub_C z
    have hQ_deg : Q.natDegree = k := by
      rw [natDegree_prod_of_monic Z (fun z ↦ X - C z) fun z _ ↦ monic_X_sub_C z]; simp [hZ_card]
    let c : Fin n → ℝ := fun j ↦ Q.coeff (j : ℕ)
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have hk := congrFun hc0 ⟨k, hn⟩; simp only [c, Pi.zero_apply] at hk
      rw [← hQ_deg] at hk; exact one_ne_zero (hQ_monic.leadingCoeff.symm.trans hk)
    have hQ_sum : Q = ∑ j : Fin n, C (c j) * X ^ (j : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ C (Q.coeff m) * X ^ m) n]
      exact Q.as_sum_range_C_mul_X_pow' (by omega)
    have hmulVec_zero : hankelMatrix s n *ᵥ c = 0 := by
      ext i; simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, Pi.zero_apply]
      have hlin : (∑ j : Fin n, s ((i : ℕ) + (j : ℕ)) * c j) =
          momentLinearMap s (X ^ (i : ℕ) * Q) := by
        rw [hQ_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show X ^ (i : ℕ) * (C (c j) * X ^ (j : ℕ)) = (c j) • X ^ ((i : ℕ) + (j : ℕ)) by
          rw [smul_eq_C_mul, pow_add]; ring, map_smul, momentLinearMap_X_pow, smul_eq_mul, mul_comm]
      rw [hlin, momentLinearMap_eq_sum_finite_support hμ hfin]
      exact Finset.sum_eq_zero fun z hz ↦ by
        rw [eval_mul, eval_pow, eval_X, show Q.eval z = 0 by
          dsimp only [Q]; rw [eval_prod]; exact Finset.prod_eq_zero hz (by simp)]; ring
    by_contra hdet; exact hc_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec_zero)

/-- Block-triangular Hankel determinant contradiction step: if $H_k(s)$ has nonzero determinant,
$\det H_{N+1}(s) = 0$ ($k \le N$), and a monic degree-$k$ polynomial $P$ satisfies
$L_s(X^m P) = 0$ for all $m < N$, then $L_s(X^N P) = 0$. -/
private lemma momentLinearMap_X_pow_mul_eq_zero_of_lt {s : ℕ → ℝ} {k N : ℕ} {P : ℝ[X]}
    (hk_le_N : k ≤ N) (hHk_det : (hankelMatrix s k).det ≠ 0)
    (hHN_det_zero : (hankelMatrix s (N + 1)).det = 0)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = k)
    (hN_min : ∀ m < N, momentLinearMap s (X ^ m * P) = 0) :
    momentLinearMap s (X ^ N * P) = 0 := by
  by_contra hα_ne
  let M : ℕ := N - k
  have hN_eq : k + (M + 1) = N + 1 := by omega
  let Q : Fin (N + 1) → ℝ[X] := fun r ↦
    if (r : ℕ) < k then X ^ (r : ℕ) else X ^ ((r : ℕ) - k) * P
  have hQ_monic_deg : ∀ r : Fin (N + 1), (Q r).Monic ∧ (Q r).natDegree = (r : ℕ) := fun r ↦ by
    dsimp only [Q]; split_ifs with hr
    · exact ⟨monic_X_pow _, natDegree_X_pow _⟩
    · refine ⟨(monic_X_pow _).mul hP_monic, ?_⟩
      rw [natDegree_mul (monic_X_pow _).ne_zero hP_monic.ne_zero, natDegree_X_pow, hP_deg]; omega
  let Cmat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun r j ↦ (Q r).coeff (j : ℕ)
  have hC_lower : Cmat.IsLowerTriangular := fun r j hrj ↦ by
    simp only [Cmat, Matrix.of_apply]
    exact coeff_eq_zero_of_natDegree_lt ((hQ_monic_deg r).2 ▸ hrj)
  have hC_det : Cmat.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Cmat hC_lower]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp only [Cmat, Matrix.of_apply]; rw [← (hQ_monic_deg r).2]
    exact (hQ_monic_deg r).1.leadingCoeff
  have hQ_expand : ∀ r : Fin (N + 1),
      Q r = ∑ j : Fin (N + 1), C (Cmat r j) * X ^ (j : ℕ) := fun r ↦ by
    simp only [Cmat, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ C ((Q r).coeff m) * X ^ m) (N + 1)]
    exact (Q r).as_sum_range_C_mul_X_pow' (by rw [(hQ_monic_deg r).2]; exact r.isLt)
  let G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Cmat * hankelMatrix s (N + 1)
  have hG_entry : ∀ r m : Fin (N + 1), G r m = momentLinearMap s (Q r * X ^ (m : ℕ)) := fun r m ↦ by
    simp only [G, Matrix.mul_apply, hankelMatrix_apply]
    rw [hQ_expand r, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : C (Cmat r j) * X ^ (j : ℕ) * X ^ (m : ℕ) =
        (Cmat r j) • X ^ ((j : ℕ) + (m : ℕ)) := by rw [smul_eq_C_mul, pow_add]; ring
    rw [hterm, map_smul, momentLinearMap_X_pow, smul_eq_mul]
  let e : Fin k ⊕ Fin (M + 1) ≃ Fin (N + 1) := finSumFinEquiv.trans (finCongr hN_eq)
  let D : Matrix (Fin k) (Fin (M + 1)) ℝ := G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
  let B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  have hG_blocks : G.submatrix e e = Matrix.fromBlocks (hankelMatrix s k) D 0 B := by
    ext (i | u) (j | w)
    · change G (e (Sum.inl i)) (e (Sum.inl j)) = s ((i : ℕ) + (j : ℕ))
      have hi : (e (Sum.inl i) : ℕ) = (i : ℕ) := by simp [e]
      have hj : (e (Sum.inl j) : ℕ) = (j : ℕ) := by simp [e]
      rw [hG_entry]; dsimp only [Q]
      rw [hi, hj, ite_eq_left i.isLt, ← pow_add, momentLinearMap_X_pow]
    · rfl
    · change G (e (Sum.inr u)) (e (Sum.inl j)) = 0
      have hu : (e (Sum.inr u) : ℕ) = k + (u : ℕ) := by simp [e]
      have hj : (e (Sum.inl j) : ℕ) = (j : ℕ) := by simp [e]
      rw [hG_entry]; dsimp only [Q]
      rw [hu, hj, ite_eq_right (by omega), show k + (u : ℕ) - k = (u : ℕ) by omega,
        show X ^ (u : ℕ) * P * X ^ (j : ℕ) = X ^ ((u : ℕ) + (j : ℕ)) * P by rw [pow_add]; ring]
      exact hN_min ((u : ℕ) + (j : ℕ)) (by have := u.isLt; have := j.isLt; omega)
    · rfl
  have hB_entry : ∀ u w : Fin (M + 1),
      B u w = momentLinearMap s (X ^ ((u : ℕ) + (w : ℕ) + k) * P) := fun u w ↦ by
    change G (e (Sum.inr u)) (e (Sum.inr w)) = _
    have hu : (e (Sum.inr u) : ℕ) = k + (u : ℕ) := by simp [e]
    have hw : (e (Sum.inr w) : ℕ) = k + (w : ℕ) := by simp [e]
    rw [hG_entry]; dsimp only [Q]
    rw [hu, hw, ite_eq_right (by omega), show k + (u : ℕ) - k = (u : ℕ) by omega]
    congr 1; rw [pow_add, pow_add]; ring
  have hB_det_ne : B.det ≠ 0 := by
    refine Matrix.det_ne_zero_of_eq_zero_below_antidiag
      (fun u w huw ↦ by rw [hB_entry]; exact hN_min _ (by omega)) (fun u ↦ ?_)
    rw [hB_entry, show (u.rev : ℕ) + (u : ℕ) + k = N by have := u.isLt; rw [Fin.val_rev]; omega]
    exact hα_ne
  have hG_det : G.det = (hankelMatrix s k).det * B.det := by
    rw [← Matrix.det_submatrix_equiv_self e G, hG_blocks, Matrix.det_fromBlocks_zero₂₁]
  have hmul : G.det = (hankelMatrix s (N + 1)).det := by
    dsimp only [G]; rw [Matrix.det_mul, hC_det, one_mul]
  exact mul_ne_zero hHk_det hB_det_ne (hG_det.symm.trans (hmul.trans hHN_det_zero))

private lemma exists_monic_kernel_poly_of_isHankelPosDefOfOrder {s : ℕ → ℝ} {k : ℕ}
    (hs : IsHankelPosDefOfOrder s k) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree = k ∧ ∀ R : ℝ[X], momentLinearMap s (R * P) = 0 := by
  let Hk : Matrix (Fin k) (Fin k) ℝ := hankelMatrix s k
  have hHk_pd : Hk.PosDef := hs.posDef_hankelMatrix le_rfl
  have hHk_unit : IsUnit Hk.det := isUnit_iff_ne_zero.mpr hHk_pd.det_pos.ne'
  let b : Fin k → ℝ := fun i ↦ s ((i : ℕ) + k)
  let v : Fin k → ℝ := -(Hk⁻¹ *ᵥ b)
  have hHk_v : Hk *ᵥ v = -b := by
    dsimp only [v]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Hk hHk_unit,
      Matrix.one_mulVec]
  let P : ℝ[X] := X ^ k + ∑ j : Fin k, C (v j) * X ^ (j : ℕ)
  have hsum_deg_lt : (∑ j : Fin k, C (v j) * X ^ (j : ℕ)).degree < (X ^ k : ℝ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le Finset.univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ ↦
        (degree_C_mul_X_pow_le (j : ℕ) (v j)).trans_lt (WithBot.coe_lt_coe.mpr j.isLt))
  have hP_monic : P.Monic := (monic_X_pow k).add_of_left hsum_deg_lt
  have hP_deg : P.natDegree = k := by
    dsimp only [P]; rw [natDegree_add_eq_left_of_degree_lt hsum_deg_lt, natDegree_X_pow]
  have hbase : ∀ i : Fin k, momentLinearMap s (X ^ (i : ℕ) * P) = 0 := fun i ↦ by
    dsimp only [P]
    rw [mul_add, ← pow_add, Finset.mul_sum, map_add, momentLinearMap_X_pow, map_sum]
    have hsum_eq : (∑ j : Fin k, momentLinearMap s (X ^ (i : ℕ) * (C (v j) * X ^ (j : ℕ)))) =
        (Hk *ᵥ v) i := by
      simp only [Hk, Matrix.mulVec, dotProduct, hankelMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : X ^ (i : ℕ) * (C (v j) * X ^ (j : ℕ)) =
          (v j) • X ^ ((i : ℕ) + (j : ℕ)) := by rw [smul_eq_C_mul, pow_add]; ring
      rw [hterm, map_smul, momentLinearMap_X_pow, smul_eq_mul, mul_comm]
    rw [hsum_eq, hHk_v, Pi.neg_apply]; dsimp only [b]; ring
  have hall_pow : ∀ m : ℕ, momentLinearMap s (X ^ m * P) = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases lt_or_ge m k with hlt | hge
      · exact hbase ⟨m, hlt⟩
      · exact momentLinearMap_X_pow_mul_eq_zero_of_lt hge hHk_pd.det_pos.ne'
          (hs.det_eq_zero (by omega)) hP_monic hP_deg ih
  refine ⟨P, hP_monic, hP_deg, fun R ↦ ?_⟩
  rw [R.as_sum_support_C_mul_X_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [show C (R.coeff m) * X ^ m * P = (R.coeff m) • (X ^ m * P) by rw [smul_eq_C_mul, mul_assoc],
    map_smul, hall_pow m, smul_zero]

/-- Every sequence $s$ that is Hankel positive definite of order $k$ ($k \in \mathbb{N}$) is Hankel
positive semidefinite. -/
theorem IsHankelPosDefOfOrder.isHankelPosSemidef {s : ℕ → ℝ} {k : ℕ}
    (hs : IsHankelPosDefOfOrder s k) : IsHankelPosSemidef s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [isHankelPosDefOfOrder_zero_iff.mp hs]; exact IsHankelPosSemidef.zero
  · obtain ⟨P, hP_monic, hP_deg, hP_ker⟩ :=
      exists_monic_kernel_poly_of_isHankelPosDefOfOrder hs
    have hP_ne_one : P ≠ 1 := fun h1 ↦ by
      have := congrArg natDegree h1; rw [hP_deg, natDegree_one] at this; omega
    rw [isHankelPosSemidef_iff_momentLinearMap_sq_nonneg]
    intro Q
    let R : ℝ[X] := Q %ₘ P
    let A : ℝ[X] := Q /ₘ P
    have hQ_div : Q = R + P * A := (modByMonic_add_div Q P).symm
    have hQ_sq : Q ^ 2 = R ^ 2 + (P * A ^ 2 + 2 * R * A) * P := by rw [hQ_div]; ring
    rw [hQ_sq, map_add, hP_ker _, add_zero]
    have hR_deg : R.natDegree < k := hP_deg ▸ natDegree_modByMonic_lt Q hP_monic hP_ne_one
    let c : Fin k → ℝ := fun j ↦ R.coeff (j : ℕ)
    have hR_sum : R = ∑ j : Fin k, C (c j) * X ^ (j : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ C (R.coeff m) * X ^ m) k]
      exact R.as_sum_range_C_mul_X_pow' hR_deg
    rw [hR_sum, ← dotProduct_hankelMatrix_mulVec_eq_momentLinearMap_sq]
    exact (hs.posDef_hankelMatrix le_rfl).posSemidef.dotProduct_mulVec_nonneg c

private lemma support_subset_roots_of_momentLinearMap_sq_eq_zero {μ : Measure ℝ} {s : ℕ → ℝ}
    {P : ℝ[X]} (hμ : RepresentsHamburgerMoment μ s) (hP0 : P ≠ 0)
    (hsq0 : momentLinearMap s (P ^ 2) = 0) :
    μ.support ⊆ (P.roots.toFinset : Set ℝ) := by
  have hP2_zero : ∫ x : ℝ, (P ^ 2).eval x ∂μ = 0 := (hμ.integral_eval_eq (P ^ 2)).trans hsq0
  have hvanish : ∀ x ∈ μ.support, (P ^ 2).eval x = 0 :=
    (integral_eq_zero_iff_forall_mem_support (P ^ 2).continuous
      (fun x ↦ by rw [eval_pow]; exact sq_nonneg _) (hμ.integrable_eval (P ^ 2))).mp hP2_zero
  intro x hx
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
  have h := hvanish x hx; rw [eval_pow] at h; exact sq_eq_zero_iff.mp h

/-- If $\mu$ represents $s$ on $\mathbb{R}$ and $s$ is Hankel positive definite of order $k$, then
`Measure.support μ` is finite and `(Measure.support μ).ncard = k`. -/
theorem RepresentsHamburgerMoment.finite_and_ncard_support_of_isHankelPosDefOfOrder
    {μ : Measure ℝ} {s : ℕ → ℝ} {k : ℕ}
    (hμ : RepresentsHamburgerMoment μ s) (hs : IsHankelPosDefOfOrder s k) :
    (Measure.support μ).Finite ∧ (Measure.support μ).ncard = k := by
  obtain ⟨P, hP_monic, _, hP_ker⟩ := exists_monic_kernel_poly_of_isHankelPosDefOfOrder hs
  have hsub := support_subset_roots_of_momentLinearMap_sq_eq_zero hμ hP_monic.ne_zero
    (by rw [sq]; exact hP_ker P)
  have hfin : (Measure.support μ).Finite := P.roots.toFinset.finite_toSet.subset hsub
  have hord_μ : IsHankelPosDefOfOrder s (Measure.support μ).ncard :=
    hμ.isHankelPosDefOfOrder_of_ncard_support_eq hfin rfl
  exact ⟨hfin, hord_μ.eq_of_isHankelPosDefOfOrder hs⟩

/-- Every sequence $s$ that is Hankel positive definite of order $k$ admits a representing finite
Borel measure on $\mathbb{R}$ whose topological support is finite of cardinality $k$. -/
theorem exists_representsHamburgerMoment_ncard_support_eq_of_isHankelPosDefOfOrder
    {s : ℕ → ℝ} {k : ℕ} (hs : IsHankelPosDefOfOrder s k) :
    ∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s ∧
      (Measure.support μ).Finite ∧ (Measure.support μ).ncard = k := by
  obtain ⟨μ, hμ⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef hs.isHankelPosSemidef
  exact ⟨μ, hμ, hμ.finite_and_ncard_support_of_isHankelPosDefOfOrder hs⟩

/-- **Shohat–Tamarkin theorem (finite $k$-point support characterization)**: a real sequence $s$ is
represented on $\mathbb{R}$ by a finite Borel measure with finite topological support of cardinality
$k \in \mathbb{N}$ if and only if $s$ is Hankel positive definite of order $k$. -/
theorem exists_representsHamburgerMoment_ncard_support_eq_iff {s : ℕ → ℝ} {k : ℕ} :
    (∃ μ : Measure ℝ, RepresentsHamburgerMoment μ s ∧
      (Measure.support μ).Finite ∧ (Measure.support μ).ncard = k) ↔
      IsHankelPosDefOfOrder s k :=
  ⟨fun ⟨_, hμ, hfin, hcard⟩ ↦ hμ.isHankelPosDefOfOrder_of_ncard_support_eq hfin hcard,
    exists_representsHamburgerMoment_ncard_support_eq_of_isHankelPosDefOfOrder⟩

/-- **Shohat–Tamarkin finite-order moment determinacy**: every sequence $s$ that is Hankel positive
definite of finite order $k \in \mathbb{N}$ is represented by a *unique* finite Borel measure on
$\mathbb{R}$. -/
theorem existsUnique_representsHamburgerMoment_of_isHankelPosDefOfOrder
    {s : ℕ → ℝ} {k : ℕ} (hs : IsHankelPosDefOfOrder s k) :
    ∃! μ : Measure ℝ, RepresentsHamburgerMoment μ s := by
  obtain ⟨μ, hμ⟩ := exists_representsHamburgerMoment_of_isHankelPosSemidef hs.isHankelPosSemidef
  refine ⟨μ, hμ, fun ν hν ↦ ?_⟩
  obtain ⟨P, hP_monic, _, hP_ker⟩ := exists_monic_kernel_poly_of_isHankelPosDefOfOrder hs
  have hsq0 : momentLinearMap s (P ^ 2) = 0 := by rw [sq]; exact hP_ker P
  have hνZ : ν (P.roots.toFinset : Set ℝ)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (support_subset_roots_of_momentLinearMap_sq_eq_zero hν hP_monic.ne_zero hsq0))
    ν.measure_compl_support
  have hμZ : μ (P.roots.toFinset : Set ℝ)ᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr
    (support_subset_roots_of_momentLinearMap_sq_eq_zero hμ hP_monic.ne_zero hsq0))
    μ.measure_compl_support
  have := hν.isFiniteMeasure; have := hμ.isFiniteMeasure
  exact TauCeti.Measure.ext_of_forall_lt_card_integral_pow_eq_of_support P.roots.toFinset hνZ hμZ
    fun m _ ↦ (hν.integral_pow_eq m).trans (hμ.integral_pow_eq m).symm

/-- **Exhaustive Hankel dichotomy of Hamburger moment sequences**: $s$ is a Hamburger moment
sequence if and only if either $s$ is Hankel positive definite of infinite order or $s$ is Hankel
positive definite of finite order $k$ for some $k \in \mathbb{N}$. -/
theorem isHamburgerMomentSeq_iff_infiniteOrder_or_exists_ofOrder {s : ℕ → ℝ} :
    IsHamburgerMomentSeq s ↔
      IsHankelPosDefInfiniteOrder s ∨ ∃ k : ℕ, IsHankelPosDefOfOrder s k := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun h ↦ isHamburgerMomentSeq_iff_isHankelPosSemidef.mpr ?_⟩
  · by_cases hinf : (Measure.support μ).Infinite
    · exact Or.inl (hμ.isHankelPosDefInfiniteOrder_of_infinite_support hinf)
    · exact Or.inr ⟨(Measure.support μ).ncard,
        hμ.isHankelPosDefOfOrder_of_ncard_support_eq (Set.not_infinite.mp hinf) rfl⟩
  · exact h.elim (fun hinf ↦ hinf.isHankelPosSemidef) fun ⟨_, hk⟩ ↦ hk.isHankelPosSemidef

/-- **Exhaustive Hankel dichotomy of Hankel positive semidefinite sequences**: $s$ is Hankel
positive semidefinite if and only if either $s$ is Hankel positive definite of infinite order or $s$
is Hankel positive definite of finite order $k$ for some $k \in \mathbb{N}$. -/
theorem isHankelPosSemidef_iff_infiniteOrder_or_exists_ofOrder {s : ℕ → ℝ} :
    IsHankelPosSemidef s ↔
      IsHankelPosDefInfiniteOrder s ∨ ∃ k : ℕ, IsHankelPosDefOfOrder s k :=
  isHamburgerMomentSeq_iff_isHankelPosSemidef.symm.trans
    isHamburgerMomentSeq_iff_infiniteOrder_or_exists_ofOrder
end MeasureTheory

namespace ProbabilityTheory
open MeasureTheory

/-- **Shohat–Tamarkin theorem for infinite-support probability measures**: a sequence $s$ is
represented on $\mathbb{R}$ by a Borel probability measure of infinite topological support if and
only if $s$ is Hankel positive definite of infinite order and $s_0 = 1$. -/
theorem exists_isProbabilityMeasure_representsHamburgerMoment_infinite_support_iff {s : ℕ → ℝ} :
    (∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧ RepresentsHamburgerMoment μ s ∧ (Measure.support μ).Infinite) ↔
      IsHankelPosDefInfiniteOrder s ∧ s 0 = 1 := by
  refine ⟨fun ⟨μ, _, hμ, hinf⟩ ↦ ⟨hμ.isHankelPosDefInfiniteOrder_of_infinite_support hinf,
    by simpa [integral_const, probReal_univ] using (hμ.integral_pow_eq 0).symm⟩, fun ⟨hs, hs0⟩ ↦ ?_⟩
  obtain ⟨μ, hμ, hinf⟩ :=
    exists_representsHamburgerMoment_infinite_support_of_isHankelPosDefInfiniteOrder hs
  have := hμ.isFiniteMeasure
  exact ⟨μ, isProbabilityMeasure_iff_real.mpr
    (by simpa [hs0, integral_const] using hμ.integral_pow_eq 0), hμ, hinf⟩

/-- **Shohat–Tamarkin theorem for $k$-point probability measures**: a sequence $s$ is represented on
$\mathbb{R}$ by a Borel probability measure with finite topological support of cardinality $k$ if
and only if $s$ is Hankel positive definite of order $k$ and $s_0 = 1$. -/
theorem exists_isProbabilityMeasure_representsHamburgerMoment_ncard_support_eq_iff
    {s : ℕ → ℝ} {k : ℕ} :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ RepresentsHamburgerMoment μ s ∧
      (Measure.support μ).Finite ∧ (Measure.support μ).ncard = k) ↔
      IsHankelPosDefOfOrder s k ∧ s 0 = 1 := by
  refine ⟨fun ⟨μ, _, hμ, hfin, hcard⟩ ↦ ⟨hμ.isHankelPosDefOfOrder_of_ncard_support_eq hfin hcard,
    by simpa [integral_const, probReal_univ] using (hμ.integral_pow_eq 0).symm⟩, fun ⟨hs, hs0⟩ ↦ ?_⟩
  obtain ⟨μ, hμ, hfin, hcard⟩ :=
    exists_representsHamburgerMoment_ncard_support_eq_of_isHankelPosDefOfOrder hs
  have := hμ.isFiniteMeasure
  exact ⟨μ, isProbabilityMeasure_iff_real.mpr
    (by simpa [hs0, integral_const] using hμ.integral_pow_eq 0), hμ, hfin, hcard⟩
end ProbabilityTheory
end FiniteSupportShohatTamarkin

section WitnessesAndSharpness
namespace MeasureTheory
open ProbabilityTheory Set

/-- Every real Gaussian measure `gaussianReal m v` represents its polynomial moment sequence on
$\mathbb{R}$. -/
theorem representsHamburgerMoment_gaussianReal (m : ℝ) (v : ℝ≥0) :
    RepresentsHamburgerMoment (gaussianReal m v) (fun n ↦ ∫ x : ℝ, x ^ n ∂gaussianReal m v) :=
  ⟨inferInstance, fun n ↦ ⟨integrable_pow_of_mem_interior_integrableExpSet (by simp) n, rfl⟩⟩

/-- **Positive infinite-order witness**: for every $m \in \mathbb{R}$ and $v > 0$ ($v \ne 0$), the
moment sequence of `gaussianReal m v` is Hankel positive definite of infinite order. -/
theorem isHankelPosDefInfiniteOrder_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsHankelPosDefInfiniteOrder (fun n ↦ ∫ x : ℝ, x ^ n ∂gaussianReal m v) := by
  have hsupp : (gaussianReal m v).support = Set.univ := Set.eq_univ_of_univ_subset <| by
    simpa [Measure.support_eq_univ] using (gaussianReal_absolutelyContinuous' m hv).support_mono
  have hrep := representsHamburgerMoment_gaussianReal m v
  exact hrep.isHankelPosDefInfiniteOrder_of_infinite_support (hsupp ▸ Set.infinite_univ)

/-- The moment sequence of the standard Gaussian measure `gaussianReal 0 1` on $\mathbb{R}$ is
Hankel positive definite of infinite order. -/
theorem isHankelPosDefInfiniteOrder_gaussianReal_zero_one :
    IsHankelPosDefInfiniteOrder (fun n ↦ ∫ x : ℝ, x ^ n ∂gaussianReal 0 1) :=
  isHankelPosDefInfiniteOrder_gaussianReal 0 one_ne_zero

private lemma support_dirac_real (a : ℝ) : (Measure.dirac a).support = {a} := by
  ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hxa ↦ ?_⟩
  · by_contra hne
    have hopen : IsOpen ({a}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have h0 : Measure.dirac a ({a}ᶜ : Set ℝ) = 0 := by
      rw [Measure.dirac_apply' a hopen.measurableSet]; simp
    exact absurd h0 ((Measure.mem_support_iff_forall x).mp hx ({a}ᶜ)
      (hopen.mem_nhds (Set.mem_compl_singleton_iff.mpr hne))).ne'
  · subst hxa; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hVU, hV_open, haV⟩ := mem_nhds_iff.mp hU
    have h1 : Measure.dirac x V = 1 := by
      rw [Measure.dirac_apply' x hV_open.measurableSet]; simp [haV]
    exact (by simp [h1] : (0 : ℝ≥0∞) < Measure.dirac x V).trans_le (measure_mono hVU)

/-- For every $k \in \mathbb{N}$, the finite atomic measure $\sum_{j=0}^{k-1} \delta_j$ represents
the power-sum sequence $n \mapsto \sum_{j=0}^{k-1} j^n$ on $\mathbb{R}$. -/
theorem representsHamburgerMoment_sum_range_dirac (k : ℕ) :
    RepresentsHamburgerMoment (∑ j ∈ Finset.range k, Measure.dirac (j : ℝ))
      (fun n : ℕ ↦ ∑ j ∈ Finset.range k, (j : ℝ) ^ n) := by
  induction k with
  | zero => simpa using RepresentsHamburgerMoment.zero
  | succ m ih =>
    rw [Finset.sum_range_succ, show (fun n : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ n) =
      (fun n : ℕ ↦ ∑ j ∈ Finset.range m, (j : ℝ) ^ n) + fun n : ℕ ↦ (m : ℝ) ^ n by
        ext n; simp [Finset.sum_range_succ]]
    exact ih.add (RepresentsHamburgerMoment.dirac (m : ℝ))

private lemma support_sum_range_dirac (k : ℕ) :
    (∑ j ∈ Finset.range k, Measure.dirac (j : ℝ)).support =
      ((Finset.range k).image (Nat.cast : ℕ → ℝ) : Set ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Measure.support_add, ih, support_dirac_real, Finset.range_add_one,
      Finset.image_insert, Finset.coe_insert, Set.union_comm, Set.insert_eq]

/-- **Positive finite-order witness for every $k \in \mathbb{N}$**: the power-sum sequence
$n \mapsto \sum_{j=0}^{k-1} j^n$ is Hankel positive definite of order $k$. -/
theorem isHankelPosDefOfOrder_sum_range_pow (k : ℕ) :
    IsHankelPosDefOfOrder (fun n : ℕ ↦ ∑ j ∈ Finset.range k, (j : ℝ) ^ n) k := by
  have hfin : (∑ j ∈ Finset.range k, Measure.dirac (j : ℝ)).support.Finite := by
    rw [support_sum_range_dirac]; exact ((Finset.range k).image (Nat.cast : ℕ → ℝ)).finite_toSet
  have hcard : (∑ j ∈ Finset.range k, Measure.dirac (j : ℝ)).support.ncard = k := by
    rw [support_sum_range_dirac, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  exact (representsHamburgerMoment_sum_range_dirac k).isHankelPosDefOfOrder_of_ncard_support_eq
    hfin hcard

/-- Concrete sequence $(1, 0, 0, 1, 0, 0, \dots)$ separating truncated minor vanishing
($\det H_1 > 0$, $\det H_2 = 0$) from `IsHankelPosDefOfOrder _ 1` and `IsHamburgerMomentSeq`. -/
def oneZeroZeroOneSeq : ℕ → ℝ | 0 => 1 | 3 => 1 | _ => 0

lemma oneZeroZeroOneSeq_def (n : ℕ) :
    oneZeroZeroOneSeq n = match n with | 0 => 1 | 3 => 1 | _ => 0 := rfl

@[simp, grind =] theorem oneZeroZeroOneSeq_zero : oneZeroZeroOneSeq 0 = 1 := rfl

@[simp, grind =] theorem oneZeroZeroOneSeq_one : oneZeroZeroOneSeq 1 = 0 := rfl

@[simp, grind =] theorem oneZeroZeroOneSeq_two : oneZeroZeroOneSeq 2 = 0 := rfl

@[simp, grind =] theorem oneZeroZeroOneSeq_three : oneZeroZeroOneSeq 3 = 1 := rfl

@[simp, grind =] theorem oneZeroZeroOneSeq_add_four (n : ℕ) : oneZeroZeroOneSeq (n + 4) = 0 := rfl

/-- The order-$1$ Hankel determinant of `oneZeroZeroOneSeq` equals $1$. -/
theorem det_hankelMatrix_oneZeroZeroOneSeq_one : (hankelMatrix oneZeroZeroOneSeq 1).det = 1 := by
  rw [Matrix.det_fin_one]; simp

/-- The order-$2$ Hankel determinant of `oneZeroZeroOneSeq` vanishes. -/
theorem det_hankelMatrix_oneZeroZeroOneSeq_two : (hankelMatrix oneZeroZeroOneSeq 2).det = 0 := by
  rw [Matrix.det_fin_two]; simp

/-- The order-$3$ Hankel determinant of `oneZeroZeroOneSeq` equals $-1 < 0$. -/
theorem det_hankelMatrix_oneZeroZeroOneSeq_three :
    (hankelMatrix oneZeroZeroOneSeq 3).det = -1 := by
  rw [Matrix.det_fin_three]
  norm_num [hankelMatrix_apply, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl]

/-- The sequence `oneZeroZeroOneSeq` is not Hankel positive semidefinite. -/
theorem not_isHankelPosSemidef_oneZeroZeroOneSeq :
    ¬ IsHankelPosSemidef oneZeroZeroOneSeq := fun hs ↦ by
  have h := hs.sq_add_le_mul 1 2; norm_num [show (2 * 2 : ℕ) = 0 + 4 from rfl] at h

/-- The sequence `oneZeroZeroOneSeq` is not a Hamburger moment sequence on $\mathbb{R}$. -/
theorem not_isHamburgerMomentSeq_oneZeroZeroOneSeq :
    ¬ IsHamburgerMomentSeq oneZeroZeroOneSeq :=
  mt isHamburgerMomentSeq_iff_isHankelPosSemidef.mp not_isHankelPosSemidef_oneZeroZeroOneSeq

/-- **Sharpness of infinite tail determinant vanishing**: there exists a sequence
$s : \mathbb{N} \to \mathbb{R}$ satisfying $\det H_1(s) > 0$ and $\det H_2(s) = 0$, yet
$\det H_3(s) < 0$ and $s$ is not a Hamburger moment sequence. -/
theorem exists_det_pos_det_zero_and_not_isHamburgerMomentSeq :
    ∃ s : ℕ → ℝ, 0 < (hankelMatrix s 1).det ∧ (hankelMatrix s 2).det = 0 ∧
      (hankelMatrix s 3).det < 0 ∧ ¬ IsHamburgerMomentSeq s :=
  ⟨oneZeroZeroOneSeq, by rw [det_hankelMatrix_oneZeroZeroOneSeq_one]; norm_num,
    det_hankelMatrix_oneZeroZeroOneSeq_two,
    by rw [det_hankelMatrix_oneZeroZeroOneSeq_three]; norm_num,
    not_isHamburgerMomentSeq_oneZeroZeroOneSeq⟩

end MeasureTheory

end WitnessesAndSharpness
