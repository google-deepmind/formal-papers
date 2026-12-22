/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finsupp.Antidiagonal
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Pure-Polynomial Mod-$p$ Milnor Operations and $\mathrm{GL}_n$-Equivariance

For a parameter $p \in \mathbb{N}$ and an arbitrary variable index type $\iota$, the polynomial
algebra $(\mathbb{Z}/p\mathbb{Z})[y_k : k \in \iota]$ carries the Milnor coaction
\[
  \Psi(y_k) = y_k + \sum_{i \ge 1} y_k^{p^i} \xi_i \in
    (\mathbb{Z}/p\mathbb{Z})[y_\iota][\xi_1, \xi_2, \dots].
\]
Extracting the coefficient of the Milnor dual monomial $\xi^R$ for any finitely supported exponent
sequence $R : \mathbb{N}_+ \to_0 \mathbb{N}$ yields the $(\mathbb{Z}/p\mathbb{Z})$-linear
operation $\mathrm{St}^{\emptyset, R}$ on $(\mathbb{Z}/p\mathbb{Z})[y_\iota]$.

## Main declarations

* `AlgebraicTopology.totalMilnorPolyTrunc`, `AlgebraicTopology.milnorPolyOp`: the truncated
  polynomial Milnor coaction and the operation $\mathrm{St}^{\emptyset, R}$ on
  `MvPolynomial ι (ZMod p)`.
* `AlgebraicTopology.milnorPolyOp_zero_apply`, `AlgebraicTopology.milnorPolyOp_one`,
  `AlgebraicTopology.milnorPolyOp_C`, `AlgebraicTopology.milnorPolyOp_zero_X`,
  `AlgebraicTopology.milnorPolyOp_single_X`, `AlgebraicTopology.milnorPolyOp_X_of_ne`,
  `AlgebraicTopology.milnorPolyOp_mul`: evaluation on constants and coordinate variables together
  with the Cartan product formula.
* `AlgebraicTopology.milnorPolyOp_eq_zero_of_totalDegree_lt`,
  `AlgebraicTopology.milnorPolyOp_isHomogeneous`: total-degree stability and homogeneity degree
  shift.
* `AlgebraicTopology.totalMilnorPolyTrunc_X_pow_prime_pow`,
  `AlgebraicTopology.milnorPolyOp_single_X_pow_prime_pow`,
  `AlgebraicTopology.milnorPolyOp_X_pow_prime_pow_of_ne`: Frobenius-power formulas when $p$ is
  prime.
* `AlgebraicTopology.generalLinearGroup_smul_milnorPolyOp`,
  `AlgebraicTopology.specialLinearGroup_smul_milnorPolyOp`,
  `AlgebraicTopology.milnorPolyOp_mem_generalLinear_fixedPoints`,
  `AlgebraicTopology.milnorPolyOp_mem_specialLinear_fixedPoints`: $\mathrm{GL}_n(\mathbb{F}_p)$
  and $\mathrm{SL}_n(\mathbb{F}_p)$ equivariance and preservation of invariant subalgebras.

## References

* Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen Sum, *On the action of the Steenrod-Milnor
  operations on the invariants of the general linear groups*, arXiv:1710.05326 (2017) (source
  licensed under CC BY 4.0).
-/

public section

namespace AlgebraicTopology

/-! ### 1. Pure-Polynomial Milnor Operations $\mathrm{St}^{\emptyset, R}$ -/

section PolynomialMilnorAction

variable (p : ℕ) {ι : Type*}

/-- Truncated polynomial Milnor coaction $\Psi_N : (\mathbb{Z}/p\mathbb{Z})[y_\iota] \to
(\mathbb{Z}/p\mathbb{Z})[y_\iota][\xi_1, \xi_2, \dots]$ sending
$y_k \mapsto y_k + \sum_{i=1}^N y_k^{p^i} \xi_i$. -/
noncomputable def totalMilnorPolyTrunc (N : ℕ) :
    MvPolynomial ι (ZMod p) →ₐ[ZMod p] MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)) :=
  MvPolynomial.aeval fun k : ι ↦
    MvPolynomial.C (MvPolynomial.X k) +
      ∑ i ∈ Finset.range N,
        MvPolynomial.C (MvPolynomial.X k ^ (p ^ (i + 1))) * MvPolynomial.X (Nat.succPNat i)

/-- Explicit unfolding of `AlgebraicTopology.totalMilnorPolyTrunc`. -/
theorem totalMilnorPolyTrunc_def (N : ℕ) :
    totalMilnorPolyTrunc p (ι := ι) N =
      MvPolynomial.aeval fun k : ι ↦
        MvPolynomial.C (MvPolynomial.X k) +
          ∑ i ∈ Finset.range N,
            MvPolynomial.C (MvPolynomial.X k ^ (p ^ (i + 1))) *
              MvPolynomial.X (Nat.succPNat i) := by
  rw [totalMilnorPolyTrunc]

/-- Evaluation of `totalMilnorPolyTrunc` on a coordinate variable `X k`. -/
@[simp] theorem totalMilnorPolyTrunc_X (N : ℕ) (k : ι) :
    totalMilnorPolyTrunc p N (MvPolynomial.X k) =
      MvPolynomial.C (MvPolynomial.X k) +
        ∑ i ∈ Finset.range N,
          MvPolynomial.C (MvPolynomial.X k ^ (p ^ (i + 1))) * MvPolynomial.X (Nat.succPNat i) := by
  rw [totalMilnorPolyTrunc_def]; simp

/-- Pure-polynomial Milnor operation $\mathrm{St}^{\emptyset, R}$ on
$(\mathbb{Z}/p\mathbb{Z})[y_\iota]$ for $R : \mathbb{N}_+ \to_0 \mathbb{N}$. -/
noncomputable def milnorPolyOp (R : ℕ+ →₀ ℕ) :
    MvPolynomial ι (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p) where
  toFun f := (totalMilnorPolyTrunc p (R.support.sup PNat.val) f).coeff R
  map_add' f g := by
    rw [map_add, ← MvPolynomial.lcoeff_apply, map_add]
    rfl
  map_smul' c f := by
    rw [map_smul, RingHom.id_apply, AddMonoidAlgebra.coeff_smul, smul_apply]

/-- Explicit unfolding of `AlgebraicTopology.milnorPolyOp`. -/
theorem milnorPolyOp_def (R : ℕ+ →₀ ℕ) (f : MvPolynomial ι (ZMod p)) :
    milnorPolyOp p R f = (totalMilnorPolyTrunc p (R.support.sup PNat.val) f).coeff R := by
  rw [milnorPolyOp]; rfl

private noncomputable def polyTruncProj (p : ℕ) {ι : Type*} (N : ℕ) :
    MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)) →ₐ[MvPolynomial ι (ZMod p)]
      MvPolynomial ℕ+ (MvPolynomial ι (ZMod p)) :=
  MvPolynomial.aeval fun j : ℕ+ ↦ if (j : ℕ) ≤ N then MvPolynomial.X j else 0

private lemma polyTruncProj_totalMilnorPolyTrunc {p : ℕ} {ι : Type*} {N M : ℕ} (hNM : N ≤ M)
    (f : MvPolynomial ι (ZMod p)) :
    polyTruncProj p N (totalMilnorPolyTrunc p M f) = totalMilnorPolyTrunc p N f := by
  have hcomp :
      ((polyTruncProj p N).restrictScalars (ZMod p)).comp (totalMilnorPolyTrunc p M) =
        totalMilnorPolyTrunc p (ι := ι) N := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, totalMilnorPolyTrunc_X,
      map_add, map_sum, map_mul]
    have hC : ∀ g : MvPolynomial ι (ZMod p), polyTruncProj p N (MvPolynomial.C g) =
        MvPolynomial.C g := fun g ↦ by
      rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    rw [hC]
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono hNM) fun i _ hiN ↦ ?_]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i + 1 ≤ N := Finset.mem_range.mp hi
      rw [hC]; simp [polyTruncProj, hle]
    · have hnot : ¬ (i + 1 ≤ N) := fun h ↦ hiN (Finset.mem_range.mpr h)
      simp [polyTruncProj, hnot]
  exact DFunLike.congr_fun hcomp f

private lemma coeff_polyTruncProj_eq {p : ℕ} {ι : Type*} {N : ℕ} {R : ℕ+ →₀ ℕ}
    (hR : ∀ j ∈ R.support, (j : ℕ) ≤ N) (g : MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) :
    (polyTruncProj p N g).coeff R = g.coeff R := by
  induction g using MvPolynomial.induction_on' with
  | add g₁ g₂ ih₁ ih₂ =>
    simp only [← MvPolynomial.lcoeff_apply, map_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | monomial s a =>
    conv_lhs =>
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
    by_cases hs : ∀ j ∈ s.support, (j : ℕ) ≤ N
    · have hprod : ∏ j ∈ s.support, polyTruncProj p N (MvPolynomial.X j ^ s j) =
          MvPolynomial.monomial s (1 : MvPolynomial ι (ZMod p)) := by
        rw [← MvPolynomial.prod_X_pow_eq_monomial]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [polyTruncProj, hs j hj]
      rw [hprod, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
        MvPolynomial.coeff_monomial]
    · push Not at hs
      rcases hs with ⟨j, hj, hjN⟩
      have hj_pos : 0 < s j := (Finsupp.mem_support_iff.mp hj).bot_lt
      have hterm0 : polyTruncProj p (ι := ι) N (MvPolynomial.X j ^ s j) = 0 := by
        simp [polyTruncProj, hjN, zero_pow hj_pos.ne']
      rw [Finset.prod_eq_zero hj hterm0, mul_zero, ← MvPolynomial.lcoeff_apply, map_zero,
        MvPolynomial.coeff_monomial]
      symm; rw [ite_eq_right_iff]; rintro rfl
      exact False.elim (not_le_of_gt hjN (hR j hj))

/-- For any truncation bound $N$ exceeding every index in $\mathrm{supp}(R)$,
$\mathrm{St}^{\emptyset, R}(f)$ is the $\xi^R$-coefficient of `totalMilnorPolyTrunc p N f`. -/
theorem milnorPolyOp_eq_coeff_totalMilnorPolyTrunc {R : ℕ+ →₀ ℕ} {N : ℕ}
    (hR : ∀ i ∈ R.support, (i : ℕ) ≤ N) (f : MvPolynomial ι (ZMod p)) :
    milnorPolyOp p R f = (totalMilnorPolyTrunc p N f).coeff R := by
  set M₀ := R.support.sup PNat.val
  have hM₀ : ∀ i ∈ R.support, (i : ℕ) ≤ M₀ := fun i hi ↦ Finset.le_sup hi
  rw [milnorPolyOp_def]
  rcases le_total M₀ N with hle | hle
  · rw [← polyTruncProj_totalMilnorPolyTrunc hle f, coeff_polyTruncProj_eq hM₀]
  · rw [← polyTruncProj_totalMilnorPolyTrunc hle f, coeff_polyTruncProj_eq hR]

/-- Evaluation of $\mathrm{St}^{\emptyset, R}$ on `1`. -/
theorem milnorPolyOp_one (R : ℕ+ →₀ ℕ) :
    milnorPolyOp p (ι := ι) R 1 = if R = 0 then 1 else 0 := by
  rw [milnorPolyOp_def, map_one, MvPolynomial.coeff_one]

/-- Evaluation of $\mathrm{St}^{\emptyset, R}$ on a scalar constant `MvPolynomial.C c`. -/
theorem milnorPolyOp_C (R : ℕ+ →₀ ℕ) (c : ZMod p) :
    milnorPolyOp p (ι := ι) R (MvPolynomial.C c) = if R = 0 then MvPolynomial.C c else 0 := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, milnorPolyOp_one]
  split_ifs <;> simp

/-- Degree-$0$ polynomial Milnor operation is the identity on variables:
$\mathrm{St}^{\emptyset, 0}(X_k) = X_k$. -/
theorem milnorPolyOp_zero_X (k : ι) :
    milnorPolyOp p 0 (MvPolynomial.X k) = MvPolynomial.X k := by
  rw [milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p (N := 0) (by simp), totalMilnorPolyTrunc_X]
  simp [MvPolynomial.coeff_C]

/-- Elementary Milnor operation on variables:
$\mathrm{St}^{\emptyset, \Delta_i}(X_k) = X_k^{p^i}$. -/
@[simp] theorem milnorPolyOp_single_X (i : ℕ+) (k : ι) :
    milnorPolyOp p (Finsupp.single i 1) (MvPolynomial.X k) = MvPolynomial.X k ^ (p ^ (i : ℕ)) := by
  have hN : ∀ j ∈ (Finsupp.single i 1 : ℕ+ →₀ ℕ).support, (j : ℕ) ≤ i := fun j hj ↦ by
    have := Finsupp.support_single_subset hj
    rw [Finset.mem_singleton] at this; subst this; exact le_rfl
  rw [milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hN, totalMilnorPolyTrunc_X,
    ← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), zero_add,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
  have hi_mem : (i : ℕ) - 1 ∈ Finset.range (i : ℕ) :=
    Finset.mem_range.mpr (Nat.sub_lt i.pos one_pos)
  rw [Finset.sum_eq_single ((i : ℕ) - 1)]
  · have hpi : Nat.succPNat ((i : ℕ) - 1) = i := Subtype.ext (Nat.sub_add_cancel i.pos)
    rw [hpi, Nat.sub_add_cancel i.pos, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro m _ hm
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hinj := Finsupp.single_left_injective (one_ne_zero : (1 : ℕ) ≠ 0) heq
    have hval : (i : ℕ) = m + 1 := congrArg PNat.val hinj
    have := i.pos
    exact False.elim (hm (by omega))
  · intro hnot; exact False.elim (hnot hi_mem)

/-- Vanishing of $\mathrm{St}^{\emptyset, R}(X_k)$ outside $R = 0$ and $R = \Delta_i$. -/
theorem milnorPolyOp_X_of_ne {R : ℕ+ →₀ ℕ} (h0 : R ≠ 0) (h1 : ∀ i : ℕ+, R ≠ Finsupp.single i 1)
    (k : ι) : milnorPolyOp p R (MvPolynomial.X k) = 0 := by
  rw [milnorPolyOp_def, totalMilnorPolyTrunc_X, ← MvPolynomial.lcoeff_apply, map_add,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C, ite_eq_right h0, zero_add,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
  intro heq
  exact False.elim (h1 (Nat.succPNat m) heq)

/-- Pure-polynomial Cartan formula:
$\mathrm{St}^{\emptyset, R}(fg) = \sum_{R_1 + R_2 = R}
\mathrm{St}^{\emptyset, R_1}(f) \mathrm{St}^{\emptyset, R_2}(g)$. -/
theorem milnorPolyOp_mul (R : ℕ+ →₀ ℕ) (f g : MvPolynomial ι (ZMod p)) :
    milnorPolyOp p R (f * g) =
      ∑ x ∈ Finset.antidiagonal R, milnorPolyOp p x.1 f * milnorPolyOp p x.2 g := by
  set N := R.support.sup PNat.val
  have hNR : ∀ i ∈ R.support, (i : ℕ) ≤ N := fun i hi ↦ Finset.le_sup hi
  rw [milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hNR, map_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxsum : x.1 + x.2 = R := Finset.mem_antidiagonal.mp hx
  have hx1 : ∀ i ∈ x.1.support, (i : ℕ) ≤ N := fun i hi ↦ by
    apply hNR
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [← hxsum, FunLike.coe_add, Pi.add_apply]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hi) _)
  have hx2 : ∀ i ∈ x.2.support, (i : ℕ) ≤ N := fun i hi ↦ by
    apply hNR
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [← hxsum, FunLike.coe_add, Pi.add_apply]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hi))
  rw [milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hx1,
    milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hx2]

/-- The degree-$0$ operation $\mathrm{St}^{\emptyset, 0}$ is the identity on all polynomials. -/
@[simp] theorem milnorPolyOp_zero_apply (f : MvPolynomial ι (ZMod p)) :
    milnorPolyOp p 0 f = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [milnorPolyOp_C]
  | add f g ihf ihg => rw [map_add, ihf, ihg]
  | mul_X f k ihf =>
    rw [milnorPolyOp_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, ihf,
      milnorPolyOp_zero_X]

private lemma milnorPolyOp_monomial_vanish {p : ℕ} {ι : Type*} (s : ι →₀ ℕ) (R : ℕ+ →₀ ℕ)
    (hdeg : (s.sum fun _ c ↦ c) < R.sum fun _ c ↦ c) :
    milnorPolyOp p R (MvPolynomial.monomial s (1 : ZMod p)) = 0 := by
  classical
  have hind : ∀ (t : Finset ι) (u : ι →₀ ℕ), (∀ k ∈ u.support, k ∈ t) →
      ∀ R : ℕ+ →₀ ℕ, (u.sum fun _ c ↦ c) < R.sum (fun _ c ↦ c) →
        milnorPolyOp p R (MvPolynomial.monomial u (1 : ZMod p)) = 0 := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · intro u hu R hlt
      have hu0 : u = 0 := Finsupp.ext fun k ↦ by
        by_contra h
        exact absurd (hu k (Finsupp.mem_support_iff.mpr h)) (Finset.notMem_empty k)
      subst hu0
      rw [Finsupp.sum_zero_index] at hlt
      have hR0 : R ≠ 0 := by intro h0; rw [h0, Finsupp.sum_zero_index] at hlt; omega
      rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, milnorPolyOp_one, ite_eq_right hR0]
    · intro a t ha ih u hu R hlt
      have hsplit : MvPolynomial.monomial u (1 : ZMod p) =
          MvPolynomial.monomial (u.erase a) (1 : ZMod p) * MvPolynomial.X a ^ u a := by
        rw [← MvPolynomial.monomial_add_single, add_comm, Finsupp.single_add_erase]
      have hpow : ∀ (m : ℕ) (R' : ℕ+ →₀ ℕ), m < R'.sum (fun _ c ↦ c) →
          milnorPolyOp p R' (MvPolynomial.X a ^ m) = 0 := by
        intro m
        induction m with
        | zero =>
          intro R' hR'
          have hR0 : R' ≠ 0 := by intro h0; rw [h0, Finsupp.sum_zero_index] at hR'; omega
          rw [pow_zero, milnorPolyOp_one, ite_eq_right hR0]
        | succ m ihm =>
          intro R' hR'
          rw [pow_succ, milnorPolyOp_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx_sum : x.1.sum (fun _ c ↦ c) + x.2.sum (fun _ c ↦ c) =
              R'.sum (fun _ c ↦ c) := by
            rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finset.mem_antidiagonal.mp hx]
          by_cases hx2 : x.2.sum (fun _ c ↦ c) ≤ 1
          · have hx1 : m < x.1.sum (fun _ c ↦ c) := by omega
            rw [ihm x.1 hx1, zero_mul]
          · have hx2_gt : 1 < x.2.sum (fun _ c ↦ c) := by omega
            have hx2_ne0 : x.2 ≠ 0 := by
              intro h0; rw [h0, Finsupp.sum_zero_index] at hx2_gt; omega
            have hx2_not1 : ∀ i : ℕ+, x.2 ≠ Finsupp.single i 1 := by
              rintro i hi; rw [hi, Finsupp.sum_single_index (by simp)] at hx2_gt; omega
            rw [milnorPolyOp_X_of_ne p hx2_ne0 hx2_not1, mul_zero]
      rw [hsplit, milnorPolyOp_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_sum : x.1.sum (fun _ c ↦ c) + x.2.sum (fun _ c ↦ c) =
          R.sum (fun _ c ↦ c) := by
        rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finset.mem_antidiagonal.mp hx]
      have hu_sum : u.sum (fun _ c ↦ c) = (u.erase a).sum (fun _ c ↦ c) + u a := by
        conv_lhs =>
          rw [← Finsupp.single_add_erase a u, add_comm,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index (by simp)]
      have hsup : ∀ k ∈ (u.erase a).support, k ∈ t := fun k hk ↦ by
        rw [Finsupp.support_erase] at hk
        rcases Finset.mem_insert.mp (hu k (Finset.mem_of_mem_erase hk)) with rfl | hkt
        · exact False.elim (Finset.notMem_erase _ _ hk)
        · exact hkt
      by_cases h1 : (u.erase a).sum (fun _ c ↦ c) < x.1.sum (fun _ c ↦ c)
      · rw [ih (u.erase a) hsup x.1 h1, zero_mul]
      · have h2 : u a < x.2.sum (fun _ c ↦ c) := by omega
        rw [hpow (u a) x.2 h2, mul_zero]
  exact hind s.support s (fun _ h ↦ h) R hdeg

/-- **Stability on polynomials**: if $\sum_{i \ge 1} r_i > \deg_{\mathrm{tot}}(f)$, then
$\mathrm{St}^{\emptyset, R}(f) = 0$. -/
theorem milnorPolyOp_eq_zero_of_totalDegree_lt {R : ℕ+ →₀ ℕ} {f : MvPolynomial ι (ZMod p)}
    (hdeg : f.totalDegree < R.sum fun _ c ↦ c) : milnorPolyOp p R f = 0 := by
  classical
  have hf_sum : f = f.support.sum fun s ↦ f.coeff s • MvPolynomial.monomial s 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hf_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [map_smul, milnorPolyOp_monomial_vanish s R
    (lt_of_le_of_lt (MvPolynomial.le_totalDegree hs) hdeg), smul_zero]

/-- Homogeneity degree shift of $\mathrm{St}^{\emptyset, R}$: if $f$ is homogeneous of degree $d$
with $\sum_{i \ge 1} r_i \le d$, then $\mathrm{St}^{\emptyset, R}(f)$ is homogeneous of degree
$d - \sum_{i \ge 1} r_i + \sum_{i \ge 1} r_i p^i$. -/
theorem milnorPolyOp_isHomogeneous {R : ℕ+ →₀ ℕ} {f : MvPolynomial ι (ZMod p)} {d : ℕ}
    (hf : f.IsHomogeneous d) (hle : (R.sum fun _ c ↦ c) ≤ d) :
    (milnorPolyOp p R f).IsHomogeneous
      (d - (R.sum fun _ c ↦ c) + R.sum fun i c ↦ c * p ^ (i : ℕ)) := by
  classical
  have hmono : ∀ s : ι →₀ ℕ, (s.sum fun _ c ↦ c) = d →
      (milnorPolyOp p R (MvPolynomial.monomial s (1 : ZMod p))).IsHomogeneous
        (d - (R.sum fun _ c ↦ c) + R.sum fun i c ↦ c * p ^ (i : ℕ)) := by
    have hind : ∀ (t : Finset ι) (u : ι →₀ ℕ), (∀ k ∈ u.support, k ∈ t) →
        ∀ (R' : ℕ+ →₀ ℕ), (R'.sum fun _ c ↦ c) ≤ (u.sum fun _ c ↦ c) →
          (milnorPolyOp p R' (MvPolynomial.monomial u (1 : ZMod p))).IsHomogeneous
            ((u.sum fun _ c ↦ c) - (R'.sum fun _ c ↦ c) +
              R'.sum fun i c ↦ c * p ^ (i : ℕ)) := by
      intro t
      refine Finset.induction_on t ?_ ?_
      · intro u hu R' hR'
        have hu0 : u = 0 := Finsupp.ext fun k ↦ by
          by_contra h
          exact absurd (hu k (Finsupp.mem_support_iff.mpr h)) (Finset.notMem_empty k)
        subst hu0
        rw [Finsupp.sum_zero_index] at hR' ⊢
        have hR0 : R' = 0 := Finsupp.ext fun i ↦ by
          by_contra hne
          have hpos : 0 < R'.sum fun _ c ↦ c :=
            Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
              ⟨i, Finsupp.mem_support_iff.mpr hne, Nat.pos_of_ne_zero hne⟩
          omega
        subst hR0
        simp only [MvPolynomial.monomial_zero', MvPolynomial.C_1, milnorPolyOp_one, ite_true,
          Finsupp.sum_zero_index, Nat.sub_zero, add_zero]
        exact MvPolynomial.isHomogeneous_one _ _
      · intro a t ha ih u hu R' hR'
        have hsplit : MvPolynomial.monomial u (1 : ZMod p) =
            MvPolynomial.monomial (u.erase a) (1 : ZMod p) * MvPolynomial.X a ^ u a := by
          rw [← MvPolynomial.monomial_add_single, add_comm, Finsupp.single_add_erase]
        have hpow_hom : ∀ (m : ℕ) (R'' : ℕ+ →₀ ℕ), (R''.sum fun _ c ↦ c) ≤ m →
            (milnorPolyOp p R'' (MvPolynomial.X a ^ m)).IsHomogeneous
              (m - (R''.sum fun _ c ↦ c) + R''.sum fun i c ↦ c * p ^ (i : ℕ)) := by
          intro m
          induction m with
          | zero =>
            intro R'' hR''
            have hR0 : R'' = 0 := Finsupp.ext fun i ↦ by
              by_contra hne
              have hpos : 0 < R''.sum fun _ c ↦ c :=
                Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                  ⟨i, Finsupp.mem_support_iff.mpr hne, Nat.pos_of_ne_zero hne⟩
              omega
            subst hR0
            simp only [pow_zero, milnorPolyOp_one, ite_true, Finsupp.sum_zero_index,
              Nat.sub_zero, add_zero]
            exact MvPolynomial.isHomogeneous_one _ _
          | succ m ihm =>
            intro R'' hR''
            rw [pow_succ, milnorPolyOp_mul]
            refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx ↦ ?_
            have hx_sum : x.1 + x.2 = R'' := Finset.mem_antidiagonal.mp hx
            have hs_sum : x.1.sum (fun _ c ↦ c) + x.2.sum (fun _ c ↦ c) =
                R''.sum (fun _ c ↦ c) := by
              rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx_sum]
            have hwt_sum : x.1.sum (fun i c ↦ c * p ^ (i : ℕ)) +
                x.2.sum (fun i c ↦ c * p ^ (i : ℕ)) =
                R''.sum (fun i c ↦ c * p ^ (i : ℕ)) := by
              rw [← Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), hx_sum]
            by_cases hx2_gt : 1 < x.2.sum (fun _ c ↦ c)
            · have hx2_ne0 : x.2 ≠ 0 := by
                intro h0; rw [h0, Finsupp.sum_zero_index] at hx2_gt; omega
              have hx2_not1 : ∀ i : ℕ+, x.2 ≠ Finsupp.single i 1 := by
                rintro i hi; rw [hi, Finsupp.sum_single_index (by simp)] at hx2_gt; omega
              rw [milnorPolyOp_X_of_ne p hx2_ne0 hx2_not1, mul_zero]
              exact MvPolynomial.isHomogeneous_zero _ _ _
            · by_cases hx1_gt : m < x.1.sum (fun _ c ↦ c)
              · have hzero := milnorPolyOp_monomial_vanish (p := p) (Finsupp.single a m) x.1
                  (by simpa [Finsupp.sum_single_index] using hx1_gt)
                rw [← MvPolynomial.X_pow_eq_monomial] at hzero
                rw [hzero, zero_mul]
                exact MvPolynomial.isHomogeneous_zero _ _ _
              · have hx2_le : x.2.sum (fun _ c ↦ c) ≤ 1 := by omega
                have hx1_le : x.1.sum (fun _ c ↦ c) ≤ m := by omega
                have hdeg_eq :
                    (m - x.1.sum (fun _ c ↦ c) + x.1.sum fun i c ↦ c * p ^ (i : ℕ)) +
                      (if x.2 = 0 then 1 else x.2.sum fun i c ↦ c * p ^ (i : ℕ)) =
                    (m + 1) - R''.sum (fun _ c ↦ c) + R''.sum fun i c ↦ c * p ^ (i : ℕ) := by
                  by_cases h0 : x.2 = 0
                  · rw [h0] at hs_sum hwt_sum ⊢
                    simp only [ite_true, Finsupp.sum_zero_index, add_zero] at hs_sum hwt_sum ⊢
                    omega
                  · have hx2_pos : 0 < x.2.sum (fun _ c ↦ c) := by
                      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h0
                      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
                        ⟨i, hi, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
                    have hx2_eq1 : x.2.sum (fun _ c ↦ c) = 1 := by omega
                    rw [ite_eq_right h0]; omega
                rw [← hdeg_eq]
                refine MvPolynomial.IsHomogeneous.mul (ihm x.1 hx1_le) ?_
                by_cases h0 : x.2 = 0
                · rw [h0]; simp only [ite_true, milnorPolyOp_zero_X]
                  exact MvPolynomial.isHomogeneous_X _ _
                · rw [ite_eq_right h0]
                  by_cases h1 : ∃ i : ℕ+, x.2 = Finsupp.single i 1
                  · rcases h1 with ⟨i, hi⟩
                    rw [hi, milnorPolyOp_single_X, Finsupp.sum_single_index (by simp), one_mul]
                    simpa using (MvPolynomial.isHomogeneous_X (ZMod p) a).pow (p ^ (i : ℕ))
                  · push Not at h1
                    rw [milnorPolyOp_X_of_ne p h0 h1]
                    exact MvPolynomial.isHomogeneous_zero _ _ _
        rw [hsplit, milnorPolyOp_mul]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx ↦ ?_
        have hx_sum : x.1 + x.2 = R' := Finset.mem_antidiagonal.mp hx
        have hs_sum : x.1.sum (fun _ c ↦ c) + x.2.sum (fun _ c ↦ c) =
            R'.sum (fun _ c ↦ c) := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hx_sum]
        have hwt_sum : x.1.sum (fun i c ↦ c * p ^ (i : ℕ)) +
            x.2.sum (fun i c ↦ c * p ^ (i : ℕ)) =
            R'.sum (fun i c ↦ c * p ^ (i : ℕ)) := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), hx_sum]
        have hu_sum : u.sum (fun _ c ↦ c) = (u.erase a).sum (fun _ c ↦ c) + u a := by
          conv_lhs =>
            rw [← Finsupp.single_add_erase a u, add_comm,
              Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index (by simp)]
        have hsup : ∀ k ∈ (u.erase a).support, k ∈ t := fun k hk ↦ by
          rw [Finsupp.support_erase] at hk
          rcases Finset.mem_insert.mp (hu k (Finset.mem_of_mem_erase hk)) with rfl | hkt
          · exact False.elim (Finset.notMem_erase _ _ hk)
          · exact hkt
        by_cases h1 : (u.erase a).sum (fun _ c ↦ c) < x.1.sum (fun _ c ↦ c)
        · rw [milnorPolyOp_monomial_vanish (u.erase a) x.1 h1, zero_mul]
          exact MvPolynomial.isHomogeneous_zero _ _ _
        · by_cases h2 : u a < x.2.sum (fun _ c ↦ c)
          · have hzero := milnorPolyOp_monomial_vanish (p := p) (Finsupp.single a (u a)) x.2
              (by simpa [Finsupp.sum_single_index] using h2)
            rw [← MvPolynomial.X_pow_eq_monomial] at hzero
            rw [hzero, mul_zero]
            exact MvPolynomial.isHomogeneous_zero _ _ _
          · have h1le : x.1.sum (fun _ c ↦ c) ≤ (u.erase a).sum (fun _ c ↦ c) := by omega
            have h2le : x.2.sum (fun _ c ↦ c) ≤ u a := by omega
            have hdeg_eq :
                ((u.erase a).sum (fun _ c ↦ c) - x.1.sum (fun _ c ↦ c) +
                    x.1.sum fun i c ↦ c * p ^ (i : ℕ)) +
                  (u a - x.2.sum (fun _ c ↦ c) + x.2.sum fun i c ↦ c * p ^ (i : ℕ)) =
                  u.sum (fun _ c ↦ c) - R'.sum (fun _ c ↦ c) +
                    R'.sum fun i c ↦ c * p ^ (i : ℕ) := by omega
            rw [← hdeg_eq]
            exact MvPolynomial.IsHomogeneous.mul (ih (u.erase a) hsup x.1 h1le)
              (hpow_hom (u a) x.2 h2le)
    intro s hs
    simpa [hs] using hind s.support s (fun _ h ↦ h) R (hs.symm ▸ hle)
  have hf_sum : f = f.support.sum fun s ↦ f.coeff s • MvPolynomial.monomial s 1 := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hf_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [map_smul, MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hsdeg : Finsupp.weight (1 : ι → ℕ) s = d := hf (MvPolynomial.mem_support_iff.mp hs)
  have hwt : (s.sum fun _ c ↦ c) = d := by
    simpa [Finsupp.weight_apply] using hsdeg
  exact hmono s hwt

end PolynomialMilnorAction

/-! ### 2. Prime Frobenius Powers and $\mathrm{GL}_n(\mathbb{F}_p)$-Equivariance -/

section PrimeEquivariance

variable (p : ℕ) [Fact p.Prime] {ι : Type*}

private lemma frobenius_pow_zmod_alg_apply {A : Type*} [CommRing A] [Algebra (ZMod p) A]
    (e : ℕ) (x : A) :
    (FiniteField.frobeniusAlgHom (ZMod p) A ^ e) x = x ^ (p ^ e) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]

/-- In prime characteristic $p$, the truncated coaction commutes with Frobenius powers:
$\Psi_N(X_k^{p^e}) = X_k^{p^e} + \sum_{i=1}^N X_k^{p^{i+e}} \xi_i^{p^e}$. -/
theorem totalMilnorPolyTrunc_X_pow_prime_pow (N e : ℕ) (k : ι) :
    totalMilnorPolyTrunc p N (MvPolynomial.X k ^ (p ^ e)) =
      MvPolynomial.C (MvPolynomial.X k ^ (p ^ e)) +
        ∑ i ∈ Finset.range N,
          MvPolynomial.C (MvPolynomial.X k ^ (p ^ (i + 1 + e))) *
            MvPolynomial.X (Nat.succPNat i) ^ (p ^ e) := by
  rw [map_pow, totalMilnorPolyTrunc_X,
    ← frobenius_pow_zmod_alg_apply p (A := MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) e
      (MvPolynomial.C (MvPolynomial.X k) +
        ∑ i ∈ Finset.range N,
          MvPolynomial.C (MvPolynomial.X k ^ (p ^ (i + 1))) * MvPolynomial.X (Nat.succPNat i)),
    map_add, map_sum,
    frobenius_pow_zmod_alg_apply p (A := MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) e,
    ← MvPolynomial.C_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul,
    frobenius_pow_zmod_alg_apply p (A := MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) e,
    frobenius_pow_zmod_alg_apply p (A := MvPolynomial ℕ+ (MvPolynomial ι (ZMod p))) e,
    ← MvPolynomial.C_pow, ← pow_mul, ← pow_add]

/-- Action of $\mathrm{St}^{\emptyset, p^e \Delta_i}$ on $X_k^{p^e}$ over $\mathbb{F}_p$:
$\mathrm{St}^{\emptyset, p^e \Delta_i}(X_k^{p^e}) = X_k^{p^{i+e}}$. -/
@[simp] theorem milnorPolyOp_single_X_pow_prime_pow (i : ℕ+) (e : ℕ) (k : ι) :
    milnorPolyOp p (Finsupp.single i (p ^ e)) (MvPolynomial.X k ^ (p ^ e)) =
      MvPolynomial.X k ^ (p ^ ((i : ℕ) + e)) := by
  have hN : ∀ j ∈ (Finsupp.single i (p ^ e) : ℕ+ →₀ ℕ).support, (j : ℕ) ≤ i := fun j hj ↦ by
    have := Finsupp.support_single_subset hj
    rw [Finset.mem_singleton] at this; subst this; exact le_rfl
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  rw [milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hN, totalMilnorPolyTrunc_X_pow_prime_pow,
    ← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.mpr hpe_ne), zero_add,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
  have hi_mem : (i : ℕ) - 1 ∈ Finset.range (i : ℕ) :=
    Finset.mem_range.mpr (Nat.sub_lt i.pos one_pos)
  rw [Finset.sum_eq_single ((i : ℕ) - 1)]
  · have hpi : Nat.succPNat ((i : ℕ) - 1) = i := Subtype.ext (Nat.sub_add_cancel i.pos)
    rw [hpi, Nat.sub_add_cancel i.pos, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro m _ hm
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    have hne : Finsupp.single i (p ^ e) ≠ Finsupp.single (Nat.succPNat m) (p ^ e) := by
      intro heq
      have hinj := Finsupp.single_left_injective hpe_ne heq
      have hval : (i : ℕ) = m + 1 := congrArg PNat.val hinj
      have := i.pos
      exact hm (by omega)
    rw [ite_eq_right hne, mul_zero]
  · intro hnot; exact False.elim (hnot hi_mem)

/-- Vanishing of $\mathrm{St}^{\emptyset, R}(X_k^{p^e})$ outside $R = 0$ and
$R = p^e \Delta_i$. -/
theorem milnorPolyOp_X_pow_prime_pow_of_ne {R : ℕ+ →₀ ℕ} {e : ℕ} (h0 : R ≠ 0)
    (h1 : ∀ i : ℕ+, R ≠ Finsupp.single i (p ^ e)) (k : ι) :
    milnorPolyOp p R (MvPolynomial.X k ^ (p ^ e)) = 0 := by
  set N := R.support.sup PNat.val
  have hNR : ∀ i ∈ R.support, (i : ℕ) ≤ N := fun i hi ↦ Finset.le_sup hi
  rw [milnorPolyOp_eq_coeff_totalMilnorPolyTrunc p hNR, totalMilnorPolyTrunc_X_pow_prime_pow,
    ← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C,
    ite_eq_right h0, zero_add, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
  rw [ite_eq_right (h1 (Nat.succPNat m)), mul_zero]

private lemma totalMilnorPolyTrunc_generalLinear_smul {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (N : ℕ) (f : MvPolynomial (Fin n) (ZMod p)) :
    totalMilnorPolyTrunc p N (σ • f) =
      MvPolynomial.mapAlgHom (MvPolynomial.generalLinearAlgHom σ) (totalMilnorPolyTrunc p N f) := by
  rw [MvPolynomial.generalLinearGroup_smul_def]
  change ((totalMilnorPolyTrunc p N).comp (MvPolynomial.generalLinearAlgHom σ)) f =
    ((MvPolynomial.mapAlgHom (MvPolynomial.generalLinearAlgHom σ)).comp
      (totalMilnorPolyTrunc p N)) f
  refine AlgHom.congr_fun ?_ f
  apply MvPolynomial.algHom_ext; intro j
  rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.generalLinearAlgHom_X, map_sum,
    totalMilnorPolyTrunc_X, MvPolynomial.mapAlgHom_apply, map_add, MvPolynomial.map_C, map_sum]
  have hlhs_sum :
      (∑ x : Fin n,
        totalMilnorPolyTrunc p N
          ((σ : Matrix (Fin n) (Fin n) (ZMod p)) x j • (MvPolynomial.X x))) =
        ∑ x : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) x j •
          (MvPolynomial.C (MvPolynomial.X x) +
            ∑ i ∈ Finset.range N,
              MvPolynomial.C (MvPolynomial.X x ^ (p ^ (i + 1))) *
                MvPolynomial.X (Nat.succPNat i)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, totalMilnorPolyTrunc_X]
  rw [hlhs_sum]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [RingHom.coe_coe]
    rw [MvPolynomial.generalLinearAlgHom_X, MvPolynomial.C_eq_algebraMap, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← MvPolynomial.C_eq_algebraMap, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (MvPolynomial ℕ+ (MvPolynomial (Fin n) (ZMod p))),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul]
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
    simp only [RingHom.coe_coe]
    have hpow : (MvPolynomial.generalLinearAlgHom σ (MvPolynomial.X j)) ^ (p ^ (i + 1)) =
        ∑ k : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) k j •
          (MvPolynomial.X k : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (i + 1)) := by
      rw [← frobenius_pow_zmod_alg_apply p (i + 1), MvPolynomial.generalLinearAlgHom_X, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, frobenius_pow_zmod_alg_apply]
    rw [map_pow, hpow, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial (Fin n) (ZMod p))
        (MvPolynomial ℕ+ (MvPolynomial (Fin n) (ZMod p))),
      MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul, mul_assoc]

/-- The pure-polynomial Milnor operations $\mathrm{St}^{\emptyset, R}$ commute with the linear
substitution action of $\mathrm{GL}_n(\mathbb{F}_p)$. -/
theorem generalLinearGroup_smul_milnorPolyOp {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (R : ℕ+ →₀ ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    σ • milnorPolyOp p R f = milnorPolyOp p R (σ • f) := by
  rw [milnorPolyOp_def, milnorPolyOp_def, totalMilnorPolyTrunc_generalLinear_smul,
    MvPolynomial.mapAlgHom_apply, MvPolynomial.coeff_map, MvPolynomial.generalLinearGroup_smul_def]
  rfl

/-- The pure-polynomial Milnor operations $\mathrm{St}^{\emptyset, R}$ commute with the linear
substitution action of $\mathrm{SL}_n(\mathbb{F}_p)$. -/
theorem specialLinearGroup_smul_milnorPolyOp {n : ℕ}
    (σ : Matrix.SpecialLinearGroup (Fin n) (ZMod p)) (R : ℕ+ →₀ ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    σ • milnorPolyOp p R f = milnorPolyOp p R (σ • f) :=
  generalLinearGroup_smul_milnorPolyOp p (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) R f

/-- The $\mathrm{GL}_n(\mathbb{F}_p)$-invariant subalgebra is stable under
$\mathrm{St}^{\emptyset, R}$. -/
theorem milnorPolyOp_mem_generalLinear_fixedPoints {n : ℕ} (R : ℕ+ →₀ ℕ)
    {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    milnorPolyOp p R f ∈ FixedPoints.subalgebra (ZMod p)
      (MvPolynomial (Fin n) (ZMod p)) (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := fun σ ↦ by
  rw [generalLinearGroup_smul_milnorPolyOp, hf σ]

/-- The $\mathrm{SL}_n(\mathbb{F}_p)$-invariant subalgebra is stable under
$\mathrm{St}^{\emptyset, R}$. -/
theorem milnorPolyOp_mem_specialLinear_fixedPoints {n : ℕ} (R : ℕ+ →₀ ℕ)
    {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ FixedPoints.subalgebra (ZMod p) (MvPolynomial (Fin n) (ZMod p))
      (Matrix.SpecialLinearGroup (Fin n) (ZMod p))) :
    milnorPolyOp p R f ∈ FixedPoints.subalgebra (ZMod p)
      (MvPolynomial (Fin n) (ZMod p)) (Matrix.SpecialLinearGroup (Fin n) (ZMod p)) := fun σ ↦ by
  rw [specialLinearGroup_smul_milnorPolyOp, hf σ]

end PrimeEquivariance

end AlgebraicTopology
end
