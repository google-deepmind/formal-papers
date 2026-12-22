/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.Computability.Circuit.StraightLineProgram

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Strassen Homogenization and Sparse/Dense Bounds for Straight-Line Programs

This module establishes two classical upper-bound constructions in algebraic circuit complexity
for division-free straight-line programs over an arbitrary commutative ring `K` in `n` variables:

1. **Strassen / Krick–Pardo Homogenization**: every straight-line program `γ` of length `L` in
   `n ≥ 1` variables can be transformed into a straight-line program `γ'` of length at most
   `(Δ + 1)^2 * (L + 1)` that simultaneously computes the homogeneous components
   `MvPolynomial.homogeneousComponent d (γ.polyNodes k)` for every node `k` of `γ` and every
   degree `0 ≤ d ≤ Δ`. In particular, if `γ` computes a polynomial `f` (or a family `F`), then
   `γ'` computes all homogeneous components of `f` (or `F`) of degree at most `Δ`.
2. **Sparse and Dense Upper Bounds**:
   - The finite set `Computability.monomialsOfDegLe n d` of all exponent vectors in `Fin n →₀ ℕ`
     of total degree at most `d`, together with its cardinality `Nat.choose (n + d) n` and
     support inclusion for polynomials of total degree at most `d`.
   - The sparse straight-line program bound: every nonzero polynomial `h` in `n ≥ 1` variables of
     total degree at most `d` is computed by a straight-line program of length at most
     `2 * h.support.card * (d + 1)` (and any polynomial `h`, possibly zero, by length at most
     `h.support.card * (d + 1) + 1`).
   - The dense monomial-tree straight-line program bound: every polynomial `h` in `n ≥ 1` variables
     of total degree at most `d` is computed by a straight-line program of length at most
     `3 * Nat.choose (n + d) n`.

All results are proved under standard Lean axioms.

## Main definitions

- `Computability.monomialsOfDegLe`: the finite set of exponent vectors in `Fin n →₀ ℕ` of total
  degree at most `d`.

## Main results

- `Computability.StraightLineProgram.exists_slp_homogeneousComponents_of_nodes`,
  `Computability.StraightLineProgram.exists_slp_homogeneousComponents`,
  `Computability.StraightLineProgram.exists_slp_homogeneousComponents_family`: Strassen /
  Krick–Pardo homogenization for all nodes, a single polynomial, and a polynomial family.
- `Computability.monomialsOfDegLe_def`, `Computability.mem_monomialsOfDegLe`,
  `Computability.monomialsOfDegLe_zero`, `Computability.monomialsOfDegLe_succ`,
  `Computability.disjoint_monomialsOfDegLe_finsuppAntidiag_succ`,
  `Computability.card_monomialsOfDegLe`, `Computability.support_subset_monomialsOfDegLe`:
  membership, level decomposition, cardinality `Nat.choose (n + d) n`, and support inclusion for
  bounded-degree exponent vectors.
- `Computability.StraightLineProgram.exists_extend_monomial_of_degree_eq_succ`,
  `Computability.StraightLineProgram.exists_slp_monomial_of_ne_zero`,
  `Computability.StraightLineProgram.exists_slp_zero`,
  `Computability.StraightLineProgram.exists_slp_monomial`,
  `Computability.StraightLineProgram.exists_extend_add_monomial`,
  `Computability.StraightLineProgram.exists_extend_sum_monomials`,
  `Computability.StraightLineProgram.exists_slp_sparse_add_one`,
  `Computability.StraightLineProgram.exists_slp_sparse_bound`: sparse monomial-by-monomial
  straight-line program upper bounds.
- `Computability.StraightLineProgram.exists_extend_homogeneous_slice`,
  `Computability.StraightLineProgram.exists_slp_monomialsOfDegLe`,
  `Computability.StraightLineProgram.exists_slp_length_le_three_mul_choose`: dense monomial-tree
  straight-line program upper bound `3 * Nat.choose (n + d) n`.

## References

- V. Strassen, *Vermeidung von Divisionen*, Journal für die reine und angewandte Mathematik 264
  (1973), 184–202, doi:10.1515/crll.1973.264.184.
- T. Krick and L. M. Pardo, *A computational method for diophantine approximation*, in
  *Algorithms in Algebraic Geometry and Applications*, Progress in Mathematics 143, Birkhäuser,
  1996, Zbl 0878.11043.
- M. Giusti, J. Heintz, J. E. Morais, J. Morgenstern, and L. M. Pardo, *Straight-line programs in
  geometric elimination theory*, Journal of Pure and Applied Algebra 124 (1998), 101–146,
  doi:10.1016/s0022-4049(96)00099-0.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften 315, Springer, 1997, ISBN 3-540-60582-7.
- X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science, Now Publishers, 2010,
  doi:10.1561/9781601984814.
* Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial
  Rings*, arXiv:2504.21708 (2025) (source licensed under CC BY 4.0).

## Tags

straight-line program, algebraic circuit, homogenization, Strassen, Krick-Pardo, sparse polynomial
-/

public section

namespace Computability

/-! ### Private Combinators for Homogenization -/

/-- Casting the length of a straight-line program preserves `polyNodes` at matching indices. -/
private theorem polyNodes_cast_length {K : Type*} [CommRing K] {n L₁ L₂ : ℕ}
    (hL : L₁ = L₂) (γ : StraightLineProgram K n L₁) (idx : Fin (n + L₂)) :
    (hL ▸ γ).polyNodes idx = γ.polyNodes ⟨idx.val, by omega⟩ := by
  subst hL; rfl

/-- Appends `m` instructions referencing only the `n + M` nodes of `γ`. -/
private def appendInstrs {K : Type*} {n M : ℕ} (γ : StraightLineProgram K n M) :
    {m : ℕ} → (Fin m → SLPInstr K (n + M)) → StraightLineProgram K n (M + m)
  | 0, _ => γ
  | m + 1, f =>
    (appendInstrs γ (fun i ↦ f i.castSucc)).snoc
      ((f (Fin.last m)).mapIdx (fun idx ↦ ⟨idx.val, by omega⟩))

/-- `appendInstrs` preserves the symbolic polynomial of every prior node of `γ`. -/
private theorem appendInstrs_polyNodes_castLE {K : Type*} [CommRing K] {n M : ℕ}
    (γ : StraightLineProgram K n M) {m : ℕ} (f : Fin m → SLPInstr K (n + M))
    (idx : Fin (n + M)) :
    (appendInstrs γ f).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (StraightLineProgram.polyNodes_snoc_castLE
      (appendInstrs γ (fun i ↦ f i.castSucc)) _ ⟨idx.val, by omega⟩).trans
      (ih (fun i ↦ f i.castSucc))

/-- At the `d`-th newly appended node `n + M + d`, `appendInstrs γ f` computes
`(f d).eval γ.polyNodes`. -/
private theorem appendInstrs_polyNodes_new {K : Type*} [CommRing K] {n M : ℕ}
    (γ : StraightLineProgram K n M) {m : ℕ} (f : Fin m → SLPInstr K (n + M)) (d : Fin m) :
    (appendInstrs γ f).polyNodes ⟨n + M + d.val, by omega⟩ = (f d).eval γ.polyNodes := by
  induction m with
  | zero => exact Fin.elim0 d
  | succ m ih =>
    by_cases hd : d.val < m
    · have hcast := StraightLineProgram.polyNodes_snoc_castLE
        (appendInstrs γ (fun i ↦ f i.castSucc))
        ((f (Fin.last m)).mapIdx (fun idx ↦ ⟨idx.val, by omega⟩))
        ⟨n + M + d.val, by omega⟩
      have hd_eq : (⟨d.val, hd⟩ : Fin m).castSucc = d := by ext; rfl
      exact hcast.trans ((ih (fun i ↦ f i.castSucc) ⟨d.val, hd⟩).trans (by rw [hd_eq]))
    · have hd_last : d = Fin.last m := by ext; simp only [Fin.val_last]; omega
      subst hd_last
      have hidx : (⟨n + M + (Fin.last m).val, by omega⟩ : Fin (n + (M + (m + 1)))) =
          StraightLineProgram.lastIdx n (M + m) := by
        ext; simp only [Fin.val_last, StraightLineProgram.lastIdx_def]; omega
      change ((appendInstrs γ (fun i ↦ f i.castSucc)).snoc _).polyNodes _ = _
      rw [hidx, StraightLineProgram.polyNodes_snoc_last, SLPInstr.eval_mapIdx]
      have hfun : (fun idx : Fin (n + M) ↦
          (appendInstrs γ (fun i ↦ f i.castSucc)).polyNodes ⟨idx.val, by omega⟩) =
          γ.polyNodes :=
        funext (appendInstrs_polyNodes_castLE γ (fun i ↦ f i.castSucc))
      rw [hfun]

/-- Computes the nonempty dot product `∑ j : Fin (k + 1), v_{a j} * v_{b j}` using exactly
`2 * k + 1` gates without requiring a zero-node accumulator. -/
private def nonemptyDotProduct {K : Type*} {n M : ℕ} (γ : StraightLineProgram K n M) :
    {k : ℕ} → (a b : Fin (k + 1) → Fin (n + M)) → StraightLineProgram K n (M + (2 * k + 1))
  | 0, a, b =>
    γ.snoc (SLPInstr.binaryOp .mul (a 0) (b 0))
  | k + 1, a, b =>
    let prev := nonemptyDotProduct γ (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let prodStep := prev.snoc (SLPInstr.binaryOp .mul
      ⟨(a (Fin.last (k + 1))).val, by omega⟩ ⟨(b (Fin.last (k + 1))).val, by omega⟩)
    prodStep.snoc (SLPInstr.binaryOp .add
      ⟨(StraightLineProgram.lastIdx n (M + 2 * k)).val, by omega⟩
      (StraightLineProgram.lastIdx n (M + (2 * k + 1))))

/-- `nonemptyDotProduct` preserves the symbolic polynomial of every prior node of `γ`. -/
private theorem nonemptyDotProduct_polyNodes_castLE {K : Type*} [CommRing K] {n M : ℕ}
    (γ : StraightLineProgram K n M) {k : ℕ} (a b : Fin (k + 1) → Fin (n + M))
    (idx : Fin (n + M)) :
    (nonemptyDotProduct γ a b).polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx := by
  induction k with
  | zero => exact γ.polyNodes_snoc_castLE _ idx
  | succ k ih =>
    let prev := nonemptyDotProduct γ (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let prodStep := prev.snoc (SLPInstr.binaryOp .mul
      ⟨(a (Fin.last (k + 1))).val, by omega⟩ ⟨(b (Fin.last (k + 1))).val, by omega⟩)
    have h₁ := prodStep.polyNodes_snoc_castLE
      (SLPInstr.binaryOp .add ⟨(StraightLineProgram.lastIdx n (M + 2 * k)).val, by omega⟩
        (StraightLineProgram.lastIdx n (M + (2 * k + 1)))) ⟨idx.val, by omega⟩
    have h₂ := prev.polyNodes_snoc_castLE
      (SLPInstr.binaryOp .mul ⟨(a (Fin.last (k + 1))).val, by omega⟩
        ⟨(b (Fin.last (k + 1))).val, by omega⟩) ⟨idx.val, by omega⟩
    exact h₁.trans (h₂.trans (ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)))

/-- The final node `lastIdx n (M + 2 * k)` of `nonemptyDotProduct γ a b` computes
`∑ j : Fin (k + 1), γ.polyNodes (a j) * γ.polyNodes (b j)`. -/
private theorem nonemptyDotProduct_polyNodes_last {K : Type*} [CommRing K] {n M : ℕ}
    (γ : StraightLineProgram K n M) {k : ℕ} (a b : Fin (k + 1) → Fin (n + M)) :
    (nonemptyDotProduct γ a b).polyNodes (StraightLineProgram.lastIdx n (M + 2 * k)) =
      ∑ j : Fin (k + 1), γ.polyNodes (a j) * γ.polyNodes (b j) := by
  induction k with
  | zero =>
    change (γ.snoc (SLPInstr.binaryOp .mul (a 0) (b 0))).polyNodes
      (StraightLineProgram.lastIdx n M) = _
    rw [StraightLineProgram.polyNodes_snoc_last]
    simp
  | succ k ih =>
    let prev := nonemptyDotProduct γ (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)
    let prodStep := prev.snoc (SLPInstr.binaryOp .mul
      ⟨(a (Fin.last (k + 1))).val, by omega⟩ ⟨(b (Fin.last (k + 1))).val, by omega⟩)
    have hlast : StraightLineProgram.lastIdx n (M + 2 * (k + 1)) =
        StraightLineProgram.lastIdx n (M + (2 * k + 1) + 1) := by
      ext; simp only [StraightLineProgram.lastIdx_def]; omega
    change (prodStep.snoc _).polyNodes (StraightLineProgram.lastIdx n (M + 2 * (k + 1))) = _
    rw [hlast, StraightLineProgram.polyNodes_snoc_last, SLPInstr.eval_binaryOp, ArithOp.eval_add]
    have hacc : prodStep.polyNodes ⟨(StraightLineProgram.lastIdx n (M + 2 * k)).val, by omega⟩ =
        ∑ j : Fin (k + 1), γ.polyNodes (a j.castSucc) * γ.polyNodes (b j.castSucc) :=
      (prev.polyNodes_snoc_castLE _ (StraightLineProgram.lastIdx n (M + 2 * k))).trans
        (ih (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc))
    have hprod : prodStep.polyNodes (StraightLineProgram.lastIdx n (M + (2 * k + 1))) =
        γ.polyNodes (a (Fin.last (k + 1))) * γ.polyNodes (b (Fin.last (k + 1))) := by
      rw [StraightLineProgram.polyNodes_snoc_last, SLPInstr.eval_binaryOp, ArithOp.eval_mul,
        nonemptyDotProduct_polyNodes_castLE, nonemptyDotProduct_polyNodes_castLE]
    rw [hacc, hprod]
    exact (Fin.sum_univ_castSucc
      (fun j : Fin (k + 2) ↦ γ.polyNodes (a j) * γ.polyNodes (b j))).symm

/-- Appends `r^2` gates computing the degree-`0` through degree-`(r - 1)` Cauchy convolutions of
two node-index tables `pIdx, qIdx : Fin (Δ + 1) → Fin (n + M)`. -/
private theorem exists_appendConvolutions {K : Type*} [CommRing K] {n M Δ : ℕ}
    (γ : StraightLineProgram K n M) (pIdx qIdx : Fin (Δ + 1) → Fin (n + M)) :
    ∀ (r : ℕ) (_ : r ≤ Δ + 1),
      ∃ (γ' : StraightLineProgram K n (M + r ^ 2))
        (outIdx : Fin r → Fin (n + (M + r ^ 2))),
        (∀ idx : Fin (n + M), γ'.polyNodes ⟨idx.val, by omega⟩ = γ.polyNodes idx) ∧
        (∀ d : Fin r,
          γ'.polyNodes (outIdx d) =
            ∑ j : Fin (d.val + 1),
              γ.polyNodes (pIdx ⟨j.val, by omega⟩) *
                γ.polyNodes (qIdx ⟨d.val - j.val, by omega⟩))
  | 0, _ =>
    ⟨γ, Fin.elim0, fun _ ↦ rfl, fun d ↦ Fin.elim0 d⟩
  | r + 1, hr => by
    rcases exists_appendConvolutions γ pIdx qIdx r (by omega) with ⟨γ₁, out₁, hpres₁, hout₁⟩
    let a : Fin (r + 1) → Fin (n + (M + r ^ 2)) := fun j ↦ ⟨(pIdx ⟨j.val, by omega⟩).val, by omega⟩
    let b : Fin (r + 1) → Fin (n + (M + r ^ 2)) :=
      fun j ↦ ⟨(qIdx ⟨r - j.val, by omega⟩).val, by omega⟩
    let γ₂ : StraightLineProgram K n (M + r ^ 2 + (2 * r + 1)) := nonemptyDotProduct γ₁ a b
    have hlen : M + r ^ 2 + (2 * r + 1) = M + (r + 1) ^ 2 := by ring
    let γ' : StraightLineProgram K n (M + (r + 1) ^ 2) := hlen ▸ γ₂
    let outIdx : Fin (r + 1) → Fin (n + (M + (r + 1) ^ 2)) := fun d ↦
      if hd : d.val < r then
        ⟨(out₁ ⟨d.val, hd⟩).val, by have := (out₁ ⟨d.val, hd⟩).isLt; omega⟩
      else ⟨n + (M + r ^ 2 + 2 * r), by omega⟩
    refine ⟨γ', outIdx, ?_, ?_⟩
    · intro idx
      rw [polyNodes_cast_length hlen γ₂ ⟨idx.val, by omega⟩]
      have h1 := nonemptyDotProduct_polyNodes_castLE γ₁ a b ⟨idx.val, by omega⟩
      exact h1.trans (hpres₁ idx)
    · rintro ⟨dv, hdv⟩
      dsimp only [outIdx]
      split_ifs with hd
      · rw [polyNodes_cast_length hlen γ₂
          ⟨(out₁ ⟨dv, hd⟩).val, by have := (out₁ ⟨dv, hd⟩).isLt; omega⟩]
        exact (nonemptyDotProduct_polyNodes_castLE γ₁ a b (out₁ ⟨dv, hd⟩)).trans
          (hout₁ ⟨dv, hd⟩)
      · have hdv_eq : dv = r := by omega
        subst hdv_eq
        rw [polyNodes_cast_length hlen γ₂ ⟨n + (M + dv ^ 2 + 2 * dv), by omega⟩]
        have hlast : (⟨n + (M + dv ^ 2 + 2 * dv), by omega⟩ :
            Fin (n + (M + dv ^ 2 + (2 * dv + 1)))) =
            StraightLineProgram.lastIdx n (M + dv ^ 2 + 2 * dv) := by
          ext; simp [StraightLineProgram.lastIdx_def]
        rw [hlast, nonemptyDotProduct_polyNodes_last]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [a, b]
        rw [hpres₁, hpres₁]

/-! ### Homogeneous Component Algebraic Identities -/

/-- The degree-`d` homogeneous component of `MvPolynomial.X i` is `X i` for `d = 1` and `0`
otherwise. -/
private theorem homogeneousComponent_X {K : Type*} [CommRing K] {n : ℕ} (d : ℕ) (i : Fin n) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.X i : MvPolynomial (Fin n) K) =
      if d = 1 then MvPolynomial.X i else 0 :=
  MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X K i)

/-- The degree-`d` homogeneous component of `MvPolynomial.C a` is `C a` for `d = 0` and `0`
otherwise. -/
private theorem homogeneousComponent_C {K : Type*} [CommRing K] {n : ℕ} (d : ℕ) (a : K) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.C a : MvPolynomial (Fin n) K) =
      if d = 0 then MvPolynomial.C a else 0 :=
  MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin n) a)

/-- The degree-`d` homogeneous component of `f * g` expressed as a `Fin (d + 1)` convolution. -/
private theorem homogeneousComponent_mul_fin {K : Type*} [CommRing K] {n : ℕ}
    (d : ℕ) (f g : MvPolynomial (Fin n) K) :
    MvPolynomial.homogeneousComponent d (f * g) =
      ∑ j : Fin (d + 1),
        MvPolynomial.homogeneousComponent j.val f *
          MvPolynomial.homogeneousComponent (d - j.val) g := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  rw [Finset.sum_comm]
  by_cases hs : s.degree = d
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hdeg : x.1.degree + x.2.degree = d := by
      rw [← map_add Finsupp.degree, Finset.mem_antidiagonal.mp hx, hs]
    have hle : x.1.degree < d + 1 := by omega
    rw [Finset.sum_eq_single ⟨x.1.degree, hle⟩]
    · have h2 : x.2.degree = d - x.1.degree := by omega
      simp [h2]
    · intro j _ hj
      have hjne : x.1.degree ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
      simp [hjne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hdeg : x.1.degree + x.2.degree = s.degree := by
      rw [← map_add Finsupp.degree, Finset.mem_antidiagonal.mp hx]
    split_ifs with h1 h2
    · exfalso; omega
    · simp
    · simp
    · simp

/-! ### Strassen / Krick–Pardo Homogenization Theorem -/

/-- Single-instruction step of Strassen homogenization: given a program `γ'` computing a zero
node and all homogeneous components of degree `≤ Δ` for every node of `prog`, appending at most
`(Δ + 1)^2` instructions computes all homogeneous components of `instr.eval prog.polyNodes` while
preserving all existing nodes of `γ'`. -/
private theorem exists_slp_homogeneousComponents_step {K : Type*} [CommRing K] {n L M : ℕ}
    (Δ : ℕ) (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L))
    (γ' : StraightLineProgram K n M) (zeroIdx : Fin (n + M))
    (compIdx : Fin (n + L) → Fin (Δ + 1) → Fin (n + M))
    (hzero : γ'.polyNodes zeroIdx = 0)
    (hcomp : ∀ (k : Fin (n + L)) (d : Fin (Δ + 1)),
      γ'.polyNodes (compIdx k d) = MvPolynomial.homogeneousComponent d.val (prog.polyNodes k)) :
    ∃ (δ : ℕ) (_ : δ ≤ (Δ + 1) ^ 2) (γ'' : StraightLineProgram K n (M + δ))
      (newComp : Fin (Δ + 1) → Fin (n + (M + δ))),
      (∀ idx : Fin (n + M), γ''.polyNodes ⟨idx.val, by omega⟩ = γ'.polyNodes idx) ∧
      (∀ d : Fin (Δ + 1),
        γ''.polyNodes (newComp d) =
          MvPolynomial.homogeneousComponent d.val (instr.eval prog.polyNodes)) := by
  have h1_le : 1 ≤ (Δ + 1) ^ 2 := Nat.one_le_pow 2 (Δ + 1) (Nat.succ_pos Δ)
  have hlin_le : Δ + 1 ≤ (Δ + 1) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (Δ + 1)
  cases instr with
  | scalarOp op a p =>
    cases op with
    | add =>
      let γ'' := γ'.snoc (SLPInstr.scalarOp .add a (compIdx p ⟨0, by omega⟩))
      let newComp : Fin (Δ + 1) → Fin (n + (M + 1)) := fun d ↦
        if d.val = 0 then StraightLineProgram.lastIdx n M else ⟨(compIdx p d).val, by omega⟩
      refine ⟨1, h1_le, γ'', newComp, fun idx ↦ γ'.polyNodes_snoc_castLE _ idx, ?_⟩
      intro d
      dsimp only [newComp]
      rw [SLPInstr.eval_scalarOp, ArithOp.eval_add]
      change _ = MvPolynomial.homogeneousComponent d.val (MvPolynomial.C a + prog.polyNodes p)
      rw [map_add, homogeneousComponent_C]
      split_ifs with hd
      · rw [StraightLineProgram.polyNodes_snoc_last, SLPInstr.eval_scalarOp, ArithOp.eval_add,
          hcomp p ⟨0, by omega⟩, hd]
        rfl
      · rw [StraightLineProgram.polyNodes_snoc_castLE, hcomp p d, zero_add]
    | sub =>
      let f : Fin (Δ + 1) → SLPInstr K (n + M) := fun d ↦
        if d.val = 0 then SLPInstr.scalarOp .sub a (compIdx p d)
        else SLPInstr.binaryOp .sub zeroIdx (compIdx p d)
      refine ⟨Δ + 1, hlin_le, appendInstrs γ' f,
        fun d ↦ ⟨n + M + d.val, by omega⟩, appendInstrs_polyNodes_castLE γ' f, ?_⟩
      intro d
      rw [appendInstrs_polyNodes_new]
      dsimp only [f]
      rw [SLPInstr.eval_scalarOp, ArithOp.eval_sub]
      change _ = MvPolynomial.homogeneousComponent d.val (MvPolynomial.C a - prog.polyNodes p)
      rw [map_sub, homogeneousComponent_C]
      split_ifs with hd
      · rw [SLPInstr.eval_scalarOp, ArithOp.eval_sub, hcomp p d]
        rfl
      · rw [SLPInstr.eval_binaryOp, ArithOp.eval_sub, hzero, hcomp p d]
    | mul =>
      let f : Fin (Δ + 1) → SLPInstr K (n + M) := fun d ↦
        SLPInstr.scalarOp .mul a (compIdx p d)
      refine ⟨Δ + 1, hlin_le, appendInstrs γ' f,
        fun d ↦ ⟨n + M + d.val, by omega⟩, appendInstrs_polyNodes_castLE γ' f, ?_⟩
      intro d
      rw [appendInstrs_polyNodes_new]
      dsimp only [f]
      rw [SLPInstr.eval_scalarOp, SLPInstr.eval_scalarOp, ArithOp.eval_mul, ArithOp.eval_mul,
        hcomp p d]
      exact (MvPolynomial.homogeneousComponent_C_mul (prog.polyNodes p) d.val a).symm
  | binaryOp op p q =>
    cases op with
    | add =>
      let f : Fin (Δ + 1) → SLPInstr K (n + M) := fun d ↦
        SLPInstr.binaryOp .add (compIdx p d) (compIdx q d)
      refine ⟨Δ + 1, hlin_le, appendInstrs γ' f,
        fun d ↦ ⟨n + M + d.val, by omega⟩, appendInstrs_polyNodes_castLE γ' f, ?_⟩
      intro d
      rw [appendInstrs_polyNodes_new]
      dsimp only [f]
      rw [SLPInstr.eval_binaryOp, SLPInstr.eval_binaryOp, ArithOp.eval_add, ArithOp.eval_add,
        map_add, hcomp p d, hcomp q d]
    | sub =>
      let f : Fin (Δ + 1) → SLPInstr K (n + M) := fun d ↦
        SLPInstr.binaryOp .sub (compIdx p d) (compIdx q d)
      refine ⟨Δ + 1, hlin_le, appendInstrs γ' f,
        fun d ↦ ⟨n + M + d.val, by omega⟩, appendInstrs_polyNodes_castLE γ' f, ?_⟩
      intro d
      rw [appendInstrs_polyNodes_new]
      dsimp only [f]
      rw [SLPInstr.eval_binaryOp, SLPInstr.eval_binaryOp, ArithOp.eval_sub, ArithOp.eval_sub,
        map_sub, hcomp p d, hcomp q d]
    | mul =>
      rcases exists_appendConvolutions γ' (compIdx p) (compIdx q) (Δ + 1) (le_refl _) with
        ⟨γ'', outIdx, hpres, hout⟩
      refine ⟨(Δ + 1) ^ 2, le_refl _, γ'', outIdx, hpres, ?_⟩
      intro d
      rw [hout d, SLPInstr.eval_binaryOp, ArithOp.eval_mul, homogeneousComponent_mul_fin]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcomp p ⟨j.val, by omega⟩, hcomp q ⟨d.val - j.val, by omega⟩]

/-- Strong inductive core of Strassen homogenization, maintaining both a zero node and the
component index table with sharp gate bound `1 + L * (Δ + 1)^2`. -/
private theorem exists_slp_homogeneousComponents_aux {K : Type*} [CommRing K] {n : ℕ}
    (hn : 0 < n) (Δ : ℕ) :
    ∀ {L : ℕ} (γ : StraightLineProgram K n L),
      ∃ (L' : ℕ) (_ : L' ≤ 1 + L * (Δ + 1) ^ 2) (γ' : StraightLineProgram K n L')
        (zeroIdx : Fin (n + L'))
        (compIdx : Fin (n + L) → Fin (Δ + 1) → Fin (n + L')),
        γ'.polyNodes zeroIdx = 0 ∧
        ∀ (k : Fin (n + L)) (d : Fin (Δ + 1)),
          γ'.polyNodes (compIdx k d) =
            MvPolynomial.homogeneousComponent d.val (γ.polyNodes k)
  | 0, .nil => by
    let γ₀ : StraightLineProgram K n 0 := .nil
    let γ' : StraightLineProgram K n 1 := γ₀.appendZero hn
    let zeroIdx : Fin (n + 1) := StraightLineProgram.lastIdx n 0
    let compIdx : Fin (n + 0) → Fin (Δ + 1) → Fin (n + 1) := fun k d ↦
      if d.val = 1 then StraightLineProgram.varIdx 1 ⟨k.val, by omega⟩ else zeroIdx
    refine ⟨1, by simp, γ', zeroIdx, compIdx, γ₀.polyNodes_appendZero_last hn, ?_⟩
    intro k d
    rw [StraightLineProgram.polyNodes_nil, homogeneousComponent_X]
    dsimp only [compIdx]
    split_ifs with hd
    · exact γ'.polyNodes_varIdx ⟨k.val, by omega⟩
    · exact γ₀.polyNodes_appendZero_last hn
  | L + 1, .snoc prog instr => by
    rcases exists_slp_homogeneousComponents_aux hn Δ prog with
      ⟨M, hM, γ', zeroIdx, compIdx, hzero, hcomp⟩
    rcases exists_slp_homogeneousComponents_step Δ prog instr γ' zeroIdx compIdx hzero hcomp with
      ⟨δ, hδ, γ'', newComp, hpres, hnew⟩
    let compIdx' : Fin (n + (L + 1)) → Fin (Δ + 1) → Fin (n + (M + δ)) := fun k d ↦
      if hk : k.val < n + L then ⟨(compIdx ⟨k.val, hk⟩ d).val, by omega⟩
      else newComp d
    have hbound : M + δ ≤ 1 + (L + 1) * (Δ + 1) ^ 2 :=
      calc
        M + δ ≤ (1 + L * (Δ + 1) ^ 2) + (Δ + 1) ^ 2 := Nat.add_le_add hM hδ
        _ = 1 + (L + 1) * (Δ + 1) ^ 2 := by ring
    refine ⟨M + δ, hbound, γ'', ⟨zeroIdx.val, by omega⟩, compIdx',
      (hpres zeroIdx).trans hzero, ?_⟩
    intro k d
    dsimp only [compIdx']
    split_ifs with hk
    · rw [hpres, hcomp ⟨k.val, hk⟩ d]
      exact congrArg (MvPolynomial.homogeneousComponent d.val)
        (prog.polyNodes_snoc_castLE instr ⟨k.val, hk⟩).symm
    · have hk_last : k = StraightLineProgram.lastIdx n L := by
        ext; simp only [StraightLineProgram.lastIdx_def]; omega
      rw [hk_last, StraightLineProgram.polyNodes_snoc_last, hnew d]

/-- **Strassen / Krick–Pardo Homogenization Theorem** (node-level form): every straight-line
program `γ` of length `L` in `n ≥ 1` variables admits a straight-line program `γ'` of length at
most `(Δ + 1)^2 * (L + 1)` computing all homogeneous components of degree `0 ≤ d ≤ Δ` of every
node of `γ`. -/
theorem StraightLineProgram.exists_slp_homogeneousComponents_of_nodes {K : Type*} [CommRing K]
    {n L : ℕ} (hn : 0 < n) (γ : StraightLineProgram K n L) (Δ : ℕ) :
    ∃ (L' : ℕ) (_ : L' ≤ (Δ + 1) ^ 2 * (L + 1)) (γ' : StraightLineProgram K n L')
      (compIdx : Fin (n + L) → Fin (Δ + 1) → Fin (n + L')),
      ∀ (k : Fin (n + L)) (d : Fin (Δ + 1)),
        γ'.polyNodes (compIdx k d) =
          MvPolynomial.homogeneousComponent d.val (γ.polyNodes k) := by
  rcases exists_slp_homogeneousComponents_aux hn Δ γ with
    ⟨L', hL', γ', _, compIdx, _, hcomp⟩
  have h1 : 1 ≤ (Δ + 1) ^ 2 := Nat.one_le_pow 2 (Δ + 1) (Nat.succ_pos Δ)
  have hbound : L' ≤ (Δ + 1) ^ 2 * (L + 1) :=
    calc
      L' ≤ 1 + L * (Δ + 1) ^ 2 := hL'
      _ ≤ (Δ + 1) ^ 2 + L * (Δ + 1) ^ 2 := Nat.add_le_add_right h1 _
      _ = (Δ + 1) ^ 2 * (L + 1) := by ring
  exact ⟨L', hbound, γ', compIdx, hcomp⟩

/-- **Strassen / Krick–Pardo Homogenization Theorem** (single polynomial): if a straight-line
program `γ` of length `L` in `n ≥ 1` variables computes `f`, then there exists a straight-line
program `γ'` of length at most `(Δ + 1)^2 * (L + 1)` computing every homogeneous component
`MvPolynomial.homogeneousComponent d f` for `d ≤ Δ`. -/
theorem StraightLineProgram.exists_slp_homogeneousComponents {K : Type*} [CommRing K]
    {n L : ℕ} (hn : 0 < n) {γ : StraightLineProgram K n L} {f : MvPolynomial (Fin n) K}
    (hf : γ.ComputesPoly f) (Δ : ℕ) :
    ∃ (L' : ℕ) (_ : L' ≤ (Δ + 1) ^ 2 * (L + 1)) (γ' : StraightLineProgram K n L'),
      ∀ d ≤ Δ, γ'.ComputesPoly (MvPolynomial.homogeneousComponent d f) := by
  rcases (γ.computesPoly_iff f).mp hf with ⟨k, rfl⟩
  rcases γ.exists_slp_homogeneousComponents_of_nodes hn Δ with ⟨L', hL', γ', compIdx, hcomp⟩
  exact ⟨L', hL', γ', fun d hd ↦
    (γ'.computesPoly_iff _).mpr
      ⟨compIdx k ⟨d, Nat.lt_succ_of_le hd⟩, hcomp k ⟨d, Nat.lt_succ_of_le hd⟩⟩⟩

/-- **Strassen / Krick–Pardo Homogenization Theorem** (polynomial family): if a straight-line
program `γ` of length `L` in `n ≥ 1` variables computes a family `F`, then there exists a
straight-line program `γ'` of length at most `(Δ + 1)^2 * (L + 1)` simultaneously computing every
homogeneous component `MvPolynomial.homogeneousComponent d (F i)` for all `i` and `d ≤ Δ`. -/
theorem StraightLineProgram.exists_slp_homogeneousComponents_family {K : Type*} [CommRing K]
    {n m L : ℕ} (hn : 0 < n) {γ : StraightLineProgram K n L}
    {F : Fin m → MvPolynomial (Fin n) K} (hF : γ.ComputesFamily F) (Δ : ℕ) :
    ∃ (L' : ℕ) (_ : L' ≤ (Δ + 1) ^ 2 * (L + 1)) (γ' : StraightLineProgram K n L'),
      ∀ (i : Fin m) (d : ℕ), d ≤ Δ →
        γ'.ComputesPoly (MvPolynomial.homogeneousComponent d (F i)) := by
  rcases γ.exists_slp_homogeneousComponents_of_nodes hn Δ with ⟨L', hL', γ', compIdx, hcomp⟩
  refine ⟨L', hL', γ', fun i d hd ↦ ?_⟩
  rcases (γ.computesPoly_iff (F i)).mp ((γ.computesFamily_iff F).mp hF i) with ⟨k, hk⟩
  exact (γ'.computesPoly_iff _).mpr ⟨compIdx k ⟨d, Nat.lt_succ_of_le hd⟩, by rw [hcomp, hk]⟩

/-! ### Private Helpers for Monomials and Gate Appending -/

/-- Extending `γ` by one scalar-node gate computing `op.eval (C a) p` from a computed `p`. -/
private theorem exists_snoc_scalarOp {K : Type*} [CommRing K] {n L : ℕ}
    (γ : StraightLineProgram K n L) (op : ArithOp) (a : K) {p : MvPolynomial (Fin n) K}
    (hp : γ.ComputesPoly p) :
    ∃ instr : SLPInstr K (n + L),
      (γ.snoc instr).ComputesPoly (op.eval (MvPolynomial.C a) p) ∧
        ∀ r : MvPolynomial (Fin n) K, γ.ComputesPoly r → (γ.snoc instr).ComputesPoly r := by
  rcases (γ.computesPoly_iff p).mp hp with ⟨i, rfl⟩
  refine ⟨SLPInstr.scalarOp op a i, ?_, fun _ hr ↦ γ.computesPoly_snoc_of_computesPoly _ hr⟩
  simpa using γ.computesPoly_snoc_last (SLPInstr.scalarOp op a i)

/-- Extending `γ` by one binary node-node gate computing `op.eval p q` from computed `p, q`. -/
private theorem exists_snoc_binaryOp {K : Type*} [CommRing K] {n L : ℕ}
    (γ : StraightLineProgram K n L) (op : ArithOp) {p q : MvPolynomial (Fin n) K}
    (hp : γ.ComputesPoly p) (hq : γ.ComputesPoly q) :
    ∃ instr : SLPInstr K (n + L),
      (γ.snoc instr).ComputesPoly (op.eval p q) ∧
        ∀ r : MvPolynomial (Fin n) K, γ.ComputesPoly r → (γ.snoc instr).ComputesPoly r := by
  rcases (γ.computesPoly_iff p).mp hp with ⟨i, rfl⟩
  rcases (γ.computesPoly_iff q).mp hq with ⟨j, rfl⟩
  refine ⟨SLPInstr.binaryOp op i j, ?_, fun _ hr ↦ γ.computesPoly_snoc_of_computesPoly _ hr⟩
  simpa using γ.computesPoly_snoc_last (SLPInstr.binaryOp op i j)

/-- Every exponent vector `s : Fin n →₀ ℕ` of degree `k + 1` decomposes as
`s = s' + Finsupp.single i 1` with `s'.degree = k`. -/
private theorem exists_eq_add_single_of_degree_eq_succ {n k : ℕ} {s : Fin n →₀ ℕ}
    (hs : s.degree = k + 1) :
    ∃ (i : Fin n) (s' : Fin n →₀ ℕ),
      s = s' + Finsupp.single i 1 ∧ s'.degree = k := by
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  have hex : ∃ i : Fin n, s i ≠ 0 := by
    by_contra h; push Not at h; exact hs_ne (Finsupp.ext h)
  rcases hex with ⟨i, hi⟩
  have hsub : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
    ext j
    simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hij : j = i
    · subst hij; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hij]
  refine ⟨i, s - Finsupp.single i 1, hsub.symm, ?_⟩
  have hsum : (s - Finsupp.single i 1 + Finsupp.single i 1).degree = s.degree :=
    congrArg Finsupp.degree hsub
  rw [map_add Finsupp.degree, Finsupp.degree_single, hs] at hsum
  omega

/-- Multiplying `X i` by `monomial s' c` produces `monomial s c` when `s = s' + single i 1`. -/
private theorem mul_X_monomial_eq {K : Type*} [CommSemiring K] {n : ℕ}
    {s s' : Fin n →₀ ℕ} {i : Fin n} (hs : s = s' + Finsupp.single i 1) (c : K) :
    MvPolynomial.X i * MvPolynomial.monomial s' c = MvPolynomial.monomial s c := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm, ← hs]

/-- Every exponent vector in the support of `h` has degree at most `h.totalDegree`. -/
private theorem degree_le_totalDegree_of_mem_support {K : Type*} [CommSemiring K] {n : ℕ}
    (h : MvPolynomial (Fin n) K) {s : Fin n →₀ ℕ} (hs : s ∈ h.support) :
    s.degree ≤ h.totalDegree := by
  have hle := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hle

/-! ### Sparse Straight-Line Program Upper Bounds -/

/-- Any straight-line program `γ` of length `L` can be extended by `k + 1` instructions to
compute a non-constant monomial `monomial s c` of degree `k + 1`, preserving all previously
computed polynomials. -/
theorem StraightLineProgram.exists_extend_monomial_of_degree_eq_succ {K : Type*} [CommRing K]
    {n : ℕ} :
    ∀ (k : ℕ) {s : Fin n →₀ ℕ} (_ : s.degree = k + 1) (c : K) {L : ℕ}
      (γ : StraightLineProgram K n L),
      ∃ γ' : StraightLineProgram K n (L + (k + 1)),
        γ'.ComputesPoly (MvPolynomial.monomial s c) ∧
          ∀ r : MvPolynomial (Fin n) K, γ.ComputesPoly r → γ'.ComputesPoly r
  | 0, s, hs, c, L, γ => by
    rcases exists_eq_add_single_of_degree_eq_succ hs with ⟨i, s', rfl, hs'⟩
    have hs'0 : s' = 0 := (Finsupp.degree_eq_zero_iff s').mp hs'
    subst hs'0; rw [zero_add]
    have hmon : MvPolynomial.monomial (Finsupp.single i 1) c =
        MvPolynomial.C c * MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rcases exists_snoc_scalarOp γ .mul c (γ.computesPoly_X i) with ⟨instr, hcomp, hpres⟩
    exact ⟨γ.snoc instr, by simpa [hmon] using hcomp, hpres⟩
  | k + 1, s, hs, c, L, γ => by
    rcases exists_eq_add_single_of_degree_eq_succ hs with ⟨i, s', hs_eq, hs'⟩
    rcases StraightLineProgram.exists_extend_monomial_of_degree_eq_succ k hs' c γ with
      ⟨γ₁, hcomp₁, hpres₁⟩
    rcases exists_snoc_binaryOp γ₁ .mul (γ₁.computesPoly_X i) hcomp₁ with
      ⟨instr, hcomp₂, hpres₂⟩
    refine ⟨γ₁.snoc instr, ?_, fun r hr ↦ hpres₂ r (hpres₁ r hr)⟩
    simpa [mul_X_monomial_eq hs_eq c] using hcomp₂

/-- Every non-constant monomial `monomial s c` of positive degree at most `d` is computed by a
straight-line program of length at most `d`. -/
theorem StraightLineProgram.exists_slp_monomial_of_ne_zero {K : Type*} [CommRing K] {n d : ℕ}
    {s : Fin n →₀ ℕ} (hs0 : s ≠ 0) (hsd : s.degree ≤ d) (c : K) :
    ∃ L ≤ d, ∃ γ : StraightLineProgram K n L,
      γ.ComputesPoly (MvPolynomial.monomial s c) := by
  have hpos : 0 < s.degree :=
    Nat.pos_of_ne_zero (fun h ↦ hs0 ((Finsupp.degree_eq_zero_iff s).mp h))
  obtain ⟨k, hk⟩ : ∃ k, s.degree = k + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
  rcases StraightLineProgram.exists_extend_monomial_of_degree_eq_succ k hk c
      (StraightLineProgram.nil : StraightLineProgram K n 0) with ⟨γ, hcomp, _⟩
  exact ⟨0 + (k + 1), by omega, γ, hcomp⟩

/-- For `n ≥ 1`, there exists a length-`1` straight-line program computing `0`. -/
theorem StraightLineProgram.exists_slp_zero {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) :
    ∃ γ : StraightLineProgram K n 1, γ.ComputesPoly 0 :=
  ⟨(StraightLineProgram.nil : StraightLineProgram K n 0).appendZero hn,
    (StraightLineProgram.nil : StraightLineProgram K n 0).computesPoly_appendZero hn⟩

/-- Every monomial `monomial s c` of total degree at most `d` in `n ≥ 1` variables is computed by
a straight-line program of length at most `d + 2`. -/
theorem StraightLineProgram.exists_slp_monomial {K : Type*} [CommRing K] {n d : ℕ} (hn : 0 < n)
    (s : Fin n →₀ ℕ) (hsd : s.degree ≤ d) (c : K) :
    ∃ L ≤ d + 2, ∃ γ : StraightLineProgram K n L,
      γ.ComputesPoly (MvPolynomial.monomial s c) := by
  by_cases hs0 : s = 0
  · subst hs0
    rcases StraightLineProgram.exists_slp_zero (K := K) hn with ⟨γ₀, h0⟩
    rcases exists_snoc_scalarOp γ₀ .add c h0 with ⟨instr, hcomp, _⟩
    exact ⟨2, by omega, γ₀.snoc instr, by simpa [MvPolynomial.monomial_zero'] using hcomp⟩
  · rcases StraightLineProgram.exists_slp_monomial_of_ne_zero hs0 hsd c with ⟨L, hL, γ, hcomp⟩
    exact ⟨L, by omega, γ, hcomp⟩

/-- Any straight-line program `γ` of length `L` computing `acc` can be extended by at most `d + 1`
gates to compute `acc + monomial s c` whenever `s.degree ≤ d`, preserving all prior outputs. -/
theorem StraightLineProgram.exists_extend_add_monomial {K : Type*} [CommRing K] {n d L : ℕ}
    (γ : StraightLineProgram K n L) {acc : MvPolynomial (Fin n) K} (hacc : γ.ComputesPoly acc)
    {s : Fin n →₀ ℕ} (hsd : s.degree ≤ d) (c : K) :
    ∃ L' ≤ L + (d + 1), ∃ γ' : StraightLineProgram K n L',
      γ'.ComputesPoly (acc + MvPolynomial.monomial s c) ∧
        ∀ r : MvPolynomial (Fin n) K, γ.ComputesPoly r → γ'.ComputesPoly r := by
  by_cases hs0 : s = 0
  · subst hs0
    rcases exists_snoc_scalarOp γ .add c hacc with ⟨instr, hcomp, hpres⟩
    refine ⟨L + 1, by omega, γ.snoc instr, ?_, hpres⟩
    simpa [MvPolynomial.monomial_zero', add_comm] using hcomp
  · have hpos : 0 < s.degree :=
      Nat.pos_of_ne_zero (fun h ↦ hs0 ((Finsupp.degree_eq_zero_iff s).mp h))
    obtain ⟨k, hk⟩ : ∃ k, s.degree = k + 1 := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos)
    rcases StraightLineProgram.exists_extend_monomial_of_degree_eq_succ k hk c γ with
      ⟨γ₁, hmon, hpres₁⟩
    rcases exists_snoc_binaryOp γ₁ .add (hpres₁ acc hacc) hmon with ⟨instr, hadd, hpres₂⟩
    rw [ArithOp.eval_add] at hadd
    exact ⟨L + (k + 1) + 1, by omega, γ₁.snoc instr, hadd,
      fun r hr ↦ hpres₂ r (hpres₁ r hr)⟩

/-- Given a finite set `S` of exponent vectors of degree at most `d` and an SLP `γ` of length `L`
computing `acc`, one can extend `γ` by at most `S.card * (d + 1)` instructions to compute
`acc + ∑ s ∈ S, monomial s (h.coeff s)`. -/
theorem StraightLineProgram.exists_extend_sum_monomials {K : Type*} [CommRing K] {n d : ℕ}
    (h : MvPolynomial (Fin n) K) (S : Finset (Fin n →₀ ℕ))
    (hS : ∀ s ∈ S, s.degree ≤ d) {L : ℕ} (γ : StraightLineProgram K n L)
    {acc : MvPolynomial (Fin n) K} (hacc : γ.ComputesPoly acc) :
    ∃ L' ≤ L + S.card * (d + 1), ∃ γ' : StraightLineProgram K n L',
      γ'.ComputesPoly (acc + ∑ s ∈ S, MvPolynomial.monomial s (h.coeff s)) := by
  classical
  induction S using Finset.induction_on generalizing L acc with
  | empty => exact ⟨L, by simp, γ, by simpa using hacc⟩
  | @insert s S hsNotMem ih =>
    have hs_deg : s.degree ≤ d := hS s (Finset.mem_insert_self s S)
    have hS_deg : ∀ u ∈ S, u.degree ≤ d := fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
    rcases γ.exists_extend_add_monomial hacc hs_deg (h.coeff s) with ⟨L₁, hL₁, γ₁, hacc₁, _⟩
    rcases ih hS_deg γ₁ hacc₁ with ⟨L', hL', γ', hcomp'⟩
    refine ⟨L', ?_, γ', by simpa [Finset.sum_insert hsNotMem, add_assoc] using hcomp'⟩
    rw [Finset.card_insert_of_notMem hsNotMem, Nat.succ_mul]; omega

/-- Sparse straight-line program bound (with additive `1` for initializing `0`): any polynomial
`h` in `n ≥ 1` variables of total degree at most `d` is computed by a straight-line program of
length at most `h.support.card * (d + 1) + 1`. -/
theorem StraightLineProgram.exists_slp_sparse_add_one {K : Type*} [CommRing K] {n d : ℕ}
    (hn : 0 < n) (h : MvPolynomial (Fin n) K) (hd : h.totalDegree ≤ d) :
    ∃ L ≤ h.support.card * (d + 1) + 1, ∃ γ : StraightLineProgram K n L,
      γ.ComputesPoly h := by
  rcases StraightLineProgram.exists_slp_zero (K := K) hn with ⟨γ₀, h0⟩
  have hsupp : ∀ s ∈ h.support, s.degree ≤ d :=
    fun s hs ↦ (degree_le_totalDegree_of_mem_support h hs).trans hd
  rcases γ₀.exists_extend_sum_monomials h h.support hsupp h0 with ⟨L, hL, γ, hcomp⟩
  refine ⟨L, by omega, γ, ?_⟩
  rwa [zero_add, MvPolynomial.support_sum_monomial_coeff h] at hcomp

/-- **Sparse straight-line program upper bound**: every nonzero polynomial `h` in `n ≥ 1`
variables of total degree at most `d` is computed by a straight-line program of length at most
`2 * h.support.card * (d + 1)`. -/
theorem StraightLineProgram.exists_slp_sparse_bound {K : Type*} [CommRing K] {n d : ℕ}
    (hn : 0 < n) (h : MvPolynomial (Fin n) K) (hd : h.totalDegree ≤ d)
    (hN : 0 < h.support.card) :
    ∃ L ≤ 2 * h.support.card * (d + 1), ∃ γ : StraightLineProgram K n L,
      γ.ComputesPoly h := by
  rcases StraightLineProgram.exists_slp_sparse_add_one hn h hd with ⟨L, hL, γ, hcomp⟩
  have hpos : 1 ≤ h.support.card * (d + 1) := by
    have := Nat.mul_le_mul hN (Nat.succ_pos d); omega
  refine ⟨L, ?_, γ, hcomp⟩
  calc
    L ≤ h.support.card * (d + 1) + 1 := hL
    _ ≤ h.support.card * (d + 1) + h.support.card * (d + 1) := Nat.add_le_add_left hpos _
    _ = 2 * h.support.card * (d + 1) := by ring

/-! ### Bounded-Degree Monomial Basis and Dense SLP Upper Bound -/

/-- The finite set of all exponent vectors in `Fin n →₀ ℕ` of total degree at most `d`. -/
def monomialsOfDegLe (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·)

/-- Definitional unfolding of `monomialsOfDegLe`. -/
theorem monomialsOfDegLe_def (n d : ℕ) :
    monomialsOfDegLe n d =
      (Finset.range (d + 1)).biUnion ((Finset.univ : Finset (Fin n)).finsuppAntidiag ·) := by rfl

/-- An exponent vector `s : Fin n →₀ ℕ` belongs to `monomialsOfDegLe n d` iff `s.degree ≤ d`. -/
@[simp] theorem mem_monomialsOfDegLe {n d : ℕ} {s : Fin n →₀ ℕ} :
    s ∈ monomialsOfDegLe n d ↔ s.degree ≤ d := by
  simp only [monomialsOfDegLe_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
  rw [Finsupp.degree_eq_sum]
  change (∃ k < d + 1, (∑ i : Fin n, s i) = k ∧ s.support ⊆ Finset.univ) ↔ ∑ i : Fin n, s i ≤ d
  exact ⟨fun ⟨_, hk, hsum, _⟩ ↦ Nat.lt_succ_iff.mp (hsum ▸ hk),
    fun hle ↦ ⟨∑ i : Fin n, s i, Nat.lt_succ_of_le hle, rfl, Finset.subset_univ _⟩⟩

/-- The exponent vectors of degree `0` in `Fin n →₀ ℕ` consist solely of `0`. -/
@[simp] theorem monomialsOfDegLe_zero (n : ℕ) :
    monomialsOfDegLe n 0 = {0} := by
  ext s
  rw [mem_monomialsOfDegLe, Finset.mem_singleton, Nat.le_zero, Finsupp.degree_eq_zero_iff]

/-- Decomposition of `monomialsOfDegLe n (d + 1)` into `monomialsOfDegLe n d` and the homogeneous
slice of degree `d + 1`. -/
theorem monomialsOfDegLe_succ (n d : ℕ) :
    monomialsOfDegLe n (d + 1) =
      monomialsOfDegLe n d ∪ (Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1) := by
  rw [monomialsOfDegLe_def, monomialsOfDegLe_def, Finset.range_add_one, Finset.biUnion_insert,
    Finset.union_comm]

/-- `monomialsOfDegLe n d` is disjoint from the homogeneous slice of degree `d + 1`. -/
theorem disjoint_monomialsOfDegLe_finsuppAntidiag_succ (n d : ℕ) :
    Disjoint (monomialsOfDegLe n d)
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1)) := by
  refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
  rw [mem_monomialsOfDegLe] at hs₁
  rw [Finset.mem_finsuppAntidiag] at hs₂
  have hdeg : s.degree = d + 1 := by rw [Finsupp.degree_eq_sum]; exact hs₂.1
  omega

/-- The number of exponent vectors of total degree at most `d` in `n` variables is
`Nat.choose (n + d) n`. -/
@[simp] theorem card_monomialsOfDegLe (n d : ℕ) :
    (monomialsOfDegLe n d).card = Nat.choose (n + d) n := by
  rw [monomialsOfDegLe_def, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
    rw [Nat.sum_range_multichoose, add_comm d n]
  · intro k _ l _ hkl
    refine Finset.disjoint_left.mpr fun s hk hl ↦ hkl ?_
    rw [Finset.mem_finsuppAntidiag] at hk hl
    exact hk.1.symm.trans hl.1

/-- The support of any polynomial of total degree at most `d` is contained in
`monomialsOfDegLe n d`. -/
theorem support_subset_monomialsOfDegLe {K : Type*} [CommSemiring K] {n d : ℕ}
    {f : MvPolynomial (Fin n) K} (hd : f.totalDegree ≤ d) :
    f.support ⊆ monomialsOfDegLe n d :=
  fun _ hs ↦ mem_monomialsOfDegLe.mpr ((degree_le_totalDegree_of_mem_support f hs).trans hd)

/-- Inductive slice step for the dense monomial-tree construction: extending an SLP that computes
all unit monomials of degree `≤ d` and an accumulator `acc` across a subset `T` of the
degree-`(d + 1)` slice requires `3 * T.card` gates. -/
theorem StraightLineProgram.exists_extend_homogeneous_slice {K : Type*} [CommRing K] {n d : ℕ}
    (h : MvPolynomial (Fin n) K) (T : Finset (Fin n →₀ ℕ))
    (hT : T ⊆ (Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1))
    {L : ℕ} (γ : StraightLineProgram K n L)
    (hbasis : ∀ s ∈ monomialsOfDegLe n d, γ.ComputesPoly (MvPolynomial.monomial s 1))
    {acc : MvPolynomial (Fin n) K} (hacc : γ.ComputesPoly acc) :
    ∃ γ' : StraightLineProgram K n (L + 3 * T.card),
      (∀ s ∈ monomialsOfDegLe n d ∪ T, γ'.ComputesPoly (MvPolynomial.monomial s 1)) ∧
        γ'.ComputesPoly (acc + ∑ s ∈ T, MvPolynomial.monomial s (h.coeff s)) := by
  classical
  induction T using Finset.induction_on generalizing L acc with
  | empty =>
    exact ⟨γ, fun s hs ↦ by simpa using hbasis s (by simpa using hs), by simpa using hacc⟩
  | @insert s T hsNotMem ih =>
    have hs_mem : s ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1) :=
      hT (Finset.mem_insert_self s T)
    have hT_sub : T ⊆ (Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1) :=
      fun u hu ↦ hT (Finset.mem_insert_of_mem hu)
    have hs_deg : s.degree = d + 1 := by
      rw [Finset.mem_finsuppAntidiag] at hs_mem; rw [Finsupp.degree_eq_sum]; exact hs_mem.1
    rcases exists_eq_add_single_of_degree_eq_succ hs_deg with ⟨i, s', hs_eq, hs'_deg⟩
    have hs'_mem : s' ∈ monomialsOfDegLe n d := by rw [mem_monomialsOfDegLe, hs'_deg]
    rcases ih hT_sub γ hbasis hacc with ⟨γ₁, hbasis₁, hacc₁⟩
    rcases exists_snoc_binaryOp γ₁ .mul (γ₁.computesPoly_X i)
      (hbasis₁ s' (Finset.mem_union_left T hs'_mem)) with ⟨instr₁, hmon_s, hpres₁⟩
    have hmon_s' : (γ₁.snoc instr₁).ComputesPoly (MvPolynomial.monomial s 1) := by
      simpa [mul_X_monomial_eq hs_eq (1 : K)] using hmon_s
    rcases exists_snoc_scalarOp (γ₁.snoc instr₁) .mul (h.coeff s) hmon_s' with
      ⟨instr₂, hterm_s, hpres₂⟩
    have hterm_s' : ((γ₁.snoc instr₁).snoc instr₂).ComputesPoly
        (MvPolynomial.monomial s (h.coeff s)) := by
      simpa [MvPolynomial.C_mul_monomial, mul_one] using hterm_s
    rcases exists_snoc_binaryOp ((γ₁.snoc instr₁).snoc instr₂) .add
      (hpres₂ _ (hpres₁ _ hacc₁)) hterm_s' with ⟨instr₃, hsum₃, hpres₃⟩
    have hlen : L + 3 * (insert s T).card = L + 3 * T.card + 1 + 1 + 1 := by
      rw [Finset.card_insert_of_notMem hsNotMem]; omega
    refine ⟨hlen.symm ▸ (((γ₁.snoc instr₁).snoc instr₂).snoc instr₃), ?_, ?_⟩
    · intro u hu
      rw [StraightLineProgram.computesPoly_cast_length]
      rw [Finset.union_insert, Finset.mem_insert] at hu
      rcases hu with rfl | hu
      · exact hpres₃ _ (hpres₂ _ hmon_s')
      · exact hpres₃ _ (hpres₂ _ (hpres₁ _ (hbasis₁ u hu)))
    · rw [StraightLineProgram.computesPoly_cast_length, Finset.sum_insert hsNotMem, ← add_assoc,
        add_right_comm acc (MvPolynomial.monomial s (h.coeff s))]
      rw [ArithOp.eval_add] at hsum₃
      exact hsum₃

/-- Level-by-level dense monomial-tree construction: for `n ≥ 1`, any degree `d`, and any
polynomial `h`, there is an SLP of length `3 * (monomialsOfDegLe n d).card` computing all unit
monomials of degree `≤ d` and the degree-`d` truncation of `h`. -/
theorem StraightLineProgram.exists_slp_monomialsOfDegLe {K : Type*} [CommRing K] {n : ℕ}
    (hn : 0 < n) (h : MvPolynomial (Fin n) K) (d : ℕ) :
    ∃ γ : StraightLineProgram K n (3 * (monomialsOfDegLe n d).card),
      (∀ s ∈ monomialsOfDegLe n d, γ.ComputesPoly (MvPolynomial.monomial s 1)) ∧
        γ.ComputesPoly (∑ s ∈ monomialsOfDegLe n d, MvPolynomial.monomial s (h.coeff s)) := by
  classical
  induction d with
  | zero =>
    rcases StraightLineProgram.exists_slp_zero (K := K) hn with ⟨γ₀, h0⟩
    rcases exists_snoc_scalarOp γ₀ .add 1 h0 with ⟨instr₁, h1, _⟩
    have hmon0 : (γ₀.snoc instr₁).ComputesPoly (MvPolynomial.monomial 0 1) := by
      simpa [MvPolynomial.monomial_zero'] using h1
    rcases exists_snoc_scalarOp (γ₀.snoc instr₁) .mul (h.coeff 0) hmon0 with
      ⟨instr₂, hterm0, hpres₂⟩
    have hterm0' : ((γ₀.snoc instr₁).snoc instr₂).ComputesPoly
        (MvPolynomial.monomial 0 (h.coeff 0)) := by
      simpa [MvPolynomial.C_mul_monomial, mul_one] using hterm0
    have hlen : 3 * (monomialsOfDegLe n 0).card = 3 := by simp [monomialsOfDegLe_zero]
    refine ⟨hlen.symm ▸ ((γ₀.snoc instr₁).snoc instr₂), ?_, ?_⟩
    · intro s hs
      rw [monomialsOfDegLe_zero, Finset.mem_singleton] at hs; subst hs
      rw [StraightLineProgram.computesPoly_cast_length]
      exact hpres₂ _ hmon0
    · rw [StraightLineProgram.computesPoly_cast_length, monomialsOfDegLe_zero,
        Finset.sum_singleton]
      exact hterm0'
  | succ d ih =>
    rcases ih with ⟨γ, hbasis, hsum⟩
    rcases γ.exists_extend_homogeneous_slice h
      ((Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1)) (Finset.Subset.refl _)
      hbasis hsum with ⟨γ', hbasis', hsum'⟩
    have hdisj := disjoint_monomialsOfDegLe_finsuppAntidiag_succ n d
    have hlen : 3 * (monomialsOfDegLe n d).card +
        3 * ((Finset.univ : Finset (Fin n)).finsuppAntidiag (d + 1)).card =
        3 * (monomialsOfDegLe n (d + 1)).card := by
      rw [monomialsOfDegLe_succ, Finset.card_union_of_disjoint hdisj, Nat.mul_add]
    refine ⟨hlen ▸ γ', ?_, ?_⟩
    · intro s hs
      rw [StraightLineProgram.computesPoly_cast_length]
      rw [monomialsOfDegLe_succ] at hs
      exact hbasis' s hs
    · rw [StraightLineProgram.computesPoly_cast_length, monomialsOfDegLe_succ,
        Finset.sum_union hdisj]
      exact hsum'

/-- **Dense straight-line program upper bound**: every polynomial `h` in `n ≥ 1` variables of
total degree at most `d` is computed by a straight-line program of length at most
`3 * Nat.choose (n + d) n`. -/
theorem StraightLineProgram.exists_slp_length_le_three_mul_choose {K : Type*} [CommRing K]
    {n d : ℕ} (hn : 0 < n) (h : MvPolynomial (Fin n) K) (hd : h.totalDegree ≤ d) :
    ∃ L ≤ 3 * Nat.choose (n + d) n, ∃ γ : StraightLineProgram K n L,
      γ.ComputesPoly h := by
  classical
  rcases StraightLineProgram.exists_slp_monomialsOfDegLe hn h d with ⟨γ, _, hsum⟩
  have hsupp := support_subset_monomialsOfDegLe hd
  have hsum_eq : ∑ s ∈ monomialsOfDegLe n d, MvPolynomial.monomial s (h.coeff s) = h := by
    rw [← Finset.sum_subset hsupp]
    · exact MvPolynomial.support_sum_monomial_coeff h
    · intro s _ hsNotMem
      rw [MvPolynomial.notMem_support_iff.mp hsNotMem, MvPolynomial.monomial_zero]
  rw [hsum_eq] at hsum
  refine ⟨3 * (monomialsOfDegLe n d).card, ?_, γ, hsum⟩
  rw [card_monomialsOfDegLe]

end Computability
