/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevZeroLebesgue

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.JacksonRates

/-!
# Chebyshev-Zero Cosine Expansions, Interval Transfer, and Lipschitz / Hölder Error Rates

This module develops the algebraic equivalence between nodal first-kind Chebyshev-zero Lagrange
interpolation and the discrete Chebyshev cosine expansion, affine pullback transfer to arbitrary
compact intervals `[a, b]` (`a < b`), and uniform Lipschitz and `C^{m,α}` interpolation error
rates. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.Chebyshev.chebyshevZeroContinuousCoeff`: discrete Chebyshev cosine coefficients at
  the `(n + 1)` first-kind Chebyshev zeros.
* `Polynomial.Chebyshev.chebyshevZeroExpansion`: discrete Chebyshev cosine expansion polynomial of
  degree at most `n`.
* `Polynomial.Chebyshev.affinePullbackEquiv`: linear isometric pullback equivalence
  `C(Set.Icc a b, ℝ) ≃ₗᵢ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ)`.
* `Polynomial.Chebyshev.affineChebyshevZeroProjector`: nodal Lagrange interpolation operator at the
  affine-transplanted Chebyshev zeros on `[a, b]`.

## Main results

* `Polynomial.Chebyshev.chebyshevZeroExpansion_mem_degreeLE`,
  `Polynomial.Chebyshev.chebyshevZeroExpansion_toContinuousMapOn_eq`: degree bound and exact
  agreement of `chebyshevZeroExpansion` with `chebyshevZeroProjector` on `[-1, 1]`.
* `Polynomial.Chebyshev.affineChebyshevZeroProjector_pullback`,
  `Polynomial.Chebyshev.lebesgueConstant_affineChebyshevZeroNode`: affine intertwining of the
  Chebyshev-zero projector and invariance of the Chebyshev-zero Lebesgue constant.
* `Polynomial.Chebyshev.bestUniformError_le_of_lipschitz`,
  `Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le_of_lipschitz`,
  `Polynomial.Chebyshev.norm_sub_chebyshevZeroProjector_le_of_lipschitz_log`,
  `Polynomial.Chebyshev.norm_sub_affineChebyshevZeroProjector_le_of_lipschitz`,
  `Polynomial.Chebyshev.exists_norm_sub_chebyshevZeroProjector_le_of_holder`: uniform Lipschitz and
  `C^{m,α}` interpolation error rates on `[-1, 1]` and `[a, b]`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013, Chapters 3, 7–8, ISBN 978-1-61197-239-9.
* T. J. Rivlin, *Chebyshev Polynomials: From Approximation Theory to Algebra and Number Theory*,
  2nd ed., Wiley, New York, 1990, ISBN 978-0-471-62896-5.
* E. W. Cheney, *Introduction to Approximation Theory*, 2nd ed., AMS Chelsea Publishing, 1982,
  ISBN 978-0-8218-1374-4.
* J.D. Mireles James, Francis Motta, Vincent Naudot, *State dependent delay maps: numerical
  algorithms and dynamics of projections*, arXiv:2211.09914 (2022) (source licensed under CC0
  1.0).

## Tags

Chebyshev interpolation, discrete cosine expansion, Jackson theorem, Lipschitz, Hölder
-/

public section

open Filter Set Topology
open scoped NNReal Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Discrete cosine expansion equivalence and affine interval transfer -/

/-- Discrete Chebyshev cosine coefficient $c_j(f)$ ($j \in \mathbb{N}$) at the $(n + 1)$ first-kind
Chebyshev zeros on $[-1, 1]$. -/
@[expose] noncomputable def chebyshevZeroContinuousCoeff
    (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (j : ℕ) : ℝ :=
  if j = 0 then
    ((n + 1 : ℝ))⁻¹ * ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩
  else
    (2 / (n + 1 : ℝ)) *
      ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩ *
        (T ℝ j).eval (chebyshevZeroNode n k)

/-- Explicit formula for `Polynomial.Chebyshev.chebyshevZeroContinuousCoeff`. -/
theorem chebyshevZeroContinuousCoeff_def (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (j : ℕ) :
    chebyshevZeroContinuousCoeff n f j =
      if j = 0 then
        ((n + 1 : ℝ))⁻¹ *
          ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩
      else
        (2 / (n + 1 : ℝ)) *
          ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩ *
            (T ℝ j).eval (chebyshevZeroNode n k) :=
  rfl

/-- Zeroth discrete Chebyshev coefficient. -/
@[simp, grind =]
theorem chebyshevZeroContinuousCoeff_zero (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    chebyshevZeroContinuousCoeff n f 0 =
      ((n + 1 : ℝ))⁻¹ *
        ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩ := by
  simp [chebyshevZeroContinuousCoeff]

/-- Positive-index discrete Chebyshev coefficient. -/
@[simp, grind =]
theorem chebyshevZeroContinuousCoeff_succ (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (j : ℕ) :
    chebyshevZeroContinuousCoeff n f (j + 1) =
      (2 / (n + 1 : ℝ)) *
        ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩ *
          (T ℝ (j + 1 : ℕ)).eval (chebyshevZeroNode n k) := by
  simp [chebyshevZeroContinuousCoeff]

/-- Discrete Chebyshev cosine expansion polynomial
$P_n(f)(u) = \sum_{j=0}^n c_j(f) T_j(u)$. -/
@[expose] noncomputable def chebyshevZeroExpansion
    (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (chebyshevZeroContinuousCoeff n f j) * T ℝ j

/-- Explicit polynomial formula for `Polynomial.Chebyshev.chebyshevZeroExpansion`. -/
theorem chebyshevZeroExpansion_def (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    chebyshevZeroExpansion n f =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (chebyshevZeroContinuousCoeff n f j) * T ℝ j :=
  rfl

/-- Degree bound `deg(chebyshevZeroExpansion n f) ≤ n`. -/
theorem chebyshevZeroExpansion_mem_degreeLE (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    chebyshevZeroExpansion n f ∈ Polynomial.degreeLE ℝ n := by
  rw [chebyshevZeroExpansion_def]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [Polynomial.C_mul', Polynomial.mem_degreeLE]
  refine (Polynomial.degree_smul_le _ _).trans ?_
  rw [degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma sum_eval_T_mul_T_chebyshevZeroNode (n : ℕ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k : Fin (n + 1),
        (T ℝ i).eval (chebyshevZeroNode n k) * (T ℝ j).eval (chebyshevZeroNode n k) =
      if i = j then if i = 0 then (n + 1 : ℝ) else (n + 1 : ℝ) / 2 else 0 := by
  have hdeg : (T ℝ i * T ℝ j).natDegree ≤ 2 * n + 1 :=
    (Polynomial.natDegree_mul_le).trans (by
      rw [natDegree_T, natDegree_T, Int.natAbs_natCast, Int.natAbs_natCast]; omega)
  have hquad := integral_eval_eq_sum_chebyshevZeroNode n hdeg
  simp only [Polynomial.eval_mul] at hquad
  have hpi : (Real.pi / (n + 1 : ℝ)) ≠ 0 := by positivity
  have hq_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.cast_zero, ↓reduceIte] at hquad ⊢
      rw [integral_eval_T_real_mul_self_measureT_zero] at hquad
      apply mul_left_cancel₀ hpi
      rw [← hquad]
      field_simp [hq_ne]
    · simp only [hi0, ↓reduceIte] at hquad ⊢
      rw [integral_T_real_mul_self_measureT_of_ne_zero hi0] at hquad
      apply mul_left_cancel₀ hpi
      rw [← hquad]
      field_simp [hq_ne]
  · simp only [hij, ↓reduceIte]
    rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij] at hquad
    exact (mul_eq_zero.mp hquad.symm).resolve_left hpi

private lemma sum_eval_chebyshevSum_mul_T (n : ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ n) :
    ∑ r : Fin (n + 1),
        (∑ i ∈ Finset.range (n + 1), a i * (T ℝ i).eval (chebyshevZeroNode n r)) *
          (T ℝ j).eval (chebyshevZeroNode n r) =
      a j * (if j = 0 then (n + 1 : ℝ) else (n + 1 : ℝ) / 2) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (n + 1),
      ∑ r : Fin (n + 1),
        a i * ((T ℝ i).eval (chebyshevZeroNode n r) * (T ℝ j).eval (chebyshevZeroNode n r)) =
      a i * (if i = j then if j = 0 then (n + 1 : ℝ) else (n + 1 : ℝ) / 2 else 0) :=
    fun i hi ↦ by
      rw [← Finset.mul_sum,
        sum_eval_T_mul_T_chebyshevZeroNode n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hj]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  rw [Finset.sum_congr rfl hinner,
    Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun hjn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjn)]
  simp

private lemma chebyshevZeroKernel_eq_ite (n : ℕ) (k m : Fin (n + 1)) :
    ((n + 1 : ℝ))⁻¹ *
        (1 + 2 * ∑ j ∈ Finset.Ico 1 (n + 1),
          (T ℝ j).eval (chebyshevZeroNode n k) * (T ℝ j).eval (chebyshevZeroNode n m)) =
      if k = m then 1 else 0 := by
  have hq_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hinj := (injective_chebyshevZeroNode n).injOn (s := (Finset.univ : Finset (Fin (n + 1))))
  let L : ℝ[X] := Lagrange.basis Finset.univ (chebyshevZeroNode n) m
  have hL_deg : L.natDegree ≤ n := by
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    omega
  have hL_mem : L ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hL_deg))
  have hunit : ∀ i ≤ n, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := fun i _ ↦ by
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit,
    show Set.Iic n = ↑(Finset.range (n + 1)) by ext i; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hL_mem
  obtain ⟨a, ha_eq⟩ := hL_mem
  have hL_eval : ∀ x : ℝ, L.eval x =
      ∑ i ∈ Finset.range (n + 1), a i * (T ℝ i).eval x := fun x ↦ by
    rw [← ha_eq, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (a i • T ℝ i).eval x = _
    simp
  have ha_zero : a 0 = ((n + 1 : ℝ))⁻¹ := by
    have hs := sum_eval_chebyshevSum_mul_T n a (Nat.zero_le n)
    simp_rw [← hL_eval] at hs
    have hsumL : ∑ r : Fin (n + 1),
        L.eval (chebyshevZeroNode n r) * (T ℝ (0 : ℕ)).eval (chebyshevZeroNode n r) = 1 := by
      simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]
      rw [Finset.sum_eq_single m
        (fun r _ hrm ↦ Lagrange.eval_basis_of_ne (Ne.symm hrm) (Finset.mem_univ r)) (by simp)]
      exact Lagrange.eval_basis_self hinj (Finset.mem_univ m)
    rw [hsumL] at hs
    simp only [↓reduceIte] at hs
    apply mul_left_cancel₀ hq_ne
    rw [mul_inv_cancel₀ hq_ne, mul_comm, ← hs]
  have ha_pos : ∀ j ∈ Finset.Ico 1 (n + 1),
      a j = (2 / (n + 1 : ℝ)) * (T ℝ j).eval (chebyshevZeroNode n m) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    have hj0 : j ≠ 0 := by omega
    have hs := sum_eval_chebyshevSum_mul_T n a (Nat.lt_succ_iff.mp hj.2)
    simp_rw [← hL_eval] at hs
    have hsumL : ∑ r : Fin (n + 1),
        L.eval (chebyshevZeroNode n r) * (T ℝ j).eval (chebyshevZeroNode n r) =
        (T ℝ j).eval (chebyshevZeroNode n m) := by
      rw [Finset.sum_eq_single m
        (fun r _ hrm ↦ by
          rw [Lagrange.eval_basis_of_ne (Ne.symm hrm) (Finset.mem_univ r), zero_mul]) (by simp)]
      rw [Lagrange.eval_basis_self hinj (Finset.mem_univ m), one_mul]
    rw [hsumL] at hs
    simp only [hj0, ↓reduceIte] at hs
    apply mul_left_cancel₀ (show ((n + 1 : ℝ) / 2) ≠ 0 by positivity)
    calc ((n + 1 : ℝ) / 2) * a j = a j * ((n + 1 : ℝ) / 2) := mul_comm _ _
      _ = (T ℝ j).eval (chebyshevZeroNode n m) := hs.symm
      _ = ((n + 1 : ℝ) / 2) * ((2 / (n + 1 : ℝ)) * (T ℝ j).eval (chebyshevZeroNode n m)) := by
          field_simp [hq_ne]
  have hLk := hL_eval (chebyshevZeroNode n k)
  rw [Finset.sum_range_succ' _ n, ha_zero] at hLk
  have hico_sum : ∑ j ∈ Finset.range n,
      a (j + 1) * (T ℝ ((j + 1 : ℕ) : ℤ)).eval (chebyshevZeroNode n k) =
      (2 / (n + 1 : ℝ)) * ∑ j ∈ Finset.Ico 1 (n + 1),
        (T ℝ j).eval (chebyshevZeroNode n k) * (T ℝ j).eval (chebyshevZeroNode n m) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem : 1 + j ∈ Finset.Ico 1 (n + 1) :=
      Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + 1 = 1 + j by omega, ha_pos (1 + j) hj_mem]
    push_cast
    ring
  have hvalL : L.eval (chebyshevZeroNode n k) = if k = m then 1 else 0 := by
    split_ifs with hkm
    · subst hkm; exact Lagrange.eval_basis_self hinj (Finset.mem_univ k)
    · exact Lagrange.eval_basis_of_ne (Ne.symm hkm) (Finset.mem_univ k)
  rw [← hvalL, hLk, hico_sum]
  simp only [Nat.cast_zero, T_zero, Polynomial.eval_one, mul_one]
  ring

/-- **Algebraic equivalence with the discrete Chebyshev expansion**:
`(chebyshevZeroExpansion n f)|_{[-1, 1]} = chebyshevZeroProjector n f` for all `n : ℕ` and
`f : C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
theorem chebyshevZeroExpansion_toContinuousMapOn_eq (n : ℕ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (chebyshevZeroExpansion n f).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      chebyshevZeroProjector n f := by
  set p : ℝ[X] := chebyshevZeroExpansion n f
  have hp_deg : p.natDegree ≤ n := Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (chebyshevZeroExpansion_mem_degreeLE n f))
  have hinj := (injective_chebyshevZeroNode n).injOn (s := (Finset.univ : Finset (Fin (n + 1))))
  have hp_interp : ∀ m : Fin (n + 1), p.eval (chebyshevZeroNode n m) =
      f ⟨chebyshevZeroNode n m, chebyshevZeroNode_mem_Icc n m⟩ := by
    intro m
    have hsum : p.eval (chebyshevZeroNode n m) =
        ∑ k : Fin (n + 1),
          f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩ *
            (((n + 1 : ℝ))⁻¹ *
              (1 + 2 * ∑ j ∈ Finset.Ico 1 (n + 1),
                (T ℝ j).eval (chebyshevZeroNode n k) *
                  (T ℝ j).eval (chebyshevZeroNode n m))) := by
      dsimp only [p, chebyshevZeroExpansion]
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
      rw [Finset.sum_range_succ' _ n, chebyshevZeroContinuousCoeff_zero, Nat.cast_zero, T_zero,
        Polynomial.eval_one, mul_one, Finset.mul_sum]
      have hterm1 : ∑ x ∈ Finset.range n, chebyshevZeroContinuousCoeff n f (x + 1) *
          (T ℝ ((x + 1 : ℕ) : ℤ)).eval (chebyshevZeroNode n m) =
          ∑ k : Fin (n + 1), f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩ *
            (((n + 1 : ℝ))⁻¹ * (2 * ∑ j ∈ Finset.Ico 1 (n + 1),
              (T ℝ j).eval (chebyshevZeroNode n k) *
                (T ℝ j).eval (chebyshevZeroNode n m))) := by
        simp_rw [chebyshevZeroContinuousCoeff_succ, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show 1 + j = j + 1 by omega]
        push_cast
        ring
      rw [hterm1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsum]
    simp [chebyshevZeroKernel_eq_ite]
  have hp_eq : p = Lagrange.interpolate Finset.univ (chebyshevZeroNode n)
      (fun k ↦ f ⟨chebyshevZeroNode n k, chebyshevZeroNode_mem_Icc n k⟩) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ hinj ?_ (fun m _ ↦ hp_interp m)
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hp_deg))
  rw [chebyshevZeroProjector_def, Lagrange.nodalProjector_def, ← hp_eq]

/-- Linear isometric pullback $C([a, b], \mathbb{R}) \simeq_{\mathrm{li}} C([-1, 1], \mathbb{R})$
induced by $u \mapsto \frac{(a + b) + (b - a) u}{2}$ ($a < b$). -/
@[expose] noncomputable def affinePullbackEquiv (a b : ℝ) (hab : a < b) :
    C(Set.Icc a b, ℝ) ≃ₗᵢ[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun f := ⟨fun u ↦ f ⟨((a + b) + (b - a) * u.val) / 2,
    ⟨by nlinarith [u.property.1, u.property.2],
      by nlinarith [u.property.1, u.property.2]⟩⟩, by fun_prop⟩
  invFun g := ⟨fun t ↦ g ⟨(2 * t.val - (a + b)) / (b - a), by
    have hba : 0 < b - a := sub_pos.mpr hab
    exact ⟨(le_div_iff₀ hba).mpr (by linarith [t.property.1, t.property.2]),
      (div_le_iff₀ hba).mpr (by linarith [t.property.1, t.property.2])⟩⟩, by fun_prop⟩
  left_inv f := by
    ext t; dsimp; congr 1; apply Subtype.ext; have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba]; ring
  right_inv g := by
    ext u; dsimp; congr 1; apply Subtype.ext; have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba]; ring
  map_add' f₁ f₂ := by ext u; rfl
  map_smul' c f := by ext u; rfl
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun u ↦ ?_
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f
        ⟨((a + b) + (b - a) * u.val) / 2,
          ⟨by nlinarith [u.property.1, u.property.2],
            by nlinarith [u.property.1, u.property.2]⟩⟩
    · refine (ContinuousMap.norm_le f (norm_nonneg _)).mpr fun t ↦ ?_
      have hba : 0 < b - a := sub_pos.mpr hab
      have ht_mem : (2 * t.val - (a + b)) / (b - a) ∈ Set.Icc (-1 : ℝ) 1 :=
        ⟨(le_div_iff₀ hba).mpr (by linarith [t.property.1, t.property.2]),
          (div_le_iff₀ hba).mpr (by linarith [t.property.1, t.property.2])⟩
      have heq : ((a + b) + (b - a) * ((2 * t.val - (a + b)) / (b - a))) / 2 = t.val := by
        field_simp [hba.ne']; ring
      have hle := ContinuousMap.norm_coe_le_norm
        (⟨fun u : Set.Icc (-1 : ℝ) 1 ↦ f ⟨((a + b) + (b - a) * u.val) / 2,
          ⟨by nlinarith [u.property.1, u.property.2],
            by nlinarith [u.property.1, u.property.2]⟩⟩, by fun_prop⟩ :
          C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨_, ht_mem⟩
      simpa [heq, Real.norm_eq_abs] using hle

/-- Pointwise evaluation of `Polynomial.Chebyshev.affinePullbackEquiv`. -/
@[simp, grind =]
theorem affinePullbackEquiv_apply (a b : ℝ) (hab : a < b) (f : C(Set.Icc a b, ℝ))
    (u : Set.Icc (-1 : ℝ) 1) :
    affinePullbackEquiv a b hab f u = f ⟨((a + b) + (b - a) * u.val) / 2,
      ⟨by nlinarith [u.property.1, u.property.2],
        by nlinarith [u.property.1, u.property.2]⟩⟩ :=
  rfl

/-- Nodal Lagrange interpolation operator on `C(Set.Icc a b, ℝ)` ($a < b$) at the $(n + 1)$
affine-transplanted first-kind Chebyshev zeros `affineChebyshevZeroNode a b n`. -/
@[expose] noncomputable def affineChebyshevZeroProjector (a b : ℝ) (hab : a < b) (n : ℕ) :
    C(Set.Icc a b, ℝ) →L[ℝ] C(Set.Icc a b, ℝ) :=
  Lagrange.nodalProjector a b (affineChebyshevZeroNode a b n)
    (affineChebyshevZeroNode_mem_Icc hab.le n)

/-- Definitional unfolding of `Polynomial.Chebyshev.affineChebyshevZeroProjector`. -/
theorem affineChebyshevZeroProjector_def (a b : ℝ) (hab : a < b) (n : ℕ) :
    affineChebyshevZeroProjector a b hab n =
      Lagrange.nodalProjector a b (affineChebyshevZeroNode a b n)
        (affineChebyshevZeroNode_mem_Icc hab.le n) :=
  rfl

private lemma eval_basis_affineChebyshevZeroNode (a b : ℝ) (hab : a < b) (n : ℕ)
    (j : Fin (n + 1)) (u : ℝ) :
    (Lagrange.basis Finset.univ (affineChebyshevZeroNode a b n) j).eval
        (((a + b) + (b - a) * u) / 2) =
      (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).eval u := by
  let φ : ℝ[X] := Polynomial.C ((a + b) / 2) + Polynomial.C ((b - a) / 2) * Polynomial.X
  let p : ℝ[X] := (Lagrange.basis Finset.univ (affineChebyshevZeroNode a b n) j).comp φ
  have hφ_deg : φ.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hp_deg : p.natDegree ≤ n := (Polynomial.natDegree_comp_le).trans <|
    (Nat.mul_le_mul (by
      rw [Lagrange.natDegree_basis (injective_affineChebyshevZeroNode hab n).injOn
        (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega) hφ_deg).trans_eq
      (mul_one n)
  have hq_deg : (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).natDegree ≤ n := by
    rw [Lagrange.natDegree_basis (injective_chebyshevZeroNode n).injOn (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]; omega
  have hp_deg_lt : p.degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hp_deg))
  have hq_deg_lt : (Lagrange.basis Finset.univ (chebyshevZeroNode n) j).degree <
      ↑(Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le hq_deg))
  have heq : p = Lagrange.basis Finset.univ (chebyshevZeroNode n) j := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ
      (injective_chebyshevZeroNode n).injOn hp_deg_lt hq_deg_lt fun i _ ↦ ?_
    have hpe : p.eval (chebyshevZeroNode n i) =
        (Lagrange.basis Finset.univ (affineChebyshevZeroNode a b n) j).eval
          (affineChebyshevZeroNode a b n i) := by
      simp only [p, φ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, affineChebyshevZeroNode_def]
      congr 1; ring
    rw [hpe]
    by_cases hij : i = j
    · subst hij
      rw [Lagrange.eval_basis_self (injective_affineChebyshevZeroNode hab n).injOn
          (Finset.mem_univ i),
        Lagrange.eval_basis_self (injective_chebyshevZeroNode n).injOn (Finset.mem_univ i)]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i),
        Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
  have hevu := congr_arg (Polynomial.eval u) heq
  simpa only [p, φ, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X,
    show (a + b) / 2 + (b - a) / 2 * u = ((a + b) + (b - a) * u) / 2 by ring] using hevu

/-- Intertwining of `Polynomial.Chebyshev.affineChebyshevZeroProjector` with
`Polynomial.Chebyshev.chebyshevZeroProjector` under `affinePullbackEquiv`. -/
@[simp, grind =]
theorem affineChebyshevZeroProjector_pullback (a b : ℝ) (hab : a < b) (n : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    affinePullbackEquiv a b hab (affineChebyshevZeroProjector a b hab n f) =
      chebyshevZeroProjector n (affinePullbackEquiv a b hab f) := by
  ext u
  rw [affinePullbackEquiv_apply, affineChebyshevZeroProjector_def, Lagrange.nodalProjector_apply,
    chebyshevZeroProjector_def, Lagrange.nodalProjector_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_basis_affineChebyshevZeroNode a b hab n j u.val]
  congr 1

/-- Affine invariance of the Chebyshev-zero Lebesgue constant:
`lebesgueConstant a b (affineChebyshevZeroNode a b n) =
lebesgueConstant (-1) 1 (chebyshevZeroNode n)`. -/
@[simp, grind =]
theorem lebesgueConstant_affineChebyshevZeroNode {a b : ℝ} (hab : a < b) (n : ℕ) :
    Lagrange.lebesgueConstant a b (affineChebyshevZeroNode a b n) =
      Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) := by
  have h1 : ‖affineChebyshevZeroProjector a b hab n‖ =
      Lagrange.lebesgueConstant a b (affineChebyshevZeroNode a b n) := by
    rw [affineChebyshevZeroProjector_def]
    exact Lagrange.norm_nodalProjector_eq_lebesgueConstant
      (affineChebyshevZeroNode_mem_Icc hab.le n) (injective_affineChebyshevZeroNode hab n)
  have h2 : ‖chebyshevZeroProjector n‖ =
      Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) := by
    rw [chebyshevZeroProjector_def]
    exact Lagrange.norm_nodalProjector_eq_lebesgueConstant
      (chebyshevZeroNode_mem_Icc n) (injective_chebyshevZeroNode n)
  rw [← h1, ← h2]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun f ↦ ?_
    have hnorm := congr_arg norm (affineChebyshevZeroProjector_pullback a b hab n f)
    simp only [(affinePullbackEquiv a b hab).norm_map] at hnorm
    calc ‖affineChebyshevZeroProjector a b hab n f‖
        = ‖chebyshevZeroProjector n (affinePullbackEquiv a b hab f)‖ := hnorm
      _ ≤ ‖chebyshevZeroProjector n‖ * ‖affinePullbackEquiv a b hab f‖ :=
          (chebyshevZeroProjector n).le_opNorm _
      _ = ‖chebyshevZeroProjector n‖ * ‖f‖ := by
          rw [(affinePullbackEquiv a b hab).norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun g ↦ ?_
    let f := (affinePullbackEquiv a b hab).symm g
    have hg : affinePullbackEquiv a b hab f = g := (affinePullbackEquiv a b hab).apply_symm_apply g
    have hnorm := congr_arg norm (affineChebyshevZeroProjector_pullback a b hab n f)
    simp only [(affinePullbackEquiv a b hab).norm_map, hg] at hnorm
    calc ‖chebyshevZeroProjector n g‖
        = ‖affineChebyshevZeroProjector a b hab n f‖ := hnorm.symm
      _ ≤ ‖affineChebyshevZeroProjector a b hab n‖ * ‖f‖ :=
          (affineChebyshevZeroProjector a b hab n).le_opNorm f
      _ = ‖affineChebyshevZeroProjector a b hab n‖ * ‖g‖ := by
          dsimp only [f]
          rw [(affinePullbackEquiv a b hab).symm.norm_map]

/-! ### Uniform Lipschitz and $C^{m,\alpha}$ interpolation error rates -/

/-- **Jackson best uniform polynomial rate for Lipschitz functions**: if `f ∈ C([-1, 1], ℝ)` is
`L`-Lipschitz (`L ≥ 0`), then for every `n : ℕ`,
`Polynomial.bestUniformError (-1) 1 n f ≤ 2 * (2 + Real.sqrt 2) * Real.pi * L / (n + 1)`. -/
theorem bestUniformError_le_of_lipschitz (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hf : ∀ x y : Set.Icc (-1 : ℝ) 1, |f x - f y| ≤ L * |x.val - y.val|) :
    Polynomial.bestUniformError (-1) 1 n f ≤
      2 * (2 + Real.sqrt 2) * Real.pi * L / ((n : ℝ) + 1) := by
  -- Step 1: Pull `f` back via `θ ↦ f (cos θ)` to an `L`-Lipschitz function on `AddCircle (2 * π)`.
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let G : ℝ → ℂ := fun θ ↦ (f ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (f.continuous.comp (Continuous.subtype_mk Real.continuous_cos _))
  let g0 : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.liftPeriodic G hG_per hG_cont
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  have hg0_lip : LipschitzWith Lnn g0 := LipschitzWith.of_dist_le_mul fun x y ↦ by
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    set ybar : AddCircle (2 * Real.pi) := (y₀ : AddCircle (2 * Real.pi))
    change dist (g0 x) (g0 ybar) ≤ ↑Lnn * dist x ybar
    obtain ⟨u, hu_coe, hu_abs⟩ :=
      AddCircle.exists_coe_eq_and_abs_eq_norm (p := 2 * Real.pi) (x - ybar)
    have hx_eq : x = ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, hu_coe]; change x = ybar + (x - ybar); abel
    rw [show dist x ybar = |u| by rw [dist_eq_norm, hu_abs], hx_eq,
      AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
    dsimp only [G, Lnn]
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    simpa [show y₀ + u - y₀ = u by ring] using Real.abs_cos_sub_cos_le (y₀ + u) y₀
  -- Step 2: Apply Jackson's trigonometric theorem and symmetrize into an algebraic polynomial `p`.
  have htrig := AddCircle.bestTrigError_le_of_lipschitzWith n hg0_lip
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq n g0
  let c := (AddCircle.trigPolyBasis (T := 2 * Real.pi) n).repr ⟨Q, hQ_mem⟩
  let p : ℝ[X] := ∑ k : Finset.Icc (-(n : ℤ)) n, (c k).re • T ℝ k.val.natAbs
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n := by
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
    have := Finset.mem_Icc.mp k.property
    exact_mod_cast (show k.val.natAbs ≤ n by omega)
  have hQ_eval : ∀ φ : ℝ, Q (φ : AddCircle (2 * Real.pi)) =
      ∑ k : Finset.Icc (-(n : ℤ)) n, c k * Complex.exp ((k.val : ℂ) * (φ : ℂ) * Complex.I) := by
    intro φ
    have hrepr := congr_arg (fun F : AddCircle.trigPolySubspace (2 * Real.pi) n ↦
      (F : C(AddCircle (2 * Real.pi), ℂ)) (φ : AddCircle (2 * Real.pi)))
      ((AddCircle.trigPolyBasis (T := 2 * Real.pi) n).sum_repr ⟨Q, hQ_mem⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
      FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddCircle.coe_trigPolyBasis] at hrepr
    rw [hrepr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.fourier_coe_apply]; congr 2
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  -- Step 3: Transfer the trigonometric approximation error `‖g0 - Q‖` to `‖f - p‖`.
  have hp_norm : ‖f - p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ ‖g0 - Q‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
    set θ : ℝ := Real.arccos x.val
    have hcosθ : Real.cos θ = x.val := Real.cos_arccos x.property.1 x.property.2
    have hp_cos : p.eval (Real.cos θ) =
        ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re := by
      rw [hQ_eval θ, hQ_eval (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hT_cos : (T ℝ k.val.natAbs).eval (Real.cos θ) = Real.cos ((k.val : ℝ) * θ) := by
        rw [T_real_cos]
        rcases le_or_gt 0 k.val with hk0 | hk0
        · rw [show ((k.val.natAbs : ℤ) : ℝ) = (k.val : ℝ) by rw [Int.natAbs_of_nonneg hk0]]
        · rw [show ((k.val.natAbs : ℤ) : ℝ) = -(k.val : ℝ) by
            exact_mod_cast Int.ofNat_natAbs_of_nonpos hk0.le, neg_mul, Real.cos_neg]
      rw [hT_cos]
      have hexp : (c k * Complex.exp ((k.val : ℂ) * (θ : ℂ) * Complex.I) +
            c k * Complex.exp ((k.val : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I)) / 2 =
          c k * (Real.cos ((k.val : ℝ) * θ) : ℂ) := by
        rw [← mul_add, mul_div_assoc]; congr 1
        set ψ : ℂ := (((k.val : ℝ) * θ : ℝ) : ℂ)
        rw [Complex.ofReal_neg,
          show (k.val : ℂ) * (θ : ℂ) * Complex.I = ψ * Complex.I by
            dsimp only [ψ]; push_cast; ring,
          show (k.val : ℂ) * -(θ : ℂ) * Complex.I = -ψ * Complex.I by
            dsimp only [ψ]; push_cast; ring,
          Complex.ofReal_cos, show (((k.val : ℝ) * θ : ℝ) : ℂ) = ψ from rfl, Complex.cos]
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have herr : ∀ φ : ℝ, ‖G φ - Q (φ : AddCircle (2 * Real.pi))‖ ≤ ‖g0 - Q‖ := fun φ ↦ by
      rw [← AddCircle.liftPeriodic_coe G hG_per hG_cont φ]
      exact ContinuousMap.norm_coe_le_norm (g0 - Q) (φ : AddCircle (2 * Real.pi))
    have hfx : f x = f ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ := by
      congr 1; exact Subtype.ext hcosθ.symm
    have hsub : f x - p.eval x.val =
        (((G θ - Q (θ : AddCircle (2 * Real.pi))) +
          (G (-θ) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2).re := by
      have hG_neg : G (-θ) = G θ := by simp [G, Real.cos_neg]
      rw [← hcosθ, hp_cos, hfx, hG_neg]
      change _ = (((G θ - Q (θ : AddCircle (2 * Real.pi))) +
          (G θ - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2).re
      rw [show ((G θ - Q (θ : AddCircle (2 * Real.pi))) +
          (G θ - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2 =
        G θ - (Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2 by
          ring, Complex.sub_re]
      simp [G]
    simp only [sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, Real.norm_eq_abs, hsub]
    refine ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_div, Complex.norm_ofNat])).trans ?_
    exact (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (herr θ) (herr (-θ))))
      two_pos.le).trans_eq (by ring)
  -- Step 4: Conclude the best uniform polynomial approximation bound.
  have hQ_ub : ‖g0 - Q‖ ≤ 2 * (2 + Real.sqrt 2) * Real.pi * L / ((n : ℝ) + 1) := by
    rw [hQ_err]
    exact htrig.trans_eq (by rw [show (Lnn : ℝ) = L from rfl]; ring)
  exact ((Polynomial.bestUniformError_le_of_mem_degreeLE f hp_mem).trans hp_norm).trans hQ_ub

/-- **Lipschitz error bound for first-kind Chebyshev-zero interpolation on `[-1, 1]`**. -/
theorem norm_sub_chebyshevZeroProjector_le_of_lipschitz (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (hf : ∀ x y : Set.Icc (-1 : ℝ) 1, |f x - f y| ≤ L * |x.val - y.val|) :
    ‖f - chebyshevZeroProjector n f‖ ≤
      (1 + Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n)) *
        (2 * (2 + Real.sqrt 2) * Real.pi * L / ((n : ℝ) + 1)) := by
  have hquasi := Lagrange.norm_sub_nodalProjector_le (chebyshevZeroNode_mem_Icc n)
    (injective_chebyshevZeroNode n) f
  rw [← chebyshevZeroProjector_def] at hquasi
  exact hquasi.trans (mul_le_mul_of_nonneg_left (bestUniformError_le_of_lipschitz n hL f hf)
    (by linarith [Lagrange.lebesgueConstant_nonneg (-1) 1 (chebyshevZeroNode n)]))

/-- **Explicit logarithmic Lipschitz bound for first-kind Chebyshev-zero interpolation on
`[-1, 1]`**: there exists `C > 0` such that for all `n : ℕ`, `L ≥ 0`, and `L`-Lipschitz
`f ∈ C([-1, 1], ℝ)`,
`‖f - chebyshevZeroProjector n f‖ ≤ C * L * (1 + log (n + 1)) / (n + 1)`. -/
theorem norm_sub_chebyshevZeroProjector_le_of_lipschitz_log :
    ∃ C > 0, ∀ (n : ℕ) (L : ℝ), 0 ≤ L → ∀ f : C(Set.Icc (-1 : ℝ) 1, ℝ),
      (∀ x y : Set.Icc (-1 : ℝ) 1, |f x - f y| ≤ L * |x.val - y.val|) →
      ‖f - chebyshevZeroProjector n f‖ ≤ C * L * (1 + Real.log (n + 1 : ℝ)) / ((n : ℝ) + 1) := by
  obtain ⟨C₁, hC₁, hLeb⟩ := exists_lebesgueConstant_chebyshevZeroNode_le
  refine ⟨(1 + C₁) * (2 * (2 + Real.sqrt 2) * Real.pi), by positivity, fun n L hL f hf ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (n + 1 : ℝ) := Real.log_nonneg (by linarith)
  have h1 : 1 + Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤
      (1 + C₁) * (1 + Real.log (n + 1 : ℝ)) := by
    have := hLeb n; nlinarith
  have hbd := norm_sub_chebyshevZeroProjector_le_of_lipschitz n hL f hf
  refine hbd.trans ?_
  calc (1 + Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n)) *
        (2 * (2 + Real.sqrt 2) * Real.pi * L / ((n : ℝ) + 1))
      ≤ ((1 + C₁) * (1 + Real.log (n + 1 : ℝ))) *
          (2 * (2 + Real.sqrt 2) * Real.pi * L / ((n : ℝ) + 1)) := by gcongr
    _ = ((1 + C₁) * (2 * (2 + Real.sqrt 2) * Real.pi)) * L *
          (1 + Real.log (n + 1 : ℝ)) / ((n : ℝ) + 1) := by ring

/-- **Explicit interval Lipschitz rate for `affineChebyshevZeroProjector` on `[a, b]`**:
there exists `C > 0` such that for all `a < b`, `n : ℕ`, `L ≥ 0`, and `L`-Lipschitz
`f ∈ C([a, b], ℝ)`,
`‖f - affineChebyshevZeroProjector a b hab n f‖ ≤
C * (b - a) * L * (1 + log (n + 1)) / (2 * (n + 1))`. -/
theorem norm_sub_affineChebyshevZeroProjector_le_of_lipschitz :
    ∃ C > 0, ∀ {a b : ℝ} (hab : a < b) (n : ℕ) (L : ℝ), 0 ≤ L → ∀ f : C(Set.Icc a b, ℝ),
      (∀ x y : Set.Icc a b, |f x - f y| ≤ L * |x.val - y.val|) →
      ‖f - affineChebyshevZeroProjector a b hab n f‖ ≤
        C * (b - a) * L * (1 + Real.log (n + 1 : ℝ)) / (2 * ((n : ℝ) + 1)) := by
  obtain ⟨C, hC, hbd⟩ := norm_sub_chebyshevZeroProjector_le_of_lipschitz_log
  refine ⟨C, hC, fun {a b} hab n L hL f hf ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnorm : ‖f - affineChebyshevZeroProjector a b hab n f‖ =
      ‖affinePullbackEquiv a b hab f -
        chebyshevZeroProjector n (affinePullbackEquiv a b hab f)‖ := by
    rw [← affineChebyshevZeroProjector_pullback, ← map_sub,
      (affinePullbackEquiv a b hab).norm_map]
  rw [hnorm]
  have hlip : ∀ u v : Set.Icc (-1 : ℝ) 1,
      |affinePullbackEquiv a b hab f u - affinePullbackEquiv a b hab f v| ≤
        ((b - a) / 2 * L) * |u.val - v.val| := fun u v ↦ by
    rw [affinePullbackEquiv_apply, affinePullbackEquiv_apply]
    refine (hf _ _).trans_eq ?_
    have hdiff : ((a + b) + (b - a) * u.val) / 2 - ((a + b) + (b - a) * v.val) / 2 =
        ((b - a) / 2) * (u.val - v.val) := by ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hba two_pos)]
    ring
  have hsub := hbd n ((b - a) / 2 * L) (mul_nonneg (div_pos hba two_pos).le hL)
    (affinePullbackEquiv a b hab f) hlip
  exact hsub.trans_eq (by
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hn1])

/-- **Uniform $C^{m,\alpha}$ interpolation rate for `chebyshevZeroProjector`**:
for every $m \in \mathbb{N}$ and $\alpha > 0$, there exists $C > 0$ such that for every
$\kappa \ge 0$, every $f \in C^m([-1, 1])$ with $\alpha$-Hölder $m$-th within-interval derivative
of constant $\kappa$, and every $n \ge \max(1, m)$,
`‖f - chebyshevZeroProjector n f‖ ≤ C * κ * (1 + log n) / n^{m + α}`. -/
theorem exists_norm_sub_chebyshevZeroProjector_le_of_holder (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (κ : ℝ), 0 ≤ κ →
      (hf : ContDiffOn ℝ m f (Set.Icc (-1) 1)) →
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ z' ∈ Set.Icc (-1 : ℝ) 1,
        |iteratedDerivWithin m f (Set.Icc (-1) 1) z -
          iteratedDerivWithin m f (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| ^ α) →
      ∀ n : ℕ, max 1 m ≤ n →
        ‖(⟨fun x ↦ f x.val,
            hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
          chebyshevZeroProjector n
            ⟨fun x ↦ f x.val,
              hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩‖ ≤
          C * κ * (1 + Real.log n) / (n : ℝ) ^ ((m : ℝ) + α) := by
  obtain ⟨C₁, hC₁, hLeb⟩ := exists_lebesgueConstant_chebyshevZeroNode_le
  obtain ⟨C₂, hC₂, hJack⟩ := exists_bestUniformError_le_of_iteratedDeriv_holder m hα
  refine ⟨(1 + 2 * C₁) * C₂, by positivity, fun f κ hκ hf hH n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 m).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge_one
  let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val,
      hf.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property⟩
  have hquasi := Lagrange.norm_sub_nodalProjector_le (chebyshevZeroNode_mem_Icc n)
    (injective_chebyshevZeroNode n) f_cont
  rw [← chebyshevZeroProjector_def] at hquasi
  have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
    have hle : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hlog2 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul two_ne_zero hn_pos.ne'
      _ ≤ 1 + Real.log (n : ℝ) := by linarith
  have h1 : 1 + Lagrange.lebesgueConstant (-1) 1 (chebyshevZeroNode n) ≤
      (1 + 2 * C₁) * (1 + Real.log (n : ℝ)) := by
    have hL := hLeb n
    have : 1 + Real.log ((n : ℝ) + 1) ≤ 2 * (1 + Real.log (n : ℝ)) := by linarith
    nlinarith
  exact (hquasi.trans (mul_le_mul h1 (hJack f κ hκ hf hH n hn)
    (Polynomial.bestUniformError_nonneg (-1) 1 n f_cont) (by positivity))).trans_eq (by ring)

end Polynomial.Chebyshev

end
