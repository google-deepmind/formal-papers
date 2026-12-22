/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Coefficient Norms, Cauchy Root Bounds, and Lagrange Interpolation on Integer Polynomials

This module develops quantitative coefficientwise $\ell^\infty$ and $\ell^1$ norms on univariate
integer polynomials `ℤ[X]`, together with Cauchy's root bound for monic integer polynomials, an
explicit exponential coefficient bound for monic Euclidean remainders `p %ₘ f`, and an explicit
coefficient bound for integer polynomials recovered by Lagrange interpolation from their values at
the complex roots of a squarefree monic modulus. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.polyNormInf`: the $\ell^\infty$ coefficient norm
  `p.support.sup fun k ↦ (p.coeff k).natAbs` on `Polynomial ℤ`.
* `PaperLib.Polynomial.polyNormOne`: the $\ell^1$ coefficient norm
  `∑ k ∈ p.support, (p.coeff k).natAbs` on `Polynomial ℤ`.
* `PaperLib.Polynomial.lagrangeBound`: explicit natural-number bound for Lagrange interpolation
  coefficients from complex root bounds and a Bézout cofactor.

## Main results

* `PaperLib.Polynomial.polyNormInf_def`, `PaperLib.Polynomial.polyNormInf_zero`,
  `PaperLib.Polynomial.polyNormOne_def`: definitional equations and zero simplification.
* `PaperLib.Polynomial.natAbs_coeff_le_polyNormInf`, `PaperLib.Polynomial.polyNormInf_le_iff`,
  `PaperLib.Polynomial.polyNormInf_le_polyNormOne`, `PaperLib.Polynomial.polyNormInf_add_le`,
  `PaperLib.Polynomial.polyNormInf_mul_le`: basic $\ell^\infty$/$\ell^1$ inequalities.
* `PaperLib.Polynomial.norm_eval_poly_le`: complex evaluation bound
  `‖p(z)‖ ≤ polyNormOne p * (max 1 ‖z‖) ^ p.natDegree`.
* `PaperLib.Polynomial.cauchy_root_bound`: Cauchy's root bound `‖z‖ ≤ 1 + polyNormInf f` for any
  complex root `z` of a monic `f : Polynomial ℤ`.
* `PaperLib.Polynomial.modByMonic_normInf_bound`: explicit coefficient bound for `p %ₘ f` when `f`
  is monic.
* `PaperLib.Polynomial.lagrangeBound_def`, `PaperLib.Polynomial.lagrange_normInf_bound`: explicit
  coefficient bound for `β : Polynomial ℤ` of degree `< deg f_red` from bounds on `‖β(z)‖` at the
  complex roots of a squarefree monic `f_red` with Bézout witness `a * f_red + b * f_red' = C c`.

## References

* Serge Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics, Vol. 211, Springer, New
  York, 2002, doi:10.1007/978-1-4613-0041-0.
* Morris Marden, *Geometry of Polynomials*, 2nd ed., Mathematical Surveys, No. 3, Amer. Math.
  Soc., Providence, RI, 1966, doi:10.1090/surv/003.
* Juemin Lin, Jianchun Wu, *Deciding whether a mapping torus is of full rank*, arXiv:2306.07602
  (2023) (source licensed under CC BY 4.0).

## Tags

polynomial, coefficient norm, Cauchy root bound, polynomial remainder, Lagrange interpolation
-/

public section

namespace PaperLib.Polynomial

/-- The $\ell^\infty$ coefficient norm of an integer polynomial `p : Polynomial ℤ`. -/
@[expose] def polyNormInf (p : _root_.Polynomial ℤ) : ℕ :=
  p.support.sup fun k ↦ (p.coeff k).natAbs

/-- The $\ell^1$ coefficient norm of an integer polynomial `p : Polynomial ℤ`. -/
@[expose] def polyNormOne (p : _root_.Polynomial ℤ) : ℕ :=
  ∑ k ∈ p.support, (p.coeff k).natAbs

/-- Definitional formula for `PaperLib.Polynomial.polyNormInf`. -/
theorem polyNormInf_def (p : _root_.Polynomial ℤ) :
    polyNormInf p = p.support.sup fun k ↦ (p.coeff k).natAbs := rfl

/-- The $\ell^\infty$ coefficient norm of the zero polynomial is `0`. -/
@[simp] theorem polyNormInf_zero : polyNormInf 0 = 0 := by
  simp [polyNormInf]

/-- Definitional formula for `PaperLib.Polynomial.polyNormOne`. -/
theorem polyNormOne_def (p : _root_.Polynomial ℤ) :
    polyNormOne p = ∑ k ∈ p.support, (p.coeff k).natAbs := rfl

/-- Every coefficient of `p` has absolute value at most `polyNormInf p`. -/
theorem natAbs_coeff_le_polyNormInf (p : _root_.Polynomial ℤ) (k : ℕ) :
    (p.coeff k).natAbs ≤ polyNormInf p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun j ↦ (p.coeff j).natAbs) hk
  · rw [_root_.Polynomial.notMem_support_iff.mp hk]
    simp

/-- Characterization of `polyNormInf p ≤ B`. -/
theorem polyNormInf_le_iff {p : _root_.Polynomial ℤ} {B : ℕ} :
    polyNormInf p ≤ B ↔ ∀ k : ℕ, (p.coeff k).natAbs ≤ B := by
  constructor
  · intro h k
    exact (natAbs_coeff_le_polyNormInf p k).trans h
  · intro h
    exact Finset.sup_le fun k _ ↦ h k

/-- The $\ell^\infty$ coefficient norm is at most the $\ell^1$ coefficient norm. -/
theorem polyNormInf_le_polyNormOne (p : _root_.Polynomial ℤ) : polyNormInf p ≤ polyNormOne p :=
  polyNormInf_le_iff.mpr fun k ↦ by
    by_cases hk : k ∈ p.support
    · exact Finset.single_le_sum
        (f := fun j ↦ (p.coeff j).natAbs) (fun _ _ ↦ Nat.zero_le _) hk
    · rw [_root_.Polynomial.notMem_support_iff.mp hk]
      simp

/-- Triangle inequality for `polyNormInf`. -/
theorem polyNormInf_add_le (p q : _root_.Polynomial ℤ) :
    polyNormInf (p + q) ≤ polyNormInf p + polyNormInf q :=
  polyNormInf_le_iff.mpr fun k ↦ by
    rw [_root_.Polynomial.coeff_add]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (natAbs_coeff_le_polyNormInf p k) (natAbs_coeff_le_polyNormInf q k))

private lemma natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma abs_intCast_real (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Submultiplicativity-type product bound `polyNormInf (p * q) ≤ polyNormOne p * polyNormInf q`. -/
theorem polyNormInf_mul_le (p q : _root_.Polynomial ℤ) :
    polyNormInf (p * q) ≤ polyNormOne p * polyNormInf q :=
  polyNormInf_le_iff.mpr fun k ↦ by
    rw [_root_.Polynomial.coeff_mul]
    calc
      (∑ x ∈ Finset.antidiagonal k, p.coeff x.fst * q.coeff x.snd).natAbs
        ≤ ∑ x ∈ Finset.antidiagonal k, (p.coeff x.fst * q.coeff x.snd).natAbs :=
          natAbs_sum_le _ _
      _ ≤ ∑ x ∈ Finset.antidiagonal k, (p.coeff x.fst).natAbs * polyNormInf q := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul_left _ (natAbs_coeff_le_polyNormInf q x.snd)
      _ = (∑ x ∈ Finset.antidiagonal k, (p.coeff x.fst).natAbs) * polyNormInf q := by
          rw [Finset.sum_mul]
      _ ≤ polyNormOne p * polyNormInf q := by
          refine Nat.mul_le_mul_right _ ?_
          have hsub :
              (Finset.antidiagonal k).filter (fun x ↦ x.fst ∈ p.support) ⊆
                (p.support.image fun a ↦ (a, k - a)) := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hanti, hsupp⟩
            have hsum : x.fst + x.snd = k := Finset.mem_antidiagonal.mp hanti
            refine Finset.mem_image.mpr ⟨x.fst, hsupp, Prod.ext rfl (by omega)⟩
          calc
            ∑ x ∈ Finset.antidiagonal k, (p.coeff x.fst).natAbs
              = ∑ x ∈ (Finset.antidiagonal k).filter (fun x ↦ x.fst ∈ p.support),
                  (p.coeff x.fst).natAbs := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
                have hns : x.fst ∉ p.support := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hx, hs⟩)
                simp [_root_.Polynomial.notMem_support_iff.mp hns]
            _ ≤ ∑ x ∈ p.support.image (fun a ↦ (a, k - a)), (p.coeff x.fst).natAbs :=
                Finset.sum_le_sum_of_subset hsub
            _ ≤ ∑ a ∈ p.support, (p.coeff a).natAbs := by
                rw [Finset.sum_image (fun a _ b _ hab ↦ by simpa using congrArg Prod.fst hab)]

/-- Evaluation norm bound for an integer polynomial at a complex number `z`. -/
theorem norm_eval_poly_le (p : _root_.Polynomial ℤ) (z : ℂ) :
    ‖_root_.Polynomial.eval z (p.map (Int.castRingHom ℂ))‖ ≤
      (polyNormOne p : ℝ) * (max 1 ‖z‖) ^ p.natDegree := by
  rw [_root_.Polynomial.eval_eq_sum_range,
    _root_.Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have h1 : ∀ k ∈ Finset.range (p.natDegree + 1),
      ‖(p.map (Int.castRingHom ℂ)).coeff k * z ^ k‖ ≤
        ((p.coeff k).natAbs : ℝ) * (max 1 ‖z‖) ^ p.natDegree := fun k hk ↦ by
    have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, _root_.Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast,
      norm_pow, abs_intCast_real]
    have hpow : ‖z‖ ^ k ≤ (max 1 ‖z‖) ^ p.natDegree :=
      (pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) k).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖z‖) hk_le)
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  calc
    ‖∑ k ∈ Finset.range (p.natDegree + 1), (p.map (Int.castRingHom ℂ)).coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1),
          ‖(p.map (Int.castRingHom ℂ)).coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1),
          ((p.coeff k).natAbs : ℝ) * (max 1 ‖z‖) ^ p.natDegree := Finset.sum_le_sum h1
    _ = (∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k).natAbs : ℝ)) *
          (max 1 ‖z‖) ^ p.natDegree := by rw [Finset.sum_mul]
    _ = (polyNormOne p : ℝ) * (max 1 ‖z‖) ^ p.natDegree := by
        congr 1
        rw [polyNormOne, Nat.cast_sum]
        symm
        refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (_root_.Polynomial.le_natDegree_of_mem_supp k hk)))
          fun k _ hnot ↦ ?_
        simp [_root_.Polynomial.notMem_support_iff.mp hnot]

/-- **Cauchy's Root Bound**: every complex root `z` of a monic integer polynomial `f` satisfies
`‖z‖ ≤ 1 + polyNormInf f`. -/
theorem cauchy_root_bound {f : _root_.Polynomial ℤ} (hf : f.Monic) {z : ℂ}
    (hz : _root_.Polynomial.eval z (f.map (Int.castRingHom ℂ)) = 0) :
    ‖z‖ ≤ 1 + (polyNormInf f : ℝ) := by
  by_cases hle1 : ‖z‖ ≤ 1
  · linarith [Nat.cast_nonneg (α := ℝ) (polyNormInf f)]
  · push Not at hle1
    set d := f.natDegree
    have hdeg : (f.map (Int.castRingHom ℂ)).natDegree = d :=
      _root_.Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    rw [_root_.Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ] at hz
    have hlead : (f.map (Int.castRingHom ℂ)).coeff d = 1 := by
      rw [_root_.Polynomial.coeff_map, Int.coe_castRingHom, show f.coeff d = 1 from hf.leadingCoeff]
      simp
    rw [hlead, one_mul] at hz
    have hzpow :
        z ^ d = -∑ k ∈ Finset.range d, (f.map (Int.castRingHom ℂ)).coeff k * z ^ k :=
      eq_neg_of_add_eq_zero_right hz
    have hnorm : ‖z‖ ^ d ≤ (polyNormInf f : ℝ) * ∑ k ∈ Finset.range d, ‖z‖ ^ k := by
      calc
        ‖z‖ ^ d = ‖z ^ d‖ := (norm_pow z d).symm
        _ = ‖∑ k ∈ Finset.range d, (f.map (Int.castRingHom ℂ)).coeff k * z ^ k‖ := by
            rw [hzpow, norm_neg]
        _ ≤ ∑ k ∈ Finset.range d, ‖(f.map (Int.castRingHom ℂ)).coeff k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range d, (polyNormInf f : ℝ) * ‖z‖ ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, _root_.Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast,
              norm_pow, abs_intCast_real]
            have hle : ((f.coeff k).natAbs : ℝ) ≤ (polyNormInf f : ℝ) := by
              exact_mod_cast natAbs_coeff_le_polyNormInf f k
            exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z) k)
        _ = (polyNormInf f : ℝ) * ∑ k ∈ Finset.range d, ‖z‖ ^ k := by rw [Finset.mul_sum]
    have hgeom : (‖z‖ - 1) * ∑ k ∈ Finset.range d, ‖z‖ ^ k = ‖z‖ ^ d - 1 := by
      simpa using mul_geom_sum ‖z‖ d
    have hpos : 0 < ‖z‖ - 1 := sub_pos.mpr hle1
    have hmul : (‖z‖ - 1) * ‖z‖ ^ d ≤ (polyNormInf f : ℝ) * (‖z‖ ^ d - 1) := by
      calc
        (‖z‖ - 1) * ‖z‖ ^ d
          ≤ (‖z‖ - 1) * ((polyNormInf f : ℝ) * ∑ k ∈ Finset.range d, ‖z‖ ^ k) :=
            mul_le_mul_of_nonneg_left hnorm hpos.le
        _ = (polyNormInf f : ℝ) * ((‖z‖ - 1) * ∑ k ∈ Finset.range d, ‖z‖ ^ k) := by ring
        _ = (polyNormInf f : ℝ) * (‖z‖ ^ d - 1) := by rw [hgeom]
    have hzd : 0 < ‖z‖ ^ d := pow_pos (by linarith) d
    have hmul2 : (‖z‖ - 1) * ‖z‖ ^ d ≤ (polyNormInf f : ℝ) * ‖z‖ ^ d :=
      hmul.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have hsub : ‖z‖ - 1 ≤ (polyNormInf f : ℝ) := le_of_mul_le_mul_right hmul2 hzd
    linarith

private lemma mul_modByMonic_self_eq_zero {f : _root_.Polynomial ℤ} (hf : f.Monic)
    (q : _root_.Polynomial ℤ) : (q * f) %ₘ f = 0 :=
  (_root_.Polynomial.modByMonic_eq_zero_iff_dvd hf).mpr ⟨q, mul_comm q f⟩

/-- Explicit coefficient bound for monic polynomial remainder `p %ₘ f`. -/
theorem modByMonic_normInf_bound {f : _root_.Polynomial ℤ} (hf : f.Monic)
    (p : _root_.Polynomial ℤ) :
    polyNormInf (p %ₘ f) ≤ polyNormInf p * (1 + polyNormInf f) ^ (p.natDegree + 1) := by
  suffices hmain : ∀ (m : ℕ) (p : _root_.Polynomial ℤ), p.natDegree ≤ m →
      polyNormInf (p %ₘ f) ≤ polyNormInf p * (1 + polyNormInf f) ^ (m + 1) from
    hmain p.natDegree p le_rfl
  intro m
  induction m with
  | zero =>
    intro p hp
    rcases Nat.eq_zero_or_pos f.natDegree with hf0 | hfpos
    · have hf1 : f = 1 := _root_.Polynomial.eq_one_of_monic_natDegree_zero hf hf0
      subst hf1
      simp
    · have hlt : p.degree < f.degree := by
        rw [_root_.Polynomial.degree_eq_natDegree hf.ne_zero]
        exact lt_of_le_of_lt _root_.Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (show p.natDegree < f.natDegree by omega))
      rw [(_root_.Polynomial.modByMonic_eq_self_iff hf).mpr hlt]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  | succ m ih =>
    intro p hp
    by_cases hlt : p.natDegree < f.natDegree
    · have hdeg : p.degree < f.degree := by
        rw [_root_.Polynomial.degree_eq_natDegree hf.ne_zero]
        exact lt_of_le_of_lt _root_.Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
      rw [(_root_.Polynomial.modByMonic_eq_self_iff hf).mpr hdeg]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    · rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · rcases Nat.eq_zero_or_pos f.natDegree with hf0 | hfpos
        · have hf1 : f = 1 := _root_.Polynomial.eq_one_of_monic_natDegree_zero hf hf0
          subst hf1
          simp
        · set k := p.natDegree - f.natDegree
          let p' : _root_.Polynomial ℤ :=
            p - _root_.Polynomial.C p.leadingCoeff * _root_.Polynomial.X ^ k * f
          have hmod_eq : p' %ₘ f = p %ₘ f := by
            have hsub :
                p' = p + -(_root_.Polynomial.C p.leadingCoeff * _root_.Polynomial.X ^ k) * f := by
              simp [p', sub_eq_add_neg]
            rw [hsub, _root_.Polynomial.add_modByMonic, mul_modByMonic_self_eq_zero hf, add_zero]
          have hp'_deg : p'.natDegree ≤ m := by
            by_cases hle : p.natDegree ≤ m
            · refine le_trans ?_ hle
              refine _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
              have hj1 : p.coeff j = 0 := _root_.Polynomial.coeff_eq_zero_of_natDegree_lt hj
              have hj2 :
                  (_root_.Polynomial.C p.leadingCoeff *
                    _root_.Polynomial.X ^ k * f).coeff j = 0 := by
                apply _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
                calc
                  (_root_.Polynomial.C p.leadingCoeff * _root_.Polynomial.X ^ k * f).natDegree
                    ≤ (_root_.Polynomial.C p.leadingCoeff * _root_.Polynomial.X ^ k).natDegree +
                        f.natDegree := _root_.Polynomial.natDegree_mul_le
                  _ ≤ k + f.natDegree := Nat.add_le_add_right
                      ((_root_.Polynomial.natDegree_C_mul_le _ _).trans (by simp)) _
                  _ = p.natDegree := by omega
                  _ < j := hj
              simp only [p', _root_.Polynomial.coeff_sub, hj1, hj2, sub_self]
            · have hpeq : p.natDegree = m + 1 := by omega
              refine _root_.Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
              rcases Nat.eq_or_lt_of_le (show m + 1 ≤ j by omega) with rfl | hgt
              · simp only [p', _root_.Polynomial.coeff_sub]
                have h1 : p.coeff (m + 1) = p.leadingCoeff := by
                  rw [← hpeq]
                  rfl
                have h2 :
                    (_root_.Polynomial.C p.leadingCoeff *
                      _root_.Polynomial.X ^ k * f).coeff (m + 1) = p.leadingCoeff := by
                  rw [mul_assoc, _root_.Polynomial.coeff_C_mul, _root_.Polynomial.coeff_X_pow_mul']
                  have hle_k : k ≤ m + 1 := by omega
                  simp only [hle_k, ↓reduceIte, show m + 1 - k = f.natDegree by omega]
                  rw [show f.coeff f.natDegree = 1 from hf.leadingCoeff, mul_one]
                rw [h1, h2, sub_self]
              · have hj1 : p.coeff j = 0 :=
                  _root_.Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                have hj2 :
                    (_root_.Polynomial.C p.leadingCoeff *
                      _root_.Polynomial.X ^ k * f).coeff j = 0 := by
                  apply _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
                  calc
                    (_root_.Polynomial.C p.leadingCoeff * _root_.Polynomial.X ^ k * f).natDegree
                      ≤ (_root_.Polynomial.C p.leadingCoeff * _root_.Polynomial.X ^ k).natDegree +
                          f.natDegree := _root_.Polynomial.natDegree_mul_le
                    _ ≤ k + f.natDegree := Nat.add_le_add_right
                        ((_root_.Polynomial.natDegree_C_mul_le _ _).trans (by simp)) _
                    _ = m + 1 := by omega
                    _ < j := hgt
                simp only [p', _root_.Polynomial.coeff_sub, hj1, hj2, sub_self]
          have hp'_norm : polyNormInf p' ≤ polyNormInf p * (1 + polyNormInf f) := by
            refine polyNormInf_le_iff.mpr fun j ↦ ?_
            simp only [p', _root_.Polynomial.coeff_sub, mul_assoc, _root_.Polynomial.coeff_C_mul,
              _root_.Polynomial.coeff_X_pow_mul']
            have hlead : p.leadingCoeff.natAbs ≤ polyNormInf p :=
              natAbs_coeff_le_polyNormInf p p.natDegree
            have hpj : (p.coeff j).natAbs ≤ polyNormInf p := natAbs_coeff_le_polyNormInf p j
            split_ifs with hkj
            · calc
                (p.coeff j - p.leadingCoeff * f.coeff (j - k)).natAbs
                  ≤ (p.coeff j).natAbs + (p.leadingCoeff * f.coeff (j - k)).natAbs :=
                    Int.natAbs_sub_le _ _
                _ ≤ polyNormInf p + polyNormInf p * polyNormInf f := by
                    rw [Int.natAbs_mul]
                    exact Nat.add_le_add hpj
                      (Nat.mul_le_mul hlead (natAbs_coeff_le_polyNormInf f _))
                _ = polyNormInf p * (1 + polyNormInf f) := by ring
            · simp only [mul_zero, sub_zero]
              exact hpj.trans (Nat.le_mul_of_pos_right _ (by omega))
          rw [← hmod_eq]
          calc
            polyNormInf (p' %ₘ f)
              ≤ polyNormInf p' * (1 + polyNormInf f) ^ (m + 1) := ih p' hp'_deg
            _ ≤ polyNormInf p * (1 + polyNormInf f) * (1 + polyNormInf f) ^ (m + 1) :=
                Nat.mul_le_mul_right _ hp'_norm
            _ = polyNormInf p * (1 + polyNormInf f) ^ (m + 1 + 1) := by ring

/-- Explicit Lagrange interpolation coefficient bound from complex root values. -/
@[expose] def lagrangeBound (f_red b : _root_.Polynomial ℤ) (B_root : ℕ) : ℕ :=
  let R := 1 + polyNormInf f_red
  f_red.natDegree * B_root * (polyNormOne b * R ^ b.natDegree) *
    (polyNormOne f_red * R ^ f_red.natDegree)

/-- Definitional formula for `PaperLib.Polynomial.lagrangeBound`. -/
theorem lagrangeBound_def (f_red b : _root_.Polynomial ℤ) (B_root : ℕ) :
    lagrangeBound f_red b B_root =
      f_red.natDegree * B_root * (polyNormOne b * (1 + polyNormInf f_red) ^ b.natDegree) *
        (polyNormOne f_red * (1 + polyNormInf f_red) ^ f_red.natDegree) := rfl

/-- **Lagrange Interpolation Bound**: if `f_red : ℤ[X]` is monic with Bézout witness
`a * f_red + b * f_red' = C c` (`c ≥ 1`) and `β : ℤ[X]` has `deg β < deg f_red` and satisfies
`‖β(z)‖ ≤ B_root` at every complex root `z` of `f_red`, then
`polyNormInf β ≤ lagrangeBound f_red b B_root`. -/
theorem lagrange_normInf_bound {f_red a b : _root_.Polynomial ℤ} (hf : f_red.Monic)
    (hd : 1 ≤ f_red.natDegree) {c : ℕ} (hc : 1 ≤ c)
    (hbez : a * f_red + b * _root_.Polynomial.derivative f_red = _root_.Polynomial.C (c : ℤ))
    {β : _root_.Polynomial ℤ} (hβ_deg : β.degree < f_red.degree) {B_root : ℕ}
    (hβ_bound : ∀ z : ℂ, _root_.Polynomial.eval z (f_red.map (Int.castRingHom ℂ)) = 0 →
      ‖_root_.Polynomial.eval z (β.map (Int.castRingHom ℂ))‖ ≤ (B_root : ℝ)) :
    polyNormInf β ≤ lagrangeBound f_red b B_root := by
  let fℂ : _root_.Polynomial ℂ := f_red.map (Int.castRingHom ℂ)
  let βℂ : _root_.Polynomial ℂ := β.map (Int.castRingHom ℂ)
  let aℂ : _root_.Polynomial ℂ := a.map (Int.castRingHom ℂ)
  let bℂ : _root_.Polynomial ℂ := b.map (Int.castRingHom ℂ)
  have hfℂ_monic : fℂ.Monic := hf.map (Int.castRingHom ℂ)
  have hfℂ_splits : fℂ.Splits := IsAlgClosed.splits fℂ
  have hfℂ_prod : fℂ = (fℂ.roots.map fun z ↦ _root_.Polynomial.X - _root_.Polynomial.C z).prod :=
    hfℂ_splits.eq_prod_roots_of_monic hfℂ_monic
  have hfℂ_deg : fℂ.natDegree = f_red.natDegree :=
    _root_.Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  have hbezℂ : aℂ * fℂ + bℂ * _root_.Polynomial.derivative fℂ = _root_.Polynomial.C (c : ℂ) := by
    have h := congrArg (_root_.Polynomial.map (Int.castRingHom ℂ)) hbez
    simpa [aℂ, bℂ, fℂ, _root_.Polynomial.derivative_map] using h
  have hderiv_ne :
      ∀ z ∈ fℂ.roots, _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ) ≠ 0 := by
    intro z hz h0
    have hfz : _root_.Polynomial.eval z fℂ = 0 :=
      (_root_.Polynomial.mem_roots hfℂ_monic.ne_zero).mp hz
    have hev := congrArg (_root_.Polynomial.eval z) hbezℂ
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, hfz, h0, mul_zero,
      add_zero, _root_.Polynomial.eval_C] at hev
    have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hc0 hev.symm
  have hnodup : fℂ.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    by_cases hz : z ∈ fℂ.roots
    · by_contra hgt
      have h2 : 2 ≤ Multiset.count z fℂ.roots := by omega
      have hle_m : Multiset.replicate 2 z ≤ fℂ.roots := Multiset.le_count_iff_replicate_le.mp h2
      rcases Multiset.le_iff_exists_add.mp hle_m with ⟨t, ht⟩
      have hq : fℂ = (_root_.Polynomial.X - _root_.Polynomial.C z) ^ 2 *
          (t.map fun w ↦ _root_.Polynomial.X - _root_.Polynomial.C w).prod := by
        rw [hfℂ_prod, ht, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate]
      have hder : _root_.Polynomial.derivative fℂ =
          2 * (_root_.Polynomial.X - _root_.Polynomial.C z) *
            (t.map fun w ↦ _root_.Polynomial.X - _root_.Polynomial.C w).prod +
            (_root_.Polynomial.X - _root_.Polynomial.C z) ^ 2 *
              _root_.Polynomial.derivative
                (t.map fun w ↦ _root_.Polynomial.X - _root_.Polynomial.C w).prod := by
        rw [hq, _root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_pow]
        simp only [Nat.cast_ofNat, map_ofNat, _root_.Polynomial.derivative_X_sub_C, mul_one]
        ring
      have h0 : _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ) = 0 := by
        rw [hder]
        simp
      exact hderiv_ne z hz h0
    · simp [Multiset.count_eq_zero.mpr hz]
  let S : Finset ℂ := fℂ.roots.toFinset
  have hScard : S.card = f_red.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hfℂ_splits.natDegree_eq_card_roots, hfℂ_deg]
  have hfℂ_finset : fℂ = ∏ z ∈ S, (_root_.Polynomial.X - _root_.Polynomial.C z) := by
    rw [hfℂ_prod, Finset.prod_eq_multiset_prod]
    congr 2
    exact (Multiset.dedup_eq_self.mpr hnodup).symm
  let qPoly : ℂ → _root_.Polynomial ℂ :=
    fun z ↦ ∏ w ∈ S.erase z, (_root_.Polynomial.X - _root_.Polynomial.C w)
  have hq_mul : ∀ z ∈ S, (_root_.Polynomial.X - _root_.Polynomial.C z) * qPoly z = fℂ :=
    fun z hz ↦ by
      rw [hfℂ_finset]
      exact Finset.mul_prod_erase S (fun w ↦ _root_.Polynomial.X - _root_.Polynomial.C w) hz
  have hq_eval_self : ∀ z ∈ S, _root_.Polynomial.eval z (qPoly z) =
      _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ) := fun z hz ↦ by
    have hder := congrArg _root_.Polynomial.derivative (hq_mul z hz)
    rw [_root_.Polynomial.derivative_mul, _root_.Polynomial.derivative_X_sub_C, one_mul] at hder
    have hev := congrArg (_root_.Polynomial.eval z) hder
    simpa using hev
  have hq_eval_ne : ∀ z ∈ S, ∀ w ∈ S, w ≠ z → _root_.Polynomial.eval w (qPoly z) = 0 :=
    fun z _ w hw hne ↦ by
      rw [_root_.Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hw⟩) (by simp)
  let L : _root_.Polynomial ℂ :=
    ∑ z ∈ S, _root_.Polynomial.C
      (_root_.Polynomial.eval z βℂ /
        _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)) * qPoly z
  have hL_eq : L = βℂ := by
    have hdiff_deg : (L - βℂ).natDegree < S.card := by
      have hL_lt : L.degree < (f_red.natDegree : WithBot ℕ) := by
        refine lt_of_le_of_lt (_root_.Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro z hz
        refine lt_of_le_of_lt (_root_.Polynomial.degree_mul_le _ _) ?_
        have hC_le : (_root_.Polynomial.C (_root_.Polynomial.eval z βℂ /
            _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ))).degree ≤ 0 :=
          _root_.Polynomial.degree_C_le
        have hq_deg : (qPoly z).degree = ((S.erase z).card : WithBot ℕ) := by
          rw [_root_.Polynomial.degree_prod]
          simp [_root_.Polynomial.degree_X_sub_C]
        rw [hq_deg, Finset.card_erase_of_mem hz, hScard]
        exact lt_of_le_of_lt (add_le_add hC_le le_rfl)
          (by rw [zero_add]; exact Nat.cast_lt.mpr (by omega))
      have hβ_lt : βℂ.degree < (f_red.natDegree : WithBot ℕ) := by
        have h1 : βℂ.degree = β.degree :=
          _root_.Polynomial.degree_map_eq_of_injective Int.cast_injective _
        rw [h1]
        rwa [_root_.Polynomial.degree_eq_natDegree hf.ne_zero] at hβ_deg
      have hsub_lt : (L - βℂ).degree < (f_red.natDegree : WithBot ℕ) :=
        lt_of_le_of_lt (_root_.Polynomial.degree_sub_le L βℂ) (max_lt hL_lt hβ_lt)
      rcases eq_or_ne (L - βℂ) 0 with h0 | h0
      · rw [h0, _root_.Polynomial.natDegree_zero, hScard]
        omega
      · rw [_root_.Polynomial.degree_eq_natDegree h0] at hsub_lt
        rw [hScard]
        exact WithBot.coe_lt_coe.mp hsub_lt
    by_contra hne
    have hdiff0 : L - βℂ ≠ 0 := sub_ne_zero.mpr hne
    have hSsub : S ⊆ (L - βℂ).roots.toFinset := by
      intro w hw
      rw [Multiset.mem_toFinset, _root_.Polynomial.mem_roots hdiff0, _root_.Polynomial.IsRoot.def,
        _root_.Polynomial.eval_sub]
      have hLw : _root_.Polynomial.eval w L = _root_.Polynomial.eval w βℂ := by
        change _root_.Polynomial.evalRingHom w L = _
        simp only [L, map_sum, map_mul, _root_.Polynomial.coe_evalRingHom,
          _root_.Polynomial.eval_C]
        rw [Finset.sum_eq_single w]
        · rw [hq_eval_self w hw]
          have hdz := hderiv_ne w (Multiset.mem_toFinset.mp hw)
          field_simp [hdz]
        · intro z hz hzw
          rw [hq_eval_ne z hz w hw hzw.symm, mul_zero]
        · intro h
          exact (h hw).elim
      rw [hLw, sub_self]
    have hle : S.card ≤ (L - βℂ).natDegree :=
      (Finset.card_le_card hSsub).trans
        ((Multiset.toFinset_card_le _).trans (_root_.Polynomial.card_roots' _))
    omega
  set R : ℝ := 1 + (polyNormInf f_red : ℝ)
  have hR1 : 1 ≤ R := by
    simp only [R]
    linarith [Nat.cast_nonneg (α := ℝ) (polyNormInf f_red)]
  have hq_coeff : ∀ z ∈ S, ∀ k : ℕ,
      ‖(qPoly z).coeff k‖ ≤ (polyNormOne f_red : ℝ) * R ^ f_red.natDegree := by
    intro z hz k
    have hfz : _root_.Polynomial.eval z fℂ = 0 :=
      (_root_.Polynomial.mem_roots hfℂ_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    have hzR : ‖z‖ ≤ R := cauchy_root_bound hf hfz
    have hq_horner : ∀ j : ℕ, (qPoly z).coeff j =
        ∑ m ∈ Finset.Ico (j + 1) (f_red.natDegree + 1), fℂ.coeff m * z ^ (m - 1 - j) := by
      have hrec : ∀ j : ℕ, (qPoly z).coeff j = fℂ.coeff (j + 1) + (qPoly z).coeff (j + 1) * z := by
        intro j
        have hmul := congrArg (fun P : _root_.Polynomial ℂ ↦ P.coeff (j + 1)) (hq_mul z hz)
        simp only [sub_mul, _root_.Polynomial.coeff_sub, _root_.Polynomial.coeff_X_mul,
          _root_.Polynomial.coeff_C_mul] at hmul
        linear_combination hmul
      have hzero_ge : ∀ j : ℕ, f_red.natDegree ≤ j → (qPoly z).coeff j = 0 := fun j hj ↦ by
        apply _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
        have hq_deg : (qPoly z).natDegree = f_red.natDegree - 1 := by
          have h1 : (qPoly z).degree = ((S.erase z).card : WithBot ℕ) := by
            rw [_root_.Polynomial.degree_prod]
            simp [_root_.Polynomial.degree_X_sub_C]
          rw [Finset.card_erase_of_mem hz, hScard] at h1
          exact _root_.Polynomial.natDegree_eq_of_degree_eq_some h1
        omega
      intro j
      by_cases hge : f_red.natDegree ≤ j
      · rw [hzero_ge j hge, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      · suffices hdown : ∀ (t : ℕ), t ≤ f_red.natDegree →
            (qPoly z).coeff (f_red.natDegree - t) =
              ∑ m ∈ Finset.Ico (f_red.natDegree - t + 1) (f_red.natDegree + 1),
                fℂ.coeff m * z ^ (m - 1 - (f_red.natDegree - t)) by
          have ht := hdown (f_red.natDegree - j) (Nat.sub_le _ _)
          rwa [Nat.sub_sub_self (by omega)] at ht
        intro t
        induction t with
        | zero =>
          intro _
          rw [Nat.sub_zero, hzero_ge f_red.natDegree le_rfl,
            Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        | succ t ih =>
          intro ht
          have hstep := hrec (f_red.natDegree - (t + 1))
          have hadd1 : f_red.natDegree - (t + 1) + 1 = f_red.natDegree - t := by omega
          rw [hadd1] at hstep
          rw [hstep, ih (by omega), Finset.sum_mul]
          have hIco : Finset.Ico (f_red.natDegree - (t + 1) + 1) (f_red.natDegree + 1) =
              insert (f_red.natDegree - t)
                (Finset.Ico (f_red.natDegree - t + 1) (f_red.natDegree + 1)) := by
            ext m
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
          congr 1
          · simp [show f_red.natDegree - t - 1 - (f_red.natDegree - (t + 1)) = 0 by omega]
          · refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm1 : f_red.natDegree - t + 1 ≤ m := (Finset.mem_Ico.mp hm).1
            rw [mul_assoc, ← pow_succ]
            congr 2
            omega
    rw [hq_horner k]
    calc
      ‖∑ m ∈ Finset.Ico (k + 1) (f_red.natDegree + 1), fℂ.coeff m * z ^ (m - 1 - k)‖
        ≤ ∑ m ∈ Finset.Ico (k + 1) (f_red.natDegree + 1), ‖fℂ.coeff m * z ^ (m - 1 - k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico (k + 1) (f_red.natDegree + 1),
            ((f_red.coeff m).natAbs : ℝ) * R ^ f_red.natDegree := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm2 : m ≤ f_red.natDegree := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hm).2
          rw [norm_mul, _root_.Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast,
            norm_pow, abs_intCast_real]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact (pow_le_pow_left₀ (norm_nonneg z) hzR _).trans (pow_le_pow_right₀ hR1 (by omega))
      _ = (∑ m ∈ Finset.Ico (k + 1) (f_red.natDegree + 1), ((f_red.coeff m).natAbs : ℝ)) *
            R ^ f_red.natDegree := by rw [Finset.sum_mul]
      _ ≤ (polyNormOne f_red : ℝ) * R ^ f_red.natDegree := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
          have hle_range :
              ∑ m ∈ Finset.Ico (k + 1) (f_red.natDegree + 1), ((f_red.coeff m).natAbs : ℝ) ≤
                ∑ m ∈ Finset.range (f_red.natDegree + 1), ((f_red.coeff m).natAbs : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
          refine hle_range.trans_eq ?_
          rw [polyNormOne, Nat.cast_sum]
          symm
          refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (_root_.Polynomial.le_natDegree_of_mem_supp m hm)))
            fun m _ hnot ↦ ?_
          simp [_root_.Polynomial.notMem_support_iff.mp hnot]
  refine polyNormInf_le_iff.mpr fun k ↦ ?_
  have hreal : ((β.coeff k).natAbs : ℝ) ≤ (lagrangeBound f_red b B_root : ℝ) := by
    have hcoeff_eq : ‖βℂ.coeff k‖ = ((β.coeff k).natAbs : ℝ) := by
      rw [_root_.Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast, abs_intCast_real]
    rw [← hcoeff_eq, ← hL_eq, _root_.Polynomial.finsetSum_coeff]
    calc
      ‖∑ z ∈ S, (_root_.Polynomial.C (_root_.Polynomial.eval z βℂ /
          _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)) * qPoly z).coeff k‖
        ≤ ∑ z ∈ S, ‖(_root_.Polynomial.C (_root_.Polynomial.eval z βℂ /
            _root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)) * qPoly z).coeff k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _z ∈ S, (B_root : ℝ) * ((polyNormOne b : ℝ) * R ^ b.natDegree) *
            ((polyNormOne f_red : ℝ) * R ^ f_red.natDegree) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [_root_.Polynomial.coeff_C_mul, norm_mul, norm_div]
          have hfz : _root_.Polynomial.eval z fℂ = 0 :=
            (_root_.Polynomial.mem_roots hfℂ_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
          have hβz : ‖_root_.Polynomial.eval z βℂ‖ ≤ (B_root : ℝ) := hβ_bound z hfz
          have hbez_z := congrArg (_root_.Polynomial.eval z) hbezℂ
          simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_mul, hfz, mul_zero,
            zero_add, _root_.Polynomial.eval_C] at hbez_z
          have hdz_pos : 0 < ‖_root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)‖ :=
            norm_pos_iff.mpr (hderiv_ne z (Multiset.mem_toFinset.mp hz))
          have hinv_le : 1 / ‖_root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)‖ ≤
              (polyNormOne b : ℝ) * R ^ b.natDegree := by
            have hnorm_bez :
                ‖_root_.Polynomial.eval z bℂ‖ *
                    ‖_root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)‖ = (c : ℝ) := by
              rw [← norm_mul, hbez_z, Complex.norm_natCast]
            have h1c : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
            have hinv :
                1 / ‖_root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)‖ ≤
                  ‖_root_.Polynomial.eval z bℂ‖ := by
              rw [div_le_iff₀ hdz_pos]
              linarith
            have hbz : ‖_root_.Polynomial.eval z bℂ‖ ≤ (polyNormOne b : ℝ) * R ^ b.natDegree := by
              have h1 := norm_eval_poly_le b z
              have hmax : max 1 ‖z‖ ≤ R := max_le hR1 (cauchy_root_bound hf hfz)
              exact h1.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hmax _) (Nat.cast_nonneg _))
            exact hinv.trans hbz
          have hfrac : ‖_root_.Polynomial.eval z βℂ‖ /
                ‖_root_.Polynomial.eval z (_root_.Polynomial.derivative fℂ)‖ ≤
              (B_root : ℝ) * ((polyNormOne b : ℝ) * R ^ b.natDegree) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul hβz hinv_le (by positivity) (Nat.cast_nonneg _)
          exact mul_le_mul hfrac (hq_coeff z hz k) (norm_nonneg _) (by positivity)
      _ = (lagrangeBound f_red b B_root : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hScard, lagrangeBound, R]
          push_cast
          ring
  exact_mod_cast hreal

-- Private non-degenerate witness: `f(X) = (X - 1)(X - 2)`, `p(X) = X^3 - 2 X + 5`,
-- verifying `cauchy_root_bound` at `z = 2` and `modByMonic_normInf_bound`.
example :
    let f : _root_.Polynomial ℤ :=
      (_root_.Polynomial.X - _root_.Polynomial.C 1) *
        (_root_.Polynomial.X - _root_.Polynomial.C 2)
    let p : _root_.Polynomial ℤ :=
      _root_.Polynomial.X ^ 3 - _root_.Polynomial.C 2 * _root_.Polynomial.X + _root_.Polynomial.C 5
    ‖(2 : ℂ)‖ ≤ 1 + (polyNormInf f : ℝ) ∧
      polyNormInf (p %ₘ f) ≤ polyNormInf p * (1 + polyNormInf f) ^ (p.natDegree + 1) := by
  intro f p
  have hf_monic : f.Monic :=
    (_root_.Polynomial.monic_X_sub_C 1).mul (_root_.Polynomial.monic_X_sub_C 2)
  have hroot : _root_.Polynomial.eval (2 : ℂ) (f.map (Int.castRingHom ℂ)) = 0 := by
    simp [f]
  exact ⟨cauchy_root_bound hf_monic hroot, modByMonic_normInf_bound hf_monic p⟩

end PaperLib.Polynomial
