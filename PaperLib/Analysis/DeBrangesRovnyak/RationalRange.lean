/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DeBrangesRovnyak.RationalSymbol

import Mathlib.RingTheory.EuclideanDomain

/-!
# Boundary-Zero Range Characterization of Rational de Branges–Rovnyak Spaces

The Costara–Ransford boundary-zero range characterization of rational de Branges–Rovnyak spaces:
for a rational Pythagorean pair $(a, b) = (q/r, p/r)$ where $q = \mathrm{prodPoly}(L) \cdot
q_{\mathrm{ext}}$ with $L$ on the unit circle and $q_{\mathrm{ext}}, r$ nowhere vanishing on
$\overline{B}(0, 1)$, $\mathrm{Ran}(\iota_b) = \mathrm{Ran}(T_{\mathrm{prodPoly}(L)}^\dagger) =
\mathrm{prodPoly}(L)\,H^2(\mathbb{T}) + \mathbb{C}_{<\mathrm{length}(L)}[X]$.

## Main declarations

* `DeBrangesRovnyak.range_adjoint_analyticToeplitz_prodPoly`:
  range of $T_{\mathrm{prodPoly}(L)}^\dagger$ equals
  $\mathrm{prodPoly}(L)\,H^2 + \mathbb{C}_{<\mathrm{length}(L)}[X]$.
* `DeBrangesRovnyak.mem_range_toHardy_iff_rational_roots_hardy`:
  $\mathrm{Ran}(\iota_b) = \mathrm{Ran}(T_{\mathrm{prodPoly}(L)}^\dagger)$.
* `DeBrangesRovnyak.mem_range_toHardy_iff_rational_roots`:
  Costara–Ransford characterization for explicit $(p, q, r, L)$.
* `DeBrangesRovnyak.exists_roots_mem_range_toHardy_of_isRationalHInfty`:
  existence of boundary roots $L$ for any rational non-inner Schur function $b$.

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Submodule
open scoped PaperLib.AddGroupStarAlgebra ComplexConjugate InnerProduct InnerProductSpace
open scoped LaurentPolynomial Polynomial

namespace DeBrangesRovnyak

open TauCeti

private lemma coeff_toLaurent_of_neg {p : ℂ[X]} {k : ℤ} (hk : k < 0) :
    p.toLaurent.coeff k = 0 := by
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
  rintro hmem
  rcases Finset.mem_map.mp hmem with ⟨n, _, hnk⟩
  change (n : ℤ) = k at hnk
  omega

private lemma star_toLaurent_prodPoly {L : List ℂ} (hL : ∀ ζ ∈ L, ‖ζ‖ = 1) :
    ∃ c : ℂ, c ≠ 0 ∧
      star (prodPoly L).toLaurent =
        LaurentPolynomial.T (-(L.length : ℤ)) * (Polynomial.C c * prodPoly L).toLaurent := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, by simp⟩
  | cons ζ L ih =>
    have hζ : ‖ζ‖ = 1 := hL ζ (by simp)
    obtain ⟨c', hc', hih⟩ := ih fun ξ hξ ↦ hL ξ (by simp [hξ])
    let d : ℂ := -starRingEnd ℂ ζ
    have hd : d ≠ 0 :=
      neg_ne_zero.mpr (star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)))
    have hlin : star (Polynomial.X - Polynomial.C ζ : ℂ[X]).toLaurent =
        LaurentPolynomial.T (-1 : ℤ) *
          (Polynomial.C d * (Polynomial.X - Polynomial.C ζ)).toLaurent := by
      refine PaperLib.LaurentPolynomial.ext_unitCircleEval fun z hz ↦ ?_
      have hz0 : z ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hz)
      have hzz : z⁻¹ = star z := inv_eq_of_mul_eq_one_right <| by
        rw [RCLike.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
      have hzz' : star z * z = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', hz, Complex.ofReal_one, one_pow]
      have hζz : star ζ * ζ = 1 := by
        rw [RCLike.star_def, Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
      rw [PaperLib.LaurentPolynomial.unitCircleEval_star hz,
        PaperLib.LaurentPolynomial.unitCircleEval_mul hz0,
        PaperLib.LaurentPolynomial.unitCircleEval_T, smul_eq_mul, mul_one,
        PaperLib.LaurentPolynomial.unitCircleEval_toLaurent,
        PaperLib.LaurentPolynomial.unitCircleEval_toLaurent,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zpow_neg_one, hzz, star_sub]
      dsimp only [d]
      calc star z - star ζ
          = star z * (star ζ * ζ) - (star z * z) * star ζ := by
              rw [hζz, hzz', mul_one, one_mul]
        _ = star z * (-(starRingEnd ℂ ζ) * (z - ζ)) := by rw [← RCLike.star_def]; ring
    have hT : LaurentPolynomial.T (-((L.length + 1 : ℕ) : ℤ)) =
        (LaurentPolynomial.T (-1 : ℤ) : ℂ[T;T⁻¹]) * LaurentPolynomial.T (-(L.length : ℤ)) := by
      rw [← LaurentPolynomial.T_add]; congr 1; omega
    have hmul :
        (Polynomial.C (d * c') * ((Polynomial.X - Polynomial.C ζ) * prodPoly L)).toLaurent =
          (Polynomial.C d * (Polynomial.X - Polynomial.C ζ)).toLaurent *
            (Polynomial.C c' * prodPoly L).toLaurent := by
      simp only [map_mul]; ring
    refine ⟨d * c', mul_ne_zero hd hc', ?_⟩
    rw [prodPoly_cons, map_mul, star_mul, hlin, hih, List.length_cons, hT, hmul]; ring

private lemma hardyBackwardShift_pow_eq_toeplitz (n : ℕ) :
    hardyBackwardShift ^ n =
      toeplitz (PaperLib.LaurentPolynomial.laurentToCircleLinf
        (LaurentPolynomial.T (-(n : ℤ)))) := by
  rw [hardyBackwardShift_def, ← ContinuousLinearMap.star_eq_adjoint, ← star_pow, hardyShift_pow,
    ContinuousLinearMap.star_eq_adjoint, TauCeti.adjoint_toeplitz,
    ← PaperLib.LaurentPolynomial.laurentToCircleLinf_T (n : ℤ),
    ← PaperLib.LaurentPolynomial.laurentToCircleLinf_star, PaperLib.LaurentPolynomial.star_T]

private lemma mem_range_adjoint_analyticToeplitz_prodPoly_iff {L : List ℂ}
    (hL : ∀ ζ ∈ L, ‖ζ‖ = 1) (f : HardySpace) :
    f ∈ ((analyticToeplitz (polyHInfty (prodPoly L)))†).range ↔
      ∃ u : HardySpace,
        (hardyBackwardShift ^ L.length) (analyticToeplitz (polyHInfty (prodPoly L)) u) = f := by
  obtain ⟨c, hc, hstar⟩ := star_toLaurent_prodPoly hL
  have hmul_c : analyticToeplitz (polyHInfty (Polynomial.C c * prodPoly L)) =
      c • analyticToeplitz (polyHInfty (prodPoly L)) := by
    rw [polyHInfty_mul, polyHInfty_C, smul_mul_assoc, one_mul, analyticToeplitz_smul]
  have hop (u : HardySpace) : ((analyticToeplitz (polyHInfty (prodPoly L)))†) u =
      (hardyBackwardShift ^ L.length) (analyticToeplitz (polyHInfty (prodPoly L)) (c • u)) := by
    apply hardyBasis.repr.injective
    rw [analyticToeplitz_polyHInfty, TauCeti.adjoint_toeplitz,
      ← PaperLib.LaurentPolynomial.laurentToCircleLinf_star, hstar,
      PaperLib.LaurentPolynomial.hardyBasis_repr_toeplitz_laurentToCircleLinf,
      ← PaperLib.LaurentPolynomial.scalarToeplitzSeqOp_comp_of_coeff_neg_eq_zero _
        (fun _ hk ↦ coeff_toLaurent_of_neg hk),
      ContinuousLinearMap.comp_apply,
      ← PaperLib.LaurentPolynomial.hardyBasis_repr_toeplitz_laurentToCircleLinf
        (Polynomial.C c * prodPoly L).toLaurent u,
      ← PaperLib.LaurentPolynomial.hardyBasis_repr_toeplitz_laurentToCircleLinf
        (LaurentPolynomial.T (-(L.length : ℤ))) _,
      ← hardyBackwardShift_pow_eq_toeplitz L.length, ← analyticToeplitz_polyHInfty, hmul_c,
      smul_apply, analyticToeplitz_polyHInfty]
    simp only [map_smul]
  rw [LinearMap.mem_range]; simp only [ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, hv ▸ (hop v).symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨c⁻¹ • u, by rw [hop, smul_smul, mul_inv_cancel₀ hc, one_smul, hu]⟩⟩

private def polyHardy (P : ℂ[X]) : HardySpace :=
  analyticToeplitz (polyHInfty P) (hardyBasis 0)

private lemma diskFunction_polyHardy (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ < 1) :
    (polyHardy P).diskFunction z = P.eval z := by
  rw [polyHardy, diskFunction_analyticToeplitz _ _ hz,
    evalHInftyDisc_polyHInfty P (mem_ball_zero_iff.mpr hz), HardySpace.diskFunction_hardyBasis,
    pow_zero, mul_one]

private lemma hardyBasis_repr_polyHardy (P : ℂ[X]) (n : ℕ) :
    hardyBasis.repr (polyHardy P) n = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    rw [polyHardy, polyHInfty_add, analyticToeplitz_add, add_apply, map_add, FunLike.coe_add,
      Pi.add_apply, ← polyHardy, ← polyHardy, h₁, h₂, Polynomial.coeff_add]
  | monomial k c =>
    have hpow : analyticToeplitz (polyHInfty Polynomial.X ^ k) (hardyBasis 0) = hardyBasis k := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', analyticToeplitz_mul, ContinuousLinearMap.comp_apply, polyHInfty_X,
          analyticToeplitz_hInftyCoord, ← polyHInfty_X, ih, hardyShift_hardyBasis]
    have hk : polyHardy (Polynomial.monomial k c) = c • hardyBasis k := by
      rw [polyHardy, ← Polynomial.C_mul_X_pow_eq_monomial, polyHInfty_mul, polyHInfty_C,
        smul_mul_assoc, one_mul, polyHInfty_pow, analyticToeplitz_smul, smul_apply, hpow]
    rw [hk, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply, Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]

private lemma polyHardy_sub (P Q : ℂ[X]) : polyHardy (P - Q) = polyHardy P - polyHardy Q := by
  simp [polyHardy, polyHInfty_sub, analyticToeplitz_sub]

private lemma polyHardy_mul (P Q : ℂ[X]) :
    polyHardy (P * Q) = analyticToeplitz (polyHInfty P) (polyHardy Q) := by
  simp [polyHardy, polyHInfty_mul, analyticToeplitz_mul]

private lemma analyticToeplitz_polyHInfty_comm_hardyShift_pow (p : ℂ[X]) (k : ℕ) :
    analyticToeplitz (polyHInfty p) ∘L (hardyShift ^ k) =
      (hardyShift ^ k) ∘L analyticToeplitz (polyHInfty p) := by
  induction k with
  | zero => simp only [pow_zero, ← ContinuousLinearMap.mul_def, mul_one, one_mul]
  | succ m ih =>
    rw [pow_succ', ← ContinuousLinearMap.mul_def, ← mul_assoc,
      ContinuousLinearMap.mul_def (analyticToeplitz (polyHInfty p)) hardyShift,
      analyticToeplitz_comp_hardyShift, ← ContinuousLinearMap.mul_def, mul_assoc,
      ContinuousLinearMap.mul_def (analyticToeplitz (polyHInfty p)), ih,
      ← ContinuousLinearMap.mul_def, ← mul_assoc, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def]

private lemma polyHardy_X_pow_mul (k : ℕ) (P : ℂ[X]) :
    polyHardy (Polynomial.X ^ k * P) = (hardyShift ^ k) (polyHardy P) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, polyHardy_mul, polyHInfty_X, analyticToeplitz_hInftyCoord, ih,
      pow_succ', mul_apply_eq_comp]

private lemma hardyBackwardShift_pow_comp_hardyShift_pow (k : ℕ) :
    (hardyBackwardShift ^ k) ∘L (hardyShift ^ k) = 1 := by
  induction k with
  | zero => simp only [pow_zero, ← ContinuousLinearMap.mul_def, one_mul]
  | succ m ih =>
    rw [pow_succ, pow_succ', ← ContinuousLinearMap.mul_def, mul_assoc,
      ← mul_assoc hardyBackwardShift, ContinuousLinearMap.mul_def hardyBackwardShift hardyShift,
      hardyBackwardShift_comp_hardyShift, one_mul, ContinuousLinearMap.mul_def, ih]

private lemma hardyBackwardShift_pow_hardyBasis_repr (k : ℕ) (u : HardySpace) (n : ℕ) :
    hardyBasis.repr ((hardyBackwardShift ^ k) u) n = hardyBasis.repr u (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_hardyBackwardShift]
    exact (ih (n + 1)).trans (by rw [add_assoc, add_comm 1 m, ← add_assoc])

private lemma hardyBasis_repr_hardyShift_pow_lt {k n : ℕ} (h : n < k) (v : HardySpace) :
    hardyBasis.repr ((hardyShift ^ k) v) n = 0 := by
  have hk_basis : (hardyBackwardShift ^ k) (hardyBasis n) = 0 := by
    apply hardyBasis.repr.injective; ext m
    rw [hardyBackwardShift_pow_hardyBasis_repr, HilbertBasis.repr_self, lp.single_apply,
      Pi.single_eq_of_ne (by omega), map_zero, FunLike.coe_zero, Pi.zero_apply]
  have hadj : ((hardyShift ^ k)†) = hardyBackwardShift ^ k := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      ← hardyBackwardShift_def]
  rw [HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left, hadj, hk_basis,
    inner_zero_left]

private lemma hardyBasis_repr_hardyShift_pow_add (k m : ℕ) (v : HardySpace) :
    hardyBasis.repr ((hardyShift ^ k) v) (m + k) = hardyBasis.repr v m := by
  rw [← hardyBackwardShift_pow_hardyBasis_repr, ← ContinuousLinearMap.comp_apply,
    hardyBackwardShift_pow_comp_hardyShift_pow, one_apply_eq_self]

private lemma hardyBackwardShift_pow_polyHardy_eq_zero {k : ℕ} {P : ℂ[X]}
    (hP : P = 0 ∨ P.natDegree < k) : (hardyBackwardShift ^ k) (polyHardy P) = 0 := by
  apply hardyBasis.repr.injective; ext n
  rw [hardyBackwardShift_pow_hardyBasis_repr, hardyBasis_repr_polyHardy, map_zero, FunLike.coe_zero,
    Pi.zero_apply]
  rcases hP with rfl | hdeg
  · simp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private def truncPoly (k : ℕ) (u : HardySpace) : ℂ[X] :=
  ∑ j ∈ Finset.range k, Polynomial.C (hardyBasis.repr u j) * Polynomial.X ^ j

private lemma coeff_truncPoly (k : ℕ) (u : HardySpace) (n : ℕ) :
    (truncPoly k u).coeff n = if n < k then hardyBasis.repr u n else 0 := by
  rw [truncPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · rw [Finset.sum_eq_single n (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
      (fun hnot ↦ absurd (Finset.mem_range.mpr hn) hnot), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by have := Finset.mem_range.mp hj; omega)

private lemma truncPoly_eq_zero_or_natDegree_lt (k : ℕ) (u : HardySpace) :
    truncPoly k u = 0 ∨ (truncPoly k u).natDegree < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left; simp [truncPoly]
  · by_cases h0 : truncPoly k u = 0
    · exact Or.inl h0
    · right
      have hle : (truncPoly k u).natDegree ≤ k - 1 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
          rw [coeff_truncPoly, ite_eq_right (by omega)]
      exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hk Nat.zero_lt_one)

private lemma hardyShift_pow_hardyBackwardShift_pow_add_truncPoly (k : ℕ) (u : HardySpace) :
    (hardyShift ^ k) ((hardyBackwardShift ^ k) u) + polyHardy (truncPoly k u) = u := by
  apply hardyBasis.repr.injective; ext n
  rw [map_add, FunLike.coe_add, Pi.add_apply, hardyBasis_repr_polyHardy, coeff_truncPoly]
  by_cases hn : n < k
  · rw [hardyBasis_repr_hardyShift_pow_lt hn, zero_add, ite_eq_left hn]
  · rw [ite_eq_right hn, add_zero]
    have hnk : n = (n - k) + k := (Nat.sub_add_cancel (not_lt.mp hn)).symm
    conv_lhs => rw [hnk, hardyBasis_repr_hardyShift_pow_add, hardyBackwardShift_pow_hardyBasis_repr,
      ← hnk]

/-- **Boundary-zero range characterization for adjoint polynomial Toeplitz operators**
(Costara–Ransford). For a list $L$ of points on the unit circle with product
$Q = \mathrm{prodPoly}(L)$, a vector $f \in H^2(\mathbb{T})$ lies in the range of $T_Q^\dagger$
if and only if $f(z) = Q(z)\,g(z) + r(z)$ on $B(0, 1)$ for some $g \in H^2(\mathbb{T})$ and a
polynomial $r \in \mathbb{C}[X]$ satisfying $r = 0$ or $\deg r < \mathrm{length}(L)$. -/
theorem range_adjoint_analyticToeplitz_prodPoly {L : List ℂ} (hL : ∀ ζ ∈ L, ‖ζ‖ = 1)
    (f : HardySpace) :
    f ∈ ((analyticToeplitz (polyHInfty (prodPoly L)))†).range ↔
      ∃ (g : HardySpace) (r : ℂ[X]),
        (r = 0 ∨ r.natDegree < L.length) ∧
          ∀ z ∈ ball (0 : ℂ) 1,
            f.diskFunction z = (prodPoly L).eval z * g.diskFunction z + r.eval z := by
  set Q : ℂ[X] := prodPoly L
  set k : ℕ := L.length
  have hQ_ne : Q ≠ 0 := prodPoly_ne_zero L
  have hQ_deg : Q.natDegree = k := natDegree_prodPoly L
  rw [mem_range_adjoint_analyticToeplitz_prodPoly_iff hL]
  constructor
  · rintro ⟨u, hu⟩
    let g : HardySpace := (hardyBackwardShift ^ k) u
    let w : HardySpace := analyticToeplitz (polyHInfty Q) u
    have hdec_u : u = (hardyShift ^ k) g + polyHardy (truncPoly k u) :=
      (hardyShift_pow_hardyBackwardShift_pow_add_truncPoly k u).symm
    have hdec_w : w = (hardyShift ^ k) f + polyHardy (truncPoly k w) := by
      have h1 := (hardyShift_pow_hardyBackwardShift_pow_add_truncPoly k w).symm
      rwa [show (hardyBackwardShift ^ k) w = f from hu] at h1
    have hQw : w = (hardyShift ^ k) (analyticToeplitz (polyHInfty Q) g) +
        polyHardy (Q * truncPoly k u) := by
      dsimp only [w]; conv_lhs => rw [hdec_u, map_add]
      rw [← ContinuousLinearMap.comp_apply, analyticToeplitz_polyHInfty_comm_hardyShift_pow,
        ContinuousLinearMap.comp_apply, polyHardy_mul]
    have heq_sub : (hardyShift ^ k) (f - analyticToeplitz (polyHInfty Q) g) =
        polyHardy (Q * truncPoly k u - truncPoly k w) := by
      have heq_sum : (hardyShift ^ k) f + polyHardy (truncPoly k w) =
          (hardyShift ^ k) (analyticToeplitz (polyHInfty Q) g) +
            polyHardy (Q * truncPoly k u) := hdec_w.symm.trans hQw
      rw [map_sub, polyHardy_sub, sub_eq_sub_iff_add_eq_add,
        add_comm (polyHardy (Q * truncPoly k u)), heq_sum]
    have hdvd : Polynomial.X ^ k ∣ Q * truncPoly k u - truncPoly k w := by
      rw [Polynomial.X_pow_dvd_iff]; intro d hd
      have hcoord := congrArg (fun x : HardySpace ↦ hardyBasis.repr x d) heq_sub
      rwa [hardyBasis_repr_hardyShift_pow_lt hd, hardyBasis_repr_polyHardy, eq_comm] at hcoord
    obtain ⟨r, hr_fac⟩ := hdvd
    have hr_deg : r = 0 ∨ r.natDegree < k := by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          have htu0 : truncPoly k u = 0 := by simp [hk_eq, truncPoly]
          have htw0 : truncPoly k w = 0 := by simp [hk_eq, truncPoly]
          rw [htu0, htw0, mul_zero, sub_zero, hk_eq, pow_zero, one_mul] at hr_fac
          exact hr0 hr_fac.symm
        have h1 : (Q * truncPoly k u).natDegree < 2 * k := by
          rcases truncPoly_eq_zero_or_natDegree_lt k u with h0 | hlt
          · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
          · exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
        have h2 : (truncPoly k w).natDegree < 2 * k := by
          rcases truncPoly_eq_zero_or_natDegree_lt k w with h0 | hlt
          · rw [h0, Polynomial.natDegree_zero]; omega
          · omega
        have hlt_2k := (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h1 h2)
        have hdeg_eq : (Q * truncPoly k u - truncPoly k w).natDegree = r.natDegree + k := by
          rw [hr_fac, Polynomial.natDegree_X_pow_mul k hr0]
        omega
    have hf_eq : f = analyticToeplitz (polyHInfty Q) g + polyHardy r := by
      have hS : (hardyShift ^ k) (f - analyticToeplitz (polyHInfty Q) g) =
          (hardyShift ^ k) (polyHardy r) := by rw [heq_sub, hr_fac, polyHardy_X_pow_mul]
      have hback := congrArg (hardyBackwardShift ^ k) hS
      change ((hardyBackwardShift ^ k) ∘L (hardyShift ^ k))
          (f - analyticToeplitz (polyHInfty Q) g) =
        ((hardyBackwardShift ^ k) ∘L (hardyShift ^ k)) (polyHardy r) at hback
      rw [hardyBackwardShift_pow_comp_hardyShift_pow, one_apply_eq_self,
        one_apply_eq_self] at hback
      rw [add_comm]; exact eq_add_of_sub_eq hback
    refine ⟨g, r, hr_deg, fun z hz ↦ ?_⟩
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [hf_eq, HardySpace.diskFunction_add _ _ hz', diskFunction_analyticToeplitz _ _ hz',
      evalHInftyDisc_polyHInfty Q hz, diskFunction_polyHardy r hz']
  · rintro ⟨g, r, _, hdisk⟩
    have hf_eq : f = analyticToeplitz (polyHInfty Q) g + polyHardy r := by
      apply sub_eq_zero.mp
      refine (HardySpace.eqOn_diskFunction_zero_iff _).mp fun z hz ↦ ?_
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [HardySpace.diskFunction_sub _ _ hz', HardySpace.diskFunction_add _ _ hz',
        diskFunction_analyticToeplitz _ _ hz', evalHInftyDisc_polyHInfty Q hz,
        diskFunction_polyHardy r hz', hdisk z hz, sub_self, Pi.zero_apply]
    let q' : ℂ[X] := (Polynomial.X ^ k * r) / Q
    let s : ℂ[X] := (Polynomial.X ^ k * r) % Q
    have hdiv : Q * q' + s = Polynomial.X ^ k * r := EuclideanDomain.div_add_mod _ _
    have hs_deg : s = 0 ∨ s.natDegree < k := by
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      · right; rw [← hQ_deg, Polynomial.natDegree_lt_iff_degree_lt hs0,
          ← Polynomial.degree_eq_natDegree hQ_ne]
        exact Polynomial.degree_mod_lt _ hQ_ne
    refine ⟨(hardyShift ^ k) g + polyHardy q', ?_⟩
    have h1 : analyticToeplitz (polyHInfty Q) ((hardyShift ^ k) g + polyHardy q') =
        (hardyShift ^ k) f - polyHardy s := by
      rw [map_add, ← ContinuousLinearMap.comp_apply,
        analyticToeplitz_polyHInfty_comm_hardyShift_pow, ContinuousLinearMap.comp_apply,
        ← polyHardy_mul, show Q * q' = Polynomial.X ^ k * r - s from eq_sub_of_add_eq hdiv,
        polyHardy_sub, polyHardy_X_pow_mul, hf_eq, map_add]
      abel
    rw [h1, map_sub, ← ContinuousLinearMap.comp_apply, hardyBackwardShift_pow_comp_hardyShift_pow,
      one_apply_eq_self, hardyBackwardShift_pow_polyHardy_eq_zero hs_deg, sub_zero]

private lemma isUnit_analyticToeplitz_of_isUnit
    {u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) :
    IsUnit (analyticToeplitz u) := by
  obtain ⟨w, rfl⟩ := hu
  exact ⟨⟨analyticToeplitz (w : _), analyticToeplitz (w⁻¹ : _),
    by rw [ContinuousLinearMap.mul_def, ← analyticToeplitz_mul, Units.mul_inv,
      analyticToeplitz_one],
    by rw [ContinuousLinearMap.mul_def, ← analyticToeplitz_mul, Units.inv_mul,
      analyticToeplitz_one]⟩, rfl⟩

private lemma adjoint_analyticToeplitz_comm
    (u v : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ((analyticToeplitz u)†) ∘L ((analyticToeplitz v)†) =
      ((analyticToeplitz v)†) ∘L ((analyticToeplitz u)†) := by
  have h1 : analyticToeplitz v ∘L analyticToeplitz u =
      analyticToeplitz u ∘L analyticToeplitz v := by
    rw [← analyticToeplitz_mul, ← analyticToeplitz_mul, mul_comm]
  simpa only [ContinuousLinearMap.adjoint_comp] using congrArg ContinuousLinearMap.adjoint h1

private lemma hInfty_mul_polyHInfty_eq {r : ℂ[X]}
    (hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0)
    (u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (s : ℂ[X])
    (hs : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc u z = s.eval z / r.eval z) :
    u * polyHInfty r = polyHInfty s := by
  apply Subtype.ext; apply BoundedContinuousFunction.ext; intro z
  rw [← Complex.bcfZeroExtend_of_mem _ z.property, ← Complex.bcfZeroExtend_of_mem _ z.property,
    ← Complex.evalHInftyDisc_def, ← Complex.evalHInftyDisc_def,
    Complex.evalHInftyDisc_mul_of_mem _ _ z.property, hs z.val z.property,
        evalHInftyDisc_polyHInfty r z.property,
    evalHInftyDisc_polyHInfty s z.property,
    div_mul_cancel₀ _ (hr_closed z.val (ball_subset_closedBall z.property))]

private lemma mem_range_toHardy_iff_exists_adjoint_add_eq_zero
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    (f : HardySpace) :
    f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      ∃ h : HardySpace, ((analyticToeplitz b)†) f + ((analyticToeplitz a)†) h = 0 := by
  rw [LinearMap.mem_range]; simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨F, rfl⟩
    have hadd :=
      SarasonPairSpace.adjoint_analyticToeplitz_add_eq_zero ((sarasonPairEquiv hab).symm F)
    rw [← SarasonPairSpace.fstCLM_apply, fstCLM_sarasonPairEquiv_symm] at hadd
    exact ⟨((sarasonPairEquiv hab).symm F).val.snd, hadd⟩
  · rintro ⟨h, hh⟩
    let pS : SarasonPairSpace a b := ⟨WithLp.toLp 2 (f, h), mem_sarasonPairSubmodule_iff.mpr hh⟩
    refine ⟨sarasonPairEquiv hab pS, ?_⟩
    rw [toHardy_sarasonPairEquiv, SarasonPairSpace.fstCLM_apply, WithLp.toLp_fst]

private lemma adjoint_polyHInfty_bezout {p Q A B : ℂ[X]} (hAB : A * p + B * Q = 1) :
    ((analyticToeplitz (polyHInfty A))†) ∘L ((analyticToeplitz (polyHInfty p))†) +
      ((analyticToeplitz (polyHInfty Q))†) ∘L ((analyticToeplitz (polyHInfty B))†) = 1 := by
  have h1 : analyticToeplitz (polyHInfty p) ∘L analyticToeplitz (polyHInfty A) +
      analyticToeplitz (polyHInfty B) ∘L analyticToeplitz (polyHInfty Q) = 1 := by
    rw [← analyticToeplitz_mul, ← analyticToeplitz_mul, ← polyHInfty_mul, ← polyHInfty_mul,
      ← analyticToeplitz_add, ← polyHInfty_add, mul_comm p A, hAB, polyHInfty_one,
      analyticToeplitz_one]
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  simpa only [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] using h2

private lemma exists_adjoint_add_eq_zero_iff_mem_range_prodPoly
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    {p q r q_ext : ℂ[X]} {L : List ℂ}
    (hq_fac : q = prodPoly L * q_ext)
    (hq_ext : ∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0)
    (hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0)
    (ha_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z)
    (hb_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z)
    (f : HardySpace) :
    (∃ h : HardySpace, ((analyticToeplitz b)†) f + ((analyticToeplitz a)†) h = 0) ↔
      ((analyticToeplitz (polyHInfty p))†) f ∈
        ((analyticToeplitz (polyHInfty (prodPoly L)))†).range := by
  have hTa : ((analyticToeplitz (polyHInfty r))†) ∘L ((analyticToeplitz a)†) =
      (analyticToeplitz (polyHInfty q))† := by
    rw [← ContinuousLinearMap.adjoint_comp, ← analyticToeplitz_mul,
      hInfty_mul_polyHInfty_eq hr_closed a q ha_eval]
  have hTb : ((analyticToeplitz (polyHInfty r))†) ∘L ((analyticToeplitz b)†) =
      (analyticToeplitz (polyHInfty p))† := by
    rw [← ContinuousLinearMap.adjoint_comp, ← analyticToeplitz_mul,
      hInfty_mul_polyHInfty_eq hr_closed b p hb_eval]
  have hTq : (analyticToeplitz (polyHInfty q))† =
      ((analyticToeplitz (polyHInfty (prodPoly L)))†) ∘L
        ((analyticToeplitz (polyHInfty q_ext))†) := by
    rw [← ContinuousLinearMap.adjoint_comp, ← analyticToeplitz_mul, ← polyHInfty_mul,
      mul_comm q_ext (prodPoly L), ← hq_fac]
  have hr_bij : Function.Bijective ((analyticToeplitz (polyHInfty r))†) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp <| ContinuousLinearMap.isUnit_adjoint_iff.mpr <|
      isUnit_analyticToeplitz_of_isUnit (isUnit_polyHInfty_of_ne_zero_closedBall hr_closed)
  have hqext_bij : Function.Bijective ((analyticToeplitz (polyHInfty q_ext))†) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp <| ContinuousLinearMap.isUnit_adjoint_iff.mpr <|
      isUnit_analyticToeplitz_of_isUnit (isUnit_polyHInfty_of_ne_zero_closedBall hq_ext)
  rw [LinearMap.mem_range]; simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨h, hh⟩
    have h0 := congrArg ((analyticToeplitz (polyHInfty r))†) hh
    rw [map_add, map_zero, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      hTb, hTa, hTq, ContinuousLinearMap.comp_apply] at h0
    refine ⟨-(((analyticToeplitz (polyHInfty q_ext))†) h), ?_⟩
    rw [map_neg]
    calc -((analyticToeplitz (polyHInfty (prodPoly L)))†)
          (((analyticToeplitz (polyHInfty q_ext))†) h)
        = ((analyticToeplitz (polyHInfty p))†) f -
            (((analyticToeplitz (polyHInfty p))†) f +
              ((analyticToeplitz (polyHInfty (prodPoly L)))†)
                (((analyticToeplitz (polyHInfty q_ext))†) h)) := by abel
      _ = ((analyticToeplitz (polyHInfty p))†) f := by rw [h0, sub_zero]
  · rintro ⟨k, hk⟩
    obtain ⟨h, hh⟩ := hqext_bij.surjective (-k)
    refine ⟨h, hr_bij.injective ?_⟩
    rw [map_add, map_zero, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      hTb, hTa, hTq, ContinuousLinearMap.comp_apply, hh, map_neg, hk, add_neg_cancel]

/-- **Hardy-operator characterization of rational $\mathcal{H}(b)$ spaces.** For a rational
Pythagorean pair $(a, b) = (q/r, p/r)$ with $p, q$ coprime, $r$ nonvanishing on
$\overline{B}(0, 1)$, and $q = \mathrm{prodPoly}(L) \cdot q_{\mathrm{ext}}$ with $q_{\mathrm{ext}}$
nonvanishing on $\overline{B}(0, 1)$,
$\mathrm{Ran}(\iota_b) = \mathrm{Ran}(T_{\mathrm{prodPoly}(L)}^\dagger)$. -/
theorem mem_range_toHardy_iff_rational_roots_hardy
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {p q r q_ext : ℂ[X]} {L : List ℂ}
    (hcop : IsCoprime p q) (hq_fac : q = prodPoly L * q_ext)
    (hq_ext : ∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0)
    (hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0)
    (ha_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z)
    (hb_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z)
    (f : HardySpace) :
    f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      f ∈ ((analyticToeplitz (polyHInfty (prodPoly L)))†).range := by
  obtain ⟨A, B, hAB⟩ := IsCoprime.of_mul_right_left (hq_fac ▸ hcop)
  have hbez := adjoint_polyHInfty_bezout hAB
  rw [mem_range_toHardy_iff_exists_adjoint_add_eq_zero hab f,
    exists_adjoint_add_eq_zero_iff_mem_range_prodPoly hq_fac hq_ext hr_closed ha_eval hb_eval f,
    LinearMap.mem_range, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, hv⟩
    have h1 := DFunLike.congr_fun hbez f
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, ← hv, ← ContinuousLinearMap.comp_apply,
      adjoint_analyticToeplitz_comm (polyHInfty A) (polyHInfty (prodPoly L)),
      ContinuousLinearMap.comp_apply, ← map_add] at h1
    exact ⟨_, h1⟩
  · rintro ⟨u, rfl⟩
    exact ⟨((analyticToeplitz (polyHInfty p))†) u, by
      rw [← ContinuousLinearMap.comp_apply,
        adjoint_analyticToeplitz_comm (polyHInfty (prodPoly L)) (polyHInfty p),
        ContinuousLinearMap.comp_apply]⟩

/-- **Costara–Ransford Range Characterization** for rational de Branges–Rovnyak spaces:
for $(a, b) = (q/r, p/r)$ as in `mem_range_toHardy_iff_rational_roots_hardy` with boundary zeros
$L$ of $q$, $f \in \mathcal{H}(b)$ iff $f(z) = \mathrm{prodPoly}(L)(z)\,g(z) + s(z)$ on $B(0, 1)$
with $g \in H^2(\mathbb{T})$ and $s \in \mathbb{C}[X]$ satisfying $s = 0$ or
$\deg s < \mathrm{length}(L)$. -/
theorem mem_range_toHardy_iff_rational_roots
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {p q r q_ext : ℂ[X]} {L : List ℂ}
    (hcop : IsCoprime p q) (hL : ∀ ζ ∈ L, ‖ζ‖ = 1) (hq_fac : q = prodPoly L * q_ext)
    (hq_ext : ∀ z ∈ closedBall (0 : ℂ) 1, q_ext.eval z ≠ 0)
    (hr_closed : ∀ z ∈ closedBall (0 : ℂ) 1, r.eval z ≠ 0)
    (ha_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc a z = q.eval z / r.eval z)
    (hb_eval : ∀ z ∈ ball (0 : ℂ) 1, Complex.evalHInftyDisc b z = p.eval z / r.eval z)
    (f : HardySpace) :
    f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
      ∃ (g : HardySpace) (s : ℂ[X]),
        (s = 0 ∨ s.natDegree < L.length) ∧
          ∀ z ∈ ball (0 : ℂ) 1,
            f.diskFunction z = (prodPoly L).eval z * g.diskFunction z + s.eval z :=
  (mem_range_toHardy_iff_rational_roots_hardy hab hcop hq_fac hq_ext hr_closed ha_eval hb_eval
    f).trans (range_adjoint_analyticToeplitz_prodPoly hL f)

/-- Every rational non-inner Schur function $b \in \overline{B}_{H^\infty}(0, 1)$ admits a finite
list $L$ of boundary points on $\mathbb{T}$ characterizing $\mathcal{H}(b)$ as
$\mathrm{prodPoly}(L)\,H^2(\mathbb{T}) + \mathbb{C}_{<\mathrm{length}(L)}[X]$. -/
theorem exists_roots_mem_range_toHardy_of_isRationalHInfty
    {b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb : b ∈ closedBall 0 1) (hrat : Complex.IsRationalHInfty b)
    (hnin : ¬ Complex.IsInnerElement b) :
    ∃ L : List ℂ, (∀ ζ ∈ L, ‖ζ‖ = 1) ∧
      ∀ f : HardySpace,
        f ∈ (DeBrangesRovnyakSpace.toHardy b).range ↔
          ∃ (g : HardySpace) (s : ℂ[X]),
            (s = 0 ∨ s.natDegree < L.length) ∧
              ∀ z ∈ ball (0 : ℂ) 1,
                f.diskFunction z = (prodPoly L).eval z * g.diskFunction z + s.eval z := by
  have hnon : b ∉ extremePoints ℝ (closedBall 0 1) :=
    hrat.not_mem_extremePoints_of_not_isInnerElement hb hnin
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  obtain ⟨p, q, r, hcop, hq_ball, _, _, hr_closed, _, _, _, ha_eval, hb_eval⟩ :=
    exists_fejerRiesz_triple_of_isRationalHInfty hab hrat
  obtain ⟨L, q_ext, hL, hq_fac, hq_ext⟩ := exists_prodPoly_mul_ne_zero_closedBall hq_ball
  exact ⟨L, hL, fun f ↦ mem_range_toHardy_iff_rational_roots hab hcop hL hq_fac hq_ext hr_closed
    ha_eval hb_eval f⟩

end DeBrangesRovnyak
