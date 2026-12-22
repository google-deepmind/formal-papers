/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic

/-!
# Blanksby--Montgomery Effective Kronecker Gap

This module proves Hadamard's column $\ell^2$ determinant inequality for complex matrices via
positive-semidefinite Gram matrices and establishes Blanksby and Montgomery's unconditional
effective Kronecker gap theorem under standard Lean axioms.

## Main definitions

- `PaperLib.Polynomial.blanksbyMontgomeryConst`: the effective gap threshold
  $1 + (30 n^2 \log(6 n))^{-1}$ for degree bound $n$.

## Main results

- `PaperLib.Matrix.norm_det_sq_le_prod_sum_norm_sq`: Hadamard's determinant inequality
  $\|\det B\|^2 \le \prod_j \sum_i \|B_{ij}\|^2$ for any $B \in M_{m \times m}(\mathbb{C})$.
- `PaperLib.Polynomial.blanksbyMontgomeryConst_def`,
  `PaperLib.Polynomial.one_lt_blanksbyMontgomeryConst`,
  `PaperLib.Polynomial.blanksbyMontgomeryConst_pos`,
  `PaperLib.Polynomial.log_blanksbyMontgomeryConst_pos`,
  `PaperLib.Polynomial.blanksbyMontgomeryConst_strictAntiOn`: unfolding, positivity, and strict
  antitonicity of the threshold constant for $n \ge 1$.
- `PaperLib.Polynomial.exists_root_norm_ge_blanksbyMontgomery_of_not_isRootOfUnity`: every nonzero
  algebraic integer $\alpha \in \mathbb{C}$ of degree at most $n$ is either a root of unity or has
  a Galois conjugate $\beta$ satisfying $\|\beta\| \ge 1 + (30 n^2 \log(6 n))^{-1}$.
- `PaperLib.Polynomial.isRootOfUnity_or_exists_conj_norm_ge_blanksbyMontgomery`,
  `PaperLib.Polynomial.exists_root_norm_ge_blanksbyMontgomery_of_monic_aeval_eq_zero`:
  corollaries at the exact minimal-polynomial degree and for monic integer polynomials.

## References

- P. E. Blanksby and H. L. Montgomery, *Algebraic integers near the unit circle*, Acta Arithmetica
  (1971), DOI: `10.4064/aa-18-1-355-369`.
- L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, Journal für die
  reine und angewandte Mathematik (1857), DOI: `10.1515/crll.1857.53.173`.
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer (1993),
  DOI: `10.1007/978-3-662-02945-9`.
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  DOI: `10.1017/cbo9780511542879`.
- G. Everest and T. Ward, *Heights of Polynomials and Entropy in Algebraic Dynamics*, Springer
  (1999), DOI: `10.1007/978-1-4471-3898-3`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*, Springer (2002),
  DOI: `10.1007/978-0-387-21652-2`.
* Philip Engel, Salim Tayou, *On the non-abelian Hodge locus I*, arXiv:2305.00943 (2023) (source
  licensed under CC BY 4.0).

## Tags

Kronecker polynomial, Blanksby--Montgomery, algebraic integer, root of unity, Hadamard inequality
-/

public section

namespace PaperLib.Matrix

section

open _root_.Matrix
open scoped ComplexOrder

/-- **Hadamard's determinant inequality** in squared column $\ell^2$ form for complex matrices:
$\|\det B\|^2 \le \prod_j \sum_i \|B_{ij}\|^2$. -/
theorem norm_det_sq_le_prod_sum_norm_sq {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) : ‖B.det‖ ^ 2 ≤ ∏ j : m, ∑ i : m, ‖B i j‖ ^ 2 := by
  have hP : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have h := hP.re_det_le_prod_re_diag
  have hdet : RCLike.re (Bᴴ * B).det = ‖B.det‖ ^ 2 := by
    rw [det_mul, det_conjTranspose, RCLike.re_eq_complex_re, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiag (j : m) : RCLike.re ((Bᴴ * B) j j) = ∑ i : m, ‖B i j‖ ^ 2 := by
    rw [RCLike.re_eq_complex_re, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simpa only [hdet, hdiag] using h

end

end PaperLib.Matrix

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### The Blanksby--Montgomery Threshold Constant -/

section Constant

/-- The Blanksby--Montgomery threshold constant $1 + \frac{1}{30 n^2 \log(6 n)}$ for degree
bound $n$. -/
noncomputable def blanksbyMontgomeryConst (n : ℕ) : ℝ :=
  1 + 1 / (30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ)))

/-- Unfolding equation for `PaperLib.Polynomial.blanksbyMontgomeryConst`. -/
theorem blanksbyMontgomeryConst_def (n : ℕ) :
    blanksbyMontgomeryConst n = 1 + 1 / (30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ))) := by rfl

private lemma one_lt_log_six_mul {n : ℕ} (hn : 1 ≤ n) : 1 < Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hexp : Real.exp 1 < 6 * (n : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

/-- For every $n \ge 1$, the Blanksby--Montgomery constant satisfies
$1 < \mathrm{blanksbyMontgomeryConst}(n)$. -/
theorem one_lt_blanksbyMontgomeryConst {n : ℕ} (hn : 1 ≤ n) :
    1 < blanksbyMontgomeryConst n := by
  rw [blanksbyMontgomeryConst_def]
  have hlog : 0 < Real.log (6 * (n : ℝ)) := zero_lt_one.trans (one_lt_log_six_mul hn)
  have hden : 0 < 30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ)) := by positivity
  linarith [one_div_pos.mpr hden]

/-- For every $n \ge 1$, the Blanksby--Montgomery constant is strictly positive. -/
theorem blanksbyMontgomeryConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < blanksbyMontgomeryConst n :=
  zero_lt_one.trans (one_lt_blanksbyMontgomeryConst hn)

/-- For every $n \ge 1$, $\log(\mathrm{blanksbyMontgomeryConst}(n)) > 0$. -/
theorem log_blanksbyMontgomeryConst_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.log (blanksbyMontgomeryConst n) :=
  Real.log_pos (one_lt_blanksbyMontgomeryConst hn)

/-- The Blanksby--Montgomery constant is strictly decreasing on $\{n \in \mathbb{N} \mid 1 \le n\}$.
-/
theorem blanksbyMontgomeryConst_strictAntiOn :
    StrictAntiOn blanksbyMontgomeryConst {n : ℕ | 1 ≤ n} := by
  rintro m hm n - hmn
  rw [blanksbyMontgomeryConst_def, blanksbyMontgomeryConst_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmn_cast : (m : ℝ) < n := Nat.cast_lt.mpr hmn
  have hlog_m : 0 < Real.log (6 * (m : ℝ)) := zero_lt_one.trans (one_lt_log_six_mul hm)
  have hlog_lt : Real.log (6 * (m : ℝ)) < Real.log (6 * (n : ℝ)) :=
    Real.log_lt_log (by positivity) (by linarith)
  have hden_m : 0 < 30 * (m : ℝ) ^ 2 * Real.log (6 * (m : ℝ)) := by positivity
  have hden_lt :
      30 * (m : ℝ) ^ 2 * Real.log (6 * (m : ℝ)) <
        30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ)) := by
    have hsq : (m : ℝ) ^ 2 < (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hdiv :
      1 / (30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ))) <
        1 / (30 * (m : ℝ) ^ 2 * Real.log (6 * (m : ℝ))) :=
    one_div_lt_one_div_of_lt hden_m hden_lt
  linarith

private lemma blanksbyMontgomeryConst_le_of_two_lt_pow {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (hR1 : 1 < R) (hpow : 2 < R ^ (18 * n ^ 2)) : blanksbyMontgomeryConst n ≤ R := by
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hlog_lt : Real.log 2 < (18 * (n : ℝ) ^ 2) * Real.log R := by
    have h := Real.log_lt_log zero_lt_two hpow
    rwa [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at h
  have h18_pos : (0 : ℝ) < 18 * (n : ℝ) ^ 2 := by positivity
  have hdiv_lt : Real.log 2 / (18 * (n : ℝ) ^ 2) < Real.log R :=
    (div_lt_iff₀ h18_pos).mpr (by linarith)
  have hexp_lt : Real.log R + 1 < R := by
    have h := Real.add_one_lt_exp hlogR_pos.ne'
    rwa [Real.exp_log hR_pos] at h
  have hlog6 : 1 < Real.log (6 * (n : ℝ)) := one_lt_log_six_mul hn
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hden_pos : 0 < 30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ)) := by positivity
  have hcmp :
      1 / (30 * (n : ℝ) ^ 2 * Real.log (6 * (n : ℝ))) ≤ Real.log 2 / (18 * (n : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hden_pos h18_pos]
    have hprod : (0.6 : ℝ) ≤ Real.log (6 * (n : ℝ)) * Real.log 2 := by nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  rw [blanksbyMontgomeryConst_def]
  linarith

end Constant

/-! ### Algebraic and Determinant Helpers -/

section Helpers

private lemma zmod_comp_X_pow_eq_pow {p : ℕ} [Fact p.Prime] (Q : (ZMod p)[X]) :
    Q.comp (X ^ p) = Q ^ p := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_comp, hf, hg, add_pow_char]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow,
      ← C_pow, ZMod.pow_card a, ← pow_mul, ← pow_mul, mul_comm p n]

private lemma exists_comp_X_pow_sub_pow_eq_prime_mul {p : ℕ} (hp : p.Prime) (P : ℤ[X]) :
    ∃ H : ℤ[X], P.comp (X ^ p) - P ^ p = C (p : ℤ) * H := by
  have : Fact p.Prime := ⟨hp⟩
  have hmap : (P.comp (X ^ p) - P ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, map_comp, Polynomial.map_pow, Polynomial.map_pow, map_X,
      zmod_comp_X_pow_eq_pow, sub_self]
  let D : ℤ[X] := P.comp (X ^ p) - P ^ p
  have hdvd : ∀ k : ℕ, (p : ℤ) ∣ D.coeff k := by
    intro k
    have hk : ((D.coeff k : ℤ) : ZMod p) = 0 := by
      rw [← eq_intCast (Int.castRingHom (ZMod p)) (D.coeff k), ← coeff_map, hmap, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (D.coeff k) p).mp hk
  refine ⟨∑ k ∈ D.support, C (D.coeff k / (p : ℤ)) * X ^ k, ?_⟩
  ext k
  change D.coeff k = (C (p : ℤ) * ∑ m ∈ D.support, C (D.coeff m / (p : ℤ)) * X ^ m).coeff k
  rw [coeff_C_mul, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := k)]
  rw [Finset.sum_ite_eq']
  by_cases hk : k ∈ D.support
  · simp only [hk, ↓reduceIte]
    exact (Int.mul_ediv_cancel' (hdvd k)).symm
  · simp only [hk, ↓reduceIte, mul_zero]
    exact notMem_support_iff.mp hk

private lemma isIntegral_int_of_galois_fixed {P_Q : ℚ[X]} (hsep : P_Q.Separable)
    {x : P_Q.SplittingField} (hint : IsIntegral ℤ x)
    (hfix : ∀ g : P_Q.SplittingField ≃ₐ[ℚ] P_Q.SplittingField, g x = x) :
    ∃ m : ℤ, (m : P_Q.SplittingField) = x := by
  have : IsGalois ℚ P_Q.SplittingField :=
    IsGalois.of_separable_splitting_field hsep
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hfix
  have hq_int : IsIntegral ℤ q :=
    isIntegral_algebraMap_iff.mp (hq.symm ▸ hint)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨m, ?_⟩
  rw [← hq, ← hm]
  simp

private lemma galois_fixed_prod_sub_sq {d : ℕ} {L : Type*} [Field L] [Algebra ℚ L]
    (y : Fin d → L)
    (hy : ∀ g : L ≃ₐ[ℚ] L, ∃ σ : Equiv.Perm (Fin d), ∀ j, g (y j) = y (σ j))
    (g : L ≃ₐ[ℚ] L) :
    g ((∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (y j - y i)) ^ 2) =
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (y j - y i)) ^ 2 := by
  let N : ℕ := ∑ i : Fin d, (Finset.Ioi i).card
  let E : L := ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (y j - y i)
  let S₁ : Finset (Fin d × Fin d) :=
    (Finset.univ : Finset (Fin d)).offDiag.filter fun p ↦ p.1 < p.2
  let S₂ : Finset (Fin d × Fin d) :=
    (Finset.univ : Finset (Fin d)).offDiag.filter fun p ↦ p.2 < p.1
  let P_off : L := ∏ p ∈ (Finset.univ : Finset (Fin d)).offDiag, (y p.2 - y p.1)
  have hP1 : ∏ p ∈ S₁, (y p.2 - y p.1) = E := by
    rw [show E = ∏ p ∈ Finset.univ.sigma (fun i : Fin d ↦ Finset.Ioi i),
        (y p.2 - y p.1) from Finset.prod_sigma' _ _ _]
    refine (Finset.prod_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp only [S₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact ⟨hp.ne, hp⟩
    · intro p₁ _ p₂ _ h
      ext <;> simp_all
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩, by simp [hp.2], rfl⟩
    · intro _ _; rfl
  have hP2 : ∏ p ∈ S₂, (y p.2 - y p.1) = (-1 : L) ^ N * E := by
    have hswap : ∏ p ∈ S₂, (y p.2 - y p.1) = ∏ p ∈ S₁, -(y p.2 - y p.1) := by
      refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S₂, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
        simp only [S₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
        exact ⟨hp.1.symm, hp.2⟩
      · intro p₁ _ p₂ _ h
        ext <;> simp_all [Prod.ext_iff]
      · intro p hp
        simp only [S₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by simp [S₂, hp.1.symm, hp.2], rfl⟩
      · intro p _; simp only [neg_sub]
    rw [hswap, Finset.prod_neg, hP1]
    have hcard : S₁.card = N := by
      change S₁.card = ∑ i : Fin d, (Finset.Ioi i).card
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [S₁, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
        simp [hp.2]
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
        exact ⟨(p.1, p.2), by simp [S₁, hp.ne, hp], rfl⟩
    rw [hcard]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion : (Finset.univ : Finset (Fin d)).offDiag = S₁ ∪ S₂ := by
    ext p
    simp only [S₁, S₂, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hne, h⟩
    · rintro (⟨hne, -⟩ | ⟨hne, -⟩) <;> exact hne
  have hP_off_eq : P_off = (-1 : L) ^ N * E ^ 2 := by
    rw [show P_off = ∏ p ∈ (Finset.univ : Finset (Fin d)).offDiag, (y p.2 - y p.1) from rfl,
      hunion, Finset.prod_union hdisj, hP1, hP2]
    ring
  have hsq : E ^ 2 = (-1 : L) ^ N * P_off := by
    rw [hP_off_eq, ← mul_assoc, ← sq, ← pow_mul, mul_comm N 2, pow_mul, neg_one_sq,
      one_pow, one_mul]
  obtain ⟨σ, hσ⟩ := hy g
  have hg_off : g P_off = P_off := by
    rw [show P_off = ∏ p ∈ (Finset.univ : Finset (Fin d)).offDiag, (y p.2 - y p.1) from rfl,
      map_prod]
    simp_rw [map_sub, hσ]
    refine Finset.prod_bij (fun p _ ↦ (σ p.1, σ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
      exact σ.injective.ne hp
    · intro p₁ _ p₂ _ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact Prod.ext (σ.injective h1) (σ.injective h2)
    · intro p hp
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
      refine ⟨(σ.symm p.1, σ.symm p.2), ?_, by simp⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
      exact σ.symm.injective.ne hp
    · intro _ _; rfl
  change g (E ^ 2) = E ^ 2
  rw [hsq, map_mul, map_pow, map_neg, map_one, hg_off]

private lemma vandermonde_addCases_det {d : ℕ} (z f : Fin d → ℂ) (P_C : ℂ[X])
    (hP : P_C = ∏ i : Fin d, (X - C (z i))) :
    (Matrix.vandermonde (Fin.addCases z f)).det =
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (z j - z i)) *
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (f j - f i)) *
        ∏ j : Fin d, P_C.eval (f j) := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_add]
  have hleft :
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi (Fin.castAdd d i),
          (Fin.addCases z f j - Fin.addCases z f (Fin.castAdd d i))) =
        (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (z j - z i)) * ∏ j : Fin d, P_C.eval (f j) := by
    have hsplit (i : Fin d) :
        (∏ j ∈ Finset.Ioi (Fin.castAdd d i),
            (Fin.addCases z f j - Fin.addCases z f (Fin.castAdd d i))) =
          (∏ j ∈ Finset.Ioi i, (z j - z i)) * ∏ j : Fin d, (f j - z i) := by
      have hdisj :
          Disjoint ((Finset.Ioi (Fin.castAdd d i)).filter fun j : Fin (d + d) ↦ (j : ℕ) < d)
            ((Finset.Ioi (Fin.castAdd d i)).filter fun j : Fin (d + d) ↦ d ≤ (j : ℕ)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        omega
      have hunion :
          Finset.Ioi (Fin.castAdd d i) =
            (Finset.Ioi (Fin.castAdd d i)).filter (fun j : Fin (d + d) ↦ (j : ℕ) < d) ∪
              (Finset.Ioi (Fin.castAdd d i)).filter (fun j : Fin (d + d) ↦ d ≤ (j : ℕ)) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioi]
        omega
      rw [hunion, Finset.prod_union hdisj, Fin.addCases_left]
      congr 1
      · refine (Finset.prod_bij (fun j _ ↦ Fin.castAdd d j) ?_ ?_ ?_ ?_).symm
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Fin.val_castAdd] at hj ⊢
          exact ⟨hj, j.isLt⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Fin.val_castAdd] at hj
          refine ⟨⟨j.val, hj.2⟩, ?_, Fin.ext rfl⟩
          simp only [Finset.mem_Ioi, Fin.lt_def]
          exact hj.1
        · intro j _
          rw [Fin.addCases_left]
      · refine (Finset.prod_bij (fun j _ ↦ Fin.natAdd d j) ?_ ?_ ?_ ?_).symm
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Fin.val_natAdd,
            Fin.val_castAdd]
          omega
        · intro j₁ _ j₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Fin.val_castAdd] at hj
          refine ⟨⟨j.val - d, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
        · intro j _
          rw [Fin.addCases_right]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hP, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  have hright :
      (∏ i : Fin d, ∏ j ∈ Finset.Ioi (Fin.natAdd d i),
          (Fin.addCases z f j - Fin.addCases z f (Fin.natAdd d i))) =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (f j - f i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.addCases_right]
    refine (Finset.prod_bij (fun j _ ↦ Fin.natAdd d j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_natAdd] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_Ioi, Fin.lt_def, Fin.val_natAdd] at hj
      refine ⟨⟨j.val - d, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [Finset.mem_Ioi, Fin.lt_def]
      omega
    · intro j _
      rw [Fin.addCases_right]
  rw [hleft, hright]
  ring

private lemma pow_inj_of_minpoly_roots {P : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) {p : ℕ} (hp : p.Prime)
    (hlt : P.natDegree < p - 1) {u v : ℂ} (hu : P.aeval u = 0) (hv : P.aeval v = 0)
    (hu0 : u ≠ 0) (huv : u ^ p = v ^ p) : u = v := by
  by_contra hne
  let P_Q : ℚ[X] := P.map (algebraMap ℤ ℚ)
  have hP_Q_monic : P_Q.Monic := hP.map (algebraMap ℤ ℚ)
  have hu_aeval : P_Q.aeval u = 0 := by
    change (P.map (algebraMap ℤ ℚ)).aeval u = 0
    rw [aeval_map_algebraMap]
    exact hu
  have hv_aeval : P_Q.aeval v = 0 := by
    change (P.map (algebraMap ℤ ℚ)).aeval v = 0
    rw [aeval_map_algebraMap]
    exact hv
  have hu_int : IsIntegral ℚ u := ⟨P_Q, hP_Q_monic, hu_aeval⟩
  have hmu : minpoly ℚ u = P_Q :=
    (minpoly.eq_of_irreducible_of_monic hirr hu_aeval hP_Q_monic).symm
  have hmv : minpoly ℚ v = P_Q :=
    (minpoly.eq_of_irreducible_of_monic hirr hv_aeval hP_Q_monic).symm
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({u ^ p} : Set ℂ)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({u} : Set ℂ)
  have huK : u ∈ K := IntermediateField.mem_adjoin_simple_self ℚ u
  have hFK : F ≤ K :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (pow_mem huK p))
  let f : F[X] := minpoly (↥F) u
  have hu_F : IsIntegral (↥F) u := hu_int.tower_top
  let m : ℕ := f.natDegree
  have hm_pos : 0 < m := minpoly.natDegree_pos hu_F
  have hf_dvd : f ∣ P_Q.map (algebraMap ℚ (↥F)) := by
    apply minpoly.dvd (↥F) u
    rw [aeval_map_algebraMap]
    exact hu_aeval
  have hPQ_map_ne : (P_Q.map (algebraMap ℚ (↥F))) ≠ 0 :=
    (hP_Q_monic.map (algebraMap ℚ (↥F))).ne_zero
  have hm_le : m ≤ P.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hf_dvd hPQ_map_ne
    rwa [hP_Q_monic.natDegree_map, hP.natDegree_map] at h1
  have hmp_cop : Nat.Coprime m p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm_pos (by omega))).symm
  have hup_mem : u ^ p ∈ F := IntermediateField.mem_adjoin_simple_self ℚ (u ^ p)
  have hf_dvd_bin : f ∣ X ^ p - C ⟨u ^ p, hup_mem⟩ := by
    apply minpoly.dvd (↥F) u
    simp [sub_self]
  let f_C : ℂ[X] := f.map (algebraMap (↥F) ℂ)
  have hf_monic : f.Monic := minpoly.monic hu_F
  have hfC_monic : f_C.Monic := hf_monic.map (algebraMap (↥F) ℂ)
  have hfC_splits : f_C.Splits := IsAlgClosed.splits f_C
  have hroots_card : f_C.roots.card = m := by
    simpa [f_C, hf_monic.natDegree_map] using hfC_splits.natDegree_eq_card_roots.symm
  let c : ℂ := f_C.roots.prod
  have hc_eval : f_C.eval 0 = (-1 : ℂ) ^ m * c := by
    have hprod := hfC_splits.eq_prod_roots_of_monic hfC_monic
    conv_lhs => rw [hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C, zero_sub]
    rw [Multiset.prod_map_neg, hroots_card]
  have hc_eq : c = (-1 : ℂ) ^ m * algebraMap (↥F) ℂ (f.coeff 0) := by
    have h0 : f_C.eval 0 = algebraMap (↥F) ℂ (f.coeff 0) := by
      rw [← coeff_zero_eq_eval_zero, coeff_map]
    rw [← h0, hc_eval, ← mul_assoc, ← pow_add, ← two_mul]
    simp
  have hcF : c ∈ F := by
    rw [hc_eq]
    exact mul_mem (pow_mem (neg_mem (one_mem F)) m) (Subtype.mem _)
  have hc_pow : c ^ p = (u ^ m) ^ p := by
    have hmap : c ^ p = (f_C.roots.map fun r ↦ r ^ p).prod := by
      rw [Multiset.prod_map_pow]
      simp [c]
    have hconst : (f_C.roots.map fun r ↦ r ^ p) = Multiset.replicate m (u ^ p) := by
      rw [← hroots_card, ← Multiset.map_const' (f_C.roots) (u ^ p)]
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      have hroot : f_C.IsRoot r := isRoot_of_mem_roots hr
      have haeval : f.aeval r = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        exact hroot
      obtain ⟨Q, hQ⟩ := hf_dvd_bin
      have hbin : (X ^ p - C (⟨u ^ p, hup_mem⟩ : ↥F)).aeval r = 0 := by
        rw [hQ, map_mul, haeval, zero_mul]
      rw [map_sub, map_pow, aeval_X, aeval_C] at hbin
      exact sub_eq_zero.mp hbin
    rw [hmap, hconst, Multiset.prod_replicate, ← pow_mul, ← pow_mul, mul_comm p m]
  let ζ : ℂ := c / u ^ m
  have hζK : ζ ∈ K := div_mem (hFK hcF) (pow_mem huK m)
  have hζ_pow : ζ ^ p = 1 := by
    rw [div_pow, hc_pow, div_self (pow_ne_zero _ (pow_ne_zero _ hu0))]
  by_cases hζ1 : ζ = 1
  · have humF : u ^ m ∈ F := by
      have h : c = u ^ m := by
        rw [show ζ = c / u ^ m from rfl, div_eq_one_iff_eq (pow_ne_zero _ hu0)] at hζ1
        exact hζ1
      exact h ▸ hcF
    let a : ℤ := Nat.gcdA m p
    let b : ℤ := Nat.gcdB m p
    have hbez : (1 : ℤ) = m * a + p * b := by
      have hgcd : (Nat.gcd m p : ℤ) = 1 := by exact_mod_cast hmp_cop.gcd_eq_one
      rw [← hgcd]
      exact Nat.gcd_eq_gcd_ab m p
    have hu_eq : u = (u ^ m) ^ a * (u ^ p) ^ b := by
      calc u = u ^ (1 : ℤ) := (zpow_one u).symm
        _ = u ^ ((m : ℤ) * a + (p : ℤ) * b) := by rw [hbez]
        _ = (u ^ (m : ℤ)) ^ a * (u ^ (p : ℤ)) ^ b := by
          rw [zpow_add₀ hu0, zpow_mul, zpow_mul]
        _ = (u ^ m) ^ a * (u ^ p) ^ b := by simp
    have huF : u ∈ F := by
      rw [hu_eq]
      exact mul_mem (zpow_mem humF a) (zpow_mem hup_mem b)
    let σ : K →ₐ[ℚ] ℂ :=
      (IntermediateField.adjoin.powerBasis hu_int).lift v <| by
        rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmu, ← hmv]
        exact minpoly.aeval ℚ v
    have hσ_u : σ ⟨u, huK⟩ = v :=
      (IntermediateField.adjoin.powerBasis hu_int).lift_gen v _
    let E : IntermediateField ℚ ℂ :=
      { carrier := {x : ℂ | ∃ hx : x ∈ K, σ ⟨x, hx⟩ = x}
        mul_mem' := by
          rintro x y ⟨hx, hσx⟩ ⟨hy, hσy⟩
          refine ⟨mul_mem hx hy, ?_⟩
          change σ (⟨x, hx⟩ * ⟨y, hy⟩) = x * y
          rw [map_mul, hσx, hσy]
        one_mem' := ⟨one_mem K, map_one σ⟩
        add_mem' := by
          rintro x y ⟨hx, hσx⟩ ⟨hy, hσy⟩
          refine ⟨add_mem hx hy, ?_⟩
          change σ (⟨x, hx⟩ + ⟨y, hy⟩) = x + y
          rw [map_add, hσx, hσy]
        zero_mem' := ⟨zero_mem K, map_zero σ⟩
        inv_mem' := by
          rintro x ⟨hx, hσx⟩
          refine ⟨inv_mem hx, ?_⟩
          change σ (⟨x, hx⟩⁻¹) = x⁻¹
          rw [map_inv₀, hσx]
        algebraMap_mem' := fun q ↦ ⟨algebraMap_mem K q, σ.commutes q⟩ }
    have hFE : F ≤ E := by
      refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
      refine ⟨hFK hup_mem, ?_⟩
      change σ (⟨u, huK⟩ ^ p) = u ^ p
      rw [map_pow, hσ_u, huv]
    obtain ⟨_, hσu⟩ := hFE huF
    exact hne (hσ_u.symm.trans hσu).symm
  · have hord_dvd : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζ_pow
    have hord_ne1 : orderOf ζ ≠ 1 := by
      intro h1
      exact hζ1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf ζ = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    have hprim : IsPrimitiveRoot ζ p := by
      rw [← hord_eq]
      exact IsPrimitiveRoot.orderOf ζ
    have hmin_ζ : minpoly ℚ ζ = cyclotomic p ℚ :=
      (cyclotomic_eq_minpoly_rat hprim hp.pos).symm
    let Lζ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    have hLζ_le : Lζ ≤ K := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hζK)
    have hζ_int : IsIntegral ℤ ζ := ⟨X ^ p - 1, monic_X_pow_sub_C 1 hp.ne_zero, by simp [hζ_pow]⟩
    have hζ_int_Q : IsIntegral ℚ ζ := hζ_int.tower_top
    have hfin_Lζ : Module.finrank ℚ Lζ = p - 1 := by
      rw [IntermediateField.adjoin.finrank hζ_int_Q, hmin_ζ, natDegree_cyclotomic,
        Nat.totient_prime hp]
    have hfin_K : Module.finrank ℚ K = P.natDegree := by
      rw [IntermediateField.adjoin.finrank hu_int, hmu, hP.natDegree_map]
    let : Algebra Lζ K := RingHom.toAlgebra (IntermediateField.inclusion hLζ_le)
    have : IsScalarTower ℚ Lζ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hdvd_deg : (p - 1) ∣ P.natDegree := by
      rw [← hfin_Lζ, ← hfin_K]
      exact ⟨Module.finrank Lζ K, (Module.finrank_mul_finrank ℚ Lζ K).symm⟩
    have hP_pos : 0 < P.natDegree := by
      rw [← hP.natDegree_map (algebraMap ℤ ℚ)]
      change 0 < P_Q.natDegree
      rw [← hmu]
      exact minpoly.natDegree_pos hu_int
    have hle := Nat.le_of_dvd hP_pos hdvd_deg
    omega

private lemma vandermonde_det_lower_bound {d p : ℕ} {P : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible (P.map (algebraMap ℤ ℚ))) (hp : p.Prime)
    (y : Fin d → (P.map (algebraMap ℤ ℚ)).SplittingField)
    (hy_aeval : ∀ j, P.aeval (y j) = 0)
    (hy_inj : Function.Injective y)
    (hgal : ∀ g : (P.map (algebraMap ℤ ℚ)).SplittingField ≃ₐ[ℚ]
        (P.map (algebraMap ℤ ℚ)).SplittingField,
      ∃ σ : Equiv.Perm (Fin d), ∀ j, g (y j) = y (σ j))
    (ι : (P.map (algebraMap ℤ ℚ)).SplittingField →ₐ[ℚ] ℂ)
    (z : Fin d → ℂ) (hz_eq : ∀ j, z j = ι (y j))
    (P_C : ℂ[X]) (hPC : P_C = P.map (Int.castRingHom ℂ))
    (hPC_prod : P_C = ∏ j : Fin d, (X - C (z j)))
    (hpow_ne_orig : ∀ i j : Fin d, z i ^ p ≠ z j)
    (hpow_inj : Function.Injective (fun j ↦ z j ^ p)) :
    (p : ℝ) ^ (2 * d) ≤ ‖(Matrix.vandermonde (Fin.addCases z (fun j ↦ z j ^ p))).det‖ ^ 2 := by
  let P_Q := P.map (algebraMap ℤ ℚ)
  let L := P_Q.SplittingField
  have hsep : P_Q.Separable := hirr.separable
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    apply hy_inj
    apply ι.injective
    change ι (y i) = ι (y j)
    rw [← hz_eq i, ← hz_eq j, hij]
  have hy_int (j : Fin d) : IsIntegral ℤ (y j) := ⟨P, hP, hy_aeval j⟩
  let E1_L : L := ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (y j - y i)
  let E2_L : L := ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (y j ^ p - y i ^ p)
  have hE1_ne : E1_L ≠ 0 := by
    intro h0
    have hι : ι E1_L = 0 := by rw [h0, map_zero]
    simp only [E1_L, map_prod, map_sub] at hι
    have hι' : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (z j - z i)) = 0 := by
      simpa only [← hz_eq] using hι
    rw [Finset.prod_eq_zero_iff] at hι'
    obtain ⟨i, -, hi⟩ := hι'
    rw [Finset.prod_eq_zero_iff] at hi
    obtain ⟨j, hj, hij⟩ := hi
    exact (Finset.mem_Ioi.mp hj).ne' (hz_inj (sub_eq_zero.mp hij))
  have hE2_ne : E2_L ≠ 0 := by
    intro h0
    have hι : ι E2_L = 0 := by rw [h0, map_zero]
    simp only [E2_L, map_prod, map_sub, map_pow] at hι
    have hι' : (∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (z j ^ p - z i ^ p)) = 0 := by
      simpa only [← hz_eq] using hι
    rw [Finset.prod_eq_zero_iff] at hι'
    obtain ⟨i, -, hi⟩ := hι'
    rw [Finset.prod_eq_zero_iff] at hi
    obtain ⟨j, hj, hij⟩ := hi
    exact (Finset.mem_Ioi.mp hj).ne' (hpow_inj (sub_eq_zero.mp hij))
  have hE1_int : IsIntegral ℤ (E1_L ^ 2) :=
    (IsIntegral.prod _ fun i _ ↦ IsIntegral.prod _ fun j _ ↦
      (hy_int j).sub (hy_int i)).pow 2
  have hE2_int : IsIntegral ℤ (E2_L ^ 2) :=
    (IsIntegral.prod _ fun i _ ↦ IsIntegral.prod _ fun j _ ↦
      ((hy_int j).pow p).sub ((hy_int i).pow p)).pow 2
  obtain ⟨m1, hm1⟩ := isIntegral_int_of_galois_fixed hsep hE1_int
    (galois_fixed_prod_sub_sq y hgal)
  obtain ⟨m2, hm2⟩ := isIntegral_int_of_galois_fixed hsep hE2_int
    (galois_fixed_prod_sub_sq (fun j ↦ y j ^ p) fun g ↦ by
      obtain ⟨σ, hσ⟩ := hgal g
      exact ⟨σ, fun j ↦ by rw [map_pow, hσ]⟩)
  have hm1_ne : m1 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm1
    exact pow_ne_zero 2 hE1_ne hm1.symm
  have hm2_ne : m2 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm2
    exact pow_ne_zero 2 hE2_ne hm2.symm
  obtain ⟨H, hH⟩ := exists_comp_X_pow_sub_pow_eq_prime_mul hp P
  have hH_aeval_L (j : Fin d) : P.aeval (y j ^ p) = (p : L) * H.aeval (y j) := by
    have h1 := congrArg (aeval (y j)) hH
    rw [map_sub, map_pow, aeval_comp, aeval_X_pow, hy_aeval j, zero_pow hp.ne_zero, sub_zero,
      map_mul, aeval_C, eq_intCast, Int.cast_natCast] at h1
    exact h1
  let PH_L : L := ∏ j : Fin d, H.aeval (y j)
  have hPH_int : IsIntegral ℤ PH_L := by
    refine IsIntegral.prod _ fun j _ ↦ ?_
    rw [aeval_eq_sum_range]
    exact IsIntegral.sum _ fun k _ ↦ IsIntegral.smul _ ((hy_int j).pow k)
  have hPH_fix (g : L ≃ₐ[ℚ] L) : g PH_L = PH_L := by
    obtain ⟨σ, hσ⟩ := hgal g
    simp only [PH_L, map_prod]
    have hterm (j : Fin d) : g (H.aeval (y j)) = H.aeval (y (σ j)) := by
      have hev := H.hom_eval₂ (algebraMap ℤ L) (g : L →+* L) (y j)
      have hcomm : (g : L →+* L).comp (algebraMap ℤ L) = algebraMap ℤ L := RingHom.ext_int _ _
      have hg_coe (x : L) : (g : L →+* L) x = g x := rfl
      rw [hcomm, hg_coe, hg_coe, hσ j] at hev
      dsimp only [L, P_Q] at hev
      rw [aeval_def, aeval_def]
      exact hev
    simp_rw [hterm]
    exact Equiv.prod_comp σ fun j ↦ H.aeval (y j)
  obtain ⟨mH, hmH⟩ := isIntegral_int_of_galois_fixed hsep hPH_int hPH_fix
  have hPH_prod : (∏ j : Fin d, P.aeval (y j ^ p)) = (p : L) ^ d * PH_L := by
    simp_rw [hH_aeval_L, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rfl
  have hP_eval_z (j : Fin d) : P_C.eval (z j ^ p) = ι (P.aeval (y j ^ p)) := by
    have hev := P.hom_eval₂ (algebraMap ℤ L) (ι : L →+* ℂ) (y j ^ p)
    have hcomm : (ι : L →+* ℂ).comp (algebraMap ℤ L) = Int.castRingHom ℂ := RingHom.ext_int _ _
    simp only [AlgHom.coe_toRingHom, hcomm, map_pow, ← hz_eq j] at hev
    rw [hPC, ← eval₂_eq_eval_map]
    exact hev.symm
  have hPH_ne : PH_L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPH_prod
    have hι : ι (∏ j : Fin d, P.aeval (y j ^ p)) = 0 := by rw [hPH_prod, map_zero]
    simp only [map_prod] at hι
    rw [Finset.prod_eq_zero_iff] at hι
    obtain ⟨j, -, hj⟩ := hι
    have hroot : P_C.IsRoot (z j ^ p) := by
      rw [IsRoot.def, hP_eval_z, hj]
    rw [hPC_prod, isRoot_prod] at hroot
    obtain ⟨i, -, hi⟩ := hroot
    exact hpow_ne_orig j i (sub_eq_zero.mp (by simpa using hi))
  have hmH_ne : mH ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hmH
    exact hPH_ne hmH.symm
  have hdetA :
      (Matrix.vandermonde (Fin.addCases z (fun j ↦ z j ^ p))).det =
        ι E1_L * ι E2_L * ∏ j : Fin d, P_C.eval (z j ^ p) := by
    have h := vandermonde_addCases_det z (fun j ↦ z j ^ p) P_C hPC_prod
    simp only [E1_L, E2_L, map_prod, map_sub, map_pow]
    simpa only [← hz_eq] using h
  have hdetA_sq : ‖(Matrix.vandermonde (Fin.addCases z (fun j ↦ z j ^ p))).det‖ ^ 2 =
      (|(m1 : ℝ)| * |(m2 : ℝ)|) * ((p : ℝ) ^ (2 * d) * |(mH : ℝ)| ^ 2) := by
    have hnorm_sq (a : ℂ) : ‖a‖ ^ 2 = ‖a ^ 2‖ := (norm_pow a 2).symm
    rw [hdetA, norm_mul, norm_mul, mul_pow, mul_pow, hnorm_sq (ι E1_L), hnorm_sq (ι E2_L),
      ← map_pow, ← map_pow, ← hm1, ← hm2]
    have hprod_eq : (∏ j : Fin d, P_C.eval (z j ^ p)) = (p : ℂ) ^ d * (mH : ℂ) := by
      simp_rw [hP_eval_z, ← map_prod, hPH_prod, ← hmH]
      simp
    rw [hprod_eq, map_intCast, map_intCast, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_intCast, Complex.norm_intCast, Complex.norm_intCast, mul_pow, ← pow_mul,
      mul_comm d 2]
  rw [hdetA_sq]
  have hm1_ge : (1 : ℝ) ≤ |(m1 : ℝ)| := by exact_mod_cast Int.one_le_abs hm1_ne
  have hm2_ge : (1 : ℝ) ≤ |(m2 : ℝ)| := by exact_mod_cast Int.one_le_abs hm2_ne
  have hmH_ge : (1 : ℝ) ≤ |(mH : ℝ)| := by exact_mod_cast Int.one_le_abs hmH_ne
  have hmH_sq : (1 : ℝ) ≤ |(mH : ℝ)| ^ 2 := one_le_pow₀ hmH_ge
  calc (p : ℝ) ^ (2 * d)
      = (1 * 1) * ((p : ℝ) ^ (2 * d) * 1) := by ring
    _ ≤ (|(m1 : ℝ)| * |(m2 : ℝ)|) * ((p : ℝ) ^ (2 * d) * |(mH : ℝ)| ^ 2) := by gcongr

open scoped _root_.Matrix in
private lemma vandermonde_det_upper_bound {d p : ℕ} (hp_le : p ≤ 8 * d)
    (z : Fin d → ℂ) {R : ℝ} (hR1 : 1 < R) (hR_le : ∀ j, ‖z j‖ ≤ R) :
    ‖(Matrix.vandermonde (Fin.addCases z (fun j ↦ z j ^ p))).det‖ ^ 2 ≤
      (R ^ (18 * d ^ 2) * (2 * (d : ℝ))) ^ (2 * d) := by
  let w : Fin (d + d) → ℂ := Fin.addCases z (fun j ↦ z j ^ p)
  let A : Matrix (Fin (d + d)) (Fin (d + d)) ℂ := Matrix.vandermonde w
  let s : Fin (d + d) → ℝ := fun k ↦ max 1 ‖w k‖
  have hs_ge1 (k : Fin (d + d)) : 1 ≤ s k := le_max_left 1 _
  have hs_pos (k : Fin (d + d)) : 0 < s k := zero_lt_one.trans_le (hs_ge1 k)
  let B : Matrix (Fin (d + d)) (Fin (d + d)) ℂ :=
    Aᵀ * Matrix.diagonal (fun k ↦ ((s k : ℂ)⁻¹ ^ (2 * d - 1)))
  have hB_had : ‖B.det‖ ^ 2 ≤ (2 * (d : ℝ)) ^ (2 * d) := by
    have hhad := PaperLib.Matrix.norm_det_sq_le_prod_sum_norm_sq B
    refine hhad.trans ?_
    have hcol (k : Fin (d + d)) : ∑ i : Fin (d + d), ‖B i k‖ ^ 2 ≤ 2 * (d : ℝ) := by
      have hle1 (i : Fin (d + d)) : ‖B i k‖ ≤ 1 := by
        simp only [B, Matrix.mul_diagonal, Matrix.transpose_apply, A, Matrix.vandermonde_apply]
        rw [norm_mul, norm_pow, norm_pow, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hs_pos k).le]
        have hk_le : ‖w k‖ ^ (i : ℕ) ≤ s k ^ (i : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _
        have hi_le : s k ^ (i : ℕ) ≤ s k ^ (2 * d - 1) :=
          pow_le_pow_right₀ (hs_ge1 k) (by have := i.isLt; omega)
        calc ‖w k‖ ^ (i : ℕ) * (s k)⁻¹ ^ (2 * d - 1)
            ≤ s k ^ (2 * d - 1) * (s k)⁻¹ ^ (2 * d - 1) := by gcongr; exact hk_le.trans hi_le
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (hs_pos k).ne', one_pow]
      calc ∑ i : Fin (d + d), ‖B i k‖ ^ 2
          ≤ ∑ _i : Fin (d + d), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa using pow_le_pow_left₀ (norm_nonneg _) (hle1 i) 2
        _ = 2 * (d : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, Nat.cast_add, two_mul]
    calc ∏ k : Fin (d + d), ∑ i : Fin (d + d), ‖B i k‖ ^ 2
        ≤ ∏ _k : Fin (d + d), (2 * (d : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            fun k _ ↦ hcol k
      _ = (2 * (d : ℝ)) ^ (2 * d) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul]
  have hB_det : ‖B.det‖ = ‖A.det‖ / (∏ k : Fin (d + d), s k) ^ (2 * d - 1) := by
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, norm_mul, norm_prod]
    have hprod :
        (∏ k : Fin (d + d), ‖(s k : ℂ)⁻¹ ^ (2 * d - 1)‖) =
          ((∏ k : Fin (d + d), s k) ^ (2 * d - 1))⁻¹ := by
      simp only [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs_pos _).le,
        Finset.prod_pow, Finset.prod_inv_distrib, inv_pow]
    rw [hprod, div_eq_mul_inv]
  let M : ℝ := ∏ j : Fin d, max 1 ‖z j‖
  have hM_ge1 : 1 ≤ M := by
    simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun j _ ↦ le_max_left 1 ‖z j‖)
  have hM_le : M ≤ R ^ d := by
    calc M = ∏ j : Fin d, max 1 ‖z j‖ := rfl
      _ ≤ ∏ _j : Fin d, R :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ max_le hR1.le (hR_le j)
      _ = R ^ d := by simp
  have hs_prod : ∏ k : Fin (d + d), s k = M ^ (p + 1) := by
    rw [Fin.prod_univ_add]
    have h1 : (∏ j : Fin d, s (Fin.castAdd d j)) = M := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [s, w, Fin.addCases_left]
    have h2 : (∏ j : Fin d, s (Fin.natAdd d j)) = M ^ p := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [s, w, Fin.addCases_right, norm_pow]
      rcases le_or_gt ‖z j‖ 1 with hle | hgt
      · rw [max_eq_left hle, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) hle)]
      · rw [max_eq_right hgt.le, max_eq_right (one_le_pow₀ hgt.le)]
    rw [h1, h2, pow_succ']
  have hdet_eq : ‖A.det‖ = ‖B.det‖ * M ^ ((p + 1) * (2 * d - 1)) := by
    rw [hB_det, hs_prod, pow_mul, div_mul_cancel₀]
    positivity
  have hexp_le : (p + 1) * (2 * d - 1) ≤ 18 * d ^ 2 := by
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have h1 : p + 1 ≤ 9 * d := by omega
      have h2 : 2 * d - 1 ≤ 2 * d := Nat.sub_le _ _
      calc (p + 1) * (2 * d - 1) ≤ (9 * d) * (2 * d) := Nat.mul_le_mul h1 h2
        _ = 18 * d ^ 2 := by ring
  have hM_pow : M ^ ((p + 1) * (2 * d - 1)) ≤ (R ^ (18 * d ^ 2)) ^ d := by
    calc M ^ ((p + 1) * (2 * d - 1))
        ≤ M ^ (18 * d ^ 2) := pow_le_pow_right₀ hM_ge1 hexp_le
      _ ≤ (R ^ d) ^ (18 * d ^ 2) := pow_le_pow_left₀ (by positivity) hM_le _
      _ = (R ^ (18 * d ^ 2)) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm d]
  calc ‖A.det‖ ^ 2
      = ‖B.det‖ ^ 2 * (M ^ ((p + 1) * (2 * d - 1))) ^ 2 := by rw [hdet_eq, mul_pow]
    _ ≤ (2 * (d : ℝ)) ^ (2 * d) * ((R ^ (18 * d ^ 2)) ^ d) ^ 2 := by gcongr
    _ = (R ^ (18 * d ^ 2) * (2 * (d : ℝ))) ^ (2 * d) := by
        rw [← pow_mul, mul_comm d 2, ← mul_pow, mul_comm]

end Helpers

/-! ### Blanksby--Montgomery's Effective Kronecker Gap Theorem -/

section MainTheorem

/-- **Blanksby--Montgomery effective Kronecker gap theorem** (unconditional, in Lean with standard
axioms): if
$\alpha \in \mathbb{C}$ is a nonzero algebraic integer whose minimal polynomial over $\mathbb{Q}$
has degree at most $n$, then either $\alpha$ is a root of unity or its minimal polynomial has a
complex root $\beta$ with $\|\beta\| \ge 1 + \frac{1}{30 n^2 \log(6 n)}$. -/
theorem exists_root_norm_ge_blanksbyMontgomery_of_not_isRootOfUnity
    {n : ℕ} (α : ℂ) (hα0 : α ≠ 0) (hint : IsIntegral ℤ α)
    (hdeg : (minpoly ℚ α).natDegree ≤ n) :
    (∃ k : ℕ, 0 < k ∧ α ^ k = 1) ∨
      (∃ β : ℂ, ((minpoly ℚ α).map (algebraMap ℚ ℂ)).IsRoot β ∧
        blanksbyMontgomeryConst n ≤ ‖β‖) := by
  classical
  let P : ℤ[X] := minpoly ℤ α
  have hP_monic : P.Monic := minpoly.monic hint
  have hα_int_Q : IsIntegral ℚ α := hint.tower_top
  have hP_Q_eq : P.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
  have hirr : Irreducible (P.map (algebraMap ℤ ℚ)) := by
    rw [hP_Q_eq]
    exact minpoly.irreducible hα_int_Q
  have hsep : (P.map (algebraMap ℤ ℚ)).Separable := hirr.separable
  let d : ℕ := P.natDegree
  have hd_eq : d = (minpoly ℚ α).natDegree := by
    rw [← hP_Q_eq, hP_monic.natDegree_map]
  have hd_pos : 1 ≤ d := by
    rw [hd_eq]
    exact minpoly.natDegree_pos hα_int_Q
  have hd_le_n : d ≤ n := hd_eq ▸ hdeg
  have hn_ge_one : 1 ≤ n := hd_pos.trans hd_le_n
  have hPc0 : P.coeff 0 ≠ 0 := by
    intro hc0
    have hXdvd : X ∣ P := X_dvd_iff.mpr hc0
    have hX_dvd_Q : X ∣ minpoly ℚ α := by
      rw [← hP_Q_eq]
      simpa using map_dvd (algebraMap ℤ ℚ) hXdvd
    have hX_eq : minpoly ℚ α = X := by
      obtain ⟨Q, hQ⟩ := hX_dvd_Q
      rcases (minpoly.irreducible hα_int_Q).isUnit_or_isUnit hQ with hXu | hQu
      · exact False.elim (not_isUnit_X hXu)
      · obtain ⟨q, hq⟩ := Polynomial.isUnit_iff.mp hQu
        have hlc := (minpoly.monic hα_int_Q).leadingCoeff
        rw [hQ, ← hq.2, leadingCoeff_mul, leadingCoeff_X, one_mul, leadingCoeff_C] at hlc
        rw [hQ, ← hq.2, hlc, map_one, mul_one]
    have h0 : aeval α (X : ℚ[X]) = 0 := by
      rw [← hX_eq]
      exact minpoly.aeval ℚ α
    simp only [aeval_X] at h0
    exact hα0 h0
  let P_Q : ℚ[X] := P.map (algebraMap ℤ ℚ)
  let L := P_Q.SplittingField
  let P_L : L[X] := P_Q.map (algebraMap ℚ L)
  have hPQ_monic : P_Q.Monic := hP_monic.map (algebraMap ℤ ℚ)
  have hPL_monic : P_L.Monic := hPQ_monic.map (algebraMap ℚ L)
  have hPL_splits : P_L.Splits := Polynomial.SplittingField.splits P_Q
  have hPL_sep : P_L.Separable := hsep.map
  have hPL_nodup : P_L.roots.Nodup := nodup_roots hPL_sep
  have hPL_card : P_L.roots.card = d := by
    have h := hPL_splits.natDegree_eq_card_roots
    rw [hPQ_monic.natDegree_map, hP_monic.natDegree_map] at h
    exact h.symm
  let rlist : List L := P_L.roots.toList
  have hrlist_len : rlist.length = d := by
    rw [Multiset.length_toList, hPL_card]
  have hrlist_nodup : rlist.Nodup :=
    Multiset.coe_nodup.mp (by simpa [rlist] using hPL_nodup)
  let y : Fin d → L := fun j ↦ rlist[j.val]'(by rw [hrlist_len]; exact j.isLt)
  have hy_inj : Function.Injective y := by
    intro i j hij
    exact Fin.ext (hrlist_nodup.getElem_inj_iff.mp hij)
  have hy_roots : Multiset.ofList (List.ofFn y) = P_L.roots := by
    have hlist : List.ofFn y = rlist := by
      refine List.ext_getElem (by simp [hrlist_len]) fun i h1 h2 ↦ ?_
      simp [y]
    rw [hlist, Multiset.coe_toList]
  have hPL_prod : P_L = ∏ j : Fin d, (X - C (y j)) := by
    rw [hPL_splits.eq_prod_roots_of_monic hPL_monic, ← hy_roots, Multiset.map_coe,
      Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  have hy_aeval (j : Fin d) : P.aeval (y j) = 0 := by
    have hmem : y j ∈ P_L.roots := by
      rw [← hy_roots, Multiset.mem_coe, List.mem_ofFn]
      exact ⟨j, rfl⟩
    have hroot : P_L.IsRoot (y j) := isRoot_of_mem_roots hmem
    rw [IsRoot.def, ← eval₂_eq_eval_map] at hroot
    rw [aeval_def, IsScalarTower.algebraMap_eq ℤ ℚ L]
    simpa only [P_L, P_Q, eval₂_map] using hroot
  let ι : L →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift (L := ℂ) P_Q (IsAlgClosed.splits _)
  let z : Fin d → ℂ := fun j ↦ ι (y j)
  have hz_inj : Function.Injective z := ι.injective.comp hy_inj
  have hz_aeval (j : Fin d) : P.aeval (z j) = 0 := by
    have hev := P.hom_eval₂ (algebraMap ℤ L) (ι : L →+* ℂ) (y j)
    have hcomm : (ι : L →+* ℂ).comp (algebraMap ℤ L) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    simp only [AlgHom.coe_toRingHom, hcomm] at hev
    have h := congrArg ι (hy_aeval j)
    rw [map_zero, aeval_def] at h
    rw [aeval_def]
    change eval₂ (algebraMap ℤ ℂ) (ι (y j)) P = 0
    rw [← hev]
    exact h
  let P_C : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPC_eq : P_C = (minpoly ℚ α).map (algebraMap ℚ ℂ) := by
    rw [← hP_Q_eq, Polynomial.map_map]
    rfl
  have hPC_prod : P_C = ∏ j : Fin d, (X - C (z j)) := by
    have hmap : P_C = P_L.map (ι : L →+* ℂ) := by
      simp only [P_C, P_L, P_Q, Polynomial.map_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [hmap, hPL_prod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [z]
  have hz_root (j : Fin d) : P_C.IsRoot (z j) := by
    rw [hPC_prod, isRoot_prod]
    exact ⟨j, Finset.mem_univ j, by simp⟩
  have hz_ne_zero (j : Fin d) : z j ≠ 0 := by
    intro h0
    have ha := hz_aeval j
    rw [h0] at ha
    have hc0 : (P.coeff 0 : ℂ) = 0 := by
      simpa only [aeval_def, eval₂_at_zero, eq_intCast] using ha
    exact hPc0 (Int.cast_eq_zero.mp hc0)
  let : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖z j‖)
  have hR_le (j : Fin d) : ‖z j‖ ≤ R := Finset.le_sup' (fun j : Fin d ↦ ‖z j‖) (Finset.mem_univ j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖z j‖)
  have hR_eq : R = ‖z j₀‖ := hj₀
  by_cases hR1 : R ≤ 1
  · left
    have hPkron : IsKronecker P := by
      rw [isKronecker_def]
      refine ⟨hP_monic, fun w hw ↦ ?_⟩
      have hw_root : P_C.IsRoot w := by
        rw [IsRoot.def, ← eval₂_eq_eval_map]
        rw [aeval_def] at hw
        convert hw using 2
      rw [hPC_prod, isRoot_prod] at hw_root
      obtain ⟨j, -, hj⟩ := hw_root
      have hwj : w = z j := sub_eq_zero.mp (by simpa using hj)
      exact hwj ▸ (hR_le j).trans hR1
    have hα_aeval : P.aeval α = 0 := minpoly.aeval ℤ α
    exact hPkron.exists_pow_eq_one_of_aeval_eq_zero hα_aeval hα0
  · right
    push Not at hR1
    refine ⟨z j₀, hPC_eq ▸ hz_root j₀, ?_⟩
    rw [← hR_eq]
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (4 * d) (by omega)
    have hd_lt_pm1 : P.natDegree < p - 1 := by
      change d < p - 1
      omega
    have hgal_perm (g : L ≃ₐ[ℚ] L) : ∃ σ : Equiv.Perm (Fin d), ∀ j, g (y j) = y (σ j) := by
      have hex (j : Fin d) : ∃ k : Fin d, g (y j) = y k := by
        have hmem : g (y j) ∈ P_L.roots := by
          rw [mem_roots hPL_monic.ne_zero, IsRoot.def]
          have h1 : P_L.eval (g (y j)) = g (P_L.eval (y j)) := by
            dsimp only [P_L]
            rw [eval_map, eval_map]
            have hcomm : (g : L →+* L).comp (algebraMap ℚ L) = algebraMap ℚ L := by
              ext q; simp
            have hev := (P_Q.hom_eval₂ (algebraMap ℚ L) (g : L →+* L) (y j)).symm
            have hg_coe (x : L) : (g : L →+* L) x = g x := rfl
            rw [hcomm, hg_coe, hg_coe] at hev
            exact hev
          have h2 : P_L.eval (y j) = 0 := by
            dsimp only [P_L, P_Q]
            rw [eval_map, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ L]
            simpa only [aeval_def] using hy_aeval j
          rw [h1, h2, map_zero]
        rw [← hy_roots, Multiset.mem_coe, List.mem_ofFn] at hmem
        obtain ⟨k, hk⟩ := hmem
        exact ⟨k, hk.symm⟩
      let f : Fin d → Fin d := fun j ↦ Classical.choose (hex j)
      have hf_spec (j : Fin d) : g (y j) = y (f j) := Classical.choose_spec (hex j)
      have hf_inj : Function.Injective f := by
        intro i j hij
        apply hy_inj
        apply g.injective
        rw [hf_spec i, hf_spec j, hij]
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩
    have hpow_ne_orig (i j : Fin d) : z i ^ p ≠ z j := by
      intro heq
      have hcomp_aeval : (P.comp (X ^ p)).aeval (z i) = 0 := by
        rw [aeval_comp, aeval_X_pow, heq]
        exact hz_aeval j
      have hdvd_P : P ∣ P.comp (X ^ p) := by
        have hzi_int : IsIntegral ℤ (z i) := ⟨P, hP_monic, hz_aeval i⟩
        have hP_min : minpoly ℤ (z i) = P := by
          apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
          rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hzi_int]
          have hzi_Q : P_Q.aeval (z i) = 0 := by
            change (P.map (algebraMap ℤ ℚ)).aeval (z i) = 0
            rw [aeval_map_algebraMap]
            exact hz_aeval i
          exact (minpoly.eq_of_irreducible_of_monic hirr hzi_Q hPQ_monic).symm
        rw [← hP_min] at hcomp_aeval ⊢
        exact minpoly.isIntegrallyClosed_dvd hzi_int hcomp_aeval
      have h21 : (∃ t : ℕ, 1 < t ∧ P ∣ P.comp (X ^ t)) ↔ IsKronecker P :=
        (isKronecker_tfae hP_monic hPc0).out 2 1
      have hkron : IsKronecker P := h21.mp ⟨p, by omega, hdvd_P⟩
      have hle1 := hkron.norm_le_one_of_aeval_eq_zero (hz_aeval j₀)
      linarith [hR_eq ▸ hle1]
    have hpow_inj : Function.Injective (fun j ↦ z j ^ p) := by
      intro i j hij
      exact hz_inj (pow_inj_of_minpoly_roots hP_monic hirr hp_prime hd_lt_pm1
        (hz_aeval i) (hz_aeval j) (hz_ne_zero i) hij)
    have hlow := vandermonde_det_lower_bound hP_monic hirr hp_prime y hy_aeval hy_inj
      hgal_perm ι z (fun _ ↦ rfl) P_C rfl hPC_prod hpow_ne_orig hpow_inj
    have hhigh := vandermonde_det_upper_bound (by omega : p ≤ 8 * d) z hR1 hR_le
    have hpow_le : (p : ℝ) ^ (2 * d) ≤ (R ^ (18 * d ^ 2) * (2 * (d : ℝ))) ^ (2 * d) :=
      hlow.trans hhigh
    have h_base : (p : ℝ) ≤ R ^ (18 * d ^ 2) * (2 * (d : ℝ)) :=
      le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
    have h_two_lt : 2 < R ^ (18 * d ^ 2) := by
      have hp_real : (4 : ℝ) * (d : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
      nlinarith
    have h_two_lt_n : 2 < R ^ (18 * n ^ 2) := by
      refine h_two_lt.trans_le (pow_le_pow_right₀ hR1.le ?_)
      nlinarith
    exact blanksbyMontgomeryConst_le_of_two_lt_pow hn_ge_one hR1 h_two_lt_n

/-- Specialization of
`PaperLib.Polynomial.exists_root_norm_ge_blanksbyMontgomery_of_not_isRootOfUnity` at the exact
degree `n = (minpoly ℚ α).natDegree`. -/
theorem isRootOfUnity_or_exists_conj_norm_ge_blanksbyMontgomery
    (α : ℂ) (hα0 : α ≠ 0) (hint : IsIntegral ℤ α) :
    (∃ k : ℕ, 0 < k ∧ α ^ k = 1) ∨
      (∃ β : ℂ, ((minpoly ℚ α).map (algebraMap ℚ ℂ)).IsRoot β ∧
        blanksbyMontgomeryConst (minpoly ℚ α).natDegree ≤ ‖β‖) :=
  exists_root_norm_ge_blanksbyMontgomery_of_not_isRootOfUnity α hα0 hint le_rfl

/-- Effective Kronecker gap for monic integer polynomials: if $P \in \mathbb{Z}[X]$ is monic of
degree at most $n$ and has a nonzero root $\alpha \in \mathbb{C}$, then either $\alpha$ is a root
of unity or $P$ has a complex root $\beta$ with $\|\beta\| \ge \mathrm{blanksbyMontgomeryConst}(n)$.
-/
theorem exists_root_norm_ge_blanksbyMontgomery_of_monic_aeval_eq_zero
    {n : ℕ} {P : ℤ[X]} (hP : P.Monic) (hdeg : P.natDegree ≤ n) {α : ℂ} (hα0 : α ≠ 0)
    (hα : P.aeval α = 0) :
    (∃ k : ℕ, 0 < k ∧ α ^ k = 1) ∨
      (∃ β : ℂ, P.aeval β = 0 ∧ blanksbyMontgomeryConst n ≤ ‖β‖) := by
  have hint : IsIntegral ℤ α := ⟨P, hP, hα⟩
  have hmin_dvd : minpoly ℚ α ∣ P.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd ℚ α
    rw [aeval_map_algebraMap]
    exact hα
  have hmin_deg : (minpoly ℚ α).natDegree ≤ n := by
    have h1 := Polynomial.natDegree_le_of_dvd hmin_dvd (hP.map (algebraMap ℤ ℚ)).ne_zero
    rw [hP.natDegree_map] at h1
    exact h1.trans hdeg
  rcases exists_root_norm_ge_blanksbyMontgomery_of_not_isRootOfUnity α hα0 hint hmin_deg with
    hroot | ⟨β, hβ_root, hβ_norm⟩
  · exact Or.inl hroot
  · refine Or.inr ⟨β, ?_, hβ_norm⟩
    have hβ_min : (minpoly ℚ α).aeval β = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact hβ_root
    obtain ⟨Q, hQ⟩ := hmin_dvd
    have hPQ : (P.map (algebraMap ℤ ℚ)).aeval β = 0 := by
      rw [hQ, map_mul, hβ_min, zero_mul]
    rw [aeval_map_algebraMap] at hPQ
    exact hPQ

end MainTheorem

/-! ### Witnesses and Sharpness -/

section Witnesses

/-- Positive witness (non-root of unity): $\alpha = 2 \in \mathbb{C}$ is an algebraic integer of
degree $1$ that is not a root of unity, and its conjugate $\beta = 2$ satisfies
$\|\beta\| \ge \mathrm{blanksbyMontgomeryConst}(1)$. -/
private theorem blanksbyMontgomery_witness_two :
    IsIntegral ℤ (2 : ℂ) ∧ (minpoly ℚ (2 : ℂ)).natDegree = 1 ∧
      (∀ k : ℕ, 0 < k → (2 : ℂ) ^ k ≠ 1) ∧
      ((minpoly ℚ (2 : ℂ)).map (algebraMap ℚ ℂ)).IsRoot 2 ∧
      blanksbyMontgomeryConst 1 ≤ ‖(2 : ℂ)‖ := by
  have hint : IsIntegral ℤ (2 : ℂ) := isIntegral_algebraMap
  have hmin : minpoly ℚ (2 : ℂ) = X - C (2 : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (2 : ℚ)) ?_
      (monic_X_sub_C (2 : ℚ))).symm
    simp
  refine ⟨hint, by rw [hmin, natDegree_X_sub_C], fun k hk hpow ↦ ?_, ?_, ?_⟩
  · have hnorm : ‖(2 : ℂ) ^ k‖ = 1 := by rw [hpow, norm_one]
    rw [norm_pow, Complex.norm_ofNat] at hnorm
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
    linarith
  · rw [hmin]
    simp
  · rw [blanksbyMontgomeryConst_def, Complex.norm_ofNat]
    have hlog6 : 1 < Real.log (6 * ((1 : ℕ) : ℝ)) := one_lt_log_six_mul le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at hlog6 ⊢
    have hlt : 1 / (30 * Real.log 6) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith

/-- Positive witness (root of unity): $\alpha = 1 \in \mathbb{C}$ is a nonzero algebraic integer
of degree $1$ satisfying $1^1 = 1$, matching the first branch of the Blanksby--Montgomery dichotomy.
-/
private theorem blanksbyMontgomery_witness_one :
    (1 : ℂ) ≠ 0 ∧ IsIntegral ℤ (1 : ℂ) ∧ (minpoly ℚ (1 : ℂ)).natDegree ≤ 1 ∧
      (∃ k : ℕ, 0 < k ∧ (1 : ℂ) ^ k = 1) := by
  refine ⟨one_ne_zero, isIntegral_one, ?_, ⟨1, Nat.one_pos, pow_one 1⟩⟩
  have hmin : minpoly ℚ (1 : ℂ) = X - C (1 : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (1 : ℚ)) ?_
      (monic_X_sub_C (1 : ℚ))).symm
    simp
  rw [hmin, natDegree_X_sub_C]

/-- Sharpness witness for $\alpha \neq 0$: $\alpha = 0 \in \mathbb{C}$ is an algebraic integer of
degree $1$, yet it is neither a root of unity nor has any root of its minimal polynomial with norm
at least $\mathrm{blanksbyMontgomeryConst}(1)$. -/
private theorem blanksbyMontgomery_sharpness_zero :
    IsIntegral ℤ (0 : ℂ) ∧ (minpoly ℚ (0 : ℂ)).natDegree ≤ 1 ∧
      ¬ ((∃ k : ℕ, 0 < k ∧ (0 : ℂ) ^ k = 1) ∨
        (∃ β : ℂ, ((minpoly ℚ (0 : ℂ)).map (algebraMap ℚ ℂ)).IsRoot β ∧
          blanksbyMontgomeryConst 1 ≤ ‖β‖)) := by
  have hint : IsIntegral ℤ (0 : ℂ) := isIntegral_zero
  have hmin : minpoly ℚ (0 : ℂ) = X := by
    refine (minpoly.eq_of_irreducible_of_monic irreducible_X (by simp) monic_X).symm
  refine ⟨hint, by simp, ?_⟩
  rintro (⟨k, hk, hpow⟩ | ⟨β, hroot, hnorm⟩)
  · rw [zero_pow hk.ne'] at hpow
    exact zero_ne_one hpow
  · rw [hmin] at hroot
    simp only [Polynomial.map_X, IsRoot.def, eval_X] at hroot
    rw [hroot, norm_zero] at hnorm
    linarith [blanksbyMontgomeryConst_pos le_rfl]

end Witnesses

end PaperLib.Polynomial
