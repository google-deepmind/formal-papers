/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence

import PaperLib.Analysis.Interlacing.Obreschkoff

/-!
# Interlacing of Classical Jacobi Polynomial Zeros

Establishes positive-leading real-rootedness, consecutive Brändén interlacing `≪`, and
coprimality for the orthonormal and classical Jacobi polynomial families `orthonormalJacobiPoly`
and `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) under standard Lean axioms, derives strict
ascending zero interlacing and exact sign alternation on `jacobiZero`, proves derivative-shift
interlacing between `jacobiZero (α + 1) (β + 1) n` and `jacobiZero α β (n + 1)`, develops
symmetric (`α = β`) zero parity and the shifted `[0, 1]` zero API `unitJacobiZero`, and records
concrete Legendre interlacing and `-1 < α` sharpness witnesses.

## Main definitions

* `Polynomial.unitJacobiZero`, `Polynomial.unitJacobiZero_def`: shifted `[0, 1]` Jacobi zero
  `(1 + jacobiZero α β n k) / 2`.

## Main results

* Positive-leading real-rootedness, consecutive Brändén interlacing, and coprimality:
  `Polynomial.isPosLeadRealRooted_jacobiPoly`,
  `Polynomial.isPosLeadRealRooted_orthonormalJacobiPoly`,
  `Polynomial.orthonormalJacobiPoly_brandenInterlaces_succ`,
  `Polynomial.isCoprime_orthonormalJacobiPoly_succ`,
  `Polynomial.jacobiPoly_brandenInterlaces_succ`, `Polynomial.isCoprime_jacobiPoly_succ`.
* Strict ascending interlacing, exact signs, nonvanishing, and derivative interlacing:
  `Polynomial.jacobiZero_eq_sortedRootsDesc`, `Polynomial.jacobiZero_strict_interlace`,
  `Polynomial.jacobiPoly_eval_jacobiZero_succ_sign`,
  `Polynomial.jacobiPoly_succ_eval_jacobiZero_sign`,
  `Polynomial.jacobiPoly_eval_jacobiZero_succ_ne_zero`,
  `Polynomial.jacobiPoly_succ_eval_jacobiZero_ne_zero`,
  `Polynomial.jacobiPoly_add_one_brandenInterlaces_succ`,
  `Polynomial.jacobiZero_add_one_strict_interlace`.
* Symmetric (`α = β`) zero parity and shifted `[0, 1]` zero API:
  `Polynomial.jacobiZero_symm_rev`, `Polynomial.jacobiZero_symm_mid_odd`,
  `Polynomial.jacobiZero_symm_even_ne_zero`,
  `Polynomial.eval_zero_jacobiPoly_symm_even_ne_zero`,
  `Polynomial.two_mul_unitJacobiZero_sub_one`, `Polynomial.eval_comp_unitJacobiZero`,
  `Polynomial.strictMono_unitJacobiZero`, `Polynomial.unitJacobiZero_mem_Ioo`,
  `Polynomial.unitJacobiZero_strict_interlace`, `Polynomial.unitJacobiZero_symm_rev`,
  `Polynomial.unitJacobiZero_symm_mid_odd`, `Polynomial.unitJacobiZero_symm_even_ne_half`,
  `Polynomial.mem_roots_jacobiPoly_comp_two_mul_X_sub_one_iff`,
  `Polynomial.unitJacobiZero_comp_eval_sign`, `Polynomial.unitJacobiZero_succ_comp_eval_sign`.
* Concrete positive and sharpness witnesses:
  `Polynomial.jacobiZero_legendre_two_interlace`,
  `Polynomial.not_mem_Ioo_root_jacobiPoly_neg_three_halves`,
  `Polynomial.not_brandenInterlaces_jacobiPoly_neg_three_halves`.

## References

* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ., Vol. 23, 1939,
  doi:10.1090/coll/023.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
* S. Bochner, *Über Sturm-Liouvillesche Polynomsysteme*, Math. Z., 1929,
  doi:10.1007/bf01180560.
* K. Driver, K. Jordaan, and N. Mbuyi, *Interlacing of the zeros of Jacobi polynomials with
  different parameters*, Numer. Algorithms, 2008, doi:10.1007/s11075-008-9162-2.
* T. A. Garmanova, I. A. Sheipak, *On Sharp Estimates of Derivatives of Even Order*,
  arXiv:2606.22646 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section RealRootedAndBrandenInterlacing

private lemma inv_sqrt_jacobiNormSq_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (Real.sqrt (jacobiNormSq α β n))⁻¹ :=
  inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n))

private lemma C_inv_sqrt_jacobiNormSq_mul_C_sqrt {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    C (Real.sqrt (jacobiNormSq α β n))⁻¹ * C (Real.sqrt (jacobiNormSq α β n)) = 1 := by
  rw [← C_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n)).ne', C_1]

private lemma C_sqrt_jacobiNormSq_mul_C_inv {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    C (Real.sqrt (jacobiNormSq α β n)) * C (Real.sqrt (jacobiNormSq α β n))⁻¹ = 1 := by
  rw [mul_comm, C_inv_sqrt_jacobiNormSq_mul_C_sqrt hα hβ n]

/-- Every classical Jacobi polynomial `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) is
positive-leading real-rooted. -/
theorem isPosLeadRealRooted_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).IsPosLeadRealRooted := by
  refine ⟨splits_jacobiPoly hα hβ n, ?_⟩
  have hpos := leadingCoeff_orthonormalJacobiPoly_pos hα hβ n
  rw [leadingCoeff_orthonormalJacobiPoly_eq hα hβ n] at hpos
  have hc : 0 < (jacobiPoly ℝ α β n).coeff n :=
    pos_of_mul_pos_right hpos (inv_sqrt_jacobiNormSq_pos hα hβ n).le
  rwa [leadingCoeff, natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

/-- Every orthonormal Jacobi polynomial `orthonormalJacobiPoly α β n` (`-1 < α`, `-1 < β`) is
positive-leading real-rooted. -/
theorem isPosLeadRealRooted_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) : (orthonormalJacobiPoly α β n).IsPosLeadRealRooted := by
  rw [orthonormalJacobiPoly_def]
  exact isPosLeadRealRooted_C_mul (inv_sqrt_jacobiNormSq_pos hα hβ n)
    (isPosLeadRealRooted_jacobiPoly hα hβ n)

private lemma orthonormalJacobiPoly_brandenInterlaces_and_isCoprime_succ {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (orthonormalJacobiPoly α β n).BrandenInterlaces (orthonormalJacobiPoly α β (n + 1)) ∧
      IsCoprime (orthonormalJacobiPoly α β n) (orthonormalJacobiPoly α β (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨BrandenInterlaces.of_natDegree_zero_one
      (isPosLeadRealRooted_orthonormalJacobiPoly hα hβ 0)
      (isPosLeadRealRooted_orthonormalJacobiPoly hα hβ 1)
      (natDegree_orthonormalJacobiPoly hα hβ 0)
      (natDegree_orthonormalJacobiPoly hα hβ 1), ?_⟩
    rw [orthonormalJacobiPoly_zero]
    exact ⟨C (Real.sqrt (jacobiNormSq α β 0)), 0, by
      rw [C_sqrt_jacobiNormSq_mul_C_inv hα hβ 0, zero_mul, add_zero]⟩
  | succ m ih =>
    rcases ih with ⟨hbi, hcop⟩
    have hp_m := isPosLeadRealRooted_orthonormalJacobiPoly hα hβ m
    have hp_m1 := isPosLeadRealRooted_orthonormalJacobiPoly hα hβ (m + 1)
    have hp_m2 := isPosLeadRealRooted_orthonormalJacobiPoly hα hβ (m + 2)
    have ha₁ : 0 < orthonormalJacobiRecA α β (m + 1) :=
      orthonormalJacobiRecA_pos hα hβ (by omega)
    have ha₂ : 0 < orthonormalJacobiRecA α β (m + 2) :=
      orthonormalJacobiRecA_pos hα hβ (by omega)
    have hrec := X_mul_orthonormalJacobiPoly hα hβ (m + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hrec
    have hnd : (orthonormalJacobiPoly α β (m + 1)).roots.Nodup :=
      (hbi.hasInterlacingRoots hp_m.ne_zero hp_m1.ne_zero).nodup_right_of_isCoprime
        hp_m.ne_zero hp_m1.ne_zero hcop
    have hdeg : (orthonormalJacobiPoly α β (m + 2)).natDegree =
        (orthonormalJacobiPoly α β (m + 1)).natDegree ∨
        (orthonormalJacobiPoly α β (m + 2)).natDegree =
          (orthonormalJacobiPoly α β (m + 1)).natDegree + 1 :=
      Or.inr (by rw [natDegree_orthonormalJacobiPoly hα hβ (m + 2),
        natDegree_orthonormalJacobiPoly hα hβ (m + 1)])
    -- Step 1: Sign alternation of `p_{m + 2}` at the descending roots of `p_{m + 1}`.
    have hsign : ∀ (k : ℕ) (hk : k < (orthonormalJacobiPoly α β (m + 1)).sortedRootsDesc.length),
        0 < (-1 : ℝ) ^ (k + 1) * (orthonormalJacobiPoly α β (m + 2)).eval
          (orthonormalJacobiPoly α β (m + 1)).sortedRootsDesc[k] := by
      intro k hk
      set r := (orthonormalJacobiPoly α β (m + 1)).sortedRootsDesc[k]
      have hr : (orthonormalJacobiPoly α β (m + 1)).eval r = 0 :=
        (mem_roots hp_m1.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
      have hev := congrArg (eval r) hrec
      simp only [eval_add, eval_mul, eval_X, eval_C, hr, mul_zero] at hev
      have hpm := eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime
        hp_m hp_m1 hcop hbi hk
      have hlin : (orthonormalJacobiPoly α β (m + 2)).eval r =
          -(orthonormalJacobiRecA α β (m + 1) / orthonormalJacobiRecA α β (m + 2)) *
            (orthonormalJacobiPoly α β m).eval r := by
        have ha₂_ne : orthonormalJacobiRecA α β (m + 2) ≠ 0 := ha₂.ne'
        field_simp [ha₂_ne]
        linarith
      rw [hlin, pow_succ]
      have hmul : (-1 : ℝ) ^ k * (-1 : ℝ) *
          (-(orthonormalJacobiRecA α β (m + 1) / orthonormalJacobiRecA α β (m + 2)) *
            (orthonormalJacobiPoly α β m).eval r) =
          (orthonormalJacobiRecA α β (m + 1) / orthonormalJacobiRecA α β (m + 2)) *
            ((-1 : ℝ) ^ k * (orthonormalJacobiPoly α β m).eval r) := by ring
      rw [hmul]
      exact mul_pos (div_pos ha₁ ha₂) hpm
    refine ⟨(brandenInterlaces_right_of_eval_sortedRootsDesc_sign
        hp_m1 hnd hp_m2.leadingCoeff_pos hdeg hsign).2, ?_⟩
    -- Step 2: Bézout coprimality via the three-term recurrence.
    rcases hcop with ⟨u, v, huv⟩
    set a₁ := orthonormalJacobiRecA α β (m + 1)
    set a₂ := orthonormalJacobiRecA α β (m + 2)
    set b := orthonormalJacobiRecB α β (m + 1)
    refine ⟨C a₁⁻¹ * u * (X - C b) + v, -(C a₁⁻¹ * C a₂ * u), ?_⟩
    have hca : (C a₁⁻¹ * C a₁ : ℝ[X]) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ ha₁.ne', C_1]
    have hrec' : C a₁ * orthonormalJacobiPoly α β m =
        (X - C b) * orthonormalJacobiPoly α β (m + 1) -
          C a₂ * orthonormalJacobiPoly α β (m + 2) := by
      linear_combination -hrec
    calc (C a₁⁻¹ * u * (X - C b) + v) * orthonormalJacobiPoly α β (m + 1) +
          -(C a₁⁻¹ * C a₂ * u) * orthonormalJacobiPoly α β (m + 2)
        = C a₁⁻¹ * u * ((X - C b) * orthonormalJacobiPoly α β (m + 1) -
            C a₂ * orthonormalJacobiPoly α β (m + 2)) + v * orthonormalJacobiPoly α β (m + 1) := by
          ring
      _ = (C a₁⁻¹ * C a₁) * (u * orthonormalJacobiPoly α β m) +
            v * orthonormalJacobiPoly α β (m + 1) := by rw [← hrec']; ring
      _ = 1 := by rw [hca, one_mul, huv]

/-- Consecutive orthonormal Jacobi polynomials interlace in Brändén's sense:
`orthonormalJacobiPoly α β n ≪ orthonormalJacobiPoly α β (n + 1)` for `-1 < α`, `-1 < β`. -/
theorem orthonormalJacobiPoly_brandenInterlaces_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    (orthonormalJacobiPoly α β n).BrandenInterlaces (orthonormalJacobiPoly α β (n + 1)) :=
  (orthonormalJacobiPoly_brandenInterlaces_and_isCoprime_succ hα hβ n).1

/-- Consecutive orthonormal Jacobi polynomials are coprime in `ℝ[X]` for `-1 < α`, `-1 < β`. -/
theorem isCoprime_orthonormalJacobiPoly_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (orthonormalJacobiPoly α β n) (orthonormalJacobiPoly α β (n + 1)) :=
  (orthonormalJacobiPoly_brandenInterlaces_and_isCoprime_succ hα hβ n).2

private lemma jacobiPoly_eq_sqrt_mul_orthonormal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (k : ℕ) :
    jacobiPoly ℝ α β k =
      C (Real.sqrt (jacobiNormSq α β k)) * orthonormalJacobiPoly α β k := by
  rw [orthonormalJacobiPoly_def, ← mul_assoc, C_sqrt_jacobiNormSq_mul_C_inv hα hβ k, one_mul]

/-- Consecutive classical Jacobi polynomials interlace in Brändén's sense:
`jacobiPoly ℝ α β n ≪ jacobiPoly ℝ α β (n + 1)` for `-1 < α`, `-1 < β`. -/
theorem jacobiPoly_brandenInterlaces_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) := by
  rw [jacobiPoly_eq_sqrt_mul_orthonormal hα hβ n,
    jacobiPoly_eq_sqrt_mul_orthonormal hα hβ (n + 1)]
  exact ((orthonormalJacobiPoly_brandenInterlaces_succ hα hβ n).mul_C_left
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n))).mul_C_right
    (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ (n + 1)))

/-- Consecutive classical Jacobi polynomials are coprime in `ℝ[X]` for `-1 < α`, `-1 < β`. -/
theorem isCoprime_jacobiPoly_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β (n + 1)) := by
  rcases isCoprime_orthonormalJacobiPoly_succ hα hβ n with ⟨u, v, huv⟩
  refine ⟨C (Real.sqrt (jacobiNormSq α β n))⁻¹ * u,
    C (Real.sqrt (jacobiNormSq α β (n + 1)))⁻¹ * v, ?_⟩
  rw [jacobiPoly_eq_sqrt_mul_orthonormal hα hβ n,
    jacobiPoly_eq_sqrt_mul_orthonormal hα hβ (n + 1)]
  calc C (Real.sqrt (jacobiNormSq α β n))⁻¹ * u *
        (C (Real.sqrt (jacobiNormSq α β n)) * orthonormalJacobiPoly α β n) +
      C (Real.sqrt (jacobiNormSq α β (n + 1)))⁻¹ * v *
        (C (Real.sqrt (jacobiNormSq α β (n + 1))) * orthonormalJacobiPoly α β (n + 1))
      = (C (Real.sqrt (jacobiNormSq α β n))⁻¹ * C (Real.sqrt (jacobiNormSq α β n))) *
          (u * orthonormalJacobiPoly α β n) +
        (C (Real.sqrt (jacobiNormSq α β (n + 1)))⁻¹ *
          C (Real.sqrt (jacobiNormSq α β (n + 1)))) *
          (v * orthonormalJacobiPoly α β (n + 1)) := by ring
    _ = 1 := by
        rw [C_inv_sqrt_jacobiNormSq_mul_C_sqrt hα hβ n,
          C_inv_sqrt_jacobiNormSq_mul_C_sqrt hα hβ (n + 1), one_mul, one_mul, huv]

end RealRootedAndBrandenInterlacing

section StrictZeroInterlacingAndSigns

private lemma length_sortedRootsDesc_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (m : ℕ) : (jacobiPoly ℝ α β m).sortedRootsDesc.length = m := by
  rw [length_sortedRootsDesc, card_roots_jacobiPoly hα hβ m]

/-- Reindexing relation identifying the `k`-th ascending Jacobi zero `jacobiZero α β m k`
with `(jacobiPoly ℝ α β m).sortedRootsDesc[m - 1 - k.val]`. -/
theorem jacobiZero_eq_sortedRootsDesc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (m : ℕ)
    (k : Fin m) :
    jacobiZero α β m k =
      (jacobiPoly ℝ α β m).sortedRootsDesc[m - 1 - k.val]'(by
        rw [length_sortedRootsDesc_jacobiPoly hα hβ m]; omega) := by
  let s : Fin m → ℝ := fun j ↦
    (jacobiPoly ℝ α β m).sortedRootsDesc[m - 1 - j.val]'(by
      rw [length_sortedRootsDesc_jacobiPoly hα hβ m]; omega)
  have hs_mem : ∀ j : Fin m, s j ∈ (jacobiPoly ℝ α β m).roots.toFinset := fun j ↦
    Multiset.mem_toFinset.mpr (mem_sortedRootsDesc.mp (List.getElem_mem _))
  have hs_mono : StrictMono s := fun i j hij ↦
    sortedRootsDesc_strictAnti_of_nodup (nodup_roots_jacobiPoly hα hβ m)
      (by rw [length_sortedRootsDesc_jacobiPoly hα hβ m]; omega)
      (by rw [length_sortedRootsDesc_jacobiPoly hα hβ m]; omega)
      (by change i.val < j.val at hij; omega)
  have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_jacobiPoly hα hβ m)
    hs_mem hs_mono
  simpa only [jacobiZero_def, card_roots_toFinset_jacobiPoly hα hβ m, ↓reduceDIte] using
    (congrFun huniq k).symm

/-- **Strict interlacing of classical Jacobi zeros**: for `-1 < α`, `-1 < β`, `n : ℕ`, and
`k : Fin n`, `jacobiZero α β (n + 1) k.castSucc < jacobiZero α β n k <
  jacobiZero α β (n + 1) k.succ`. -/
theorem jacobiZero_strict_interlace {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    jacobiZero α β (n + 1) k.castSucc < jacobiZero α β n k ∧
      jacobiZero α β n k < jacobiZero α β (n + 1) k.succ := by
  have hp_n := isPosLeadRealRooted_jacobiPoly hα hβ n
  have hp_n1 := isPosLeadRealRooted_jacobiPoly hα hβ (n + 1)
  have hint := (jacobiPoly_brandenInterlaces_succ hα hβ n).hasInterlacingRoots
    hp_n.ne_zero hp_n1.ne_zero
  have hstrict := hint.strict_lt_of_isCoprime hp_n.ne_zero hp_n1.ne_zero
    (isCoprime_jacobiPoly_succ hα hβ n)
  have hlen_n := length_sortedRootsDesc_jacobiPoly hα hβ n
  have hlen_n1 := length_sortedRootsDesc_jacobiPoly hα hβ (n + 1)
  rw [jacobiZero_eq_sortedRootsDesc hα hβ n k,
    jacobiZero_eq_sortedRootsDesc hα hβ (n + 1) k.castSucc,
    jacobiZero_eq_sortedRootsDesc hα hβ (n + 1) k.succ]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  have h1 : n - k.val = (n - 1 - k.val) + 1 := by omega
  have h2 : n - (k.val + 1) = n - 1 - k.val := by omega
  simp_rw [h1, h2]
  exact ⟨hstrict.2 (n - 1 - k.val) (by rw [hlen_n]; omega) (by rw [hlen_n1]; omega),
    hstrict.1 (n - 1 - k.val) (by rw [hlen_n]; omega) (by rw [hlen_n1]; omega)⟩

/-- Exact sign alternation of `jacobiPoly ℝ α β n` at the zeros of `jacobiPoly ℝ α β (n + 1)`:
`0 < (-1) ^ (n - i.val) * P_n^{(α, β)}(x_{i, n + 1})` for `-1 < α`, `-1 < β`, and
`i : Fin (n + 1)`. -/
theorem jacobiPoly_eval_jacobiZero_succ_sign {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (i : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - i.val) * (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) i) := by
  have hp_n := isPosLeadRealRooted_jacobiPoly hα hβ n
  have hp_n1 := isPosLeadRealRooted_jacobiPoly hα hβ (n + 1)
  have hlen := length_sortedRootsDesc_jacobiPoly hα hβ (n + 1)
  rw [jacobiZero_eq_sortedRootsDesc hα hβ (n + 1) i]
  simpa only [Nat.add_sub_cancel] using
    eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime hp_n hp_n1
      (isCoprime_jacobiPoly_succ hα hβ n) (jacobiPoly_brandenInterlaces_succ hα hβ n)
      (k := n - i.val) (by rw [hlen]; omega)

/-- Exact sign alternation of `jacobiPoly ℝ α β (n + 1)` at the zeros of `jacobiPoly ℝ α β n`:
`0 < (-1) ^ (n - j.val) * P_{n+1}^{(α, β)}(x_{j, n})` for `-1 < α`, `-1 < β`, and `j : Fin n`. -/
theorem jacobiPoly_succ_eval_jacobiZero_sign {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - j.val) * (jacobiPoly ℝ α β (n + 1)).eval (jacobiZero α β n j) := by
  have hp_n := isPosLeadRealRooted_jacobiPoly hα hβ n
  have hp_n1 := isPosLeadRealRooted_jacobiPoly hα hβ (n + 1)
  have hlen := length_sortedRootsDesc_jacobiPoly hα hβ n
  rw [jacobiZero_eq_sortedRootsDesc hα hβ n j]
  have hidx : n - 1 - j.val + 1 = n - j.val := by omega
  simpa only [hidx] using
    eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime hp_n hp_n1
      (isCoprime_jacobiPoly_succ hα hβ n) (jacobiPoly_brandenInterlaces_succ hα hβ n)
      (k := n - 1 - j.val) (by rw [hlen]; omega)

/-- Nonvanishing of `jacobiPoly ℝ α β n` at every zero of `jacobiPoly ℝ α β (n + 1)`. -/
theorem jacobiPoly_eval_jacobiZero_succ_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (i : Fin (n + 1)) :
    (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) i) ≠ 0 := by
  intro hz
  have hpos := jacobiPoly_eval_jacobiZero_succ_sign hα hβ n i
  rw [hz, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Nonvanishing of `jacobiPoly ℝ α β (n + 1)` at every zero of `jacobiPoly ℝ α β n`. -/
theorem jacobiPoly_succ_eval_jacobiZero_ne_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (j : Fin n) :
    (jacobiPoly ℝ α β (n + 1)).eval (jacobiZero α β n j) ≠ 0 := by
  intro hz
  have hpos := jacobiPoly_succ_eval_jacobiZero_sign hα hβ n j
  rw [hz, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Derivative-shift Brändén interlacing:
`jacobiPoly ℝ (α + 1) (β + 1) n ≪ jacobiPoly ℝ α β (n + 1)` for `-1 < α`, `-1 < β`. -/
theorem jacobiPoly_add_one_brandenInterlaces_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    (jacobiPoly ℝ (α + 1) (β + 1) n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) := by
  have hp_shift := isPosLeadRealRooted_jacobiPoly (by linarith : -1 < α + 1)
    (by linarith : -1 < β + 1) n
  have hp_n1 := isPosLeadRealRooted_jacobiPoly hα hβ (n + 1)
  have hc : 0 < ((n : ℝ) + α + β + 2) / 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hdeg : (jacobiPoly ℝ α β (n + 1)).natDegree =
      (jacobiPoly ℝ (α + 1) (β + 1) n).natDegree + 1 := by
    rw [natDegree_jacobiPoly_of_gt_neg_one hα hβ (n + 1),
      natDegree_jacobiPoly_of_gt_neg_one (by linarith : -1 < α + 1)
        (by linarith : -1 < β + 1) n]
  have hsign : ∀ (k : ℕ) (hk : k < (jacobiPoly ℝ α β (n + 1)).sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * (jacobiPoly ℝ (α + 1) (β + 1) n).eval
        (jacobiPoly ℝ α β (n + 1)).sortedRootsDesc[k] := by
    intro k hk
    have hds := eval_derivative_sortedRootsDesc_sign_pos hp_n1
      (nodup_roots_jacobiPoly hα hβ (n + 1)) hk
    rw [derivative_jacobiPoly_succ ℝ α β n, eval_mul, eval_C] at hds
    have hmul : (-1 : ℝ) ^ k * (((n : ℝ) + α + β + 2) / 2 *
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval
          (jacobiPoly ℝ α β (n + 1)).sortedRootsDesc[k]) =
        (((n : ℝ) + α + β + 2) / 2) * ((-1 : ℝ) ^ k * (jacobiPoly ℝ (α + 1) (β + 1) n).eval
          (jacobiPoly ℝ α β (n + 1)).sortedRootsDesc[k]) := by ring
    rw [hmul] at hds
    exact pos_of_mul_pos_right hds hc.le
  exact (brandenInterlaces_of_eval_sortedRootsDesc_sign hp_n1
    (nodup_roots_jacobiPoly hα hβ (n + 1)) hp_shift.leadingCoeff_pos (Or.inr hdeg) hsign).2

/-- **Derivative interlacing of Jacobi zeros**: for `-1 < α`, `-1 < β`, `n : ℕ`, and `k : Fin n`,
`jacobiZero α β (n + 1) k.castSucc < jacobiZero (α + 1) (β + 1) n k <
  jacobiZero α β (n + 1) k.succ`. -/
theorem jacobiZero_add_one_strict_interlace {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    jacobiZero α β (n + 1) k.castSucc < jacobiZero (α + 1) (β + 1) n k ∧
      jacobiZero (α + 1) (β + 1) n k < jacobiZero α β (n + 1) k.succ := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have hp_shift := isPosLeadRealRooted_jacobiPoly hα1 hβ1 n
  have hp_n1 := isPosLeadRealRooted_jacobiPoly hα hβ (n + 1)
  have hint := (jacobiPoly_add_one_brandenInterlaces_succ hα hβ n).hasInterlacingRoots
    hp_shift.ne_zero hp_n1.ne_zero
  have hlen_s := length_sortedRootsDesc_jacobiPoly hα1 hβ1 n
  have hlen_n1 := length_sortedRootsDesc_jacobiPoly hα hβ (n + 1)
  have hderiv_ne : ∀ (j : ℕ) (hj : j < n + 1),
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval
        ((jacobiPoly ℝ α β (n + 1)).sortedRootsDesc[j]'(by rw [hlen_n1]; exact hj)) ≠ 0 := by
    intro j hj hev
    have hsep := separable_jacobiPoly hα hβ (n + 1)
    have hr := (mem_roots hp_n1.ne_zero).mp (mem_sortedRootsDesc.mp
      (List.getElem_mem (by rw [hlen_n1]; exact hj)))
    have hne := hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by rwa [eval₂_id])
    apply hne
    rw [derivative_jacobiPoly_succ, eval₂_mul, eval₂_id, eval₂_id, hev, mul_zero]
  rw [jacobiZero_eq_sortedRootsDesc hα1 hβ1 n k,
    jacobiZero_eq_sortedRootsDesc hα hβ (n + 1) k.castSucc,
    jacobiZero_eq_sortedRootsDesc hα hβ (n + 1) k.succ]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
  have h1 : n - k.val = (n - 1 - k.val) + 1 := by omega
  have h2 : n - (k.val + 1) = n - 1 - k.val := by omega
  simp_rw [h1, h2]
  have hle1 := hint.2.2 (n - 1 - k.val) (by rw [hlen_s]; omega) (by rw [hlen_n1]; omega)
  have hle2 := hint.2.1 (n - 1 - k.val) (by rw [hlen_s]; omega) (by rw [hlen_n1]; omega)
  have hroot : (jacobiPoly ℝ (α + 1) (β + 1) n).eval
      ((jacobiPoly ℝ (α + 1) (β + 1) n).sortedRootsDesc[n - 1 - k.val]'(by
        rw [hlen_s]; omega)) = 0 :=
    (mem_roots hp_shift.ne_zero).mp (mem_sortedRootsDesc.mp (List.getElem_mem _))
  refine ⟨lt_of_le_of_ne hle1 fun heq ↦ hderiv_ne ((n - 1 - k.val) + 1) (by omega)
      (heq ▸ hroot),
    lt_of_le_of_ne hle2 fun heq ↦ hderiv_ne (n - 1 - k.val) (by omega) (heq ▸ hroot)⟩

end StrictZeroInterlacingAndSigns

section SymmetricAndUnitZeros

/-- Reflection symmetry of symmetric (`α = β`) Jacobi zeros:
`jacobiZero α α n k.rev = -jacobiZero α α n k` for `-1 < α`. -/
theorem jacobiZero_symm_rev {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    jacobiZero α α n k.rev = -jacobiZero α α n k := by
  rw [jacobiZero_eq_neg_jacobiZero_rev hα hα n k.rev, Fin.rev_rev]

/-- For odd degree `2 * k + 1` and `-1 < α`, the middle symmetric Jacobi zero vanishes:
`jacobiZero α α (2 * k + 1) ⟨k, _⟩ = 0`. -/
theorem jacobiZero_symm_mid_odd {α : ℝ} (hα : -1 < α) (k : ℕ) :
    jacobiZero α α (2 * k + 1) ⟨k, by omega⟩ = 0 := by
  have hrev : (⟨k, by omega⟩ : Fin (2 * k + 1)).rev = ⟨k, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have h := jacobiZero_symm_rev hα (2 * k + 1) ⟨k, by omega⟩
  rw [hrev] at h
  linarith

/-- For even degree `2 * k` and `-1 < α`, no symmetric Jacobi zero equals `0`. -/
theorem jacobiZero_symm_even_ne_zero {α : ℝ} (hα : -1 < α) (k : ℕ) (j : Fin (2 * k)) :
    jacobiZero α α (2 * k) j ≠ 0 := by
  rcases lt_trichotomy j j.rev with hlt | heq | hgt
  · have hsm := strictMono_jacobiZero hα hα (2 * k) hlt
    rw [jacobiZero_symm_rev hα (2 * k) j] at hsm
    linarith
  · have hval := congrArg Fin.val heq
    simp only [Fin.val_rev] at hval
    omega
  · have hsm := strictMono_jacobiZero hα hα (2 * k) hgt
    rw [jacobiZero_symm_rev hα (2 * k) j] at hsm
    linarith

/-- For even degree `2 * k` and `-1 < α`, the symmetric Jacobi polynomial does not vanish at
`0`. -/
theorem eval_zero_jacobiPoly_symm_even_ne_zero {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (jacobiPoly ℝ α α (2 * k)).eval 0 ≠ 0 := by
  intro hz
  have hmem : (0 : ℝ) ∈ (jacobiPoly ℝ α α (2 * k)).roots :=
    (mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα α (2 * k))).mpr hz
  rcases (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hα).mp hmem with ⟨j, hj⟩
  exact jacobiZero_symm_even_ne_zero hα k j hj

/-- The `k`-th smallest zero of the shifted Jacobi polynomial
`(jacobiPoly ℝ α β n).comp (C 2 * X - 1)` on `(0, 1)`, given by `(1 + jacobiZero α β n k) / 2`
(inheriting `jacobiZero`'s `0` fallback outside `-1 < α`, `-1 < β`). -/
@[expose] noncomputable def unitJacobiZero (α β : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  (1 + jacobiZero α β n k) / 2

/-- Definitional expansion of `unitJacobiZero`. -/
theorem unitJacobiZero_def (α β : ℝ) (n : ℕ) (k : Fin n) :
    unitJacobiZero α β n k = (1 + jacobiZero α β n k) / 2 :=
  rfl

/-- Affine inversion relating `unitJacobiZero` back to `jacobiZero`:
`2 * unitJacobiZero α β n k - 1 = jacobiZero α β n k`. -/
@[simp, grind =]
theorem two_mul_unitJacobiZero_sub_one (α β : ℝ) (n : ℕ) (k : Fin n) :
    2 * unitJacobiZero α β n k - 1 = jacobiZero α β n k := by
  rw [unitJacobiZero_def]; ring

/-- Every `unitJacobiZero α β n k` is a root of the shifted Jacobi polynomial
`(jacobiPoly ℝ α β n).comp (C 2 * X - 1)` for `-1 < α`, `-1 < β`. -/
@[grind =]
theorem eval_comp_unitJacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    ((jacobiPoly ℝ α β n).comp (C 2 * X - 1)).eval (unitJacobiZero α β n k) = 0 := by
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    two_mul_unitJacobiZero_sub_one, eval_jacobiZero hα hβ n k]

/-- The shifted zeros `unitJacobiZero α β n` are strictly increasing in `k : Fin n` for
`-1 < α`, `-1 < β`. -/
theorem strictMono_unitJacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    StrictMono (unitJacobiZero α β n) := fun _ _ hij ↦ by
  rw [unitJacobiZero_def, unitJacobiZero_def]
  linarith [strictMono_jacobiZero hα hβ n hij]

/-- Every shifted zero `unitJacobiZero α β n k` lies strictly inside `(0, 1)` for `-1 < α`,
`-1 < β`. -/
theorem unitJacobiZero_mem_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    unitJacobiZero α β n k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx := jacobiZero_mem_Ioo hα hβ n k
  rw [unitJacobiZero_def]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Strict interlacing of shifted `[0, 1]` Jacobi zeros: for `-1 < α`, `-1 < β`, `n : ℕ`, and
`k : Fin n`, `unitJacobiZero α β (n + 1) k.castSucc < unitJacobiZero α β n k <
  unitJacobiZero α β (n + 1) k.succ`. -/
theorem unitJacobiZero_strict_interlace {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    unitJacobiZero α β (n + 1) k.castSucc < unitJacobiZero α β n k ∧
      unitJacobiZero α β n k < unitJacobiZero α β (n + 1) k.succ := by
  have h := jacobiZero_strict_interlace hα hβ n k
  simp only [unitJacobiZero_def]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Reflection symmetry of symmetric (`α = β`) shifted `[0, 1]` Jacobi zeros:
`unitJacobiZero α α n k.rev = 1 - unitJacobiZero α α n k` for `-1 < α`. -/
theorem unitJacobiZero_symm_rev {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    unitJacobiZero α α n k.rev = 1 - unitJacobiZero α α n k := by
  rw [unitJacobiZero_def, unitJacobiZero_def, jacobiZero_symm_rev hα n k]
  ring

/-- For odd degree `2 * k + 1` and `-1 < α`, the middle shifted symmetric Jacobi zero equals
`1 / 2`. -/
theorem unitJacobiZero_symm_mid_odd {α : ℝ} (hα : -1 < α) (k : ℕ) :
    unitJacobiZero α α (2 * k + 1) ⟨k, by omega⟩ = 1 / 2 := by
  rw [unitJacobiZero_def, jacobiZero_symm_mid_odd hα k]
  norm_num

/-- For even degree `2 * k` and `-1 < α`, no shifted symmetric Jacobi zero equals `1 / 2`. -/
theorem unitJacobiZero_symm_even_ne_half {α : ℝ} (hα : -1 < α) (k : ℕ) (j : Fin (2 * k)) :
    unitJacobiZero α α (2 * k) j ≠ 1 / 2 := by
  rw [unitJacobiZero_def]
  intro h
  apply jacobiZero_symm_even_ne_zero hα k j
  linarith

/-- Membership in the roots of the shifted Jacobi polynomial
`(jacobiPoly ℝ α β n).comp (C 2 * X - 1)` is equivalent to being `unitJacobiZero α β n k` for
some `k : Fin n`. -/
theorem mem_roots_jacobiPoly_comp_two_mul_X_sub_one_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} {x : ℝ} :
    x ∈ ((jacobiPoly ℝ α β n).comp (C 2 * X - 1)).roots ↔
      ∃ k : Fin n, unitJacobiZero α β n k = x := by
  have hne : (jacobiPoly ℝ α β n).comp (C 2 * X - 1) ≠ 0 := by
    intro h0
    have hev := congrArg (eval 1) h0
    simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_zero] at hev
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hev
    exact (eval_one_jacobiPoly_pos hα β n).ne' hev
  rw [mem_roots hne, IsRoot.def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    ← IsRoot.def, ← mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n),
    mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ]
  refine exists_congr fun k ↦ ?_
  rw [unitJacobiZero_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact sign alternation of the shifted polynomial `(jacobiPoly ℝ α β n).comp (C 2 * X - 1)` at
the shifted zeros `unitJacobiZero α β (n + 1) i`. -/
theorem unitJacobiZero_comp_eval_sign {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (i : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - i.val) *
      ((jacobiPoly ℝ α β n).comp (C 2 * X - 1)).eval (unitJacobiZero α β (n + 1) i) := by
  simpa only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    two_mul_unitJacobiZero_sub_one] using jacobiPoly_eval_jacobiZero_succ_sign hα hβ n i

/-- Exact sign alternation of `(jacobiPoly ℝ α β (n + 1)).comp (C 2 * X - 1)` at the shifted
zeros `unitJacobiZero α β n j`. -/
theorem unitJacobiZero_succ_comp_eval_sign {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - j.val) *
      ((jacobiPoly ℝ α β (n + 1)).comp (C 2 * X - 1)).eval (unitJacobiZero α β n j) := by
  simpa only [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
    two_mul_unitJacobiZero_sub_one] using jacobiPoly_succ_eval_jacobiZero_sign hα hβ n j

end SymmetricAndUnitZeros

section Witnesses

private lemma ring_choose_two_two : Ring.choose (2 : ℝ) 2 = 1 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one]

private lemma jacobiPoly_zero_zero_two :
    jacobiPoly ℝ 0 0 2 = C (3 / 2) * X ^ 2 - C (1 / 2) := by
  refine Polynomial.funext fun x ↦ ?_
  have hch1 : Ring.choose (2 : ℝ) 1 = 2 := Ring.choose_one_right 2
  rw [jacobiPoly_def, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, zero_add, Nat.cast_ofNat, Ring.choose_zero_right,
    eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  rw [hch1, ring_choose_two_two]
  ring

private lemma jacobiPoly_neg_three_halves_zero_two :
    jacobiPoly ℝ (-(3 / 2)) 0 2 = C (15 / 32) * X ^ 2 - C (9 / 16) * X - C (1 / 32) := by
  refine Polynomial.funext fun x ↦ ?_
  have h1 : Ring.choose (1 / 2 : ℝ) 1 = 1 / 2 := Ring.choose_one_right (1 / 2)
  have h2 : Ring.choose (1 / 2 : ℝ) 2 = -(1 / 8) := by
    have hs := Ring.choose_smul_choose (1 / 2 : ℝ) (show 1 ≤ 2 by omega)
    rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] at hs
    norm_num at hs ⊢; linarith
  have hb1 : Ring.choose (2 : ℝ) 1 = 2 := Ring.choose_one_right 2
  rw [jacobiPoly_def, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, Ring.choose_zero_right,
    zero_add, Nat.cast_ofNat, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  norm_num [h1, h2, hb1, ring_choose_two_two]
  ring

/-- Concrete positive interlacing witness for Legendre polynomials `P₁^{(0,0)}` and `P₂^{(0,0)}`:
`-1 / √3 < 0 < 1 / √3`. -/
theorem jacobiZero_legendre_two_interlace :
    jacobiZero 0 0 2 ⟨0, by omega⟩ = -1 / Real.sqrt 3 ∧
      jacobiZero 0 0 1 ⟨0, by omega⟩ = 0 ∧
      jacobiZero 0 0 2 ⟨1, by omega⟩ = 1 / Real.sqrt 3 ∧
      -1 / Real.sqrt 3 < 0 ∧ (0 : ℝ) < 1 / Real.sqrt 3 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hneg : -1 / Real.sqrt 3 < 0 := by
    rw [neg_div, neg_lt_zero]
    exact one_div_pos.mpr hs3
  have hpos : (0 : ℝ) < 1 / Real.sqrt 3 := one_div_pos.mpr hs3
  let r : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -1 / Real.sqrt 3 else 1 / Real.sqrt 3
  have hr_mono : StrictMono r := fun i j hij ↦ by
    have hi : i.val = 0 := by omega
    have hj : j.val = 1 := by omega
    simp only [r, hi, hj, ↓reduceIte, one_ne_zero]
    exact hneg.trans hpos
  have hr_mem : ∀ i : Fin 2, r i ∈ (jacobiPoly ℝ 0 0 2).roots.toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 2),
      IsRoot.def, jacobiPoly_zero_zero_two, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_C]
    fin_cases i
    · simp only [r, ↓reduceIte, neg_div, even_two, Even.neg_pow, one_div, inv_pow, hsq]
      norm_num
    · simp only [r, one_ne_zero, ↓reduceIte, one_div, inv_pow, hsq]
      norm_num
  have huniq := Finset.orderEmbOfFin_unique
    (card_roots_toFinset_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) 2)
    hr_mem hr_mono
  have hz_eq : ∀ i : Fin 2, jacobiZero 0 0 2 i = r i := fun i ↦ by
    simp only [jacobiZero_def,
      card_roots_toFinset_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) 2, ↓reduceDIte]
    exact (congrFun huniq i).symm
  exact ⟨by simpa only [r, ↓reduceIte] using hz_eq ⟨0, by omega⟩,
    jacobiZero_legendre_one.1,
    by simpa only [r, one_ne_zero, ↓reduceIte] using hz_eq ⟨1, by omega⟩, hneg, hpos⟩

/-- Sharpness witness for `-1 < α`: at `α = -3/2`, `β = 0`, `n = 1`, `P₁^{(-3/2, 0)}` has the
real root `3 ∉ (-1, 1)`. -/
theorem not_mem_Ioo_root_jacobiPoly_neg_three_halves :
    (3 : ℝ) ∈ (jacobiPoly ℝ (-(3 / 2)) 0 1).roots ∧ (3 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : jacobiPoly ℝ (-(3 / 2)) 0 1 = C (1 / 4) * X - C (3 / 4) := by
    refine Polynomial.funext fun x ↦ ?_
    rw [jacobiPoly_one]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hne : jacobiPoly ℝ (-(3 / 2)) 0 1 ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    rw [h1] at hev
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_zero, mul_zero, zero_sub] at hev
    norm_num at hev
  refine ⟨(mem_roots hne).mpr ?_, fun hmem ↦ by linarith [hmem.2]⟩
  rw [IsRoot.def, h1]
  norm_num

/-- Sharpness witness for `-1 < α` in Brändén interlacing: at `α = -3/2`, `β = 0`,
`P₁^{(-3/2, 0)}` does not Brändén-interlace `P₂^{(-3/2, 0)}`. -/
theorem not_brandenInterlaces_jacobiPoly_neg_three_halves :
    ¬ (jacobiPoly ℝ (-(3 / 2)) 0 1).BrandenInterlaces (jacobiPoly ℝ (-(3 / 2)) 0 2) := by
  intro hbi
  have hp1_ne : jacobiPoly ℝ (-(3 / 2)) 0 1 ≠ 0 := fun h0 ↦ by
    have hmem := not_mem_Ioo_root_jacobiPoly_neg_three_halves.1
    rw [h0, roots_zero] at hmem
    exact Multiset.notMem_zero 3 hmem
  have hp2_ne : jacobiPoly ℝ (-(3 / 2)) 0 2 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (eval 0) h0
    rw [jacobiPoly_neg_three_halves_zero_two] at hev
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hev
    norm_num at hev
  have hcnt := ((hasInterlacingRoots_iff_count_ge _ _).mp
    (hbi.hasInterlacingRoots hp1_ne hp2_ne)).2 3
  have h1_ge : 1 ≤ ((jacobiPoly ℝ (-(3 / 2)) 0 1).roots.filter fun x ↦ (3 : ℝ) ≤ x).card := by
    have hmem : (3 : ℝ) ∈ (jacobiPoly ℝ (-(3 / 2)) 0 1).roots.filter fun x ↦ (3 : ℝ) ≤ x :=
      Multiset.mem_filter.mpr ⟨not_mem_Ioo_root_jacobiPoly_neg_three_halves.1, le_rfl⟩
    exact Nat.succ_le_of_lt (Multiset.card_pos.mpr fun h0 ↦ by
      rw [h0] at hmem; exact Multiset.notMem_zero 3 hmem)
  have h2_zero : ((jacobiPoly ℝ (-(3 / 2)) 0 2).roots.filter fun x ↦ (3 : ℝ) ≤ x).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro r hr hge
    have hev := (mem_roots hp2_ne).mp hr
    rw [IsRoot.def, jacobiPoly_neg_three_halves_zero_two, eval_sub, eval_sub, eval_mul, eval_mul,
      eval_C, eval_C, eval_C, eval_pow, eval_X] at hev
    nlinarith
  linarith [hcnt.1]

end Witnesses

end Polynomial
