module

public import PaperLib.FieldTheory.Finite.AdmissibleGaussSum
public import PaperLib.FieldTheory.Finite.DiagonalPowerSum

import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.NumberTheory.GaussSum.Stickelberger
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Ideal.RootsOfUnity

/-!
# Maximal Weil Bounds, $(p, r)$-Admissible Non-Permutation Criteria, and the Power-Sum Conjecture

This module proves Oliveira's characterization of homogeneous diagonal equations attaining the
maximal Weil point-count bound via Stickelberger's $p$-adic valuation congruence (Stickelberger
1890; Lidl–Niederreiter 1997, Chapter 5; Oliveira 2021), establishes non-permutation of the
multivariate diagonal power-sum polynomial $\sigma_\ell(X_0, \dots, X_{k - 1}) = \sum_{i=0}^{k-1}
X_i^\ell$ over any finite field $F$ whenever $k > 2$ and $d = \gcd(\ell, |F| - 1) > 1$ is
$(p, r)$-admissible (including the exceptional case $(k, d) = (4, 3)$), and states the canonical
open diagonal power-sum permutation conjecture:

1. **Resonant product rigidity and Stickelberger digit-sum constancy**:
   when $k > 2$, $d > 2$, $(k, d) \neq (4, 3)$, and $\prod_{i=1}^k (-g(\chi_0^{u_i}, \psi))$ is
   constant across all balanced zero-sum tuples $u \in \{1, \dots, d - 1\}^k$ with
   $d \mid \sum u_i$, there is a $d$-th root of unity $\zeta$ with
   $-g(\chi_0^j, \psi) = -g(\chi_0, \psi)\zeta^{j-1}$. Stickelberger's $\mathfrak{P}$-adic
   valuation congruence in $\mathbb{Q}(\zeta_{p(|F|-1)})$ then forces
   $2 \sum_{i=0}^{s-1} (p^i t \bmod d) = s d$ for all $1 \le t < d$, and nonvanishing of
   $L(1, \psi^{-1})$ for odd primitive Dirichlet characters yields $(p, r)$-admissibility of $d$.
2. **Oliveira's maximal Weil bound characterization**:
   for $|F| = p^s$, $d > 2$, $d \mid |F| - 1$, $k > 2$, and $(k, d) \neq (4, 3)$,
   $|N(\sigma_d = 0) - |F|^{k-1}| = M_k(d)(|F| - 1)|F|^{(k-2)/2}$ holds if and only if $s$ is even
   and $d$ is $(p, r)$-admissible for some $r > 0$.
3. **Exceptional $(4, 3)$ zero-fiber identity and $(p, r)$-admissible non-permutation**:
   when $3 \mid |F| - 1$ and $3$ is $(p, r)$-admissible, partitioning $F^4$ by coordinate support
   and applying the unit zero-locus formula yields $N(\sigma_3 = 0) = |F|^3 + 6|F|(|F| - 1)$.
   Combining $(k, d) = (4, 3)$, $(k, d) \neq (4, 3)$ ($d > 2$), and the quadratic $d = 2$ case
   proves that $\sigma_\ell$ is never a permutation polynomial when $k > 2$ and
   $d = \gcd(\ell, |F| - 1) > 1$ is $(p, r)$-admissible, with concrete benchmarks on $\mathbb{F}_9$,
   $\mathbb{F}_5$, and $\mathbb{F}_4$.
4. **The diagonal power-sum permutation conjecture**:
   `FiniteField.DiagonalPowerSumPermConjectureAt` (at a universe-polymorphic finite field $F$) and
   `FiniteField.DiagonalPowerSumPermConjecture` (universal `Prop` across all finite fields, together
   with universe-polymorphic transfer via `FiniteField.ringEquivOfCardEq`).

## Main declarations

- `FiniteField.exists_rootOfUnity_of_prod_eq_on_res`,
  `FiniteField.stickelberger_sum_eq_of_gaussSum_pow_const`,
  `FiniteField.exists_isPAdmissible_of_stickelberger_sum`: resonant Gauss-sum rigidity,
  Stickelberger digit-sum constancy, and Dirichlet $L(1, \psi)$ deduction of $(p, r)$-admissibility.
- `FiniteField.abs_diagonalPointCount_sub_eq_iff_isPAdmissible`: Oliveira's characterization of
  diagonal hypersurfaces attaining the maximal Weil bound.
- `FiniteField.diagonalPointCount_fin_four_three_zero_of_isPAdmissible`,
  `FiniteField.not_isPermutation_diagPowerSum_of_isPAdmissible`,
  `FiniteField.not_isPermutation_diagPowerSum_of_one_lt_gcd_of_isPAdmissible`,
  `FiniteField.isPAdmissible_three_one_four_and_galoisField_nine`,
  `FiniteField.isPermutation_diagPowerSum_galoisField_four_one`: exceptional $(4, 3)$ fiber formula,
  $(p, r)$-admissible non-permutation theorems, and non-vacuity/sharpness witnesses.
- `FiniteField.DiagonalPowerSumPermConjectureAt`, `FiniteField.DiagonalPowerSumPermConjecture`,
  `FiniteField.DiagonalPowerSumPermConjecture.isPermutation_iff`: canonical open-conjecture `Prop`
  predicates, unfolding/iff lemmas, and universe-polymorphic ring-isomorphism transfer.

## References

* Neranga Fernando, Bhitali Kousik, *A further study of polynomial $g_{n,q}$ over finite
  fields*, arXiv:2606.01037 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped NumberField

namespace FiniteField

/-! ### 1. Stickelberger Valuation Rigidity and Oliveira's Maximal Weil Bound Characterization -/

private lemma eq_of_norm_sum_eq_sum_norm_of_norm_eq {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (z : ι → ℂ) {C : ℝ} (hC : 0 < C) (hnorm : ∀ u ∈ S, ‖z u‖ = C)
    (heq : ‖∑ u ∈ S, z u‖ = ∑ u ∈ S, ‖z u‖) : ∀ u ∈ S, ∀ v ∈ S, z u = z v := by
  set Z : ℂ := ∑ u ∈ S, z u
  have hZ_norm : ‖Z‖ = (S.card : ℝ) * C := by
    rw [heq, Finset.sum_congr rfl hnorm, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  have hZ_ne : Z ≠ 0 := norm_ne_zero_iff.mp (by rw [hZ_norm]; positivity)
  set ζ : ℂ := Z / ((S.card : ℂ) * (C : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, hZ_norm, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hC.le, div_self (mul_pos hcard_pos hC).ne']
  have hC_ne : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hCζ_ne : (C : ℂ) * ζ ≠ 0 :=
    mul_ne_zero hC_ne (norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero))
  let w : ι → ℂ := fun u ↦ z u / ((C : ℂ) * ζ)
  have hw_norm : ∀ u ∈ S, ‖w u‖ = 1 := fun u hu ↦ by
    rw [norm_div, hnorm u hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le,
      hζ_norm, mul_one, div_self hC.ne']
  have hw_sum : ∑ u ∈ S, w u = (S.card : ℂ) := by
    dsimp only [w, ζ]; rw [← Finset.sum_div]
    have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    change Z / ((C : ℂ) * (Z / ((S.card : ℂ) * (C : ℂ)))) = (S.card : ℂ)
    field_simp [hC_ne, hcard_ne, hZ_ne]
  have hre_sum : ∑ u ∈ S, (1 - (w u).re) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Complex.re_sum,
      hw_sum, Complex.natCast_re, sub_self]
  have hw_eq1 : ∀ u ∈ S, w u = 1 := fun u hu ↦ by
    have hre_eq : (w u).re = 1 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        sub_nonneg.mpr ((Complex.re_le_norm (w v)).trans_eq (hw_norm v ‹_›))).mp hre_sum u hu
      linarith
    have hsq := Complex.normSq_apply (w u)
    rw [Complex.normSq_eq_norm_sq, hw_norm u hu, one_pow, hre_eq, one_mul] at hsq
    exact Complex.ext hre_eq (mul_self_eq_zero.mp (by linarith))
  intro u hu v hv
  exact ((div_eq_one_iff_eq hCζ_ne).mp (hw_eq1 u hu)).trans
    ((div_eq_one_iff_eq hCζ_ne).mp (hw_eq1 v hv)).symm

private lemma exists_tuple_sum_eq {k d S : ℕ} (hk : 1 ≤ k) (hd : 3 ≤ d)
    (hlo : k ≤ S) (hhi : S ≤ k * (d - 1)) :
    ∃ w : Fin k → ℕ, (∀ i, w i ∈ Finset.Ico 1 d) ∧ ∑ i, w i = S := by
  induction k generalizing S with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hk with hn0 | hn1
    · obtain rfl : n = 0 := by omega
      rw [zero_add, one_mul] at hhi
      have hmem : S ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      exact ⟨fun _ ↦ S, fun _ ↦ hmem, by simp⟩
    · set x := min (d - 1) (S - n)
      have hx_le_d : x ≤ d - 1 := min_le_left _ _
      have hx_le_Sn : x ≤ S - n := min_le_right _ _
      have hx1 : x ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hhi' : S - x ≤ n * (d - 1) := by
        have hsub : (n + 1) * (d - 1) = n * (d - 1) + (d - 1) := Nat.succ_mul n (d - 1)
        rcases le_total (d - 1) (S - n) with hmin | hmin
        · have hx_eq : x = d - 1 := min_eq_left hmin
          omega
        · have hx_eq : x = S - n := min_eq_right hmin
          have hn_le : n ≤ n * (d - 1) := Nat.le_mul_of_pos_right n (by omega)
          omega
      obtain ⟨w', hw'1, hw'sum⟩ := ih (by omega) (by omega) hhi'
      refine ⟨Fin.snoc w' x, Fin.lastCases (by simpa using hx1) (fun j ↦ by simpa using hw'1 j), ?_⟩
      rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega

private lemma exists_rootOfUnity_three_four {F : Type*} [Field F] [Fintype F]
    (hdQ : 4 ∣ Fintype.card F - 1) {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = 4)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) {G f : ℕ → ℂ}
    (hG : G = fun j ↦ -gaussSum (χ₀ ^ j) ψ) (hf : f = fun j ↦ G j / G 1)
    (hf1 : f 1 = 1) (hG_ne : ∀ j ∈ Finset.Ico 1 4, G j ≠ 0)
    (hf_ne : ∀ j ∈ Finset.Ico 1 4, f j ≠ 0)
    (hfeq : ∀ u v : Fin 3 → ℕ, (∀ i, u i ∈ Finset.Ico 1 4) → 4 ∣ ∑ i, u i →
      (∀ i, v i ∈ Finset.Ico 1 4) → 4 ∣ ∑ i, v i → (∏ i, f (u i)) = ∏ i, f (v i)) :
    f 2 ^ 4 = 1 ∧ ∀ j ∈ Finset.Ico 1 4, f j = f 2 ^ (j - 1) := by
  classical
  have hGf : ∀ j, G j = -gaussSum (χ₀ ^ j) ψ ∧ f j = G j / G 1 :=
    fun j ↦ ⟨congrFun hG j, congrFun hf j⟩
  have hG1_eq : G 1 = -gaussSum χ₀ ψ := by simpa using (hGf 1).1
  have h34 := hfeq ![1, 1, 2] ![2, 3, 3]
    (fun i ↦ by fin_cases i <;> decide) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hf1, one_mul] at h34
  have hf3_2 : f 3 ^ 2 = 1 := mul_left_cancel₀ (hf_ne 2 (by decide)) (by linear_combination -h34)
  have hG1_ne : -gaussSum χ₀ ψ ≠ 0 := hG1_eq ▸ hG_ne 1 (by decide)
  have hG3_2 : (-gaussSum (χ₀ ^ 3) ψ) ^ 2 = (-gaussSum χ₀ ψ) ^ 2 := by
    have h := hf3_2
    rwa [(hGf 3).2, (hGf 3).1, hG1_eq, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hG1_ne)] at h
  set Q := Fintype.card F
  have hχ1_ne : χ₀ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; omega
  have hG1_norm : ‖-gaussSum χ₀ ψ‖ = Real.sqrt Q :=
    (norm_neg _).trans (TauCeti.norm_gaussSum hχ1_ne hψ)
  have hnorm_sq : (-gaussSum χ₀ ψ) * starRingEnd ℂ (-gaussSum χ₀ ψ) = (Q : ℂ) := by
    rw [Complex.mul_conj', hG1_norm]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg Q)
  have hG3_conj : -gaussSum (χ₀ ^ 3) ψ = χ₀ (-1) * starRingEnd ℂ (-gaussSum χ₀ ψ) := by
    have hχ3 : χ₀ ^ 3 = χ₀⁻¹ := (inv_eq_of_mul_eq_one_left
      (by rw [← pow_succ χ₀ 3, show (3 + 1 : ℕ) = 4 by rfl, ← hord, pow_orderOf_eq_one])).symm
    rw [hχ3, gaussSum_inv_eq_conj χ₀ ψ, map_neg (starRingEnd ℂ)]; ring
  have hχneg1_2 : χ₀ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hG1_conj_sq : starRingEnd ℂ (-gaussSum χ₀ ψ) ^ 2 = (-gaussSum χ₀ ψ) ^ 2 := calc
    starRingEnd ℂ (-gaussSum χ₀ ψ) ^ 2
      = χ₀ (-1) ^ 2 * starRingEnd ℂ (-gaussSum χ₀ ψ) ^ 2 := by rw [hχneg1_2, one_mul]
    _ = (-gaussSum (χ₀ ^ 3) ψ) ^ 2 := by rw [hG3_conj]; ring
    _ = (-gaussSum χ₀ ψ) ^ 2 := hG3_2
  have hG1_4 : (-gaussSum χ₀ ψ) ^ 4 = (Q : ℂ) ^ 2 := calc
    (-gaussSum χ₀ ψ) ^ 4 = ((-gaussSum χ₀ ψ) * starRingEnd ℂ (-gaussSum χ₀ ψ)) ^ 2 := by
      linear_combination (-gaussSum χ₀ ψ) ^ 2 * hG1_conj_sq.symm
    _ = (Q : ℂ) ^ 2 := by rw [hnorm_sq]
  have hχ2_ne : χ₀ ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have hG2_2 : (-gaussSum (χ₀ ^ 2) ψ) ^ 2 = (χ₀ ^ 2) (-1) * (Q : ℂ) := by
    rw [neg_sq]
    exact gaussSum_sq hχ2_ne (MulChar.isQuadratic_iff_sq_eq_one.mpr
      (by rw [← pow_mul, show 2 * 2 = orderOf χ₀ by omega, pow_orderOf_eq_one])) hψ
  have hχ2_neg1_2 : (χ₀ ^ 2) (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have hG2_4 : (-gaussSum (χ₀ ^ 2) ψ) ^ 4 = (Q : ℂ) ^ 2 := calc
    (-gaussSum (χ₀ ^ 2) ψ) ^ 4 = ((-gaussSum (χ₀ ^ 2) ψ) ^ 2) ^ 2 := by ring
    _ = (χ₀ ^ 2) (-1) ^ 2 * (Q : ℂ) ^ 2 := by rw [hG2_2]; ring
    _ = (Q : ℂ) ^ 2 := by rw [hχ2_neg1_2, one_mul]
  have hf2_4 : f 2 ^ 4 = 1 := by
    rw [(hGf 2).2, (hGf 2).1, hG1_eq, div_pow, hG2_4, hG1_4,
      div_self (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  have hgj := MulChar.gaussSum_prod_mul_multiJacobiSum
    (by simpa [Fin.prod_univ_two, sq] using hχ2_ne :
      ∏ i : Fin 2, (![χ₀, χ₀] : Fin 2 → MulChar F ℂ) i ≠ 1) ψ
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← sq] at hgj
  have hG2_ne : -gaussSum (χ₀ ^ 2) ψ ≠ 0 := (hGf 2).1 ▸ hG_ne 2 (by decide)
  have hJ_sq : MulChar.multiJacobiSum ![χ₀, χ₀] ^ 2 = (χ₀ ^ 2) (-1) * (Q : ℂ) := by
    have h1 : gaussSum (χ₀ ^ 2) ψ * MulChar.multiJacobiSum ![χ₀, χ₀] =
        (-gaussSum χ₀ ψ) ^ 2 := by rw [neg_sq]; exact hgj
    apply mul_left_cancel₀ (pow_ne_zero 2 hG2_ne)
    calc (-gaussSum (χ₀ ^ 2) ψ) ^ 2 * MulChar.multiJacobiSum ![χ₀, χ₀] ^ 2
        = (gaussSum (χ₀ ^ 2) ψ * MulChar.multiJacobiSum ![χ₀, χ₀]) ^ 2 := by ring
      _ = (-gaussSum χ₀ ψ) ^ 4 := by rw [h1]; ring
      _ = (-gaussSum (χ₀ ^ 2) ψ) ^ 2 * ((χ₀ ^ 2) (-1) * (Q : ℂ)) := by
        rw [hG1_4, hG2_2]; linear_combination -(Q : ℂ) ^ 2 * hχ2_neg1_2
  have hval_gi : ∀ x : F, ∃ z : GaussianInt, GaussianInt.toComplex z = χ₀ x := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by rw [map_zero, MulChar.map_zero]⟩
    · have hx4 : χ₀ x ^ 4 = 1 := by
        rw [← MulChar.pow_apply' _ (by decide : 4 ≠ 0), ← hord, pow_orderOf_eq_one,
          MulChar.one_apply (IsUnit.mk0 x hx)]
      rcases sq_eq_one_iff.mp (by linear_combination hx4 : (χ₀ x ^ 2) ^ 2 = 1) with h1 | hm1
      · rcases sq_eq_one_iff.mp h1 with h | h
        · exact ⟨1, by simp [h]⟩
        · exact ⟨-1, by simp [h]⟩
      · rcases mul_eq_zero.mp (by linear_combination hm1 - Complex.I_sq :
          (χ₀ x - Complex.I) * (χ₀ x + Complex.I) = 0) with h | h
        · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def, sub_eq_zero.mp h]⟩
        · exact ⟨⟨0, -1⟩, by simp [GaussianInt.toComplex_def, eq_neg_of_add_eq_zero_left h]⟩
  let gInt : F → GaussianInt := fun x ↦ Classical.choose (hval_gi x)
  have hgInt : ∀ x : F, GaussianInt.toComplex (gInt x) = χ₀ x :=
    fun x ↦ Classical.choose_spec (hval_gi x)
  let Jgi : GaussianInt := ∑ x : F, gInt x * gInt (1 - x)
  have hJ_gi : ((Jgi.re : ℂ) + (Jgi.im : ℂ) * Complex.I) ^ 2 = (χ₀ ^ 2) (-1) * (Q : ℂ) := by
    have h1 : GaussianInt.toComplex Jgi = MulChar.multiJacobiSum ![χ₀, χ₀] := by
      rw [MulChar.multiJacobiSum_two, jacobiSum, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_mul, hgInt x, hgInt (1 - x)]
    rw [← hJ_sq, ← h1]; simp [GaussianInt.toComplex_def]
  have hQ_sq : ∃ t : ℕ, Q = t ^ 2 := by
    have hpm : (χ₀ ^ 2) (-1) = 1 ∨ (χ₀ ^ 2) (-1) = -1 := sq_eq_one_iff.mp hχ2_neg1_2
    have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr Fintype.card_pos
    have hsq_eq : ((Jgi.re : ℂ) + (Jgi.im : ℂ) * Complex.I) ^ 2 =
        (((Jgi.re : ℝ) ^ 2 - (Jgi.im : ℝ) ^ 2 : ℝ) : ℂ) +
          (((2 : ℝ) * Jgi.re * Jgi.im : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination ((Jgi.im : ℂ) ^ 2) * Complex.I_sq
    rw [hsq_eq] at hJ_gi
    have hre := congrArg Complex.re hJ_gi; have him := congrArg Complex.im hJ_gi
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add] at hre him
    have him0 : (2 : ℝ) * Jgi.re * Jgi.im = 0 := by
      rcases hpm with h1 | h1 <;> rw [h1] at him <;>
        simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
          Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, add_zero] at him <;>
        linarith
    rcases mul_eq_zero.mp him0 with h2a | hb0
    · have ha0 : (Jgi.re : ℝ) = 0 := (mul_eq_zero.mp h2a).resolve_left two_ne_zero
      rcases hpm with h1 | h1 <;> rw [h1] at hre <;>
        simp only [ha0, zero_pow two_ne_zero, zero_sub, Complex.one_re, Complex.one_im,
          Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
          one_mul, neg_mul, mul_zero, sub_zero] at hre
      · nlinarith [sq_nonneg (Jgi.im : ℝ)]
      · refine ⟨Jgi.im.natAbs, Nat.cast_injective (R := ℝ) ?_⟩
        rw [Nat.cast_pow, show ((Jgi.im.natAbs : ℕ) : ℝ) ^ 2 = (Jgi.im : ℝ) ^ 2 by simp]; linarith
    · rcases hpm with h1 | h1 <;> rw [h1] at hre <;>
        simp only [hb0, zero_pow two_ne_zero, sub_zero, Complex.one_re, Complex.one_im,
          Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
          one_mul, neg_mul, mul_zero] at hre
      · refine ⟨Jgi.re.natAbs, Nat.cast_injective (R := ℝ) ?_⟩
        rw [Nat.cast_pow, show ((Jgi.re.natAbs : ℕ) : ℝ) ^ 2 = (Jgi.re : ℝ) ^ 2 by simp]; linarith
      · nlinarith [sq_nonneg (Jgi.re : ℝ)]
  obtain ⟨t, ht⟩ := hQ_sq
  have hQ_odd : Odd Q := by
    obtain ⟨q', hq'⟩ := hdQ; have := Fintype.one_lt_card (α := F); rw [Nat.odd_iff]; omega
  have ht_odd : Odd t := by
    by_contra hteven
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hteven
    exact (Nat.not_even_iff_odd.mpr hQ_odd) ⟨2 * m ^ 2, by rw [ht, hm]; ring⟩
  have h8_dvd : 8 ∣ Q - 1 := by
    obtain ⟨m, rfl⟩ := ht_odd
    obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self m).two_dvd
    have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    exact ⟨k, by rw [ht, hsq, hk]; omega⟩
  have hχ_neg1 : χ₀ (-1) = 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hg_ord : orderOf g = Q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hneg_pow : (-1 : Fˣ) = g ^ ((Q - 1) / 2) := by
      obtain ⟨q', hq'⟩ := h8_dvd
      have hsq1 : (g ^ ((Q - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, show (Q - 1) / 2 * 2 = Q - 1 by omega, ← hg_ord, pow_orderOf_eq_one]
      have hne1 : g ^ ((Q - 1) / 2) ≠ 1 := fun h1 ↦ by
        have hdvd := hg_ord ▸ orderOf_dvd_of_pow_eq_one h1
        have := Fintype.one_lt_card (α := F)
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have h0 : ((g ^ ((Q - 1) / 2) : Fˣ) : F) ^ 2 - 1 = 0 := by
        rw [← Units.val_pow_eq_pow_val, hsq1, Units.val_one, sub_self]
      rcases mul_eq_zero.mp (by linear_combination h0 :
        (((g ^ ((Q - 1) / 2) : Fˣ) : F) - 1) * (((g ^ ((Q - 1) / 2) : Fˣ) : F) + 1) = 0) with
        h | h
      · exact absurd (Units.ext (sub_eq_zero.mp h)) hne1
      · exact (Units.ext (eq_neg_of_add_eq_zero_left h)).symm
    obtain ⟨q', hq'⟩ := h8_dvd
    have hneg_coe : (-1 : F) = ((g ^ ((Q - 1) / 2) : Fˣ) : F) := congrArg Units.val hneg_pow
    rw [hneg_coe, show (Q - 1) / 2 = 4 * q' by omega, mul_comm 4 q', pow_mul,
      Units.val_pow_eq_pow_val, map_pow, ← MulChar.pow_apply_coe, ← hord, pow_orderOf_eq_one,
      MulChar.one_apply_coe]
  have hf3_eq : f 3 = f 2 ^ 2 := by
    rw [(hGf 3).2, (hGf 3).1, (hGf 2).2, (hGf 2).1, hG1_eq]
    have hG3_eq : -gaussSum (χ₀ ^ 3) ψ = (Q : ℂ) / -gaussSum χ₀ ψ := by
      rw [hG3_conj, hχ_neg1, one_mul]
      exact eq_div_of_mul_eq hG1_ne (by rw [mul_comm]; exact hnorm_sq)
    have hG2_sq' : (-gaussSum (χ₀ ^ 2) ψ) ^ 2 = (Q : ℂ) := by
      rw [hG2_2, MulChar.pow_apply' _ two_ne_zero, hχ_neg1, one_pow, one_mul]
    rw [hG3_eq, div_pow, hG2_sq']; field_simp [hG1_ne]
  refine ⟨hf2_4, fun j hj ↦ ?_⟩
  rcases (by have := Finset.mem_Ico.mp hj; omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
  · simp [hf1]
  · simp
  · exact hf3_eq

private lemma exists_rootOfUnity_three_ge_five {d : ℕ} (hd5 : 5 ≤ d) {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hf_ne : ∀ j ∈ Finset.Ico 1 d, f j ≠ 0)
    (hfeq : ∀ u v : Fin 3 → ℕ, (∀ i, u i ∈ Finset.Ico 1 d) → d ∣ ∑ i, u i →
      (∀ i, v i ∈ Finset.Ico 1 d) → d ∣ ∑ i, v i → (∏ i, f (u i)) = ∏ i, f (v i)) :
    f 2 ^ d = 1 ∧ ∀ j ∈ Finset.Ico 1 d, f j = f 2 ^ (j - 1) := by
  have hstep : ∀ j : ℕ, 2 ≤ j → j + 1 < d - 1 → f (j + 1) = f 2 * f j := fun j hj2 hjd1 ↦ by
    set c := d - (j + 2)
    have hc1 : c ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hj_mem : j ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hj1_mem : j + 1 ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h12 := hfeq ![1, j + 1, c] ![2, j, c]
      (fun i ↦ by fin_cases i <;> simp [hj1_mem, hc1, show 1 < d by omega])
      ⟨1, by simp [Fin.sum_univ_three, c]; omega⟩
      (fun i ↦ by fin_cases i <;> simp [hj_mem, hc1, show 2 < d by omega])
      ⟨1, by simp [Fin.sum_univ_three, c]; omega⟩
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hf1, one_mul] at h12
    exact mul_right_cancel₀ (hf_ne c hc1) h12
  have hpow_le : ∀ j : ℕ, 1 ≤ j → j < d - 1 → f j = f 2 ^ (j - 1) := fun j hj1 hjd1 ↦ by
    induction j with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (by omega : 1 ≤ n + 1) with hn0 | hn1
      · obtain rfl : n = 0 := (by omega); simp [hf1]
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n + 1) with hn2 | hn2'
        · obtain rfl : n = 1 := (by omega); simp
        · rw [hstep n (by omega) hjd1, ih (by omega) (by omega),
            show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
  have h2_mem : 2 ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h3_mem : 3 ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hd2_mem : d - 2 ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hd1_mem : d - 1 ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hA := hfeq ![3, d - 2, d - 1] ![1, 1, d - 2]
    (fun i ↦ by fin_cases i <;> simp [h3_mem, hd2_mem, hd1_mem])
    ⟨2, by simp [Fin.sum_univ_three]; omega⟩
    (fun i ↦ by fin_cases i <;> simp [hd2_mem, show 1 < d by omega])
    ⟨1, by simp [Fin.sum_univ_three]; omega⟩
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hf1, one_mul] at hA
  have hf3_hd1 : f 3 * f (d - 1) = 1 :=
    mul_right_cancel₀ (hf_ne (d - 2) hd2_mem) (by linear_combination hA)
  have hf3_eq : f 3 = f 2 ^ 2 := hpow_le 3 (by omega) (by omega)
  have hB := hfeq ![2, d - 1, d - 1] ![1, 1, d - 2]
    (fun i ↦ by fin_cases i <;> simp [h2_mem, hd1_mem])
    ⟨2, by simp [Fin.sum_univ_three]; omega⟩
    (fun i ↦ by fin_cases i <;> simp [hd2_mem, show 1 < d by omega])
    ⟨1, by simp [Fin.sum_univ_three]; omega⟩
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hf1, one_mul] at hB
  have hB' : f (d - 2) = f 2 * f (d - 1) ^ 2 := by linear_combination -hB
  have hfd2_eq : f (d - 2) = f 2 ^ (d - 3) := hpow_le (d - 2) (by omega) (by omega)
  have hf2_d : f 2 ^ d = 1 := by
    have h1 : f 2 ^ (d + 1) = f 2 := calc
      f 2 ^ (d + 1) = f 2 ^ 4 * f 2 ^ (d - 3) := by rw [← pow_add]; congr 1; omega
      _ = f 2 ^ 4 * (f 2 * f (d - 1) ^ 2) := by rw [← hfd2_eq, hB']
      _ = f 2 * (f 2 ^ 2 * f (d - 1)) ^ 2 := by ring
      _ = f 2 := by rw [← hf3_eq, hf3_hd1]; ring
    exact mul_left_cancel₀ (hf_ne 2 h2_mem) (by rw [← pow_succ', h1, mul_one])
  refine ⟨hf2_d, fun j hj ↦ ?_⟩
  obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
  rcases eq_or_lt_of_le (by omega : j ≤ d - 1) with rfl | hlt
  · apply mul_left_cancel₀ (pow_ne_zero 2 (hf_ne 2 h2_mem))
    calc f 2 ^ 2 * f (d - 1) = f 3 * f (d - 1) := by rw [← hf3_eq]
      _ = f 2 ^ d := hf3_hd1.trans hf2_d.symm
      _ = f 2 ^ 2 * f 2 ^ (d - 1 - 1) := by rw [← pow_add]; congr 1; omega
  · exact hpow_le j hj1 hlt

private lemma exists_rootOfUnity_ge_four {m d : ℕ} (hd4 : 4 ≤ d) {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hf_ne : ∀ j ∈ Finset.Ico 1 d, f j ≠ 0)
    (hfeq : ∀ u v : Fin (4 + m) → ℕ, (∀ i, u i ∈ Finset.Ico 1 d) → d ∣ ∑ i, u i →
      (∀ i, v i ∈ Finset.Ico 1 d) → d ∣ ∑ i, v i → (∏ i, f (u i)) = ∏ i, f (v i)) :
    f 2 ^ d = 1 ∧ ∀ j ∈ Finset.Ico 1 d, f j = f 2 ^ (j - 1) := by
  have hstep : ∀ j : ℕ, 2 ≤ j → j + 1 < d → f (j + 1) = f 2 * f j := fun j hj2 hjd1 ↦ by
    set r₀ := d - (j + m + 2) % d
    have hs₀_lt : (j + m + 2) % d < d := Nat.mod_lt _ (by omega)
    have hxy : ∃ x y : ℕ, x ∈ Finset.Ico 1 d ∧ y ∈ Finset.Ico 1 d ∧ d ∣ (j + m + 2 + x + y) := by
      have hdiv := Nat.div_add_mod (j + m + 2) d
      rcases eq_or_lt_of_le (by omega : 1 ≤ r₀) with hr1 | hr2
      · have hm2 : d * ((j + m + 2) / d + 2) = d * ((j + m + 2) / d) + 2 * d := by ring
        exact ⟨2, d - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨(j + m + 2) / d + 2, by omega⟩⟩
      · have hm1 : d * ((j + m + 2) / d + 1) = d * ((j + m + 2) / d) + d := by ring
        exact ⟨1, r₀ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨(j + m + 2) / d + 1, by omega⟩⟩
    obtain ⟨x, y, hx, hy, hdvd⟩ := hxy
    let mk (a b : ℕ) : Fin (4 + m) → ℕ := Fin.append ![a, b, x, y] (fun _ : Fin m ↦ 1)
    have hmk1 : ∀ a b, a ∈ Finset.Ico 1 d → b ∈ Finset.Ico 1 d →
        ∀ i, mk a b i ∈ Finset.Ico 1 d := fun a b ha hb ↦ Fin.addCases
      (fun k ↦ by
        dsimp only [mk]; rw [Fin.append_left]
        fin_cases k <;> dsimp <;> first | exact ha | exact hb | exact hx | exact hy)
      (fun _ ↦ by
        dsimp only [mk]; rw [Fin.append_right]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hmk_sum : ∀ a b, ∑ i, mk a b i = a + b + x + y + m := fun a b ↦ by
      dsimp only [mk]; rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right, Fin.sum_univ_four]
    have huv := hfeq (mk 1 (j + 1)) (mk 2 j)
      (hmk1 1 (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (by rw [hmk_sum]; convert hdvd using 1; ring)
      (hmk1 2 j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (by rw [hmk_sum]; convert hdvd using 1; ring)
    dsimp only [mk] at huv; rw [Fin.prod_univ_add, Fin.prod_univ_add] at huv
    simp only [Fin.append_left, Fin.append_right, Fin.prod_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hf1, one_mul, Finset.prod_const_one, mul_one] at huv
    exact mul_right_cancel₀ (mul_ne_zero (hf_ne x hx) (hf_ne y hy)) (by linear_combination huv)
  have hpow_all : ∀ j ∈ Finset.Ico 1 d, f j = f 2 ^ (j - 1) := fun j hj ↦ by
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
    induction j with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hj1 with hn0 | hn1
      · obtain rfl : n = 0 := (by omega); simp [hf1]
      · rcases eq_or_lt_of_le (by omega : 2 ≤ n + 1) with hn2 | hn2'
        · obtain rfl : n = 1 := (by omega); simp
        · rw [hstep n (by omega) hjd, ih (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by omega)
            (by omega), show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
  set q := (4 + m - 1) / d + 1
  have hlo1 : 4 + m ≤ q * d := by
    have := Nat.div_add_mod (4 + m - 1) d; have := Nat.mod_lt (4 + m - 1) (by omega : 0 < d)
    have hqd : q * d = d * ((4 + m - 1) / d) + d := by dsimp only [q]; ring
    omega
  have hhi2 : (q + 1) * d ≤ (4 + m) * (d - 1) := by
    have h1 : q * d ≤ (4 + m - 1) + d := by
      have := Nat.div_mul_le_self (4 + m - 1) d
      have hqd : q * d = (4 + m - 1) / d * d + d := by dsimp only [q]; ring
      omega
    have h2 : 2 * (4 + m) + 2 * d - 1 ≤ (4 + m) * d := by
      zify [show 1 ≤ 2 * (4 + m) + 2 * d by omega]; nlinarith
    zify [show 1 ≤ 4 + m by omega, show 1 ≤ d by omega] at h1 h2 ⊢; nlinarith
  have hhi1 : q * d ≤ (4 + m) * (d - 1) := le_trans (Nat.mul_le_mul_right d (by omega)) hhi2
  have hlo2 : 4 + m ≤ (q + 1) * d := le_trans hlo1 (Nat.mul_le_mul_right d (by omega))
  obtain ⟨u, hu1, husum⟩ := exists_tuple_sum_eq (d := d) (by omega) (by omega) hlo1 hhi1
  obtain ⟨v, hv1, hvsum⟩ := exists_tuple_sum_eq (d := d) (by omega) (by omega) hlo2 hhi2
  have huv := hfeq u v hu1 ⟨q, by rw [husum, mul_comm]⟩ hv1 ⟨q + 1, by rw [hvsum, mul_comm]⟩
  have hprod_sub : ∀ (w : Fin (4 + m) → ℕ), (∀ i, w i ∈ Finset.Ico 1 d) →
      (∏ i, f (w i)) = f 2 ^ ((∑ i, w i) - (4 + m)) := fun w hw ↦ by
    rw [Finset.prod_congr rfl (fun i _ ↦ hpow_all (w i) (hw i)), Finset.prod_pow_eq_pow_sum]
    congr 1
    have h1 : (∑ i : Fin (4 + m), (w i - 1)) + (4 + m) = ∑ i : Fin (4 + m), w i := calc
      (∑ i : Fin (4 + m), (w i - 1)) + (4 + m)
        = (∑ i : Fin (4 + m), (w i - 1)) + ∑ _ : Fin (4 + m), 1 := by simp
      _ = ∑ i : Fin (4 + m), (w i - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin (4 + m), w i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (Finset.mem_Ico.mp (hw i)).1
    omega
  rw [hprod_sub u hu1, husum, hprod_sub v hv1, hvsum,
    show (q + 1) * d - (4 + m) = (q * d - (4 + m)) + d by
      rw [add_mul, one_mul, ← Nat.sub_add_comm hlo1], pow_add] at huv
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ (hf_ne 2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)))
    (huv.symm.trans (mul_one _).symm), hpow_all⟩

/-- **Resonant Gauss-sum product rigidity**:
over a finite field `F` with `2 < d`, `d ∣ Fintype.card F - 1`, `2 < k`, and `¬ (k = 4 ∧ d = 3)`,
if `χ₀ : MulChar F ℂ` has order `d`, `ψ : AddChar F ℂ` is primitive, and the negated Gauss-sum
products `∏ i : Fin k, (-gaussSum (χ₀ ^ u i) ψ)` take a single value across all resonant tuples
`u : Fin k → ℕ` (`∀ i, u i ∈ Finset.Ico 1 d` and `d ∣ ∑ i, u i`), then there exists a `d`-th root
of unity `ζ : ℂ` (`ζ ^ d = 1`) such that `-gaussSum (χ₀ ^ j) ψ = (-gaussSum χ₀ ψ) * ζ ^ (j - 1)`
for all `1 ≤ j < d`. -/
theorem exists_rootOfUnity_of_prod_eq_on_res {F : Type*} [Field F] [Fintype F] {d k : ℕ}
    (hd : 2 < d) (hdQ : d ∣ Fintype.card F - 1) (hk : 2 < k) (hkd : ¬ (k = 4 ∧ d = 3))
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = d) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (heq : ∀ u v : Fin k → ℕ,
      (∀ i, u i ∈ Finset.Ico 1 d) → d ∣ ∑ i, u i →
      (∀ i, v i ∈ Finset.Ico 1 d) → d ∣ ∑ i, v i →
      (∏ i : Fin k, (-gaussSum (χ₀ ^ u i) ψ)) = ∏ i : Fin k, (-gaussSum (χ₀ ^ v i) ψ)) :
    ∃ ζ : ℂ, ζ ^ d = 1 ∧
      ∀ j ∈ Finset.Ico 1 d, -gaussSum (χ₀ ^ j) ψ = (-gaussSum χ₀ ψ) * ζ ^ (j - 1) := by
  let G : ℕ → ℂ := fun j ↦ -gaussSum (χ₀ ^ j) ψ
  have hG_ne : ∀ j ∈ Finset.Ico 1 d, G j ≠ 0 := fun j hj ↦ by
    obtain ⟨hj1, hjd⟩ := Finset.mem_Ico.mp hj
    have hχj_ne : χ₀ ^ j ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; exact hjd)
    dsimp only [G]
    rw [neg_ne_zero, ← norm_ne_zero_iff, TauCeti.norm_gaussSum hχj_ne hψ]
    exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let f : ℕ → ℂ := fun j ↦ G j / G 1
  have hf1 : f 1 = 1 := div_self (hG_ne 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hf_ne : ∀ j ∈ Finset.Ico 1 d, f j ≠ 0 := fun j hj ↦
    div_ne_zero (hG_ne j hj) (hG_ne 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hfeq : ∀ u v : Fin k → ℕ, (∀ i, u i ∈ Finset.Ico 1 d) → d ∣ ∑ i, u i →
      (∀ i, v i ∈ Finset.Ico 1 d) → d ∣ ∑ i, v i → (∏ i : Fin k, f (u i)) = ∏ i : Fin k, f (v i) :=
    fun u v hu1 hud hv1 hvd ↦ by
      dsimp only [f]; rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      change (∏ i, G (u i)) / (∏ _ : Fin k, G 1) = (∏ i, G (v i)) / (∏ _ : Fin k, G 1)
      rw [heq u v hu1 hud hv1 hvd]
  suffices h : ∃ ζ : ℂ, ζ ^ d = 1 ∧ ∀ j ∈ Finset.Ico 1 d, f j = ζ ^ (j - 1) by
    obtain ⟨ζ, hζd, hfj⟩ := h
    refine ⟨ζ, hζd, fun j hj ↦ ?_⟩
    have hG1 := hG_ne 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    simpa only [G, pow_one] using ((div_eq_iff hG1).mp (hfj j hj)).trans (mul_comm _ _)
  rcases eq_or_lt_of_le (by omega : 3 ≤ d) with rfl | hd4
  · rcases (by omega : k = 3 ∨ 5 ≤ k) with rfl | hk5
    · have h3 := hfeq ![1, 1, 1] ![2, 2, 2]
        (fun i ↦ by fin_cases i <;> decide) (by decide)
        (fun i ↦ by fin_cases i <;> decide) (by decide)
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h3
      refine ⟨f 2, by linear_combination -h3 + (by rw [hf1]; ring : f 1 ^ 3 = 1), fun j hj ↦ ?_⟩
      rcases (by have := Finset.mem_Ico.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl <;>
        simp [hf1]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 3 + m := ⟨k - 3, by omega⟩
      set q := (m - 1) / 3 + 1
      have hlo : m ≤ 3 * q := by
        have := Nat.div_add_mod (m - 1) 3; have := Nat.mod_lt (m - 1) (by omega : 0 < 3); omega
      have hhi : 3 * q ≤ m * (3 - 1) := by have := Nat.div_mul_le_self (m - 1) 3; omega
      obtain ⟨t, ht1, htsum⟩ := exists_tuple_sum_eq (by omega : 1 ≤ m) (le_refl 3) hlo hhi
      have hmem : ∀ w : Fin 3 → ℕ, (∀ j, w j ∈ Finset.Ico 1 3) →
          ∀ i, Fin.append w t i ∈ Finset.Ico 1 3 := fun w hw ↦ Fin.addCases
        (fun j ↦ by simp [hw j]) (fun j ↦ by simp [ht1 j])
      have hdvd_app : ∀ w : Fin 3 → ℕ, 3 ∣ ∑ j, w j → 3 ∣ ∑ i, Fin.append w t i := fun w hw ↦ by
        obtain ⟨c, hc⟩ := hw
        rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, hc, htsum]
        exact ⟨c + q, by ring⟩
      have huv := hfeq (Fin.append ![1, 1, 1] t) (Fin.append ![2, 2, 2] t)
        (hmem _ fun j ↦ by fin_cases j <;> decide) (hdvd_app _ ⟨1, by decide⟩)
        (hmem _ fun j ↦ by fin_cases j <;> decide) (hdvd_app _ ⟨2, by decide⟩)
      rw [Fin.prod_univ_add, Fin.prod_univ_add] at huv
      simp only [Fin.append_left, Fin.append_right] at huv
      have hhead := mul_right_cancel₀
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf_ne (t i) (ht1 i)) huv
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hhead
      refine ⟨f 2, by linear_combination -hhead + (by rw [hf1]; ring : f 1 ^ 3 = 1), fun j hj ↦ ?_⟩
      rcases (by have := Finset.mem_Ico.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl <;>
        simp [hf1]
  · rcases eq_or_lt_of_le (by omega : 3 ≤ k) with rfl | hk4
    · rcases eq_or_lt_of_le (by omega : 4 ≤ d) with rfl | hd5
      · exact ⟨f 2, exists_rootOfUnity_three_four hdQ hord hψ rfl rfl hf1 hG_ne hf_ne hfeq⟩
      · exact ⟨f 2, exists_rootOfUnity_three_ge_five hd5 hf1 hf_ne hfeq⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = 4 + m := ⟨k - 4, by omega⟩
      exact ⟨f 2, exists_rootOfUnity_ge_four hd4 hf1 hf_ne hfeq⟩

/-- **Stickelberger digit-sum constancy for pure-power Gauss sums**:
if `Fintype.card F = p ^ s`, `2 < d`, `d ∣ Fintype.card F - 1`, `χ₀ : MulChar F ℂ` has order `d`,
and `gaussSum (χ₀ ^ j) (traceAddChar p F) ^ d` is independent of `j ∈ Finset.Ico 1 d`, then
`2 * ∑ i ∈ Finset.range s, (p ^ i * t % d) = s * d` for every `t ∈ Finset.Ico 1 d`. -/
theorem stickelberger_sum_eq_of_gaussSum_pow_const {F : Type*} [Field F] [Fintype F]
    {p s d : ℕ} [NeZero p] [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hd : 2 < d) (hdQ : d ∣ Fintype.card F - 1)
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = d) (C : ℂ)
    (hconst : ∀ j ∈ Finset.Ico 1 d, gaussSum (χ₀ ^ j) (traceAddChar p F) ^ d = C) :
    ∀ t ∈ Finset.Ico 1 d, 2 * (∑ i ∈ Finset.range s, (p ^ i * t % d)) = s * d := by
  classical
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  set Q := Fintype.card F
  have hQ_gt : 1 < Q := Fintype.one_lt_card
  have hs_pos : 0 < s := by
    rcases eq_or_ne s 0 with rfl | hne
    · rw [pow_zero] at hcard; omega
    · exact Nat.pos_of_ne_zero hne
  have hfinF : Module.finrank (ZMod p) F = s := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card p] at h1
    exact Nat.pow_right_injective hp_prime.out.two_le (h1.symm.trans hcard)
  set N := p * (Q - 1)
  have hN_pos : 0 < N := Nat.mul_pos hp_prime.out.pos (by omega)
  have : NeZero N := ⟨hN_pos.ne'⟩
  let L := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ L := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField L := IsCyclotomicExtension.numberField {N} ℚ L
  let Pℤ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : Pℤ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime.out)).irreducible
  have hPℤ_ne : Pℤ ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp_prime.out.ne_zero)
  obtain ⟨𝔓, h𝔓_max, h𝔓_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral Pℤ (S := 𝓞 L)
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 L) :=
    ⟨𝔓, h𝔓_max.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot hPℤ_ne 𝔓⟩
  let E := 𝓞 L ⧸ 𝔓
  let _ : Field E := Ideal.Quotient.field 𝔓
  let _ : Fintype E := Fintype.ofFinite E
  have : CharP E p := (CharP.charP_iff_prime_eq_zero hp_prime.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]
    simpa using (Ideal.mem_of_liesOver 𝔓 Pℤ (p : ℤ)).1 (Ideal.mem_span_singleton_self _)
  let _ : Algebra (ZMod p) E := ZMod.algebra E p
  let ζN : 𝓞 L := (IsCyclotomicExtension.zeta_spec N ℚ L).toInteger
  have hζN : IsPrimitiveRoot ζN N :=
    (IsCyclotomicExtension.zeta_spec N ℚ L).toInteger_isPrimitiveRoot
  have hη : IsPrimitiveRoot (ζN ^ p) (Q - 1) := hζN.pow hN_pos rfl
  have : NeZero (Q - 1) := ⟨by omega⟩
  have : HasEnoughRootsOfUnity (𝓞 L) (Q - 1) := ⟨⟨_, hη⟩, rootsOfUnity.isCyclic _ _⟩
  have hp_not_dvd : ¬ p ∣ Q - 1 := fun hdvd ↦
    hp_prime.out.not_dvd_one ((Nat.dvd_add_right hdvd).mp
      (by simpa [Nat.sub_add_cancel hQ_gt.le] using (hcard ▸ dvd_pow_self p hs_pos.ne' : p ∣ Q)))
  have hcop_𝔓 : (Ideal.absNorm 𝔓).Coprime (Q - 1) := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod p) (V := E), ZMod.card p]
    exact ((Nat.Prime.coprime_iff_not_dvd hp_prime.out).2 hp_not_dvd).pow_left _
  have hs_dvd_finE : s ∣ Module.finrank (ZMod p) E := by
    set fE := Module.finrank (ZMod p) E
    have hdvd_pow : p ^ s - 1 ∣ p ^ fE - 1 := by
      have h1 := NumberField.dvd_absNorm_sub_one (P := 𝔓) hcop_𝔓
      rwa [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, hcard,
        Module.card_eq_pow_finrank (K := ZMod p) (V := E), ZMod.card p] at h1
    set rE := fE % s
    have hrE_lt : rE < s := Nat.mod_lt fE hs_pos
    have : NeZero (p ^ s - 1) := ⟨by rw [← hcard]; omega⟩
    have hps_mod : ((p : ZMod (p ^ s - 1)) ^ s) = 1 := by
      have h0 : ((p ^ s - 1 : ℕ) : ZMod (p ^ s - 1)) = 0 := ZMod.natCast_self _
      rw [Nat.cast_sub (Nat.one_le_pow s p hp_prime.out.pos), Nat.cast_pow, Nat.cast_one,
        sub_eq_zero] at h0
      exact h0
    have hprE_mod : ((p : ZMod (p ^ s - 1)) ^ rE) = 1 := calc
      ((p : ZMod (p ^ s - 1)) ^ rE)
        = ((p : ZMod (p ^ s - 1)) ^ s) ^ (fE / s) * (p : ZMod (p ^ s - 1)) ^ rE := by
          rw [hps_mod, one_pow, one_mul]
      _ = (p : ZMod (p ^ s - 1)) ^ fE := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ = 1 := by
        have h0 : ((p ^ fE - 1 : ℕ) : ZMod (p ^ s - 1)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_pow
        rw [Nat.cast_sub (Nat.one_le_pow fE p hp_prime.out.pos), Nat.cast_pow, Nat.cast_one,
          sub_eq_zero] at h0
        exact h0
    have hdvd_rem : p ^ s - 1 ∣ p ^ rE - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow rE p hp_prime.out.pos),
        Nat.cast_pow, Nat.cast_one, sub_eq_zero, hprE_mod]
    have hrE0 : p ^ rE - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_rem (by
      have := Nat.pow_lt_pow_right hp_prime.out.one_lt hrE_lt
      have := Nat.one_le_pow rE p hp_prime.out.pos; omega)
    have hrE_eq : rE = 0 := by
      by_contra hne; have := Nat.one_lt_pow hne hp_prime.out.one_lt; omega
    exact ⟨fE / s, by have := Nat.div_add_mod fE s; omega⟩
  obtain ⟨fAlg⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E)
    (by rw [hfinF]; exact hs_dvd_finE)
  obtain ⟨ω, hω_mk⟩ := Ideal.exists_mulChar_mk_eq 𝔓 fAlg.toRingHom
  have hω_ord : orderOf ω = Q - 1 := by
    refine (orderOf_eq_iff (by omega : 0 < Q - 1)).mpr ⟨?_, fun m hm hm0 hpow ↦ ?_⟩
    · simpa only [Fintype.card_units] using MulChar.pow_card_eq_one ω
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have h1 : fAlg (g : F) ^ m = 1 := by
        have hpow_g : Ideal.Quotient.mk 𝔓 ((ω ^ m) (g : F)) = Ideal.Quotient.mk 𝔓 1 := by
          rw [hpow, MulChar.one_apply_coe]
        rwa [MulChar.pow_apply_coe, map_pow, hω_mk, map_one] at hpow_g
      have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (fAlg.injective (by simpa using h1)))
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units] at hdvd
      exact (Nat.le_of_dvd hm0 hdvd).not_gt hm
  have hζp : IsPrimitiveRoot (ζN ^ (Q - 1)) p := hζN.pow hN_pos (mul_comm p (Q - 1))
  have hζp_val : w.intValuation (ζN ^ (Q - 1) - 1) = WithZero.exp (-1) :=
    IsCyclotomicExtension.Rat.intValuation_sub_one_eq_exp_neg_one (L := L) (p := p) (k := Q - 1)
      hp_not_dvd w hζp
  let ψL : AddChar F (𝓞 L) :=
    { toFun := fun x ↦ (ζN ^ (Q - 1)) ^ (Algebra.trace (ZMod p) F x).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by
        rw [← pow_add]
        have hmod : (Algebra.trace (ZMod p) F (x + y)).val ≡
            (Algebra.trace (ZMod p) F x).val + (Algebra.trace (ZMod p) F y).val [MOD p] := by
          rw [← ZMod.natCast_eq_natCast_iff]; simp [map_add]
        exact pow_eq_pow_of_modEq hmod hζp.pow_eq_one }
  have hstick : ∀ t : ℕ, w.intValuation (gaussSum (ω⁻¹ ^ ((Q - 1) / d * t)) ψL ^ d) =
      w.intValuation (p : 𝓞 L) ^ ∑ i ∈ Finset.range s, p ^ i * t % d := fun t ↦ by
    have hst := TauCeti.intValuation_gaussSum_inv_pow_div_mul_pow (p := p) (F := F)
      (R := 𝓞 L) (v := w) (f := fAlg.toRingHom) (ω := ω) (ζ := ζN ^ (Q - 1)) (ψ := ψL)
      hω_mk (fun _ ↦ rfl) hζp_val hdQ t
    rwa [hfinF] at hst
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  let σ : L →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) : L →ₐ[ℚ] ℂ).toRingHom
  let ι : 𝓞 L →+* ℂ := σ.comp (algebraMap (𝓞 L) L)
  have hι_inj : Function.Injective ι := σ.injective.comp (IsFractionRing.injective (𝓞 L) L)
  let χ₀' : MulChar F ℂ := (ω⁻¹ ^ ((Q - 1) / d)).ringHomComp ι
  let ψ' : AddChar F ℂ := ι.toMonoidHom.compAddChar ψL
  have hχ₀'_ord : orderOf χ₀' = d := by
    obtain ⟨q', hq'⟩ := hdQ
    have hq'_pos : 0 < q' := by
      rcases eq_or_ne q' 0 with rfl | hne
      · rw [mul_zero] at hq'; omega
      · exact Nat.pos_of_ne_zero hne
    have hdiv_eq : (Q - 1) / d = q' := by rw [hq', Nat.mul_div_cancel_left _ (by omega)]
    have h1 : orderOf (ω⁻¹ ^ ((Q - 1) / d)) = d := by
      rw [orderOf_pow' ω⁻¹ (hdiv_eq ▸ hq'_pos.ne'), orderOf_inv, hω_ord, hdiv_eq, hq',
        Nat.gcd_eq_right (dvd_mul_left q' d), Nat.mul_div_cancel d hq'_pos]
    rw [← h1]
    exact orderOf_injective (MulChar.ringHomCompHom ι) (MulChar.injective_ringHomComp hι_inj) _
  have : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha_cop, hχ₀'_eq⟩ : ∃ a : ℕ, Nat.Coprime a d ∧ χ₀' = χ₀ ^ a := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hprim : IsPrimitiveRoot (χ₀ (g : F)) d :=
      (orderOf_apply_gen_eq_of_orderOf (by omega) hord hg) ▸ IsPrimitiveRoot.orderOf (χ₀ (g : F))
    have hprim' : IsPrimitiveRoot (χ₀' (g : F)) d :=
      (orderOf_apply_gen_eq_of_orderOf (by omega) hχ₀'_ord hg) ▸
        IsPrimitiveRoot.orderOf (χ₀' (g : F))
    obtain ⟨a, _, ha_eq⟩ := hprim.eq_pow_of_pow_eq_one hprim'.pow_eq_one
    have ha_cop : Nat.Coprime a d := by
      have ha0 : a ≠ 0 := by
        rintro rfl; rw [pow_zero] at ha_eq
        have h1 := hprim'.eq_orderOf; rw [← ha_eq, orderOf_one] at h1; omega
      have hord_eq : orderOf ((χ₀ (g : F)) ^ a) = d := by rw [ha_eq]; exact hprim'.eq_orderOf.symm
      rw [orderOf_pow' _ ha0, ← hprim.eq_orderOf] at hord_eq
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left d a)
      rw [hord_eq] at hmul
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (by rw [Nat.gcd_comm, (Nat.mul_eq_left (by omega)).mp hmul])
    exact ⟨a, ha_cop, (MulChar.eq_iff hg _ _).mpr (by rw [MulChar.pow_apply_coe, ha_eq])⟩
  have hζp_C : IsPrimitiveRoot (ι (ζN ^ (Q - 1))) p := hζp.map_of_injective hι_inj
  have hexp_p : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p :=
    Complex.isPrimitiveRoot_exp p hp_prime.out.ne_zero
  obtain ⟨b, hb_lt, hb_eq⟩ := hexp_p.eq_pow_of_pow_eq_one hζp_C.pow_eq_one
  have hb_pos : 0 < b := by
    by_contra hb0; obtain rfl : b = 0 := by omega
    rw [pow_zero] at hb_eq
    exact absurd ((hζp_C.pow_eq_one_iff_dvd 1).mp (by rw [pow_one, ← hb_eq]))
      hp_prime.out.not_dvd_one
  have hbF_ne : (b : F) ≠ 0 := fun hb0 ↦
    absurd (Nat.le_of_dvd hb_pos ((CharP.cast_eq_zero_iff F p b).mp hb0)) hb_lt.not_ge
  have hψ'_eq : ψ' = (traceAddChar p F).mulShift (b : F) := by
    ext x
    rw [MonoidHom.coe_compAddChar, Function.comp_apply, AddChar.mulShift_apply,
      traceAddChar_apply p]
    change ι ((ζN ^ (Q - 1)) ^ (Algebra.trace (ZMod p) F x).val) = _
    rw [map_pow, ← hb_eq, ← pow_mul]
    have htr_smul : Algebra.trace (ZMod p) F ((b : F) * x) =
        (b : ZMod p) * Algebra.trace (ZMod p) F x := by
      rw [show (b : F) * x = (b : ZMod p) • x by rw [Algebra.smul_def, map_natCast],
        LinearMap.map_smul, smul_eq_mul]
    rw [htr_smul, show ((b : ZMod p) * Algebra.trace (ZMod p) F x) =
        ((((b : ZMod p) * Algebra.trace (ZMod p) F x).val : ℤ) : ZMod p) by simp,
      ZMod.stdAddChar_coe]
    have hmod : (b * (Algebra.trace (ZMod p) F x).val) ≡
        ((b : ZMod p) * Algebra.trace (ZMod p) F x).val [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]; simp
    rw [show (2 : ℂ) * Real.pi * Complex.I *
          ((((b : ZMod p) * Algebra.trace (ZMod p) F x).val : ℤ) : ℂ) / (p : ℂ) =
        (((b : ZMod p) * Algebra.trace (ZMod p) F x).val : ℂ) *
          (2 * Real.pi * Complex.I / (p : ℂ)) by push_cast; ring, Complex.exp_natCast_mul]
    exact pow_eq_pow_of_modEq hmod hexp_p.pow_eq_one
  have hgauss_C : ∀ t ∈ Finset.Ico 1 d, ι (gaussSum (ω⁻¹ ^ ((Q - 1) / d * t)) ψL ^ d) = C := by
    intro t ht; obtain ⟨ht1, htd⟩ := Finset.mem_Ico.mp ht
    have hmap : ι (gaussSum (ω⁻¹ ^ ((Q - 1) / d * t)) ψL ^ d) = gaussSum (χ₀' ^ t) ψ' ^ d := by
      rw [map_pow]; congr 1
      simp only [gaussSum, map_sum, map_mul, MonoidHom.coe_compAddChar, Function.comp_apply, ψ']
      exact Finset.sum_congr rfl fun x _ ↦ by
        congr 1; rw [← MulChar.ringHomComp_apply, MulChar.ringHomComp_pow, pow_mul]
    rw [hmap, hψ'_eq, hχ₀'_eq, ← pow_mul]
    set t' := (a * t) % d
    have ht'_pos : 0 < t' := by
      by_contra h0
      exact Nat.not_dvd_of_pos_of_lt ht1 htd
        (ha_cop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero (by omega)))
    have ht'_lt : t' < d := Nat.mod_lt _ (by omega)
    have hpow_mod : χ₀ ^ (a * t) = χ₀ ^ t' := calc
      χ₀ ^ (a * t) = (χ₀ ^ d) ^ ((a * t) / d) * χ₀ ^ t' := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ = χ₀ ^ t' := by rw [← hord, pow_orderOf_eq_one, one_pow, one_mul]
    rw [hpow_mod]
    have hshift : gaussSum (χ₀ ^ t') ((traceAddChar p F).mulShift (b : F)) =
        (χ₀ ^ t')⁻¹ (b : F) * gaussSum (χ₀ ^ t') (traceAddChar p F) := by
      simpa using gaussSum_mulShift_eq (χ₀ ^ t') (traceAddChar p F) (Units.mk0 (b : F) hbF_ne)
    rw [hshift, mul_pow]
    have hunit_d : ((χ₀ ^ t')⁻¹ (b : F)) ^ d = 1 := by
      rw [MulChar.inv_apply_eq_inv', inv_pow, ← MulChar.pow_apply' _ (by omega : d ≠ 0),
        ← pow_mul, mul_comm t' d, pow_mul, ← hord, pow_orderOf_eq_one, one_pow,
        MulChar.one_apply hbF_ne.isUnit, inv_one]
    rw [hunit_d, one_mul]; exact hconst t' (Finset.mem_Ico.mpr ⟨ht'_pos, ht'_lt⟩)
  have hexp_eq : ∀ t ∈ Finset.Ico 1 d,
      ∑ i ∈ Finset.range s, p ^ i * t % d = ∑ i ∈ Finset.range s, p ^ i * 1 % d := fun t ht ↦ by
    have hval_eq : w.intValuation (gaussSum (ω⁻¹ ^ ((Q - 1) / d * t)) ψL ^ d) =
        w.intValuation (gaussSum (ω⁻¹ ^ ((Q - 1) / d * 1)) ψL ^ d) := by
      congr 1; exact hι_inj ((hgauss_C t ht).trans
        (hgauss_C 1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).symm)
    rw [hstick t, hstick 1] at hval_eq
    have hp_ne0 : w.intValuation (p : 𝓞 L) ≠ 0 :=
      w.intValuation_ne_zero (p : 𝓞 L) (Nat.cast_ne_zero.mpr hp_prime.out.ne_zero)
    have hp_lt1 : w.intValuation (p : 𝓞 L) < 1 :=
      (w.intValuation_lt_one_iff_mem (p : 𝓞 L)).mpr
        (by simpa using (Ideal.mem_of_liesOver 𝔓 Pℤ (p : ℤ)).1 (Ideal.mem_span_singleton_self _))
    exact (pow_right_strictAnti₀ (pos_iff_ne_zero.mpr hp_ne0) hp_lt1).injective hval_eq
  have hcop_pd : Nat.Coprime p d :=
    (Nat.Prime.coprime_iff_not_dvd hp_prime.out).2 (fun hp_d ↦ hp_not_dvd (hp_d.trans hdQ))
  intro t ht
  obtain ⟨ht1, htd⟩ := Finset.mem_Ico.mp ht
  have hdt_mem : d - t ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hpair : ∀ i : ℕ, p ^ i * t % d + p ^ i * (d - t) % d = d := fun i ↦ by
    have hnot_dvd : ¬ d ∣ p ^ i * t := fun hdvd ↦
      Nat.not_dvd_of_pos_of_lt ht1 htd ((hcop_pd.pow_left i).symm.dvd_of_dvd_mul_left hdvd)
    have hmod_pos : 0 < p ^ i * t % d :=
      Nat.pos_of_ne_zero (fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0))
    have hmod_lt : p ^ i * t % d < d := Nat.mod_lt _ (by omega)
    have h1 : p ^ i * t + p ^ i * (d - t) = p ^ i * d := by
      rw [← mul_add, Nat.add_sub_cancel' htd.le]
    have hmod2 : p ^ i * (d - t) % d = d - p ^ i * t % d := by
      have hcast : ((p ^ i * (d - t) : ℕ) : ZMod d) = -((p ^ i * t : ℕ) : ZMod d) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, add_comm (p ^ i * (d - t)), h1,
          Nat.cast_mul, ZMod.natCast_self, mul_zero]
      have hz : ((p ^ i * (d - t) % d : ℕ) : ZMod d) = ((d - p ^ i * t % d : ℕ) : ZMod d) := by
        rw [ZMod.natCast_mod, hcast, Nat.cast_sub hmod_lt.le, ZMod.natCast_self, zero_sub,
          ZMod.natCast_mod]
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ d).mp hz
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
        Nat.mod_eq_of_lt (by omega : d - p ^ i * t % d < d)] at hmod
    omega
  calc 2 * ∑ i ∈ Finset.range s, p ^ i * t % d
      = (∑ i ∈ Finset.range s, p ^ i * t % d) + ∑ i ∈ Finset.range s, p ^ i * (d - t) % d := by
          rw [hexp_eq t ht, hexp_eq (d - t) hdt_mem, two_mul]
    _ = ∑ i ∈ Finset.range s, (p ^ i * t % d + p ^ i * (d - t) % d) := Finset.sum_add_distrib.symm
    _ = ∑ _ ∈ Finset.range s, d := Finset.sum_congr rfl fun i _ ↦ hpair i
    _ = s * d := by simp

private lemma sum_range_zmod_admdiag {M : Type*} [AddCommMonoid M] (f : ℕ) [NeZero f]
    (g : ZMod f → M) : (∑ i ∈ Finset.range f, g i) = ∑ x : ZMod f, g x :=
  Finset.sum_bij' (fun i _ ↦ (i : ZMod f)) (fun x _ ↦ x.val)
    (fun _ _ ↦ Finset.mem_univ _) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
    (fun x _ ↦ ZMod.natCast_zmod_val x) (fun _ _ ↦ rfl)

/-- **Deduction of `(p, r)`-admissibility from Stickelberger digit-sum constancy**:
if `0 < s`, `2 < d`, `Nat.Coprime p d`, and
`2 * ∑ i ∈ Finset.range s, (p ^ i * t % d) = s * d` for every `t ∈ Finset.Ico 1 d`, then there
exists `r : ℕ` such that `Nat.IsPAdmissible p r d`. -/
theorem exists_isPAdmissible_of_stickelberger_sum {p s d : ℕ}
    (hs : 0 < s) (hd : 2 < d) (hcop : Nat.Coprime p d)
    (hsum : ∀ t ∈ Finset.Ico 1 d, 2 * (∑ i ∈ Finset.range s, (p ^ i * t % d)) = s * d) :
    ∃ r : ℕ, Nat.IsPAdmissible p r d := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hex_pos : ∃ r₀ : ℕ, 0 < r₀ ∧ d ∣ p ^ r₀ + 1 := by
    by_contra hno
    let u_p : (ZMod d)ˣ := ZMod.unitOfCoprime p hcop
    let H : Subgroup (ZMod d)ˣ := Subgroup.zpowers u_p
    have hneg1_not : (-1 : (ZMod d)ˣ) ∉ H := by
      rintro ⟨m, hm⟩
      dsimp only at hm
      obtain ⟨r₀, hr₀_pos, hr₀_eq⟩ : ∃ r₀ : ℕ, 0 < r₀ ∧ u_p ^ r₀ = -1 := by
        have hord_pos : 0 < orderOf u_p := orderOf_pos u_p
        have hm_ge : -(m.natAbs : ℤ) ≤ m := by omega
        have hord_ge1 : (1 : ℤ) ≤ orderOf u_p := by exact_mod_cast hord_pos
        obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) * (orderOf u_p : ℤ) + m > 0 :=
          ⟨m.natAbs + 1, by push_cast; nlinarith [neg_abs_le m, abs_nonneg m]⟩
        refine ⟨((k : ℤ) * (orderOf u_p : ℤ) + m).toNat, by omega, ?_⟩
        rw [← zpow_natCast, Int.toNat_of_nonneg hk.le, zpow_add, mul_comm (k : ℤ), zpow_mul,
          zpow_natCast u_p (orderOf u_p), pow_orderOf_eq_one, one_zpow, one_mul, hm]
      have hdvd : d ∣ p ^ r₀ + 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        simpa [u_p, add_comm] using eq_neg_iff_add_eq_zero.mp (congrArg Units.val hr₀_eq)
      exact hno ⟨r₀, hr₀_pos, hdvd⟩
    let G := (ZMod d)ˣ ⧸ H
    let x_neg1 : G := QuotientGroup.mk (-1 : (ZMod d)ˣ)
    have hx_ne : x_neg1 ≠ 1 := fun h1 ↦ hneg1_not ((QuotientGroup.eq_one_iff _).mp h1)
    have hx_sq : x_neg1 ^ 2 = 1 := by
      dsimp only [x_neg1]; rw [← QuotientGroup.mk_pow, neg_one_sq, QuotientGroup.mk_one]
    have hexp_pos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    have : NeZero (Monoid.exponent G) := ⟨hexp_pos.ne'⟩
    have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp (Monoid.exponent G) hexp_pos.ne'⟩,
        rootsOfUnity.isCyclic _ _⟩
    obtain ⟨φ, hφ_ne⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx_ne
    have hφ_sq : ((φ x_neg1 : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hx_sq, map_one, Units.val_one]
    have hφ_neg1 : ((φ x_neg1 : ℂˣ) : ℂ) = -1 :=
      (sq_eq_one_iff.mp hφ_sq).resolve_left (fun h1 ↦ hφ_ne (Units.ext h1))
    let χ : DirichletCharacter ℂ d := MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' H))
    have hχ_neg1 : χ ((-1 : (ZMod d)ˣ) : ZMod d) = -1 := by
      rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply]; exact hφ_neg1
    have hχ_p : χ (u_p : ZMod d) = 1 := by
      have hmem : u_p ∈ (QuotientGroup.mk' H).ker :=
        (QuotientGroup.ker_mk' H).symm ▸ Subgroup.mem_zpowers u_p
      rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hmem, map_one,
        Units.val_one]
    set f := χ.conductor
    have hf_pos : 0 < f := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have : NeZero f := ⟨hf_pos.ne'⟩
    have hf_dvd : f ∣ d := χ.conductor_dvd_level
    let ψ := χ.primitiveCharacter
    have hψ_prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hψ_odd : ψ.Odd := by
      rw [DirichletCharacter.Odd, show (-1 : ZMod f) = ((-1 : ℤ) : ZMod f) by push_cast; rfl,
        χ.primitiveCharacter_apply_of_isCoprime isCoprime_one_left.neg_left]
      simpa using hχ_neg1
    have hψ_ne : ψ ≠ 1 := fun h1 ↦ by
      have h : ψ (-1) = -1 := hψ_odd
      rw [h1, MulChar.one_apply isUnit_one.neg] at h; norm_num at h
    have hf_gt : 1 < f := by
      by_contra hle
      have hf1 : f = 1 := by omega
      have : Subsingleton (ZMod f) := hf1 ▸ inferInstance
      exact hψ_ne (MulChar.ext fun a ↦ by rw [Subsingleton.elim (a : ZMod f) 1, map_one, map_one])
    have hcop_pf : Nat.Coprime p f := hcop.coprime_dvd_right hf_dvd
    have hψ_p : ψ (p : ZMod f) = 1 := by
      have h1 := χ.primitiveCharacter_apply_of_isCoprime (a := p)
        (Nat.isCoprime_iff_coprime.mpr hcop)
      simp only [Int.cast_natCast] at h1
      rw [h1, ← ZMod.coe_unitOfCoprime p hcop, hχ_p]
    obtain ⟨q, hq⟩ := hf_dvd
    have hq_pos : 0 < q := by
      rcases eq_or_ne q 0 with rfl | hne
      · rw [mul_zero] at hq; omega
      · exact Nat.pos_of_ne_zero hne
    have hsum_f : ∀ t ∈ Finset.Ico 1 f, 2 * (∑ i ∈ Finset.range s, (p ^ i * t % f)) = s * f := by
      intro t ht; obtain ⟨ht1, htf⟩ := Finset.mem_Ico.mp ht
      have htq_mem : t * q ∈ Finset.Ico 1 d := Finset.mem_Ico.mpr
        ⟨Nat.mul_pos ht1 hq_pos, by rw [hq]; exact Nat.mul_lt_mul_of_pos_right htf hq_pos⟩
      have h1 := hsum (t * q) htq_mem
      have hmod_eq : ∀ i : ℕ, p ^ i * (t * q) % d = (p ^ i * t % f) * q := fun i ↦ by
        rw [← mul_assoc, hq, Nat.mul_mod_mul_right]
      simp_rw [hmod_eq, ← Finset.sum_mul, ← mul_assoc] at h1
      rw [hq, ← mul_assoc] at h1
      exact Nat.eq_of_mul_eq_mul_right hq_pos h1
    have hweighted : (∑ c ∈ Finset.range f, ψ c * (c : ℂ)) = 0 := by
      have hsum_char0 : (∑ t ∈ Finset.Ico 1 f, ψ t) = 0 := by
        have htot := ψ.sum_eq_zero_of_ne_one hψ_ne
        rw [← sum_range_zmod_admdiag, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f),
          Finset.sum_range_one, Nat.cast_zero, ψ.map_zero' hf_gt.ne', zero_add] at htot
        exact htot
      have h0 : 2 * ∑ i ∈ Finset.range s, ∑ t ∈ Finset.Ico 1 f, ψ t * ((p ^ i * t % f : ℕ) : ℂ) =
          (s * f : ℂ) * ∑ t ∈ Finset.Ico 1 f, ψ t := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hc : (2 : ℂ) * ∑ i ∈ Finset.range s, ((p ^ i * t % f : ℕ) : ℂ) = (s * f : ℂ) := by
          exact_mod_cast hsum_f t ht
        rw [← Finset.mul_sum]; linear_combination ψ t * hc
      rw [hsum_char0, mul_zero] at h0
      have hinner_i : ∀ i : ℕ, (∑ t ∈ Finset.Ico 1 f, ψ t * ((p ^ i * t % f : ℕ) : ℂ)) =
          ∑ c ∈ Finset.Ico 1 f, ψ c * (c : ℂ) := fun i ↦ by
        have hcop_pi : Nat.Coprime (p ^ i) f := hcop_pf.pow_left i
        let u_pi : (ZMod f)ˣ := ZMod.unitOfCoprime (p ^ i) hcop_pi
        let inv_n : ℕ := ((u_pi⁻¹ : (ZMod f)ˣ) : ZMod f).val
        have hinv_r : (inv_n : ZMod f) * ((p ^ i : ℕ) : ZMod f) = 1 := by
          dsimp only [inv_n]
          rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (p ^ i) hcop_pi, ← Units.val_mul,
            inv_mul_cancel, Units.val_one]
        have hcop_inv : Nat.Coprime inv_n f := by
          have hu : IsUnit (inv_n : ZMod f) := ⟨u_pi⁻¹, by simp [inv_n]⟩
          exact (ZMod.isUnit_iff_coprime inv_n f).mp hu
        refine Finset.sum_bij' (fun t _ ↦ p ^ i * t % f) (fun c _ ↦ inv_n * c % f)
          (fun t ht ↦ by
            obtain ⟨ht1, htf⟩ := Finset.mem_Ico.mp ht
            exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hmod0 ↦ Nat.not_dvd_of_pos_of_lt ht1
              htf (hcop_pi.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hmod0)),
              Nat.mod_lt _ hf_pos⟩)
          (fun c hc ↦ by
            obtain ⟨hc1, hcf⟩ := Finset.mem_Ico.mp hc
            exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hmod0 ↦ Nat.not_dvd_of_pos_of_lt hc1
              hcf (hcop_inv.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hmod0)),
              Nat.mod_lt _ hf_pos⟩)
          (fun t ht ↦ by
            have htf := (Finset.mem_Ico.mp ht).2
            have hz : ((inv_n * (p ^ i * t % f) % f : ℕ) : ZMod f) = (t : ZMod f) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc,
                hinv_r, one_mul]
            have hmod := (ZMod.natCast_eq_natCast_iff _ _ f).mp hz
            rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hf_pos), Nat.mod_eq_of_lt htf] at hmod)
          (fun c hc ↦ by
            have hcf := (Finset.mem_Ico.mp hc).2
            have hz : ((p ^ i * (inv_n * c % f) % f : ℕ) : ZMod f) = (c : ZMod f) := by
              rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc,
                mul_comm ((p ^ i : ℕ) : ZMod f), hinv_r, one_mul]
            have hmod := (ZMod.natCast_eq_natCast_iff _ _ f).mp hz
            rwa [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hf_pos), Nat.mod_eq_of_lt hcf] at hmod)
          (fun t _ ↦ by
            congr 1
            rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hψ_p, one_pow,
              one_mul])
      simp_rw [hinner_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h0
      have h2s_ne : (2 : ℂ) * (s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hs.ne')
      have hico_eq : (∑ c ∈ Finset.Ico 1 f, ψ c * (c : ℂ)) = 0 :=
        mul_left_cancel₀ h2s_ne (by linear_combination h0)
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ f), Finset.sum_range_one,
        Nat.cast_zero, ψ.map_zero' hf_gt.ne', zero_mul, zero_add, hico_eq]
    have hψ_odd_inv : ψ⁻¹.Odd := by
      rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hψ_odd, inv_neg, inv_one]
    have hL0 := DirichletCharacter.LFunction_apply_one_eq_of_isPrimitive_of_odd hψ_prim.inv
      hψ_odd_inv
    rw [inv_inv, hweighted, mul_zero] at hL0
    exact DirichletCharacter.LFunction_apply_one_ne_zero (inv_ne_one.mpr hψ_ne) hL0
  exact ⟨Nat.find hex_pos, (Nat.find_spec hex_pos).1, (Nat.find_spec hex_pos).2,
    fun r' hr' hdvd ↦ Nat.find_min' hex_pos ⟨hr', hdvd⟩⟩

/-- **Oliveira's Maximal Weil Bound Characterization**:
for `Q = Fintype.card F = p ^ s` (`[CharP F p]`), `2 < d`, `d ∣ Q - 1`, `2 < k`, and
`¬ (k = 4 ∧ d = 3)`, the homogeneous diagonal equation `∑ i : Fin k, x i ^ d = 0` attains the
maximal Weil bound
`|(diagonalPointCount (fun _ ↦ 1) (fun _ ↦ d) 0 : ℝ) - Q ^ (k - 1)| =
M_k(d) * (Q - 1) * Q ^ ((k - 2) / 2)`
if and only if `Even s ∧ ∃ r : ℕ, Nat.IsPAdmissible p r d`. -/
theorem abs_diagonalPointCount_sub_eq_iff_isPAdmissible {F : Type*} [Field F] [Fintype F]
    {p s d k : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hd : 2 < d) (hdQ : d ∣ Fintype.card F - 1) (hk : 2 < k) (hkd : ¬ (k = 4 ∧ d = 3)) :
    |(MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) -
        (Fintype.card F : ℝ) ^ (k - 1)| =
      (Nat.balancedZeroSumCount d k : ℝ) * ((Fintype.card F : ℝ) - 1) *
        (Fintype.card F : ℝ) ^ (((k : ℝ) - 2) / 2) ↔
      Even s ∧ ∃ r : ℕ, Nat.IsPAdmissible p r d := by
  classical
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero p := ⟨hp_prime.out.ne_zero⟩
  set Q := Fintype.card F; have hQ_pos : 0 < Q := Fintype.card_pos
  have hQ_gt : 1 < Q := Fintype.one_lt_card
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, pow_zero] at hcard; omega
  have hgcd_d : Nat.gcd d (Q - 1) = d := Nat.gcd_eq_left hdQ
  set ψ := traceAddChar p F; have hψ_prim : ψ.IsPrimitive := isPrimitive_traceAddChar p F
  have hψ_ne : ψ ≠ 1 := traceAddChar_ne_one p F
  let Res : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 d).filter fun u ↦ d ∣ ∑ i, u i
  have hRes_card : Res.card = Nat.balancedZeroSumCount d k := by
    dsimp only [Res]; rw [Nat.balancedZeroSumCount_def]
  have hhom_res : ∀ (χ₀ : MulChar F ℂ), orderOf χ₀ = d → ∀ u ∈ Res,
      MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m) =
        (((Q : ℂ) - 1) / (Q : ℂ)) * (-1 : ℂ) ^ k * ∏ m : Fin k, (-gaussSum (χ₀ ^ u m) ψ) := by
    intro χ₀ hord u hu
    obtain ⟨hu_pi, hu_dvd⟩ := Finset.mem_filter.mp hu
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hprod1 : (∏ m : Fin (n + 2), χ₀ ^ u m) = 1 := by
      rw [Finset.prod_pow_eq_pow_sum]; obtain ⟨q, hq⟩ := hu_dvd
      rw [hq, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]
    have hlast_ne : χ₀ ^ u (Fin.last (n + 1)) ≠ 1 :=
      pow_ne_one_of_lt_orderOf
        (by have := (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu_pi (Fin.last (n + 1)))).1; omega)
        (by rw [hord]; exact (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu_pi _)).2)
    rw [MulChar.homogJacobiSum_of_prod_eq_one_sub hprod1]
    have hpg := MulChar.prod_gaussSum_of_prod_eq_one hlast_ne hprod1 hψ_ne
    have hlast_unit : (χ₀ ^ u (Fin.last (n + 1))) (-1) ≠ 0 :=
      (χ₀ ^ u (Fin.last (n + 1))).apply_ne_zero_iff.mpr isUnit_one.neg
    have hJ : MulChar.multiJacobiSum (Fin.init (fun m : Fin (n + 2) ↦ χ₀ ^ u m)) =
        (∏ m : Fin (n + 2), gaussSum (χ₀ ^ u m) ψ) /
          ((Q : ℂ) * (χ₀ ^ u (Fin.last (n + 1))) (-1)) :=
      eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr hQ_pos.ne') hlast_unit)
        (by change _ * ((Fintype.card F : ℂ) * _) = _; rw [hpg]; ring)
    have hprod_neg : (∏ m : Fin (n + 2), (-gaussSum (χ₀ ^ u m) ψ)) =
        (-1 : ℂ) ^ (n + 2) * ∏ m : Fin (n + 2), gaussSum (χ₀ ^ u m) ψ := by
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    have hQ_ne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hpow_neg1 : (-1 : ℂ) ^ (n + 2) * (-1 : ℂ) ^ (n + 2) = 1 := by
      rw [← pow_add, show (n + 2) + (n + 2) = 2 * (n + 2) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hJ, hprod_neg]
    change (χ₀ ^ u (Fin.last (n + 1))) (-1) * ((Fintype.card F : ℂ) - 1) *
      ((∏ m : Fin (n + 2), gaussSum (χ₀ ^ u m) ψ) /
        ((Q : ℂ) * (χ₀ ^ u (Fin.last (n + 1))) (-1))) = _
    dsimp only [Q] at hQ_ne ⊢; field_simp [hQ_ne, hlast_unit]
    linear_combination
      -(((Fintype.card F : ℂ) - 1) * ∏ m : Fin (n + 2), gaussSum (χ₀ ^ u m) ψ) * hpow_neg1
  have hsum_res : ∀ (χ₀ : MulChar F ℂ), orderOf χ₀ = d →
      ((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) : ℂ) -
        (Q : ℂ) ^ (k - 1) = ∑ u ∈ Res, MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m) := by
    intro χ₀ hord
    have hfib := diagonalPointCount_diagPowerSum_eq_sum_multiJacobiFiber (by omega : 0 < k)
      (by omega : 0 < d) (0 : F) (by rw [hord, hgcd_d])
    rw [hgcd_d] at hfib
    have hsub : ((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) : ℂ) -
        (Q : ℂ) ^ (k - 1) = ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico 1 d),
          MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m) := by
      rw [Complex.ofReal_natCast, hfib, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun u _ ↦ (MulChar.homogJacobiSum_def _).symm
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 d) (fun u ↦ d ∣ ∑ i, u i)]
    have h0 : (∑ u ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 d).filter
        (fun u ↦ ¬ d ∣ ∑ i, u i), MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m)) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ MulChar.homogJacobiSum_eq_zero_of_prod_ne_one <| by
        rw [Finset.prod_pow_eq_pow_sum]
        exact fun h1 ↦ (Finset.mem_filter.mp hu).2 (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    rw [h0, add_zero]
  have hrpow_id : ((Q : ℝ) - 1) / (Q : ℝ) * (Real.sqrt Q) ^ k =
      ((Q : ℝ) - 1) * (Q : ℝ) ^ (((k : ℝ) - 2) / 2) := by
    have hQr_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Q : ℝ) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul hQr_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc,
      ← Real.rpow_add hQr_pos]
    congr 2; ring
  have hQ1_norm : ‖(Q : ℂ) - 1‖ = (Q : ℝ) - 1 := by
    have h1Q : (1 : ℝ) ≤ Q := by exact_mod_cast hQ_gt.le
    rw [show (Q : ℂ) - 1 = (((Q : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  constructor
  · intro heq
    obtain ⟨χ₀, hord_gcd⟩ := exists_mulChar_orderOf_eq_gcd (F := F) (by omega : 0 < d)
    have hord : orderOf χ₀ = d := by rw [hord_gcd, hgcd_d]
    let z : (Fin k → ℕ) → ℂ := fun u ↦ MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m)
    let Cnorm : ℝ := ((Q : ℝ) - 1) * (Q : ℝ) ^ (((k : ℝ) - 2) / 2)
    have hCnorm_pos : 0 < Cnorm := by
      have : (1 : ℝ) < Q := by exact_mod_cast hQ_gt
      have : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
      positivity
    have hznorm : ∀ u ∈ Res, ‖z u‖ = Cnorm := fun u hu ↦ by
      have hu_pi := (Finset.mem_filter.mp hu).1
      dsimp only [z]
      rw [hhom_res χ₀ hord u hu, norm_mul, norm_mul, norm_div, Complex.norm_pow, norm_neg,
        norm_one, one_pow, mul_one, norm_prod, hQ1_norm, Complex.norm_natCast]
      have hprod_norm : (∏ m : Fin k, ‖-gaussSum (χ₀ ^ u m) ψ‖) = (Real.sqrt Q) ^ k := by
        have hterm : ∀ m : Fin k, ‖-gaussSum (χ₀ ^ u m) ψ‖ = Real.sqrt Q := fun m ↦ by
          rw [norm_neg]; have hm := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu_pi m)
          exact TauCeti.norm_gaussSum
            (pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; exact hm.2)) hψ_prim
        rw [Finset.prod_congr rfl (fun m _ ↦ hterm m), Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [hprod_norm]; exact hrpow_id
    have hnorm_sum : ‖∑ u ∈ Res, z u‖ = ∑ u ∈ Res, ‖z u‖ := by
      rw [← hsum_res χ₀ hord,
        show (((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) : ℂ) -
            (Q : ℂ) ^ (k - 1)) =
          (((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) -
            (Q : ℝ) ^ (k - 1) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, heq, Finset.sum_congr rfl hznorm, Finset.sum_const,
        hRes_card, nsmul_eq_mul]
      ring
    have hz_eq := eq_of_norm_sum_eq_sum_norm_of_norm_eq Res
      (Finset.card_pos.mp (hRes_card ▸ Nat.balancedZeroSumCount_pos hd hk)) z hCnorm_pos hznorm
      hnorm_sum
    have hprod_eq : ∀ u v : Fin k → ℕ, (∀ i, u i ∈ Finset.Ico 1 d) → d ∣ ∑ i, u i →
        (∀ i, v i ∈ Finset.Ico 1 d) → d ∣ ∑ i, v i →
        (∏ i : Fin k, (-gaussSum (χ₀ ^ u i) ψ)) = ∏ i : Fin k, (-gaussSum (χ₀ ^ v i) ψ) := by
      intro u v hu1 hud hv1 hvd
      have hu_mem : u ∈ Res := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hu1, hud⟩
      have hv_mem : v ∈ Res := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hv1, hvd⟩
      have h1 := hz_eq u hu_mem v hv_mem; dsimp only [z] at h1
      rw [hhom_res χ₀ hord u hu_mem, hhom_res χ₀ hord v hv_mem] at h1
      have hpref_ne : (((Q : ℂ) - 1) / (Q : ℂ)) * (-1 : ℂ) ^ k ≠ 0 :=
        mul_ne_zero (div_ne_zero (by exact_mod_cast (by omega : (Q : ℤ) - 1 ≠ 0))
          (Nat.cast_ne_zero.mpr hQ_pos.ne')) (pow_ne_zero _ (by norm_num))
      exact mul_left_cancel₀ hpref_ne h1
    obtain ⟨ζ, hζd, hgauss_eq⟩ :=
      exists_rootOfUnity_of_prod_eq_on_res hd hdQ hk hkd hord hψ_prim hprod_eq
    have hconst : ∀ j ∈ Finset.Ico 1 d,
        gaussSum (χ₀ ^ j) ψ ^ d = (-1 : ℂ) ^ d * (-gaussSum χ₀ ψ) ^ d := fun j hj ↦ by
      have hj_neg : gaussSum (χ₀ ^ j) ψ = -(-gaussSum χ₀ ψ * ζ ^ (j - 1)) := by
        linear_combination -hgauss_eq j hj
      rw [hj_neg, neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, mul_comm (j - 1) d, pow_mul,
        hζd, one_pow, mul_one]
    have hstick := stickelberger_sum_eq_of_gaussSum_pow_const hcard hd hdQ hord _ hconst
    have hcop_pd : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp_prime.out).2 fun hpd ↦
      hp_prime.out.not_dvd_one ((Nat.dvd_add_right (hpd.trans hdQ)).mp
        (by simpa [Nat.sub_add_cancel hQ_gt.le] using (hcard ▸ dvd_pow_self p hs_pos.ne' : p ∣ Q)))
    obtain ⟨r, hadm⟩ := exists_isPAdmissible_of_stickelberger_sum hs_pos hd hcop_pd hstick
    exact ⟨hadm.even_of_dvd_pow_sub_one hd (hcard ▸ hdQ), ⟨r, hadm⟩⟩
  · rintro ⟨hs_even, r, hadm⟩
    obtain ⟨χ₀, ε, hord, hεd, hgauss⟩ := gaussSum_pow_of_isPAdmissible hcard hadm hd hdQ
    set α : ℂ := (-1 : ℂ) ^ (s / (2 * r)) * (p : ℂ) ^ (s / 2)
    set Cval : ℂ := (((Q : ℂ) - 1) / (Q : ℂ)) * (-1 : ℂ) ^ k * α ^ k
    have hterm_eq : ∀ u ∈ Res, MulChar.homogJacobiSum (fun m ↦ χ₀ ^ u m) = Cval := fun u hu ↦ by
      rw [hhom_res χ₀ hord u hu]
      have hu_pi := (Finset.mem_filter.mp hu).1
      have hprod : (∏ m : Fin k, -gaussSum (χ₀ ^ u m) ψ) = α ^ k := by
        have ht : ∀ m : Fin k, -gaussSum (χ₀ ^ u m) ψ = α * ε ^ u m := fun m ↦ by
          obtain ⟨hm1, hmd⟩ := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hu_pi m)
          rw [hgauss (u m) hm1 hmd]; dsimp only [α]; ring
        rw [Finset.prod_congr rfl (fun m _ ↦ ht m), Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
        obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hu).2
        rw [hq, pow_mul, hεd, one_pow, mul_one]
      rw [hprod]
    have hsum_eq : ((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) : ℂ) -
        (Q : ℂ) ^ (k - 1) = (Res.card : ℂ) * Cval := by
      rw [hsum_res χ₀ hord, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    have hnorm_eq := congrArg norm hsum_eq
    rw [show (((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) : ℂ) -
          (Q : ℂ) ^ (k - 1)) =
        (((MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 : ℝ) -
          (Q : ℝ) ^ (k - 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
    have hα_norm : ‖α‖ = Real.sqrt Q := by
      dsimp only [α]
      rw [norm_mul, Complex.norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) ^ (s / 2) := by positivity
      rw [show ((p : ℂ) ^ (s / 2)) = (((p : ℝ) ^ (s / 2) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hp_nonneg, ← Real.sqrt_sq hp_nonneg]
      congr 1; obtain ⟨m, hm⟩ := hs_even
      exact_mod_cast (by rw [hcard, ← pow_mul, show s / 2 * 2 = s by omega] : (p ^ (s / 2)) ^ 2 = Q)
    have hC_norm : ‖Cval‖ = ((Q : ℝ) - 1) / (Q : ℝ) * (Real.sqrt Q) ^ k := by
      dsimp only [Cval]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_pow, norm_neg, norm_one, one_pow, mul_one,
        Complex.norm_pow, hα_norm, hQ1_norm, Complex.norm_natCast]
    rw [norm_mul, Complex.norm_natCast, hRes_card, hC_norm, hrpow_id, ← mul_assoc] at hnorm_eq
    exact hnorm_eq

/-! ### 2. Exceptional $(4, 3)$ Fiber Formula, Non-Permutation Criteria, and Open Conjecture -/

/-- **Exact zero-fiber count in the exceptional case `(k, d) = (4, 3)`**:
if `Fintype.card F = p ^ s` (`[CharP F p]`), `3 ∣ Fintype.card F - 1`, and
`Nat.IsPAdmissible p r 3`, then `x_0^3 + x_1^3 + x_2^3 + x_3^3 = 0` has exact point count
`Q ^ 3 + 6 * Q * (Q - 1)` over `F` (`Q = Fintype.card F`). -/
theorem diagonalPointCount_fin_four_three_zero_of_isPAdmissible {F : Type*} [Field F] [Fintype F]
    {p s r : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hdQ : 3 ∣ Fintype.card F - 1) (hadm : Nat.IsPAdmissible p r 3) :
    MulChar.diagonalPointCount (fun _ : Fin 4 ↦ (1 : F)) (fun _ ↦ 3) 0 =
      Fintype.card F ^ 3 + 6 * Fintype.card F * (Fintype.card F - 1) := by
  classical
  set Q := Fintype.card F
  have hQ_gt : 1 < Q := Fintype.one_lt_card
  have hs_even : Even s := hadm.even_of_dvd_pow_sub_one (by decide : 2 < 3) (hcard ▸ hdQ)
  let Nstar : ℕ → ℕ := fun m ↦ Nat.card {x : Fin m → F // (∀ i, x i ≠ 0) ∧ ∑ i, x i ^ 3 = 0}
  have hNstar1 : Nstar 1 = 0 := by
    dsimp only [Nstar]; rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨x, hx, hsum⟩ ↦
      hx 0 ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by simpa using hsum))⟩
  have hdecomp : MulChar.diagonalPointCount (fun _ : Fin 4 ↦ (1 : F)) (fun _ ↦ 3) 0 =
      1 + 4 * Nstar 1 + 6 * Nstar 2 + 4 * Nstar 3 + Nstar 4 := by
    let S : Finset (Fin 4 → F) := Finset.univ.filter fun x ↦ ∑ i : Fin 4, (1 : F) * x i ^ 3 = 0
    rw [MulChar.diagonalPointCount_def, Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
      (f := fun x : Fin 4 → F ↦ Finset.univ.filter (fun i ↦ x i ≠ 0))
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib_card : ∀ A : Finset (Fin 4),
        (S.filter fun x ↦ Finset.univ.filter (fun i ↦ x i ≠ 0) = A).card = Nstar A.card := by
      intro A; dsimp only [Nstar]; rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      let e : Fin A.card ≃ A := A.equivFin.symm
      refine Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦
            have hxS := (Finset.mem_filter.mp hx).1; have hxA := (Finset.mem_filter.mp hx).2
            ⟨fun j ↦ x (e j).val, fun j ↦
              (Finset.mem_filter.mp (show (e j).val ∈ Finset.univ.filter (fun i ↦ x i ≠ 0) by
                rw [hxA]; exact (e j).property)).2, by
              have hsum0 : ∑ i : Fin 4, x i ^ 3 = 0 := by simpa using (Finset.mem_filter.mp hxS).2
              rw [Equiv.sum_comp e (fun a : A ↦ x a.val ^ 3), Finset.sum_coe_sort A
                  (fun i ↦ x i ^ 3),
                ← hsum0]
              refine Finset.sum_subset (Finset.subset_univ A) fun i _ hiA ↦ ?_
              have hi0 : x i = 0 := by
                by_contra hne
                exact hiA (by rw [← hxA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
              rw [hi0, zero_pow (by decide)]⟩
          invFun := fun ⟨y, hy, hsum⟩ ↦
            ⟨fun i ↦ if hi : i ∈ A then y (A.equivFin ⟨i, hi⟩) else 0,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simp only [one_mul]
                have h1 : (∑ i : Fin 4, (if hi : i ∈ A then y (A.equivFin ⟨i, hi⟩) else 0) ^ 3) =
                    ∑ x : A, y (A.equivFin x) ^ 3 := by
                  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hiA ↦ by
                      rw [dite_eq_right hiA, zero_pow (by decide)]),
                    ← Finset.sum_coe_sort A
                      (fun i ↦ (if hi : i ∈ A then y (A.equivFin ⟨i, hi⟩) else 0) ^ 3)]
                  exact Finset.sum_congr rfl fun x _ ↦ by rw [dite_eq_left x.property]
                rw [h1, Equiv.sum_comp A.equivFin (fun j ↦ y j ^ 3)]; exact hsum⟩,
                by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                   split_ifs with hi <;> simp [hi, hy]⟩⟩
          left_inv := fun ⟨x, hx⟩ ↦ by
            ext i; dsimp only; have hxA := (Finset.mem_filter.mp hx).2
            split_ifs with hi
            · simp [e]
            · symm; by_contra hne
              exact hi (by rw [← hxA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          right_inv := fun ⟨y, _⟩ ↦ by
            ext j; dsimp only; have hjA : (e j).val ∈ A := (e j).property; simp [e, hjA] }
    rw [Finset.sum_congr rfl (fun A _ ↦ hfib_card A),
      ← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin 4) ↦ A.card)
        (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using A.card_le_univ)))]
    have hcard_fib : ∀ m ∈ Finset.range 5,
        (∑ A ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun A ↦ A.card = m),
          Nstar A.card) = Nat.choose 4 m * Nstar m := fun m _ ↦ by
      rw [Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]),
        Finset.sum_const, smul_eq_mul,
        show (Finset.univ : Finset (Finset (Fin 4))).filter (fun A ↦ A.card = m) =
          (Finset.univ : Finset (Fin 4)).powersetCard m by ext A; simp [Finset.mem_powersetCard],
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hNstar0 : Nstar 0 = 1 := by
      dsimp only [Nstar]; rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩, fun ⟨x, _⟩ ↦ by ext i; exact Fin.elim0 i⟩
    rw [Finset.sum_congr rfl hcard_fib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hNstar0, Nat.choose]; ring
  obtain ⟨q', hq'⟩ := id hdQ
  have h3q : (Q : ℤ) - 1 = 3 * (q' : ℤ) := by omega
  have hdiv1 : ((Fintype.card F : ℤ) - 1) / ((3 : ℕ) : ℤ) = (q' : ℤ) := by
    change ((Q : ℤ) - 1) / 3 = (q' : ℤ); rw [h3q, Int.mul_ediv_cancel_left _ (by omega)]
  have hdiv2 : ((Fintype.card F : ℤ) - 1) * (((3 : ℕ) : ℤ) - 1) / ((3 : ℕ) : ℤ) = 2 * (q' : ℤ) := by
    change ((Q : ℤ) - 1) * (3 - 1) / 3 = 2 * (q' : ℤ)
    rw [show ((Q : ℤ) - 1) * (3 - 1) = 3 * (2 * (q' : ℤ)) by omega,
      Int.mul_ediv_cancel_left _ (by omega)]
  set u : ℤ := (-1 : ℤ) ^ (s / (2 * r)) * (p : ℤ) ^ (s / 2)
  have hCm : ∀ m : ℕ, (Q : ℤ) * (Nstar m : ℤ) =
      ((Q : ℤ) - 1) ^ m + (q' : ℤ) * (-1 - 2 * u) ^ m + 2 * (q' : ℤ) * (-1 + u) ^ m := fun m ↦ by
    have hC := card_units_diagPowerSum_eq_zero_of_isPAdmissible hcard (le_refl 3) hdQ hadm m
    rw [hdiv1, hdiv2] at hC; convert hC using 1; dsimp only [u]; norm_num; ring
  have hu4 : u ^ 4 = (Q : ℤ) ^ 2 := by
    obtain ⟨m, hm⟩ := hs_even
    have hu_sq : ((p : ℤ) ^ (s / 2)) ^ 2 = (Q : ℤ) := by
      exact_mod_cast (by rw [← pow_mul, show s / 2 * 2 = s by omega, ← hcard] :
        (p ^ (s / 2)) ^ 2 = Q)
    have hσ_sq : ((-1 : ℤ) ^ (s / (2 * r))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    have hu2 : u ^ 2 = (Q : ℤ) := by dsimp only [u]; rw [mul_pow, hσ_sq, one_mul, hu_sq]
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Q : ℤ) ^ 2 := by rw [hu2]
  set N₀ := MulChar.diagonalPointCount (fun _ : Fin 4 ↦ (1 : F)) (fun _ ↦ 3) 0
  have hdecZ : (N₀ : ℤ) = 1 + 6 * (Nstar 2 : ℤ) + 4 * (Nstar 3 : ℤ) + (Nstar 4 : ℤ) := by
    rw [hNstar1, mul_zero, add_zero] at hdecomp; exact_mod_cast hdecomp
  have hQN₀ : (Q : ℤ) * (N₀ : ℤ) = (Q : ℤ) * ((Q : ℤ) ^ 3 + 6 * (Q : ℤ) * ((Q : ℤ) - 1)) := by
    linear_combination (Q : ℤ) * hdecZ + 6 * hCm 2 + 4 * hCm 3 + hCm 4 + 18 * (q' : ℤ) * hu4 -
      (6 * (Q : ℤ) ^ 2 + 3) * h3q
  have hN₀Z : (N₀ : ℤ) = (Q : ℤ) ^ 3 + 6 * (Q : ℤ) * ((Q : ℤ) - 1) :=
    mul_left_cancel₀ (by omega : (Q : ℤ) ≠ 0) hQN₀
  have hrhs_cast : ((Q ^ 3 + 6 * Q * (Q - 1) : ℕ) : ℤ) =
      (Q : ℤ) ^ 3 + 6 * (Q : ℤ) * ((Q : ℤ) - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ Q)]; rfl
  exact Int.ofNat.inj (hN₀Z.trans hrhs_cast.symm)

/-- **`(p, r)`-admissible non-permutation theorem (`d > 2`)**:
if `Fintype.card F = p ^ s` (`[CharP F p]`), `2 < k`, `0 < ℓ`, and
`d := Nat.gcd ℓ (Fintype.card F - 1)` satisfies `2 < d` and `Nat.IsPAdmissible p r d`, then
`MvPolynomial.diagPowerSum (Fin k) F ℓ` is not a permutation polynomial over `F`
(including the exceptional pair `(k, d) = (4, 3)`). -/
theorem not_isPermutation_diagPowerSum_of_isPAdmissible {F : Type*} [Field F] [Fintype F]
    {p s r k ℓ : ℕ} [CharP F p] (hcard : Fintype.card F = p ^ s)
    (hk : 2 < k) (hℓ : 0 < ℓ) (hd : 2 < Nat.gcd ℓ (Fintype.card F - 1))
    (hadm : Nat.IsPAdmissible p r (Nat.gcd ℓ (Fintype.card F - 1))) :
    ¬ (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation := by
  classical
  set Q := Fintype.card F; have hQ_gt : 1 < Q := Fintype.one_lt_card
  set d := Nat.gcd ℓ (Q - 1); have hdQ : d ∣ Q - 1 := Nat.gcd_dvd_right ℓ (Q - 1)
  have hs_even : Even s := hadm.even_of_dvd_pow_sub_one hd (hcard ▸ hdQ)
  intro hperm; rw [MvPolynomial.isPermutation_diagPowerSum_iff_diagonalPointCount] at hperm
  have h0 := hperm 0; rw [diagonalPointCount_diagPowerSum_eq_gcd k hℓ 0] at h0
  change MulChar.diagonalPointCount (fun _ : Fin k ↦ (1 : F)) (fun _ ↦ d) 0 = Q ^ (k - 1) at h0
  by_cases hkd : k = 4 ∧ d = 3
  · obtain ⟨rfl, hd3⟩ := hkd
    rw [hd3, diagonalPointCount_fin_four_three_zero_of_isPAdmissible hcard (hd3 ▸ hdQ)
      (hd3 ▸ hadm)] at h0
    dsimp only [Q] at h0 hQ_gt; rw [show (4 - 1 : ℕ) = 3 by rfl] at h0
    have hpos : 0 < 6 * Fintype.card F * (Fintype.card F - 1) :=
      mul_pos (mul_pos (by decide) Fintype.card_pos) (by omega)
    omega
  · have hol := (abs_diagonalPointCount_sub_eq_iff_isPAdmissible hcard hd hdQ hk hkd).mpr
      ⟨hs_even, r, hadm⟩
    rw [h0, Nat.cast_pow, sub_self, abs_zero] at hol
    have h1 : (0 : ℝ) < Nat.balancedZeroSumCount d k :=
      Nat.cast_pos.mpr (Nat.balancedZeroSumCount_pos hd hk)
    have h2 : (0 : ℝ) < (Q : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hQ_gt)
    have h3 : (0 : ℝ) < (Q : ℝ) ^ (((k : ℝ) - 2) / 2) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
    linarith [mul_pos (mul_pos h1 h2) h3]

/-- **`(p, r)`-admissible non-permutation theorem (`d > 1`)**:
combining `d = 2` and `d > 2`, if `Fintype.card F = p ^ s` (`[CharP F p]`), `2 < k`, `0 < ℓ`, and
`d := Nat.gcd ℓ (Fintype.card F - 1)` satisfies `1 < d` and `Nat.IsPAdmissible p r d`, then
`MvPolynomial.diagPowerSum (Fin k) F ℓ` is not a permutation polynomial over `F`. -/
theorem not_isPermutation_diagPowerSum_of_one_lt_gcd_of_isPAdmissible
    {F : Type*} [Field F] [Fintype F] {p s r k ℓ : ℕ} [CharP F p]
    (hcard : Fintype.card F = p ^ s) (hk : 2 < k) (hℓ : 0 < ℓ)
    (hd : 1 < Nat.gcd ℓ (Fintype.card F - 1))
    (hadm : Nat.IsPAdmissible p r (Nat.gcd ℓ (Fintype.card F - 1))) :
    ¬ (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation := by
  rcases eq_or_lt_of_le (by omega : 2 ≤ Nat.gcd ℓ (Fintype.card F - 1)) with hd2 | hd3
  · exact not_isPermutation_diagPowerSum_of_gcd_eq_two (by omega : 0 < k) hℓ hd2.symm
  · exact not_isPermutation_diagPowerSum_of_isPAdmissible hcard hk hℓ hd3 hadm

local instance instFactPrimeTwoAdmDiag : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrimeThreeAdmDiag : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local instance instFactPrimeFiveAdmDiag : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete non-vacuity witnesses for `(p, r)`-admissibility and non-permutation diagonal power
sums over `GaloisField 3 2` ($\mathbb{F}_9$, where $d = 4$ is $(3, 1)$-admissible) and `ZMod 5`
($d = 2$). -/
theorem isPAdmissible_three_one_four_and_galoisField_nine :
    Nat.IsPAdmissible 3 1 4 ∧
      ¬ (MvPolynomial.diagPowerSum (Fin 3) (GaloisField 3 2) 4).IsPermutation ∧
      ¬ (MvPolynomial.diagPowerSum (Fin 3) (ZMod 5) 2).IsPermutation := by
  have hadm : Nat.IsPAdmissible 3 1 4 := ⟨by decide, by decide, fun r' hr' _ ↦ hr'⟩
  refine ⟨hadm, ?_, not_isPermutation_diagPowerSum_of_gcd_eq_two (by decide) (by decide)
    (by rw [ZMod.card]; decide)⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
  have hgcd : Nat.gcd 4 (Fintype.card (GaloisField 3 2) - 1) = 4 := by rw [hcard]; decide
  exact not_isPermutation_diagPowerSum_of_isPAdmissible (p := 3) (s := 2) (r := 1)
    hcard (by decide) (by decide) (by rw [hgcd]; decide) (by rw [hgcd]; exact hadm)

/-- Sharpness witness for `1 < d` in the `(p, r)`-admissible non-permutation theorem:
`d = 1` is `(2, 1)`-admissible (`1 ∣ 2 ^ 1 + 1`), yet `diagPowerSum (Fin 3) (GaloisField 2 2) 1`
is a permutation polynomial over `𝔽_4`. -/
theorem isPermutation_diagPowerSum_galoisField_four_one :
    Nat.IsPAdmissible 2 1 1 ∧
      (MvPolynomial.diagPowerSum (Fin 3) (GaloisField 2 2) 1).IsPermutation := by
  refine ⟨Nat.isPAdmissible_one 2, ?_⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  exact MvPolynomial.isPermutation_diagPowerSum_of_gcd_eq_one (by decide) (Nat.gcd_one_left _)

/-- **The Diagonal Power-Sum Permutation Conjecture at a fixed finite field `F`**:
for `k, ℓ > 0`, `MvPolynomial.diagPowerSum (Fin k) F ℓ` is a permutation polynomial over `F` iff
`Nat.gcd ℓ (Fintype.card F - 1) = 1` (Oliveira 2021; Lidl–Niederreiter 1997, Chapter 7). -/
def DiagonalPowerSumPermConjectureAt (F : Type*) [Field F] [Fintype F] (k ℓ : ℕ) : Prop :=
  0 < k → 0 < ℓ →
    ((MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔ Nat.gcd ℓ (Fintype.card F - 1) = 1)

/-- Definitional unfolding of `FiniteField.DiagonalPowerSumPermConjectureAt`. -/
theorem diagonalPowerSumPermConjectureAt_def (F : Type*) [Field F] [Fintype F] (k ℓ : ℕ) :
    DiagonalPowerSumPermConjectureAt F k ℓ = (0 < k → 0 < ℓ →
      ((MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
        Nat.gcd ℓ (Fintype.card F - 1) = 1)) := rfl

/-- Characterization of `FiniteField.DiagonalPowerSumPermConjectureAt`. -/
@[grind =]
theorem diagonalPowerSumPermConjectureAt_iff {F : Type*} [Field F] [Fintype F] {k ℓ : ℕ} :
    DiagonalPowerSumPermConjectureAt F k ℓ ↔ (0 < k → 0 < ℓ →
      ((MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
        Nat.gcd ℓ (Fintype.card F - 1) = 1)) := Iff.rfl

/-- **The Diagonal Power-Sum Permutation Conjecture**:
for every finite field `F` and `k, ℓ > 0`, `MvPolynomial.diagPowerSum (Fin k) F ℓ` is a permutation
polynomial over `F` iff `Nat.gcd ℓ (Fintype.card F - 1) = 1` (Oliveira 2021; Lidl–Niederreiter 1997,
Chapter 7). Quantifying over `F : Type` yields a `Prop` transferring across all universes
(`DiagonalPowerSumPermConjecture.isPermutation_iff`). -/
def DiagonalPowerSumPermConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k ℓ : ℕ), 0 < k → 0 < ℓ →
    ((MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔ Nat.gcd ℓ (Fintype.card F - 1) = 1)

/-- Definitional unfolding of `FiniteField.DiagonalPowerSumPermConjecture`. -/
theorem diagonalPowerSumPermConjecture_def :
    DiagonalPowerSumPermConjecture = (∀ (F : Type) [Field F] [Fintype F] (k ℓ : ℕ),
      0 < k → 0 < ℓ → ((MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
        Nat.gcd ℓ (Fintype.card F - 1) = 1)) := rfl

/-- Characterization of `FiniteField.DiagonalPowerSumPermConjecture`. -/
@[grind =]
theorem diagonalPowerSumPermConjecture_iff :
    DiagonalPowerSumPermConjecture ↔ ∀ (F : Type) [Field F] [Fintype F] (k ℓ : ℕ),
      0 < k → 0 < ℓ → ((MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
        Nat.gcd ℓ (Fintype.card F - 1) = 1) := Iff.rfl

/-- Universe-polymorphic instantiation of `FiniteField.DiagonalPowerSumPermConjecture`: since every
finite field `F : Type*` is ring-isomorphic to `GaloisField p s : Type`, the conjecture transfers to
finite fields in arbitrary universes. -/
theorem DiagonalPowerSumPermConjecture.isPermutation_iff
    (hconj : DiagonalPowerSumPermConjecture) {F : Type*} [Field F] [Fintype F] {k ℓ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) :
    (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
      Nat.gcd ℓ (Fintype.card F - 1) = 1 := by
  obtain ⟨s, hp, hcardF⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  let E := GaloisField (ringChar F) (s : ℕ); let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = (ringChar F) ^ (s : ℕ) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card (ringChar F) (s : ℕ) s.ne_zero]
  let e : F ≃+* E := FiniteField.ringEquivOfCardEq (hcardF.trans hcardE.symm)
  have hfib : ∀ β : E,
      Nat.card {x : Fin k → E // (MvPolynomial.diagPowerSum (Fin k) E ℓ).eval x = β} =
        Nat.card {y : Fin k → F // (MvPolynomial.diagPowerSum (Fin k) F ℓ).eval y = e.symm β} :=
    fun β ↦ Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨fun i ↦ e.symm (x i), by
          simp only [MvPolynomial.eval_diagPowerSum] at hx ⊢
          simpa [map_sum, map_pow] using congrArg e.symm hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨fun i ↦ e (y i), by
          simp only [MvPolynomial.eval_diagPowerSum] at hy ⊢
          simpa [map_sum, map_pow, e.apply_symm_apply] using congrArg e hy⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext i; simp
        right_inv := fun ⟨y, _⟩ ↦ by ext i; simp }
  have hperm_eq : (MvPolynomial.diagPowerSum (Fin k) F ℓ).IsPermutation ↔
      (MvPolynomial.diagPowerSum (Fin k) E ℓ).IsPermutation := by
    rw [MvPolynomial.isPermutation_iff, MvPolynomial.isPermutation_iff, Nat.card_congr e.toEquiv]
    exact ⟨fun h β ↦ (hfib β).trans (h (e.symm β)), fun h α ↦ by
      have h1 := hfib (e α); rw [e.symm_apply_apply] at h1; exact h1.symm.trans (h (e α))⟩
  rw [hperm_eq, hconj E k ℓ hk hℓ, hcardF, hcardE]

end FiniteField
