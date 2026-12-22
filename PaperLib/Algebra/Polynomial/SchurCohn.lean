module

public import PaperLib.Algebra.Polynomial.RouthHurwitz
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Polynomial

/-!
# Schur--Cohn Stability Criteria for Low-Degree Real Polynomials

This module defines Schur stability `Polynomial.IsSchur` for univariate polynomials over `ℝ`
(meaning `p ≠ 0` and every complex root of `p.map (algebraMap ℝ ℂ)` lies in the open unit disk
`{z : ℂ | ‖z‖ < 1}`), constructs the Cayley/Möbius transform `Polynomial.hurwitzCayleyTransform`
mapping the open unit disk onto the open left half-plane, defines the Schur--Cohn triangular and
Hankel matrices and determinants (`Polynomial.schurCohnUpperMatrix`,
`Polynomial.schurCohnHankelMatrix`, `Polynomial.schurCohnDetPlus`, `Polynomial.schurCohnDetMinus`),
proves the explicit Schur--Cohn coefficient criteria for monic polynomials of degrees $1, 2, 3, 4$,
and connects discrete-time matrix Schur stability (`Matrix.IsSchurStable`) to the Schur stability
of characteristic polynomials.

## Main declarations

- `Polynomial.IsSchur`, `Polynomial.isSchur_iff`
- `Polynomial.hurwitzCayleyTransform`, `Polynomial.hurwitzCayleyTransform_def`,
  `Polynomial.eval_map_hurwitzCayleyTransform`, `Polynomial.eval_hurwitzCayleyTransform_one`,
  `Polynomial.coeff_hurwitzCayleyTransform_self`,
  `Polynomial.isSchur_iff_isHurwitz_hurwitzCayleyTransform`
- `Polynomial.schurCohnUpperMatrix`, `Polynomial.schurCohnUpperMatrix_def`,
  `Polynomial.schurCohnUpperMatrix_apply`, `Polynomial.schurCohnHankelMatrix`,
  `Polynomial.schurCohnHankelMatrix_def`, `Polynomial.schurCohnHankelMatrix_apply`,
  `Polynomial.schurCohnDetPlus`, `Polynomial.schurCohnDetPlus_def`,
  `Polynomial.schurCohnDetMinus`, `Polynomial.schurCohnDetMinus_def`,
  `Polynomial.schurCohnDetPlus_one`, `Polynomial.schurCohnDetMinus_one`,
  `Polynomial.schurCohnDetPlus_two`, `Polynomial.schurCohnDetMinus_two`,
  `Polynomial.schurCohnDetPlus_three`, `Polynomial.schurCohnDetMinus_three`
- `Polynomial.schurCohn_deg1_iff`, `Polynomial.schurCohn_deg2_iff`,
  `Polynomial.schurCohn_deg3_iff`, `Polynomial.schurCohn_deg4_iff`
- `Matrix.isSchurStable_iff_forall_charpoly_root_norm_lt_one`,
  `Matrix.isSchurStable_iff_isSchur_charpoly`,
  `Matrix.isSchurStable_fin3_iff_charpoly`, `Matrix.isSchurStable_fin4_iff_charpoly`

## References

* Xiaoliang Li, *Stability analysis of heterogeneous oligopoly games of increasing players with
  quadratic costs*, arXiv:2112.13844 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Schur Stability and the Cayley Transform -/

/-- A real univariate polynomial `p : ℝ[X]` is *Schur stable* if it is nonzero and every root of
its complexification `p.map (algebraMap ℝ ℂ)` lies strictly inside the open unit disk
`{z : ℂ | ‖z‖ < 1}`. -/
@[expose] def IsSchur (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1

/-- Characterization of `Polynomial.IsSchur` via nonvanishing and strict unit-disk containment of
all complex roots. -/
@[simp, grind =]
theorem isSchur_iff (p : ℝ[X]) :
    p.IsSchur ↔ p ≠ 0 ∧ ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1 :=
  Iff.rfl

/-- The degree-$n$ Hurwitz--Cayley (bilinear) transform
$Q(w) = \sum_{k=0}^n p_k (w + 1)^k (w - 1)^{n - k}$ of a real polynomial $p(z) = \sum_k p_k z^k$.
For $\deg p \le n$ and $w \neq 1$, $Q(w) = (w - 1)^n p((w + 1)/(w - 1))$, mapping the open unit
disk bijectively onto the open left half-plane. -/
@[expose] noncomputable def hurwitzCayleyTransform (n : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)

/-- Definitional unfolding of `Polynomial.hurwitzCayleyTransform`. -/
theorem hurwitzCayleyTransform_def (n : ℕ) (p : ℝ[X]) :
    hurwitzCayleyTransform n p =
      ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k) :=
  rfl

/-- Evaluation formula for the complexified Hurwitz--Cayley transform away from `w = 1`: when
`p.natDegree ≤ n` and `w ≠ 1`, `((hurwitzCayleyTransform n p).map (algebraMap ℝ ℂ)).eval w` equals
`(w - 1) ^ n * (p.map (algebraMap ℝ ℂ)).eval ((w + 1) / (w - 1))`. -/
theorem eval_map_hurwitzCayleyTransform {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {w : ℂ}
    (hw : w ≠ 1) :
    ((hurwitzCayleyTransform n p).map (algebraMap ℝ ℂ)).eval w =
      (w - 1) ^ n * (p.map (algebraMap ℝ ℂ)).eval ((w + 1) / (w - 1)) := by
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  rw [hurwitzCayleyTransform_def, Polynomial.map_sum]
  change (evalRingHom w) (∑ k ∈ Finset.range (n + 1),
      (C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)).map (algebraMap ℝ ℂ)) = _
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (evalRingHom w) ((C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)).map (algebraMap ℝ ℂ)) =
        (w - 1) ^ n * (((p.coeff k : ℝ) : ℂ) * ((w + 1) / (w - 1)) ^ k) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [coe_evalRingHom, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_sub, map_C, map_X, Polynomial.map_one, eval_mul, eval_pow, eval_add,
      eval_sub, eval_C, eval_X, eval_one, Complex.coe_algebraMap]
    have hpow : (w + 1) ^ k * (w - 1) ^ (n - k) = (w - 1) ^ n * ((w + 1) / (w - 1)) ^ k := by
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero k hw1)]
      calc (w + 1) ^ k * (w - 1) ^ (n - k) * (w - 1) ^ k
          = (w - 1) ^ k * (w - 1) ^ (n - k) * (w + 1) ^ k := by ring
        _ = (w - 1) ^ (k + (n - k)) * (w + 1) ^ k := by rw [← pow_add]
        _ = (w - 1) ^ n * (w + 1) ^ k := by rw [Nat.add_sub_of_le hk_le]
    calc ((p.coeff k : ℝ) : ℂ) * (w + 1) ^ k * (w - 1) ^ (n - k)
        = ((p.coeff k : ℝ) : ℂ) * ((w + 1) ^ k * (w - 1) ^ (n - k)) := by ring
      _ = ((p.coeff k : ℝ) : ℂ) * ((w - 1) ^ n * ((w + 1) / (w - 1)) ^ k) := by rw [hpow]
      _ = (w - 1) ^ n * (((p.coeff k : ℝ) : ℂ) * ((w + 1) / (w - 1)) ^ k) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hdeg : (p.map (algebraMap ℝ ℂ)).natDegree < n + 1 :=
    lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le hp)
  rw [eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [coeff_map]

/-- Evaluation of `hurwitzCayleyTransform n p` at `1` equals `2 ^ n * p.coeff n`. -/
theorem eval_hurwitzCayleyTransform_one (n : ℕ) (p : ℝ[X]) :
    (hurwitzCayleyTransform n p).eval 1 = (2 : ℝ) ^ n * p.coeff n := by
  rw [hurwitzCayleyTransform_def]
  change (evalRingHom 1)
    (∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)) = _
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (evalRingHom 1) (C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)) =
        if k = n then (2 : ℝ) ^ n * p.coeff n else 0 := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [coe_evalRingHom, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one,
      sub_self]
    by_cases hkn : k = n
    · subst hkn
      simp only [Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
      norm_num [mul_comm]
    · have hpos : n - k ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr (lt_of_le_of_ne hk_le hkn)
      simp [hkn, zero_pow hpos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) n]
  simp

/-- For `p.natDegree ≤ n`, the degree-$n$ coefficient of `hurwitzCayleyTransform n p` equals
`p.eval 1`. -/
theorem coeff_hurwitzCayleyTransform_self {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (hurwitzCayleyTransform n p).coeff n = p.eval 1 := by
  rw [hurwitzCayleyTransform_def]
  change (lcoeff ℝ n)
    (∑ k ∈ Finset.range (n + 1), C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)) = _
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (lcoeff ℝ n) (C (p.coeff k) * (X + 1) ^ k * (X - 1) ^ (n - k)) = p.coeff k := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hq1 : ((X + 1 : ℝ[X]) ^ k).Monic := (monic_X_add_C 1).pow k
    have hq2 : ((X - 1 : ℝ[X]) ^ (n - k)).Monic := (monic_X_sub_C 1).pow (n - k)
    have hq_monic : ((X + 1 : ℝ[X]) ^ k * (X - 1 : ℝ[X]) ^ (n - k)).Monic := hq1.mul hq2
    have hq_deg : ((X + 1 : ℝ[X]) ^ k * (X - 1 : ℝ[X]) ^ (n - k)).natDegree = n := by
      rw [hq1.natDegree_mul hq2]
      simp only [← C_1]
      rw [(monic_X_add_C 1).natDegree_pow, (monic_X_sub_C 1).natDegree_pow,
        natDegree_X_add_C, natDegree_X_sub_C]
      omega
    have hq_coeff : ((X + 1 : ℝ[X]) ^ k * (X - 1 : ℝ[X]) ^ (n - k)).coeff n = 1 := by
      have hc := hq_monic.coeff_natDegree
      rwa [hq_deg] at hc
    simp only [lcoeff_apply, mul_assoc, coeff_C_mul, hq_coeff, mul_one]
  rw [Finset.sum_congr rfl hterm, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp

private lemma mobius_ne_one {z : ℂ} (hz : z ≠ 1) : (z + 1) / (z - 1) ≠ 1 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  intro h
  rw [div_eq_one_iff_eq hz1] at h
  have : (1 : ℂ) = -1 := by linear_combination h
  norm_num at this

private lemma mobius_involutive {z : ℂ} (hz : z ≠ 1) :
    ((z + 1) / (z - 1) + 1) / ((z + 1) / (z - 1) - 1) = z := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hnum : (z + 1) / (z - 1) + 1 = (2 * z) / (z - 1) := by
    rw [div_add_one hz1]
    congr 1
    ring
  have hden : (z + 1) / (z - 1) - 1 = 2 / (z - 1) := by
    rw [div_sub_one hz1]
    congr 1
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hz1]
  ring

private lemma mobius_re_lt_zero_iff {z : ℂ} (hz : z ≠ 1) :
    ((z + 1) / (z - 1)).re < 0 ↔ ‖z‖ < 1 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hden_pos : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.mpr hz1
  have hre : ((z + 1) / (z - 1)).re = (‖z‖ ^ 2 - 1) / Complex.normSq (z - 1) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [← hns, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    ring
  rw [hre]
  constructor
  · intro hdiv
    have hnum : ‖z‖ ^ 2 - 1 < 0 :=
      ((div_neg_iff.mp hdiv).resolve_left (by rintro ⟨_, h⟩; linarith only [h, hden_pos])).1
    have hsq : ‖z‖ ^ 2 < 1 ^ 2 := by linarith only [hnum]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq
  · intro hnorm
    have hsq : ‖z‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hnorm (norm_nonneg z) (by decide)
    exact div_neg_of_neg_of_pos (by linarith only [hsq]) hden_pos

private lemma monic_eval_pos_of_no_ge_one_root {n : ℕ} {p : ℝ[X]} (hp_monic : p.Monic)
    (hp_deg : p.natDegree = n) (hno : ∀ x : ℝ, 1 ≤ x → p.eval x ≠ 0) :
    0 < p.eval 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hp1 : p = 1 := eq_one_of_monic_natDegree_zero hp_monic hp_deg
    simp [hp1]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    set S : ℝ := ∑ k ∈ Finset.range n, |p.coeff k|
    set B : ℝ := max 1 (S + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have hSB : S + 1 ≤ B := le_max_right _ _
    have htail_le : |∑ k ∈ Finset.range n, p.coeff k * B ^ k| ≤ S * B ^ (n - 1) := by
      calc |∑ k ∈ Finset.range n, p.coeff k * B ^ k|
          ≤ ∑ k ∈ Finset.range n, |p.coeff k * B ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range n, |p.coeff k| * B ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg hB_pos.le k)]
        _ ≤ ∑ k ∈ Finset.range n, |p.coeff k| * B ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hk_le) (abs_nonneg _)
        _ = S * B ^ (n - 1) := (Finset.sum_mul _ _ _).symm
    have hBn_eq : B * B ^ (n - 1) = B ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
    have htail_lt : S * B ^ (n - 1) < B ^ n := by
      rw [← hBn_eq]
      exact mul_lt_mul_of_pos_right (by linarith) (pow_pos hB_pos (n - 1))
    have hpB_pos : 0 < p.eval B := by
      rw [eval_eq_sum_range, hp_deg, Finset.sum_range_succ]
      have hlead : p.coeff n = 1 := hp_deg ▸ hp_monic.coeff_natDegree
      rw [hlead, one_mul]
      have habs := (abs_lt.mp (lt_of_le_of_lt htail_le htail_lt)).1
      linarith
    by_contra hp1_le
    push Not at hp1_le
    obtain ⟨x, hx_mem, hx_root⟩ :=
      intermediate_value_Icc hB1 p.continuousOn ⟨hp1_le, hpB_pos.le⟩
    exact hno x hx_mem.1 hx_root

/-- **Cayley--Möbius equivalence for monic real polynomials**: a monic polynomial
$p \in \mathbb{R}[X]$ of degree $n$ is Schur stable if and only if $p(1) > 0$ and its
degree-$n$ Hurwitz--Cayley transform `hurwitzCayleyTransform n p` is Hurwitz stable. -/
theorem isSchur_iff_isHurwitz_hurwitzCayleyTransform {n : ℕ} {p : ℝ[X]} (hp_monic : p.Monic)
    (hp_deg : p.natDegree = n) :
    p.IsSchur ↔ 0 < p.eval 1 ∧ PaperLib.Polynomial.IsHurwitz (hurwitzCayleyTransform n p) := by
  constructor
  · rintro ⟨-, hroots⟩
    have hno : ∀ x : ℝ, 1 ≤ x → p.eval x ≠ 0 := by
      intro x hx1 hpx
      have hroot : (p.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) := by
        rw [IsRoot.def, eval_map, ← Complex.coe_algebraMap, eval₂_hom, hpx, map_zero]
      have hnorm : ‖(x : ℂ)‖ < 1 := hroots (x : ℂ) hroot
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hnorm
      linarith
    have hp1 : 0 < p.eval 1 := monic_eval_pos_of_no_ge_one_root hp_monic hp_deg hno
    refine ⟨hp1, ?_, ?_⟩
    · intro hq0
      have hc := congr_arg (fun f : ℝ[X] ↦ f.coeff n) hq0
      rw [coeff_hurwitzCayleyTransform_self hp_deg.le, coeff_zero] at hc
      linarith
    · intro w hw
      have hw1 : w ≠ 1 := by
        rintro rfl
        rw [IsRoot.def, ← Complex.ofReal_one, eval_map, ← Complex.coe_algebraMap, eval₂_hom,
          eval_hurwitzCayleyTransform_one] at hw
        have hlead : p.coeff n = 1 := hp_deg ▸ hp_monic.coeff_natDegree
        rw [hlead, mul_one] at hw
        norm_num at hw
      rw [IsRoot.def, eval_map_hurwitzCayleyTransform hp_deg.le hw1, mul_eq_zero] at hw
      have hpz : (p.map (algebraMap ℝ ℂ)).IsRoot ((w + 1) / (w - 1)) :=
        IsRoot.def.mpr (hw.resolve_left (pow_ne_zero n (sub_ne_zero.mpr hw1)))
      have hznorm : ‖(w + 1) / (w - 1)‖ < 1 := hroots _ hpz
      have hrew := (mobius_re_lt_zero_iff (mobius_ne_one hw1)).mpr hznorm
      rwa [mobius_involutive hw1] at hrew
  · rintro ⟨hp1, -, hq_roots⟩
    refine ⟨hp_monic.ne_zero, fun z hz ↦ ?_⟩
    have hz1 : z ≠ 1 := by
      rintro rfl
      rw [IsRoot.def, ← Complex.ofReal_one, eval_map, ← Complex.coe_algebraMap, eval₂_hom,
        Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hz
      linarith
    set w : ℂ := (z + 1) / (z - 1)
    have hw1 : w ≠ 1 := mobius_ne_one hz1
    have hinv : (w + 1) / (w - 1) = z := mobius_involutive hz1
    have hw_root : ((hurwitzCayleyTransform n p).map (algebraMap ℝ ℂ)).IsRoot w := by
      rw [IsRoot.def, eval_map_hurwitzCayleyTransform hp_deg.le hw1, hinv, hz.eq_zero, mul_zero]
    exact (mobius_re_lt_zero_iff hz1).mp (hq_roots w hw_root)

/-! ### Schur--Cohn Matrices and Determinants -/

/-- The $i \times i$ upper-triangular Toeplitz matrix $U_i(p, n)$ associated with a degree-$n$
polynomial $p$, with $(r, c)$-entry $p_{n - (c - r)}$ when $r \le c$ and $c - r \le n$, and $0$
otherwise. -/
@[expose] def schurCohnUpperMatrix (p : ℝ[X]) (n i : ℕ) : Matrix (Fin i) (Fin i) ℝ :=
  Matrix.of fun r c : Fin i ↦
    if r.val ≤ c.val ∧ c.val - r.val ≤ n then p.coeff (n - (c.val - r.val)) else 0

/-- Definitional unfolding of `Polynomial.schurCohnUpperMatrix`. -/
theorem schurCohnUpperMatrix_def (p : ℝ[X]) (n i : ℕ) :
    schurCohnUpperMatrix p n i =
      Matrix.of fun r c : Fin i ↦
        if r.val ≤ c.val ∧ c.val - r.val ≤ n then p.coeff (n - (c.val - r.val)) else 0 := rfl

/-- Entrywise evaluation of `Polynomial.schurCohnUpperMatrix`. -/
@[simp]
theorem schurCohnUpperMatrix_apply (p : ℝ[X]) (n i : ℕ) (r c : Fin i) :
    schurCohnUpperMatrix p n i r c =
      if r.val ≤ c.val ∧ c.val - r.val ≤ n then p.coeff (n - (c.val - r.val)) else 0 := rfl

/-- The $i \times i$ upper-left Hankel matrix $H_i(p)$ associated with $p$, with $(r, c)$-entry
$p_{i - 1 - (r + c)}$ for $r + c \le i - 1$ and $0$ otherwise. -/
@[expose] def schurCohnHankelMatrix (p : ℝ[X]) (i : ℕ) : Matrix (Fin i) (Fin i) ℝ :=
  Matrix.of fun r c : Fin i ↦ if r.val + c.val ≤ i - 1 then p.coeff (i - 1 - (r.val + c.val)) else 0

/-- Definitional unfolding of `Polynomial.schurCohnHankelMatrix`. -/
theorem schurCohnHankelMatrix_def (p : ℝ[X]) (i : ℕ) :
    schurCohnHankelMatrix p i =
      Matrix.of fun r c : Fin i ↦
        if r.val + c.val ≤ i - 1 then p.coeff (i - 1 - (r.val + c.val)) else 0 := rfl

/-- Entrywise evaluation of `Polynomial.schurCohnHankelMatrix`. -/
@[simp]
theorem schurCohnHankelMatrix_apply (p : ℝ[X]) (i : ℕ) (r c : Fin i) :
    schurCohnHankelMatrix p i r c =
      if r.val + c.val ≤ i - 1 then p.coeff (i - 1 - (r.val + c.val)) else 0 := rfl

/-- The $i$-th plus Schur--Cohn determinant $\Delta_i^+(p) = \det(U_i(p) + H_i(p))$. -/
@[expose] def schurCohnDetPlus (p : ℝ[X]) (n i : ℕ) : ℝ :=
  (schurCohnUpperMatrix p n i + schurCohnHankelMatrix p i).det

/-- Definitional unfolding of `Polynomial.schurCohnDetPlus`. -/
theorem schurCohnDetPlus_def (p : ℝ[X]) (n i : ℕ) :
    schurCohnDetPlus p n i = (schurCohnUpperMatrix p n i + schurCohnHankelMatrix p i).det := rfl

/-- The $i$-th minus Schur--Cohn determinant $\Delta_i^-(p) = \det(U_i(p) - H_i(p))$. -/
@[expose] def schurCohnDetMinus (p : ℝ[X]) (n i : ℕ) : ℝ :=
  (schurCohnUpperMatrix p n i - schurCohnHankelMatrix p i).det

/-- Definitional unfolding of `Polynomial.schurCohnDetMinus`. -/
theorem schurCohnDetMinus_def (p : ℝ[X]) (n i : ℕ) :
    schurCohnDetMinus p n i = (schurCohnUpperMatrix p n i - schurCohnHankelMatrix p i).det := rfl

/-- Closed-form formula $\Delta_1^+(p) = 1 + p_0$ for a monic polynomial of degree $n$. -/
theorem schurCohnDetPlus_one {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    schurCohnDetPlus p n 1 = 1 + p.coeff 0 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  rw [schurCohnDetPlus_def, Matrix.det_fin_one]
  simp [hlead]

/-- Closed-form formula $\Delta_1^-(p) = 1 - p_0$ for a monic polynomial of degree $n$. -/
theorem schurCohnDetMinus_one {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    schurCohnDetMinus p n 1 = 1 - p.coeff 0 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  rw [schurCohnDetMinus_def, Matrix.det_fin_one]
  simp [hlead]

/-- Closed-form formula $\Delta_2^+(p) = -p_0^2 - p_0 p_{n-1} + p_1 + 1$ for a monic polynomial
of degree $n \ge 1$. -/
theorem schurCohnDetPlus_two {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : 1 ≤ n) :
    schurCohnDetPlus p n 2 = -(p.coeff 0) ^ 2 - p.coeff 0 * p.coeff (n - 1) + p.coeff 1 + 1 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  rw [schurCohnDetPlus_def, Matrix.det_fin_two]
  simp only [Matrix.add_apply, schurCohnUpperMatrix_apply, schurCohnHankelMatrix_apply,
    Fin.val_zero, Fin.val_one]
  norm_num [hlead, hn]
  ring

/-- Closed-form formula $\Delta_2^-(p) = -p_0^2 + p_0 p_{n-1} - p_1 + 1$ for a monic polynomial
of degree $n \ge 1$. -/
theorem schurCohnDetMinus_two {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : 1 ≤ n) :
    schurCohnDetMinus p n 2 = -(p.coeff 0) ^ 2 + p.coeff 0 * p.coeff (n - 1) - p.coeff 1 + 1 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  rw [schurCohnDetMinus_def, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, schurCohnUpperMatrix_apply, schurCohnHankelMatrix_apply,
    Fin.val_zero, Fin.val_one]
  norm_num [hlead, hn]
  ring

/-- Closed-form formula for $\Delta_3^+(p)$ on a monic polynomial of degree $n \ge 2$. -/
theorem schurCohnDetPlus_three {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : 2 ≤ n) :
    schurCohnDetPlus p n 3 =
      -(p.coeff 0) ^ 3 - (p.coeff 0) ^ 2 * p.coeff (n - 2) +
        p.coeff 0 * p.coeff 1 * p.coeff (n - 1) + p.coeff 0 * (p.coeff (n - 1)) ^ 2 -
        (p.coeff 0) ^ 2 + p.coeff 0 * p.coeff 2 - p.coeff 0 * p.coeff (n - 2) -
        (p.coeff 1) ^ 2 - p.coeff 1 * p.coeff (n - 1) + p.coeff 0 + p.coeff 2 + 1 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  have hn1 : 1 ≤ n := by omega
  rw [schurCohnDetPlus_def, Matrix.det_fin_three]
  simp only [Matrix.add_apply, schurCohnUpperMatrix_apply, schurCohnHankelMatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [hlead, hn, hn1]
  ring

/-- Closed-form formula for $\Delta_3^-(p)$ on a monic polynomial of degree $n \ge 2$. -/
theorem schurCohnDetMinus_three {n : ℕ} {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hn : 2 ≤ n) :
    schurCohnDetMinus p n 3 =
      (p.coeff 0) ^ 3 - (p.coeff 0) ^ 2 * p.coeff (n - 2) +
        p.coeff 0 * p.coeff 1 * p.coeff (n - 1) - p.coeff 0 * (p.coeff (n - 1)) ^ 2 -
        (p.coeff 0) ^ 2 + p.coeff 0 * p.coeff 2 + p.coeff 0 * p.coeff (n - 2) -
        (p.coeff 1) ^ 2 + p.coeff 1 * p.coeff (n - 1) - p.coeff 0 - p.coeff 2 + 1 := by
  have hlead : p.coeff n = 1 := hdeg ▸ hp.coeff_natDegree
  have hn1 : 1 ≤ n := by omega
  rw [schurCohnDetMinus_def, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, schurCohnUpperMatrix_apply, schurCohnHankelMatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [hlead, hn, hn1]
  ring

/-! ### Explicit Schur--Cohn Stability Criteria (Degrees 1, 2, 3, 4) -/

private lemma monic_and_natDegree_X_pow_add {d : ℕ} {q : ℝ[X]} (hq : q.natDegree < d) :
    (X ^ d + q).Monic ∧ (X ^ d + q).natDegree = d := by
  have hdeg_lt : q.degree < ((X ^ d : ℝ[X])).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hq)
  refine ⟨monic_X_pow_add (by simpa [degree_X_pow] using hdeg_lt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hq), natDegree_X_pow]

/-- **Schur--Cohn stability criterion for degree $1$**: $X + a_0$ is Schur stable if and only if
$1 + a_0 > 0$ and $1 - a_0 > 0$. -/
theorem schurCohn_deg1_iff (a₀ : ℝ) :
    (X + C a₀).IsSchur ↔ 1 + a₀ > 0 ∧ 1 - a₀ > 0 := by
  set p : ℝ[X] := X + C a₀
  have hp_monic : p.Monic := monic_X_add_C a₀
  have hp_deg : p.natDegree = 1 := natDegree_X_add_C a₀
  have hp1 : p.eval 1 = 1 + a₀ := by simp [p]
  have hq : hurwitzCayleyTransform 1 p = C (1 + a₀) * X + C (1 - a₀) := by
    rw [hurwitzCayleyTransform_def, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : p.coeff 0 = a₀ := by simp [p]
    have hc1 : p.coeff 1 = 1 := by simp [p]
    rw [hc0, hc1]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, C_1, C_add, C_sub, one_mul, mul_one]
    ring
  rw [isSchur_iff_isHurwitz_hurwitzCayleyTransform hp_monic hp_deg, hp1, hq]
  exact ⟨fun ⟨h1, hq_hur⟩ ↦ ⟨h1, (PaperLib.Polynomial.isHurwitz_linear_iff h1).mp hq_hur⟩,
    fun ⟨h1, h0⟩ ↦ ⟨h1, (PaperLib.Polynomial.isHurwitz_linear_iff h1).mpr h0⟩⟩

/-- **Schur--Cohn stability criterion for degree $2$**: $X^2 + a_1 X + a_0$ is Schur stable if and
only if $1 + a_1 + a_0 > 0$, $1 - a_1 + a_0 > 0$, $1 + a_0 > 0$, and $1 - a_0 > 0$. -/
theorem schurCohn_deg2_iff (a₁ a₀ : ℝ) :
    (X ^ 2 + C a₁ * X + C a₀).IsSchur ↔
      1 + a₁ + a₀ > 0 ∧ 1 - a₁ + a₀ > 0 ∧ 1 + a₀ > 0 ∧ 1 - a₀ > 0 := by
  set p : ℝ[X] := X ^ 2 + C a₁ * X + C a₀
  have hp_tail_deg : (C a₁ * X + C a₀).natDegree < 2 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, by simp⟩)
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hp_split : p = X ^ 2 + (C a₁ * X + C a₀) := by simp only [p]; ring
  have hp_monic : p.Monic := hp_split ▸ (monic_and_natDegree_X_pow_add hp_tail_deg).1
  have hp_deg : p.natDegree = 2 := hp_split ▸ (monic_and_natDegree_X_pow_add hp_tail_deg).2
  have hp1 : p.eval 1 = 1 + a₁ + a₀ := by simp [p]
  have hc0 : p.coeff 0 = a₀ := by simp [p]
  have hc1 : p.coeff 1 = a₁ := by simp [p]
  have hc2 : p.coeff 2 = 1 := hp_deg ▸ hp_monic.coeff_natDegree
  have hq : hurwitzCayleyTransform 2 p =
      C (1 + a₁ + a₀) * X ^ 2 + C (2 - 2 * a₀) * X + C (1 - a₁ + a₀) := by
    rw [hurwitzCayleyTransform_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [hc0, hc1, hc2]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, C_1, C_add, C_sub, C_mul, C_ofNat,
      one_mul, mul_one]
    ring
  rw [isSchur_iff_isHurwitz_hurwitzCayleyTransform hp_monic hp_deg, hp1, hq]
  constructor
  · rintro ⟨h1, hq_hur⟩
    obtain ⟨hb1, hb0⟩ := (PaperLib.Polynomial.isHurwitz_quadratic_iff h1).mp hq_hur
    exact ⟨h1, hb0, by linarith, by linarith⟩
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, (PaperLib.Polynomial.isHurwitz_quadratic_iff h1).mpr ⟨by linarith, h2⟩⟩

/-- **Schur--Cohn stability criterion for degree $3$**: $X^3 + a_2 X^2 + a_1 X + a_0$ is Schur
stable if and only if $1 + a_2 + a_1 + a_0 > 0$, $1 - a_2 + a_1 - a_0 > 0$,
$-a_0^2 - a_0 a_2 + a_1 + 1 > 0$, and $-a_0^2 + a_0 a_2 - a_1 + 1 > 0$. -/
theorem schurCohn_deg3_iff (a₂ a₁ a₀ : ℝ) :
    (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).IsSchur ↔
      1 + a₂ + a₁ + a₀ > 0 ∧
      1 - a₂ + a₁ - a₀ > 0 ∧
      -a₀ ^ 2 - a₀ * a₂ + a₁ + 1 > 0 ∧
      -a₀ ^ 2 + a₀ * a₂ - a₁ + 1 > 0 := by
  set p : ℝ[X] := X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have hp_tail_deg : (C a₂ * X ^ 2 + C a₁ * X + C a₀).natDegree < 3 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, by simp⟩)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hp_split : p = X ^ 3 + (C a₂ * X ^ 2 + C a₁ * X + C a₀) := by simp only [p]; ring
  have hp_monic : p.Monic := hp_split ▸ (monic_and_natDegree_X_pow_add hp_tail_deg).1
  have hp_deg : p.natDegree = 3 := hp_split ▸ (monic_and_natDegree_X_pow_add hp_tail_deg).2
  have hp1 : p.eval 1 = 1 + a₂ + a₁ + a₀ := by simp [p]
  have hc0 : p.coeff 0 = a₀ := by simp [p]
  have hc1 : p.coeff 1 = a₁ := by simp [p]
  have hc2 : p.coeff 2 = a₂ := by simp [p]
  have hc3 : p.coeff 3 = 1 := hp_deg ▸ hp_monic.coeff_natDegree
  set b₃ : ℝ := 1 + a₂ + a₁ + a₀
  set b₂ : ℝ := 3 + a₂ - a₁ - 3 * a₀
  set b₁ : ℝ := 3 - a₂ - a₁ + 3 * a₀
  set b₀ : ℝ := 1 - a₂ + a₁ - a₀
  have hq : hurwitzCayleyTransform 3 p = C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ := by
    rw [hurwitzCayleyTransform_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [hc0, hc1, hc2, hc3]
    simp only [b₃, b₂, b₁, b₀, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, C_1, C_add, C_sub,
      C_mul, C_ofNat, one_mul, mul_one]
    ring
  rw [isSchur_iff_isHurwitz_hurwitzCayleyTransform hp_monic hp_deg, hp1, hq]
  set dp : ℝ := -a₀ ^ 2 - a₀ * a₂ + a₁ + 1
  set dm : ℝ := -a₀ ^ 2 + a₀ * a₂ - a₁ + 1
  have hid_rh : b₁ * b₂ - b₀ * b₃ = 8 * dm := by dsimp [b₃, b₂, b₁, b₀, dm]; ring
  have hid_dp : 2 * dp = (1 - a₀) * b₃ + (1 + a₀) * b₀ := by dsimp [b₃, b₀, dp]; ring
  have hid_b1 : (1 - a₀) * b₁ = 2 * dm + (1 + a₀) * b₀ := by dsimp [b₁, b₀, dm]; ring
  have hid_b2 : (1 + a₀) * b₂ = 2 * dm + (1 - a₀) * b₃ := by dsimp [b₂, b₃, dm]; ring
  have hid_s1 : b₁ + b₃ = 4 * (1 + a₀) := by dsimp [b₁, b₃]; ring
  have hid_s2 : b₂ + b₀ = 4 * (1 - a₀) := by dsimp [b₂, b₀]; ring
  have hid_sum : dp + dm = 2 * ((1 - a₀) * (1 + a₀)) := by dsimp [dp, dm]; ring
  constructor
  · rintro ⟨hb3, hq_hur⟩
    obtain ⟨hb2, hb1, hb0, hrh⟩ := (PaperLib.Polynomial.isHurwitz_cubic_iff hb3).mp hq_hur
    have hp1a : 0 < 1 + a₀ := by linarith only [hid_s1, hb1, hb3]
    have hm1a : 0 < 1 - a₀ := by linarith only [hid_s2, hb2, hb0]
    have hdm : 0 < dm := by linarith only [hid_rh, hrh]
    have hdp : 0 < dp := by nlinarith [hid_dp, hm1a, hp1a, hb3, hb0]
    exact ⟨hb3, hb0, hdp, hdm⟩
  · rintro ⟨hb3, hb0, hdp, hdm⟩
    have ha0_sq : a₀ ^ 2 < 1 := by
      have hprod : 0 < (1 - a₀) * (1 + a₀) := by linarith only [hid_sum, hdp, hdm]
      nlinarith only [hprod]
    have hp1a : 0 < 1 + a₀ := by nlinarith only [ha0_sq]
    have hm1a : 0 < 1 - a₀ := by nlinarith only [ha0_sq]
    have hb1 : 0 < b₁ := by nlinarith [hid_b1, hm1a, hp1a, hdm, hb0]
    have hb2 : 0 < b₂ := by nlinarith [hid_b2, hm1a, hp1a, hdm, hb3]
    have hrh : b₀ * b₃ < b₁ * b₂ := by linarith only [hid_rh, hdm]
    exact ⟨hb3, (PaperLib.Polynomial.isHurwitz_cubic_iff hb3).mpr ⟨hb2, hb1, hb0, hrh⟩⟩

/-- **Schur--Cohn stability criterion for degree $4$**: $X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$ is
Schur stable if and only if $p(1) > 0$, $p(-1) > 0$, $\Delta_3^+(p) > 0$, $\Delta_3^-(p) > 0$,
$1 + a_0 > 0$, and $1 - a_0 > 0$. -/
theorem schurCohn_deg4_iff (a₃ a₂ a₁ a₀ : ℝ) :
    (X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).IsSchur ↔
      1 + a₃ + a₂ + a₁ + a₀ > 0 ∧
      1 - a₃ + a₂ - a₁ + a₀ > 0 ∧
      -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
        a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1 > 0 ∧
      a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
        a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1 > 0 ∧
      1 + a₀ > 0 ∧
      1 - a₀ > 0 := by
  set p : ℝ[X] := X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀
  have hp_tail_deg : (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀).natDegree < 4 := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, by simp⟩)
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
    · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt_iff.mpr ⟨?_, ?_⟩)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hp_split : p = X ^ 4 + (C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) := by
    simp only [p]; ring
  have hp_monic : p.Monic := hp_split ▸ (monic_and_natDegree_X_pow_add hp_tail_deg).1
  have hp_deg : p.natDegree = 4 := hp_split ▸ (monic_and_natDegree_X_pow_add hp_tail_deg).2
  have hp1 : p.eval 1 = 1 + a₃ + a₂ + a₁ + a₀ := by simp [p]
  have hc0 : p.coeff 0 = a₀ := by simp [p]
  have hc1 : p.coeff 1 = a₁ := by simp [p]
  have hc2 : p.coeff 2 = a₂ := by simp [p]
  have hc3 : p.coeff 3 = a₃ := by simp [p]
  have hc4 : p.coeff 4 = 1 := hp_deg ▸ hp_monic.coeff_natDegree
  set b₄ : ℝ := 1 + a₃ + a₂ + a₁ + a₀
  set b₃ : ℝ := 4 + 2 * a₃ - 2 * a₁ - 4 * a₀
  set b₂ : ℝ := 6 - 2 * a₂ + 6 * a₀
  set b₁ : ℝ := 4 - 2 * a₃ + 2 * a₁ - 4 * a₀
  set b₀ : ℝ := 1 - a₃ + a₂ - a₁ + a₀
  have hq : hurwitzCayleyTransform 4 p =
      C b₄ * X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ := by
    rw [hurwitzCayleyTransform_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hc0, hc1, hc2, hc3, hc4]
    simp only [b₄, b₃, b₂, b₁, b₀, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, C_1, C_add,
      C_sub, C_mul, C_ofNat, one_mul, mul_one]
    ring
  rw [isSchur_iff_isHurwitz_hurwitzCayleyTransform hp_monic hp_deg, hp1, hq]
  set dp : ℝ :=
    -a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ + a₀ * a₃ ^ 2 -
      a₀ ^ 2 - a₁ ^ 2 - a₁ * a₃ + a₀ + a₂ + 1
  set dm : ℝ :=
    a₀ ^ 3 - a₀ ^ 2 * a₂ + a₀ * a₁ * a₃ - a₀ * a₃ ^ 2 -
      a₀ ^ 2 + 2 * a₀ * a₂ - a₁ ^ 2 + a₁ * a₃ - a₀ - a₂ + 1
  have hid_dm : 64 * dm = b₃ * b₂ * b₁ - (b₄ * b₁ ^ 2 + b₃ ^ 2 * b₀) := by
    dsimp [b₄, b₃, b₂, b₁, b₀, dm]; ring
  have hid_dp_fac :
      64 * dp = b₀ * (b₁ * b₂ - b₀ * b₃) + b₄ * (b₂ * b₃ - b₄ * b₁) + 3 * b₄ * b₀ * (b₁ + b₃) := by
    dsimp [b₄, b₃, b₂, b₁, b₀, dp]; ring
  have hid_dp_sq :
      64 * dp = (b₄ + b₂ + b₀) * (b₁ * b₀ + b₄ * b₃) - (b₄ - b₀) ^ 2 * (b₃ + b₁) := by
    dsimp [b₄, b₃, b₂, b₁, b₀, dp]; ring
  have hid_s1 : b₃ + b₁ = 8 * (1 - a₀) := by dsimp [b₃, b₁]; ring
  have hid_s2 : b₄ + b₂ + b₀ = 8 * (1 + a₀) := by dsimp [b₄, b₂, b₀]; ring
  constructor
  · rintro ⟨hb4, hq_hur⟩
    obtain ⟨hb3, hb2, hb1, hb0, hrh1, hrh2⟩ :=
      (PaperLib.Polynomial.isHurwitz_quartic_iff hb4).mp hq_hur
    have hdm : 0 < dm := by linarith only [hid_dm, hrh2]
    have hterm2 : 0 < b₂ * b₃ - b₄ * b₁ := by
      have hmul : 0 < b₁ * (b₂ * b₃ - b₄ * b₁) := by
        have hlin : b₁ * (b₂ * b₃ - b₄ * b₁) = 64 * dm + b₃ ^ 2 * b₀ := by linarith only [hid_dm]
        linarith only [hlin, hdm, mul_nonneg (sq_nonneg b₃) hb0.le]
      exact (mul_pos_iff_of_pos_left hb1).mp hmul
    have hdp : 0 < dp := by
      have h1 : 0 < b₀ * (b₁ * b₂ - b₀ * b₃) := mul_pos hb0 (sub_pos.mpr hrh1)
      have h2 : 0 < b₄ * (b₂ * b₃ - b₄ * b₁) := mul_pos hb4 hterm2
      have h3 : 0 < 3 * b₄ * b₀ * (b₁ + b₃) := by positivity
      linarith only [hid_dp_fac, h1, h2, h3]
    exact ⟨hb4, hb0, hdp, hdm, by linarith only [hid_s2, hb4, hb2, hb0],
      by linarith only [hid_s1, hb3, hb1]⟩
  · rintro ⟨hb4, hb0, hdp, hdm, hp1a, hm1a⟩
    have hs1 : 0 < b₃ + b₁ := by linarith only [hid_s1, hm1a]
    have hs2 : 0 < b₄ + b₂ + b₀ := by linarith only [hid_s2, hp1a]
    have hprod_pos : 0 < b₃ * b₂ * b₁ := by
      have hsq1 : 0 ≤ b₄ * b₁ ^ 2 := mul_nonneg hb4.le (sq_nonneg b₁)
      have hsq2 : 0 ≤ b₃ ^ 2 * b₀ := mul_nonneg (sq_nonneg b₃) hb0.le
      linarith only [hid_dm, hdm, hsq1, hsq2]
    have hcross_pos : 0 < b₁ * b₀ + b₄ * b₃ := by
      have hsq : 0 ≤ (b₄ - b₀) ^ 2 * (b₃ + b₁) := mul_nonneg (sq_nonneg _) hs1.le
      have hmul : 0 < (b₄ + b₂ + b₀) * (b₁ * b₀ + b₄ * b₃) := by
        linarith only [hid_dp_sq, hdp, hsq]
      exact (mul_pos_iff_of_pos_left hs2).mp hmul
    have hb3b1_pos : 0 < b₃ * b₁ := by
      by_contra hb3b1_le
      push Not at hb3b1_le
      have hid_comb :
          (-b₃ * b₁) * (64 * dp) + (b₁ * b₀ + b₄ * b₃) * (64 * dm) =
            -b₄ * b₀ * (b₃ + b₁) ^ 3 := by
        dsimp [b₄, b₃, b₂, b₁, b₀, dp, dm]; ring
      have ht1 : 0 ≤ (-b₃ * b₁) * (64 * dp) :=
        mul_nonneg (by linarith only [hb3b1_le]) (by linarith only [hdp])
      have ht2 : 0 < (b₁ * b₀ + b₄ * b₃) * (64 * dm) :=
        mul_pos hcross_pos (by linarith only [hdm])
      have hrhs : -b₄ * b₀ * (b₃ + b₁) ^ 3 < 0 := by
        have hpos : 0 < b₄ * b₀ * (b₃ + b₁) ^ 3 := mul_pos (mul_pos hb4 hb0) (pow_pos hs1 3)
        linarith only [hpos]
      linarith only [hid_comb, ht1, ht2, hrhs]
    obtain ⟨hb3, hb1⟩ : 0 < b₃ ∧ 0 < b₁ := by
      rcases mul_pos_iff.mp hb3b1_pos with h | ⟨hb3_neg, hb1_neg⟩
      · exact h
      · exfalso; linarith only [hs1, hb3_neg, hb1_neg]
    have hb2_pos : 0 < b₂ := by
      have hrearr : (b₃ * b₁) * b₂ = b₃ * b₂ * b₁ := by ring
      rw [← hrearr] at hprod_pos
      exact (mul_pos_iff_of_pos_left hb3b1_pos).mp hprod_pos
    have hrh1 : b₀ * b₃ < b₁ * b₂ := by
      have hlin : b₃ * (b₁ * b₂ - b₀ * b₃) = 64 * dm + b₄ * b₁ ^ 2 := by linarith only [hid_dm]
      have hpos2 : 0 ≤ b₄ * b₁ ^ 2 := mul_nonneg hb4.le (sq_nonneg b₁)
      have hmul : 0 < b₃ * (b₁ * b₂ - b₀ * b₃) := by linarith only [hlin, hdm, hpos2]
      have hsub : 0 < b₁ * b₂ - b₀ * b₃ := (mul_pos_iff_of_pos_left hb3).mp hmul
      linarith only [hsub]
    have hrh2 : b₄ * b₁ ^ 2 + b₃ ^ 2 * b₀ < b₃ * b₂ * b₁ := by linarith only [hid_dm, hdm]
    exact ⟨hb4,
      (PaperLib.Polynomial.isHurwitz_quartic_iff hb4).mpr ⟨hb3, hb2_pos, hb1, hb0, hrh1, hrh2⟩⟩

end Polynomial

/-! ### Matrix Schur Stability via Characteristic Polynomials -/

namespace Matrix

/-- A real `n × n` matrix is Schur stable if and only if every complex root of its characteristic
polynomial has modulus strictly less than `1`. -/
theorem isSchurStable_iff_forall_charpoly_root_norm_lt_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsSchurStable ↔
      ∀ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1 := by
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  refine ⟨fun h z hz ↦ h z ?_, fun h z hz ↦ h z ?_⟩
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
    exact hz
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hz
    exact hz

/-- A real `n × n` matrix is Schur stable if and only if its characteristic polynomial is Schur
stable (`Polynomial.IsSchur`). -/
theorem isSchurStable_iff_isSchur_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsSchurStable ↔ M.charpoly.IsSchur := by
  rw [isSchurStable_iff_forall_charpoly_root_norm_lt_one, Polynomial.isSchur_iff]
  exact ⟨fun h ↦ ⟨M.charpoly_monic.ne_zero, h⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma charpoly_fin3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      Polynomial.X ^ 3 + Polynomial.C (M.charpoly.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (M.charpoly.coeff 1) * Polynomial.X + Polynomial.C (M.charpoly.coeff 0) := by
  have hd : M.charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp
  have hdeg : M.charpoly.natDegree < 4 := by omega
  have hc3 : M.charpoly.coeff 3 = 1 := by
    have h := M.charpoly_monic.coeff_natDegree
    rwa [hd] at h
  conv_lhs =>
    rw [Polynomial.as_sum_range' M.charpoly 4 hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, hc3, Polynomial.C_1, pow_zero, pow_one, mul_one,
    one_mul]
  ring

private lemma charpoly_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.charpoly =
      Polynomial.X ^ 4 + Polynomial.C (M.charpoly.coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C (M.charpoly.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (M.charpoly.coeff 1) * Polynomial.X + Polynomial.C (M.charpoly.coeff 0) := by
  have hd : M.charpoly.natDegree = 4 := by
    rw [Matrix.charpoly_natDegree_eq_dim]
    simp
  have hdeg : M.charpoly.natDegree < 5 := by omega
  have hc4 : M.charpoly.coeff 4 = 1 := by
    have h := M.charpoly_monic.coeff_natDegree
    rwa [hd] at h
  conv_lhs =>
    rw [Polynomial.as_sum_range' M.charpoly 5 hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, hc4, Polynomial.C_1, pow_zero, pow_one, mul_one,
    one_mul]
  ring

/-- **Explicit Schur--Cohn stability criterion for $3 \times 3$ real matrices** in terms of the
coefficients of the characteristic polynomial $X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem isSchurStable_fin3_iff_charpoly (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.IsSchurStable ↔
      1 + M.charpoly.coeff 2 + M.charpoly.coeff 1 + M.charpoly.coeff 0 > 0 ∧
      1 - M.charpoly.coeff 2 + M.charpoly.coeff 1 - M.charpoly.coeff 0 > 0 ∧
      -(M.charpoly.coeff 0) ^ 2 - M.charpoly.coeff 0 * M.charpoly.coeff 2 +
        M.charpoly.coeff 1 + 1 > 0 ∧
      -(M.charpoly.coeff 0) ^ 2 + M.charpoly.coeff 0 * M.charpoly.coeff 2 -
        M.charpoly.coeff 1 + 1 > 0 := by
  rw [isSchurStable_iff_isSchur_charpoly]
  conv_lhs => rw [charpoly_fin3_eq M]
  exact Polynomial.schurCohn_deg3_iff _ _ _

/-- **Explicit Schur--Cohn stability criterion for $4 \times 4$ real matrices** in terms of the
coefficients of the characteristic polynomial $X^4 + a_3 X^3 + a_2 X^2 + a_1 X + a_0$. -/
theorem isSchurStable_fin4_iff_charpoly (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.IsSchurStable ↔
      1 + M.charpoly.coeff 3 + M.charpoly.coeff 2 + M.charpoly.coeff 1 + M.charpoly.coeff 0 > 0 ∧
      1 - M.charpoly.coeff 3 + M.charpoly.coeff 2 - M.charpoly.coeff 1 + M.charpoly.coeff 0 > 0 ∧
      -(M.charpoly.coeff 0) ^ 3 - (M.charpoly.coeff 0) ^ 2 * M.charpoly.coeff 2 +
        M.charpoly.coeff 0 * M.charpoly.coeff 1 * M.charpoly.coeff 3 +
        M.charpoly.coeff 0 * (M.charpoly.coeff 3) ^ 2 - (M.charpoly.coeff 0) ^ 2 -
        (M.charpoly.coeff 1) ^ 2 - M.charpoly.coeff 1 * M.charpoly.coeff 3 +
        M.charpoly.coeff 0 + M.charpoly.coeff 2 + 1 > 0 ∧
      (M.charpoly.coeff 0) ^ 3 - (M.charpoly.coeff 0) ^ 2 * M.charpoly.coeff 2 +
        M.charpoly.coeff 0 * M.charpoly.coeff 1 * M.charpoly.coeff 3 -
        M.charpoly.coeff 0 * (M.charpoly.coeff 3) ^ 2 - (M.charpoly.coeff 0) ^ 2 +
        2 * M.charpoly.coeff 0 * M.charpoly.coeff 2 - (M.charpoly.coeff 1) ^ 2 +
        M.charpoly.coeff 1 * M.charpoly.coeff 3 - M.charpoly.coeff 0 - M.charpoly.coeff 2 + 1 > 0 ∧
      1 + M.charpoly.coeff 0 > 0 ∧
      1 - M.charpoly.coeff 0 > 0 := by
  rw [isSchurStable_iff_isSchur_charpoly]
  conv_lhs => rw [charpoly_fin4_eq M]
  exact Polynomial.schurCohn_deg4_iff _ _ _ _

end Matrix
