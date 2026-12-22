module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Convolution

import PaperLib.NumberTheory.SelbergDelange.ConvolutionTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Bateman–Grosswald Power-Log Convolution Transfer

This module formalizes Lemma 1 of P. T. Bateman and E. Grosswald, "On a theorem of Erdős and
Szekeres", *Illinois J. Math.* **2** (1958), 88–98: when $\sum_{1 \le n \le x} a(n) =
\sum_{i \in \iota} \alpha_i x^{\lambda_i} + O(x^{\lambda_{\mathrm{err}}} (\log(x + 1))^\mu)$
($\lambda_{\mathrm{err}}, \mu \ge 0$) and $\sum_{1 \le n \le x} \lVert b(n) \rVert = O(x^\nu)$
($\nu \ge 0$), the Dirichlet convolution $a * b$ inherits every main-term power with
$\mathrm{Re}(\lambda_i) > \nu$ multiplied by $L(b, \lambda_i)$ up to an error
$O\bigl(x^{\max(\lambda_{\mathrm{err}}, \nu)} (\log(x + 1))^{\mu'}\bigr)$.

## Main declarations

- `ArithmeticFunction.batemanGrosswaldCoeff`, `ArithmeticFunction.batemanGrosswaldLogExp`,
  `ArithmeticFunction.batemanGrosswaldLogExp_nonneg`
- `LSeriesSummable_of_sum_Icc_norm_isBigO`,
  `LSeries.summable_norm_mul_rpow_neg_of_sum_Icc_norm_isBigO`,
  `LSeries.abscissaOfAbsConv_le_of_sum_Icc_norm_isBigO`
- `ArithmeticFunction.isBigO_sum_Icc_mul_sub_batemanGrosswald`
- `LSeries.eq_convolution_of_LSeries_mul`,
  `LSeries.isBigO_sum_Icc_sub_batemanGrosswald_of_LSeries_mul`
- `ArithmeticFunction.isBigO_sum_Icc_zeta_mul_zeta`,
  `ArithmeticFunction.not_isBigO_sum_Icc_zeta_mul_zeta_id`,
  `ArithmeticFunction.batemanGrosswaldCoeff_smul_one`,
  `ArithmeticFunction.isBigO_sum_Icc_zeta_mul_smul_one_sub`,
  `ArithmeticFunction.batemanGrosswaldCoeff_zeta_two`,
  `ArithmeticFunction.batemanGrosswaldCoeff_zeta_two_ne_zero`,
  `ArithmeticFunction.isBigO_sum_Icc_sigma_one_sub`

## References

* Michiel Horikx, Marta Pieropan, *On $m$-fullness in number fields*, arXiv:2610.12543 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction LSeries.notation Topology

/-! ### 1. Bateman–Grosswald Leading Coefficient and Logarithmic Error Exponent -/

namespace ArithmeticFunction

/-- The Bateman–Grosswald leading coefficient $\gamma_b(\nu, \alpha_i, \lambda_i)$: equals
$\alpha_i L(b, \lambda_i)$ when $\nu < \mathrm{Re}(\lambda_i)$ and $0$ otherwise. -/
noncomputable def batemanGrosswaldCoeff (b : ℕ → ℂ) (ν : ℝ) (αᵢ lamᵢ : ℂ) : ℂ :=
  if ν < lamᵢ.re then αᵢ * LSeries b lamᵢ else 0

/-- Definitional unfolding of `ArithmeticFunction.batemanGrosswaldCoeff`. -/
theorem batemanGrosswaldCoeff_def (b : ℕ → ℂ) (ν : ℝ) (αᵢ lamᵢ : ℂ) :
    batemanGrosswaldCoeff b ν αᵢ lamᵢ = if ν < lamᵢ.re then αᵢ * LSeries b lamᵢ else 0 := rfl

@[simp, grind =] theorem batemanGrosswaldCoeff_of_lt (b : ℕ → ℂ) {ν : ℝ} (αᵢ : ℂ) {lamᵢ : ℂ}
    (h : ν < lamᵢ.re) : batemanGrosswaldCoeff b ν αᵢ lamᵢ = αᵢ * LSeries b lamᵢ := ite_eq_left h

@[simp, grind =] theorem batemanGrosswaldCoeff_of_le (b : ℕ → ℂ) {ν : ℝ} (αᵢ : ℂ) {lamᵢ : ℂ}
    (h : lamᵢ.re ≤ ν) : batemanGrosswaldCoeff b ν αᵢ lamᵢ = 0 := ite_eq_right (not_lt.mpr h)

@[simp] theorem batemanGrosswaldCoeff_zero_left (b : ℕ → ℂ) (ν : ℝ) (lamᵢ : ℂ) :
    batemanGrosswaldCoeff b ν 0 lamᵢ = 0 := by simp [batemanGrosswaldCoeff_def]

/-- `batemanGrosswaldCoeff` depends on `b` only at nonzero indices. -/
theorem batemanGrosswaldCoeff_congr {b b' : ℕ → ℂ} (h : ∀ {n : ℕ}, n ≠ 0 → b n = b' n)
    (ν : ℝ) (αᵢ lamᵢ : ℂ) :
    batemanGrosswaldCoeff b ν αᵢ lamᵢ = batemanGrosswaldCoeff b' ν αᵢ lamᵢ := by
  simp [batemanGrosswaldCoeff_def, LSeries_congr h]

/-- The Bateman–Grosswald logarithmic error exponent $\mu'(\lambda, \lambda_{\mathrm{err}}, \mu,
\nu)$: equals $\mu$ if $\nu < \lambda_{\mathrm{err}}$, $\mu + 1$ if $\lambda_{\mathrm{err}} = \nu$,
$1$ if $\lambda_{\mathrm{err}} < \nu$ and $\mathrm{Re}(\lambda_i) = \nu$ for some $i \in \iota$,
and $0$ otherwise. -/
noncomputable def batemanGrosswaldLogExp {ι : Type*} [Fintype ι] (lam : ι → ℂ)
    (lamErr μ ν : ℝ) : ℝ :=
  if ν < lamErr then μ else if lamErr = ν then μ + 1 else if ∃ i : ι, (lam i).re = ν then 1 else 0

/-- Definitional unfolding of `ArithmeticFunction.batemanGrosswaldLogExp`. -/
theorem batemanGrosswaldLogExp_def {ι : Type*} [Fintype ι] (lam : ι → ℂ) (lamErr μ ν : ℝ) :
    batemanGrosswaldLogExp lam lamErr μ ν = if ν < lamErr then μ else if lamErr = ν then μ + 1
      else if ∃ i : ι, (lam i).re = ν then 1 else 0 := rfl

@[simp, grind =] theorem batemanGrosswaldLogExp_of_gt {ι : Type*} [Fintype ι] (lam : ι → ℂ)
    {lamErr : ℝ} (μ : ℝ) {ν : ℝ} (h : ν < lamErr) :
    batemanGrosswaldLogExp lam lamErr μ ν = μ := ite_eq_left h

@[simp, grind =] theorem batemanGrosswaldLogExp_of_eq {ι : Type*} [Fintype ι] (lam : ι → ℂ)
    {lamErr : ℝ} (μ : ℝ) {ν : ℝ} (h : lamErr = ν) :
    batemanGrosswaldLogExp lam lamErr μ ν = μ + 1 := by
  rw [batemanGrosswaldLogExp_def, ite_eq_right (by linarith), ite_eq_left h]

@[simp, grind =] theorem batemanGrosswaldLogExp_of_lt_of_exists {ι : Type*} [Fintype ι]
    {lam : ι → ℂ} {lamErr : ℝ} (μ : ℝ) {ν : ℝ} (h : lamErr < ν) (hex : ∃ i : ι, (lam i).re = ν) :
    batemanGrosswaldLogExp lam lamErr μ ν = 1 := by
  rw [batemanGrosswaldLogExp_def, ite_eq_right (by linarith), ite_eq_right h.ne, ite_eq_left hex]

@[simp, grind =] theorem batemanGrosswaldLogExp_of_lt_of_forall_ne {ι : Type*} [Fintype ι]
    {lam : ι → ℂ} {lamErr : ℝ} (μ : ℝ) {ν : ℝ} (h : lamErr < ν) (hne : ∀ i : ι, (lam i).re ≠ ν) :
    batemanGrosswaldLogExp lam lamErr μ ν = 0 := by
  rw [batemanGrosswaldLogExp_def, ite_eq_right (by linarith), ite_eq_right h.ne, ite_eq_right]
  push Not; exact hne

/-- When $0 \le \mu$, `batemanGrosswaldLogExp lam lamErr μ ν` is nonnegative in all four regimes. -/
theorem batemanGrosswaldLogExp_nonneg {ι : Type*} [Fintype ι] (lam : ι → ℂ) (lamErr : ℝ) {μ : ℝ}
    (ν : ℝ) (hμ : 0 ≤ μ) : 0 ≤ batemanGrosswaldLogExp lam lamErr μ ν := by
  rw [batemanGrosswaldLogExp_def]; split_ifs <;> linarith

end ArithmeticFunction

/-! ### 2. Convergence Guard for `LSeries` from Real Summatory Bounds -/

/-- If $\sum_{1 \le n \le x} \lVert b(n) \rVert = O(x^\nu)$ as $x \to +\infty$ for some $\nu \ge 0$,
then `LSeries b` converges absolutely at every $s \in \mathbb{C}$ with $\nu < \mathrm{Re}(s)$. -/
theorem LSeriesSummable_of_sum_Icc_norm_isBigO {b : ℕ → ℂ} {ν : ℝ} {s : ℂ}
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν)
    (hν : 0 ≤ ν) (hs : ν < s.re) : LSeriesSummable b s :=
  LSeriesSummable_of_sum_norm_bigO ((hb.comp_tendsto tendsto_natCast_atTop_atTop).congr'
    (Eventually.of_forall fun n ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)) hν hs

/-- Under $\sum_{1 \le n \le x} \lVert b(n) \rVert = O(x^\nu)$ ($\nu \ge 0$), the weighted norm
series $\sum_{n = 0}^\infty \lVert b(n) \rVert n^{-\mathrm{Re}(s)}$ is summable whenever
$\nu < \mathrm{Re}(s)$. -/
theorem LSeries.summable_norm_mul_rpow_neg_of_sum_Icc_norm_isBigO {b : ℕ → ℂ} {ν : ℝ} {s : ℂ}
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν)
    (hν : 0 ≤ ν) (hs : ν < s.re) : Summable fun n : ℕ ↦ ‖b n‖ * (n : ℝ) ^ (-s.re) := by
  refine (LSeriesSummable_of_sum_Icc_norm_isBigO hb hν hs).norm.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (neg_ne_zero.mpr (hν.trans_lt hs).ne')]
  · rw [LSeries.norm_term_eq, ite_eq_right hn, div_eq_mul_inv, ← Real.rpow_neg n.cast_nonneg]

/-- If $\sum_{1 \le n \le x} \lVert b(n) \rVert = O(x^\nu)$ with $\nu \ge 0$, then the abscissa of
absolute convergence of $b$ satisfies $\sigma_a(b) \le \nu$. -/
theorem LSeries.abscissaOfAbsConv_le_of_sum_Icc_norm_isBigO {b : ℕ → ℂ} {ν : ℝ}
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν) (hν : 0 ≤ ν) :
    LSeries.abscissaOfAbsConv b ≤ ν :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    LSeriesSummable_of_sum_Icc_norm_isBigO hb hν (by simpa using hy)

/-! ### 3. Bateman–Grosswald Power-Log Convolution Transfer -/

namespace ArithmeticFunction

section Helpers

private lemma ofReal_div_natCast_cpow {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : k ≠ 0) (w : ℂ) :
    (((x / (k : ℝ) : ℝ) : ℂ) ^ w) = (x : ℂ) ^ w / (k : ℂ) ^ w := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hxk_pos : 0 < x / (k : ℝ) := div_pos hx hk_pos
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxk_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hk), ← Complex.ofReal_log hxk_pos.le,
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log k.cast_nonneg,
    Real.log_div hx.ne' hk_pos.ne', Complex.ofReal_sub, sub_mul, Complex.exp_sub]

private lemma mul_ofReal_div_natCast_cpow_eq_term (b : ℕ → ℂ) {x : ℝ} (hx : 0 < x) {k : ℕ}
    (hk : k ≠ 0) (w : ℂ) :
    b k * (((x / (k : ℝ) : ℝ) : ℂ) ^ w) = LSeries.term b w k * (x : ℂ) ^ w := by
  rw [ofReal_div_natCast_cpow hx hk w, LSeries.term_of_ne_zero hk]; ring

private lemma exists_norm_sum_Icc_le_of_isBigO {b : ℕ → ℂ} {ν : ℝ} (hν : 0 ≤ ν)
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν := by
  have hprinc : (fun t : ℝ ↦ ∑ n ∈ Icc 1 ⌊t⌋₊, ‖b n‖) =O[𝓟 (Set.Ici 1)] fun t : ℝ ↦ t ^ ν :=
    hb.isBigO_principal_Ici
      (fun _ ↦ ⟨1, zero_lt_one, fun t ht ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.1) _)]
        exact Real.one_le_rpow ht.1 hν⟩)
      fun T ↦ ⟨∑ n ∈ Icc 1 ⌊max T 1⌋₊, ‖b n‖, fun t ht ↦ by
        rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right (Nat.floor_mono (ht.2.trans (le_max_left T 1))))
          fun _ _ _ ↦ norm_nonneg _⟩
  obtain ⟨C₀, hC₀⟩ := isBigO_principal.mp hprinc
  refine ⟨max C₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have h1 := hC₀ t ht
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) ν)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) ν))

private lemma exists_norm_rem_le_of_isBigO {ι : Type*} [Fintype ι] (a : ℕ → ℂ) (α lam : ι → ℂ)
    {lamErr μ : ℝ} (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ)
    (ha : (fun y : ℝ ↦ (∑ n ∈ Icc 1 ⌊y⌋₊, a n) - ∑ i : ι, α i * (y : ℂ) ^ lam i) =O[atTop]
      fun y : ℝ ↦ y ^ lamErr * Real.log (y + 1) ^ μ) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧ ∀ y : ℝ, 1 ≤ y →
      ‖(∑ n ∈ Icc 1 ⌊y⌋₊, a n) - ∑ i : ι, α i * (y : ℂ) ^ lam i‖ ≤
        C_A * (y ^ lamErr * Real.log (y + 1) ^ μ) := by
  let R : ℝ → ℂ := fun y ↦ (∑ n ∈ Icc 1 ⌊y⌋₊, a n) - ∑ i : ι, α i * (y : ℂ) ^ lam i
  let g : ℝ → ℝ := fun y ↦ y ^ lamErr * Real.log (y + 1) ^ μ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg_nn {y : ℝ} (hy : 1 ≤ y) : 0 ≤ g y :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hprinc : R =O[𝓟 (Set.Ici 1)] g := by
    refine ha.isBigO_principal_Ici
      (fun _ ↦ ⟨Real.log 2 ^ μ, Real.rpow_pos_of_pos hlog2 μ, fun y hy ↦ ?_⟩) fun T ↦ ?_
    · rw [Real.norm_of_nonneg (hg_nn hy.1)]
      nlinarith [Real.one_le_rpow hy.1 hlam, Real.rpow_nonneg hlog2.le μ,
        Real.rpow_le_rpow hlog2.le
          (Real.log_le_log zero_lt_two (by linarith [hy.1] : (2 : ℝ) ≤ y + 1)) hμ]
    · let T' : ℝ := max T 1
      refine ⟨(∑ n ∈ Icc 1 ⌊T'⌋₊, ‖a n‖) + ∑ i : ι, ‖α i‖ * T' ^ |(lam i).re|, fun y hy ↦ ?_⟩
      have hy_pos : 0 < y := by linarith [hy.1]
      have hyT' : y ≤ T' := hy.2.trans (le_max_left T 1)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hyT'))
          fun _ _ _ ↦ norm_nonneg _)) ((norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)))
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hy.1
        (le_abs_self _)).trans (Real.rpow_le_rpow hy_pos.le hyT' (abs_nonneg _))) (norm_nonneg _)
  obtain ⟨C₀, hC₀⟩ := isBigO_principal.mp hprinc
  refine ⟨max C₀ 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have h1 := hC₀ y hy; rw [Real.norm_of_nonneg (hg_nn hy)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg_nn hy))

private lemma sum_Ico_two_mul_norm_le {b : ℕ → ℂ} {ν C_B : ℝ}
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν) {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Ico M (2 * M), ‖b k‖ ≤ C_B * 2 ^ ν * (M : ℝ) ^ ν := by
  have hsub : Ico M (2 * M) ⊆ Icc 1 ⌊(2 * M : ℝ)⌋₊ := fun k hk ↦ by
    rw [show ⌊(2 * M : ℝ)⌋₊ = 2 * M by exact_mod_cast Nat.floor_natCast (2 * M), mem_Icc]
    rw [mem_Ico] at hk; omega
  exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
    ((hB (2 * M : ℝ) (by exact_mod_cast (by omega : 1 ≤ 2 * M))).trans_eq
      (by rw [Real.mul_rpow zero_le_two M.cast_nonneg, mul_assoc]))

private lemma sum_Ico_mul_two_pow (w : ℕ → ℝ) (M₀ m : ℕ) :
    ∑ k ∈ Ico M₀ (2 ^ m * M₀), w k =
      ∑ j ∈ range m, ∑ k ∈ Ico (2 ^ j * M₀) (2 ^ (j + 1) * M₀), w k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← sum_Ico_consecutive w
      (Nat.le_mul_of_pos_left M₀ (pow_pos zero_lt_two m))
      (Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ m)))]

private lemma sum_Ico_one_two_pow_succ (w : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Ico 1 (2 ^ (m + 1)), w k = ∑ j ∈ range (m + 1), ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)), w k := by
  simpa using sum_Ico_mul_two_pow w 1 (m + 1)

private lemma natLog_add_one_le_log {x : ℝ} (hx : 1 ≤ x) :
    (Nat.log 2 ⌊x⌋₊ : ℝ) + 1 ≤ 2 * (Real.log 2)⁻¹ * Real.log (x + 1) := by
  set N := ⌊x⌋₊; set J := Nat.log 2 N; have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  have h2J_le_x : (2 : ℝ) ^ J ≤ x :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ J ≤ (N : ℝ)).trans
      (Nat.floor_le (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ_log : (J : ℝ) * Real.log 2 ≤ Real.log (x + 1) :=
    (Real.log_pow 2 J).symm.trans_le (Real.log_le_log (by positivity) (by linarith))
  have h1_log : Real.log 2 ≤ Real.log (x + 1) := Real.log_le_log zero_lt_two (by linarith)
  have hJ_le : (J : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (x + 1) := by
    rwa [← le_div_iff₀ hlog2, div_eq_inv_mul] at hJ_log
  have h1_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (x + 1) := by
    rwa [← div_le_div_iff_of_pos_right hlog2, div_self hlog2.ne', div_eq_inv_mul] at h1_log
  linarith

private lemma one_le_log_add_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.log (x + 1) := by
  simpa using Real.log_le_log (Real.exp_pos 1)
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ x + 1)

private lemma isBigO_rpow_batemanGrosswald (lamErr ν : ℝ) {μ' : ℝ} (hμ' : 0 ≤ μ') :
    (fun x : ℝ ↦ x ^ ν) =O[atTop] fun x : ℝ ↦ x ^ max lamErr ν * Real.log (x + 1) ^ μ' := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog1 : 1 ≤ Real.log (x + 1) := one_le_log_add_one_of_two_le hx
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _))]
  exact (mul_one (x ^ ν)).symm.trans_le (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right _ _))
    (Real.one_le_rpow hlog1 hμ') zero_le_one (Real.rpow_nonneg (by linarith) _))

private lemma isBigO_rpow_mul_log_batemanGrosswald {ι : Type*} [Fintype ι] {lam : ι → ℂ}
    (lamErr : ℝ) {μ ν : ℝ} (hμ : 0 ≤ μ) (hex : ∃ i : ι, (lam i).re = ν) :
    (fun x : ℝ ↦ x ^ ν * Real.log (x + 1)) =O[atTop]
      fun x : ℝ ↦ x ^ max lamErr ν * Real.log (x + 1) ^ batemanGrosswaldLogExp lam lamErr μ ν := by
  rcases lt_trichotomy ν lamErr with hlt | rfl | hgt
  · set η : ℝ := lamErr - ν; have hη : 0 < η := sub_pos.mpr hlt
    rw [max_eq_left hlt.le]; refine IsBigO.of_bound ((2 : ℝ) ^ η / η) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog1 : 1 ≤ Real.log (x + 1) := one_le_log_add_one_of_two_le hx
    rw [batemanGrosswaldLogExp_of_gt lam μ hlt,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (by linarith)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (Real.rpow_nonneg (by linarith) _))]
    have hlog_le : Real.log (x + 1) ≤ ((2 : ℝ) ^ η / η) * x ^ η :=
      (Real.log_le_rpow_div (by linarith) hη).trans
        ((div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith : 0 ≤ x + 1) (by linarith : x + 1 ≤ 2 * x) hη.le)
          hη.le).trans_eq (by rw [Real.mul_rpow zero_le_two hx_pos.le, div_mul_eq_mul_div]))
    calc x ^ ν * Real.log (x + 1)
        ≤ x ^ ν * (((2 : ℝ) ^ η / η) * x ^ η) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hx_pos.le _)
      _ = ((2 : ℝ) ^ η / η) * x ^ lamErr * 1 := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos]; dsimp only [η]; ring_nf
      _ ≤ ((2 : ℝ) ^ η / η) * (x ^ lamErr * Real.log (x + 1) ^ μ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.one_le_rpow hlog1 hμ) (by positivity)
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog1 : 1 ≤ Real.log (x + 1) := one_le_log_add_one_of_two_le hx
    rw [one_mul, max_self, batemanGrosswaldLogExp_of_eq lam μ rfl,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (by linarith)),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (Real.rpow_nonneg (by linarith) _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx_pos.le _)
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith : 1 ≤ μ + 1)
  · refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (2 : ℝ)] with x _
    rw [one_mul, max_eq_right hgt.le, batemanGrosswaldLogExp_of_lt_of_exists μ hgt hex,
      Real.rpow_one]

private lemma sum_dyadic_rem_le {b : ℕ → ℂ} {lamErr μ ν C_B x : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hx : 1 ≤ x)
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, ‖b k‖ * (k : ℝ) ^ (-lamErr) * Real.log (x / (k : ℝ) + 1) ^ μ ≤
      C_B * 2 ^ ν * ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
        ((2 : ℝ) ^ (ν - lamErr)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ := by
  let w : ℕ → ℝ := fun k ↦ ‖b k‖ * (k : ℝ) ^ (-lamErr) * Real.log (x / (k : ℝ) + 1) ^ μ
  set N := ⌊x⌋₊; set J := Nat.log 2 N; have hx_pos : 0 < x := by linarith
  have hw_nn {k : ℕ} (hk : 1 ≤ k) : 0 ≤ w k := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hk_pos.le _))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith [div_pos hx_pos hk_pos])) _)
  have hsub : Icc 1 N ⊆ Ico 1 (2 ^ (J + 1)) := fun k hk ↦
    mem_Ico.mpr ⟨(mem_Icc.mp hk).1,
      (mem_Icc.mp hk).2.trans_lt (Nat.lt_pow_succ_log_self one_lt_two N)⟩
  calc ∑ k ∈ Icc 1 N, w k
      ≤ ∑ k ∈ Ico 1 (2 ^ (J + 1)), w k :=
        sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hw_nn (mem_Ico.mp hk).1
    _ = ∑ j ∈ range (J + 1), ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)), w k :=
        sum_Ico_one_two_pow_succ w J
    _ ≤ ∑ j ∈ range (J + 1),
          C_B * 2 ^ ν * (((2 : ℝ) ^ (ν - lamErr)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ) := by
        refine sum_le_sum fun j _ ↦ ?_
        have h2j_pos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
        have h1_2j : 1 ≤ x / (2 : ℝ) ^ j + 1 := by
          linarith [div_pos hx_pos (pow_pos zero_lt_two j : (0 : ℝ) < (2 : ℝ) ^ j)]
        have hlog2j_nn : 0 ≤ Real.log (x / (2 : ℝ) ^ j + 1) ^ μ :=
          Real.rpow_nonneg (Real.log_nonneg h1_2j) _
        have hblock : ∀ k ∈ Ico (2 ^ j) (2 ^ (j + 1)), w k ≤ ‖b k‖ *
            (((2 ^ j : ℕ) : ℝ) ^ (-lamErr) * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ) := fun k hk ↦ by
          have hk_ge_r : ((2 ^ j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Ico.mp hk).1
          have h1_k : 1 ≤ x / (k : ℝ) + 1 := by linarith [div_pos hx_pos (h2j_pos.trans_le hk_ge_r)]
          have hdiv_le : x / (k : ℝ) + 1 ≤ x / (2 : ℝ) ^ j + 1 := by
            simpa using div_le_div_of_nonneg_left hx_pos.le h2j_pos hk_ge_r
          dsimp only [w]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (Real.rpow_le_rpow_of_nonpos h2j_pos hk_ge_r (by linarith))
            (Real.rpow_le_rpow (Real.log_nonneg h1_k) (Real.log_le_log (by linarith) hdiv_le) hμ)
            (Real.rpow_nonneg (Real.log_nonneg h1_k) _) (Real.rpow_nonneg h2j_pos.le _))
            (norm_nonneg _)
        have h2mul : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        have hpow_eq : ((2 ^ j : ℕ) : ℝ) ^ ν * ((2 ^ j : ℕ) : ℝ) ^ (-lamErr) =
            ((2 : ℝ) ^ (ν - lamErr)) ^ j := by
          rw [← Real.rpow_add h2j_pos, ← sub_eq_add_neg, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            mul_comm (j : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
        calc ∑ k ∈ Ico (2 ^ j) (2 ^ (j + 1)), w k
            ≤ (∑ k ∈ Ico (2 ^ j) (2 * 2 ^ j), ‖b k‖) *
                (((2 ^ j : ℕ) : ℝ) ^ (-lamErr) * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ) := by
              rw [← h2mul, sum_mul]; exact sum_le_sum hblock
          _ ≤ (C_B * 2 ^ ν * ((2 ^ j : ℕ) : ℝ) ^ ν) *
                (((2 ^ j : ℕ) : ℝ) ^ (-lamErr) * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ) :=
              mul_le_mul_of_nonneg_right (sum_Ico_two_mul_norm_le hB (one_le_pow₀ one_le_two))
                (mul_nonneg (Real.rpow_nonneg h2j_pos.le _) hlog2j_nn)
          _ = C_B * 2 ^ ν *
                (((2 : ℝ) ^ (ν - lamErr)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ) := by
              linear_combination C_B * 2 ^ ν * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ * hpow_eq
    _ = C_B * 2 ^ ν * ∑ j ∈ range (J + 1),
          ((2 : ℝ) ^ (ν - lamErr)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ := by rw [mul_sum]

private lemma norm_sum_rem_conv_le {b : ℕ → ℂ} {R : ℝ → ℂ} {lamErr μ ν C_A C_B x : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hCA : 0 ≤ C_A) (hx : 1 ≤ x)
    (hR : ∀ y : ℝ, 1 ≤ y → ‖R y‖ ≤ C_A * (y ^ lamErr * Real.log (y + 1) ^ μ))
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν) :
    ‖∑ k ∈ Icc 1 ⌊x⌋₊, b k * R (x / (k : ℝ))‖ ≤
      C_A * C_B * 2 ^ ν * x ^ lamErr * ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
        ((2 : ℝ) ^ (ν - lamErr)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ := by
  have hx_pos : 0 < x := by linarith
  calc ‖∑ k ∈ Icc 1 ⌊x⌋₊, b k * R (x / (k : ℝ))‖
      ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, ‖b k * R (x / (k : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Icc 1 ⌊x⌋₊,
          C_A * x ^ lamErr * (‖b k‖ * (k : ℝ) ^ (-lamErr) * Real.log (x / (k : ℝ) + 1) ^ μ) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.mp hk).1
        have hxk1 : 1 ≤ x / (k : ℝ) :=
          (one_le_div hk_pos).mpr ((Nat.le_floor_iff hx_pos.le).mp (mem_Icc.mp hk).2)
        have hdiv_pow : (x / (k : ℝ)) ^ lamErr = x ^ lamErr * (k : ℝ) ^ (-lamErr) := by
          rw [Real.div_rpow hx_pos.le hk_pos.le, div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hR (x / (k : ℝ)) hxk1) (norm_nonneg _)).trans_eq
          (by rw [hdiv_pow]; ring)
    _ = C_A * x ^ lamErr *
          ∑ k ∈ Icc 1 ⌊x⌋₊, ‖b k‖ * (k : ℝ) ^ (-lamErr) * Real.log (x / (k : ℝ) + 1) ^ μ := by
        rw [← mul_sum]
    _ ≤ C_A * C_B * 2 ^ ν * x ^ lamErr * ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
          ((2 : ℝ) ^ (ν - lamErr)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ := by
        have := mul_le_mul_of_nonneg_left (sum_dyadic_rem_le hlam hμ hx hB)
          (mul_nonneg hCA (Real.rpow_nonneg hx_pos.le lamErr))
        linarith

private lemma isBigO_rem_conv_lt (b : ℕ → ℂ) {R : ℝ → ℂ} {lamErr μ ν C_A C_B : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (hgt : lamErr < ν)
    (hR : ∀ y : ℝ, 1 ≤ y → ‖R y‖ ≤ C_A * (y ^ lamErr * Real.log (y + 1) ^ μ))
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν) :
    (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, b k * R (x / (k : ℝ))) =O[atTop] fun x : ℝ ↦ x ^ ν := by
  set η : ℝ := ν - lamErr; have hη : 0 < η := sub_pos.mpr hgt
  set q : ℝ := (2 : ℝ) ^ (-η); have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hη)
  set K : ℕ := ⌈μ⌉₊
  have hsum_q : Summable fun m : ℕ ↦ ((m : ℝ) + 2) ^ K * q ^ m := by
    have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ K * q ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hq0.le])
    refine ((h0.comp_injective (add_left_injective 2)).mul_left (q⁻¹ ^ 2)).congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add, inv_pow]
    field_simp [hq0.ne']
  let S_q : ℝ := ∑' m : ℕ, ((m : ℝ) + 2) ^ K * q ^ m
  have hSq_nn : 0 ≤ S_q := tsum_nonneg fun m ↦
    mul_nonneg (pow_nonneg (by positivity) K) (pow_nonneg hq0.le m)
  refine IsBigO.of_bound (C_A * C_B * 2 ^ ν * S_q) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have ⟨hx1, hx_pos⟩ : 1 ≤ x ∧ 0 < x := ⟨by linarith, by linarith⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
  set N := ⌊x⌋₊; set J := Nat.log 2 N; have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx1
  have hx_lt_2J1 : x < (2 : ℝ) ^ (J + 1) :=
    (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two N)
  have h2J_le_x : (2 : ℝ) ^ J ≤ x :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ J ≤ (N : ℝ)).trans
      (Nat.floor_le hx_pos.le)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    simpa using Real.log_le_log zero_lt_two
      (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
  have hsum_le : ∑ j ∈ range (J + 1), ((2 : ℝ) ^ η) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ ≤
      ((2 : ℝ) ^ J) ^ η * S_q := by
    rw [← sum_range_reflect]; simp only [Nat.add_sub_cancel]
    refine ((sum_le_sum fun m hm ↦ ?_).trans_eq (mul_sum ..).symm).trans
      (mul_le_mul_of_nonneg_left (hsum_q.sum_le_tsum _ fun m _ ↦
        mul_nonneg (pow_nonneg (by positivity) K) (pow_nonneg hq0.le m)) (by positivity))
    have hmJ : m ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpow_split : ((2 : ℝ) ^ η) ^ (J - m) = ((2 : ℝ) ^ J) ^ η * q ^ m := by
      have hJm : (J : ℝ) - (m : ℝ) = ((J - m : ℕ) : ℝ) := (Nat.cast_sub hmJ).symm
      dsimp only [q]; rw [← Real.rpow_natCast ((2 : ℝ) ^ η), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-η)), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two]; congr 1; rw [← hJm]; ring
    have hdiv_lt : x / (2 : ℝ) ^ (J - m) < (2 : ℝ) ^ (m + 1) :=
      (div_lt_iff₀ (by positivity)).mpr (hx_lt_2J1.trans_eq (by rw [← pow_add]; congr 1; omega))
    have hdiv_add : x / (2 : ℝ) ^ (J - m) + 1 ≤ (2 : ℝ) ^ (m + 2) := by
      linarith [one_le_pow₀ (n := m + 1) (one_le_two : (1 : ℝ) ≤ 2),
        show (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) by ring]
    have h1_jm : 1 ≤ x / (2 : ℝ) ^ (J - m) + 1 := by
      linarith [div_pos hx_pos (pow_pos zero_lt_two (J - m) : (0 : ℝ) < (2 : ℝ) ^ (J - m))]
    have hlog_le : Real.log (x / (2 : ℝ) ^ (J - m) + 1) ≤ (m : ℝ) + 2 :=
      (Real.log_le_log (by linarith : 0 < x / (2 : ℝ) ^ (J - m) + 1) hdiv_add).trans
        (by rw [Real.log_pow]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m])
    have hlog_pow : Real.log (x / (2 : ℝ) ^ (J - m) + 1) ^ μ ≤ ((m : ℝ) + 2) ^ K :=
      (Real.rpow_le_rpow (Real.log_nonneg h1_jm) hlog_le hμ).trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (Nat.le_ceil μ)).trans_eq (Real.rpow_natCast ((m : ℝ) + 2) K))
    rw [hpow_split, mul_assoc, mul_comm (((m : ℝ) + 2) ^ K)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog_pow (pow_nonneg hq0.le m)) (by positivity)
  have h2J_pow : x ^ lamErr * ((2 : ℝ) ^ J) ^ η ≤ x ^ ν :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2J_le_x hη.le)
      (Real.rpow_nonneg hx_pos.le _)).trans_eq (by rw [← Real.rpow_add hx_pos]; dsimp [η]; ring_nf)
  exact ((norm_sum_rem_conv_le hlam hμ hCA hx1 hR hB).trans
    (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans
    ((le_of_eq (by ring : _ = C_A * C_B * 2 ^ ν * S_q * (x ^ lamErr * ((2 : ℝ) ^ J) ^ η))).trans
      (mul_le_mul_of_nonneg_left h2J_pow (by positivity)))

private lemma isBigO_rem_conv_batemanGrosswald {ι : Type*} [Fintype ι] (b : ℕ → ℂ)
    (lam : ι → ℂ) {R : ℝ → ℂ} {lamErr μ ν C_A C_B : ℝ}
    (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B)
    (hR : ∀ y : ℝ, 1 ≤ y → ‖R y‖ ≤ C_A * (y ^ lamErr * Real.log (y + 1) ^ μ))
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν) :
    (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, b k * R (x / (k : ℝ))) =O[atTop]
      fun x : ℝ ↦ x ^ max lamErr ν * Real.log (x + 1) ^ batemanGrosswaldLogExp lam lamErr μ ν := by
  have hlog_div {x : ℝ} (hx_pos : 0 < x) (j : ℕ) :
      Real.log (x / (2 : ℝ) ^ j + 1) ^ μ ≤ Real.log (x + 1) ^ μ := by
    have h1_div : 1 ≤ x / (2 : ℝ) ^ j + 1 := by
      linarith [div_pos hx_pos (pow_pos zero_lt_two j : (0 : ℝ) < (2 : ℝ) ^ j)]
    have hdiv : x / (2 : ℝ) ^ j + 1 ≤ x + 1 := by
      linarith [div_le_self hx_pos.le (one_le_pow₀ (n := j) (one_le_two : (1 : ℝ) ≤ 2))]
    exact Real.rpow_le_rpow (Real.log_nonneg h1_div) (Real.log_le_log (by linarith) hdiv) hμ
  rcases lt_trichotomy ν lamErr with hlt | rfl | hgt
  · set r : ℝ := (2 : ℝ) ^ (ν - lamErr); have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine IsBigO.of_bound (C_A * C_B * 2 ^ ν * (1 - r)⁻¹) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have ⟨hx1, hx_pos⟩ : 1 ≤ x ∧ 0 < x := ⟨by linarith, by linarith⟩
    rw [max_eq_left hlt.le, batemanGrosswaldLogExp_of_gt lam μ hlt,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))]
    have hsum_le : ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), r ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ ≤
        (1 - r)⁻¹ * Real.log (x + 1) ^ μ := by
      calc ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), r ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ
          ≤ (∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), r ^ j) * Real.log (x + 1) ^ μ := by
            rw [sum_mul]
            exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hlog_div hx_pos j)
              (pow_nonneg hr0 j)
        _ ≤ (1 - r)⁻¹ * Real.log (x + 1) ^ μ :=
            mul_le_mul_of_nonneg_right
              (((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _)
                |>.trans_eq (tsum_geometric_of_lt_one hr0 hr1))
              (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    exact ((norm_sum_rem_conv_le hlam hμ hCA hx1 hR hB).trans
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans_eq (by ring)
  · refine IsBigO.of_bound (C_A * C_B * 2 ^ ν * (2 * (Real.log 2)⁻¹)) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have ⟨hx1, hx_pos⟩ : 1 ≤ x ∧ 0 < x := ⟨by linarith, by linarith⟩
    have hlogx_pos : 0 < Real.log (x + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_add_one_of_two_le hx)
    rw [max_self, batemanGrosswaldLogExp_of_eq lam μ rfl,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
        (Real.rpow_nonneg hlogx_pos.le _))]
    have hsum_le : ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
          ((2 : ℝ) ^ (ν - ν)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ ≤
        2 * (Real.log 2)⁻¹ * Real.log (x + 1) ^ (μ + 1) := by
      calc ∑ j ∈ range (Nat.log 2 ⌊x⌋₊ + 1),
            ((2 : ℝ) ^ (ν - ν)) ^ j * Real.log (x / (2 : ℝ) ^ j + 1) ^ μ
          ≤ ∑ _j ∈ range (Nat.log 2 ⌊x⌋₊ + 1), Real.log (x + 1) ^ μ :=
            sum_le_sum fun j _ ↦ by
              rw [sub_self, Real.rpow_zero, one_pow, one_mul]; exact hlog_div hx_pos j
        _ = ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log (x + 1) ^ μ := by simp
        _ ≤ (2 * (Real.log 2)⁻¹ * Real.log (x + 1)) * Real.log (x + 1) ^ μ :=
            mul_le_mul_of_nonneg_right (natLog_add_one_le_log hx1) (by positivity)
        _ = 2 * (Real.log 2)⁻¹ * Real.log (x + 1) ^ (μ + 1) := by
            rw [mul_assoc, ← Real.rpow_one_add' hlogx_pos.le (by linarith), add_comm 1 μ]
    exact ((norm_sum_rem_conv_le hlam hμ hCA hx1 hR hB).trans
      (mul_le_mul_of_nonneg_left hsum_le (by positivity))).trans_eq (by ring)
  · exact (isBigO_rem_conv_lt b hlam hμ hCA hCB hgt hR hB).trans
      (isBigO_rpow_batemanGrosswald lamErr ν (batemanGrosswaldLogExp_nonneg lam lamErr ν hμ))

private lemma isBigO_main_term_gt {b : ℕ → ℂ} {ν C_B : ℝ} (hν : 0 ≤ ν) (hCB : 0 ≤ C_B)
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν)
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν)
    (αᵢ lamᵢ : ℂ) (hgt : ν < lamᵢ.re) :
    (fun x : ℝ ↦ αᵢ * ((∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b lamᵢ k) - LSeries b lamᵢ) *
        (x : ℂ) ^ lamᵢ) =O[atTop] fun x : ℝ ↦ x ^ ν := by
  set σ := lamᵢ.re
  have hsum : LSeriesSummable b lamᵢ := LSeriesSummable_of_sum_Icc_norm_isBigO hb hν hgt
  set r : ℝ := (2 : ℝ) ^ (ν - σ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine IsBigO.of_bound (‖αᵢ‖ * C_B * 2 ^ ν * (1 - r)⁻¹) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  set M₀ := ⌊x⌋₊ + 1; have hM₀_ge : 1 ≤ M₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hx_lt_M₀ : x < (M₀ : ℝ) := by dsimp only [M₀]; push_cast; exact Nat.lt_floor_add_one x
  have hM₀_pos : (0 : ℝ) < M₀ := by positivity
  have hIcc_eq : ∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b lamᵢ k =
      ∑ k ∈ range M₀, LSeries.term b lamᵢ k := by
    rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
      sum_insert (by simp), LSeries.term_zero, zero_add, zero_add]
  have hsh : Summable fun m : ℕ ↦ LSeries.term b lamᵢ (m + M₀) :=
    hsum.comp_injective (add_left_injective M₀)
  rw [hIcc_eq, show (∑ k ∈ range M₀, LSeries.term b lamᵢ k) - LSeries b lamᵢ =
    -(∑' m : ℕ, LSeries.term b lamᵢ (m + M₀)) by rw [LSeries, ← hsh.sum_add_tsum_nat_add']; ring,
    norm_neg]
  have hpartial_le (K : ℕ) : ∑ m ∈ range K, ‖LSeries.term b lamᵢ (m + M₀)‖ ≤
      C_B * 2 ^ ν * (1 - r)⁻¹ * (M₀ : ℝ) ^ (ν - σ) := by
    let w : ℕ → ℝ := fun k ↦ ‖LSeries.term b lamᵢ k‖
    have h2K : M₀ + K ≤ 2 ^ K * M₀ := by have := Nat.lt_two_pow_self (n := K); nlinarith
    calc ∑ m ∈ range K, w (m + M₀)
        = ∑ k ∈ Ico M₀ (M₀ + K), w k := by
          simpa [add_comm] using (sum_Ico_eq_sum_range w M₀ (M₀ + K)).symm
      _ ≤ ∑ k ∈ Ico M₀ (2 ^ K * M₀), w k :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right h2K) fun _ _ _ ↦ norm_nonneg _
      _ = ∑ j ∈ range K, ∑ k ∈ Ico (2 ^ j * M₀) (2 ^ (j + 1) * M₀), w k :=
          sum_Ico_mul_two_pow w M₀ K
      _ ≤ ∑ j ∈ range K, C_B * 2 ^ ν * (M₀ : ℝ) ^ (ν - σ) * r ^ j := by
          refine sum_le_sum fun j _ ↦ ?_
          set M := 2 ^ j * M₀; have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos zero_lt_two j) hM₀_ge
          have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
          have h2M : 2 ^ (j + 1) * M₀ = 2 * M := by dsimp only [M]; ring
          have hblock : ∀ k ∈ Ico M (2 * M), w k ≤ ‖b k‖ * (M : ℝ) ^ (-σ) := fun k hk ↦ by
            have hkM : M ≤ k := (mem_Ico.mp hk).1
            dsimp only [w]; rw [LSeries.norm_term_eq, ite_eq_right (by omega), div_eq_mul_inv,
              ← Real.rpow_neg k.cast_nonneg]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hkM) (by linarith))
              (norm_nonneg _)
          have hM_eq : (M : ℝ) ^ ν * (M : ℝ) ^ (-σ) = (M₀ : ℝ) ^ (ν - σ) * r ^ j := by
            rw [← Real.rpow_add hM_pos, ← sub_eq_add_neg]; dsimp only [M, r]
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.mul_rpow (by positivity) hM₀_pos.le, mul_comm,
              ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
              mul_comm (j : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
          calc ∑ k ∈ Ico M (2 ^ (j + 1) * M₀), w k
              ≤ (∑ k ∈ Ico M (2 * M), ‖b k‖) * (M : ℝ) ^ (-σ) := by
                rw [h2M, sum_mul]; exact sum_le_sum hblock
            _ ≤ (C_B * 2 ^ ν * (M : ℝ) ^ ν) * (M : ℝ) ^ (-σ) :=
                mul_le_mul_of_nonneg_right (sum_Ico_two_mul_norm_le hB hM1) (by positivity)
            _ = C_B * 2 ^ ν * (M₀ : ℝ) ^ (ν - σ) * r ^ j := by
                linear_combination C_B * 2 ^ ν * hM_eq
      _ = C_B * 2 ^ ν * (M₀ : ℝ) ^ (ν - σ) * ∑ j ∈ range K, r ^ j := (mul_sum ..).symm
      _ ≤ C_B * 2 ^ ν * (1 - r)⁻¹ * (M₀ : ℝ) ^ (ν - σ) :=
          (mul_le_mul_of_nonneg_left
            (((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _)
              |>.trans_eq (tsum_geometric_of_lt_one hr0 hr1)) (by positivity)).trans_eq (by ring)
  have hnorm_tsum : ‖∑' m : ℕ, LSeries.term b lamᵢ (m + M₀)‖ ≤
      C_B * 2 ^ ν * (1 - r)⁻¹ * x ^ (ν - σ) :=
    (norm_tsum_le_tsum_norm hsh.norm).trans
      ((le_of_tendsto hsh.norm.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_le)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hx_pos hx_lt_M₀.le (by linarith)) (by positivity)))
  have hpow_c : x ^ (ν - σ) * x ^ lamᵢ.re = x ^ ν := by
    rw [← Real.rpow_add hx_pos]; dsimp only [σ]; rw [sub_add_cancel]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_tsum (norm_nonneg _))
    (Real.rpow_nonneg hx_pos.le _)).trans_eq
    (by linear_combination ‖αᵢ‖ * C_B * 2 ^ ν * (1 - r)⁻¹ * hpow_c)

private lemma isBigO_main_term_le {b : ℕ → ℂ} {ν C_B : ℝ} (hν : 0 ≤ ν) (hCB : 0 ≤ C_B)
    (hB : ∀ t : ℝ, 1 ≤ t → ∑ k ∈ Icc 1 ⌊t⌋₊, ‖b k‖ ≤ C_B * t ^ ν)
    (αᵢ lamᵢ : ℂ) (hle : lamᵢ.re ≤ ν) :
    (fun x : ℝ ↦ αᵢ * (∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b lamᵢ k) * (x : ℂ) ^ lamᵢ) =O[atTop]
      fun x : ℝ ↦ x ^ ν * Real.log (x + 1) ^ (if lamᵢ.re = ν then (1 : ℝ) else 0) := by
  set σ := lamᵢ.re
  have heq_conv {x : ℝ} (hx : 1 ≤ x) :
      αᵢ * (∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b lamᵢ k) * (x : ℂ) ^ lamᵢ =
        ∑ k ∈ Icc 1 ⌊x⌋₊, b k * (αᵢ * (((x / (k : ℝ) : ℝ) : ℂ) ^ lamᵢ)) := by
    have hx_pos : 0 < x := by linarith
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by linarith [(mem_Icc.mp hk).1]
    rw [mul_assoc αᵢ, ← mul_ofReal_div_natCast_cpow_eq_term b hx_pos hk0 lamᵢ, mul_left_comm]
  rcases lt_or_ge σ 0 with hσ_neg | hσ_nn
  · have hne : σ ≠ ν := by linarith
    refine IsBigO.of_bound (‖αᵢ‖ * C_B) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [ite_eq_right hne, Real.rpow_zero, mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hsum_le : ‖∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b lamᵢ k‖ ≤ C_B * x ^ ν * x ^ (-σ) :=
      ((norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ by
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        have hk_le_x : (k : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (mem_Icc.mp hk).2
        rw [LSeries.norm_term_eq, ite_eq_right (by omega), div_eq_mul_inv,
          ← Real.rpow_neg k.cast_nonneg]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow k.cast_nonneg hk_le_x (by linarith))
          (norm_nonneg _))).trans
        ((sum_mul ..).symm.trans_le
          (mul_le_mul_of_nonneg_right (hB x hx) (Real.rpow_nonneg hx_pos.le _)))
    have hpow_c : x ^ (-σ) * x ^ lamᵢ.re = 1 := by
      rw [← Real.rpow_add hx_pos]; dsimp only [σ]; rw [neg_add_cancel, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _))
      (Real.rpow_nonneg hx_pos.le _)).trans_eq (by linear_combination ‖αᵢ‖ * C_B * x ^ ν * hpow_c)
  · have hRi : ∀ y : ℝ, 1 ≤ y →
        ‖αᵢ * (y : ℂ) ^ lamᵢ‖ ≤ ‖αᵢ‖ * (y ^ σ * Real.log (y + 1) ^ (0 : ℝ)) := fun y hy ↦ by
      rw [Real.rpow_zero, mul_one, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have h0 := isBigO_rem_conv_batemanGrosswald b (Empty.elim : Empty → ℂ) hσ_nn le_rfl
      (norm_nonneg αᵢ) hCB hRi hB
    refine h0.congr' ?_ (Eventually.of_forall fun x ↦ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx; exact (heq_conv hx).symm
    · dsimp only; rw [max_eq_right hle]
      rcases hle.eq_or_lt with heq | hlt
      · rw [ite_eq_left heq, batemanGrosswaldLogExp_of_eq _ 0 heq, zero_add]
      · rw [ite_eq_right hlt.ne, batemanGrosswaldLogExp_of_lt_of_forall_ne 0 hlt fun j ↦ j.elim]

end Helpers

/-- **Bateman–Grosswald Power-Log Convolution Transfer (`[BG58, Lemma 1]`)**: if $a, b :
\mathbb{N} \to \mathbb{C}$ are arithmetic functions satisfying
$\sum_{1 \le n \le x} a(n) - \sum_{i \in \iota} \alpha_i x^{\lambda_i} =
O\bigl(x^{\lambda_{\mathrm{err}}} (\log(x + 1))^\mu\bigr)$ and
$\sum_{1 \le n \le x} \lVert b(n) \rVert = O(x^\nu)$ with $\lambda_{\mathrm{err}}, \mu, \nu \ge 0$,
then
$\sum_{1 \le n \le x} (a * b)(n) - \sum_{i \in \iota} \gamma_b(\nu, \alpha_i, \lambda_i)
x^{\lambda_i} = O\bigl(x^{\max(\lambda_{\mathrm{err}}, \nu)}
(\log(x + 1))^{\mu'(\lambda, \lambda_{\mathrm{err}}, \mu, \nu)}\bigr)$. -/
theorem isBigO_sum_Icc_mul_sub_batemanGrosswald
    {ι : Type*} [Fintype ι] (a b : ArithmeticFunction ℂ) (α lam : ι → ℂ)
    {lamErr μ ν : ℝ} (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (ha : (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, a n) - ∑ i : ι, α i * (x : ℂ) ^ lam i) =O[atTop]
      fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ)
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν) :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, (a * b) n) -
        ∑ i : ι, batemanGrosswaldCoeff b ν (α i) (lam i) * (x : ℂ) ^ lam i) =O[atTop]
      fun x : ℝ ↦ x ^ max lamErr ν * Real.log (x + 1) ^ batemanGrosswaldLogExp lam lamErr μ ν := by
  let R : ℝ → ℂ := fun y ↦ (∑ n ∈ Icc 1 ⌊y⌋₊, a n) - ∑ i : ι, α i * (y : ℂ) ^ lam i
  let G : ℝ → ℝ := fun x ↦
    x ^ max lamErr ν * Real.log (x + 1) ^ batemanGrosswaldLogExp lam lamErr μ ν
  let E : ι → ℝ → ℂ := fun i x ↦
    (α i * ∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b (lam i) k -
        batemanGrosswaldCoeff b ν (α i) (lam i)) * (x : ℂ) ^ lam i
  obtain ⟨C_A, hCA, hR⟩ := exists_norm_rem_le_of_isBigO a α lam hlam hμ ha
  obtain ⟨C_B, hCB, hB⟩ := exists_norm_sum_Icc_le_of_isBigO hν hb
  have hμ' : 0 ≤ batemanGrosswaldLogExp lam lamErr μ ν :=
    batemanGrosswaldLogExp_nonneg lam lamErr ν hμ
  have hrem : (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, b k * R (x / (k : ℝ))) =O[atTop] G :=
    isBigO_rem_conv_batemanGrosswald b lam hlam hμ hCA hCB hR hB
  have hmain_each (i : ι) : E i =O[atTop] G := by
    rcases lt_trichotomy ν (lam i).re with hgt | heq | hlt
    · exact ((isBigO_main_term_gt hν hCB hb hB (α i) (lam i) hgt).trans
        (isBigO_rpow_batemanGrosswald lamErr ν hμ')).congr'
        (Eventually.of_forall fun x ↦ by
          dsimp only [E]; rw [batemanGrosswaldCoeff_of_lt _ _ hgt]; ring) EventuallyEq.rfl
    · exact (((isBigO_main_term_le hν hCB hB (α i) (lam i) heq.symm.le).congr_right
        fun _ ↦ by rw [ite_eq_left heq.symm, Real.rpow_one]).trans
        (isBigO_rpow_mul_log_batemanGrosswald lamErr hμ ⟨i, heq.symm⟩)).congr'
        (Eventually.of_forall fun _ ↦ by
          dsimp only [E]; rw [batemanGrosswaldCoeff_of_le _ _ heq.symm.le, sub_zero])
        EventuallyEq.rfl
    · exact (((isBigO_main_term_le hν hCB hB (α i) (lam i) hlt.le).congr_right
        fun _ ↦ by rw [ite_eq_right hlt.ne, Real.rpow_zero, mul_one]).trans
        (isBigO_rpow_batemanGrosswald lamErr ν hμ')).congr'
        (Eventually.of_forall fun _ ↦ by
          dsimp only [E]; rw [batemanGrosswaldCoeff_of_le _ _ hlt.le, sub_zero]) EventuallyEq.rfl
  have hsum_E : (fun x : ℝ ↦ ∑ i : ι, E i x) =O[atTop] G :=
    (IsBigO.sum fun i _ ↦ hmain_each i).congr_left fun x ↦ Finset.sum_apply x univ E
  refine (hrem.add hsum_E).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hconv : ∑ n ∈ Icc 1 ⌊x⌋₊, (a * b) n = (∑ k ∈ Icc 1 ⌊x⌋₊, b k * R (x / (k : ℝ))) +
      ∑ i : ι, α i * (∑ k ∈ Icc 1 ⌊x⌋₊, LSeries.term b (lam i) k) * (x : ℂ) ^ lam i := by
    rw [mul_comm a b, sum_Icc_mul_eq_sum_sum b a x]
    have hinner (k : ℕ) (hk : k ∈ Icc 1 ⌊x⌋₊) : b k * (∑ d ∈ Icc 1 ⌊x / (k : ℝ)⌋₊, a d) =
        b k * R (x / (k : ℝ)) + ∑ i : ι, α i * LSeries.term b (lam i) k * (x : ℂ) ^ lam i := by
      have hk0 : k ≠ 0 := by linarith [(mem_Icc.mp hk).1]
      rw [show ∑ d ∈ Icc 1 ⌊x / (k : ℝ)⌋₊, a d = R (x / (k : ℝ)) +
        ∑ i : ι, α i * (((x / (k : ℝ) : ℝ) : ℂ) ^ lam i) by dsimp only [R]; ring, mul_add, mul_sum]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (b k) (α i), mul_assoc,
        mul_ofReal_div_natCast_cpow_eq_term b hx_pos hk0 (lam i), mul_assoc]
    rw [sum_congr rfl hinner, sum_add_distrib, sum_comm]; congr 1
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum, sum_mul]
  rw [hconv]; dsimp only [E]; simp_rw [sub_mul]; rw [sum_sub_distrib]; ring

end ArithmeticFunction

/-! ### 4. Dirichlet-Series Product Formulation -/

namespace LSeries

/-- If $L(a, s)$, $L(b, s)$, and $L(c, s)$ converge absolutely and satisfy
$L(a, s) L(b, s) = L(c, s)$ for all $s \in \mathbb{C}$ on some closed right half-plane
$\mathrm{Re}(s) \ge C$, then $c(n) = (a \⍟ b)(n)$ for every $n \ne 0$. -/
theorem eq_convolution_of_LSeries_mul {a b c : ℕ → ℂ}
    (hmul : ∃ C : ℝ, ∀ s : ℂ, C ≤ s.re → LSeriesSummable a s ∧ LSeriesSummable b s ∧
      LSeriesSummable c s ∧ LSeries a s * LSeries b s = LSeries c s)
    {n : ℕ} (hn : n ≠ 0) : c n = (a ⍟ b) n := by
  obtain ⟨C, hC⟩ := hmul; obtain ⟨haC, hbC, hcC, -⟩ := hC C (by simp)
  refine eq_of_LSeries_eventually_eq (hcC.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top C))
    ((haC.convolution hbC).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top C)) ?_ hn
  filter_upwards [eventually_ge_atTop C] with x hx
  obtain ⟨hax, hbx, -, heqx⟩ := hC x (by simpa using hx)
  rw [LSeries_convolution' hax hbx, heqx]

/-- **Dirichlet-series product formulation of Bateman–Grosswald convolution transfer**: if
$L(a, s) L(b, s) = L(c, s)$ holds with absolute convergence on some right half-plane
$\mathrm{Re}(s) \ge C$, then the Bateman–Grosswald asymptotic expansion transfers from $a$ and $b$
directly to $\sum_{1 \le n \le x} c(n)$. -/
theorem isBigO_sum_Icc_sub_batemanGrosswald_of_LSeries_mul
    {ι : Type*} [Fintype ι] {a b c : ℕ → ℂ} (α lam : ι → ℂ)
    {lamErr μ ν : ℝ} (hlam : 0 ≤ lamErr) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hmul : ∃ C : ℝ, ∀ s : ℂ, C ≤ s.re → LSeriesSummable a s ∧ LSeriesSummable b s ∧
      LSeriesSummable c s ∧ LSeries a s * LSeries b s = LSeries c s)
    (ha : (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, a n) - ∑ i : ι, α i * (x : ℂ) ^ lam i) =O[atTop]
      fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ)
    (hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b n‖) =O[atTop] fun x : ℝ ↦ x ^ ν) :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, c n) -
        ∑ i : ι, ArithmeticFunction.batemanGrosswaldCoeff b ν (α i) (lam i) * (x : ℂ) ^ lam i)
      =O[atTop] fun x : ℝ ↦ x ^ max lamErr ν *
        Real.log (x + 1) ^ ArithmeticFunction.batemanGrosswaldLogExp lam lamErr μ ν := by
  let a' : ArithmeticFunction ℂ := toArithmeticFunction a
  let b' : ArithmeticFunction ℂ := toArithmeticFunction b
  have ha' : (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, a' n) - ∑ i : ι, α i * (x : ℂ) ^ lam i) =O[atTop]
      fun x : ℝ ↦ x ^ lamErr * Real.log (x + 1) ^ μ :=
    ha.congr' (Eventually.of_forall fun _ ↦ by
      dsimp only; congr 1; exact sum_congr rfl fun n hn ↦ by
        simp [a', toArithmeticFunction, show n ≠ 0 by linarith [(mem_Icc.mp hn).1]])
      EventuallyEq.rfl
  have hb' : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖b' n‖) =O[atTop] fun x : ℝ ↦ x ^ ν :=
    hb.congr' (Eventually.of_forall fun _ ↦ sum_congr rfl fun n hn ↦ by
      simp [b', toArithmeticFunction, show n ≠ 0 by linarith [(mem_Icc.mp hn).1]]) EventuallyEq.rfl
  refine (ArithmeticFunction.isBigO_sum_Icc_mul_sub_batemanGrosswald a' b' α lam hlam hμ hν ha'
    hb').congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
  dsimp only; congr 1
  · exact sum_congr rfl fun n hn ↦
      (eq_convolution_of_LSeries_mul hmul (by linarith [(mem_Icc.mp hn).1])).symm
  · exact sum_congr rfl fun i _ ↦ by
      rw [ArithmeticFunction.batemanGrosswaldCoeff_congr
        (b := b') (b' := b) (fun {n} hn ↦ by simp [b', toArithmeticFunction, hn])]

end LSeries

/-! ### 5. Classical Specializations and Sharpness Witnesses -/

namespace ArithmeticFunction

open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

private lemma isBigO_sum_Icc_zeta_sub :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n) -
        ∑ _i : Fin 1, (1 : ℂ) * (x : ℂ) ^ (1 : ℂ)) =O[atTop]
      fun x : ℝ ↦ x ^ (0 : ℝ) * Real.log (x + 1) ^ (0 : ℝ) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, (ζ : ArithmeticFunction ℂ) n = (⌊x⌋₊ : ℂ) := by
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℂ)) fun n hn ↦ by
      simp [show n ≠ 0 by linarith [(mem_Icc.mp hn).1]]]; simp
  rw [hsum]
  simp only [univ_unique, sum_singleton, one_mul, Complex.cpow_one, Real.rpow_zero, mul_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_one]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
  linarith [Nat.lt_floor_add_one x]

private lemma isBigO_sum_Icc_norm_zeta :
    (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖(ζ : ArithmeticFunction ℂ) n‖) =O[atTop]
      fun x : ℝ ↦ x ^ (1 : ℝ) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, ‖(ζ : ArithmeticFunction ℂ) n‖ = (⌊x⌋₊ : ℝ) := by
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun n hn ↦ by
      simp [show n ≠ 0 by linarith [(mem_Icc.mp hn).1]]]; simp
  rw [hsum, one_mul, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by linarith)]
  exact Nat.floor_le (by linarith)

/-- **Divisor-count upper bound via Bateman–Grosswald**: applying
`isBigO_sum_Icc_mul_sub_batemanGrosswald` to $a = b = \zeta$ ($\lambda_0 = 1$,
$\lambda_{\mathrm{err}} = \mu = 0$, $\nu = 1$) exercises the resonant branch
$\lambda_{\mathrm{err}} < \nu = \mathrm{Re}(1)$ with $\gamma_\zeta(1, 1, 1) = 0$ and $\mu' = 1$,
yielding $\sum_{1 \le n \le x} (\zeta * \zeta)(n) = O(x \log(x + 1))$. -/
theorem isBigO_sum_Icc_zeta_mul_zeta :
    (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ((ζ : ArithmeticFunction ℂ) * ζ) n) =O[atTop]
      fun x : ℝ ↦ x * Real.log (x + 1) := by
  have h := isBigO_sum_Icc_mul_sub_batemanGrosswald (ζ : ArithmeticFunction ℂ) ζ
    (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) le_rfl le_rfl zero_le_one
    isBigO_sum_Icc_zeta_sub isBigO_sum_Icc_norm_zeta
  refine h.congr' (Eventually.of_forall fun _ ↦ by simp) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
  rw [show max (0 : ℝ) 1 = 1 by norm_num,
    batemanGrosswaldLogExp_of_lt_of_exists 0 zero_lt_one ⟨0, by simp⟩,
    Real.rpow_one, Real.rpow_one]

/-- **Sharpness of the Bateman–Grosswald logarithmic jump**: the resonant error exponent $\mu' = 1$
for $a = b = \zeta$ ($\lambda_{\mathrm{err}} = 0 < 1 = \nu = \mathrm{Re}(\lambda_0)$) cannot be
lowered to $\mu' = 0$, since $\sum_{1 \le n \le x} (\zeta * \zeta)(n) \ne O(x)$. -/
theorem not_isBigO_sum_Icc_zeta_mul_zeta_id :
    ¬ ((fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ((ζ : ArithmeticFunction ℂ) * ζ) n) =O[atTop]
      fun x : ℝ ↦ x) := by
  intro hO; obtain ⟨C, hC⟩ := hO.bound; obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC
  set N : ℕ := max 1 (max ⌈X₀⌉₊ ⌈Real.exp (C + 2)⌉₊)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (le_max_left 1 _ : 1 ≤ N)
  have hNX₀ : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hNexp : Real.exp (C + 2) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hsum_eq : ∑ n ∈ Icc 1 ⌊(N : ℝ)⌋₊, ((ζ : ArithmeticFunction ℂ) * ζ) n =
      ((∑ k ∈ Icc 1 N, ⌊(N : ℝ) / (k : ℝ)⌋₊ : ℕ) : ℂ) := by
    rw [sum_Icc_mul_eq_sum_sum (ζ : ArithmeticFunction ℂ) ζ (N : ℝ), Nat.floor_natCast]; push_cast
    refine sum_congr rfl fun k hk ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ (1 : ℂ)) fun m hm ↦ by
      simp [show m ≠ 0 by linarith [(mem_Icc.mp hm).1]]]
    simp [show k ≠ 0 by linarith [(mem_Icc.mp hk).1]]
  have hub := hX₀ (N : ℝ) hNX₀
  rw [hsum_eq, Complex.norm_natCast, Real.norm_of_nonneg hN_pos.le] at hub
  have hlb : (N : ℝ) * (Real.log (N + 1) - 1) ≤ (∑ k ∈ Icc 1 N, ⌊(N : ℝ) / (k : ℝ)⌋₊ : ℕ) := by
    push_cast
    have h1 : ∑ k ∈ Icc 1 N, ((N : ℝ) * (k : ℝ)⁻¹ - 1) ≤
        ∑ k ∈ Icc 1 N, (⌊(N : ℝ) / (k : ℝ)⌋₊ : ℝ) :=
      sum_le_sum fun k _ ↦ by
        rw [← div_eq_mul_inv]; exact (Nat.sub_one_lt_floor ((N : ℝ) / (k : ℝ))).le
    rw [sum_sub_distrib, ← mul_sum, show ∑ _k ∈ Icc 1 N, (1 : ℝ) = (N : ℝ) by simp] at h1
    have hlog := log_add_one_le_harmonic N
    rw [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc] at hlog; push_cast at hlog; nlinarith
  have hlog_ge : C + 2 ≤ Real.log (N + 1) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (C + 2)) (by linarith)
  linarith [le_of_mul_le_mul_left (by nlinarith : (N : ℝ) * (C + 1) ≤ (N : ℝ) * C) hN_pos]

/-- For any scalar $c \in \mathbb{C}$, the Bateman–Grosswald leading coefficient for
$b = c \cdot \mathbf{1}$ ($\nu = 0 < 1 = \mathrm{Re}(1)$) recovers $c$ exactly. -/
theorem batemanGrosswaldCoeff_smul_one (c : ℂ) :
    batemanGrosswaldCoeff ⇑(c • (1 : ArithmeticFunction ℂ)) 0 1 1 = c := by
  have hcoe : ⇑(c • (1 : ArithmeticFunction ℂ)) = c • LSeries.delta := by
    ext n; by_cases hn : n = 1 <;> simp [hn, LSeries.delta]
  rw [batemanGrosswaldCoeff_of_lt _ _ (by simp), one_mul, hcoe, LSeries_smul, LSeries_delta,
    Pi.one_apply, mul_one]

/-- **Main-term survival for bounded-sum multipliers**: convolving $\zeta$ with $c \cdot \mathbf{1}$
at $\nu = 0 < 1 = \mathrm{Re}(\lambda_0)$ preserves the leading term $c x$ with error
$O(\log(x + 1))$. -/
theorem isBigO_sum_Icc_zeta_mul_smul_one_sub (c : ℂ) :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, ((ζ : ArithmeticFunction ℂ) * (c • 1)) n) - c * (x : ℂ))
      =O[atTop] fun x : ℝ ↦ Real.log (x + 1) := by
  have hb : (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖(c • (1 : ArithmeticFunction ℂ)) n‖) =O[atTop]
      fun x : ℝ ↦ x ^ (0 : ℝ) := by
    refine IsBigO.of_bound ‖c‖ ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : 1 ∈ Icc 1 ⌊x⌋₊ := mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hx⟩
    have hsum : ∑ n ∈ Icc 1 ⌊x⌋₊, ‖(c • (1 : ArithmeticFunction ℂ)) n‖ = ‖c‖ := by
      rw [sum_eq_single 1]; · simp
      · intro n _ hn1; simp [hn1]
      · exact fun h ↦ (h h1).elim
    rw [hsum, Real.rpow_zero, Real.norm_of_nonneg (norm_nonneg c), norm_one, mul_one]
  refine (isBigO_sum_Icc_mul_sub_batemanGrosswald (ζ : ArithmeticFunction ℂ) (c • 1)
    (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) le_rfl le_rfl le_rfl isBigO_sum_Icc_zeta_sub hb).congr'
    (Eventually.of_forall fun _ ↦ by
      simp only [univ_unique, sum_singleton, Complex.cpow_one, batemanGrosswaldCoeff_smul_one]) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
  rw [max_self, batemanGrosswaldLogExp_of_eq _ 0 rfl, zero_add, Real.rpow_zero, Real.rpow_one,
    one_mul]

/-- At $\nu = 1 < 2 = \mathrm{Re}(2)$, the Bateman–Grosswald coefficient for $\zeta$ with amplitude
$1 / 2$ evaluates to $\frac{1}{2} \zeta(2) = \frac{\pi^2}{12}$. -/
theorem batemanGrosswaldCoeff_zeta_two :
    batemanGrosswaldCoeff ↗ζ 1 (1 / 2) 2 = (Real.pi : ℂ) ^ 2 / 12 := by
  rw [batemanGrosswaldCoeff_of_lt _ _ (by norm_num),
    LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two]; ring

/-- The Bateman–Grosswald leading coefficient $\gamma_\zeta(1, 1 / 2, 2) = \pi^2 / 12$ is strictly
nonzero. -/
theorem batemanGrosswaldCoeff_zeta_two_ne_zero :
    batemanGrosswaldCoeff ↗ζ 1 (1 / 2) 2 ≠ 0 := by
  rw [batemanGrosswaldCoeff_zeta_two]
  exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)

/-- **Bachmann's sum-of-divisors asymptotic via Bateman–Grosswald**: applying
`isBigO_sum_Icc_mul_sub_batemanGrosswald` to $\sigma_1 = \mathrm{id}_1 * \zeta$ ($\alpha_0 = 1 / 2$,
$\lambda_0 = 2$, $\lambda_{\mathrm{err}} = \nu = 1$, $\mu = 0$) yields
$\sum_{1 \le n \le x} \sigma_1(n) - \frac{\pi^2}{12} x^2 = O(x \log(x + 1))$. -/
theorem isBigO_sum_Icc_sigma_one_sub :
    (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, (σ 1 n : ℂ)) -
        ((Real.pi : ℂ) ^ 2 / 12) * (x : ℂ) ^ (2 : ℂ)) =O[atTop]
      fun x : ℝ ↦ x * Real.log (x + 1) := by
  let a : ArithmeticFunction ℂ := (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ)
  have hgauss (k : ℕ) : ∑ n ∈ Icc 1 k, (n : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ_top (Nat.succ_pos k), ih]; push_cast; ring
  have ha : (fun x : ℝ ↦ (∑ n ∈ Icc 1 ⌊x⌋₊, a n) -
      ∑ _i : Fin 1, (1 / 2 : ℂ) * (x : ℂ) ^ (2 : ℂ)) =O[atTop]
        fun x : ℝ ↦ x ^ (1 : ℝ) * Real.log (x + 1) ^ (0 : ℝ) := by
    refine IsBigO.of_bound 1 ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    set N := ⌊x⌋₊
    have hsum_a : ∑ n ∈ Icc 1 N, a n = (((N : ℝ) * ((N : ℝ) + 1) / 2 : ℝ) : ℂ) := by
      rw [sum_congr rfl (g := fun n : ℕ ↦ (n : ℂ)) fun n hn ↦ by
        simp [a, ArithmeticFunction.pow_apply, show n ≠ 0 by linarith [(mem_Icc.mp hn).1]],
        show (∑ n ∈ Icc 1 N, (n : ℂ)) = (((∑ n ∈ Icc 1 N, (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        hgauss N]
    rw [hsum_a]
    simp only [univ_unique, sum_singleton, show (x : ℂ) ^ (2 : ℂ) = ((x ^ 2 : ℝ) : ℂ) by norm_cast,
      Real.rpow_one, Real.rpow_zero, mul_one, one_mul, Real.norm_of_nonneg (by linarith : 0 ≤ x)]
    rw [show (((N : ℝ) * ((N : ℝ) + 1) / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ) =
      (((N : ℝ) * ((N : ℝ) + 1) / 2 - x ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    constructor <;> nlinarith [sq_nonneg (x - (N : ℝ)), sq_nonneg ((N : ℝ) + 1 - x)]
  have hcoeff : batemanGrosswaldCoeff ⇑(ζ : ArithmeticFunction ℂ) 1 (1 / 2) 2 =
      (Real.pi : ℂ) ^ 2 / 12 :=
    (batemanGrosswaldCoeff_congr (fun {n} hn ↦ by simp [hn]) 1 (1 / 2) 2).trans
      batemanGrosswaldCoeff_zeta_two
  have hmul_sigma (n : ℕ) : (a * (ζ : ArithmeticFunction ℂ)) n = (σ 1 n : ℂ) := by
    rw [show ((ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) * ζ) n =
      (((ArithmeticFunction.pow 1 * ζ : ArithmeticFunction ℕ) n : ℕ) : ℂ) by
        rw [← natCoe_mul, natCoe_apply], mul_comm (ArithmeticFunction.pow 1), zeta_mul_pow_eq_sigma]
  refine (isBigO_sum_Icc_mul_sub_batemanGrosswald a (ζ : ArithmeticFunction ℂ)
    (fun _ : Fin 1 ↦ 1 / 2) (fun _ : Fin 1 ↦ 2) zero_le_one le_rfl zero_le_one ha
    isBigO_sum_Icc_norm_zeta).congr'
    (Eventually.of_forall fun _ ↦ by simp only [univ_unique, sum_singleton, hmul_sigma, hcoeff]) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
  rw [max_self, batemanGrosswaldLogExp_of_eq _ 0 rfl, zero_add, Real.rpow_one, Real.rpow_one]

end ArithmeticFunction
