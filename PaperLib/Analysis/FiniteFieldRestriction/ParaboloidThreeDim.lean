module

public import PaperLib.Analysis.FiniteFieldRestriction.ThreeDimMaster

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Positivity

/-!
# Three-Dimensional Paraboloid Fourier Restriction and Extension Bounds

Unconditional strong-type Fourier restriction and extension inequalities on the three-dimensional
finite-field paraboloid $P_3 = \{(\xi, \xi \cdot \xi) : \xi \in F^2\} \subset F^2 \times F$
over finite fields $F$ of odd characteristic in which $-1$ is not a square:

* **Arbitrary finite fields** (`-1` not a square): five-regime table bound, restricted-type
  exponent $s_0 = 32 / 23$, strong-type restriction for $1 \le s < 32 / 23$, and strong-type
  extension $R^*_{P_3}(2 \to r) \le C_r$ for every $r > 32 / 9$ (including $18 / 5 - \varepsilon_0$
  with $\varepsilon_0 = 1 / 45 > 0$) with constants depending only on $r$.
* **Ring-isomorphism transport**: invariance of `paraboloidExt`, `paraboloidLpNorm`, `ffLpNorm`,
  `IsSquare (-1)`, and `AddChar.IsPrimitive` under ring isomorphisms $\varphi : F \simeq+* F'$.
* **Witnesses and necessity**: active `ZMod 3` witness at $r = 4$, and an asymptotic
  isotropic-line Knapp counterexample over primes $p \equiv 1 \pmod{4}$ proving that
  `¬ IsSquare (-1)` is necessary for every extension bound $R^*_{P_3}(2 \to r) \lesssim_r 1$ with
  $0 < r < 4$.

## Main declarations

* `FiniteFieldRestriction.arbitraryFieldTableTerm`,
  `FiniteFieldRestriction.arbitraryFieldTableTerm_def`,
  `FiniteFieldRestriction.arbitraryFieldTableTerm_zero_zero`,
  `FiniteFieldRestriction.arbitraryFieldTableTerm_nonneg`,
  `FiniteFieldRestriction.arbitraryFieldTableTerm_le_rpow_23_32`,
  `FiniteFieldRestriction.masterBoundRHS_le_regime_two`,
  `FiniteFieldRestriction.masterBoundRHS_le_regime_three`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_regime_one`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_regime_four`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_regime_five`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_arbitraryFieldTable_of_regular`,
  `FiniteFieldRestriction.arbitraryFieldTableConst`,
  `FiniteFieldRestriction.arbitraryFieldTableConst_def`,
  `FiniteFieldRestriction.arbitraryFieldTableConst_apply`,
  `FiniteFieldRestriction.arbitraryFieldTableConst_pos`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_arbitraryFieldTable`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_rpow_23_32`,
  `FiniteFieldRestriction.paraboloidLpNorm_ffFourier_le_of_lt_32_23`,
  `FiniteFieldRestriction.paraboloidExt_le_of_gt_32_9`,
  `FiniteFieldRestriction.paraboloidExt_three_dim_le_of_gt_32_9`,
  `FiniteFieldRestriction.exists_eps_paraboloidExt_three_dim_le_18_5_sub`: five-regime
  arbitrary-field table and unconditional $r > 32 / 9$ (and $18 / 5 - \varepsilon_0$) extension
  theorems.
* `FiniteFieldRestriction.ringChar_ne_two_of_not_isSquare`,
  `FiniteFieldRestriction.isSquare_neg_one_ringEquiv_iff`,
  `FiniteFieldRestriction.isPrimitive_compRingEquiv_iff`,
  `FiniteFieldRestriction.dotProd_comp_ringEquiv`,
  `FiniteFieldRestriction.dotProdExt_comp_ringEquiv`,
  `FiniteFieldRestriction.paraboloidExt_comp_ringEquiv`,
  `FiniteFieldRestriction.ffLpNorm_comp_equiv`,
  `FiniteFieldRestriction.paraboloidLpNorm_comp_ringEquiv`,
  `FiniteFieldRestriction.paraboloidExt_bound_of_ringEquiv`: ring-isomorphism transport API.
* `FiniteFieldRestriction.paraboloidExt_zmod3_four`,
  `FiniteFieldRestriction.exists_isotropicLine_paraboloidExt_counterexample`: nontrivial `ZMod 3`
  witness and necessity counterexample for `¬ IsSquare (-1)`.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators
open Finset FiniteFieldIncidence

namespace FiniteFieldRestriction

/-! ### 1. Five-Regime Arbitrary-Field Table and Unconditional `r > 32 / 9` Restriction -/

section ArbitraryFieldTable

/-- The five-regime piecewise bound for `‖ĝ‖_{L^2(P_3, dσ)}` over an arbitrary finite field of
order `q` in which `-1` is not a square. -/
noncomputable def arbitraryFieldTableTerm (q N : ℝ) : ℝ :=
  if N ≤ q ^ (12 / 7 : ℝ) then
    N * q ^ (-1 / 2 : ℝ)
  else if N ≤ q ^ (9 / 5 : ℝ) then
    N ^ (17 / 24 : ℝ)
  else if N ≤ q ^ (2 : ℝ) then
    q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ)
  else if N ≤ q ^ (5 / 2 : ℝ) then
    q ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ)
  else
    q ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)

theorem arbitraryFieldTableTerm_def (q N : ℝ) :
    arbitraryFieldTableTerm q N =
      if N ≤ q ^ (12 / 7 : ℝ) then
        N * q ^ (-1 / 2 : ℝ)
      else if N ≤ q ^ (9 / 5 : ℝ) then
        N ^ (17 / 24 : ℝ)
      else if N ≤ q ^ (2 : ℝ) then
        q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ)
      else if N ≤ q ^ (5 / 2 : ℝ) then
        q ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ)
      else
        q ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := rfl

@[simp] theorem arbitraryFieldTableTerm_zero_zero : arbitraryFieldTableTerm 0 0 = 0 := by
  simp [arbitraryFieldTableTerm]

/-- Nonnegativity of `arbitraryFieldTableTerm q N` when `0 ≤ q` and `0 ≤ N`. -/
theorem arbitraryFieldTableTerm_nonneg {q N : ℝ} (hq : 0 ≤ q) (hN : 0 ≤ N) :
    0 ≤ arbitraryFieldTableTerm q N := by
  rw [arbitraryFieldTableTerm_def]; split_ifs <;> positivity

/-- Every regime in `arbitraryFieldTableTerm` is bounded by `N^(23/32)` whenever `0 < q` and
`N = 0 ∨ 1 ≤ N`, corresponding to `s₀ = 32 / 23` and `r > 32 / 9`. -/
theorem arbitraryFieldTableTerm_le_rpow_23_32 {q N : ℝ} (hq : 0 < q) (hN : N = 0 ∨ 1 ≤ N) :
    arbitraryFieldTableTerm q N ≤ N ^ (23 / 32 : ℝ) := by
  rcases hN with rfl | hN1
  · rw [arbitraryFieldTableTerm_def]
    have h0 : (0 : ℝ) ≤ q ^ (12 / 7 : ℝ) := by positivity
    simp [h0, Real.zero_rpow]
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  rw [arbitraryFieldTableTerm_def]
  split_ifs with h1 h2 h3 h4
  · have hq_le : N ^ (7 / 12 : ℝ) ≤ q :=
      (Real.rpow_le_rpow hN_pos.le h1 (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hq.le]; norm_num)
    have hq_inv : q ^ (-1 / 2 : ℝ) ≤ (N ^ (7 / 12 : ℝ)) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq_le (by norm_num)
    calc
      N * q ^ (-1 / 2 : ℝ)
        ≤ N ^ (1 : ℝ) * (N ^ (7 / 12 : ℝ)) ^ (-1 / 2 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hq_inv hN_pos.le
      _ = N ^ (17 / 24 : ℝ) := by rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ N ^ (23 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  · have hq_le : N ^ (1 / 2 : ℝ) ≤ q :=
      (Real.rpow_le_rpow hN_pos.le h3 (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hq.le]; norm_num)
    have hq_inv : q ^ (-3 / 16 : ℝ) ≤ (N ^ (1 / 2 : ℝ)) ^ (-3 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq_le (by norm_num)
    calc
      q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ)
        ≤ (N ^ (1 / 2 : ℝ)) ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hq_inv (by positivity)
      _ = N ^ (23 / 32 : ℝ) := by rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
  · have hq_lt : q ≤ N ^ (1 / 2 : ℝ) := by
      calc
        q = (q ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hq.le]; norm_num
        _ ≤ N ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (not_le.mp h3).le (by positivity)
    calc
      q ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ)
        ≤ (N ^ (1 / 2 : ℝ)) ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq.le hq_lt (by positivity)) (by positivity)
      _ = N ^ (23 / 32 : ℝ) := by rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
  · have hq_lt : q ≤ N ^ (2 / 5 : ℝ) := by
      calc
        q = (q ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by rw [← Real.rpow_mul hq.le]; norm_num
        _ ≤ N ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) (not_le.mp h4).le (by positivity)
    calc
      q ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)
        ≤ (N ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hq.le hq_lt (by positivity)) (by positivity)
      _ = N ^ (7 / 10 : ℝ) := by rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ N ^ (23 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- Second regime dominance: for `1 ≤ q` and `q^(12/7) ≤ N ≤ q^(9/5)`,
`masterBoundRHS q N ≤ 5 * N^(17/24)`. -/
theorem masterBoundRHS_le_regime_two {q N : ℝ} (hq : 1 ≤ q)
    (hlow : q ^ (12 / 7 : ℝ) ≤ N) (hupp : N ≤ q ^ (9 / 5 : ℝ)) :
    masterBoundRHS q N ≤ 5 * N ^ (17 / 24 : ℝ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hN1 : 1 ≤ N := (Real.one_le_rpow hq (by positivity)).trans hlow
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have ht1 : N ^ (1 / 2 : ℝ) ≤ N ^ (17 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have ht2 : N ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) ≤ N ^ (17 / 24 : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num))
      (by positivity)).trans <| by
      rw [mul_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have ht3 : q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ) ≤ N ^ (17 / 24 : ℝ) := by
    have hN_48 : N ^ (5 / 48 : ℝ) ≤ q ^ (3 / 16 : ℝ) :=
      (Real.rpow_le_rpow hN_pos.le hupp (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hq_pos.le]; norm_num)
    calc
      q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ)
        = q ^ (-3 / 16 : ℝ) * N ^ (5 / 48 : ℝ) * N ^ (17 / 24 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ q ^ (-3 / 16 : ℝ) * q ^ (3 / 16 : ℝ) * N ^ (17 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_48 (by positivity))
            (by positivity)
      _ = N ^ (17 / 24 : ℝ) := by
          rw [← Real.rpow_add hq_pos, show (-3 / 16 : ℝ) + 3 / 16 = 0 by norm_num, Real.rpow_zero,
            one_mul]
  have ht5 : q ^ (1 / 8 : ℝ) * N ^ (5 / 8 : ℝ) ≤ N ^ (17 / 24 : ℝ) := by
    have hq_18 : q ^ (1 / 8 : ℝ) ≤ N ^ (7 / 96 : ℝ) := by
      calc
        q ^ (1 / 8 : ℝ) = (q ^ (12 / 7 : ℝ)) ^ (7 / 96 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]; norm_num
        _ ≤ N ^ (7 / 96 : ℝ) := Real.rpow_le_rpow (by positivity) hlow (by positivity)
    calc
      q ^ (1 / 8 : ℝ) * N ^ (5 / 8 : ℝ)
        ≤ N ^ (7 / 96 : ℝ) * N ^ (5 / 8 : ℝ) := mul_le_mul_of_nonneg_right hq_18 (by positivity)
      _ = N ^ (67 / 96 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ N ^ (17 / 24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [masterBoundRHS_def]; linarith

/-- Third regime dominance: for `1 ≤ q` and `q^(9/5) ≤ N`,
`masterBoundRHS q N ≤ 5 * (q^(-3/16) * N^(13/16))`. -/
theorem masterBoundRHS_le_regime_three {q N : ℝ} (hq : 1 ≤ q) (hlow : q ^ (9 / 5 : ℝ) ≤ N) :
    masterBoundRHS q N ≤ 5 * (q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hN1 : 1 ≤ N := (Real.one_le_rpow hq (by positivity)).trans hlow
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hlow127 : q ^ (12 / 7 : ℝ) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hq (by norm_num)).trans hlow
  have h1724_le : N ^ (17 / 24 : ℝ) ≤ q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ) := by
    have hq_316 : q ^ (3 / 16 : ℝ) ≤ N ^ (5 / 48 : ℝ) := by
      calc
        q ^ (3 / 16 : ℝ) = (q ^ (9 / 5 : ℝ)) ^ (5 / 48 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]; norm_num
        _ ≤ N ^ (5 / 48 : ℝ) := Real.rpow_le_rpow (by positivity) hlow (by positivity)
    calc
      N ^ (17 / 24 : ℝ)
        = (q ^ (-3 / 16 : ℝ) * q ^ (3 / 16 : ℝ)) * N ^ (17 / 24 : ℝ) := by
          rw [← Real.rpow_add hq_pos, show (-3 / 16 : ℝ) + 3 / 16 = 0 by norm_num, Real.rpow_zero,
            one_mul]
      _ ≤ (q ^ (-3 / 16 : ℝ) * N ^ (5 / 48 : ℝ)) * N ^ (17 / 24 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_316 (by positivity))
            (by positivity)
      _ = q ^ (-3 / 16 : ℝ) * N ^ (13 / 16 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; norm_num
  have ht1 : N ^ (1 / 2 : ℝ) ≤ N ^ (17 / 24 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have ht2 : N ^ (11 / 16 : ℝ) * q ^ (-1 / 8 : ℝ) ≤ N ^ (17 / 24 : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num))
      (by positivity)).trans <| by
      rw [mul_one]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have ht5 : q ^ (1 / 8 : ℝ) * N ^ (5 / 8 : ℝ) ≤ N ^ (17 / 24 : ℝ) := by
    have hq_18 : q ^ (1 / 8 : ℝ) ≤ N ^ (7 / 96 : ℝ) := by
      calc
        q ^ (1 / 8 : ℝ) = (q ^ (12 / 7 : ℝ)) ^ (7 / 96 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]; norm_num
        _ ≤ N ^ (7 / 96 : ℝ) := Real.rpow_le_rpow (by positivity) hlow127 (by positivity)
    calc
      q ^ (1 / 8 : ℝ) * N ^ (5 / 8 : ℝ)
        ≤ N ^ (7 / 96 : ℝ) * N ^ (5 / 8 : ℝ) := mul_le_mul_of_nonneg_right hq_18 (by positivity)
      _ = N ^ (67 / 96 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
      _ ≤ N ^ (17 / 24 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [masterBoundRHS_def]; linarith

section ArbitraryFieldEstimates

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- First regime bound (Stein--Tomas): for any finite field of odd characteristic and any `g`
supported on `G` with `‖g x‖ ≤ M`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ M |G|^(1/2) + M (|G| |F|^(-1/2))`. -/
theorem paraboloidLpNorm_two_ffFourier_le_regime_one
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * (G.card : ℝ) ^ (1 / 2 : ℝ) +
        M * ((G.card : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hst := paraboloidLpNorm_two_ffFourier_le_add_ffLpNorm_one (m := 2) hF he g
  rw [show -((2 : ℕ) : ℝ) / 4 = -1 / 2 by norm_num] at hst
  have hg2 : ffLpNorm 2 g ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ) :=
    ffLpNorm_le_of_support_bound (by norm_num) hM hg
  have hg1 : ffLpNorm 1 g ≤ M * (G.card : ℝ) := by
    simpa using ffLpNorm_le_of_support_bound (r := 1) (by norm_num) hM hg
  have hmul : (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ) * ffLpNorm 1 g ≤
      M * ((G.card : ℝ) * (Fintype.card F : ℝ) ^ (-1 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_left hg1 (by positivity)).trans_eq (by ring)
  linarith

/-- Fourth regime bound (Vinh slice-rectangle estimate): unconditionally over any finite field of
odd characteristic where `-1` is not a square (with no dyadic decomposition required), for any `G`
with `|G| ≤ |F|^(5/2)` and `‖g x‖ ≤ M · 1_G(x)`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ 8 M (|F|^(3/16) |G|^(5/8))`. -/
theorem paraboloidLpNorm_two_ffFourier_le_regime_four
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0)
    (hupp : (G.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (5 / 2 : ℝ)) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      8 * M * ((Fintype.card F : ℝ) ^ (3 / 16 : ℝ) * (G.card : ℝ) ^ (5 / 8 : ℝ)) :=
  paraboloidLpNorm_two_ffFourier_le_vinh_rpow_five_eighths hF hns he hM hg hupp

/-- Fifth regime bound (Parseval): for any primitive character `e` and `g` supported on `G` with
`‖g x‖ ≤ M`, `‖ĝ‖_{L^2(P_3, dσ)} ≤ M (|F|^(1/2) |G|^(1/2))`. -/
theorem paraboloidLpNorm_two_ffFourier_le_regime_five
    {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 2 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      M * ((Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * (G.card : ℝ) ^ (1 / 2 : ℝ)) := by
  have hp := paraboloidLpNorm_two_ffFourier_le (m := 2) he g
  have hg2 : ffLpNorm 2 g ≤ M * (G.card : ℝ) ^ (1 / 2 : ℝ) :=
    ffLpNorm_le_of_support_bound (by norm_num) hM hg
  exact (hp.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))).trans_eq (by ring)

/-- Single-piece five-regime arbitrary-field table bound (with zero logarithmic or `|F|^ε` loss):
for a dyadically reduced support `G` with comparable slice sizes `(w, m)` and common `c`-regularity
(`1 ≤ c`, `-1` not a square),
`‖ĝ‖_{L^2(P_3, dσ)} ≤ 10 c M (|G|^(1/2) + arbitraryFieldTableTerm(|F|, |G|))`. -/
theorem paraboloidLpNorm_two_ffFourier_le_arbitraryFieldTable_of_regular
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 2 → F) × F)} {w : ℕ} {m c M : ℝ}
    (hm : 0 ≤ m) (hc : 1 ≤ c) (hM : 0 ≤ M)
    (hcomp : HasComparableSliceSizes G w m) (hreg : HasCommonRegularity G c)
    {g : (Fin 2 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      10 * c * M *
        ((G.card : ℝ) ^ (1 / 2 : ℝ) + arbitraryFieldTableTerm (Fintype.card F) G.card) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hcG_nn : 0 ≤ cG ^ (1 / 2 : ℝ) := by positivity
  have hM10 : M ≤ 10 * c * M := by nlinarith
  have h8M10 : 8 * M ≤ 10 * c * M := by nlinarith
  rw [arbitraryFieldTableTerm_def]
  split_ifs with h1 h2 h3 h4
  · have hreg1 : paraboloidLpNorm 2 (ffFourier e g) ≤
        M * cG ^ (1 / 2 : ℝ) + M * (cG * q ^ (-1 / 2 : ℝ)) :=
      paraboloidLpNorm_two_ffFourier_le_regime_one hF he hM hg
    have ht_nn : 0 ≤ cG * q ^ (-1 / 2 : ℝ) := by positivity
    nlinarith
  · have hmb := paraboloidLpNorm_two_ffFourier_le_masterBound hF hns he hm hc hM hcomp hreg hg
    have hr2 := masterBoundRHS_le_regime_two hq1 (not_le.mp h1).le h2
    have hmul := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ 2 * c * M by positivity)
    nlinarith [show 0 ≤ 10 * c * M * cG ^ (1 / 2 : ℝ) by positivity]
  · have hmb := paraboloidLpNorm_two_ffFourier_le_masterBound hF hns he hm hc hM hcomp hreg hg
    have hr3 := masterBoundRHS_le_regime_three hq1 (not_le.mp h2).le
    have hmul := mul_le_mul_of_nonneg_left hr3 (show 0 ≤ 2 * c * M by positivity)
    nlinarith [show 0 ≤ 10 * c * M * cG ^ (1 / 2 : ℝ) by positivity]
  · have hr4 : paraboloidLpNorm 2 (ffFourier e g) ≤ 8 * M * (q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ)) :=
      paraboloidLpNorm_two_ffFourier_le_regime_four hF hns he hM hg h4
    have ht_nn : 0 ≤ q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) := by positivity
    nlinarith [show 0 ≤ 10 * c * M * cG ^ (1 / 2 : ℝ) by positivity]
  · have hr5 : paraboloidLpNorm 2 (ffFourier e g) ≤ M * (q ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ)) :=
      paraboloidLpNorm_two_ffFourier_le_regime_five he hM hg
    have ht_nn : 0 ≤ q ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ) := by positivity
    nlinarith [show 0 ≤ 10 * c * M * cG ^ (1 / 2 : ℝ) by positivity]

/-- Explicit field-independent constant `40 (12 / ε + 2)^3` in the general-support arbitrary-field
five-regime table bound. -/
noncomputable def arbitraryFieldTableConst (ε : ℝ) : ℝ :=
  40 * (12 / ε + 2) ^ 3

theorem arbitraryFieldTableConst_def (ε : ℝ) :
    arbitraryFieldTableConst ε = 40 * (12 / ε + 2) ^ 3 := rfl

@[simp] theorem arbitraryFieldTableConst_apply (ε : ℝ) :
    arbitraryFieldTableConst ε = 40 * (12 / ε + 2) ^ 3 := rfl

/-- Positivity of `arbitraryFieldTableConst ε` for `ε > 0`. -/
theorem arbitraryFieldTableConst_pos {ε : ℝ} (hε : 0 < ε) :
    0 < arbitraryFieldTableConst ε := by
  rw [arbitraryFieldTableConst_def]; positivity

/-- **Unconditional five-regime arbitrary-field table bound**: for every finite field `F` of odd
characteristic where `-1` is not a square, every `ε > 0`, and every `g` supported on `G` with
`‖g x‖ ≤ M`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ arbitraryFieldTableConst ε * M * |F|^ε * (|G|^(1/2) + table(|F|, |G|))`. -/
theorem paraboloidLpNorm_two_ffFourier_le_arbitraryFieldTable
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {ε : ℝ} (hε : 0 < ε) {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M)
    {g : (Fin 2 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      arbitraryFieldTableConst ε * M * (Fintype.card F : ℝ) ^ ε *
        ((G.card : ℝ) ^ (1 / 2 : ℝ) + arbitraryFieldTableTerm (Fintype.card F) G.card) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr hq_pos
  have hqε : 1 ≤ q ^ ε := Real.one_le_rpow hq1 hε.le
  have hC_ge8 : 8 ≤ arbitraryFieldTableConst ε := by
    rw [arbitraryFieldTableConst_def]
    have h2 : (2 : ℝ) ^ 3 ≤ (12 / ε + 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [show 0 < 12 / ε by positivity]) 3
    nlinarith
  have hCM_ge8 : 8 * M ≤ arbitraryFieldTableConst ε * M * q ^ ε := by
    have h1 : 8 * M ≤ arbitraryFieldTableConst ε * M := mul_le_mul_of_nonneg_right hC_ge8 hM
    exact h1.trans (le_mul_of_one_le_right (by positivity) hqε)
  rw [arbitraryFieldTableTerm_def]
  split_ifs with h1 h2 h3 h4
  · have hr1 := paraboloidLpNorm_two_ffFourier_le_regime_one hF he hM hg
    have ht_nn : 0 ≤ cG * q ^ (-1 / 2 : ℝ) := by positivity
    nlinarith [show 0 ≤ cG ^ (1 / 2 : ℝ) by positivity]
  · have hmb := paraboloidLpNorm_two_ffFourier_le_masterBound_general hF hns he hM hg
    have hr2 := masterBoundRHS_le_regime_two hq1 (not_le.mp h1).le h2
    have hlog := nat_log_two_sq_add_two_cube_le_rpow hq_pos hε
    have hm1 :
        8 * M * ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 * masterBoundRHS q cG ≤
          arbitraryFieldTableConst ε * M * q ^ ε * cG ^ (17 / 24 : ℝ) := by
      calc
        8 * M * ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 * masterBoundRHS q cG
          ≤ 8 * M * ((12 / ε + 2) ^ 3 * q ^ ε) * (5 * cG ^ (17 / 24 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) hr2
              (masterBoundRHS_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        _ = arbitraryFieldTableConst ε * M * q ^ ε * cG ^ (17 / 24 : ℝ) := by
            rw [arbitraryFieldTableConst_def]; ring
    have hextra : 0 ≤ arbitraryFieldTableConst ε * M * q ^ ε * cG ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (arbitraryFieldTableConst_pos hε).le hM) (by positivity))
        (by positivity)
    linarith
  · have hmb := paraboloidLpNorm_two_ffFourier_le_masterBound_general hF hns he hM hg
    have hr3 := masterBoundRHS_le_regime_three hq1 (not_le.mp h2).le
    have hlog := nat_log_two_sq_add_two_cube_le_rpow hq_pos hε
    have hm1 :
        8 * M * ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 * masterBoundRHS q cG ≤
          arbitraryFieldTableConst ε * M * q ^ ε * (q ^ (-3 / 16 : ℝ) * cG ^ (13 / 16 : ℝ)) := by
      calc
        8 * M * ((Nat.log 2 (Fintype.card F ^ 2) + 2 : ℕ) : ℝ) ^ 3 * masterBoundRHS q cG
          ≤ 8 * M * ((12 / ε + 2) ^ 3 * q ^ ε) *
              (5 * (q ^ (-3 / 16 : ℝ) * cG ^ (13 / 16 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) hr3
              (masterBoundRHS_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
        _ = arbitraryFieldTableConst ε * M * q ^ ε * (q ^ (-3 / 16 : ℝ) * cG ^ (13 / 16 : ℝ)) := by
            rw [arbitraryFieldTableConst_def]; ring
    have hextra : 0 ≤ arbitraryFieldTableConst ε * M * q ^ ε * cG ^ (1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (arbitraryFieldTableConst_pos hε).le hM) (by positivity))
        (by positivity)
    linarith
  · have hr4 := paraboloidLpNorm_two_ffFourier_le_regime_four hF hns he hM hg h4
    have ht_nn : 0 ≤ q ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) := by positivity
    nlinarith [show 0 ≤ cG ^ (1 / 2 : ℝ) by positivity]
  · have hr5 := paraboloidLpNorm_two_ffFourier_le_regime_five he hM hg
    have ht_nn : 0 ≤ q ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ) := by positivity
    nlinarith [show 0 ≤ cG ^ (1 / 2 : ℝ) by positivity]

/-- Unconditional restricted-type bound with exponent `23 / 32` (`s₀ = 32 / 23`): for every finite
field `F` of odd characteristic where `-1` is not a square and every `ε > 0`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ 2 * arbitraryFieldTableConst ε * M * |F|^ε * |G|^(23/32)`. -/
theorem paraboloidLpNorm_two_ffFourier_le_rpow_23_32
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {ε : ℝ} (hε : 0 < ε) {G : Finset ((Fin 2 → F) × F)} {M : ℝ} (hM : 0 ≤ M)
    {g : (Fin 2 → F) × F → ℂ} (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      2 * arbitraryFieldTableConst ε * M * (Fintype.card F : ℝ) ^ ε *
        (G.card : ℝ) ^ (23 / 32 : ℝ) := by
  have h1 := paraboloidLpNorm_two_ffFourier_le_arbitraryFieldTable hF hns he hε hM hg
  have hcard_disj : (G.card : ℝ) = 0 ∨ (1 : ℝ) ≤ (G.card : ℝ) := by
    rcases Nat.eq_zero_or_pos G.card with h0 | hpos
    · exact Or.inl (by simp [h0])
    · exact Or.inr (Nat.one_le_cast.mpr hpos)
  have htab_le := arbitraryFieldTableTerm_le_rpow_23_32
    (Nat.cast_pos.mpr (Fintype.card_pos (α := F))) hcard_disj
  have hhalf_le : (G.card : ℝ) ^ (1 / 2 : ℝ) ≤ (G.card : ℝ) ^ (23 / 32 : ℝ) := by
    rcases hcard_disj with h0 | h1'
    · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_le h1' (by norm_num)
  have hCε : 0 ≤ arbitraryFieldTableConst ε * M * (Fintype.card F : ℝ) ^ ε :=
    mul_nonneg (mul_nonneg (arbitraryFieldTableConst_pos hε).le hM) (by positivity)
  calc
    paraboloidLpNorm 2 (ffFourier e g)
      ≤ arbitraryFieldTableConst ε * M * (Fintype.card F : ℝ) ^ ε *
          ((G.card : ℝ) ^ (1 / 2 : ℝ) + arbitraryFieldTableTerm (Fintype.card F) G.card) := h1
    _ ≤ arbitraryFieldTableConst ε * M * (Fintype.card F : ℝ) ^ ε *
          (2 * (G.card : ℝ) ^ (23 / 32 : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hCε
    _ = 2 * arbitraryFieldTableConst ε * M * (Fintype.card F : ℝ) ^ ε *
          (G.card : ℝ) ^ (23 / 32 : ℝ) := by ring

private lemma le_ite_two_of_support {α : Type*} [DecidableEq α] {G : Finset α} {g : α → ℂ}
    (hsupp : ∀ x ∉ G, g x = 0) (hbound : ∀ x ∈ G, (1 / 2 : ℝ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ 2) (x : α) :
    ‖g x‖ ≤ if x ∈ G then (2 : ℝ) else 0 := by
  split_ifs with hx
  · exact (hbound x hx).2
  · simp [hsupp x hx]

/-- **Unconditional strong-type paraboloid restriction bound** for `1 ≤ s < 32 / 23` over every
finite field of odd characteristic in which `-1` is not a square, with constant independent of
`|F|`. -/
theorem paraboloidLpNorm_ffFourier_le_of_lt_32_23
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {s : ℝ} (hs : 1 ≤ s) (hss₀ : s < 32 / 23) (g : (Fin 2 → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤
      epsRemovalConst (32 / 23) s
        (4 * arbitraryFieldTableConst (epsRemovalExponent 2 (32 / 23) s)) * ffLpNorm s g := by
  refine paraboloidLpNorm_two_ffFourier_le_of_eps_bound (by norm_num) hF he hs hss₀
    (by linarith) (fun ε ↦ 4 * arbitraryFieldTableConst ε)
    (fun ε hε ↦ mul_nonneg (by norm_num) (arbitraryFieldTableConst_pos hε).le)
    (fun ε hε G g₀ hsupp hbound ↦ ?_) g
  rw [show (1 : ℝ) / (32 / 23 : ℝ) = 23 / 32 by norm_num]
  have h := paraboloidLpNorm_two_ffFourier_le_rpow_23_32 hF hns he hε (by norm_num : (0 : ℝ) ≤ 2)
    (le_ite_two_of_support hsupp hbound)
  exact h.trans_eq (by ring)

private lemma holderConjugate_div_sub_one {r : ℝ} (hr : 1 < r) :
    r.HolderConjugate (r / (r - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hr, ?_⟩
  have hr0 : r ≠ 0 := (lt_trans zero_lt_one hr).ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp [hr0, hr1]; ring

/-- **Explicit-constant strong-type paraboloid extension bound** `R*(2 → r) ≲_r 1` for every
`r > 32 / 9` over arbitrary finite fields of odd characteristic in which `-1` is not a square,
with explicit constant independent of `|F|`. -/
theorem paraboloidExt_le_of_gt_32_9
    (hF : ringChar F ≠ 2) (hns : ¬ IsSquare (-1 : F)) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {r : ℝ} (hr : 32 / 9 < r) (f : (Fin 2 → F) × F → ℂ) :
    ffLpNorm r (paraboloidExt e f) ≤
      epsRemovalConst (32 / 23) (r / (r - 1))
        (4 * arbitraryFieldTableConst (epsRemovalExponent 2 (32 / 23) (r / (r - 1)))) *
        paraboloidLpNorm 2 f := by
  have hr1 : 1 < r := by linarith
  have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr'_ge1 : 1 ≤ r / (r - 1) := (one_le_div hsub_pos).mpr (by linarith)
  have hr'_lt : r / (r - 1) < 32 / 23 := (div_lt_iff₀ hsub_pos).mpr (by linarith)
  have hε : 0 < epsRemovalExponent 2 (32 / 23) (r / (r - 1)) :=
    epsRemovalExponent_pos (by norm_num) hr'_ge1 hr'_lt (by linarith)
  have hC : 0 ≤ epsRemovalConst (32 / 23) (r / (r - 1))
      (4 * arbitraryFieldTableConst (epsRemovalExponent 2 (32 / 23) (r / (r - 1)))) :=
    (epsRemovalConst_pos hr'_ge1 hr'_lt (by linarith)
      (mul_nonneg (by norm_num) (arbitraryFieldTableConst_pos hε).le)).le
  exact (paraboloidExt_bound_iff_ffFourier_bound e (holderConjugate_div_sub_one hr1) hC).mpr
    (paraboloidLpNorm_ffFourier_le_of_lt_32_23 hF hns he hr'_ge1 hr'_lt) f

end ArbitraryFieldEstimates

/-- **Unconditional strong-type 3D paraboloid extension bound** for every `r > 32 / 9` over
arbitrary finite fields of odd characteristic in which `-1` is not a square, with a positive
constant `C_r` depending only on `r`. -/
theorem paraboloidExt_three_dim_le_of_gt_32_9 {r : ℝ} (hr : 32 / 9 < r) :
    ∃ C_r > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
      ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 2 → F) × F → ℂ,
        ffLpNorm r (paraboloidExt e f) ≤ C_r * paraboloidLpNorm 2 f := by
  have hr1 : 1 < r := by linarith
  have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr'_ge1 : 1 ≤ r / (r - 1) := (one_le_div hsub_pos).mpr (by linarith)
  have hr'_lt : r / (r - 1) < 32 / 23 := (div_lt_iff₀ hsub_pos).mpr (by linarith)
  have hε : 0 < epsRemovalExponent 2 (32 / 23) (r / (r - 1)) :=
    epsRemovalExponent_pos (by norm_num) hr'_ge1 hr'_lt (by linarith)
  refine ⟨epsRemovalConst (32 / 23) (r / (r - 1))
      (4 * arbitraryFieldTableConst (epsRemovalExponent 2 (32 / 23) (r / (r - 1)))),
    epsRemovalConst_pos hr'_ge1 hr'_lt (by linarith)
      (mul_nonneg (by norm_num) (arbitraryFieldTableConst_pos hε).le),
    fun {F} _ _ _ hF hns {e} he f ↦ paraboloidExt_le_of_gt_32_9 hF hns he hr f⟩

/-- **Unconditional improvement past the `18 / 5` Stein--Tomas exponent**: there exists
`ε₀ > 0` (`ε₀ = 1 / 45`) such that `18 / 5 - ε₀ > 32 / 9` and `R*(2 → 18 / 5 - ε₀) ≤ C`
uniformly over all finite fields of odd characteristic in which `-1` is not a square. -/
theorem exists_eps_paraboloidExt_three_dim_le_18_5_sub :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), 18 / 5 - ε₀ > 32 / 9 ∧
      ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        ringChar F ≠ 2 → ¬ IsSquare (-1 : F) →
        ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        ∀ f : (Fin 2 → F) × F → ℂ,
          ffLpNorm (18 / 5 - ε₀) (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ :=
    paraboloidExt_three_dim_le_of_gt_32_9 (r := 18 / 5 - 1 / 45) (by norm_num)
  exact ⟨1 / 45, by norm_num, C, hC, by norm_num, hbound⟩

end ArbitraryFieldTable

/-! ### 2. Ring-Isomorphism Transport -/

section RingEquivTransfer

/-- In any ring where `-1` is not a square, the ring characteristic is not `2`. -/
theorem ringChar_ne_two_of_not_isSquare {F : Type*} [Ring F]
    (hns : ¬ IsSquare (-1 : F)) : ringChar F ≠ 2 := by
  intro h2
  have htwo : (2 : F) = 0 := by
    rw [← Nat.cast_two, CharP.cast_eq_zero_iff F (ringChar F) 2, h2]
  have hneg : (-1 : F) = 1 :=
    (eq_neg_of_add_eq_zero_left (one_add_one_eq_two.trans htwo)).symm
  exact hns ⟨1, by rw [hneg, mul_one]⟩

/-- A ring isomorphism preserves whether `-1` is a square. -/
theorem isSquare_neg_one_ringEquiv_iff {F F' : Type*} [Ring F] [Ring F'] (φ : F ≃+* F') :
    IsSquare (-1 : F') ↔ IsSquare (-1 : F) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm y, ?_⟩
    apply φ.injective
    rw [map_mul, φ.apply_symm_apply, ← hy, map_neg, map_one]
  · rintro ⟨x, hx⟩
    refine ⟨φ x, ?_⟩
    rw [← map_mul, ← hx, map_neg, map_one]

/-- Precomposing an additive character by the additive map of a ring isomorphism preserves
primitivity. -/
theorem isPrimitive_compRingEquiv_iff {F F' M : Type*} [CommRing F] [CommRing F'] [CommMonoid M]
    (φ : F ≃+* F') (e : AddChar F' M) :
    (e.compAddMonoidHom φ.toAddMonoidHom).IsPrimitive ↔ e.IsPrimitive := by
  have hshift : ∀ a : F,
      AddChar.mulShift (e.compAddMonoidHom φ.toAddMonoidHom) a =
        (AddChar.mulShift e (φ a)).compAddMonoidHom φ.toAddMonoidHom := fun a ↦ by
    ext x
    simp [AddChar.mulShift_apply, map_mul]
  have h1 : (1 : AddChar F' M).compAddMonoidHom φ.toAddMonoidHom = 1 := by
    ext x
    simp
  constructor
  · intro h b hb
    have ha : φ.symm b ≠ 0 := fun hz ↦ hb (by simpa [hz] using (φ.apply_symm_apply b).symm)
    have hne := h ha
    rw [hshift, φ.apply_symm_apply, ← h1] at hne
    exact fun eq1 ↦ hne (by rw [eq1])
  · intro h a ha
    have hb : φ a ≠ 0 := fun hz ↦ ha (φ.injective (hz.trans (map_zero φ).symm))
    have hne := h hb
    rw [hshift, ← h1]
    exact (AddChar.compAddMonoidHom_injective_left φ.toAddMonoidHom φ.surjective).ne hne

/-- Preservation of `dotProd` under a ring isomorphism `φ : F ≃+* F'`. -/
theorem dotProd_comp_ringEquiv {F F' : Type*} [CommSemiring F] [CommSemiring F'] {m : ℕ}
    (φ : F ≃+* F') (u v : Fin m → F) :
    dotProd (fun i ↦ φ (u i)) (fun i ↦ φ (v i)) = φ (dotProd u v) := by
  rw [dotProd_def, dotProd_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ (u i) (v i)).symm

/-- Preservation of `dotProdExt` under a ring isomorphism `φ : F ≃+* F'`. -/
theorem dotProdExt_comp_ringEquiv {F F' : Type*} [CommSemiring F] [CommSemiring F'] {m : ℕ}
    (φ : F ≃+* F') (x y : (Fin m → F) × F) :
    dotProdExt (fun i ↦ φ (x.1 i), φ x.2) (fun i ↦ φ (y.1 i), φ y.2) = φ (dotProdExt x y) := by
  rw [dotProdExt_def, dotProdExt_def, map_add, dotProd_comp_ringEquiv, map_mul]

/-- Preservation of `paraboloidExt` under a ring isomorphism `φ : F ≃+* F'`. -/
theorem paraboloidExt_comp_ringEquiv {F F' : Type*} [CommRing F] [CommRing F']
    [Fintype F] [Fintype F'] [DecidableEq F] [DecidableEq F'] {m : ℕ}
    (φ : F ≃+* F') (e : AddChar F' ℂ) (f : (Fin m → F') × F' → ℂ) (x : (Fin m → F) × F) :
    paraboloidExt (e.compAddMonoidHom φ.toAddMonoidHom)
        (fun y ↦ f (fun i ↦ φ (y.1 i), φ y.2)) x =
      paraboloidExt e f (fun i ↦ φ (x.1 i), φ x.2) := by
  rw [paraboloidExt_eq_sum_univ, paraboloidExt_eq_sum_univ, Fintype.card_congr φ.toEquiv]
  congr 1
  let ψ : (Fin m → F) ≃ (Fin m → F') :=
    { toFun := fun u i ↦ φ (u i)
      invFun := fun v i ↦ φ.symm (v i)
      left_inv := fun u ↦ funext fun i ↦ φ.symm_apply_apply (u i)
      right_inv := fun v ↦ funext fun i ↦ φ.apply_symm_apply (v i) }
  refine Fintype.sum_equiv ψ _ _ fun u ↦ ?_
  have hlift : (fun i ↦ φ ((paraboloidLift u).1 i), φ (paraboloidLift u).2) =
      paraboloidLift (ψ u) := by
    refine Prod.ext (funext fun i ↦ rfl) ?_
    rw [paraboloidLift_snd, paraboloidLift_snd, ← dotProd_comp_ringEquiv]
    rfl
  have hdot : φ.toAddMonoidHom (dotProdExt x (paraboloidLift u)) =
      dotProdExt (fun i ↦ φ (x.1 i), φ x.2) (paraboloidLift (ψ u)) := by
    change φ (dotProdExt x (paraboloidLift u)) = _
    rw [← hlift, dotProdExt_comp_ringEquiv]
  rw [AddChar.compAddMonoidHom_apply, hlift, hdot]

/-- Invariance of counting-measure `ffLpNorm` under any bijection `ψ : α ≃ β`. -/
theorem ffLpNorm_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (ψ : α ≃ β) (r : ℝ) (f : β → ℂ) :
    ffLpNorm r (fun x ↦ f (ψ x)) = ffLpNorm r f := by
  rw [ffLpNorm_def, ffLpNorm_def, Fintype.sum_equiv ψ _ (fun y ↦ ‖f y‖ ^ r) (fun _ ↦ rfl)]

/-- Invariance of `paraboloidLpNorm` under pullback along a ring isomorphism `φ : F ≃+* F'`. -/
theorem paraboloidLpNorm_comp_ringEquiv {F F' : Type*} [CommSemiring F] [CommSemiring F']
    [Fintype F] [Fintype F'] [DecidableEq F] [DecidableEq F'] {m : ℕ}
    (φ : F ≃+* F') (r : ℝ) (f : (Fin m → F') × F' → ℂ) :
    paraboloidLpNorm r (fun y : (Fin m → F) × F ↦ f (fun i ↦ φ (y.1 i), φ y.2)) =
      paraboloidLpNorm r f := by
  rw [paraboloidLpNorm_eq_scale_mul_ffLpNorm, paraboloidLpNorm_eq_scale_mul_ffLpNorm,
    Fintype.card_congr φ.toEquiv]
  congr 1
  let ψ : (Fin m → F) ≃ (Fin m → F') :=
    { toFun := fun u i ↦ φ (u i)
      invFun := fun v i ↦ φ.symm (v i)
      left_inv := fun u ↦ funext fun i ↦ φ.symm_apply_apply (u i)
      right_inv := fun v ↦ funext fun i ↦ φ.apply_symm_apply (v i) }
  have hfun : (fun u : Fin m → F ↦
      f (fun i ↦ φ ((paraboloidLift u).1 i), φ (paraboloidLift u).2)) =
      fun u : Fin m → F ↦ f (paraboloidLift (ψ u)) := by
    funext u
    congr 1
    refine Prod.ext (funext fun i ↦ rfl) ?_
    rw [paraboloidLift_snd, paraboloidLift_snd, ← dotProd_comp_ringEquiv]
    rfl
  rw [hfun]
  exact ffLpNorm_comp_equiv ψ r (fun v ↦ f (paraboloidLift v))

/-- Transport of an `L^2(P_{m + 1}, dσ) → L^r` paraboloid extension inequality across a ring
isomorphism `φ : F ≃+* F'`. -/
theorem paraboloidExt_bound_of_ringEquiv {F F' : Type*} [CommRing F] [CommRing F']
    [Fintype F] [Fintype F'] [DecidableEq F] [DecidableEq F'] {m : ℕ}
    (φ : F ≃+* F') {e' : AddChar F' ℂ} {r C : ℝ}
    (hbound : ∀ f₀ : (Fin m → F) × F → ℂ,
      ffLpNorm r (paraboloidExt (e'.compAddMonoidHom φ.toAddMonoidHom) f₀) ≤
        C * paraboloidLpNorm 2 f₀)
    (f' : (Fin m → F') × F' → ℂ) :
    ffLpNorm r (paraboloidExt e' f') ≤ C * paraboloidLpNorm 2 f' := by
  let ψ : ((Fin m → F) × F) ≃ ((Fin m → F') × F') :=
    { toFun := fun y ↦ (fun i ↦ φ (y.1 i), φ y.2)
      invFun := fun y ↦ (fun i ↦ φ.symm (y.1 i), φ.symm y.2)
      left_inv := fun y ↦ Prod.ext (funext fun i ↦ φ.symm_apply_apply (y.1 i))
        (φ.symm_apply_apply y.2)
      right_inv := fun y ↦ Prod.ext (funext fun i ↦ φ.apply_symm_apply (y.1 i))
        (φ.apply_symm_apply y.2) }
  let f₀ : (Fin m → F) × F → ℂ := fun y ↦ f' (fun i ↦ φ (y.1 i), φ y.2)
  have hext : paraboloidExt (e'.compAddMonoidHom φ.toAddMonoidHom) f₀ =
      fun x ↦ paraboloidExt e' f' (ψ x) := by
    funext x
    exact paraboloidExt_comp_ringEquiv φ e' f' x
  have h1 : ffLpNorm r (paraboloidExt e' f') =
      ffLpNorm r (paraboloidExt (e'.compAddMonoidHom φ.toAddMonoidHom) f₀) := by
    rw [hext, ffLpNorm_comp_equiv ψ r (paraboloidExt e' f')]
  have h2 : paraboloidLpNorm 2 f₀ = paraboloidLpNorm 2 f' :=
    paraboloidLpNorm_comp_ringEquiv φ 2 f'
  rw [h1, ← h2]
  exact hbound f₀

end RingEquivTransfer

/-! ### 3. Nontrivial Witness over `ZMod 3` and Isotropic-Line Counterexample -/

section WitnessesAndSharpness

/-- Active witness for the unconditional `r > 32 / 9` extension estimate over `ZMod 3` at
`r = 4`. -/
theorem paraboloidExt_zmod3_four (f : (Fin 2 → ZMod 3) × ZMod 3 → ℂ) :
    ffLpNorm 4 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
      epsRemovalConst (32 / 23) (4 / (4 - 1))
        (4 * arbitraryFieldTableConst (epsRemovalExponent 2 (32 / 23) (4 / (4 - 1)))) *
        paraboloidLpNorm 2 f := by
  have hF : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hns : ¬ IsSquare (-1 : ZMod 3) := by
    rintro ⟨x, hx⟩
    revert hx; fin_cases x <;> decide
  exact paraboloidExt_le_of_gt_32_9 hF hns (ZMod.isPrimitive_stdAddChar 3) (by norm_num) f

private lemma exists_prime_gt_and_mod_four_eq_one (N : ℕ) :
    ∃ p : ℕ, N < p ∧ Nat.Prime p ∧ p % 4 = 1 := by
  have hq : (4 : ℕ) ≠ 0 := by decide
  have hcop : Nat.Coprime 1 4 := by decide
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_modEq N hq hcop
  exact ⟨p, hp_gt, hp_prime, hp_mod⟩

/-- Asymptotic Knapp counterexample on an isotropic line in `P_3` certifying the necessity of
`¬ IsSquare (-1)` for every extension estimate `R*(2 → r) ≲_r 1` with `0 < r < 4` (in
particular `r > 188 / 53` and `r > 32 / 9`): for every `0 < r < 4` and every `C > 0`, there
exist an odd prime `p` with `IsSquare (-1 : ZMod p)` and a function `f` on `(ZMod p)^3` such that
`C * ‖f‖_{L^2(P_3, dσ)} < ‖(f dσ)^∨‖_{L^r((ZMod p)^3)}`. -/
theorem exists_isotropicLine_paraboloidExt_counterexample {r C : ℝ} (hr0 : 0 < r) (hr4 : r < 4)
    (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      ringChar (ZMod p) ≠ 2 ∧ IsSquare (-1 : ZMod p) ∧
      ∃ f : (Fin 2 → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f <
          ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  set α : ℝ := 2 / r - 1 / 2
  have hα_pos : 0 < α := by
    dsimp only [α]
    have : (1 / 2 : ℝ) < 2 / r := (lt_div_iff₀ hr0).mpr (by linarith)
    linarith
  set B : ℝ := max 4 ((C + 1) ^ α⁻¹ + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := exists_prime_gt_and_mod_four_eq_one N
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hpB : B < (p : ℝ) := hN.trans (by exact_mod_cast hp_gt)
  have hp_pos : (0 : ℝ) < p := by linarith [le_max_left (4 : ℝ) ((C + 1) ^ α⁻¹ + 1)]
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; intro h; rw [h] at hp_mod; norm_num at hp_mod
  have hsq : IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  obtain ⟨r₀, hr₀⟩ := hsq
  have hr₀' : r₀ ^ 2 = -1 := by rw [sq]; exact hr₀.symm
  let L_iso : Finset ((Fin 2 → ZMod p) × ZMod p) :=
    Finset.univ.image fun t : ZMod p ↦ (![t, r₀ * t], (0 : ZMod p))
  have hL_inj : Function.Injective (fun t : ZMod p ↦ (![t, r₀ * t], (0 : ZMod p))) := by
    intro t₁ t₂ h
    have h1 := congrArg (fun x : (Fin 2 → ZMod p) × ZMod p ↦ x.1 0) h
    simpa using h1
  have hL_card : L_iso.card = p := by
    rw [Finset.card_image_of_injective _ hL_inj, Finset.card_univ, ZMod.card]
  have hL_sub : L_iso ⊆ paraboloid (ZMod p) 2 := by
    intro ξ hξ
    rcases Finset.mem_image.mp hξ with ⟨t, _, rfl⟩
    rw [mem_paraboloid_iff, dotProd_def, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (0 : ZMod p) = t ^ 2 * (1 + r₀ ^ 2) := by rw [hr₀']; ring
      _ = t * t + (r₀ * t) * (r₀ * t) := by ring
  let f : (Fin 2 → ZMod p) × ZMod p → ℂ := fun ξ ↦ if ξ ∈ L_iso then 1 else 0
  have hf_l2 : paraboloidLpNorm 2 f = (p : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [paraboloidLpNorm_def, ZMod.card]
    have hsum : ∑ ξ ∈ paraboloid (ZMod p) 2, ‖f ξ‖ ^ (2 : ℝ) = (p : ℝ) := by
      have h1 : ∀ ξ ∈ paraboloid (ZMod p) 2, ‖f ξ‖ ^ (2 : ℝ) = if ξ ∈ L_iso then 1 else 0 := by
        intro ξ _; dsimp only [f]; split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hL_sub,
        Finset.sum_const, nsmul_eq_mul, mul_one, hL_card]
    rw [hsum]
    have hmul : (p : ℝ) ^ (-(2 : ℝ)) * (p : ℝ) = (p : ℝ) ^ (-1 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (p : ℝ)]
      rw [← Real.rpow_add hp_pos]; norm_num
    rw [show -((2 : ℕ) : ℝ) = -(2 : ℝ) by norm_num, hmul, ← Real.rpow_mul hp_pos.le]
    norm_num
  let plane : Finset ((Fin 2 → ZMod p) × ZMod p) :=
    Finset.univ.image fun q : ZMod p × ZMod p ↦ (![-r₀ * q.1, q.1], q.2)
  have hplane_inj : Function.Injective (fun q : ZMod p × ZMod p ↦ (![-r₀ * q.1, q.1], q.2)) := by
    intro q₁ q₂ h
    have h1 := congrArg (fun x : (Fin 2 → ZMod p) × ZMod p ↦ x.1 1) h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  have hplane_card : plane.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ hplane_inj, Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hext_on_plane : ∀ x ∈ plane, ‖paraboloidExt (ZMod.stdAddChar (N := p)) f x‖ = (p : ℝ)⁻¹ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩
    rw [paraboloidExt_def, ZMod.card]
    have hsum : ∑ ξ ∈ paraboloid (ZMod p) 2,
        f ξ * ZMod.stdAddChar (dotProdExt (![-r₀ * q.1, q.1], q.2) ξ) = (p : ℂ) := by
      have h1 : ∀ ξ ∈ paraboloid (ZMod p) 2,
          f ξ * ZMod.stdAddChar (dotProdExt (![-r₀ * q.1, q.1], q.2) ξ) =
            if ξ ∈ L_iso then 1 else 0 := by
        intro ξ _
        dsimp only [f]
        split_ifs with hξ
        · rcases Finset.mem_image.mp hξ with ⟨t, _, rfl⟩
          have hdot : dotProdExt (![-r₀ * q.1, q.1], q.2) (![t, r₀ * t], (0 : ZMod p)) = 0 := by
            simp only [dotProdExt_mk, dotProd_def, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
            ring
          rw [hdot, AddChar.map_zero_eq_one, mul_one]
        · rw [zero_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hL_sub,
        Finset.sum_const, nsmul_eq_mul, mul_one, hL_card]
    rw [hsum]
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have hval : (p : ℂ) ^ (-((2 : ℕ) : ℤ)) * (p : ℂ) = (p : ℂ)⁻¹ := by
      rw [show -((2 : ℕ) : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_two, mul_inv, mul_assoc,
        inv_mul_cancel₀ hpC, mul_one]
    rw [hval, norm_inv, Complex.norm_natCast]
  have hlr_ge : (p : ℝ) ^ (2 / r - 1) ≤
      ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
    rw [ffLpNorm_def]
    have hsub_sum : ∑ x ∈ plane, ‖paraboloidExt (ZMod.stdAddChar (N := p)) f x‖ ^ r ≤
        ∑ x : (Fin 2 → ZMod p) × ZMod p, ‖paraboloidExt (ZMod.stdAddChar (N := p)) f x‖ ^ r :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    have hplane_sum : ∑ x ∈ plane, ‖paraboloidExt (ZMod.stdAddChar (N := p)) f x‖ ^ r =
        (p : ℝ) ^ (2 - r) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hext_on_plane x hx], Finset.sum_const,
        nsmul_eq_mul, hplane_card, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) 2,
        Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      ring_nf
    calc
      (p : ℝ) ^ (2 / r - 1)
        = ((p : ℝ) ^ (2 - r)) ^ (1 / r) := by
          rw [← Real.rpow_mul hp_pos.le]; congr 1; field_simp [hr0.ne']
      _ = (∑ x ∈ plane, ‖paraboloidExt (ZMod.stdAddChar (N := p)) f x‖ ^ r) ^ (1 / r) := by
          rw [hplane_sum]
      _ ≤ (∑ x : (Fin 2 → ZMod p) × ZMod p,
            ‖paraboloidExt (ZMod.stdAddChar (N := p)) f x‖ ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsub_sum (by positivity)
  have hC_lt : C < (p : ℝ) ^ α := by
    have h1 : (C + 1) ^ α⁻¹ < (p : ℝ) := by
      have hle : (C + 1) ^ α⁻¹ + 1 ≤ B := le_max_right _ _
      linarith
    have h2 : ((C + 1) ^ α⁻¹) ^ α < (p : ℝ) ^ α :=
      Real.rpow_lt_rpow (by positivity) h1 hα_pos
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    linarith
  refine ⟨p, hfact, hchar, ⟨r₀, hr₀⟩, f, ?_⟩
  rw [hf_l2]
  have hmul : C * (p : ℝ) ^ (-1 / 2 : ℝ) < (p : ℝ) ^ α * (p : ℝ) ^ (-1 / 2 : ℝ) :=
    mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hp_pos _)
  have hexp : (p : ℝ) ^ α * (p : ℝ) ^ (-1 / 2 : ℝ) = (p : ℝ) ^ (2 / r - 1) := by
    rw [← Real.rpow_add hp_pos]; dsimp only [α]; ring_nf
  linarith

end WitnessesAndSharpness

end FiniteFieldRestriction
