module

public import PaperLib.Analysis.FiniteFieldRestriction.ParaboloidThreeDim

import PaperLib.Analysis.FiniteFieldRestriction.PrimeGridEnergy
import Mathlib.Tactic.Positivity

/-!
# Prime-Field Three-Dimensional Paraboloid Fourier Restriction and Extension Bounds

Unconditional strong-type Fourier restriction and extension inequalities on the three-dimensional
finite-field paraboloid $P_3 = \{(\xi, \xi \cdot \xi) : \xi \in F^2\} \subset F^2 \times F$
over finite fields $F$ of prime order $|F| = p$ in which $-1$ is not a square ($p \equiv 3
\pmod{4}$):

* **Prime-field four-regime table** (`ZMod p`, `-1` not a square): piecewise bound combining
  Stein--Tomas, the intermediate prime-grid energy estimate, Vinh's slice-rectangle bound, and
  Parseval.
* **Strong-type restriction and extension** ($s_0 = 188 / 135$, $r > 188 / 53$): log-free
  restricted-type bound with exponent $135 / 188$, epsilon-removal strong-type restriction for
  $1 \le s < 188 / 135$, strong-type extension $R^*_{P_3}(2 \to r) \le C_r$ for every
  $r > 188 / 53$ over `ZMod p`, transport to arbitrary prime-order finite fields $F$ via
  `ZMod.ringEquivOfPrime`, and specialization at $r = 188 / 53 + \varepsilon$.
* **Witness over `ZMod 3`**: active extension estimate at $r = 71 / 20$ strictly between
  $188 / 53$ and $32 / 9$.

## Main declarations

* `FiniteFieldRestriction.primeFieldTableTerm`,
  `FiniteFieldRestriction.primeFieldTableTerm_def`,
  `FiniteFieldRestriction.primeFieldTableTerm_nonneg`,
  `FiniteFieldRestriction.primeFieldTableTerm_le_rpow_135_188`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_primeFieldTable`,
  `FiniteFieldRestriction.paraboloidLpNorm_two_ffFourier_le_rpow_135_188`,
  `FiniteFieldRestriction.paraboloidLpNorm_ffFourier_le_of_lt_188_135`,
  `FiniteFieldRestriction.paraboloidExt_zmod_le_of_gt_188_53`,
  `FiniteFieldRestriction.paraboloidExt_three_dim_prime_le_of_gt_188_53`,
  `FiniteFieldRestriction.paraboloidExt_three_dim_prime_le_188_53_add`: prime-field four-regime
  table and general prime-order extension theorems for $r > 188 / 53$.
* `FiniteFieldRestriction.exists_paraboloidExt_zmod3_seventyone_twentieths`: nontrivial `ZMod 3`
  witness at $r = 71 / 20$.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace FiniteFieldRestriction

/-! ### 1. Prime-Field Four-Regime Table and `r > 188 / 53` Extension -/

section PrimeFieldTable

/-- The four-regime piecewise bound for `‖ĝ‖_{L^2(P_3, dσ)}` over a prime field `ZMod p` where
`-1` is not a square. -/
noncomputable def primeFieldTableTerm (p N ε : ℝ) : ℝ :=
  if N ≤ p ^ (94 / 53 : ℝ) then
    N * p ^ (-1 / 2 : ℝ)
  else if N ≤ p ^ (75 / 34 : ℝ) then
    p ^ (3 / 41 : ℝ) * N ^ (111 / 164 + ε)
  else if N ≤ p ^ (5 / 2 : ℝ) then
    p ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ)
  else
    p ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)

theorem primeFieldTableTerm_def (p N ε : ℝ) :
    primeFieldTableTerm p N ε =
      if N ≤ p ^ (94 / 53 : ℝ) then
        N * p ^ (-1 / 2 : ℝ)
      else if N ≤ p ^ (75 / 34 : ℝ) then
        p ^ (3 / 41 : ℝ) * N ^ (111 / 164 + ε)
      else if N ≤ p ^ (5 / 2 : ℝ) then
        p ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ)
      else
        p ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) := by rw [primeFieldTableTerm]

/-- Nonnegativity of `primeFieldTableTerm p N ε` when `0 ≤ p` and `0 ≤ N`. -/
theorem primeFieldTableTerm_nonneg {p N : ℝ} (hp : 0 ≤ p) (hN : 0 ≤ N) (ε : ℝ) :
    0 ≤ primeFieldTableTerm p N ε := by
  rw [primeFieldTableTerm_def]; split_ifs <;> positivity

/-- Every regime in `primeFieldTableTerm` is bounded by `p^(3 ε) N^(135/188)` for `1 ≤ p`,
`N = 0 ∨ 1 ≤ N`, and `0 ≤ ε`, corresponding to `s₀ = 188 / 135` and `r > 188 / 53`. -/
theorem primeFieldTableTerm_le_rpow_135_188 {p N ε : ℝ} (hp : 1 ≤ p) (hN : N = 0 ∨ 1 ≤ N)
    (hε : 0 ≤ ε) :
    primeFieldTableTerm p N ε ≤ p ^ (3 * ε) * N ^ (135 / 188 : ℝ) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases hN with rfl | hN1
  · rw [primeFieldTableTerm_def]
    have h0 : (0 : ℝ) ≤ p ^ (94 / 53 : ℝ) := by positivity
    simp [h0, Real.zero_rpow]
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hp3ε : 1 ≤ p ^ (3 * ε) := Real.one_le_rpow hp (by positivity)
  rw [primeFieldTableTerm_def]
  split_ifs with h1 h2 h3
  · have hp_le : N ^ (53 / 94 : ℝ) ≤ p :=
      (Real.rpow_le_rpow hN_pos.le h1 (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hp_pos.le]; norm_num)
    have hp_inv : p ^ (-1 / 2 : ℝ) ≤ (N ^ (53 / 94 : ℝ)) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hp_le (by norm_num)
    calc
      N * p ^ (-1 / 2 : ℝ)
        ≤ N ^ (1 : ℝ) * (N ^ (53 / 94 : ℝ)) ^ (-1 / 2 : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hp_inv hN_pos.le
      _ = 1 * N ^ (135 / 188 : ℝ) := by
          rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos, one_mul]; norm_num
      _ ≤ p ^ (3 * ε) * N ^ (135 / 188 : ℝ) := mul_le_mul_of_nonneg_right hp3ε (by positivity)
  · have hp_lt : p ≤ N ^ (53 / 94 : ℝ) := by
      calc
        p = (p ^ (94 / 53 : ℝ)) ^ (53 / 94 : ℝ) := by rw [← Real.rpow_mul hp_pos.le]; norm_num
        _ ≤ N ^ (53 / 94 : ℝ) := Real.rpow_le_rpow (by positivity) (not_le.mp h1).le (by positivity)
    have hN_ε : N ^ ε ≤ p ^ (3 * ε) :=
      (Real.rpow_le_rpow hN_pos.le
        (h2.trans (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (75 / 34 : ℝ) ≤ 3)))
        hε).trans_eq (by rw [← Real.rpow_mul hp_pos.le])
    calc
      p ^ (3 / 41 : ℝ) * N ^ (111 / 164 + ε)
        = N ^ ε * (p ^ (3 / 41 : ℝ) * N ^ (111 / 164 : ℝ)) := by rw [Real.rpow_add hN_pos]; ring
      _ ≤ p ^ (3 * ε) * ((N ^ (53 / 94 : ℝ)) ^ (3 / 41 : ℝ) * N ^ (111 / 164 : ℝ)) :=
          mul_le_mul hN_ε
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp_pos.le hp_lt (by positivity))
              (by positivity)) (by positivity) (by positivity)
      _ = p ^ (3 * ε) * N ^ (135 / 188 : ℝ) := by
          congr 1; rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
  · have hp_lt : p ≤ N ^ (34 / 75 : ℝ) := by
      calc
        p = (p ^ (75 / 34 : ℝ)) ^ (34 / 75 : ℝ) := by rw [← Real.rpow_mul hp_pos.le]; norm_num
        _ ≤ N ^ (34 / 75 : ℝ) := Real.rpow_le_rpow (by positivity) (not_le.mp h2).le (by positivity)
    calc
      p ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ)
        ≤ (N ^ (34 / 75 : ℝ)) ^ (3 / 16 : ℝ) * N ^ (5 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp_pos.le hp_lt (by positivity))
            (by positivity)
      _ = N ^ (71 / 100 : ℝ) := by rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ 1 * N ^ (135 / 188 : ℝ) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ ≤ p ^ (3 * ε) * N ^ (135 / 188 : ℝ) := mul_le_mul_of_nonneg_right hp3ε (by positivity)
  · have hp_lt : p ≤ N ^ (2 / 5 : ℝ) := by
      calc
        p = (p ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by rw [← Real.rpow_mul hp_pos.le]; norm_num
        _ ≤ N ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) (not_le.mp h3).le (by positivity)
    calc
      p ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ)
        ≤ (N ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp_pos.le hp_lt (by positivity))
            (by positivity)
      _ = N ^ (7 / 10 : ℝ) := by rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ 1 * N ^ (135 / 188 : ℝ) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ ≤ p ^ (3 * ε) * N ^ (135 / 188 : ℝ) := mul_le_mul_of_nonneg_right hp3ε (by positivity)

private lemma le_ite_two_of_support {α : Type*} [DecidableEq α] {G : Finset α} {g : α → ℂ}
    (hsupp : ∀ x ∉ G, g x = 0) (hbound : ∀ x ∈ G, (1 / 2 : ℝ) ≤ ‖g x‖ ∧ ‖g x‖ ≤ 2) (x : α) :
    ‖g x‖ ≤ if x ∈ G then (2 : ℝ) else 0 := by
  split_ifs with hx
  · exact (hbound x hx).2
  · simp [hsupp x hx]

private lemma holderConjugate_div_sub_one {r : ℝ} (hr : 1 < r) :
    r.HolderConjugate (r / (r - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hr, ?_⟩
  have hr0 : r ≠ 0 := (lt_trans zero_lt_one hr).ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp [hr0, hr1]; ring

/-- Unconditional four-regime prime-field table bound: there exists an absolute constant `C > 0`
such that for every `ε ≥ 0`, every prime field `ZMod p` where `-1` is not a square, and every `g`
supported on `G` with `‖g x‖ ≤ M`,
`‖ĝ‖_{L^2(P_3, dσ)} ≤ C M (|G|^(1/2) + primeFieldTableTerm p |G| ε)`. -/
theorem paraboloidLpNorm_two_ffFourier_le_primeFieldTable :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 ≤ ε → ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsSquare (-1 : ZMod p) →
      ∀ {e : AddChar (ZMod p) ℂ}, e.IsPrimitive →
      ∀ {G : Finset ((Fin 2 → ZMod p) × ZMod p)} {M : ℝ}, 0 ≤ M →
      ∀ {g : (Fin 2 → ZMod p) × ZMod p → ℂ},
      (∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) →
      paraboloidLpNorm 2 (ffFourier e g) ≤
        C * M * ((G.card : ℝ) ^ (1 / 2 : ℝ) + primeFieldTableTerm p G.card ε) := by
  rcases paraboloidLpNorm_two_ffFourier_le_prime_regime_two with ⟨K, hK_pos, hreg2_all⟩
  refine ⟨8 + K, by positivity, fun {ε} hε p _ hns {e} he {G M} hM {g} hg ↦ ?_⟩
  have hF := ringChar_ne_two_of_not_isSquare hns
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp_pos
  set cG : ℝ := (G.card : ℝ)
  have hK_nn : 0 ≤ K := hK_pos.le
  have hM8K : M ≤ (8 + K) * M := by nlinarith
  have h8M8K : 8 * M ≤ (8 + K) * M := by nlinarith
  have hKM8K : (K + 3) * M ≤ (8 + K) * M := by nlinarith
  rw [primeFieldTableTerm_def]
  split_ifs with h1 h2 h3
  · have hst : paraboloidLpNorm 2 (ffFourier e g) ≤
        M * cG ^ (1 / 2 : ℝ) + M * (cG * (p : ℝ) ^ (-1 / 2 : ℝ)) := by
      simpa [cG, ZMod.card] using paraboloidLpNorm_two_ffFourier_le_regime_one hF he hM hg
    have hnn : 0 ≤ cG ^ (1 / 2 : ℝ) + cG * (p : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    nlinarith
  · have hlow : (p : ℝ) ^ (94 / 53 : ℝ) ≤ cG := (not_le.mp h1).le
    have hcGR : 0 < cG := (Real.rpow_pos_of_pos hpR (94 / 53)).trans_le hlow
    have hcG1 : 1 ≤ cG := (Real.one_le_rpow hp1 (by positivity)).trans hlow
    have hp_le_cG : (p : ℝ) ≤ cG :=
      (by rw [Real.rpow_one] : (p : ℝ) = (p : ℝ) ^ (1 : ℝ)).trans_le <|
        (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)).trans hlow
    have hreg2 := hreg2_all p hns he hM hg
    have ht1 : (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 : ℝ) ≤
        (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 + ε) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hcG1 (by linarith)) (by positivity)
    have ht2 : cG ^ (17 / 24 : ℝ) ≤ (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 + ε) := by
      have hcG_31 : cG ^ (31 / 984 : ℝ) ≤ (p : ℝ) ^ (3 / 41 : ℝ) :=
        ((Real.rpow_le_rpow hcGR.le h2 (by positivity)).trans_eq
          (by rw [← Real.rpow_mul hpR.le])).trans
          (Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num))
      calc
        cG ^ (17 / 24 : ℝ) = cG ^ (31 / 984 : ℝ) * cG ^ (111 / 164 : ℝ) := by
          rw [← Real.rpow_add hcGR]; norm_num
        _ ≤ (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 : ℝ) :=
            mul_le_mul_of_nonneg_right hcG_31 (by positivity)
        _ ≤ (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 + ε) := ht1
    have ht3 : (p : ℝ) ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ) ≤
        (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 + ε) := by
      have hp_17 : (p : ℝ) ^ (17 / 328 : ℝ) ≤ cG ^ (17 / 328 : ℝ) :=
        Real.rpow_le_rpow hpR.le hp_le_cG (by positivity)
      calc
        (p : ℝ) ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ)
          = (p : ℝ) ^ (3 / 41 : ℝ) * (p : ℝ) ^ (17 / 328 : ℝ) * cG ^ (5 / 8 : ℝ) := by
            rw [← Real.rpow_add hpR]; norm_num
        _ ≤ (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (17 / 328 : ℝ) * cG ^ (5 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_17 (by positivity))
              (by positivity)
        _ = (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hcGR]; norm_num
        _ ≤ (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 + ε) := ht1
    have hK_ht1 := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ K * M by positivity)
    have hM_ht2 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ 2 * M by positivity)
    have hM_ht3 := mul_le_mul_of_nonneg_left ht3 hM
    have hnn1 : 0 ≤ cG ^ (1 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ (p : ℝ) ^ (3 / 41 : ℝ) * cG ^ (111 / 164 + ε) := by positivity
    nlinarith
  · have h4 : paraboloidLpNorm 2 (ffFourier e g) ≤
        8 * M * ((p : ℝ) ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ)) := by
      simpa [cG, ZMod.card] using paraboloidLpNorm_two_ffFourier_le_regime_four hF hns he hM hg
        (by simpa [ZMod.card] using h3)
    have hnn1 : 0 ≤ cG ^ (1 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ (p : ℝ) ^ (3 / 16 : ℝ) * cG ^ (5 / 8 : ℝ) := by positivity
    nlinarith
  · have hp : paraboloidLpNorm 2 (ffFourier e g) ≤
        M * ((p : ℝ) ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ)) := by
      simpa [cG, ZMod.card] using paraboloidLpNorm_two_ffFourier_le_regime_five he hM hg
    have hnn1 : 0 ≤ cG ^ (1 / 2 : ℝ) := by positivity
    have hnn2 : 0 ≤ (p : ℝ) ^ (1 / 2 : ℝ) * cG ^ (1 / 2 : ℝ) := by positivity
    nlinarith

/-- Unconditional log-free restricted-type bound with exponent `135 / 188` (`s₀ = 188 / 135`) over
prime fields `ZMod p` where `-1` is not a square. -/
theorem paraboloidLpNorm_two_ffFourier_le_rpow_135_188 :
    ∃ C > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsSquare (-1 : ZMod p) →
      ∀ {e : AddChar (ZMod p) ℂ}, e.IsPrimitive →
      ∀ {G : Finset ((Fin 2 → ZMod p) × ZMod p)} {M : ℝ}, 0 ≤ M →
      ∀ {g : (Fin 2 → ZMod p) × ZMod p → ℂ},
      (∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) →
      paraboloidLpNorm 2 (ffFourier e g) ≤
        C * M * (G.card : ℝ) ^ (135 / 188 : ℝ) := by
  rcases paraboloidLpNorm_two_ffFourier_le_primeFieldTable with ⟨C₀, hC₀_pos, htab⟩
  refine ⟨2 * C₀, by positivity, fun p _ hns {e} he {G M} hM {g} hg ↦ ?_⟩
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp_pos
  have h1 := htab le_rfl p hns he hM hg
  have hcard_disj : (G.card : ℝ) = 0 ∨ (1 : ℝ) ≤ (G.card : ℝ) := by
    rcases Nat.eq_zero_or_pos G.card with h0 | hpos
    · exact Or.inl (by simp [h0])
    · exact Or.inr (Nat.one_le_cast.mpr hpos)
  have htab_le : primeFieldTableTerm p G.card 0 ≤ (G.card : ℝ) ^ (135 / 188 : ℝ) := by
    simpa using primeFieldTableTerm_le_rpow_135_188 hp1 hcard_disj le_rfl
  have hhalf_le : (G.card : ℝ) ^ (1 / 2 : ℝ) ≤ (G.card : ℝ) ^ (135 / 188 : ℝ) := by
    rcases hcard_disj with h0 | h1'
    · rw [h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_le h1' (by norm_num)
  calc
    paraboloidLpNorm 2 (ffFourier e g)
      ≤ C₀ * M * ((G.card : ℝ) ^ (1 / 2 : ℝ) + primeFieldTableTerm p G.card 0) := h1
    _ ≤ C₀ * M * (2 * (G.card : ℝ) ^ (135 / 188 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₀_pos.le hM)
    _ = 2 * C₀ * M * (G.card : ℝ) ^ (135 / 188 : ℝ) := by ring

/-- Unconditional strong-type prime-field paraboloid restriction bound for `1 ≤ s < 188 / 135`
over prime fields `ZMod p` where `-1` is not a square. -/
theorem paraboloidLpNorm_ffFourier_le_of_lt_188_135
    {s : ℝ} (hs : 1 ≤ s) (hss₀ : s < 188 / 135) :
    ∃ C_s > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsSquare (-1 : ZMod p) →
      ∀ {e : AddChar (ZMod p) ℂ}, e.IsPrimitive →
      ∀ g : (Fin 2 → ZMod p) × ZMod p → ℂ,
      paraboloidLpNorm 2 (ffFourier e g) ≤ C_s * ffLpNorm s g := by
  rcases paraboloidLpNorm_two_ffFourier_le_rpow_135_188 with ⟨C, hC_pos, hb⟩
  refine ⟨epsRemovalConst (188 / 135) s (2 * C),
    epsRemovalConst_pos hs hss₀ (by linarith) (by positivity), fun p _ hns {e} he g ↦ ?_⟩
  have hF := ringChar_ne_two_of_not_isSquare hns
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Fact.out : p.Prime).pos
  refine paraboloidLpNorm_two_ffFourier_le_of_eps_bound (by norm_num) hF he hs hss₀ (by linarith)
    (fun _ ↦ 2 * C) (fun _ _ ↦ by positivity) (fun ε hε G g₀ hsupp hbound ↦ ?_) g
  have h1 := hb p hns he (by norm_num : (0 : ℝ) ≤ 2) (le_ite_two_of_support hsupp hbound)
  have hpε : (1 : ℝ) ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1 hε.le
  rw [ZMod.card, show (1 : ℝ) / (188 / 135 : ℝ) = 135 / 188 by norm_num]
  calc
    paraboloidLpNorm 2 (ffFourier e g₀)
      ≤ C * 2 * (G.card : ℝ) ^ (135 / 188 : ℝ) := h1
    _ = 2 * C * 1 * (G.card : ℝ) ^ (135 / 188 : ℝ) := by ring
    _ ≤ 2 * C * (p : ℝ) ^ ε * (G.card : ℝ) ^ (135 / 188 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpε (by positivity)) (by positivity)

/-- Unconditional strong-type prime-field paraboloid extension bound `R*(2 → r) ≲_r 1` for
`r > 188 / 53` over `ZMod p` where `-1` is not a square. -/
theorem paraboloidExt_zmod_le_of_gt_188_53 {r : ℝ} (hr : 188 / 53 < r) :
    ∃ C_r > (0 : ℝ), ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsSquare (-1 : ZMod p) →
      ∀ {e : AddChar (ZMod p) ℂ}, e.IsPrimitive →
      ∀ f : (Fin 2 → ZMod p) × ZMod p → ℂ,
      ffLpNorm r (paraboloidExt e f) ≤ C_r * paraboloidLpNorm 2 f := by
  have hr1 : 1 < r := by linarith
  have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr'_ge1 : 1 ≤ r / (r - 1) := (one_le_div hsub_pos).mpr (by linarith)
  have hr'_lt : r / (r - 1) < 188 / 135 := (div_lt_iff₀ hsub_pos).mpr (by linarith)
  rcases paraboloidLpNorm_ffFourier_le_of_lt_188_135 hr'_ge1 hr'_lt with ⟨C_s, hCs_pos, hrest⟩
  refine ⟨C_s, hCs_pos, fun p _ hns {e} he f ↦ ?_⟩
  exact (paraboloidExt_bound_iff_ffFourier_bound e (holderConjugate_div_sub_one hr1) hCs_pos.le).mpr
    (hrest p hns he) f

/-- **Unconditional strong-type 3D prime-field paraboloid extension bound** for every
`r > 188 / 53` over any finite field `F` of prime order in which `-1` is not a square, with a
positive constant `C_r` depending only on `r`. -/
theorem paraboloidExt_three_dim_prime_le_of_gt_188_53 {r : ℝ} (hr : 188 / 53 < r) :
    ∃ C_r > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ¬ IsSquare (-1 : F) →
      ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 2 → F) × F → ℂ,
        ffLpNorm r (paraboloidExt e f) ≤ C_r * paraboloidLpNorm 2 f := by
  obtain ⟨C_r, hCr_pos, hzmod⟩ := paraboloidExt_zmod_le_of_gt_188_53 hr
  refine ⟨C_r, hCr_pos, fun {F} _ _ _ hp hns {e} he f ↦ ?_⟩
  have hfact : Fact (Fintype.card F).Prime := ⟨hp⟩
  let φ : ZMod (Fintype.card F) ≃+* F := ZMod.ringEquivOfPrime F hp rfl
  have hns₀ : ¬ IsSquare (-1 : ZMod (Fintype.card F)) := by
    simpa [isSquare_neg_one_ringEquiv_iff φ] using hns
  have he₀ : (e.compAddMonoidHom φ.toAddMonoidHom).IsPrimitive :=
    (isPrimitive_compRingEquiv_iff φ e).mpr he
  exact paraboloidExt_bound_of_ringEquiv φ (hzmod (Fintype.card F) hns₀ he₀) f

/-- **Unconditional prime-field 3D paraboloid extension bound at `188 / 53 + ε`**: for every
`ε > 0`, there exists `C_ε > 0` depending only on `ε` such that `R*(2 → 188 / 53 + ε) ≤ C_ε`
over every prime-order finite field in which `-1` is not a square. -/
theorem paraboloidExt_three_dim_prime_le_188_53_add {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ¬ IsSquare (-1 : F) →
      ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 2 → F) × F → ℂ,
        ffLpNorm (188 / 53 + ε) (paraboloidExt e f) ≤ C_ε * paraboloidLpNorm 2 f :=
  paraboloidExt_three_dim_prime_le_of_gt_188_53 (r := 188 / 53 + ε) (by linarith)

end PrimeFieldTable

/-! ### 2. Nontrivial Witness over `ZMod 3` -/

section Witnesses

/-- Active witness for the unconditional prime-field `r > 188 / 53` extension estimate over
`ZMod 3` at `r = 71 / 20` (strictly between `188 / 53` and `32 / 9`). -/
theorem exists_paraboloidExt_zmod3_seventyone_twentieths :
    ∃ C > (0 : ℝ), ∀ f : (Fin 2 → ZMod 3) × ZMod 3 → ℂ,
      ffLpNorm (71 / 20 : ℝ) (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
        C * paraboloidLpNorm 2 f := by
  have hp : (Fintype.card (ZMod 3)).Prime := by rw [ZMod.card]; decide
  have hns : ¬ IsSquare (-1 : ZMod 3) := by
    rintro ⟨x, hx⟩
    revert hx; fin_cases x <;> decide
  obtain ⟨C, hC, hbound⟩ :=
    paraboloidExt_three_dim_prime_le_of_gt_188_53 (r := 71 / 20) (by norm_num)
  exact ⟨C, hC, hbound hp hns (ZMod.isPrimitive_stdAddChar 3)⟩

end Witnesses

end FiniteFieldRestriction
