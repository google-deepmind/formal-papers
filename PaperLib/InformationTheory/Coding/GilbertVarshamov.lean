/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.CoveringRate

import PaperLib.InformationTheory.Coding.EntropyTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nonlinear $q$-ary Gilbert–Varshamov Exponential Bounds

This module extends the Hamming sphere-packing infrastructure of
`PaperLib.InformationTheory.Coding.SpherePacking` and the normalized $q$-ary entropy API of
`PaperLib.InformationTheory.Coding.CoveringRate` (`Real.qaryEntropyBase`) to establish
non-asymptotic exponential Gilbert–Varshamov existence bounds and explicit numerical entropy
estimates in `namespace Coding`. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ball-volume entropy bound at arbitrary bounded radius**:
   `Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le` bounds
   `TauCeti.hammingBallVolume M m₀ d` by `M ^ (m₀ * H_M(p))` whenever `2 ≤ M`, `0 ≤ p ≤ 1 - M⁻¹`,
   and `(d : ℝ) ≤ p * m₀` (including `m₀ = 0`).
2. **Nonlinear $q$-ary Gilbert–Varshamov exponential bounds**: combining
   `TauCeti.exists_code_gilbert_bound` with the ball-volume entropy bound yields nonempty codes of
   size at least `|α| ^ (|ι| * (1 - H_{|α|}(p)))` and minimum distance at least `d` in both
   arbitrary-radius (`Coding.exists_code_gilbert_varshamov_of_le`) and ceiling-distance
   (`Coding.exists_code_gilbert_varshamov`, `Coding.exists_finset_code_gilbert_varshamov`) forms.
3. **Explicit numerical entropy estimates and packing consequences**: uniform upper bounds
   `H_M(1 / 8) ≤ 3 / 4` (`Coding.qaryEntropyBase_eighth_le`) and
   `H_M(1 / 4) ≤ 41 / 50` (`Coding.qaryEntropyBase_quarter_le`) for all `2 ≤ M`,
   two-sided and sharpness checks at `M = 2` (`Coding.half_lt_qaryEntropyBase_two_eighth`,
   `Coding.three_quarters_lt_qaryEntropyBase_two_quarter`), and explicit
   `Finset (Fin m₀ → Fin M)` code constructions
   (`Coding.exists_finset_code_gilbert_varshamov_eighth`,
   `Coding.exists_finset_code_gilbert_varshamov_quarter`).

## Main results

* `Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le`: Hamming ball volume entropy upper bound
  at arbitrary radius `d ≤ p * m₀`.
* `Coding.exists_code_gilbert_varshamov_of_le`, `Coding.exists_code_gilbert_varshamov`,
  `Coding.exists_finset_code_gilbert_varshamov`: non-asymptotic exponential $q$-ary
  Gilbert–Varshamov code existence theorems.
* `Coding.qaryEntropyBase_eighth_le`, `Coding.half_lt_qaryEntropyBase_two_eighth`,
  `Coding.three_quarters_lt_qaryEntropyBase_two_quarter`, `Coding.qaryEntropyBase_quarter_le`:
  explicit numerical estimates for `H_M(1 / 8)` and `H_M(1 / 4)`.
* `Coding.exists_finset_code_gilbert_varshamov_eighth`,
  `Coding.exists_finset_code_gilbert_varshamov_quarter`: explicit $q$-ary packings at relative
  distances `1 / 8` and `1 / 4`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, 1977, doi:10.1016/s0924-6509(08)x7030-8,
  ISBN 0-444-85193-3, Zbl 0369.94008.
* J. H. van Lint, *Introduction to Coding Theory*, Graduate Texts in Mathematics 86,
  Springer-Verlag, 1999, ISBN 3-540-64133-5, Zbl 0936.94014.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511808968, ISBN 0-521-84504-1, Zbl 1092.94001.
* L. M. G. M. Tolhuizen, *The generalized Gilbert-Varshamov bound is implied by Turan's theorem*,
  IEEE Transactions on Information Theory, 1997, doi:10.1109/18.623158.
* Seamus Somerstep, Felipe Maia Polo, Allysson Flavio Melo de Oliveira, Prattyush Mangal, Mírian
  Silva, et al., *CARROT: A Cost Aware Rate Optimal Router*, arXiv:2502.03261 (2025) (source
  licensed under CC BY 4.0).

## Tags

coding theory, Gilbert–Varshamov bound, q-ary code, Hamming ball volume, q-ary entropy
-/

public section

namespace Coding

open Finset Set

/-! ### Hamming ball volume bound by normalized $q$-ary entropy -/

private lemma hammingBallVolume_mono_radius {M m₀ r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    TauCeti.hammingBallVolume M m₀ r₁ ≤ TauCeti.hammingBallVolume M m₀ r₂ := by
  rw [TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume,
    TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

/-- **Entropy upper bound on Hamming ball volume**: for any alphabet size `2 ≤ M`,
probability parameter `0 ≤ p ≤ 1 - M⁻¹`, and radius `d` satisfying `(d : ℝ) ≤ p * m₀`,
the combinatorial closed Hamming ball volume `V_M(m₀, d)` is at most
`M ^ (m₀ * H_M(p))`. -/
theorem hammingBallVolume_le_rpow_qaryEntropyBase_of_le {M m₀ d : ℕ} {p : ℝ}
    (hM : 2 ≤ M) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 - (M : ℝ)⁻¹) (hd : (d : ℝ) ≤ p * (m₀ : ℝ)) :
    (TauCeti.hammingBallVolume M m₀ d : ℝ) ≤ (M : ℝ) ^ ((m₀ : ℝ) * Real.qaryEntropyBase M p) := by
  rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀
  · simp only [Nat.cast_zero, mul_zero] at hd ⊢
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hd)
    subst hd0
    simp
  · have hd_floor : d ≤ ⌊p * (m₀ : ℝ)⌋₊ := Nat.le_floor hd
    have hmono : (TauCeti.hammingBallVolume M m₀ d : ℝ) ≤
        (TauCeti.hammingBallVolume M m₀ ⌊p * (m₀ : ℝ)⌋₊ : ℝ) :=
      Nat.cast_le.mpr (hammingBallVolume_mono_radius hd_floor)
    have hp_mem : p ∈ Icc (0 : ℝ) (1 - 1 / (M : ℝ)) := ⟨hp0, by simpa [one_div] using hp1⟩
    exact hmono.trans (TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase hM hm₀ hp_mem)

/-! ### Nonlinear $q$-ary Gilbert–Varshamov exponential bounds -/

/-- **Nonlinear `q`-ary Gilbert–Varshamov bound (radius form)**: over any finite coordinate
index `ι` and finite alphabet `α` of cardinality `q = |α| ≥ 2`, if `0 ≤ p ≤ 1 - q⁻¹`, `1 ≤ d`,
and `((d - 1 : ℕ) : ℝ) ≤ p * |ι|`, there exists a nonempty code `C ⊆ ι → α` of minimum
Hamming distance at least `d` and cardinality at least `q ^ (|ι| * (1 - H_q(p)))`. -/
theorem exists_code_gilbert_varshamov_of_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {d : ℕ} {p : ℝ} (hα : 2 ≤ Fintype.card α) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 - (Fintype.card α : ℝ)⁻¹) (hd : 1 ≤ d)
    (hdp : ((d - 1 : ℕ) : ℝ) ≤ p * (Fintype.card ι : ℝ)) :
    ∃ C : Set (ι → α), C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) ∧
      (Fintype.card α : ℝ) ^
        ((Fintype.card ι : ℝ) * (1 - Real.qaryEntropyBase (Fintype.card α) p)) ≤
        (Nat.card C : ℝ) := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨C, hCne, hsep, -, hpack⟩ := TauCeti.exists_code_gilbert_bound (ι := ι) (α := α) hd
  refine ⟨C, hCne, hsep, ?_⟩
  set q : ℕ := Fintype.card α
  set n : ℕ := Fintype.card ι
  have hq0 : (0 : ℝ) < q := by positivity
  have hpackR : (q : ℝ) ^ n ≤
      (Nat.card C : ℝ) * (TauCeti.hammingBallVolume q n (d - 1) : ℝ) := by
    exact_mod_cast hpack
  have hvol : (TauCeti.hammingBallVolume q n (d - 1) : ℝ) ≤
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) :=
    hammingBallVolume_le_rpow_qaryEntropyBase_of_le hα hp0 hp1 hdp
  have hrpow_pos : 0 < (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) :=
    Real.rpow_pos_of_pos hq0 _
  have hmul : (q : ℝ) ^ (n : ℝ) ≤
      (Nat.card C : ℝ) * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) := by
    rw [Real.rpow_natCast]
    exact hpackR.trans (mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg _))
  have hdiv : (q : ℝ) ^ (n : ℝ) / (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) ≤
      (Nat.card C : ℝ) := (div_le_iff₀ hrpow_pos).mpr hmul
  have hexp : (q : ℝ) ^ ((n : ℝ) * (1 - Real.qaryEntropyBase q p)) =
      (q : ℝ) ^ (n : ℝ) / (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) := by
    rw [← Real.rpow_sub hq0]
    congr 1
    ring
  exact hexp ▸ hdiv

/-- **Nonlinear `q`-ary Gilbert–Varshamov bound (ceiling-distance form)**: over any nonempty
finite coordinate index `ι` and finite alphabet `α` of cardinality `q = |α| ≥ 2`, if
`0 < p ≤ 1 - q⁻¹`, there exists a nonempty code `C ⊆ ι → α` of minimum Hamming distance at
least `⌈p * |ι|⌉` and cardinality at least `q ^ (|ι| * (1 - H_q(p)))`. -/
theorem exists_code_gilbert_varshamov {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {p : ℝ} (hα : 2 ≤ Fintype.card α) (hι : 0 < Fintype.card ι) (hp0 : 0 < p)
    (hp1 : p ≤ 1 - (Fintype.card α : ℝ)⁻¹) :
    ∃ C : Set (ι → α), C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → Nat.ceil (p * (Fintype.card ι : ℝ)) ≤ hammingDist u v) ∧
      (Fintype.card α : ℝ) ^
        ((Fintype.card ι : ℝ) * (1 - Real.qaryEntropyBase (Fintype.card α) p)) ≤
        (Nat.card C : ℝ) := by
  have hpn : 0 < p * (Fintype.card ι : ℝ) := mul_pos hp0 (by positivity)
  have hd1 : 1 ≤ Nat.ceil (p * (Fintype.card ι : ℝ)) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpn)
  have hdp : ((Nat.ceil (p * (Fintype.card ι : ℝ)) - 1 : ℕ) : ℝ) ≤ p * (Fintype.card ι : ℝ) := by
    rw [Nat.cast_sub hd1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hpn.le]
  exact exists_code_gilbert_varshamov_of_le hα hp0.le hp1 hd1 hdp

/-- **`Finset` form of the nonlinear `q`-ary Gilbert–Varshamov bound**: over any nonempty finite
coordinate index `ι` and finite alphabet `α` of cardinality `q = |α| ≥ 2`, if
`0 < p ≤ 1 - q⁻¹`, there exists a nonempty finite code `C : Finset (ι → α)` of minimum Hamming
distance at least `⌈p * |ι|⌉` and cardinality at least `q ^ (|ι| * (1 - H_q(p)))`. -/
theorem exists_finset_code_gilbert_varshamov {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {p : ℝ} (hα : 2 ≤ Fintype.card α) (hι : 0 < Fintype.card ι) (hp0 : 0 < p)
    (hp1 : p ≤ 1 - (Fintype.card α : ℝ)⁻¹) :
    ∃ C : Finset (ι → α), C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → Nat.ceil (p * (Fintype.card ι : ℝ)) ≤ hammingDist u v) ∧
      (Fintype.card α : ℝ) ^
        ((Fintype.card ι : ℝ) * (1 - Real.qaryEntropyBase (Fintype.card α) p)) ≤
        (C.card : ℝ) := by
  classical
  obtain ⟨S, hSne, hsep, hcard⟩ := exists_code_gilbert_varshamov hα hι hp0 hp1
  refine ⟨S.toFinset, Set.toFinset_nonempty.mpr hSne, ?_, ?_⟩
  · intro u hu v hv huv
    exact hsep u (Set.mem_toFinset.mp hu) v (Set.mem_toFinset.mp hv) huv
  · simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using hcard

/-! ### Explicit numerical entropy bounds and downstream Gilbert–Varshamov packings -/

private lemma qaryEntropyBase_two_eighth_eq :
    Real.qaryEntropyBase 2 (1 / 8) =
      (3 / 8 : ℝ) + (7 / 8 : ℝ) * (Real.log (8 / 7) / Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.qaryEntropyBase_def, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [show (1 - (1 / 8 : ℝ)) = (8 / 7 : ℝ)⁻¹ by norm_num,
    show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num,
    Real.log_inv, Real.log_inv, Real.log_pow]
  field_simp [hlog2]
  ring

private lemma qaryEntropyBase_two_quarter_eq :
    Real.qaryEntropyBase 2 (1 / 4) =
      (2 : ℝ) - (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.qaryEntropyBase_def, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  dsimp only
  rw [show (1 - (1 / 4 : ℝ)) = 3 / (2 : ℝ) ^ (2 : ℕ) by norm_num,
    show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
    Real.log_inv, Real.log_div (by norm_num) (by positivity), Real.log_pow]
  field_simp [hlog2]
  ring

/-- **Uniform upper bound at relative distance `1 / 8`**: for every alphabet size `M ≥ 2`,
`H_M(1 / 8) ≤ 3 / 4`. -/
theorem qaryEntropyBase_eighth_le {M : ℕ} (hM : 2 ≤ M) :
    Real.qaryEntropyBase M (1 / 8) ≤ 3 / 4 := by
  have hmono : Real.qaryEntropyBase M (1 / 8) ≤ Real.qaryEntropyBase 2 (1 / 8) :=
    Real.qaryEntropyBase_le_of_le (by decide) hM (by norm_num) (by norm_num)
  have hlog2_gt : (1 / 3 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog87 : Real.log (8 / 7 : ℝ) ≤ 1 / 7 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : Real.log (8 / 7 : ℝ) / Real.log 2 ≤ 3 / 7 := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have h2 : Real.qaryEntropyBase 2 (1 / 8) ≤ 3 / 4 := by
    rw [qaryEntropyBase_two_eighth_eq]
    linarith
  exact hmono.trans h2

/-- **Non-trivial lower witness at `M = 2`, `p = 1 / 8`**: `1 / 2 < H_2(1 / 8)`. -/
theorem half_lt_qaryEntropyBase_two_eighth :
    (1 / 2 : ℝ) < Real.qaryEntropyBase 2 (1 / 8) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 7 / 8 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog87 : (1 / 8 : ℝ) ≤ Real.log (8 / 7 : ℝ) := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)]
  have hdiv : (1 / 7 : ℝ) < Real.log (8 / 7 : ℝ) / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    nlinarith
  rw [qaryEntropyBase_two_eighth_eq]
  linarith

/-- **Sharpness counterexample at `p = 1 / 4`**: `3 / 4 < H_2(1 / 4)`, showing the `3 / 4`
entropy threshold for `p = 1 / 8` fails at `p = 1 / 4`. -/
theorem three_quarters_lt_qaryEntropyBase_two_quarter :
    (3 / 4 : ℝ) < Real.qaryEntropyBase 2 (1 / 4) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog_cmp : 3 * Real.log 3 < 5 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at h
  have hdiv : Real.log 3 / Real.log 2 < 5 / 3 := by
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  rw [qaryEntropyBase_two_quarter_eq]
  linarith

/-- **Uniform upper bound at relative distance `1 / 4`**: for every alphabet size `M ≥ 2`,
`H_M(1 / 4) ≤ 41 / 50` (equivalently, `0.18 = 9 / 50 ≤ 1 - H_M(1 / 4)`). -/
theorem qaryEntropyBase_quarter_le {M : ℕ} (hM : 2 ≤ M) :
    Real.qaryEntropyBase M (1 / 4) ≤ 41 / 50 := by
  have hmono : Real.qaryEntropyBase M (1 / 4) ≤ Real.qaryEntropyBase 2 (1 / 4) :=
    Real.qaryEntropyBase_le_of_le (by decide) hM (by norm_num) (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_cmp : 118 * Real.log 2 ≤ 75 * Real.log 3 := by
    have h2 := Real.log_two_lt_d9
    have h3 := Real.log_three_gt_d9
    linarith
  have hdiv : 118 / 75 ≤ Real.log 3 / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    linarith
  have h2 : Real.qaryEntropyBase 2 (1 / 4) ≤ 41 / 50 := by
    rw [qaryEntropyBase_two_quarter_eq]
    linarith
  exact hmono.trans h2

private lemma exists_finset_code_gilbert_varshamov_of_qaryEntropyBase_le {M m₀ : ℕ} {p r : ℝ}
    (hM : 2 ≤ M) (hm₀ : 0 < m₀) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hH : Real.qaryEntropyBase M p ≤ 1 - r) :
    ∃ C : Finset (Fin m₀ → Fin M),
      C.Nonempty ∧ (M : ℝ) ^ (r * (m₀ : ℝ)) ≤ (C.card : ℝ) ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p * (m₀ : ℝ) ≤ (hammingDist u v : ℝ) := by
  have hM_inv : (M : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num) (by exact_mod_cast hM : (2 : ℝ) ≤ M)
  have hp1 : p ≤ 1 - (Fintype.card (Fin M) : ℝ)⁻¹ := by
    rw [Fintype.card_fin]
    linarith
  obtain ⟨C, hCne, hsep, hcard⟩ :=
    exists_finset_code_gilbert_varshamov (ι := Fin m₀) (α := Fin M)
      (by simpa [Fintype.card_fin] using hM)
      (by simpa [Fintype.card_fin] using hm₀) hp0 hp1
  simp only [Fintype.card_fin] at hsep hcard
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hexp_le : r * (m₀ : ℝ) ≤ (m₀ : ℝ) * (1 - Real.qaryEntropyBase M p) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m₀)
  have hpow_le : (M : ℝ) ^ (r * (m₀ : ℝ)) ≤ (C.card : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp_le).trans hcard
  refine ⟨C, hCne, hpow_le, fun u hu v hv huv ↦ ?_⟩
  have hceil : p * (m₀ : ℝ) ≤ (Nat.ceil (p * (m₀ : ℝ)) : ℝ) := Nat.le_ceil _
  exact hceil.trans (Nat.cast_le.mpr (hsep u hu v hv huv))

/-- **Explicit Gilbert–Varshamov packing at relative distance `1 / 8`**: for every alphabet size
`M ≥ 2` and block length `m₀ ≥ 8`, there exists a finite code `C : Finset (Fin m₀ → Fin M)`
of size at least `4` and at least `M ^ ((m₀ : ℝ) / 4)` whose distinct codewords are separated by
Hamming distance at least `(m₀ : ℝ) / 8`. -/
theorem exists_finset_code_gilbert_varshamov_eighth {M m₀ : ℕ} (hM : 2 ≤ M) (hm₀ : 8 ≤ m₀) :
    ∃ C : Finset (Fin m₀ → Fin M),
      4 ≤ C.card ∧ (M : ℝ) ^ ((m₀ : ℝ) / 4) ≤ (C.card : ℝ) ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (m₀ : ℝ) / 8 ≤ (hammingDist u v : ℝ) := by
  obtain ⟨C, -, hpow_le, hsep⟩ := exists_finset_code_gilbert_varshamov_of_qaryEntropyBase_le
    (M := M) (m₀ := m₀) (p := 1 / 8) (r := 1 / 4) hM (by omega) (by norm_num) (by norm_num)
    (by linarith [qaryEntropyBase_eighth_le hM])
  have hpow : (M : ℝ) ^ ((m₀ : ℝ) / 4) ≤ (C.card : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using hpow_le
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have h4_le_pow : (4 : ℝ) ≤ (M : ℝ) ^ ((m₀ : ℝ) / 4) := by
    have h2m : (2 : ℝ) ^ (2 : ℝ) ≤ (M : ℝ) ^ ((m₀ : ℝ) / 4) :=
      (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hM) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by
          have : (8 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀
          linarith))
    norm_num at h2m
    exact h2m
  have hC4 : 4 ≤ C.card := by exact_mod_cast h4_le_pow.trans hpow
  refine ⟨C, hC4, hpow, fun u hu v hv huv ↦ ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using hsep u hu v hv huv

/-- **Explicit Gilbert–Varshamov packing at relative distance `1 / 4`**: for every alphabet size
`M ≥ 2` and block length `m₀ ≥ 1`, there exists a nonempty finite code
`C : Finset (Fin m₀ → Fin M)` of size at least `M ^ ((9 / 50 : ℝ) * m₀)` whose distinct codewords
are separated by Hamming distance at least `(m₀ : ℝ) / 4`. -/
theorem exists_finset_code_gilbert_varshamov_quarter {M m₀ : ℕ} (hM : 2 ≤ M) (hm₀ : 1 ≤ m₀) :
    ∃ C : Finset (Fin m₀ → Fin M),
      C.Nonempty ∧ (M : ℝ) ^ ((9 / 50 : ℝ) * (m₀ : ℝ)) ≤ (C.card : ℝ) ∧
        ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (m₀ : ℝ) / 4 ≤ (hammingDist u v : ℝ) := by
  obtain ⟨C, hCne, hpow_le, hsep⟩ := exists_finset_code_gilbert_varshamov_of_qaryEntropyBase_le
    (M := M) (m₀ := m₀) (p := 1 / 4) (r := 9 / 50) hM hm₀ (by norm_num) (by norm_num)
    (by linarith [qaryEntropyBase_quarter_le hM])
  refine ⟨C, hCne, hpow_le, fun u hu v hv huv ↦ ?_⟩
  simpa [div_eq_mul_inv, mul_comm] using hsep u hu v hv huv

end Coding
