module

public import PaperLib.NumberTheory.Beatty.Basic

import Mathlib.Tactic.Linarith

/-!
# Classical Wythoff Sequences, Iterated Compositions, and the Wythoff Swap Involution

This module develops the arithmetic theory of the classical Wythoff sequences
$a(n) = \lfloor n \varphi \rfloor_+$ (`Beatty.natSeq Real.goldenRatio n`),
$b(n) = \lfloor n \varphi^2 \rfloor_+$ (`Beatty.natSeq (Real.goldenRatio ^ 2) n`), and
$B_{\varphi - 1}^+(n) = \lfloor n (\varphi - 1) \rfloor_+$
(`Beatty.natSeq (Real.goldenRatio - 1) n`), building directly on `Beatty.natSeq`, `Beatty.index`,
`Beatty.fraenkelAlpha_one`, `Beatty.fraenkelBeta_one`, and `Real.goldenRatio` (Berlekamp, Conway,
and Guy, *Winning Ways for Your Mathematical Plays*, Academic Press, 1982; Silber, *Fibonacci
Quarterly* **14** (1976), 289--294; Kimberling, *American Mathematical Monthly* **101** (1994),
430--438).

## Main declarations

* `Beatty.holderConjugate_goldenRatio`, `Beatty.irrational_goldenRatio_sq`,
  `Beatty.natSeq_goldenRatio_sq`, `Beatty.disjoint_natSeq_goldenRatio`,
  `Beatty.natSeq_goldenRatio_union`, `Beatty.existsUnique_natSeq_goldenRatio`,
  `Beatty.le_natSeq_goldenRatio`, `Beatty.natSeq_goldenRatio_sub_one`: Rayleigh complementarity,
  shift identity $b(n) = a(n) + n$, and conjugate sequence $B_{\varphi - 1}^+(n) = a(n) - n$.
* `Beatty.natSeq_goldenRatio_comp_self`, `Beatty.natSeq_goldenRatio_comp_self_add_one`,
  `Beatty.natSeq_goldenRatio_comp_sq`, `Beatty.natSeq_goldenRatio_comp_sq_add_one`,
  `Beatty.natSeq_goldenRatio_sq_comp_self`, `Beatty.natSeq_goldenRatio_sq_comp_sq`: classical
  iterated Wythoff composition identities.
* `Beatty.natSeq_goldenRatio_pred_of_pred_eq_natSeq`, `Beatty.natSeq_goldenRatio_of_pred_eq_natSeq`,
  `Beatty.natSeq_goldenRatio_diff_of_pred_eq_natSeq`,
  `Beatty.natSeq_goldenRatio_pred_of_pred_eq_sq`, `Beatty.natSeq_goldenRatio_of_pred_eq_sq`,
  `Beatty.natSeq_goldenRatio_diff_of_pred_eq_sq`, `Beatty.natSeq_goldenRatio_diff_mem`,
  `Beatty.natSeq_goldenRatio_sq_diff_eq`, `Beatty.natSeq_goldenRatio_sq_diff_mem`:
  first-difference and predecessor-index formulas for $a$ and $b$.
* `Beatty.wythoffSwap`, `Beatty.wythoffSwap_involutive`, `Beatty.wythoffSwap_bijective`,
  `Beatty.wythoffSwap_eq_of_mem_natSeq_goldenRatio`,
  `Beatty.wythoffSwap_eq_of_mem_natSeq_goldenRatio_sq`, `Beatty.wythoffSwap_eq_ite_floor`,
  `Beatty.wythoffSwap_sub_self_bijective`: the classical Wythoff swap involution on $\mathbb{N}$
  and its signed difference bijection $\mathbb{N} \to \mathbb{Z}$.

## References

* Luis Martínez, Iker Malaina, *Wythoff-Fibonacci Sequences and a Perturbed Greedy
  Almost-involution*, arXiv:2607.00814 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Beatty

private lemma goldenRatio_mul_sub_one : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
  have hsq := Real.goldenRatio_sq
  linarith

private lemma natSeq_goldenRatio_eq_iff_bounds {m k : ℕ} :
    natSeq Real.goldenRatio m = k ↔
      (k : ℝ) ≤ (m : ℝ) * Real.goldenRatio ∧ (m : ℝ) * Real.goldenRatio < (k : ℝ) + 1 := by
  rw [natSeq_def, Nat.floor_eq_iff (mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le)]

private lemma goldenRatio_comp_sq_aux (n : ℕ) :
    let m := natSeq Real.goldenRatio n
    let δ := (n : ℝ) * Real.goldenRatio - (m : ℝ)
    0 ≤ δ ∧ δ < 1 ∧
      ((m + n : ℕ) : ℝ) * Real.goldenRatio =
        (2 * (m : ℝ) + (n : ℝ)) + δ * (2 - Real.goldenRatio) := by
  dsimp only
  set m := natSeq Real.goldenRatio n
  have hm_ge : (m : ℝ) ≤ (n : ℝ) * Real.goldenRatio :=
    (natSeq_goldenRatio_eq_iff_bounds.1 rfl).1
  have hm_lt : (n : ℝ) * Real.goldenRatio < (m : ℝ) + 1 :=
    (natSeq_goldenRatio_eq_iff_bounds.1 rfl).2
  have hsq := Real.goldenRatio_sq
  refine ⟨sub_nonneg.2 hm_ge, by linarith, ?_⟩
  push_cast
  nlinarith

/-!
## Rayleigh complementarity, shift identities, and compositions
-/

section BasicAndCompositions

/-- The golden ratio and its square form a real Hölder conjugate pair:
$\varphi^{-1} + \varphi^{-2} = 1$. -/
theorem holderConjugate_goldenRatio : Real.goldenRatio.HolderConjugate (Real.goldenRatio ^ 2) := by
  simpa [fraenkelAlpha_one, fraenkelBeta_one] using holderConjugate_fraenkel 1

/-- The square $\varphi^2$ of the golden ratio is irrational. -/
theorem irrational_goldenRatio_sq : Irrational (Real.goldenRatio ^ 2) := by
  simpa [fraenkelBeta_one] using irrational_fraenkelBeta (le_refl 1)

/-- Shift identity relating the upper and lower Wythoff sequences:
$\lfloor n \varphi^2 \rfloor_+ = \lfloor n \varphi \rfloor_+ + n$ for all $n \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_sq (n : ℕ) :
    natSeq (Real.goldenRatio ^ 2) n = natSeq Real.goldenRatio n + n := by
  simpa [fraenkelAlpha_one, fraenkelBeta_one] using natSeq_fraenkelBeta 1 n

/-- The positive images of the lower and upper Wythoff sequences are disjoint. -/
theorem disjoint_natSeq_goldenRatio :
    Disjoint (natSeq Real.goldenRatio '' Set.Ioi 0)
      (natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0) :=
  disjoint_natSeq_pos holderConjugate_goldenRatio Real.goldenRatio_irrational

/-- The positive images of the lower and upper Wythoff sequences cover $\mathbb{N}_{>0}$. -/
theorem natSeq_goldenRatio_union :
    natSeq Real.goldenRatio '' Set.Ioi 0 ∪ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 =
      Set.Ioi 0 :=
  natSeq_pos_union holderConjugate_goldenRatio Real.goldenRatio_irrational

/-- Every positive integer $x > 0$ appears in at most and at least one of the positive Wythoff
sequences $\lfloor m \varphi \rfloor_+$ or $\lfloor m \varphi^2 \rfloor_+$ at a unique index
$m > 0$. -/
theorem existsUnique_natSeq_goldenRatio {x : ℕ} (hx : 0 < x) :
    ∃! m : ℕ, 0 < m ∧ (natSeq Real.goldenRatio m = x ∨ natSeq (Real.goldenRatio ^ 2) m = x) :=
  existsUnique_natSeq_pos holderConjugate_goldenRatio Real.goldenRatio_irrational hx

/-- Lower bound $n \le \lfloor n \varphi \rfloor_+$ for all $n \in \mathbb{N}$. -/
theorem le_natSeq_goldenRatio (n : ℕ) : n ≤ natSeq Real.goldenRatio n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [natSeq_def, Nat.le_floor_iff (mul_nonneg hn Real.goldenRatio_pos.le)]
  nlinarith [Real.one_lt_goldenRatio]

/-- Evaluation of the conjugate Beatty sequence at $\varphi - 1$:
$\lfloor n (\varphi - 1) \rfloor_+ = \lfloor n \varphi \rfloor_+ - n$ for all $n \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_sub_one (n : ℕ) :
    natSeq (Real.goldenRatio - 1) n = natSeq Real.goldenRatio n - n := by
  have hle := le_natSeq_goldenRatio n
  have hnn : 0 ≤ (n : ℝ) * (Real.goldenRatio - 1) :=
    mul_nonneg n.cast_nonneg (sub_nonneg.2 Real.one_lt_goldenRatio.le)
  have hlo : (natSeq Real.goldenRatio n : ℝ) ≤ (n : ℝ) * Real.goldenRatio := by
    rw [natSeq_def]
    exact Nat.floor_le (mul_nonneg n.cast_nonneg Real.goldenRatio_pos.le)
  have hhi : (n : ℝ) * Real.goldenRatio < (natSeq Real.goldenRatio n : ℝ) + 1 := by
    rw [natSeq_def]
    exact Nat.lt_floor_add_one _
  rw [natSeq_def, Nat.floor_eq_iff hnn, Nat.cast_sub hle]
  constructor <;> linarith

/-- Integer-cast version of $\lfloor n (\varphi - 1) \rfloor_+ = \lfloor n \varphi \rfloor_+ - n$
for all $n \in \mathbb{N}$. -/
theorem intCast_natSeq_goldenRatio_sub_one (n : ℕ) :
    (natSeq (Real.goldenRatio - 1) n : ℤ) = (natSeq Real.goldenRatio n : ℤ) - (n : ℤ) := by
  have := le_natSeq_goldenRatio n; rw [natSeq_goldenRatio_sub_one]; omega

/-- Self-composition of the lower Wythoff sequence for $n \ge 1$:
$a(a(n)) = b(n) - 1 = a(n) + n - 1$. -/
theorem natSeq_goldenRatio_comp_self {n : ℕ} (hn : 1 ≤ n) :
    natSeq Real.goldenRatio (natSeq Real.goldenRatio n) =
      natSeq (Real.goldenRatio ^ 2) n - 1 := by
  set m := natSeq Real.goldenRatio n
  have hm_pos : 1 ≤ m := le_trans hn (le_natSeq_goldenRatio n)
  have hm_ge : (m : ℝ) ≤ (n : ℝ) * Real.goldenRatio := (natSeq_goldenRatio_eq_iff_bounds.1 rfl).1
  have hm_lt : (n : ℝ) * Real.goldenRatio < (m : ℝ) + 1 :=
    (natSeq_goldenRatio_eq_iff_bounds.1 rfl).2
  have hne : (n : ℝ) * Real.goldenRatio ≠ (m : ℝ) :=
    (Real.goldenRatio_irrational.natCast_mul (by omega)).ne_nat m
  have hm_strict : (m : ℝ) < (n : ℝ) * Real.goldenRatio := lt_of_le_of_ne hm_ge hne.symm
  have hφ_sub : 0 < Real.goldenRatio - 1 := sub_pos.2 Real.one_lt_goldenRatio
  have hmul := goldenRatio_mul_sub_one
  have hup : (m : ℝ) * Real.goldenRatio < (m : ℝ) + (n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hm_strict hφ_sub; nlinarith
  have hnm_lt : ((n : ℝ) - 1) * Real.goldenRatio < (m : ℝ) := by
    have hφ1 := Real.one_lt_goldenRatio; linarith
  have hlo : (m : ℝ) + (n : ℝ) - 1 < (m : ℝ) * Real.goldenRatio := by
    have h1 := mul_lt_mul_of_pos_right hnm_lt hφ_sub; nlinarith
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_eq_iff_bounds,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

/-- Integer-cast version of $a(a(n)) = b(n) - 1$ for $n \ge 1$. -/
theorem intCast_natSeq_goldenRatio_comp_self {n : ℕ} (hn : 1 ≤ n) :
    (natSeq Real.goldenRatio (natSeq Real.goldenRatio n) : ℤ) =
      (natSeq (Real.goldenRatio ^ 2) n : ℤ) - 1 := by
  have := le_natSeq_goldenRatio n; rw [natSeq_goldenRatio_comp_self hn, natSeq_goldenRatio_sq]
  omega

/-- Shifted self-composition $a(a(n) + 1) = b(n) + 1$ for all $n \in \mathbb{N}$ (and in
particular $n \ge 1$). -/
theorem natSeq_goldenRatio_comp_self_add_one (n : ℕ) :
    natSeq Real.goldenRatio (natSeq Real.goldenRatio n + 1) =
      natSeq (Real.goldenRatio ^ 2) n + 1 := by
  set m := natSeq Real.goldenRatio n
  have hm_ge : (m : ℝ) ≤ (n : ℝ) * Real.goldenRatio := (natSeq_goldenRatio_eq_iff_bounds.1 rfl).1
  have hm_lt : (n : ℝ) * Real.goldenRatio < (m : ℝ) + 1 :=
    (natSeq_goldenRatio_eq_iff_bounds.1 rfl).2
  have hφ_sub : 0 < Real.goldenRatio - 1 := sub_pos.2 Real.one_lt_goldenRatio
  have hmul := goldenRatio_mul_sub_one
  have hup_m : (m : ℝ) * Real.goldenRatio ≤ (m : ℝ) + (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hm_ge hφ_sub.le; nlinarith
  have hlo : (m : ℝ) + (n : ℝ) + 1 < ((m : ℝ) + 1) * Real.goldenRatio := by
    have h1 := mul_lt_mul_of_pos_right hm_lt hφ_sub; nlinarith
  have hup : ((m : ℝ) + 1) * Real.goldenRatio < (m : ℝ) + (n : ℝ) + 2 := by
    have hφ2 := Real.goldenRatio_lt_two; linarith
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_eq_iff_bounds]
  change ((m + n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.goldenRatio ∧
    ((m + 1 : ℕ) : ℝ) * Real.goldenRatio < ((m + n + 1 : ℕ) : ℝ) + 1
  push_cast
  constructor <;> linarith

/-- Composition $a(b(n)) = 2 a(n) + n$ for all $n \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_comp_sq (n : ℕ) :
    natSeq Real.goldenRatio (natSeq (Real.goldenRatio ^ 2) n) =
      2 * natSeq Real.goldenRatio n + n := by
  obtain ⟨hδ_nn, hδ_lt, hid⟩ := goldenRatio_comp_sq_aux n
  have h2sub_pos : 0 < 2 - Real.goldenRatio := sub_pos.2 Real.goldenRatio_lt_two
  have h2sub_lt : 2 - Real.goldenRatio < 1 := by linarith [Real.one_lt_goldenRatio]
  have herr_nn : 0 ≤ ((n : ℝ) * Real.goldenRatio - (natSeq Real.goldenRatio n : ℝ)) *
      (2 - Real.goldenRatio) := mul_nonneg hδ_nn h2sub_pos.le
  have herr_lt : ((n : ℝ) * Real.goldenRatio - (natSeq Real.goldenRatio n : ℝ)) *
      (2 - Real.goldenRatio) < 1 := by nlinarith
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_eq_iff_bounds, hid]
  push_cast
  constructor <;> linarith

/-- Shifted composition $a(b(n) + 1) = 2 a(n) + n + 1$ for all $n \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_comp_sq_add_one (n : ℕ) :
    natSeq Real.goldenRatio (natSeq (Real.goldenRatio ^ 2) n + 1) =
      2 * natSeq Real.goldenRatio n + n + 1 := by
  obtain ⟨hδ_nn, hδ_lt, hid⟩ := goldenRatio_comp_sq_aux n
  have h2sub_pos : 0 < 2 - Real.goldenRatio := sub_pos.2 Real.goldenRatio_lt_two
  have hsub1_pos : 0 < Real.goldenRatio - 1 := sub_pos.2 Real.one_lt_goldenRatio
  set δ := (n : ℝ) * Real.goldenRatio - (natSeq Real.goldenRatio n : ℝ)
  have herr_nn : 0 ≤ (Real.goldenRatio - 1) + δ * (2 - Real.goldenRatio) :=
    add_nonneg hsub1_pos.le (mul_nonneg hδ_nn h2sub_pos.le)
  have herr_lt : (Real.goldenRatio - 1) + δ * (2 - Real.goldenRatio) < 1 := by nlinarith
  have hid1 : ((natSeq Real.goldenRatio n + n + 1 : ℕ) : ℝ) * Real.goldenRatio =
      (2 * (natSeq Real.goldenRatio n : ℝ) + (n : ℝ) + 1) +
        (Real.goldenRatio - 1) + δ * (2 - Real.goldenRatio) := by
    push_cast at hid ⊢
    linarith
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_eq_iff_bounds, hid1]
  push_cast
  constructor <;> linarith

/-- Composition $b(a(n)) = 2 a(n) + n - 1$ for $n \ge 1$. -/
theorem natSeq_goldenRatio_sq_comp_self {n : ℕ} (hn : 1 ≤ n) :
    natSeq (Real.goldenRatio ^ 2) (natSeq Real.goldenRatio n) =
      2 * natSeq Real.goldenRatio n + n - 1 := by
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_comp_self hn, natSeq_goldenRatio_sq]
  have := le_natSeq_goldenRatio n; omega

/-- Integer-cast version of $b(a(n)) = 2 a(n) + n - 1$ for $n \ge 1$. -/
theorem intCast_natSeq_goldenRatio_sq_comp_self {n : ℕ} (hn : 1 ≤ n) :
    (natSeq (Real.goldenRatio ^ 2) (natSeq Real.goldenRatio n) : ℤ) =
      2 * (natSeq Real.goldenRatio n : ℤ) + (n : ℤ) - 1 := by
  have := le_natSeq_goldenRatio n; rw [natSeq_goldenRatio_sq_comp_self hn]; omega

/-- Composition $b(b(n)) = 3 a(n) + 2 n$ for all $n \in \mathbb{N}$. -/
theorem natSeq_goldenRatio_sq_comp_sq (n : ℕ) :
    natSeq (Real.goldenRatio ^ 2) (natSeq (Real.goldenRatio ^ 2) n) =
      3 * natSeq Real.goldenRatio n + 2 * n := by
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_comp_sq, natSeq_goldenRatio_sq]; omega

/-- Predecessor evaluation when $j - 1 = a(n)$ ($j \ge 2$, $n \ge 1$):
$a(j - 1) = n + j - 2$. -/
theorem natSeq_goldenRatio_pred_of_pred_eq_natSeq {j n : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (hjn : j - 1 = natSeq Real.goldenRatio n) :
    natSeq Real.goldenRatio (j - 1) = n + j - 2 := by
  rw [hjn, natSeq_goldenRatio_comp_self hn, natSeq_goldenRatio_sq]; omega

/-- Successor evaluation when $j - 1 = a(n)$ ($j \ge 2$): $a(j) = n + j$. -/
theorem natSeq_goldenRatio_of_pred_eq_natSeq {j n : ℕ} (hj : 2 ≤ j)
    (hjn : j - 1 = natSeq Real.goldenRatio n) :
    natSeq Real.goldenRatio j = n + j := by
  have hj_eq : j = natSeq Real.goldenRatio n + 1 := by omega
  rw [hj_eq, natSeq_goldenRatio_comp_self_add_one, natSeq_goldenRatio_sq]; omega

/-- First-difference value $a(j) - a(j - 1) = 2$ when $j - 1 = a(n)$ ($j \ge 2$, $n \ge 1$). -/
theorem natSeq_goldenRatio_diff_of_pred_eq_natSeq {j n : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (hjn : j - 1 = natSeq Real.goldenRatio n) :
    natSeq Real.goldenRatio j - natSeq Real.goldenRatio (j - 1) = 2 := by
  rw [natSeq_goldenRatio_of_pred_eq_natSeq hj hjn,
    natSeq_goldenRatio_pred_of_pred_eq_natSeq hj hn hjn]; omega

/-- Integer-cast first-difference identity $(a(j) : \mathbb{Z}) - (a(j - 1) : \mathbb{Z}) = 2$
when $j - 1 = a(n)$ ($j \ge 2$, $n \ge 1$). -/
theorem intCast_natSeq_goldenRatio_diff_of_pred_eq_natSeq {j n : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (hjn : j - 1 = natSeq Real.goldenRatio n) :
    (natSeq Real.goldenRatio j : ℤ) - (natSeq Real.goldenRatio (j - 1) : ℤ) = 2 := by
  have := (natSeq_strictMono Real.one_lt_goldenRatio).monotone (Nat.sub_le j 1)
  have := natSeq_goldenRatio_diff_of_pred_eq_natSeq hj hn hjn; omega

/-- Predecessor evaluation when $j - 1 = b(n)$ ($j \ge 2$): $a(j - 1) = 2 j - 2 - n$. -/
theorem natSeq_goldenRatio_pred_of_pred_eq_sq {j n : ℕ} (hj : 2 ≤ j)
    (hjn : j - 1 = natSeq (Real.goldenRatio ^ 2) n) :
    natSeq Real.goldenRatio (j - 1) = 2 * j - 2 - n := by
  have hsq := natSeq_goldenRatio_sq n; have := le_natSeq_goldenRatio n
  rw [hjn, natSeq_goldenRatio_comp_sq]; omega

/-- Successor evaluation when $j - 1 = b(n)$ ($j \ge 2$): $a(j) = 2 j - 1 - n$. -/
theorem natSeq_goldenRatio_of_pred_eq_sq {j n : ℕ} (hj : 2 ≤ j)
    (hjn : j - 1 = natSeq (Real.goldenRatio ^ 2) n) :
    natSeq Real.goldenRatio j = 2 * j - 1 - n := by
  have hj_eq : j = natSeq (Real.goldenRatio ^ 2) n + 1 := by omega
  have hsq := natSeq_goldenRatio_sq n; have := le_natSeq_goldenRatio n
  rw [hj_eq, natSeq_goldenRatio_comp_sq_add_one]; omega

/-- First-difference value $a(j) - a(j - 1) = 1$ when $j - 1 = b(n)$ ($j \ge 2$). -/
theorem natSeq_goldenRatio_diff_of_pred_eq_sq {j n : ℕ} (hj : 2 ≤ j)
    (hjn : j - 1 = natSeq (Real.goldenRatio ^ 2) n) :
    natSeq Real.goldenRatio j - natSeq Real.goldenRatio (j - 1) = 1 := by
  have hsq := natSeq_goldenRatio_sq n; have := le_natSeq_goldenRatio n
  rw [natSeq_goldenRatio_of_pred_eq_sq hj hjn,
    natSeq_goldenRatio_pred_of_pred_eq_sq hj hjn]; omega

/-- Integer-cast first-difference identity $(a(j) : \mathbb{Z}) - (a(j - 1) : \mathbb{Z}) = 1$
when $j - 1 = b(n)$ ($j \ge 2$). -/
theorem intCast_natSeq_goldenRatio_diff_of_pred_eq_sq {j n : ℕ} (hj : 2 ≤ j)
    (hjn : j - 1 = natSeq (Real.goldenRatio ^ 2) n) :
    (natSeq Real.goldenRatio j : ℤ) - (natSeq Real.goldenRatio (j - 1) : ℤ) = 1 := by
  have := (natSeq_strictMono Real.one_lt_goldenRatio).monotone (Nat.sub_le j 1)
  have := natSeq_goldenRatio_diff_of_pred_eq_sq hj hjn; omega

/-- Every first difference $a(j) - a(j - 1)$ for $j \ge 1$ equals $1$ or $2$. -/
theorem natSeq_goldenRatio_diff_mem {j : ℕ} (hj : 1 ≤ j) :
    natSeq Real.goldenRatio j - natSeq Real.goldenRatio (j - 1) = 1 ∨
      natSeq Real.goldenRatio j - natSeq Real.goldenRatio (j - 1) = 2 := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · left
    have h1 : natSeq Real.goldenRatio 1 = 1 := by
      rw [natSeq_goldenRatio_eq_iff_bounds]; norm_num
      exact ⟨Real.one_lt_goldenRatio.le, Real.goldenRatio_lt_two⟩
    simp [h1]
  · obtain ⟨n, ⟨hnpos, hnr | hns⟩, _⟩ := existsUnique_natSeq_goldenRatio (by omega : 0 < j - 1)
    · exact Or.inr (natSeq_goldenRatio_diff_of_pred_eq_natSeq hj2 hnpos hnr.symm)
    · exact Or.inl (natSeq_goldenRatio_diff_of_pred_eq_sq hj2 hns.symm)

/-- First-difference link $b(j) - b(j - 1) = (a(j) - a(j - 1)) + 1$ for all $j \ge 1$. -/
theorem natSeq_goldenRatio_sq_diff_eq {j : ℕ} (hj : 1 ≤ j) :
    natSeq (Real.goldenRatio ^ 2) j - natSeq (Real.goldenRatio ^ 2) (j - 1) =
      natSeq Real.goldenRatio j - natSeq Real.goldenRatio (j - 1) + 1 := by
  have := (natSeq_strictMono Real.one_lt_goldenRatio).monotone (Nat.sub_le j 1)
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_sq]; omega

/-- Integer-cast first-difference link
$(b(j) : \mathbb{Z}) - (b(j - 1) : \mathbb{Z}) = (a(j) : \mathbb{Z}) - (a(j - 1) : \mathbb{Z}) + 1$
for all $j \ge 1$. -/
theorem intCast_natSeq_goldenRatio_sq_diff_eq {j : ℕ} (hj : 1 ≤ j) :
    (natSeq (Real.goldenRatio ^ 2) j : ℤ) - (natSeq (Real.goldenRatio ^ 2) (j - 1) : ℤ) =
      (natSeq Real.goldenRatio j : ℤ) - (natSeq Real.goldenRatio (j - 1) : ℤ) + 1 := by
  rw [natSeq_goldenRatio_sq, natSeq_goldenRatio_sq]; omega

/-- Every first difference $b(j) - b(j - 1)$ for $j \ge 1$ equals $2$ or $3$. -/
theorem natSeq_goldenRatio_sq_diff_mem {j : ℕ} (hj : 1 ≤ j) :
    natSeq (Real.goldenRatio ^ 2) j - natSeq (Real.goldenRatio ^ 2) (j - 1) = 2 ∨
      natSeq (Real.goldenRatio ^ 2) j - natSeq (Real.goldenRatio ^ 2) (j - 1) = 3 := by
  rw [natSeq_goldenRatio_sq_diff_eq hj]
  rcases natSeq_goldenRatio_diff_mem hj with h | h <;> simp [h]

end BasicAndCompositions

/-!
## Classical Wythoff swap involution
-/

section WythoffSwap

/-- The classical Wythoff swap map $q : \mathbb{N} \to \mathbb{N}$, sending $0 \mapsto 0$ and
exchanging $a(n) = \lfloor n \varphi \rfloor_+$ with $b(n) = \lfloor n \varphi^2 \rfloor_+$
for every $n \ge 1$. -/
noncomputable def wythoffSwap (j : ℕ) : ℕ :=
  if j = 0 then 0
  else
    let n := index Real.goldenRatio (Real.goldenRatio ^ 2) j
    if natSeq Real.goldenRatio n = j then natSeq (Real.goldenRatio ^ 2) n
    else natSeq Real.goldenRatio n

/-- Definitional unfolding of `Beatty.wythoffSwap`. -/
theorem wythoffSwap_def (j : ℕ) :
    wythoffSwap j =
      if j = 0 then 0
      else
        let n := index Real.goldenRatio (Real.goldenRatio ^ 2) j
        if natSeq Real.goldenRatio n = j then natSeq (Real.goldenRatio ^ 2) n
        else natSeq Real.goldenRatio n := by
  rfl

/-- The classical Wythoff swap fixes $0$. -/
@[simp, grind =]
theorem wythoffSwap_zero : wythoffSwap 0 = 0 := by
  simp [wythoffSwap]

/-- The Wythoff swap maps $a(n)$ to $b(n)$ for every $n \in \mathbb{N}$. -/
theorem wythoffSwap_natSeq_goldenRatio (n : ℕ) :
    wythoffSwap (natSeq Real.goldenRatio n) = natSeq (Real.goldenRatio ^ 2) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : 0 < natSeq Real.goldenRatio n := natSeq_pos Real.one_lt_goldenRatio.le hn
  have hidx : index Real.goldenRatio (Real.goldenRatio ^ 2) (natSeq Real.goldenRatio n) = n :=
    index_natSeq_left holderConjugate_goldenRatio Real.goldenRatio_irrational n
  rw [wythoffSwap_def]
  dsimp only
  split_ifs with h0 heq
  · exact (hpos.ne' h0).elim
  · rw [hidx]
  · rw [hidx] at heq; exact (heq rfl).elim

/-- The Wythoff swap maps $b(n)$ to $a(n)$ for every $n \in \mathbb{N}$. -/
theorem wythoffSwap_natSeq_goldenRatio_sq (n : ℕ) :
    wythoffSwap (natSeq (Real.goldenRatio ^ 2) n) = natSeq Real.goldenRatio n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : 0 < natSeq (Real.goldenRatio ^ 2) n :=
    natSeq_pos holderConjugate_goldenRatio.symm.lt.le hn
  have hidx :
      index Real.goldenRatio (Real.goldenRatio ^ 2) (natSeq (Real.goldenRatio ^ 2) n) = n :=
    index_natSeq_right holderConjugate_goldenRatio Real.goldenRatio_irrational n
  have hne : natSeq Real.goldenRatio n ≠ natSeq (Real.goldenRatio ^ 2) n := fun heq ↦
    Set.disjoint_left.1 disjoint_natSeq_goldenRatio ⟨n, hn, heq⟩ ⟨n, hn, rfl⟩
  rw [wythoffSwap_def]
  dsimp only
  split_ifs with h0 heq
  · exact (hpos.ne' h0).elim
  · rw [hidx] at heq; exact (hne heq).elim
  · rw [hidx]

/-- Direct floor evaluation of `wythoffSwap` on $a(\mathbb{N}_{>0})$:
$q_j = \lfloor \varphi j \rfloor_+ + 1$ for $j \in a(\mathbb{N}_{>0})$. -/
theorem wythoffSwap_eq_of_mem_natSeq_goldenRatio {j : ℕ}
    (hj : j ∈ natSeq Real.goldenRatio '' Set.Ioi 0) :
    wythoffSwap j = natSeq Real.goldenRatio j + 1 := by
  obtain ⟨n, hn, rfl⟩ := hj
  have hn1 : 1 ≤ n := hn
  have hbn : 1 ≤ natSeq (Real.goldenRatio ^ 2) n := by
    rw [natSeq_goldenRatio_sq]; have := le_natSeq_goldenRatio n; omega
  rw [wythoffSwap_natSeq_goldenRatio, natSeq_goldenRatio_comp_self hn1]
  omega

/-- Direct floor evaluation of `wythoffSwap` on $b(\mathbb{N}_{>0})$:
$q_j = \lfloor (\varphi - 1) j \rfloor_+$ for $j \in b(\mathbb{N}_{>0})$. -/
theorem wythoffSwap_eq_of_mem_natSeq_goldenRatio_sq {j : ℕ}
    (hj : j ∈ natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0) :
    wythoffSwap j = natSeq (Real.goldenRatio - 1) j := by
  obtain ⟨n, _, rfl⟩ := hj
  rw [wythoffSwap_natSeq_goldenRatio_sq, natSeq_goldenRatio_sub_one, natSeq_goldenRatio_comp_sq,
    natSeq_goldenRatio_sq]
  omega

/-- Explicit piecewise floor characterization of `wythoffSwap` for all $j \in \mathbb{N}$. -/
theorem wythoffSwap_eq_ite_floor (j : ℕ) :
    wythoffSwap j =
      if j = 0 then 0
      else if natSeq Real.goldenRatio ⌈(j : ℝ) / Real.goldenRatio⌉₊ = j then
        natSeq Real.goldenRatio j + 1
      else natSeq (Real.goldenRatio - 1) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hcov : j ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [natSeq_goldenRatio_union]; exact hj
  rcases hcov with hjA | hjB
  · obtain ⟨n, hn, hnj⟩ := hjA
    have hceil : natSeq Real.goldenRatio ⌈(j : ℝ) / Real.goldenRatio⌉₊ = j :=
      ((natSeq_eq_iff_ceil Real.one_lt_goldenRatio Real.goldenRatio_irrational hj).1 hnj).2
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj.ne'), ite_eq_left_of_eq_true _ _ (eq_true hceil)]
    exact wythoffSwap_eq_of_mem_natSeq_goldenRatio ⟨n, hn, hnj⟩
  · have hnotA : ¬ natSeq Real.goldenRatio ⌈(j : ℝ) / Real.goldenRatio⌉₊ = j := by
      intro hceil
      have hpos_c : 0 < ⌈(j : ℝ) / Real.goldenRatio⌉₊ :=
        Nat.ceil_pos.2 (div_pos (by exact_mod_cast hj) Real.goldenRatio_pos)
      exact Set.disjoint_left.1 disjoint_natSeq_goldenRatio
        ⟨⌈(j : ℝ) / Real.goldenRatio⌉₊, hpos_c, hceil⟩ hjB
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj.ne'),
      ite_eq_right_of_eq_false _ _ (eq_false hnotA)]
    exact wythoffSwap_eq_of_mem_natSeq_goldenRatio_sq hjB

/-- The classical Wythoff swap map is an involution on $\mathbb{N}$. -/
@[simp]
theorem wythoffSwap_involutive : Function.Involutive wythoffSwap := by
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hcov : j ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [natSeq_goldenRatio_union]; exact hj
  rcases hcov with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
  · rw [wythoffSwap_natSeq_goldenRatio, wythoffSwap_natSeq_goldenRatio_sq]
  · rw [wythoffSwap_natSeq_goldenRatio_sq, wythoffSwap_natSeq_goldenRatio]

/-- The classical Wythoff swap map is a bijection $\mathbb{N} \to \mathbb{N}$. -/
theorem wythoffSwap_bijective : Function.Bijective wythoffSwap :=
  wythoffSwap_involutive.bijective

/-- Signed displacement of `wythoffSwap` at $a(n)$: $(q_{a(n)} : \mathbb{Z}) - a(n) = n$. -/
theorem wythoffSwap_sub_self_natSeq_goldenRatio (n : ℕ) :
    (wythoffSwap (natSeq Real.goldenRatio n) : ℤ) - (natSeq Real.goldenRatio n : ℤ) = (n : ℤ) := by
  rw [wythoffSwap_natSeq_goldenRatio, natSeq_goldenRatio_sq]; omega

/-- Signed displacement of `wythoffSwap` at $b(n)$: $(q_{b(n)} : \mathbb{Z}) - b(n) = -n$. -/
theorem wythoffSwap_sub_self_natSeq_goldenRatio_sq (n : ℕ) :
    (wythoffSwap (natSeq (Real.goldenRatio ^ 2) n) : ℤ) -
      (natSeq (Real.goldenRatio ^ 2) n : ℤ) = -(n : ℤ) := by
  rw [wythoffSwap_natSeq_goldenRatio_sq, natSeq_goldenRatio_sq]; omega

/-- The signed displacement $(q_j : \mathbb{Z}) - (j : \mathbb{Z})$ vanishes if and only if
$j = 0$. -/
theorem wythoffSwap_sub_self_eq_zero_iff (j : ℕ) :
    (wythoffSwap j : ℤ) - (j : ℤ) = 0 ↔ j = 0 := by
  constructor
  · intro h; by_contra hj0
    have hj : 0 < j := Nat.pos_of_ne_zero hj0
    have hcov : j ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
        natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
      rw [natSeq_goldenRatio_union]; exact hj
    rcases hcov with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
    · have : 0 < n := hn; rw [wythoffSwap_sub_self_natSeq_goldenRatio] at h; omega
    · have : 0 < n := hn; rw [wythoffSwap_sub_self_natSeq_goldenRatio_sq] at h; omega
  · rintro rfl; simp

private lemma eq_natSeq_goldenRatio_of_wythoffSwap_sub {w m : ℕ} (hm : 1 ≤ m)
    (hw : (wythoffSwap w : ℤ) - (w : ℤ) = (m : ℤ)) : w = natSeq Real.goldenRatio m := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp at hw; omega
  have hcov : w ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [natSeq_goldenRatio_union]; exact hw0
  rcases hcov with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
  · rw [wythoffSwap_sub_self_natSeq_goldenRatio] at hw; rw [show n = m by omega]
  · rw [wythoffSwap_sub_self_natSeq_goldenRatio_sq] at hw; omega

private lemma eq_natSeq_goldenRatio_sq_of_wythoffSwap_sub {w m : ℕ} (hm : 1 ≤ m)
    (hw : (wythoffSwap w : ℤ) - (w : ℤ) = -(m : ℤ)) : w = natSeq (Real.goldenRatio ^ 2) m := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp at hw; omega
  have hcov : w ∈ natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [natSeq_goldenRatio_union]; exact hw0
  rcases hcov with ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩
  · rw [wythoffSwap_sub_self_natSeq_goldenRatio] at hw; omega
  · rw [wythoffSwap_sub_self_natSeq_goldenRatio_sq] at hw; rw [show n = m by omega]

/-- The signed displacement map $j \mapsto (q_j : \mathbb{Z}) - (j : \mathbb{Z})$ is a bijection
$\mathbb{N} \to \mathbb{Z}$. -/
theorem wythoffSwap_sub_self_bijective :
    Function.Bijective (fun j : ℕ ↦ (wythoffSwap j : ℤ) - (j : ℤ)) := by
  constructor
  · intro j₁ j₂ heq; dsimp only at heq
    rcases lt_trichotomy ((wythoffSwap j₁ : ℤ) - (j₁ : ℤ)) 0 with hneg | hzero | hpos
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -((wythoffSwap j₁ : ℤ) - (j₁ : ℤ)))
      have hm1 : 1 ≤ m := by omega
      exact (eq_natSeq_goldenRatio_sq_of_wythoffSwap_sub hm1 (by omega)).trans
        (eq_natSeq_goldenRatio_sq_of_wythoffSwap_sub hm1 (by omega)).symm
    · rw [(wythoffSwap_sub_self_eq_zero_iff j₁).1 hzero,
        (wythoffSwap_sub_self_eq_zero_iff j₂).1 (heq.symm.trans hzero)]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
      have hm1 : 1 ≤ m := by omega
      exact (eq_natSeq_goldenRatio_of_wythoffSwap_sub hm1 hm).trans
        (eq_natSeq_goldenRatio_of_wythoffSwap_sub hm1 (heq.symm.trans hm)).symm
  · intro z; dsimp only
    rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
      exact ⟨natSeq (Real.goldenRatio ^ 2) m,
        by rw [wythoffSwap_sub_self_natSeq_goldenRatio_sq]; omega⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hzpos.le
      exact ⟨natSeq Real.goldenRatio m,
        by rw [wythoffSwap_sub_self_natSeq_goldenRatio]; omega⟩

end WythoffSwap

/-!
## Concrete small values and sharpness witnesses
-/

section Examples

/-- Concrete initial values of the classical Wythoff sequences and `wythoffSwap` for
small arguments. -/
theorem wythoff_small_values :
    (natSeq Real.goldenRatio 0 = 0 ∧ natSeq Real.goldenRatio 1 = 1 ∧
      natSeq Real.goldenRatio 2 = 3 ∧ natSeq Real.goldenRatio 3 = 4 ∧
      natSeq Real.goldenRatio 4 = 6 ∧ natSeq Real.goldenRatio 5 = 8 ∧
      natSeq Real.goldenRatio 6 = 9) ∧
    (natSeq (Real.goldenRatio ^ 2) 1 = 2 ∧ natSeq (Real.goldenRatio ^ 2) 2 = 5 ∧
      natSeq (Real.goldenRatio ^ 2) 3 = 7) ∧
    (natSeq (Real.goldenRatio - 1) 1 = 0 ∧ natSeq (Real.goldenRatio - 1) 2 = 1 ∧
      natSeq (Real.goldenRatio - 1) 4 = 2) ∧
    (wythoffSwap 0 = 0 ∧ wythoffSwap 1 = 2 ∧ wythoffSwap 2 = 1 ∧
      wythoffSwap 3 = 5 ∧ wythoffSwap 5 = 3) := by
  have hvals := natSeq_fraenkelAlpha_one_values; rw [fraenkelAlpha_one] at hvals
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6⟩ := hvals
  have hb1 : natSeq (Real.goldenRatio ^ 2) 1 = 2 := by rw [natSeq_goldenRatio_sq, ha1]
  have hb2 : natSeq (Real.goldenRatio ^ 2) 2 = 5 := by rw [natSeq_goldenRatio_sq, ha2]
  have hb3 : natSeq (Real.goldenRatio ^ 2) 3 = 7 := by rw [natSeq_goldenRatio_sq, ha3]
  have hc1 : natSeq (Real.goldenRatio - 1) 1 = 0 := by rw [natSeq_goldenRatio_sub_one, ha1]
  have hc2 : natSeq (Real.goldenRatio - 1) 2 = 1 := by rw [natSeq_goldenRatio_sub_one, ha2]
  have hc4 : natSeq (Real.goldenRatio - 1) 4 = 2 := by rw [natSeq_goldenRatio_sub_one, ha4]
  have hq0 : wythoffSwap 0 = 0 := wythoffSwap_zero
  have hq1 : wythoffSwap 1 = 2 := by have h := wythoffSwap_natSeq_goldenRatio 1; rwa [ha1, hb1] at h
  have hq2 : wythoffSwap 2 = 1 := by
    have h := wythoffSwap_natSeq_goldenRatio_sq 1; rwa [ha1, hb1] at h
  have hq3 : wythoffSwap 3 = 5 := by have h := wythoffSwap_natSeq_goldenRatio 2; rwa [ha2, hb2] at h
  have hq5 : wythoffSwap 5 = 3 := by
    have h := wythoffSwap_natSeq_goldenRatio_sq 2; rwa [ha2, hb2] at h
  exact ⟨⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6⟩, ⟨hb1, hb2, hb3⟩, ⟨hc1, hc2, hc4⟩,
    ⟨hq0, hq1, hq2, hq3, hq5⟩⟩

/-- Sharpness witness for $n \ge 1$ in the self-composition identity: at $n = 0$,
$a(a(0)) = 0 \ne -1 = b(0) - 1$ in $\mathbb{Z}$. -/
theorem wythoff_comp_sharpness_zero :
    (natSeq Real.goldenRatio (natSeq Real.goldenRatio 0) : ℤ) ≠
      (natSeq (Real.goldenRatio ^ 2) 0 : ℤ) - 1 := by simp

/-- Sharpness witness for the floor formula of `wythoffSwap`: $q_0 = 0 \ne 1 = a(0) + 1$ and
$q_2 = 1 \ne 4 = a(2) + 1$. -/
theorem wythoffSwap_floor_sharpness :
    wythoffSwap 0 ≠ natSeq Real.goldenRatio 0 + 1 ∧
      wythoffSwap 2 ≠ natSeq Real.goldenRatio 2 + 1 := by
  obtain ⟨⟨_, _, ha2, _⟩, _, _, ⟨hq0, _, hq2, _⟩⟩ := wythoff_small_values; omega

end Examples

end Beatty
