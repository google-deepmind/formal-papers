module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Nesterenko's Linear Independence Criterion

This module formalizes Nesterenko's linear independence criterion from Section 1 of Tanguy Rivoal,
*La fonction Zêta de Riemann prend une infinité de valeurs irrationnelles aux entiers impairs*:

Given $N$ real numbers $\theta_1, \dots, \theta_N$ and integer sequences $(p_{n, i})_{n \ge 0}$
such that
1. $\log \left|\sum_{i=1}^N p_{n, i} \theta_i\right| = n \log \alpha + o(n)$ with $0 < \alpha < 1$,
2. $\log |p_{n, i}| \le n \log \beta + o(n)$ for each $i = 1, \dots, N$ with $\beta > 1$,

the $\mathbb{Q}$-vector space spanned by $\theta_1, \dots, \theta_N$ satisfies
$$\dim_{\mathbb{Q}}(\mathbb{Q}\theta_1 + \cdots + \mathbb{Q}\theta_N) \ge
  1 - \frac{\log \alpha}{\log \beta}.$$

The proof follows the elementary Fischler–Zudilin pigeonhole reduction: after expressing
$\theta_1, \dots, \theta_N$ in a scaled $\mathbb{Q}$-basis of their span and normalizing one
nonzero basis coordinate to $1$, simultaneous rational approximation via Dirichlet's box principle
produces an integer combination whose linear form is simultaneously nonzero (by the lower bound on
$|\sum_i p_{n, i} \theta_i|$) and strictly smaller than $1$ in absolute value whenever
$\dim_{\mathbb{Q}} < 1 - \log \alpha / \log \beta$. We also prove sharpness on $(1, \sqrt{2})$ via
powers of $3 - 2\sqrt{2}$.

## Main declarations

* `PaperLib.Real.nesterenko_finrank_span_ge_of_tendsto`: Nesterenko's criterion from logarithmic
  limit and exponential coefficient bounds.
* `PaperLib.Real.nesterenko_finrank_span_ge`: Nesterenko's criterion in the little-$o$ logarithmic
  form stated in Section 1 of Rivoal (2000).
* `PaperLib.Real.nesterenko_finrank_span_ge_of_rpow`: $n$-th root formulation matching the root
  limits of Section 2.
* `PaperLib.Real.exists_nesterenko_sharp_witness_fin_two`: `[Nontrivial]` sharpness witness on
  $(1, \sqrt{2})$ attaining equality $\dim_{\mathbb{Q}} = 2 = 1 - \log \alpha / \log \beta$.
* `PaperLib.Real.exists_not_nesterenko_bound_without_lower_bound`: `[Nontrivial]` negative witness
  showing that omitting the lower bound in condition (i) allows $\dim_{\mathbb{Q}} < 1 -
  \log \alpha / \log \beta$.
-/

public section

open Asymptotics Filter Real Topology

namespace PaperLib.Real

section NesterenkoCriterion

/-- Dirichlet's simultaneous approximation theorem via finite-box pigeonhole: for $m \ge 1$,
$\theta : \mathrm{Fin}\,m \to \mathbb{R}$, and $M \ge 1$, there exist $1 \le X \le M^m$ and
$x : \mathrm{Fin}\,m \to \mathbb{Z}$ with $|X \theta_j - x_j| < 1 / M$ for all $j$. -/
private lemma exists_simultaneous_dirichlet_approx {m : ℕ} (θ : Fin m → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ X : ℕ, 1 ≤ X ∧ X ≤ M ^ m ∧
      ∃ x : Fin m → ℤ, ∀ j : Fin m, |(X : ℝ) * θ j - (x j : ℝ)| < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let box : Fin (M ^ m + 1) → (Fin m → Fin M) := fun t j ↦
    ⟨⌊(M : ℝ) * Int.fract ((t.val : ℝ) * θ j)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))]
      calc (M : ℝ) * Int.fract ((t.val : ℝ) * θ j)
          < (M : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hM_pos
        _ = (M : ℝ) := mul_one _⟩
  have hcard : Fintype.card (Fin m → Fin M) < Fintype.card (Fin (M ^ m + 1)) := by
    simp
  obtain ⟨a, b, hab, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hwlog : ∀ u v : Fin (M ^ m + 1), u < v → box u = box v →
      ∃ X : ℕ, 1 ≤ X ∧ X ≤ M ^ m ∧
        ∃ x : Fin m → ℤ, ∀ j : Fin m, |(X : ℝ) * θ j - (x j : ℝ)| < 1 / (M : ℝ) := by
    intro u v huv hbuv
    refine ⟨v.val - u.val, by omega, by omega,
      fun j ↦ ⌊(v.val : ℝ) * θ j⌋ - ⌊(u.val : ℝ) * θ j⌋, fun j ↦ ?_⟩
    have hj := congrArg Fin.val (congrFun hbuv j)
    dsimp [box] at hj
    set f₁ : ℝ := Int.fract ((u.val : ℝ) * θ j)
    set f₂ : ℝ := Int.fract ((v.val : ℝ) * θ j)
    have hf₁_lo : (⌊(M : ℝ) * f₁⌋₊ : ℝ) ≤ (M : ℝ) * f₁ :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    have hf₁_hi : (M : ℝ) * f₁ < (⌊(M : ℝ) * f₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hf₂_lo : (⌊(M : ℝ) * f₁⌋₊ : ℝ) ≤ (M : ℝ) * f₂ := by
      rw [hj]; exact Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
    have hf₂_hi : (M : ℝ) * f₂ < (⌊(M : ℝ) * f₁⌋₊ : ℝ) + 1 := by
      rw [hj]; exact Nat.lt_floor_add_one _
    have hdiff_eq : ((v.val - u.val : ℕ) : ℝ) * θ j -
        ((⌊(v.val : ℝ) * θ j⌋ - ⌊(u.val : ℝ) * θ j⌋ : ℤ) : ℝ) = f₂ - f₁ := by
      have hsub_cast : ((v.val - u.val : ℕ) : ℝ) = (v.val : ℝ) - (u.val : ℝ) :=
        Nat.cast_sub (le_of_lt huv)
      have hu_eq := Int.floor_add_fract ((u.val : ℝ) * θ j)
      have hv_eq := Int.floor_add_fract ((v.val : ℝ) * θ j)
      rw [hsub_cast, Int.cast_sub]
      dsimp [f₁, f₂]
      linarith
    rw [hdiff_eq]
    have habs : |f₂ - f₁| * (M : ℝ) < 1 := by
      rw [← abs_of_pos hM_pos, ← abs_mul, abs_lt]
      exact ⟨by nlinarith, by nlinarith⟩
    exact (lt_div_iff₀ hM_pos).mpr habs
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hwlog a b hlt hbox
  · exact hwlog b a hgt hbox.symm

/-- Logarithmic gap helper for the two upper bounds in `exists_nesterenko_window_scale`. -/
private lemma nesterenko_log_window_bounds {m N₀ M X n : ℕ} {A B δ : ℝ}
    (hδ_pos : 0 < δ) (hAδ_pos : 0 < A - δ) (hBδ_pos : 0 < B + δ) (hAB_pos : 0 < A + B + 2 * δ)
    (hgap3 : (A - (m : ℝ) * B) / 2 ≤ (A - δ) - (m : ℝ) * (B + 3 * δ))
    (hgap1 : (A - (m : ℝ) * B) / 2 ≤ (A - δ) - (m : ℝ) * (B + δ))
    (hlt : (m : ℝ) * B < A)
    (hlogX_le : log (X : ℝ) ≤ (m : ℝ) * log (M : ℝ))
    (hn_le_L1 : (n : ℝ) ≤ max (N₀ : ℝ) ((log 2 + log (X : ℝ)) / (A - δ)) + 1)
    (hK1 : ((N₀ : ℝ) + 2) * (A + B + 2 * δ) + log (m : ℝ) + 1 < log (M : ℝ))
    (hK2 : ((N₀ : ℝ) + 2) * (B + δ) + log (2 * (m : ℝ)) + 1 < log (M : ℝ))
    (hK3 : (2 + log (m : ℝ) / (A + B + 2 * δ) + log 2 / (A - δ)) /
      (((A - (m : ℝ) * B) / 2) / ((A + B + 2 * δ) * (A - δ))) + 1 < log (M : ℝ))
    (hK4 : (2 + log (2 * (m : ℝ)) / (B + δ) + log 2 / (A - δ)) /
      (((A - (m : ℝ) * B) / 2) / ((B + δ) * (A - δ))) + 1 < log (M : ℝ)) :
    (n : ℝ) * (A + B + 2 * δ) < log (M : ℝ) + log (X : ℝ) - log (m : ℝ) ∧
      (n : ℝ) * (B + δ) < log (M : ℝ) - log (2 * (m : ℝ)) := by
  set η : ℝ := (A - (m : ℝ) * B) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set c₁ : ℝ := η / ((A + B + 2 * δ) * (A - δ))
  set c₂ : ℝ := η / ((B + δ) * (A - δ))
  have hc₁_pos : 0 < c₁ := div_pos hη_pos (mul_pos hAB_pos hAδ_pos)
  have hc₂_pos : 0 < c₂ := div_pos hη_pos (mul_pos hBδ_pos hAδ_pos)
  set L : ℝ := max (N₀ : ℝ) ((log 2 + log (X : ℝ)) / (A - δ))
  have hlogX_nn : 0 ≤ log (X : ℝ) := by
    by_cases hX0 : X = 0
    · simp [hX0]
    · exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hX0)
  constructor
  · rcases le_total ((log 2 + log (X : ℝ)) / (A - δ)) (N₀ : ℝ) with hLN | hNL
    · have hL_eq : L = (N₀ : ℝ) := max_eq_left hLN
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) + 1 := by linarith
      nlinarith
    · have hL_eq : L = (log 2 + log (X : ℝ)) / (A - δ) := max_eq_right hNL
      have hc₁M : 2 + log (m : ℝ) / (A + B + 2 * δ) + log 2 / (A - δ) < c₁ * log (M : ℝ) :=
        mul_comm (log (M : ℝ)) c₁ ▸ (div_lt_iff₀ hc₁_pos).mp (lt_trans (lt_add_one _) hK3)
      have hden1 : 0 < (A + B + 2 * δ) * (A - δ) := mul_pos hAB_pos hAδ_pos
      have hlogM_pos : 0 < log (M : ℝ) := by
        have hnum_nn : 0 ≤ 2 + log (m : ℝ) / (A + B + 2 * δ) + log 2 / (A - δ) := by
          have : 0 ≤ log (m : ℝ) := by
            by_cases hm0 : m = 0
            · simp [hm0]
            · exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm0)
          have : 0 ≤ log 2 := log_nonneg (by norm_num)
          positivity
        exact lt_of_le_of_lt (div_nonneg hnum_nn hc₁_pos.le) (lt_trans (lt_add_one _) hK3)
      have hdiff_frac : c₁ * log (M : ℝ) ≤
          log (M : ℝ) / (A + B + 2 * δ) + log (X : ℝ) / (A + B + 2 * δ) -
            log (X : ℝ) / (A - δ) := by
        have hlhs : c₁ * log (M : ℝ) = (η * log (M : ℝ)) / ((A + B + 2 * δ) * (A - δ)) := by
          dsimp [c₁]; ring
        have hrhs : log (M : ℝ) / (A + B + 2 * δ) + log (X : ℝ) / (A + B + 2 * δ) -
            log (X : ℝ) / (A - δ) =
            ((A - δ) * log (M : ℝ) - (B + 3 * δ) * log (X : ℝ)) /
              ((A + B + 2 * δ) * (A - δ)) := by
          field_simp [hAB_pos.ne', hAδ_pos.ne']; ring
        rw [hlhs, hrhs, div_le_div_iff_of_pos_right hden1]
        have hB3_nn : 0 ≤ B + 3 * δ := by linarith
        have hmul_le : (B + 3 * δ) * log (X : ℝ) ≤ (m : ℝ) * (B + 3 * δ) * log (M : ℝ) := by
          nlinarith
        dsimp [η] at hgap3 ⊢
        nlinarith
      have hn_div : (n : ℝ) < (log (M : ℝ) + log (X : ℝ) - log (m : ℝ)) / (A + B + 2 * δ) := by
        have h1 : L + 1 = log 2 / (A - δ) + log (X : ℝ) / (A - δ) + 1 := by
          rw [hL_eq, add_div]
        have h2 : (log (M : ℝ) + log (X : ℝ) - log (m : ℝ)) / (A + B + 2 * δ) =
            log (M : ℝ) / (A + B + 2 * δ) + log (X : ℝ) / (A + B + 2 * δ) -
              log (m : ℝ) / (A + B + 2 * δ) := by ring
        linarith
      exact (lt_div_iff₀ hAB_pos).mp hn_div
  · rcases le_total ((log 2 + log (X : ℝ)) / (A - δ)) (N₀ : ℝ) with hLN | hNL
    · have hL_eq : L = (N₀ : ℝ) := max_eq_left hLN
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) + 1 := by linarith
      nlinarith
    · have hL_eq : L = (log 2 + log (X : ℝ)) / (A - δ) := max_eq_right hNL
      have hc₂M : 2 + log (2 * (m : ℝ)) / (B + δ) + log 2 / (A - δ) < c₂ * log (M : ℝ) :=
        mul_comm (log (M : ℝ)) c₂ ▸ (div_lt_iff₀ hc₂_pos).mp (lt_trans (lt_add_one _) hK4)
      have hden2 : 0 < (B + δ) * (A - δ) := mul_pos hBδ_pos hAδ_pos
      have hlogM_pos : 0 < log (M : ℝ) := by
        have hnum_nn : 0 ≤ 2 + log (2 * (m : ℝ)) / (B + δ) + log 2 / (A - δ) := by
          have : 0 ≤ log (2 * (m : ℝ)) := by
            by_cases hm0 : m = 0
            · simp [hm0]
            · have : (1 : ℝ) ≤ 2 * (m : ℝ) := by
                have : 1 ≤ m := Nat.pos_of_ne_zero hm0
                have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
                linarith
              exact log_nonneg this
          have : 0 ≤ log 2 := log_nonneg (by norm_num)
          positivity
        exact lt_of_le_of_lt (div_nonneg hnum_nn hc₂_pos.le) (lt_trans (lt_add_one _) hK4)
      have hdiff_frac : c₂ * log (M : ℝ) ≤ log (M : ℝ) / (B + δ) - log (X : ℝ) / (A - δ) := by
        have hlhs : c₂ * log (M : ℝ) = (η * log (M : ℝ)) / ((B + δ) * (A - δ)) := by
          dsimp [c₂]; ring
        have hrhs : log (M : ℝ) / (B + δ) - log (X : ℝ) / (A - δ) =
            ((A - δ) * log (M : ℝ) - (B + δ) * log (X : ℝ)) / ((B + δ) * (A - δ)) := by
          field_simp [hBδ_pos.ne', hAδ_pos.ne']
        rw [hlhs, hrhs, div_le_div_iff_of_pos_right hden2]
        have hmul_le : (B + δ) * log (X : ℝ) ≤ (m : ℝ) * (B + δ) * log (M : ℝ) := by
          nlinarith
        dsimp [η] at hgap1 ⊢
        nlinarith
      have hn_div : (n : ℝ) < (log (M : ℝ) - log (2 * (m : ℝ))) / (B + δ) := by
        have h1 : L + 1 = log 2 / (A - δ) + log (X : ℝ) / (A - δ) + 1 := by
          rw [hL_eq, add_div]
        have h2 : (log (M : ℝ) - log (2 * (m : ℝ))) / (B + δ) =
            log (M : ℝ) / (B + δ) - log (2 * (m : ℝ)) / (B + δ) := sub_div _ _ _
        linarith
      exact (lt_div_iff₀ hBδ_pos).mp hn_div

/-- Window-selection helper: if $m B < A$, for sufficiently large $M$ every $1 \le X \le M^m$
admits an integer $n \ge N_0$ simultaneously lying in the nonvanishing and sub-unit windows. -/
private lemma exists_nesterenko_window_scale {m N₀ : ℕ} (hm : 1 ≤ m)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hlt : (m : ℝ) * B < A) :
    let δ := min (A / 4) ((A - (m : ℝ) * B) / (2 * (3 * (m : ℝ) + 1)))
    ∃ M : ℕ, 2 * m + 2 ≤ M ∧ ∀ X : ℕ, 1 ≤ X → X ≤ M ^ m →
      ∃ n : ℕ, N₀ ≤ n ∧
        (X : ℝ) * exp (-(A - δ) * (n : ℝ)) < 1 / 2 ∧
        ((m : ℝ) / (M : ℝ)) * exp ((B + δ) * (n : ℝ)) < 1 / 2 ∧
        ((m : ℝ) / (M : ℝ)) * exp ((B + δ) * (n : ℝ)) <
          (X : ℝ) * exp (-(A + δ) * (n : ℝ)) := by
  intro δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hδ_le1 : δ ≤ A / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ (A - (m : ℝ) * B) / (2 * (3 * (m : ℝ) + 1)) := min_le_right _ _
  have hAδ_pos : 0 < A - δ := by linarith
  have hBδ_pos : 0 < B + δ := by positivity
  have hAB_pos : 0 < A + B + 2 * δ := by positivity
  have hgap3 : (A - (m : ℝ) * B) / 2 ≤ (A - δ) - (m : ℝ) * (B + 3 * δ) := by
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (3 * (m : ℝ) + 1))).mp hδ_le2
    nlinarith
  have hgap1 : (A - (m : ℝ) * B) / 2 ≤ (A - δ) - (m : ℝ) * (B + δ) := by
    have : (m : ℝ) * (B + δ) ≤ (m : ℝ) * (B + 3 * δ) := by nlinarith
    linarith
  set c₁ : ℝ := ((A - (m : ℝ) * B) / 2) / ((A + B + 2 * δ) * (A - δ))
  set c₂ : ℝ := ((A - (m : ℝ) * B) / 2) / ((B + δ) * (A - δ))
  set K : ℝ := max
    (max (((N₀ : ℝ) + 2) * (A + B + 2 * δ) + log (m : ℝ) + 1)
         (((N₀ : ℝ) + 2) * (B + δ) + log (2 * (m : ℝ)) + 1))
    (max ((2 + log (m : ℝ) / (A + B + 2 * δ) + log 2 / (A - δ)) / c₁ + 1)
         ((2 + log (2 * (m : ℝ)) / (B + δ) + log 2 / (A - δ)) / c₂ + 1))
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max ((2 * m + 2 : ℕ) : ℝ) (exp K))
  have hM_ge : 2 * m + 2 ≤ M := by
    have : ((2 * m + 2 : ℕ) : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
    exact le_of_lt (by exact_mod_cast this)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM_gt : K < log (M : ℝ) := by
    rw [← exp_lt_exp, exp_log hM_pos]
    exact lt_of_le_of_lt (le_max_right _ _) hM_gt
  refine ⟨M, hM_ge, fun X hX1 hXpow ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_le : log (X : ℝ) ≤ (m : ℝ) * log (M : ℝ) := by
    have hpow : (X : ℝ) ≤ (M : ℝ) ^ m := by exact_mod_cast hXpow
    simpa only [log_pow] using log_le_log hX_pos hpow
  set L : ℝ := max (N₀ : ℝ) ((log 2 + log (X : ℝ)) / (A - δ))
  have hL_nonneg : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  let n : ℕ := ⌊L⌋₊ + 1
  have hn_gt_L : L < (n : ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one L
  have hn_le_L1 : (n : ℝ) ≤ L + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le hL_nonneg]
  have hn_ge_N₀ : N₀ ≤ n := by
    have : (N₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt_L
    exact le_of_lt (by exact_mod_cast this)
  obtain ⟨hn_ub1, hn_ub2⟩ := nesterenko_log_window_bounds hδ_pos hAδ_pos hBδ_pos hAB_pos hgap3 hgap1
    hlt
    hlogX_le hn_le_L1
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hlogM_gt)
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hlogM_gt)
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hlogM_gt)
    (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hlogM_gt)
  refine ⟨n, hn_ge_N₀, ?_, ?_, ?_⟩
  · have hgt : (log 2 + log (X : ℝ)) / (A - δ) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hn_gt_L
    have hmul : log (2 * (X : ℝ)) < (A - δ) * (n : ℝ) := by
      rw [log_mul two_ne_zero hX_pos.ne', mul_comm]
      exact (div_lt_iff₀ hAδ_pos).mp hgt
    have hexp := exp_lt_exp.mpr hmul
    rw [exp_log (by positivity)] at hexp
    rw [neg_mul, exp_neg]
    calc (X : ℝ) * (exp ((A - δ) * (n : ℝ)))⁻¹
        < (X : ℝ) * (2 * (X : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left (inv_strictAnti₀ (by positivity) hexp) hX_pos
      _ = 1 / 2 := by field_simp [hX_pos.ne']
  · have hmul : (B + δ) * (n : ℝ) < log ((M : ℝ) / (2 * (m : ℝ))) := by
      rw [log_div hM_pos.ne' (by positivity), mul_comm]
      exact hn_ub2
    have hexp := exp_lt_exp.mpr hmul
    rw [exp_log (by positivity)] at hexp
    calc ((m : ℝ) / (M : ℝ)) * exp ((B + δ) * (n : ℝ))
        < ((m : ℝ) / (M : ℝ)) * ((M : ℝ) / (2 * (m : ℝ))) :=
          mul_lt_mul_of_pos_left hexp (by positivity)
      _ = 1 / 2 := by field_simp [hM_pos.ne', hm_pos.ne']
  · have hmul : (A + B + 2 * δ) * (n : ℝ) < log ((M : ℝ) * (X : ℝ) / (m : ℝ)) := by
      rw [log_div (by positivity) hm_pos.ne', log_mul hM_pos.ne' hX_pos.ne', mul_comm]
      exact hn_ub1
    have hexp := exp_lt_exp.mpr hmul
    rw [exp_log (by positivity)] at hexp
    have hsplit : exp ((B + δ) * (n : ℝ)) =
        exp ((A + B + 2 * δ) * (n : ℝ)) * exp (-(A + δ) * (n : ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [hsplit]
    calc ((m : ℝ) / (M : ℝ)) * (exp ((A + B + 2 * δ) * (n : ℝ)) * exp (-(A + δ) * (n : ℝ)))
        = (((m : ℝ) / (M : ℝ)) * exp ((A + B + 2 * δ) * (n : ℝ))) * exp (-(A + δ) * (n : ℝ)) :=
          by ring
      _ < (((m : ℝ) / (M : ℝ)) * ((M : ℝ) * (X : ℝ) / (m : ℝ))) * exp (-(A + δ) * (n : ℝ)) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp (by positivity)) (exp_pos _)
      _ = (X : ℝ) * exp (-(A + δ) * (n : ℝ)) := by
          congr 1; field_simp [hM_pos.ne', hm_pos.ne']

/-- Normalized core of Nesterenko's criterion on `Fin (m + 1)` with last coordinate normalized to
$1$. -/
private lemma nesterenko_normalized_ge {m : ℕ} (hm : 1 ≤ m) (θ : Fin m → ℝ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (q : ℕ → Fin (m + 1) → ℤ)
    (hL : Tendsto (fun n : ℕ ↦
      log |((∑ j : Fin m, (q n j.castSucc : ℝ) * θ j) + (q n (Fin.last m) : ℝ))| / (n : ℝ))
      atTop (𝓝 (-A)))
    (hq : ∀ k : Fin (m + 1), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(q n k : ℝ)| ≤ exp ((B + ε) * (n : ℝ))) :
    A ≤ (m : ℝ) * B := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := min (A / 4) ((A - (m : ℝ) * B) / (2 * (3 * (m : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  set Lseq : ℕ → ℝ := fun n ↦ (∑ j : Fin m, (q n j.castSucc : ℝ) * θ j) + (q n (Fin.last m) : ℝ)
  have hL_lo : ∀ᶠ n : ℕ in atTop, -(A + δ) < log |Lseq n| / (n : ℝ) :=
    (tendsto_order.mp hL).1 _ (by linarith)
  have hL_hi : ∀ᶠ n : ℕ in atTop, log |Lseq n| / (n : ℝ) < -(A - δ) :=
    (tendsto_order.mp hL).2 _ (by linarith)
  have hq_all : ∀ᶠ n : ℕ in atTop, ∀ k : Fin (m + 1), |(q n k : ℝ)| ≤ exp ((B + δ) * (n : ℝ)) :=
    eventually_all.mpr fun k ↦ hq k δ hδ_pos
  have hev := hL_lo.and (hL_hi.and (hq_all.and (eventually_ge_atTop 1)))
  rw [eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  set N₀ : ℕ := max N₁ 1
  obtain ⟨M, hM_ge, hwin⟩ := exists_nesterenko_window_scale (N₀ := N₀) hm hA hB hlt
  obtain ⟨X, hX1, hXpow, x, hx⟩ := exists_simultaneous_dirichlet_approx θ (by omega : 1 ≤ M)
  obtain ⟨n, hnN₀, hI3, hI2, hI1⟩ := hwin X hX1 hXpow
  obtain ⟨hlo_n, hhi_n, hq_n, hn1⟩ := hN₁ n (le_trans (le_max_left N₁ 1) hnN₀)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_ne : Lseq n ≠ 0 := by
    intro h0
    have : δ ≤ A / 4 := min_le_left _ _
    simp [h0] at hhi_n
    linarith
  have hL_abs_lo : exp (-(A + δ) * (n : ℝ)) ≤ |Lseq n| := by
    have hm1 := (lt_div_iff₀ hn_pos).mp hlo_n
    have he := exp_lt_exp.mpr hm1
    rw [exp_log (abs_pos.mpr hL_ne)] at he
    exact he.le
  have hL_abs_hi : |Lseq n| ≤ exp (-(A - δ) * (n : ℝ)) := by
    have hm1 := (div_lt_iff₀ hn_pos).mp hhi_n
    have he := exp_lt_exp.mpr hm1
    rw [exp_log (abs_pos.mpr hL_ne)] at he
    exact he.le
  let Z : ℤ := (∑ j : Fin m, q n j.castSucc * x j) + q n (Fin.last m) * (X : ℤ)
  have hZ_diff : |(X : ℝ) * Lseq n - (Z : ℝ)| ≤ ((m : ℝ) / (M : ℝ)) * exp ((B + δ) * (n : ℝ)) := by
    have hid : (X : ℝ) * Lseq n - (Z : ℝ) =
        ∑ j : Fin m, (q n j.castSucc : ℝ) * ((X : ℝ) * θ j - (x j : ℝ)) := by
      dsimp [Lseq, Z]
      push_cast
      have hmul_sum : (X : ℝ) * (∑ j : Fin m, (q n j.castSucc : ℝ) * θ j) =
          ∑ j : Fin m, (X : ℝ) * ((q n j.castSucc : ℝ) * θ j) := Finset.mul_sum _ _ _
      have hsub_sum : (∑ j : Fin m, (X : ℝ) * ((q n j.castSucc : ℝ) * θ j)) -
          (∑ j : Fin m, (q n j.castSucc : ℝ) * (x j : ℝ)) =
          ∑ j : Fin m, (q n j.castSucc : ℝ) * ((X : ℝ) * θ j - (x j : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hid]
    calc |∑ j : Fin m, (q n j.castSucc : ℝ) * ((X : ℝ) * θ j - (x j : ℝ))|
        ≤ ∑ j : Fin m, |(q n j.castSucc : ℝ) * ((X : ℝ) * θ j - (x j : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, exp ((B + δ) * (n : ℝ)) * (1 / (M : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hq_n j.castSucc) (hx j).le (abs_nonneg _) (exp_pos _).le
      _ = ((m : ℝ) / (M : ℝ)) * exp ((B + δ) * (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have h1 : (X : ℝ) * exp (-(A + δ) * (n : ℝ)) ≤ |(X : ℝ) * Lseq n - (Z : ℝ)| := by
      rw [hZ0, Int.cast_zero, sub_zero, abs_mul, abs_of_pos hX_pos]
      exact mul_le_mul_of_nonneg_left hL_abs_lo hX_pos.le
    linarith
  have hZ_ge_one : (1 : ℝ) ≤ |(Z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
    exact_mod_cast h1
  have hZ_lt_one : |(Z : ℝ)| < 1 := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have htri : |(Z : ℝ)| ≤ |(X : ℝ) * Lseq n| + |(X : ℝ) * Lseq n - (Z : ℝ)| := by
      have : (Z : ℝ) = (X : ℝ) * Lseq n - ((X : ℝ) * Lseq n - (Z : ℝ)) := by ring
      conv_lhs => rw [this]
      exact abs_sub _ _
    have hterm1 : |(X : ℝ) * Lseq n| ≤ (X : ℝ) * exp (-(A - δ) * (n : ℝ)) := by
      rw [abs_mul, abs_of_pos hX_pos]
      exact mul_le_mul_of_nonneg_left hL_abs_hi hX_pos.le
    linarith
  linarith

/-- Integer-matrix basis representation of $\theta_1, \dots, \theta_N$ inside their
$\mathbb{Q}$-span in $\mathbb{R}$. -/
private lemma exists_int_matrix_basis_span {N : ℕ} (θ : Fin N → ℝ) :
    let V := Submodule.span ℚ (Set.range θ)
    let d := Module.finrank ℚ V
    ∃ (ω : Fin d → ℝ) (mMat : Fin N → Fin d → ℤ),
      ∀ i : Fin N, θ i = ∑ j : Fin d, (mMat i j : ℝ) * ω j := by
  intro V d
  have _ : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  let b : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  let r : Fin N → Fin d → ℚ := fun i j ↦ (b.repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩) j
  let D : ℕ := ∏ p : Fin N × Fin d, (r p.1 p.2).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (r p.1 p.2).den_pos
  have hD_ne : (D : ℝ) ≠ 0 := by positivity
  let kFac : Fin N → Fin d → ℕ := fun i j ↦ D / (r i j).den
  have hkFac : ∀ i j, (r i j).den * kFac i j = D := fun i j ↦
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun p : Fin N × Fin d ↦ (r p.1 p.2).den)
      (Finset.mem_univ (i, j)))
  refine ⟨fun j ↦ (b j : ℝ) / (D : ℝ), fun i j ↦ (r i j).num * (kFac i j : ℤ), fun i ↦ ?_⟩
  have hsumV : (⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩ : V) = ∑ j : Fin d, r i j • b j :=
    (b.sum_repr ⟨θ i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
  have hval : θ i = ∑ j : Fin d, (r i j : ℝ) * (b j : ℝ) := by
    have hv := congrArg (Subtype.val : V → ℝ) hsumV
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Rat.smul_def] at hv
    exact hv
  rw [hval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd_ne : ((r i j).den : ℝ) ≠ 0 := by exact_mod_cast (r i j).den_pos.ne'
  have hD_eq : (D : ℝ) = ((r i j).den : ℝ) * (kFac i j : ℝ) := by exact_mod_cast (hkFac i j).symm
  dsimp only
  have hkc_ne : (kFac i j : ℝ) ≠ 0 := fun h0 ↦ hD_ne (by rw [hD_eq, h0, mul_zero])
  rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast, hD_eq]
  field_simp [hd_ne, hkc_ne]

/-- Nonvanishing exponentially decaying integer linear forms require dimension at least $2$. -/
private lemma two_le_of_eventually_ne_zero_exp_decay {d : ℕ} {A : ℝ} (hA : 0 < A)
    (ω : Fin d → ℝ) (q : ℕ → Fin d → ℤ)
    (hL_ev : ∀ᶠ n : ℕ in atTop,
      (∑ j : Fin d, (q n j : ℝ) * ω j) ≠ 0 ∧
        |∑ j : Fin d, (q n j : ℝ) * ω j| < exp (-(A / 2) * (n : ℝ))) :
    2 ≤ d := by
  by_contra hd_lt
  rcases (by omega : d = 0 ∨ d = 1) with hd0 | hd1
  · obtain ⟨n, hn_ne, _⟩ := hL_ev.exists
    apply hn_ne
    exact Finset.sum_eq_zero fun j _ ↦ (Fin.elim0 (hd0 ▸ j))
  · have hω0_ne : ω ⟨0, by omega⟩ ≠ 0 := by
      obtain ⟨n, hn_ne, _⟩ := hL_ev.exists
      intro h0
      apply hn_ne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj, h0, mul_zero]
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt (max 1 (-log |ω ⟨0, by omega⟩| / (A / 2) + 1))
    have hsmall : exp (-(A / 2) * (N_big : ℝ)) < |ω ⟨0, by omega⟩| := by
      have hgt : -log |ω ⟨0, by omega⟩| / (A / 2) < (N_big : ℝ) :=
        lt_of_le_of_lt (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)) hN_big
      have hm := (div_lt_iff₀ (by positivity)).mp hgt
      have he := exp_lt_exp.mpr (by linarith : -(A / 2) * (N_big : ℝ) < log |ω ⟨0, by omega⟩|)
      rwa [exp_log (abs_pos.mpr hω0_ne)] at he
    have hexp_anti : ∀ n ≥ N_big, exp (-(A / 2) * (n : ℝ)) ≤ exp (-(A / 2) * (N_big : ℝ)) := by
      intro n hn
      apply exp_le_exp.mpr
      have : (N_big : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    obtain ⟨n, hn_ge, hn_ne, hn_lt⟩ := (eventually_ge_atTop N_big |>.and hL_ev).exists
    have hterm : (∑ j : Fin d, (q n j : ℝ) * ω j) = (q n ⟨0, by omega⟩ : ℝ) * ω ⟨0, by omega⟩ := by
      have huniv : (Finset.univ : Finset (Fin d)) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [huniv, Finset.sum_singleton]
    have hqn_ne : q n ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ hn_ne (by simp [hterm, h0])
    have hqn_ge : (1 : ℝ) ≤ |(q n ⟨0, by omega⟩ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |q n ⟨0, by omega⟩| := Int.one_le_abs hqn_ne
      exact_mod_cast h1
    have habs_ge : |ω ⟨0, by omega⟩| ≤ |∑ j : Fin d, (q n j : ℝ) * ω j| := by
      rw [hterm, abs_mul]
      calc |ω ⟨0, by omega⟩| = 1 * |ω ⟨0, by omega⟩| := (one_mul _).symm
        _ ≤ |(q n ⟨0, by omega⟩ : ℝ)| * |ω ⟨0, by omega⟩| :=
          mul_le_mul_of_nonneg_right hqn_ge (abs_nonneg _)
    linarith [hexp_anti n hn_ge]

/-- **Nesterenko's linear independence criterion** (logarithmic limit and exponential bound form):
if $0 < \alpha < 1 < \beta$, $\lim_{n \to \infty} \frac{1}{n} \log \left|\sum_i p_{n, i}
\theta_i\right| = \log \alpha$, and $|p_{n, i}| \le \exp((\log \beta + \varepsilon) n)$ eventually
for every $\varepsilon > 0$ and every $i$, then
$\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}(\theta) \ge 1 - \frac{\log \alpha}{\log \beta}$. -/
theorem nesterenko_finrank_span_ge_of_tendsto {N : ℕ} (θ : Fin N → ℝ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (p : ℕ → Fin N → ℤ)
    (hL : Tendsto (fun n : ℕ ↦ log |∑ i : Fin N, (p n i : ℝ) * θ i| / (n : ℝ))
      atTop (𝓝 (log α)))
    (hp : ∀ i : Fin N, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(p n i : ℝ)| ≤ exp ((log β + ε) * (n : ℝ))) :
    1 - log α / log β ≤ (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  set V := Submodule.span ℚ (Set.range θ)
  set d := Module.finrank ℚ V
  set A := -log α
  set B := log β
  have hA : 0 < A := neg_pos.mpr (log_neg hα₀ hα₁)
  have hB : 0 < B := log_pos hβ
  obtain ⟨ω, mMat, hθ_eq⟩ := exists_int_matrix_basis_span θ
  let q : ℕ → Fin d → ℤ := fun n j ↦ ∑ i : Fin N, mMat i j * p n i
  let Lseq : ℕ → ℝ := fun n ↦ ∑ i : Fin N, (p n i : ℝ) * θ i
  have hLq : ∀ n : ℕ, Lseq n = ∑ j : Fin d, (q n j : ℝ) * ω j := fun n ↦ by
    dsimp [Lseq, q]
    simp_rw [hθ_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have hL_ev : ∀ᶠ n : ℕ in atTop, Lseq n ≠ 0 ∧ |Lseq n| < exp (-(A / 2) * (n : ℝ)) := by
    have hhi : ∀ᶠ n : ℕ in atTop, log |Lseq n| / (n : ℝ) < -(A / 2) :=
      (tendsto_order.mp hL).2 _ (by dsimp [A]; linarith)
    filter_upwards [hhi, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hne : Lseq n ≠ 0 := by
      intro h0; simp [h0] at hn; linarith
    refine ⟨hne, ?_⟩
    have hm := (div_lt_iff₀ hn_pos).mp hn
    have he := exp_lt_exp.mpr hm
    rw [exp_log (abs_pos.mpr hne)] at he
    simpa only [mul_comm] using he
  have hd2 : 2 ≤ d := two_le_of_eventually_ne_zero_exp_decay hA ω q
    (hL_ev.mono fun n hn ↦ by rwa [← hLq n])
  obtain ⟨n₀, hn₀_ne, _⟩ := hL_ev.exists
  have hex_ω : ∃ j₀ : Fin d, ω j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hn₀_ne; rw [hLq n₀]; simp [hall]
  obtain ⟨j₀, hj₀⟩ := hex_ω
  set m := d - 1
  have hm : 1 ≤ m := by omega
  let eFin : Fin (m + 1) ≃ Fin d :=
    (finCongr (by omega : m + 1 = d)).trans (Equiv.swap ⟨m, by omega⟩ j₀)
  have he_last : eFin (Fin.last m) = j₀ := by
    dsimp [eFin]
    have hfl : finCongr (by omega : m + 1 = d) (Fin.last m) = ⟨m, by omega⟩ := by
      ext; simp [Fin.last]
    rw [hfl, Equiv.swap_apply_left]
  let θ_norm : Fin m → ℝ := fun j ↦ ω (eFin j.castSucc) / ω j₀
  let q_norm : ℕ → Fin (m + 1) → ℤ := fun n k ↦ q n (eFin k)
  have hsum_norm : ∀ n : ℕ,
      (∑ j : Fin m, (q_norm n j.castSucc : ℝ) * θ_norm j) + (q_norm n (Fin.last m) : ℝ) =
        Lseq n / ω j₀ := fun n ↦ by
    have h1 : Lseq n = ∑ k : Fin (m + 1), (q n (eFin k) : ℝ) * ω (eFin k) := by
      rw [hLq n]
      exact (Equiv.sum_comp eFin fun x ↦ (q n x : ℝ) * ω x).symm
    rw [h1, Fin.sum_univ_castSucc, he_last, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [q_norm, θ_norm]; ring
    · dsimp [q_norm]; rw [he_last, mul_div_cancel_right₀ _ hj₀]
  have hL_norm : Tendsto (fun n : ℕ ↦
      log |((∑ j : Fin m, (q_norm n j.castSucc : ℝ) * θ_norm j) +
        (q_norm n (Fin.last m) : ℝ))| / (n : ℝ)) atTop (𝓝 (-A)) := by
    have hshift : Tendsto (fun n : ℕ ↦
        log |Lseq n| / (n : ℝ) - log |ω j₀| / (n : ℝ)) atTop (𝓝 (-A)) := by
      have h0 : Tendsto (fun n : ℕ ↦ log |ω j₀| / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsub := hL.sub h0
      dsimp [A] at hsub ⊢
      simpa using hsub
    refine hshift.congr' ?_
    filter_upwards [hL_ev] with n ⟨hn_ne, _⟩
    rw [hsum_norm n, abs_div, log_div (abs_ne_zero.mpr hn_ne) (abs_ne_zero.mpr hj₀), sub_div]
  have hq_norm : ∀ k : Fin (m + 1), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(q_norm n k : ℝ)| ≤ exp ((B + ε) * (n : ℝ)) := by
    intro k ε hε
    let C : ℝ := (∑ i : Fin N, |(mMat i (eFin k) : ℝ)|) + 1
    have hC_pos : 1 ≤ C := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hp_half : ∀ᶠ n : ℕ in atTop, ∀ i : Fin N,
        |(p n i : ℝ)| ≤ exp ((B + ε / 2) * (n : ℝ)) :=
      eventually_all.mpr fun i ↦ hp i (ε / 2) (by positivity)
    obtain ⟨N_c, hN_c⟩ := exists_nat_gt (log C / (ε / 2) + 1)
    filter_upwards [hp_half, eventually_ge_atTop N_c] with n hpn hn_ge
    have hC_le_exp : C ≤ exp ((ε / 2) * (n : ℝ)) := by
      have hgt : log C / (ε / 2) < (n : ℝ) := by
        have : (N_c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      have hm := (div_lt_iff₀ (by positivity)).mp hgt
      rw [mul_comm] at hm
      have he := exp_lt_exp.mpr hm
      rw [exp_log (by positivity)] at he
      exact he.le
    calc |(q_norm n k : ℝ)|
        = |∑ i : Fin N, (mMat i (eFin k) : ℝ) * (p n i : ℝ)| := by
          dsimp [q_norm, q]; push_cast; rfl
      _ ≤ ∑ i : Fin N, |(mMat i (eFin k) : ℝ)| * |(p n i : ℝ)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
      _ ≤ ∑ i : Fin N, |(mMat i (eFin k) : ℝ)| * exp ((B + ε / 2) * (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpn i) (abs_nonneg _)
      _ = (∑ i : Fin N, |(mMat i (eFin k) : ℝ)|) * exp ((B + ε / 2) * (n : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C * exp ((B + ε / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (exp_pos _).le
      _ ≤ exp ((ε / 2) * (n : ℝ)) * exp ((B + ε / 2) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le_exp (exp_pos _).le
      _ = exp ((B + ε) * (n : ℝ)) := by rw [← exp_add]; congr 1; ring
  have hle := nesterenko_normalized_ge hm θ_norm hA hB q_norm hL_norm hq_norm
  have hm_cast : (m : ℝ) = (d : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hm_cast] at hle
  have hdiv : -(log α / log β) ≤ (d : ℝ) - 1 := by
    rw [← neg_div]
    exact (div_le_iff₀ hB).mpr (by dsimp [A] at hle; exact hle)
  calc 1 - log α / log β = -(log α / log β) + 1 := by ring
    _ ≤ ((d : ℝ) - 1) + 1 := add_le_add_left hdiv 1
    _ = (d : ℝ) := sub_add_cancel (d : ℝ) 1

/-- **Nesterenko's linear independence criterion** in the little-$o$ logarithmic form: if
$\log \left|\sum_i p_{n, i} \theta_i\right| - n \log \alpha = o(n)$ ($0 < \alpha < 1$) and for each
$i$ there is an $o(n)$ error $e_i(n)$ such that $\log |p_{n, i}| \le n \log \beta + e_i(n)$
eventually ($\beta > 1$), then
$\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}(\theta) \ge 1 - \frac{\log \alpha}{\log \beta}$. -/
theorem nesterenko_finrank_span_ge {N : ℕ} (θ : Fin N → ℝ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (p : ℕ → Fin N → ℤ)
    (hL : (fun n : ℕ ↦ log |∑ i : Fin N, (p n i : ℝ) * θ i| - (n : ℝ) * log α) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ)))
    (hp : ∀ i : Fin N, ∃ e : ℕ → ℝ, e =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, log |(p n i : ℝ)| ≤ (n : ℝ) * log β + e n) :
    1 - log α / log β ≤ (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  refine nesterenko_finrank_span_ge_of_tendsto θ hα₀ hα₁ hβ p ?_ ?_
  · have hdiv : Tendsto (fun n : ℕ ↦
        (log |∑ i : Fin N, (p n i : ℝ) * θ i| - (n : ℝ) * log α) / (n : ℝ)) atTop (𝓝 0) :=
      hL.tendsto_div_nhds_zero
    have hadd := hdiv.add (tendsto_const_nhds (x := log α))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [sub_div, mul_div_cancel_left₀ _ hn_ne, sub_add_cancel]
  · intro i ε hε
    obtain ⟨e, heo, hle⟩ := hp i
    have he_lt : ∀ᶠ n : ℕ in atTop, ‖e n‖ ≤ ε * ‖(n : ℝ)‖ := heo.bound hε
    filter_upwards [hle, he_lt] with n hn_log hn_e
    rcases eq_or_ne (p n i) 0 with h0 | hne
    · simp [h0, (exp_pos _).le]
    · have habs_pos : 0 < |(p n i : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne)
      rw [← log_le_iff_le_exp habs_pos]
      have he_upper : e n ≤ ε * (n : ℝ) := by
        calc e n ≤ |e n| := le_abs_self _
          _ = ‖e n‖ := (Real.norm_eq_abs _).symm
          _ ≤ ε * ‖(n : ℝ)‖ := hn_e
          _ = ε * (n : ℝ) := by rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
      linarith

/-- Root-limit formulation of **Nesterenko's linear independence criterion**: if $0 < \alpha < 1 <
\beta$, $\lim_{n \to \infty} \left|\sum_i p_{n, i} \theta_i\right|^{1/n} = \alpha$, and for each
$i$ and $\varepsilon > 0$ eventually $|p_{n, i}|^{1/n} \le \beta + \varepsilon$, then
$\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}(\theta) \ge 1 - \frac{\log \alpha}{\log \beta}$. -/
theorem nesterenko_finrank_span_ge_of_rpow {N : ℕ} (θ : Fin N → ℝ) {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 1 < β) (p : ℕ → Fin N → ℤ)
    (hL : Tendsto (fun n : ℕ ↦ |∑ i : Fin N, (p n i : ℝ) * θ i| ^ (1 / (n : ℝ))) atTop (𝓝 α))
    (hp : ∀ i : Fin N, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(p n i : ℝ)| ^ (1 / (n : ℝ)) ≤ β + ε) :
    1 - log α / log β ≤ (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  refine nesterenko_finrank_span_ge_of_tendsto θ hα₀ hα₁ hβ p ?_ ?_
  · have hlog : Tendsto (fun n : ℕ ↦
        log (|∑ i : Fin N, (p n i : ℝ) * θ i| ^ (1 / (n : ℝ)))) atTop (𝓝 (log α)) :=
      (continuousAt_log hα₀.ne').tendsto.comp hL
    have hpos : ∀ᶠ n : ℕ in atTop, α / 2 < |∑ i : Fin N, (p n i : ℝ) * θ i| ^ (1 / (n : ℝ)) :=
      (tendsto_order.mp hL).1 _ (by linarith)
    refine hlog.congr' ?_
    filter_upwards [hpos, eventually_ge_atTop 1] with n hn_pos hn1
    have hne : |∑ i : Fin N, (p n i : ℝ) * θ i| ≠ 0 := by
      intro h0
      rw [h0, zero_rpow (by positivity)] at hn_pos
      linarith
    rw [log_rpow (lt_of_le_of_ne (abs_nonneg _) hne.symm), one_div_mul_eq_div]
  · intro i ε hε
    set δ : ℝ := β * (exp ε - 1)
    have hδ_pos : 0 < δ := mul_pos (by linarith) (sub_pos.mpr (one_lt_exp_iff.mpr hε))
    filter_upwards [hp i δ hδ_pos, eventually_ge_atTop 1] with n hn_le hn1
    rcases eq_or_ne (p n i) 0 with h0 | hne
    · simp [h0, (exp_pos _).le]
    · have habs_pos : 0 < |(p n i : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hpow_eq : (|(p n i : ℝ)| ^ (1 / (n : ℝ))) ^ n = |(p n i : ℝ)| := by
        rw [← rpow_natCast, ← rpow_mul habs_pos.le, one_div_mul_cancel hn_pos.ne', rpow_one]
      have hbe_eq : β + δ = exp (log β + ε) := by
        dsimp [δ]; rw [exp_add, exp_log (by linarith)]; ring
      rw [hbe_eq] at hn_le
      calc |(p n i : ℝ)|
          = (|(p n i : ℝ)| ^ (1 / (n : ℝ))) ^ n := hpow_eq.symm
        _ ≤ (exp (log β + ε)) ^ n := pow_le_pow_left₀ (by positivity) hn_le n
        _ = exp ((log β + ε) * (n : ℝ)) := by rw [← exp_natCast_mul, mul_comm]

/-- Sharpness witness for Nesterenko's criterion on $\mathrm{Fin}\,2$: for $\theta = (1, \sqrt{2})$,
$\alpha = 3 - 2\sqrt{2} \in (0, 1)$, and $\beta = 3 + 2\sqrt{2} > 1$, the Pell powers
$(3 - 2\sqrt{2})^n = p_{n, 0} + p_{n, 1} \sqrt{2}$ satisfy all hypotheses of Nesterenko's criterion
and attain equality $\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}(\theta) = 2 =
1 - \frac{\log \alpha}{\log \beta}$. -/
theorem exists_nesterenko_sharp_witness_fin_two :
    ∃ (θ : Fin 2 → ℝ) (α β : ℝ) (p : ℕ → Fin 2 → ℤ),
      0 < α ∧ α < 1 ∧ 1 < β ∧
      Tendsto (fun n : ℕ ↦ log |∑ i : Fin 2, (p n i : ℝ) * θ i| / (n : ℝ))
        atTop (𝓝 (log α)) ∧
      (∀ i : Fin 2, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |(p n i : ℝ)| ≤ exp ((log β + ε) * (n : ℝ))) ∧
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) = 1 - log α / log β ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) = 2 := by
  let θ : Fin 2 → ℝ := ![1, √2]
  let α : ℝ := 3 - 2 * √2
  let β : ℝ := 3 + 2 * √2
  have hsq2_gt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt : √2 < (3 / 2 : ℝ) := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hprod : α * β = 1 := by
    dsimp [α, β]
    have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hβ_gt : 1 < β := by dsimp [β]; linarith
  have hβ_pos : 0 < β := by linarith
  have hα_eq : α = β⁻¹ := eq_inv_of_mul_eq_one_left hprod
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_lt : α < 1 := by rw [hα_eq]; exact inv_lt_one_of_one_lt₀ hβ_gt
  let u : ℤ√2 := ⟨3, -2⟩
  let v : ℤ√2 := ⟨3, 2⟩
  let p : ℕ → Fin 2 → ℤ := fun n ↦ ![(u ^ n).re, (u ^ n).im]
  let liftReal : ℤ√2 →+* ℝ := Zsqrtd.lift ⟨√2, Real.mul_self_sqrt (by norm_num)⟩
  have hlift_u : liftReal u = α := by simp [liftReal, u, α, sub_eq_add_neg]
  have hlift_v : liftReal v = β := by simp [liftReal, v, β]
  have hsum_u : ∀ n : ℕ, (∑ i : Fin 2, (p n i : ℝ) * θ i) = α ^ n := fun n ↦ by
    have hm := map_pow liftReal u n
    rw [hlift_u] at hm
    simp [Fin.sum_univ_two, p, θ, ← hm, liftReal]
  have hconj_pow : ∀ n : ℕ, star (u ^ n) = v ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, star_mul, ih]
      have hsu : star u = v := by ext <;> simp [u, v]
      rw [hsu, mul_comm]
  have hcoeff_bound : ∀ (n : ℕ) (i : Fin 2), |(p n i : ℝ)| ≤ β ^ n := fun n i ↦ by
    have h1_eq : liftReal (u ^ n) = ((u ^ n).re : ℝ) + √2 * ((u ^ n).im : ℝ) := by
      simp [liftReal]; ring
    have h2_eq : liftReal (star (u ^ n)) = ((u ^ n).re : ℝ) - √2 * ((u ^ n).im : ℝ) := by
      have hsre : (star (u ^ n)).re = (u ^ n).re := rfl
      have hsim : (star (u ^ n)).im = -(u ^ n).im := rfl
      simp only [liftReal, Zsqrtd.lift_apply_apply, hsre, hsim, Int.cast_neg]
      ring
    have h1 := (h1_eq.symm.trans (map_pow liftReal u n)).trans (by rw [hlift_u])
    have h2 := (h2_eq.symm.trans (by rw [hconj_pow n, map_pow liftReal v n, hlift_v]))
    have hre : (2 : ℝ) * ((u ^ n).re : ℝ) = α ^ n + β ^ n := by linarith
    have him : (2 : ℝ) * √2 * ((u ^ n).im : ℝ) = α ^ n - β ^ n := by linarith
    have hαn_pos : 0 < α ^ n := pow_pos hα_pos n
    have hαn_le : α ^ n ≤ β ^ n := pow_le_pow_left₀ hα_pos.le (by linarith) n
    fin_cases i
    · dsimp [p]; rw [abs_le]; constructor <;> linarith
    · dsimp [p]; rw [abs_le]; constructor <;> nlinarith
  have hL : Tendsto (fun n : ℕ ↦ log |∑ i : Fin 2, (p n i : ℝ) * θ i| / (n : ℝ))
      atTop (𝓝 (log α)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [hsum_u n, abs_of_pos (pow_pos hα_pos n), log_pow, mul_div_cancel_left₀ _ hn_ne]
  have hp : ∀ i : Fin 2, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(p n i : ℝ)| ≤ exp ((log β + ε) * (n : ℝ)) := by
    intro i ε hε
    filter_upwards with n
    calc |(p n i : ℝ)| ≤ β ^ n := hcoeff_bound n i
      _ = exp ((n : ℝ) * log β) := by rw [← rpow_natCast, rpow_def_of_pos hβ_pos, mul_comm]
      _ ≤ exp ((log β + ε) * (n : ℝ)) := by
        apply exp_le_exp.mpr
        have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
  have hratio : 1 - log α / log β = 2 := by
    rw [hα_eq, log_inv, neg_div, sub_neg_eq_add, div_self (log_pos hβ_gt).ne']
    norm_num
  have hge := nesterenko_finrank_span_ge_of_tendsto θ hα_pos hα_lt hβ_gt p hL hp
  rw [hratio] at hge
  have hle_two : Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) ≤ 2 := by
    calc Module.finrank ℚ (Submodule.span ℚ (Set.range θ))
        ≤ Fintype.card (Fin 2) := finrank_range_le_card θ
      _ = 2 := Fintype.card_fin 2
  have hfin_eq : Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) = 2 := by
    have : 2 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) := by exact_mod_cast hge
    omega
  refine ⟨θ, α, β, p, hα_pos, hα_lt, hβ_gt, hL, hp, ?_, hfin_eq⟩
  rw [hfin_eq, hratio]
  norm_num

/-- Negative witness on $\mathrm{Fin}\,2$: if the lower bound in condition (i) of Nesterenko's
criterion is dropped (allowing the linear form to vanish identically while satisfying
$|\sum_i p_{n, i} \theta_i| \le \alpha^n$), $\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}(\theta)$
can be strictly smaller than $1 - \frac{\log \alpha}{\log \beta}$. -/
theorem exists_not_nesterenko_bound_without_lower_bound :
    ∃ (θ : Fin 2 → ℝ) (α β : ℝ) (p : ℕ → Fin 2 → ℤ),
      0 < α ∧ α < 1 ∧ 1 < β ∧
      (∀ n : ℕ, |∑ i : Fin 2, (p n i : ℝ) * θ i| ≤ α ^ n) ∧
      (∀ n : ℕ, ∃ i : Fin 2, p n i ≠ 0) ∧
      (∀ i : Fin 2, ∀ n : ℕ, |(p n i : ℝ)| ≤ β ^ n) ∧
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) < 1 - log α / log β := by
  let θ : Fin 2 → ℝ := ![1, 0]
  refine ⟨θ, 1 / 4, 2, fun _ ↦ ![0, 1], by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro n; simp [Fin.sum_univ_two, θ]
  · intro _; exact ⟨1, by simp⟩
  · intro i n
    fin_cases i
    · simp
    · dsimp; norm_num; exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  · have hle_one : Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) ≤ 1 := by
      let f : Fin 1 → ℝ := fun _ ↦ 1
      have hspan_eq : Submodule.span ℚ (Set.range θ) ≤ Submodule.span ℚ (Set.range f) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · exact Submodule.zero_mem _
      have _ : Module.Finite ℚ (Submodule.span ℚ (Set.range f)) :=
        Module.Finite.span_of_finite ℚ (Set.finite_range f)
      calc Module.finrank ℚ (Submodule.span ℚ (Set.range θ))
          ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range f)) := Submodule.finrank_mono hspan_eq
        _ ≤ Fintype.card (Fin 1) := finrank_range_le_card f
        _ = 1 := Fintype.card_fin 1
    have hlog_neg : log (1 / 4 : ℝ) < -log 2 := by
      have : (1 / 4 : ℝ) < 2⁻¹ := by norm_num
      have hl := log_lt_log (by norm_num) this
      rwa [log_inv] at hl
    have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
    have hgt2 : (2 : ℝ) < 1 - log (1 / 4 : ℝ) / log 2 := by
      have : log (1 / 4 : ℝ) / log 2 < -1 := (div_lt_iff₀ hlog2_pos).mpr (by linarith)
      linarith
    have hle_r : (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) ≤ 1 := by
      exact_mod_cast hle_one
    linarith

end NesterenkoCriterion

end PaperLib.Real
