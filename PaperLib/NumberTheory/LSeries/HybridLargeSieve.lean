module

public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

import PaperLib.NumberTheory.Sieve.GallagherMeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gallagher's Hybrid Multiplicative Large Sieve for Dirichlet Polynomials

This module establishes, under standard Lean axioms, Gallagher's continuous and discrete hybrid
multiplicative large sieve inequalities on half-open natural-number intervals $(N, L]$ and dyadic
blocks $(N, 2N]$, including a discrete summation-by-parts extension to $1$-separated complex
exponents $\rho = \beta + i\gamma$ in a vertical strip $\sigma \le \beta \le \sigma + 1$,
$|\gamma| \le T$.

## Main declarations

- `PaperLib.LargeSieve.integral_largeSieve_dirichletPoly_Ioc_le`,
  `PaperLib.LargeSieve.integral_largeSieve_dirichletPoly_Ioc_simple_le`: Gallagher's continuous
  hybrid
  multiplicative large sieve for `LargeSieve.dirichletPoly` on $(N, L]$.
- `PaperLib.LargeSieve.discrete_hybrid_largeSieve_dirichletPoly_Ioc_le`: discrete $1$-separated
  hybrid
  large sieve on dyadic sub-intervals $(N, L]$ with $N \le L \le 2N$.
- `PaperLib.LargeSieve.discrete_hybrid_largeSieve_cpow_dyadic_le`: discrete $1$-separated hybrid
  large sieve
  for Dirichlet polynomials $\sum_{N < n \le 2N} b_n \chi(n) n^{-\rho}$ evaluated at variable
  complex exponents $\rho$ with $\sigma \le \mathrm{Re}\,\rho \le \sigma + 1$,
  $|\mathrm{Im}\,\rho| \le T$.
- `PaperLib.LargeSieve.largeValues_dyadic_divisorBound_le`: large-values estimate for a dyadic
  Dirichlet
  polynomial with divisor-bounded coefficients via raising to powers $k \in \{1, 2, 3, 4\}$ and
  divisor-tuple $L^2$ bounds.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Finset MeasureTheory DirichletCharacter LargeSieve

namespace PaperLib.LargeSieve

/-! ### Section 1: Elementary window and integrability helpers -/

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith

private lemma filter_window_eq_Ioc {N L : ℕ} {x T : ℝ} (hx : 0 < x) :
    (Ioc N L).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)) =
      Ioc (max N ⌊x⌋₊) (min L ⌊x * Real.exp (1 / T)⌋₊) := by
  ext m
  simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff, Nat.floor_lt hx.le,
    Nat.le_floor_iff (by positivity : 0 ≤ x * Real.exp (1 / T))]
  tauto

private lemma window_Ioc_length_le {N L : ℕ} {x T : ℝ} (hx : 0 < x) (hT : 1 ≤ T) :
    ((min L ⌊x * Real.exp (1 / T)⌋₊ - max N ⌊x⌋₊ : ℕ) : ℝ) ≤
      2 * (L : ℝ) / T + 1 := by
  set K := max N ⌊x⌋₊
  set K' := min L ⌊x * Real.exp (1 / T)⌋₊
  by_cases hlt : K < K'
  · rw [Nat.cast_sub hlt.le]
    have hK'_le_L : (K' : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
    have hK'_le_fl : (K' : ℝ) ≤ x * Real.exp (1 / T) :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    have hfl_lt_K' : (⌊x⌋₊ : ℝ) + 1 ≤ (K' : ℝ) := by
      have : ⌊x⌋₊ + 1 ≤ K' := by have := le_max_right N ⌊x⌋₊; omega
      exact_mod_cast this
    have hx_le_L : x ≤ (L : ℝ) := (Nat.lt_floor_add_one x).le.trans (hfl_lt_K'.trans hK'_le_L)
    have hx_sub_le_K : x - 1 ≤ (K : ℝ) := by
      have h1 : x - 1 ≤ (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      exact h1.trans (Nat.cast_le.mpr (le_max_right N ⌊x⌋₊))
    have hexp : Real.exp (1 / T) - 1 ≤ 2 * (1 / T) :=
      exp_sub_one_le_two_mul (by positivity) (div_le_one_of_le₀ hT (by linarith))
    have hmul : x * (Real.exp (1 / T) - 1) ≤ (L : ℝ) * (2 * (1 / T)) :=
      mul_le_mul hx_le_L hexp (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
        (Nat.cast_nonneg L)
    linarith [show (L : ℝ) * (2 * (1 / T)) = 2 * (L : ℝ) / T by ring]
  · have hsub : K' - K = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
    rw [hsub, Nat.cast_zero]
    positivity

private lemma window_mem_iff_Ico {n : ℕ} {T x : ℝ} :
    (x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T)) ↔
      x ∈ Set.Ico ((n : ℝ) * Real.exp (-(1 / T))) (n : ℝ) := by
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / T))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / T)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3

private lemma integrableOn_window_indicator_div {n : ℕ} (hn : 1 ≤ n) (T c : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦ (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then c else 0) / x)
      (Set.Ioi 0) volume := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set a : ℝ := (n : ℝ) * Real.exp (-(1 / T))
  have ha_pos : 0 < a := by positivity
  have hsub : Set.Ico a (n : ℝ) ⊆ Set.Ioi 0 := fun x hx ↦ ha_pos.trans_le hx.1
  have hcont : ContinuousOn (fun x : ℝ ↦ c / x) (Set.Icc a (n : ℝ)) :=
    continuousOn_const.div continuousOn_id fun x hx ↦ (ha_pos.trans_le hx.1).ne'
  have hint_Ico : IntegrableOn (fun x : ℝ ↦ c / x) (Set.Ico a (n : ℝ)) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hint_ind : IntegrableOn ((Set.Ico a (n : ℝ)).indicator (fun x : ℝ ↦ c / x))
      (Set.Ioi 0) volume := by
    rw [integrableOn_indicator_iff (s := Set.Ico a (n : ℝ)) measurableSet_Ico.nullMeasurableSet,
      Set.inter_eq_left.mpr hsub]
    exact hint_Ico
  refine hint_ind.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  by_cases hx : x ∈ Set.Ico a (n : ℝ)
  · rw [Set.indicator_of_mem hx]
    split_ifs with h
    · rfl
    · exact absurd (window_mem_iff_Ico.mpr hx) h
  · rw [Set.indicator_of_notMem hx]
    split_ifs with h
    · exact absurd (window_mem_iff_Ico.mp h) hx
    · exact (zero_div x).symm

private lemma setIntegral_window_indicator_div {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T)
    (c : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ),
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then c else 0) / x) =
      c * (1 / T) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set a : ℝ := (n : ℝ) * Real.exp (-(1 / T))
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ (n : ℝ) := by
    have : Real.exp (-(1 / T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [div_pos one_pos hT])
    nlinarith
  have hsub : Set.Ico a (n : ℝ) ⊆ Set.Ioi 0 := fun x hx ↦ ha_pos.trans_le hx.1
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then c else 0) / x)
      ((Set.Ico a (n : ℝ)).indicator (fun x : ℝ ↦ c / x)) (Set.Ioi 0) := by
    intro x _
    dsimp only
    by_cases hx : x ∈ Set.Ico a (n : ℝ)
    · rw [Set.indicator_of_mem hx]
      split_ifs with h
      · rfl
      · exact absurd (window_mem_iff_Ico.mpr hx) h
    · rw [Set.indicator_of_notMem hx]
      split_ifs with h
      · exact absurd (window_mem_iff_Ico.mp h) hx
      · exact zero_div x
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
    MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha_le]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos hn_pos]
  have hdiv : (n : ℝ) / a = Real.exp (1 / T) := by
    dsimp only [a]
    rw [div_eq_iff ha_pos.ne', mul_comm (Real.exp (1 / T)), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  rw [hdiv, Real.log_exp]; ring

/-! ### Section 2: Gallagher's continuous hybrid multiplicative large sieve -/

private lemma largeSieve_window_pointwise_le
    {Q N L : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {T x : ℝ} (hT : 1 ≤ T) (hx : 0 < x)
    (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖∑ n ∈ (Ioc N L).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
          a n * χ (n : ZMod q)‖ ^ 2 / x) ≤
      ((Q : ℝ) ^ 2 + Real.pi * (2 * (L : ℝ) / T + 1)) *
        ∑ n ∈ Ioc N L,
          (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then ‖a n‖ ^ 2 else 0) / x := by
  set K := max N ⌊x⌋₊
  set K' := min L ⌊x * Real.exp (1 / T)⌋₊
  set C_x : ℝ := (Q : ℝ) ^ 2 + Real.pi * (2 * (L : ℝ) / T + 1)
  have hfil : (Ioc N L).filter
      (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)) = Ioc K K' :=
    filter_window_eq_Ioc hx
  have hK_pos : ∀ n ∈ Ioc K K', 1 ≤ n := fun n hn ↦ by
    have := (mem_Ioc.mp hn).1; omega
  have hls := largeSieve_dirichletPoly_dyadic_sub_gallagher_le hQ K K' a 0
  simp_rw [dirichletPoly_zero_right hK_pos] at hls
  have hlen : ((K' - K : ℕ) : ℝ) ≤ 2 * (L : ℝ) / T + 1 := window_Ioc_length_le hx hT
  have hfac : (Q : ℝ) ^ 2 + Real.pi * ((K' - K : ℕ) : ℝ) ≤ C_x := by
    dsimp only [C_x]; gcongr
  have hls' :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ Ioc K K', a n * χ (n : ZMod q)‖ ^ 2) ≤
        C_x * ∑ n ∈ Ioc K K', ‖a n‖ ^ 2 :=
    hls.trans (mul_le_mul_of_nonneg_right hfac (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hsum_eq : (∑ n ∈ Ioc K K', ‖a n‖ ^ 2) =
      ∑ n ∈ Ioc N L,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then ‖a n‖ ^ 2 else 0 := by
    rw [← hfil, sum_filter]
  have hlhs_eq :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ (Ioc N L).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
            a n * χ (n : ZMod q)‖ ^ 2 / x) =
        (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            ‖∑ n ∈ Ioc K K', a n * χ (n : ZMod q)‖ ^ 2) / x := by
    simp only [hfil, sum_div, mul_div_assoc]
  have hrhs_eq :
      C_x * ∑ n ∈ Ioc N L,
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then ‖a n‖ ^ 2 else 0) / x =
        (C_x * ∑ n ∈ Ioc K K', ‖a n‖ ^ 2) / x := by
    simp only [hsum_eq, sum_div, mul_div_assoc]
  rw [hlhs_eq, hrhs_eq]
  exact div_le_div_of_nonneg_right hls' hx.le

/-- **Gallagher's continuous hybrid multiplicative large sieve**: for $1 \le Q$, $1 \le N \le L$,
$1 \le T$, and any complex coefficients $a : \mathbb{N} \to \mathbb{C}$,
$$\sum_{q=1}^{Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^{*}
  \int_{-T}^{T} \left\| \sum_{N < n \le L} a_n \chi(n) n^{-it} \right\|^2 dt
  \le \pi^2 \bigl((Q^2 + \pi) T + 2\pi L\bigr) \sum_{N < n \le L} \|a_n\|^2.$$ -/
theorem integral_largeSieve_dirichletPoly_Ioc_le
    {Q N L : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (_hNL : N ≤ L) {T : ℝ} (hT : 1 ≤ T)
    (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ∫ t in (-T)..T,
          ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      Real.pi ^ 2 * (((Q : ℝ) ^ 2 + Real.pi) * T + 2 * Real.pi * (L : ℝ)) *
        ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hS : ∀ n ∈ Ioc N L, 1 ≤ n := fun n hn ↦ by have := (mem_Ioc.mp hn).1; omega
  have hω : ∀ n ∈ Ioc N L, (0 : ℝ) < (n : ℝ) := fun n hn ↦ Nat.cast_pos.mpr (hS n hn)
  let W : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ → ℝ := fun q χ x ↦
    ‖∑ n ∈ (Ioc N L).filter (fun m : ℕ ↦ x < (m : ℝ) ∧ (m : ℝ) ≤ x * Real.exp (1 / T)),
      a n * χ (n : ZMod q)‖ ^ 2 / x
  have hW_int : ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      IntegrableOn (W q χ) (Set.Ioi 0) volume := fun q χ ↦
    integrableOn_norm_sum_cpow_window_sq_div (Ioc N L) hω (fun n ↦ a n * χ (n : ZMod q)) T
  have hinner_int : ∀ q ∈ Icc 1 Q,
      IntegrableOn (fun x ↦ ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive, W q χ x) (Set.Ioi 0) volume := fun q _ ↦
    (integrable_finsetSum _ fun χ _ ↦ hW_int q χ).const_mul _
  have hstep1 :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ∫ t in (-T)..T,
            ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
        Real.pi ^ 2 * T ^ 2 *
          ∫ x in Set.Ioi (0 : ℝ),
            ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive, W q χ x := by
    rw [MeasureTheory.integral_finsetSum _ hinner_int, mul_sum]
    refine sum_le_sum fun q _ ↦ ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun χ _ ↦ hW_int q χ)]
    have hq_nn : 0 ≤ (q : ℝ) / q.totient := by positivity
    rw [show Real.pi ^ 2 * T ^ 2 * (((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ∫ x in Set.Ioi (0 : ℝ), W q χ x) =
        ((q : ℝ) / q.totient) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
            (Real.pi ^ 2 * T ^ 2 * ∫ x in Set.Ioi (0 : ℝ), W q χ x) by
      simp only [mul_sum]
      refine sum_congr rfl fun _ _ ↦ by ring]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ ↦ ?_) hq_nn
    exact integral_dirichletPoly_norm_sq_le hS (fun n ↦ a n * χ (n : ZMod q)) hT_pos
  set C_x : ℝ := (Q : ℝ) ^ 2 + Real.pi * (2 * (L : ℝ) / T + 1)
  let G : ℝ → ℝ := fun x ↦
    C_x * ∑ n ∈ Ioc N L,
      (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then ‖a n‖ ^ 2 else 0) / x
  have hG_int : IntegrableOn G (Set.Ioi 0) volume :=
    (integrable_finsetSum _ fun n hn ↦
      integrableOn_window_indicator_div (hS n hn) T (‖a n‖ ^ 2)).const_mul C_x
  have hLHS_int : IntegrableOn
      (fun x ↦ ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
          DirichletCharacter.IsPrimitive, W q χ x) (Set.Ioi 0) volume :=
    integrable_finsetSum _ hinner_int
  have hstep2 :
      (∫ x in Set.Ioi (0 : ℝ),
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive, W q χ x) ≤
        C_x * (1 / T) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
    calc (∫ x in Set.Ioi (0 : ℝ),
            ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
                DirichletCharacter.IsPrimitive, W q χ x)
        ≤ ∫ x in Set.Ioi (0 : ℝ), G x :=
          MeasureTheory.setIntegral_mono_on hLHS_int hG_int measurableSet_Ioi
            fun x hx ↦ largeSieve_window_pointwise_le hQ hN hT hx a
      _ = C_x * ∑ n ∈ Ioc N L,
            ∫ x in Set.Ioi (0 : ℝ),
              (if x < (n : ℝ) ∧ (n : ℝ) ≤ x * Real.exp (1 / T) then ‖a n‖ ^ 2 else 0) / x := by
          dsimp only [G]
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun n hn ↦
              integrableOn_window_indicator_div (hS n hn) T (‖a n‖ ^ 2)]
      _ = C_x * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 * (1 / T) := by
          congr 1
          exact sum_congr rfl fun n hn ↦
            setIntegral_window_indicator_div (hS n hn) hT_pos (‖a n‖ ^ 2)
      _ = C_x * (1 / T) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
          rw [← sum_mul]; ring
  calc _
      ≤ Real.pi ^ 2 * T ^ 2 * (C_x * (1 / T) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = Real.pi ^ 2 * (((Q : ℝ) ^ 2 + Real.pi) * T + 2 * Real.pi * (L : ℝ)) *
          ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
        dsimp only [C_x]
        field_simp [hT_pos.ne']
        ring

/-- Clean-constant corollary of Gallagher's continuous hybrid multiplicative large sieve:
$$\sum_{q=1}^{Q} \frac{q}{\varphi(q)} \sum_{\chi \bmod q}^{*}
  \int_{-T}^{T} \left\| \sum_{N < n \le L} a_n \chi(n) n^{-it} \right\|^2 dt
  \le 64 (Q^2 T + L) \sum_{N < n \le L} \|a_n\|^2.$$ -/
theorem integral_largeSieve_dirichletPoly_Ioc_simple_le
    {Q N L : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hNL : N ≤ L) {T : ℝ} (hT : 1 ≤ T)
    (a : ℕ → ℂ) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ∫ t in (-T)..T,
          ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2) ≤
      64 * ((Q : ℝ) ^ 2 * T + (L : ℝ)) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
  refine (integral_largeSieve_dirichletPoly_Ioc_le hQ hN hNL hT a).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
    nlinarith
  have h1 : Real.pi ^ 2 * ((Q : ℝ) ^ 2 + Real.pi) ≤ 64 * (Q : ℝ) ^ 2 := by
    have : Real.pi ^ 2 * (1 + Real.pi) ≤ 64 := by nlinarith
    nlinarith
  have h2 : Real.pi ^ 2 * (2 * Real.pi) ≤ 64 := by nlinarith
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hT_nn : 0 ≤ T := by linarith
  nlinarith

/-! ### Section 3: Discrete 1-separated hybrid large sieve -/

private lemma one_le_div_totient {q : ℕ} (hq : 1 ≤ q) : (1 : ℝ) ≤ (q : ℝ) / q.totient := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [one_le_div hphi_pos]
  exact_mod_cast Nat.totient_le q

/-- **Discrete $1$-separated hybrid multiplicative large sieve** on a dyadic sub-interval
$(N, L]$ with $1 \le N \le L \le 2N$: for any family of finite sets $R(q, \chi) \subseteq
\mathbb{C}$
whose imaginary parts lie in $[-T, T]$ and are $1$-separated,
$$\sum_{q=1}^{Q} \sum_{\chi \bmod q}^{*} \sum_{\rho \in R(q, \chi)}
  \left\| \sum_{N < n \le L} a_n \chi(n) n^{-i\,\mathrm{Im}\,\rho} \right\|^2
  \le 256 (Q^2 T + L) \sum_{N < n \le L} \|a_n\|^2.$$ -/
theorem discrete_hybrid_largeSieve_dirichletPoly_Ioc_le
    {Q N L : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (hNL : N ≤ L) (hL2N : L ≤ 2 * N)
    {T : ℝ} (hT : 1 ≤ T) (a : ℕ → ℂ)
    (R : ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ)
    (him : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R q χ, |ρ.im| ≤ T)
    (hsep : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive,
      (R q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) :
    (∑ q ∈ Icc 1 Q,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ∑ ρ ∈ R q χ,
          ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) ≤
      256 * ((Q : ℝ) ^ 2 * T + (L : ℝ)) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
  set u : ℝ := (Real.log N + Real.log L) / 2
  set T' : ℝ := T + 1
  have hT'_ge : 1 ≤ T' := by linarith
  have hAB : -T' ≤ T' := by linarith
  let P := fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive
  let I₁ := fun q (χ : DirichletCharacter ℂ q) ↦
    ∫ t in (-T')..T', ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) t‖ ^ 2
  let I₂ := fun q (χ : DirichletCharacter ℂ q) ↦
    ∫ t in (-T')..T',
      ‖dirichletPoly (Ioc N L) (fun n ↦ gallagherWindowCoeff u a n * χ (n : ZMod q)) t‖ ^ 2
  have hsob :
      (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ,
          ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) ≤
        (3 / 2 : ℝ) * (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) * ∑ χ ∈ P q, I₁ q χ) +
        (1 / 2 : ℝ) * (∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) * ∑ χ ∈ P q, I₂ q χ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have hphi : (1 : ℝ) ≤ (q : ℝ) / q.totient := one_le_div_totient (mem_Icc.mp hq).1
    have hinner : (∑ χ ∈ P q, ∑ ρ ∈ R q χ,
          ‖dirichletPoly (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2) ≤
        (3 / 2 : ℝ) * (∑ χ ∈ P q, I₁ q χ) + (1 / 2 : ℝ) * (∑ χ ∈ P q, I₂ q χ) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun χ hχ ↦ ?_
      have hsub : ∀ ρ ∈ R q χ, -T' ≤ ρ.im - 1 / 2 ∧ ρ.im + 1 / 2 ≤ T' := fun ρ hρ ↦ by
        have h := abs_le.mp (him q hq χ hχ ρ hρ); dsimp only [T']; constructor <;> linarith
      have h := sum_dirichletPoly_norm_sq_sobolev_le (R q χ) Complex.im
        (δ := 1) (A := -T') (B := T') (lam := 1) one_pos hAB one_pos
        hsub (hsep q hq χ hχ) (Ioc N L) (fun n ↦ a n * χ (n : ZMod q)) u
      rw [char_gallagherWindowCoeff_eq] at h
      simpa only [div_one, mul_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h
    have hnn : 0 ≤ (3 / 2 : ℝ) * (∑ χ ∈ P q, I₁ q χ) + (1 / 2 : ℝ) * (∑ χ ∈ P q, I₂ q χ) :=
      add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦
        intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦
          intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _))
    calc _ ≤ (1 : ℝ) * _ := by rw [one_mul]; exact hinner
      _ ≤ ((q : ℝ) / q.totient) * _ := mul_le_mul_of_nonneg_right hphi hnn
      _ = _ := by ring
  have h1 := integral_largeSieve_dirichletPoly_Ioc_simple_le hQ hN hNL hT'_ge a
  have h2 := integral_largeSieve_dirichletPoly_Ioc_simple_le hQ hN hNL hT'_ge
    (gallagherWindowCoeff u a)
  have hwin : ∑ n ∈ Ioc N L, ‖gallagherWindowCoeff u a n‖ ^ 2 ≤ ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by
    refine (sum_norm_gallagherWindowCoeff_midpoint_sq_Ioc_le hN hNL a).trans ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_le : (L : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hL2N
    have hlog_nn : 0 ≤ Real.log L - Real.log N :=
      sub_nonneg.mpr (Real.log_le_log hN_pos (Nat.cast_le.mpr hNL))
    have hlog_le : Real.log L - Real.log N ≤ Real.log 2 := by
      rw [← Real.log_div hL_pos.ne' hN_pos.ne']
      exact Real.log_le_log (div_pos hL_pos hN_pos) (by rw [div_le_iff₀ hN_pos]; linarith)
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have hsq : ((Real.log L - Real.log N) / 2) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right hsq (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (one_mul _).le
  have hT'_le : (Q : ℝ) ^ 2 * T' + (L : ℝ) ≤ 2 * ((Q : ℝ) ^ 2 * T + (L : ℝ)) := by
    dsimp only [T']; nlinarith [sq_nonneg (Q : ℝ), Nat.cast_nonneg (α := ℝ) L]
  have hsum_nn : 0 ≤ ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcomb :
      (3 / 2 : ℝ) * (64 * ((Q : ℝ) ^ 2 * T' + (L : ℝ)) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2) +
      (1 / 2 : ℝ) * (64 * ((Q : ℝ) ^ 2 * T' + (L : ℝ)) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2) ≤
        256 * ((Q : ℝ) ^ 2 * T + (L : ℝ)) * ∑ n ∈ Ioc N L, ‖a n‖ ^ 2 := by nlinarith
  exact hsob.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hwin (by positivity)))
      (by positivity))).trans hcomb)

/-! ### Section 4: Discrete summation by parts for variable real parts -/

private lemma abel_sum_Ioc (N : ℕ) (c w : ℕ → ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ Ioc N (N + k), c n * w n) =
        (∑ n ∈ Ioc N (N + k), c n) * w (N + k) +
          ∑ m ∈ Ioc N (N + k - 1), (∑ n ∈ Ioc N m, c n) * (w m - w (m + 1)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.add_sub_cancel, Ioc_self, sum_empty, add_zero]
      have hIoc : Ioc N (N + 1) = {N + 1} := by
        ext x; simp only [mem_Ioc, mem_singleton]; omega
      rw [hIoc, sum_singleton, sum_singleton]
    · have hj1 : 1 ≤ j := by omega
      have ih' := ih hj1
      have h1 : Ioc N (N + (j + 1)) = insert (N + j + 1) (Ioc N (N + j)) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot : N + j + 1 ∉ Ioc N (N + j) := by
        simp only [mem_Ioc]; omega
      have h2 : Ioc N (N + (j + 1) - 1) = insert (N + j) (Ioc N (N + j - 1)) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot2 : N + j ∉ Ioc N (N + j - 1) := by
        simp only [mem_Ioc]; omega
      rw [h1, sum_insert hnot, sum_insert hnot, ih', h2, sum_insert hnot2]
      have hadd : N + (j + 1) = N + j + 1 := by omega
      rw [hadd]
      ring

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using h

private lemma rpow_neg_sub_succ_le_inv {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) :
    0 ≤ (m : ℝ) ^ (-δ) - ((m + 1 : ℕ) : ℝ) ^ (-δ) ∧
      (m : ℝ) ^ (-δ) - ((m + 1 : ℕ) : ℝ) ^ (-δ) ≤ (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  have hdiff_nn : 0 ≤ (m : ℝ) ^ (-δ) - ((m + 1 : ℕ) : ℝ) ^ (-δ) := by
    rw [sub_nonneg]
    exact Real.rpow_le_rpow_of_nonpos hm_pos hle (by linarith)
  refine ⟨hdiff_nn, ?_⟩
  set r : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hr_pos : 0 < r := div_pos hm_pos hm1_pos
  have hr_le : r ≤ 1 := (div_le_one hm1_pos).mpr hle
  have hr_pow : r ≤ r ^ δ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le hδ1
  have hr_pow_le : r ^ δ ≤ 1 := Real.rpow_le_one hr_pos.le hr_le hδ0
  have hfac : (m : ℝ) ^ (-δ) - ((m + 1 : ℕ) : ℝ) ^ (-δ) =
      (m : ℝ) ^ (-δ) * (1 - r ^ δ) := by
    rw [mul_sub, mul_one]
    congr 1
    rw [Real.div_rpow hm_pos.le hm1_pos.le, mul_div_assoc', ← Real.rpow_add hm_pos,
      neg_add_cancel, Real.rpow_zero, one_div, Real.rpow_neg hm1_pos.le]
  have hm_rpow_le : (m : ℝ) ^ (-δ) ≤ 1 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hm1 (by linarith : -δ ≤ 0)
  have h1sub : 1 - r ^ δ ≤ (m : ℝ)⁻¹ := by
    have h1r : 1 - r = (((m + 1 : ℕ) : ℝ))⁻¹ := by
      dsimp only [r]; rw [hcast]; field_simp [hm1_pos.ne']; ring
    have hinv_le : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos hle
    linarith
  rw [hfac]
  calc (m : ℝ) ^ (-δ) * (1 - r ^ δ)
      ≤ 1 * (m : ℝ)⁻¹ :=
        mul_le_mul hm_rpow_le h1sub (sub_nonneg.mpr hr_pow_le) zero_le_one
    _ = (m : ℝ)⁻¹ := one_mul _

private lemma norm_sum_cpow_dyadic_sq_le_partial_sums {N q : ℕ} (hN : 1 ≤ N)
    (b : ℕ → ℂ) (χ : DirichletCharacter ℂ q) {σ : ℝ} {ρ : ℂ}
    (hlo : σ ≤ ρ.re) (hhi : ρ.re ≤ σ + 1) :
    ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
      2 * ‖dirichletPoly (Ioc N (2 * N))
          (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2 +
      (2 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N - 1),
        ‖dirichletPoly (Ioc N m)
          (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2 := by
  set δ : ℝ := ρ.re - σ
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  let c : ℕ → ℂ := fun n ↦
    b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q) * (n : ℂ) ^ (-Complex.I * (ρ.im : ℂ))
  let w : ℕ → ℂ := fun n ↦ (((n : ℝ) ^ (-δ) : ℝ) : ℂ)
  have hterm : ∀ n ∈ Ioc N (2 * N),
      b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ) = c n * w n := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c, w]
    have hexp : -ρ = -(σ : ℂ) + (-Complex.I * (ρ.im : ℂ)) + ((-δ : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [δ]; ring
      · simp [δ]
    rw [hexp, Complex.cpow_add _ _ hn_ne, Complex.cpow_add _ _ hn_ne,
      ← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le (-δ)]
    ring
  have hpart : ∀ m : ℕ,
      (∑ n ∈ Ioc N m, c n) =
        dirichletPoly (Ioc N m)
          (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im := fun m ↦ by
    have hS : ∀ n ∈ Ioc N m, 1 ≤ n := fun n hn ↦ by have := (mem_Ioc.mp hn).1; omega
    rw [dirichletPoly_eq_sum_cpow hS]
  have h2N : N + N = 2 * N := by omega
  have habel := abel_sum_Ioc N c w N hN
  rw [h2N] at habel
  have hsum_eq : (∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)) =
      (∑ n ∈ Ioc N (2 * N), c n) * w (2 * N) +
        ∑ m ∈ Ioc N (2 * N - 1), (∑ n ∈ Ioc N m, c n) * (w m - w (m + 1)) := by
    rw [sum_congr rfl hterm, habel]
  have hw2N : ‖w (2 * N)‖ ≤ 1 := by
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    have h1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h1 (by linarith : -δ ≤ 0)
  have hwdiff : ∀ m ∈ Ioc N (2 * N - 1), ‖w m - w (m + 1)‖ ≤ (N : ℝ)⁻¹ := by
    intro m hm
    have hmN : N < m := (mem_Ioc.mp hm).1
    have hm1 : 1 ≤ m := by omega
    have hbd := rpow_neg_sub_succ_le_inv hm1 hδ0 hδ1
    dsimp only [w]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hbd.1]
    exact hbd.2.trans (inv_anti₀ (Nat.cast_pos.mpr hN) (Nat.cast_le.mpr hmN.le))
  set A : ℝ := ‖dirichletPoly (Ioc N (2 * N))
    (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖
  set B : ℝ := ∑ m ∈ Ioc N (2 * N - 1),
    (N : ℝ)⁻¹ * ‖dirichletPoly (Ioc N m)
      (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖
  have htri : ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ≤ A + B := by
    rw [hsum_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hpart]
      exact (mul_le_mul_of_nonneg_left hw2N (norm_nonneg _)).trans (by rw [mul_one])
    · refine (norm_sum_le _ _).trans (sum_le_sum fun m hm ↦ ?_)
      rw [norm_mul, hpart, mul_comm]
      exact mul_le_mul_of_nonneg_right (hwdiff m hm) (norm_nonneg _)
  have hB_sq : B ^ 2 ≤ (N : ℝ)⁻¹ * ∑ m ∈ Ioc N (2 * N - 1),
      ‖dirichletPoly (Ioc N m)
        (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2 := by
    have hB_eq : B = (N : ℝ)⁻¹ * ∑ m ∈ Ioc N (2 * N - 1),
        ‖dirichletPoly (Ioc N m)
          (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ := by
      dsimp only [B]; rw [← mul_sum]
    rw [hB_eq, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq_real (Ioc N (2 * N - 1))
      (fun m ↦ ‖dirichletPoly (Ioc N m)
        (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖)
    have hcard : ((Ioc N (2 * N - 1)).card : ℝ) ≤ (N : ℝ) := by
      rw [Nat.card_Ioc]
      exact_mod_cast (show 2 * N - 1 - N ≤ N by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc ((N : ℝ)⁻¹) ^ 2 * (∑ m ∈ Ioc N (2 * N - 1),
            ‖dirichletPoly (Ioc N m)
              (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖) ^ 2
        ≤ ((N : ℝ)⁻¹) ^ 2 * (((Ioc N (2 * N - 1)).card : ℝ) * ∑ m ∈ Ioc N (2 * N - 1),
            ‖dirichletPoly (Ioc N m)
              (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∑ m ∈ Ioc N (2 * N - 1),
            ‖dirichletPoly (Ioc N m)
              (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard (sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
      _ = (N : ℝ)⁻¹ * ∑ m ∈ Ioc N (2 * N - 1),
            ‖dirichletPoly (Ioc N m)
              (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2 := by
          field_simp [hN_pos.ne']
  have hsq : ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤
      2 * A ^ 2 + 2 * B ^ 2 := by
    have h1 : ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (A - B)]
  calc ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2
      ≤ 2 * A ^ 2 + 2 * B ^ 2 := hsq
    _ ≤ 2 * A ^ 2 + 2 * ((N : ℝ)⁻¹ * ∑ m ∈ Ioc N (2 * N - 1),
          ‖dirichletPoly (Ioc N m)
            (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2) := by
        linarith
    _ = 2 * A ^ 2 + (2 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N - 1),
          ‖dirichletPoly (Ioc N m)
            (fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ)) * χ (n : ZMod q)) ρ.im‖ ^ 2 := by
        rw [div_eq_mul_inv]; ring

/-- **Discrete $1$-separated hybrid multiplicative large sieve for variable complex exponents**
on a dyadic interval $(N, 2N]$: for $1 \le Q$, $1 \le N$, $1 \le T$, $\sigma \in \mathbb{R}$,
any complex sequence $b : \mathbb{N} \to \mathbb{C}$, and any family of finite sets
$R(q, \chi) \subseteq \mathbb{C}$ satisfying $\sigma \le \mathrm{Re}\,\rho \le \sigma + 1$,
$|\mathrm{Im}\,\rho| \le T$, and $1$-separation of imaginary parts,
$$\sum_{q=1}^{Q} \sum_{\chi \bmod q}^{*} \sum_{\rho \in R(q, \chi)}
  \left\| \sum_{N < n \le 2N} b_n \chi(n) n^{-\rho} \right\|^2
  \le 2048 (Q^2 T + N) \sum_{N < n \le 2N} \|b_n\|^2 n^{-2\sigma}.$$ -/
theorem discrete_hybrid_largeSieve_cpow_dyadic_le
    {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {σ T : ℝ} (hT : 1 ≤ T) (b : ℕ → ℂ)
    (R : ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ)
    (hre : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R q χ, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1)
    (him : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R q χ, |ρ.im| ≤ T)
    (hsep : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive,
      (R q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|) :
    (∑ q ∈ Icc 1 Q,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ∑ ρ ∈ R q χ,
          ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2) ≤
      2048 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
        ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by
  let a : ℕ → ℂ := fun n ↦ b n * (n : ℂ) ^ (-(σ : ℂ))
  let P := fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive
  let S := fun m q (χ : DirichletCharacter ℂ q) (ρ : ℂ) ↦
    ‖dirichletPoly (Ioc N m) (fun n ↦ a n * χ (n : ZMod q)) ρ.im‖ ^ 2
  have ha_sq : ∀ n ∈ Ioc N (2 * N), ‖a n‖ ^ 2 = ‖b n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (mem_Ioc.mp hn).1; omega)
    dsimp only [a]
    rw [norm_mul, mul_pow, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re, Complex.ofReal_re,
      ← Real.rpow_natCast ((n : ℝ) ^ (-σ)) 2, ← Real.rpow_mul hn_pos.le]
    congr 2; push_cast; ring
  set M_bd : ℝ := 512 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
    ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ))
  have hsub_bound : ∀ m : ℕ, N ≤ m → m ≤ 2 * N →
      (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ, S m q χ ρ) ≤ M_bd := fun m hmN hm2N ↦ by
    have h1 := discrete_hybrid_largeSieve_dirichletPoly_Ioc_le hQ hN hmN hm2N hT a R him hsep
    have hsum_mono : ∑ n ∈ Ioc N m, ‖a n‖ ^ 2 ≤
        ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) :=
      (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hm2N) fun _ _ _ ↦ sq_nonneg _).trans
        (sum_congr rfl ha_sq).le
    have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm2N
    have hfac : 256 * ((Q : ℝ) ^ 2 * T + (m : ℝ)) ≤ 512 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) := by
      have : 0 ≤ (Q : ℝ) ^ 2 * T := by positivity
      linarith
    exact h1.trans (mul_le_mul hfac hsum_mono (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  have hsplit :
      (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ,
          ‖∑ n ∈ Ioc N (2 * N), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖ ^ 2) ≤
        2 * (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ, S (2 * N) q χ ρ) +
        (2 / (N : ℝ)) * ∑ m ∈ Ioc N (2 * N - 1),
          (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ, S m q χ ρ) := by
    have hswap : (∑ m ∈ Ioc N (2 * N - 1), ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ, S m q χ ρ) =
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ, ∑ m ∈ Ioc N (2 * N - 1), S m q χ ρ := by
      rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
    rw [hswap, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun χ hχ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun ρ hρ ↦ ?_
    exact norm_sum_cpow_dyadic_sq_le_partial_sums hN b χ (hre q hq χ hχ ρ hρ).1
      (hre q hq χ hχ ρ hρ).2
  have hM_nn : 0 ≤ M_bd := mul_nonneg (by positivity)
    (sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsum_m : (∑ m ∈ Ioc N (2 * N - 1), ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R q χ, S m q χ ρ) ≤
      ((Ioc N (2 * N - 1)).card : ℝ) * M_bd := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun m hm ↦ hsub_bound m (by have := mem_Ioc.mp hm; omega)
      (by have := mem_Ioc.mp hm; omega)
  have hcard : ((Ioc N (2 * N - 1)).card : ℝ) ≤ (N : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (show 2 * N - 1 - N ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc _ ≤ 2 * M_bd + (2 / (N : ℝ)) * (((Ioc N (2 * N - 1)).card : ℝ) * M_bd) :=
        hsplit.trans (add_le_add (mul_le_mul_of_nonneg_left (hsub_bound (2 * N) (by omega) le_rfl)
          zero_le_two) (mul_le_mul_of_nonneg_left hsum_m (by positivity)))
    _ ≤ 2 * M_bd + (2 / (N : ℝ)) * ((N : ℝ) * M_bd) := by gcongr
    _ = 4 * M_bd := by field_simp [hN_pos.ne']; ring
    _ = 2048 * ((Q : ℝ) ^ 2 * T + (N : ℝ)) *
          ∑ n ∈ Ioc N (2 * N), ‖b n‖ ^ 2 * (n : ℝ) ^ (-(2 * σ)) := by dsimp only [M_bd]; ring

/-! ### Section 5: Divisor-tuple bounds and powered dyadic large values -/

private def divTupleCount : ℕ → ℕ → ℕ
  | 0, m => if m = 1 then 1 else 0
  | r + 1, m => ∑ p ∈ m.divisorsAntidiagonal, divTupleCount r p.1

private lemma divTupleCount_zero_right (r : ℕ) : divTupleCount r 0 = 0 := by
  cases r <;> simp [divTupleCount]

private lemma divTupleCount_succ_eq_sum_divisors (r m : ℕ) :
    divTupleCount (r + 1) m = ∑ d ∈ m.divisors, divTupleCount r d := by
  simp only [divTupleCount]
  refine sum_nbij' (fun p ↦ p.1) (fun d ↦ (d, m / d))
    (fun _ hp ↦ Nat.fst_mem_divisors_of_mem_antidiagonal hp)
    (fun d hd ↦ by
      have hd' := Nat.mem_divisors.mp hd
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd'.1, hd'.2⟩)
    (fun p hp ↦ by
      rcases p with ⟨a, b⟩; have hp' := Nat.mem_divisorsAntidiagonal.mp hp
      have ha0 : a ≠ 0 := fun h ↦ by subst h; simp only [zero_mul] at hp'; exact hp'.2 hp'.1.symm
      ext
      · rfl
      · simp only [← hp'.1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma divTupleCount_one_left {m : ℕ} (hm : 1 ≤ m) : divTupleCount 1 m = 1 := by
  rw [divTupleCount_succ_eq_sum_divisors]
  rw [sum_eq_single 1]
  · simp [divTupleCount]
  · intro d _ hne; simp [divTupleCount, hne]
  · intro h; exact absurd (Nat.one_mem_divisors.mpr (by omega)) h

private lemma divTupleCount_two_left (m : ℕ) : divTupleCount 2 m = m.divisors.card := by
  rw [divTupleCount_succ_eq_sum_divisors]
  rw [sum_congr rfl fun d hd ↦ divTupleCount_one_left (Nat.pos_of_mem_divisors hd)]
  simp

private lemma divTupleCount_add (r s m : ℕ) :
    divTupleCount (r + s) m =
      ∑ p ∈ m.divisorsAntidiagonal, divTupleCount r p.1 * divTupleCount s p.2 := by
  induction s generalizing m with
  | zero =>
    simp only [Nat.add_zero]
    by_cases hm : m = 0
    · subst hm; simp [divTupleCount_zero_right]
    · rw [sum_eq_single (m, 1)]
      · simp [divTupleCount]
      · intro p hp hne
        simp only [divTupleCount]
        split_ifs with h1
        · exfalso; apply hne; rcases p with ⟨a, b⟩
          have hp' := Nat.mem_divisorsAntidiagonal.mp hp
          simp only at h1 hp'; subst h1; simp only [mul_one] at hp'; rw [hp'.1]
        · ring
      · intro h; exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one m, hm⟩) h
  | succ s ih =>
    rw [show r + (s + 1) = (r + s) + 1 by omega]
    change ∑ p ∈ m.divisorsAntidiagonal, divTupleCount (r + s) p.1 = _
    have hsucc : ∀ n, divTupleCount (s + 1) n = ∑ q ∈ n.divisorsAntidiagonal, divTupleCount s q.1 :=
      fun _ ↦ rfl
    simp_rw [ih, hsucc, mul_sum]
    rw [← sum_sigma (s := m.divisorsAntidiagonal) (t := fun x ↦ x.1.divisorsAntidiagonal)
      (f := fun x ↦ divTupleCount r x.2.1 * divTupleCount s x.2.2),
      ← sum_sigma (s := m.divisorsAntidiagonal) (t := fun x ↦ x.2.divisorsAntidiagonal)
      (f := fun x ↦ divTupleCount r x.1.1 * divTupleCount s x.2.1)]
    refine sum_nbij'
      (fun x ↦ ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩)
      (fun y ↦ ⟨(y.1.1 * y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
      (fun x hx ↦ by
        simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx ⊢
        rcases hx with ⟨⟨hx1, hm0⟩, ⟨hx2, _⟩⟩
        have hbc : x.2.2 * x.1.2 ≠ 0 := fun h ↦ by
          have : x.2.1 * (x.2.2 * x.1.2) = m := by rw [← mul_assoc, hx2, hx1]
          rw [h, mul_zero] at this; exact hm0 this.symm
        exact ⟨⟨by rw [← mul_assoc, hx2, hx1], hm0⟩, ⟨trivial, hbc⟩⟩)
      (fun y hy ↦ by
        simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hy ⊢
        rcases hy with ⟨⟨hy1, hm0⟩, ⟨hy2, _⟩⟩
        have hab : y.1.1 * y.2.1 ≠ 0 := fun h ↦ by
          have : (y.1.1 * y.2.1) * y.2.2 = m := by rw [mul_assoc, hy2, hy1]
          rw [h, zero_mul] at this; exact hm0 this.symm
        exact ⟨⟨by rw [mul_assoc, hy2, hy1], hm0⟩, ⟨trivial, hab⟩⟩)
      (fun x hx ↦ by
        simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
        rcases x with ⟨⟨ab, c⟩, ⟨a, b⟩⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hx ⊢
        exact ⟨⟨hx.2.1, trivial⟩, trivial⟩)
      (fun y hy ↦ by
        simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hy
        rcases y with ⟨⟨a, bc⟩, ⟨b, c⟩⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hy ⊢
        exact ⟨⟨trivial, hy.2.1⟩, trivial⟩)
      (fun _ _ ↦ rfl)

private lemma divTupleCount_mul_le (s a b : ℕ) :
    divTupleCount s (a * b) ≤ divTupleCount s a * divTupleCount s b := by
  induction s generalizing a b with
  | zero =>
    simp only [divTupleCount]
    split_ifs with h1 h2 h3
    · omega
    · exact absurd (Nat.eq_one_of_mul_eq_one_left h1) h3
    · exact absurd (Nat.eq_one_of_mul_eq_one_right h1) h2
    · exact absurd (Nat.eq_one_of_mul_eq_one_right h1) h2
    all_goals omega
  | succ s ih =>
    by_cases ha : a = 0
    · subst ha; simp [divTupleCount_zero_right]
    by_cases hb : b = 0
    · subst hb; simp [divTupleCount_zero_right]
    rw [divTupleCount_succ_eq_sum_divisors, divTupleCount_succ_eq_sum_divisors,
      divTupleCount_succ_eq_sum_divisors, sum_mul_sum, ← sum_product']
    have hmap : ∀ d ∈ (a * b).divisors,
        (Nat.gcd d a, d / Nat.gcd d a) ∈ a.divisors ×ˢ b.divisors := fun d hd ↦ by
      have hd' := Nat.mem_divisors.mp hd
      set g := Nat.gcd d a
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
      have hga : g ∣ a := Nat.gcd_dvd_right d a
      have hgd : g ∣ d := Nat.gcd_dvd_left d a
      have hdvd_mul : d / g ∣ (a / g) * b := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by
        rw [Nat.mul_div_cancel' hgd, ← mul_assoc, Nat.mul_div_cancel' hga]; exact hd'.1)
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩,
        Nat.mem_divisors.mpr ⟨(Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left hdvd_mul,
          hb⟩⟩
    have hinj : ∀ d₁ ∈ (a * b).divisors, ∀ d₂ ∈ (a * b).divisors,
        (Nat.gcd d₁ a, d₁ / Nat.gcd d₁ a) = (Nat.gcd d₂ a, d₂ / Nat.gcd d₂ a) → d₁ = d₂ := by
      intro d₁ _ d₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      calc d₁ = Nat.gcd d₁ a * (d₁ / Nat.gcd d₁ a) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)).symm
        _ = Nat.gcd d₂ a * (d₂ / Nat.gcd d₂ a) := by rw [h2, h1]
        _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
    calc ∑ d ∈ (a * b).divisors, divTupleCount s d
        ≤ ∑ d ∈ (a * b).divisors,
            divTupleCount s (Nat.gcd d a) * divTupleCount s (d / Nat.gcd d a) :=
          sum_le_sum fun d _ ↦ by
            have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
            conv_lhs => rw [← hmul]
            exact ih (Nat.gcd d a) (d / Nat.gcd d a)
      _ = ∑ p ∈ (a * b).divisors.image (fun d ↦ (Nat.gcd d a, d / Nat.gcd d a)),
            divTupleCount s p.1 * divTupleCount s p.2 :=
          (sum_image (f := fun p : ℕ × ℕ ↦ divTupleCount s p.1 * divTupleCount s p.2)
            fun d₁ h₁ d₂ h₂ h ↦ hinj d₁ h₁ d₂ h₂ h).symm
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, divTupleCount s p.1 * divTupleCount s p.2 :=
          sum_le_sum_of_subset (image_subset_iff.mpr hmap)

private lemma divTupleCount_mul_divTupleCount_le (r s m : ℕ) :
    divTupleCount r m * divTupleCount s m ≤ divTupleCount (r * s) m := by
  induction r generalizing m with
  | zero =>
    simp only [Nat.zero_mul, divTupleCount]
    split_ifs with hm
    · subst hm
      have h1 : ∀ t : ℕ, divTupleCount t 1 = 1 := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t iht => simp [divTupleCount, iht]
      rw [h1 s]
    · simp
  | succ r ih =>
    rw [show (r + 1) * s = r * s + s by ring, divTupleCount_add (r * s) s m]
    change (∑ p ∈ m.divisorsAntidiagonal, divTupleCount r p.1) * divTupleCount s m ≤ _
    rw [sum_mul]
    refine sum_le_sum fun p hp ↦ ?_
    have hm : p.1 * p.2 = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
    calc divTupleCount r p.1 * divTupleCount s m
        = divTupleCount r p.1 * divTupleCount s (p.1 * p.2) := by rw [hm]
      _ ≤ divTupleCount r p.1 * (divTupleCount s p.1 * divTupleCount s p.2) :=
          Nat.mul_le_mul_left _ (divTupleCount_mul_le s p.1 p.2)
      _ = (divTupleCount r p.1 * divTupleCount s p.1) * divTupleCount s p.2 := by ring
      _ ≤ divTupleCount (r * s) p.1 * divTupleCount s p.2 :=
          Nat.mul_le_mul_right _ (ih p.1)

private lemma harmonic_sum_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ) ≤ Real.log M + 1 := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-((1 : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
          have h1 := Real.add_one_le_exp (-((1 : ℝ) / ((k + 1 : ℕ) : ℝ)))
          have heq : -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
            rw [hcast]; field_simp [hk1_pos.ne']; ring
          linarith
        have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
        rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog; linarith
      linarith [ih hk1]

private lemma sum_divTupleCount_div_le (r : ℕ) (hr : 1 ≤ r) {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Icc 1 M, (divTupleCount r m : ℝ) / (m : ℝ) ≤ (Real.log M + 1) ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      rw [pow_one, sum_congr rfl fun m hm ↦ by rw [divTupleCount_one_left (mem_Icc.mp hm).1,
        Nat.cast_one]]
      exact harmonic_sum_le_log_add_one hM
    · have hk1 : 1 ≤ k := by omega
      have hlog_nn : 0 ≤ Real.log M + 1 :=
        add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM)) zero_le_one
      have hstep :
          (∑ m ∈ Icc 1 M, (divTupleCount (k + 1) m : ℝ) / (m : ℝ)) ≤
            (∑ a ∈ Icc 1 M, (divTupleCount k a : ℝ) / (a : ℝ)) *
              (∑ b ∈ Icc 1 M, (1 : ℝ) / (b : ℝ)) := by
        rw [sum_mul_sum, ← sum_product']
        have hrew : (∑ m ∈ Icc 1 M, (divTupleCount (k + 1) m : ℝ) / (m : ℝ)) =
            ∑ x ∈ (Icc 1 M).sigma (fun m ↦ m.divisorsAntidiagonal),
              ((divTupleCount k x.2.1 : ℝ) / (x.2.1 : ℝ)) * ((1 : ℝ) / (x.2.2 : ℝ)) := by
          rw [sum_sigma]
          refine sum_congr rfl fun m _ ↦ ?_
          simp only [divTupleCount, Nat.cast_sum, sum_div]
          refine sum_congr rfl fun p hp ↦ ?_
          rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul]; ring
        rw [hrew]
        have hmap : ∀ x ∈ (Icc 1 M).sigma (fun m ↦ m.divisorsAntidiagonal),
            (x.2.1, x.2.2) ∈ Icc 1 M ×ˢ Icc 1 M := fun x hx ↦ by
          simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
          have h1 : 1 ≤ x.2.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hx; omega
          have h2 : 1 ≤ x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hx; omega
          have h3 : x.2.1 ≤ M := by have := Nat.mul_le_mul_left x.2.1 h2; omega
          have h4 : x.2.2 ≤ M := by have := Nat.mul_le_mul_right x.2.2 h1; omega
          exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h3⟩, mem_Icc.mpr ⟨h2, h4⟩⟩
        have hinj : ∀ x ∈ (Icc 1 M).sigma (fun m ↦ m.divisorsAntidiagonal),
            ∀ y ∈ (Icc 1 M).sigma (fun m ↦ m.divisorsAntidiagonal),
            (x.2.1, x.2.2) = (y.2.1, y.2.2) → x = y := fun x hx y hy heq ↦ by
          simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hx hy
          have h2 : x.2 = y.2 := Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
          have h1 : x.1 = y.1 := by rw [← hx.2.1, ← hy.2.1, h2]
          cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl
        let F : ℕ × ℕ → ℝ := fun p ↦ ((divTupleCount k p.1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ))
        calc _ = ∑ p ∈ ((Icc 1 M).sigma (fun m ↦ m.divisorsAntidiagonal)).image
                  (fun x ↦ (x.2.1, x.2.2)), F p :=
              (sum_image (f := F) fun x hx y hy h ↦ hinj x hx y hy h).symm
          _ ≤ ∑ p ∈ Icc 1 M ×ˢ Icc 1 M, F p :=
              sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) fun p _ _ ↦ by
                dsimp only [F]; positivity
      calc _ ≤ (∑ a ∈ Icc 1 M, (divTupleCount k a : ℝ) / (a : ℝ)) *
              (∑ b ∈ Icc 1 M, (1 : ℝ) / (b : ℝ)) := hstep
        _ ≤ (Real.log M + 1) ^ k * (Real.log M + 1) :=
            mul_le_mul (ih hk1) (harmonic_sum_le_log_add_one hM)
              (sum_nonneg fun _ _ ↦ by positivity) (pow_nonneg hlog_nn k)
        _ = (Real.log M + 1) ^ (k + 1) := by ring

private def dirichletConv (f g : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ m.divisorsAntidiagonal, f p.1 * g p.2

private def bPow (b : ℕ → ℂ) (M : ℕ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | 1, n => if n ∈ Ioc M (2 * M) then b n else 0
  | k + 2, m => dirichletConv (bPow b M (k + 1)) (bPow b M 1) m

private lemma bPow_one (b : ℕ → ℂ) (M n : ℕ) :
    bPow b M 1 n = if n ∈ Ioc M (2 * M) then b n else 0 := by
  simp [bPow]

private lemma bPow_succ_succ (b : ℕ → ℂ) (M k m : ℕ) :
    bPow b M (k + 2) m =
      ∑ p ∈ m.divisorsAntidiagonal, bPow b M (k + 1) p.1 * bPow b M 1 p.2 := by
  simp [bPow, dirichletConv]

private lemma bPow_support (b : ℕ → ℂ) (M : ℕ) :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, m ∉ Ioc (M ^ k) ((2 * M) ^ k) → bPow b M k m = 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    intro m hm
    cases j with
    | zero =>
      rw [Nat.zero_add, pow_one, pow_one] at hm
      rw [Nat.zero_add, bPow_one]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
    | succ j =>
      rw [show j + 1 + 1 = j + 2 from rfl, bPow_succ_succ]
      refine sum_eq_zero fun p hp ↦ ?_
      have hp' := Nat.mem_divisorsAntidiagonal.mp hp
      by_cases h1 : p.1 ∈ Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1))
      · by_cases h2 : p.2 ∈ Ioc M (2 * M)
        · exfalso; apply hm; rw [mem_Ioc] at h1 h2 ⊢
          exact ⟨by rw [pow_succ, ← hp'.1]; exact Nat.mul_lt_mul_of_lt_of_lt h1.1 h2.1,
            by rw [pow_succ, ← hp'.1]; exact Nat.mul_le_mul h1.2 h2.2⟩
        · rw [bPow_one, ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      · rw [ih (by omega) p.1 h1, zero_mul]

private lemma sum_Ioc_pow_eq_bPow {q M : ℕ} (b : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ Ioc M (2 * M), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)) ^ k =
        ∑ m ∈ Ioc (M ^ k) ((2 * M) ^ k), bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [Nat.zero_add, pow_one, pow_one, pow_one]
      refine sum_congr rfl fun n hn ↦ ?_
      rw [bPow_one, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    | succ j =>
      have hj1 : 1 ≤ j + 1 := by omega
      rw [pow_succ, ih hj1, sum_mul_sum, ← sum_product']
      have hterm : ∀ p ∈ Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1)) ×ˢ Ioc M (2 * M),
          (bPow b M (j + 1) p.1 * χ (p.1 : ZMod q) * (p.1 : ℂ) ^ (-ρ)) *
            (b p.2 * χ (p.2 : ZMod q) * (p.2 : ℂ) ^ (-ρ)) =
            (bPow b M (j + 1) p.1 * bPow b M 1 p.2) *
              χ ((p.1 * p.2 : ℕ) : ZMod q) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-ρ) := fun p hp ↦ by
        rcases mem_product.mp hp with ⟨_, hp2⟩
        have hb1 : bPow b M 1 p.2 = b p.2 := by
          rw [bPow_one]; exact ite_eq_left_iff.mpr fun h ↦ absurd hp2 h
        have hcpow : ((p.1 * p.2 : ℕ) : ℂ) ^ (-ρ) = (p.1 : ℂ) ^ (-ρ) * (p.2 : ℂ) ^ (-ρ) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast p.1,
            Complex.ofReal_mul_cpow (Nat.cast_nonneg _)]
        rw [hb1, Nat.cast_mul, map_mul, hcpow]; ring
      rw [sum_congr rfl hterm]
      have hmaps : ∀ p ∈ Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1)) ×ˢ Ioc M (2 * M),
          p.1 * p.2 ∈ Ioc (M ^ (j + 2)) ((2 * M) ^ (j + 2)) := fun p hp ↦ by
        rcases mem_product.mp hp with ⟨hp1, hp2⟩; rw [mem_Ioc] at hp1 hp2 ⊢
        exact ⟨by rw [pow_succ]; exact Nat.mul_lt_mul_of_lt_of_lt hp1.1 hp2.1,
          by rw [pow_succ]; exact Nat.mul_le_mul hp1.2 hp2.2⟩
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [show j + 1 + 1 = j + 2 from rfl, bPow_succ_succ, sum_mul, sum_mul]
      have hfib_eq :
          (∑ p ∈ (Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1)) ×ˢ Ioc M (2 * M)).filter
              (fun p ↦ p.1 * p.2 = m),
            bPow b M (j + 1) p.1 * bPow b M 1 p.2 *
              χ ((p.1 * p.2 : ℕ) : ZMod q) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-ρ)) =
          ∑ p ∈ (Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1)) ×ˢ Ioc M (2 * M)).filter
              (fun p ↦ p.1 * p.2 = m),
            bPow b M (j + 1) p.1 * bPow b M 1 p.2 *
              χ (m : ZMod q) * (m : ℂ) ^ (-ρ) :=
        sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
      rw [hfib_eq]
      have hsub : (Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1)) ×ˢ Ioc M (2 * M)).filter
          (fun p ↦ p.1 * p.2 = m) ⊆ m.divisorsAntidiagonal := fun p hp ↦ by
        have hm0 : m ≠ 0 := by have := (mem_Ioc.mp hm).1; omega
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hp).2, hm0⟩
      refine sum_subset hsub fun p hp hnot ↦ ?_
      have hmul : p.1 * p.2 = m := (Nat.mem_divisorsAntidiagonal.mp hp).1
      have hnotin : p ∉ Ioc (M ^ (j + 1)) ((2 * M) ^ (j + 1)) ×ˢ Ioc M (2 * M) := fun hmem ↦
        hnot (mem_filter.mpr ⟨hmem, hmul⟩)
      rw [mem_product, not_and_or] at hnotin
      rcases hnotin with h1 | h2
      · rw [bPow_support b M (j + 1) hj1 p.1 h1]; simp
      · rw [bPow_one, ite_eq_right_iff.mpr fun h ↦ absurd h h2]; simp

private lemma norm_bPow_le_divTupleCount {M : ℕ} {W : ℝ} (hW : 0 ≤ W) (b : ℕ → ℂ)
    (hb : ∀ n ∈ Ioc M (2 * M), ‖b n‖ ≤ W * (n.divisors.card : ℝ)) :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
      ‖bPow b M k m‖ ≤ W ^ k * (divTupleCount (2 * k) m : ℝ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    intro m
    cases j with
    | zero =>
      rw [Nat.zero_add, pow_one, mul_one, divTupleCount_two_left, bPow_one]
      split_ifs with hm
      · exact hb m hm
      · simp only [norm_zero]; positivity
    | succ j =>
      rw [show j + 1 + 1 = j + 2 from rfl, bPow_succ_succ,
        show 2 * (j + 2) = 2 * (j + 1) + 2 by omega, divTupleCount_add, Nat.cast_sum, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
      rw [norm_mul, Nat.cast_mul, divTupleCount_two_left]
      have h1 := ih (by omega) p.1
      have h2 : ‖bPow b M 1 p.2‖ ≤ W * (p.2.divisors.card : ℝ) := by
        rw [bPow_one]; split_ifs with hp2
        · exact hb p.2 hp2
        · simp only [norm_zero]; positivity
      calc ‖bPow b M (j + 1) p.1‖ * ‖bPow b M 1 p.2‖
          ≤ (W ^ (j + 1) * (divTupleCount (2 * (j + 1)) p.1 : ℝ)) *
              (W * (p.2.divisors.card : ℝ)) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = W ^ (j + 2) * ((divTupleCount (2 * (j + 1)) p.1 : ℝ) * (p.2.divisors.card : ℝ)) := by
            ring

private lemma l2_bPow_dyadic_le {M N k : ℕ} (hN1 : 1 ≤ N) (hk1 : 1 ≤ k)
    {σ W : ℝ} (hσ_lo : 99 / 100 ≤ σ) (hW : 0 ≤ W) (b : ℕ → ℂ)
    (hb : ∀ n ∈ Ioc M (2 * M), ‖b n‖ ≤ W * (n.divisors.card : ℝ)) :
    (∑ m ∈ Ioc N (2 * N), ‖bPow b M k m‖ ^ 2 * (m : ℝ) ^ (-(2 * σ))) ≤
      W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k * k) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hterm : ∀ m ∈ Ioc N (2 * N),
      ‖bPow b M k m‖ ^ 2 * (m : ℝ) ^ (-(2 * σ)) ≤
        W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
          ((divTupleCount (4 * k * k) m : ℝ) / (m : ℝ)) := fun m hm ↦ by
    have hmN : N < m := (mem_Ioc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbp := norm_bPow_le_divTupleCount hW b hb k hk1 m
    have hd2 : (divTupleCount (2 * k) m : ℝ) ^ 2 ≤ (divTupleCount (4 * k * k) m : ℝ) := by
      have hnat : divTupleCount (2 * k) m * divTupleCount (2 * k) m ≤
          divTupleCount (4 * k * k) m := by
        rw [show 4 * k * k = (2 * k) * (2 * k) by ring]
        exact divTupleCount_mul_divTupleCount_le (2 * k) (2 * k) m
      rw [sq]; exact_mod_cast hnat
    have hbp2 : ‖bPow b M k m‖ ^ 2 ≤ W ^ (2 * k) * (divTupleCount (4 * k * k) m : ℝ) :=
      calc ‖bPow b M k m‖ ^ 2
          ≤ (W ^ k * (divTupleCount (2 * k) m : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbp 2
        _ = W ^ (2 * k) * (divTupleCount (2 * k) m : ℝ) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2]
        _ ≤ W ^ (2 * k) * (divTupleCount (4 * k * k) m : ℝ) :=
            mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hm_rpow : (m : ℝ) ^ (-(2 * σ)) ≤ (N : ℝ) ^ (1 - 2 * σ) / (m : ℝ) := by
      rw [show (m : ℝ) ^ (-(2 * σ)) = (m : ℝ) ^ (1 - 2 * σ) / (m : ℝ) by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hN_pos (Nat.cast_le.mpr hmN.le) (by linarith)) hm_pos.le
    calc ‖bPow b M k m‖ ^ 2 * (m : ℝ) ^ (-(2 * σ))
        ≤ (W ^ (2 * k) * (divTupleCount (4 * k * k) m : ℝ)) *
            ((N : ℝ) ^ (1 - 2 * σ) / (m : ℝ)) :=
          mul_le_mul hbp2 hm_rpow (Real.rpow_nonneg hm_pos.le _) (by positivity)
      _ = W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
            ((divTupleCount (4 * k * k) m : ℝ) / (m : ℝ)) := by ring
  have hsub : Ioc N (2 * N) ⊆ Icc 1 (2 * N) := fun m hm ↦ by
    rw [mem_Ioc] at hm; rw [mem_Icc]; omega
  calc ∑ m ∈ Ioc N (2 * N), ‖bPow b M k m‖ ^ 2 * (m : ℝ) ^ (-(2 * σ))
      ≤ ∑ m ∈ Ioc N (2 * N), W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
          ((divTupleCount (4 * k * k) m : ℝ) / (m : ℝ)) := sum_le_sum hterm
    _ = W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
          ∑ m ∈ Ioc N (2 * N), (divTupleCount (4 * k * k) m : ℝ) / (m : ℝ) := (mul_sum ..).symm
    _ ≤ W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
          ∑ m ∈ Icc 1 (2 * N), (divTupleCount (4 * k * k) m : ℝ) / (m : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
          (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k * k) :=
        mul_le_mul_of_nonneg_left
          (sum_divTupleCount_div_le (4 * k * k) (by nlinarith) (by omega)) (by positivity)

private lemma biUnion_Ioc_pow_two_mul_local (M₀ : ℕ) :
    ∀ k : ℕ, (range k).biUnion (fun i ↦ Ioc (2 ^ i * M₀) (2 ^ (i + 1) * M₀)) =
      Ioc M₀ (2 ^ k * M₀) := by
  intro k
  induction k with
  | zero => simp
  | succ j ih =>
    rw [range_add_one, biUnion_insert, ih]; ext n; simp only [mem_union, mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left M₀ (by positivity)) h1, h2⟩
      · exact ⟨h1, h2.trans (Nat.mul_le_mul_right M₀
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)))⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : n ≤ 2 ^ j * M₀
      · exact Or.inr ⟨h1, hle⟩
      · exact Or.inl ⟨Nat.lt_of_not_le hle, h2⟩

private lemma pairwiseDisjoint_Ioc_pow_two_mul_local (M₀ k : ℕ) :
    ((range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ Ioc (2 ^ i * M₀) (2 ^ (i + 1) * M₀)) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hi hj; rw [mem_Ioc] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : 2 ^ (i + 1) * M₀ ≤ 2 ^ j * M₀ :=
      Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) hlt)
    omega
  · have hle : 2 ^ (j + 1) * M₀ ≤ 2 ^ i * M₀ :=
      Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) hgt)
    omega

private lemma choose_power_for_block {R : ℝ} (hR : 1 ≤ R) {M : ℕ}
    (hM_lo : R ^ (1 / 4 : ℝ) ≤ (M : ℝ)) (hM_hi : (M : ℝ) ≤ R ^ (21 / 10 : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ R ≤ ((M ^ k : ℕ) : ℝ) ∧
      ((M ^ k : ℕ) : ℝ) ≤ R ^ (21 / 10 : ℝ) := by
  have hR_pos : 0 < R := by linarith
  have hpow_eq : ∀ {a : ℝ} {n : ℕ}, (R ^ a) ^ n = R ^ (a * (n : ℝ)) := fun {a n} ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
  by_cases h1 : R ≤ (M : ℝ)
  · exact ⟨1, le_rfl, by omega, by simpa using h1, by simpa using hM_hi⟩
  · by_cases h2 : R ^ (1 / 2 : ℝ) ≤ (M : ℝ)
    · refine ⟨2, by omega, by omega, ?_, ?_⟩
      · rw [Nat.cast_pow]
        exact (by rw [hpow_eq]; norm_num : R = (R ^ (1 / 2 : ℝ)) ^ 2).le.trans
          (pow_le_pow_left₀ (by positivity) h2 2)
      · rw [Nat.cast_pow]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg M) (not_le.mp h1).le 2).trans
          (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num))
    · by_cases h3 : R ^ (1 / 3 : ℝ) ≤ (M : ℝ)
      · refine ⟨3, by omega, by omega, ?_, ?_⟩
        · rw [Nat.cast_pow]
          exact (by rw [hpow_eq]; norm_num : R = (R ^ (1 / 3 : ℝ)) ^ 3).le.trans
            (pow_le_pow_left₀ (by positivity) h3 3)
        · rw [Nat.cast_pow]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg M) (not_le.mp h2).le 3).trans
            (by rw [hpow_eq]; exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num))
      · refine ⟨4, by omega, le_rfl, ?_, ?_⟩
        · rw [Nat.cast_pow]
          exact (by rw [hpow_eq]; norm_num : R = (R ^ (1 / 4 : ℝ)) ^ 4).le.trans
            (pow_le_pow_left₀ (by positivity) hM_lo 4)
        · rw [Nat.cast_pow]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg M) (not_le.mp h3).le 4).trans
            (by rw [hpow_eq]; exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num))

private lemma log_bound_for_block {Q : ℕ} (hQ : 1 ≤ Q) {T : ℝ} (hT : 1 ≤ T)
    {M : ℕ} (hM_le : (M : ℝ) ≤ ((Q : ℝ) ^ 2 * T) ^ (21 / 10 : ℝ))
    {k i : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hik : i < k) :
    Real.log ((2 * (2 ^ i * M ^ k) : ℕ) : ℝ) + 1 ≤ 30 * Real.log ((Q : ℝ) * T + 2) := by
  set R : ℝ := (Q : ℝ) ^ 2 * T
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hR1 : 1 ≤ R := by dsimp only [R]; nlinarith
  have hlog1 : 1 ≤ Real.log ((Q : ℝ) * T + 2) := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by nlinarith))
  have hR_le : R ≤ ((Q : ℝ) * T + 2) ^ 2 := by dsimp only [R]; nlinarith
  have hk_le : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  have hN_le : ((2 * (2 ^ i * M ^ k) : ℕ) : ℝ) ≤ ((Q : ℝ) * T + 2) ^ 25 := by
    have h2i : (2 ^ i : ℝ) ≤ 8 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i ≤ 3)
    have hMk : (M : ℝ) ^ k ≤ R ^ (84 / 10 : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le k).trans (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
    have h16 : (16 : ℝ) ≤ ((Q : ℝ) * T + 2) ^ 3 := by
      have : (3 : ℝ) ≤ (Q : ℝ) * T + 2 := by nlinarith
      nlinarith
    have hR84 : R ^ (84 / 10 : ℝ) ≤ ((Q : ℝ) * T + 2) ^ 22 :=
      (Real.rpow_le_rpow (by linarith) hR_le (by norm_num)).trans (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        exact (Real.rpow_le_rpow_of_exponent_le (by nlinarith)
          (by norm_num : ((2 : ℕ) : ℝ) * (84 / 10 : ℝ) ≤ (22 : ℕ))).trans
          (Real.rpow_natCast _ 22).le)
    calc ((2 * (2 ^ i * M ^ k) : ℕ) : ℝ)
        = 2 * (2 ^ i : ℝ) * (M : ℝ) ^ k := by push_cast; ring
      _ ≤ 16 * R ^ (84 / 10 : ℝ) := by
          have hmul := mul_le_mul h2i hMk (by positivity) (by norm_num); linarith
      _ ≤ ((Q : ℝ) * T + 2) ^ 3 * ((Q : ℝ) * T + 2) ^ 22 := by gcongr
      _ = ((Q : ℝ) * T + 2) ^ 25 := by ring
  by_cases hM0 : M = 0
  · subst hM0; simp only [zero_pow (by omega : k ≠ 0), mul_zero, Nat.cast_zero, Real.log_zero,
      zero_add]; linarith
  · have hpos : (0 : ℝ) < ((2 * (2 ^ i * M ^ k) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * (2 ^ i * M ^ k) by positivity)
    have hlog_le : Real.log ((2 * (2 ^ i * M ^ k) : ℕ) : ℝ) ≤
        25 * Real.log ((Q : ℝ) * T + 2) :=
      (Real.log_le_log hpos hN_le).trans (by rw [Real.log_pow]; norm_num)
    linarith

/-- **Large-values estimate for a dyadic Dirichlet polynomial with divisor-bounded coefficients**:
for $Q \ge 1$, $99/100 \le \sigma \le 1$, $T \ge 1$, $R = Q^2 T$, $R^{1/4} \le M \le R^{21/10}$,
and coefficients $\|b_n\| \le W \tau(n)$ ($W \ge 1$) on $(M, 2M]$, any $1$-separated family
$R_{\mathrm{set}}(q, \chi)$ of points $\rho$ with $\sigma \le \mathrm{Re}\,\rho \le 1$,
$|\mathrm{Im}\,\rho| \le T$, and
$\|\sum_{M < n \le 2M} b_n \chi(n) n^{-\rho}\| \ge V \in (0, 1]$ satisfies
$$\sum_{q=1}^{Q} \sum_{\chi \bmod q}^{*} |R_{\mathrm{set}}(q, \chi)|
  \le 4194304 \cdot 30^{64} V^{-8} W^{8} (\log(Q T + 2))^{64} (Q^2 T)^{5(1 - \sigma)}.$$ -/
theorem largeValues_dyadic_divisorBound_le
    {Q M : ℕ} (hQ : 1 ≤ Q) {σ T W V : ℝ} (hσ_lo : 99 / 100 ≤ σ) (hσ_hi : σ ≤ 1)
    (hT : 1 ≤ T) (hW : 1 ≤ W) (hV : 0 < V) (hV1 : V ≤ 1)
    (hM_lo : ((Q : ℝ) ^ 2 * T) ^ (1 / 4 : ℝ) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ ((Q : ℝ) ^ 2 * T) ^ (21 / 10 : ℝ))
    (b : ℕ → ℂ) (hb : ∀ n ∈ Ioc M (2 * M), ‖b n‖ ≤ W * (n.divisors.card : ℝ))
    (R_set : ∀ q : ℕ, DirichletCharacter ℂ q → Finset ℂ)
    (hre : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R_set q χ, σ ≤ ρ.re ∧ ρ.re ≤ 1)
    (him : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R_set q χ, |ρ.im| ≤ T)
    (hsep : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive,
      (R_set q χ : Set ℂ).Pairwise fun ρ₁ ρ₂ ↦ 1 ≤ |ρ₁.im - ρ₂.im|)
    (hdet : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R_set q χ,
        V ≤ ‖∑ n ∈ Ioc M (2 * M), b n * χ (n : ZMod q) * (n : ℂ) ^ (-ρ)‖) :
    (∑ q ∈ Icc 1 Q,
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ((R_set q χ).card : ℝ)) ≤
      (4194304 * (30 : ℝ) ^ 64) * V⁻¹ ^ 8 * W ^ 8 *
        (Real.log ((Q : ℝ) * T + 2)) ^ 64 * (((Q : ℝ) ^ 2 * T) ^ ((5 : ℝ) * (1 - σ))) := by
  set R : ℝ := (Q : ℝ) ^ 2 * T
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hR1 : 1 ≤ R := by dsimp only [R]; nlinarith
  have hR_pos : 0 < R := by linarith
  have hM1 : 1 ≤ M := by
    exact_mod_cast (Real.one_le_rpow hR1 (by norm_num)).trans hM_lo
  obtain ⟨k, hk1, hk4, hMk_lo, hMk_hi⟩ := choose_power_for_block hR1 hM_lo hM_hi
  have hlog1 : 1 ≤ Real.log ((Q : ℝ) * T + 2) := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by nlinarith))
  have hper : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      DirichletCharacter.IsPrimitive, ∀ ρ ∈ R_set q χ,
      V ^ (2 * k) ≤ (k : ℝ) * ∑ i ∈ range k,
        ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
          bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ ^ 2 := fun q hq χ hχ ρ hρ ↦ by
    have hVk : V ^ k ≤ ‖∑ m ∈ Ioc (M ^ k) ((2 * M) ^ k),
        bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ := by
      rw [← sum_Ioc_pow_eq_bPow b χ ρ k hk1, norm_pow]
      exact pow_le_pow_left₀ hV.le (hdet q hq χ hχ ρ hρ) k
    have htri : ‖∑ m ∈ Ioc (M ^ k) ((2 * M) ^ k),
        bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ ≤
        ∑ i ∈ range k, ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
          bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ := by
      rw [mul_pow, ← biUnion_Ioc_pow_two_mul_local,
        sum_biUnion (pairwiseDisjoint_Ioc_pow_two_mul_local (M ^ k) k)]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
      rw [show 2 ^ (i + 1) * M ^ k = 2 * (2 ^ i * M ^ k) by ring]
    have hcs := sq_sum_le_card_mul_sum_sq_real (range k)
      (fun i ↦ ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
        bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖)
    rw [card_range] at hcs
    calc V ^ (2 * k) = (V ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2]
      _ ≤ (∑ i ∈ range k, ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
            bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hVk.trans htri) 2
      _ ≤ (k : ℝ) * ∑ i ∈ range k, ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
            bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ ^ 2 := hcs
  set B_i : ℝ := 262144 * (30 : ℝ) ^ 64 * W ^ 8 * (Real.log ((Q : ℝ) * T + 2)) ^ 64 *
    R ^ ((5 : ℝ) * (1 - σ))
  have hi_bd : ∀ i ∈ range k,
      (∑ q ∈ Icc 1 Q,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
          ∑ ρ ∈ R_set q χ,
            ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
              bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ ^ 2) ≤ B_i := fun i hi ↦ by
    have hik : i < k := mem_range.mp hi
    set N : ℕ := 2 ^ i * M ^ k
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by dsimp only [N]; positivity)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge_R : R ≤ (N : ℝ) := hMk_lo.trans (by
      dsimp only [N]; exact_mod_cast Nat.le_mul_of_pos_left (M ^ k) (by positivity))
    have hN_le : (N : ℝ) ≤ 8 * R ^ (21 / 10 : ℝ) := by
      have h2i : (2 ^ i : ℝ) ≤ 8 := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : i ≤ 3)
      calc (N : ℝ) = (2 ^ i : ℝ) * ((M ^ k : ℕ) : ℝ) := by dsimp only [N]; push_cast; ring
        _ ≤ 8 * R ^ (21 / 10 : ℝ) := by gcongr
    have hre' : ∀ q ∈ Icc 1 Q, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        DirichletCharacter.IsPrimitive, ∀ ρ ∈ R_set q χ, σ ≤ ρ.re ∧ ρ.re ≤ σ + 1 :=
      fun q hq χ hχ ρ hρ ↦ ⟨(hre q hq χ hχ ρ hρ).1, by linarith [(hre q hq χ hχ ρ hρ).2]⟩
    have hls := discrete_hybrid_largeSieve_cpow_dyadic_le
      hQ hN1 (σ := σ) hT (bPow b M k) R_set hre' him hsep
    have hl2 := l2_bPow_dyadic_le hN1 hk1 hσ_lo (by linarith) b hb
    have hN_pow : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) ≤ 64 * R ^ ((5 : ℝ) * (1 - σ)) := by
      have hcomb : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) = (N : ℝ) ^ (2 * (1 - σ)) :=
        calc (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - 2 * σ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 + (1 - 2 * σ)) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (2 * (1 - σ)) := by congr 1; ring
      rw [hcomb]
      have h8pow : (8 : ℝ) ^ (2 * (1 - σ)) ≤ 64 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 * (1 - σ) ≤
          2)).trans (by norm_num)
      have hRexp : (R ^ (21 / 10 : ℝ)) ^ (2 * (1 - σ)) ≤ R ^ ((5 : ℝ) * (1 - σ)) := by
        rw [← Real.rpow_mul hR_pos.le]; exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      calc (N : ℝ) ^ (2 * (1 - σ))
          ≤ (8 * R ^ (21 / 10 : ℝ)) ^ (2 * (1 - σ)) :=
            Real.rpow_le_rpow hN_pos.le hN_le (by linarith)
        _ = (8 : ℝ) ^ (2 * (1 - σ)) * (R ^ (21 / 10 : ℝ)) ^ (2 * (1 - σ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 64 * R ^ ((5 : ℝ) * (1 - σ)) := by gcongr
    have hW_pow : W ^ (2 * k) ≤ W ^ 8 := pow_le_pow_right₀ hW (by omega)
    have hlog_pow : (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k * k) ≤
        (30 : ℝ) ^ 64 * (Real.log ((Q : ℝ) * T + 2)) ^ 64 := by
      have hbase := log_bound_for_block hQ hT hM_hi hk1 hk4 hik
      have h2N1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * N by omega)
      calc (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k * k)
          ≤ (30 * Real.log ((Q : ℝ) * T + 2)) ^ (4 * k * k) :=
            pow_le_pow_left₀ (add_nonneg (Real.log_nonneg h2N1) zero_le_one) hbase _
        _ ≤ (30 * Real.log ((Q : ℝ) * T + 2)) ^ 64 := pow_le_pow_right₀ (by linarith) (by nlinarith)
        _ = (30 : ℝ) ^ 64 * (Real.log ((Q : ℝ) * T + 2)) ^ 64 := mul_pow _ _ _
    calc _ ≤ 2048 * (R + (N : ℝ)) *
            ∑ m ∈ Ioc N (2 * N), ‖bPow b M k m‖ ^ 2 * (m : ℝ) ^ (-(2 * σ)) := hls
      _ ≤ 2048 * (2 * (N : ℝ)) * (W ^ (2 * k) * (N : ℝ) ^ (1 - 2 * σ) *
            (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k * k)) :=
          mul_le_mul (by linarith) hl2
            (sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
            (by positivity)
      _ = 4096 * W ^ (2 * k) * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ (4 * k * k) *
            ((N : ℝ) * (N : ℝ) ^ (1 - 2 * σ)) := by ring
      _ ≤ 4096 * W ^ 8 * ((30 : ℝ) ^ 64 * (Real.log ((Q : ℝ) * T + 2)) ^ 64) *
            (64 * R ^ ((5 : ℝ) * (1 - σ))) := by gcongr
      _ = B_i := by dsimp only [B_i]; ring
  let P := fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive
  let F := fun i q (χ : DirichletCharacter ℂ q) (ρ : ℂ) ↦
    ‖∑ m ∈ Ioc (2 ^ i * M ^ k) (2 * (2 ^ i * M ^ k)),
      bPow b M k m * χ (m : ZMod q) * (m : ℂ) ^ (-ρ)‖ ^ 2
  have hsum_all :
      V ^ (2 * k) * (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ((R_set q χ).card : ℝ)) ≤
        (k : ℝ) * (k : ℝ) * B_i := by
    have hlhs : V ^ (2 * k) * (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ((R_set q χ).card : ℝ)) =
        ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ _ρ ∈ R_set q χ, V ^ (2 * k) := by
      simp_rw [mul_sum, sum_const, nsmul_eq_mul, mul_comm (V ^ (2 * k))]
    rw [hlhs]
    have hswap : (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R_set q χ, (k : ℝ) * ∑ i ∈ range k, F i q χ ρ) =
        (k : ℝ) * ∑ i ∈ range k, ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R_set q χ, F i q χ ρ := by
      simp_rw [← mul_sum]; congr 1
      rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
    calc _ ≤ ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R_set q χ, (k : ℝ) * ∑ i ∈ range k, F i q χ ρ :=
          sum_le_sum fun q hq ↦ sum_le_sum fun χ hχ ↦ sum_le_sum fun ρ hρ ↦ hper q hq χ hχ ρ hρ
      _ = (k : ℝ) * ∑ i ∈ range k, ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ∑ ρ ∈ R_set q χ, F i q χ ρ := hswap
      _ ≤ (k : ℝ) * ∑ _i ∈ range k, B_i :=
          mul_le_mul_of_nonneg_left (sum_le_sum hi_bd) (Nat.cast_nonneg k)
      _ = (k : ℝ) * (k : ℝ) * B_i := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hk_sq : (k : ℝ) * (k : ℝ) ≤ 16 := by
    have : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
    nlinarith
  have hV_inv : (V ^ (2 * k))⁻¹ ≤ V⁻¹ ^ 8 := by
    rw [← inv_pow]; exact pow_le_pow_right₀ ((one_le_inv₀ hV).mpr hV1) (by omega)
  have hV2k_pos : 0 < V ^ (2 * k) := pow_pos hV _
  have hBi_nn : 0 ≤ B_i := by positivity
  calc (∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ((R_set q χ).card : ℝ))
      = (V ^ (2 * k))⁻¹ * (V ^ (2 * k) * ∑ q ∈ Icc 1 Q, ∑ χ ∈ P q, ((R_set q χ).card : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hV2k_pos.ne', one_mul]
    _ ≤ (V ^ (2 * k))⁻¹ * ((k : ℝ) * (k : ℝ) * B_i) :=
        mul_le_mul_of_nonneg_left hsum_all (inv_nonneg.mpr hV2k_pos.le)
    _ ≤ V⁻¹ ^ 8 * (16 * B_i) := by gcongr
    _ = (4194304 * (30 : ℝ) ^ 64) * V⁻¹ ^ 8 * W ^ 8 *
          (Real.log ((Q : ℝ) * T + 2)) ^ 64 * R ^ ((5 : ℝ) * (1 - σ)) := by
        dsimp only [B_i]; ring

end PaperLib.LargeSieve
