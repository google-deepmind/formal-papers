module

public import PaperLib.Analysis.SpecialFunctions.ComplexHarmonic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import PaperLib.Analysis.SpecialFunctions.ComplexGammaBinomial

/-!
# Nörlund's Inverse Factorial Series for Digamma Differences

This module proves Nörlund's inverse factorial series representation (Hille 1927) for differences
of the complex digamma function:
$$\psi(z + h) - \psi(z)
  = \sum_{n=0}^{\infty} \frac{(-1)^n \, h(h - 1)\cdots(h - n)}{(n + 1)\,z(z + 1)\cdots(z + n)}$$
for all $z, h \in \mathbb{C}$ with $z \notin -\mathbb{N}$ and $\mathrm{Re}(z + h) > 0$, together
with uniform Weierstrass $M$-test convergence on compact balls and the Gamma-ratio harmonic form.

## Main declarations

* `Complex.norlundDigammaTerm`, `Complex.norlundDigammaTerm_def`: general $n$-th term of
  Nörlund's inverse factorial series.
* `Complex.summable_norm_norlundDigammaTerm`,
  `Complex.exists_summable_bound_norlundDigammaTerm`: pointwise and uniform compact-ball
  absolute convergence bounds.
* `Complex.hasSum_norlundDigamma`, `Complex.digamma_add_sub_digamma_eq_tsum`,
  `Complex.analyticHarmonic_add_sub_analyticHarmonic_eq_tsum`: Nörlund's digamma difference series
  identity and its Gamma-ratio harmonic formulation.

## References

* Kunle Adegoke, Robert Frontczak, *Series associated with a forgotten identity of N\"orlund*,
  arXiv:2410.22343 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set
open scoped Nat Real Topology

namespace Complex

open PaperLib.Complex (analyticHarmonic analyticHarmonic_def)

private theorem Gamma_add_nat_eq_prod_mul_Gamma {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    Gamma (w + n) = (∏ j ∈ Finset.range n, (w + j)) * Gamma w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (hw n), ih, Finset.prod_range_succ]
    ring

private theorem prod_range_add_ne_zero {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    ∏ j ∈ Finset.range n, (w + j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hw j

/-- The `n`-th term of Nörlund's inverse factorial series:
`(-1)^n * ∏_{j=0}^n (h - j) / ((n + 1) * ∏_{j=0}^n (z + j))`. -/
def norlundDigammaTerm (z h : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (∏ j ∈ Finset.range (n + 1), (h - j)) /
    (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z + j))

/-- Definitional unfolding of `Complex.norlundDigammaTerm`. -/
theorem norlundDigammaTerm_def (z h : ℂ) (n : ℕ) :
    norlundDigammaTerm z h n =
      (-1 : ℂ) ^ n * (∏ j ∈ Finset.range (n + 1), (h - j)) /
        (((n : ℂ) + 1) * ∏ j ∈ Finset.range (n + 1), (z + j)) := (rfl)

private lemma norlundDigammaTerm_succ (z h : ℂ) (n : ℕ) :
    norlundDigammaTerm z h (n + 1) =
      norlundDigammaTerm z h n *
        (-(((n : ℂ) + 1) / ((n : ℂ) + 2)) *
          ((h - ((n + 1 : ℕ) : ℂ)) / (z + ((n + 1 : ℕ) : ℂ)))) := by
  have hn2_eq : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by push_cast; ring
  rw [norlundDigammaTerm_def, norlundDigammaTerm_def, show n + 1 + 1 = (n + 1) + 1 by omega,
    Finset.prod_range_succ (fun j : ℕ ↦ h - (j : ℂ)) (n + 1),
    Finset.prod_range_succ (fun j : ℕ ↦ z + (j : ℂ)) (n + 1), pow_succ, hn2_eq]
  by_cases hzn : z + ((n + 1 : ℕ) : ℂ) = 0
  · push_cast at hzn
    simp [hzn]
  · by_cases hp : ∏ j ∈ Finset.range (n + 1), (z + j) = 0
    · simp [hp]
    · have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      push_cast at hzn
      field_simp [hn1, hn2, hzn, hp]

private lemma rpow_one_add_le {x δ : ℝ} (hx : 0 ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 + x) ^ δ ≤ 1 + δ * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hδ0 (by linarith)
    (by positivity : 0 ≤ 1 + x) zero_le_one (by ring : δ + (1 - δ) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

private lemma norm_sub_nat_add_one_sq (w : ℂ) (k : ℕ) :
    ‖w - ((k + 1 : ℕ) : ℂ)‖ ^ 2 = ((k : ℝ) + 1 - w.re) ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Nat.cast_add]
  ring

private lemma norm_add_nat_add_one_sq (w : ℂ) (k : ℕ) :
    ‖w + ((k + 1 : ℕ) : ℂ)‖ ^ 2 = ((k : ℝ) + 1 + w.re) ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Nat.cast_add]
  ring

private lemma ratio_norm_step_le_one_uniform {α₀ Rz Rh : ℝ} (hα : 0 < α₀) (_hRz : 0 ≤ Rz)
    (_hRh : 0 ≤ Rh) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ z h : ℂ,
      α₀ ≤ (z + h).re → ‖z‖ ≤ Rz → ‖h‖ ≤ Rh →
      ∀ n : ℕ, N ≤ n →
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (δ / 2) *
          (‖h - ((n + 1 : ℕ) : ℂ)‖ / ‖z + ((n + 1 : ℕ) : ℂ)‖) ≤ 1 := by
  let δ : ℝ := min (α₀ / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hα) (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let C : ℝ := Rh ^ 2 + Rz ^ 2 + 1
  have hC : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (max (Rz + 1) 1) (4 * C / α₀ + 4 * δ / α₀ + 4))
  refine ⟨δ, hδ0, N₀, fun z h hre hz_norm hh_norm n hn ↦ ?_⟩
  have hnR : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h1 : 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN₀) hnR
  have hzr : |z.re| ≤ Rz := (Complex.abs_re_le_norm z).trans hz_norm
  have hhr : |h.re| ≤ Rh := (Complex.abs_re_le_norm h).trans hh_norm
  have hnz : 0 < (n : ℝ) + 1 + z.re := by
    have hgt : Rz + 1 < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN₀) hnR
    linarith [(abs_le.mp hzr).1]
  have hnα : 4 * C + 4 * δ + 4 * α₀ < α₀ * ((n : ℝ) + 1) := by
    have hgt : 4 * C / α₀ + 4 * δ / α₀ + 4 < (n : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN₀) hnR
    have hmul := (mul_lt_mul_iff_right₀ hα).mpr hgt
    field_simp [hα.ne'] at hmul
    linarith
  have hber : (1 + 1 / ((n : ℝ) + 1)) ^ δ ≤ 1 + δ / ((n : ℝ) + 1) := by
    rw [one_div, div_eq_mul_inv]
    exact rpow_one_add_le (by positivity) hδ0.le hδ1
  have hfrac : (((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2) / (((n : ℝ) + 1 + z.re) ^ 2 + z.im ^ 2) ≤
      (((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2) / ((n : ℝ) + 1 + z.re) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hnz)
      (le_add_of_nonneg_right (sq_nonneg _))
  have hsq : (1 + 1 / ((n : ℝ) + 1)) ^ δ *
      ((((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2) / (((n : ℝ) + 1 + z.re) ^ 2 + z.im ^ 2)) ≤ 1 := by
    refine (mul_le_mul hber hfrac (by positivity) (by positivity)).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_div_assoc', show (1 + δ / ((n : ℝ) + 1)) * (((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2) =
        ((n : ℝ) + 1 + δ) * (((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2) / ((n : ℝ) + 1) by
      field_simp [hn_pos.ne'], div_div, div_le_one (mul_pos hn_pos (sq_pos_of_pos hnz))]
    have hpoly :
        ((n : ℝ) + 1) * ((n : ℝ) + 1 + z.re) ^ 2 -
          (((n : ℝ) + 1 + δ) * (((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2))
        = (2 * (z + h).re - δ) * ((n : ℝ) + 1) ^ 2 +
            ((z.re ^ 2 - h.re ^ 2 - h.im ^ 2 + 2 * δ * h.re) * ((n : ℝ) + 1) -
              δ * (h.re ^ 2 + h.im ^ 2)) := by
      simp only [Complex.add_re]
      ring
    have hz_nonneg : 0 ≤ z.re ^ 2 := sq_nonneg z.re
    have hh_sq_ub : h.re ^ 2 + h.im ^ 2 ≤ ‖h‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linarith
    have hh_ub : h.re ^ 2 + h.im ^ 2 ≤ Rh ^ 2 :=
      hh_sq_ub.trans (pow_le_pow_left₀ (norm_nonneg h) hh_norm 2)
    have h2δh_abs : |2 * δ * h.re| ≤ 2 * Rh := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hδ0]
      nlinarith only [hδ0, hδ1, hhr, abs_nonneg h.re]
    have h2Rh : 2 * Rh ≤ Rh ^ 2 + 1 := by nlinarith only [sq_nonneg (Rh - 1)]
    have h2δh : -C ≤ 2 * δ * h.re := by
      have := (abs_le.mp h2δh_abs).1
      dsimp [C]
      linarith [sq_nonneg Rz]
    have hc1 : -C ≤ z.re ^ 2 - h.re ^ 2 - h.im ^ 2 := by
      dsimp [C]
      linarith [hz_nonneg, hh_ub, sq_nonneg Rz]
    have hc2 : δ * (h.re ^ 2 + h.im ^ 2) ≤ C := by
      have : δ * (h.re ^ 2 + h.im ^ 2) ≤ 1 * Rh ^ 2 :=
        mul_le_mul hδ1 hh_ub (by positivity) zero_le_one
      dsimp [C]
      linarith [sq_nonneg Rz]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hmain : (4 * C + 4 * δ + 4 * α₀) * ((n : ℝ) + 1) ≤ α₀ * ((n : ℝ) + 1) ^ 2 := by
      nlinarith only [hnα, hn_pos]
    have hαδ : α₀ ≤ 2 * (z + h).re - δ := by
      have : δ ≤ α₀ / 2 := min_le_left _ _
      linarith
    have hterm1 : α₀ * ((n : ℝ) + 1) ^ 2 ≤ (2 * (z + h).re - δ) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hαδ (sq_nonneg _)
    have hterm2 : -2 * C * ((n : ℝ) + 1) ≤
        (z.re ^ 2 - h.re ^ 2 - h.im ^ 2 + 2 * δ * h.re) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    have hquad : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 + z.re) ^ 2 -
        (((n : ℝ) + 1 + δ) * (((n : ℝ) + 1 - h.re) ^ 2 + h.im ^ 2)) := by
      rw [hpoly]
      nlinarith only [hmain, hterm1, hterm2, hc2, hn1, hC, hδ0, hα]
    linarith
  have hsq_nn : 0 ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (δ / 2) *
      (‖h - ((n + 1 : ℕ) : ℂ)‖ / ‖z + ((n + 1 : ℕ) : ℂ)‖) := by positivity
  rw [← sq_le_one_iff₀ hsq_nn, mul_pow, div_pow, norm_sub_nat_add_one_sq, norm_add_nat_add_one_sq]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrpow : ((((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (δ / 2)) ^ 2 =
      (1 + 1 / ((n : ℝ) + 1)) ^ δ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
      show δ / 2 * ((2 : ℕ) : ℝ) = δ by norm_num,
      show ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) by
        field_simp [hn1.ne']; ring]
  rw [hrpow]
  exact hsq

private lemma seq_decay_bound_of_ratio {a : ℕ → ℂ} {z h : ℂ} {δ : ℝ} {N : ℕ}
    (hstep_eq : ∀ n : ℕ,
      ‖a (n + 1)‖ = ‖a n‖ * (((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (‖h - ((n + 1 : ℕ) : ℂ)‖ / ‖z + ((n + 1 : ℕ) : ℂ)‖)))
    (hstep_le : ∀ n : ℕ, N ≤ n →
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (δ / 2) *
        (‖h - ((n + 1 : ℕ) : ℂ)‖ / ‖z + ((n + 1 : ℕ) : ℂ)‖) ≤ 1)
    {n : ℕ} (hn : N ≤ n) :
    ‖a n‖ * ((n : ℝ) + 1) ^ (1 + δ / 2) ≤ ‖a N‖ * ((N : ℝ) + 1) ^ (1 + δ / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => simp
  | succ m ih =>
    let k := N + m
    have hk : N ≤ k := Nat.le_add_right N m
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hpow_rew :
        ((k : ℝ) + 2) ^ (1 + δ / 2) =
          ((k : ℝ) + 2) / ((k : ℝ) + 1) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (δ / 2) *
            ((k : ℝ) + 1) ^ (1 + δ / 2) := by
      rw [Real.rpow_add hk2, Real.rpow_add hk1, Real.rpow_one, Real.rpow_one,
        Real.div_rpow hk2.le hk1.le]
      field_simp [hk1.ne', (Real.rpow_pos_of_pos hk1 (δ / 2)).ne']
    have hstep : ‖a (k + 1)‖ * ((k : ℝ) + 2) ^ (1 + δ / 2) ≤
        ‖a k‖ * ((k : ℝ) + 1) ^ (1 + δ / 2) := by
      rw [hstep_eq k, hpow_rew]
      calc
        ‖a k‖ * (((k : ℝ) + 1) / ((k : ℝ) + 2) *
              (‖h - ((k + 1 : ℕ) : ℂ)‖ / ‖z + ((k + 1 : ℕ) : ℂ)‖)) *
            (((k : ℝ) + 2) / ((k : ℝ) + 1) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (δ / 2) *
              ((k : ℝ) + 1) ^ (1 + δ / 2))
          = ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (δ / 2) *
              (‖h - ((k + 1 : ℕ) : ℂ)‖ / ‖z + ((k + 1 : ℕ) : ℂ)‖)) *
              (‖a k‖ * ((k : ℝ) + 1) ^ (1 + δ / 2)) := by
            field_simp [hk1.ne', hk2.ne']
        _ ≤ 1 * (‖a k‖ * ((k : ℝ) + 1) ^ (1 + δ / 2)) :=
            mul_le_mul_of_nonneg_right (hstep_le k hk) (by positivity)
        _ = ‖a k‖ * ((k : ℝ) + 1) ^ (1 + δ / 2) := one_mul _
    have hstep' : ‖a (N + (m + 1))‖ * (((N + (m + 1) : ℕ) : ℝ) + 1) ^ (1 + δ / 2) ≤
        ‖a (N + m)‖ * (((N + m : ℕ) : ℝ) + 1) ^ (1 + δ / 2) := by
      convert hstep using 2; dsimp [k]; push_cast; ring_nf
    exact hstep'.trans (ih (Nat.le_add_right N m))

private lemma norm_norlundDigammaTerm_succ (z h : ℂ) (n : ℕ) :
    ‖norlundDigammaTerm z h (n + 1)‖ =
      ‖norlundDigammaTerm z h n‖ * (((n : ℝ) + 1) / ((n : ℝ) + 2) *
        (‖h - ((n + 1 : ℕ) : ℂ)‖ / ‖z + ((n + 1 : ℕ) : ℂ)‖)) := by
  rw [norlundDigammaTerm_succ, norm_mul, norm_mul, norm_neg, norm_div, norm_div]
  have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
  have h2 : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using Complex.norm_natCast (n + 2)
  rw [h1, h2]

private lemma norlundDigammaTerm_decay_bound {z h : ℂ} (hre : 0 < (z + h).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖norlundDigammaTerm z h n‖ * ((n : ℝ) + 1) ^ (1 + δ / 2) ≤
        ‖norlundDigammaTerm z h N‖ * ((N : ℝ) + 1) ^ (1 + δ / 2) := by
  obtain ⟨δ, hδ0, N, hN⟩ := ratio_norm_step_le_one_uniform hre (norm_nonneg z) (norm_nonneg h)
  exact ⟨δ, hδ0, N, fun n hn ↦ seq_decay_bound_of_ratio (norm_norlundDigammaTerm_succ z h)
    (hN z h le_rfl le_rfl le_rfl) hn⟩

/-- Absolute summability of Nörlund's inverse factorial series whenever `∀ k : ℕ, z + k ≠ 0` and
`0 < (z + h).re`. -/
theorem summable_norm_norlundDigammaTerm {z h : ℂ} (_hz : ∀ k : ℕ, z + k ≠ 0)
    (hre : 0 < (z + h).re) :
    Summable fun n : ℕ ↦ ‖norlundDigammaTerm z h n‖ := by
  obtain ⟨δ, hδ0, N, hbound⟩ := norlundDigammaTerm_decay_bound hre
  let C : ℝ := ‖norlundDigammaTerm z h N‖ * ((N : ℝ) + 1) ^ (1 + δ / 2)
  have hp : Summable fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ (1 + δ / 2) := by
    have hps := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ / 2)).comp_injective
      (add_left_injective 1)
    exact (hps.mul_left C).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  refine hp.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _), le_div_iff₀ (by positivity)]
  exact hbound n hn

/-- Uniform Weierstrass $M$-test bound for Nörlund's digamma series on compact balls:
for `z₀, h₀ : ℂ` and radii `r₁, r₂ ≥ 0` such that `w₁ ∉ -ℕ` for all `w₁ ∈ closedBall z₀ r₁` and
`0 < (w₁ + w₂).re` on `closedBall z₀ r₁ ×ˢ closedBall h₀ r₂`, there is a summable majorant
`u : ℕ → ℝ` dominating `‖norlundDigammaTerm w₁ w₂ n‖` uniformly on the product. -/
theorem exists_summable_bound_norlundDigammaTerm {z₀ h₀ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hz_reg : ∀ w₁ ∈ Metric.closedBall z₀ r₁, ∀ k : ℕ, w₁ + k ≠ 0)
    (hre_pos : ∀ w₁ ∈ Metric.closedBall z₀ r₁, ∀ w₂ ∈ Metric.closedBall h₀ r₂,
      0 < (w₁ + w₂).re) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n : ℕ, ∀ w₁ ∈ Metric.closedBall z₀ r₁, ∀ w₂ ∈ Metric.closedBall h₀ r₂,
        ‖norlundDigammaTerm w₁ w₂ n‖ ≤ u n := by
  let K : Set (ℂ × ℂ) := Metric.closedBall z₀ r₁ ×ˢ Metric.closedBall h₀ r₂
  have hK_cpt : IsCompact K := (isCompact_closedBall z₀ r₁).prod (isCompact_closedBall h₀ r₂)
  have hK_ne : K.Nonempty := ⟨⟨z₀, h₀⟩, Metric.mem_closedBall_self hr₁,
    Metric.mem_closedBall_self hr₂⟩
  have hcont_re : ContinuousOn (fun p : ℂ × ℂ ↦ (p.1 + p.2).re) K := by fun_prop
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hK_cpt.exists_isMinOn hK_ne hcont_re
  let α₀ : ℝ := (p₀.1 + p₀.2).re
  have hα : 0 < α₀ := hre_pos p₀.1 hp₀.1 p₀.2 hp₀.2
  let Rz : ℝ := ‖z₀‖ + r₁
  let Rh : ℝ := ‖h₀‖ + r₂
  have hRz : 0 ≤ Rz := by positivity
  have hRh : 0 ≤ Rh := by positivity
  obtain ⟨δ, hδ0, N, hN⟩ := ratio_norm_step_le_one_uniform hα hRz hRh
  have hbound_init (n : ℕ) : ∃ C : ℝ, ∀ p ∈ K, ‖norlundDigammaTerm p.1 p.2 n‖ ≤ C := by
    have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ norlundDigammaTerm p.1 p.2 n) K := by
      intro p hp
      refine ContinuousAt.continuousWithinAt ?_
      unfold norlundDigammaTerm
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
        (prod_range_add_ne_zero (hz_reg p.1 hp.1) (n + 1))
    exact hK_cpt.exists_bound_of_continuousOn hcont
  choose C_fn hC_fn using hbound_init
  let M : ℝ := max 1 ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ C_fn)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bound : ∀ n ≤ N, ∀ p ∈ K, ‖norlundDigammaTerm p.1 p.2 n‖ ≤ M := fun n hn p hp ↦
    (hC_fn n p hp).trans ((Finset.le_sup' C_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
      (le_max_right _ _))
  let C : ℝ := M * ((N : ℝ) + 1) ^ (1 + δ / 2)
  let u : ℕ → ℝ := fun n ↦ C / ((n : ℝ) + 1) ^ (1 + δ / 2)
  have hu : Summable u := by
    have hps := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + δ / 2)).comp_injective
      (add_left_injective 1)
    exact (hps.mul_left C).congr fun n ↦ by
      simp only [u, Function.comp_apply, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  refine ⟨u, hu, fun n w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hp : (w₁, w₂) ∈ K := ⟨hw₁, hw₂⟩
  rcases le_or_gt N n with hn | hn
  · have hre_w : α₀ ≤ (w₁ + w₂).re := hp₀_min hp
    have hw₁R : ‖w₁‖ ≤ Rz := by
      have hdw : ‖w₁ - z₀‖ ≤ r₁ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw₁
      have htri : ‖w₁‖ ≤ ‖w₁ - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w₁ - z₀) z₀
      linarith
    have hw₂R : ‖w₂‖ ≤ Rh := by
      have hdw : ‖w₂ - h₀‖ ≤ r₂ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw₂
      have htri : ‖w₂‖ ≤ ‖w₂ - h₀‖ + ‖h₀‖ := by simpa using norm_add_le (w₂ - h₀) h₀
      linarith
    have hdec := seq_decay_bound_of_ratio (norm_norlundDigammaTerm_succ w₁ w₂)
      (hN w₁ w₂ hre_w hw₁R hw₂R) hn
    have hK_le : ‖norlundDigammaTerm w₁ w₂ n‖ * ((n : ℝ) + 1) ^ (1 + δ / 2) ≤ C :=
      hdec.trans (mul_le_mul_of_nonneg_right (hM_bound N le_rfl (w₁, w₂) hp) (by positivity))
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ (1 + δ / 2))).mpr hK_le
  · have hpow_le : ((n : ℝ) + 1) ^ (1 + δ / 2) ≤ ((N : ℝ) + 1) ^ (1 + δ / 2) := by
      gcongr
    have hdiv_ge : 1 ≤ ((N : ℝ) + 1) ^ (1 + δ / 2) / ((n : ℝ) + 1) ^ (1 + δ / 2) := by
      rw [one_le_div (by positivity)]
      exact hpow_le
    calc
      ‖norlundDigammaTerm w₁ w₂ n‖ ≤ M := hM_bound n hn.le (w₁, w₂) hp
      _ ≤ M * (((N : ℝ) + 1) ^ (1 + δ / 2) / ((n : ℝ) + 1) ^ (1 + δ / 2)) :=
          le_mul_of_one_le_right hM_pos.le hdiv_ge
      _ = u n := by dsimp [u, C]; ring

private lemma norlundDigammaTerm_sub_shift {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (n : ℕ) :
    (z + h) * (norlundDigammaTerm z h n - norlundDigammaTerm (z + 1) h n) =
      (((n : ℂ) + 1) * norlundDigammaTerm z h n) -
        (((n : ℂ) + 2) * norlundDigammaTerm z h (n + 1)) := by
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hz_ne : z ≠ 0 := by simpa using hz 0
  have hzn_ne : z + ((n + 1 : ℕ) : ℂ) ≠ 0 := hz (n + 1)
  have hp_ne : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := prod_range_add_ne_zero hz (n + 1)
  have hsplit_h : ∏ j ∈ Finset.range (n + 2), (h - j) =
      (∏ j ∈ Finset.range (n + 1), (h - j)) * (h - ((n + 1 : ℕ) : ℂ)) :=
    Finset.prod_range_succ _ (n + 1)
  have hsplit_z : ∏ j ∈ Finset.range (n + 2), (z + j) =
      (∏ j ∈ Finset.range (n + 1), (z + j)) * (z + ((n + 1 : ℕ) : ℂ)) :=
    Finset.prod_range_succ _ (n + 1)
  have hprod_z1 : z * ∏ j ∈ Finset.range (n + 1), (z + 1 + j) =
      (∏ j ∈ Finset.range (n + 1), (z + j)) * (z + ((n + 1 : ℕ) : ℂ)) := by
    have h1 : ∏ j ∈ Finset.range (n + 1), (z + 1 + j) =
        ∏ j ∈ Finset.range (n + 1), (z + ((j + 1 : ℕ) : ℂ)) :=
      Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
    rw [h1, ← hsplit_z, Finset.prod_range_succ' (fun k : ℕ ↦ z + (k : ℂ)) (n + 1),
      Nat.cast_zero, add_zero, mul_comm]
  have hprod_z1' : ∏ j ∈ Finset.range (n + 1), (z + 1 + j) =
      (∏ j ∈ Finset.range (n + 1), (z + j)) * (z + ((n + 1 : ℕ) : ℂ)) / z := by
    rw [← hprod_z1, mul_div_cancel_left₀ _ hz_ne]
  have hn2_eq : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by push_cast; ring
  rw [norlundDigammaTerm_def z h n, norlundDigammaTerm_def (z + 1) h n,
    norlundDigammaTerm_def z h (n + 1), show n + 1 + 1 = n + 2 by omega,
    hsplit_h, hsplit_z, hprod_z1', hn2_eq, pow_succ]
  field_simp [hn1, hn2, hp_ne, hz_ne, hzn_ne]
  push_cast; ring

private lemma tendsto_mul_norlundDigammaTerm {z h : ℂ} (hre : 0 < (z + h).re) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) * norlundDigammaTerm z h n) atTop (𝓝 0) := by
  obtain ⟨δ, hδ0, N, hbound⟩ := norlundDigammaTerm_decay_bound hre
  let C : ℝ := ‖norlundDigammaTerm z h N‖ * ((N : ℝ) + 1) ^ (1 + δ / 2)
  have htend : Tendsto (fun n : ℕ ↦ ‖norlundDigammaTerm z h n‖ * ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) + 1) ^ (-(δ / 2))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 2)).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv := hbound n hn
    have hpow_eq : ((n : ℝ) + 1) ^ (1 + δ / 2) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (δ / 2) := by
      rw [Real.rpow_add hn1, Real.rpow_one]
    rw [hpow_eq, ← mul_assoc] at hdiv
    rw [Real.rpow_neg hn1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hdiv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine htend.congr fun n ↦ ?_
  rw [norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
    simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1), mul_comm]

private lemma tsum_norlund_sub_shift {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (hre : 0 < (z + h).re) :
    (∑' n : ℕ, norlundDigammaTerm z h n) - (∑' n : ℕ, norlundDigammaTerm (z + 1) h n) =
      1 / z - 1 / (z + h) := by
  have hz1 : ∀ k : ℕ, z + 1 + k ≠ 0 := fun k hk ↦
    hz (k + 1) (by push_cast; linear_combination hk)
  have hre1 : 0 < (z + 1 + h).re := by
    simp only [add_re, one_re] at hre ⊢
    linarith
  have hs0 := (summable_norm_norlundDigammaTerm hz hre).of_norm
  have hs1 := (summable_norm_norlundDigammaTerm hz1 hre1).of_norm
  have hzh : z + h ≠ 0 := fun heq ↦ by simp [heq] at hre
  have hz0 : z ≠ 0 := by simpa using hz 0
  let b : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1) * norlundDigammaTerm z h n
  have hb_lim : Tendsto b atTop (𝓝 0) := tendsto_mul_norlundDigammaTerm hre
  have hpart (N : ℕ) :
      (z + h) * ∑ n ∈ Finset.range N, (norlundDigammaTerm z h n - norlundDigammaTerm (z + 1) h n) =
        b 0 - b N := by
    rw [Finset.mul_sum]
    have hcongr : ∑ n ∈ Finset.range N,
          (z + h) * (norlundDigammaTerm z h n - norlundDigammaTerm (z + 1) h n) =
        ∑ n ∈ Finset.range N, (b n - b (n + 1)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [b]
      rw [@norlundDigammaTerm_sub_shift z h hz n]
      push_cast; ring
    rw [hcongr, Finset.sum_range_sub' b N]
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (norlundDigammaTerm z h n - norlundDigammaTerm (z + 1) h n)) atTop
      (𝓝 ((∑' n : ℕ, norlundDigammaTerm z h n) - ∑' n : ℕ, norlundDigammaTerm (z + 1) h n)) := by
    rw [← hs0.tsum_sub hs1]
    exact (hs0.sub hs1).hasSum.tendsto_sum_nat
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (b 0 - b N) / (z + h)) atTop (𝓝 (b 0 / (z + h))) := by
    simpa using (tendsto_const_nhds.sub hb_lim).div_const (z + h)
  have hsum_eq :
      (∑' n : ℕ, norlundDigammaTerm z h n) - ∑' n : ℕ, norlundDigammaTerm (z + 1) h n =
        b 0 / (z + h) := by
    refine tendsto_nhds_unique hlim_sum (hlim_rhs.congr fun N ↦ ?_)
    rw [← hpart N, mul_div_cancel_left₀ _ hzh]
  rw [hsum_eq]
  simp only [b, norlundDigammaTerm_def, Nat.cast_zero, zero_add, pow_zero, one_mul,
    Finset.range_one, Finset.prod_singleton, sub_zero, add_zero]
  field_simp [hz0, hzh]
  ring

private lemma tendsto_tsum_norlund_add_nat (z h : ℂ) :
    Tendsto (fun K : ℕ ↦ ∑' n : ℕ, norlundDigammaTerm (z + K) h n) atTop (𝓝 0) := by
  let M : ℕ := ⌈max 1 (2 - h.re)⌉₊ + 1
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ ⌈max 1 (2 - h.re)⌉₊ := Nat.le_ceil _ |>.trans' (le_max_left _ _)
    dsimp [M]; push_cast; linarith
  have hM_re : 2 - h.re ≤ M := by
    have : 2 - h.re ≤ ⌈max 1 (2 - h.re)⌉₊ := Nat.le_ceil _ |>.trans' (le_max_right _ _)
    dsimp [M]; push_cast; linarith
  have hM_reg : ∀ k : ℕ, (M : ℂ) + k ≠ 0 := fun k hk ↦ by
    have hr := congrArg Complex.re hk
    simp only [add_re, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_hre : 0 < ((M : ℂ) + h).re := by
    simp only [add_re, natCast_re]
    linarith
  have hS_M : Summable fun n : ℕ ↦ ‖norlundDigammaTerm (M : ℂ) h n‖ :=
    summable_norm_norlundDigammaTerm hM_reg hM_hre
  let C_M : ℝ := ∑' n : ℕ, ‖norlundDigammaTerm (M : ℂ) h n‖
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (‖z‖ + M + 1) (-z.re + M + 1))
  have hbound : ∀ K : ℕ, K₀ ≤ K →
      ‖∑' n : ℕ, norlundDigammaTerm (z + K) h n‖ ≤
        ((M : ℝ) / ‖z + K‖) * C_M := by
    intro K hK
    have hKR : (K₀ : ℝ) ≤ K := Nat.cast_le.mpr hK
    have hzK_pos : (M : ℝ) < (z + K).re := by
      simp only [add_re, natCast_re]
      have hgt : -z.re + M + 1 < K := ((le_max_right _ _).trans_lt hK₀).trans_le hKR
      linarith
    have hzK_reg : ∀ k : ℕ, (z + K) + k ≠ 0 := fun k hk ↦ by
      have hr := congrArg Complex.re hk
      simp only [add_re, natCast_re, zero_re] at hr
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      simp only [add_re, natCast_re] at hzK_pos
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hzk_hre : 0 < ((z + K) + h).re := by
      simp only [add_re] at hzK_pos ⊢
      linarith
    have hs_K := summable_norm_norlundDigammaTerm hzK_reg hzk_hre
    refine (norm_tsum_le_tsum_norm hs_K).trans ?_
    rw [← hS_M.tsum_mul_left]
    refine hs_K.tsum_le_tsum (fun n ↦ ?_) (hS_M.mul_left _)
    simp only [norlundDigammaTerm_def, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Finset.prod_range_succ']
    have hden_pos : (0 : ℝ) < ‖(n : ℂ) + 1‖ := by
      rw [show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)]
      positivity
    have hprod_le :
        ∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖ ≤
          ∏ j ∈ Finset.range n, ‖z + K + (j + 1 : ℕ)‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      have hre_M : ‖(M : ℂ) + (j + 1 : ℕ)‖ = (M : ℝ) + (j + 1 : ℕ) := by
        rw [← Nat.cast_add, Complex.norm_natCast]; push_cast; ring
      rw [hre_M]
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [add_re, natCast_re] at hzK_pos ⊢
      push_cast; linarith
    have hzK_ne : z + K ≠ 0 := by simpa using hzK_reg 0
    have hMnorm : ‖(M : ℂ)‖ = M := Complex.norm_natCast M
    have hpM_pos : 0 < ∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖ :=
      Finset.prod_pos fun j _ ↦ norm_pos_iff.mpr (by
        have h1 := hM_reg (j + 1)
        push_cast at h1 ⊢
        exact h1)
    simp only [Nat.cast_zero, add_zero, norm_prod]
    rw [hMnorm]
    have hinv : ((∏ j ∈ Finset.range n, ‖z + K + (j + 1 : ℕ)‖) * ‖z + K‖)⁻¹ ≤
        ((M : ℝ) / ‖z + K‖) *
          ((∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖) * (M : ℝ))⁻¹ := by
      have heq_rhs : ((M : ℝ) / ‖z + K‖) *
            ((∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖) * (M : ℝ))⁻¹ =
          ((∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖) * ‖z + K‖)⁻¹ := by
        have hM_ne : (M : ℝ) ≠ 0 := by positivity
        have hzK_norm_ne : ‖z + K‖ ≠ 0 := (norm_pos_iff.mpr hzK_ne).ne'
        field_simp [hM_ne, hzK_norm_ne]
      rw [heq_rhs]
      exact inv_anti₀ (mul_pos hpM_pos (norm_pos_iff.mpr hzK_ne))
        (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
    calc
      (∏ j ∈ Finset.range n, ‖h - (j + 1 : ℕ)‖) * ‖h - 0‖ /
            (‖(n : ℂ) + 1‖ * ((∏ j ∈ Finset.range n, ‖z + K + (j + 1 : ℕ)‖) * ‖z + K‖))
        = (∏ j ∈ Finset.range n, ‖h - (j + 1 : ℕ)‖) * ‖h - 0‖ / ‖(n : ℂ) + 1‖ *
            ((∏ j ∈ Finset.range n, ‖z + K + (j + 1 : ℕ)‖) * ‖z + K‖)⁻¹ := by ring
      _ ≤ (∏ j ∈ Finset.range n, ‖h - (j + 1 : ℕ)‖) * ‖h - 0‖ / ‖(n : ℂ) + 1‖ *
            (((M : ℝ) / ‖z + K‖) *
              ((∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖) * (M : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (M : ℝ) / ‖z + K‖ *
            ((∏ j ∈ Finset.range n, ‖h - (j + 1 : ℕ)‖) * ‖h - 0‖ /
              (‖(n : ℂ) + 1‖ * ((∏ j ∈ Finset.range n, ‖(M : ℂ) + (j + 1 : ℕ)‖) * (M : ℝ)))) := by
          ring
  have hnorm_lim : Tendsto (fun K : ℕ ↦ ((M : ℝ) / ‖z + K‖) * C_M) atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℕ ↦ (‖z + K‖)⁻¹) atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      apply tendsto_atTop_mono (fun K ↦ ?_)
        (tendsto_atTop_add_const_right atTop (-‖z‖) tendsto_natCast_atTop_atTop)
      simpa [add_comm, Complex.norm_natCast, sub_eq_add_neg] using norm_sub_le_norm_add (K : ℂ) z
    simpa [div_eq_mul_inv] using (hinv.const_mul (M : ℝ)).mul_const C_M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop K₀] with K hK
  exact hbound K hK

/-- **Nörlund's inverse factorial series for digamma differences** (Hille 1927):
for all `z, h : ℂ` with `∀ k : ℕ, z + k ≠ 0` and `0 < (z + h).re`,
`ψ(z + h) - ψ(z) = ∑_{n=0}^∞ (-1)^n h(h - 1)···(h - n) / ((n + 1) z(z + 1)···(z + n))`. -/
theorem hasSum_norlundDigamma {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0) (hre : 0 < (z + h).re) :
    HasSum (norlundDigammaTerm z h) (digamma (z + h) - digamma z) := by
  have hs := (summable_norm_norlundDigammaTerm hz hre).of_norm
  suffices hts : ∑' n : ℕ, norlundDigammaTerm z h n = digamma (z + h) - digamma z by
    exact hts ▸ hs.hasSum
  have hstep (K : ℕ) :
      ∑' n : ℕ, norlundDigammaTerm z h n =
        (∑ k ∈ Finset.range K, (1 / (z + k) - 1 / (z + h + k))) +
          ∑' n : ℕ, norlundDigammaTerm (z + K) h n := by
    induction K with
    | zero => simp
    | succ K ih =>
      have hzK : ∀ j : ℕ, (z + K) + j ≠ 0 := fun j hj ↦
        hz (K + j) (by push_cast; linear_combination hj)
      have hreK : 0 < ((z + K) + h).re := by
        simp only [add_re, natCast_re] at hre ⊢
        linarith [Nat.cast_nonneg (α := ℝ) K]
      have hshift := tsum_norlund_sub_shift hzK hreK
      rw [Nat.cast_succ, ← add_assoc, Finset.sum_range_succ]
      have halg : 1 / (z + K) - 1 / (z + K + h) = 1 / (z + K) - 1 / (z + h + K) := by ring
      linear_combination ih + hshift - halg
  have hgauss_z : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (z + k))
      (digamma z + Real.eulerMascheroniConstant) := by
    have h1 : ∀ k : ℕ, z ≠ -(k : ℂ) := fun k hk ↦ hz k (by linear_combination hk)
    rw [digamma_eq_gaussSeries h1, add_comm (-Real.eulerMascheroniConstant : ℂ),
      neg_add_cancel_right]
    exact (summable_gaussSeries z).hasSum
  have hgauss_zh : HasSum (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) - 1 / (z + h + k))
      (digamma (z + h) + Real.eulerMascheroniConstant) := by
    have h1 : ∀ k : ℕ, z + h ≠ -(k : ℂ) := fun k hk ↦ by
      have hr := congrArg Complex.re hk
      simp only [neg_re, natCast_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [digamma_eq_gaussSeries h1, add_comm (-Real.eulerMascheroniConstant : ℂ),
      neg_add_cancel_right]
    exact (summable_gaussSeries (z + h)).hasSum
  have hdiff_sum : HasSum (fun k : ℕ ↦ 1 / (z + k) - 1 / (z + h + k))
      (digamma (z + h) - digamma z) := by
    have hs_sub := hgauss_zh.sub hgauss_z
    rw [show (digamma (z + h) + Real.eulerMascheroniConstant) -
        (digamma z + Real.eulerMascheroniConstant) = digamma (z + h) - digamma z by ring] at hs_sub
    exact hs_sub.congr_fun fun k ↦ by ring
  have hlim_rhs : Tendsto (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, (1 / (z + k) - 1 / (z + h + k))) +
          ∑' n : ℕ, norlundDigammaTerm (z + K) h n) atTop
      (𝓝 (digamma (z + h) - digamma z + 0)) :=
    hdiff_sum.tendsto_sum_nat.add (tendsto_tsum_norlund_add_nat z h)
  rw [add_zero] at hlim_rhs
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hstep) hlim_rhs

/-- `tsum` form of Nörlund's inverse factorial series for `ψ(z + h) - ψ(z)`. -/
theorem digamma_add_sub_digamma_eq_tsum {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0)
    (hre : 0 < (z + h).re) :
    digamma (z + h) - digamma z = ∑' n : ℕ, norlundDigammaTerm z h n :=
  (hasSum_norlundDigamma hz hre).tsum_eq.symm

/-- Gamma-ratio harmonic form of Nörlund's identity: for `z, h : ℂ` with `∀ k : ℕ, z + k ≠ 0`,
`0 < (z + h).re`, and `∀ k : ℕ, h ≠ (k : ℂ)`,
`H_{z + h - 1} - H_{z - 1} = -(Γ(z) / Γ(-h)) * ∑' n, Γ(n + 1 - h) / ((n + 1) * Γ(n + 1 + z))`.
-/
theorem analyticHarmonic_add_sub_analyticHarmonic_eq_tsum {z h : ℂ} (hz : ∀ k : ℕ, z + k ≠ 0)
    (hre : 0 < (z + h).re) (hh : ∀ k : ℕ, h ≠ (k : ℂ)) :
    analyticHarmonic (z + h - 1) - analyticHarmonic (z - 1) =
      -(Gamma z / Gamma (-h)) *
        ∑' n : ℕ, Gamma (n + 1 - h) / (((n : ℂ) + 1) * Gamma (n + 1 + z)) := by
  rw [analyticHarmonic_def, analyticHarmonic_def, show z + h - 1 + 1 = z + h by ring,
    show z - 1 + 1 = z by ring]
  have hneg_h : ∀ k : ℕ, -h + k ≠ 0 := fun k hk ↦ hh k (by linear_combination -hk)
  have hΓ_h : Gamma (-h) ≠ 0 := Gamma_ne_zero fun k hk ↦ hh k (by linear_combination -hk)
  have hΓ_z : Gamma z ≠ 0 := Gamma_ne_zero fun k hk ↦ hz k (by linear_combination hk)
  have heq : digamma (z + h) - digamma z = ∑' n : ℕ, norlundDigammaTerm z h n :=
    digamma_add_sub_digamma_eq_tsum hz hre
  rw [add_sub_add_right_eq_sub, heq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hnum : Gamma (n + 1 - h) = (∏ j ∈ Finset.range (n + 1), (-h + j)) * Gamma (-h) := by
    rw [show (n : ℂ) + 1 - h = -h + ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    exact Gamma_add_nat_eq_prod_mul_Gamma hneg_h (n + 1)
  have hden : Gamma (n + 1 + z) = (∏ j ∈ Finset.range (n + 1), (z + j)) * Gamma z := by
    rw [show (n : ℂ) + 1 + z = z + ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    exact Gamma_add_nat_eq_prod_mul_Gamma hz (n + 1)
  have hprod_h : ∏ j ∈ Finset.range (n + 1), (-h + j) =
      (-1 : ℂ) ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (h - j) := by
    have heq_f : ∀ j : ℕ, -h + (j : ℂ) = (-1 : ℂ) * (h - j) := fun j ↦ by ring
    simp_rw [heq_f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hprod_z_ne : ∏ j ∈ Finset.range (n + 1), (z + j) ≠ 0 := prod_range_add_ne_zero hz (n + 1)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [norlundDigammaTerm_def, hnum, hden, hprod_h, pow_succ]
  field_simp [hΓ_h, hΓ_z, hprod_z_ne, hn1]

end Complex
