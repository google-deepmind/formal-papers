module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Contour.Residue.Quotient

/-!
# Nørlund–Rice Integrals, Rice Kernel Calculus, and Meromorphic Residue Push

This module develops the Nørlund–Rice contour-integral representation for alternating binomial
differences and its asymptotic residue-push calculus on `TauCeti.Contour.Cycle` and
`TauCeti.Contour.residue`:

1. **The Rice kernel (`Complex.riceKernel`)**: definition
   `N! / ∏ j ∈ Finset.range (N + 1), (s - j)`, base and recurrence identities, and Euler's
   Gamma-function representation off `ℕ`.
2. **Partial fractions and integer-pole residues**: partial-fraction decomposition of
   `(-1) ^ (N + 1) * Complex.riceKernel N s` and evaluation of its residues at `m ≤ N` against
   analytic functions.
3. **Regular part and Laurent jet at `s = 0` (`Complex.riceRegularZero`)**: alternating binomial
   harmonic identity, analyticity and 1-jet at `0`, and explicit simple-pole and double-pole
   residue formulas at `0` against a simple-zero denominator `Q`.
4. **Nørlund–Rice contour integral formula**: cycle-level integral representation of alternating
   binomial sums over `Finset.Icc n₀ N` together with contour existence on open domains containing
   `[n₀, N]`.
5. **Global residue-push formula**: evaluation of Nørlund–Rice sums for meromorphic integrands
   decaying as `O(‖s‖ ^ (-2))` at infinity by pushing the contour to large circles, with
   concrete witnesses.

## Main declarations

- `Complex.riceKernel`, `Complex.riceKernel_def`, `Complex.riceKernel_zero`,
  `Complex.riceKernel_succ`, `Complex.riceKernel_eq_gamma_ratio`.
- `Complex.neg_one_pow_mul_riceKernel_eq_sum`, `Complex.residue_neg_one_pow_mul_riceKernel_mul`,
  `Complex.residue_neg_one_pow_mul_riceKernel`.
- `Complex.riceRegularZero`, `Complex.riceRegularZero_def`, `Complex.riceRegularZero_zero_left`,
  `Complex.neg_one_pow_mul_riceKernel_eq_neg_inv_add_riceRegularZero`,
  `Real.sum_Icc_neg_one_pow_choose_div_eq_harmonic`,
  `Complex.sum_Icc_neg_one_pow_choose_div_eq_harmonic`, `Complex.analyticAt_riceRegularZero`,
  `Complex.riceRegularZero_zero`, `Complex.deriv_riceRegularZero_zero`,
  `Complex.neg_residue_riceKernel_mul_inv`, `Complex.neg_residue_riceKernel_mul_sq_inv`,
  `Complex.neg_residue_riceKernel_mul_sq_inv_sub_mul_sq`.
- `Complex.sum_Icc_choose_mul_eq_norlundRice_integral`, `Complex.exists_cycle_norlundRice`,
  `Complex.exists_cycle_norlundRice_of_halfLine`,
  `Complex.exists_cycle_norlundRice_sum_eq_integral`,
  `Complex.exists_cycle_norlundRice_sum_eq_integral_of_halfLine`.
- `Complex.sum_Icc_choose_mul_eq_neg_sum_residue`,
  `Complex.sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one`,
  `Complex.sum_Icc_one_choose_mul_one_eq_one`, `Complex.sum_Icc_zero_choose_mul_one_eq_zero`,
  `Complex.sum_Icc_zero_choose_mul_one_order_zero`,
  `Complex.sum_Icc_zero_choose_mul_inv_add_one`, `Complex.sum_Icc_one_choose_mul_inv_add_one`.

## References

* Aristides V. Doumas, S. Spektor, *Two Multi--Draw Coupon Collector models with different
  retention rules*, arXiv:2607.01463 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### 1. The Rice Kernel and Euler Gamma Representation -/

/-- The Nørlund–Rice kernel of order `N`, defined by
`N! / ∏ j ∈ Finset.range (N + 1), (s - j)`. -/
def riceKernel (N : ℕ) (s : ℂ) : ℂ :=
  (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))

/-- Definitional unfolding of `Complex.riceKernel`. -/
theorem riceKernel_def (N : ℕ) (s : ℂ) :
    riceKernel N s = (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ)) :=
  rfl

/-- At order `N = 0`, the Rice kernel simplifies to `s⁻¹`. -/
@[simp, grind =]
theorem riceKernel_zero (s : ℂ) : riceKernel 0 s = s⁻¹ := by
  simp [riceKernel_def]

/-- Recurrence relation for the Rice kernel in `N`. -/
theorem riceKernel_succ (N : ℕ) (s : ℂ) :
    riceKernel (N + 1) s = ((N : ℂ) + 1) / (s - ((N : ℂ) + 1)) * riceKernel N s := by
  rw [riceKernel_def, riceKernel_def, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma gamma_sub_nat_ne_zero (N : ℕ) {s : ℂ} (hs : ∀ k : ℕ, s ≠ (k : ℂ)) :
    Complex.Gamma ((N : ℂ) + 1 - s) ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm ↦ ?_
  have h1 : s = ((N + 1 + m : ℕ) : ℂ) := by
    push_cast
    linear_combination -hm
  exact hs (N + 1 + m) h1

/-- Euler Gamma ratio representation of `Complex.riceKernel N s` away from `ℕ`. -/
theorem riceKernel_eq_gamma_ratio (N : ℕ) {s : ℂ} (hs : ∀ k : ℕ, s ≠ (k : ℂ)) :
    riceKernel N s =
      (-1 : ℂ) ^ (N + 1) * (N.factorial : ℂ) * Complex.Gamma (-s) /
        Complex.Gamma ((N : ℂ) + 1 - s) := by
  induction N with
  | zero =>
    have hs0 : s ≠ 0 := by simpa using hs 0
    have hns0 : -s ≠ 0 := neg_ne_zero.mpr hs0
    have hgn : Complex.Gamma (-s) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
      exact hs m (by linear_combination -hm)
    have hrec : Complex.Gamma ((0 : ℂ) + 1 - s) = (-s) * Complex.Gamma (-s) := by
      have h := Complex.Gamma_add_one (-s) hns0
      rwa [show -s + 1 = (0 : ℂ) + 1 - s by ring] at h
    rw [riceKernel_zero, Nat.cast_zero, hrec]
    simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one]
    field_simp [hs0, hgn]
  | succ N ih =>
    have hsN : s ≠ ((N + 1 : ℕ) : ℂ) := hs (N + 1)
    have hsub_ne : (N : ℂ) + 1 - s ≠ 0 := by
      intro h
      exact hsN (by push_cast; linear_combination -h)
    have hden_ne : s - ((N : ℂ) + 1) ≠ 0 := fun h ↦ hsub_ne (by linear_combination -h)
    have hgN : Complex.Gamma ((N : ℂ) + 1 - s) ≠ 0 := gamma_sub_nat_ne_zero N hs
    have hrec : Complex.Gamma (((N + 1 : ℕ) : ℂ) + 1 - s) =
        ((N : ℂ) + 1 - s) * Complex.Gamma ((N : ℂ) + 1 - s) := by
      have h := Complex.Gamma_add_one ((N : ℂ) + 1 - s) hsub_ne
      rwa [show (N : ℂ) + 1 - s + 1 = ((N + 1 : ℕ) : ℂ) + 1 - s by push_cast; ring] at h
    rw [riceKernel_succ, ih, hrec, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp [hden_ne, hsub_ne, hgN]
    ring

/-! ### 2. Partial Fractions and Integer-Pole Residues -/

private lemma alternating_sum_choose_range (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (-1 : ℂ) ^ m * ((N + 1).choose m : ℂ) = (-1 : ℂ) ^ (N + 2) := by
  have h0 : (∑ m ∈ Finset.range (N + 2), (-1 : ℂ) ^ m * ((N + 1).choose m : ℂ)) = 0 := by
    have hz : ((-1 : ℂ) + 1) ^ (N + 1) = 0 := by simp
    rw [add_pow, show N + 1 + 1 = N + 2 from rfl] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at h0
  have h1 : (-1 : ℂ) ^ (N + 2) = -((-1 : ℂ) ^ (N + 1)) := by rw [pow_succ]; ring
  rw [h1]
  exact eq_neg_of_add_eq_zero_left h0

/-- Partial-fraction expansion of `(-1) ^ (N + 1) * Complex.riceKernel N s` away from
`{0, ..., N}`. -/
theorem neg_one_pow_mul_riceKernel_eq_sum (N : ℕ) {s : ℂ} (hs : ∀ j ≤ N, s ≠ (j : ℂ)) :
    (-1 : ℂ) ^ (N + 1) * riceKernel N s =
      ∑ m ∈ Finset.range (N + 1), (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) / (s - (m : ℂ)) := by
  induction N with
  | zero =>
    simp [riceKernel_zero, div_eq_mul_inv]
  | succ N ih =>
    have hs' : ∀ j ≤ N, s ≠ (j : ℂ) := fun j hj ↦ hs j (Nat.le_succ_of_le hj)
    have hsN1 : s ≠ ((N + 1 : ℕ) : ℂ) := hs (N + 1) le_rfl
    have hsN1' : s - ((N : ℂ) + 1) ≠ 0 := by
      intro h
      exact hsN1 (by push_cast; linear_combination h)
    have hsplit : (-1 : ℂ) ^ (N + 2) * riceKernel (N + 1) s =
        (-((N : ℂ) + 1) / (s - ((N : ℂ) + 1))) * ((-1 : ℂ) ^ (N + 1) * riceKernel N s) := by
      rw [riceKernel_succ, pow_succ]
      ring
    rw [hsplit, ih hs', Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.range (N + 1),
        (-((N : ℂ) + 1) / (s - ((N : ℂ) + 1))) *
            ((-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) / (s - (m : ℂ))) =
          (-1 : ℂ) ^ (m + 1) * ((N + 1).choose m : ℂ) / (s - (m : ℂ)) +
            (-1 : ℂ) ^ m * ((N + 1).choose m : ℂ) / (s - ((N : ℂ) + 1)) := by
      intro m hm
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_ne : s - (m : ℂ) ≠ 0 := sub_ne_zero.mpr (hs' m hm_le)
      have hcho : (N.choose m : ℂ) * ((N : ℂ) + 1) =
          ((N + 1).choose m : ℂ) * ((N : ℂ) + 1 - (m : ℂ)) := by
        have hnat := Nat.choose_mul_succ_eq N m
        have hcast := congrArg (Nat.cast (R := ℂ)) hnat
        push_cast [Nat.cast_sub (Nat.le_succ_of_le hm_le)] at hcast
        exact hcast
      have hneg : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
      rw [div_add_div _ _ hm_ne hsN1', div_mul_div_comm,
        mul_comm (s - ((N : ℂ) + 1)) (s - (m : ℂ))]
      congr 1
      calc -((N : ℂ) + 1) * ((-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ))
          = -((-1 : ℂ) ^ (m + 1) * ((N.choose m : ℂ) * ((N : ℂ) + 1))) := by ring
        _ = -((-1 : ℂ) ^ (m + 1) * (((N + 1).choose m : ℂ) * ((N : ℂ) + 1 - (m : ℂ)))) := by
            rw [hcho]
        _ = (-1 : ℂ) ^ (m + 1) * ((N + 1).choose m : ℂ) * (s - ((N : ℂ) + 1)) +
              (s - (m : ℂ)) * ((-1 : ℂ) ^ m * ((N + 1).choose m : ℂ)) := by
            rw [hneg]
            ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_div,
      alternating_sum_choose_range N, Finset.sum_range_succ (n := N + 1), Nat.choose_self,
      Nat.cast_one, mul_one, show N + 1 + 1 = N + 2 from rfl]
    push_cast
    rfl

private lemma eventually_ne_natCast_of_le (N m : ℕ) :
    ∀ᶠ s in 𝓝[≠] (m : ℂ), ∀ j ≤ N, s ≠ (j : ℂ) := by
  have hmem : Metric.ball (m : ℂ) 1 \ {(m : ℂ)} ∈ 𝓝[≠] (m : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (m : ℂ) one_pos) _
  filter_upwards [hmem] with s ⟨hs_ball, hs_ne⟩ j _ heq
  rw [Metric.mem_ball, dist_eq_norm, heq] at hs_ball
  have hnorm : |((j : ℝ) - (m : ℝ))| < 1 := by
    simpa [← ofReal_natCast, ← ofReal_sub, Complex.norm_real] using hs_ball
  have hjm : j = m := by
    rcases lt_trichotomy j m with h | h | h
    · have : (1 : ℝ) ≤ (m : ℝ) - (j : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ (m : ℤ) - (j : ℤ))
      linarith [(abs_lt.mp hnorm).1]
    · exact h
    · have : (1 : ℝ) ≤ (j : ℝ) - (m : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ (j : ℤ) - (m : ℤ))
      linarith [(abs_lt.mp hnorm).2]
  exact hs_ne (heq.trans (congrArg Nat.cast hjm))

/-- Residue of `(-1) ^ (N + 1) * Complex.riceKernel N s * φ s` at any integer `m ≤ N` when `φ`
is analytic at `m`. -/
theorem residue_neg_one_pow_mul_riceKernel_mul {N m : ℕ} (hm : m ≤ N) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ (m : ℂ)) :
    TauCeti.Contour.residue (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s) (m : ℂ) =
      (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) * φ (m : ℂ) := by
  classical
  let g : ℂ → ℂ := fun s ↦
    ∑ j ∈ (Finset.range (N + 1)).erase m,
      (-1 : ℂ) ^ (j + 1) * (N.choose j : ℂ) * φ s / (s - (j : ℂ))
  have hg_an : AnalyticAt ℂ g (m : ℂ) := by
    refine Finset.analyticAt_fun_sum _ fun j hj ↦ ?_
    have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
    have hsub : (m : ℂ) - (j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hjm.symm)
    exact ((analyticAt_const.mul hφ).div (analyticAt_id.sub analyticAt_const) hsub)
  let hlead : ℂ → ℂ := fun s ↦
    ((-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) * φ s) / (s - (m : ℂ)) ^ (0 + 1)
  have hlead_mero : MeromorphicAt hlead (m : ℂ) := by
    have h1 : MeromorphicAt (fun s ↦ (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) * φ s) (m : ℂ) :=
      (analyticAt_const.mul hφ).meromorphicAt
    have h2 : MeromorphicAt (fun s : ℂ ↦ (s - (m : ℂ)) ^ (0 + 1)) (m : ℂ) := by fun_prop
    exact h1.div h2
  have hev : (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s) =ᶠ[𝓝[≠] (m : ℂ)]
      hlead + g := by
    filter_upwards [eventually_ne_natCast_of_le N m] with s hs
    rw [neg_one_pow_mul_riceKernel_eq_sum N hs, Finset.sum_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
    simp only [Pi.add_apply, hlead, g, zero_add, pow_one, div_mul_eq_mul_div]
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    TauCeti.Contour.residue_add
      (hlead_mero.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
      (hg_an.meromorphicAt.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt),
    TauCeti.Contour.residue_eq_zero_of_analyticAt hg_an, add_zero]
  have hres := TauCeti.Contour.residue_div_sub_pow_of_analyticAt
    (g := fun s ↦ (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) * φ s)
    (analyticAt_const.mul hφ) 0
  simpa [hlead] using hres

/-- Residue of `(-1) ^ (N + 1) * Complex.riceKernel N s` at any integer `m ≤ N`. -/
theorem residue_neg_one_pow_mul_riceKernel {N m : ℕ} (hm : m ≤ N) :
    TauCeti.Contour.residue (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s) (m : ℂ) =
      (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) := by
  simpa using residue_neg_one_pow_mul_riceKernel_mul hm (φ := fun _ ↦ (1 : ℂ)) analyticAt_const

/-! ### 3. Regular Part and Laurent Jet at `s = 0` -/

/-- Regular part at `s = 0` of `(-1) ^ (N + 1) * Complex.riceKernel N s`, obtained by removing
the `m = 0` simple pole `-1 / s`. -/
def riceRegularZero (N : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) / (s - (m : ℂ))

/-- Definitional unfolding of `Complex.riceRegularZero`. -/
theorem riceRegularZero_def (N : ℕ) (s : ℂ) :
    riceRegularZero N s =
      ∑ m ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) / (s - (m : ℂ)) :=
  rfl

/-- At order `N = 0`, the regular part `Complex.riceRegularZero 0` vanishes identically. -/
@[simp, grind =]
theorem riceRegularZero_zero_left (s : ℂ) : riceRegularZero 0 s = 0 := by
  simp [riceRegularZero_def]

/-- Pole-regular decomposition of `(-1) ^ (N + 1) * Complex.riceKernel N s` around `s = 0`. -/
theorem neg_one_pow_mul_riceKernel_eq_neg_inv_add_riceRegularZero (N : ℕ) {s : ℂ} (hs0 : s ≠ 0)
    (hs : ∀ j ∈ Finset.Icc 1 N, s ≠ (j : ℂ)) :
    (-1 : ℂ) ^ (N + 1) * riceKernel N s = -1 / s + riceRegularZero N s := by
  have hs' : ∀ j ≤ N, s ≠ (j : ℂ) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using hs0
    · exact hs j (Finset.mem_Icc.mpr ⟨hjpos, hj⟩)
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [neg_one_pow_mul_riceKernel_eq_sum N hs', Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ N), zero_add, hIco, riceRegularZero_def]
  simp

private lemma sum_Icc_neg_one_pow_choose_real (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (N + 1), (-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ) = 1 := by
  have h0 : (∑ m ∈ Finset.range (N + 2), (-1 : ℝ) ^ m * ((N + 1).choose m : ℝ)) = 0 := by
    have hz : ((-1 : ℝ) + 1) ^ (N + 1) = 0 := by simp
    rw [add_pow, show N + 1 + 1 = N + 2 from rfl] at hz
    rw [← hz]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  have hIco : Finset.Ico 1 (N + 2) = Finset.Icc 1 (N + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ (N + 1)),
    zero_add, hIco] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  have hsum : (∑ m ∈ Finset.Icc 1 (N + 1), (-1 : ℝ) ^ m * ((N + 1).choose m : ℝ)) = -1 :=
    eq_neg_of_add_eq_zero_right h0
  calc ∑ m ∈ Finset.Icc 1 (N + 1), (-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ)
      = ∑ m ∈ Finset.Icc 1 (N + 1), -((-1 : ℝ) ^ m * ((N + 1).choose m : ℝ)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [pow_succ]; ring
    _ = -∑ m ∈ Finset.Icc 1 (N + 1), (-1 : ℝ) ^ m * ((N + 1).choose m : ℝ) :=
        Finset.sum_neg_distrib (f := fun m ↦ (-1 : ℝ) ^ m * ((N + 1).choose m : ℝ))
    _ = 1 := by rw [hsum, neg_neg]

end Complex

namespace Real

/-- Alternating binomial harmonic identity over `ℝ`:
`∑ m ∈ Finset.Icc 1 N, (-1) ^ (m + 1) * (N.choose m) / m = harmonic N`. -/
theorem sum_Icc_neg_one_pow_choose_div_eq_harmonic (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) / (m : ℝ) =
      (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev : (harmonic N : ℝ) =
        ∑ m ∈ Finset.Icc 1 (N + 1), (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) / (m : ℝ) := by
      rw [← ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Nat.choose_succ_self,
        Nat.cast_zero, mul_zero, zero_div, add_zero]
    have hdiff :
        (∑ m ∈ Finset.Icc 1 (N + 1), (-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ) / (m : ℝ)) -
          (harmonic N : ℝ) = ((N : ℝ) + 1)⁻¹ := by
      rw [hprev, ← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.Icc 1 (N + 1),
          (-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ) / (m : ℝ) -
            (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) / (m : ℝ) =
          ((N : ℝ) + 1)⁻¹ * ((-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ)) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
        have hpas : ((N + 1).choose m : ℝ) - (N.choose m : ℝ) = (N.choose (m - 1) : ℝ) := by
          have hnat := Nat.choose_succ_left N m hm1
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast at hcast
          linarith
        have habs : ((N : ℝ) + 1) * (N.choose (m - 1) : ℝ) =
            ((N + 1).choose m : ℝ) * (m : ℝ) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
          have hnat := Nat.add_one_mul_choose_eq N k
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          simpa [Nat.add_sub_cancel] using hcast
        calc (-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ) / (m : ℝ) -
              (-1 : ℝ) ^ (m + 1) * (N.choose m : ℝ) / (m : ℝ)
            = (-1 : ℝ) ^ (m + 1) * (((N + 1).choose m : ℝ) - (N.choose m : ℝ)) / (m : ℝ) := by
              ring
          _ = (-1 : ℝ) ^ (m + 1) * (N.choose (m - 1) : ℝ) / (m : ℝ) := by rw [hpas]
          _ = (-1 : ℝ) ^ (m + 1) * ((((N : ℝ) + 1)⁻¹ * ((N : ℝ) + 1)) *
                (N.choose (m - 1) : ℝ)) / (m : ℝ) := by
              rw [inv_mul_cancel₀ hN0, one_mul]
          _ = (-1 : ℝ) ^ (m + 1) * (((N : ℝ) + 1)⁻¹ *
                (((N : ℝ) + 1) * (N.choose (m - 1) : ℝ))) / (m : ℝ) := by
              ring
          _ = (-1 : ℝ) ^ (m + 1) * (((N : ℝ) + 1)⁻¹ *
                (((N + 1).choose m : ℝ) * (m : ℝ))) / (m : ℝ) := by
              rw [habs]
          _ = ((N : ℝ) + 1)⁻¹ * ((-1 : ℝ) ^ (m + 1) *
                ((N + 1).choose m : ℝ)) * ((m : ℝ) / (m : ℝ)) := by
              ring
          _ = ((N : ℝ) + 1)⁻¹ * ((-1 : ℝ) ^ (m + 1) * ((N + 1).choose m : ℝ)) := by
              rw [div_self hm0, mul_one]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        Complex.sum_Icc_neg_one_pow_choose_real, mul_one]
    rw [harmonic_succ]
    push_cast
    linear_combination hdiff

end Real

namespace Complex

/-- Alternating binomial harmonic identity over `ℂ`:
`∑ m ∈ Finset.Icc 1 N, (-1) ^ (m + 1) * (N.choose m) / m = harmonic N`. -/
theorem sum_Icc_neg_one_pow_choose_div_eq_harmonic (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) / (m : ℂ) =
      (harmonic N : ℂ) := by
  have h := congrArg (Complex.ofReal) (Real.sum_Icc_neg_one_pow_choose_div_eq_harmonic N)
  push_cast at h
  exact h

/-- `Complex.riceRegularZero N` is complex-analytic at `0`. -/
theorem analyticAt_riceRegularZero (N : ℕ) : AnalyticAt ℂ (riceRegularZero N) 0 := by
  have heq : riceRegularZero N = fun s ↦
      ∑ m ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (m + 1) * (N.choose m : ℂ) / (s - (m : ℂ)) :=
    funext (riceRegularZero_def N)
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun m hm ↦ ?_
  have hm0 : (0 : ℂ) - (m : ℂ) ≠ 0 := by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [zero_sub, neg_ne_zero, Nat.cast_ne_zero]
    omega
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hm0

/-- Evaluation of `Complex.riceRegularZero N` at `s = 0`: `riceRegularZero N 0 = -(harmonic N)`. -/
@[simp]
theorem riceRegularZero_zero (N : ℕ) : riceRegularZero N 0 = -(harmonic N : ℂ) := by
  rw [riceRegularZero_def, ← sum_Icc_neg_one_pow_choose_div_eq_harmonic N, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [zero_sub, div_neg]

private def riceRecipProd (N : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.Icc 1 N, (1 - z / (j : ℂ)))⁻¹

private lemma riceRecipProd_zero (N : ℕ) : riceRecipProd N 0 = 1 := by
  simp [riceRecipProd]

private lemma analyticAt_riceRecipProd (N : ℕ) : AnalyticAt ℂ (riceRecipProd N) 0 := by
  unfold riceRecipProd
  refine (Finset.analyticAt_fun_prod _ fun j hj ↦
    analyticAt_const.sub (analyticAt_id.div analyticAt_const
      (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)))).inv ?_
  simp

private lemma riceRecipProd_succ (N : ℕ) (z : ℂ) :
    riceRecipProd (N + 1) z = riceRecipProd N z * (1 - z / ((N : ℂ) + 1))⁻¹ := by
  rw [riceRecipProd, riceRecipProd, Finset.prod_Icc_succ_top (Nat.le_add_left 1 N), mul_inv]
  push_cast
  rfl

private lemma deriv_inv_one_sub_mul_zero (c : ℂ) :
    deriv (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 = c ∧
      iteratedDeriv 2 (fun z : ℂ ↦ (1 - c * z)⁻¹) 0 = 2 * c ^ 2 := by
  let f : ℂ → ℂ := fun z ↦ (1 - c * z)⁻¹
  have hf_eq : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - c * z ≠ 0 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ 1 - c * z) 0 := by fun_prop
    exact hcont.eventually_ne (by simp)
  have hf_an : AnalyticAt ℂ f 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
  have hf_d1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c * (f z) ^ 2 := by
    filter_upwards [hf_eq] with z hz
    have hd : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id z).const_mul c).const_sub (1 : ℂ)
    have hinv := hd.fun_inv hz
    simpa [f, div_eq_mul_inv] using hinv.deriv
  have hd1 : deriv f 0 = c := by
    simpa [f] using hf_d1.eq_of_nhds
  have hd2 : iteratedDeriv 2 f 0 = 2 * c ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hf_d1.deriv_eq]
    have hsq : HasDerivAt (fun z : ℂ ↦ c * (f z) ^ 2)
        (c * (2 * (f 0) ^ 1 * deriv f 0)) 0 := by
      have hd0 : HasDerivAt f (deriv f 0) 0 := hf_an.differentiableAt.hasDerivAt
      simpa using (hd0.pow 2).const_mul c
    rw [hsq.deriv, hd1]
    simp [f]
    ring
  exact ⟨hd1, hd2⟩

private lemma riceRecipProd_jet (N : ℕ) :
    deriv (riceRecipProd N) 0 = (harmonic N : ℂ) ∧
      iteratedDeriv 2 (riceRecipProd N) 0 =
        (harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2 := by
  induction N with
  | zero =>
    have h0 : riceRecipProd 0 = fun _ ↦ 1 := funext fun _ ↦ by simp [riceRecipProd]
    rw [h0]
    simp [iteratedDeriv_const]
  | succ N ih =>
    let g : ℂ → ℂ := fun z ↦ (1 - ((N : ℂ) + 1)⁻¹ * z)⁻¹
    have hg_an : AnalyticAt ℂ g 0 :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
    have hg_jet := deriv_inv_one_sub_mul_zero (((N : ℂ) + 1)⁻¹)
    have hfg : riceRecipProd (N + 1) = riceRecipProd N * g := by
      ext z
      rw [riceRecipProd_succ]
      simp [g, div_eq_inv_mul]
    have hP_an : AnalyticAt ℂ (riceRecipProd N) 0 := analyticAt_riceRecipProd N
    have hP0 : riceRecipProd N 0 = 1 := riceRecipProd_zero N
    have hg0 : g 0 = 1 := by simp [g]
    have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    rw [hfg]
    refine ⟨?_, ?_⟩
    · rw [deriv_mul hP_an.differentiableAt hg_an.differentiableAt, ih.1, hg_jet.1, hP0, hg0,
        harmonic_succ]
      push_cast
      ring
    · have hleib := iteratedDeriv_mul (n := 2) hP_an.contDiffAt hg_an.contDiffAt
      rw [hleib, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.choose_self,
        iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub]
      rw [ih.1, ih.2, hg_jet.1, hg_jet.2, hP0, hg0, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
        harmonic_succ]
      push_cast
      field_simp [hN1]
      ring

private lemma prod_Icc_neg_natCast (N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, (-(j : ℂ)) = (-1 : ℂ) ^ N * (N.factorial : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 N), ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

private lemma neg_one_pow_mul_riceKernel_eq_neg_riceRecipProd_div (N : ℕ) {s : ℂ} (hs0 : s ≠ 0)
    (hs : ∀ j ∈ Finset.Icc 1 N, s ≠ (j : ℂ)) :
    (-1 : ℂ) ^ (N + 1) * riceKernel N s = -riceRecipProd N s / s := by
  have hprod : ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ)) =
      s * (-1 : ℂ) ^ N * (N.factorial : ℂ) * ∏ j ∈ Finset.Icc 1 N, (1 - s / (j : ℂ)) := by
    have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (Nat.zero_lt_succ N),
      zero_add, hIco, Nat.cast_zero, sub_zero]
    have hfac : ∏ j ∈ Finset.Icc 1 N, (s - (j : ℂ)) =
        (∏ j ∈ Finset.Icc 1 N, (-(j : ℂ))) * ∏ j ∈ Finset.Icc 1 N, (1 - s / (j : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      field_simp [hj0]
      ring
    rw [hfac, prod_Icc_neg_natCast]
    ring
  have hden : ∏ j ∈ Finset.Icc 1 N, (1 - s / (j : ℂ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    intro h
    apply hs j hj
    have h1 : 1 = s / (j : ℂ) := sub_eq_zero.mp h
    exact ((eq_div_iff hj0).mp h1).symm.trans (one_mul (j : ℂ))
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  rw [riceKernel_def, hprod, riceRecipProd, pow_succ]
  field_simp [hs0, hNfac, hden]

private lemma neg_one_pow_mul_riceKernel_eventuallyEq_neg_riceRecipProd_div (N : ℕ) :
    (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s ↦ -riceRecipProd N s / s := by
  have hball : Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)} ∈ 𝓝[≠] (0 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (0 : ℂ) one_pos) _
  filter_upwards [hball] with s ⟨hs_ball, hs0⟩
  have hs_norm : ‖s‖ < 1 := by simpa using hs_ball
  have hs_icc : ∀ j ∈ Finset.Icc 1 N, s ≠ (j : ℂ) := by
    intro j hj heq
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    rw [heq, Complex.norm_natCast] at hs_norm
    linarith
  exact neg_one_pow_mul_riceKernel_eq_neg_riceRecipProd_div N hs0 hs_icc

private lemma riceRegularZero_eventuallyEq_neg_dslope (N : ℕ) :
    riceRegularZero N =ᶠ[𝓝 (0 : ℂ)] fun s ↦ -dslope (riceRecipProd N) 0 s := by
  have hball : Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)} ∈ 𝓝[≠] (0 : ℂ) :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds (0 : ℂ) one_pos) _
  have hevNE : riceRegularZero N =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ -dslope (riceRecipProd N) 0 s := by
    filter_upwards [hball, neg_one_pow_mul_riceKernel_eventuallyEq_neg_riceRecipProd_div N]
      with s ⟨hs_ball, hs0⟩ h2
    have hs_norm : ‖s‖ < 1 := by simpa using hs_ball
    have hs_icc : ∀ j ∈ Finset.Icc 1 N, s ≠ (j : ℂ) := by
      intro j hj heq
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [heq, Complex.norm_natCast] at hs_norm
      linarith
    have h1 := neg_one_pow_mul_riceKernel_eq_neg_inv_add_riceRegularZero N hs0 hs_icc
    have h3 : -1 / s + riceRegularZero N s = -riceRecipProd N s / s := h1.symm.trans h2
    have h3' : s * (-1 / s + riceRegularZero N s) = s * (-riceRecipProd N s / s) :=
      congrArg (s * ·) h3
    rw [mul_add, mul_div_cancel₀ _ hs0, mul_div_cancel₀ _ hs0] at h3'
    rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, riceRecipProd_zero, ← neg_div,
      eq_div_iff hs0]
    linear_combination h3'
  have hcont1 : ContinuousAt (riceRegularZero N) 0 := (analyticAt_riceRegularZero N).continuousAt
  have hcont2 : ContinuousAt (fun s ↦ -dslope (riceRecipProd N) 0 s) 0 :=
    ((analyticAt_riceRecipProd N).dslope 0).neg.continuousAt
  exact (hcont1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont2).mp hevNE

/-- First derivative of `Complex.riceRegularZero N` at `s = 0`:
`deriv (riceRegularZero N) 0 = -((harmonic N) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / k ^ 2) / 2`. -/
theorem deriv_riceRegularZero_zero (N : ℕ) :
    deriv (riceRegularZero N) 0 =
      -((harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2) / 2 := by
  have hd_eq : deriv (riceRegularZero N) 0 = -deriv (dslope (riceRecipProd N) 0) 0 := by
    rw [(riceRegularZero_eventuallyEq_neg_dslope N).deriv_eq, deriv.fun_neg]
  have hP_eq : riceRecipProd N =ᶠ[𝓝 (0 : ℂ)]
      fun s ↦ 1 + (s - 0) ^ 1 • dslope (riceRecipProd N) 0 s :=
    Filter.Eventually.of_forall fun s ↦ by
      have h := sub_smul_dslope (riceRecipProd N) 0 s
      rw [riceRecipProd_zero] at h
      linear_combination -h
  have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 1
    ((analyticAt_riceRecipProd N).dslope 0).contDiffAt (a := (0 : ℂ))
  have h2 : iteratedDeriv 2 (riceRecipProd N) 0 = 2 * deriv (dslope (riceRecipProd N) 0) 0 := by
    rw [hP_eq.iteratedDeriv_eq 2, iteratedDeriv_const_add (by decide : 0 < 2)]
    simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, Nat.factorial_one,
      Nat.cast_one, inv_one, iteratedDeriv_one, smul_eq_mul] at hshift
    linear_combination 2 * hshift
  have h2' := h2.symm.trans (riceRecipProd_jet N).2
  rw [hd_eq]
  linear_combination -(1 / 2 : ℂ) * h2'

private lemma dslope_zero_jet {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q 0) :
    dslope Q 0 0 = deriv Q 0 ∧
      deriv (dslope Q 0) 0 = iteratedDeriv 2 Q 0 / 2 ∧
      iteratedDeriv 2 (dslope Q 0) 0 = iteratedDeriv 3 Q 0 / 3 := by
  have hQ₁_an : AnalyticAt ℂ (dslope Q 0) 0 := hQ.dslope 0
  have hQ_eq : Q =ᶠ[𝓝 (0 : ℂ)] fun s ↦ Q 0 + (s - 0) ^ 1 • dslope Q 0 s :=
    Filter.Eventually.of_forall fun s ↦ by
      have h := sub_smul_dslope Q 0 s
      linear_combination -h
  have h1 :=
    TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 1 hQ₁_an.contDiffAt (a := (0 : ℂ))
  have h2 :=
    TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 2 hQ₁_an.contDiffAt (a := (0 : ℂ))
  refine ⟨dslope_same Q 0, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hQ_eq.iteratedDeriv_eq 2, iteratedDeriv_const_add (by decide)]
    simp only [pow_one, smul_eq_mul]
    simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, Nat.factorial_one,
      Nat.cast_one, inv_one, pow_one, smul_eq_mul] at h1
    linear_combination -h1
  · rw [hQ_eq.iteratedDeriv_eq 3, iteratedDeriv_const_add (by decide)]
    simp only [pow_one, smul_eq_mul]
    simp only [Nat.reduceAdd, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat,
      show (2 : ℕ).factorial = 2 by decide, pow_one, smul_eq_mul] at h2
    linear_combination (2 : ℂ) * h2.symm

/-- Simple-pole residue at `s = 0` of `(-1) ^ (N + 1) * Complex.riceKernel N s * (Q s)⁻¹`
for a function `Q` analytic at `0` with `Q 0 = 0` and `deriv Q 0 ≠ 0`. -/
theorem neg_residue_riceKernel_mul_inv (N : ℕ) {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q 0)
    (hQ0 : Q 0 = 0) (hQ' : deriv Q 0 ≠ 0) :
    -TauCeti.Contour.residue
        (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * (Q s)⁻¹) 0 =
      (harmonic N : ℂ) / deriv Q 0 - iteratedDeriv 2 Q 0 / (2 * (deriv Q 0) ^ 2) := by
  let Q₁ := dslope Q 0
  have hQ₁_an : AnalyticAt ℂ Q₁ 0 := hQ.dslope 0
  have hQ₁_0 : Q₁ 0 = deriv Q 0 := dslope_same Q 0
  have hQ₁_ne : Q₁ 0 ≠ 0 := hQ₁_0 ▸ hQ'
  have hQ_fac : ∀ s, Q s = s * Q₁ s := fun s ↦ by
    have h := sub_smul_dslope Q 0 s
    rw [sub_zero, hQ0, sub_zero, smul_eq_mul] at h
    exact h.symm
  let G : ℂ → ℂ := fun s ↦ -riceRecipProd N s / Q₁ s
  have hG_an : AnalyticAt ℂ G 0 :=
    (analyticAt_riceRecipProd N).neg.div hQ₁_an hQ₁_ne
  have hev : (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * (Q s)⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s ↦ G s / (s - 0) ^ (1 + 1) := by
    filter_upwards [neg_one_pow_mul_riceKernel_eventuallyEq_neg_riceRecipProd_div N] with s hs
    rw [hs, hQ_fac s]
    simp only [G, sub_zero]
    ring
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hG_an 1]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one]
  have hG_deriv : deriv G 0 = -(deriv (fun s ↦ riceRecipProd N s / Q₁ s) 0) := by
    have hneg : G = fun s ↦ -(riceRecipProd N s / Q₁ s) := funext fun s ↦ by simp [G, neg_div]
    rw [hneg, deriv.fun_neg]
  have hdiv := deriv_div (analyticAt_riceRecipProd N).differentiableAt hQ₁_an.differentiableAt
    hQ₁_ne
  have hjet := dslope_zero_jet hQ
  rw [hG_deriv, show (fun s ↦ riceRecipProd N s / Q₁ s) = riceRecipProd N / Q₁ from rfl, hdiv,
    (riceRecipProd_jet N).1, riceRecipProd_zero, hQ₁_0, hjet.2.1]
  field_simp [hQ']

/-- Double-pole residue at `s = 0` of `(-1) ^ (N + 1) * Complex.riceKernel N s * ((Q s) ^ 2)⁻¹`
for a function `Q` analytic at `0` with `Q 0 = 0` and `deriv Q 0 ≠ 0`. -/
theorem neg_residue_riceKernel_mul_sq_inv (N : ℕ) {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q 0)
    (hQ0 : Q 0 = 0) (hQ' : deriv Q 0 ≠ 0) :
    -TauCeti.Contour.residue
        (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * ((Q s) ^ 2)⁻¹) 0 =
      ((harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2) /
          (2 * (deriv Q 0) ^ 2) -
        (harmonic N : ℂ) * iteratedDeriv 2 Q 0 / (deriv Q 0) ^ 3 +
        (9 * (iteratedDeriv 2 Q 0) ^ 2 - 4 * deriv Q 0 * iteratedDeriv 3 Q 0) /
          (12 * (deriv Q 0) ^ 4) := by
  let Q₁ := dslope Q 0
  let D : ℂ → ℂ := fun s ↦ Q₁ s ^ 2
  let R : ℂ → ℂ := fun s ↦ (D s)⁻¹
  have hQ₁_an : AnalyticAt ℂ Q₁ 0 := hQ.dslope 0
  have hQ₁_0 : Q₁ 0 = deriv Q 0 := dslope_same Q 0
  have hQ₁_ne : Q₁ 0 ≠ 0 := hQ₁_0 ▸ hQ'
  have hD_an : AnalyticAt ℂ D 0 := hQ₁_an.pow 2
  have hD0 : D 0 = (deriv Q 0) ^ 2 := by simp [D, hQ₁_0]
  have hD_ne : D 0 ≠ 0 := hD0 ▸ pow_ne_zero 2 hQ'
  have hR_an : AnalyticAt ℂ R 0 := hD_an.inv hD_ne
  have hQ_fac : ∀ s, Q s = s * Q₁ s := fun s ↦ by
    have h := sub_smul_dslope Q 0 s
    rw [sub_zero, hQ0, sub_zero, smul_eq_mul] at h
    exact h.symm
  have hev : (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * ((Q s) ^ 2)⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun s ↦ (-(riceRecipProd N s * R s)) / (s - 0) ^ (2 + 1) := by
    filter_upwards [neg_one_pow_mul_riceKernel_eventuallyEq_neg_riceRecipProd_div N] with s hs
    rw [hs, hQ_fac s]
    simp only [R, D, sub_zero]
    ring
  have hPR_an : AnalyticAt ℂ (fun s ↦ -(riceRecipProd N s * R s)) 0 :=
    ((analyticAt_riceRecipProd N).mul hR_an).neg
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hPR_an 2,
    show (fun s ↦ -(riceRecipProd N s * R s)) = -(riceRecipProd N * R) from rfl,
    iteratedDeriv_neg, neg_div, neg_neg]
  have hjet := dslope_zero_jet hQ
  have hD_leib1 : deriv D 0 = deriv Q 0 * iteratedDeriv 2 Q 0 := by
    have hD_eq : D = Q₁ * Q₁ := funext fun _ ↦ sq _
    rw [hD_eq, deriv_mul hQ₁_an.differentiableAt hQ₁_an.differentiableAt, hQ₁_0, hjet.2.1]
    ring
  have hD_leib2 : iteratedDeriv 2 D 0 =
      (iteratedDeriv 2 Q 0) ^ 2 / 2 + 2 * deriv Q 0 * iteratedDeriv 3 Q 0 / 3 := by
    have hD_eq : D = Q₁ * Q₁ := funext fun _ ↦ sq _
    rw [hD_eq, iteratedDeriv_mul (n := 2) hQ₁_an.contDiffAt hQ₁_an.contDiffAt,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.choose_self,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub]
    rw [hQ₁_0, hjet.2.1, hjet.2.2]
    ring
  have hRD_nhds : R * D =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [hD_an.continuousAt.eventually_ne hD_ne] with s hs
    simp [R, hs]
  have hR0 : R 0 = ((deriv Q 0) ^ 2)⁻¹ := by simp [R, hD0]
  have hR1 : deriv R 0 = -iteratedDeriv 2 Q 0 / (deriv Q 0) ^ 3 := by
    have hd1 : deriv (R * D) 0 = 0 := by rw [hRD_nhds.deriv_eq, deriv_const]
    rw [deriv_mul hR_an.differentiableAt hD_an.differentiableAt, hD0, hD_leib1, hR0] at hd1
    field_simp [hQ'] at hd1 ⊢
    linear_combination hd1
  have hR2 : iteratedDeriv 2 R 0 =
      (9 * (iteratedDeriv 2 Q 0) ^ 2 - 4 * deriv Q 0 * iteratedDeriv 3 Q 0) /
        (6 * (deriv Q 0) ^ 4) := by
    have hd2 : iteratedDeriv 2 (R * D) 0 = 0 := by
      rw [hRD_nhds.iteratedDeriv_eq 2]
      simp [iteratedDeriv_const]
    rw [iteratedDeriv_mul (n := 2) hR_an.contDiffAt hD_an.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hd2
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.choose_self,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub] at hd2
    rw [hD0, hD_leib1, hD_leib2, hR0, hR1] at hd2
    field_simp [hQ'] at hd2 ⊢
    linear_combination hd2
  have hPR2 := iteratedDeriv_mul (n := 2) (analyticAt_riceRecipProd N).contDiffAt hR_an.contDiffAt
  rw [hPR2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, Nat.choose_self,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.reduceSub]
  rw [riceRecipProd_zero, (riceRecipProd_jet N).1, (riceRecipProd_jet N).2, hR0, hR1, hR2]
  simp only [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat]
  field_simp [hQ']
  ring

/-- Concrete test-polynomial verification of `Complex.neg_residue_riceKernel_mul_sq_inv` at
`Q s = s - b * s ^ 2`. -/
theorem neg_residue_riceKernel_mul_sq_inv_sub_mul_sq (N : ℕ) (b : ℂ) :
    -TauCeti.Contour.residue
        (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * ((s - b * s ^ 2) ^ 2)⁻¹) 0 =
      ((harmonic N : ℂ) ^ 2 + ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ 2) / 2 +
        2 * b * (harmonic N : ℂ) + 3 * b ^ 2 := by
  let Q : ℂ → ℂ := fun s ↦ s - b * s ^ 2
  have hQ : AnalyticAt ℂ Q 0 := analyticAt_id.sub (analyticAt_const.mul (analyticAt_id.pow 2))
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hd1 : deriv Q = fun s ↦ 1 - 2 * b * s := by
    ext s
    have hd : HasDerivAt Q (1 - 2 * b * s) s := by
      have h2 : HasDerivAt (fun w : ℂ ↦ b * w ^ 2) (2 * b * s) s := by
        convert (hasDerivAt_pow 2 s).const_mul b using 1
        ring
      exact (hasDerivAt_id s).fun_sub h2
    exact hd.deriv
  have hd1_0 : deriv Q 0 = 1 := by simp [hd1]
  have hd2 : iteratedDeriv 2 Q = fun _ ↦ -2 * b := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext s
    have hd : HasDerivAt (fun w ↦ 1 - 2 * b * w) (-2 * b) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * b)).const_sub (1 : ℂ)
    exact hd.deriv
  have hd3_0 : iteratedDeriv 3 Q 0 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
  have hres := neg_residue_riceKernel_mul_sq_inv N hQ hQ0 (by rw [hd1_0]; exact one_ne_zero)
  rw [hd1_0, hd2, hd3_0] at hres
  simpa only [Q] using hres.trans (by ring)

/-! ### 4. Nørlund–Rice Contour Integral Formula and Cycle Existence -/

private lemma meromorphicAt_riceKernel (N : ℕ) (z : ℂ) : MeromorphicAt (riceKernel N) z := by
  have heq : riceKernel N =
      fun s ↦ (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ)) :=
    funext (riceKernel_def N)
  have hden : AnalyticAt ℂ (fun s ↦ ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))) z :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ analyticAt_id.sub analyticAt_const
  rw [heq]
  exact analyticAt_const.meromorphicAt.div hden.meromorphicAt

private lemma differentiableAt_riceKernel (N : ℕ) {z : ℂ} (hz : ∀ j ≤ N, z ≠ (j : ℂ)) :
    DifferentiableAt ℂ (riceKernel N) z := by
  have heq : riceKernel N =
      fun s ↦ (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ)) :=
    funext (riceKernel_def N)
  have hprod : ∏ j ∈ Finset.range (N + 1), (z - (j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hden : DifferentiableAt ℂ (fun s ↦ ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))) z :=
    DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.sub_const _
  rw [heq]
  exact (differentiableAt_const _).div hden hprod

private lemma analyticAt_riceKernel (N : ℕ) {z : ℂ} (hz : ∀ j ≤ N, z ≠ (j : ℂ)) :
    AnalyticAt ℂ (riceKernel N) z := by
  have heq : riceKernel N =
      fun s ↦ (N.factorial : ℂ) / ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ)) :=
    funext (riceKernel_def N)
  have hprod : ∏ j ∈ Finset.range (N + 1), (z - (j : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have hden : AnalyticAt ℂ (fun s ↦ ∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))) z :=
    Finset.analyticAt_fun_prod _ fun j _ ↦ analyticAt_id.sub analyticAt_const
  rw [heq]
  exact analyticAt_const.div hden hprod

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

/-- **Nørlund–Rice contour integral formula** on `TauCeti.Contour.Cycle`. -/
theorem sum_Icc_choose_mul_eq_norlundRice_integral {N n₀ : ℕ} {U : Set ℂ} {φ : ℂ → ℂ}
    {C : TauCeti.Contour.Cycle} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hCU : C.IsIn U) (hCnull : C.IsNullHomologous U)
    (htrace : ∀ m ≤ N, (m : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (hlow : ∀ m < n₀, m ≤ N → TauCeti.Contour.Cycle.windingNumber (m : ℂ) C = 0)
    (hhigh : ∀ k ∈ Finset.Icc n₀ N, TauCeti.Contour.Cycle.windingNumber (k : ℂ) C = 1) :
    ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) =
      (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
        TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C := by
  classical
  let S : Finset ℂ := (Finset.range (N + 1)).image (Nat.cast : ℕ → ℂ)
  let f : ℂ → ℂ := fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s
  have hf_diff : DifferentiableOn ℂ f (U \ (↑S : Set ℂ)) := by
    intro z hz
    have hz_nat : ∀ j ≤ N, z ≠ (j : ℂ) := by
      intro j hj heq
      exact hz.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq.symm⟩))
    have hφ_at : DifferentiableAt ℂ φ z := hφ.differentiableAt (hU.mem_nhds hz.1)
    have hK_at : DifferentiableAt ℂ (riceKernel N) z := differentiableAt_riceKernel N hz_nat
    exact ((differentiableAt_const _).mul hK_at |>.mul hφ_at).differentiableWithinAt
  have hoff : ∀ s ∈ S, s ∉ TauCeti.Contour.Cycle.trace C := by
    intro s hs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
    exact htrace m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
    hU hf_diff hCU hoff hCnull
  simp only [smul_eq_mul] at hres
  have hsum_img : (∑ s ∈ S, TauCeti.Contour.Cycle.windingNumber s C * TauCeti.Contour.residue f s) =
      ∑ m ∈ Finset.range (N + 1),
        TauCeti.Contour.Cycle.windingNumber (m : ℂ) C * TauCeti.Contour.residue f (m : ℂ) := by
    simp only [S]
    exact Finset.sum_image fun a _ b _ hab ↦ Nat.cast_injective hab
  have hsum_icc :
      (∑ m ∈ Finset.range (N + 1),
          TauCeti.Contour.Cycle.windingNumber (m : ℂ) C * TauCeti.Contour.residue f (m : ℂ)) =
        ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) := by
    have hsub : Finset.Icc n₀ N ⊆ Finset.range (N + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have hcongr : ∀ k ∈ Finset.Icc n₀ N,
        TauCeti.Contour.Cycle.windingNumber (k : ℂ) C * TauCeti.Contour.residue f (k : ℂ) =
          (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) := by
      intro k hk
      have hw1 : TauCeti.Contour.Cycle.windingNumber (k : ℂ) C = 1 := hhigh k hk
      have hkU : (k : ℂ) ∈ U := by
        by_contra hnot
        have hw0 := TauCeti.Contour.Cycle.isNullHomologous_iff.mp hCnull (k : ℂ) hnot
        rw [hw1] at hw0
        exact one_ne_zero hw0
      rw [hw1, one_mul]
      have hφ_an : AnalyticAt ℂ φ (k : ℂ) := hφ.analyticOnNhd hU (k : ℂ) hkU
      rw [show f = fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s from rfl,
        residue_neg_one_pow_mul_riceKernel_mul (Finset.mem_Icc.mp hk).2 hφ_an]
      ring
    have hzero : ∀ m ∈ Finset.range (N + 1), m ∉ Finset.Icc n₀ N →
        TauCeti.Contour.Cycle.windingNumber (m : ℂ) C * TauCeti.Contour.residue f (m : ℂ) = 0 := by
      intro m hm hnot
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_lt : m < n₀ := by
        by_contra hge
        exact hnot (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hm_le⟩)
      rw [hlow m hm_lt hm_le, zero_mul]
    rw [← Finset.sum_subset hsub hzero]
    exact Finset.sum_congr rfl hcongr
  have hint_eq : TauCeti.Contour.Cycle.integral f C =
      (-1 : ℂ) ^ (N + 1) * TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C := by
    have hf_rew : f = fun s ↦ (-1 : ℂ) ^ (N + 1) • (φ s * riceKernel N s) :=
      funext fun s ↦ by simp only [f, smul_eq_mul]; ring
    rw [hf_rew, TauCeti.Contour.Cycle.integral_smul, smul_eq_mul]
  rw [hsum_img, hsum_icc, hint_eq] at hres
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  calc ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ)
      = (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
          (2 * (Real.pi : ℂ) * Complex.I *
            ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ)) *
          (-1 : ℂ) ^ (N + 1) := by
        have hm := neg_one_pow_mul_self (N + 1)
        field_simp [hpi]
        linear_combination -(∑ k ∈ Finset.Icc n₀ N,
          (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ)) * hm
    _ = (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
          ((-1 : ℂ) ^ (N + 1) *
            TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C) *
          (-1 : ℂ) ^ (N + 1) := by rw [← hres]
    _ = (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
          TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C := by
        calc (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
              ((-1 : ℂ) ^ (N + 1) *
                TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C) *
              (-1 : ℂ) ^ (N + 1)
            = ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1)) *
                ((-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
                  TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C) := by ring
          _ = _ := by rw [neg_one_pow_mul_self, one_mul]

/-- Existence of a null-homologous Nørlund–Rice contour cycle in any open set `U` containing
the closed real interval `[n₀, N] ⊂ ℂ`. -/
theorem exists_cycle_norlundRice {N n₀ : ℕ} {U : Set ℂ} (hU : IsOpen U)
    (hseg : {s : ℂ | s.im = 0 ∧ (n₀ : ℝ) ≤ s.re ∧ s.re ≤ (N : ℝ)} ⊆ U) :
    ∃ C : TauCeti.Contour.Cycle, C.IsIn U ∧ C.IsNullHomologous U ∧
      (∀ m ≤ N, (m : ℂ) ∉ TauCeti.Contour.Cycle.trace C) ∧
      (∀ m < n₀, m ≤ N → TauCeti.Contour.Cycle.windingNumber (m : ℂ) C = 0) ∧
      (∀ k ∈ Finset.Icc n₀ N, TauCeti.Contour.Cycle.windingNumber (k : ℂ) C = 1) := by
  classical
  by_cases hlt : N < n₀
  · refine ⟨0, TauCeti.Contour.Cycle.IsIn.zero U, TauCeti.Contour.Cycle.IsNullHomologous.zero U,
      fun m _ ↦ by simp, fun m _ _ ↦ by simp, fun k hk ↦ ?_⟩
    exfalso
    have := (Finset.mem_Icc.mp hk).1.trans (Finset.mem_Icc.mp hk).2
    omega
  · let K : Set ℂ := {s : ℂ | s.im = 0 ∧ (n₀ : ℝ) ≤ s.re ∧ s.re ≤ (N : ℝ)}
    let S₀ : Set ℂ := ((Finset.range n₀).image (Nat.cast : ℕ → ℂ) : Finset ℂ)
    have hK_eq : K = Complex.ofReal '' Set.Icc (n₀ : ℝ) (N : ℝ) := by
      ext z
      constructor
      · rintro ⟨him, h1, h2⟩
        refine ⟨z.re, ⟨h1, h2⟩, Complex.ext rfl (by simp [him])⟩
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        exact ⟨rfl, h1, h2⟩
    have hK_compact : IsCompact K := by
      rw [hK_eq]
      exact isCompact_Icc.image Complex.continuous_ofReal
    have hS₀_closed : IsClosed S₀ := Finset.finite_toSet _ |>.isClosed
    let U' : Set ℂ := U \ S₀
    have hU' : IsOpen U' := hU.sdiff hS₀_closed
    have hKU' : K ⊆ U' := by
      intro z hz
      refine ⟨hseg hz, fun hzS ↦ ?_⟩
      obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
      have hm_lt : (m : ℝ) < (n₀ : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
      have hzre : z.re = (m : ℝ) := by rw [← hm_eq]; simp
      linarith [hz.2.1]
    obtain ⟨C, hCU', hCnull', hCK⟩ := hK_compact.exists_cycle_windingNumber_eq_one hU' hKU'
    refine ⟨C, TauCeti.Contour.Cycle.isIn_iff.mpr
        ((TauCeti.Contour.Cycle.isIn_iff.mp hCU').trans (sdiff_subset.trans sdiff_subset)),
      hCnull'.mono sdiff_subset, ?_, ?_, ?_⟩
    · intro m hm htr
      have hmem := TauCeti.Contour.Cycle.isIn_iff.mp hCU' htr
      rcases lt_or_ge m n₀ with hmn | hmn
      · exact hmem.1.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨m, Finset.mem_range.mpr hmn, rfl⟩))
      · exact hmem.2 ⟨rfl, by exact_mod_cast hmn, by exact_mod_cast hm⟩
    · intro m hm_lt _
      refine TauCeti.Contour.Cycle.isNullHomologous_iff.mp hCnull' (m : ℂ) fun hmU' ↦ ?_
      exact hmU'.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨m, Finset.mem_range.mpr hm_lt, rfl⟩))
    · intro k hk
      exact hCK (k : ℂ) ⟨rfl, by exact_mod_cast (Finset.mem_Icc.mp hk).1,
        by exact_mod_cast (Finset.mem_Icc.mp hk).2⟩

/-- Existence of a null-homologous Nørlund–Rice contour cycle in any open set `U` containing
the real half-line `[n₀, ∞) ⊂ ℂ`. -/
theorem exists_cycle_norlundRice_of_halfLine {N n₀ : ℕ} {U : Set ℂ} (hU : IsOpen U)
    (hhalf : {s : ℂ | s.im = 0 ∧ (n₀ : ℝ) ≤ s.re} ⊆ U) :
    ∃ C : TauCeti.Contour.Cycle, C.IsIn U ∧ C.IsNullHomologous U ∧
      (∀ m ≤ N, (m : ℂ) ∉ TauCeti.Contour.Cycle.trace C) ∧
      (∀ m < n₀, m ≤ N → TauCeti.Contour.Cycle.windingNumber (m : ℂ) C = 0) ∧
      (∀ k ∈ Finset.Icc n₀ N, TauCeti.Contour.Cycle.windingNumber (k : ℂ) C = 1) :=
  exists_cycle_norlundRice hU fun _s hs ↦ hhalf ⟨hs.1, hs.2.1⟩

/-- Nørlund–Rice contour integral formula specialized to an open domain `U` containing
`[n₀, N] ⊂ ℂ`, returning a witnessing cycle `C` directly. -/
theorem exists_cycle_norlundRice_sum_eq_integral {N n₀ : ℕ} {U : Set ℂ} {φ : ℂ → ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hseg : {s : ℂ | s.im = 0 ∧ (n₀ : ℝ) ≤ s.re ∧ s.re ≤ (N : ℝ)} ⊆ U) :
    ∃ C : TauCeti.Contour.Cycle, C.IsIn U ∧ C.IsNullHomologous U ∧
      ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) =
        (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
          TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C := by
  obtain ⟨C, hCU, hCnull, htr, hlow, hhigh⟩ := exists_cycle_norlundRice hU hseg
  exact ⟨C, hCU, hCnull, sum_Icc_choose_mul_eq_norlundRice_integral hU hφ hCU hCnull htr hlow hhigh⟩

/-- Nørlund–Rice contour integral formula specialized to an open domain `U` containing the
half-line `[n₀, ∞) ⊂ ℂ`. -/
theorem exists_cycle_norlundRice_sum_eq_integral_of_halfLine {N n₀ : ℕ} {U : Set ℂ} {φ : ℂ → ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hhalf : {s : ℂ | s.im = 0 ∧ (n₀ : ℝ) ≤ s.re} ⊆ U) :
    ∃ C : TauCeti.Contour.Cycle, C.IsIn U ∧ C.IsNullHomologous U ∧
      ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) =
        (-1 : ℂ) ^ (N + 1) / (2 * (Real.pi : ℂ) * Complex.I) *
          TauCeti.Contour.Cycle.integral (fun s ↦ φ s * riceKernel N s) C :=
  exists_cycle_norlundRice_sum_eq_integral hU hφ fun _s hs ↦ hhalf ⟨hs.1, hs.2.1⟩

/-! ### 5. Global Residue-Push Formula and Concrete Benchmark Witnesses -/

/-- **Global residue-push formula for meromorphic Nørlund–Rice sums.** Let `P` be a finite set of
singularities disjoint from `{n₀, ..., N}`, let `φ` be holomorphic off `P`, meromorphic at every
`p ∈ P`, and satisfy `φ s * riceKernel N s =O[cocompact ℂ] (fun s ↦ ‖s‖ ^ (-2 : ℝ))`. Then the
alternating binomial sum equals minus the sum of residues over `P ∪ {0, ..., n₀ - 1}`. -/
theorem sum_Icc_choose_mul_eq_neg_sum_residue {N n₀ : ℕ} {P : Finset ℂ} {φ : ℂ → ℂ}
    (hdisj : Disjoint P ((Finset.Icc n₀ N).image (Nat.cast : ℕ → ℂ)))
    (hφ_diff : DifferentiableOn ℂ φ (Set.univ \ (P : Set ℂ)))
    (hφ_mero : ∀ p ∈ P, MeromorphicAt φ p)
    (hdecay : (fun s ↦ φ s * riceKernel N s) =O[Filter.cocompact ℂ] fun s ↦ ‖s‖ ^ (-2 : ℝ)) :
    ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) =
      -∑ p ∈ P ∪ (Finset.range n₀).image (Nat.cast : ℕ → ℂ),
        TauCeti.Contour.residue (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s) p := by
  classical
  let f : ℂ → ℂ := fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s
  let S_nat : Finset ℂ := (Finset.range (N + 1)).image (Nat.cast : ℕ → ℂ)
  let S_all : Finset ℂ := P ∪ S_nat
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ (S_all : Set ℂ)) := by
    intro z hz
    have hzP : z ∈ Set.univ \ (P : Set ℂ) :=
      ⟨Set.mem_univ z, fun hzP ↦ hz.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ hzP))⟩
    have hz_nat : ∀ j ≤ N, z ≠ (j : ℂ) := fun j hj heq ↦
      hz.2 (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq.symm⟩)))
    have hφ_at : DifferentiableAt ℂ φ z :=
      hφ_diff.differentiableAt ((isOpen_univ.sdiff P.finite_toSet.isClosed).mem_nhds hzP)
    have hK_at : DifferentiableAt ℂ (riceKernel N) z := differentiableAt_riceKernel N hz_nat
    exact ((differentiableAt_const _).mul hK_at |>.mul hφ_at).differentiableWithinAt
  have hφ_mero_all : ∀ s : ℂ, MeromorphicAt φ s := by
    intro s
    by_cases hsP : s ∈ P
    · exact hφ_mero s hsP
    · have hsU : s ∈ Set.univ \ (P : Set ℂ) := ⟨Set.mem_univ s, hsP⟩
      exact (hφ_diff.analyticOnNhd (isOpen_univ.sdiff P.finite_toSet.isClosed) s hsU).meromorphicAt
  have hf_mero : ∀ s ∈ S_all, s ∈ (Set.univ : Set ℂ) → MeromorphicAt f s := by
    intro s _ _
    exact ((MeromorphicAt.const _ s).mul (meromorphicAt_riceKernel N s)).mul (hφ_mero_all s)
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hdecay
  obtain ⟨r₀, hr₀⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hc 0
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp S_all.finite_toSet.isBounded
  let R₀ : ℝ := max (max r₀ M₀) 1
  have hsum_zero : ∑ s ∈ S_all, TauCeti.Contour.residue f s = 0 := by
    by_contra hne
    let S_sum : ℂ := ∑ s ∈ S_all, TauCeti.Contour.residue f s
    have hpi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
    have hLHS_pos : 0 < ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ :=
      norm_pos_iff.mpr (mul_ne_zero hpi_ne hne)
    let R : ℝ := max (R₀ + 1) (4 * Real.pi * max c 0 / ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ + 1)
    have hR0 : R₀ < R := by
      have : R₀ < R₀ + 1 := by linarith
      exact this.trans_le (le_max_left _ _)
    have hR_pos : 0 < R := (by positivity : (0 : ℝ) < 1).trans_le
      ((le_max_right (max r₀ M₀) 1).trans hR0.le)
    let C : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle 0 R
    have hoff : ∀ s ∈ S_all, s ∉ TauCeti.Contour.Cycle.trace C := by
      intro s hs htr
      rw [TauCeti.Contour.Cycle.trace_circleCycle, Metric.mem_sphere, dist_zero_right,
        abs_of_pos hR_pos] at htr
      have hsM : ‖s‖ ≤ M₀ := hM₀ s hs
      have hM_le : M₀ ≤ R₀ := (le_max_right r₀ M₀).trans (le_max_left _ _)
      linarith
    have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_nullHomologous
      isOpen_univ hf_diff (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _)) hoff
      (TauCeti.Contour.Cycle.isNullHomologous_univ C)
    simp only [smul_eq_mul] at hres
    have hwind : ∀ s ∈ S_all, TauCeti.Contour.Cycle.windingNumber s C = 1 := by
      intro s hs
      refine TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt ?_
      rw [dist_zero_right]
      have hsM : ‖s‖ ≤ M₀ := hM₀ s hs
      have hM_le : M₀ ≤ R₀ := (le_max_right r₀ M₀).trans (le_max_left _ _)
      linarith
    have hsum_eq : (∑ s ∈ S_all,
        TauCeti.Contour.Cycle.windingNumber s C * TauCeti.Contour.residue f s) = S_sum :=
      Finset.sum_congr rfl fun s hs ↦ by rw [hwind s hs, one_mul]
    rw [hsum_eq, TauCeti.Contour.Cycle.integral_circleCycle] at hres
    have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ max c 0 * R ^ (-2 : ℝ) := by
      intro z hz
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_out : z ∈ (Metric.closedBall (0 : ℂ) r₀)ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        have hr_le : r₀ ≤ R₀ := (le_max_left r₀ M₀).trans (le_max_left _ _)
        linarith
      have hzc := hr₀ hz_out
      have hpow_nn : 0 ≤ ‖z‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg z) _
      change ‖φ z * riceKernel N z‖ ≤ c * ‖‖z‖ ^ (-2 : ℝ)‖ at hzc
      rw [Real.norm_of_nonneg hpow_nn] at hzc
      calc ‖f z‖ = ‖(-1 : ℂ) ^ (N + 1) * (φ z * riceKernel N z)‖ := by
            congr 1
            simp only [f]
            ring
        _ = ‖φ z * riceKernel N z‖ := by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ c * ‖z‖ ^ (-2 : ℝ) := hzc
        _ ≤ max c 0 * R ^ (-2 : ℝ) := by
            rw [hz_norm]
            exact mul_le_mul_of_nonneg_right (le_max_left c 0)
              (Real.rpow_nonneg hR_pos.le _)
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le hbound
    rw [hres] at hint_le
    have hpow_eq : R * (max c 0 * R ^ (-2 : ℝ)) = max c 0 / R := by
      rw [show (-2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
      field_simp [hR_pos.ne']
    have hlt : 2 * Real.pi * (max c 0 / R) < ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ := by
      have hR_big : 4 * Real.pi * max c 0 / ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ < R := by
        have hlt1 : 4 * Real.pi * max c 0 / ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ <
            4 * Real.pi * max c 0 / ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ + 1 := by linarith
        exact hlt1.trans_le (le_max_right _ _)
      have h1 : 4 * Real.pi * max c 0 / R < ‖2 * (Real.pi : ℂ) * Complex.I * S_sum‖ := by
        rw [div_lt_iff₀ hR_pos]
        rw [div_lt_iff₀ hLHS_pos] at hR_big
        linarith
      have hmc : 0 ≤ max c 0 := le_max_right c 0
      have h2 : 2 * Real.pi * (max c 0 / R) ≤ 4 * Real.pi * max c 0 / R := by
        have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
        rw [mul_div_assoc']
        gcongr
        linarith
      exact h2.trans_lt h1
    rw [mul_assoc (2 * Real.pi) R _, hpow_eq] at hint_le
    linarith
  let Q : Finset ℂ := P ∪ (Finset.range n₀).image (Nat.cast : ℕ → ℂ)
  let T : Finset ℂ := (Finset.Icc n₀ N).image (Nat.cast : ℕ → ℂ)
  have hQT_disj : Disjoint Q T := by
    rw [Finset.disjoint_union_left]
    refine ⟨hdisj, Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz2
    have heq := Nat.cast_injective hab
    have := Finset.mem_range.mp ha
    have := (Finset.mem_Icc.mp hb).1
    omega
  have hS_sub : S_all ⊆ Q ∪ T := by
    intro s hs
    rcases Finset.mem_union.mp hs with hsP | hsN
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hsP)
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hsN
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rcases lt_or_ge m n₀ with hmn | hmn
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmn, rfl⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hmn, hm_le⟩, rfl⟩)
  have hQT_zero : ∀ s ∈ Q ∪ T, s ∉ S_all → TauCeti.Contour.residue f s = 0 := by
    intro s hs hnot
    have hs_not_P : s ∉ P := fun hsP ↦ hnot (Finset.mem_union_left _ hsP)
    have hs_not_Snat : s ∉ S_nat := fun hsN ↦ hnot (Finset.mem_union_right _ hsN)
    have hφ_at : AnalyticAt ℂ φ s :=
      hφ_diff.analyticOnNhd (isOpen_univ.sdiff P.finite_toSet.isClosed) s
        ⟨Set.mem_univ s, hs_not_P⟩
    have hs_nat : ∀ j ≤ N, s ≠ (j : ℂ) := fun j hj heq ↦
      hs_not_Snat (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq.symm⟩)
    have hK_an : AnalyticAt ℂ (riceKernel N) s := analyticAt_riceKernel N hs_nat
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt
      ((analyticAt_const.mul hK_an).mul hφ_at)
  have hsum_QT : ∑ s ∈ Q ∪ T, TauCeti.Contour.residue f s = 0 := by
    rw [← Finset.sum_subset hS_sub hQT_zero]
    exact hsum_zero
  rw [Finset.sum_union hQT_disj] at hsum_QT
  have hT_eval : ∑ s ∈ T, TauCeti.Contour.residue f s =
      ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) := by
    simp only [T]
    rw [Finset.sum_image fun a _ b _ hab ↦ Nat.cast_injective hab]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkP : (k : ℂ) ∉ P := fun hkP ↦
      Finset.disjoint_left.mp hdisj hkP (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    have hφ_an : AnalyticAt ℂ φ (k : ℂ) :=
      hφ_diff.analyticOnNhd (isOpen_univ.sdiff P.finite_toSet.isClosed) (k : ℂ)
        ⟨Set.mem_univ _, hkP⟩
    rw [show f = fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s from rfl,
      residue_neg_one_pow_mul_riceKernel_mul (Finset.mem_Icc.mp hk).2 hφ_an]
    ring
  rw [hT_eval] at hsum_QT
  exact eq_neg_of_add_eq_zero_right hsum_QT

private lemma riceKernel_norm_le_of_two_mul_le (N : ℕ) {s : ℂ} (hs2N : 2 * (N : ℝ) ≤ ‖s‖)
    (hs0 : 0 < ‖s‖) :
    ‖riceKernel N s‖ ≤ (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / ‖s‖ ^ (N + 1) := by
  have hfac_lb : ∀ j ∈ Finset.range (N + 1), ‖s‖ / 2 ≤ ‖s - (j : ℂ)‖ := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_half : (j : ℝ) ≤ ‖s‖ / 2 := by linarith
    have hsub := norm_sub_norm_le s (j : ℂ)
    rw [Complex.norm_natCast] at hsub
    linarith
  have hprod_lb : (‖s‖ / 2) ^ (N + 1) ≤ ‖∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))‖ := by
    rw [norm_prod]
    calc (‖s‖ / 2) ^ (N + 1)
        = ∏ _j ∈ Finset.range (N + 1), (‖s‖ / 2) := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range (N + 1), ‖s - (j : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_lb
  have hden_pos : 0 < (‖s‖ / 2) ^ (N + 1) := by positivity
  rw [riceKernel_def, norm_div, Complex.norm_natCast]
  calc (N.factorial : ℝ) / ‖∏ j ∈ Finset.range (N + 1), (s - (j : ℂ))‖
      ≤ (N.factorial : ℝ) / (‖s‖ / 2) ^ (N + 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hprod_lb
    _ = (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / ‖s‖ ^ (N + 1) := by
        rw [div_pow, div_div_eq_mul_div]

private lemma riceKernel_isBigO_norm_pow_neg_two {N : ℕ} (hN : 1 ≤ N) :
    riceKernel N =O[Filter.cocompact ℂ] fun s ↦ ‖s‖ ^ (-2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(N.factorial : ℝ) * (2 : ℝ) ^ (N + 1), ?_⟩
  let R₁ : ℝ := max 1 (2 * (N : ℝ))
  filter_upwards [(isCompact_closedBall (0 : ℂ) R₁).compl_mem_cocompact] with s hs
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hs
  have hs1 : 1 ≤ ‖s‖ := (le_max_left 1 (2 * (N : ℝ))).trans hs.le
  have hs2N : 2 * (N : ℝ) ≤ ‖s‖ := (le_max_right 1 (2 * (N : ℝ))).trans hs.le
  have hs0 : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hs1
  have hle := riceKernel_norm_le_of_two_mul_le N hs2N hs0
  have hpow_le : ‖s‖ ^ 2 ≤ ‖s‖ ^ (N + 1) := pow_le_pow_right₀ hs1 (by omega)
  have hpow_nn : 0 ≤ ‖s‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
  rw [Real.norm_of_nonneg hpow_nn, show (-2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
  calc ‖riceKernel N s‖
      ≤ (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / ‖s‖ ^ (N + 1) := hle
    _ ≤ (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / ‖s‖ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) * ‖s‖ ^ (-2 : ℤ) := by
        rw [div_eq_mul_inv, zpow_neg, zpow_ofNat]

/-- Convenience specialization of `Complex.sum_Icc_choose_mul_eq_neg_sum_residue` for `1 ≤ N`
and bounded integrands `φ =O[Filter.cocompact ℂ] (fun _ ↦ (1 : ℝ))`. -/
theorem sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one {N n₀ : ℕ} (hN : 1 ≤ N)
    {P : Finset ℂ} {φ : ℂ → ℂ}
    (hdisj : Disjoint P ((Finset.Icc n₀ N).image (Nat.cast : ℕ → ℂ)))
    (hφ_diff : DifferentiableOn ℂ φ (Set.univ \ (P : Set ℂ)))
    (hφ_mero : ∀ p ∈ P, MeromorphicAt φ p)
    (hφ_bdd : φ =O[Filter.cocompact ℂ] fun _ ↦ (1 : ℝ)) :
    ∑ k ∈ Finset.Icc n₀ N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) * φ (k : ℂ) =
      -∑ p ∈ P ∪ (Finset.range n₀).image (Nat.cast : ℕ → ℂ),
        TauCeti.Contour.residue (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * φ s) p := by
  have hdecay : (fun s ↦ φ s * riceKernel N s) =O[Filter.cocompact ℂ] fun s ↦ ‖s‖ ^ (-2 : ℝ) := by
    simpa only [one_mul] using hφ_bdd.mul (riceKernel_isBigO_norm_pow_neg_two hN)
  exact sum_Icc_choose_mul_eq_neg_sum_residue hdisj hφ_diff hφ_mero hdecay

/-- Positive benchmark witness for `Complex.sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one`:
with `φ = 1`, `n₀ = 1`, and `1 ≤ N`, the sum equals `1` from `-residue ... 0 = 1`. -/
theorem sum_Icc_one_choose_mul_one_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) = 1 := by
  have h := sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one hN (n₀ := 1) (P := ∅)
    (φ := fun _ ↦ (1 : ℂ)) (Finset.disjoint_empty_left _)
    (differentiable_const (1 : ℂ)).differentiableOn
    (fun _ hp ↦ absurd hp (Finset.notMem_empty _))
    (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)
  simp only [mul_one, Finset.empty_union, Finset.range_one, Finset.image_singleton,
    Nat.cast_zero, Finset.sum_singleton] at h
  rw [h, ← Nat.cast_zero, residue_neg_one_pow_mul_riceKernel (Nat.zero_le N)]
  simp

/-- Negative boundary witness: with `φ = 1`, `n₀ = 0`, and `1 ≤ N`, pushing to an empty pole set
yields `0`. -/
theorem sum_Icc_zero_choose_mul_one_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 0 N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) = 0 := by
  have h := sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one hN (n₀ := 0) (P := ∅)
    (φ := fun _ ↦ (1 : ℂ)) (Finset.disjoint_empty_left _)
    (differentiable_const (1 : ℂ)).differentiableOn
    (fun _ hp ↦ absurd hp (Finset.notMem_empty _))
    (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)
  simpa using h

/-- Sharpness witness for `1 ≤ N` in `sum_Icc_choose_mul_eq_neg_sum_residue_of_isBigO_one`:
when `N = 0` and `φ = 1`, the sum over `Finset.Icc 0 0` equals `-1`, strictly differing from
`-∑ p ∈ ∅, residue ... = 0`. -/
theorem sum_Icc_zero_choose_mul_one_order_zero :
    ∑ k ∈ Finset.Icc 0 0, ((0 : ℕ).choose k : ℂ) * (-1 : ℂ) ^ (k + 1) = -1 ∧
      ∑ k ∈ Finset.Icc 0 0, ((0 : ℕ).choose k : ℂ) * (-1 : ℂ) ^ (k + 1) ≠
        -∑ p ∈ (∅ : Finset ℂ),
          TauCeti.Contour.residue (fun s ↦ (-1 : ℂ) ^ 1 * riceKernel 0 s * 1) p := by
  simp

private lemma prod_range_add_one_complex (N : ℕ) :
    ∏ j ∈ Finset.range (N + 1), ((j : ℂ) + 1) = ((N + 1).factorial : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (N + 1)]
    push_cast
    ring

/-- Positive meromorphic witness with a simple pole at `-1`: for every `N : ℕ`,
`∑ k ∈ Finset.Icc 0 N, (N.choose k) * (-1) ^ (k + 1) / (k + 1) = -1 / (N + 1)`. -/
theorem sum_Icc_zero_choose_mul_inv_add_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) / ((k : ℂ) + 1) =
      -1 / ((N : ℂ) + 1) := by
  let P : Finset ℂ := {(-1 : ℂ)}
  let φ : ℂ → ℂ := fun s ↦ (s + 1)⁻¹
  have hdisj : Disjoint P ((Finset.Icc 0 N).image (Nat.cast : ℕ → ℂ)) := by
    rw [Finset.disjoint_singleton_left]
    rintro h
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    have hre := congrArg Complex.re hk
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hφ_diff : DifferentiableOn ℂ φ (Set.univ \ (P : Set ℂ)) := by
    intro s hs
    have hs1 : s + 1 ≠ 0 := by
      intro h
      exact hs.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr (by linear_combination h)))
    exact (((differentiableAt_id (𝕜 := ℂ)).fun_add
      (differentiableAt_const (1 : ℂ))).inv hs1).differentiableWithinAt
  have hφ_mero : ∀ p ∈ P, MeromorphicAt φ p := fun p _ ↦
    ((analyticAt_id.add analyticAt_const).meromorphicAt).inv
  have hdecay : (fun s ↦ φ s * riceKernel N s) =O[Filter.cocompact ℂ] fun s ↦ ‖s‖ ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1), ?_⟩
    let R₁ : ℝ := max 2 (2 * (N : ℝ))
    filter_upwards [(isCompact_closedBall (0 : ℂ) R₁).compl_mem_cocompact] with s hs
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hs
    have hs2 : 2 ≤ ‖s‖ := (le_max_left 2 (2 * (N : ℝ))).trans hs.le
    have hs1 : 1 ≤ ‖s‖ := by linarith
    have hs0 : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hs1
    have hs2N : 2 * (N : ℝ) ≤ ‖s‖ := (le_max_right 2 (2 * (N : ℝ))).trans hs.le
    have hs_add : ‖s‖ / 2 ≤ ‖s + 1‖ := by
      have hsub := norm_sub_norm_le s (-1 : ℂ)
      rw [norm_neg, norm_one, sub_neg_eq_add] at hsub
      linarith
    have hK_le := riceKernel_norm_le_of_two_mul_le N hs2N hs0
    have hpow_le : ‖s‖ ^ 1 ≤ ‖s‖ ^ (N + 1) := pow_le_pow_right₀ hs1 (by omega)
    have hpow_nn : 0 ≤ ‖s‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hpow_nn,
      show (-2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast]
    calc ‖s + 1‖⁻¹ * ‖riceKernel N s‖
        ≤ (‖s‖ / 2)⁻¹ * ((N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / ‖s‖ ^ (N + 1)) := by
          gcongr
      _ = 2 * (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / (‖s‖ * ‖s‖ ^ (N + 1)) := by
          rw [inv_div]
          ring
      _ ≤ 2 * (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) / (‖s‖ * ‖s‖ ^ 1) := by
          gcongr
      _ = 2 * (N.factorial : ℝ) * (2 : ℝ) ^ (N + 1) * ‖s‖ ^ (-2 : ℤ) := by
          rw [pow_one, ← sq, div_eq_mul_inv, zpow_neg, zpow_ofNat]
  have hpush := sum_Icc_choose_mul_eq_neg_sum_residue hdisj hφ_diff hφ_mero hdecay
  simp only [P, φ, Finset.range_zero, Finset.image_empty, Finset.union_empty,
    Finset.sum_singleton, div_eq_mul_inv] at hpush ⊢
  have hK_an : AnalyticAt ℂ (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s) (-1 : ℂ) := by
    refine analyticAt_const.mul (analyticAt_riceKernel N fun j _ heq ↦ ?_)
    have hre := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hres_eq : TauCeti.Contour.residue
      (fun s ↦ (-1 : ℂ) ^ (N + 1) * riceKernel N s * (s + 1)⁻¹) (-1 : ℂ) =
      (-1 : ℂ) ^ (N + 1) * riceKernel N (-1 : ℂ) := by
    have hdiv := TauCeti.Contour.residue_div_sub_pow_of_analyticAt hK_an 0
    simpa [sub_neg_eq_add, div_eq_mul_inv] using hdiv
  have hK_val : (-1 : ℂ) ^ (N + 1) * riceKernel N (-1 : ℂ) = 1 / ((N : ℂ) + 1) := by
    have hprod : ∏ j ∈ Finset.range (N + 1), ((-1 : ℂ) - (j : ℂ)) =
        (-1 : ℂ) ^ (N + 1) * ((N + 1).factorial : ℂ) := by
      have hfac : (fun j : ℕ ↦ (-1 : ℂ) - (j : ℂ)) = fun j : ℕ ↦ (-1 : ℂ) * ((j : ℂ) + 1) :=
        funext fun j ↦ by ring
      rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        prod_range_add_one_complex N]
    rw [riceKernel_def, hprod]
    have hfac_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hN1_ne : (N : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      exact_mod_cast this.ne'
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hfac_ne, hN1_ne]
  rw [hpush, hres_eq, hK_val]
  ring

/-- Shifted simple-pole witness starting at `n₀ = 1` for `φ(s) = (s + 1)⁻¹`:
`∑ k ∈ Finset.Icc 1 N, (N.choose k) * (-1) ^ (k + 1) / (k + 1) = 1 - 1 / (N + 1)`. -/
theorem sum_Icc_one_choose_mul_inv_add_one (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (N.choose k : ℂ) * (-1 : ℂ) ^ (k + 1) / ((k : ℂ) + 1) =
      1 - 1 / ((N : ℂ) + 1) := by
  have h := sum_Icc_zero_choose_mul_inv_add_one N
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one, Nat.cast_zero,
    div_one] at h
  linear_combination h

end Complex


