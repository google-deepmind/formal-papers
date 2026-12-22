module

public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

/-!
# Dyadic Piecewise-Linear Convex Approximation on Extended Reals

This module defines the canonical monotone extension `ConvexApprox.erealConvexExt` of a convex
nondecreasing function $\psi : \mathbb{R} \to \mathbb{R}$ to $\mathrm{EReal}$, together with the
dyadic piecewise-linear convex approximation `ConvexApprox.dyadicApprox`, logarithmic evaluation
against `MeasureTheory.erealLog`, and monotone convergence from above of the sublevel deficits
$(\psi(N_0) - \widetilde{\psi}_{N_0 + k}(y))_+$ to $(\psi(N_0) - \widetilde{\psi}(y))_+$.

## Main declarations

- `ConvexApprox.erealConvexExt`, `ConvexApprox.erealConvexExt_def`,
  `ConvexApprox.erealConvexExt_coe`, `ConvexApprox.erealConvexExt_bot`,
  `ConvexApprox.erealConvexExt_top`, `ConvexApprox.erealConvexExt_monotone`.
- `ConvexApprox.dyadicStep`, `ConvexApprox.dyadicGrid`, `ConvexApprox.dyadicCount`,
  `ConvexApprox.secantSlope`, `ConvexApprox.secantDelta`, `ConvexApprox.dyadicApprox`,
  `ConvexApprox.secantDelta_nonneg`, `ConvexApprox.erealDyadicApprox`,
  `ConvexApprox.realDyadicEval`, `ConvexApprox.coe_realDyadicEval_eq`,
  `ConvexApprox.tendsto_ennreal_sub_erealDyadicApprox`,
  `ConvexApprox.erealDyadicApprox_succ_le`, `ConvexApprox.erealDyadicApprox_le_coe`.

## References

* Nisar. A. Rather, Suhail Gulzar, K. A. Thakur, *Zygmund-type inequalities for an operator
  preserving inequalities between polynomials*, arXiv:1304.0444 (2013) (source licensed under
  CC-PDDC).
-/

@[expose] public section

noncomputable section

open scoped Real Topology ENNReal

namespace ConvexApprox

/-- Canonical monotone extension of $\psi : \mathbb{R} \to \mathbb{R}$ to $\mathrm{EReal}$,
assigning $\inf_{u \in \mathbb{R}} \psi(u)$ at $\bot$ and $\sup_{u \in \mathbb{R}} \psi(u)$
at $\top$. -/
def erealConvexExt (ψ : ℝ → ℝ) (y : EReal) : EReal :=
  match y with
  | ⊥ => ⨅ u : ℝ, (ψ u : EReal)
  | (u : ℝ) => (ψ u : EReal)
  | ⊤ => ⨆ u : ℝ, (ψ u : EReal)

/-- Unfolding equation for `ConvexApprox.erealConvexExt`. -/
theorem erealConvexExt_def (ψ : ℝ → ℝ) (y : EReal) :
    erealConvexExt ψ y = match y with
      | ⊥ => ⨅ u : ℝ, (ψ u : EReal)
      | (u : ℝ) => (ψ u : EReal)
      | ⊤ => ⨆ u : ℝ, (ψ u : EReal) := rfl

/-- On real inputs `(u : EReal)`, `erealConvexExt ψ (u : EReal)` equals `(ψ u : EReal)`. -/
@[simp, grind =] theorem erealConvexExt_coe (ψ : ℝ → ℝ) (u : ℝ) :
    erealConvexExt ψ (u : EReal) = (ψ u : EReal) := rfl

/-- At $\bot$, `erealConvexExt ψ ⊥` equals `⨅ u : ℝ, (ψ u : EReal)`. -/
@[simp, grind =] theorem erealConvexExt_bot (ψ : ℝ → ℝ) :
    erealConvexExt ψ ⊥ = ⨅ u : ℝ, (ψ u : EReal) := rfl

/-- At $\top$, `erealConvexExt ψ ⊤` equals `⨆ u : ℝ, (ψ u : EReal)`. -/
@[simp, grind =] theorem erealConvexExt_top (ψ : ℝ → ℝ) :
    erealConvexExt ψ ⊤ = ⨆ u : ℝ, (ψ u : EReal) := rfl

/-- Monotonicity of `ConvexApprox.erealConvexExt` whenever $\psi : \mathbb{R} \to \mathbb{R}$ is
monotone. -/
theorem erealConvexExt_monotone {ψ : ℝ → ℝ} (hmono : Monotone ψ) :
    Monotone (erealConvexExt ψ) := by
  intro x y hxy
  induction x with
  | bot =>
    induction y with
    | bot => exact le_rfl
    | coe v => exact iInf_le (fun u : ℝ ↦ (ψ u : EReal)) v
    | top => exact iInf_le_of_le 0 (le_iSup (fun u : ℝ ↦ (ψ u : EReal)) 0)
  | coe u =>
    induction y with
    | bot => exact absurd hxy (by simp)
    | coe v =>
      rw [erealConvexExt_coe, erealConvexExt_coe, EReal.coe_le_coe_iff]
      exact hmono (EReal.coe_le_coe_iff.mp hxy)
    | top => exact le_iSup (fun w : ℝ ↦ (ψ w : EReal)) u
  | top =>
    have htop : y = ⊤ := top_unique hxy
    subst htop
    exact le_rfl

/-- Dyadic step $2^{-N}$ for level-$N$ piecewise-linear approximation. -/
def dyadicStep (N : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ N

/-- Level-$N$ dyadic grid point $-N + j \cdot 2^{-N}$. -/
def dyadicGrid (N j : ℕ) : ℝ := -(N : ℝ) + (j : ℝ) * dyadicStep N

/-- Total number of level-$N$ dyadic subintervals covering $[-N, N]$. -/
def dyadicCount (N : ℕ) : ℕ := 2 * N * 2 ^ N

/-- Level-$N$ secant slope over the $j$-th dyadic subinterval. -/
def secantSlope (ψ : ℝ → ℝ) (N j : ℕ) : ℝ :=
  (ψ (dyadicGrid N (j + 1)) - ψ (dyadicGrid N j)) / dyadicStep N

/-- Slope jump at the $j$-th level-$N$ dyadic knot. -/
def secantDelta (ψ : ℝ → ℝ) (N j : ℕ) : ℝ :=
  if j = 0 then secantSlope ψ N 0 else secantSlope ψ N j - secantSlope ψ N (j - 1)

/-- Piecewise-linear convex approximation of $\psi$ on $[-N, N]$, constant on $(-\infty, -N]$. -/
def dyadicApprox (ψ : ℝ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ψ (-(N : ℝ)) + ∑ j ∈ Finset.range (dyadicCount N),
    secantDelta ψ N j * max (u - dyadicGrid N j) 0

private lemma dyadicStep_pos (N : ℕ) : 0 < dyadicStep N := by
  dsimp only [dyadicStep]; positivity

private lemma dyadicGrid_zero (N : ℕ) : dyadicGrid N 0 = -(N : ℝ) := by
  simp [dyadicGrid]

private lemma dyadicGrid_succ (N j : ℕ) :
    dyadicGrid N (j + 1) = dyadicGrid N j + dyadicStep N := by
  simp only [dyadicGrid, Nat.cast_add, Nat.cast_one]
  ring

private lemma dyadicGrid_count (N : ℕ) : dyadicGrid N (dyadicCount N) = (N : ℝ) := by
  simp only [dyadicGrid, dyadicCount, dyadicStep, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
    inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N (by norm_num : (2 : ℝ) ≠ 0)), mul_one]
  ring

private lemma dyadicGrid_refine (N j : ℕ) :
    dyadicGrid (N + 1) (2 ^ (N + 1) + 2 * j) = dyadicGrid N j := by
  simp only [dyadicGrid, dyadicStep, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_mul, pow_succ]
  have h2 : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  calc
    -((N : ℝ) + 1) + ((2 : ℝ) ^ N * 2 + 2 * (j : ℝ)) * ((2 : ℝ)⁻¹ ^ N * 2⁻¹)
      = -(N : ℝ) - 1 + ((2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N) * (2 * 2⁻¹) +
          (j : ℝ) * (2 : ℝ)⁻¹ ^ N * (2 * 2⁻¹) := by ring
    _ = -(N : ℝ) + (j : ℝ) * (2 : ℝ)⁻¹ ^ N := by rw [h2]; ring

private lemma exists_dyadicGrid_interval (N : ℕ) {u : ℝ} (hu_gt : -(N : ℝ) < u)
    (hu_lt : u < (N : ℝ)) :
    ∃ m < dyadicCount N, dyadicGrid N m ≤ u ∧ u ≤ dyadicGrid N (m + 1) := by
  have hq_nn : 0 ≤ (u - -(N : ℝ)) / dyadicStep N := div_nonneg (by linarith) (dyadicStep_pos N).le
  let m : ℕ := Nat.floor ((u - -(N : ℝ)) / dyadicStep N)
  refine ⟨m, ?_, ?_, ?_⟩
  · refine (Nat.floor_lt hq_nn).mpr ?_
    rw [div_lt_iff₀ (dyadicStep_pos N)]
    have hcnt := dyadicGrid_count N
    rw [dyadicGrid] at hcnt
    linarith
  · rw [dyadicGrid, ← le_sub_iff_add_le', ← le_div_iff₀ (dyadicStep_pos N)]
    exact Nat.floor_le hq_nn
  · rw [dyadicGrid, ← sub_le_iff_le_add', ← div_le_iff₀ (dyadicStep_pos N), Nat.cast_add,
      Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le

/-- Nonnegativity of `ConvexApprox.secantDelta` for any convex nondecreasing function $\psi$. -/
theorem secantDelta_nonneg {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) (N j : ℕ) : 0 ≤ secantDelta ψ N j := by
  rcases j with _ | j
  · simp only [secantDelta, ↓reduceIte, secantSlope]
    exact div_nonneg (sub_nonneg.mpr (hmono (by linarith [dyadicGrid_succ N 0, dyadicStep_pos N])))
      (dyadicStep_pos N).le
  · simp only [secantDelta, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, secantSlope, sub_nonneg]
    have h1 : dyadicGrid N j < dyadicGrid N (j + 1) := by
      rw [dyadicGrid_succ]; linarith [dyadicStep_pos N]
    have h2 : dyadicGrid N (j + 1) < dyadicGrid N (j + 2) := by
      rw [dyadicGrid_succ N (j + 1)]; linarith [dyadicStep_pos N]
    have hslope := hconv.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) h1 h2
    have hd1 : dyadicGrid N (j + 1) - dyadicGrid N j = dyadicStep N := by
      rw [dyadicGrid_succ N j]; ring
    have hd2 : dyadicGrid N (j + 2) - dyadicGrid N (j + 1) = dyadicStep N := by
      rw [dyadicGrid_succ N (j + 1)]; ring
    rw [hd1, hd2] at hslope
    exact hslope

private lemma sum_secantDelta (ψ : ℝ → ℝ) (N m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), secantDelta ψ N j = secantSlope ψ N m := by
  induction m with
  | zero => simp [secantDelta]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp [secantDelta]

private lemma dyadicApprox_convexOn {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) (N : ℕ) : ConvexOn ℝ Set.univ (dyadicApprox ψ N) := by
  have hterm : ∀ j : ℕ, ConvexOn ℝ Set.univ
      (fun u : ℝ ↦ secantDelta ψ N j * max (u - dyadicGrid N j) 0) := fun j ↦ by
    have hmax : ConvexOn ℝ Set.univ (fun u : ℝ ↦ max (u - dyadicGrid N j) 0) :=
      ((convexOn_id convex_univ).sub (concaveOn_const (dyadicGrid N j) convex_univ)).sup
        (convexOn_const (0 : ℝ) convex_univ)
    simpa [smul_eq_mul] using hmax.smul (secantDelta_nonneg hconv hmono N j)
  have hsum : ConvexOn ℝ Set.univ (fun u : ℝ ↦ ∑ j ∈ Finset.range (dyadicCount N),
      secantDelta ψ N j * max (u - dyadicGrid N j) 0) := by
    induction Finset.range (dyadicCount N) using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  convert (convexOn_const (ψ (-(N : ℝ))) convex_univ).add hsum using 1
  rfl

private lemma dyadicApprox_monotone {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) (N : ℕ) : Monotone (dyadicApprox ψ N) := by
  intro u v huv
  dsimp only [dyadicApprox]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right huv _))
    (secantDelta_nonneg hconv hmono N j)

private lemma dyadicApprox_eval_interval (ψ : ℝ → ℝ) (N m : ℕ) (hm : m < dyadicCount N)
    {u : ℝ} (hu1 : dyadicGrid N m ≤ u) (hu2 : u ≤ dyadicGrid N (m + 1)) :
    dyadicApprox ψ N u =
      ((dyadicGrid N (m + 1) - u) / dyadicStep N) * ψ (dyadicGrid N m) +
        ((u - dyadicGrid N m) / dyadicStep N) * ψ (dyadicGrid N (m + 1)) := by
  have h_grid : ∀ k ≤ dyadicCount N, dyadicApprox ψ N (dyadicGrid N k) = ψ (dyadicGrid N k) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [dyadicApprox]
      rw [dyadicGrid_zero, Finset.sum_eq_zero fun j _ ↦ ?_, add_zero]
      have hle : -(N : ℝ) - dyadicGrid N j ≤ 0 := by
        simp only [dyadicGrid, sub_nonpos, le_add_iff_nonneg_right]
        exact mul_nonneg (Nat.cast_nonneg _) (dyadicStep_pos N).le
      rw [max_eq_right hle, mul_zero]
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      have hdiff : dyadicApprox ψ N (dyadicGrid N (k + 1)) - dyadicApprox ψ N (dyadicGrid N k) =
          ψ (dyadicGrid N (k + 1)) - ψ (dyadicGrid N k) := by
        dsimp only [dyadicApprox]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hterm : ∀ j ∈ Finset.range (dyadicCount N),
            secantDelta ψ N j * max (dyadicGrid N (k + 1) - dyadicGrid N j) 0 -
              secantDelta ψ N j * max (dyadicGrid N k - dyadicGrid N j) 0 =
            if j ∈ Finset.range (k + 1) then secantDelta ψ N j * dyadicStep N else 0 := by
          intro j _
          split_ifs with hj
          · rw [Finset.mem_range, Nat.lt_succ_iff] at hj
            have h1 : 0 ≤ dyadicGrid N k - dyadicGrid N j := by
              simp only [dyadicGrid, sub_nonneg, add_le_add_iff_left]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (dyadicStep_pos N).le
            have h2 : 0 ≤ dyadicGrid N (k + 1) - dyadicGrid N j := by
              linarith [dyadicGrid_succ N k, dyadicStep_pos N]
            rw [max_eq_left h2, max_eq_left h1, dyadicGrid_succ N k]
            ring
          · rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
            have h1 : dyadicGrid N (k + 1) - dyadicGrid N j ≤ 0 := by
              simp only [dyadicGrid, sub_nonpos, add_le_add_iff_left]
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (dyadicStep_pos N).le
            have h2 : dyadicGrid N k - dyadicGrid N j ≤ 0 := by
              linarith [dyadicGrid_succ N k, dyadicStep_pos N]
            rw [max_eq_right h1, max_eq_right h2]
            ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
            (Finset.range_mono hk), ← Finset.sum_mul, sum_secantDelta, secantSlope,
          div_mul_cancel₀ _ (dyadicStep_pos N).ne']
      linarith
  have hdiff_u : dyadicApprox ψ N u - dyadicApprox ψ N (dyadicGrid N m) =
      secantSlope ψ N m * (u - dyadicGrid N m) := by
    dsimp only [dyadicApprox]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ j ∈ Finset.range (dyadicCount N),
        secantDelta ψ N j * max (u - dyadicGrid N j) 0 -
          secantDelta ψ N j * max (dyadicGrid N m - dyadicGrid N j) 0 =
        if j ∈ Finset.range (m + 1) then secantDelta ψ N j * (u - dyadicGrid N m) else 0 := by
      intro j _
      split_ifs with hj
      · rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        have h1 : 0 ≤ dyadicGrid N m - dyadicGrid N j := by
          simp only [dyadicGrid, sub_nonneg, add_le_add_iff_left]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (dyadicStep_pos N).le
        have h2 : 0 ≤ u - dyadicGrid N j := by linarith
        rw [max_eq_left h2, max_eq_left h1]
        ring
      · rw [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
        have h1 : u - dyadicGrid N j ≤ 0 := by
          have hle : dyadicGrid N (m + 1) ≤ dyadicGrid N j := by
            simp only [dyadicGrid, add_le_add_iff_left]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (dyadicStep_pos N).le
          linarith
        have h2 : dyadicGrid N m - dyadicGrid N j ≤ 0 := by
          linarith [dyadicGrid_succ N m, dyadicStep_pos N]
        rw [max_eq_right h1, max_eq_right h2]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.range_mono (Nat.succ_le_of_lt hm)),
      ← Finset.sum_mul, sum_secantDelta]
  rw [h_grid m hm.le] at hdiff_u
  have hne : dyadicStep N ≠ 0 := (dyadicStep_pos N).ne'
  dsimp only [secantSlope] at hdiff_u
  field_simp [hne] at hdiff_u ⊢
  rw [dyadicGrid_succ N m] at hdiff_u ⊢
  linear_combination hdiff_u

private lemma dyadicApprox_eval_grid (ψ : ℝ → ℝ) (N k : ℕ) (hk : k ≤ dyadicCount N) :
    dyadicApprox ψ N (dyadicGrid N k) = ψ (dyadicGrid N k) := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rcases eq_or_ne (dyadicCount N) 0 with h0 | hpos
    · simp [dyadicApprox, dyadicGrid, h0]
    · have hm : dyadicCount N - 1 < dyadicCount N :=
        Nat.sub_lt (Nat.pos_of_ne_zero hpos) zero_lt_one
      have hsub1 : dyadicCount N - 1 + 1 = dyadicCount N :=
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)
      have hstep : dyadicGrid N (dyadicCount N) =
          dyadicGrid N (dyadicCount N - 1) + dyadicStep N := by
        conv_lhs => rw [← hsub1, dyadicGrid_succ]
      have heq := dyadicApprox_eval_interval ψ N (dyadicCount N - 1) hm
        (u := dyadicGrid N (dyadicCount N))
        (by linarith [dyadicStep_pos N]) (by rw [hsub1])
      rw [hsub1, sub_self, zero_div, zero_mul, zero_add, hstep, add_sub_cancel_left,
        div_self (dyadicStep_pos N).ne', one_mul, ← hstep] at heq
      exact heq
  · have heq := dyadicApprox_eval_interval ψ N k hk_lt le_rfl
      (by rw [dyadicGrid_succ]; linarith [dyadicStep_pos N])
    rw [sub_self, zero_div, zero_mul, add_zero, dyadicGrid_succ, add_sub_cancel_left,
      div_self (dyadicStep_pos N).ne', one_mul] at heq
    exact heq

private lemma convexOn_le_dyadicApprox {ψ φ : ℝ → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) (N : ℕ)
    (hgrid : ∀ m ≤ dyadicCount N, φ (dyadicGrid N m) ≤ ψ (dyadicGrid N m))
    {u : ℝ} (hu : u ≤ (N : ℝ)) : φ u ≤ dyadicApprox ψ N u := by
  rcases le_or_gt u (-(N : ℝ)) with hu_neg | hu_pos
  · have h1 : dyadicApprox ψ N u = ψ (-(N : ℝ)) := by
      dsimp only [dyadicApprox]
      rw [Finset.sum_eq_zero fun j _ ↦ ?_, add_zero]
      have hle : u - dyadicGrid N j ≤ 0 := by
        simp only [dyadicGrid]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (dyadicStep_pos N).le]
      rw [max_eq_right hle, mul_zero]
    rw [h1]
    have h0 := hgrid 0 (Nat.zero_le _)
    rw [dyadicGrid_zero] at h0
    exact (hφ_mono hu_neg).trans h0
  · rcases eq_or_lt_of_le hu with rfl | hu_lt
    · rw [← dyadicGrid_count N, dyadicApprox_eval_grid ψ N (dyadicCount N) le_rfl]
      exact hgrid (dyadicCount N) le_rfl
    · obtain ⟨m, hm_lt, hu1, hu2⟩ := exists_dyadicGrid_interval N hu_pos hu_lt
      let α : ℝ := (u - dyadicGrid N m) / dyadicStep N
      have hstep : dyadicGrid N (m + 1) = dyadicGrid N m + dyadicStep N := dyadicGrid_succ N m
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hu1) (dyadicStep_pos N).le
      have hα1 : α ≤ 1 := by
        rw [div_le_one (dyadicStep_pos N)]
        linarith
      have hu_comb : (1 - α) • dyadicGrid N m + α • dyadicGrid N (m + 1) = u := by
        simp only [smul_eq_mul, α, hstep]
        field_simp [(dyadicStep_pos N).ne']
        ring
      have hconv_u := hφ_conv.2 (Set.mem_univ (dyadicGrid N m))
        (Set.mem_univ (dyadicGrid N (m + 1))) (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
      rw [hu_comb, smul_eq_mul, smul_eq_mul] at hconv_u
      have h1_eq : (dyadicGrid N (m + 1) - u) / dyadicStep N = 1 - α := by
        dsimp only [α]
        rw [hstep]
        field_simp [(dyadicStep_pos N).ne']
        ring
      rw [dyadicApprox_eval_interval ψ N m hm_lt hu1 hu2, h1_eq]
      exact hconv_u.trans (add_le_add
        (mul_le_mul_of_nonneg_left (hgrid m hm_lt.le) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left (hgrid (m + 1) hm_lt) hα0))

private lemma tendsto_dyadicApprox {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ) (u : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ dyadicApprox ψ N u) Filter.atTop (𝓝 (ψ u)) := by
  have hcont : Continuous ψ := by
    rw [← continuousOn_univ, ← interior_univ]
    exact hconv.continuousOn_interior
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp (hcont.tendsto u) ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt |u|
  have hstep_lim : Filter.Tendsto dyadicStep Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hstep_lim δ hδ
  refine ⟨max K₁ K₂, fun N hN ↦ ?_⟩
  have hNK₁ : K₁ ≤ N := (le_max_left _ _).trans hN
  have hNK₂ : K₂ ≤ N := (le_max_right _ _).trans hN
  have hu_abs : |u| < N := lt_of_lt_of_le hK₁ (by exact_mod_cast hNK₁)
  obtain ⟨m, hm_lt, hu1, hu2⟩ :=
    exists_dyadicGrid_interval N (abs_lt.mp hu_abs).1 (abs_lt.mp hu_abs).2
  have hstep_lt : dyadicStep N < δ := by
    have h := hK₂ N hNK₂
    rwa [Real.dist_eq, sub_zero, abs_of_pos (dyadicStep_pos N)] at h
  have hd1 : dist (dyadicGrid N m) u < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu1)]
    linarith [dyadicGrid_succ N m]
  have hd2 : dist (dyadicGrid N (m + 1)) u < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu2)]
    linarith [dyadicGrid_succ N m]
  have hψ1 : |ψ (dyadicGrid N m) - ψ u| < ε := by simpa [Real.dist_eq] using hδ_lt hd1
  have hψ2 : |ψ (dyadicGrid N (m + 1)) - ψ u| < ε := by simpa [Real.dist_eq] using hδ_lt hd2
  let α : ℝ := (u - dyadicGrid N m) / dyadicStep N
  have hstep : dyadicGrid N (m + 1) = dyadicGrid N m + dyadicStep N := dyadicGrid_succ N m
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hu1) (dyadicStep_pos N).le
  have hα1 : α ≤ 1 := by
    rw [div_le_one (dyadicStep_pos N)]
    linarith
  have h1_eq : (dyadicGrid N (m + 1) - u) / dyadicStep N = 1 - α := by
    dsimp only [α]
    rw [hstep]
    field_simp [(dyadicStep_pos N).ne']
    ring
  rw [Real.dist_eq, dyadicApprox_eval_interval ψ N m hm_lt hu1 hu2, h1_eq,
    show (1 - α) * ψ (dyadicGrid N m) + α * ψ (dyadicGrid N (m + 1)) - ψ u =
      (1 - α) * (ψ (dyadicGrid N m) - ψ u) + α * (ψ (dyadicGrid N (m + 1)) - ψ u) by ring]
  have htri : |(1 - α) * (ψ (dyadicGrid N m) - ψ u) + α * (ψ (dyadicGrid N (m + 1)) - ψ u)| ≤
      (1 - α) * |ψ (dyadicGrid N m) - ψ u| + α * |ψ (dyadicGrid N (m + 1)) - ψ u| :=
    calc
      |(1 - α) * (ψ (dyadicGrid N m) - ψ u) + α * (ψ (dyadicGrid N (m + 1)) - ψ u)|
        ≤ |(1 - α) * (ψ (dyadicGrid N m) - ψ u)| + |α * (ψ (dyadicGrid N (m + 1)) - ψ u)| :=
          abs_add_le _ _
      _ = (1 - α) * |ψ (dyadicGrid N m) - ψ u| + α * |ψ (dyadicGrid N (m + 1)) - ψ u| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
  by_cases hα : α = 0
  · have h0 : (1 - α) * |ψ (dyadicGrid N m) - ψ u| + α * |ψ (dyadicGrid N (m + 1)) - ψ u| =
        |ψ (dyadicGrid N m) - ψ u| := by rw [hα]; ring
    exact htri.trans_lt (by rw [h0]; exact hψ1)
  · have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hlt : (1 - α) * |ψ (dyadicGrid N m) - ψ u| + α * |ψ (dyadicGrid N (m + 1)) - ψ u| < ε :=
      calc
        (1 - α) * |ψ (dyadicGrid N m) - ψ u| + α * |ψ (dyadicGrid N (m + 1)) - ψ u|
          ≤ (1 - α) * ε + α * |ψ (dyadicGrid N (m + 1)) - ψ u| := by gcongr
        _ < (1 - α) * ε + α * ε := by gcongr
        _ = ε := by ring
    exact htri.trans_lt hlt

/-- Extended-real dyadic approximation extending `dyadicApprox ψ N` to $\bot$ and $\top$. -/
def erealDyadicApprox (ψ : ℝ → ℝ) (N : ℕ) (y : EReal) : EReal :=
  match y with
  | ⊥ => (ψ (-(N : ℝ)) : EReal)
  | (u : ℝ) => (dyadicApprox ψ N u : EReal)
  | ⊤ => ⊤

/-- Explicit positive-part sum representation of `dyadicApprox ψ N (log x)`. -/
def realDyadicEval (ψ : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ψ (-(N : ℝ)) + ∑ j ∈ Finset.range (dyadicCount N),
    secantDelta ψ N j * (Real.log (max x (Real.exp (dyadicGrid N j))) - dyadicGrid N j)

/-- Identity `(realDyadicEval ψ N x : EReal) = erealDyadicApprox ψ N (MeasureTheory.erealLog x)`
for all $x \ge 0$. -/
theorem coe_realDyadicEval_eq (ψ : ℝ → ℝ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (realDyadicEval ψ N x : EReal) = erealDyadicApprox ψ N (MeasureTheory.erealLog x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hsum0 : ∑ j ∈ Finset.range (dyadicCount N),
        secantDelta ψ N j * (Real.log (max 0 (Real.exp (dyadicGrid N j))) - dyadicGrid N j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [max_eq_right (Real.exp_pos _).le, Real.log_exp, sub_self, mul_zero]
    rw [MeasureTheory.erealLog_zero]
    change ((ψ (-(N : ℝ)) + ∑ j ∈ Finset.range (dyadicCount N),
      secantDelta ψ N j * (Real.log (max 0 (Real.exp (dyadicGrid N j))) - dyadicGrid N j) : ℝ) :
        EReal) = (ψ (-(N : ℝ)) : EReal)
    rw [hsum0, add_zero]
  · rw [MeasureTheory.erealLog_of_pos hx_pos]
    change ((realDyadicEval ψ N x : ℝ) : EReal) = ((dyadicApprox ψ N (Real.log x) : ℝ) : EReal)
    rw [EReal.coe_eq_coe_iff]
    dsimp only [realDyadicEval, dyadicApprox]
    congr 2
    ext j
    congr 1
    rcases le_or_gt (Real.exp (dyadicGrid N j)) x with hle | hlt
    · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr
        ((Real.log_exp (dyadicGrid N j)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hle)))]
    · rw [max_eq_right hlt.le, Real.log_exp, sub_self, max_eq_right (sub_nonpos.mpr
        ((Real.log_le_log hx_pos hlt.le).trans_eq (Real.log_exp _)))]

/-- Pointwise convergence of the dyadic deficit below $\psi(N_0)$ to the deficit of
`erealConvexExt ψ`. -/
theorem tendsto_ennreal_sub_erealDyadicApprox {ψ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ψ) (hmono : Monotone ψ) {N₀ : ℕ}
    {y : EReal} (hy : y ≤ (N₀ : EReal)) :
    Filter.Tendsto
      (fun k : ℕ ↦ ((ψ N₀ : EReal) - erealDyadicApprox ψ (N₀ + k) y).toENNReal)
      Filter.atTop
      (𝓝 ((ψ N₀ : EReal) - erealConvexExt ψ y).toENNReal) := by
  have hcoe_sub : ∀ a b : ℝ, ((a : EReal) - (b : EReal)).toENNReal = ENNReal.ofReal (a - b) := by
    intro a b
    rw [← EReal.coe_sub]
    rfl
  induction y with
  | bot =>
    have h_inf_eq : (⨅ u : ℝ, (ψ u : EReal)) = ⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal) := by
      refine le_antisymm (le_iInf fun k ↦ iInf_le _ _) (le_iInf fun u ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_ge (-u)
      refine iInf_le_of_le k (EReal.coe_le_coe_iff.mpr (hmono ?_))
      push_cast
      linarith
    have h1 : (fun k : ℕ ↦ ((ψ N₀ : EReal) - erealDyadicApprox ψ (N₀ + k) ⊥).toENNReal) =
        fun k : ℕ ↦ ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k : ℕ) : ℝ))) := by
      ext k
      exact hcoe_sub (ψ N₀) (ψ (-((N₀ + k : ℕ) : ℝ)))
    have h2 : ((ψ N₀ : EReal) - erealConvexExt ψ ⊥).toENNReal =
        ((ψ N₀ : EReal) - ⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)).toENNReal := by
      change ((ψ N₀ : EReal) - ⨅ u : ℝ, (ψ u : EReal)).toENNReal = _
      rw [h_inf_eq]
    rw [h1, h2]
    by_cases hbdd : BddBelow (Set.range (fun k : ℕ ↦ ψ (-((N₀ + k : ℕ) : ℝ))))
    · let L : ℝ := sInf (Set.range (fun k : ℕ ↦ ψ (-((N₀ + k : ℕ) : ℝ))))
      have hL_eq : (⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)) = (L : EReal) := by
        refine le_antisymm ?_ (le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨k, rfl⟩))
        by_contra! hgt
        have hntop : (⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)) ≠ ⊤ :=
          ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ 0)
        have hm := EReal.coe_toReal hntop hgt.ne_bot
        let m : ℝ := (⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)).toReal
        have hm_gt : L < m := EReal.coe_lt_coe_iff.mp (hm ▸ hgt)
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (csInf_lt_iff hbdd (Set.range_nonempty _)).mp hm_gt
        have hm_le : m ≤ ψ (-((N₀ + k : ℕ) : ℝ)) := EReal.coe_le_coe_iff.mp
          (hm.trans_le (iInf_le (fun j : ℕ ↦ (ψ (-((N₀ + j : ℕ) : ℝ)) : EReal)) k))
        exact lt_irrefl m (hm_le.trans_lt hk)
      rw [hL_eq, hcoe_sub]
      have h_anti : Antitone (fun k : ℕ ↦ ψ (-((N₀ + k : ℕ) : ℝ))) := fun a b hab ↦
        hmono (neg_le_neg (Nat.cast_le.mpr (Nat.add_le_add_left hab N₀)))
      have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (ψ N₀ - x)) L :=
        ENNReal.continuous_ofReal.continuousAt.comp
          (continuous_const.sub continuous_id).continuousAt
      exact hcont.tendsto.comp (tendsto_atTop_ciInf h_anti hbdd)
    · have h_bot : (⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)) = ⊥ := by
        by_contra! hne
        have hntop : (⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)) ≠ ⊤ :=
          ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ 0)
        have hm := EReal.coe_toReal hntop hne
        refine hbdd ⟨(⨅ k : ℕ, (ψ (-((N₀ + k : ℕ) : ℝ)) : EReal)).toReal, ?_⟩
        rintro _ ⟨k, rfl⟩
        rw [← EReal.coe_le_coe_iff, hm]
        exact iInf_le _ k
      have h_sup_top :
          (⨆ k : ℕ, ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k : ℕ) : ℝ)))) = ⊤ := by
        by_contra! hne
        set S : ℝ := (⨆ k : ℕ, ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k : ℕ) : ℝ)))).toReal
        have hS_eq :
            (⨆ k : ℕ, ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k : ℕ) : ℝ)))) = ENNReal.ofReal S :=
          (ENNReal.ofReal_toReal hne).symm
        obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := not_bddBelow_iff.mp hbdd (ψ N₀ - (S + 1))
        have hle := (le_iSup (fun k : ℕ ↦
          ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k : ℕ) : ℝ)))) k₀).trans_eq hS_eq
        have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
        have hlt : ENNReal.ofReal S < ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k₀ : ℕ) : ℝ))) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < S + 1)).mpr (by linarith) |>.trans_le
            (ENNReal.ofReal_le_ofReal (by linarith))
        exact lt_irrefl _ (hlt.trans_le hle)
      have h_mono : Monotone fun k : ℕ ↦ ENNReal.ofReal (ψ N₀ - ψ (-((N₀ + k : ℕ) : ℝ))) :=
        fun a b hab ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left
          (hmono (neg_le_neg (Nat.cast_le.mpr (Nat.add_le_add_left hab N₀)))) _)
      rw [h_bot, EReal.sub_bot (EReal.coe_ne_bot _), EReal.toENNReal_top, ← h_sup_top]
      exact tendsto_atTop_iSup h_mono
  | coe u =>
    have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (ψ N₀ - x)) (ψ u) :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuous_const.sub continuous_id).continuousAt
    have hlim_real :
        Filter.Tendsto (fun k : ℕ ↦ dyadicApprox ψ (N₀ + k) u) Filter.atTop (𝓝 (ψ u)) := by
      simpa [Nat.add_comm] using
        (Filter.tendsto_add_atTop_iff_nat N₀).mpr (tendsto_dyadicApprox hconv u)
    have heq1 :
        (fun k : ℕ ↦ ((ψ N₀ : EReal) - erealDyadicApprox ψ (N₀ + k) (u : EReal)).toENNReal) =
        fun k : ℕ ↦ ENNReal.ofReal (ψ N₀ - dyadicApprox ψ (N₀ + k) u) := by
      ext k
      exact hcoe_sub (ψ N₀) (dyadicApprox ψ (N₀ + k) u)
    have heq2 : ((ψ N₀ : EReal) - erealConvexExt ψ (u : EReal)).toENNReal =
        ENNReal.ofReal (ψ N₀ - ψ u) :=
      hcoe_sub (ψ N₀) (ψ u)
    rw [heq1, heq2]
    exact hcont.tendsto.comp hlim_real
  | top => exact absurd hy (by simp)

/-- Antitonicity of `erealDyadicApprox ψ N y` in $N$ for $y \le N_0$. -/
theorem erealDyadicApprox_succ_le {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {N₀ : ℕ} {y : EReal} (hy : y ≤ (N₀ : EReal)) (N : ℕ) (hN : N₀ ≤ N) :
    erealDyadicApprox ψ (N + 1) y ≤ erealDyadicApprox ψ N y := by
  induction y with
  | bot =>
    dsimp only [erealDyadicApprox]
    refine EReal.coe_le_coe_iff.mpr (hmono ?_)
    push_cast
    linarith
  | coe u =>
    have huN : u ≤ (N : ℝ) := (EReal.coe_le_coe_iff.mp hy).trans (Nat.cast_le.mpr hN)
    dsimp only [erealDyadicApprox]
    refine EReal.coe_le_coe_iff.mpr (convexOn_le_dyadicApprox
      (dyadicApprox_convexOn hconv hmono (N + 1)) (dyadicApprox_monotone hconv hmono (N + 1))
      N (fun m hm ↦ ?_) huN)
    have hm' : 2 ^ (N + 1) + 2 * m ≤ dyadicCount (N + 1) := by
      dsimp only [dyadicCount] at hm ⊢
      rw [pow_succ]
      nlinarith [Nat.one_le_pow N 2 (by norm_num)]
    rw [← dyadicGrid_refine N m, dyadicApprox_eval_grid ψ (N + 1) _ hm']
  | top => exact absurd hy (by simp)

/-- Upper bound `erealDyadicApprox ψ (N₀ + k) y ≤ ψ N₀` for $y \le N_0$. -/
theorem erealDyadicApprox_le_coe {ψ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    (hmono : Monotone ψ) {N₀ : ℕ} {y : EReal} (hy : y ≤ (N₀ : EReal)) (k : ℕ) :
    erealDyadicApprox ψ (N₀ + k) y ≤ (ψ N₀ : EReal) := by
  have hanti : erealDyadicApprox ψ (N₀ + k) y ≤ erealDyadicApprox ψ N₀ y := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (erealDyadicApprox_succ_le hconv hmono hy (N₀ + k) (Nat.le_add_right N₀ k)).trans ih
  refine hanti.trans ?_
  induction y with
  | bot =>
    dsimp only [erealDyadicApprox]
    exact EReal.coe_le_coe_iff.mpr (hmono (by linarith [Nat.cast_nonneg (α := ℝ) N₀]))
  | coe u =>
    dsimp only [erealDyadicApprox]
    refine EReal.coe_le_coe_iff.mpr ?_
    calc
      dyadicApprox ψ N₀ u ≤ dyadicApprox ψ N₀ (N₀ : ℝ) :=
        dyadicApprox_monotone hconv hmono N₀ (EReal.coe_le_coe_iff.mp hy)
      _ = ψ (N₀ : ℝ) := by rw [← dyadicGrid_count N₀, dyadicApprox_eval_grid ψ N₀ _ le_rfl]
  | top => exact absurd hy (by simp)

end ConvexApprox

end
