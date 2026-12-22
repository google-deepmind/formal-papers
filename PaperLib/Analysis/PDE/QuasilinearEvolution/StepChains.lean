module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Frozen-Semigroup Step Chains and Duhamel/Commutator Integral Identities

This module develops finite-grid piecewise-constant approximations and frozen-semigroup step
chains for quasilinear evolution equations on a Banach-space scale `ι : Y →L[ℝ] X` with
topological isomorphism `S : Y ≃L[ℝ] X`. All declarations in this module are proved under
standard Lean axioms.

## Main declarations

* `PaperLib.QuasilinearEvolution.stepGridIndex`, `PaperLib.QuasilinearEvolution.stepPiece`,
  `PaperLib.QuasilinearEvolution.stepSubLen`: uniform time-grid index, piecewise-constant step
  function, and subinterval intersection length, with additivity, partitioning, and refinement
  identities.
* `PaperLib.QuasilinearEvolution.stepEvoX`, `PaperLib.QuasilinearEvolution.stepEvoY`:
  frozen-semigroup step chains on `X` and `Y`, with cocycle composition, growth bounds,
  intertwining, joint continuity, and grid-refinement invariance.
* `PaperLib.QuasilinearEvolution.stepEvoX_sub_self_eq_integral_left`,
  `PaperLib.QuasilinearEvolution.stepEvoX_sub_self_eq_integral_right`: left and right integral
  representations of `stepEvoX TX T N t s (ι y) - ι y` on `[s, t] ⊆ [0, T]`.
* `PaperLib.QuasilinearEvolution.S_stepEvoY_apply_eq_duhamel`: global Duhamel variation-of-constants
  identity for `S (stepEvoY TY T N t s y)` on `[s, t] ⊆ [0, T]`.
* `PaperLib.QuasilinearEvolution.stepEvoX_sub_stepEvoX_apply_eq_integral`: two-grid difference
  representation for two frozen-semigroup step chains via common grid refinement.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped Topology NNReal
open Filter MeasureTheory Set

open QuasilinearEvolution

namespace PaperLib.QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Grid subinterval lengths and piecewise step function -/

section GridStep

/-- Cell index in `{0, ..., N - 1}` assigned to `r : ℝ` on the uniform `N`-partition of
`[0, T]`. -/
def stepGridIndex (T : ℝ) (N : ℕ) (r : ℝ) : ℕ := min (N - 1) (Nat.floor (r * (N : ℝ) / T))

/-- Equational unfolding of `stepGridIndex`. -/
theorem stepGridIndex_def (T : ℝ) (N : ℕ) (r : ℝ) :
    stepGridIndex T N r = min (N - 1) (Nat.floor (r * (N : ℝ) / T)) := by rw [stepGridIndex]

/-- For `0 < N`, `stepGridIndex T N r` always lies below `N`. -/
theorem stepGridIndex_lt {T : ℝ} {N : ℕ} (hN : 0 < N) (r : ℝ) : stepGridIndex T N r < N := by
  rw [stepGridIndex_def]; exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN Nat.one_pos)

/-- On `[j * (T / N), (j + 1) * (T / N))` with `j < N` and `0 < T`, `stepGridIndex T N r = j`. -/
theorem stepGridIndex_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) {N j : ℕ} (hj : j < N) {r : ℝ}
    (hr : r ∈ Set.Ico ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N))) :
    stepGridIndex T N r = j := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le j) hj
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr0 : 0 ≤ r :=
    le_trans (mul_nonneg (Nat.cast_nonneg j) (div_nonneg hT.le hN_pos.le)) hr.1
  have hfloor : Nat.floor (r * (N : ℝ) / T) = j := by
    rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg hr0 hN_pos.le) hT.le)]
    refine ⟨(le_div_iff₀ hT).mpr ?_, (div_lt_iff₀ hT).mpr ?_⟩
    · calc (j : ℝ) * T = (j : ℝ) * (T / N) * N := by field_simp
        _ ≤ r * N := mul_le_mul_of_nonneg_right hr.1 hN_pos.le
    · calc r * N < ((j : ℝ) + 1) * (T / N) * N := mul_lt_mul_of_pos_right hr.2 hN_pos
        _ = ((j : ℝ) + 1) * T := by field_simp
  rw [stepGridIndex_def, hfloor]; exact min_eq_right (Nat.le_sub_one_of_lt hj)

/-- Refining a uniform grid by `k > 0` preserves cell assignments under `· / k`. -/
theorem stepGridIndex_refine {T : ℝ} (hT : 0 < T) {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (r : ℝ) : stepGridIndex T (k * N) r / k = stepGridIndex T N r := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [stepGridIndex_def, stepGridIndex_def]
  rcases lt_or_ge r 0 with hr | hr
  · have hx : r * (N : ℝ) / T ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hr.le hN_pos.le) hT.le
    have hkx : r * ((k * N : ℕ) : ℝ) / T ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hr.le (by positivity)) hT.le
    rw [Nat.floor_of_nonpos hx, Nat.floor_of_nonpos hkx, min_zero, min_zero, Nat.zero_div]
  · have hx0 : 0 ≤ r * (N : ℝ) / T := div_nonneg (mul_nonneg hr hN_pos.le) hT.le
    have hkx_eq : r * ((k * N : ℕ) : ℝ) / T = (k : ℝ) * (r * (N : ℝ) / T) := by push_cast; ring
    rcases lt_or_ge (r * (N : ℝ) / T) N with hlt | hge
    · set j := Nat.floor (r * (N : ℝ) / T)
      have hjN : j < N := (Nat.floor_lt hx0).mpr hlt
      have hlo : (j : ℝ) ≤ r * (N : ℝ) / T := Nat.floor_le hx0
      have hhi : r * (N : ℝ) / T < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hflo_lo : k * j ≤ Nat.floor (r * ((k * N : ℕ) : ℝ) / T) := by
        rw [hkx_eq]; exact Nat.le_floor (by push_cast; nlinarith)
      have hflo_lt : Nat.floor (r * ((k * N : ℕ) : ℝ) / T) < k * j + k := by
        rw [hkx_eq, Nat.floor_lt (mul_nonneg hk_pos.le hx0)]; push_cast; nlinarith
      have hflo_le : Nat.floor (r * ((k * N : ℕ) : ℝ) / T) ≤ k * N - 1 :=
        Nat.le_sub_one_of_lt (lt_of_lt_of_le hflo_lt (by nlinarith))
      rw [min_eq_right hflo_le, min_eq_right (Nat.le_sub_one_of_lt hjN)]
      set m := Nat.floor (r * ((k * N : ℕ) : ℝ) / T)
      rw [← Nat.add_sub_cancel' hflo_lo, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
    · have hflo_ge : N - 1 ≤ Nat.floor (r * (N : ℝ) / T) :=
        le_trans (Nat.sub_le N 1) (Nat.le_floor hge)
      have hkx_ge : ((k * N : ℕ) : ℝ) ≤ r * ((k * N : ℕ) : ℝ) / T := by
        rw [hkx_eq]; push_cast; nlinarith
      have hkflo_ge : k * N - 1 ≤ Nat.floor (r * ((k * N : ℕ) : ℝ) / T) :=
        le_trans (Nat.sub_le (k * N) 1) (Nat.le_floor hkx_ge)
      rw [min_eq_left hkflo_ge, min_eq_left hflo_ge]
      have hkN_eq : k * N = k * (N - 1) + k := by
        calc k * N = k * (N - 1 + 1) := by rw [Nat.sub_add_cancel hN]
          _ = k * (N - 1) + k := by simpa using Nat.mul_add k (N - 1) 1
      have hdecomp : k * N - 1 = k * (N - 1) + (k - 1) := by omega
      rw [hdecomp, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.sub_lt hk Nat.one_pos), add_zero]

/-- Piecewise-constant step function associated with `w : ℕ → α` on the uniform `N`-grid. -/
def stepPiece {α : Type*} (w : ℕ → α) (T : ℝ) (N : ℕ) (r : ℝ) : α := w (stepGridIndex T N r)

/-- Equational unfolding of `stepPiece`. -/
theorem stepPiece_def {α : Type*} (w : ℕ → α) (T : ℝ) (N : ℕ) (r : ℝ) :
    stepPiece w T N r = w (stepGridIndex T N r) := by rw [stepPiece]

/-- Simplification of `stepPiece` to evaluation at `stepGridIndex`. -/
@[simp]
theorem stepPiece_apply {α : Type*} (w : ℕ → α) (T : ℝ) (N : ℕ) (r : ℝ) :
    stepPiece w T N r = w (stepGridIndex T N r) := stepPiece_def w T N r

/-- On `[j * (T / N), (j + 1) * (T / N))` with `j < N` and `0 < T`, `stepPiece w T N r = w j`. -/
theorem stepPiece_eq_of_mem_Ico {α : Type*} (w : ℕ → α) {T : ℝ} (hT : 0 < T) {N j : ℕ}
    (hj : j < N) {r : ℝ} (hr : r ∈ Set.Ico ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N))) :
    stepPiece w T N r = w j := by rw [stepPiece_apply, stepGridIndex_eq_of_mem_Ico hT hj hr]

/-- Refining a uniform grid by `k > 0` leaves `stepPiece` invariant. -/
theorem stepPiece_refine {α : Type*} (w : ℕ → α) {T : ℝ} (hT : 0 < T) {N k : ℕ} (hN : 0 < N)
    (hk : 0 < k) (r : ℝ) :
    stepPiece (fun j ↦ w (j / k)) T (k * N) r = stepPiece w T N r := by
  simp only [stepPiece_apply, stepGridIndex_refine hT hN hk r]

/-- Length of the intersection `[s, t] ∩ [j * (T / N), (j + 1) * (T / N)]`. -/
def stepSubLen (T : ℝ) (N : ℕ) (s t : ℝ) (j : ℕ) : ℝ :=
  max 0 (min t (((j : ℝ) + 1) * (T / N)) - max s ((j : ℝ) * (T / N)))

/-- Equational unfolding of `stepSubLen`. -/
theorem stepSubLen_def (T : ℝ) (N : ℕ) (s t : ℝ) (j : ℕ) :
    stepSubLen T N s t j =
      max 0 (min t (((j : ℝ) + 1) * (T / N)) - max s ((j : ℝ) * (T / N))) := by rw [stepSubLen]

/-- Every subinterval length `stepSubLen T N s t j` is nonnegative. -/
theorem stepSubLen_nonneg (T : ℝ) (N : ℕ) (s t : ℝ) (j : ℕ) : 0 ≤ stepSubLen T N s t j := by
  rw [stepSubLen_def]; exact le_max_left _ _

/-- When `t ≤ s`, every subinterval length `stepSubLen T N s t j` vanishes. -/
theorem stepSubLen_of_le (T : ℝ) (N : ℕ) {s t : ℝ} (hts : t ≤ s) (j : ℕ) :
    stepSubLen T N s t j = 0 := by
  rw [stepSubLen_def, max_eq_left_iff]
  linarith [min_le_left t (((j : ℝ) + 1) * (T / N)), le_max_left s ((j : ℝ) * (T / N))]

/-- At equal endpoints `t = s`, `stepSubLen T N s s j = 0`. -/
@[simp]
theorem stepSubLen_self (T : ℝ) (N : ℕ) (s : ℝ) (j : ℕ) : stepSubLen T N s s j = 0 :=
  stepSubLen_of_le T N le_rfl j

/-- If `r ≤ j * (T / N)`, then `stepSubLen T N s r j = 0`. -/
theorem stepSubLen_eq_zero_of_le_left (T : ℝ) (N : ℕ) (s : ℝ) {r : ℝ} {j : ℕ}
    (hr : r ≤ (j : ℝ) * (T / N)) : stepSubLen T N s r j = 0 := by
  rw [stepSubLen_def, max_eq_left_iff]
  linarith [min_le_left r (((j : ℝ) + 1) * (T / N)), le_max_right s ((j : ℝ) * (T / N))]

/-- If `(j + 1) * (T / N) ≤ r`, then `stepSubLen T N r t j = 0`. -/
theorem stepSubLen_eq_zero_of_right_le (T : ℝ) (N : ℕ) (t : ℝ) {r : ℝ} {j : ℕ}
    (hr : ((j : ℝ) + 1) * (T / N) ≤ r) : stepSubLen T N r t j = 0 := by
  rw [stepSubLen_def, max_eq_left_iff]
  linarith [min_le_right t (((j : ℝ) + 1) * (T / N)), le_max_left r ((j : ℝ) * (T / N))]

private def clampInterval (s t u : ℝ) : ℝ := max s (min t u)

private lemma max_zero_min_sub_max_eq_clamp_sub {s t a b : ℝ} (hst : s ≤ t) (hab : a ≤ b) :
    max 0 (min t b - max s a) = clampInterval s t b - clampInterval s t a := by
  dsimp [clampInterval]
  rcases le_or_gt b s with hbs | hsb
  · rw [min_eq_right (hbs.trans hst), min_eq_right ((hab.trans hbs).trans hst),
      max_eq_left hbs, max_eq_left (hab.trans hbs), sub_self, max_eq_left]
    linarith [min_le_right t b, le_max_left s a]
  · rcases le_or_gt t a with hta | hat
    · rw [min_eq_left (hta.trans hab), min_eq_left hta, max_eq_right hst, sub_self, max_eq_left]
      linarith [min_le_left t b, le_max_right s a]
    · have h1 : s ≤ min t b := le_min hst hsb.le
      have hmax_a : max s (min t a) = max s a := by
        rcases le_or_gt t a with h | h
        · exfalso; linarith
        · rw [min_eq_right h.le]
      rw [max_eq_right h1, hmax_a, max_eq_right]
      exact sub_nonneg.mpr (max_le h1 (le_min hat.le hab))

private lemma stepSubLen_eq_clamp_sub {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {s t : ℝ} (hst : s ≤ t)
    (j : ℕ) :
    stepSubLen T N s t j =
      clampInterval s t (((j + 1 : ℕ) : ℝ) * (T / N)) - clampInterval s t ((j : ℝ) * (T / N)) := by
  rw [stepSubLen_def]
  have hab : (j : ℝ) * (T / N) ≤ ((j : ℝ) + 1) * (T / N) := by
    have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N); linarith
  simpa only [Nat.cast_add, Nat.cast_one] using max_zero_min_sub_max_eq_clamp_sub hst hab

/-- Summing `stepSubLen T N s t j` over `j ∈ Finset.range N` yields `t - s` when `0 < N` and
`0 ≤ s ≤ t ≤ T`. -/
theorem sum_stepSubLen {T : ℝ} {N : ℕ} (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) : (∑ j ∈ Finset.range N, stepSubLen T N s t j) = t - s := by
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum :
      (∑ j ∈ Finset.range N, stepSubLen T N s t j) =
        clampInterval s t ((N : ℝ) * (T / N)) - clampInterval s t ((0 : ℕ) * (T / N)) :=
    (Finset.sum_congr rfl fun j _ ↦ stepSubLen_eq_clamp_sub hT N hst j).trans
      (Finset.sum_range_sub (fun m : ℕ ↦ clampInterval s t ((m : ℝ) * (T / N))) N)
  rw [hsum, clampInterval, clampInterval, mul_div_cancel₀ T hN_ne, Nat.cast_zero, zero_mul,
    min_eq_left ht, max_eq_right hst, min_eq_right (hs.trans hst), max_eq_left hs]

/-- Additive splitting of `stepSubLen` at an intermediate point `r` with `s ≤ r ≤ t`. -/
theorem stepSubLen_add {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t)
    (j : ℕ) : stepSubLen T N s t j = stepSubLen T N r t j + stepSubLen T N s r j := by
  set a := (j : ℝ) * (T / N)
  set b := ((j : ℝ) + 1) * (T / N)
  have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  rw [stepSubLen_def, stepSubLen_def, stepSubLen_def]
  change max 0 (min t b - max s a) = max 0 (min t b - max r a) + max 0 (min r b - max s a)
  rcases le_or_gt r a with hra | har
  · have h1 : min r b ≤ max s a := (min_le_left r b).trans (hra.trans (le_max_right s a))
    rw [max_eq_left (sub_nonpos.mpr h1), add_zero, max_eq_right hra, max_eq_right (hsr.trans hra)]
  · rcases le_or_gt b r with hbr | hrb
    · have h1 : min t b ≤ max r a := (min_le_right t b).trans (hbr.trans (le_max_left r a))
      rw [max_eq_left (sub_nonpos.mpr h1), zero_add, min_eq_right (hbr.trans hrt), min_eq_right hbr]
    · rw [max_eq_left har.le, min_eq_left hrb.le]
      have hA : 0 ≤ min t b - r := sub_nonneg.mpr (le_min hrt hrb.le)
      have hB : 0 ≤ r - max s a := sub_nonneg.mpr (max_le hsr har.le)
      rw [show min t b - max s a = (min t b - r) + (r - max s a) by ring,
        max_eq_right (add_nonneg hA hB), max_eq_right hA, max_eq_right hB]

/-- At any split point `r` and indices `i < j`, either `stepSubLen T N r t i = 0` or
`stepSubLen T N s r j = 0`. -/
theorem stepSubLen_split_disjoint {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {s r t : ℝ} {i j : ℕ}
    (hij : i < j) : stepSubLen T N r t i = 0 ∨ stepSubLen T N s r j = 0 := by
  have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have hij_le : ((i : ℝ) + 1) * (T / N) ≤ (j : ℝ) * (T / N) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hTN
  rcases le_or_gt (((i : ℝ) + 1) * (T / N)) r with hir | hri
  · exact Or.inl (stepSubLen_eq_zero_of_right_le T N t hir)
  · exact Or.inr (stepSubLen_eq_zero_of_le_left T N s (hri.le.trans hij_le))

/-- For `0 < T`, `0 < N`, and `j < stepGridIndex T N r`, `stepSubLen T N r t j = 0`. -/
theorem stepSubLen_eq_zero_of_lt_stepGridIndex {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (t : ℝ) {r : ℝ} {j : ℕ} (hj : j < stepGridIndex T N r) : stepSubLen T N r t j = 0 := by
  have hfl_pos : 0 < Nat.floor (r * (N : ℝ) / T) := by
    rw [stepGridIndex_def] at hj
    exact lt_of_le_of_lt (Nat.zero_le j) (lt_of_lt_of_le hj (min_le_right _ _))
  have hrN_pos : 0 < r * (N : ℝ) / T := by
    by_contra hle; push Not at hle; rw [Nat.floor_of_nonpos hle] at hfl_pos
    exact lt_irrefl 0 hfl_pos
  have hle_fl : ((j + 1 : ℕ) : ℝ) ≤ r * (N : ℝ) / T := by
    rw [stepGridIndex_def] at hj
    have hj1 : j + 1 ≤ Nat.floor (r * (N : ℝ) / T) := lt_of_lt_of_le hj (min_le_right _ _)
    exact (by exact_mod_cast hj1 : ((j + 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le hrN_pos.le)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact stepSubLen_eq_zero_of_right_le T N t (by
    calc ((j : ℝ) + 1) * (T / N) = ((j + 1 : ℕ) : ℝ) * (T / N) := by push_cast; rfl
      _ ≤ (r * (N : ℝ) / T) * (T / N) :=
          mul_le_mul_of_nonneg_right hle_fl (div_nonneg hT.le hN_pos.le)
      _ = r := by field_simp)

/-- For `0 < T`, `0 < N`, `r ≤ T`, and `stepGridIndex T N r < j`, `stepSubLen T N s r j = 0`. -/
theorem stepSubLen_eq_zero_of_stepGridIndex_lt {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (s : ℝ) {r : ℝ} (hr : r ≤ T) {j : ℕ} (hj : stepGridIndex T N r < j) :
    stepSubLen T N s r j = 0 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases le_or_gt r 0 with hr0 | hr0
  · exact stepSubLen_eq_zero_of_le_left T N s
      (hr0.trans (mul_nonneg (Nat.cast_nonneg j) (div_nonneg hT.le hN_pos.le)))
  · have hle : r * (N : ℝ) / T ≤ (j : ℝ) := by
      rw [stepGridIndex_def] at hj
      rcases lt_or_ge (r * (N : ℝ) / T) N with hlt | hge
      · have hfl_lt : Nat.floor (r * (N : ℝ) / T) < j := by
          rwa [min_eq_right (Nat.le_sub_one_of_lt ((Nat.floor_lt (by positivity)).mpr hlt))] at hj
        exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (hfl_lt : _ + 1 ≤ j))
      · have hN_le : N ≤ j := by
          have h1 : N - 1 ≤ Nat.floor (r * (N : ℝ) / T) :=
            le_trans (Nat.sub_le N 1) (Nat.le_floor hge)
          rw [min_eq_left h1] at hj; omega
        calc r * (N : ℝ) / T ≤ T * (N : ℝ) / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr hN_pos.le) hT.le
          _ = (N : ℝ) := by field_simp
          _ ≤ (j : ℝ) := by exact_mod_cast hN_le
    exact stepSubLen_eq_zero_of_le_left T N s (by
      calc r = (r * (N : ℝ) / T) * (T / N) := by field_simp
        _ ≤ (j : ℝ) * (T / N) := mul_le_mul_of_nonneg_right hle (div_nonneg hT.le hN_pos.le))

/-- When `r₁ ≤ r₂` lie inside `[j * (T / N), (j + 1) * (T / N)]`, index `j` has length
`r₂ - r₁` and every `i ≠ j` has length `0`. -/
theorem stepSubLen_eq_of_subinterval {T : ℝ} (hT : 0 ≤ T) (N j : ℕ) {r₁ r₂ : ℝ}
    (h₁ : (j : ℝ) * (T / N) ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ ((j : ℝ) + 1) * (T / N)) :
    stepSubLen T N r₁ r₂ j = r₂ - r₁ ∧ ∀ i : ℕ, i ≠ j → stepSubLen T N r₁ r₂ i = 0 := by
  have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  refine ⟨by rw [stepSubLen_def, min_eq_left h₂, max_eq_left h₁,
    max_eq_right (sub_nonneg.mpr h₁₂)], fun i hi ↦ ?_⟩
  rcases lt_or_gt_of_ne hi with hij | hji
  · exact stepSubLen_eq_zero_of_right_le T N r₂ (r := r₁)
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hTN).trans h₁)
  · exact stepSubLen_eq_zero_of_le_left T N r₁
      (h₂.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hji) hTN))

/-- Summing `stepSubLen` over a block of `k` refined subcells recovers the coarse cell length. -/
theorem stepSubLen_refine {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {k : ℕ} (hk : 0 < k) {s t : ℝ}
    (hst : s ≤ t) (j : ℕ) :
    (∑ q ∈ Finset.range k, stepSubLen T (k * N) s t (k * j + q)) = stepSubLen T N s t j := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcongr :
      (∑ q ∈ Finset.range k, stepSubLen T (k * N) s t (k * j + q)) =
        ∑ q ∈ Finset.range k,
          (clampInterval s t (((k * j + (q + 1) : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ))) -
            clampInterval s t (((k * j + q : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ)))) :=
    Finset.sum_congr rfl fun q _ ↦ by
      simpa only [add_assoc] using stepSubLen_eq_clamp_sub hT (k * N) hst (k * j + q)
  have hsum :
      (∑ q ∈ Finset.range k, stepSubLen T (k * N) s t (k * j + q)) =
        clampInterval s t (((k * j + k : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ))) -
          clampInterval s t (((k * j : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ))) :=
    hcongr.trans (Finset.sum_range_sub
      (fun q : ℕ ↦ clampInterval s t (((k * j + q : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ)))) k)
  have h1 : (((k * j + k : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ))) = ((j + 1 : ℕ) : ℝ) * (T / N) := by
    push_cast; field_simp [hk_ne]
  have h0 : (((k * j : ℕ) : ℝ) * (T / ((k * N : ℕ) : ℝ))) = (j : ℝ) * (T / N) := by
    push_cast; field_simp [hk_ne]
  rw [hsum, h1, h0, ← stepSubLen_eq_clamp_sub hT N hst j]

end GridStep

/-! ### 2. Frozen-semigroup step chains `stepEvoX` and `stepEvoY` -/

section StepEvo

private def stepEvoPrefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) (t s : ℝ) (m : ℕ) : E →L[ℝ] E :=
  (List.range m).foldl
    (fun acc j ↦ (TE j).realOperator (stepSubLen T N s t j) ∘L acc)
    (ContinuousLinearMap.id ℝ E)

private lemma stepEvoPrefix_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) (t s : ℝ) :
    stepEvoPrefix TE T N t s 0 = 1 :=
  rfl

private lemma stepEvoPrefix_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) (t s : ℝ) (m : ℕ) :
    stepEvoPrefix TE T N t s (m + 1) =
      (TE m).realOperator (stepSubLen T N s t m) ∘L stepEvoPrefix TE T N t s m := by
  simp only [stepEvoPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private lemma stepEvoPrefix_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) {t s : ℝ} (hts : t ≤ s) :
    ∀ m : ℕ, stepEvoPrefix TE T N t s m = 1
  | 0 => stepEvoPrefix_zero TE T N t s
  | m + 1 => by
      rw [stepEvoPrefix_succ, stepSubLen_of_le T N hts m, (TE m).realOperator_zero,
        stepEvoPrefix_of_le TE T N hts m]; rfl

private lemma stepEvoPrefix_eq_id_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) {t s : ℝ} {m : ℕ}
    (hs : (m : ℝ) * (T / N) ≤ s) (hT : 0 ≤ T) : stepEvoPrefix TE T N t s m = 1 := by
  induction m with
  | zero => exact stepEvoPrefix_zero TE T N t s
  | succ m ih =>
      have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
      rw [Nat.cast_add, Nat.cast_one] at hs
      have hm_le : (m : ℝ) * (T / N) ≤ s :=
        (by linarith : (m : ℝ) * (T / N) ≤ ((m : ℝ) + 1) * (T / N)).trans hs
      rw [stepEvoPrefix_succ, stepSubLen_eq_zero_of_right_le T N t hs,
        (TE m).realOperator_zero, ih hm_le]; rfl

private lemma stepEvoPrefix_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {s r t : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t) :
    ∀ m : ℕ, stepEvoPrefix TE T N t r m ∘L stepEvoPrefix TE T N r s m =
      stepEvoPrefix TE T N t s m
  | 0 => by simp only [stepEvoPrefix_zero]; rfl
  | m + 1 => by
      rw [stepEvoPrefix_succ, stepEvoPrefix_succ, stepEvoPrefix_succ]
      rcases le_or_gt r ((m : ℝ) * (T / N)) with hrm | hmr
      · have hsr0 : stepSubLen T N s r m = 0 := stepSubLen_eq_zero_of_le_left T N s hrm
        have hst_len : stepSubLen T N s t m = stepSubLen T N r t m := by
          rw [stepSubLen_add hT N hsr hrt m, hsr0, add_zero]
        rw [hsr0, (TE m).realOperator_zero, hst_len]
        ext x
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        exact congrArg ((TE m).realOperator (stepSubLen T N r t m))
          (DFunLike.congr_fun (stepEvoPrefix_comp TE hT N hsr hrt m) x)
      · have hid : stepEvoPrefix TE T N t r m = 1 := stepEvoPrefix_eq_id_of_le TE T N hmr.le hT
        have hadd : (TE m).realOperator (stepSubLen T N r t m) ∘L
            (TE m).realOperator (stepSubLen T N s r m) =
            (TE m).realOperator (stepSubLen T N s t m) := by
          rw [stepSubLen_add hT N hsr hrt m, (TE m).realOperator_add _ _
            (stepSubLen_nonneg T N r t m) (stepSubLen_nonneg T N s r m)]
        have ih := stepEvoPrefix_comp TE hT N hsr hrt m
        rw [hid, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at ih
        rw [hid, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
        ext x
        simp only [ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.comp_apply, hadd, ih]

private lemma norm_stepEvoPrefix_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) (t s : ℝ) {ω : ℝ} :
    ∀ m : ℕ, (∀ j < m, ∀ τ : ℝ≥0, ‖TE j τ‖ ≤ Real.exp (ω * (τ : ℝ))) →
      ‖stepEvoPrefix TE T N t s m‖ ≤ Real.exp (ω * ∑ j ∈ Finset.range m, stepSubLen T N s t j)
  | 0, _ => by
      simp only [stepEvoPrefix_zero, Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero,
        ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
  | m + 1, hbound => by
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have h_op : ‖(TE m).realOperator (stepSubLen T N s t m)‖ ≤
          Real.exp (ω * stepSubLen T N s t m) := by
        rw [StronglyContinuousSemigroup.realOperator_def]
        simpa [Real.coe_toNNReal _ (stepSubLen_nonneg T N s t m)] using
          hbound m hm_lt (stepSubLen T N s t m).toNNReal
      have h_ih := norm_stepEvoPrefix_le TE T N t s m fun j hj ↦ hbound j (hj.trans hm_lt)
      rw [stepEvoPrefix_succ, Finset.sum_range_succ, mul_add, Real.exp_add]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul h_op h_ih (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_comm _ _))

private lemma norm_map_stepEvoPrefix_apply_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (TE : ℕ → StronglyContinuousSemigroup E) (Φ : E → F) (T : ℝ) (N : ℕ) (t s : ℝ) {ω : ℝ} :
    ∀ m : ℕ,
      (∀ j < m, ∀ (τ : ℝ≥0) (e : E), ‖Φ (TE j τ e)‖ ≤ Real.exp (ω * (τ : ℝ)) * ‖Φ e‖) →
      ∀ e : E, ‖Φ (stepEvoPrefix TE T N t s m e)‖ ≤
        Real.exp (ω * ∑ j ∈ Finset.range m, stepSubLen T N s t j) * ‖Φ e‖
  | 0, _, e => by simp [stepEvoPrefix_zero, ContinuousLinearMap.one_def]
  | m + 1, hbound, e => by
      have hm_lt : m < m + 1 := Nat.lt_succ_self m
      have h_step := hbound m hm_lt (stepSubLen T N s t m).toNNReal (stepEvoPrefix TE T N t s m e)
      rw [← StronglyContinuousSemigroup.realOperator_def,
        Real.coe_toNNReal _ (stepSubLen_nonneg T N s t m)] at h_step
      have h_ih := norm_map_stepEvoPrefix_apply_le TE Φ T N t s m
        (fun j hj ↦ hbound j (hj.trans hm_lt)) e
      rw [stepEvoPrefix_succ, ContinuousLinearMap.comp_apply, Finset.sum_range_succ, mul_add,
        Real.exp_add]
      exact h_step.trans ((mul_le_mul_of_nonneg_left h_ih (Real.exp_nonneg _)).trans_eq (by ring))

private lemma continuousOn_stepEvoPrefix_comp {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace Z]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) {K : Set Z}
    {f g : Z → ℝ} {h : Z → E} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hh : ContinuousOn h K) :
    ∀ m : ℕ, ContinuousOn (fun z ↦ stepEvoPrefix TE T N (f z) (g z) m (h z)) K
  | 0 => by simpa [stepEvoPrefix_zero, ContinuousLinearMap.one_def] using hh
  | m + 1 => by
      have hlen : ContinuousOn (fun z ↦ stepSubLen T N (g z) (f z) m) K :=
        ContinuousOn.sup continuousOn_const
          ((ContinuousOn.inf hf continuousOn_const).sub (ContinuousOn.sup hg continuousOn_const))
      exact ((TE m).continuousOn_realOperator_apply hlen
        (continuousOn_stepEvoPrefix_comp TE T N hf hg hh m)).congr fun z _ ↦ by
          rw [stepEvoPrefix_succ]; rfl

private lemma stepEvoPrefix_eq_of_subinterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (TE : ℕ → StronglyContinuousSemigroup E) {T : ℝ} (hT : 0 ≤ T)
    (N j : ℕ) {r₁ r₂ : ℝ} (h₁ : (j : ℝ) * (T / N) ≤ r₁) (h₁₂ : r₁ ≤ r₂)
    (h₂ : r₂ ≤ ((j : ℝ) + 1) * (T / N)) :
    ∀ m : ℕ, j < m → stepEvoPrefix TE T N r₂ r₁ m = (TE j).realOperator (r₂ - r₁)
  | 0, hjm => absurd hjm (Nat.not_lt_zero j)
  | m + 1, hjm => by
      have hsub := stepSubLen_eq_of_subinterval hT N j h₁ h₁₂ h₂
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hjm' | rfl
      · rw [stepEvoPrefix_succ, hsub.2 m hjm'.ne', (TE m).realOperator_zero,
          stepEvoPrefix_eq_of_subinterval TE hT N j h₁ h₁₂ h₂ m hjm']; rfl
      · rw [stepEvoPrefix_succ, hsub.1, stepEvoPrefix_eq_id_of_le TE T N h₁ hT]; rfl

private lemma stepEvoPrefix_refine_block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) (T : ℝ) (N : ℕ) {k : ℕ} (hk : 0 < k)
    (t s : ℝ) (m : ℕ) :
    ∀ r ≤ k,
      stepEvoPrefix (fun j ↦ TE (j / k)) T (k * N) t s (k * m + r) =
        (TE m).realOperator (∑ q ∈ Finset.range r, stepSubLen T (k * N) s t (k * m + q)) ∘L
          stepEvoPrefix (fun j ↦ TE (j / k)) T (k * N) t s (k * m)
  | 0, _ => by simp [Finset.range_zero, (TE m).realOperator_zero]
  | r + 1, hrk => by
      have ih := stepEvoPrefix_refine_block TE T N hk t s m r (Nat.le_of_succ_le hrk)
      have hdiv : (k * m + r) / k = m := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.lt_of_succ_le hrk), add_zero]
      rw [← Nat.add_assoc, stepEvoPrefix_succ, hdiv, ih, Finset.sum_range_succ, add_comm
        (∑ q ∈ Finset.range r, stepSubLen T (k * N) s t (k * m + q))]
      have h1 : 0 ≤ stepSubLen T (k * N) s t (k * m + r) := stepSubLen_nonneg _ _ _ _ _
      have h2 : 0 ≤ ∑ q ∈ Finset.range r, stepSubLen T (k * N) s t (k * m + q) :=
        Finset.sum_nonneg fun q _ ↦ stepSubLen_nonneg _ _ _ _ _
      ext e
      simp only [ContinuousLinearMap.comp_apply]
      rw [← ContinuousLinearMap.comp_apply, ← (TE m).realOperator_add _ _ h1 h2]

private lemma stepEvoPrefix_refine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (TE : ℕ → StronglyContinuousSemigroup E) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {k : ℕ} (hk : 0 < k)
    (t s : ℝ) :
    ∀ m : ℕ, stepEvoPrefix (fun j ↦ TE (j / k)) T (k * N) t s (k * m) = stepEvoPrefix TE T N t s m
  | 0 => by simp only [Nat.mul_zero, stepEvoPrefix_zero]
  | m + 1 => by
      rcases le_or_gt t s with hts | hst
      · rw [stepEvoPrefix_of_le _ _ _ hts, stepEvoPrefix_of_le _ _ _ hts]
      · rw [Nat.mul_succ, stepEvoPrefix_refine_block TE T N hk t s m k le_rfl,
          stepSubLen_refine hT N hk hst.le m, stepEvoPrefix_refine TE hT N hk t s m,
          ← stepEvoPrefix_succ]

/-- Frozen-semigroup step chain on `X` from time `s` to `t` over `[0, T]` with `N` cells. -/
def stepEvoX {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (t s : ℝ) : X →L[ℝ] X :=
  (List.range N).foldl
    (fun acc j ↦ (TX j).realOperator (stepSubLen T N s t j) ∘L acc)
    (ContinuousLinearMap.id ℝ X)

/-- Frozen-semigroup step chain on `Y` from time `s` to `t` over `[0, T]` with `N` cells. -/
def stepEvoY {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (t s : ℝ) : Y →L[ℝ] Y :=
  (List.range N).foldl
    (fun acc j ↦ (TY j).realOperator (stepSubLen T N s t j) ∘L acc)
    (ContinuousLinearMap.id ℝ Y)

/-- Equational unfolding of `stepEvoX`. -/
theorem stepEvoX_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (t s : ℝ) :
    stepEvoX TX T N t s =
      (List.range N).foldl (fun acc j ↦ (TX j).realOperator (stepSubLen T N s t j) ∘L acc) 1 := by
  rw [stepEvoX, ContinuousLinearMap.one_def]

/-- Equational unfolding of `stepEvoY`. -/
theorem stepEvoY_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (t s : ℝ) :
    stepEvoY TY T N t s =
      (List.range N).foldl (fun acc j ↦ (TY j).realOperator (stepSubLen T N s t j) ∘L acc) 1 := by
  rw [stepEvoY, ContinuousLinearMap.one_def]

private lemma stepEvoX_eq_prefix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (t s : ℝ) :
    stepEvoX TX T N t s = stepEvoPrefix TX T N t s N := by
  rw [stepEvoX_def, stepEvoPrefix, ContinuousLinearMap.one_def]

private lemma stepEvoY_eq_prefix {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (t s : ℝ) :
    stepEvoY TY T N t s = stepEvoPrefix TY T N t s N := by
  rw [stepEvoY_def, stepEvoPrefix, ContinuousLinearMap.one_def]

section StepEvoProps

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- When `t ≤ s`, `stepEvoX TX T N t s = 1`. -/
theorem stepEvoX_of_le (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) {t s : ℝ}
    (hts : t ≤ s) : stepEvoX TX T N t s = 1 := by
  rw [stepEvoX_eq_prefix, stepEvoPrefix_of_le TX T N hts N]

/-- When `t ≤ s`, `stepEvoY TY T N t s = 1`. -/
theorem stepEvoY_of_le (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) {t s : ℝ}
    (hts : t ≤ s) : stepEvoY TY T N t s = 1 := by
  rw [stepEvoY_eq_prefix, stepEvoPrefix_of_le TY T N hts N]

/-- At equal times `t = s`, `stepEvoX TX T N s s = 1`. -/
theorem stepEvoX_self (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (s : ℝ) :
    stepEvoX TX T N s s = 1 := stepEvoX_of_le TX T N le_rfl

/-- At equal times `t = s`, `stepEvoY TY T N s s = 1`. -/
theorem stepEvoY_self (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (s : ℝ) :
    stepEvoY TY T N s s = 1 := stepEvoY_of_le TY T N le_rfl

/-- Pointwise evaluation of `stepEvoX` at equal times. -/
@[simp]
theorem stepEvoX_self_apply (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (s : ℝ)
    (x : X) : stepEvoX TX T N s s x = x := by rw [stepEvoX_self]; rfl

/-- Pointwise evaluation of `stepEvoY` at equal times. -/
@[simp]
theorem stepEvoY_self_apply (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (s : ℝ)
    (y : Y) : stepEvoY TY T N s s y = y := by rw [stepEvoY_self]; rfl

/-- On `[j * (T / N), (j + 1) * (T / N)]`, `stepEvoX TX T N r₂ r₁ = (TX j).realOperator
(r₂ - r₁)`. -/
theorem stepEvoX_eq_of_subinterval (TX : ℕ → StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) {N j : ℕ} (hj : j < N) {r₁ r₂ : ℝ} (h₁ : (j : ℝ) * (T / N) ≤ r₁)
    (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ ((j : ℝ) + 1) * (T / N)) :
    stepEvoX TX T N r₂ r₁ = (TX j).realOperator (r₂ - r₁) := by
  rw [stepEvoX_eq_prefix, stepEvoPrefix_eq_of_subinterval TX hT N j h₁ h₁₂ h₂ N hj]

/-- On `[j * (T / N), (j + 1) * (T / N)]`, `stepEvoY TY T N r₂ r₁ = (TY j).realOperator
(r₂ - r₁)`. -/
theorem stepEvoY_eq_of_subinterval (TY : ℕ → StronglyContinuousSemigroup Y) {T : ℝ}
    (hT : 0 ≤ T) {N j : ℕ} (hj : j < N) {r₁ r₂ : ℝ} (h₁ : (j : ℝ) * (T / N) ≤ r₁)
    (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ ((j : ℝ) + 1) * (T / N)) :
    stepEvoY TY T N r₂ r₁ = (TY j).realOperator (r₂ - r₁) := by
  rw [stepEvoY_eq_prefix, stepEvoPrefix_eq_of_subinterval TY hT N j h₁ h₁₂ h₂ N hj]

/-- Evolution cocycle composition law for `stepEvoX` on `s ≤ r ≤ t`. -/
theorem stepEvoX_comp (TX : ℕ → StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) :
    stepEvoX TX T N t r ∘L stepEvoX TX T N r s = stepEvoX TX T N t s := by
  simp only [stepEvoX_eq_prefix]; exact stepEvoPrefix_comp TX hT N hsr hrt N

/-- Pointwise cocycle composition law for `stepEvoX` on `s ≤ r ≤ t`. -/
theorem stepEvoX_comp_apply (TX : ℕ → StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) (x : X) :
    stepEvoX TX T N t r (stepEvoX TX T N r s x) = stepEvoX TX T N t s x :=
  DFunLike.congr_fun (stepEvoX_comp TX hT N hsr hrt) x

/-- Evolution cocycle composition law for `stepEvoY` on `s ≤ r ≤ t`. -/
theorem stepEvoY_comp (TY : ℕ → StronglyContinuousSemigroup Y) {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) :
    stepEvoY TY T N t r ∘L stepEvoY TY T N r s = stepEvoY TY T N t s := by
  simp only [stepEvoY_eq_prefix]; exact stepEvoPrefix_comp TY hT N hsr hrt N

/-- Pointwise cocycle composition law for `stepEvoY` on `s ≤ r ≤ t`. -/
theorem stepEvoY_comp_apply (TY : ℕ → StronglyContinuousSemigroup Y) {T : ℝ} (hT : 0 ≤ T)
    (N : ℕ) {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) (y : Y) :
    stepEvoY TY T N t r (stepEvoY TY T N r s y) = stepEvoY TY T N t s y :=
  DFunLike.congr_fun (stepEvoY_comp TY hT N hsr hrt) y

/-- Exponential operator-norm bound for `stepEvoX` on `[s, t] ⊆ [0, T]`. -/
theorem norm_stepEvoX_le (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) {N : ℕ}
    {ω : ℝ} (hbound : ∀ j < N, ∀ τ : ℝ≥0, ‖TX j τ‖ ≤ Real.exp (ω * (τ : ℝ)))
    (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖stepEvoX TX T N t s‖ ≤ Real.exp (ω * (t - s)) := by
  rw [stepEvoX_eq_prefix, ← sum_stepSubLen hN hs hst ht]
  exact norm_stepEvoPrefix_le TX T N t s N hbound

/-- Embedding intertwining of `stepEvoY` and `stepEvoX` along `ι : Y →L[ℝ] X`. -/
theorem map_stepEvoY_apply (ι : Y →L[ℝ] X) (TX : ℕ → StronglyContinuousSemigroup X)
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ)
    (hinter : ∀ j < N, ∀ (τ : ℝ≥0) (y : Y), ι (TY j τ y) = TX j τ (ι y))
    (t s : ℝ) (y : Y) : ι (stepEvoY TY T N t s y) = stepEvoX TX T N t s (ι y) := by
  simp only [stepEvoY_eq_prefix, stepEvoX_eq_prefix]
  suffices h : ∀ m ≤ N, ι (stepEvoPrefix TY T N t s m y) = stepEvoPrefix TX T N t s m (ι y) from
    h N le_rfl
  intro m hm
  induction m with
  | zero => simp [stepEvoPrefix_zero, ContinuousLinearMap.one_def]
  | succ m ih =>
      rw [stepEvoPrefix_succ, stepEvoPrefix_succ, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, StronglyContinuousSemigroup.realOperator_def,
        StronglyContinuousSemigroup.realOperator_def, hinter m (Nat.lt_of_succ_le hm),
        ih (Nat.le_of_succ_le hm)]

/-- Exponential `S`-norm growth bound for `stepEvoY` on `[s, t] ⊆ [0, T]`. -/
theorem norm_S_stepEvoY_apply_le (S : Y ≃L[ℝ] X) (TY : ℕ → StronglyContinuousSemigroup Y)
    (T : ℝ) {N : ℕ} {ω_Y : ℝ}
    (hbound : ∀ j < N, ∀ (τ : ℝ≥0) (y : Y), ‖S (TY j τ y)‖ ≤ Real.exp (ω_Y * (τ : ℝ)) * ‖S y‖)
    (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (y : Y) :
    ‖S (stepEvoY TY T N t s y)‖ ≤ Real.exp (ω_Y * (t - s)) * ‖S y‖ := by
  rw [stepEvoY_eq_prefix, ← sum_stepSubLen hN hs hst ht]
  exact norm_map_stepEvoPrefix_apply_le TY S T N t s N hbound y

/-- General `ContinuousOn` composition for `stepEvoX`. -/
theorem continuousOn_stepEvoX_comp [CompleteSpace X] {Z : Type*} [TopologicalSpace Z]
    (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) {K : Set Z}
    {f g : Z → ℝ} {h : Z → X} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hh : ContinuousOn h K) : ContinuousOn (fun z ↦ stepEvoX TX T N (f z) (g z) (h z)) K := by
  simpa only [stepEvoX_eq_prefix] using continuousOn_stepEvoPrefix_comp TX T N hf hg hh N

/-- General `ContinuousOn` composition for `stepEvoY`. -/
theorem continuousOn_stepEvoY_comp [CompleteSpace Y] {Z : Type*} [TopologicalSpace Z]
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) {K : Set Z}
    {f g : Z → ℝ} {h : Z → Y} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hh : ContinuousOn h K) : ContinuousOn (fun z ↦ stepEvoY TY T N (f z) (g z) (h z)) K := by
  simpa only [stepEvoY_eq_prefix] using continuousOn_stepEvoPrefix_comp TY T N hf hg hh N

/-- Global joint continuity of `(t, s) ↦ stepEvoX TX T N t s x` on `ℝ × ℝ`. -/
theorem continuous_stepEvoX_apply [CompleteSpace X]
    (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (x : X) :
    Continuous (fun p : ℝ × ℝ ↦ stepEvoX TX T N p.1 p.2 x) :=
  continuousOn_univ.mp (continuousOn_stepEvoX_comp TX T N continuous_fst.continuousOn
    continuous_snd.continuousOn continuousOn_const)

/-- Joint continuity of `(t, s) ↦ stepEvoX TX T N t s x` on `{p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧
p.1 ≤ T}`. -/
theorem continuousOn_stepEvoX_apply [CompleteSpace X]
    (TX : ℕ → StronglyContinuousSemigroup X) (T : ℝ) (N : ℕ) (x : X) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stepEvoX TX T N p.1 p.2 x)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} :=
  (continuous_stepEvoX_apply TX T N x).continuousOn

/-- Global joint continuity of `(t, s) ↦ stepEvoY TY T N t s y` on `ℝ × ℝ`. -/
theorem continuous_stepEvoY_apply [CompleteSpace Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (y : Y) :
    Continuous (fun p : ℝ × ℝ ↦ stepEvoY TY T N p.1 p.2 y) :=
  continuousOn_univ.mp (continuousOn_stepEvoY_comp TY T N continuous_fst.continuousOn
    continuous_snd.continuousOn continuousOn_const)

/-- Joint continuity of `(t, s) ↦ stepEvoY TY T N t s y` on `{p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧
p.1 ≤ T}`. -/
theorem continuousOn_stepEvoY_apply [CompleteSpace Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) (T : ℝ) (N : ℕ) (y : Y) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stepEvoY TY T N p.1 p.2 y)
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} :=
  (continuous_stepEvoY_apply TY T N y).continuousOn

/-- Grid-refinement invariance for `stepEvoX`. -/
theorem stepEvoX_refine (TX : ℕ → StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    {k : ℕ} (hk : 0 < k) (t s : ℝ) :
    stepEvoX (fun j ↦ TX (j / k)) T (k * N) t s = stepEvoX TX T N t s := by
  simp only [stepEvoX_eq_prefix]; exact stepEvoPrefix_refine TX hT N hk t s N

/-- Grid-refinement invariance for `stepEvoY`. -/
theorem stepEvoY_refine (TY : ℕ → StronglyContinuousSemigroup Y) {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    {k : ℕ} (hk : 0 < k) (t s : ℝ) :
    stepEvoY (fun j ↦ TY (j / k)) T (k * N) t s = stepEvoY TY T N t s := by
  simp only [stepEvoY_eq_prefix]; exact stepEvoPrefix_refine TY hT N hk t s N

end StepEvoProps

end StepEvo

/-! ### 3. Integral and Duhamel identities on `[s, t] ⊆ [0, T]` -/

section IntegralIdentities

section PartitionHelpers

private def gridPt (T : ℝ) (N : ℕ) (s t : ℝ) (m : ℕ) : ℝ := max s (min t ((m : ℝ) * (T / N)))

private lemma gridPt_zero {T : ℝ} (N : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gridPt T N s t 0 = s := by
  simp only [gridPt, Nat.cast_zero, zero_mul, min_eq_right (hs.trans hst), max_eq_left hs]

private lemma gridPt_eq_right {T : ℝ} {N : ℕ} (hN : 0 < N) {s t : ℝ} (hst : s ≤ t)
    (ht : t ≤ T) : gridPt T N s t N = t := by
  simp only [gridPt, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne'), min_eq_left ht,
    max_eq_right hst]

private lemma gridPt_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (s t : ℝ) (m : ℕ) :
    gridPt T N s t m ≤ gridPt T N s t (m + 1) := by
  have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  exact max_le_max le_rfl (min_le_min le_rfl (by push_cast; linarith))

private lemma gridPt_mem_Icc (T : ℝ) (N : ℕ) {s t : ℝ} (hst : s ≤ t) (m : ℕ) :
    gridPt T N s t m ∈ Set.Icc s t :=
  ⟨le_max_left _ _, max_le hst (min_le_left _ _)⟩

private lemma gridPt_subinterval_bounds {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {s t : ℝ} (hst : s ≤ t)
    {m : ℕ} (hlt : gridPt T N s t m < gridPt T N s t (m + 1)) :
    (m : ℝ) * (T / N) ≤ gridPt T N s t m ∧ gridPt T N s t (m + 1) ≤ ((m : ℝ) + 1) * (T / N) := by
  have hTN : 0 ≤ T / N := div_nonneg hT (Nat.cast_nonneg N)
  have hm_le : (m : ℝ) * (T / N) ≤ ((m + 1 : ℕ) : ℝ) * (T / N) := by push_cast; linarith
  have hmt : (m : ℝ) * (T / N) < t := by
    by_contra hle; push Not at hle
    have ha : gridPt T N s t m = t := by simp only [gridPt, min_eq_left hle, max_eq_right hst]
    have hb : gridPt T N s t (m + 1) = t := by
      simp only [gridPt, min_eq_left (hle.trans hm_le), max_eq_right hst]
    linarith
  have hsm : s < ((m : ℝ) + 1) * (T / N) := by
    by_contra hle; push Not at hle
    have ha : gridPt T N s t m = s := max_eq_left ((min_le_right _ _).trans
      ((by simpa using hm_le : (m : ℝ) * (T / N) ≤ ((m : ℝ) + 1) * (T / N)).trans hle))
    have hb : gridPt T N s t (m + 1) = s := by
      dsimp [gridPt]; push_cast; exact max_eq_left ((min_le_right _ _).trans hle)
    linarith
  exact ⟨by dsimp [gridPt]; rw [min_eq_right hmt.le]; exact le_max_right _ _,
    by dsimp [gridPt]; push_cast; exact max_le hsm.le (min_le_right _ _)⟩

private lemma sum_setIntegral_Ioc_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : ℕ → ℝ} {M : ℕ} (hp : ∀ m < M, p m ≤ p (m + 1)) {f : ℝ → X} {g : ℕ → ℝ → X}
    (hg_cont : ∀ m < M, ContinuousOn (g m) (Set.Icc (p m) (p (m + 1))))
    (hfg : ∀ m < M, Set.EqOn f (g m) (Set.Ioo (p m) (p (m + 1)))) :
    (∑ m ∈ Finset.range M, ∫ r in Set.Ioc (p m) (p (m + 1)), g m r) =
      ∫ r in Set.Ioc (p 0) (p M), f r := by
  have hint : ∀ m < M, IntervalIntegrable f volume (p m) (p (m + 1)) := fun m hm ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hp m hm)]
    have hg_int : IntegrableOn (g m) (Set.Ioc (p m) (p (m + 1))) volume :=
      ((hg_cont m hm).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact ((hg_int.congr_set_ae Ioo_ae_eq_Ioc).congr_fun
      (hfg m hm).symm measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hsum_congr :
      (∑ m ∈ Finset.range M, ∫ r in Set.Ioc (p m) (p (m + 1)), g m r) =
        ∑ m ∈ Finset.range M, ∫ r in p m..p (m + 1), f r :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hm' : m < M := Finset.mem_range.mp hm
      rw [integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ (hfg m hm' hr).symm),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hp m hm')]
  have hp0M : p 0 ≤ p M := by
    clear hint hsum_congr hg_cont hfg
    induction M with
    | zero => exact le_rfl
    | succ M ih =>
        exact (ih fun m hm ↦ hp m (hm.trans (Nat.lt_succ_self M))).trans
          (hp M (Nat.lt_succ_self M))
  rw [hsum_congr, intervalIntegral.sum_integral_adjacent_intervals hint,
    intervalIntegral.integral_of_le hp0M]

private lemma gridPt_telescope_integral {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (F f : ℝ → X) (g : ℕ → ℝ → X)
    (hg_cont : ∀ m < N, ContinuousOn (g m) (Set.Icc (gridPt T N s t m) (gridPt T N s t (m + 1))))
    (hfg : ∀ m < N, Set.EqOn f (g m) (Set.Ioo (gridPt T N s t m) (gridPt T N s t (m + 1))))
    (hcell : ∀ m < N, F (gridPt T N s t (m + 1)) - F (gridPt T N s t m) =
      ∫ r in Set.Ioc (gridPt T N s t m) (gridPt T N s t (m + 1)), g m r) :
    F t - F s = ∫ r in Set.Ioc s t, f r := by
  have hp0 : gridPt T N s t 0 = s := gridPt_zero N hs hst
  have hpN : gridPt T N s t N = t := gridPt_eq_right hN hst ht
  have hsum_lhs : (∑ m ∈ Finset.range N, (F (gridPt T N s t (m + 1)) - F (gridPt T N s t m))) =
      F t - F s := by
    rw [Finset.sum_range_sub (fun m ↦ F (gridPt T N s t m)) N, hpN, hp0]
  have hsum_rhs := sum_setIntegral_Ioc_eq (fun m _ ↦ gridPt_mono hT.le N s t m) hg_cont hfg
  rw [hp0, hpN] at hsum_rhs
  rw [← hsum_lhs, ← hsum_rhs]
  exact Finset.sum_congr rfl fun m hm ↦ hcell m (Finset.mem_range.mp hm)

private lemma stepEvoX_gridPt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (TX : ℕ → StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    {s t : ℝ} (hst : s ≤ t) {m : ℕ} (hm : m < N) :
    stepEvoX TX T N (gridPt T N s t (m + 1)) (gridPt T N s t m) =
      (TX m).realOperator (gridPt T N s t (m + 1) - gridPt T N s t m) := by
  rcases (gridPt_mono hT N s t m).eq_or_lt with heq | hlt
  · rw [← heq, sub_self, stepEvoX_self, (TX m).realOperator_zero, ContinuousLinearMap.one_def]
  · obtain ⟨h₁, h₂⟩ := gridPt_subinterval_bounds hT N hst hlt
    exact stepEvoX_eq_of_subinterval TX hT hm h₁ hlt.le h₂

private lemma stepEvoY_gridPt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    {s t : ℝ} (hst : s ≤ t) {m : ℕ} (hm : m < N) :
    stepEvoY TY T N (gridPt T N s t (m + 1)) (gridPt T N s t m) =
      (TY m).realOperator (gridPt T N s t (m + 1) - gridPt T N s t m) := by
  rcases (gridPt_mono hT N s t m).eq_or_lt with heq | hlt
  · rw [← heq, sub_self, stepEvoY_self, (TY m).realOperator_zero, ContinuousLinearMap.one_def]
  · obtain ⟨h₁, h₂⟩ := gridPt_subinterval_bounds hT N hst hlt
    exact stepEvoY_eq_of_subinterval TY hT hm h₁ hlt.le h₂

private lemma stepPiece_gridPt {α : Type*} (w : ℕ → α) {T : ℝ} (hT : 0 < T) {N : ℕ}
    {s t : ℝ} (hst : s ≤ t) {m : ℕ} (hm : m < N) {r : ℝ}
    (hr : r ∈ Set.Ioo (gridPt T N s t m) (gridPt T N s t (m + 1))) : stepPiece w T N r = w m := by
  obtain ⟨h₁, h₂⟩ := gridPt_subinterval_bounds hT.le N hst (hr.1.trans hr.2)
  exact stepPiece_eq_of_mem_Ico w hT hm ⟨h₁.trans hr.1.le, hr.2.trans_le h₂⟩

private lemma stepEvoX_gridPt_right {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (TX : ℕ → StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    {s t : ℝ} (hst : s ≤ t) {m : ℕ} (hm : m < N) {r : ℝ}
    (hr : r ∈ Set.Ioo (gridPt T N s t m) (gridPt T N s t (m + 1))) :
    stepEvoX TX T N (gridPt T N s t (m + 1)) r =
      (TX m).realOperator (gridPt T N s t (m + 1) - r) := by
  obtain ⟨h₁, h₂⟩ := gridPt_subinterval_bounds hT N hst (hr.1.trans hr.2)
  exact stepEvoX_eq_of_subinterval TX hT hm (h₁.trans hr.1.le) hr.2.le h₂

private lemma stepEvoY_gridPt_left {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (TY : ℕ → StronglyContinuousSemigroup Y) {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    {s t : ℝ} (hst : s ≤ t) {m : ℕ} (hm : m < N) {r : ℝ}
    (hr : r ∈ Set.Ioo (gridPt T N s t m) (gridPt T N s t (m + 1))) :
    stepEvoY TY T N r (gridPt T N s t m) = (TY m).realOperator (r - gridPt T N s t m) := by
  obtain ⟨h₁, h₂⟩ := gridPt_subinterval_bounds hT N hst (hr.1.trans hr.2)
  exact stepEvoY_eq_of_subinterval TY hT hm h₁ hr.1.le (hr.2.le.trans h₂)

end PartitionHelpers

section SingleCellFTC

private lemma iota_mem_domain_and_generator {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Y →L[ℝ] X}
    {S : StronglyContinuousSemigroup X} {A₀ : X →ₗ.[ℝ] X} {A_Y₀ : Y →L[ℝ] X}
    (hgen : S.generator = -A₀)
    (hmem : ∀ y : Y, ∃ hy : ι y ∈ A₀.domain, A_Y₀ y = A₀ ⟨ι y, hy⟩) (y : Y) :
    ∃ hdom : ι y ∈ S.domain,
      S.generator ⟨ι y, by rw [S.generator_domain]; exact hdom⟩ = -(A_Y₀ y) := by
  obtain ⟨hy, hAy⟩ := hmem y
  have hdom : ι y ∈ S.domain := by rw [← S.generator_domain, hgen, LinearPMap.neg_domain]; exact hy
  refine ⟨hdom, ?_⟩
  rw [LinearPMap.congr_fun hgen (by rw [S.generator_domain]; exact hdom) hy,
    LinearPMap.neg_apply, ← hAy]

private lemma single_cell_sub_self_integral_left {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {TX₀ : StronglyContinuousSemigroup X}
    {TY₀ : StronglyContinuousSemigroup Y} {A₀ : X →ₗ.[ℝ] X} {A_Y₀ : Y →L[ℝ] X}
    (hgen : TX₀.generator = -A₀)
    (hmem : ∀ y : Y, ∃ hy : ι y ∈ A₀.domain, A_Y₀ y = A₀ ⟨ι y, hy⟩)
    (hinter : ∀ (τ : ℝ≥0) (y : Y), ι (TY₀ τ y) = TX₀ τ (ι y))
    {a b : ℝ} (hab : a ≤ b) (y₀ : Y) :
    TX₀.realOperator (b - a) (ι y₀) - ι y₀ =
      -∫ r in Set.Ioc a b, A_Y₀ (TY₀.realOperator (r - a) y₀) := by
  obtain ⟨hdom₀, _⟩ := iota_mem_domain_and_generator hgen hmem y₀
  let v : ℝ → X := fun r ↦ TX₀.realOperator (r - a) (ι y₀)
  let v' : ℝ → X := fun r ↦ -(A_Y₀ (TY₀.realOperator (r - a) y₀))
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    TX₀.continuousOn_realOperator_apply (continuous_id.sub continuous_const).continuousOn
      continuousOn_const
  have hv'_cont : ContinuousOn v' (Set.Icc a b) :=
    (A_Y₀.continuous.comp_continuousOn
      (TY₀.continuousOn_realOperator_apply (continuous_id.sub continuous_const).continuousOn
        continuousOn_const)).neg
  have hv_deriv : ∀ r ∈ Set.Ioo a b, HasDerivWithinAt v (v' r) (Set.Ioi r) r := fun r hr ↦ by
    have hr_pos : 0 < r - a := sub_pos.mpr hr.1
    have hτ := (TX₀.realOperator_hasDerivWithinAt_Ici ⟨ι y₀, hdom₀⟩ hr_pos.le).hasDerivAt
      (Ici_mem_nhds hr_pos)
    have hcomp := (hτ.scomp r ((hasDerivAt_id r).sub_const a)).hasDerivWithinAt (s := Set.Ioi r)
    rw [one_smul] at hcomp
    have heq_y : TX₀.realOperator (r - a) (ι y₀) = ι (TY₀.realOperator (r - a) y₀) := by
      rw [TX₀.realOperator_def, TY₀.realOperator_def, hinter]
    obtain ⟨_, hgen_r⟩ := iota_mem_domain_and_generator hgen hmem (TY₀.realOperator (r - a) y₀)
    have hgen_eq : TX₀.generator ⟨TX₀.realOperator (r - a) (ι y₀),
        by rw [TX₀.generator_domain]; exact TX₀.realOperator_mem_domain hdom₀⟩ = v' r := by
      dsimp [v']; rw [← hgen_r]; exact congrArg TX₀.generator (Subtype.ext heq_y)
    simpa only [v, Function.comp_def, id_eq, hgen_eq] using hcomp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hv_cont hv_deriv
    (hv'_cont.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  rw [intervalIntegral.integral_of_le hab,
    show ∫ r in Set.Ioc a b, v' r = -∫ r in Set.Ioc a b, A_Y₀ (TY₀.realOperator (r - a) y₀) from
      integral_neg _] at hftc
  simpa only [v, sub_self, TX₀.realOperator_zero_apply] using hftc.symm

private lemma single_cell_sub_self_integral_right {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Y →L[ℝ] X} {TX₀ : StronglyContinuousSemigroup X}
    {A₀ : X →ₗ.[ℝ] X} {A_Y₀ : Y →L[ℝ] X}
    (hgen : TX₀.generator = -A₀)
    (hmem : ∀ y : Y, ∃ hy : ι y ∈ A₀.domain, A_Y₀ y = A₀ ⟨ι y, hy⟩)
    {a b : ℝ} (hab : a ≤ b) (y₀ : Y) :
    TX₀.realOperator (b - a) (ι y₀) - ι y₀ =
      -∫ r in Set.Ioc a b, TX₀.realOperator (b - r) (A_Y₀ y₀) := by
  obtain ⟨hdom₀, hgen₀⟩ := iota_mem_domain_and_generator hgen hmem y₀
  let w : ℝ → X := fun r ↦ TX₀.realOperator (b - r) (ι y₀)
  let w' : ℝ → X := fun r ↦ TX₀.realOperator (b - r) (A_Y₀ y₀)
  have hw_cont : ContinuousOn w (Set.Icc a b) :=
    TX₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hw'_cont : ContinuousOn w' (Set.Icc a b) :=
    TX₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hw_deriv : ∀ r ∈ Set.Ioo a b, HasDerivWithinAt w (w' r) (Set.Ioi r) r := fun r hr ↦ by
    have hr_pos : 0 < b - r := sub_pos.mpr hr.2
    have hτ := TX₀.realOperator_hasDerivWithinAt_Ici ⟨ι y₀, hdom₀⟩ hr_pos.le
    rw [TX₀.realOperator_generator_map ⟨ι y₀, hdom₀⟩] at hτ
    have hτ_at : HasDerivAt (fun τ ↦ TX₀.realOperator τ (ι y₀))
        (TX₀.realOperator (b - r) (-A_Y₀ y₀)) (b - r) := by
      simpa only [hgen₀] using hτ.hasDerivAt (Ici_mem_nhds hr_pos)
    simpa only [w, w', map_neg, neg_neg] using
      (HasDerivAt.comp_const_sub b r hτ_at).hasDerivWithinAt (s := Set.Ioi r)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hw_cont hw_deriv
    (hw'_cont.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  rw [intervalIntegral.integral_of_le hab] at hftc
  have hsub : ι y₀ - TX₀.realOperator (b - a) (ι y₀) = ∫ r in Set.Ioc a b, w' r := by
    simpa only [w, sub_self, TX₀.realOperator_zero_apply] using hftc.symm
  rw [← hsub]; abel

private lemma single_cell_sub_semigroup_integral {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} {TX₁₀ TX₂₀ : StronglyContinuousSemigroup X}
    {TY₂₀ : StronglyContinuousSemigroup Y} {A₁₀ A₂₀ : X →ₗ.[ℝ] X} {A_Y₁₀ A_Y₂₀ : Y →L[ℝ] X}
    (hgen₁ : TX₁₀.generator = -A₁₀) (hgen₂ : TX₂₀.generator = -A₂₀)
    (hmem₁ : ∀ y : Y, ∃ hy : ι y ∈ A₁₀.domain, A_Y₁₀ y = A₁₀ ⟨ι y, hy⟩)
    (hmem₂ : ∀ y : Y, ∃ hy : ι y ∈ A₂₀.domain, A_Y₂₀ y = A₂₀ ⟨ι y, hy⟩)
    (hinter₂ : ∀ (τ : ℝ≥0) (y : Y), ι (TY₂₀ τ y) = TX₂₀ τ (ι y))
    {a b : ℝ} (hab : a ≤ b) (y₀ : Y) :
    TX₁₀.realOperator (b - a) (ι y₀) - TX₂₀.realOperator (b - a) (ι y₀) =
      ∫ r in Set.Ioc a b,
        TX₁₀.realOperator (b - r) ((A_Y₂₀ - A_Y₁₀) (TY₂₀.realOperator (r - a) y₀)) := by
  let τ : ℝ := b - a
  have hτ : 0 ≤ τ := sub_nonneg.mpr hab
  let ψ : ℝ → X := fun u ↦ TX₁₀.realOperator (τ - u) (TX₂₀.realOperator u (ι y₀))
  let ψ' : ℝ → X := fun u ↦ TX₁₀.realOperator (τ - u) ((A_Y₁₀ - A_Y₂₀) (TY₂₀.realOperator u y₀))
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 τ) :=
    TX₁₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (TX₂₀.continuousOn_realOperator_apply continuous_id.continuousOn continuousOn_const)
  have hψ'_cont : ContinuousOn ψ' (Set.Icc 0 τ) :=
    TX₁₀.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      ((A_Y₁₀ - A_Y₂₀).continuous.comp_continuousOn
        (TY₂₀.continuousOn_realOperator_apply continuous_id.continuousOn continuousOn_const))
  have hψ_deriv : ∀ u ∈ Set.Ioo 0 τ, HasDerivWithinAt ψ (ψ' u) (Set.Ioi u) u := fun u hu ↦ by
    have hτu : 0 < τ - u := sub_pos.mpr hu.2
    have heq_z : TX₂₀.realOperator u (ι y₀) = ι (TY₂₀.realOperator u y₀) := by
      rw [TX₂₀.realOperator_def, TY₂₀.realOperator_def, hinter₂]
    obtain ⟨hz1, hgen_z1⟩ := iota_mem_domain_and_generator hgen₁ hmem₁ (TY₂₀.realOperator u y₀)
    obtain ⟨hz2, hgen_z2⟩ := iota_mem_domain_and_generator hgen₂ hmem₂ (TY₂₀.realOperator u y₀)
    have hz1' : TX₂₀.realOperator u (ι y₀) ∈ TX₁₀.domain := heq_z ▸ hz1
    have hz2' : TX₂₀.realOperator u (ι y₀) ∈ TX₂₀.domain := heq_z ▸ hz2
    have hgen_z1' : TX₁₀.generator ⟨TX₂₀.realOperator u (ι y₀),
        by rw [TX₁₀.generator_domain]; exact hz1'⟩ = -(A_Y₁₀ (TY₂₀.realOperator u y₀)) := by
      rw [← hgen_z1]; exact congrArg TX₁₀.generator (Subtype.ext heq_z)
    have hgen_z2' : TX₂₀.generator ⟨TX₂₀.realOperator u (ι y₀),
        by rw [TX₂₀.generator_domain]; exact hz2'⟩ = -(A_Y₂₀ (TY₂₀.realOperator u y₀)) := by
      rw [← hgen_z2]; exact congrArg TX₂₀.generator (Subtype.ext heq_z)
    have h_outer_base := TX₁₀.realOperator_hasDerivWithinAt_Ici ⟨_, hz1'⟩ hτu.le
    rw [TX₁₀.realOperator_generator_map ⟨_, hz1'⟩, hgen_z1'] at h_outer_base
    have h_outer : HasDerivWithinAt
        (fun v ↦ TX₁₀.realOperator (τ - v) (TX₂₀.realOperator u (ι y₀)))
        (-(TX₁₀.realOperator (τ - u) (-(A_Y₁₀ (TY₂₀.realOperator u y₀))))) (Set.Ici u) u :=
      (HasDerivAt.comp_const_sub τ u (h_outer_base.hasDerivAt (Ici_mem_nhds hτu))).hasDerivWithinAt
    have hquot : Tendsto
        (fun v : ℝ ↦ (v - u)⁻¹ •
          (TX₂₀.realOperator (v - u) (TX₂₀.realOperator u (ι y₀)) - TX₂₀.realOperator u (ι y₀)))
        (𝓝[>] u) (𝓝 (-(A_Y₂₀ (TY₂₀.realOperator u y₀)))) := by
      simpa only [hgen_z2'] using TX₂₀.generator_tendsto_comp_sub_const ⟨_, hz2'⟩ u
    have hcomb := (TX₁₀.hasDerivWithinAt_realOperator_apply_realOperator TX₂₀
      (f := fun v ↦ τ - v) hu.1.le
      (((continuous_sub_left τ).tendsto u).mono_left nhdsWithin_le_nhds) hquot h_outer).mono
      Set.Ioi_subset_Ici_self
    have hderiv_eq :
        TX₁₀.realOperator (τ - u) (-(A_Y₂₀ (TY₂₀.realOperator u y₀))) +
          (-(TX₁₀.realOperator (τ - u) (-(A_Y₁₀ (TY₂₀.realOperator u y₀))))) = ψ' u := by
      dsimp [ψ']; simp only [map_neg, neg_neg, sub_apply, map_sub]; abel
    rwa [hderiv_eq] at hcomb
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hψ_cont hψ_deriv
    (hψ'_cont.mono (Set.uIcc_of_le hτ ▸ Subset.rfl)).intervalIntegrable
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u ↦ TX₁₀.realOperator (τ - u) ((A_Y₂₀ - A_Y₁₀) (TY₂₀.realOperator u y₀))) a
    (a := a) (b := b)
  rw [sub_self] at hshift
  have hneg :
      (∫ u in (0 : ℝ)..τ, TX₁₀.realOperator (τ - u) ((A_Y₂₀ - A_Y₁₀) (TY₂₀.realOperator u y₀))) =
        -∫ u in (0 : ℝ)..τ, ψ' u := by
    rw [show (fun u ↦ TX₁₀.realOperator (τ - u) ((A_Y₂₀ - A_Y₁₀) (TY₂₀.realOperator u y₀))) =
        fun u ↦ -ψ' u from funext fun u ↦ by
      dsimp [ψ']; rw [← map_neg, sub_apply, sub_apply, neg_sub], intervalIntegral.integral_neg]
  have hcongr :
      (∫ r in a..b, TX₁₀.realOperator (b - r) ((A_Y₂₀ - A_Y₁₀) (TY₂₀.realOperator (r - a) y₀))) =
        ∫ r in a..b,
          TX₁₀.realOperator (τ - (r - a)) ((A_Y₂₀ - A_Y₁₀) (TY₂₀.realOperator (r - a) y₀)) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      rw [show b - r = τ - (r - a) by dsimp [τ]; ring]
  rw [← intervalIntegral.integral_of_le hab, hcongr, hshift, show b - a = τ by rfl, hneg, hftc]
  simp only [ψ, sub_self, sub_zero, TX₁₀.realOperator_zero_apply, TX₂₀.realOperator_zero_apply]
  abel

end SingleCellFTC

section MainIntegralTheorems

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Left integral identity for frozen-semigroup step chains**: on `[s, t] ⊆ [0, T]`,
`stepEvoX TX T N t s (ι y) - ι y = - ∫ r in Set.Ioc s t, A_Y (stepPiece w T N r)
(stepEvoY TY T N r s y)`. -/
theorem stepEvoX_sub_self_eq_integral_left [CompleteSpace Y]
    (ι : Y →L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (w : ℕ → Y)
    (TX : ℕ → StronglyContinuousSemigroup X) (TY : ℕ → StronglyContinuousSemigroup Y)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hgen : ∀ j < N, (TX j).generator = -(A (w j)))
    (hmem_dom : ∀ j < N, ∀ y : Y, ∃ hy : ι y ∈ (A (w j)).domain, A_Y (w j) y = A (w j) ⟨ι y, hy⟩)
    (hinter : ∀ j < N, ∀ (τ : ℝ≥0) (y : Y), ι (TY j τ y) = TX j τ (ι y)) (y : Y) :
    stepEvoX TX T N t s (ι y) - ι y =
      -∫ r in Set.Ioc s t, A_Y (stepPiece w T N r) (stepEvoY TY T N r s y) := by
  let p := gridPt T N s t
  let g : ℕ → ℝ → X := fun m r ↦ -(A_Y (w m) (stepEvoY TY T N r s y))
  have hmain := gridPt_telescope_integral hT hN hs hst ht
    (fun r ↦ stepEvoX TX T N r s (ι y))
    (fun r ↦ -(A_Y (stepPiece w T N r) (stepEvoY TY T N r s y))) g
    (fun m _ ↦ ((A_Y (w m)).continuous.continuousOn.comp
      ((continuous_stepEvoY_apply TY T N y).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) fun _ _ ↦ Set.mem_univ _)
      fun _ _ ↦ Set.mem_univ _).neg)
    (fun m hm r hr ↦ by dsimp [g]; rw [stepPiece_gridPt w hT hst hm hr])
    (fun m hm ↦ by
      have hpm := gridPt_mem_Icc T N hst m
      have hmono := gridPt_mono hT.le N s t m
      have hcomp_x : stepEvoX TX T N (p (m + 1)) s (ι y) =
          (TX m).realOperator (p (m + 1) - p m) (ι (stepEvoY TY T N (p m) s y)) := by
        rw [← stepEvoX_comp_apply TX hT.le N hpm.1 hmono, stepEvoX_gridPt TX hT.le hst hm,
          map_stepEvoY_apply ι TX TY T N hinter]
      rw [hcomp_x, ← map_stepEvoY_apply ι TX TY T N hinter (p m) s y,
        single_cell_sub_self_integral_left (hgen m hm) (hmem_dom m hm) (hinter m hm) hmono,
        ← integral_neg, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      dsimp [g]; rw [← stepEvoY_gridPt_left TY hT.le hst hm hr,
        stepEvoY_comp_apply TY hT.le N hpm.1 hr.1.le])
  simpa only [stepEvoX_self_apply, integral_neg] using hmain

/-- **Right integral identity for frozen-semigroup step chains**: on `[s, t] ⊆ [0, T]`,
`stepEvoX TX T N t s (ι y) - ι y = - ∫ r in Set.Ioc s t, stepEvoX TX T N t r
(A_Y (stepPiece w T N r) y)`. -/
theorem stepEvoX_sub_self_eq_integral_right
    (ι : Y →L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (w : ℕ → Y)
    (TX : ℕ → StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hgen : ∀ j < N, (TX j).generator = -(A (w j)))
    (hmem_dom : ∀ j < N, ∀ y : Y, ∃ hy : ι y ∈ (A (w j)).domain, A_Y (w j) y = A (w j) ⟨ι y, hy⟩)
    (y : Y) :
    stepEvoX TX T N t s (ι y) - ι y =
      -∫ r in Set.Ioc s t, stepEvoX TX T N t r (A_Y (stepPiece w T N r) y) := by
  let p := gridPt T N s t
  let g : ℕ → ℝ → X := fun m r ↦ -(stepEvoX TX T N t r (A_Y (w m) y))
  have hmain := gridPt_telescope_integral hT hN hs hst ht
    (fun r ↦ -(stepEvoX TX T N t r (ι y)))
    (fun r ↦ -(stepEvoX TX T N t r (A_Y (stepPiece w T N r) y))) g
    (fun m _ ↦ (continuousOn_stepEvoX_comp TX T N continuousOn_const continuousOn_id
      continuousOn_const).neg)
    (fun m hm r hr ↦ by dsimp [g]; rw [stepPiece_gridPt w hT hst hm hr])
    (fun m hm ↦ by
      have hpm1 := gridPt_mem_Icc T N hst (m + 1)
      have hmono := gridPt_mono hT.le N s t m
      have hcomp_x : -(stepEvoX TX T N t (p (m + 1)) (ι y)) - -(stepEvoX TX T N t (p m) (ι y)) =
          stepEvoX TX T N t (p (m + 1)) ((TX m).realOperator (p (m + 1) - p m) (ι y) - ι y) := by
        rw [map_sub, ← stepEvoX_gridPt TX hT.le hst hm,
          stepEvoX_comp_apply TX hT.le N hmono hpm1.2]; abel
      have hg_int : IntegrableOn (fun r ↦ (TX m).realOperator (p (m + 1) - r) (A_Y (w m) y))
          (Set.Ioc (p m) (p (m + 1))) volume :=
        ((TX m).continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          continuousOn_const |>.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [hcomp_x, single_cell_sub_self_integral_right (hgen m hm) (hmem_dom m hm) hmono y,
        map_neg, ← (stepEvoX TX T N t (p (m + 1))).integral_comp_comm hg_int.integrable,
        ← integral_neg, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      dsimp [g]; rw [← stepEvoX_gridPt_right TX hT.le hst hm hr,
        stepEvoX_comp_apply TX hT.le N hr.2.le hpm1.2])
  rw [stepEvoX_self_apply, neg_sub_neg] at hmain
  simpa only [integral_neg] using hmain

/-- **Global Duhamel identity for frozen-semigroup step chains**: on `[s, t] ⊆ [0, T]`,
`S (stepEvoY TY T N t s y) = stepEvoX TX T N t s (S y) - ∫ r in Set.Ioc s t, stepEvoX TX T N t r
(B (stepPiece w T N r) (S (stepEvoY TY T N r s y)))`. -/
theorem S_stepEvoY_apply_eq_duhamel [CompleteSpace Y]
    (S : Y ≃L[ℝ] X) (B : Y → X →L[ℝ] X) (w : ℕ → Y)
    (TX : ℕ → StronglyContinuousSemigroup X) (TY : ℕ → StronglyContinuousSemigroup Y)
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T)
    (hduhamel : ∀ j < N, ∀ (τ : ℝ), 0 ≤ τ → ∀ (x : X),
      S ((TY j).realOperator τ (S.symm x)) = (TX j).realOperator τ x -
        ∫ r in Set.Ioc 0 τ,
          (TX j).realOperator (τ - r) (B (w j) (S ((TY j).realOperator r (S.symm x)))))
    (y : Y) :
    S (stepEvoY TY T N t s y) = stepEvoX TX T N t s (S y) -
      ∫ r in Set.Ioc s t,
        stepEvoX TX T N t r (B (stepPiece w T N r) (S (stepEvoY TY T N r s y))) := by
  let p := gridPt T N s t
  let g : ℕ → ℝ → X := fun m r ↦ -(stepEvoX TX T N t r (B (w m) (S (stepEvoY TY T N r s y))))
  have hmain := gridPt_telescope_integral hT hN hs hst ht
    (fun r ↦ stepEvoX TX T N t r (S (stepEvoY TY T N r s y)))
    (fun r ↦ -(stepEvoX TX T N t r (B (stepPiece w T N r) (S (stepEvoY TY T N r s y))))) g
    (fun m _ ↦ (continuousOn_stepEvoX_comp TX T N continuousOn_const continuousOn_id
      ((B (w m)).continuous.continuousOn.comp
        (S.continuous.continuousOn.comp
          (continuousOn_stepEvoY_comp TY T N continuousOn_id continuousOn_const continuousOn_const)
          fun _ _ ↦ Set.mem_univ _) fun _ _ ↦ Set.mem_univ _)).neg)
    (fun m hm r hr ↦ by dsimp [g]; rw [stepPiece_gridPt w hT hst hm hr])
    (fun m hm ↦ by
      have hpm := gridPt_mem_Icc T N hst m
      have hpm1 := gridPt_mem_Icc T N hst (m + 1)
      have hmono := gridPt_mono hT.le N s t m
      set y_m := stepEvoY TY T N (p m) s y
      have h_y : stepEvoY TY T N (p (m + 1)) s y =
          (TY m).realOperator (p (m + 1) - p m) (S.symm (S y_m)) := by
        rw [S.symm_apply_apply, ← stepEvoY_gridPt TY hT.le hst hm,
          stepEvoY_comp_apply TY hT.le N hpm.1 hmono]
      have h_x : stepEvoX TX T N t (p m) (S y_m) =
          stepEvoX TX T N t (p (m + 1)) ((TX m).realOperator (p (m + 1) - p m) (S y_m)) := by
        rw [← stepEvoX_gridPt TX hT.le hst hm, stepEvoX_comp_apply TX hT.le N hmono hpm1.2]
      have h_sub_duh : S ((TY m).realOperator (p (m + 1) - p m) (S.symm (S y_m))) -
          (TX m).realOperator (p (m + 1) - p m) (S y_m) =
          -∫ u in Set.Ioc 0 (p (m + 1) - p m),
            (TX m).realOperator (p (m +
              1) - p m - u) (B (w m) (S ((TY m).realOperator u y_m))) := by
        rw [hduhamel m hm (p (m + 1) - p m) (sub_nonneg.mpr hmono) (S y_m), sub_sub_cancel_left]
        congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [S.symm_apply_apply]
      have hg_u_int : IntegrableOn
          (fun u ↦ (TX m).realOperator (p (m + 1) - p m - u)
            (B (w m) (S ((TY m).realOperator u y_m)))) (Set.Ioc 0 (p (m + 1) - p m)) volume :=
        (((TX m).continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          ((B (w m)).continuous.continuousOn.comp
            (S.continuous.continuousOn.comp
              ((TY m).continuousOn_realOperator_apply continuous_id.continuousOn continuousOn_const)
              fun _ _ ↦ Set.mem_univ _) fun _ _ ↦ Set.mem_univ _)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [h_y, h_x, ← map_sub, h_sub_duh, map_neg,
        ← (stepEvoX TX T N t (p (m + 1))).integral_comp_comm hg_u_int.integrable, ← integral_neg]
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun u ↦ -(stepEvoX TX T N t (p (m + 1))
          ((TX m).realOperator (p (m + 1) - p m - u) (B (w m) (S ((TY m).realOperator u y_m))))))
        (p m) (a := p m) (b := p (m + 1))
      rw [sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hmono),
        intervalIntegral.integral_of_le hmono] at hshift
      rw [← hshift, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      dsimp [g]
      rw [show p (m + 1) - p m - (r - p m) = p (m + 1) - r by ring,
        ← stepEvoX_gridPt_right TX hT.le hst hm hr, stepEvoX_comp_apply TX hT.le N hr.2.le hpm1.2,
        ← stepEvoY_gridPt_left TY hT.le hst hm hr, stepEvoY_comp_apply TY hT.le N hpm.1 hr.1.le])
  rw [stepEvoX_self_apply, stepEvoY_self_apply, integral_neg] at hmain
  exact eq_sub_of_add_eq (by rw [eq_add_of_sub_eq hmain]; abel)

private lemma stepEvoX_sub_stepEvoX_same_grid [CompleteSpace Y]
    (ι : Y →L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (w₁ w₂ : ℕ → Y)
    (TX₁ TX₂ : ℕ → StronglyContinuousSemigroup X) (TY₂ : ℕ → StronglyContinuousSemigroup Y)
    {T : ℝ} (hT : 0 < T) {M : ℕ} (hM : 0 < M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (hgen₁ : ∀ j < M, (TX₁ j).generator = -(A (w₁ j)))
    (hmem₁ : ∀ j < M, ∀ y : Y, ∃ hy : ι y ∈ (A (w₁ j)).domain, A_Y (w₁ j) y = A (w₁ j) ⟨ι y, hy⟩)
    (hgen₂ : ∀ j < M, (TX₂ j).generator = -(A (w₂ j)))
    (hmem₂ : ∀ j < M, ∀ y : Y, ∃ hy : ι y ∈ (A (w₂ j)).domain, A_Y (w₂ j) y = A (w₂ j) ⟨ι y, hy⟩)
    (hinter₂ : ∀ j < M, ∀ (τ : ℝ≥0) (y : Y), ι (TY₂ j τ y) = TX₂ j τ (ι y)) (y : Y) :
    stepEvoX TX₁ T M t s (ι y) - stepEvoX TX₂ T M t s (ι y) =
      ∫ r in Set.Ioc s t,
        stepEvoX TX₁ T M t r ((A_Y (stepPiece w₂ T M r) - A_Y (stepPiece w₁ T M r))
          (stepEvoY TY₂ T M r s y)) := by
  let p := gridPt T M s t
  let g : ℕ → ℝ → X := fun m r ↦
    stepEvoX TX₁ T M t r ((A_Y (w₂ m) - A_Y (w₁ m)) (stepEvoY TY₂ T M r s y))
  have hmain := gridPt_telescope_integral hT hM hs hst ht
    (fun r ↦ -(stepEvoX TX₁ T M t r (stepEvoX TX₂ T M r s (ι y))))
    (fun r ↦ stepEvoX TX₁ T M t r
      ((A_Y (stepPiece w₂ T M r) - A_Y (stepPiece w₁ T M r)) (stepEvoY TY₂ T M r s y))) g
    (fun m _ ↦ continuousOn_stepEvoX_comp TX₁ T M continuousOn_const continuousOn_id
      ((A_Y (w₂ m) - A_Y (w₁ m)).continuous.continuousOn.comp
        (continuousOn_stepEvoY_comp TY₂ T M continuousOn_id continuousOn_const continuousOn_const)
        fun _ _ ↦ Set.mem_univ _))
    (fun m hm r hr ↦ by
      dsimp [g]; rw [stepPiece_gridPt w₁ hT hst hm hr, stepPiece_gridPt w₂ hT hst hm hr])
    (fun m hm ↦ by
      have hpm := gridPt_mem_Icc T M hst m
      have hpm1 := gridPt_mem_Icc T M hst (m + 1)
      have hmono := gridPt_mono hT.le M s t m
      set y_m := stepEvoY TY₂ T M (p m) s y
      have hcomp_lhs :
          -(stepEvoX TX₁ T M t (p (m + 1)) (stepEvoX TX₂ T M (p (m + 1)) s (ι y))) -
            -(stepEvoX TX₁ T M t (p m) (stepEvoX TX₂ T M (p m) s (ι y))) =
          stepEvoX TX₁ T M t (p (m + 1))
            ((TX₁ m).realOperator (p (m + 1) - p m) (ι y_m) -
              (TX₂ m).realOperator (p (m + 1) - p m) (ι y_m)) := by
        rw [map_sub, ← stepEvoX_gridPt TX₁ hT.le hst hm,
          stepEvoX_comp_apply TX₁ hT.le M hmono hpm1.2,
          map_stepEvoY_apply ι TX₂ TY₂ T M hinter₂ (p m) s y, ← stepEvoX_gridPt TX₂ hT.le hst hm,
          ← stepEvoX_comp_apply TX₂ hT.le M hpm.1 hmono]; abel
      have hint_single : IntegrableOn
          (fun r ↦ (TX₁ m).realOperator (p (m + 1) - r)
            ((A_Y (w₂ m) - A_Y (w₁ m)) ((TY₂ m).realOperator (r - p m) y_m)))
          (Set.Ioc (p m) (p (m + 1))) volume :=
        (((TX₁ m).continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          ((A_Y (w₂ m) - A_Y (w₁ m)).continuous.continuousOn.comp
            ((TY₂ m).continuousOn_realOperator_apply
              (continuous_id.sub continuous_const).continuousOn continuousOn_const)
            fun _ _ ↦ Set.mem_univ _)).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self
      rw [hcomp_lhs, single_cell_sub_semigroup_integral (hgen₁ m hm) (hgen₂ m hm)
        (hmem₁ m hm) (hmem₂ m hm) (hinter₂ m hm) hmono y_m,
        ← (stepEvoX TX₁ T M t (p (m + 1))).integral_comp_comm hint_single.integrable,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      dsimp [g]; rw [← stepEvoX_gridPt_right TX₁ hT.le hst hm hr,
        stepEvoX_comp_apply TX₁ hT.le M hr.2.le hpm1.2,
        ← stepEvoY_gridPt_left TY₂ hT.le hst hm hr, stepEvoY_comp_apply TY₂ hT.le M hpm.1 hr.1.le])
  simpa only [stepEvoX_self_apply, neg_sub_neg] using hmain

/-- **Two-grid difference integral identity**: for two uniform grids of sizes `N₁, N₂ > 0`
on `[0, T]` and `[s, t] ⊆ [0, T]`,
`stepEvoX TX₁ T N₁ t s (ι y) - stepEvoX TX₂ T N₂ t s (ι y) = ∫ r in Set.Ioc s t,
stepEvoX TX₁ T N₁ t r ((A_Y (stepPiece w₂ T N₂ r) - A_Y (stepPiece w₁ T N₁ r))
(stepEvoY TY₂ T N₂ r s y))`. -/
theorem stepEvoX_sub_stepEvoX_apply_eq_integral [CompleteSpace Y]
    (ι : Y →L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (w₁ w₂ : ℕ → Y)
    (TX₁ TX₂ : ℕ → StronglyContinuousSemigroup X) (TY₂ : ℕ → StronglyContinuousSemigroup Y)
    {T : ℝ} (hT : 0 < T) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hgen₁ : ∀ j < N₁, (TX₁ j).generator = -(A (w₁ j)))
    (hmem₁ : ∀ j < N₁, ∀ y : Y, ∃ hy : ι y ∈ (A (w₁ j)).domain, A_Y (w₁ j) y = A (w₁ j) ⟨ι y, hy⟩)
    (hgen₂ : ∀ j < N₂, (TX₂ j).generator = -(A (w₂ j)))
    (hmem₂ : ∀ j < N₂, ∀ y : Y, ∃ hy : ι y ∈ (A (w₂ j)).domain, A_Y (w₂ j) y = A (w₂ j) ⟨ι y, hy⟩)
    (hinter₂ : ∀ j < N₂, ∀ (τ : ℝ≥0) (y : Y), ι (TY₂ j τ y) = TX₂ j τ (ι y)) (y : Y) :
    stepEvoX TX₁ T N₁ t s (ι y) - stepEvoX TX₂ T N₂ t s (ι y) =
      ∫ r in Set.Ioc s t,
        stepEvoX TX₁ T N₁ t r ((A_Y (stepPiece w₂ T N₂ r) - A_Y (stepPiece w₁ T N₁ r))
          (stepEvoY TY₂ T N₂ r s y)) := by
  let M : ℕ := N₁ * N₂
  have h1_lt : ∀ j < M, j / N₂ < N₁ := fun j hj ↦ Nat.div_lt_of_lt_mul (Nat.mul_comm N₁ N₂ ▸ hj)
  have h2_lt : ∀ j < M, j / N₁ < N₂ := fun j hj ↦ Nat.div_lt_of_lt_mul hj
  have hmain := stepEvoX_sub_stepEvoX_same_grid ι A A_Y (fun j ↦ w₁ (j / N₂))
    (fun j ↦ w₂ (j / N₁)) (fun j ↦ TX₁ (j / N₂)) (fun j ↦ TX₂ (j / N₁))
    (fun j ↦ TY₂ (j / N₁)) hT (Nat.mul_pos hN₁ hN₂) hs hst ht
    (fun j hj ↦ hgen₁ _ (h1_lt j hj)) (fun j hj ↦ hmem₁ _ (h1_lt j hj))
    (fun j hj ↦ hgen₂ _ (h2_lt j hj)) (fun j hj ↦ hmem₂ _ (h2_lt j hj))
    (fun j hj ↦ hinter₂ _ (h2_lt j hj)) y
  have hTX₁_eq : ∀ u v, stepEvoX (fun j ↦ TX₁ (j / N₂)) T M u v = stepEvoX TX₁ T N₁ u v :=
    fun u v ↦ by dsimp [M]; rw [Nat.mul_comm N₁ N₂]; exact stepEvoX_refine TX₁ hT.le N₁ hN₂ u v
  have hTX₂_eq : ∀ u v, stepEvoX (fun j ↦ TX₂ (j / N₁)) T M u v = stepEvoX TX₂ T N₂ u v :=
    fun u v ↦ stepEvoX_refine TX₂ hT.le N₂ hN₁ u v
  have hTY₂_eq : ∀ u v, stepEvoY (fun j ↦ TY₂ (j / N₁)) T M u v = stepEvoY TY₂ T N₂ u v :=
    fun u v ↦ stepEvoY_refine TY₂ hT.le N₂ hN₁ u v
  have hw₁_eq : ∀ r, stepPiece (fun j ↦ w₁ (j / N₂)) T M r = stepPiece w₁ T N₁ r :=
    fun r ↦ by dsimp [M]; rw [Nat.mul_comm N₁ N₂]; exact stepPiece_refine w₁ hT hN₁ hN₂ r
  have hw₂_eq : ∀ r, stepPiece (fun j ↦ w₂ (j / N₁)) T M r = stepPiece w₂ T N₂ r :=
    fun r ↦ stepPiece_refine w₂ hT hN₂ hN₁ r
  rw [hTX₁_eq t s, hTX₂_eq t s] at hmain
  refine hmain.trans (setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_)
  rw [hTX₁_eq t r, hTY₂_eq r s, hw₁_eq r, hw₂_eq r]

/-- **Gronwall energy bound from Duhamel representation**: if `‖TX.realOperator τ‖ ≤ exp (ω * τ)`,
`‖B₀‖ ≤ β` (`0 ≤ β`), and `S (TY.realOperator τ (S.symm x))` satisfies Duhamel's identity, then
`‖S (TY.realOperator τ y)‖ ≤ exp ((ω + β) * τ) * ‖S y‖` for all `0 ≤ τ`. -/
theorem norm_S_realOperator_le_of_duhamel [CompleteSpace Y] (S : Y ≃L[ℝ] X) (B₀ : X →L[ℝ] X)
    (TX : StronglyContinuousSemigroup X) (TY : StronglyContinuousSemigroup Y)
    {ω β : ℝ} (hβ : 0 ≤ β) (hBX : ∀ τ : ℝ, 0 ≤ τ → ‖TX.realOperator τ‖ ≤ Real.exp (ω * τ))
    (hB₀ : ‖B₀‖ ≤ β)
    (hduhamel : ∀ (τ : ℝ), 0 ≤ τ → ∀ (x : X),
      S (TY.realOperator τ (S.symm x)) = TX.realOperator τ x -
        ∫ r in Set.Ioc 0 τ,
          TX.realOperator (τ - r) (B₀ (S (TY.realOperator r (S.symm x)))))
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (y : Y) :
    ‖S (TY.realOperator τ₀ y)‖ ≤ Real.exp ((ω + β) * τ₀) * ‖S y‖ := by
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-ω * τ) * ‖S (TY.realOperator τ y)‖
  have hS_TY_cont : ContinuousOn (fun r ↦ S (TY.realOperator r y)) (Set.Icc 0 τ₀) :=
    S.continuous.continuousOn.comp
      (TY.continuousOn_realOperator_apply continuous_id.continuousOn continuousOn_const)
      fun _ _ ↦ Set.mem_univ _
  have hφ_cont : ContinuousOn φ (Set.Icc 0 τ₀) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hS_TY_cont.norm
  have hφ_le : ∀ τ ∈ Set.Icc 0 τ₀, φ τ ≤ ‖S y‖ + β * ∫ r in (0 : ℝ)..τ, φ r := fun τ hτ ↦ by
    have hduh := hduhamel τ hτ.1 (S y); rw [S.symm_apply_apply] at hduh
    have hS_τ : ContinuousOn (fun r ↦ S (TY.realOperator r y)) (Set.Icc 0 τ) :=
      hS_TY_cont.mono (Set.Icc_subset_Icc_right hτ.2)
    have h_int_norm : IntegrableOn
        (fun r ↦ ‖TX.realOperator (τ - r) (B₀ (S (TY.realOperator r y)))‖) (Set.Ioc 0 τ) volume :=
      ((TX.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (B₀.continuous.continuousOn.comp hS_τ fun _ _ ↦ Set.mem_univ _)).norm.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have h_rhs_int : IntegrableOn
        (fun r ↦ Real.exp (ω * (τ - r)) * (β * ‖S (TY.realOperator r y)‖)) (Set.Ioc 0 τ) volume :=
      (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).continuousOn.mul
        (continuousOn_const.mul hS_τ.norm)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have h_est : ‖S (TY.realOperator τ y)‖ ≤ Real.exp (ω * τ) * ‖S y‖ +
        ∫ r in Set.Ioc 0 τ, Real.exp (ω * (τ - r)) * (β * ‖S (TY.realOperator r y)‖) := by
      rw [hduh]
      refine (norm_sub_le _ _).trans (add_le_add ((TX.realOperator τ).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hBX τ hτ.1) (norm_nonneg _)))
        ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on h_int_norm h_rhs_int
          measurableSet_Ioc fun r hr ↦ ?_)))
      calc ‖TX.realOperator (τ - r) (B₀ (S (TY.realOperator r y)))‖
          ≤ ‖TX.realOperator (τ - r)‖ * (‖B₀‖ * ‖S (TY.realOperator r y)‖) :=
            ((TX.realOperator (τ - r)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (B₀.le_opNorm _) (norm_nonneg _))
        _ ≤ Real.exp (ω * (τ - r)) * (β * ‖S (TY.realOperator r y)‖) :=
            mul_le_mul (hBX (τ - r) (sub_nonneg.mpr hr.2))
              (mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left h_est (Real.exp_nonneg (-ω * τ))
    have h_id1 : Real.exp (-ω * τ) * (Real.exp (ω * τ) * ‖S y‖) = ‖S y‖ := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    have h_id2 : Real.exp (-ω * τ) *
        ∫ r in Set.Ioc 0 τ, Real.exp (ω * (τ - r)) * (β * ‖S (TY.realOperator r y)‖) =
        β * ∫ r in (0 : ℝ)..τ, φ r := by
      rw [← smul_eq_mul, ← integral_smul, intervalIntegral.integral_of_le hτ.1,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      dsimp [φ]; rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
        show -ω * τ + ω * (τ - r) = -ω * r by ring]; ring
    rwa [mul_add, h_id1, h_id2] at hmul
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont.integrableOn_Icc hβ
    (ae_restrict_of_forall_mem measurableSet_Icc hφ_le) ⟨hτ₀, le_rfl⟩ (hφ_le τ₀ ⟨hτ₀, le_rfl⟩)
  rw [sub_zero] at hgron
  have hmul := mul_le_mul_of_nonneg_left hgron (Real.exp_nonneg (ω * τ₀))
  have hlhs : Real.exp (ω * τ₀) * φ τ₀ = ‖S (TY.realOperator τ₀ y)‖ := by
    dsimp [φ]; rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
  have hrhs : Real.exp (ω * τ₀) * (‖S y‖ * Real.exp (β * τ₀)) =
      Real.exp ((ω + β) * τ₀) * ‖S y‖ := by
    rw [mul_left_comm, ← Real.exp_add, ← add_mul, mul_comm]
  rwa [hlhs, hrhs] at hmul

end MainIntegralTheorems

end IntegralIdentities

end PaperLib.QuasilinearEvolution

end


