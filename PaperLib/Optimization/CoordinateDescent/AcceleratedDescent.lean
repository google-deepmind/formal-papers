/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.CoordinateDescent.BlockDescent

/-!
# Accelerated Randomized Coordinate Descent (APPROX)

This module develops Tseng's momentum sequence `Optimization.tsengTheta`, the uniform-sampling
accelerated randomized coordinate descent method APPROX (`Optimization.approxStep`,
`Optimization.approxIter`, `Optimization.approxY`, `Optimization.approxZ`, `Optimization.approxV`),
and the Fercoq–Richtárik Lyapunov recurrence and $O(1/k^2)$ convergence guarantee:

1. **Tseng extrapolation sequence (`Optimization.tsengTheta`)**: exact algebraic recurrence
   $(1 - \theta_{k+1}) / \theta_{k+1}^2 = 1 / \theta_k^2$, antitonicity, and two-sided
   rational bounds
   `(2 - θ₀) / (k + (2 - θ₀) / θ₀) ≤ tsengTheta θ₀ k ≤ 2 / (k + 2 / θ₀)`.
2. **APPROX Lyapunov recurrence and $O(1/k^2)$ rate**:
   `Optimization.approx_lyapunov_recurrence` (Fercoq–Richtárik Eq. (52)),
   `Optimization.approx_sub_expectation_le` (`k ≥ 1`), and
   `Optimization.approx_sub_expectation_le_zero` (`k = 0`), yielding
   `𝔼[f (y^k) - f yStar] ≤ (4 M^2 / (k - 1 + 2 M)^2) * C₀`.
3. **Witnesses**: exact `EuclideanSpace ℝ (Fin 2)` APPROX witness and `k = 0` sharpness witness.

## References

* Lionel Tondji, Ion Necoara, Dirk A. Lorenz, *Acceleration and restart for the randomized
  Bregman-Kaczmarz method*, arXiv:2310.17338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Optimization

section TsengSequence

/-- Single Tseng momentum step `θ ↦ (√(θ^4 + 4 θ^2) - θ^2) / 2`. -/
noncomputable def tsengThetaStep (θ : ℝ) : ℝ :=
  (Real.sqrt (θ ^ 4 + 4 * θ ^ 2) - θ ^ 2) / 2

/-- Defining formula for `Optimization.tsengThetaStep`. -/
theorem tsengThetaStep_def (θ : ℝ) :
    tsengThetaStep θ = (Real.sqrt (θ ^ 4 + 4 * θ ^ 2) - θ ^ 2) / 2 :=
  rfl

/-- Tseng momentum sequence initialized at `tsengTheta θ₀ 0 = θ₀`. -/
noncomputable def tsengTheta (θ₀ : ℝ) : ℕ → ℝ
  | 0 => θ₀
  | k + 1 => tsengThetaStep (tsengTheta θ₀ k)

/-- Initial value `tsengTheta θ₀ 0 = θ₀`. -/
@[simp, grind =]
theorem tsengTheta_zero (θ₀ : ℝ) : tsengTheta θ₀ 0 = θ₀ :=
  rfl

/-- Recurrence step `tsengTheta θ₀ (k + 1) = tsengThetaStep (tsengTheta θ₀ k)`. -/
@[simp, grind =]
theorem tsengTheta_succ (θ₀ : ℝ) (k : ℕ) :
    tsengTheta θ₀ (k + 1) = tsengThetaStep (tsengTheta θ₀ k) :=
  rfl

/-- Recursive characterization of `Optimization.tsengTheta`. -/
theorem tsengTheta_def (θ₀ : ℝ) (k : ℕ) :
    tsengTheta θ₀ k = Nat.casesOn k θ₀ fun m ↦ tsengThetaStep (tsengTheta θ₀ m) := by
  cases k <;> rfl

/-- Exact quadratic identity `tsengThetaStep θ ^ 2 = (1 - tsengThetaStep θ) * θ ^ 2`. -/
theorem tsengThetaStep_sq_eq (θ : ℝ) :
    tsengThetaStep θ ^ 2 = (1 - tsengThetaStep θ) * θ ^ 2 := by
  rw [tsengThetaStep_def]
  set s := Real.sqrt (θ ^ 4 + 4 * θ ^ 2)
  have hs : s ^ 2 = θ ^ 4 + 4 * θ ^ 2 := Real.sq_sqrt (by positivity)
  have halg : ((s - θ ^ 2) / 2) ^ 2 - (1 - (s - θ ^ 2) / 2) * θ ^ 2 =
      (s ^ 2 - (θ ^ 4 + 4 * θ ^ 2)) / 4 := by ring
  linarith

/-- Strict positivity of `tsengThetaStep θ` whenever `θ ≠ 0`. -/
theorem tsengThetaStep_pos {θ : ℝ} (hθ : θ ≠ 0) : 0 < tsengThetaStep θ := by
  rw [tsengThetaStep_def]
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  have hlt : (θ ^ 2) ^ 2 < θ ^ 4 + 4 * θ ^ 2 := by
    have h4 : (θ ^ 2) ^ 2 = θ ^ 4 := by ring
    linarith
  have hsqrt : θ ^ 2 < Real.sqrt (θ ^ 4 + 4 * θ ^ 2) :=
    (Real.lt_sqrt (sq_nonneg θ)).mpr hlt
  linarith

/-- Strict positivity `0 < tsengTheta θ₀ k` whenever `0 < θ₀`. -/
theorem tsengTheta_pos {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (k : ℕ) : 0 < tsengTheta θ₀ k := by
  induction k with
  | zero => exact hθ₀
  | succ k ih => exact tsengThetaStep_pos ih.ne'

/-- Exact recurrence `(1 - tsengTheta θ₀ (k + 1)) / tsengTheta θ₀ (k + 1) ^ 2 =
1 / tsengTheta θ₀ k ^ 2` for `0 < θ₀`. -/
theorem tsengTheta_inv_sq_eq {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (k : ℕ) :
    (1 - tsengTheta θ₀ (k + 1)) / tsengTheta θ₀ (k + 1) ^ 2 = 1 / tsengTheta θ₀ k ^ 2 := by
  have hsq := tsengThetaStep_sq_eq (tsengTheta θ₀ k)
  change tsengTheta θ₀ (k + 1) ^ 2 = (1 - tsengTheta θ₀ (k + 1)) * tsengTheta θ₀ k ^ 2 at hsq
  have hk_ne : tsengTheta θ₀ k ≠ 0 := (tsengTheta_pos hθ₀ k).ne'
  have hk1_ne : tsengTheta θ₀ (k + 1) ≠ 0 := (tsengTheta_pos hθ₀ (k + 1)).ne'
  field_simp [hk_ne, hk1_ne]
  linarith

/-- Strict upper bound `tsengTheta θ₀ (k + 1) < 1` whenever `0 < θ₀`. -/
theorem tsengTheta_succ_lt_one {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (k : ℕ) :
    tsengTheta θ₀ (k + 1) < 1 := by
  have hsq := tsengThetaStep_sq_eq (tsengTheta θ₀ k)
  change tsengTheta θ₀ (k + 1) ^ 2 = (1 - tsengTheta θ₀ (k + 1)) * tsengTheta θ₀ k ^ 2 at hsq
  have hpos1 : 0 < tsengTheta θ₀ (k + 1) ^ 2 := sq_pos_of_pos (tsengTheta_pos hθ₀ (k + 1))
  have hpos2 : 0 < tsengTheta θ₀ k ^ 2 := sq_pos_of_pos (tsengTheta_pos hθ₀ k)
  have hsub : 0 < 1 - tsengTheta θ₀ (k + 1) := pos_of_mul_pos_left (hsq ▸ hpos1) hpos2.le
  linarith

/-- Upper bound `tsengTheta θ₀ k ≤ 1` when `0 < θ₀ ≤ 1`. -/
theorem tsengTheta_le_one {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hle : θ₀ ≤ 1) (k : ℕ) :
    tsengTheta θ₀ k ≤ 1 := by
  cases k with
  | zero => exact hle
  | succ k => exact (tsengTheta_succ_lt_one hθ₀ k).le

/-- One-step monotonicity `tsengTheta θ₀ (k + 1) ≤ tsengTheta θ₀ k` when `0 ≤ θ₀`. -/
theorem tsengTheta_succ_le {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (k : ℕ) :
    tsengTheta θ₀ (k + 1) ≤ tsengTheta θ₀ k := by
  have hnn : ∀ n : ℕ, 0 ≤ tsengTheta θ₀ n := fun n ↦ by
    rcases hθ₀.eq_or_lt with rfl | hpos
    · have h0 : ∀ m : ℕ, tsengTheta 0 m = 0 := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ih => simp [tsengThetaStep_def, ih]
      rw [h0 n]
    · exact (tsengTheta_pos hpos n).le
  have hkn : 0 ≤ tsengTheta θ₀ k := hnn k
  rw [tsengTheta_succ, tsengThetaStep_def]
  have hrad : tsengTheta θ₀ k ^ 4 + 4 * tsengTheta θ₀ k ^ 2 ≤
      (tsengTheta θ₀ k ^ 2 + 2 * tsengTheta θ₀ k) ^ 2 := by
    have hcube : 0 ≤ 4 * tsengTheta θ₀ k ^ 3 := by positivity
    nlinarith
  have hsqrt := (Real.sqrt_le_iff).mpr ⟨by positivity, hrad⟩
  linarith

/-- Global antitonicity `Antitone (tsengTheta θ₀)` whenever `0 ≤ θ₀`. -/
theorem antitone_tsengTheta {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) : Antitone (tsengTheta θ₀) :=
  antitone_nat_of_succ_le (tsengTheta_succ_le hθ₀)

/-- Tseng upper bound: `tsengTheta θ₀ k ≤ 2 / (k + 2 / θ₀)` when `0 < θ₀ ≤ 1`. -/
theorem tsengTheta_le_div {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hle : θ₀ ≤ 1) (k : ℕ) :
    tsengTheta θ₀ k ≤ 2 / ((k : ℝ) + 2 / θ₀) := by
  have hinv : ∀ n : ℕ, (n : ℝ) / 2 + 1 / θ₀ ≤ (tsengTheta θ₀ n)⁻¹ := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      set tm := (tsengTheta θ₀ m)⁻¹
      set tm1 := (tsengTheta θ₀ (m + 1))⁻¹
      have htm : 1 ≤ tm := one_le_inv₀ (tsengTheta_pos hθ₀ m) |>.mpr (tsengTheta_le_one hθ₀ hle m)
      have htm1 : 1 ≤ tm1 :=
        one_le_inv₀ (tsengTheta_pos hθ₀ (m + 1)) |>.mpr (tsengTheta_le_one hθ₀ hle (m + 1))
      have heq : tm1 ^ 2 - tm1 = tm ^ 2 := by
        have h := tsengTheta_inv_sq_eq hθ₀ m
        have h1 : (1 - tsengTheta θ₀ (m + 1)) / tsengTheta θ₀ (m + 1) ^ 2 = tm1 ^ 2 - tm1 := by
          dsimp only [tm1]
          have hne := (tsengTheta_pos hθ₀ (m + 1)).ne'
          field_simp [hne]
        have h2 : 1 / tsengTheta θ₀ m ^ 2 = tm ^ 2 := by
          dsimp only [tm]
          have hne := (tsengTheta_pos hθ₀ m).ne'
          field_simp [hne]
        linarith
      have hstep : tm + 1 / 2 ≤ tm1 := by
        have hdiff : (tm1 - (tm + 1 / 2)) * (tm1 + tm - 1 / 2) = 1 / 4 := by
          nlinarith
        have hsum_pos : 0 < tm1 + tm - 1 / 2 := by linarith
        nlinarith
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  have hk_inv := hinv k
  have hden_pos : 0 < (k : ℝ) / 2 + 1 / θ₀ := by positivity
  have hle_inv := inv_anti₀ hden_pos hk_inv
  rw [inv_inv] at hle_inv
  refine hle_inv.trans_eq ?_
  have hne : (k : ℝ) + 2 / θ₀ ≠ 0 := by positivity
  field_simp [hθ₀.ne', hne]

/-- Tseng lower bound: `(2 - θ₀) / (k + (2 - θ₀) / θ₀) ≤ tsengTheta θ₀ k` when `0 < θ₀ ≤ 1`. -/
theorem div_le_tsengTheta {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hle : θ₀ ≤ 1) (k : ℕ) :
    (2 - θ₀) / ((k : ℝ) + (2 - θ₀) / θ₀) ≤ tsengTheta θ₀ k := by
  have h2θ₀ : 0 < 2 - θ₀ := by linarith
  have hinv : ∀ n : ℕ, (tsengTheta θ₀ n)⁻¹ ≤ (n : ℝ) / (2 - θ₀) + 1 / θ₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      set tm := (tsengTheta θ₀ m)⁻¹
      set tm1 := (tsengTheta θ₀ (m + 1))⁻¹
      have htm_ge : 1 / θ₀ ≤ tm :=
        (inv_anti₀ (tsengTheta_pos hθ₀ m)
          ((antitone_tsengTheta hθ₀.le (Nat.zero_le m)).trans_eq (tsengTheta_zero θ₀))).trans_eq'
          (by simp)
      have htm1_ge : 1 ≤ tm1 :=
        one_le_inv₀ (tsengTheta_pos hθ₀ (m + 1)) |>.mpr (tsengTheta_le_one hθ₀ hle (m + 1))
      have heq : tm1 ^ 2 - tm1 = tm ^ 2 := by
        have h := tsengTheta_inv_sq_eq hθ₀ m
        have h1 : (1 - tsengTheta θ₀ (m + 1)) / tsengTheta θ₀ (m + 1) ^ 2 = tm1 ^ 2 - tm1 := by
          dsimp only [tm1]
          have hne := (tsengTheta_pos hθ₀ (m + 1)).ne'
          field_simp [hne]
        have h2 : 1 / tsengTheta θ₀ m ^ 2 = tm ^ 2 := by
          dsimp only [tm]
          have hne := (tsengTheta_pos hθ₀ m).ne'
          field_simp [hne]
        linarith
      let s := tm + 1 / (2 - θ₀)
      have hs_ge : s ^ 2 - s ≥ tm ^ 2 := by
        have hid : s ^ 2 - s - tm ^ 2 =
            (2 * tm / (2 - θ₀) - tm) + (1 / (2 - θ₀) ^ 2 - 1 / (2 - θ₀)) := by
          dsimp only [s]
          field_simp [h2θ₀.ne']
          ring
        have hterm1 : tm * θ₀ / (2 - θ₀) = 2 * tm / (2 - θ₀) - tm := by
          field_simp [h2θ₀.ne']; ring
        have hlow1 : 1 / (2 - θ₀) ≤ tm * θ₀ / (2 - θ₀) := by
          have hmul : 1 ≤ tm * θ₀ := (div_le_iff₀ hθ₀).mp htm_ge
          rw [div_le_div_iff_of_pos_right h2θ₀]
          linarith
        have hlow2 : 0 ≤ 1 / (2 - θ₀) + (1 / (2 - θ₀) ^ 2 - 1 / (2 - θ₀)) := by
          have : 0 ≤ 1 / (2 - θ₀) ^ 2 := by positivity
          linarith
        linarith
      have hstep : tm1 ≤ s := by
        have hdiff : (s - tm1) * (s + tm1 - 1) = (s ^ 2 - s) - (tm1 ^ 2 - tm1) := by ring
        have hsum_pos : 0 < s + tm1 - 1 := by
          have hs_gt : 1 < s := by
            have htm_1 : 1 ≤ tm := (one_le_div hθ₀ |>.mpr hle).trans htm_ge
            have h12 : 0 < 1 / (2 - θ₀) := div_pos zero_lt_one h2θ₀
            dsimp only [s]; linarith
          linarith
        nlinarith
      rw [Nat.cast_add, Nat.cast_one]
      dsimp only [s] at hstep
      have hadd : ((m : ℝ) + 1) / (2 - θ₀) + 1 / θ₀ =
          ((m : ℝ) / (2 - θ₀) + 1 / θ₀) + 1 / (2 - θ₀) := by
        ring
      linarith
  have hk_inv := hinv k
  have hpos_tk : 0 < (tsengTheta θ₀ k)⁻¹ := inv_pos.mpr (tsengTheta_pos hθ₀ k)
  have hle_inv := inv_anti₀ hpos_tk hk_inv
  rw [inv_inv] at hle_inv
  have heq_lhs : (2 - θ₀) / ((k : ℝ) + (2 - θ₀) / θ₀) =
      ((k : ℝ) / (2 - θ₀) + 1 / θ₀)⁻¹ := by
    have hne : (k : ℝ) + (2 - θ₀) / θ₀ ≠ 0 := by positivity
    field_simp [hθ₀.ne', h2θ₀.ne', hne]
  exact heq_lhs.trans_le hle_inv

end TsengSequence

section APPROXDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

/-- Single uniform-sampling APPROX step updating `(y, z)` with interpolation parameter `θ`. -/
noncomputable def approxStep (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (θ : ℝ) (i : Fin M) (state : E × E) : E × E :=
  let v := (1 - θ) • state.1 + θ • state.2
  let zNext := state.2 - ((M : ℝ) * θ * L i)⁻¹ • U i ((U i).adjoint (g v))
  let yNext := v + ((M : ℝ) * θ) • (zNext - state.2)
  (yNext, zNext)

/-- Defining formula for `Optimization.approxStep`. -/
theorem approxStep_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (θ : ℝ) (i : Fin M) (state : E × E) :
    approxStep U L g θ i state =
      let v := (1 - θ) • state.1 + θ • state.2
      let zNext := state.2 - ((M : ℝ) * θ * L i)⁻¹ • U i ((U i).adjoint (g v))
      (v + ((M : ℝ) * θ) • (zNext - state.2), zNext) :=
  rfl

/-- The first component of `approxStep` equals `rbcdStep` applied at the extrapolated point `v`
whenever `M ≠ 0` and `θ ≠ 0`. -/
theorem approxStep_fst_eq_rbcdStep [NeZero M] (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ)
    (g : E → E) {θ : ℝ} (hθ : θ ≠ 0) (i : Fin M) (state : E × E) :
    (approxStep U L g θ i state).1 =
      rbcdStep U L g i ((1 - θ) • state.1 + θ • state.2) := by
  dsimp only [approxStep, rbcdStep_apply]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMθ : (M : ℝ) * θ ≠ 0 := mul_ne_zero hM hθ
  rw [sub_sub_cancel_left, smul_neg, smul_smul, ← sub_eq_add_neg]
  congr 2
  field_simp [hM, hθ]

/-- APPROX coupled state trajectory `(y^k, z^k)` with `θ_0 = M⁻¹` along sample path `ω`. -/
noncomputable def approxIter (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) : ℕ → E × E
  | 0 => (y₀, z₀)
  | k + 1 =>
    approxStep U L g (tsengTheta (M : ℝ)⁻¹ k) (ω k) (approxIter U L g y₀ z₀ ω k)

/-- Initial APPROX state `approxIter U L g y₀ z₀ ω 0 = (y₀, z₀)`. -/
@[simp, grind =]
theorem approxIter_zero (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) :
    approxIter U L g y₀ z₀ ω 0 = (y₀, z₀) :=
  rfl

/-- Successor step for `approxIter`. -/
@[simp, grind =]
theorem approxIter_succ (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxIter U L g y₀ z₀ ω (k + 1) =
      approxStep U L g (tsengTheta (M : ℝ)⁻¹ k) (ω k) (approxIter U L g y₀ z₀ ω k) :=
  rfl

/-- Primal-dual output sequence `y^k = (approxIter ... k).1`. -/
noncomputable def approxY (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) : E :=
  (approxIter U L g y₀ z₀ ω k).1

/-- Defining formula for `Optimization.approxY`. -/
theorem approxY_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxY U L g y₀ z₀ ω k = (approxIter U L g y₀ z₀ ω k).1 :=
  rfl

/-- Initial value `approxY U L g y₀ z₀ ω 0 = y₀`. -/
@[simp, grind =]
theorem approxY_zero (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) :
    approxY U L g y₀ z₀ ω 0 = y₀ :=
  rfl

/-- Auxiliary momentum sequence `z^k = (approxIter ... k).2`. -/
noncomputable def approxZ (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) : E :=
  (approxIter U L g y₀ z₀ ω k).2

/-- Defining formula for `Optimization.approxZ`. -/
theorem approxZ_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxZ U L g y₀ z₀ ω k = (approxIter U L g y₀ z₀ ω k).2 :=
  rfl

/-- Extrapolated evaluation point `v^k = (1 - θ_k) y^k + θ_k z^k`. -/
noncomputable def approxV (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) : E :=
  let θ := tsengTheta (M : ℝ)⁻¹ k
  (1 - θ) • approxY U L g y₀ z₀ ω k + θ • approxZ U L g y₀ z₀ ω k

/-- Defining formula for `Optimization.approxV`. -/
theorem approxV_def (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxV U L g y₀ z₀ ω k =
      (1 - tsengTheta (M : ℝ)⁻¹ k) • approxY U L g y₀ z₀ ω k +
        tsengTheta (M : ℝ)⁻¹ k • approxZ U L g y₀ z₀ ω k :=
  rfl

/-- Finite-prefix version of `approxIter` depending only on `Fin k → Fin M`. -/
noncomputable def approxIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) : ∀ k : ℕ, (Fin k → Fin M) → E × E
  | 0, _ => (y₀, z₀)
  | k + 1, u =>
    approxStep U L g (tsengTheta (M : ℝ)⁻¹ k) (u (Fin.last k))
      (approxIterFin U L g y₀ z₀ k (Fin.init u))

/-- Exact prefix factorization for `approxIter`. -/
@[simp]
theorem approxIter_eq_approxIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxIter U L g y₀ z₀ ω k = approxIterFin U L g y₀ z₀ k (prefixView k ω) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [approxIter_succ, approxIterFin]
    have hinit : Fin.init (prefixView (k + 1) ω) = prefixView k ω := by
      ext j; simp [Fin.init_def]
    rw [ih, hinit]
    rfl

/-- Exact prefix factorization for `approxY`. -/
theorem approxY_eq_approxIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxY U L g y₀ z₀ ω k = (approxIterFin U L g y₀ z₀ k (prefixView k ω)).1 := by
  rw [approxY_def, approxIter_eq_approxIterFin]

/-- Exact prefix factorization for `approxZ`. -/
theorem approxZ_eq_approxIterFin (U : ∀ i : Fin M, B i →L[ℝ] E) (L : Fin M → ℝ) (g : E → E)
    (y₀ z₀ : E) (ω : ℕ → Fin M) (k : ℕ) :
    approxZ U L g y₀ z₀ ω k = (approxIterFin U L g y₀ z₀ k (prefixView k ω)).2 := by
  rw [approxZ_def, approxIter_eq_approxIterFin]

end APPROXDefs

section APPROXConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : ℕ} {B : Fin M → Type*}
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)] [∀ i, CompleteSpace (B i)]

private lemma approx_one_step_expected_lyapunov [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E}
    {L : Fin M → ℝ} {f : E → ℝ} {g : E → E} (hU : IsOrthogonalBlockFamily U)
    (hf : ConvexOn ℝ Set.univ f) (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (y z yStar : E) :
    let θ₀ : ℝ := (M : ℝ)⁻¹
    let avgF := (M : ℝ)⁻¹ * ∑ i : Fin M, f (approxStep U L g θ i (y, z)).1
    let avgZ := (M : ℝ)⁻¹ *
      ∑ i : Fin M, blockWeightedNormSq U L ((approxStep U L g θ i (y, z)).2 - yStar)
    1 / θ ^ 2 * (avgF - f yStar) + 1 / (2 * θ₀ ^ 2) * avgZ ≤
      (1 - θ) / θ ^ 2 * (f y - f yStar) +
        1 / (2 * θ₀ ^ 2) * blockWeightedNormSq U L (z - yStar) := by
  intro θ₀ avgF avgZ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  let v := (1 - θ) • y + θ • z
  have hF_step : ∀ i : Fin M,
      f (approxStep U L g θ i (y, z)).1 ≤
        f v - (2 * L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2 := fun i ↦ by
    rw [approxStep_fst_eq_rbcdStep U L g hθ_pos.ne' i (y, z)]
    exact rbcdStep_sub_le hLip (hL i) v
  have havgF_le : avgF ≤
      f v - (2 * (M : ℝ))⁻¹ * ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2 := by
    dsimp only [avgF]
    calc (M : ℝ)⁻¹ * ∑ i : Fin M, f (approxStep U L g θ i (y, z)).1
        ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, (f v - (2 * L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hF_step i) (by positivity)
      _ = (M : ℝ)⁻¹ * ((M : ℝ) * f v - ∑ i : Fin M, (2 * L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = f v - (2 * (M : ℝ))⁻¹ * ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2 := by
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul, Finset.mul_sum,
            Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  have hZ_step : ∀ i : Fin M,
      blockWeightedNormSq U L ((approxStep U L g θ i (y, z)).2 - yStar) =
        blockWeightedNormSq U L (z - yStar) -
          2 * ((M : ℝ) * θ)⁻¹ * ⟪(U i).adjoint (z - yStar), (U i).adjoint (g v)⟫_ℝ +
          ((M : ℝ) ^ 2 * θ ^ 2 * L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2 := fun i ↦ by
    let hvec : B i := -(((M : ℝ) * θ * L i)⁻¹ • (U i).adjoint (g v))
    have hrew : (approxStep U L g θ i (y, z)).2 - yStar = (z - yStar) + U i hvec := by
      dsimp only [approxStep, hvec]
      rw [map_neg, map_smul]; abel
    rw [hrew, blockWeightedNormSq_add_lift hU L i (z - yStar) hvec]
    simp only [hvec, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg hM_pos.le hθ_pos.le)
        (hL i).le)), mul_pow]
    have hLi_ne : L i ≠ 0 := (hL i).ne'
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    field_simp [hLi_ne, hM_ne, hθ_ne]; ring
  have havgZ_eq : avgZ =
      blockWeightedNormSq U L (z - yStar) -
        2 * ((M : ℝ) ^ 2 * θ)⁻¹ * ⟪z - yStar, g v⟫_ℝ +
        ((M : ℝ) ^ 3 * θ ^ 2)⁻¹ * ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2 := by
    dsimp only [avgZ]
    have hsumZ : ∑ i : Fin M, blockWeightedNormSq U L ((approxStep U L g θ i (y, z)).2 - yStar) =
        (M : ℝ) * blockWeightedNormSq U L (z - yStar) -
          2 * ((M : ℝ) * θ)⁻¹ * ⟪z - yStar, g v⟫_ℝ +
          ((M : ℝ) ^ 2 * θ ^ 2)⁻¹ * ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2 := by
      simp only [hZ_step, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← hU.inner_eq_sum_adjoint]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_inv, ← mul_assoc]
    rw [hsumZ, mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
    ring
  have hθ₀_eq : 1 / (2 * θ₀ ^ 2) = (M : ℝ) ^ 2 / 2 := by
    dsimp only [θ₀]; field_simp [hM_pos.ne']
  have hcancel :
      (1 / θ ^ 2) * ((2 * (M : ℝ))⁻¹ * ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2) =
      (1 / (2 * θ₀ ^ 2)) * (((M : ℝ) ^ 3 * θ ^ 2)⁻¹ *
        ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2) := by
    rw [hθ₀_eq]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    field_simp [hM_ne, hθ_ne]
  have hinner_eq : (1 / (2 * θ₀ ^ 2)) * (2 * ((M : ℝ) ^ 2 * θ)⁻¹ * ⟪z - yStar, g v⟫_ℝ) =
      θ⁻¹ * ⟪z - yStar, g v⟫_ℝ := by
    rw [hθ₀_eq]
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    field_simp [hM_ne, hθ_ne]
  have hconv_y := hf.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt v) y
  have hconv_s := hf.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt v) yStar
  have hv_comb : (1 - θ) • (y - v) + θ • (yStar - v) = -(θ • (z - yStar)) := by
    dsimp only [v]; module
  have hv_inner : (1 - θ) * ⟪g v, y - v⟫_ℝ + θ * ⟪g v, yStar - v⟫_ℝ =
      -(θ * ⟪z - yStar, g v⟫_ℝ) := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hv_comb,
      inner_neg_right, real_inner_smul_right, real_inner_comm]
  have hf_v_bd : f v - θ * ⟪z - yStar, g v⟫_ℝ ≤ (1 - θ) * f y + θ * f yStar := by
    have h1 := mul_le_mul_of_nonneg_left hconv_y (sub_nonneg.mpr hθ_le)
    have h2 := mul_le_mul_of_nonneg_left hconv_s hθ_pos.le
    linarith [show (1 - θ) * f v + θ * f v = f v by ring]
  have hscaled_v : 1 / θ ^ 2 * (f v - f yStar) - θ⁻¹ * ⟪z - yStar, g v⟫_ℝ ≤
      (1 - θ) / θ ^ 2 * (f y - f yStar) := by
    have hdiv := mul_le_mul_of_nonneg_left hf_v_bd (by positivity : 0 ≤ 1 / θ ^ 2)
    have hθ_ne : θ ≠ 0 := hθ_pos.ne'
    calc 1 / θ ^ 2 * (f v - f yStar) - θ⁻¹ * ⟪z - yStar, g v⟫_ℝ
        = 1 / θ ^ 2 * (f v - θ * ⟪z - yStar, g v⟫_ℝ) - 1 / θ ^ 2 * f yStar := by
            field_simp [hθ_ne]; ring
      _ ≤ 1 / θ ^ 2 * ((1 - θ) * f y + θ * f yStar) - 1 / θ ^ 2 * f yStar := by linarith
      _ = (1 - θ) / θ ^ 2 * (f y - f yStar) := by field_simp [hθ_ne]; ring
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right havgF_le (f yStar))
    (by positivity : 0 ≤ 1 / θ ^ 2)
  have h2 : 1 / (2 * θ₀ ^ 2) * avgZ =
      1 / (2 * θ₀ ^ 2) * blockWeightedNormSq U L (z - yStar) - θ⁻¹ * ⟪z - yStar, g v⟫_ℝ +
        (1 / (2 * θ₀ ^ 2)) *
          (((M : ℝ) ^ 3 * θ ^ 2)⁻¹ * ∑ i : Fin M, (L i)⁻¹ * ‖(U i).adjoint (g v)‖ ^ 2) := by
    rw [havgZ_eq, mul_add, mul_sub, hinner_eq]
  linarith

/-- **Fercoq–Richtárik Lyapunov recurrence for APPROX (Eq. (52))**: for every `k : ℕ`,
`1 / θ_k^2 * 𝔼[f(y^{k+1}) - f yStar] + 1 / (2 θ_0^2) * 𝔼[‖z^{k+1} - yStar‖_L^2]
  ≤ (1 - θ_0) / θ_0^2 * (f y₀ - f yStar) + 1 / (2 θ_0^2) * ‖z₀ - yStar‖_L^2`,
where `θ_0 = M⁻¹` and `θ_k = tsengTheta M⁻¹ k`. -/
theorem approx_lyapunov_recurrence [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) (y₀ z₀ yStar : E) (k : ℕ) :
    let θ₀ : ℝ := (M : ℝ)⁻¹
    let θ := tsengTheta θ₀
    1 / θ k ^ 2 *
        ∫ ω, (f (approxY U L g y₀ z₀ ω (k + 1)) - f yStar) ∂uniformIidMeasure M +
      1 / (2 * θ₀ ^ 2) *
        ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω (k + 1) - yStar)
          ∂uniformIidMeasure M ≤
      (1 - θ₀) / θ₀ ^ 2 * (f y₀ - f yStar) +
        1 / (2 * θ₀ ^ 2) * blockWeightedNormSq U L (z₀ - yStar) := by
  intro θ₀ θ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hθ₀_pos : 0 < θ₀ := inv_pos.mpr hM_pos
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hθ₀_le : θ₀ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM1)
  have hstep : ∀ n : ℕ,
      1 / θ (n + 1) ^ 2 *
          ∫ ω, (f (approxY U L g y₀ z₀ ω (n + 2)) - f yStar) ∂uniformIidMeasure M +
        1 / (2 * θ₀ ^ 2) *
          ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω (n + 2) - yStar)
            ∂uniformIidMeasure M ≤
        1 / θ n ^ 2 *
          ∫ ω, (f (approxY U L g y₀ z₀ ω (n + 1)) - f yStar) ∂uniformIidMeasure M +
        1 / (2 * θ₀ ^ 2) *
          ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω (n + 1) - yStar)
            ∂uniformIidMeasure M := fun n ↦ by
    let pF : (Fin (n + 1) → Fin M) → ℝ := fun u ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, (f (approxStep U L g (θ (n + 1)) i
        (approxIterFin U L g y₀ z₀ (n + 1) u)).1 - f yStar)
    let pZ : (Fin (n + 1) → Fin M) → ℝ := fun u ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, blockWeightedNormSq U L
        ((approxStep U L g (θ (n + 1)) i (approxIterFin U L g y₀ z₀ (n + 1) u)).2 - yStar)
    have hintF : ∫ ω, (f (approxY U L g y₀ z₀ ω (n + 2)) - f yStar) ∂uniformIidMeasure M =
        ∫ ω, pF (prefixView (n + 1) ω) ∂uniformIidMeasure M := by
      have hrew : (fun ω ↦ f (approxY U L g y₀ z₀ ω (n + 2)) - f yStar) =
          fun ω ↦ (fun u (i : Fin M) ↦ f (approxStep U L g (θ (n + 1)) i
            (approxIterFin U L g y₀ z₀ (n + 1) u)).1 - f yStar)
            (prefixView (n + 1) ω) (ω (n + 1)) := by
        ext ω
        dsimp only [approxY]
        rw [approxIter_succ, approxIter_eq_approxIterFin]
      have hint := integral_prefix_step_uniform_eq (M := M) (n + 1)
        (fun u (i : Fin M) ↦
          f (approxStep U L g (θ (n + 1)) i (approxIterFin U L g y₀ z₀ (n + 1) u)).1 - f yStar)
      simp only [smul_eq_mul] at hint
      rw [hrew, hint]
    have hintZ : ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω (n + 2) - yStar)
          ∂uniformIidMeasure M =
        ∫ ω, pZ (prefixView (n + 1) ω) ∂uniformIidMeasure M := by
      have hrew : (fun ω ↦ blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω (n + 2) - yStar)) =
          fun ω ↦ (fun u (i : Fin M) ↦ blockWeightedNormSq U L
            ((approxStep U L g (θ (n + 1)) i (approxIterFin U L g y₀ z₀ (n + 1) u)).2 - yStar))
            (prefixView (n + 1) ω) (ω (n + 1)) := by
        ext ω
        dsimp only [approxZ]
        rw [approxIter_succ, approxIter_eq_approxIterFin]
      have hint := integral_prefix_step_uniform_eq (M := M) (n + 1)
        (fun u (i : Fin M) ↦ blockWeightedNormSq U L
          ((approxStep U L g (θ (n + 1)) i (approxIterFin U L g y₀ z₀ (n + 1) u)).2 - yStar))
      simp only [smul_eq_mul] at hint
      rw [hrew, hint]
    have hintF0 : ∫ ω, (f (approxY U L g y₀ z₀ ω (n + 1)) - f yStar) ∂uniformIidMeasure M =
        ∫ ω, (f (approxIterFin U L g y₀ z₀ (n + 1) (prefixView (n + 1) ω)).1 - f yStar)
          ∂uniformIidMeasure M := by
      congr 1; ext ω; dsimp only [approxY]; rw [approxIter_eq_approxIterFin]
    have hintZ0 : ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω (n + 1) - yStar)
          ∂uniformIidMeasure M =
        ∫ ω, blockWeightedNormSq U L
          ((approxIterFin U L g y₀ z₀ (n + 1) (prefixView (n + 1) ω)).2 - yStar)
          ∂uniformIidMeasure M := by
      congr 1; ext ω; dsimp only [approxZ]; rw [approxIter_eq_approxIterFin]
    rw [hintF, hintZ, hintF0, hintZ0]
    have hiF : Integrable (fun ω ↦ pF (prefixView (n + 1) ω)) (uniformIidMeasure M) := by
      rw [uniformIidMeasure_def, iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (n + 1) pF
    have hiZ : Integrable (fun ω ↦ pZ (prefixView (n + 1) ω)) (uniformIidMeasure M) := by
      rw [uniformIidMeasure_def, iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (n + 1) pZ
    have hiF0 : Integrable (fun ω ↦ f (approxIterFin U L g y₀ z₀ (n + 1)
        (prefixView (n + 1) ω)).1 - f yStar) (uniformIidMeasure M) := by
      rw [uniformIidMeasure_def, iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (n + 1)
        (fun u ↦ f (approxIterFin U L g y₀ z₀ (n + 1) u).1 - f yStar)
    have hiZ0 : Integrable (fun ω ↦ blockWeightedNormSq U L
        ((approxIterFin U L g y₀ z₀ (n + 1) (prefixView (n + 1) ω)).2 - yStar))
        (uniformIidMeasure M) := by
      rw [uniformIidMeasure_def, iidSampleMeasure_def]
      exact integrable_comp_prefixView (fun _ ↦ uniformFinPMF M) (n + 1)
        (fun u ↦ blockWeightedNormSq U L ((approxIterFin U L g y₀ z₀ (n + 1) u).2 - yStar))
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiF.const_mul _)
      (hiZ.const_mul _)]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiF0.const_mul _)
      (hiZ0.const_mul _)]
    refine integral_mono ((hiF.const_mul _).add (hiZ.const_mul _))
      ((hiF0.const_mul _).add (hiZ0.const_mul _)) fun ω ↦ ?_
    have hpt := approx_one_step_expected_lyapunov hU hf hLip hL
      (tsengTheta_pos hθ₀_pos (n + 1)) (tsengTheta_le_one hθ₀_pos hθ₀_le (n + 1))
      (approxIterFin U L g y₀ z₀ (n + 1) (prefixView (n + 1) ω)).1
      (approxIterFin U L g y₀ z₀ (n + 1) (prefixView (n + 1) ω)).2 yStar
    have hsum_sub : pF (prefixView (n + 1) ω) =
        (M : ℝ)⁻¹ * ∑ i : Fin M, f (approxStep U L g (θ (n + 1)) i
          (approxIterFin U L g y₀ z₀ (n + 1) (prefixView (n + 1) ω))).1 - f yStar := by
      dsimp only [pF]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
    rw [hsum_sub]
    have hrec := tsengTheta_inv_sq_eq hθ₀_pos n
    change (1 - θ (n + 1)) / θ (n + 1) ^ 2 = 1 / θ n ^ 2 at hrec
    rwa [hrec] at hpt
  induction k with
  | zero =>
    let pF : (Fin 0 → Fin M) → ℝ := fun _ ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, f (approxStep U L g θ₀ i (y₀, z₀)).1 - f yStar
    let pZ : (Fin 0 → Fin M) → ℝ := fun _ ↦
      (M : ℝ)⁻¹ * ∑ i : Fin M, blockWeightedNormSq U L ((approxStep U L g θ₀ i (y₀, z₀)).2 - yStar)
    have hintF : ∫ ω, (f (approxY U L g y₀ z₀ ω 1) - f yStar) ∂uniformIidMeasure M = pF 0 := by
      have hrew : (fun ω ↦ f (approxY U L g y₀ z₀ ω 1) - f yStar) =
          fun ω ↦ (fun (_ : Fin 0 → Fin M) (i : Fin M) ↦
            f (approxStep U L g θ₀ i (y₀, z₀)).1 - f yStar) (prefixView 0 ω) (ω 0) := by
        ext ω
        dsimp only [approxY]
        rw [approxIter_succ, approxIter_zero, tsengTheta_zero]
      have hint := integral_prefix_step_uniform_eq (M := M) 0
        (fun (_ : Fin 0 → Fin M) (i : Fin M) ↦ f (approxStep U L g θ₀ i (y₀, z₀)).1 - f yStar)
      rw [hrew, hint]
      have hconst : (fun _ω : ℕ → Fin M ↦ (M : ℝ)⁻¹ •
          ∑ i : Fin M, (f (approxStep U L g θ₀ i (y₀, z₀)).1 - f yStar)) =
          fun _ ↦ pF 0 := by
        ext _; dsimp only [pF]
        rw [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne',
          one_mul]
      rw [hconst, integral_const]
      simp
    have hintZ : ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω 1 - yStar)
          ∂uniformIidMeasure M = pZ 0 := by
      have hrew : (fun ω ↦ blockWeightedNormSq U L (approxZ U L g y₀ z₀ ω 1 - yStar)) =
          fun ω ↦ (fun (_ : Fin 0 → Fin M) (i : Fin M) ↦
            blockWeightedNormSq U L ((approxStep U L g θ₀ i (y₀, z₀)).2 - yStar))
            (prefixView 0 ω) (ω 0) := by
        ext ω
        dsimp only [approxZ]
        rw [approxIter_succ, approxIter_zero, tsengTheta_zero]
      have hint := integral_prefix_step_uniform_eq (M := M) 0
        (fun (_ : Fin 0 → Fin M) (i : Fin M) ↦
          blockWeightedNormSq U L ((approxStep U L g θ₀ i (y₀, z₀)).2 - yStar))
      rw [hrew, hint]
      have hconst : (fun _ω : ℕ → Fin M ↦ (M : ℝ)⁻¹ •
          ∑ i : Fin M, blockWeightedNormSq U L ((approxStep U L g θ₀ i (y₀, z₀)).2 - yStar)) =
          fun _ ↦ pZ 0 := by
        ext _; dsimp only [pZ]; rw [smul_eq_mul]
      rw [hconst, integral_const]
      simp
    rw [hintF, hintZ]
    dsimp only [θ]
    rw [tsengTheta_zero]
    exact approx_one_step_expected_lyapunov hU hf hLip hL hθ₀_pos hθ₀_le y₀ z₀ yStar
  | succ m ih => exact (hstep m).trans ih

/-- **APPROX `O(1/k^2)` suboptimality convergence rate** (`k ≥ 1`, `IsMinOn f Set.univ yStar`):
`𝔼[f (approxY U L g y₀ y₀ ω k) - f yStar] ≤
  (4 M^2 / (k - 1 + 2 M)^2) * ((1 - M⁻¹) * (f y₀ - f yStar) + (1/2) * ‖y₀ - yStar‖_L^2)`. -/
theorem approx_sub_expectation_le [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) {y₀ yStar : E}
    (hmin : IsMinOn f Set.univ yStar) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (f (approxY U L g y₀ y₀ ω k) - f yStar) ∂uniformIidMeasure M ≤
      (4 * (M : ℝ) ^ 2 / ((k : ℝ) - 1 + 2 * (M : ℝ)) ^ 2) *
        ((1 - (M : ℝ)⁻¹) * (f y₀ - f yStar) +
          (1 / 2 : ℝ) * blockWeightedNormSq U L (y₀ - yStar)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hθ₀_pos : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hM_pos
  have hθ₀_le : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have hlyap := approx_lyapunov_recurrence hU hf hLip hL y₀ y₀ yStar m
  have hZ_nn : 0 ≤ (1 / (2 * ((M : ℝ)⁻¹) ^ 2)) *
      ∫ ω, blockWeightedNormSq U L (approxZ U L g y₀ y₀ ω (m + 1) - yStar)
        ∂uniformIidMeasure M :=
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦
      blockWeightedNormSq_nonneg (fun i ↦ (hL i).le) _)
  have h1 : 1 / tsengTheta (M : ℝ)⁻¹ m ^ 2 *
      ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - f yStar) ∂uniformIidMeasure M ≤
      (1 - (M : ℝ)⁻¹) / ((M : ℝ)⁻¹) ^ 2 * (f y₀ - f yStar) +
        1 / (2 * ((M : ℝ)⁻¹) ^ 2) * blockWeightedNormSq U L (y₀ - yStar) := by
    linarith
  have hθ_pos : 0 < tsengTheta (M : ℝ)⁻¹ m := tsengTheta_pos hθ₀_pos m
  have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (tsengTheta (M : ℝ)⁻¹ m))
  have hcancel : tsengTheta (M : ℝ)⁻¹ m ^ 2 *
      (1 / tsengTheta (M : ℝ)⁻¹ m ^ 2 *
        ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - f yStar) ∂uniformIidMeasure M) =
      ∫ ω, (f (approxY U L g y₀ y₀ ω (m + 1)) - f yStar) ∂uniformIidMeasure M := by
    field_simp [hθ_pos.ne']
  rw [hcancel] at hmul
  let C₀ : ℝ :=
    (1 - (M : ℝ)⁻¹) * (f y₀ - f yStar) + (1 / 2 : ℝ) * blockWeightedNormSq U L (y₀ - yStar)
  have hC0_nn : 0 ≤ C₀ := by
    have hfy : 0 ≤ f y₀ - f yStar := sub_nonneg.mpr (hmin (mem_univ y₀))
    have h1m : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr hθ₀_le
    have hZ0 : 0 ≤ blockWeightedNormSq U L (y₀ - yStar) :=
      blockWeightedNormSq_nonneg (fun i ↦ (hL i).le) _
    positivity
  have hR_eq : tsengTheta (M : ℝ)⁻¹ m ^ 2 *
      ((1 - (M : ℝ)⁻¹) / ((M : ℝ)⁻¹) ^ 2 * (f y₀ - f yStar) +
        1 / (2 * ((M : ℝ)⁻¹) ^ 2) * blockWeightedNormSq U L (y₀ - yStar)) =
      (tsengTheta (M : ℝ)⁻¹ m ^ 2 * (M : ℝ) ^ 2) * C₀ := by
    dsimp only [C₀]
    field_simp [hM_pos.ne']
  rw [hR_eq] at hmul
  have hθ_bd : tsengTheta (M : ℝ)⁻¹ m ≤ 2 / ((m : ℝ) + 2 * (M : ℝ)) := by
    have h := tsengTheta_le_div hθ₀_pos hθ₀_le m
    rwa [show 2 / (M : ℝ)⁻¹ = 2 * (M : ℝ) by field_simp [hM_pos.ne']] at h
  have hθ_sq : tsengTheta (M : ℝ)⁻¹ m ^ 2 * (M : ℝ) ^ 2 ≤
      4 * (M : ℝ) ^ 2 / (((m + 1 : ℕ) : ℝ) - 1 + 2 * (M : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ hθ_pos.le hθ_bd 2
    rw [div_pow] at hsq
    have hcast : (((m + 1 : ℕ) : ℝ) - 1 + 2 * (M : ℝ)) = (m : ℝ) + 2 * (M : ℝ) := by
      push_cast; ring
    rw [hcast]
    calc tsengTheta (M : ℝ)⁻¹ m ^ 2 * (M : ℝ) ^ 2
        ≤ (2 ^ 2 / ((m : ℝ) + 2 * (M : ℝ)) ^ 2) * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = 4 * (M : ℝ) ^ 2 / ((m : ℝ) + 2 * (M : ℝ)) ^ 2 := by ring
  exact hmul.trans (mul_le_mul_of_nonneg_right hθ_sq hC0_nn)

/-- At `k = 0`, the real-index `O(1/k^2)` formula of `approx_sub_expectation_le` remains valid
whenever `IsMinOn f Set.univ yStar`. -/
theorem approx_sub_expectation_le_zero [NeZero M] {U : ∀ i : Fin M, B i →L[ℝ] E} {L : Fin M → ℝ}
    {f : E → ℝ} {g : E → E} (hU : IsOrthogonalBlockFamily U) (hf : ConvexOn ℝ Set.univ f)
    (hLip : HasBlockLipschitzGrad U L f g) (hL : ∀ i, 0 < L i) {y₀ yStar : E}
    (hmin : IsMinOn f Set.univ yStar) :
    ∫ ω, (f (approxY U L g y₀ y₀ ω 0) - f yStar) ∂uniformIidMeasure M ≤
      (4 * (M : ℝ) ^ 2 / ((0 : ℝ) - 1 + 2 * (M : ℝ)) ^ 2) *
        ((1 - (M : ℝ)⁻¹) * (f y₀ - f yStar) +
          (1 / 2 : ℝ) * blockWeightedNormSq U L (y₀ - yStar)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hden_pos : 0 < 2 * (M : ℝ) - 1 := by linarith
  have hlhs_fn : (fun ω ↦ f (approxY U L g y₀ y₀ ω 0) - f yStar) = fun _ ↦ f y₀ - f yStar :=
    funext fun _ ↦ by dsimp only [approxY]; rw [approxIter_zero]
  have hlhs :
      ∫ ω, (f (approxY U L g y₀ y₀ ω 0) - f yStar) ∂uniformIidMeasure M = f y₀ - f yStar := by
    rw [hlhs_fn, integral_const]; simp
  rw [hlhs, show (0 : ℝ) - 1 + 2 * (M : ℝ) = 2 * (M : ℝ) - 1 by ring]
  have hsub := sub_le_half_weighted_norm_sq_of_hasBlockLipschitzGrad hU hf hLip hL 0 hmin y₀
  simp only [Real.rpow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sub_zero, Real.rpow_one] at hsub
  have hscale : (M : ℝ) / 2 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
  have hW_nn : 0 ≤ blockWeightedNormSq U L (y₀ - yStar) :=
    blockWeightedNormSq_nonneg (fun i ↦ (hL i).le) _
  have hW_bd : f y₀ - f yStar ≤ 2 * (M : ℝ) ^ 2 * blockWeightedNormSq U L (y₀ - yStar) :=
    hsub.trans (mul_le_mul_of_nonneg_right (by linarith) hW_nn)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hden_pos)]
  have hid : 4 * (M : ℝ) ^ 2 * (1 - (M : ℝ)⁻¹) = 4 * (M : ℝ) ^ 2 - 4 * (M : ℝ) := by
    field_simp [hM_pos.ne']
  have hexp :
      4 * (M : ℝ) ^ 2 *
          ((1 - (M : ℝ)⁻¹) * (f y₀ - f yStar) +
            (1 / 2 : ℝ) * blockWeightedNormSq U L (y₀ - yStar)) =
        (4 * (M : ℝ) ^ 2 - 4 * (M : ℝ)) * (f y₀ - f yStar) +
          2 * (M : ℝ) ^ 2 * blockWeightedNormSq U L (y₀ - yStar) := by
    rw [mul_add, ← mul_assoc, hid]; ring
  rw [hexp]
  nlinarith

end APPROXConvergence

section Witnesses

/-- Positive witness: on `EuclideanSpace ℝ (Fin 2)` with `M = 2` and `f y = (1/2) ‖y‖^2`,
one step of APPROX from `y₀ = z₀ = !₂[1, 1]` reduces the expected objective value from `1` to
`1/2`. -/
theorem exists_nontrivial_approx_witness :
    let blockOf : Fin 2 → Fin 2 := id
    let U := partitionBlockU blockOf
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∫ ω, (f (approxY U L id y₀ y₀ ω 1) - 0) ∂uniformIidMeasure 2 = 1 / 2 ∧
      (1 / 2 : ℝ) < f y₀ := by
  dsimp only
  let blockOf : Fin 2 → Fin 2 := id
  let U := partitionBlockU blockOf
  let L : Fin 2 → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hy₀ : f y₀ = 1 := by
    dsimp [f]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [y₀]; norm_num
  have hstep0 : (approxStep U L id (1 / 2 : ℝ) 0 (y₀, y₀)).1 = WithLp.toLp 2 ![0, 1] := by
    rw [approxStep_fst_eq_rbcdStep U L id (by norm_num) 0 (y₀, y₀)]
    have hv : (1 - (1 / 2 : ℝ)) • y₀ + (1 / 2 : ℝ) • y₀ = y₀ := by module
    rw [hv]
    ext r; fin_cases r
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, blockOf]
  have hstep1 : (approxStep U L id (1 / 2 : ℝ) 1 (y₀, y₀)).1 = WithLp.toLp 2 ![1, 0] := by
    rw [approxStep_fst_eq_rbcdStep U L id (by norm_num) 1 (y₀, y₀)]
    have hv : (1 - (1 / 2 : ℝ)) • y₀ + (1 / 2 : ℝ) • y₀ = y₀ := by module
    rw [hv]
    ext r; fin_cases r
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, blockOf]
    · simp [rbcdStep_apply, U, L, y₀, partitionBlockU_apply, adjoint_partitionBlockU_apply,
        blockOf]
  have hθ0 : tsengTheta ((2 : ℕ) : ℝ)⁻¹ 0 = 1 / 2 := by norm_num
  have hint1 : ∫ ω, (f (approxY U L id y₀ y₀ ω 1) - 0) ∂uniformIidMeasure 2 = 1 / 2 := by
    let F : (Fin 1 → Fin 2) → ℝ := fun u ↦ f (approxStep U L id (1 / 2 : ℝ) (u 0) (y₀, y₀)).1
    have hcomp : (fun ω ↦ f (approxY U L id y₀ y₀ ω 1) - 0) = fun ω ↦ F (prefixView 1 ω) := by
      ext ω
      dsimp only [approxY, F]
      rw [approxIter_succ, approxIter_zero, hθ0, sub_zero]
      rfl
    rw [hcomp, uniformIidMeasure_def, iidSampleMeasure_def, integral_comp_prefixView]
    let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
      { toFun := fun a _ ↦ a
        invFun := fun u ↦ u 0
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by ext i; fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [e, Equiv.coe_fn_mk, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      uniformFinPMF_apply, smul_eq_mul, F, hstep0, hstep1, f]
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp; norm_num
  have hlt : (1 / 2 : ℝ) < f y₀ := by rw [hy₀]; norm_num
  exact ⟨hint1, hlt⟩

/-- Negative sharpness witness: the Fercoq–Richtárik Lyapunov inequality of
`approx_lyapunov_recurrence` fails at index `k = 0` (`approxY ... 0`) when `θ₀ < 1` (`M = 2`):
`1 / θ₀^2 * (f y₀ - fStar) + 1/(2 θ₀^2) * ‖y₀ - yStar‖_L^2 > (1 - θ₀)/θ₀^2 * ...`. -/
theorem exists_approx_lyapunov_zero_failure :
    let θ₀ : ℝ := (2 : ℝ)⁻¹
    let blockOf : Fin 2 → Fin 2 := id
    let U := partitionBlockU blockOf
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (1 - θ₀) / θ₀ ^ 2 * (f y₀ - f 0) + 1 / (2 * θ₀ ^ 2) * blockWeightedNormSq U L (y₀ - 0) <
      1 / θ₀ ^ 2 * ∫ ω, (f (approxY U L id y₀ y₀ ω 0) - f 0) ∂uniformIidMeasure 2 +
        1 / (2 * θ₀ ^ 2) * ∫ ω, blockWeightedNormSq U L (approxZ U L id y₀ y₀ ω 0 - 0)
          ∂uniformIidMeasure 2 := by
  dsimp only
  have h0y :
      (fun ω ↦ (1 / 2 : ℝ) *
          ‖approxY (partitionBlockU id) (fun _ ↦ (1 : ℝ)) id (WithLp.toLp 2 ![1, 1])
            (WithLp.toLp 2 ![1, 1]) ω 0‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2) =
      fun _ ↦ (1 / 2 : ℝ) * ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
    funext fun _ ↦ by dsimp only [approxY]; rw [approxIter_zero]
  have h0z :
      (fun ω ↦ blockWeightedNormSq (partitionBlockU id) (fun _ ↦ (1 : ℝ))
        (approxZ (partitionBlockU id) (fun _ ↦ (1 : ℝ)) id
          (WithLp.toLp 2 ![1, 1]) (WithLp.toLp 2 ![1, 1]) ω 0 - 0)) =
      fun _ ↦ blockWeightedNormSq (partitionBlockU id) (fun _ ↦ (1 : ℝ))
        (WithLp.toLp 2 ![1, 1] - 0) :=
    funext fun _ ↦ by dsimp only [approxZ]; rw [approxIter_zero]
  rw [h0y, h0z]
  simp only [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul, sub_zero]
  have hy₀ : (1 / 2 : ℝ) * ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hf0 : (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by simp
  have hw : blockWeightedNormSq (partitionBlockU id) (fun _ ↦ (1 : ℝ))
      (WithLp.toLp 2 ![1, 1]) = ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
    blockWeightedNormSq_one (isOrthogonalBlockFamily_partition id) _
  have hnorm2 : ‖(WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  rw [hy₀, hf0, hw, hnorm2]
  norm_num

end Witnesses

end Optimization
