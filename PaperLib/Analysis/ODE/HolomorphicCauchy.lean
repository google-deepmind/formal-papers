module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Holomorphic First-Order Ordinary Differential Equations and Cauchy's Method of Majorants

Classical local existence, quantitative Cauchy–Lindelöf majorant radius, uniform-radius family
existence, and connected-domain uniqueness for holomorphic first-order ODEs `w'(z) = f(z, w(z))`
in `ℂ`.

## Main declarations

- `Complex.cauchyLindelofRadius` (`_def`, `_zero_left`, `_zero_mid`, `_pos`, `_lt`): explicit
  Cauchy–Lindelöf radius `a * (1 - Real.exp (-b / (2 * a * T)))`.
- `Complex.exists_holomorphic_ode_sol_of_coeff_bound`, `_of_tsum_le`, `_of_norm_le`: quantitative
  Cauchy–Lindelöf existence on `Metric.ball z₀ (cauchyLindelofRadius a b T)`.
- `Complex.exists_holomorphic_ode_sol_of_differentiableOn`,
  `Complex.exists_uniform_radius_holomorphic_ode_sol`: local existence on open domains and
  uniform-radius family existence on concentric quarter-bidiscs.
- `Complex.eqOn_holomorphic_ode_sol`: connected-domain uniqueness on open preconnected domains.
- `Complex.exp_solves_holomorphic_ode`, `Complex.eq_exp_of_hasDerivAt_self`: concrete witness
  on `ℂ`.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Complex

/-! ### Cauchy–Lindelöf radius -/

/-- The Cauchy–Lindelöf existence radius `a * (1 - exp (-b / (2 * a * T)))` for the holomorphic
first-order initial value problem `w' = f(z, w)` on a bidisc of radii `(a, b)` with bound `T`. -/
noncomputable def cauchyLindelofRadius (a b T : ℝ) : ℝ :=
  a * (1 - Real.exp (-b / (2 * a * T)))

theorem cauchyLindelofRadius_def (a b T : ℝ) :
    cauchyLindelofRadius a b T = a * (1 - Real.exp (-b / (2 * a * T))) := by
  rw [cauchyLindelofRadius]

@[simp, grind =]
theorem cauchyLindelofRadius_zero_left (b T : ℝ) : cauchyLindelofRadius 0 b T = 0 := by
  simp [cauchyLindelofRadius]

@[simp, grind =]
theorem cauchyLindelofRadius_zero_mid (a T : ℝ) : cauchyLindelofRadius a 0 T = 0 := by
  simp [cauchyLindelofRadius]

/-- The Cauchy–Lindelöf radius is strictly positive whenever `a > 0`, `b > 0`, and `T > 0`. -/
theorem cauchyLindelofRadius_pos {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    0 < cauchyLindelofRadius a b T := by
  rw [cauchyLindelofRadius_def]
  exact mul_pos ha (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (by positivity))))

/-- The Cauchy–Lindelöf radius is strictly smaller than `a` whenever `0 < a`. -/
theorem cauchyLindelofRadius_lt {a b T : ℝ} (ha : 0 < a) : cauchyLindelofRadius a b T < a := by
  rw [cauchyLindelofRadius_def]; nlinarith [Real.exp_pos (-b / (2 * a * T))]

/-! ### Formal power series composition coefficients and ODE recurrence -/

section MajorantHelpers

/-- The `k`-th coefficient of the `s`-th Cauchy power of a formal power series `α`. -/
private def powCoeff {R : Type*} [Semiring R] (α : ℕ → R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | s + 1, k => ∑ j ∈ Finset.range (k + 1), powCoeff α s j * α (k - j)

private lemma powCoeff_eq_zero_of_lt {R : Type*} [Semiring R] {α : ℕ → R} (h0 : α 0 = 0) :
    ∀ {s k : ℕ}, k < s → powCoeff α s k = 0
  | 0, _, hk => (Nat.not_lt_zero _ hk).elim
  | s + 1, k, hk => Finset.sum_eq_zero fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjs : j < s
    · rw [powCoeff_eq_zero_of_lt h0 hjs, zero_mul]
    · rw [show k - j = 0 by omega, h0, mul_zero]

private lemma powCoeff_congr {R : Type*} [Semiring R] {α β : ℕ → R} :
    ∀ {s k : ℕ}, (∀ m ≤ k, α m = β m) → powCoeff α s k = powCoeff β s k
  | 0, 0, _ | 0, _ + 1, _ => rfl
  | s + 1, k, h => Finset.sum_congr rfl fun j hj ↦ by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [powCoeff_congr (fun m hm ↦ h m (hm.trans hjk)), h (k - j) (Nat.sub_le k j)]

private lemma powCoeff_ofReal (B : ℕ → ℝ) :
    ∀ s k : ℕ, powCoeff (fun n ↦ (B n : ℂ)) s k = ((powCoeff B s k : ℝ) : ℂ)
  | 0, 0 | 0, _ + 1 => by simp [powCoeff]
  | s + 1, k => by
    simp only [powCoeff, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [powCoeff_ofReal B s j]

private lemma powCoeff_nonneg {B : ℕ → ℝ} :
    ∀ {s k : ℕ}, (∀ m ≤ k, 0 ≤ B m) → 0 ≤ powCoeff B s k
  | 0, 0, _ | 0, _ + 1, _ => by simp [powCoeff]
  | s + 1, k, hB => Finset.sum_nonneg fun j hj ↦
      mul_nonneg (powCoeff_nonneg fun m hm ↦ hB m (hm.trans (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj)))) (hB (k - j) (Nat.sub_le k j))

private lemma norm_powCoeff_le {α : ℕ → ℂ} {B : ℕ → ℝ} (hB : ∀ m, 0 ≤ B m) :
    ∀ {s k : ℕ}, (∀ m ≤ k, ‖α m‖ ≤ B m) → ‖powCoeff α s k‖ ≤ powCoeff B s k
  | 0, 0, _ | 0, _ + 1, _ => by simp [powCoeff]
  | s + 1, k, h => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
    rw [norm_mul]
    exact mul_le_mul (norm_powCoeff_le hB fun m hm ↦ h m (hm.trans (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hj)))) (h (k - j) (Nat.sub_le k j)) (norm_nonneg _)
      (powCoeff_nonneg fun m _ ↦ hB m))

/-- Structural recursion building the prefix `0..n` of formal ODE solution coefficients. -/
private def odePrefix {R : Type*} [Semiring R] [Div R] (c : ℕ → ℕ → R) : ℕ → (ℕ → R)
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := odePrefix c n
    fun k ↦ if k = n + 1 then
      (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff prev s (n - r)) / ((n + 1 : ℕ) : R)
    else prev k

/-- The `n`-th Taylor coefficient of the formal solution of `w' = ∑ c_{r,s} z^r w^s`. -/
private def odeCoeff {R : Type*} [Semiring R] [Div R] (c : ℕ → ℕ → R) (n : ℕ) : R :=
  odePrefix c n n

private lemma odePrefix_eq_of_le {R : Type*} [Semiring R] [Div R] (c : ℕ → ℕ → R) :
    ∀ {n k : ℕ}, k ≤ n → odePrefix c n k = odeCoeff c k
  | 0, k, hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k = n + 1
    · subst hkn; rfl
    · simp only [odePrefix, hkn, ↓reduceIte]
      exact odePrefix_eq_of_le c (Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn))

private lemma odeCoeff_zero {R : Type*} [Semiring R] [Div R] (c : ℕ → ℕ → R) :
    odeCoeff c 0 = 0 := rfl

private lemma odeCoeff_succ {R : Type*} [Semiring R] [Div R] (c : ℕ → ℕ → R) (n : ℕ) :
    odeCoeff c (n + 1) =
      (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff (odeCoeff c) s (n - r)) / ((n + 1 : ℕ) : R) := by
  simp only [odeCoeff, odePrefix, ↓reduceIte]
  exact congrArg (· / ((n + 1 : ℕ) : R)) (Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun s _ ↦ congrArg (c r s * ·)
      (powCoeff_congr fun m hm ↦ odePrefix_eq_of_le c (hm.trans (Nat.sub_le n r))))

private lemma odeCoeff_majorant_nonneg {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T) :
    ∀ n : ℕ, 0 ≤ odeCoeff (fun r s ↦ T / (a ^ r * b ^ s)) n := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [odeCoeff_zero]
    | succ m =>
      rw [odeCoeff_succ]
      exact div_nonneg (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (by positivity) (powCoeff_nonneg fun k hk ↦
          ih k (Nat.lt_succ_of_le (hk.trans (Nat.sub_le m r))))) (by positivity)

private lemma norm_odeCoeff_le_majorant {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {c : ℕ → ℕ → ℂ} (hc : ∀ r s, ‖c r s‖ ≤ T / (a ^ r * b ^ s)) :
    ∀ n : ℕ, ‖odeCoeff c n‖ ≤ odeCoeff (fun r s ↦ T / (a ^ r * b ^ s)) n := fun n ↦ by
  have hB := odeCoeff_majorant_nonneg ha hb hT
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [odeCoeff_zero]
    | succ m =>
      rw [odeCoeff_succ, odeCoeff_succ, norm_div, Complex.norm_natCast]
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_))) (by positivity)
      rw [norm_mul]
      exact mul_le_mul (hc r s)
        (norm_powCoeff_le hB fun k hk ↦ ih k (Nat.lt_succ_of_le (hk.trans (Nat.sub_le m r))))
        (norm_nonneg _) (by positivity)

/-! ### Power series uniqueness, termwise differentiation, and double-series rearrangement -/

/-- Uniqueness of scalar power series coefficients on an open disc centered at `0`. -/
private lemma powerSeries_coeff_unique {a b : ℕ → ℂ} {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n ↦ a n * z ^ n) (g z))
    (hb : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n ↦ b n * z ^ n) (g z)) : a = b := by
  have mkFPS : ∀ {u : ℕ → ℂ}, (∀ z ∈ ball (0 : ℂ) r, HasSum (fun n ↦ u n * z ^ n) (g z)) →
      HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ u) 0 := fun {u} hu ↦ by
    have hr2 : (0 : ℝ) < r / 2 := half_pos hr
    let r2 : NNReal := ⟨r / 2, hr2.le⟩
    have hsum := (hu ((r2 : ℝ) : ℂ) (by
      simp [mem_ball, show (r2 : ℝ) < r from half_lt_self hr])).summable
    obtain ⟨C, hC⟩ := (by simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm :
      Tendsto (fun n ↦ ‖u n * ((r2 : ℝ) : ℂ) ^ n‖) atTop (𝓝 0)).bddAbove_range
    have hrad : ENNReal.ofReal (r / 2) ≤ (FormalMultilinearSeries.ofScalars ℂ u).radius := by
      rw [show ENNReal.ofReal (r / 2) = (r2 : ENNReal) from ENNReal.ofReal_eq_coe_nnreal hr2.le]
      refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]
      simpa [norm_mul, norm_pow, abs_of_nonneg (NNReal.coe_nonneg r2)] using hC ⟨n, rfl⟩
    refine ⟨ENNReal.ofReal (r / 2), hrad, ENNReal.ofReal_pos.mpr hr2, fun {y} hy ↦ ?_⟩
    rw [mem_eball, edist_zero_right, ← ofReal_norm] at hy
    simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hu y (by rw [mem_ball, dist_zero_right]
               exact ((ENNReal.ofReal_lt_ofReal_iff hr2).mp hy).trans (half_lt_self hr))
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((mkFPS ha).eq_formalMultilinearSeries (mkFPS hb))

/-- Term-by-term differentiation of a convergent complex power series on an open disc, together
with absolute summability of the differentiated series. -/
private lemma hasDerivAt_powerSeries {α : ℕ → ℂ} {z₀ w₀ z : ℂ} {R : ℝ}
    (hsum : ∀ r ∈ Ioo 0 R, Summable (fun n ↦ ‖α n‖ * r ^ n)) (hz : z ∈ ball z₀ R) :
    HasDerivAt (fun ζ ↦ w₀ + ∑' n, α n * (ζ - z₀) ^ n)
      (∑' n : ℕ, (((n + 1 : ℕ) : ℂ) * α (n + 1)) * (z - z₀) ^ n) z ∧
    Summable (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : ℂ) * α (n + 1)) * (z - z₀) ^ n‖) := by
  have hz_lt : ‖z - z₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
  let r₁ : ℝ := (‖z - z₀‖ + R) / 2; let r₂ : ℝ := (r₁ + R) / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [norm_nonneg (z - z₀)]
  have hr₁_lt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt : r₂ < R := by dsimp [r₁, r₂]; linarith
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt
  obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr₁_pos.le hr₂_pos.le)
    ((div_lt_one hr₂_pos).mpr hr₁_lt)).bddAbove_range
  let g : ℕ → ℂ → ℂ := fun n ζ ↦ α n * (ζ - z₀) ^ n
  let g' : ℕ → ℂ → ℂ := fun n ζ ↦ match n with
    | 0 => 0
    | k + 1 => (((k + 1 : ℕ) : ℂ) * α (k + 1)) * (ζ - z₀) ^ k
  have hbound : ∀ n, ∀ ζ ∈ ball z₀ r₁, ‖g' n ζ‖ ≤ C / r₁ * (‖α n‖ * r₂ ^ n) := by
    intro n ζ hζ; cases n with
    | zero => have hC0 : 0 ≤ C := by simpa using hC ⟨0, rfl⟩
              simp only [g', norm_zero]; positivity
    | succ k =>
      have hζ_le : ‖ζ - z₀‖ ≤ r₁ := (by simpa [mem_ball, dist_eq_norm] using hζ : _ < _).le
      have hCk : ((k + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ (k + 1) ≤ C := hC ⟨k + 1, rfl⟩
      simp only [g', norm_mul, norm_pow, Complex.norm_natCast]
      calc ((k + 1 : ℕ) : ℝ) * ‖α (k + 1)‖ * ‖ζ - z₀‖ ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * ‖α (k + 1)‖ * r₁ ^ k := by gcongr
        _ = (((k + 1 : ℕ) : ℝ) * (r₁ / r₂) ^ (k + 1)) / r₁ *
            (‖α (k + 1)‖ * r₂ ^ (k + 1)) := by
            rw [div_pow r₁ r₂, pow_succ r₁ k]; field_simp [hr₁_pos.ne', hr₂_pos.ne']
        _ ≤ (C / r₁) * (‖α (k + 1)‖ * r₂ ^ (k + 1)) := by gcongr
  have hu := (hsum r₂ ⟨hr₂_pos, hr₂_lt⟩).mul_left (C / r₁)
  have hz_r₁ : z ∈ ball z₀ r₁ := by rw [mem_ball, dist_eq_norm]; dsimp [r₁]; linarith
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected (g := g) hu isOpen_ball
    (convex_ball z₀ r₁).isPreconnected (fun n ζ _ ↦ by
      cases n with
      | zero => simpa [g, g'] using hasDerivAt_const ζ (α 0)
      | succ k =>
        convert (((hasDerivAt_id' ζ).sub_const z₀).fun_pow (k + 1)).const_mul
          (α (k + 1)) using 1
        simp only [Nat.add_sub_cancel, mul_one]; ring)
    hbound (mem_ball_self hr₁_pos)
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [g, zero_pow (by simpa using hn)])
    hz_r₁
  have hnorm_g' := hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hbound n z hz_r₁)
  rw [hnorm_g'.of_norm.tsum_eq_zero_add] at htsum_deriv
  exact ⟨by simpa [g'] using htsum_deriv.const_add w₀,
    hnorm_g'.comp_injective Nat.succ_injective⟩

/-- Norm summability and `U ^ s` bound for the `s`-th Cauchy power `powCoeff α s`. -/
private lemma powCoeff_norm_sum_le {α : ℕ → ℂ} {t : ℂ}
    (hsum : Summable (fun k ↦ ‖α k‖ * ‖t‖ ^ k)) (s : ℕ) :
    Summable (fun k ↦ ‖powCoeff α s k‖ * ‖t‖ ^ k) ∧
      (∑' k, ‖powCoeff α s k‖ * ‖t‖ ^ k) ≤ (∑' k, ‖α k‖ * ‖t‖ ^ k) ^ s := by
  induction s with
  | zero =>
    rw [show (fun k ↦ ‖powCoeff α 0 k‖ * ‖t‖ ^ k) =
        fun k ↦ if k = 0 then (1 : ℝ) else 0 by ext k; cases k <;> simp [powCoeff]]
    exact ⟨summable_of_ne_finset_zero (s := {0}) (by simp), by simp [tsum_ite_eq]⟩
  | succ s ih =>
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (ih.1.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hsum.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)
    have hle_term : ∀ k, ‖powCoeff α (s + 1) k‖ * ‖t‖ ^ k ≤ ∑ j ∈ Finset.range (k + 1),
        (‖powCoeff α s j‖ * ‖t‖ ^ j) * (‖α (k - j)‖ * ‖t‖ ^ (k - j)) := fun k ↦
      (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans_eq (by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [norm_mul, show ‖t‖ ^ k = ‖t‖ ^ j * ‖t‖ ^ (k - j) by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring)
    have hsum_succ := hprod.summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term
    refine ⟨hsum_succ, (hsum_succ.tsum_le_tsum hle_term hprod.summable).trans ?_⟩
    rw [hprod.tsum_eq, pow_succ]
    exact mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg fun _ ↦ by positivity)

/-- The `s`-th power of an absolutely convergent power series is represented by `powCoeff α s`. -/
private lemma hasSum_powCoeff {α : ℕ → ℂ} {t : ℂ}
    (hsum : Summable (fun k ↦ ‖α k‖ * ‖t‖ ^ k)) (s : ℕ) :
    HasSum (fun k ↦ powCoeff α s k * t ^ k) ((∑' k, α k * t ^ k) ^ s) := by
  induction s with
  | zero =>
    rw [show (fun k ↦ powCoeff α 0 k * t ^ k) = fun k ↦ if k = 0 then (1 : ℂ) else 0 by
      ext k; cases k <;> simp [powCoeff], pow_zero]
    exact hasSum_ite_eq 0 1
  | succ s ih =>
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (f := fun k ↦ powCoeff α s k * t ^ k) (g := fun k ↦ α k * t ^ k)
      (by simpa only [norm_mul, norm_pow] using (powCoeff_norm_sum_le hsum s).1)
      (by simpa only [norm_mul, norm_pow] using hsum)
    rw [ih.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun k ↦ ?_
    simp only [powCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show t ^ k = t ^ j * t ^ (k - j) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]; ring

/-- Index equivalence grouping `((r, s), k) : (ℕ × ℕ) × ℕ` by total degree `n = r + k`. -/
private def tripleDegreeEquiv : (Σ n : ℕ, Fin (n + 1) × ℕ) ≃ (ℕ × ℕ) × ℕ where
  toFun y := ((y.2.1.val, y.2.2), y.1 - y.2.1.val)
  invFun x := ⟨x.1.1 + x.2, ⟨⟨x.1.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩, x.1.2⟩⟩
  left_inv := fun ⟨_, ⟨⟨_, hr⟩, _⟩⟩ ↦ by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp hr)
    dsimp only; rw [Nat.add_sub_cancel_left]
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp

/-- Absolute rearrangement of a bivariate power series composed with a convergent series
`∑ α_k t^k` (with `α 0 = 0`) into a single power series in `t`. -/
private lemma hasSum_double_powerSeries_comp {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {c : ℕ → ℕ → ℂ} (hc : ∀ r s, ‖c r s‖ ≤ T / (a ^ r * b ^ s)) {α : ℕ → ℂ} (hα0 : α 0 = 0)
    {t : ℂ} (ht : ‖t‖ < a) (hsum : Summable (fun k ↦ ‖α k‖ * ‖t‖ ^ k))
    (hlt : (∑' k, ‖α k‖ * ‖t‖ ^ k) < b) :
    HasSum
      (fun p : ℕ × ℕ ↦ c p.1 p.2 * t ^ p.1 * (∑' k, α k * t ^ k) ^ p.2)
      (∑' n, (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff α s (n - r)) * t ^ n) ∧
    HasSum
      (fun n : ℕ ↦ (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
        c r s * powCoeff α s (n - r)) * t ^ n)
      (∑' p : ℕ × ℕ, c p.1 p.2 * t ^ p.1 * (∑' k, α k * t ^ k) ^ p.2) := by
  let U : ℝ := ∑' k, ‖α k‖ * ‖t‖ ^ k
  have hU_nonneg : 0 ≤ U := tsum_nonneg fun _ ↦ by positivity
  let F : (ℕ × ℕ) × ℕ → ℂ :=
    fun x ↦ c x.1.1 x.1.2 * powCoeff α x.1.2 x.2 * t ^ (x.1.1 + x.2)
  have hF_sum : Summable F := by
    refine ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨fun p ↦ ?_, ?_⟩).of_norm
    · refine ((powCoeff_norm_sum_le hsum p.2).1.mul_left
        (‖c p.1 p.2‖ * ‖t‖ ^ p.1)).congr fun k ↦ ?_
      simp only [F, norm_mul, norm_pow, pow_add]; ring
    · have hgeom : Summable (fun p : ℕ × ℕ ↦ T * ((‖t‖ / a) ^ p.1 * (U / b) ^ p.2)) :=
        (Summable.mul_of_nonneg
          (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) ha.le) ((div_lt_one ha).mpr ht))
          (summable_geometric_of_lt_one (div_nonneg hU_nonneg hb.le) ((div_lt_one hb).mpr hlt))
          (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left T
      refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
      rw [show (fun k ↦ ‖F (p, k)‖) = fun k ↦ (‖c p.1 p.2‖ * ‖t‖ ^ p.1) *
            (‖powCoeff α p.2 k‖ * ‖t‖ ^ k) by
            ext k; simp only [F, norm_mul, norm_pow, pow_add]; ring,
        tsum_mul_left]
      calc (‖c p.1 p.2‖ * ‖t‖ ^ p.1) * (∑' k, ‖powCoeff α p.2 k‖ * ‖t‖ ^ k)
          ≤ ((T / (a ^ p.1 * b ^ p.2)) * ‖t‖ ^ p.1) * U ^ p.2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hc p.1 p.2) (by positivity))
              (powCoeff_norm_sum_le hsum p.2).2 (tsum_nonneg fun _ ↦ by positivity)
              (by positivity)
        _ = T * ((‖t‖ / a) ^ p.1 * (U / b) ^ p.2) := by
            rw [div_pow, div_pow]; field_simp [ha.ne', hb.ne']
  have hway1 : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * t ^ p.1 * (∑' k, α k * t ^ k) ^ p.2)
      (∑' x, F x) :=
    hF_sum.hasSum.prod_fiberwise fun p ↦
      ((hasSum_powCoeff hsum p.2).mul_left (c p.1 p.2 * t ^ p.1)).congr_fun fun k ↦ by
        simp only [F, pow_add]; ring
  have hway2 : HasSum (fun n : ℕ ↦ (∑ r ∈ Finset.range (n + 1),
      ∑ s ∈ Finset.range (n - r + 1), c r s * powCoeff α s (n - r)) * t ^ n) (∑' x, F x) := by
    refine (tripleDegreeEquiv.hasSum_iff.mpr hF_sum.hasSum).sigma fun n ↦ ?_
    have hfin : HasSum (fun q : Fin (n + 1) × ℕ ↦ (F ∘ tripleDegreeEquiv) ⟨n, q⟩)
        (∑ q ∈ Finset.univ ×ˢ Finset.range (n + 1), (F ∘ tripleDegreeEquiv) ⟨n, q⟩) :=
      hasSum_sum_of_ne_finset_zero fun ⟨⟨r, hr⟩, s⟩ hq ↦ by
        have hs : n + 1 ≤ s := by simpa using hq
        simp only [Function.comp_apply, tripleDegreeEquiv, Equiv.coe_fn_mk, F,
          powCoeff_eq_zero_of_lt hα0 (by omega : n - r < s), mul_zero, zero_mul]
    convert hfin using 1
    rw [Finset.sum_product]
    simp only [Function.comp_apply, tripleDegreeEquiv, Equiv.coe_fn_mk, F]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ ∑ s ∈ Finset.range (n + 1),
      c r s * powCoeff α s (n - r) * t ^ (r + (n - r))), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), Finset.sum_mul]
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le n r) 1))
      fun s _ hs ↦ by
        simp only [Finset.mem_range, not_lt] at hs
        simp [powCoeff_eq_zero_of_lt hα0 (by omega : n - r < s)]
  exact ⟨by rwa [hway2.tsum_eq], by rwa [hway1.tsum_eq]⟩

/-! ### Explicit Cauchy majorant function `majorantY` -/

/-- The explicit Cauchy majorant function solving
`Y'(t) = T / ((1 - t / a) * (1 - Y(t) / b))`, `Y(0) = 0`. -/
private noncomputable def majorantY (a b T : ℝ) (t : ℂ) : ℂ :=
  (b : ℂ) * (1 - Complex.exp ((1 / 2 : ℂ) *
    Complex.log (1 + (2 * a * T / b : ℂ) * Complex.log (1 - t / (a : ℂ)))))

/-- For `‖u‖ < 1`, `1 - u ∈ slitPlane` and `‖log (1 - u)‖ ≤ -Real.log (1 - ‖u‖)`. -/
private lemma norm_clog_one_sub_le {u : ℂ} (hu : ‖u‖ < 1) :
    1 - u ∈ slitPlane ∧ ‖Complex.log (1 - u)‖ ≤ -Real.log (1 - ‖u‖) := by
  refine ⟨by rw [mem_slitPlane_iff]; left; simp; linarith [re_le_norm u], ?_⟩
  have hreal := Real.hasSum_pow_div_log_of_abs_lt_one (x := ‖u‖)
    (by simpa [abs_of_nonneg (norm_nonneg u)] using hu)
  have hnorm_eq : (fun n : ℕ ↦ ‖u ^ (n + 1) / ((n : ℂ) + 1)‖) =
      fun n : ℕ ↦ ‖u‖ ^ (n + 1) / ((n : ℝ) + 1) := by
    ext n; rw [norm_div, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  rw [← norm_neg, ← (Complex.hasSum_taylorSeries_neg_log' hu).tsum_eq,
    ← hreal.tsum_eq, ← hnorm_eq]
  exact norm_tsum_le_tsum_norm (hnorm_eq ▸ hreal.summable)

private lemma majorantY_inner_mem_slitPlane {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (cauchyLindelofRadius a b T)) :
    1 - t / (a : ℂ) ∈ slitPlane ∧
    1 + (2 * a * T / b : ℂ) * Complex.log (1 - t / (a : ℂ)) ∈ slitPlane := by
  have ht_lt : ‖t‖ < a * (1 - Real.exp (-b / (2 * a * T))) := by
    simpa [mem_ball, dist_zero_right, cauchyLindelofRadius_def] using ht
  have hnorm_ta : ‖t / (a : ℂ)‖ < 1 - Real.exp (-b / (2 * a * T)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_lt_iff₀ ha]; linarith
  obtain ⟨h1, hlog_le⟩ := norm_clog_one_sub_le (by linarith [Real.exp_pos (-b / (2 * a * T))])
  have hlog_gt : -b / (2 * a * T) < Real.log (1 - ‖t / (a : ℂ)‖) := by
    rw [← Real.log_exp (-b / (2 * a * T))]; exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hnorm_prod : ‖(2 * a * T / b : ℂ) * Complex.log (1 - t / (a : ℂ))‖ < 1 := by
    rw [norm_mul, show (2 * a * T / b : ℂ) = ((2 * a * T / b : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc (2 * a * T / b) * ‖Complex.log (1 - t / (a : ℂ))‖
        ≤ (2 * a * T / b) * (-Real.log (1 - ‖t / (a : ℂ)‖)) := by gcongr
      _ < (2 * a * T / b) * (b / (2 * a * T)) :=
          mul_lt_mul_of_pos_left (by simpa [neg_div] using neg_lt_neg hlog_gt) (by positivity)
      _ = 1 := by field_simp [ha.ne', hb.ne', hT.ne']
  refine ⟨h1, ?_⟩; rw [mem_slitPlane_iff]; left; simp only [add_re, one_re]
  linarith [neg_le_of_abs_le (abs_re_le_norm ((2 * a * T / b : ℂ) * Complex.log (1 - t / (a : ℂ))))]

private lemma majorantY_zero (a b T : ℝ) : majorantY a b T 0 = 0 := by simp [majorantY]

private lemma hasDerivAt_majorantY {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (cauchyLindelofRadius a b T)) :
    HasDerivAt (majorantY a b T)
      ((T : ℂ) / ((1 - t / (a : ℂ)) * (1 - majorantY a b T t / (b : ℂ)))) t := by
  obtain ⟨h1, h2⟩ := majorantY_inner_mem_slitPlane ha hb hT ht
  let g : ℂ → ℂ := fun ζ ↦ 1 + (2 * a * T / b : ℂ) * Complex.log (1 - ζ / (a : ℂ))
  let S : ℂ → ℂ := fun ζ ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log (g ζ))
  have hS_sq : S t * S t = g t := by
    simp only [S, ← Complex.exp_add]
    rw [show (1 / 2 : ℂ) * Complex.log (g t) + (1 / 2 : ℂ) * Complex.log (g t) =
      Complex.log (g t) by ring, Complex.exp_log (slitPlane_ne_zero h2)]
  have hd_inner : HasDerivAt (fun ζ ↦ 1 - ζ / (a : ℂ)) (-(a : ℂ)⁻¹) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).mul_const (a : ℂ)⁻¹).const_sub 1
  have hd_Y := (((((hd_inner.clog h1).const_mul (2 * a * T / b : ℂ)).const_add 1).clog h2
    |>.const_mul (1 / 2 : ℂ)).cexp.const_sub 1).const_mul (b : ℂ)
  rw [show 1 - majorantY a b T t / (b : ℂ) = S t by
    simp only [majorantY, g, S]; field_simp [Complex.ofReal_ne_zero.mpr hb.ne']; ring]
  change HasDerivAt (fun y ↦ (b : ℂ) * (1 - S y)) _ t; convert hd_Y using 1
  change _ = (b : ℂ) * -(S t * (1 / 2 * (2 * ↑a * ↑T / ↑b * (-(↑a)⁻¹ / (1 - t / ↑a)) / g t)))
  rw [← hS_sq]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne',
    slitPlane_ne_zero h1, Complex.exp_ne_zero _]

private lemma majorantY_ofReal_re_lt {a b T r : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hr : r < cauchyLindelofRadius a b T) : (majorantY a b T (r : ℂ)).re < b := by
  have h1r_pos : 0 < 1 - r / a := by
    linarith [(div_lt_one ha).mpr (hr.trans (cauchyLindelofRadius_lt ha))]
  have hg_pos : 0 < 1 + (2 * a * T / b) * Real.log (1 - r / a) := by
    rw [cauchyLindelofRadius_def] at hr
    have hlog_gt : -b / (2 * a * T) < Real.log (1 - r / a) := by
      rw [← Real.log_exp (-b / (2 * a * T))]
      exact Real.log_lt_log (Real.exp_pos _) (by
        linarith [(div_lt_iff₀ ha).mpr (by linarith : r < (1 - Real.exp (-b / (2 * a * T))) * a)])
    have hmul := mul_lt_mul_of_pos_left hlog_gt (show 0 < 2 * a * T / b by positivity)
    have hcancel : (2 * a * T / b) * (-b / (2 * a * T)) = -1 := by
      field_simp [ha.ne', hb.ne', hT.ne']
    linarith
  let L : ℝ := Real.log (1 + (2 * a * T / b) * Real.log (1 - r / a))
  have hY_cast : majorantY a b T (r : ℂ) = ((b * (1 - Real.exp ((1 / 2) * L)) : ℝ) : ℂ) := by
    have h1 : (1 - (r : ℂ) / (a : ℂ)) = ((1 - r / a : ℝ) : ℂ) := by push_cast; rfl
    have h2 : 1 + (2 * a * T / b : ℂ) * (Real.log (1 - r / a) : ℂ) =
        ((1 + (2 * a * T / b) * Real.log (1 - r / a) : ℝ) : ℂ) := by push_cast; rfl
    have h3 : (1 / 2 : ℂ) * (L : ℂ) = (((1 / 2 : ℝ) * L : ℝ) : ℂ) := by push_cast; rfl
    simp only [majorantY, L, h1, ← Complex.ofReal_log h1r_pos.le, h2,
      ← Complex.ofReal_log hg_pos.le, h3, ← Complex.ofReal_exp]; push_cast; rfl
  rw [hY_cast, Complex.ofReal_re]; nlinarith [Real.exp_pos ((1 / 2) * L)]

/-- Identifying any convergent Taylor series of `majorantY a b T` at `0` with the real majorant
recurrence coefficients `odeCoeff (fun i j ↦ T / (a ^ i * b ^ j))`. -/
private lemma majorantY_taylor_eq {a b T R : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hR_pos : 0 < R) (hR_lt : R < cauchyLindelofRadius a b T) {u : ℕ → ℂ}
    (hu_hasSum : ∀ t ∈ ball (0 : ℂ) R, HasSum (fun n ↦ u n * t ^ n) (majorantY a b T t))
    (hu_norm_sum : ∀ ρ ∈ Ioo 0 R, Summable (fun n ↦ ‖u n‖ * ρ ^ n)) :
    ∀ n : ℕ, u n = ((odeCoeff (fun i j ↦ T / (a ^ i * b ^ j)) n : ℝ) : ℂ) := by
  let Y := majorantY a b T
  have hu0 : u 0 = 0 := by
    have h0 := hu_hasSum 0 (mem_ball_self hR_pos)
    rw [show (fun n ↦ u n * (0 : ℂ) ^ n) = fun n ↦ if n = 0 then u 0 else 0 by
      ext n; cases n <;> simp] at h0
    simpa [Y, majorantY_zero] using (h0.unique (hasSum_ite_eq 0 (u 0))).symm
  let R₁ : ℝ := R / 2; have hR₁_pos : 0 < R₁ := half_pos hR_pos
  have hsum_R₁ := hu_norm_sum R₁ ⟨hR₁_pos, half_lt_self hR_pos⟩
  let M : ℝ := ∑' n, ‖u n‖ * R₁ ^ n
  have hM_nonneg : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  let δ : ℝ := min (min R₁ (a / 2)) (b * R₁ / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hR₁_pos (half_pos ha)) (by positivity)
  have hδ_le_R₁ : δ ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_R : δ < R := hδ_le_R₁.trans_lt (half_lt_self hR_pos)
  have hδ_lt_a : δ < a := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha)
  have hδ_lt_b : δ * M / R₁ < b := by
    refine (show δ * M / R₁ ≤ (b * R₁ / (2 * (M + 1))) * M / R₁ by
      gcongr; exact min_le_right _ _).trans_lt ?_
    rw [show (b * R₁ / (2 * (M + 1))) * M / R₁ = b * (M / (2 * (M + 1))) by
      field_simp [hR₁_pos.ne']]
    nlinarith [(div_lt_one (by positivity : 0 < 2 * (M + 1))).mpr (by linarith : M < 2 * (M + 1))]
  have heq_fn : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * u (n + 1)) =
      (fun n ↦ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        ((T / (a ^ i * b ^ j) : ℝ) : ℂ) * powCoeff u j (n - i)) := by
    refine powerSeries_coeff_unique (g := fun t ↦
      (T : ℂ) / ((1 - t / (a : ℂ)) * (1 - Y t / (b : ℂ)))) hδ_pos ?_ ?_
    · intro t ht
      have ht_R : t ∈ ball (0 : ℂ) R := ball_subset_ball hδ_lt_R.le ht
      obtain ⟨hd2, hsumm⟩ := hasDerivAt_powerSeries (z₀ := 0) (w₀ := 0) hu_norm_sum ht_R
      have hd2' : HasDerivAt Y (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * u (n + 1) * t ^ n) t := by
        simpa only [sub_zero] using hd2.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds ht_R] with ζ hζ
          simpa using (hu_hasSum ζ hζ).tsum_eq.symm)
      rw [← hd2'.unique (hasDerivAt_majorantY ha hb hT (ball_subset_ball hR_lt.le ht_R))]
      simpa only [sub_zero] using hsumm.of_norm.hasSum
    · intro t ht
      have ht_norm : ‖t‖ < δ := by simpa [mem_ball] using ht
      have ht_a : ‖t‖ < a := ht_norm.trans hδ_lt_a
      have ht_R : t ∈ ball (0 : ℂ) R := ball_subset_ball hδ_lt_R.le ht
      have hsum_t : Summable (fun k ↦ ‖u k‖ * ‖t‖ ^ k) :=
        hsum_R₁.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
          gcongr; exact ht_norm.le.trans hδ_le_R₁
      have hsum_lt_b : (∑' k, ‖u k‖ * ‖t‖ ^ k) < b := by
        refine (hsum_t.tsum_le_tsum (fun k ↦ ?_) (hsum_R₁.mul_left (δ / R₁))).trans_lt
          (by rw [tsum_mul_left]; linarith [show δ / R₁ * M = δ * M / R₁ by ring])
        cases k with
        | zero => simp [hu0]
        | succ m =>
          have h1 : ‖t‖ ^ (m + 1) ≤ (δ / R₁) * R₁ ^ (m + 1) := by
            rw [pow_succ ‖t‖ m, pow_succ R₁ m]
            calc ‖t‖ ^ m * ‖t‖ ≤ R₁ ^ m * δ := by
                  gcongr; exact ht_norm.le.trans hδ_le_R₁
              _ = (δ / R₁) * (R₁ ^ m * R₁) := by field_simp [hR₁_pos.ne']
          nlinarith [norm_nonneg (u (m + 1))]
      have hcomp := (hasSum_double_powerSeries_comp
        (c := fun i j ↦ ((T / (a ^ i * b ^ j) : ℝ) : ℂ)) ha hb hT (fun i j ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) hu0 ht_a hsum_t hsum_lt_b).2
      have hYt : (∑' k, u k * t ^ k) = Y t := (hu_hasSum t ht_R).tsum_eq
      have hta1 : ‖t / (a : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_lt_one ha]; exact ht_a
      have hYb1 : ‖Y t / (b : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, div_lt_one hb, ← hYt]
        exact (norm_tsum_le_tsum_norm (by simpa only [norm_mul, norm_pow] using hsum_t)).trans_lt
          (by simpa only [norm_mul, norm_pow] using hsum_lt_b)
      have hmul := tsum_mul_tsum_of_summable_norm
        (f := fun i : ℕ ↦ (t / (a : ℂ)) ^ i) (g := fun j : ℕ ↦ (Y t / (b : ℂ)) ^ j)
        (by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hta1)
        (by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hYb1)
      rw [(hasSum_geometric_of_norm_lt_one hta1).tsum_eq,
        (hasSum_geometric_of_norm_lt_one hYb1).tsum_eq] at hmul
      rwa [show (∑' p : ℕ × ℕ, ((T / (a ^ p.1 * b ^ p.2) : ℝ) : ℂ) * t ^ p.1 *
          (∑' k, u k * t ^ k) ^ p.2) =
          (T : ℂ) / ((1 - t / (a : ℂ)) * (1 - Y t / (b : ℂ))) by
        rw [hYt, show (fun p : ℕ × ℕ ↦ ((T / (a ^ p.1 * b ^ p.2) : ℝ) : ℂ) * t ^ p.1 *
            (Y t) ^ p.2) =
            fun p ↦ (T : ℂ) * ((t / (a : ℂ)) ^ p.1 * (Y t / (b : ℂ)) ^ p.2) by
              ext ⟨i, j⟩; push_cast; rw [div_pow, div_pow]
              field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne'],
          tsum_mul_left, ← hmul, mul_comm (1 - t / (a : ℂ))⁻¹, ← mul_inv_rev,
          ← div_eq_mul_inv]] at hcomp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [hu0, odeCoeff_zero]
    | succ m =>
      rw [odeCoeff_succ]; push_cast
      rw [eq_div_iff (by exact_mod_cast Nat.succ_ne_zero m : ((m : ℂ) + 1) ≠ 0), mul_comm,
        show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, congrFun heq_fn m]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← powCoeff_ofReal (odeCoeff fun i j ↦ T / (a ^ i * b ^ j)) j (m - i),
        powCoeff_congr fun k hk ↦ ih k (Nat.lt_succ_of_le (hk.trans (Nat.sub_le m i)))]
      push_cast; rfl

/-- The formal majorant coefficients `odeCoeff (fun r s ↦ T / (a ^ r * b ^ s)) n` sum on `[0, σ)`
to `(majorantY a b T r).re < b`. -/
private lemma hasSum_majorantCoeff {a b T r : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hr0 : 0 ≤ r) (hr : r < cauchyLindelofRadius a b T) :
    HasSum (fun n ↦ odeCoeff (fun i j ↦ T / (a ^ i * b ^ j)) n * r ^ n)
      (majorantY a b T (r : ℂ)).re := by
  let R : ℝ := (r + cauchyLindelofRadius a b T) / 2
  have hR_lt_σ : R < cauchyLindelofRadius a b T := by dsimp [R]; linarith
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let Rnn : NNReal := ⟨R, hR_pos.le⟩
  have hfps := (DifferentiableOn.mono
    (fun t ht ↦ (hasDerivAt_majorantY ha hb hT ht).differentiableAt.differentiableWithinAt)
    (closedBall_subset_ball hR_lt_σ)).hasFPowerSeriesOnBall (R := Rnn) hR_pos
  let u : ℕ → ℂ := fun n ↦ (cauchyPowerSeries (majorantY a b T) 0 Rnn).coeff n
  have hu_hasSum : ∀ t ∈ ball (0 : ℂ) R,
      HasSum (fun n ↦ u n * t ^ n) (majorantY a b T t) := fun t ht ↦ by
    have h1 := hfps.hasSum (by
      rw [mem_eball, edist_zero_right, ← ofReal_norm,
        show (Rnn : ENNReal) = ENNReal.ofReal R from (ENNReal.ofReal_eq_coe_nnreal hR_pos.le).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by simpa [mem_ball] using ht))
    rw [zero_add] at h1
    refine h1.congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, u]; ring
  have hu_norm_sum : ∀ ρ ∈ Ioo 0 R, Summable (fun n ↦ ‖u n‖ * ρ ^ n) := fun ρ hρ ↦
    ((cauchyPowerSeries (majorantY a b T) 0 Rnn).summable_norm_mul_pow
      ((ENNReal.coe_lt_coe.mpr (show (⟨ρ, hρ.1.le⟩ : NNReal) < Rnn from hρ.2)).trans_le
        hfps.r_le)).of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ.1.le _))
      fun n ↦ mul_le_mul_of_nonneg_right
        ((ContinuousMultilinearMap.le_opNorm _ (fun _ ↦ (1 : ℂ))).trans_eq (by simp))
        (pow_nonneg hρ.1.le n)
  have hu_eq := majorantY_taylor_eq ha hb hT hR_pos hR_lt_σ hu_hasSum hu_norm_sum
  refine (Complex.reCLM.hasSum (hu_hasSum (r : ℂ)
    (by simp [mem_ball, abs_of_nonneg hr0, show r < R by dsimp [R]; linarith]))).congr_fun
    fun n ↦ by simp only [Complex.reCLM_apply, hu_eq n, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]

end MajorantHelpers

/-! ### Quantitative Cauchy–Lindelöf majorant theorems -/

/-- **Cauchy–Lindelöf quantitative majorant existence theorem (coefficient-bound form).**
If `f(z, w) = ∑ c_{r,s} (z - z₀)^r (w - w₀)^s` on `Metric.ball z₀ a ×ˢ Metric.ball w₀ b` with
`‖c r s‖ ≤ T / (a ^ r * b ^ s)`, then `w' = f(z, w)`, `w(z₀) = w₀` admits a holomorphic solution
on `Metric.ball z₀ (cauchyLindelofRadius a b T)` taking values in `Metric.ball w₀ b`. -/
theorem exists_holomorphic_ode_sol_of_coeff_bound {z₀ w₀ : ℂ} {a b T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {f : ℂ × ℂ → ℂ} {c : ℕ → ℕ → ℂ}
    (hc : ∀ r s, ‖c r s‖ ≤ T / (a ^ r * b ^ s))
    (hf : ∀ z ∈ Metric.ball z₀ a, ∀ w ∈ Metric.ball w₀ b,
      HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * (z - z₀) ^ p.1 * (w - w₀) ^ p.2) (f (z, w))) :
    ∃ w : ℂ → ℂ,
      w z₀ = w₀ ∧
      DifferentiableOn ℂ w (Metric.ball z₀ (cauchyLindelofRadius a b T)) ∧
      (∀ z ∈ Metric.ball z₀ (cauchyLindelofRadius a b T), w z ∈ Metric.ball w₀ b) ∧
      (∀ z ∈ Metric.ball z₀ (cauchyLindelofRadius a b T), HasDerivAt w (f (z, w z)) z) := by
  let σ : ℝ := cauchyLindelofRadius a b T
  let α : ℕ → ℂ := odeCoeff c
  have hnorm_le := norm_odeCoeff_le_majorant ha hb hT hc
  have hα_sum : ∀ r : ℝ, 0 ≤ r → r < σ →
      Summable (fun n ↦ ‖α n‖ * r ^ n) ∧ (∑' n, ‖α n‖ * r ^ n) < b := fun r hr0 hr ↦ by
    have hB := hasSum_majorantCoeff ha hb hT hr0 hr
    have hle : ∀ n, ‖α n‖ * r ^ n ≤ odeCoeff (fun i j ↦ T / (a ^ i * b ^ j)) n * r ^ n :=
      fun n ↦ mul_le_mul_of_nonneg_right (hnorm_le n) (pow_nonneg hr0 n)
    have hsumm := hB.summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
    exact ⟨hsumm, (hsumm.tsum_le_tsum hle hB.summable).trans_lt
      (hB.tsum_eq.symm ▸ majorantY_ofReal_re_lt ha hb hT hr)⟩
  let w : ℂ → ℂ := fun z ↦ w₀ + ∑' n, α n * (z - z₀) ^ n
  have hw0 : w z₀ = w₀ := by
    have hterm : (fun n ↦ α n * (0 : ℂ) ^ n) = fun _ ↦ 0 := by
      ext n; cases n with | zero => simp [α, odeCoeff_zero] | succ k => simp
    simp only [w, sub_self, hterm, tsum_zero, add_zero]
  have hw_mem : ∀ z ∈ ball z₀ σ, w z ∈ ball w₀ b := fun z hz ↦ by
    obtain ⟨hsumm, hsum_lt⟩ := hα_sum ‖z - z₀‖ (norm_nonneg _)
      (by simpa [mem_ball, dist_eq_norm] using hz)
    rw [mem_ball, dist_eq_norm]; simp only [w, add_sub_cancel_left]
    exact (norm_tsum_le_tsum_norm (by simpa only [norm_mul, norm_pow] using hsumm)).trans_lt
      (by simpa only [norm_mul, norm_pow] using hsum_lt)
  have hw_deriv : ∀ z ∈ ball z₀ σ, HasDerivAt w (f (z, w z)) z := fun z hz ↦ by
    have hlt : ‖z - z₀‖ < σ := by simpa [mem_ball, dist_eq_norm] using hz
    have hlt_a : ‖z - z₀‖ < a := hlt.trans (cauchyLindelofRadius_lt ha)
    obtain ⟨hsumm, hsum_lt⟩ := hα_sum ‖z - z₀‖ (norm_nonneg _) hlt
    have hd := (hasDerivAt_powerSeries (z₀ := z₀) (w₀ := w₀) (R := σ)
      (fun r hr ↦ (hα_sum r hr.1.le hr.2).1) hz).1
    have hcomp := (hasSum_double_powerSeries_comp ha hb hT hc (odeCoeff_zero c) hlt_a hsumm
      hsum_lt).1
    have hf_zw := hf z (by simpa [mem_ball, dist_eq_norm] using hlt_a) (w z) (hw_mem z hz)
    simp only [w, add_sub_cancel_left] at hf_zw
    simp_rw [show ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) * α (n + 1) =
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n - r + 1),
          c r s * powCoeff α s (n - r) from fun n ↦ by
      dsimp only [α]; rw [odeCoeff_succ]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))] at hd
    rwa [hcomp.unique hf_zw] at hd
  exact ⟨w, hw0, fun z hz ↦ (hw_deriv z hz).differentiableAt.differentiableWithinAt,
    hw_mem, hw_deriv⟩

/-- **Cauchy–Lindelöf quantitative existence (summable-majorant form).**
If `f(z, w) = ∑ c_{r,s} (z - z₀)^r (w - w₀)^s` on `Metric.ball z₀ a ×ˢ Metric.ball w₀ b`
with `∑' p, ‖c p.1 p.2‖ * a ^ p.1 * b ^ p.2 ≤ T`, then `w' = f(z, w)`, `w(z₀) = w₀` admits
a holomorphic solution on `Metric.ball z₀ (cauchyLindelofRadius a b T)`. -/
theorem exists_holomorphic_ode_sol_of_tsum_le {z₀ w₀ : ℂ} {a b T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {f : ℂ × ℂ → ℂ} {c : ℕ → ℕ → ℂ}
    (hsum : Summable (fun p : ℕ × ℕ ↦ ‖c p.1 p.2‖ * a ^ p.1 * b ^ p.2))
    (hle : (∑' p : ℕ × ℕ, ‖c p.1 p.2‖ * a ^ p.1 * b ^ p.2) ≤ T)
    (hf : ∀ z ∈ Metric.ball z₀ a, ∀ w ∈ Metric.ball w₀ b,
      HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * (z - z₀) ^ p.1 * (w - w₀) ^ p.2) (f (z, w))) :
    ∃ w : ℂ → ℂ,
      w z₀ = w₀ ∧
      DifferentiableOn ℂ w (Metric.ball z₀ (cauchyLindelofRadius a b T)) ∧
      (∀ z ∈ Metric.ball z₀ (cauchyLindelofRadius a b T), w z ∈ Metric.ball w₀ b) ∧
      (∀ z ∈ Metric.ball z₀ (cauchyLindelofRadius a b T), HasDerivAt w (f (z, w z)) z) := by
  refine exists_holomorphic_ode_sol_of_coeff_bound ha hb hT (fun r s ↦ ?_) hf
  have h1 := hsum.le_tsum (r, s) fun _ _ ↦ by positivity
  rw [le_div_iff₀ (by positivity)]; linarith

/-- **Connected-domain uniqueness for holomorphic first-order ODEs.**
If `f : ℂ × ℂ → ℂ` is complex differentiable on an open set `U`, `V ⊆ ℂ` is open and
preconnected, and two holomorphic solutions `w₁, w₂` of `w'(z) = f(z, w(z))` on `V` (with
graphs in `U`) agree at `z₀ ∈ V`, then `w₁` and `w₂` agree throughout `V`. -/
theorem eqOn_holomorphic_ode_sol {U : Set (ℂ × ℂ)} {V : Set ℂ} {z₀ : ℂ}
    {f : ℂ × ℂ → ℂ} {w₁ w₂ : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hV : IsOpen V) (hVconn : IsPreconnected V) (hz₀ : z₀ ∈ V)
    (hw₁ : DifferentiableOn ℂ w₁ V) (hw₂ : DifferentiableOn ℂ w₂ V)
    (hsol₁ : ∀ z ∈ V, (z, w₁ z) ∈ U ∧ HasDerivAt w₁ (f (z, w₁ z)) z)
    (hsol₂ : ∀ z ∈ V, (z, w₂ z) ∈ U ∧ HasDerivAt w₂ (f (z, w₂ z)) z)
    (heq : w₁ z₀ = w₂ z₀) :
    Set.EqOn w₁ w₂ V := by
  refine (hw₁.analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq
    (hw₂.analyticOnNhd hV) hVconn hz₀ ?_
  obtain ⟨r, hr_pos, hr_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hsol₁ z₀ hz₀).1)
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (z₀, w₁ z₀) r).exists_bound_of_continuousOn
    ((((hf.contDiffOn_of_finiteDimensional hU).continuousOn_fderivWithin hU.uniqueDiffOn
      le_rfl).mono hr_sub).congr fun p hp ↦ ((hf.differentiableAt (hU.mem_nhds (hr_sub hp)))
        |>.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn _ (hr_sub hp))).symm)
  let K : NNReal := ⟨max K₀ 0, le_max_right _ _⟩
  have hf_lip : LipschitzOnWith K f (closedBall (z₀, w₁ z₀) r) :=
    (convex_closedBall (z₀, w₁ z₀) r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p hp ↦ hf.differentiableAt (hU.mem_nhds (hr_sub hp)))
      fun p hp ↦ (hK₀ p hp).trans (le_max_left K₀ 0)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := nhds_basis_ball.mem_iff.mp
    (inter_mem (inter_mem (inter_mem (ball_mem_nhds z₀ hr_pos) (hV.mem_nhds hz₀))
      ((hw₁.continuousOn.continuousAt (hV.mem_nhds hz₀)).preimage_mem_nhds
        (closedBall_mem_nhds _ hr_pos)))
      ((hw₂.continuousOn.continuousAt (hV.mem_nhds hz₀)).preimage_mem_nhds
        (by rw [← heq]; exact closedBall_mem_nhds _ hr_pos)))
  filter_upwards [ball_mem_nhds z₀ hδ_pos] with z hz
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ δ := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm]
    simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg (z - z₀),
      (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - z₀‖ < δ)]
  let v : ℝ → ℂ → ℂ := fun t y ↦ (z - z₀) * f (γ t, y)
  have hv_lip : ∀ t ∈ Ico (0 : ℝ) 1,
      LipschitzOnWith (‖z - z₀‖₊ * K) (v t) (closedBall (w₁ z₀) r) := fun t ht ↦ by
    have hγ_r := ball_subset_closedBall (hδ_sub (hγ_mem t ⟨ht.1, ht.2.le⟩)).1.1.1
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    simp only [v, dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnNorm]
    have hlip := hf_lip.dist_le_mul (γ t, y₁) (mem_closedBall.mpr (max_le hγ_r hy₁))
      (γ t, y₂) (mem_closedBall.mpr (max_le hγ_r hy₂))
    rw [show dist (γ t, y₁) (γ t, y₂) = ‖y₁ - y₂‖ by simp [dist_eq_norm],
      dist_eq_norm] at hlip
    nlinarith [norm_nonneg (z - z₀)]
  have hsol_ray : ∀ {w : ℂ → ℂ},
      (∀ ζ ∈ V, (ζ, w ζ) ∈ U ∧ HasDerivAt w (f (ζ, w ζ)) ζ) →
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ w (γ s)) (v t (w (γ t))) t :=
    fun hsol t ht ↦ by
      simpa only [Function.comp_def, v, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
        ((hsol (γ t) (hδ_sub (hγ_mem t ht)).1.1.2).2.hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt t
          (by simpa [γ] using (Complex.ofRealCLM.hasDerivAt.mul_const (z - z₀)).const_add z₀)
  simpa [γ] using ODE_solution_unique_of_mem_Icc_right hv_lip
    (HasDerivAt.continuousOn fun t ht ↦ hsol_ray hsol₁ t ht)
    (fun t ht ↦ (hsol_ray hsol₁ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hδ_sub (hγ_mem t ⟨ht.1, ht.2.le⟩)).1.2)
    (HasDerivAt.continuousOn fun t ht ↦ hsol_ray hsol₂ t ht)
    (fun t ht ↦ (hsol_ray hsol₂ t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hδ_sub (hγ_mem t ⟨ht.1, ht.2.le⟩)).2) (by simp [γ, heq])
    (right_mem_Icc.mpr zero_le_one)

/-- Index equivalence between `ℕ × ℕ` and `Fin 2 → ℕ`. -/
private def pairFin2Equiv : ℕ × ℕ ≃ (Fin 2 → ℕ) where
  toFun p := ![p.1, p.2]
  invFun α := (α 0, α 1)
  left_inv p := by ext <;> rfl
  right_inv α := by ext i; fin_cases i <;> rfl

/-- Cauchy power series representation and coefficient bounds on a shrunk open bidisc. -/
private lemma exists_bidisc_powerSeries {z₀ w₀ : ℂ} {a b T r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr0 : 0 < r) (hr1 : r < 1) {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball z₀ a ×ˢ ball w₀ b))
    (hbound : ∀ p ∈ ball z₀ a ×ˢ ball w₀ b, ‖f p‖ ≤ T) :
    ∃ c : ℕ → ℕ → ℂ, (∀ j k : ℕ, ‖c j k‖ ≤ T / ((r * a) ^ j * (r * b) ^ k)) ∧
      (∀ z ∈ ball z₀ (r * a), ∀ w ∈ ball w₀ (r * b),
        HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2 * (z - z₀) ^ p.1 * (w - w₀) ^ p.2) (f (z, w))) := by
  let F : (Fin 2 → ℂ) → ℂ := fun u ↦ f (u 0, u 1)
  let c₀ : Fin 2 → ℂ := ![z₀, w₀]
  let R : Fin 2 → ℝ := ![r * a, r * b]
  refine ⟨fun j k ↦ (2 * π * I : ℂ)⁻¹ ^ 2 • ∯ z in T(c₀, R),
      (∏ i : Fin 2, (z i - c₀ i) ^ (![j, k] i + 1))⁻¹ • F z,
    fun j k ↦ ?_, fun z hz w hw ↦ ?_⟩
  · have hR_pos : ∀ i : Fin 2, 0 < R i := fun i ↦ by
      fin_cases i <;> simp [R, mul_pos hr0 ha, mul_pos hr0 hb]
    have hsph : ∀ u ∈ univ.pi (fun i : Fin 2 ↦ sphere (c₀ i) (R i)), ‖F u‖ ≤ T :=
      fun u hu ↦ hbound (u 0, u 1)
        ⟨closedBall_subset_ball (by dsimp [R]; nlinarith) (sphere_subset_closedBall (hu 0 trivial)),
         closedBall_subset_ball (by dsimp [R]; nlinarith) (sphere_subset_closedBall (hu 1 trivial))⟩
    refine (TauCeti.norm_torusIntegral_cauchyCoeff_le hR_pos hsph ![j, k]).trans_eq ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, R, inv_pow,
      div_eq_mul_inv, mul_inv]
  · have hF_diff : DifferentiableOn ℂ F (univ.pi fun i : Fin 2 ↦ ball (c₀ i) (![a, b] i)) :=
      hf.comp ((differentiable_apply 0).prodMk (differentiable_apply 1)).differentiableOn
        fun u hu ↦ ⟨hu 0 trivial, hu 1 trivial⟩
    have hsub : (univ.pi fun i : Fin 2 ↦ closedBall (c₀ i) (R i)) ⊆
        (univ.pi fun i : Fin 2 ↦ ball (c₀ i) (![a, b] i)) := fun u hu i _ ↦ by
      fin_cases i <;> exact closedBall_subset_ball (by simp [R]; nlinarith) (hu _ trivial)
    have hopen : IsOpen (univ.pi fun i : Fin 2 ↦ ball (c₀ i) (![a, b] i)) :=
      isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball
    have hd_slice : ∀ u ∈ univ.pi (fun i : Fin 2 ↦ closedBall (c₀ i) (R i)),
        ∀ i, u i ∈ ball (c₀ i) (R i) →
        DifferentiableAt ℂ (fun x ↦ F (Function.update u i x)) (u i) := fun u hu i _ ↦ by
      have hu_diff := hF_diff.differentiableAt (hopen.mem_nhds (hsub hu))
      rw [← Function.update_eq_self i u] at hu_diff
      exact hu_diff.comp (u i) (differentiableAt_pi.mpr fun j ↦
        if hji : j = i then by subst hji; simp else by simp [Function.update_of_ne hji])
    let d : Fin 2 → ℂ := ![z - z₀, w - w₀]
    have hd_lt : ∀ i : Fin 2, ‖d i‖ < R i := fun i ↦ by
      fin_cases i
      · simpa [d, R, mem_ball, dist_eq_norm] using hz
      · simpa [d, R, mem_ball, dist_eq_norm] using hw
    have hhas := (hF_diff.mono hsub).continuousOn.hasSum_torusIntegral_cauchyCoeff hd_slice hd_lt
    rw [show F (c₀ + d) = f (z, w) by simp [F, c₀, d]] at hhas
    refine (pairFin2Equiv.hasSum_iff.mpr hhas).congr_fun fun ⟨j, k⟩ ↦ ?_
    simp only [Function.comp_apply, pairFin2Equiv, Equiv.coe_fn_mk, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, d, smul_eq_mul, c₀, R, F]; ring

/-- **Cauchy–Lindelöf quantitative existence (sup-norm bidisc form).**
If `f : ℂ × ℂ → ℂ` is complex differentiable and bounded in norm by `T` on
`Metric.ball z₀ a ×ˢ Metric.ball w₀ b`, then `w' = f(z, w)`, `w(z₀) = w₀` admits a holomorphic
solution on `Metric.ball z₀ (cauchyLindelofRadius a b T)` with values in `Metric.ball w₀ b`. -/
theorem exists_holomorphic_ode_sol_of_norm_le {z₀ w₀ : ℂ} {a b T : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ a ×ˢ Metric.ball w₀ b))
    (hbound : ∀ p ∈ Metric.ball z₀ a ×ˢ Metric.ball w₀ b, ‖f p‖ ≤ T) :
    ∃ w : ℂ → ℂ,
      w z₀ = w₀ ∧
      DifferentiableOn ℂ w (Metric.ball z₀ (cauchyLindelofRadius a b T)) ∧
      (∀ z ∈ Metric.ball z₀ (cauchyLindelofRadius a b T), w z ∈ Metric.ball w₀ b) ∧
      (∀ z ∈ Metric.ball z₀ (cauchyLindelofRadius a b T), HasDerivAt w (f (z, w z)) z) := by
  let σ : ℝ := cauchyLindelofRadius a b T
  have hσ_pos : 0 < σ := cauchyLindelofRadius_pos ha hb hT
  have hsol : ∀ r : ℝ, ∃ w : ℂ → ℂ, 0 < r → r < 1 →
      w z₀ = w₀ ∧ DifferentiableOn ℂ w (ball z₀ (r * σ)) ∧
      (∀ z ∈ ball z₀ (r * σ), w z ∈ ball w₀ (r * b)) ∧
      (∀ z ∈ ball z₀ (r * σ), HasDerivAt w (f (z, w z)) z) := fun r ↦ by
    by_cases hr : 0 < r ∧ r < 1
    · obtain ⟨c, hb', hs'⟩ := exists_bidisc_powerSeries ha hb hr.1 hr.2 hf hbound
      have hrad : cauchyLindelofRadius (r * a) (r * b) T = r * σ := by
        simp only [σ, cauchyLindelofRadius_def]
        rw [show -(r * b) / (2 * (r * a) * T) = -b / (2 * a * T) by
          field_simp [hr.1.ne', ha.ne', hT.ne']]; ring
      obtain ⟨w, hw0, hw_d, hw_m, hw_dr⟩ :=
        exists_holomorphic_ode_sol_of_coeff_bound (mul_pos hr.1 ha) (mul_pos hr.1 hb) hT hb' hs'
      rw [hrad] at hw_d hw_m hw_dr; exact ⟨w, fun _ _ ↦ ⟨hw0, hw_d, hw_m, hw_dr⟩⟩
    · exact ⟨fun _ ↦ w₀, fun h0 h1 ↦ (hr ⟨h0, h1⟩).elim⟩
  choose w hw using hsol
  have hcompat : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < 1 → 0 < r₂ → r₂ < 1 →
      ∀ z ∈ ball z₀ (min r₁ r₂ * σ), w r₁ z = w r₂ z := by
    intro r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 z hz
    obtain ⟨h0₁, hd₁, _, hdr₁⟩ := hw r₁ hr₁0 hr₁1
    obtain ⟨h0₂, hd₂, _, hdr₂⟩ := hw r₂ hr₂0 hr₂1
    have hsub₁ := ball_subset_ball (x := z₀)
      (mul_le_mul_of_nonneg_right (min_le_left r₁ r₂) hσ_pos.le)
    have hsub₂ := ball_subset_ball (x := z₀)
      (mul_le_mul_of_nonneg_right (min_le_right r₁ r₂) hσ_pos.le)
    have hmemU : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 → ∀ ζ ∈ ball z₀ (ρ * σ),
        (ζ, w ρ ζ) ∈ ball z₀ a ×ˢ ball w₀ b := fun {ρ} hρ0 hρ1 ζ hζ ↦
      ⟨ball_subset_ball (by nlinarith [cauchyLindelofRadius_lt (b := b) (T := T) ha]) hζ,
       ball_subset_ball (by nlinarith) ((hw ρ hρ0 hρ1).2.2.1 ζ hζ)⟩
    exact eqOn_holomorphic_ode_sol (isOpen_ball.prod isOpen_ball) hf isOpen_ball
      (convex_ball z₀ _).isPreconnected (mem_ball_self (mul_pos (lt_min hr₁0 hr₂0) hσ_pos))
      (hd₁.mono hsub₁) (hd₂.mono hsub₂)
      (fun ζ hζ ↦ ⟨hmemU hr₁0 hr₁1 ζ (hsub₁ hζ), hdr₁ ζ (hsub₁ hζ)⟩)
      (fun ζ hζ ↦ ⟨hmemU hr₂0 hr₂1 ζ (hsub₂ hζ), hdr₂ ζ (hsub₂ hζ)⟩)
      (h0₁.trans h0₂.symm) hz
  let ρ : ℂ → ℝ := fun z ↦ (‖z - z₀‖ / σ + 1) / 2
  have hρ_spec : ∀ z ∈ ball z₀ σ, 0 < ρ z ∧ ρ z < 1 ∧ z ∈ ball z₀ (ρ z * σ) := fun z hz ↦ by
    have hlt : ‖z - z₀‖ / σ < 1 :=
      (div_lt_one hσ_pos).mpr (by simpa [mem_ball, dist_eq_norm] using hz)
    have hnn : 0 ≤ ‖z - z₀‖ / σ := div_nonneg (norm_nonneg _) hσ_pos.le
    refine ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith, ?_⟩
    rw [mem_ball, dist_eq_norm, ← div_lt_iff₀ hσ_pos]; dsimp [ρ]; linarith
  let W : ℂ → ℂ := fun z ↦ w (ρ z) z
  have hW_deriv : ∀ z ∈ ball z₀ σ, HasDerivAt W (f (z, W z)) z := fun z hz ↦ by
    obtain ⟨hr0, hr1, hz_mem⟩ := hρ_spec z hz
    refine ((hw (ρ z) hr0 hr1).2.2.2 z hz_mem).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz_mem] with ζ hζ
    obtain ⟨hζ0, hζ1, hζ_self⟩ := hρ_spec ζ (ball_subset_ball (by nlinarith) hζ)
    exact hcompat hζ0 hζ1 hr0 hr1 ζ (by
      rw [mem_ball, min_mul_of_nonneg _ _ hσ_pos.le, lt_min_iff]
      exact ⟨mem_ball.mp hζ_self, mem_ball.mp hζ⟩)
  refine ⟨W, ?_, fun z hz ↦ (hW_deriv z hz).differentiableAt.differentiableWithinAt,
    fun z hz ↦ ?_, hW_deriv⟩
  · simp only [W, show ρ z₀ = 1 / 2 by simp [ρ]]
    exact (hw (1 / 2) (by norm_num) (by norm_num)).1
  · obtain ⟨hr0, hr1, hz_mem⟩ := hρ_spec z hz
    exact ball_subset_ball (by nlinarith) ((hw (ρ z) hr0 hr1).2.2.1 z hz_mem)

/-! ### Local holomorphic existence and uniform-radius families -/

/-- **Local holomorphic existence for first-order ODEs.**
If `f : ℂ × ℂ → ℂ` is complex differentiable on an open set `U` containing `(z₀, w₀)`, then
there exist `σ > 0`, `b > 0`, and a holomorphic function `w : ℂ → ℂ` on `Metric.ball z₀ σ`
with `Metric.ball z₀ σ ×ˢ Metric.ball w₀ b ⊆ U`, `w z₀ = w₀`, `w z ∈ Metric.ball w₀ b`, and
`HasDerivAt w (f (z, w z)) z` for every `z ∈ Metric.ball z₀ σ`. -/
theorem exists_holomorphic_ode_sol_of_differentiableOn {U : Set (ℂ × ℂ)} {z₀ w₀ : ℂ}
    {f : ℂ × ℂ → ℂ} (hU : IsOpen U) (hmem : (z₀, w₀) ∈ U)
    (hf : DifferentiableOn ℂ f U) :
    ∃ σ > 0, ∃ b > 0, ∃ w : ℂ → ℂ,
      Metric.ball z₀ σ ×ˢ Metric.ball w₀ b ⊆ U ∧ w z₀ = w₀ ∧
      DifferentiableOn ℂ w (Metric.ball z₀ σ) ∧
      (∀ z ∈ Metric.ball z₀ σ, w z ∈ Metric.ball w₀ b) ∧
      (∀ z ∈ Metric.ball z₀ σ, HasDerivAt w (f (z, w z)) z) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hmem)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (z₀, w₀) r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hr_sub)
  have hT_pos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
  have hsub : ball z₀ r ×ˢ ball w₀ r ⊆ closedBall (z₀, w₀) r := fun ⟨_, _⟩ ⟨hz, hw⟩ ↦
    mem_closedBall.mpr (max_le (mem_ball.mp hz).le (mem_ball.mp hw).le)
  obtain ⟨w, hw0, hw_d, hw_m, hw_dr⟩ :=
    exists_holomorphic_ode_sol_of_norm_le hr_pos hr_pos hT_pos
      (hf.mono (hsub.trans hr_sub)) fun p hp ↦ (hC p (hsub hp)).trans (le_max_left C 1)
  exact ⟨cauchyLindelofRadius r r (max C 1), cauchyLindelofRadius_pos hr_pos hr_pos hT_pos,
    r, hr_pos, w, (Set.prod_mono (ball_subset_ball (cauchyLindelofRadius_lt hr_pos).le)
      Subset.rfl).trans (hsub.trans hr_sub), hw0, hw_d, hw_m, hw_dr⟩

/-- **Uniform-radius holomorphic ODE existence on a bidisc.**
If `f : ℂ × ℂ → ℂ` is complex differentiable on `Metric.ball z_inf R₁ ×ˢ Metric.ball w_inf R₂`,
then there exist uniform radii `σ > 0` and `b > 0` with `b ≤ R₂ / 2` such that for every
`(z_k, w_k)` in `Metric.ball z_inf (R₁ / 4) ×ˢ Metric.ball w_inf (R₂ / 4)`,
`Ω' = f(z, Ω)`, `Ω(z_k) = w_k` has a holomorphic solution on `Metric.ball z_k σ` remaining in
`Metric.ball w_k b` whose graph lies in `Metric.ball z_inf R₁ ×ˢ Metric.ball w_inf R₂`. -/
theorem exists_uniform_radius_holomorphic_ode_sol {z_inf w_inf : ℂ} {R₁ R₂ : ℝ}
    {f : ℂ × ℂ → ℂ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hf : DifferentiableOn ℂ f (Metric.ball z_inf R₁ ×ˢ Metric.ball w_inf R₂)) :
    ∃ σ > 0, ∃ b > 0, b ≤ R₂ / 2 ∧
      ∀ z_k ∈ Metric.ball z_inf (R₁ / 4), ∀ w_k ∈ Metric.ball w_inf (R₂ / 4),
        ∃ Ω : ℂ → ℂ, Ω z_k = w_k ∧ DifferentiableOn ℂ Ω (Metric.ball z_k σ) ∧
          (∀ z ∈ Metric.ball z_k σ, Ω z ∈ Metric.ball w_k b) ∧
          (∀ z ∈ Metric.ball z_k σ,
            (z, Ω z) ∈ Metric.ball z_inf R₁ ×ˢ Metric.ball w_inf R₂) ∧
          (∀ z ∈ Metric.ball z_k σ, HasDerivAt Ω (f (z, Ω z)) z) := by
  let K := closedBall z_inf (3 * R₁ / 4) ×ˢ closedBall w_inf (3 * R₂ / 4)
  have hK_sub : K ⊆ ball z_inf R₁ ×ˢ ball w_inf R₂ :=
    Set.prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    |>.exists_bound_of_continuousOn (hf.continuousOn.mono hK_sub)
  have hT_pos : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
  have ha : 0 < R₁ / 2 := half_pos hR₁; have hb : 0 < R₂ / 2 := half_pos hR₂
  refine ⟨cauchyLindelofRadius (R₁ / 2) (R₂ / 2) (max C 1),
    cauchyLindelofRadius_pos ha hb hT_pos, R₂ / 2, hb, le_rfl, fun z_k hz_k w_k hw_k ↦ ?_⟩
  have hsub_K : ball z_k (R₁ / 2) ×ˢ ball w_k (R₂ / 2) ⊆ K := fun ⟨z, w⟩ ⟨hz, hw⟩ ↦ by
    rw [mem_ball] at hz hw hz_k hw_k
    exact ⟨mem_closedBall.mpr ((dist_triangle z z_k z_inf).trans (by linarith)),
      mem_closedBall.mpr ((dist_triangle w w_k w_inf).trans (by linarith))⟩
  obtain ⟨Ω, hΩ0, hΩ_d, hΩ_m, hΩ_dr⟩ := exists_holomorphic_ode_sol_of_norm_le ha hb hT_pos
    (hf.mono (hsub_K.trans hK_sub)) fun p hp ↦ (hC p (hsub_K hp)).trans (le_max_left C 1)
  exact ⟨Ω, hΩ0, hΩ_d, hΩ_m, fun z hz ↦ hK_sub (hsub_K ⟨ball_subset_ball
    (cauchyLindelofRadius_lt ha).le hz, hΩ_m z hz⟩), hΩ_dr⟩

/-! ### Concrete nontrivial witnesses -/

/-- Concrete nontrivial witness: `Complex.exp` solves the holomorphic ODE `w'(z) = w(z)` with
initial condition `w(0) = 1` on `ℂ`. -/
theorem exp_solves_holomorphic_ode :
    Complex.exp 0 = 1 ∧
    DifferentiableOn ℂ Complex.exp Set.univ ∧
    ∀ z ∈ (Set.univ : Set ℂ),
      HasDerivAt Complex.exp ((fun p : ℂ × ℂ ↦ p.2) (z, Complex.exp z)) z :=
  ⟨Complex.exp_zero, Complex.differentiable_exp.differentiableOn,
    fun z _ ↦ Complex.hasDerivAt_exp z⟩

/-- Concrete uniqueness witness on `ℂ`: every entire solution of `w'(z) = w(z)` with `w(0) = 1`
equals `Complex.exp`. -/
theorem eq_exp_of_hasDerivAt_self {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w Set.univ)
    (hderiv : ∀ z : ℂ, HasDerivAt w (w z) z) (h0 : w 0 = 1) (z : ℂ) :
    w z = Complex.exp z :=
  eqOn_holomorphic_ode_sol (U := Set.univ) (V := Set.univ) (z₀ := 0)
    (f := fun p : ℂ × ℂ ↦ p.2) isOpen_univ differentiable_snd.differentiableOn
    isOpen_univ isPreconnected_univ (Set.mem_univ 0)
    hw Complex.differentiable_exp.differentiableOn
    (fun ζ _ ↦ ⟨Set.mem_univ _, hderiv ζ⟩)
    (fun ζ _ ↦ ⟨Set.mem_univ _, Complex.hasDerivAt_exp ζ⟩)
    (by simp [h0]) (Set.mem_univ z)

end Complex
