/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Nesterov Momentum Acceleration and FISTA $O(1/k^2)$ Lyapunov Energy Theory

Building on `PaperLib.Analysis.Optimization.ProximalGradient`, this module develops Nesterov's
momentum weight sequences, the Chambolle–Dossal rational weight family, accelerated
forward–backward proximal-gradient (FISTA) trajectories on real Hilbert spaces, and the
Nesterov–Beck–Teboulle $O(1/k^2)$ Lyapunov energy decay theory.

## Main declarations

* `TauCeti.IsNesterovWeightSeq`, `TauCeti.nesterovWeight`, `TauCeti.chambolleDossalWeight`:
  admissible Nesterov momentum weights, canonical Nesterov sequence, and Chambolle–Dossal family.
* `TauCeti.IsAcceleratedProxGradSeq`, `TauCeti.fistaState`, `TauCeti.fistaX`, `TauCeti.fistaY`,
  `TauCeti.nesterovAnchor`, `TauCeti.nesterovLyapunov`: accelerated proximal-gradient trajectories,
  canonical FISTA state recursion, anchor sequence, and subtraction-free Lyapunov energy.
* `TauCeti.nesterovWeight_sq_sub`, `TauCeti.half_add_two_le_nesterovWeight`,
  `TauCeti.nesterovWeight_strictMono`, `TauCeti.isNesterovWeightSeq_nesterovWeight`: algebraic and
  growth properties of `nesterovWeight`.
* `TauCeti.two_mul_compositeObj_add_norm_nesterovAnchor_sq_le`,
  `TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight`,
  `TauCeti.compositeObj_sub_le_div_two_mul_sq_of_isMin`,
  `TauCeti.compositeObj_sub_le_chambolleDossalWeight_of_isMin`: one-step Lyapunov decay and
  $O(1 / k^2)$ convergence rates.
-/

@[expose] public section

noncomputable section

open Set
open scoped NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Nesterov momentum weights and Chambolle–Dossal rational sequences -/

section WeightDefs

/-- A sequence `t : ℕ → ℝ` is an *admissible Nesterov momentum weight sequence* if `t 0 = 1`,
`1 ≤ t k` for all `k : ℕ`, and `t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2` for all `k : ℕ`. -/
def IsNesterovWeightSeq (t : ℕ → ℝ) : Prop :=
  t 0 = 1 ∧ (∀ k : ℕ, 1 ≤ t k) ∧ ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2

/-- Defining formula for `TauCeti.IsNesterovWeightSeq`. -/
theorem isNesterovWeightSeq_def (t : ℕ → ℝ) :
    IsNesterovWeightSeq t =
      (t 0 = 1 ∧ (∀ k : ℕ, 1 ≤ t k) ∧ ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2) := rfl

/-- Unfolding equivalence for `TauCeti.IsNesterovWeightSeq`. -/
@[simp, grind =] theorem isNesterovWeightSeq_iff {t : ℕ → ℝ} :
    IsNesterovWeightSeq t ↔
      t 0 = 1 ∧ (∀ k : ℕ, 1 ≤ t k) ∧ ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2 := Iff.rfl

namespace IsNesterovWeightSeq

/-- Initial weight `t 0 = 1`. -/
theorem zero_eq {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) : t 0 = 1 := ht.1

/-- Lower bound `1 ≤ t k`. -/
theorem one_le {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) : 1 ≤ t k := ht.2.1 k

/-- Positivity `0 < t k`. -/
theorem pos {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) : 0 < t k :=
  zero_lt_one.trans_le (ht.one_le k)

/-- Non-vanishing `t k ≠ 0`. -/
theorem ne_zero {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) : t k ≠ 0 := (ht.pos k).ne'

/-- Nonnegativity `0 ≤ t k`. -/
theorem nonneg {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) : 0 ≤ t k := (ht.pos k).le

/-- Quadratic slack inequality `t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2`. -/
theorem sq_sub_le {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) :
    t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2 := ht.2.2 k

/-- Nonnegativity `0 ≤ t k ^ 2 - t k`. -/
theorem sq_sub_nonneg {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) : 0 ≤ t k ^ 2 - t k := by
  nlinarith [ht.one_le k]

/-- Inverse weight bound `(t k)⁻¹ ≤ 1`. -/
theorem inv_le_one {t : ℕ → ℝ} (ht : IsNesterovWeightSeq t) (k : ℕ) : (t k)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (ht.one_le k)

end IsNesterovWeightSeq

/-- The *canonical Nesterov momentum sequence* defined recursively by `t 0 = 1` and
`t (k + 1) = (1 + √(1 + 4 * t k ^ 2)) / 2`. -/
def nesterovWeight : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * nesterovWeight k ^ 2)) / 2

/-- Initial canonical Nesterov weight `nesterovWeight 0 = 1`. -/
@[simp, grind =] theorem nesterovWeight_zero : nesterovWeight 0 = 1 := rfl

/-- Recurrence step for `nesterovWeight (k + 1)`. -/
@[simp, grind =] theorem nesterovWeight_succ (k : ℕ) :
    nesterovWeight (k + 1) = (1 + Real.sqrt (1 + 4 * nesterovWeight k ^ 2)) / 2 := rfl

/-- Recursive characterization of `TauCeti.nesterovWeight`. -/
theorem nesterovWeight_def (k : ℕ) :
    nesterovWeight k =
      Nat.casesOn k 1 (fun m ↦ (1 + Real.sqrt (1 + 4 * nesterovWeight m ^ 2)) / 2) := by
  cases k <;> rfl

/-- Exact quadratic recurrence `nesterovWeight (k + 1) ^ 2 - nesterovWeight (k + 1) =
nesterovWeight k ^ 2` for every `k : ℕ`. -/
theorem nesterovWeight_sq_sub (k : ℕ) :
    nesterovWeight (k + 1) ^ 2 - nesterovWeight (k + 1) = nesterovWeight k ^ 2 := by
  rw [nesterovWeight_succ]
  set s := Real.sqrt (1 + 4 * nesterovWeight k ^ 2)
  have hs_sq : s ^ 2 = 1 + 4 * nesterovWeight k ^ 2 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + s) / 2) ^ 2 - (1 + s) / 2 = (s ^ 2 - 1) / 4 by ring]

/-- Lower bound `((k : ℝ) + 2) / 2 ≤ nesterovWeight k` for every `k : ℕ`. -/
theorem half_add_two_le_nesterovWeight (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ nesterovWeight k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [nesterovWeight_succ, Nat.cast_add, Nat.cast_one]
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    have hrad : ((k : ℝ) + 2) ^ 2 ≤ 1 + 4 * nesterovWeight k ^ 2 := by
      have hsq : (((k : ℝ) + 2) / 2) ^ 2 ≤ nesterovWeight k ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      linarith
    have hsqrt : (k : ℝ) + 2 ≤ Real.sqrt (1 + 4 * nesterovWeight k ^ 2) :=
      (Real.le_sqrt hk_nonneg (by positivity)).2 hrad
    linarith

/-- Every term of `nesterovWeight` is at least `1`. -/
theorem one_le_nesterovWeight (k : ℕ) : 1 ≤ nesterovWeight k := by
  have h := half_add_two_le_nesterovWeight k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Every term of `nesterovWeight` is strictly positive. -/
theorem nesterovWeight_pos (k : ℕ) : 0 < nesterovWeight k :=
  zero_lt_one.trans_le (one_le_nesterovWeight k)

/-- The canonical Nesterov weight sequence is strictly increasing. -/
theorem nesterovWeight_strictMono : StrictMono nesterovWeight :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [nesterovWeight_succ]
    have hk : 0 < nesterovWeight k := nesterovWeight_pos k
    have hlt : 2 * nesterovWeight k < 1 + Real.sqrt (1 + 4 * nesterovWeight k ^ 2) := by
      have hsq : (2 * nesterovWeight k) ^ 2 ≤ 1 + 4 * nesterovWeight k ^ 2 := by linarith
      have hsqrt := (Real.le_sqrt (by positivity) (by positivity)).2 hsq
      linarith
    linarith

/-- The canonical Nesterov sequence `nesterovWeight` is an admissible Nesterov weight sequence. -/
theorem isNesterovWeightSeq_nesterovWeight : IsNesterovWeightSeq nesterovWeight :=
  ⟨nesterovWeight_zero, one_le_nesterovWeight, fun k ↦ (nesterovWeight_sq_sub k).le⟩

/-- The *Chambolle–Dossal rational momentum weight sequence* `t_k = (k + a) / a` parameterized by
`a : ℝ` (`a ≥ 2` in accelerated proximal-gradient schemes, with `a = 2` giving `(k + 2) / 2`). -/
def chambolleDossalWeight (a : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + a) / a

/-- Defining formula for `TauCeti.chambolleDossalWeight`. -/
theorem chambolleDossalWeight_def (a : ℝ) (k : ℕ) :
    chambolleDossalWeight a k = ((k : ℝ) + a) / a := rfl

/-- Initial Chambolle–Dossal weight `chambolleDossalWeight a 0 = 1` whenever `a ≠ 0`. -/
@[simp, grind =] theorem chambolleDossalWeight_zero_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    chambolleDossalWeight a 0 = 1 := by
  rw [chambolleDossalWeight_def, Nat.cast_zero, zero_add, div_self ha]

/-- For `a = 1`, `chambolleDossalWeight 1 k = (k : ℝ) + 1`. -/
@[simp, grind =] theorem chambolleDossalWeight_one (k : ℕ) :
    chambolleDossalWeight 1 k = (k : ℝ) + 1 := by
  rw [chambolleDossalWeight_def, div_one]

/-- For `0 < a`, every term of `chambolleDossalWeight a` is at least `1`. -/
theorem one_le_chambolleDossalWeight {a : ℝ} (ha : 0 < a) (k : ℕ) :
    1 ≤ chambolleDossalWeight a k := by
  rw [chambolleDossalWeight_def, one_le_div ha]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- For `0 < a`, every term of `chambolleDossalWeight a` is strictly positive. -/
theorem chambolleDossalWeight_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < chambolleDossalWeight a k :=
  zero_lt_one.trans_le (one_le_chambolleDossalWeight ha k)

/-- For `0 < a`, `chambolleDossalWeight a` is strictly increasing. -/
theorem chambolleDossalWeight_strictMono {a : ℝ} (ha : 0 < a) :
    StrictMono (chambolleDossalWeight a) := by
  intro m n hmn
  rw [chambolleDossalWeight_def, chambolleDossalWeight_def]
  gcongr

/-- Exact characterization of when `chambolleDossalWeight a` is an admissible Nesterov weight
sequence: `IsNesterovWeightSeq (chambolleDossalWeight a) ↔ 2 ≤ a`. -/
theorem isNesterovWeightSeq_chambolleDossalWeight_iff {a : ℝ} :
    IsNesterovWeightSeq (chambolleDossalWeight a) ↔ 2 ≤ a := by
  constructor
  · intro ht
    have ha_ne : a ≠ 0 := by
      intro h0
      have h1 := ht.zero_eq
      rw [chambolleDossalWeight_def, h0, add_zero, div_zero] at h1
      norm_num at h1
    have ha_pos : 0 < a := by
      by_contra! hle
      have ha_neg : a < 0 := lt_of_le_of_ne hle ha_ne
      obtain ⟨k, hk⟩ := exists_nat_gt (-a)
      have h1 := ht.one_le k
      rw [chambolleDossalWeight_def, le_div_iff_of_neg ha_neg] at h1
      linarith
    by_contra! hlt
    have h2pos : 0 < 2 - a := sub_pos.2 hlt
    obtain ⟨k, hk⟩ := exists_nat_gt ((a ^ 2 - a - 1) / (2 - a))
    have hsq := ht.sq_sub_le k
    simp only [chambolleDossalWeight_def, Nat.cast_add, Nat.cast_one] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg a)
    have hid : a ^ 2 * ((((k : ℝ) + 1 + a) / a) ^ 2 - ((k : ℝ) + 1 + a) / a) -
        a ^ 2 * (((k : ℝ) + a) / a) ^ 2 = (2 - a) * (k : ℝ) - (a ^ 2 - a - 1) := by
      field_simp; ring
    have hgt : a ^ 2 - a - 1 < (2 - a) * (k : ℝ) := by
      have := (div_lt_iff₀ h2pos).1 hk
      linarith
    linarith
  · intro ha
    have ha_pos : 0 < a := by linarith
    have ha_ne : a ≠ 0 := ha_pos.ne'
    refine ⟨chambolleDossalWeight_zero_of_ne_zero ha_ne, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [chambolleDossalWeight_def, one_le_div ha_pos]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · simp only [chambolleDossalWeight_def, Nat.cast_add, Nat.cast_one]
      have hnum : (((k : ℝ) + 1 + a) / a) ^ 2 - ((k : ℝ) + 1 + a) / a -
          (((k : ℝ) + a) / a) ^ 2 =
          (-((a - 2) * (k : ℝ)) - (a - 2) * (a + 1) - 1) / a ^ 2 := by
        field_simp; ring
      have hneg : -((a - 2) * (k : ℝ)) - (a - 2) * (a + 1) - 1 ≤ 0 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hdiv : (-((a - 2) * (k : ℝ)) - (a - 2) * (a + 1) - 1) / a ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg a)
      linarith

/-- For every `2 ≤ a`, `chambolleDossalWeight a` is an admissible Nesterov weight sequence. -/
theorem isNesterovWeightSeq_chambolleDossalWeight {a : ℝ} (ha : 2 ≤ a) :
    IsNesterovWeightSeq (chambolleDossalWeight a) :=
  isNesterovWeightSeq_chambolleDossalWeight_iff.2 ha

end WeightDefs

/-! ### Accelerated proximal-gradient (FISTA) trajectories, anchors, and Lyapunov energy -/

section TrajectoryDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Accelerated proximal-gradient (FISTA) trajectory `(x, y, t)` for `(g, ψ, γ)`. -/
def IsAcceleratedProxGradSeq (g : H → H) (ψ : H → EReal) (γ : ℝ≥0)
    (x y : ℕ → H) (t : ℕ → ℝ) : Prop :=
  y 0 = x 0 ∧ IsNesterovWeightSeq t ∧
    ∀ k : ℕ, x (k + 1) = proxGradStep g ψ γ (y k) ∧
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)

/-- Defining formula for `TauCeti.IsAcceleratedProxGradSeq`. -/
theorem isAcceleratedProxGradSeq_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0)
    (x y : ℕ → H) (t : ℕ → ℝ) :
    IsAcceleratedProxGradSeq g ψ γ x y t =
      (y 0 = x 0 ∧ IsNesterovWeightSeq t ∧
        ∀ k : ℕ, x (k + 1) = proxGradStep g ψ γ (y k) ∧
          y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)) := rfl

/-- Unfolding equivalence for `TauCeti.IsAcceleratedProxGradSeq`. -/
@[simp, grind =] theorem isAcceleratedProxGradSeq_iff {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {x y : ℕ → H} {t : ℕ → ℝ} :
    IsAcceleratedProxGradSeq g ψ γ x y t ↔
      y 0 = x 0 ∧ IsNesterovWeightSeq t ∧
        ∀ k : ℕ, x (k + 1) = proxGradStep g ψ γ (y k) ∧
          y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := Iff.rfl

namespace IsAcceleratedProxGradSeq

/-- Initial extrapolation identity `y 0 = x 0`. -/
theorem y_zero {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {x y : ℕ → H} {t : ℕ → ℝ}
    (h : IsAcceleratedProxGradSeq g ψ γ x y t) : y 0 = x 0 := h.1

/-- Weight sequence admissibility `IsNesterovWeightSeq t`. -/
theorem weights {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {x y : ℕ → H} {t : ℕ → ℝ}
    (h : IsAcceleratedProxGradSeq g ψ γ x y t) : IsNesterovWeightSeq t := h.2.1

/-- Proximal-gradient primal update `x (k + 1) = proxGradStep g ψ γ (y k)`. -/
theorem x_succ {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {x y : ℕ → H} {t : ℕ → ℝ}
    (h : IsAcceleratedProxGradSeq g ψ γ x y t) (k : ℕ) :
    x (k + 1) = proxGradStep g ψ γ (y k) := (h.2.2 k).1

/-- Extrapolation update `y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)`. -/
theorem y_succ {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {x y : ℕ → H} {t : ℕ → ℝ}
    (h : IsAcceleratedProxGradSeq g ψ γ x y t) (k : ℕ) :
    y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k) := (h.2.2 k).2

/-- Because `t 0 = 1`, the first extrapolated point satisfies `y 1 = x 1`. -/
theorem y_one {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {x y : ℕ → H} {t : ℕ → ℝ}
    (h : IsAcceleratedProxGradSeq g ψ γ x y t) : y 1 = x 1 := by
  rw [h.y_succ 0, h.weights.zero_eq, sub_self, zero_div, zero_smul, add_zero]

end IsAcceleratedProxGradSeq

/-- Canonical coupled state recursion `(x_k, y_k)` for FISTA starting from `(x₀, x₀)`. -/
def fistaState (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := fistaState g ψ γ t x₀ k
    let xNext := proxGradStep g ψ γ p.2
    (xNext, xNext + ((t k - 1) / t (k + 1)) • (xNext - p.1))

/-- Initial FISTA state `fistaState g ψ γ t x₀ 0 = (x₀, x₀)`. -/
@[simp, grind =] theorem fistaState_zero (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ)
    (x₀ : H) : fistaState g ψ γ t x₀ 0 = (x₀, x₀) := rfl

/-- Successor step for `fistaState g ψ γ t x₀ (k + 1)`. -/
@[simp, grind =] theorem fistaState_succ (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ)
    (x₀ : H) (k : ℕ) :
    fistaState g ψ γ t x₀ (k + 1) =
      (proxGradStep g ψ γ (fistaState g ψ γ t x₀ k).2,
        proxGradStep g ψ γ (fistaState g ψ γ t x₀ k).2 +
          ((t k - 1) / t (k + 1)) •
            (proxGradStep g ψ γ (fistaState g ψ γ t x₀ k).2 - (fistaState g ψ γ t x₀ k).1)) := rfl

/-- Recursive characterization of `TauCeti.fistaState`. -/
theorem fistaState_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaState g ψ γ t x₀ k =
      Nat.casesOn k (x₀, x₀) fun m ↦
        let p := fistaState g ψ γ t x₀ m
        let xNext := proxGradStep g ψ γ p.2
        (xNext, xNext + ((t m - 1) / t (m + 1)) • (xNext - p.1)) := by
  cases k <;> rfl

/-- Primal iterate sequence `x_k` of the canonical FISTA trajectory from `x₀`. -/
def fistaX (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fistaState g ψ γ t x₀ k).1

/-- Defining formula for `TauCeti.fistaX`. -/
theorem fistaX_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaX g ψ γ t x₀ k = (fistaState g ψ γ t x₀ k).1 := rfl

/-- Extrapolated momentum sequence `y_k` of the canonical FISTA trajectory from `x₀`. -/
def fistaY (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (fistaState g ψ γ t x₀ k).2

/-- Defining formula for `TauCeti.fistaY`. -/
theorem fistaY_def (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaY g ψ γ t x₀ k = (fistaState g ψ γ t x₀ k).2 := rfl

/-- Pair decomposition `fistaState g ψ γ t x₀ k = (fistaX ..., fistaY ...)`. -/
theorem fistaState_eq_pair (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    fistaState g ψ γ t x₀ k = (fistaX g ψ γ t x₀ k, fistaY g ψ γ t x₀ k) := rfl

/-- Initial primal FISTA iterate `fistaX g ψ γ t x₀ 0 = x₀`. -/
@[simp, grind =] theorem fistaX_zero (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) :
    fistaX g ψ γ t x₀ 0 = x₀ := rfl

/-- Initial extrapolated FISTA iterate `fistaY g ψ γ t x₀ 0 = x₀`. -/
@[simp, grind =] theorem fistaY_zero (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H) :
    fistaY g ψ γ t x₀ 0 = x₀ := rfl

/-- Primal FISTA successor `fistaX g ψ γ t x₀ (k + 1) = proxGradStep g ψ γ (fistaY ... k)`. -/
@[simp, grind =] theorem fistaX_succ (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H)
    (k : ℕ) : fistaX g ψ γ t x₀ (k + 1) = proxGradStep g ψ γ (fistaY g ψ γ t x₀ k) := rfl

/-- Extrapolated FISTA successor `fistaY g ψ γ t x₀ (k + 1)`. -/
@[simp, grind =] theorem fistaY_succ (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (t : ℕ → ℝ) (x₀ : H)
    (k : ℕ) :
    fistaY g ψ γ t x₀ (k + 1) =
      fistaX g ψ γ t x₀ (k + 1) +
        ((t k - 1) / t (k + 1)) • (fistaX g ψ γ t x₀ (k + 1) - fistaX g ψ γ t x₀ k) := rfl

/-- For every admissible weight sequence `t` and initial point `x₀ : H`, the pair
`(fistaX g ψ γ t x₀, fistaY g ψ γ t x₀)` satisfies `IsAcceleratedProxGradSeq g ψ γ`. -/
theorem isAcceleratedProxGradSeq_fista (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) {t : ℕ → ℝ}
    (ht : IsNesterovWeightSeq t) (x₀ : H) :
    IsAcceleratedProxGradSeq g ψ γ (fistaX g ψ γ t x₀) (fistaY g ψ γ t x₀) t :=
  ⟨rfl, ht, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Auxiliary Nesterov anchor sequence `u_0 = x_0`, `u_{k + 1} = x_k + t_k • (x_{k + 1} - x_k)`. -/
def nesterovAnchor (x : ℕ → H) (t : ℕ → ℝ) : ℕ → H
  | 0 => x 0
  | k + 1 => x k + t k • (x (k + 1) - x k)

/-- Initial Nesterov anchor `nesterovAnchor x t 0 = x 0`. -/
@[simp, grind =] theorem nesterovAnchor_zero (x : ℕ → H) (t : ℕ → ℝ) :
    nesterovAnchor x t 0 = x 0 := rfl

/-- Successor formula `nesterovAnchor x t (k + 1) = x k + t k • (x (k + 1) - x k)`. -/
@[simp, grind =] theorem nesterovAnchor_succ (x : ℕ → H) (t : ℕ → ℝ) (k : ℕ) :
    nesterovAnchor x t (k + 1) = x k + t k • (x (k + 1) - x k) := rfl

/-- Recursive characterization of `TauCeti.nesterovAnchor`. -/
theorem nesterovAnchor_def (x : ℕ → H) (t : ℕ → ℝ) (k : ℕ) :
    nesterovAnchor x t k = Nat.casesOn k (x 0) fun m ↦ x m + t m • (x (m + 1) - x m) := by
  cases k <;> rfl

/-- When `t 0 = 1`, `nesterovAnchor x t 1 = x 1`. -/
theorem nesterovAnchor_one {x : ℕ → H} {t : ℕ → ℝ} (ht0 : t 0 = 1) :
    nesterovAnchor x t 1 = x 1 := by
  rw [nesterovAnchor_succ, ht0, one_smul, add_sub_cancel]

/-- Along any accelerated proximal-gradient trajectory `(x, y, t)`,
`t (k + 1) • y (k + 1) = (t (k + 1) - 1) • x (k + 1) + nesterovAnchor x t (k + 1)`. -/
theorem smul_y_succ_eq_add_nesterovAnchor {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {x y : ℕ → H} {t : ℕ → ℝ} (h : IsAcceleratedProxGradSeq g ψ γ x y t) (k : ℕ) :
    t (k + 1) • y (k + 1) = (t (k + 1) - 1) • x (k + 1) + nesterovAnchor x t (k + 1) := by
  have ht_ne : t (k + 1) ≠ 0 := h.weights.ne_zero (k + 1)
  rw [h.y_succ k, nesterovAnchor_succ, smul_add, smul_smul, mul_div_cancel₀ _ ht_ne]
  module

/-- Subtraction-free Nesterov–Beck–Teboulle Lyapunov potential (`0 ↦ ‖x 0 - z‖ ^ 2`,
`m + 1 ↦ 2 γ t_m^2 (F(x_{m+1}) - F(z)) + ‖u_{m+1} - z‖ ^ 2`). -/
def nesterovLyapunov (f : H → ℝ) (ψ : H → EReal) (γ : ℝ≥0) (x : ℕ → H) (t : ℕ → ℝ)
    (z : H) : ℕ → ℝ
  | 0 => ‖x 0 - z‖ ^ 2
  | m + 1 =>
    2 * (γ : ℝ) * t m ^ 2 * (compositeObj f ψ (x (m + 1)) - compositeObj f ψ z) +
      ‖nesterovAnchor x t (m + 1) - z‖ ^ 2

/-- Initial Lyapunov energy `nesterovLyapunov f ψ γ x t z 0 = ‖x 0 - z‖ ^ 2`. -/
@[simp, grind =] theorem nesterovLyapunov_zero (f : H → ℝ) (ψ : H → EReal) (γ : ℝ≥0)
    (x : ℕ → H) (t : ℕ → ℝ) (z : H) :
    nesterovLyapunov f ψ γ x t z 0 = ‖x 0 - z‖ ^ 2 := rfl

/-- Successor formula for `nesterovLyapunov f ψ γ x t z (m + 1)`. -/
@[simp, grind =] theorem nesterovLyapunov_succ (f : H → ℝ) (ψ : H → EReal) (γ : ℝ≥0)
    (x : ℕ → H) (t : ℕ → ℝ) (z : H) (m : ℕ) :
    nesterovLyapunov f ψ γ x t z (m + 1) =
      2 * (γ : ℝ) * t m ^ 2 * (compositeObj f ψ (x (m + 1)) - compositeObj f ψ z) +
        ‖nesterovAnchor x t (m + 1) - z‖ ^ 2 := rfl

/-- Recursive characterization of `TauCeti.nesterovLyapunov`. -/
theorem nesterovLyapunov_def (f : H → ℝ) (ψ : H → EReal) (γ : ℝ≥0) (x : ℕ → H) (t : ℕ → ℝ)
    (z : H) (k : ℕ) :
    nesterovLyapunov f ψ γ x t z k =
      Nat.casesOn k (‖x 0 - z‖ ^ 2) fun m ↦
        2 * (γ : ℝ) * t m ^ 2 * (compositeObj f ψ (x (m + 1)) - compositeObj f ψ z) +
          ‖nesterovAnchor x t (m + 1) - z‖ ^ 2 := by
  cases k <;> rfl

end TrajectoryDefs

/-! ### Nesterov–Beck–Teboulle $O(1/k^2)$ Lyapunov energy decay -/

section LyapunovDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Tangent-plane lower bounds `f y + ⟪g y, z - y⟫ ≤ f z` on `H` imply `ConvexOn ℝ univ f`
without requiring differentiability of `f`. -/
theorem convexOn_univ_of_forall_add_inner_le {f : H → ℝ} {g : H → H}
    (hf : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) : ConvexOn ℝ univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set w := a • x + b • y
  have hx := hf w x
  have hy := hf w y
  have hcomb : a • (x - w) + b • (y - w) = 0 := by
    simp only [w]
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪g w, x - w⟫ + b * ⟪g w, y - w⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hfw : a * f w + b * f w = f w := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

variable [CompleteSpace H]

/-- Every primal iterate `x (m + 1)` (`m : ℕ`) of an accelerated proximal-gradient trajectory lies
in the effective domain `{w | ψ w ≠ ⊤}`. -/
theorem apply_x_succ_ne_top_of_isAcceleratedProxGradSeq {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {x y : ℕ → H} {t : ℕ → ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t) (m : ℕ) :
    ψ (x (m + 1)) ≠ ⊤ := by
  rw [htraj.x_succ m]
  exact apply_proxGradStep_ne_top g hψ hlsc hconv hγ (y m)

/-- **Initial Lyapunov energy bound (`k = 1`).** Along any accelerated proximal-gradient trajectory,
for every `z : H` with `ψ z ≠ ⊤`, `nesterovLyapunov f ψ γ x t z 1 ≤ ‖x 0 - z‖ ^ 2`. -/
theorem nesterovLyapunov_one_le {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0} {L : ℝ}
    {x y : ℕ → H} {t : ℕ → ℝ} (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t) {z : H} (hz : ψ z ≠ ⊤) :
    nesterovLyapunov f ψ γ x t z 1 ≤ ‖x 0 - z‖ ^ 2 := by
  rw [nesterovLyapunov_succ, htraj.weights.zero_eq, one_pow, mul_one,
    nesterovAnchor_one htraj.weights.zero_eq, htraj.x_succ 0, htraj.y_zero]
  have hstep := two_mul_compositeObj_proxGradStep_sub_le hψ hlsc hconv hγ
    (fun u v ↦ hsmooth v u) hf_conv hγL (x 0) hz
  linarith

/-- **One-step Nesterov–Beck–Teboulle Lyapunov inequality (`k ≥ 1`).** For every `m : ℕ`
(corresponding to `k = m + 1 ≥ 1`) and every `z : H` with `ψ z ≠ ⊤`,
`2 * γ * t (m + 1) ^ 2 * (F (x (m + 2)) - F z) + ‖u (m + 2) - z‖ ^ 2 ≤
  2 * γ * (t (m + 1) ^ 2 - t (m + 1)) * (F (x (m + 1)) - F z) + ‖u (m + 1) - z‖ ^ 2`. -/
theorem two_mul_compositeObj_add_norm_nesterovAnchor_sq_le {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t) {z : H} (hz : ψ z ≠ ⊤) (m : ℕ) :
    2 * (γ : ℝ) * t (m + 1) ^ 2 * (compositeObj f ψ (x (m + 2)) - compositeObj f ψ z) +
        ‖nesterovAnchor x t (m + 2) - z‖ ^ 2 ≤
      2 * (γ : ℝ) * (t (m + 1) ^ 2 - t (m + 1)) *
          (compositeObj f ψ (x (m + 1)) - compositeObj f ψ z) +
        ‖nesterovAnchor x t (m + 1) - z‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  set tk := t (m + 1)
  have htk_pos : 0 < tk := htraj.weights.pos (m + 1)
  have htk_ne : tk ≠ 0 := htk_pos.ne'
  have ha_nonneg : 0 ≤ 1 - tk⁻¹ := sub_nonneg.2 (htraj.weights.inv_le_one (m + 1))
  have hb_nonneg : 0 ≤ tk⁻¹ := inv_nonneg.2 htk_pos.le
  have hab : (1 - tk⁻¹) + tk⁻¹ = 1 := sub_add_cancel 1 tk⁻¹
  have hxk_dom : ψ (x (m + 1)) ≠ ⊤ :=
    apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hγ htraj m
  set wk := (1 - tk⁻¹) • x (m + 1) + tk⁻¹ • z
  have hwk_dom : ψ wk ≠ ⊤ := (convex_setOf_ne_top hconv) hxk_dom hz ha_nonneg hb_nonneg hab
  have hF_conv := convexOn_compositeObj (convexOn_univ_of_forall_add_inner_le hf_conv) hconv
    hψ.ne_bot
  have hF_wk : compositeObj f ψ wk ≤
      (1 - tk⁻¹) * compositeObj f ψ (x (m + 1)) + tk⁻¹ * compositeObj f ψ z := by
    simpa only [smul_eq_mul] using hF_conv.2 hxk_dom hz ha_nonneg hb_nonneg hab
  -- Scaling identities: `y (m + 1) - wk = tk⁻¹ • (u (m + 1) - z)` and
  -- `x (m + 2) - wk = tk⁻¹ • (u (m + 2) - z)`.
  have hy_scale : y (m + 1) - wk = tk⁻¹ • (nesterovAnchor x t (m + 1) - z) := by
    have hsmul : tk • (y (m + 1) - wk) = nesterovAnchor x t (m + 1) - z := by
      rw [smul_sub, smul_y_succ_eq_add_nesterovAnchor htraj m]
      simp only [wk, smul_add, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk_ne, one_smul]
      abel
    rw [← hsmul, inv_smul_smul₀ htk_ne]
  have hx_scale : x (m + 2) - wk = tk⁻¹ • (nesterovAnchor x t (m + 2) - z) := by
    have hsmul : tk • (x (m + 2) - wk) = nesterovAnchor x t (m + 2) - z := by
      rw [nesterovAnchor_succ x t (m + 1)]
      change tk • (x (m + 2) - ((1 - tk⁻¹) • x (m + 1) + tk⁻¹ • z)) =
        x (m + 1) + tk • (x (m + 2) - x (m + 1)) - z
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_inv_cancel₀ htk_ne]
      module
    rw [← hsmul, inv_smul_smul₀ htk_ne]
  have hprox := two_mul_compositeObj_proxGradStep_sub_le hψ hlsc hconv hγ
    (fun u v ↦ hsmooth v u) hf_conv hγL (y (m + 1)) hwk_dom
  rw [← htraj.x_succ (m + 1), hy_scale, hx_scale, norm_smul, norm_smul,
    Real.norm_of_nonneg hb_nonneg, mul_pow, mul_pow] at hprox
  have hmul_prox := mul_le_mul_of_nonneg_left hprox (sq_nonneg tk)
  have hrhs_prox : tk ^ 2 * ((tk⁻¹ ^ 2 * ‖nesterovAnchor x t (m + 1) - z‖ ^ 2) -
      (tk⁻¹ ^ 2 * ‖nesterovAnchor x t (m + 2) - z‖ ^ 2)) =
      ‖nesterovAnchor x t (m + 1) - z‖ ^ 2 - ‖nesterovAnchor x t (m + 2) - z‖ ^ 2 := by
    field_simp
  rw [hrhs_prox] at hmul_prox
  have hF_scaled : tk ^ 2 * compositeObj f ψ wk ≤
      (tk ^ 2 - tk) * compositeObj f ψ (x (m + 1)) + tk * compositeObj f ψ z := by
    have hm := mul_le_mul_of_nonneg_left hF_wk (sq_nonneg tk)
    have hid : tk ^ 2 * ((1 - tk⁻¹) * compositeObj f ψ (x (m + 1)) + tk⁻¹ * compositeObj f ψ z) =
        (tk ^ 2 - tk) * compositeObj f ψ (x (m + 1)) + tk * compositeObj f ψ z := by
      field_simp
    rwa [hid] at hm
  have hdiff : tk ^ 2 * (2 * (γ : ℝ) * (compositeObj f ψ (x (m + 2)) - compositeObj f ψ wk)) =
      2 * (γ : ℝ) * (tk ^ 2 * compositeObj f ψ (x (m + 2)) - tk ^ 2 * compositeObj f ψ wk) := by
    ring
  have hlin_F := mul_le_mul_of_nonneg_left hF_scaled (by positivity : (0 : ℝ) ≤ 2 * γ)
  linarith

/-- **Global Lyapunov monotonicity under exact quadratic recurrence `t_{k+1}^2 - t_{k+1} = t_k^2`.**
If `t` satisfies `t (k + 1) ^ 2 - t (k + 1) = t k ^ 2` for all `k : ℕ`, then
`nesterovLyapunov f ψ γ x t z` is antitone across all `k : ℕ` for every `z ∈ dom(ψ)`. -/
theorem antitone_nesterovLyapunov_of_sq_sub_eq {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t)
    (heq : ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2) {z : H} (hz : ψ z ≠ ⊤) :
    Antitone (nesterovLyapunov f ψ γ x t z) :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      rw [nesterovLyapunov_zero]
      exact nesterovLyapunov_one_le hψ hlsc hconv hγ hsmooth hf_conv hγL htraj hz
    | succ m =>
      simp only [nesterovLyapunov_succ]
      have hone := two_mul_compositeObj_add_norm_nesterovAnchor_sq_le hψ hlsc hconv hγ hsmooth
        hf_conv hγL htraj hz m
      rwa [heq m] at hone

/-- Under `t (k + 1) ^ 2 - t (k + 1) = t k ^ 2`, `nesterovLyapunov f ψ γ x t z k ≤ ‖x 0 - z‖ ^ 2`
for all `k : ℕ` and all `z : H` with `ψ z ≠ ⊤`. -/
theorem nesterovLyapunov_le_norm_sub_sq_of_sq_sub_eq {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t)
    (heq : ∀ k : ℕ, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2) {z : H} (hz : ψ z ≠ ⊤) (k : ℕ) :
    nesterovLyapunov f ψ γ x t z k ≤ ‖x 0 - z‖ ^ 2 := by
  simpa only [nesterovLyapunov_zero] using
    antitone_nesterovLyapunov_of_sq_sub_eq hψ hlsc hconv hγ hsmooth hf_conv hγL htraj heq hz
      (Nat.zero_le k)

/-- **Universal $O(1 / k^2)$ Nesterov–Beck–Teboulle rate** against any `z` with `ψ z ≠ ⊤` (`1 ≤ k`):
`compositeObj f ψ (x k) - compositeObj f ψ z ≤ 2 * ‖x 0 - z‖ ^ 2 / (γ * (k + 1) ^ 2)`. -/
theorem compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {γ : ℝ≥0} {L : ℝ} {x y : ℕ → H}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y nesterovWeight)
    {z : H} (hz : ψ z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f ψ (x k) - compositeObj f ψ z ≤
      2 * ‖x 0 - z‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hlyap := nesterovLyapunov_le_norm_sub_sq_of_sq_sub_eq hψ hlsc hconv hγ hsmooth hf_conv hγL
    htraj nesterovWeight_sq_sub hz (m + 1)
  rw [nesterovLyapunov_succ] at hlyap
  have hdrop : 2 * (γ : ℝ) * nesterovWeight m ^ 2 *
      (compositeObj f ψ (x (m + 1)) - compositeObj f ψ z) ≤ ‖x 0 - z‖ ^ 2 := by
    linarith [sq_nonneg ‖nesterovAnchor x nesterovWeight (m + 1) - z‖]
  by_cases hpos : compositeObj f ψ (x (m + 1)) - compositeObj f ψ z ≤ 0
  · exact hpos.trans (by positivity)
  · push Not at hpos
    have hwt := half_add_two_le_nesterovWeight m
    have hwt_sq : (((m : ℝ) + 2) / 2) ^ 2 ≤ nesterovWeight m ^ 2 :=
      pow_le_pow_left₀ (by positivity) hwt 2
    have hlow : (γ : ℝ) * ((m : ℝ) + 2) ^ 2 / 2 *
        (compositeObj f ψ (x (m + 1)) - compositeObj f ψ z) ≤ ‖x 0 - z‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwt_sq (by positivity : (0 : ℝ) ≤ 2 * γ)) hpos.le
      have hid : 2 * (γ : ℝ) * ((((m : ℝ) + 2) / 2) ^ 2) =
          (γ : ℝ) * ((m : ℝ) + 2) ^ 2 / 2 := by ring
      rw [hid] at hm
      exact hm.trans hdrop
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
      le_div_iff₀ (by positivity)]
    linarith

/-- **Lyapunov monotonicity at any minimizer `xStar ∈ dom(ψ)` for general admissible weights.**
For *every* admissible Nesterov sequence `t` (satisfying `t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2`) and
every minimizer `xStar : H` (`ψ xStar ≠ ⊤`, `compositeObj f ψ xStar ≤ compositeObj f ψ w`),
`nesterovLyapunov f ψ γ x t xStar` is antitone on `ℕ`. -/
theorem antitone_nesterovLyapunov_of_isMin {f : H → ℝ} {g : H → H} {ψ : H → EReal} {γ : ℝ≥0}
    {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t)
    {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → compositeObj f ψ xStar ≤ compositeObj f ψ w) :
    Antitone (nesterovLyapunov f ψ γ x t xStar) :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      rw [nesterovLyapunov_zero]
      exact nesterovLyapunov_one_le hψ hlsc hconv hγ hsmooth hf_conv hγL htraj hxStar_dom
    | succ m =>
      simp only [nesterovLyapunov_succ]
      have hone := two_mul_compositeObj_add_norm_nesterovAnchor_sq_le hψ hlsc hconv hγ hsmooth
        hf_conv hγL htraj hxStar_dom m
      have hsub_nonneg : 0 ≤ compositeObj f ψ (x (m + 1)) - compositeObj f ψ xStar :=
        sub_nonneg.2 (hxStar_min (x (m + 1))
          (apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hγ htraj m))
      have hwt_le := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (htraj.weights.sq_sub_le m)
          (by positivity : (0 : ℝ) ≤ 2 * γ)) hsub_nonneg
      linarith

/-- For any admissible Nesterov weight sequence `t` and minimizer `xStar ∈ dom(ψ)`,
`nesterovLyapunov f ψ γ x t xStar k ≤ ‖x 0 - xStar‖ ^ 2` for all `k : ℕ`. -/
theorem nesterovLyapunov_le_norm_sub_sq_of_isMin {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t)
    {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → compositeObj f ψ xStar ≤ compositeObj f ψ w) (k : ℕ) :
    nesterovLyapunov f ψ γ x t xStar k ≤ ‖x 0 - xStar‖ ^ 2 := by
  simpa only [nesterovLyapunov_zero] using
    antitone_nesterovLyapunov_of_isMin hψ hlsc hconv hγ hsmooth hf_conv hγL htraj hxStar_dom
      hxStar_min (Nat.zero_le k)

/-- **General $O(1 / t_m^2)$ rate at a minimizer `xStar ∈ dom(ψ)`** for admissible `t`:
`compositeObj f ψ (x (m + 1)) - compositeObj f ψ xStar ≤ ‖x 0 - xStar‖ ^ 2 / (2 * γ * t m ^ 2)`. -/
theorem compositeObj_sub_le_div_two_mul_sq_of_isMin {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} {x y : ℕ → H} {t : ℕ → ℝ}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : IsAcceleratedProxGradSeq g ψ γ x y t)
    {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → compositeObj f ψ xStar ≤ compositeObj f ψ w) (m : ℕ) :
    compositeObj f ψ (x (m + 1)) - compositeObj f ψ xStar ≤
      ‖x 0 - xStar‖ ^ 2 / (2 * (γ : ℝ) * t m ^ 2) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have htm_pos : 0 < t m := htraj.weights.pos m
  have hlyap := nesterovLyapunov_le_norm_sub_sq_of_isMin hψ hlsc hconv hγ hsmooth hf_conv hγL
    htraj hxStar_dom hxStar_min (m + 1)
  rw [nesterovLyapunov_succ] at hlyap
  rw [le_div_iff₀ (by positivity), mul_comm]
  linarith [sq_nonneg ‖nesterovAnchor x t (m + 1) - xStar‖]

/-- **Chambolle–Dossal $O(1 / k^2)$ rate specialization (`2 ≤ a`)** at a minimizer `xStar ∈ dom(ψ)`:
`compositeObj f ψ (x (m + 1)) - compositeObj f ψ xStar ≤
  a ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * γ * (m + a) ^ 2)`. -/
theorem compositeObj_sub_le_chambolleDossalWeight_of_isMin {f : H → ℝ} {g : H → H}
    {ψ : H → EReal} {γ : ℝ≥0} {L a : ℝ} {x y : ℕ → H}
    (hψ : IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) (hγ : 0 < γ)
    (hsmooth : ∀ w y : H, f w ≤ f y + ⟪g y, w - y⟫ + L / 2 * ‖w - y‖ ^ 2)
    (hf_conv : ∀ y z : H, f y + ⟪g y, z - y⟫ ≤ f z) (hγL : (γ : ℝ) * L ≤ 1)
    (ha : 2 ≤ a) (htraj : IsAcceleratedProxGradSeq g ψ γ x y (chambolleDossalWeight a))
    {xStar : H} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ w : H, ψ w ≠ ⊤ → compositeObj f ψ xStar ≤ compositeObj f ψ w) (m : ℕ) :
    compositeObj f ψ (x (m + 1)) - compositeObj f ψ xStar ≤
      a ^ 2 * ‖x 0 - xStar‖ ^ 2 / (2 * (γ : ℝ) * ((m : ℝ) + a) ^ 2) := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have ha_pos : 0 < a := by linarith
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hma_ne : (m : ℝ) + a ≠ 0 := by positivity
  refine (compositeObj_sub_le_div_two_mul_sq_of_isMin hψ hlsc hconv hγ hsmooth hf_conv hγL
    htraj hxStar_dom hxStar_min m).trans_eq ?_
  rw [chambolleDossalWeight_def]
  field_simp

end LyapunovDecay

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-tautology witness for `IsNesterovWeightSeq`: both `nesterovWeight` and
`chambolleDossalWeight 2` satisfy `IsNesterovWeightSeq` while being distinct sequences, whereas
`chambolleDossalWeight 1` (`k ↦ k + 1`) starts at `1` and satisfies `1 ≤ t k` yet fails the
quadratic growth bound `t (k + 1) ^ 2 - t (k + 1) ≤ t k ^ 2`. -/
theorem exists_isNesterovWeightSeq_and_not_isNesterovWeightSeq :
    (∃ t₁ t₂ : ℕ → ℝ, t₁ ≠ t₂ ∧ IsNesterovWeightSeq t₁ ∧ IsNesterovWeightSeq t₂) ∧
      ∃ s : ℕ → ℝ, s 0 = 1 ∧ (∀ k, 1 ≤ s k) ∧ ¬ IsNesterovWeightSeq s := by
  refine ⟨⟨nesterovWeight, chambolleDossalWeight 2, ?_, isNesterovWeightSeq_nesterovWeight,
    isNesterovWeightSeq_chambolleDossalWeight le_rfl⟩,
    ⟨chambolleDossalWeight 1, chambolleDossalWeight_zero_of_ne_zero one_ne_zero,
      fun k ↦ by rw [chambolleDossalWeight_def, div_one]; linarith [Nat.cast_nonneg (α := ℝ) k],
      by rw [isNesterovWeightSeq_chambolleDossalWeight_iff]; norm_num⟩⟩
  intro heq
  have h1 := congrFun heq 1
  rw [nesterovWeight_succ, nesterovWeight_zero, chambolleDossalWeight_def, Nat.cast_one] at h1
  have hsqrt : Real.sqrt 5 = 2 := by norm_num at h1; linarith
  have hsq : (Real.sqrt 5) ^ 2 = 2 ^ 2 := by rw [hsqrt]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Active non-vacuity and non-tautology witness for `IsAcceleratedProxGradSeq` and $O(1 / k^2)$
suboptimality decay on any nontrivial Hilbert space `H`. -/
theorem exists_nontrivial_isAcceleratedProxGradSeq_and_not
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f : H → ℝ) (g : H → H) (ψ : H → EReal) (γ : ℝ≥0) (x y yBad : ℕ → H),
      IsProper ψ ∧ LowerSemicontinuous ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2} ∧ 0 < γ ∧
        IsAcceleratedProxGradSeq g ψ γ x y nesterovWeight ∧
        ¬ IsAcceleratedProxGradSeq g ψ γ x yBad nesterovWeight ∧
        x 1 ≠ x 0 ∧
        ∀ k : ℕ, 1 ≤ k →
          compositeObj f ψ (x k) - compositeObj f ψ 0 ≤
            2 * ‖x 0 - 0‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun u ↦ ‖u‖ ^ 2 / 2
  let ψ : H → EReal := fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
  let γ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hγ : 0 < γ := by change (0 : ℝ) < 1 / 2; norm_num
  let x := fistaX (id : H → H) ψ γ nesterovWeight x₀
  let y := fistaY (id : H → H) ψ γ nesterovWeight x₀
  let yBad : ℕ → H := fun _ ↦ 0
  have htraj : IsAcceleratedProxGradSeq id ψ γ x y nesterovWeight :=
    isAcceleratedProxGradSeq_fista id ψ γ isNesterovWeightSeq_nesterovWeight x₀
  have hsmooth : ∀ w v : H, f w ≤ f v + ⟪id v, w - v⟫ + (1 : ℝ) / 2 * ‖w - v‖ ^ 2 := fun w v ↦ by
    dsimp only [f, id]
    have hexp : ‖w‖ ^ 2 = ‖v + (w - v)‖ ^ 2 := by rw [add_sub_cancel]
    rw [hexp, norm_add_sq_real]
    linarith
  have hf_conv : ∀ v z : H, f v + ⟪id v, z - v⟫ ≤ f z := fun v z ↦ by
    dsimp only [f, id]
    have hexp : ‖z‖ ^ 2 = ‖v + (z - v)‖ ^ 2 := by rw [add_sub_cancel]
    rw [hexp, norm_add_sq_real]
    linarith [sq_nonneg ‖z - v‖]
  have hγL : (γ : ℝ) * (1 : ℝ) ≤ 1 := by change (1 / 2 : ℝ) * 1 ≤ 1; norm_num
  have h0_dom : ψ 0 ≠ ⊤ := EReal.coe_ne_top _
  refine ⟨f, id, ψ, γ, x, y, yBad, isProper_half_norm_sq, lowerSemicontinuous_half_norm_sq,
    convex_epigraph_half_norm_sq, hγ, htraj, ?_, ?_, fun k hk ↦
      compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight isProper_half_norm_sq
        lowerSemicontinuous_half_norm_sq convex_epigraph_half_norm_sq hγ hsmooth hf_conv hγL
        htraj h0_dom hk⟩
  · intro hbad
    exact hx₀ hbad.y_zero.symm
  · have hx1 : x 1 = (1 / 3 : ℝ) • x₀ := by
      change proxGradStep id ψ γ x₀ = (1 / 3 : ℝ) • x₀
      rw [proxGradStep_def, show (γ : ℝ) = 1 / 2 from rfl, id_eq,
        show x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ by module,
        proximalMap_half_norm_sq, show (γ : ℝ) = 1 / 2 from rfl, smul_smul]
      norm_num
    change x 1 ≠ x₀
    rw [hx1]
    intro heq
    have hsmul : ((-2 / 3 : ℝ)) • x₀ = 0 :=
      (show (-2 / 3 : ℝ) • x₀ = (1 / 3 : ℝ) • x₀ - x₀ by module).trans (sub_eq_zero.2 heq)
    exact hx₀ ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))

end Witnesses

end TauCeti

end

end
