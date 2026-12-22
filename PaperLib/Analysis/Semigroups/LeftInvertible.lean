module

public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.Complexification
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Left-Invertible `C₀`-Semigroups, Xu–Shang Characterizations, and `L²` Observability

This module develops the theory of left-invertible strongly continuous one-parameter semigroups
(`C₀`-semigroups) on real normed and Banach spaces:

1. **Definition & Basic API** (`StronglyContinuousSemigroup.IsLeftInvertible`): existence of a
   strictly positive lower-bound profile `m : ℝ → ℝ` (`m t > 0` for `0 ≤ t`) with
   `m t * ‖x‖ ≤ ‖S.realOperator t x‖`, together with `_def`, `@[simp, grind =] _iff`,
   `isLeftInvertible_iff_nnreal`, operator injectivity (`injective_realOperator`,
   `injective_apply`), `isLeftInvertible_id`, and `isLeftInvertible_subsingleton`.
2. **Xu–Shang Single-Time & Exponential Lower-Bound Characterizations** (under `[CompleteSpace X]`):
   equivalence between `S.IsLeftInvertible`, existence of a single positive time `t₀ > 0` at which
   `S.realOperator t₀` is bounded below (`isLeftInvertible_iff_exists_pos_lower_bound`), and a
   global exponential lower bound `c * exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖` with `c, α > 0`
   (`isLeftInvertible_iff_exists_exp_lower_bound`, `isLeftInvertible_tfae`).
3. **Functorial Invariance** (without `[CompleteSpace X]`): preservation under topological
   similarity (`isLeftInvertible_similar`), exponential shifting (`isLeftInvertible_expShift`), and
   componentwise complexification (`isLeftInvertible_complexify`).
4. **`L²` Observability under Uniform Exponential Stability** (under `[CompleteSpace X]`): for a
   uniformly exponentially stable `C₀`-semigroup, left-invertibility is equivalent to uniform
   `L²(0, ∞)` orbit observability `δ * ‖x‖² ≤ ∫ t in Set.Ioi 0, ‖S.realOperator t x‖²` for some
   `δ > 0` (`isLeftInvertible_iff_exists_setIntegral_Ioi_norm_sq_ge`).
5. **Infinite-Dimensional Separation Witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`**: positive witness
   (`m n = 1`) satisfying both uniform exponential stability and left-invertibility, and negative
   separation witness (`m n = n + 1`) satisfying uniform exponential stability and injectivity of
   every operator `S.realOperator t` (`0 ≤ t`), yet failing left-invertibility.

## Main declarations

* `StronglyContinuousSemigroup.IsLeftInvertible`, `isLeftInvertible_def`,
  `isLeftInvertible_iff`, `isLeftInvertible_iff_nnreal`,
  `IsLeftInvertible.injective_realOperator`, `IsLeftInvertible.injective_apply`,
  `isLeftInvertible_id`, `isLeftInvertible_subsingleton`.
* `StronglyContinuousSemigroup.isLeftInvertible_iff_exists_pos_lower_bound`,
  `StronglyContinuousSemigroup.isLeftInvertible_iff_exists_exp_lower_bound`,
  `StronglyContinuousSemigroup.isLeftInvertible_tfae`.
* `StronglyContinuousSemigroup.isLeftInvertible_similar`,
  `StronglyContinuousSemigroup.isLeftInvertible_expShift`,
  `StronglyContinuousSemigroup.isLeftInvertible_complexify`.
* `StronglyContinuousSemigroup.IsLeftInvertible.exists_setIntegral_Ioi_norm_sq_ge`,
  `StronglyContinuousSemigroup.isLeftInvertible_of_setIntegral_Ioi_norm_sq_ge`,
  `StronglyContinuousSemigroup.isLeftInvertible_iff_exists_setIntegral_Ioi_norm_sq_ge`.
* `lpMultiplication_const_one_isStable_and_isLeftInvertible`,
  `lpMultiplication_nat_add_one_stable_injective_not_isLeftInvertible`.

## References

* Belabbas Madani, Zohra Bendaoud, *Exponential stability of c0-semigroup via Lyapunov
  inequality in Banach space*, arXiv:2104.01424 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Definition and basic API of left-invertible `C₀`-semigroups -/

section DefinitionAndBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A `C₀`-semigroup `S` on a real normed space `X` is **left-invertible** if there exists a
strictly positive function `m : ℝ → ℝ` on `[0, ∞)` such that `m t * ‖x‖ ≤ ‖S.realOperator t x‖`
for all `t ≥ 0` and `x ∈ X`. -/
@[expose]
def IsLeftInvertible (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ m : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < m t) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : X, m t * ‖x‖ ≤ ‖S.realOperator t x‖

/-- Unfolding equation for `StronglyContinuousSemigroup.IsLeftInvertible`. -/
theorem isLeftInvertible_def (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible =
      (∃ m : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < m t) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : X, m t * ‖x‖ ≤ ‖S.realOperator t x‖) :=
  rfl

/-- Logical unfolding of `StronglyContinuousSemigroup.IsLeftInvertible`. -/
@[simp, grind =]
theorem isLeftInvertible_iff (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible ↔
      ∃ m : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 < m t) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : X, m t * ‖x‖ ≤ ‖S.realOperator t x‖ :=
  Iff.rfl

/-- Equivalent `ℝ≥0`-indexed formulation of `StronglyContinuousSemigroup.IsLeftInvertible`. -/
theorem isLeftInvertible_iff_nnreal (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible ↔
      ∃ m : ℝ≥0 → ℝ, (∀ t : ℝ≥0, 0 < m t) ∧
        ∀ (t : ℝ≥0) (x : X), m t * ‖x‖ ≤ ‖S t x‖ := by
  rw [isLeftInvertible_iff]
  constructor
  · rintro ⟨m, hm_pos, hm_bound⟩
    refine ⟨fun t ↦ m t, fun t ↦ hm_pos t t.coe_nonneg, fun t x ↦ ?_⟩
    simpa only [realOperator_coe] using hm_bound t t.coe_nonneg x
  · rintro ⟨m, hm_pos, hm_bound⟩
    refine ⟨fun t ↦ if 0 ≤ t then m t.toNNReal else 1, fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
    · simp only [ht, ↓reduceIte]
      exact hm_pos t.toNNReal
    · simp only [ht, ↓reduceIte]
      rw [realOperator_def]
      exact hm_bound t.toNNReal x

/-- Every operator `S.realOperator t` (`t ≥ 0`) of a left-invertible `C₀`-semigroup is
injective. -/
theorem IsLeftInvertible.injective_realOperator {S : StronglyContinuousSemigroup X}
    (hli : S.IsLeftInvertible) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (S.realOperator t) := by
  obtain ⟨m, hm_pos, hm_bound⟩ := (isLeftInvertible_iff S).mp hli
  refine ContinuousLinearMap.injective_of_forall_norm_le (M := (m t)⁻¹) fun x ↦ ?_
  rw [inv_mul_eq_div, le_div_iff₀' (hm_pos t ht)]
  exact hm_bound t ht x

/-- Every native nonnegative-time operator `S t` (`t : ℝ≥0`) of a left-invertible `C₀`-semigroup
is injective. -/
theorem IsLeftInvertible.injective_apply {S : StronglyContinuousSemigroup X}
    (hli : S.IsLeftInvertible) (t : ℝ≥0) :
    Function.Injective (S t) := by
  simpa only [realOperator_coe] using hli.injective_realOperator t.coe_nonneg

/-- The identity `C₀`-semigroup is left-invertible on any real normed space. -/
theorem isLeftInvertible_id : (StronglyContinuousSemigroup.id X).IsLeftInvertible := by
  refine (isLeftInvertible_iff _).mpr ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun t ht x ↦ ?_⟩
  rw [← Real.coe_toNNReal t ht, realOperator_coe, id_apply_apply, one_mul]

/-- Every `C₀`-semigroup on a subsingleton normed space is vacuously left-invertible. -/
theorem isLeftInvertible_subsingleton [Subsingleton X] (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible := by
  refine (isLeftInvertible_iff S).mpr ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun t _ x ↦ ?_⟩
  rw [Subsingleton.elim x 0, norm_zero, mul_zero, Subsingleton.elim (S.realOperator t 0) 0,
    norm_zero]

end DefinitionAndBasic

/-! ### Section 2: Xu–Shang single-time and exponential lower-bound characterizations -/

section XuShang

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma isLeftInvertible_exists_exp_lower_bound_of_pos
    {S : StronglyContinuousSemigroup X}
    (h : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x : X, m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖) :
    ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x : X, c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖ := by
  obtain ⟨t₀, ht₀, m₀, hm₀, hm₀_bound⟩ := h
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set ω_pos : ℝ := max ω 0
  set K : ℝ := M * Real.exp (ω_pos * t₀)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hK_pos : 0 < K := mul_pos hM_pos (Real.exp_pos _)
  set m₁ : ℝ := min m₀ (1 / 2)
  have hm₁_pos : 0 < m₁ := lt_min hm₀ (by norm_num)
  have hm₁_le : m₁ ≤ 1 / 2 := min_le_right _ _
  have hm₁_lt_one : m₁ < 1 := hm₁_le.trans_lt (by norm_num)
  have hm₁_step : ∀ y : X, m₁ * ‖y‖ ≤ ‖S.realOperator t₀ y‖ := fun y ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg y)).trans (hm₀_bound y)
  have hm₁_pow : ∀ (n : ℕ) (x : X),
      m₁ ^ n * ‖x‖ ≤ ‖S.realOperator ((n : ℝ) * t₀) x‖ := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [pow_zero, one_mul, Nat.cast_zero, zero_mul, realOperator_zero,
        ContinuousLinearMap.id_apply]
    | succ n ih =>
      intro x
      have hn_coe : ((n + 1 : ℕ) : ℝ) * t₀ = t₀ + (n : ℝ) * t₀ := by push_cast; ring
      rw [hn_coe, S.realOperator_add_apply t₀ ((n : ℝ) * t₀) ht₀.le (by positivity)]
      calc m₁ ^ (n + 1) * ‖x‖
          = m₁ * (m₁ ^ n * ‖x‖) := by rw [pow_succ']; ring
        _ ≤ m₁ * ‖S.realOperator ((n : ℝ) * t₀) x‖ :=
            mul_le_mul_of_nonneg_left (ih x) hm₁_pos.le
        _ ≤ ‖S.realOperator t₀ (S.realOperator ((n : ℝ) * t₀) x)‖ := hm₁_step _
  set α : ℝ := -Real.log m₁ / t₀
  have hlog_neg : Real.log m₁ < 0 := Real.log_neg hm₁_pos hm₁_lt_one
  have hα_pos : 0 < α := div_pos (neg_pos.mpr hlog_neg) ht₀
  set c : ℝ := m₁ / K
  have hc_pos : 0 < c := div_pos hm₁_pos hK_pos
  refine ⟨α, hα_pos, c, hc_pos, fun t ht x ↦ ?_⟩
  set n : ℕ := ⌊t / t₀⌋₊ + 1
  set r : ℝ := (n : ℝ) * t₀ - t
  have hr_nn : 0 ≤ r := by
    have hlt : t / t₀ < (n : ℝ) := by
      simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / t₀)
    have hmul : t < (n : ℝ) * t₀ := (div_lt_iff₀ ht₀).mp hlt
    dsimp only [r]
    linarith
  have hr_le : r ≤ t₀ := by
    have hle : (⌊t / t₀⌋₊ : ℝ) ≤ t / t₀ := Nat.floor_le (div_nonneg ht ht₀.le)
    have hmul : (⌊t / t₀⌋₊ : ℝ) * t₀ ≤ t := (le_div_iff₀ ht₀).mp hle
    have hcast : (n : ℝ) * t₀ = (⌊t / t₀⌋₊ : ℝ) * t₀ + t₀ := by
      simp only [n, Nat.cast_add, Nat.cast_one]; ring
    dsimp only [r]
    linarith
  have hr_bound : ‖S.realOperator r‖ ≤ K :=
    hb.norm_le_mul_exp_max_zero_mul_of_le hr_nn hr_le
  have hcomp : S.realOperator ((n : ℝ) * t₀) x = S.realOperator r (S.realOperator t x) := by
    rw [← S.realOperator_add_apply r t hr_nn ht, show r + t = (n : ℝ) * t₀ by dsimp only [r]; ring]
  have hnorm_nt₀ : ‖S.realOperator ((n : ℝ) * t₀) x‖ ≤ K * ‖S.realOperator t x‖ := by
    rw [hcomp]
    exact ((S.realOperator r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hr_bound (norm_nonneg _))
  have hn_le_add : (n : ℝ) ≤ t / t₀ + 1 := by
    have hle : (⌊t / t₀⌋₊ : ℝ) ≤ t / t₀ := Nat.floor_le (div_nonneg ht ht₀.le)
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith
  have hpow_ge : m₁ * Real.exp (-α * t) ≤ m₁ ^ n := by
    have h1 : m₁ ^ n = Real.exp ((n : ℝ) * Real.log m₁) := by
      rw [Real.exp_natCast_mul, Real.exp_log hm₁_pos]
    have h2 : m₁ * Real.exp (-α * t) = Real.exp (Real.log m₁ - α * t) := by
      rw [Real.exp_sub, Real.exp_log hm₁_pos, neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    rw [h1, h2]
    refine Real.exp_le_exp.mpr ?_
    have hmul : (n : ℝ) * (-Real.log m₁) ≤ (t / t₀ + 1) * (-Real.log m₁) :=
      mul_le_mul_of_nonneg_right hn_le_add (neg_pos.mpr hlog_neg).le
    have hrew : (t / t₀ + 1) * (-Real.log m₁) = α * t - Real.log m₁ := by
      dsimp only [α]
      field_simp [ht₀.ne']
      ring
    linarith
  have hK_mul : m₁ * Real.exp (-α * t) * ‖x‖ ≤ K * ‖S.realOperator t x‖ := calc
    m₁ * Real.exp (-α * t) * ‖x‖
        ≤ m₁ ^ n * ‖x‖ := mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg x)
    _ ≤ ‖S.realOperator ((n : ℝ) * t₀) x‖ := hm₁_pow n x
    _ ≤ K * ‖S.realOperator t x‖ := hnorm_nt₀
  rw [show c * Real.exp (-α * t) * ‖x‖ = (m₁ * Real.exp (-α * t) * ‖x‖) / K by
    dsimp only [c]; ring]
  exact (div_le_iff₀' hK_pos).mpr hK_mul

/-- **Xu–Shang single-time characterization**: on a real Banach space, a `C₀`-semigroup `S` is
left-invertible if and only if there exists a positive time `t₀ > 0` at which `S.realOperator t₀`
is bounded below (`m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖` with `m₀ > 0`). -/
theorem isLeftInvertible_iff_exists_pos_lower_bound (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible ↔
      ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x : X, m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖ := by
  constructor
  · intro hli
    obtain ⟨m, hm_pos, hm_bound⟩ := (isLeftInvertible_iff S).mp hli
    exact ⟨1, zero_lt_one, m 1, hm_pos 1 zero_le_one, hm_bound 1 zero_le_one⟩
  · intro h
    obtain ⟨α, _, c, hc, hbound⟩ := isLeftInvertible_exists_exp_lower_bound_of_pos h
    exact (isLeftInvertible_iff S).mpr
      ⟨fun t ↦ c * Real.exp (-α * t), fun t _ ↦ mul_pos hc (Real.exp_pos _), hbound⟩

/-- **Xu–Shang exponential lower-bound characterization**: on a real Banach space, a `C₀`-semigroup
`S` is left-invertible if and only if there exist `α > 0` and `c > 0` such that
`c * exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖` for all `t ≥ 0` and `x ∈ X`. -/
theorem isLeftInvertible_iff_exists_exp_lower_bound (S : StronglyContinuousSemigroup X) :
    S.IsLeftInvertible ↔
      ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : X, c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖ := by
  constructor
  · intro hli
    exact isLeftInvertible_exists_exp_lower_bound_of_pos
      ((isLeftInvertible_iff_exists_pos_lower_bound S).mp hli)
  · rintro ⟨α, _, c, hc, hbound⟩
    exact (isLeftInvertible_iff S).mpr
      ⟨fun t ↦ c * Real.exp (-α * t), fun t _ ↦ mul_pos hc (Real.exp_pos _), hbound⟩

/-- Three-way Xu–Shang equivalence for left-invertible `C₀`-semigroups on a real Banach space:
(1) `S.IsLeftInvertible`;
(2) `∃ t₀ > 0, ∃ m₀ > 0, ∀ x, m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖`;
(3) `∃ α > 0, ∃ c > 0, ∀ t ≥ 0, ∀ x, c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖`. -/
theorem isLeftInvertible_tfae (S : StronglyContinuousSemigroup X) :
    List.TFAE
      [ S.IsLeftInvertible,
        ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ x : X, m₀ * ‖x‖ ≤ ‖S.realOperator t₀ x‖,
        ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧
          ∀ t : ℝ, 0 ≤ t → ∀ x : X, c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖ ] := by
  tfae_have 1 ↔ 2 := S.isLeftInvertible_iff_exists_pos_lower_bound
  tfae_have 1 ↔ 3 := S.isLeftInvertible_iff_exists_exp_lower_bound
  tfae_finish

end XuShang

/-! ### Section 3: Functorial invariance (without completeness) -/

section FunctorialInvariance

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma isLeftInvertible_similar_imp
    (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) (hli : S.IsLeftInvertible) :
    (S.similar e).IsLeftInvertible := by
  rcases subsingleton_or_nontrivial Y with hY | hY
  · exact (S.similar e).isLeftInvertible_subsingleton
  · have he_pos : 0 < ‖(e : X →L[ℝ] Y)‖ := by
      by_contra hle
      have h0 : ‖(e : X →L[ℝ] Y)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [ContinuousLinearMap.opNorm_zero_iff] at h0
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      have hex : (e : X →L[ℝ] Y) (e.symm y) = 0 := by simpa using congr($h0 (e.symm y))
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hex
      exact hy hex
    have he_symm_pos : 0 < ‖(e.symm : Y →L[ℝ] X)‖ := by
      by_contra hle
      have h0 : ‖(e.symm : Y →L[ℝ] X)‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
      rw [ContinuousLinearMap.opNorm_zero_iff] at h0
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      have hey : (e.symm : Y →L[ℝ] X) y = 0 := by simpa using congr($h0 y)
      exact hy (e.symm.injective (hey.trans (ContinuousLinearEquiv.map_zero e.symm).symm))
    obtain ⟨m, hm_pos, hm_bound⟩ := (isLeftInvertible_iff S).mp hli
    set C : ℝ := ‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖
    have hC_pos : 0 < C := mul_pos he_pos he_symm_pos
    refine (isLeftInvertible_iff (S.similar e)).mpr
      ⟨fun t ↦ m t / C, fun t ht ↦ div_pos (hm_pos t ht) hC_pos, fun t ht y ↦ ?_⟩
    have h1 : ‖y‖ ≤ ‖(e : X →L[ℝ] Y)‖ * ‖e.symm y‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
        (e : X →L[ℝ] Y).le_opNorm (e.symm y)
    have h2 : ‖S.realOperator t (e.symm y)‖ ≤
        ‖(e.symm : Y →L[ℝ] X)‖ * ‖e (S.realOperator t (e.symm y))‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
        (e.symm : Y →L[ℝ] X).le_opNorm (e (S.realOperator t (e.symm y)))
    have h3 : m t * ‖y‖ ≤ C * ‖(S.similar e).realOperator t y‖ := calc
      m t * ‖y‖ ≤ m t * (‖(e : X →L[ℝ] Y)‖ * ‖e.symm y‖) :=
          mul_le_mul_of_nonneg_left h1 (hm_pos t ht).le
      _ = ‖(e : X →L[ℝ] Y)‖ * (m t * ‖e.symm y‖) := by ring
      _ ≤ ‖(e : X →L[ℝ] Y)‖ * ‖S.realOperator t (e.symm y)‖ :=
          mul_le_mul_of_nonneg_left (hm_bound t ht (e.symm y)) (norm_nonneg _)
      _ ≤ ‖(e : X →L[ℝ] Y)‖ * (‖(e.symm : Y →L[ℝ] X)‖ * ‖e (S.realOperator t (e.symm y))‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = C * ‖(S.similar e).realOperator t y‖ := by
          rw [similar_realOperator_apply]; ring
    rw [div_mul_eq_mul_div, div_le_iff₀' hC_pos]
    exact h3

/-- Topological similarity preserves left-invertibility of `C₀`-semigroups without requiring
completeness of the underlying normed spaces. -/
theorem isLeftInvertible_similar (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) :
    (S.similar e).IsLeftInvertible ↔ S.IsLeftInvertible := by
  refine ⟨fun h ↦ ?_, isLeftInvertible_similar_imp S e⟩
  have hsymm : (S.similar e).similar e.symm = S := by
    ext t x
    simp
  simpa only [hsymm] using isLeftInvertible_similar_imp (S.similar e) e.symm h

private lemma isLeftInvertible_expShift_imp
    (S : StronglyContinuousSemigroup X) (ω : ℝ) (hli : S.IsLeftInvertible) :
    (S.expShift ω).IsLeftInvertible := by
  obtain ⟨m, hm_pos, hm_bound⟩ := (isLeftInvertible_iff S).mp hli
  refine (isLeftInvertible_iff (S.expShift ω)).mpr
    ⟨fun t ↦ Real.exp (-(ω * t)) * m t, fun t ht ↦ mul_pos (Real.exp_pos _) (hm_pos t ht),
      fun t ht x ↦ ?_⟩
  rw [S.expShift_realOperator_apply_of_nonneg ω t ht x, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm_bound t ht x) (Real.exp_pos _).le

/-- Exponential shifting preserves left-invertibility of `C₀`-semigroups without requiring
completeness of the underlying normed space. -/
theorem isLeftInvertible_expShift (S : StronglyContinuousSemigroup X) (ω : ℝ) :
    (S.expShift ω).IsLeftInvertible ↔ S.IsLeftInvertible := by
  refine ⟨fun h ↦ ?_, isLeftInvertible_expShift_imp S ω⟩
  have hback := isLeftInvertible_expShift_imp (S.expShift ω) (-ω) h
  simpa only [expShift_expShift, add_neg_cancel, expShift_zero] using hback

/-- Componentwise complexification preserves left-invertibility of `C₀`-semigroups without
requiring completeness of the underlying normed space. -/
theorem isLeftInvertible_complexify (S : StronglyContinuousSemigroup X) :
    S.complexify.IsLeftInvertible ↔ S.IsLeftInvertible := by
  constructor
  · intro hli
    obtain ⟨m, hm_pos, hm_bound⟩ := (isLeftInvertible_iff S.complexify).mp hli
    refine (isLeftInvertible_iff S).mpr ⟨m, hm_pos, fun t ht x ↦ ?_⟩
    have hof := hm_bound t ht (TauCeti.Complexification.ofReal x)
    rw [TauCeti.Complexification.norm_ofReal, ← Real.coe_toNNReal t ht,
      realOperator_coe, complexify_apply_ofReal, TauCeti.Complexification.norm_ofReal,
      ← realOperator_coe, Real.coe_toNNReal t ht] at hof
    exact hof
  · intro hli
    obtain ⟨m, hm_pos, hm_bound⟩ := (isLeftInvertible_iff S).mp hli
    refine (isLeftInvertible_iff S.complexify).mpr
      ⟨fun t ↦ m t / 2, fun t ht ↦ div_pos (hm_pos t ht) two_pos, fun t ht z ↦ ?_⟩
    have hre : m t * ‖z.re‖ ≤ ‖(S.complexify.realOperator t z).re‖ := by
      have h1 := hm_bound t ht z.re
      rw [← Real.coe_toNNReal t ht, realOperator_coe, ← complexify_apply_re,
        ← realOperator_coe, Real.coe_toNNReal t ht] at h1
      exact h1
    have him : m t * ‖z.im‖ ≤ ‖(S.complexify.realOperator t z).im‖ := by
      have h1 := hm_bound t ht z.im
      rw [← Real.coe_toNNReal t ht, realOperator_coe, ← complexify_apply_im,
        ← realOperator_coe, Real.coe_toNNReal t ht] at h1
      exact h1
    have hsum : m t * ‖z‖ ≤ 2 * ‖S.complexify.realOperator t z‖ := calc
      m t * ‖z‖ ≤ m t * (‖z.re‖ + ‖z.im‖) :=
          mul_le_mul_of_nonneg_left (TauCeti.Complexification.norm_le_norm_re_add_norm_im z)
            (hm_pos t ht).le
      _ = m t * ‖z.re‖ + m t * ‖z.im‖ := mul_add _ _ _
      _ ≤ ‖(S.complexify.realOperator t z).re‖ + ‖(S.complexify.realOperator t z).im‖ :=
          add_le_add hre him
      _ ≤ ‖S.complexify.realOperator t z‖ + ‖S.complexify.realOperator t z‖ :=
          add_le_add (TauCeti.Complexification.norm_re_le _)
            (TauCeti.Complexification.norm_im_le _)
      _ = 2 * ‖S.complexify.realOperator t z‖ := (two_mul _).symm
    rw [div_mul_eq_mul_div, div_le_iff₀' two_pos]
    exact hsum

end FunctorialInvariance

/-! ### Section 4: `L²` observability characterization under uniform exponential stability -/

section L2Observability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrableOn_Ioi_norm_sq_of_hasGrowthBound
    {S : StronglyContinuousSemigroup X} {ε M : ℝ} (hε : 0 < ε)
    (hb : S.HasGrowthBound (-ε) M) (x : X) :
    IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((S.continuous_realOperator_apply x).norm.pow 2).aestronglyMeasurable
  have hdom : IntegrableOn (fun t : ℝ ↦ (M * ‖x‖) ^ 2 * Real.exp ((-2 * ε) * t))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul ((M * ‖x‖) ^ 2)
  refine hdom.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
  have ht0 : (0 : ℝ) ≤ t := (Set.mem_Ioi.mp ht).le
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm : ‖S.realOperator t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ :=
    ((S.realOperator t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb.bound t ht0)
      (norm_nonneg x))
  have hexp : Real.exp (-ε * t) ^ 2 = Real.exp ((-2 * ε) * t) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  calc ‖S.realOperator t x‖ ^ 2
      ≤ (M * Real.exp (-ε * t) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (M * ‖x‖) ^ 2 * Real.exp (-ε * t) ^ 2 := by ring
    _ = (M * ‖x‖) ^ 2 * Real.exp ((-2 * ε) * t) := by rw [hexp]

private lemma setIntegral_Ioi_norm_sq_le_of_hasGrowthBound
    {S : StronglyContinuousSemigroup X} {ε M : ℝ} (hε : 0 < ε)
    (hb : S.HasGrowthBound (-ε) M) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ (M ^ 2 / (2 * ε)) * ‖x‖ ^ 2 := by
  have hint := integrableOn_Ioi_norm_sq_of_hasGrowthBound hε hb x
  have hdom : IntegrableOn (fun t : ℝ ↦ (M * ‖x‖) ^ 2 * Real.exp ((-2 * ε) * t))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul ((M * ‖x‖) ^ 2)
  have hle : ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤
      ∫ t in Set.Ioi (0 : ℝ), (M * ‖x‖) ^ 2 * Real.exp ((-2 * ε) * t) := by
    refine setIntegral_mono_on hint hdom measurableSet_Ioi fun t ht ↦ ?_
    have hnorm : ‖S.realOperator t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ :=
      ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb.bound t (Set.mem_Ioi.mp ht).le) (norm_nonneg x))
    have hexp : Real.exp (-ε * t) ^ 2 = Real.exp ((-2 * ε) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc ‖S.realOperator t x‖ ^ 2
        ≤ (M * Real.exp (-ε * t) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (M * ‖x‖) ^ 2 * Real.exp (-ε * t) ^ 2 := by ring
      _ = (M * ‖x‖) ^ 2 * Real.exp ((-2 * ε) * t) := by rw [hexp]
  have heval : ∫ t in Set.Ioi (0 : ℝ), (M * ‖x‖) ^ 2 * Real.exp ((-2 * ε) * t) =
      (M ^ 2 / (2 * ε)) * ‖x‖ ^ 2 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -2 * ε) (by linarith) 0, mul_zero,
      Real.exp_zero]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp [hε0]
  exact hle.trans_eq heval

omit [CompleteSpace X] in
private lemma setIntegral_Ioi_shift_norm_sq
    {S : StronglyContinuousSemigroup X} {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x : X) :
    ∫ t in Set.Ioi t₀, ‖S.realOperator t x‖ ^ 2 =
      ∫ s in Set.Ioi (0 : ℝ), ‖S.realOperator s (S.realOperator t₀ x)‖ ^ 2 := by
  have hshift : ∫ s in Set.Ioi (0 : ℝ), ‖S.realOperator (s + t₀) x‖ ^ 2 =
      ∫ t in Set.Ioi t₀, ‖S.realOperator t x‖ ^ 2 := by
    simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    have key : ∀ t : ℝ,
        Set.indicator (Set.Ioi (0 : ℝ)) (fun s ↦ ‖S.realOperator (s + t₀) x‖ ^ 2) t =
          Set.indicator (Set.Ioi t₀) (fun u ↦ ‖S.realOperator u x‖ ^ 2) (t + t₀) := by
      intro t
      simp only [Set.indicator, Set.mem_Ioi]
      split_ifs with h1 h2 h2 <;> [rfl; linarith; linarith; rfl]
    simp_rw [key]
    exact MeasureTheory.integral_add_right_eq_self _ t₀
  rw [← hshift]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [S.realOperator_add_apply s t₀ (Set.mem_Ioi.mp hs).le ht₀ x]

/-- **Forward `L²` observability**: every uniformly exponentially stable, left-invertible
`C₀`-semigroup on a real Banach space satisfies a uniform `L²(0, ∞)` orbit lower bound
`δ * ‖x‖² ≤ ∫ t in Set.Ioi 0, ‖S.realOperator t x‖²` with `δ > 0`. -/
theorem IsLeftInvertible.exists_setIntegral_Ioi_norm_sq_ge
    {S : StronglyContinuousSemigroup X} (hli : S.IsLeftInvertible)
    (hstab : S.IsUniformlyExponentiallyStable) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, δ * ‖x‖ ^ 2 ≤ ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp hstab
  obtain ⟨α, hα, c, hc, hexp⟩ := S.isLeftInvertible_iff_exists_exp_lower_bound.mp hli
  refine ⟨c ^ 2 / (2 * α), div_pos (sq_pos_of_pos hc) (mul_pos two_pos hα), fun x ↦ ?_⟩
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -2 * α) (by linarith) 0).const_mul (c ^ 2 * ‖x‖ ^ 2)
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_norm_sq_of_hasGrowthBound hε hb x
  have hle : ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t ht ↦ ?_
    have hpt : c * Real.exp (-α * t) * ‖x‖ ≤ ‖S.realOperator t x‖ :=
      hexp t (Set.mem_Ioi.mp ht).le x
    have hsq := pow_le_pow_left₀ (by positivity) hpt 2
    have hexp2 : Real.exp (-α * t) ^ 2 = Real.exp ((-2 * α) * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    calc (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t)
        = (c * Real.exp (-α * t) * ‖x‖) ^ 2 := by rw [← hexp2]; ring
      _ ≤ ‖S.realOperator t x‖ ^ 2 := hsq
  have heval : ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * ‖x‖ ^ 2) * Real.exp ((-2 * α) * t) =
      (c ^ 2 / (2 * α)) * ‖x‖ ^ 2 := by
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -2 * α) (by linarith) 0, mul_zero,
      Real.exp_zero]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp [hα0]
  exact heval.symm.trans_le hle

/-- **Converse `L²` observability**: on a real Banach space, if a uniformly exponentially stable
`C₀`-semigroup `S` satisfies a uniform `L²(0, ∞)` orbit lower bound
`δ * ‖x‖² ≤ ∫ t in Set.Ioi 0, ‖S.realOperator t x‖²` with `δ > 0`, then `S` is left-invertible. -/
theorem isLeftInvertible_of_setIntegral_Ioi_norm_sq_ge
    {S : StronglyContinuousSemigroup X} (hstab : S.IsUniformlyExponentiallyStable)
    {δ : ℝ} (hδ : 0 < δ)
    (hobs : ∀ x : X, δ * ‖x‖ ^ 2 ≤ ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2) :
    S.IsLeftInvertible := by
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp hstab
  have hM_ge : 1 ≤ M := hb.one_le
  set t₀ : ℝ := δ / (2 * M ^ 2)
  have ht₀ : 0 < t₀ := div_pos hδ (by positivity)
  set C : ℝ := M ^ 2 / (2 * ε)
  have hC_pos : 0 < C := div_pos (by positivity) (by positivity)
  refine (S.isLeftInvertible_iff_exists_pos_lower_bound).mpr
    ⟨t₀, ht₀, Real.sqrt (δ / (2 * C)), Real.sqrt_pos.mpr (div_pos hδ (by positivity)), fun x ↦ ?_⟩
  have hint : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_norm_sq_of_hasGrowthBound hε hb x
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 =
      (∫ t in Set.Ioc (0 : ℝ) t₀, ‖S.realOperator t x‖ ^ 2) +
        (∫ t in Set.Ioi t₀, ‖S.realOperator t x‖ ^ 2) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ht₀.le)),
      Set.Ioc_union_Ioi_eq_Ioi ht₀.le]
  have hshort : ∫ t in Set.Ioc (0 : ℝ) t₀, ‖S.realOperator t x‖ ^ 2 ≤ (δ / 2) * ‖x‖ ^ 2 := by
    have hIoc_int : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioc (0 : ℝ) t₀) :=
      hint.mono_set Set.Ioc_subset_Ioi_self
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ M ^ 2 * ‖x‖ ^ 2) (Set.Ioc (0 : ℝ) t₀) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono : ∫ t in Set.Ioc (0 : ℝ) t₀, ‖S.realOperator t x‖ ^ 2 ≤
        ∫ _t in Set.Ioc (0 : ℝ) t₀, M ^ 2 * ‖x‖ ^ 2 := by
      refine setIntegral_mono_on hIoc_int hconst_int measurableSet_Ioc fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := ht.1.le
      have hexp_le : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hnorm : ‖S.realOperator t x‖ ≤ M * ‖x‖ := calc
        ‖S.realOperator t x‖ ≤ ‖S.realOperator t‖ * ‖x‖ := (S.realOperator t).le_opNorm x
        _ ≤ (M * Real.exp (-ε * t)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (hb.bound t ht_nn) (norm_nonneg x)
        _ ≤ (M * 1) * ‖x‖ := by gcongr
        _ = M * ‖x‖ := by ring
      calc ‖S.realOperator t x‖ ^ 2
          ≤ (M * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = M ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
    have hval : ∫ _t in Set.Ioc (0 : ℝ) t₀, M ^ 2 * ‖x‖ ^ 2 = (δ / 2) * ‖x‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₀.le, sub_zero]
      have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM_ge).ne'
      dsimp only [t₀]
      field_simp [hM0]
    exact hmono.trans_eq hval
  have htail : ∫ t in Set.Ioi t₀, ‖S.realOperator t x‖ ^ 2 ≤
      C * ‖S.realOperator t₀ x‖ ^ 2 := by
    rw [setIntegral_Ioi_shift_norm_sq ht₀.le x]
    exact setIntegral_Ioi_norm_sq_le_of_hasGrowthBound hε hb (S.realOperator t₀ x)
  have hobs_x := hobs x
  have htail_lb : (δ / 2) * ‖x‖ ^ 2 ≤ C * ‖S.realOperator t₀ x‖ ^ 2 := by linarith
  have hsq : (Real.sqrt (δ / (2 * C)) * ‖x‖) ^ 2 ≤ ‖S.realOperator t₀ x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hδ (by positivity)).le]
    have hdiv : (δ / (2 * C)) * ‖x‖ ^ 2 ≤ ‖S.realOperator t₀ x‖ ^ 2 := by
      rw [show (δ / (2 * C)) * ‖x‖ ^ 2 = ((δ / 2) * ‖x‖ ^ 2) / C by ring]
      exact (div_le_iff₀' hC_pos).mpr htail_lb
    exact hdiv
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- **`L²` observability characterization**: for a uniformly exponentially stable `C₀`-semigroup `S`
on a real Banach space, `S` is left-invertible if and only if there exists `δ > 0` such that
`δ * ‖x‖² ≤ ∫ t in Set.Ioi 0, ‖S.realOperator t x‖²` for every `x ∈ X`. -/
theorem isLeftInvertible_iff_exists_setIntegral_Ioi_norm_sq_ge
    {S : StronglyContinuousSemigroup X} (hstab : S.IsUniformlyExponentiallyStable) :
    S.IsLeftInvertible ↔
      ∃ δ : ℝ, 0 < δ ∧
        ∀ x : X, δ * ‖x‖ ^ 2 ≤ ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 :=
  ⟨fun hli ↦ hli.exists_setIntegral_Ioi_norm_sq_ge hstab,
    fun ⟨_, hδ, hobs⟩ ↦ isLeftInvertible_of_setIntegral_Ioi_norm_sq_ge hstab hδ hobs⟩

end L2Observability

end StronglyContinuousSemigroup

/-! ### Section 5: Infinite-dimensional separation witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` -/

section Witnesses

/-- Positive infinite-dimensional witness: on real `ℓ²(ℕ)`, the multiplication semigroup with
constant multiplier `m n = 1` (`S(t) x = e^{-t} x`) is both uniformly exponentially stable and
left-invertible. -/
theorem lpMultiplication_const_one_isStable_and_isLeftInvertible :
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
      (fun _ ↦ 1) 1 (fun _ ↦ le_rfl)
    S.IsUniformlyExponentiallyStable ∧ S.IsLeftInvertible := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
    (fun _ ↦ 1) 1 (fun _ ↦ le_rfl)
  refine ⟨?_, ?_⟩
  · refine (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S).mpr
      ⟨1, zero_lt_one, 1, ?_⟩
    exact StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound (ι := ℕ) (p := 2)
      (by norm_num) _ 1 (fun _ ↦ le_rfl)
  · refine (StronglyContinuousSemigroup.isLeftInvertible_iff_exists_exp_lower_bound S).mpr
      ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht x ↦ ?_⟩
    have hsmul : S.realOperator t x = Real.exp (-t) • x := by
      ext n
      rw [← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
        StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply (ι := ℕ) (p := 2)
          (by norm_num) _ 1 (fun _ ↦ le_rfl) t.toNNReal x n,
        Real.coe_toNNReal t ht, mul_one, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, neg_one_mul]

/-- Negative separation witness on real `ℓ²(ℕ)`: the multiplication semigroup with unbounded
multiplier `m n = n + 1` (`(S(t) x)_n = e^{-(n + 1) t} x_n`) is uniformly exponentially stable and
has `S.realOperator t` injective for every `t ≥ 0`, yet is **not** left-invertible. -/
theorem lpMultiplication_nat_add_one_stable_injective_not_isLeftInvertible :
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
      (fun n : ℕ ↦ (n : ℝ) + 1) 1 (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    S.IsUniformlyExponentiallyStable ∧
      (∀ t : ℝ, 0 ≤ t → Function.Injective (S.realOperator t)) ∧
      ¬ S.IsLeftInvertible := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let hm : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  let S := StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2) (by norm_num)
    (fun n : ℕ ↦ (n : ℝ) + 1) 1 hm
  refine ⟨?_, ?_, ?_⟩
  · refine (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S).mpr
      ⟨1, zero_lt_one, 1, ?_⟩
    exact StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound (ι := ℕ) (p := 2)
      (by norm_num) _ 1 hm
  · intro t ht
    refine (injective_iff_map_eq_zero (S.realOperator t)).mpr fun x hx ↦ ?_
    ext n
    have hn := congrArg (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y n) hx
    rw [← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
      StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply (ι := ℕ) (p := 2)
        (by norm_num) _ 1 hm t.toNNReal x n,
      Real.coe_toNNReal t ht, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero] at hn
    exact hn.resolve_left (Real.exp_pos _).ne'
  · intro hli
    obtain ⟨t₀, ht₀, m₀, hm₀, hm₀_bound⟩ :=
      (StronglyContinuousSemigroup.isLeftInvertible_iff_exists_pos_lower_bound S).mp hli
    obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log m₀ / t₀)
    let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single (2 : ℝ≥0∞) n 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hSe_eq : S.realOperator t₀ e =
        Real.exp (-(t₀ * ((n : ℝ) + 1))) • e := by
      ext k
      rw [← Real.coe_toNNReal t₀ ht₀.le, StronglyContinuousSemigroup.realOperator_coe,
        StronglyContinuousSemigroup.ofLpMultiplication_apply_apply_apply (ι := ℕ) (p := 2)
          (by norm_num) _ 1 hm t₀.toNNReal e k,
        Real.coe_toNNReal t₀ ht₀.le, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k = n
      · subst hkn
        simp [e, lp.single_apply]
      · simp [e, lp.single_apply, hkn]
    have hbound := hm₀_bound e
    rw [he_norm, mul_one, hSe_eq, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
    have hmul : -Real.log m₀ < (n : ℝ) * t₀ := (div_lt_iff₀ ht₀).mp hn
    have hlog_lt : -(t₀ * ((n : ℝ) + 1)) < Real.log m₀ := by
      have hmul' : -Real.log m₀ < t₀ * ((n : ℝ) + 1) := by
        calc -Real.log m₀ < (n : ℝ) * t₀ := hmul
          _ = t₀ * (n : ℝ) := mul_comm _ _
          _ < t₀ * (n : ℝ) + t₀ := lt_add_of_pos_right _ ht₀
          _ = t₀ * ((n : ℝ) + 1) := by ring
      exact neg_lt.mp hmul'
    have hexp_lt : Real.exp (-(t₀ * ((n : ℝ) + 1))) < m₀ := by
      calc Real.exp (-(t₀ * ((n : ℝ) + 1)))
          < Real.exp (Real.log m₀) := Real.exp_lt_exp.mpr hlog_lt
        _ = m₀ := Real.exp_log hm₀
    exact (not_le_of_gt hexp_lt) hbound

end Witnesses

end TauCeti.Semigroups

end
