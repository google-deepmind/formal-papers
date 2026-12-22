module

public import PaperLib.Analysis.BanachLocalTheory.Kahane

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fractional-Moment Khintchine--Kahane Inequalities and Cotype Criteria

Building on `PaperLib.Analysis.BanachLocalTheory.Kahane`, this module develops Rademacher moment
comparisons in the fractional regime `0 < p < 2` together with `L^p`-Rademacher-moment criteria for
Rademacher type and cotype across the entire positive range `0 < p < ∞`:

1. **Fractional Khintchine and Kahane constants and Littlewood--Hölder moment bootstraps**:
   `NormedSpace.fractionalKhintchineConst` (`3 ^ ((2 - p) / (2 * p))` for `p < 2`, `1` for
   `2 ≤ p`) and `NormedSpace.kahaneFractionalConst` (`3 ^ ((2 - p) / p)` for `p < 2`, `1` for
   `2 ≤ p`), together with finite-expectation `(p, 2, 4)` fourth-moment and `(p, 1, 2)`
   first-moment Hölder bootstrap inequalities.
2. **Vector-valued fractional Kahane--Khintchine inequalities**:
   `R_2(y) ≤ kahaneFractionalConst p * R_p(y)` for every `0 < p` in any real seminormed space via
   Bonami--Gross fourth-moment hypercontractivity, two-sided vector bounds across all `0 < p`, and
   the sharp Latała--Oleszkiewicz fractional bound `R_2(y) ≤ 2 ^ ((2 - p) / (2 * p)) * R_p(y)` for
   `0 < p ≤ 1`.
3. **Scalar fractional Khintchine inequalities over `ℝ` and `ℂ` (`[RCLike 𝕜]`)**:
   the unified real and complex fourth-moment bound `𝔼_ε ‖∑ i, ε_i a_i‖^4 ≤ 3 ‖a‖_2^4`, the scalar
   fractional Khintchine inequality `‖a‖_2 ≤ fractionalKhintchineConst p * R_p(a)` across all
   `0 < p`, the sharp `2 ^ ((2 - p) / (2 * p))` bound for `0 < p ≤ 1`, and the explicit `p = 1 / 2`
   real scalar inequalities with constants `2 * √2` and `3 * √3`.
4. **Rademacher cotype and type characterizations via `rademacherMomentKhintchine p` (`0 < p`)**:
   zero-loss cotype transfer for `0 < p ≤ 2` (in particular `p = 1`) in arbitrary seminormed
   additive groups, zero-loss type transfer for `2 ≤ p`, and bidirectional quantitative `L^p`
   characterizations of `TauCeti.HasCotype` and `TauCeti.HasType` in real seminormed spaces.
5. **Exact two-coordinate evaluations and sharpness obstructions**:
   explicit evaluation `R_p(![1, 1]) = 2 ^ ((p - 1) / p)` on `Fin 2 → ℝ` attaining the constant
   `2 ^ ((2 - p) / (2 * p))` on the nose (with `R_{1/2}(![1, 1]) = 1 / 2`), divergence of any valid
   comparison constant as `p → 0⁺`, and failure of any comparison bound at `p = 0`.

## Main declarations

- `NormedSpace.fractionalKhintchineConst`, `NormedSpace.kahaneFractionalConst`,
  `NormedSpace.fractionalKhintchineConst_half`, `NormedSpace.kahaneFractionalConst_half`:
  scalar and vector fractional Khintchine--Kahane constants and special values.
- `NormedSpace.sqrt_expect_sq_le_rpow_mul_expect_rpow_of_fourth_moment`,
  `NormedSpace.sqrt_expect_sq_le_rpow_mul_expect_rpow_of_first_moment`:
  Littlewood--Hölder `(p, 2, 4)` and `(p, 1, 2)` moment-bootstrap lemmas on finite probability
  spaces.
- `NormedSpace.rademacherSecondMoment_le_kahaneFractionalConst_mul_rademacherMoment`,
  `NormedSpace.rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment`,
  `NormedSpace.kahane_fractional_rademacherMoment_bounds`,
  `NormedSpace.rademacherSecondMoment_le_two_rpow_mul_rademacherMoment`,
  `NormedSpace.rademacherSecondMoment_le_fractionalKhintchineConst_mul_of_le_one`:
  vector-valued fractional Kahane--Khintchine inequalities.
- `NormedSpace.expect_norm_sum_units_smul_pow_four_le`,
  `NormedSpace.rademacherMoment_four_le_rpow_mul_norm_toLp_two`,
  `NormedSpace.norm_toLp_two_le_fractionalKhintchineConst_mul_rademacherMoment`,
  `NormedSpace.norm_toLp_two_le_two_rpow_mul_rademacherMoment`,
  `NormedSpace.khintchine_fractional_scalar_bounds`,
  `NormedSpace.sqrt_sum_sq_le_two_mul_sqrt_two_mul_sq_expect_rpow_half`,
  `NormedSpace.sqrt_sum_sq_le_three_mul_sqrt_three_mul_sq_expect_rpow_half`:
  scalar fourth-moment and fractional Khintchine inequalities over `[RCLike 𝕜]` and `ℝ`.
- `NormedSpace.hasCotype_of_rademacherMoment_of_le_two`,
  `NormedSpace.hasCotype_of_rademacherMoment_one`,
  `NormedSpace.norm_toLp_le_rademacherMoment_of_hasCotype`,
  `NormedSpace.hasCotype_of_rademacherMoment_const`,
  `NormedSpace.hasCotype_of_rademacherMoment`,
  `NormedSpace.exists_hasCotype_iff_rademacherMoment`,
  `NormedSpace.hasType_of_rademacherMoment_of_two_le`,
  `NormedSpace.rademacherMoment_le_of_hasType`,
  `NormedSpace.hasType_of_rademacherMoment_const`,
  `NormedSpace.hasType_of_rademacherMoment`,
  `NormedSpace.exists_hasType_iff_rademacherMoment`:
  `L^p`-Rademacher-moment criteria for Rademacher cotype and type.
- `NormedSpace.rademacherMoment_fin_two_ones`, `NormedSpace.rademacherMoment_half_fin_two_ones`,
  `NormedSpace.not_exists_uniform_const_rademacherSecondMoment_le_rademacherMoment`,
  `NormedSpace.not_exists_const_rademacherSecondMoment_le_rademacherMoment_zero`:
  two-coordinate sharpness witnesses and endpoint obstructions.

## References

* Stephen Dilworth, Denka Kutzarova, Mikhail Ostrovskii, Thomas Speckhofer, *Quotients of $L_1$
  by subsequences of the Haar system have cotype 2*, arXiv:2609.31542 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace NormedSpace
open PaperLib.BanachLocalTheory

/-! ### Section 1: Fractional Khintchine and Kahane constants -/

/-- Universal scalar fractional Khintchine constant `κ_sc(p)`: `(3 : ℝ) ^ ((2 - p) / (2 * p))` for
`p < 2` and `1` for `2 ≤ p`. -/
def fractionalKhintchineConst (p : ℝ) : ℝ :=
  if p < 2 then (3 : ℝ) ^ ((2 - p) / (2 * p)) else 1

/-- Defining formula for `fractionalKhintchineConst`. -/
theorem fractionalKhintchineConst_def (p : ℝ) :
    fractionalKhintchineConst p = if p < 2 then (3 : ℝ) ^ ((2 - p) / (2 * p)) else 1 := by
  rfl

/-- Evaluation of `fractionalKhintchineConst` in the fractional regime `p < 2`. -/
@[simp, grind =]
theorem fractionalKhintchineConst_of_lt_two {p : ℝ} (hp : p < 2) :
    fractionalKhintchineConst p = (3 : ℝ) ^ ((2 - p) / (2 * p)) := by
  simp [fractionalKhintchineConst_def, hp]

/-- Evaluation of `fractionalKhintchineConst` for `2 ≤ p`. -/
@[simp, grind =]
theorem fractionalKhintchineConst_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    fractionalKhintchineConst p = 1 := by
  simp [fractionalKhintchineConst_def, not_lt.2 hp]

/-- `fractionalKhintchineConst p` is strictly positive for every `p : ℝ`. -/
theorem fractionalKhintchineConst_pos (p : ℝ) : 0 < fractionalKhintchineConst p := by
  rw [fractionalKhintchineConst_def]
  split_ifs <;> positivity

/-- For every `0 < p`, `1 ≤ fractionalKhintchineConst p`. -/
theorem one_le_fractionalKhintchineConst {p : ℝ} (hp : 0 < p) :
    1 ≤ fractionalKhintchineConst p := by
  rw [fractionalKhintchineConst_def]
  split_ifs with hp2
  · exact Real.one_le_rpow (by norm_num) (div_nonneg (by linarith) (by positivity))
  · exact le_rfl

/-- `fractionalKhintchineConst` is antitone on `(0, ∞)`. -/
theorem fractionalKhintchineConst_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    fractionalKhintchineConst q ≤ fractionalKhintchineConst p := by
  have hq : 0 < q := hp.trans_le hpq
  by_cases hq2 : q < 2
  · have hp2 : p < 2 := hpq.trans_lt hq2
    rw [fractionalKhintchineConst_of_lt_two hq2, fractionalKhintchineConst_of_lt_two hp2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have heq (t : ℝ) (ht : t ≠ 0) : (2 - t) / (2 * t) = t⁻¹ - 1 / 2 := by field_simp [ht]
    rw [heq q hq.ne', heq p hp.ne']
    linarith [inv_anti₀ hp hpq]
  · rw [fractionalKhintchineConst_of_two_le (not_lt.1 hq2)]
    exact one_le_fractionalKhintchineConst hp

/-- `fractionalKhintchineConst` is continuous on `(0, ∞)`. -/
theorem continuousOn_fractionalKhintchineConst :
    ContinuousOn fractionalKhintchineConst (Set.Ioi 0) := by
  have heq : Set.EqOn fractionalKhintchineConst
      (fun p : ℝ ↦ (3 : ℝ) ^ (max 0 ((2 - p) / (2 * p)))) (Set.Ioi 0) := by
    intro p hp
    simp only [Set.mem_Ioi] at hp
    dsimp only
    rw [fractionalKhintchineConst_def]
    split_ifs with hp2
    · rw [max_eq_right (div_nonneg (by linarith) (by positivity))]
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
        Real.rpow_zero]
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.rpow continuousOn_const ?_ fun _ _ ↦ Or.inl (by norm_num)
  exact continuousOn_const.sup ((continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.mul continuousOn_id)
    fun x hx ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.1 hx).ne')

/-- As `p → 2⁻`, `fractionalKhintchineConst p → 1`. -/
theorem tendsto_fractionalKhintchineConst_nhdsLT_two :
    Filter.Tendsto fractionalKhintchineConst (𝓝[<] 2) (𝓝 1) := by
  have hcont := continuousOn_fractionalKhintchineConst.continuousAt
    (Ioi_mem_nhds (by positivity : (0 : ℝ) < 2))
  simpa only [fractionalKhintchineConst_of_two_le le_rfl] using
    hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- At `p = 1`, `fractionalKhintchineConst 1 = √3`. -/
theorem fractionalKhintchineConst_one : fractionalKhintchineConst 1 = √3 := by
  rw [fractionalKhintchineConst_of_lt_two one_lt_two,
    show ((2 : ℝ) - 1) / (2 * 1) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- At `p = 1 / 2`, `fractionalKhintchineConst (1 / 2) = 3 * √3`. -/
theorem fractionalKhintchineConst_half : fractionalKhintchineConst (1 / 2) = 3 * √3 := by
  rw [fractionalKhintchineConst_of_lt_two (by norm_num),
    show ((2 : ℝ) - 1 / 2) / (2 * (1 / 2)) = 1 + 1 / 2 by norm_num,
    Real.rpow_add (by positivity : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Universal vector fractional Kahane constant `κ_vec(p)`: `(3 : ℝ) ^ ((2 - p) / p)` for `p < 2`
and `1` for `2 ≤ p`. -/
def kahaneFractionalConst (p : ℝ) : ℝ :=
  if p < 2 then (3 : ℝ) ^ ((2 - p) / p) else 1

/-- Defining formula for `kahaneFractionalConst`. -/
theorem kahaneFractionalConst_def (p : ℝ) :
    kahaneFractionalConst p = if p < 2 then (3 : ℝ) ^ ((2 - p) / p) else 1 := by
  rfl

/-- Evaluation of `kahaneFractionalConst` in the fractional regime `p < 2`. -/
@[simp, grind =]
theorem kahaneFractionalConst_of_lt_two {p : ℝ} (hp : p < 2) :
    kahaneFractionalConst p = (3 : ℝ) ^ ((2 - p) / p) := by
  simp [kahaneFractionalConst_def, hp]

/-- Evaluation of `kahaneFractionalConst` for `2 ≤ p`. -/
@[simp, grind =]
theorem kahaneFractionalConst_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    kahaneFractionalConst p = 1 := by
  simp [kahaneFractionalConst_def, not_lt.2 hp]

/-- `kahaneFractionalConst p` is strictly positive for every `p : ℝ`. -/
theorem kahaneFractionalConst_pos (p : ℝ) : 0 < kahaneFractionalConst p := by
  rw [kahaneFractionalConst_def]
  split_ifs <;> positivity

/-- For every `p : ℝ`, `kahaneFractionalConst p` equals `fractionalKhintchineConst p ^ 2`. -/
theorem kahaneFractionalConst_eq_sq_fractionalKhintchineConst (p : ℝ) :
    kahaneFractionalConst p = fractionalKhintchineConst p ^ 2 := by
  rw [kahaneFractionalConst_def, fractionalKhintchineConst_def]
  split_ifs with hp2
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3)]
    congr 1
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · push_cast; field_simp [hp0]
  · norm_num

/-- For every `0 < p`, `1 ≤ kahaneFractionalConst p`. -/
theorem one_le_kahaneFractionalConst {p : ℝ} (hp : 0 < p) : 1 ≤ kahaneFractionalConst p := by
  rw [kahaneFractionalConst_eq_sq_fractionalKhintchineConst]
  nlinarith [one_le_fractionalKhintchineConst hp]

/-- For every `0 < p`, `fractionalKhintchineConst p ≤ kahaneFractionalConst p`. -/
theorem fractionalKhintchineConst_le_kahaneFractionalConst {p : ℝ} (hp : 0 < p) :
    fractionalKhintchineConst p ≤ kahaneFractionalConst p := by
  rw [kahaneFractionalConst_eq_sq_fractionalKhintchineConst]
  nlinarith [one_le_fractionalKhintchineConst hp]

/-- `kahaneFractionalConst` is antitone on `(0, ∞)`. -/
theorem kahaneFractionalConst_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    kahaneFractionalConst q ≤ kahaneFractionalConst p := by
  rw [kahaneFractionalConst_eq_sq_fractionalKhintchineConst,
    kahaneFractionalConst_eq_sq_fractionalKhintchineConst]
  exact pow_le_pow_left₀ (fractionalKhintchineConst_pos q).le
    (fractionalKhintchineConst_anti hp hpq) 2

/-- `kahaneFractionalConst` is continuous on `(0, ∞)`. -/
theorem continuousOn_kahaneFractionalConst :
    ContinuousOn kahaneFractionalConst (Set.Ioi 0) :=
  (continuousOn_fractionalKhintchineConst.pow 2).congr fun p _ ↦
    kahaneFractionalConst_eq_sq_fractionalKhintchineConst p

/-- As `p → 2⁻`, `kahaneFractionalConst p → 1`. -/
theorem tendsto_kahaneFractionalConst_nhdsLT_two :
    Filter.Tendsto kahaneFractionalConst (𝓝[<] 2) (𝓝 1) := by
  simpa only [one_pow, ← kahaneFractionalConst_eq_sq_fractionalKhintchineConst] using
    tendsto_fractionalKhintchineConst_nhdsLT_two.pow 2

/-- At `p = 1`, `kahaneFractionalConst 1 = 3`. -/
theorem kahaneFractionalConst_one : kahaneFractionalConst 1 = 3 := by
  rw [kahaneFractionalConst_of_lt_two one_lt_two]
  norm_num

/-- At `p = 1 / 2`, `kahaneFractionalConst (1 / 2) = 27`. -/
theorem kahaneFractionalConst_half : kahaneFractionalConst (1 / 2) = 27 := by
  rw [kahaneFractionalConst_of_lt_two (by norm_num)]
  norm_num

/-! ### Section 2: Littlewood--Hölder moment-bootstrap lemmas -/

private lemma expect_mul_le_rpow_expect_mul_rpow_expect {α : Type*} [Fintype α] [Nonempty α]
    {r r' : ℝ} (hrr' : r.HolderConjugate r') (u v : α → ℝ) (hu : ∀ a, 0 ≤ u a)
    (hv : ∀ a, 0 ≤ v a) :
    (𝔼 a, u a * v a) ≤ (𝔼 a, u a ^ r) ^ (1 / r) * (𝔼 a, v a ^ r') ^ (1 / r') := by
  have hN_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hinv_pos : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := inv_pos.2 hN_pos
  have hsum := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (univ : Finset α)) hrr'
    (fun a _ ↦ hu a) (fun a _ ↦ hv a)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ (Fintype.card α : ℝ),
    div_eq_inv_mul _ (Fintype.card α : ℝ), div_eq_inv_mul _ (Fintype.card α : ℝ),
    Real.mul_rpow hinv_pos.le (sum_nonneg fun a _ ↦ Real.rpow_nonneg (hu a) _),
    Real.mul_rpow hinv_pos.le (sum_nonneg fun a _ ↦ Real.rpow_nonneg (hv a) _),
    mul_mul_mul_comm, ← Real.rpow_add hinv_pos,
    show 1 / r + 1 / r' = 1 by rw [one_div, one_div, hrr'.inv_add_inv_eq_one],
    Real.rpow_one]
  exact mul_le_mul_of_nonneg_left hsum hinv_pos.le

/-- **Littlewood--Hölder `(p, 2, 4)` fourth-moment bootstrap.** On any nonempty finite type `α`
with uniform expectation, if a nonnegative function `W : α → ℝ` satisfies
`𝔼 a, W a ^ 4 ≤ M * (𝔼 a, W a ^ 2) ^ 2` with `M > 0`, then for every `0 < p < 2`,
`√(𝔼 a, W a ^ 2) ≤ M ^ ((2 - p) / (2 * p)) * (𝔼 a, W a ^ p) ^ p⁻¹`. -/
theorem sqrt_expect_sq_le_rpow_mul_expect_rpow_of_fourth_moment
    {α : Type*} [Fintype α] [Nonempty α] {W : α → ℝ} (hW : ∀ a, 0 ≤ W a)
    {M p : ℝ} (hM : 0 < M) (hp0 : 0 < p) (hp2 : p < 2)
    (h4 : (𝔼 a, W a ^ 4) ≤ M * (𝔼 a, W a ^ 2) ^ 2) :
    √(𝔼 a, W a ^ 2) ≤ M ^ ((2 - p) / (2 * p)) * (𝔼 a, W a ^ p) ^ p⁻¹ := by
  set S : ℝ := 𝔼 a, W a ^ 2
  have hS_nn : 0 ≤ S := expect_nonneg fun a _ ↦ sq_nonneg (W a)
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0, Real.sqrt_zero]
    exact mul_nonneg (Real.rpow_nonneg hM.le _)
      (Real.rpow_nonneg (expect_nonneg fun a _ ↦ Real.rpow_nonneg (hW a) _) _)
  · have h4p : 0 < 4 - p := by linarith
    have h2p : 0 < 2 - p := by linarith
    set r : ℝ := (4 - p) / 2
    set r' : ℝ := (4 - p) / (2 - p)
    have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.2
      ⟨by dsimp [r]; linarith, by dsimp [r, r']; field_simp [h4p.ne', h2p.ne']; ring⟩
    set u : α → ℝ := fun a ↦ W a ^ (2 * p / (4 - p))
    set v : α → ℝ := fun a ↦ W a ^ (4 * (2 - p) / (4 - p))
    have huv (a : α) : u a * v a = W a ^ 2 := by
      dsimp [u, v]
      have hexp : 2 * p / (4 - p) + 4 * (2 - p) / (4 - p) = 2 := by field_simp [h4p.ne']; ring
      rw [← Real.rpow_add' (hW a) (by rw [hexp]; norm_num), hexp, Real.rpow_two]
    have hur (a : α) : u a ^ r = W a ^ p := by
      dsimp [u, r]
      rw [← Real.rpow_mul (hW a), show 2 * p / (4 - p) * ((4 - p) / 2) = p by
        field_simp [h4p.ne']]
    have hvr (a : α) : v a ^ r' = W a ^ 4 := by
      dsimp [v, r']
      rw [← Real.rpow_mul (hW a),
        show 4 * (2 - p) / (4 - p) * ((4 - p) / (2 - p)) = (4 : ℕ) by
          push_cast; field_simp [h4p.ne', h2p.ne'],
        Real.rpow_natCast]
    have hhold := expect_mul_le_rpow_expect_mul_rpow_expect hrr' u v
      (fun a ↦ Real.rpow_nonneg (hW a) _) (fun a ↦ Real.rpow_nonneg (hW a) _)
    simp_rw [huv, hur, hvr] at hhold
    have hr_inv : 1 / r = 2 / (4 - p) := by dsimp [r]; field_simp [h4p.ne']
    have hr'_inv : 1 / r' = (2 - p) / (4 - p) := by dsimp [r']; field_simp [h4p.ne', h2p.ne']
    rw [hr_inv, hr'_inv] at hhold
    have h4_rpow : (𝔼 a, W a ^ 4) ^ ((2 - p) / (4 - p)) ≤
        M ^ ((2 - p) / (4 - p)) * S ^ (2 * (2 - p) / (4 - p)) := by
      calc (𝔼 a, W a ^ 4) ^ ((2 - p) / (4 - p))
          ≤ (M * S ^ 2) ^ ((2 - p) / (4 - p)) :=
            Real.rpow_le_rpow (expect_nonneg fun a _ ↦ by positivity) h4 (by positivity)
        _ = M ^ ((2 - p) / (4 - p)) * S ^ (2 * (2 - p) / (4 - p)) := by
            rw [Real.mul_rpow hM.le (sq_nonneg S), ← Real.rpow_two S, ← Real.rpow_mul hS_pos.le,
              mul_div_assoc]
    have hS_split : S = S ^ (p / (4 - p)) * S ^ (2 * (2 - p) / (4 - p)) := by
      rw [← Real.rpow_add hS_pos,
        show p / (4 - p) + 2 * (2 - p) / (4 - p) = 1 by field_simp [h4p.ne']; ring,
        Real.rpow_one]
    have hEp_nn : 0 ≤ 𝔼 a, W a ^ p := expect_nonneg fun a _ ↦ Real.rpow_nonneg (hW a) _
    have hstep : S ^ (p / (4 - p)) ≤
        M ^ ((2 - p) / (4 - p)) * (𝔼 a, W a ^ p) ^ (2 / (4 - p)) := by
      refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hS_pos (2 * (2 - p) / (4 - p)))
      calc S ^ (p / (4 - p)) * S ^ (2 * (2 - p) / (4 - p))
          = S := hS_split.symm
        _ ≤ (𝔼 a, W a ^ p) ^ (2 / (4 - p)) * (𝔼 a, W a ^ 4) ^ ((2 - p) / (4 - p)) := hhold
        _ ≤ (𝔼 a, W a ^ p) ^ (2 / (4 - p)) *
              (M ^ ((2 - p) / (4 - p)) * S ^ (2 * (2 - p) / (4 - p))) :=
            mul_le_mul_of_nonneg_left h4_rpow (Real.rpow_nonneg hEp_nn _)
        _ = (M ^ ((2 - p) / (4 - p)) * (𝔼 a, W a ^ p) ^ (2 / (4 - p))) *
              S ^ (2 * (2 - p) / (4 - p)) := by ring
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hstep
      (by positivity : 0 ≤ (4 - p) / (2 * p))
    rw [← Real.rpow_mul hS_pos.le,
      show p / (4 - p) * ((4 - p) / (2 * p)) = 1 / 2 by field_simp [hp0.ne', h4p.ne'],
      ← Real.sqrt_eq_rpow,
      Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hEp_nn _),
      ← Real.rpow_mul hM.le, ← Real.rpow_mul hEp_nn,
      show (2 - p) / (4 - p) * ((4 - p) / (2 * p)) = (2 - p) / (2 * p) by
        field_simp [hp0.ne', h4p.ne'],
      show 2 / (4 - p) * ((4 - p) / (2 * p)) = p⁻¹ by field_simp [hp0.ne', h4p.ne']] at hpow
    exact hpow

/-- **Littlewood--Hölder `(p, 1, 2)` first-moment bootstrap.** On any nonempty finite type `α`
with uniform expectation, if a nonnegative function `W : α → ℝ` satisfies
`√(𝔼 a, W a ^ 2) ≤ L * 𝔼 a, W a` with `L > 0`, then for every `0 < p ≤ 1`,
`√(𝔼 a, W a ^ 2) ≤ L ^ ((2 - p) / p) * (𝔼 a, W a ^ p) ^ p⁻¹`. -/
theorem sqrt_expect_sq_le_rpow_mul_expect_rpow_of_first_moment
    {α : Type*} [Fintype α] [Nonempty α] {W : α → ℝ} (hW : ∀ a, 0 ≤ W a)
    {L p : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (h1 : √(𝔼 a, W a ^ 2) ≤ L * 𝔼 a, W a) :
    √(𝔼 a, W a ^ 2) ≤ L ^ ((2 - p) / p) * (𝔼 a, W a ^ p) ^ p⁻¹ := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · rw [show ((2 : ℝ) - 1) / 1 = 1 by norm_num, Real.rpow_one, inv_one, Real.rpow_one]
    simpa only [Real.rpow_one] using h1
  · set Q : ℝ := √(𝔼 a, W a ^ 2)
    have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
    rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
    · rw [← hQ0]
      exact mul_nonneg (Real.rpow_nonneg hL.le _)
        (Real.rpow_nonneg (expect_nonneg fun a _ ↦ Real.rpow_nonneg (hW a) _) _)
    · set r : ℝ := 2 - p
      have h2p : 0 < 2 - p := by linarith
      have h1p : 0 < 1 - p := by linarith
      set r' : ℝ := (2 - p) / (1 - p)
      have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.2
        ⟨by dsimp [r]; linarith, by dsimp [r, r']; field_simp [h2p.ne', h1p.ne']; ring⟩
      set u : α → ℝ := fun a ↦ W a ^ (p / (2 - p))
      set v : α → ℝ := fun a ↦ W a ^ (2 * (1 - p) / (2 - p))
      have huv (a : α) : u a * v a = W a := by
        dsimp [u, v]
        have hexp : p / (2 - p) + 2 * (1 - p) / (2 - p) = 1 := by
          field_simp [h2p.ne']; ring
        rw [← Real.rpow_add' (hW a) (by rw [hexp]; norm_num), hexp, Real.rpow_one]
      have hur (a : α) : u a ^ r = W a ^ p := by
        dsimp [u, r]
        rw [← Real.rpow_mul (hW a), div_mul_cancel₀ _ h2p.ne']
      have hvr (a : α) : v a ^ r' = W a ^ 2 := by
        dsimp [v, r']
        rw [← Real.rpow_mul (hW a),
          show 2 * (1 - p) / (2 - p) * ((2 - p) / (1 - p)) = 2 by
            field_simp [h2p.ne', h1p.ne'],
          Real.rpow_two]
      have hhold := expect_mul_le_rpow_expect_mul_rpow_expect hrr' u v
        (fun a ↦ Real.rpow_nonneg (hW a) _) (fun a ↦ Real.rpow_nonneg (hW a) _)
      simp_rw [huv, hur, hvr] at hhold
      have hQ_sq : (𝔼 a, W a ^ 2) = Q ^ 2 :=
        (Real.sq_sqrt (expect_nonneg fun a _ ↦ sq_nonneg (W a))).symm
      have hr'_inv : 1 / r' = (1 - p) / (2 - p) := by
        dsimp [r']; field_simp [h2p.ne', h1p.ne']
      rw [hQ_sq, hr'_inv, ← Real.rpow_two Q, ← Real.rpow_mul hQ_pos.le, ← mul_div_assoc] at hhold
      have hEp_nn : 0 ≤ 𝔼 a, W a ^ p := expect_nonneg fun a _ ↦ Real.rpow_nonneg (hW a) _
      have hQ_split : Q = Q ^ (p / (2 - p)) * Q ^ (2 * (1 - p) / (2 - p)) := by
        rw [← Real.rpow_add hQ_pos,
          show p / (2 - p) + 2 * (1 - p) / (2 - p) = 1 by
            field_simp [h2p.ne']; ring,
          Real.rpow_one]
      have hstep : Q ^ (p / (2 - p)) ≤ L * (𝔼 a, W a ^ p) ^ (1 / (2 - p)) := by
        refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hQ_pos (2 * (1 - p) / (2 - p)))
        calc Q ^ (p / (2 - p)) * Q ^ (2 * (1 - p) / (2 - p))
            = Q := hQ_split.symm
          _ ≤ L * 𝔼 a, W a := h1
          _ ≤ L * ((𝔼 a, W a ^ p) ^ (1 / r) * Q ^ (2 * (1 - p) / (2 - p))) :=
              mul_le_mul_of_nonneg_left hhold hL.le
          _ = (L * (𝔼 a, W a ^ p) ^ (1 / (2 - p))) * Q ^ (2 * (1 - p) / (2 - p)) := by
              dsimp [r]; ring
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hQ_pos.le _) hstep
        (by positivity : 0 ≤ (2 - p) / p)
      rw [← Real.rpow_mul hQ_pos.le,
        show p / (2 - p) * ((2 - p) / p) = 1 by field_simp [hp0.ne', h2p.ne'],
        Real.rpow_one, Real.mul_rpow hL.le (Real.rpow_nonneg hEp_nn _), ← Real.rpow_mul hEp_nn,
        show 1 / (2 - p) * ((2 - p) / p) = p⁻¹ by field_simp [hp0.ne', h2p.ne']] at hpow
      exact hpow

/-! ### Section 3: Vector-valued fractional Kahane--Khintchine inequalities -/

section VectorFractionalKahane

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Vector-valued fractional Kahane--Khintchine inequality.** For every `0 < p` and every finite
family `y : ι → E` in a real seminormed space,
`rademacherSecondMoment y ≤ kahaneFractionalConst p * rademacherMomentKhintchine p y`. -/
theorem rademacherSecondMoment_le_kahaneFractionalConst_mul_rademacherMoment
    {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherSecondMoment y ≤ kahaneFractionalConst p * rademacherMomentKhintchine p y := by
  by_cases hp2 : p < 2
  · rw [kahaneFractionalConst_of_lt_two hp2, rademacherSecondMoment_def,
      rademacherMoment_def_khintchine]
    have h4_mom : (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 4) ≤
        9 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) ^ 2 := by
      have h4 := pow_le_pow_left₀ (rademacherMoment_nonneg_khintchine 4 y)
        (rademacherMoment_four_le y) 4
      have hlhs : rademacherMomentKhintchine 4 y ^ 4 = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 4 := by
        simpa using rademacherMoment_rpow_khintchine (by norm_num : (4 : ℝ) ≠ 0) y
      have hrhs : (√3 * rademacherSecondMoment y) ^ 4 =
          9 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) ^ 2 := by
        rw [mul_pow, show (√3 : ℝ) ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity),
          show rademacherSecondMoment y ^ 4 = (rademacherSecondMoment y ^ 2) ^ 2 by ring,
          rademacherSecondMoment_sq]
        norm_num
      rwa [hlhs, hrhs] at h4
    have hboot := sqrt_expect_sq_le_rpow_mul_expect_rpow_of_fourth_moment
      (W := fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • y i‖) (fun _ ↦ norm_nonneg _)
      (by norm_num : (0 : ℝ) < 9) hp hp2 h4_mom
    have h9 : (9 : ℝ) ^ ((2 - p) / (2 * p)) = (3 : ℝ) ^ ((2 - p) / p) := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3)]
      congr 1; push_cast; field_simp [hp.ne']
    rwa [h9] at hboot
  · rw [kahaneFractionalConst_of_two_le (not_lt.1 hp2), one_mul,
      ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono two_pos (not_lt.1 hp2) y

/-- **Vector-valued Rademacher moment upper bound across all `0 < p`.** For every `0 < p` and every
finite family `y : ι → E` in a real seminormed space,
`rademacherMomentKhintchine p y ≤ khintchineUpperConst p * rademacherSecondMoment y`. -/
theorem rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment
    {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherMomentKhintchine p y ≤ khintchineUpperConst p * rademacherSecondMoment y := by
  rw [khintchineUpperConst_def]
  split_ifs with hp2
  · rw [one_mul, ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono hp hp2 y
  · push Not at hp2
    set m : ℕ := ⌈p / 2⌉₊
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith))
    have hp_le : p ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (p / 2); linarith
    exact (rademacherMoment_mono hp hp_le y).trans (rademacherMoment_two_mul_le hm y)

/-- **Two-sided vector fractional Kahane--Khintchine equivalence (`0 < p`).** For every `0 < p` and
every finite family `y : ι → E` in a real seminormed space,
`(kahaneFractionalConst p)⁻¹ * R_2(y) ≤ R_p(y) ≤ khintchineUpperConst p * R_2(y)`. -/
theorem kahane_fractional_rademacherMoment_bounds {p : ℝ} (hp : 0 < p) (y : ι → E) :
    (kahaneFractionalConst p)⁻¹ * rademacherSecondMoment y ≤ rademacherMomentKhintchine p y ∧
      rademacherMomentKhintchine p y ≤ khintchineUpperConst p * rademacherSecondMoment y := by
  refine ⟨?_, rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment hp y⟩
  rw [inv_mul_le_iff₀ (kahaneFractionalConst_pos p)]
  exact rademacherSecondMoment_le_kahaneFractionalConst_mul_rademacherMoment hp y

/-- **Sharp vector fractional Kahane--Khintchine inequality for `0 < p ≤ 1`.** Combining the
Latała--Oleszkiewicz `L^1`--`L^2` bound with `(p, 1, 2)` moment log-convexity yields
`rademacherSecondMoment y ≤ 2 ^ ((2 - p) / (2 * p)) * rademacherMomentKhintchine p y` for every
`0 < p ≤ 1` and every finite family `y : ι → E` in a real seminormed space. -/
theorem rademacherSecondMoment_le_two_rpow_mul_rademacherMoment
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (y : ι → E) :
    rademacherSecondMoment y ≤ (2 : ℝ) ^ ((2 - p) / (2 * p)) * rademacherMomentKhintchine p y := by
  have hlo : √(𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ ^ 2) ≤ √2 * 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • y i‖ := by
    have h := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one y
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (Real.sqrt_pos.2 two_pos), mul_comm,
      rademacherSecondMoment_def, rademacherMoment_def_khintchine, inv_one, Real.rpow_one] at h
    simpa only [Real.rpow_one] using h
  have hboot := sqrt_expect_sq_le_rpow_mul_expect_rpow_of_first_moment
    (W := fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • y i‖) (fun _ ↦ norm_nonneg _)
    (Real.sqrt_pos.2 two_pos) hp0 hp1 hlo
  rw [Real.sqrt_eq_rpow 2, ← Real.rpow_mul zero_le_two,
    show (1 / 2 : ℝ) * ((2 - p) / p) = (2 - p) / (2 * p) by field_simp [hp0.ne']] at hboot
  rwa [rademacherSecondMoment_def, rademacherMoment_def_khintchine]

/-- For `0 < p ≤ 1`, every finite family `y : ι → E` in a real seminormed space also satisfies
`rademacherSecondMoment y ≤ fractionalKhintchineConst p * rademacherMomentKhintchine p y`. -/
theorem rademacherSecondMoment_le_fractionalKhintchineConst_mul_of_le_one
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (y : ι → E) :
    rademacherSecondMoment y ≤ fractionalKhintchineConst p * rademacherMomentKhintchine p y := by
  rw [fractionalKhintchineConst_of_lt_two (hp1.trans_lt one_lt_two)]
  refine (rademacherSecondMoment_le_two_rpow_mul_rademacherMoment hp0 hp1 y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow zero_le_two (by norm_num)
      (div_nonneg (by linarith) (by positivity)))
    (rademacherMoment_nonneg_khintchine p y)

end VectorFractionalKahane

/-! ### Section 4: Scalar fractional Khintchine inequalities over `ℝ` and `ℂ` -/

section ScalarFractionalKhintchine

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **Unified real and complex scalar fourth Rademacher moment bound.** For every finite scalar
family `a : ι → 𝕜` over `[RCLike 𝕜]`,
`𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 4 ≤ 3 * ‖WithLp.toLp 2 a‖ ^ 4`. -/
theorem expect_norm_sum_units_smul_pow_four_le (a : ι → 𝕜) :
    (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 4) ≤ 3 * ‖WithLp.toLp 2 a‖ ^ 4 := by
  set u : ι → ℝ := fun i ↦ RCLike.re (a i)
  set v : ι → ℝ := fun i ↦ RCLike.im (a i)
  set X : (ι → ℤˣ) → ℝ := fun ε ↦ (∑ i, (ε i : ℝ) * u i) ^ 2
  set Y : (ι → ℤˣ) → ℝ := fun ε ↦ (∑ i, (ε i : ℝ) * v i) ^ 2
  set U : ℝ := ∑ i, u i ^ 2
  set V : ℝ := ∑ i, v i ^ 2
  have hU_nn : 0 ≤ U := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_sq (ε : ι → ℤˣ) : ‖∑ i, ε i • a i‖ ^ 2 = X ε + Y ε := by
    rw [RCLike.norm_sq_eq_def, map_sum, map_sum]
    have hre (i : ι) : RCLike.re (ε i • a i) = (ε i : ℝ) * u i := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, u, Units.smul_def]
    have him (i : ι) : RCLike.im (ε i • a i) = (ε i : ℝ) * v i := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, v, Units.smul_def]
    simp_rw [hre, him]
    dsimp [X, Y]; ring
  have hnorm_four (ε : ι → ℤˣ) : ‖∑ i, ε i • a i‖ ^ 4 = X ε ^ 2 + 2 * (X ε * Y ε) + Y ε ^ 2 := by
    calc ‖∑ i, ε i • a i‖ ^ 4 = (‖∑ i, ε i • a i‖ ^ 2) ^ 2 := by ring
      _ = (X ε + Y ε) ^ 2 := by rw [hnorm_sq]
      _ = X ε ^ 2 + 2 * (X ε * Y ε) + Y ε ^ 2 := by ring
  have hX2 : (𝔼 ε, X ε ^ 2) ≤ 3 * U ^ 2 := by
    have hid := expect_sum_units_smul_pow_four u
    have hpow (ε : ι → ℤˣ) : X ε ^ 2 = (∑ i, (ε i : ℝ) * u i) ^ 4 := by dsimp [X]; ring
    simp_rw [hpow]
    rw [hid]
    have : 0 ≤ ∑ i, u i ^ 4 := sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hY2 : (𝔼 ε, Y ε ^ 2) ≤ 3 * V ^ 2 := by
    have hid := expect_sum_units_smul_pow_four v
    have hpow (ε : ι → ℤˣ) : Y ε ^ 2 = (∑ i, (ε i : ℝ) * v i) ^ 4 := by dsimp [Y]; ring
    simp_rw [hpow]
    rw [hid]
    have : 0 ≤ ∑ i, v i ^ 4 := sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hXY : (𝔼 ε, X ε * Y ε) ≤ 3 * U * V := by
    have hcs : (𝔼 ε, X ε * Y ε) ^ 2 ≤ (𝔼 ε, X ε ^ 2) * (𝔼 ε, Y ε ^ 2) := by
      simpa using expect_mul_sq_le_sq_mul_sq (univ : Finset (ι → ℤˣ)) X Y
    refine (sq_le_sq₀ (expect_nonneg fun ε _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by positivity)).1 ?_
    calc (𝔼 ε, X ε * Y ε) ^ 2
        ≤ (𝔼 ε, X ε ^ 2) * (𝔼 ε, Y ε ^ 2) := hcs
      _ ≤ (3 * U ^ 2) * (3 * V ^ 2) :=
          mul_le_mul hX2 hY2 (expect_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (3 * U * V) ^ 2 := by ring
  have hUV : U + V = ‖WithLp.toLp 2 a‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ 𝕜) (WithLp.toLp 2 a), ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp [u, v]
    rw [RCLike.norm_sq_eq_def]; ring
  simp_rw [hnorm_four, expect_add_distrib, ← mul_expect]
  calc (𝔼 ε, X ε ^ 2) + 2 * (𝔼 ε, X ε * Y ε) + (𝔼 ε, Y ε ^ 2)
      ≤ 3 * U ^ 2 + 2 * (3 * U * V) + 3 * V ^ 2 := by linarith
    _ = 3 * (U + V) ^ 2 := by ring
    _ = 3 * ‖WithLp.toLp 2 a‖ ^ 4 := by rw [hUV]; ring

/-- **Scalar fourth-moment Khintchine bound over `ℝ` or `ℂ`.** For every finite scalar family
`a : ι → 𝕜`, `rademacherMomentKhintchine 4 a ≤ 3 ^ (1 / 4) * ‖WithLp.toLp 2 a‖`. -/
theorem rademacherMoment_four_le_rpow_mul_norm_toLp_two (a : ι → 𝕜) :
    rademacherMomentKhintchine 4 a ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ‖WithLp.toLp 2 a‖ := by
  have h4 := expect_norm_sum_units_smul_pow_four_le a
  have hpow := Real.rpow_le_rpow (expect_nonneg fun _ _ ↦ by positivity) h4
    (by positivity : 0 ≤ (4 : ℝ)⁻¹)
  have hlhs :
      (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 4) ^ (4 : ℝ)⁻¹ = rademacherMomentKhintchine 4 a := by
    rw [rademacherMoment_def_khintchine]
    congr 1
    exact expect_congr rfl fun ε _ ↦ by simp
  have hrhs : (3 * ‖WithLp.toLp 2 a‖ ^ 4) ^ (4 : ℝ)⁻¹ =
      (3 : ℝ) ^ (1 / 4 : ℝ) * ‖WithLp.toLp 2 a‖ := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖WithLp.toLp 2 a‖ 4,
      ← Real.rpow_mul (PiLp.norm_nonneg' _)]
    norm_num
  rwa [hlhs, hrhs] at hpow

/-- **Scalar fractional Khintchine inequality over `ℝ` or `ℂ`.** For every `0 < p` and every finite
scalar family `a : ι → 𝕜` over `[RCLike 𝕜]`,
`‖WithLp.toLp 2 a‖ ≤ fractionalKhintchineConst p * rademacherMomentKhintchine p a`. -/
theorem norm_toLp_two_le_fractionalKhintchineConst_mul_rademacherMoment
    {p : ℝ} (hp : 0 < p) (a : ι → 𝕜) :
    ‖WithLp.toLp 2 a‖ ≤ fractionalKhintchineConst p * rademacherMomentKhintchine p a := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a]
  by_cases hp2 : p < 2
  · rw [fractionalKhintchineConst_of_lt_two hp2, rademacherSecondMoment_def,
      rademacherMoment_def_khintchine]
    have h4 : (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 4) ≤
        3 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 2) ^ 2 := by
      have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = 𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 2 := by
        rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a, rademacherSecondMoment_sq]
      calc (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 4)
          ≤ 3 * ‖WithLp.toLp 2 a‖ ^ 4 := expect_norm_sum_units_smul_pow_four_le a
        _ = 3 * (‖WithLp.toLp 2 a‖ ^ 2) ^ 2 := by ring
        _ = 3 * (𝔼 ε : ι → ℤˣ, ‖∑ i, ε i • a i‖ ^ 2) ^ 2 := by rw [hsq]
    exact sqrt_expect_sq_le_rpow_mul_expect_rpow_of_fourth_moment
      (fun _ ↦ norm_nonneg _) (by positivity : (0 : ℝ) < 3) hp hp2 h4
  · rw [fractionalKhintchineConst_of_two_le (not_lt.1 hp2), one_mul,
      ← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono two_pos (not_lt.1 hp2) a

/-- **Sharp scalar fractional Khintchine inequality for `0 < p ≤ 1` over `ℝ` or `ℂ`.** For every
`0 < p ≤ 1` and every finite scalar family `a : ι → 𝕜`,
`‖WithLp.toLp 2 a‖ ≤ 2 ^ ((2 - p) / (2 * p)) * rademacherMomentKhintchine p a`. -/
theorem norm_toLp_two_le_two_rpow_mul_rademacherMoment
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (a : ι → 𝕜) :
    ‖WithLp.toLp 2 a‖ ≤ (2 : ℝ) ^ ((2 - p) / (2 * p)) * rademacherMomentKhintchine p a := by
  rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a]
  exact rademacherSecondMoment_le_two_rpow_mul_rademacherMoment hp0 hp1 a

/-- **Universal two-sided scalar Khintchine equivalence across all `0 < p` over `ℝ` or `ℂ`.** For
every `0 < p` and `a : ι → 𝕜`,
`(fractionalKhintchineConst p)⁻¹ * ‖a‖_2 ≤ R_p(a) ≤ khintchineUpperConst p * ‖a‖_2`. -/
theorem khintchine_fractional_scalar_bounds {p : ℝ} (hp : 0 < p) (a : ι → 𝕜) :
    (fractionalKhintchineConst p)⁻¹ * ‖WithLp.toLp 2 a‖ ≤ rademacherMomentKhintchine p a ∧
      rademacherMomentKhintchine p a ≤ khintchineUpperConst p * ‖WithLp.toLp 2 a‖ := by
  refine ⟨?_, ?_⟩
  · rw [inv_mul_le_iff₀ (fractionalKhintchineConst_pos p)]
    exact norm_toLp_two_le_fractionalKhintchineConst_mul_rademacherMoment hp a
  · rw [← rademacherSecondMoment_eq_norm_toLp_two 𝕜 a]
    exact rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment hp a

end ScalarFractionalKhintchine

section RealHalfMoment

private lemma norm_toLp_two_real_eq_sqrt_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ‖WithLp.toLp 2 a‖ = √(∑ i, (a i) ^ 2) := by
  have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = ∑ i, (a i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ : ι ↦ ℝ) (WithLp.toLp 2 a)
  rw [← Real.sqrt_sq (PiLp.norm_nonneg' _), hsq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma rademacherMoment_half_real_eq_sq (a : ι → ℝ) :
    rademacherMomentKhintchine (1 / 2) a = (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (1 / 2 : ℝ)) ^ 2 := by
  rw [rademacherMoment_def_khintchine, show ((1 / 2 : ℝ)⁻¹ : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast]
  simp_rw [Real.norm_eq_abs]

/-- **Sharp `p = 1 / 2` real scalar Khintchine inequality (`2 * √2` constant).** For every finite
real family `a : ι → ℝ`,
`√(∑ i, (a i) ^ 2) ≤ 2 * √2 * (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (1 / 2 : ℝ)) ^ 2`. -/
theorem sqrt_sum_sq_le_two_mul_sqrt_two_mul_sq_expect_rpow_half (a : ι → ℝ) :
    √(∑ i, (a i) ^ 2) ≤ 2 * √2 * (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (1 / 2 : ℝ)) ^ 2 := by
  have h := norm_toLp_two_le_two_rpow_mul_rademacherMoment
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) a
  have hc : (2 : ℝ) ^ (((2 : ℝ) - 1 / 2) / (2 * (1 / 2))) = 2 * √2 := by
    rw [show ((2 : ℝ) - 1 / 2) / (2 * (1 / 2)) = 1 + 1 / 2 by norm_num,
      Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rwa [norm_toLp_two_real_eq_sqrt_sum_sq, rademacherMoment_half_real_eq_sq, hc] at h

/-- **Explicit `p = 1 / 2` real scalar Khintchine inequality (`3 * √3` constant).** For every finite
real family `a : ι → ℝ`,
`√(∑ i, (a i) ^ 2) ≤ 3 * √3 * (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (1 / 2 : ℝ)) ^ 2`. -/
theorem sqrt_sum_sq_le_three_mul_sqrt_three_mul_sq_expect_rpow_half (a : ι → ℝ) :
    √(∑ i, (a i) ^ 2) ≤ 3 * √3 * (𝔼 ε : ι → ℤˣ, |∑ i, ε i • a i| ^ (1 / 2 : ℝ)) ^ 2 := by
  have h := norm_toLp_two_le_fractionalKhintchineConst_mul_rademacherMoment
    (by norm_num : (0 : ℝ) < 1 / 2) a
  rwa [norm_toLp_two_real_eq_sqrt_sum_sq, rademacherMoment_half_real_eq_sq,
    fractionalKhintchineConst_half] at h

end RealHalfMoment

/-! ### Section 5: Rademacher cotype and type criteria via `rademacherMomentKhintchine p` -/

section TypeCotypeGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Zero-loss Rademacher cotype criterion for `0 < p ≤ 2`.** In any seminormed additive
commutative group `E`, if `‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y` holds for all
finite families `y : Fin n → E` with `0 < p ≤ 2`, then `HasCotype E q C` holds with the same
constant `C`. -/
theorem hasCotype_of_rademacherMoment_of_le_two {q : ℝ≥0∞} {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y) :
    HasCotype E q C := by
  rw [hasCotype_iff]
  intro n y
  refine (h n y).trans ?_
  rw [← rademacherMoment_two_eq_rademacherSecondMoment]
  exact mul_le_mul_of_nonneg_left (rademacherMoment_mono hp0 hp2 y) C.val_nonneg

/-- **Zero-loss first-moment Rademacher cotype criterion.** In any seminormed additive commutative
group `E`, if `‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine 1 y` holds for all finite families
`y : Fin n → E`, then `HasCotype E q C` holds with the exact same constant `C`. -/
theorem hasCotype_of_rademacherMoment_one {q : ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine 1 y) :
    HasCotype E q C :=
  hasCotype_of_rademacherMoment_of_le_two zero_lt_one one_le_two h

/-- **Zero-loss Rademacher type criterion for `2 ≤ p`.** In any seminormed additive commutative
group `E`, if `rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖` holds for all finite families
`y : Fin n → E` with `2 ≤ p`, then `HasType E r C` holds with the same constant `C`. -/
theorem hasType_of_rademacherMoment_of_two_le {r : ℝ≥0∞} {p : ℝ} (hp2 : 2 ≤ p) {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖) :
    HasType E r C := by
  rw [hasType_iff]
  intro n y
  rw [← rademacherMoment_two_eq_rademacherSecondMoment]
  exact (rademacherMoment_mono two_pos hp2 y).trans (h n y)

end TypeCotypeGroup

section TypeCotypeRealSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fractional Rademacher moment cotype inequality.** If `E` has Rademacher cotype `q` with
constant `C`, then for every `0 < p` and every finite family `y : ι → E`,
`‖WithLp.toLp q y‖ ≤ C * kahaneFractionalConst p * rademacherMomentKhintchine p y`. -/
theorem norm_toLp_le_rademacherMoment_of_hasCotype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ≥0∞} {C : ℝ≥0} (h : HasCotype E q C) {p : ℝ} (hp : 0 < p) (y : ι → E) :
    ‖WithLp.toLp q y‖ ≤ C * kahaneFractionalConst p * rademacherMomentKhintchine p y := by
  rw [mul_assoc]
  exact (h.norm_toLp_le y).trans (mul_le_mul_of_nonneg_left
    (rademacherSecondMoment_le_kahaneFractionalConst_mul_rademacherMoment hp y) C.val_nonneg)

/-- **Quantitative `L^p`-Rademacher-moment criterion for cotype (`0 < p`).** If every finite family
`y : Fin n → E` in a real seminormed space satisfies
`‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y` (`0 < p`), then `E` has Rademacher cotype
`q` with constant `C * khintchineUpperConst p`. -/
theorem hasCotype_of_rademacherMoment_const {q : ℝ≥0∞} {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y) :
    HasCotype E q (C * Real.toNNReal (khintchineUpperConst p)) := by
  rw [hasCotype_iff]
  intro n y
  refine (h n y).trans ?_
  calc (C : ℝ) * rademacherMomentKhintchine p y
      ≤ (C : ℝ) * (khintchineUpperConst p * rademacherSecondMoment y) :=
        mul_le_mul_of_nonneg_left
          (rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment hp y) C.val_nonneg
    _ = ((C * Real.toNNReal (khintchineUpperConst p) : ℝ≥0) : ℝ) *
          rademacherSecondMoment y := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (khintchineUpperConst_pos p).le, mul_assoc]

/-- **`L^p`-Rademacher-moment criterion for cotype (`0 < p`).** If every finite family
`y : Fin n → E` in a real seminormed space satisfies
`‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y` for some `0 < p`, then `E` has Rademacher
cotype `q` for some constant `C' : ℝ≥0`. -/
theorem hasCotype_of_rademacherMoment {q : ℝ≥0∞} {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y) :
    ∃ C' : ℝ≥0, HasCotype E q C' :=
  ⟨_, hasCotype_of_rademacherMoment_const hp h⟩

/-- **Bidirectional `L^p`-moment characterization of Rademacher cotype (`0 < p`).** A real
seminormed space `E` admits a finite Rademacher cotype-`q` constant if and only if its finite
families satisfy a uniform `L^p`-Rademacher-moment lower bound (`0 < p`). -/
theorem exists_hasCotype_iff_rademacherMoment {q : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (∃ C : ℝ≥0, HasCotype E q C) ↔
      ∃ C : ℝ≥0, ∀ (n : ℕ) (y : Fin n → E),
        ‖WithLp.toLp q y‖ ≤ C * rademacherMomentKhintchine p y := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ hasCotype_of_rademacherMoment hp hC⟩
  refine ⟨C * Real.toNNReal (kahaneFractionalConst p), fun n y ↦ ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (kahaneFractionalConst_pos p).le]
  exact norm_toLp_le_rademacherMoment_of_hasCotype hC hp y

/-- **Fractional Rademacher moment type inequality.** If `E` has Rademacher type `r` with constant
`C`, then for every `0 < p` and every finite family `y : ι → E`,
`rademacherMomentKhintchine p y ≤ khintchineUpperConst p * C * ‖WithLp.toLp r y‖`. -/
theorem rademacherMoment_le_of_hasType {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ≥0∞} {C : ℝ≥0} (h : HasType E r C) {p : ℝ} (hp : 0 < p) (y : ι → E) :
    rademacherMomentKhintchine p y ≤ khintchineUpperConst p * C * ‖WithLp.toLp r y‖ := by
  rw [mul_assoc]
  exact (rademacherMoment_le_khintchineUpperConst_mul_rademacherSecondMoment hp y).trans
    (mul_le_mul_of_nonneg_left (h.rademacherSecondMoment_le y) (khintchineUpperConst_pos p).le)

/-- **Quantitative `L^p`-Rademacher-moment criterion for type (`0 < p`).** If every finite family
`y : Fin n → E` in a real seminormed space satisfies
`rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖` (`0 < p`), then `E` has Rademacher type `r`
with constant `kahaneFractionalConst p * C`. -/
theorem hasType_of_rademacherMoment_const {r : ℝ≥0∞} {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖) :
    HasType E r (Real.toNNReal (kahaneFractionalConst p) * C) := by
  rw [hasType_iff]
  intro n y
  calc rademacherSecondMoment y
      ≤ kahaneFractionalConst p * rademacherMomentKhintchine p y :=
        rademacherSecondMoment_le_kahaneFractionalConst_mul_rademacherMoment hp y
    _ ≤ kahaneFractionalConst p * (C * ‖WithLp.toLp r y‖) :=
        mul_le_mul_of_nonneg_left (h n y) (kahaneFractionalConst_pos p).le
    _ = ((Real.toNNReal (kahaneFractionalConst p) * C : ℝ≥0) : ℝ) *
          ‖WithLp.toLp r y‖ := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (kahaneFractionalConst_pos p).le, mul_assoc]

/-- **`L^p`-Rademacher-moment criterion for type (`0 < p`).** If every finite family `y : Fin n → E`
in a real seminormed space satisfies `rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖` for
some `0 < p`, then `E` has Rademacher type `r` for some constant `C' : ℝ≥0`. -/
theorem hasType_of_rademacherMoment {r : ℝ≥0∞} {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (h : ∀ (n : ℕ) (y : Fin n → E), rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖) :
    ∃ C' : ℝ≥0, HasType E r C' :=
  ⟨_, hasType_of_rademacherMoment_const hp h⟩

/-- **Bidirectional `L^p`-moment characterization of Rademacher type (`0 < p`).** A real seminormed
space `E` admits a finite Rademacher type-`r` constant if and only if its finite families satisfy a
uniform `L^p`-Rademacher-moment upper bound (`0 < p`). -/
theorem exists_hasType_iff_rademacherMoment {r : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (∃ C : ℝ≥0, HasType E r C) ↔
      ∃ C : ℝ≥0, ∀ (n : ℕ) (y : Fin n → E),
        rademacherMomentKhintchine p y ≤ C * ‖WithLp.toLp r y‖ := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨C, hC⟩ ↦ hasType_of_rademacherMoment hp hC⟩
  refine ⟨Real.toNNReal (khintchineUpperConst p) * C, fun n y ↦ ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (khintchineUpperConst_pos p).le]
  exact rademacherMoment_le_of_hasType hC hp y

end TypeCotypeRealSpace

/-! ### Section 6: Exact two-coordinate benchmarks and sharpness obstructions -/

/-- **Exact `L^p` Rademacher moments on `![1, 1] : Fin 2 → ℝ` and sharpness of
`2 ^ ((2 - p) / (2 * p))`.** For every `0 < p`, `R_p(![1, 1]) = 2 ^ ((p - 1) / p)` while
`R_2(![1, 1]) = 2 ^ ((2 - p) / (2 * p)) * R_p(![1, 1])`, proving optimality of the constant
`2 ^ ((2 - p) / (2 * p))` in `rademacherSecondMoment_le_two_rpow_mul_rademacherMoment` and
`norm_toLp_two_le_two_rpow_mul_rademacherMoment` for every `0 < p ≤ 1`. -/
theorem rademacherMoment_fin_two_ones {p : ℝ} (hp : 0 < p) :
    rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) = (2 : ℝ) ^ ((p - 1) / p) ∧
      rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) =
        (2 : ℝ) ^ ((2 - p) / (2 * p)) * rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) := by
  have hrp : rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) = (2 : ℝ) ^ ((p - 1) / p) := by
    rw [rademacherMoment_def_khintchine,
      expect_fin_succ_units (![1, 1] : Fin 2 → ℝ) (fun s : ℝ ↦ ‖s‖ ^ p)]
    have h1 (ε : Fin 1 → ℤˣ) :
        (‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i.succ + (![1, 1] : Fin 2 → ℝ) 0‖ ^ p +
          ‖∑ i, ε i • (![1, 1] : Fin 2 → ℝ) i.succ - (![1, 1] : Fin 2 → ℝ) 0‖ ^ p) / 2 =
          (2 : ℝ) ^ (p - 1) := by
      rw [Fin.sum_univ_one]
      have hhalf : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one]
      rcases Int.units_eq_one_or (ε 0) with h | h <;>
        simp [h, Real.norm_eq_abs, Units.smul_def, Real.zero_rpow hp.ne', ← hhalf] <;> norm_num
    rw [expect_congr rfl fun ε _ ↦ h1 ε, expect_const univ_nonempty, ← Real.rpow_mul zero_le_two,
      div_eq_mul_inv]
  refine ⟨hrp, ?_⟩
  rw [rademacherMoment_one_fin_two_ones.2, hrp, ← Real.rpow_add two_pos,
    show (2 - p) / (2 * p) + (p - 1) / p = 1 / 2 by field_simp [hp.ne']; ring,
    ← Real.sqrt_eq_rpow]

/-- **Explicit `p = 1 / 2` benchmark on `![1, 1] : Fin 2 → ℝ`.** The balanced pair `![1, 1]` has
`R_{1/2}(![1, 1]) = 1 / 2` and `R_2(![1, 1]) = √2 = 2 * √2 * R_{1/2}(![1, 1])`, attaining equality
in `sqrt_sum_sq_le_two_mul_sqrt_two_mul_sq_expect_rpow_half`. -/
theorem rademacherMoment_half_fin_two_ones :
    rademacherMomentKhintchine (1 / 2) (![1, 1] : Fin 2 → ℝ) = 1 / 2 ∧
      rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) = √2 ∧
      rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) =
        2 * √2 * rademacherMomentKhintchine (1 / 2) (![1, 1] : Fin 2 → ℝ) := by
  have hhalf := (rademacherMoment_fin_two_ones (by norm_num : (0 : ℝ) < 1 / 2)).1
  rw [show ((1 / 2 : ℝ) - 1) / (1 / 2) = -1 by norm_num, Real.rpow_neg_one] at hhalf
  have h2 := rademacherMoment_one_fin_two_ones.2
  refine ⟨by norm_num [hhalf], h2, ?_⟩
  rw [hhalf, h2]
  ring

/-- **Divergence of fractional Khintchine--Kahane constants as `p → 0⁺`.** No `p`-independent real
constant `K` satisfies `R_2(![1, 1]) ≤ K * R_p(![1, 1])` across all `p ∈ (0, 1)`. -/
theorem not_exists_uniform_const_rademacherSecondMoment_le_rademacherMoment :
    ¬ ∃ K : ℝ, ∀ p : ℝ, 0 < p → p < 1 →
        rademacherSecondMoment (![1, 1] : Fin 2 → ℝ) ≤
          K * rademacherMomentKhintchine p (![1, 1] : Fin 2 → ℝ) := by
  rintro ⟨K, hK⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 K)
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) < m := (le_max_left 1 K).trans_lt hm
    exact_mod_cast this.le
  have hK_lt_pow : K < (2 : ℝ) ^ m := by
    have hK_lt_m : K < m := (le_max_right 1 K).trans_lt hm
    have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
    exact hK_lt_m.trans hm_lt_pow
  set p : ℝ := 1 / ((m : ℝ) + 1)
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm_pos
    linarith
  have hbound := hK p hp0 hp1
  rw [rademacherMoment_one_fin_two_ones.2, (rademacherMoment_fin_two_ones hp0).1] at hbound
  have hexp : (p - 1) / p = -(m : ℝ) := by
    dsimp [p]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring
  rw [hexp, Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbound
  have hmul : K * ((2 : ℝ) ^ m)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hK_lt_pow
  have h1_lt_sqrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  linarith

/-- **Sharpness of `0 < p` at `p = 0`.** Under `x ^ (0 : ℝ) = 1`, every `y : Fin 2 → ℝ` satisfies
`rademacherMomentKhintchine 0 y = 1`, and no constant `K : ℝ` satisfies
`rademacherSecondMoment y ≤ K * rademacherMomentKhintchine 0 y` for all `y : Fin 2 → ℝ`. -/
theorem not_exists_const_rademacherSecondMoment_le_rademacherMoment_zero :
    (∀ y : Fin 2 → ℝ, rademacherMomentKhintchine 0 y = 1) ∧
      ¬ ∃ K : ℝ, ∀ y : Fin 2 → ℝ,
        rademacherSecondMoment y ≤ K * rademacherMomentKhintchine 0 y := by
  have h0 (y : Fin 2 → ℝ) : rademacherMomentKhintchine 0 y = 1 := by
    rw [rademacherMoment_def_khintchine, inv_zero, Real.rpow_zero]
  refine ⟨h0, ?_⟩
  rintro ⟨K, hK⟩
  set c : ℝ := max 0 K + 1
  have hc_pos : 0 < c := by positivity
  set y : Fin 2 → ℝ := ![c, 0]
  have hy2 : rademacherSecondMoment y = c := by
    rw [rademacherSecondMoment_eq_norm_toLp_two ℝ y]
    have hsq : ‖WithLp.toLp 2 y‖ ^ 2 = c ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (WithLp.toLp 2 y), Fin.sum_univ_two]
      simp [y]
    rw [← Real.sqrt_sq (PiLp.norm_nonneg' _), hsq, Real.sqrt_sq hc_pos.le]
  have hle := hK y
  rw [hy2, h0 y, mul_one] at hle
  have : K < c := lt_add_of_le_of_pos (le_max_right 0 K) one_pos
  linarith

end NormedSpace

end
