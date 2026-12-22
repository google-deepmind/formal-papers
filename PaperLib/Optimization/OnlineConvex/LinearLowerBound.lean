/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear Lower Bounds for Online Convex Optimization

Reusable optimization lower bounds for causal online linear optimization (OLO) on real inner
product spaces `E`:

1. **One-dimensional Rademacher sum lower bound**: via the sharp Latała--Oleszkiewicz `L^1`--`L^2`
   Khintchine inequality
   `PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one`,
   for every horizon `T : ℕ`, `√(2 * T) / 2 ≤ 𝔼 ε : Fin T → ℤˣ, |∑ t : Fin T, (ε t : ℝ)|`.
2. **Expected regret lower bound for causal OLO algorithms** (Orabona): for any probability space
   `(Ω, P)`, any two points `u, v ∈ X`, `0 ≤ L`, and any integrable causal randomized algorithm
   `play : (t : Fin T) → Ω → (Fin t → E) → E`, there exist a deterministic loss sequence `g`
   satisfying `∀ t, ‖g t‖ ≤ L` and a comparator `xStar ∈ {u, v}` such that
   `L * ‖u - v‖ * √(2 * T) / 4 ≤ ∫ ω, ∑ t, ⟪g t, play t ω (g |_{< t}) - xStar⟫_ℝ ∂P`.
3. **Bounded, compact, deterministic, and coordinate-interval specializations**: `Metric.diam X`
   lower bounds for nonempty compact sets (and closed bounded sets in finite dimensions),
   deterministic algorithms (`Ω = Unit`, `P = Measure.dirac ()`), and one-dimensional intervals
   `Set.Icc a b ⊆ ℝ`.
4. **Sharpness counterexample**: a `Bool` coin-flip counterexample at `T = 1` proving that the
   expectation over `Ω` cannot be replaced by a pointwise lower bound even with probability
   exceeding `1 / 2`.

## Main declarations

- `Optimization.sqrt_div_sqrt_two_le_expect_rademacher_abs_sum`.
- `Optimization.olo_expected_regret_lower_bound_pair`,
  `Optimization.olo_expected_regret_lower_bound`,
  `Optimization.olo_expected_regret_lower_bound_of_isBounded`,
  `Optimization.olo_expected_regret_lower_bound_compact`,
  `Optimization.olo_expected_regret_lower_bound_of_isClosed_isBounded`.
- `Optimization.olo_deterministic_regret_lower_bound`,
  `Optimization.olo_deterministic_regret_lower_bound_compact`,
  `Optimization.olo_coord_lower_bound_Icc`,
  `Optimization.olo_coord_lower_bound_Icc_of_integrable`,
  `Optimization.olo_deterministic_coord_lower_bound_Icc`.
- `Optimization.olo_lower_bound_bool_coin_sharpness`.

## References

* Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou, Tong Zhang, *StoSignSGD: Unbiased Structural
  Stochasticity Fixes SignSGD for Training Large Language Models*, arXiv:2604.15416 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### 1-dimensional Rademacher sum lower bound -/

/-- **One-dimensional Rademacher `L^1` lower bound.** For every horizon `T : ℕ`,
`√(2 * T) / 2 ≤ 𝔼 ε : Fin T → ℤˣ, |∑ t : Fin T, (ε t : ℝ)|`. -/
theorem sqrt_div_sqrt_two_le_expect_rademacher_abs_sum (T : ℕ) :
    Real.sqrt (2 * (T : ℝ)) / 2 ≤ 𝔼 ε : Fin T → ℤˣ, |∑ t : Fin T, (ε t : ℝ)| := by
  have hkh :=
    PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
      (fun _ : Fin T ↦ (1 : ℝ))
  have hlhs :
      (1 / Real.sqrt 2) * TauCeti.rademacherSecondMoment (fun _ : Fin T ↦ (1 : ℝ)) =
        Real.sqrt (2 * (T : ℝ)) / 2 := by
    rw [TauCeti.rademacherSecondMoment_const, Fintype.card_fin, norm_one, mul_one,
      Real.sqrt_mul zero_le_two]
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hrhs :
      TauCeti.rademacherMomentKhintchine 1 (fun _ : Fin T ↦ (1 : ℝ)) =
        𝔼 ε : Fin T → ℤˣ, |∑ t : Fin T, (ε t : ℝ)| := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine Finset.expect_congr rfl fun ε _ ↦ ?_
    rw [Real.rpow_one, Real.norm_eq_abs]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, mul_one]
  linarith

/-! ### Online linear optimization expected regret lower bound -/

private noncomputable def flipSignAt {T : ℕ} (t : Fin T) :
    (Fin T → ℤˣ) ≃ (Fin T → ℤˣ) where
  toFun ε := Function.update ε t (-ε t)
  invFun ε := Function.update ε t (-ε t)
  left_inv ε := by
    ext s
    by_cases hs : s = t <;> simp [hs]
  right_inv ε := by
    ext s
    by_cases hs : s = t <;> simp [hs]

private lemma flipSignAt_apply_self {T : ℕ} (t : Fin T) (ε : Fin T → ℤˣ) :
    flipSignAt t ε t = -ε t := by
  change Function.update ε t (-ε t) t = -ε t
  simp

private lemma flipSignAt_apply_ne {T : ℕ} {t s : Fin T} (hst : s ≠ t) (ε : Fin T → ℤˣ) :
    flipSignAt t ε s = ε s := by
  change Function.update ε t (-ε t) s = ε s
  simp [hst]

private lemma max_sub_add_eq_add_abs (a b : ℝ) :
    max (a - b) (a + b) = a + |b| := by
  rcases le_total b 0 with hb | hb
  · rw [abs_of_nonpos hb]
    exact max_eq_left (by linarith)
  · rw [abs_of_nonneg hb]
    exact max_eq_right (by linarith)

private lemma exists_mem_norm_sub_eq_diam {E : Type*} [NormedAddCommGroup E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X) :
    ∃ u ∈ X, ∃ v ∈ X, ‖u - v‖ = Metric.diam X := by
  have hprod_ne : (X ×ˢ X).Nonempty := hX_ne.prod hX_ne
  have hprod_comp : IsCompact (X ×ˢ X) := hX_comp.prod hX_comp
  have hcont : Continuous (fun p : E × E ↦ ‖p.1 - p.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := hprod_comp.exists_isMaxOn hprod_ne hcont.continuousOn
  refine ⟨u, huv.1, v, huv.2, le_antisymm ?_ ?_⟩
  · simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hX_comp.isBounded huv.1 huv.2
  · refine Metric.diam_le_of_forall_dist_le (norm_nonneg (u - v)) fun x hx y hy ↦ ?_
    simpa [dist_eq_norm] using hmax (mk_mem_prod hx hy)

/-- **Expected regret lower bound for causal online linear optimization (pair form).** Given a
probability space `(Ω, P)`, points `u, v : E`, horizon `T : ℕ`, Lipschitz bound `0 ≤ L`, and a
causal randomized algorithm `play` whose iterates are `P`-integrable on every `L`-bounded loss
sequence, there exist a deterministic sequence `g` with `∀ t, ‖g t‖ ≤ L` and `xStar ∈ {u, v}`
achieving expected regret at least `L * ‖u - v‖ * √(2 * T) / 4`. -/
theorem olo_expected_regret_lower_bound_pair
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u v : E) {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → E) → E)
    (hplay_int : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ t : Fin T,
      Integrable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ (xStar = u ∨ xStar = v) ∧
        L * ‖u - v‖ * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ ∂P := by
  by_cases huv : u = v
  · subst huv
    refine ⟨0, u, fun t ↦ by simpa using hL, Or.inl rfl, ?_⟩
    simp
  have hD_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  set D : ℝ := ‖u - v‖
  set w : E := D⁻¹ • (u - v)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), inv_mul_cancel₀ hD_pos.ne']
  have hw_inner : ⟪w, w⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
  let gOf : (Fin T → ℤˣ) → Fin T → E := fun ε t ↦ (L * (ε t : ℝ)) • w
  have hgOf_norm (ε : Fin T → ℤˣ) (t : Fin T) : ‖gOf ε t‖ ≤ L := by
    change ‖(L * (ε t : ℝ)) • w‖ ≤ L
    rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL]
    have hε : |(ε t : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε t) with h | h <;> simp [h]
    rw [hε, mul_one]
  let m : E := (1 / 2 : ℝ) • (u + v)
  have hmu : m - u = (-(D / 2)) • w := by
    dsimp [m, w]
    rw [smul_smul, show -(D / 2) * D⁻¹ = -(1 / 2 : ℝ) by field_simp [hD_pos.ne']]
    module
  have hmv : m - v = (D / 2) • w := by
    dsimp [m, w]
    rw [smul_smul, show D / 2 * D⁻¹ = (1 / 2 : ℝ) by field_simp [hD_pos.ne']]
    module
  let xPlay : (Fin T → ℤˣ) → (t : Fin T) → Ω → E :=
    fun ε t ω ↦ play t ω (fun j ↦ gOf ε ⟨j.val, lt_trans j.isLt t.isLt⟩)
  have hxPlay_int (ε : Fin T → ℤˣ) (t : Fin T) : Integrable (xPlay ε t) P :=
    hplay_int (gOf ε) (hgOf_norm ε) t
  have hterm_int (ε : Fin T → ℤˣ) (x : E) (t : Fin T) :
      Integrable (fun ω ↦ ⟪gOf ε t, xPlay ε t ω - x⟫_ℝ) P := by
    have h1 : Integrable (fun ω ↦ ⟪gOf ε t, xPlay ε t ω⟫_ℝ) P :=
      (innerSL ℝ (gOf ε t)).integrable_comp (hxPlay_int ε t)
    have h2 : Integrable (fun _ : Ω ↦ ⟪gOf ε t, x⟫_ℝ) P := integrable_const _
    have heq : (fun ω ↦ ⟪gOf ε t, xPlay ε t ω - x⟫_ℝ) =
        (fun ω ↦ ⟪gOf ε t, xPlay ε t ω⟫_ℝ) - (fun _ ↦ ⟪gOf ε t, x⟫_ℝ) := by
      ext ω
      simp [inner_sub_right]
    rw [heq]
    exact h1.sub h2
  let regInt : (Fin T → ℤˣ) → E → ℝ :=
    fun ε x ↦ ∫ ω, ∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - x⟫_ℝ ∂P
  have hreg_u (ε : Fin T → ℤˣ) :
      regInt ε u = regInt ε m - (L * D / 2) * ∑ t : Fin T, (ε t : ℝ) := by
    have hpt (ω : Ω) :
        (∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - u⟫_ℝ) =
          (∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ) -
            (L * D / 2) * ∑ t : Fin T, (ε t : ℝ) := by
      have hdiff (t : Fin T) :
          ⟪gOf ε t, xPlay ε t ω - u⟫_ℝ =
            ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ - (L * D / 2) * (ε t : ℝ) := by
        have hvec : xPlay ε t ω - u = (xPlay ε t ω - m) + (m - u) := by abel
        rw [hvec, inner_add_right]
        have hconst : ⟪gOf ε t, m - u⟫_ℝ = -((L * D / 2) * (ε t : ℝ)) := by
          change ⟪(L * (ε t : ℝ)) • w, m - u⟫_ℝ = _
          rw [hmu, real_inner_smul_left, real_inner_smul_right, hw_inner]
          ring
        linarith
      simp_rw [hdiff, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_int : Integrable (fun ω ↦ ∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ) P :=
      integrable_finsetSum Finset.univ fun t _ ↦ hterm_int ε m t
    dsimp [regInt]
    simp_rw [hpt]
    rw [integral_sub hsum_int (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hreg_v (ε : Fin T → ℤˣ) :
      regInt ε v = regInt ε m + (L * D / 2) * ∑ t : Fin T, (ε t : ℝ) := by
    have hpt (ω : Ω) :
        (∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - v⟫_ℝ) =
          (∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ) +
            (L * D / 2) * ∑ t : Fin T, (ε t : ℝ) := by
      have hdiff (t : Fin T) :
          ⟪gOf ε t, xPlay ε t ω - v⟫_ℝ =
            ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ + (L * D / 2) * (ε t : ℝ) := by
        have hvec : xPlay ε t ω - v = (xPlay ε t ω - m) + (m - v) := by abel
        rw [hvec, inner_add_right]
        have hconst : ⟪gOf ε t, m - v⟫_ℝ = (L * D / 2) * (ε t : ℝ) := by
          change ⟪(L * (ε t : ℝ)) • w, m - v⟫_ℝ = _
          rw [hmv, real_inner_smul_left, real_inner_smul_right, hw_inner]
          ring
        linarith
      simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_int : Integrable (fun ω ↦ ∑ t : Fin T, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ) P :=
      integrable_finsetSum Finset.univ fun t _ ↦ hterm_int ε m t
    dsimp [regInt]
    simp_rw [hpt]
    rw [integral_add hsum_int (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hmax_eq (ε : Fin T → ℤˣ) :
      max (regInt ε u) (regInt ε v) =
        regInt ε m + (L * D / 2) * |∑ t : Fin T, (ε t : ℝ)| := by
    rw [hreg_u ε, hreg_v ε, max_sub_add_eq_add_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ L * D / 2)]
  have hexp_zero : (𝔼 ε : Fin T → ℤˣ, regInt ε m) = 0 := by
    have hsplit (ε : Fin T → ℤˣ) :
        regInt ε m = ∑ t : Fin T, ∫ ω, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ ∂P := by
      dsimp [regInt]
      exact integral_finsetSum Finset.univ fun t _ ↦ hterm_int ε m t
    simp_rw [hsplit]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hsym (ε : Fin T → ℤˣ) :
        ∫ ω, ⟪gOf (flipSignAt t ε) t, xPlay (flipSignAt t ε) t ω - m⟫_ℝ ∂P =
          - ∫ ω, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ ∂P := by
      have hplay_eq (ω : Ω) : xPlay (flipSignAt t ε) t ω = xPlay ε t ω := by
        dsimp [xPlay]
        congr 1
        ext j
        have hne : (⟨j.val, lt_trans j.isLt t.isLt⟩ : Fin T) ≠ t :=
          Fin.ne_of_lt j.isLt
        dsimp [gOf]
        rw [flipSignAt_apply_ne hne]
      have hg_neg : gOf (flipSignAt t ε) t = -gOf ε t := by
        dsimp [gOf]
        rw [flipSignAt_apply_self, Units.val_neg, Int.cast_neg, mul_neg, neg_smul]
      simp_rw [hplay_eq, hg_neg, inner_neg_left, integral_neg]
    have heqv := Fintype.expect_equiv (flipSignAt t)
      (fun ε ↦ - ∫ ω, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ ∂P)
      (fun ε ↦ ∫ ω, ⟪gOf ε t, xPlay ε t ω - m⟫_ℝ ∂P)
      fun ε ↦ (hsym ε).symm
    rw [Finset.expect_neg_distrib] at heqv
    linarith
  have hexp_lb :
      L * D * Real.sqrt (2 * (T : ℝ)) / 4 ≤
        𝔼 ε : Fin T → ℤˣ, max (regInt ε u) (regInt ε v) := by
    simp_rw [hmax_eq, Finset.expect_add_distrib, hexp_zero, zero_add, ← Finset.mul_expect]
    have h1d := sqrt_div_sqrt_two_le_expect_rademacher_abs_sum T
    have hmul := mul_le_mul_of_nonneg_left h1d (by positivity : 0 ≤ L * D / 2)
    linarith
  have hne : (Finset.univ : Finset (Fin T → ℤˣ)).Nonempty :=
    ⟨fun _ ↦ 1, Finset.mem_univ _⟩
  by_contra! hcontra
  have hlt :
      (𝔼 ε : Fin T → ℤˣ, max (regInt ε u) (regInt ε v)) <
        L * D * Real.sqrt (2 * (T : ℝ)) / 4 := by
    have hsum_lt :
        ∑ ε : Fin T → ℤˣ, max (regInt ε u) (regInt ε v) <
          ∑ _ε : Fin T → ℤˣ, (L * D * Real.sqrt (2 * (T : ℝ)) / 4) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun ε _ ↦ ?_
      rcases max_choice (regInt ε u) (regInt ε v) with hm | hm <;> rw [hm]
      · exact hcontra (gOf ε) u (hgOf_norm ε) (Or.inl rfl)
      · exact hcontra (gOf ε) v (hgOf_norm ε) (Or.inr rfl)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin T → ℤˣ) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ hcard_pos]
    simpa [mul_comm] using hsum_lt
  linarith

/-- **Expected regret lower bound for causal online linear optimization.** Given a probability
space `(Ω, P)`, two points `u, v ∈ X`, horizon `T : ℕ`, Lipschitz bound `0 ≤ L`, and a causal
randomized algorithm `play` whose iterates are `P`-integrable on every `L`-bounded loss sequence,
there exist a deterministic sequence `g` with `∀ t, ‖g t‖ ≤ L` and `xStar ∈ X` achieving expected
regret at least `L * ‖u - v‖ * √(2 * T) / 4`. -/
theorem olo_expected_regret_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set E} {u v : E} (hu : u ∈ X) (hv : v ∈ X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → E) → E)
    (hplay_int : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ t : Fin T,
      Integrable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * ‖u - v‖ * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ ∂P := by
  obtain ⟨g, xStar, hg, hx, hreg⟩ :=
    olo_expected_regret_lower_bound_pair P u v hL play hplay_int
  refine ⟨g, xStar, hg, ?_, hreg⟩
  rcases hx with rfl | rfl <;> assumption

/-- **Expected regret lower bound on a bounded domain.** Replaces explicit integrability by
`AEStronglyMeasurable` together with membership in a bounded set `X`. -/
theorem olo_expected_regret_lower_bound_of_isBounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set E} (hX_bdd : Bornology.IsBounded X)
    {u v : E} (hu : u ∈ X) (hv : v ∈ X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → E) → E)
    (hplay_meas : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ t : Fin T,
      AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P)
    (hplay_mem : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ (t : Fin T) (ω : Ω),
      play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) ∈ X) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * ‖u - v‖ * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ ∂P := by
  obtain ⟨R, hXR⟩ := hX_bdd.subset_closedBall (0 : E)
  refine olo_expected_regret_lower_bound P hu hv hL play fun g hg t ↦ ?_
  refine ⟨hplay_meas g hg t, HasFiniteIntegral.of_bounded (C := R) ?_⟩
  exact ae_of_all P fun ω ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hXR (hplay_mem g hg t ω)

/-- **Expected regret lower bound on a nonempty compact domain.** Uses diameter attainment on
`X` to achieve expected regret at least `L * Metric.diam X * √(2 * T) / 4`. -/
theorem olo_expected_regret_lower_bound_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → E) → E)
    (hplay_meas : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ t : Fin T,
      AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P)
    (hplay_mem : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ (t : Fin T) (ω : Ω),
      play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) ∈ X) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * Metric.diam X * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ ∂P := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_mem_norm_sub_eq_diam hX_ne hX_comp
  rw [← huv]
  exact olo_expected_regret_lower_bound_of_isBounded P hX_comp.isBounded hu hv hL play
    hplay_meas hplay_mem

/-- **Expected regret lower bound on a closed bounded domain in finite dimensions.** -/
theorem olo_expected_regret_lower_bound_of_isClosed_isBounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Set E} (hX_ne : X.Nonempty) (hX_closed : IsClosed X)
    (hX_bdd : Bornology.IsBounded X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → E) → E)
    (hplay_meas : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ t : Fin T,
      AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P)
    (hplay_mem : ∀ (g : Fin T → E), (∀ t, ‖g t‖ ≤ L) → ∀ (t : Fin T) (ω : Ω),
      play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) ∈ X) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * Metric.diam X * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            ⟪g t, play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ ∂P :=
  olo_expected_regret_lower_bound_compact P hX_ne
    (Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd) hL play hplay_meas hplay_mem

/-! ### Deterministic and coordinate-interval specializations -/

/-- **Deterministic OLO regret lower bound.** Specialization of
`Optimization.olo_expected_regret_lower_bound` to `Ω = Unit` and `P = Measure.dirac ()`. -/
theorem olo_deterministic_regret_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {u v : E} (hu : u ∈ X) (hv : v ∈ X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → (Fin t → E) → E) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * ‖u - v‖ * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∑ t : Fin T, ⟪g t, play t (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ := by
  let P : Measure Unit := Measure.dirac ()
  let rplay : (t : Fin T) → Unit → (Fin t → E) → E := fun t _ hist ↦ play t hist
  have hint (g : Fin T → E) (_ : ∀ t, ‖g t‖ ≤ L) (t : Fin T) :
      Integrable (fun _ : Unit ↦ play t (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P :=
    integrable_const _
  obtain ⟨g, xStar, hg, hx, hreg⟩ :=
    olo_expected_regret_lower_bound P hu hv hL rplay hint
  refine ⟨g, xStar, hg, hx, ?_⟩
  simpa [rplay, P, integral_dirac] using hreg

/-- **Deterministic OLO regret lower bound on a nonempty compact domain.** -/
theorem olo_deterministic_regret_lower_bound_compact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → (Fin t → E) → E) :
    ∃ (g : Fin T → E) (xStar : E),
      (∀ t, ‖g t‖ ≤ L) ∧ xStar ∈ X ∧
        L * Metric.diam X * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∑ t : Fin T, ⟪g t, play t (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar⟫_ℝ := by
  obtain ⟨u, hu, v, hv, huv⟩ := exists_mem_norm_sub_eq_diam hX_ne hX_comp
  rw [← huv]
  exact olo_deterministic_regret_lower_bound hu hv hL play

/-- **One-dimensional interval OLO lower bound (`Set.Icc a b ⊆ ℝ`).** For any probability space
`(Ω, P)`, `a ≤ b`, `0 ≤ L`, and causal measurable algorithm `play` taking values in `Set.Icc a b`,
there exist `g` with `∀ t, |g t| ≤ L` and `xStar ∈ Set.Icc a b` achieving expected regret at least
`L * (b - a) * √(2 * T) / 4`. -/
theorem olo_coord_lower_bound_Icc
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → ℝ) → ℝ)
    (hplay_meas : ∀ (g : Fin T → ℝ), (∀ t, |g t| ≤ L) → ∀ t : Fin T,
      AEStronglyMeasurable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P)
    (hplay_mem : ∀ (g : Fin T → ℝ), (∀ t, |g t| ≤ L) → ∀ (t : Fin T) (ω : Ω),
      play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) ∈ Set.Icc a b) :
    ∃ (g : Fin T → ℝ) (xStar : ℝ),
      (∀ t, |g t| ≤ L) ∧ xStar ∈ Set.Icc a b ∧
        L * (b - a) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            g t * (play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) ∂P := by
  have hb_norm : ‖b - a‖ = b - a := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  obtain ⟨g, xStar, hg, hx, hreg⟩ :=
    olo_expected_regret_lower_bound_of_isBounded P (Metric.isBounded_Icc a b)
      (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab) hL play
      (fun g hg t ↦ hplay_meas g (fun s ↦ by simpa [Real.norm_eq_abs] using hg s) t)
      (fun g hg t ω ↦ hplay_mem g (fun s ↦ by simpa [Real.norm_eq_abs] using hg s) t ω)
  refine ⟨g, xStar, fun t ↦ by simpa [Real.norm_eq_abs] using hg t, hx, ?_⟩
  rw [hb_norm] at hreg
  refine hreg.trans_eq (integral_congr_ae (ae_of_all P fun ω ↦ Finset.sum_congr rfl fun t _ ↦ ?_))
  rw [Real.inner_apply, mul_comm]

/-- **One-dimensional interval OLO lower bound under explicit integrability.** -/
theorem olo_coord_lower_bound_Icc_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → Ω → (Fin t → ℝ) → ℝ)
    (hplay_int : ∀ (g : Fin T → ℝ), (∀ t, |g t| ≤ L) → ∀ t : Fin T,
      Integrable (fun ω ↦ play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩)) P) :
    ∃ (g : Fin T → ℝ) (xStar : ℝ),
      (∀ t, |g t| ≤ L) ∧ xStar ∈ Set.Icc a b ∧
        L * (b - a) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∫ ω, ∑ t : Fin T,
            g t * (play t ω (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) ∂P := by
  have hb_norm : ‖b - a‖ = b - a := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  obtain ⟨g, xStar, hg, hx, hreg⟩ :=
    olo_expected_regret_lower_bound P
      (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab) hL play
      (fun g hg t ↦ hplay_int g (fun s ↦ by simpa [Real.norm_eq_abs] using hg s) t)
  refine ⟨g, xStar, fun t ↦ by simpa [Real.norm_eq_abs] using hg t, hx, ?_⟩
  rw [hb_norm] at hreg
  refine hreg.trans_eq (integral_congr_ae (ae_of_all P fun ω ↦ Finset.sum_congr rfl fun t _ ↦ ?_))
  rw [Real.inner_apply, mul_comm]

/-- **Deterministic one-dimensional interval OLO lower bound on `Set.Icc a b ⊆ ℝ`.** -/
theorem olo_deterministic_coord_lower_bound_Icc
    {a b : ℝ} (hab : a ≤ b) {T : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (play : (t : Fin T) → (Fin t → ℝ) → ℝ) :
    ∃ (g : Fin T → ℝ) (xStar : ℝ),
      (∀ t, |g t| ≤ L) ∧ xStar ∈ Set.Icc a b ∧
        L * (b - a) * Real.sqrt (2 * (T : ℝ)) / 4 ≤
          ∑ t : Fin T, g t * (play t (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) := by
  have hb_norm : ‖b - a‖ = b - a := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  obtain ⟨g, xStar, hg, hx, hreg⟩ :=
    olo_deterministic_regret_lower_bound
      (Set.right_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hab) hL play
  refine ⟨g, xStar, fun t ↦ by simpa [Real.norm_eq_abs] using hg t, hx, ?_⟩
  rw [hb_norm] at hreg
  refine hreg.trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
  rw [Real.inner_apply, mul_comm]

/-! ### Positive and sharpness witnesses -/

/-- **Positive witness on `[-1, 1] ⊆ ℝ`.** For `T = 2`, `L = 1`, and the constant zero algorithm
`play _ _ = 0`, the lower bound evaluates to `1 * (1 - (-1)) * √(2 * 2) / 4 = 1`, which is
realized by the deterministic lower bound. -/
theorem olo_lower_bound_Icc_zero_witness :
    1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((2 : ℕ) : ℝ)) / 4 = 1 ∧
      (∃ (g : Fin 2 → ℝ) (xStar : ℝ),
        (∀ t, |g t| ≤ 1) ∧ xStar ∈ Set.Icc (-1 : ℝ) 1 ∧
          (1 : ℝ) ≤ ∑ t : Fin 2, g t * ((0 : ℝ) - xStar)) := by
  have hsqrt : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
    rw [show 2 * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hval : 1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((2 : ℕ) : ℝ)) / 4 = 1 := by
    rw [hsqrt]
    norm_num
  refine ⟨hval, ?_⟩
  obtain ⟨g, xStar, hg, hx, hreg⟩ :=
    olo_deterministic_coord_lower_bound_Icc (a := (-1 : ℝ)) (b := 1) (T := 2) (L := 1)
      (by norm_num) zero_le_one (fun _ _ ↦ (0 : ℝ))
  exact ⟨g, xStar, hg, hx, hval.symm.trans_le hreg⟩

/-- **Randomized sharpness witness showing necessity of the expectation.** On `Ω = Bool` with
the uniform coin-flip measure `P = (1 / 2) δ_true + (1 / 2) δ_false`, horizon `T = 1`, domain
`[-1, 1]`, `L = 1`, and coin-flip play `play _ b _ = if b then 1 else -1`, the expected regret
lower bound `√2 / 2` holds, whereas for *every* `g` with `|g 0| ≤ 1` and *every*
`xStar ∈ [-1, 1]`, the pointwise regret falls strictly below `√2 / 2` (in fact `≤ 0`) on a `Bool`
event of probability at least `1 / 2`. -/
theorem olo_lower_bound_bool_coin_sharpness :
    let P : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)
    let play : (t : Fin 1) → Bool → (Fin t → ℝ) → ℝ := fun _ b _ ↦ if b then 1 else -1
    IsProbabilityMeasure P ∧
      (∃ (g : Fin 1 → ℝ) (xStar : ℝ),
        (∀ t, |g t| ≤ 1) ∧ xStar ∈ Set.Icc (-1 : ℝ) 1 ∧
          1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4 ≤
            ∫ b, ∑ t : Fin 1,
              g t * (play t b (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) ∂P) ∧
      (∀ (g : Fin 1 → ℝ) (xStar : ℝ),
        (∀ t, |g t| ≤ 1) → xStar ∈ Set.Icc (-1 : ℝ) 1 →
          (1 / 2 : ℝ) ≤
            P.real {b : Bool |
              ∑ t : Fin 1, g t * (play t b (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) <
                1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4} ∧
          ∃ b : Bool,
            ∑ t : Fin 1, g t * (play t b (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) ≤
              0) := by
  intro P play
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel two_ne_zero (by norm_num : (2 : ENNReal) ≠ ⊤)]
  have hmeas (g : Fin 1 → ℝ) (_ : ∀ t, |g t| ≤ 1) (t : Fin 1) :
      AEStronglyMeasurable (fun b : Bool ↦ play t b (fun j ↦ g ⟨j.val,
        lt_trans j.isLt t.isLt⟩)) P :=
    (measurable_of_countable _).aestronglyMeasurable
  have hmem (g : Fin 1 → ℝ) (_ : ∀ t, |g t| ≤ 1) (t : Fin 1) (b : Bool) :
      play t b (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) ∈ Set.Icc (-1 : ℝ) 1 := by
    cases b <;> simp [play]
  have hexp :=
    olo_coord_lower_bound_Icc P (by norm_num : (-1 : ℝ) ≤ 1) zero_le_one play hmeas hmem
  refine ⟨hP, hexp, fun g xStar _ hx ↦ ?_⟩
  have hbound_pos : 0 < 1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4 := by positivity
  have hpt (b : Bool) (hle : g 0 * ((if b then (1 : ℝ) else -1) - xStar) ≤ 0) :
      (1 / 2 : ℝ) ≤
        P.real {b' : Bool |
          ∑ t : Fin 1, g t * (play t b' (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) <
            1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4} ∧
        ∃ b' : Bool,
          ∑ t : Fin 1, g t * (play t b' (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) ≤
            0 := by
    have hb_in :
        b ∈ {b' : Bool |
          ∑ t : Fin 1, g t * (play t b' (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) <
            1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4} := by
      simpa [play, Fin.sum_univ_one] using hle.trans_lt hbound_pos
    have hmono : P {b} ≤ P {b' : Bool |
        ∑ t : Fin 1, g t * (play t b' (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) <
          1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4} :=
      measure_mono (Set.singleton_subset_iff.mpr hb_in)
    have hP_sing : P.real {b} = 1 / 2 := by
      rw [Measure.real_def]
      cases b <;> simp [P, ENNReal.toReal_inv]
    have hP_le : (1 / 2 : ℝ) ≤ P.real {b' : Bool |
        ∑ t : Fin 1, g t * (play t b' (fun j ↦ g ⟨j.val, lt_trans j.isLt t.isLt⟩) - xStar) <
          1 * (1 - (-1 : ℝ)) * Real.sqrt (2 * ((1 : ℕ) : ℝ)) / 4} := by
      rw [← hP_sing]
      exact ENNReal.toReal_mono (measure_ne_top P _) hmono
    exact ⟨hP_le, b, by simpa [play, Fin.sum_univ_one] using hle⟩
  rcases le_total (g 0) 0 with hg0 | hg0
  · refine hpt true ?_
    have hx1 : 0 ≤ 1 - xStar := sub_nonneg.mpr hx.2
    simpa using mul_nonpos_of_nonpos_of_nonneg hg0 hx1
  · refine hpt false ?_
    have hx1 : -1 - xStar ≤ 0 := sub_nonpos.mpr hx.1
    simpa using mul_nonpos_of_nonneg_of_nonpos hg0 hx1

end Optimization

end
