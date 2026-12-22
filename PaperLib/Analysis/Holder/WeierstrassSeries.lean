module

public import PaperLib.Analysis.Holder.PointwiseMonofractal
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Generalized, Takagi–van der Waerden, and Inhomogeneous Weierstrass Series

This module develops the series construction, uniform convergence, continuity, boundedness, and
uniform upper Hölder and set-oscillation bounds for generalized inhomogeneous Weierstrass series on
`ℝ`, together with their Takagi–van der Waerden tent (`takagiFunction`, built directly on the
canonical distance-to-nearest-integer function `Real.distInt`) and classical cosine
(`weierstrassFunction`) specializations for supercritical lacunary parameters `0 < 1 / b < a < 1`
and arbitrary phase sequences `φ : ℕ → ℝ`.

## Main declarations

* `Monofractal.weierstrassExponent`, `Monofractal.weierstrassExponent_mem_Ioo`,
  `Monofractal.b_rpow_neg_weierstrassExponent`,
  `Monofractal.mul_eq_rpow_one_sub_weierstrassExponent`: supercritical Weierstrass Hölder exponent
  `γ(a, b) = -log a / log b` and power identities.
* `Monofractal.genWeierstrass`, `Monofractal.takagiFunction`, `Monofractal.weierstrassFunction`:
  generalized, Takagi–van der Waerden, and cosine inhomogeneous Weierstrass series.
* `Monofractal.summable_genWeierstrassTerm`, `Monofractal.tendstoUniformly_genWeierstrass`,
  `Monofractal.continuous_genWeierstrass`, `Monofractal.abs_genWeierstrass_le`,
  `Monofractal.isBounded_range_genWeierstrass`, `Monofractal.genWeierstrassHolderConst`,
  `Monofractal.abs_genWeierstrass_sub_le`, `Monofractal.oscOn_genWeierstrass_le`,
  `Monofractal.oscOn_genWeierstrass_Icc_le`: uniform convergence, continuity, global boundedness,
  and uniform upper Hölder / set-oscillation estimates for `1`-periodic Lipschitz generators.
* `Monofractal.continuous_takagiFunction`, `Monofractal.isBounded_range_takagiFunction`,
  `Monofractal.oscOn_takagiFunction_le`, `Monofractal.continuous_weierstrassFunction`,
  `Monofractal.isBounded_range_weierstrassFunction`, `Monofractal.oscOn_weierstrassFunction_le`:
  specializations to `takagiFunction` (`L = 1`) and `weierstrassFunction` (`L = 2 * Real.pi`).

## References

* Faustin Adiceam, Volodymyr Pavlenkov, Evgeniy Zorin, *Rational Points near Monofractal Curves
  and the Strong Oscillation Principle*, arXiv:2609.16377 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace Monofractal

/-! ### 1. Supercritical lacunary parameter regime and critical Hölder exponent -/

private lemma one_lt_of_inv_lt_of_lt_one {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) : 1 < b := by
  have hb_pos : 0 < b := one_div_pos.mp hb_inv
  have hlt : 1 / b < 1 := hab.trans ha1
  exact (div_lt_one hb_pos).mp hlt

private lemma one_lt_mul_of_inv_lt {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a) :
    1 < a * b := by
  have hb_pos : 0 < b := one_div_pos.mp hb_inv
  exact (div_lt_iff₀ hb_pos).mp hab

/-- Critical Weierstrass Hölder exponent `γ(a, b) = -log a / log b`. -/
noncomputable def weierstrassExponent (a b : ℝ) : ℝ :=
  -Real.log a / Real.log b

/-- Unfolding lemma for `weierstrassExponent`. -/
theorem weierstrassExponent_def (a b : ℝ) :
    weierstrassExponent a b = -Real.log a / Real.log b :=
  rfl

/-- At `a = 1`, the critical Weierstrass exponent vanishes. -/
@[simp]
theorem weierstrassExponent_one (b : ℝ) :
    weierstrassExponent 1 b = 0 := by
  simp [weierstrassExponent_def]

/-- In the supercritical lacunary regime `0 < 1 / b < a < 1`, the critical exponent
`weierstrassExponent a b` lies strictly between `0` and `1`. -/
theorem weierstrassExponent_mem_Ioo {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) : weierstrassExponent a b ∈ Set.Ioo 0 1 := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have hb1 : 1 < b := one_lt_of_inv_lt_of_lt_one hb_inv hab ha1
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  have hloga_neg : Real.log a < 0 := Real.log_neg ha_pos ha1
  have hlog_inv : Real.log (1 / b) < Real.log a := Real.log_lt_log hb_inv hab
  rw [one_div, Real.log_inv] at hlog_inv
  rw [weierstrassExponent_def, Set.mem_Ioo]
  refine ⟨div_pos (neg_pos.mpr hloga_neg) hlogb_pos, ?_⟩
  rw [div_lt_one hlogb_pos]
  linarith

/-- For `0 < a` and `0 < b` with `b ≠ 1`, `b ^ (-weierstrassExponent a b) = a`. -/
theorem b_rpow_neg_weierstrassExponent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≠ 1) :
    b ^ (-weierstrassExponent a b) = a := by
  have hlogb_ne : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb hb1
  rw [weierstrassExponent_def, neg_div, neg_neg, Real.rpow_def_of_pos hb,
    mul_div_cancel₀ _ hlogb_ne, Real.exp_log ha]

/-- For `0 < a` and `0 < b` with `b ≠ 1`, `a * b = b ^ (1 - weierstrassExponent a b)`. -/
theorem mul_eq_rpow_one_sub_weierstrassExponent {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hb1 : b ≠ 1) : a * b = b ^ (1 - weierstrassExponent a b) := by
  rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_one,
    b_rpow_neg_weierstrassExponent ha hb hb1, mul_comm]

/-! ### 2. Generalized, Takagi–van der Waerden, and cosine Weierstrass series -/

/-- Generalized inhomogeneous Weierstrass series `∑' m : ℕ, a ^ m * g (b ^ m * x + φ m)` generated
by a profile `g : ℝ → ℝ`, scaling parameter `a`, lacunarity `b`, and phase sequence `φ : ℕ → ℝ`. -/
noncomputable def genWeierstrass (g : ℝ → ℝ) (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, a ^ m * g (b ^ m * x + φ m)

/-- Unfolding lemma for `genWeierstrass`. -/
theorem genWeierstrass_def (g : ℝ → ℝ) (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    genWeierstrass g a b φ x = ∑' m : ℕ, a ^ m * g (b ^ m * x + φ m) :=
  rfl

/-- At `a = 0`, only the `m = 0` mode survives in `genWeierstrass`. -/
@[simp]
theorem genWeierstrass_zero_scale (g : ℝ → ℝ) (b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    genWeierstrass g 0 b φ x = g (x + φ 0) := by
  rw [genWeierstrass_def, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

/-- Inhomogeneous Takagi–van der Waerden function `genWeierstrass Real.distInt a b φ`. -/
noncomputable def takagiFunction (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  genWeierstrass Real.distInt a b φ x

/-- Unfolding lemma for `takagiFunction`. -/
theorem takagiFunction_def (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    takagiFunction a b φ x = genWeierstrass Real.distInt a b φ x :=
  rfl

/-- Series expansion of `takagiFunction`. -/
theorem takagiFunction_eq_tsum (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    takagiFunction a b φ x = ∑' m : ℕ, a ^ m * Real.distInt (b ^ m * x + φ m) :=
  rfl

/-- At `a = 0`, `takagiFunction 0 b φ x` reduces to `Real.distInt (x + φ 0)`. -/
@[simp]
theorem takagiFunction_zero_scale (b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    takagiFunction 0 b φ x = Real.distInt (x + φ 0) :=
  genWeierstrass_zero_scale Real.distInt b φ x

/-- Classical inhomogeneous Weierstrass cosine function
`genWeierstrass (fun t ↦ Real.cos (2 * Real.pi * t)) a b φ`. -/
noncomputable def weierstrassFunction (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  genWeierstrass (fun t ↦ Real.cos (2 * Real.pi * t)) a b φ x

/-- Unfolding lemma for `weierstrassFunction`. -/
theorem weierstrassFunction_def (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    weierstrassFunction a b φ x = genWeierstrass (fun t ↦ Real.cos (2 * Real.pi * t)) a b φ x :=
  rfl

/-- Series expansion of `weierstrassFunction`. -/
theorem weierstrassFunction_eq_tsum (a b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    weierstrassFunction a b φ x =
      ∑' m : ℕ, a ^ m * Real.cos (2 * Real.pi * (b ^ m * x + φ m)) :=
  rfl

/-- At `a = 0`, `weierstrassFunction 0 b φ x` reduces to `Real.cos (2 * Real.pi * (x + φ 0))`. -/
@[simp]
theorem weierstrassFunction_zero_scale (b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    weierstrassFunction 0 b φ x = Real.cos (2 * Real.pi * (x + φ 0)) :=
  genWeierstrass_zero_scale (fun t ↦ Real.cos (2 * Real.pi * t)) b φ x

/-! ### 3. Uniform convergence and upper oscillation bounds -/

private lemma periodic_distInt : Function.Periodic Real.distInt 1 :=
  Real.distInt_add_one

private lemma lipschitzWith_distInt : LipschitzWith 1 Real.distInt := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  have hle : ∀ a b : ℝ, Real.distInt a - Real.distInt b ≤ |a - b| := fun a b ↦ by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq b
    have h1 : Real.distInt a ≤ |a - m| := Real.distInt_le_abs_sub_int a m
    have h2 : |a - m| ≤ |a - b| + |b - m| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a - b) (b - m)
    linarith
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa [abs_sub_comm] using hle y x⟩

private lemma periodic_cos_two_pi :
    Function.Periodic (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 1 := by
  intro t
  dsimp only
  have h : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma lipschitzWith_cos_two_pi :
    LipschitzWith ⟨2 * Real.pi, by positivity⟩ (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq]
  change |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| ≤ 2 * Real.pi * |x - y|
  calc
    |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)|
      ≤ |2 * Real.pi * x - 2 * Real.pi * y| := Real.abs_cos_sub_cos_le _ _
    _ = |2 * Real.pi * (x - y)| := by congr 1; ring
    _ = |2 * Real.pi| * |x - y| := abs_mul _ _
    _ = 2 * Real.pi * |x - y| := by rw [abs_of_nonneg (by positivity)]

private lemma periodic_sub_intCast {g : ℝ → ℝ} (hper : Function.Periodic g 1) (t : ℝ) (k : ℤ) :
    g (t - k) = g t := by
  simpa only [zsmul_one, sub_eq_add_neg] using hper.sub_zsmul_eq (x := t) k

private lemma exists_sup_bound_of_periodic_continuous {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (hcont : Continuous g) :
    0 ≤ sSup ((fun t ↦ |g t|) '' Set.Icc 0 1) ∧
      ∀ t : ℝ, |g t| ≤ sSup ((fun t ↦ |g t|) '' Set.Icc 0 1) := by
  let S : Set ℝ := (fun t ↦ |g t|) '' Set.Icc 0 1
  have hK : IsCompact S := isCompact_Icc.image hcont.abs
  have h0_mem : |g 0| ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨(abs_nonneg (g 0)).trans (le_csSup hK.bddAbove h0_mem), fun t ↦ ?_⟩
  let s : ℝ := t - ⌊t⌋
  have hs_Icc : s ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hgs : g s = g t := periodic_sub_intCast hper t ⌊t⌋
  rw [← hgs]
  exact le_csSup hK.bddAbove ⟨s, hs_Icc, rfl⟩

private lemma abs_sub_le_half_lipschitz_of_periodic {g : ℝ → ℝ} {L : NNReal}
    (hper : Function.Periodic g 1) (hlip : LipschitzWith L g) (u v : ℝ) :
    |g u - g v| ≤ (L : ℝ) / 2 := by
  let d : ℝ := u - v
  obtain ⟨k, hdk⟩ := Real.exists_int_distInt_eq d
  have hgu : g (u - k) = g u := periodic_sub_intCast hper u k
  calc
    |g u - g v| = |g (u - k) - g v| := by rw [hgu]
    _ = dist (g (u - k)) (g v) := (Real.dist_eq _ _).symm
    _ ≤ (L : ℝ) * dist (u - k) v := hlip.dist_le_mul (u - k) v
    _ = (L : ℝ) * |d - k| := by
      rw [Real.dist_eq]
      congr 2
      dsimp [d]
      ring
    _ = (L : ℝ) * Real.distInt d := by rw [← hdk]
    _ ≤ (L : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (Real.distInt_le_half d) L.coe_nonneg
    _ = (L : ℝ) / 2 := by ring

/-- When `|a| < 1` and `g` is `1`-periodic and continuous, the terms of `genWeierstrass g a b φ x`
are absolutely summable at every `x : ℝ`. -/
theorem summable_genWeierstrassTerm {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (hcont : Continuous g) {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    Summable (fun m : ℕ ↦ a ^ m * g (b ^ m * x + φ m)) := by
  obtain ⟨hM0, hM⟩ := exists_sup_bound_of_periodic_continuous hper hcont
  let M : ℝ := sSup ((fun t ↦ |g t|) '' Set.Icc 0 1)
  have hsum : Summable (fun m : ℕ ↦ M * |a| ^ m) :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left M
  refine hsum.of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (abs_nonneg a) m)

/-- Uniform convergence on `ℝ` of the partial sums of `genWeierstrass g a b φ` when `|a| < 1` and
`g` is `1`-periodic and continuous. -/
theorem tendstoUniformly_genWeierstrass {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (hcont : Continuous g) {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    TendstoUniformly (fun N x ↦ ∑ m ∈ Finset.range N, a ^ m * g (b ^ m * x + φ m))
      (genWeierstrass g a b φ) Filter.atTop := by
  obtain ⟨_, hM⟩ := exists_sup_bound_of_periodic_continuous hper hcont
  let M : ℝ := sSup ((fun t ↦ |g t|) '' Set.Icc 0 1)
  have hsum : Summable (fun m : ℕ ↦ M * |a| ^ m) :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left M
  exact tendstoUniformly_tsum_nat hsum fun m x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (abs_nonneg a) m)

/-- Global continuity of `genWeierstrass g a b φ` when `|a| < 1` and `g` is `1`-periodic and
continuous. -/
theorem continuous_genWeierstrass {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (hcont : Continuous g) {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    Continuous (genWeierstrass g a b φ) := by
  obtain ⟨_, hM⟩ := exists_sup_bound_of_periodic_continuous hper hcont
  let M : ℝ := sSup ((fun t ↦ |g t|) '' Set.Icc 0 1)
  have hsum : Summable (fun m : ℕ ↦ M * |a| ^ m) :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left M
  refine continuous_tsum (fun m ↦ by fun_prop) hsum fun m x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (abs_nonneg a) m)

/-- Global `L^∞` bound `|genWeierstrass g a b φ x| ≤ (sSup_{t ∈ [0, 1]} |g t|) / (1 - |a|)` for
`|a| < 1` and `1`-periodic continuous `g`. -/
theorem abs_genWeierstrass_le {g : ℝ → ℝ} (hper : Function.Periodic g 1) (hcont : Continuous g)
    {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) (x : ℝ) :
    |genWeierstrass g a b φ x| ≤
      sSup ((fun t ↦ |g t|) '' Set.Icc 0 1) / (1 - |a|) := by
  obtain ⟨_, hM⟩ := exists_sup_bound_of_periodic_continuous hper hcont
  let M : ℝ := sSup ((fun t ↦ |g t|) '' Set.Icc 0 1)
  have hsum_term := summable_genWeierstrassTerm hper hcont ha b φ x
  have hsum_geom : Summable (fun m : ℕ ↦ M * |a| ^ m) :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left M
  rw [genWeierstrass_def, ← Real.norm_eq_abs]
  calc
    ‖∑' m : ℕ, a ^ m * g (b ^ m * x + φ m)‖
      ≤ ∑' m : ℕ, ‖a ^ m * g (b ^ m * x + φ m)‖ := norm_tsum_le_tsum_norm hsum_term.norm
    _ ≤ ∑' m : ℕ, M * |a| ^ m := hsum_term.norm.tsum_le_tsum (fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (abs_nonneg a) m)) hsum_geom
    _ = M * ∑' m : ℕ, |a| ^ m := tsum_mul_left
    _ = M * (1 - |a|)⁻¹ := by rw [tsum_geometric_of_lt_one (abs_nonneg a) ha]
    _ = M / (1 - |a|) := div_eq_mul_inv M (1 - |a|)

/-- Boundedness of the global range of `genWeierstrass g a b φ` when `|a| < 1` and `g` is
`1`-periodic and continuous. -/
theorem isBounded_range_genWeierstrass {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (hcont : Continuous g) {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    Bornology.IsBounded (Set.range (genWeierstrass g a b φ)) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨sSup ((fun t ↦ |g t|) '' Set.Icc 0 1) / (1 - |a|), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [Real.norm_eq_abs]
  exact abs_genWeierstrass_le hper hcont ha b φ x

/-- Explicit upper Hölder constant `L * (a * b / (a * b - 1) + 1 / (2 * (1 - a)))` for
`genWeierstrass` generated by an `L`-Lipschitz `1`-periodic profile. -/
noncomputable def genWeierstrassHolderConst (L a b : ℝ) : ℝ :=
  L * (a * b / (a * b - 1) + 1 / (2 * (1 - a)))

/-- Unfolding lemma for `genWeierstrassHolderConst`. -/
theorem genWeierstrassHolderConst_def (L a b : ℝ) :
    genWeierstrassHolderConst L a b = L * (a * b / (a * b - 1) + 1 / (2 * (1 - a))) :=
  rfl

/-- At `L = 0`, the upper Hölder constant vanishes. -/
@[simp]
theorem genWeierstrassHolderConst_zero (a b : ℝ) :
    genWeierstrassHolderConst 0 a b = 0 := by
  simp [genWeierstrassHolderConst_def]

/-- Whenever `0 ≤ L` and `0 < 1 / b < a < 1`, `genWeierstrassHolderConst L a b` is nonnegative
(and strictly positive when `0 < L`). -/
theorem genWeierstrassHolderConst_nonneg {L a b : ℝ} (hL : 0 ≤ L) (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) :
    0 ≤ genWeierstrassHolderConst L a b := by
  have hab1 : 1 < a * b := one_lt_mul_of_inv_lt hb_inv hab
  have hab_sub : 0 < a * b - 1 := sub_pos.mpr hab1
  have ha_sub : 0 < 1 - a := sub_pos.mpr ha1
  rw [genWeierstrassHolderConst_def]
  positivity

/-- Whenever `0 < L` and `0 < 1 / b < a < 1`, `genWeierstrassHolderConst L a b > 0`. -/
theorem genWeierstrassHolderConst_pos {L a b : ℝ} (hL : 0 < L) (hb_inv : 0 < 1 / b)
    (hab : 1 / b < a) (ha1 : a < 1) :
    0 < genWeierstrassHolderConst L a b := by
  have hab1 : 1 < a * b := one_lt_mul_of_inv_lt hb_inv hab
  have hab_sub : 0 < a * b - 1 := sub_pos.mpr hab1
  have ha_sub : 0 < 1 - a := sub_pos.mpr ha1
  rw [genWeierstrassHolderConst_def]
  positivity

private lemma exists_nat_scale_of_mem_Ioc {b h : ℝ} (hb1 : 1 < b) (hh : h ∈ Set.Ioc 0 1) :
    ∃ n : ℕ, (b ^ (n + 1))⁻¹ < h ∧ h ≤ (b ^ n)⁻¹ := by
  have hb_pos : 0 < b := zero_lt_one.trans hb1
  have hlogb_pos : 0 < Real.log b := Real.log_pos hb1
  have hlogh_nonpos : Real.log h ≤ 0 := Real.log_nonpos hh.1.le hh.2
  let t : ℝ := -Real.log h / Real.log b
  have ht_nonneg : 0 ≤ t := div_nonneg (neg_nonneg.mpr hlogh_nonpos) hlogb_pos.le
  let n : ℕ := ⌊t⌋₊
  refine ⟨n, ?_, ?_⟩
  · have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hlog_lt : -Real.log h < ((n : ℝ) + 1) * Real.log b :=
      (div_lt_iff₀ hlogb_pos).mp ht_lt
    have hlog_gt : Real.log ((b ^ (n + 1))⁻¹) < Real.log h := by
      rw [Real.log_inv, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_lt_log_iff (by positivity) hh.1).mp hlog_gt
  · have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht_nonneg
    have hlog_le : (n : ℝ) * Real.log b ≤ -Real.log h :=
      (le_div_iff₀ hlogb_pos).mp hn_le
    have hlog_ge : Real.log h ≤ Real.log ((b ^ n)⁻¹) := by
      rw [Real.log_inv, Real.log_pow]
      linarith
    exact (Real.log_le_log_iff hh.1 (by positivity)).mp hlog_ge

/-- Uniform pairwise upper Hölder bound for `genWeierstrass g a b φ` across all phase sequences `φ`
when `0 < 1 / b < a < 1` and `g` is `1`-periodic and `L`-Lipschitz: for all `x, y : ℝ` with
`|x - y| ≤ 1`, `|genWeierstrass g a b φ x - genWeierstrass g a b φ y|` is at most
`genWeierstrassHolderConst L a b * |x - y| ^ weierstrassExponent a b`. -/
theorem abs_genWeierstrass_sub_le {g : ℝ → ℝ} {L : NNReal} (hper : Function.Periodic g 1)
    (hlip : LipschitzWith L g) {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a) (ha1 : a < 1)
    (φ : ℕ → ℝ) {x y : ℝ} (hxy : |x - y| ≤ 1) :
    |genWeierstrass g a b φ x - genWeierstrass g a b φ y| ≤
      genWeierstrassHolderConst (L : ℝ) a b * |x - y| ^ weierstrassExponent a b := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have hb_pos : 0 < b := one_div_pos.mp hb_inv
  have hb1 : 1 < b := one_lt_of_inv_lt_of_lt_one hb_inv hab ha1
  have hab1 : 1 < a * b := one_lt_mul_of_inv_lt hb_inv hab
  have hγ : weierstrassExponent a b ∈ Set.Ioo 0 1 := weierstrassExponent_mem_Ioo hb_inv hab ha1
  let γ : ℝ := weierstrassExponent a b
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_pos]; exact ha1
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hγ.1.ne']
  · let h : ℝ := |x - y|
    have hh_pos : 0 < h := abs_sub_pos.mpr hne
    obtain ⟨n, hn_lo, hn_hi⟩ := exists_nat_scale_of_mem_Ioc hb1 ⟨hh_pos, hxy⟩
    let d : ℕ → ℝ := fun m ↦ a ^ m * (g (b ^ m * x + φ m) - g (b ^ m * y + φ m))
    have hsum_x := summable_genWeierstrassTerm hper hlip.continuous ha_abs b φ x
    have hsum_y := summable_genWeierstrassTerm hper hlip.continuous ha_abs b φ y
    have hd_eq : ∀ m, a ^ m * g (b ^ m * x + φ m) - a ^ m * g (b ^ m * y + φ m) = d m :=
      fun m ↦ (mul_sub _ _ _).symm
    have hsum_d : Summable d := by
      simpa only [hd_eq] using hsum_x.sub hsum_y
    have hsub_tsum : genWeierstrass g a b φ x - genWeierstrass g a b φ y = ∑' m : ℕ, d m := by
      rw [genWeierstrass_def, genWeierstrass_def, ← hsum_x.tsum_sub hsum_y]
      simp_rw [hd_eq]
    rw [hsub_tsum, ← hsum_d.sum_add_tsum_nat_add (n + 1)]
    have hhead_term : ∀ m : ℕ, |d m| ≤ (L : ℝ) * h * (a * b) ^ m := by
      intro m
      have hlip_m : |g (b ^ m * x + φ m) - g (b ^ m * y + φ m)| ≤ (L : ℝ) * (b ^ m * h) := by
        calc
          |g (b ^ m * x + φ m) - g (b ^ m * y + φ m)|
            = dist (g (b ^ m * x + φ m)) (g (b ^ m * y + φ m)) := (Real.dist_eq _ _).symm
          _ ≤ (L : ℝ) * dist (b ^ m * x + φ m) (b ^ m * y + φ m) := hlip.dist_le_mul _ _
          _ = (L : ℝ) * |b ^ m * (x - y)| := by
            rw [Real.dist_eq]
            congr 2
            ring
          _ = (L : ℝ) * (b ^ m * h) := by
            rw [abs_mul, abs_of_pos (pow_pos hb_pos m)]
      calc
        |d m| = a ^ m * |g (b ^ m * x + φ m) - g (b ^ m * y + φ m)| := by
          dsimp [d]
          rw [abs_mul, abs_of_pos (pow_pos ha_pos m)]
        _ ≤ a ^ m * ((L : ℝ) * (b ^ m * h)) :=
          mul_le_mul_of_nonneg_left hlip_m (pow_nonneg ha_pos.le m)
        _ = (L : ℝ) * h * (a * b) ^ m := by rw [mul_pow]; ring
    have htail_term : ∀ k : ℕ, |d (k + (n + 1))| ≤ ((L : ℝ) / 2 * a ^ (n + 1)) * a ^ k := by
      intro k
      have hhalf := abs_sub_le_half_lipschitz_of_periodic hper hlip
        (b ^ (k + (n + 1)) * x + φ (k + (n + 1))) (b ^ (k + (n + 1)) * y + φ (k + (n + 1)))
      calc
        |d (k + (n + 1))|
          = a ^ (k + (n + 1)) *
              |g (b ^ (k + (n + 1)) * x + φ (k + (n + 1))) -
                g (b ^ (k + (n + 1)) * y + φ (k + (n + 1)))| := by
            dsimp [d]
            rw [abs_mul, abs_of_pos (pow_pos ha_pos _)]
        _ ≤ a ^ (k + (n + 1)) * ((L : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hhalf (pow_nonneg ha_pos.le _)
        _ = ((L : ℝ) / 2 * a ^ (n + 1)) * a ^ k := by rw [pow_add]; ring
    have hhead_le :
        |∑ m ∈ Finset.range (n + 1), d m| ≤
          (L : ℝ) * (a * b / (a * b - 1)) * (h * (a * b) ^ n) := by
      have hgeom := geom_sum_eq (x := a * b) hab1.ne' (n + 1)
      have hab_sub_pos : 0 < a * b - 1 := sub_pos.mpr hab1
      have hsum_geom_le : ∑ m ∈ Finset.range (n + 1), (a * b) ^ m ≤
          a * b / (a * b - 1) * (a * b) ^ n := by
        rw [hgeom, div_le_iff₀ hab_sub_pos]
        have h1 : a * b / (a * b - 1) * (a * b) ^ n * (a * b - 1) = (a * b) ^ (n + 1) := by
          rw [pow_succ']
          field_simp [hab_sub_pos.ne']
        linarith
      calc
        |∑ m ∈ Finset.range (n + 1), d m|
          ≤ ∑ m ∈ Finset.range (n + 1), |d m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range (n + 1), (L : ℝ) * h * (a * b) ^ m :=
          Finset.sum_le_sum fun m _ ↦ hhead_term m
        _ = (L : ℝ) * h * ∑ m ∈ Finset.range (n + 1), (a * b) ^ m := (Finset.mul_sum _ _ _).symm
        _ ≤ (L : ℝ) * h * (a * b / (a * b - 1) * (a * b) ^ n) :=
          mul_le_mul_of_nonneg_left hsum_geom_le (mul_nonneg L.coe_nonneg hh_pos.le)
        _ = (L : ℝ) * (a * b / (a * b - 1)) * (h * (a * b) ^ n) := by ring
    have htail_le :
        |∑' k : ℕ, d (k + (n + 1))| ≤ (L : ℝ) * (1 / (2 * (1 - a))) * a ^ (n + 1) := by
      have hsum_shift : Summable (fun k : ℕ ↦ d (k + (n + 1))) :=
        (summable_nat_add_iff (n + 1)).mpr hsum_d
      have hsum_geom_a : Summable (fun k : ℕ ↦ ((L : ℝ) / 2 * a ^ (n + 1)) * a ^ k) :=
        (summable_geometric_of_lt_one ha_pos.le ha1).mul_left _
      rw [← Real.norm_eq_abs]
      calc
        ‖∑' k : ℕ, d (k + (n + 1))‖
          ≤ ∑' k : ℕ, ‖d (k + (n + 1))‖ := norm_tsum_le_tsum_norm hsum_shift.norm
        _ ≤ ∑' k : ℕ, ((L : ℝ) / 2 * a ^ (n + 1)) * a ^ k :=
          hsum_shift.norm.tsum_le_tsum (fun k ↦ by
            rw [Real.norm_eq_abs]
            exact htail_term k) hsum_geom_a
        _ = ((L : ℝ) / 2 * a ^ (n + 1)) * ∑' k : ℕ, a ^ k := tsum_mul_left
        _ = ((L : ℝ) / 2 * a ^ (n + 1)) * (1 - a)⁻¹ := by
          rw [tsum_geometric_of_lt_one ha_pos.le ha1]
        _ = (L : ℝ) * (1 / (2 * (1 - a))) * a ^ (n + 1) := by
          have ha_sub_ne : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
          field_simp [ha_sub_ne]
    have hscale_head : h * (a * b) ^ n ≤ h ^ γ := by
      have hab_eq : a * b = b ^ (1 - γ) :=
        mul_eq_rpow_one_sub_weierstrassExponent ha_pos hb_pos hb1.ne'
      have hexp_nonpos : γ - 1 ≤ 0 := sub_nonpos.mpr hγ.2.le
      have hrpow_rev : ((b ^ n)⁻¹) ^ (γ - 1) ≤ h ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hh_pos hn_hi hexp_nonpos
      have hbn_eq : (a * b) ^ n = ((b ^ n)⁻¹) ^ (γ - 1) := by
        rw [hab_eq, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le,
          Real.inv_rpow (pow_nonneg hb_pos.le n), ← Real.rpow_natCast b n,
          ← Real.rpow_neg (Real.rpow_nonneg hb_pos.le n), ← Real.rpow_mul hb_pos.le]
        congr 1
        ring
      calc
        h * (a * b) ^ n = h * ((b ^ n)⁻¹) ^ (γ - 1) := by rw [hbn_eq]
        _ ≤ h * h ^ (γ - 1) := mul_le_mul_of_nonneg_left hrpow_rev hh_pos.le
        _ = h ^ (1 : ℝ) * h ^ (γ - 1) := by rw [Real.rpow_one]
        _ = h ^ (1 + (γ - 1)) := (Real.rpow_add hh_pos 1 (γ - 1)).symm
        _ = h ^ γ := by ring_nf
    have hscale_tail : a ^ (n + 1) ≤ h ^ γ := by
      have ha_eq : a = b ^ (-γ) :=
        (b_rpow_neg_weierstrassExponent ha_pos hb_pos hb1.ne').symm
      have han_eq : a ^ (n + 1) = ((b ^ (n + 1))⁻¹) ^ γ := by
        rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le,
          Real.inv_rpow (pow_nonneg hb_pos.le _), ← Real.rpow_natCast b (n + 1),
          ← Real.rpow_neg (Real.rpow_nonneg hb_pos.le _), ← Real.rpow_mul hb_pos.le]
        congr 1
        ring
      rw [han_eq]
      exact Real.rpow_le_rpow (by positivity) hn_lo.le hγ.1.le
    have hab_sub_pos : 0 < a * b - 1 := sub_pos.mpr hab1
    have ha_sub_pos : 0 < 1 - a := sub_pos.mpr ha1
    calc
      |(∑ m ∈ Finset.range (n + 1), d m) + ∑' k : ℕ, d (k + (n + 1))|
        ≤ |∑ m ∈ Finset.range (n + 1), d m| + |∑' k : ℕ, d (k + (n + 1))| := abs_add_le _ _
      _ ≤ (L : ℝ) * (a * b / (a * b - 1)) * (h * (a * b) ^ n) +
            (L : ℝ) * (1 / (2 * (1 - a))) * a ^ (n + 1) := add_le_add hhead_le htail_le
      _ ≤ (L : ℝ) * (a * b / (a * b - 1)) * h ^ γ +
            (L : ℝ) * (1 / (2 * (1 - a))) * h ^ γ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hscale_head (by positivity))
          (mul_le_mul_of_nonneg_left hscale_tail (by positivity))
      _ = genWeierstrassHolderConst (L : ℝ) a b * h ^ γ := by
        rw [genWeierstrassHolderConst_def]
        ring

/-- Uniform upper set oscillation bound for `genWeierstrass g a b φ` on any bounded order-connected
subinterval `J ⊆ ℝ` with `0 < |J| ≤ 1`. -/
theorem oscOn_genWeierstrass_le {g : ℝ → ℝ} {L : NNReal} (hper : Function.Periodic g 1)
    (hlip : LipschitzWith L g) {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a) (ha1 : a < 1)
    (φ : ℕ → ℝ) {J : Set ℝ} (hJ_bdd : Bornology.IsBounded J) (hJO : J.OrdConnected)
    (hJ_pos : 0 < MeasureTheory.volume.real J) (hJ_le : MeasureTheory.volume.real J ≤ 1) :
    oscOn (genWeierstrass g a b φ) J ≤
      genWeierstrassHolderConst (L : ℝ) a b *
        MeasureTheory.volume.real J ^ weierstrassExponent a b := by
  have ha_pos : 0 < a := hb_inv.trans hab
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha_pos]; exact ha1
  have hγ : weierstrassExponent a b ∈ Set.Ioo 0 1 := weierstrassExponent_mem_Ioo hb_inv hab ha1
  have hne : J.Nonempty := by
    rcases J.eq_empty_or_nonempty with rfl | hne
    · rw [MeasureTheory.measureReal_def, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hJ_pos
      exact (lt_irrefl 0 hJ_pos).elim
    · exact hne
  have hvol : MeasureTheory.volume.real J = sSup J - sInf J :=
    volume_real_ordConnected_eq hJ_bdd hJO hne
  have hbdd_img : Bornology.IsBounded (genWeierstrass g a b φ '' J) :=
    (isBounded_range_genWeierstrass hper hlip.continuous ha_abs b φ).subset
      (Set.image_subset_range _ _)
  have hC_nonneg : 0 ≤ genWeierstrassHolderConst (L : ℝ) a b :=
    genWeierstrassHolderConst_nonneg L.coe_nonneg hb_inv hab ha1
  rw [oscOn_le_iff hbdd_img (mul_nonneg hC_nonneg (Real.rpow_nonneg hJ_pos.le _))]
  intro x hx y hy
  have hx_Icc : x ∈ Set.Icc (sInf J) (sSup J) :=
    subset_Icc_csInf_csSup hJ_bdd.bddBelow hJ_bdd.bddAbove hx
  have hy_Icc : y ∈ Set.Icc (sInf J) (sSup J) :=
    subset_Icc_csInf_csSup hJ_bdd.bddBelow hJ_bdd.bddAbove hy
  have hxy_le_vol : |x - y| ≤ MeasureTheory.volume.real J := by
    rw [hvol]
    exact abs_sub_le_iff.mpr ⟨by linarith [hx_Icc.2, hy_Icc.1], by linarith [hy_Icc.2, hx_Icc.1]⟩
  calc
    |genWeierstrass g a b φ x - genWeierstrass g a b φ y|
      ≤ genWeierstrassHolderConst (L : ℝ) a b * |x - y| ^ weierstrassExponent a b :=
      abs_genWeierstrass_sub_le hper hlip hb_inv hab ha1 φ (hxy_le_vol.trans hJ_le)
    _ ≤ genWeierstrassHolderConst (L : ℝ) a b *
          MeasureTheory.volume.real J ^ weierstrassExponent a b :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hxy_le_vol hγ.1.le) hC_nonneg

/-- Closed-interval specialization of `oscOn_genWeierstrass_le` on `[u, v]` with `0 < v - u ≤ 1`. -/
theorem oscOn_genWeierstrass_Icc_le {g : ℝ → ℝ} {L : NNReal} (hper : Function.Periodic g 1)
    (hlip : LipschitzWith L g) {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a) (ha1 : a < 1)
    (φ : ℕ → ℝ) {u v : ℝ} (huv : u < v) (hvu : v - u ≤ 1) :
    oscOn (genWeierstrass g a b φ) (Set.Icc u v) ≤
      genWeierstrassHolderConst (L : ℝ) a b * (v - u) ^ weierstrassExponent a b := by
  have hvol : MeasureTheory.volume.real (Set.Icc u v) = v - u := Real.volume_real_Icc_of_le huv.le
  have h := oscOn_genWeierstrass_le hper hlip hb_inv hab ha1 φ
    isCompact_Icc.isBounded Set.ordConnected_Icc (hvol.symm ▸ sub_pos.mpr huv) (hvol.symm ▸ hvu)
  rwa [hvol] at h

/-- Global continuity of `takagiFunction a b φ` on `ℝ` whenever `|a| < 1`. -/
theorem continuous_takagiFunction {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    Continuous (takagiFunction a b φ) :=
  continuous_genWeierstrass periodic_distInt Real.continuous_distInt ha b φ

/-- Boundedness of the global range of `takagiFunction a b φ` whenever `|a| < 1`. -/
theorem isBounded_range_takagiFunction {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    Bornology.IsBounded (Set.range (takagiFunction a b φ)) :=
  isBounded_range_genWeierstrass periodic_distInt Real.continuous_distInt ha b φ

/-- Uniform upper oscillation bound for the inhomogeneous Takagi–van der Waerden function
`takagiFunction a b φ` with Lipschitz constant `L = 1`. -/
theorem oscOn_takagiFunction_le {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a) (ha1 : a < 1)
    (φ : ℕ → ℝ) {J : Set ℝ} (hJ_bdd : Bornology.IsBounded J) (hJO : J.OrdConnected)
    (hJ_pos : 0 < MeasureTheory.volume.real J) (hJ_le : MeasureTheory.volume.real J ≤ 1) :
    oscOn (takagiFunction a b φ) J ≤
      genWeierstrassHolderConst 1 a b *
        MeasureTheory.volume.real J ^ weierstrassExponent a b := by
  have hfun : takagiFunction a b φ = genWeierstrass Real.distInt a b φ := rfl
  rw [hfun]
  have h := oscOn_genWeierstrass_le periodic_distInt lipschitzWith_distInt hb_inv hab ha1 φ
    hJ_bdd hJO hJ_pos hJ_le
  rwa [NNReal.coe_one] at h

/-- Global continuity of `weierstrassFunction a b φ` on `ℝ` whenever `|a| < 1`. -/
theorem continuous_weierstrassFunction {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    Continuous (weierstrassFunction a b φ) :=
  continuous_genWeierstrass periodic_cos_two_pi lipschitzWith_cos_two_pi.continuous ha b φ

/-- Boundedness of the global range of `weierstrassFunction a b φ` whenever `|a| < 1`. -/
theorem isBounded_range_weierstrassFunction {a : ℝ} (ha : |a| < 1) (b : ℝ) (φ : ℕ → ℝ) :
    Bornology.IsBounded (Set.range (weierstrassFunction a b φ)) :=
  isBounded_range_genWeierstrass periodic_cos_two_pi lipschitzWith_cos_two_pi.continuous ha b φ

/-- Uniform upper oscillation bound for the inhomogeneous Weierstrass cosine function
`weierstrassFunction a b φ` with Lipschitz constant `L = 2 * Real.pi`. -/
theorem oscOn_weierstrassFunction_le {a b : ℝ} (hb_inv : 0 < 1 / b) (hab : 1 / b < a)
    (ha1 : a < 1) (φ : ℕ → ℝ) {J : Set ℝ} (hJ_bdd : Bornology.IsBounded J) (hJO : J.OrdConnected)
    (hJ_pos : 0 < MeasureTheory.volume.real J) (hJ_le : MeasureTheory.volume.real J ≤ 1) :
    oscOn (weierstrassFunction a b φ) J ≤
      genWeierstrassHolderConst (2 * Real.pi) a b *
        MeasureTheory.volume.real J ^ weierstrassExponent a b := by
  have hfun :
      weierstrassFunction a b φ = genWeierstrass (fun t ↦ Real.cos (2 * Real.pi * t)) a b φ := rfl
  rw [hfun]
  exact oscOn_genWeierstrass_le periodic_cos_two_pi lipschitzWith_cos_two_pi hb_inv hab ha1 φ
    hJ_bdd hJO hJ_pos hJ_le

end Monofractal
