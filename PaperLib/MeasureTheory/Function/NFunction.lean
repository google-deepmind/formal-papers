module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Real-Valued $N$-Functions, Simonenko Indices, and Fukagai–Narukawa Scaling

Real-valued Krasnosel'skii–Rutickii $N$-functions `Φ : ℝ → ℝ`, their inverses `nFunctionInv Φ`,
real Legendre–Fenchel complements `nComplement Φ`, density-generated $N$-functions
`nFunctionOfDensity ϕ`, Simonenko bounds, Fukagai–Narukawa scaling, and the bridge to
`PaperLib.MeasureTheory.Function.OrliczSpace`.

## Main declarations
* `IsNFunction`, `nFunctionInv`, `toYoungFunction`, `nComplement`, `IsNFunction.isYoungFunction`,
  `IsNFunction.nComplement`, `toYoungFunction_nComplement`, `satisfiesDelta2_toYoungFunction_iff`.
* `nFunctionOfDensity`, `IsNFunctionDensity`, `IsNFunctionDensity.isNFunction`,
  `HasSimonenkoBounds`, `simonenkoLower`, `simonenkoUpper`, `HasScalingBounds`,
  `IsNFunctionDensity.hasScalingBounds`, `HasScalingBounds.satisfiesDelta2`,
  `HasScalingBounds.nFunctionInv_mul_bounds`, `HasScalingBounds.hasScalingBounds_nComplement`,
  `IsNFunctionDensity.nComplement_mul_density_le`, `IsNFunctionDensity.nComplement_density_mul_le`.
* `luxemburgNorm`, `integral_norm_mul_le_two_mul_luxemburgNorm`,
  `integral_div_luxemburgNorm_eq_one`, `simonenkoLower_luxemburgNorm_le_integral`,
  `integral_le_simonenkoUpper_luxemburgNorm`, plus positive and negative witnesses.

## References

* Lucas da Silva, Marco Souto, *A Generalized Choquard equation with weighted anisotropic
  Stein-Weiss potential on nonreflexive Orlicz-Sobolev Spaces*, arXiv:2301.08899 (2023) (source
  licensed under CC0 1.0).
-/

public noncomputable section
open Filter Set Topology intervalIntegral
open scoped ENNReal NNReal
namespace MeasureTheory

section NFunctionBasics

/-- A real-valued function `Φ : ℝ → ℝ` is an *$N$-function* (Krasnosel'skii–Rutickii) if it is
even, convex on `ℝ`, vanishes solely at `0`, satisfies `Φ(t) / t → 0` as `t → 0⁺`, and
`Φ(t) / t → +∞` as `t → +∞`. -/
def IsNFunction (Φ : ℝ → ℝ) : Prop :=
  Function.Even Φ ∧ ConvexOn ℝ univ Φ ∧ (∀ t : ℝ, Φ t = 0 ↔ t = 0) ∧
    Tendsto (fun t ↦ Φ t / t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun t ↦ Φ t / t) atTop atTop

@[simp, grind =] theorem isNFunction_iff {Φ : ℝ → ℝ} : IsNFunction Φ ↔
    Function.Even Φ ∧ ConvexOn ℝ univ Φ ∧ (∀ t : ℝ, Φ t = 0 ↔ t = 0) ∧
      Tendsto (fun t ↦ Φ t / t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun t ↦ Φ t / t) atTop atTop := Iff.rfl

theorem IsNFunction.even {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : Function.Even Φ := hΦ.1

theorem IsNFunction.map_neg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (t : ℝ) : Φ (-t) = Φ t := hΦ.1 t

theorem IsNFunction.abs {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (t : ℝ) : Φ |t| = Φ t :=
  (le_or_gt 0 t).elim (fun h ↦ by rw [abs_of_nonneg h]) (fun h ↦ by rw [abs_of_neg h, hΦ.map_neg])

theorem IsNFunction.convexOn {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : ConvexOn ℝ univ Φ := hΦ.2.1

theorem IsNFunction.eq_zero_iff {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {t : ℝ} : Φ t = 0 ↔ t = 0 :=
  hΦ.2.2.1 t

theorem IsNFunction.map_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : Φ 0 = 0 := hΦ.eq_zero_iff.2 rfl

theorem IsNFunction.tendsto_div_nhdsWithin_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (fun t ↦ Φ t / t) (𝓝[>] 0) (𝓝 0) := hΦ.2.2.2.1

theorem IsNFunction.tendsto_div_atTop {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (fun t ↦ Φ t / t) atTop atTop := hΦ.2.2.2.2

/-- Every $N$-function is nonnegative on `ℝ`. -/
theorem IsNFunction.nonneg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (t : ℝ) : 0 ≤ Φ t := by
  have hc := hΦ.convexOn.2 (mem_univ t) (mem_univ (-t))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, hΦ.map_neg] at hc
  rw [show (1 / 2 : ℝ) * t + 1 / 2 * -t = 0 by ring, hΦ.map_zero] at hc; linarith

/-- Every $N$-function is strictly positive at every nonzero real number. -/
theorem IsNFunction.pos_of_ne_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {t : ℝ} (ht : t ≠ 0) :
    0 < Φ t := lt_of_le_of_ne (hΦ.nonneg t) (Ne.symm (mt hΦ.eq_zero_iff.1 ht))

/-- Convex star-shaped secant inequality: `Φ a ≤ (a / b) * Φ b` for `0 ≤ a ≤ b` and `0 < b`. -/
theorem IsNFunction.le_div_mul_of_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) : Φ a ≤ a / b * Φ b := by
  have hc := hΦ.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ b)
    (sub_nonneg.2 ((div_le_one hb).2 hab)) (div_nonneg ha hb.le) (sub_add_cancel 1 (a / b))
  simpa [smul_eq_mul, hΦ.map_zero, div_mul_cancel₀ _ hb.ne'] using hc

/-- Every $N$-function is strictly increasing on `[0, ∞)`. -/
theorem IsNFunction.strictMonoOn_Ici {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    StrictMonoOn Φ (Ici 0) := fun a ha b _ hab ↦ by
  have hb := lt_of_le_of_lt ha hab
  exact (hΦ.le_div_mul_of_le ha hab.le hb).trans_lt
    (by simpa using mul_lt_mul_of_pos_right ((div_lt_one hb).2 hab) (hΦ.pos_of_ne_zero hb.ne'))

/-- Every $N$-function is continuous on `ℝ`. -/
@[fun_prop] theorem IsNFunction.continuous {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : Continuous Φ :=
  continuousOn_univ.1 (hΦ.convexOn.continuousOn isOpen_univ)

/-- Coercivity: every $N$-function tends to `+∞` at `+∞`. -/
theorem IsNFunction.tendsto_atTop {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : Tendsto Φ atTop atTop :=
  tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ div_le_self (hΦ.nonneg t) ht)
    hΦ.tendsto_div_atTop

/-- Every $N$-function maps `[0, ∞)` surjectively onto `[0, ∞)`. -/
theorem IsNFunction.surjOn_Ici {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : SurjOn Φ (Ici 0) (Ici 0) := by
  have h := intermediate_value_Ici (a := (0 : ℝ)) hΦ.continuous.continuousOn hΦ.tendsto_atTop
  rwa [hΦ.map_zero] at h

/-- **Young-type secant inequality**: `(Φ a / a) * t ≤ Φ a + Φ t` for `a > 0` and all `t : ℝ`. -/
theorem IsNFunction.secant_mul_le_add {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {a t : ℝ} (ha : 0 < a) :
    Φ a / a * t ≤ Φ a + Φ t := by
  rcases le_total t a with hta | hat
  · have : Φ a / a * t ≤ Φ a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha]; exact mul_le_mul_of_nonneg_left hta (hΦ.nonneg a)
    linarith [hΦ.nonneg t]
  · have ht := lt_of_lt_of_le ha hat
    have hsec := hΦ.le_div_mul_of_le ha.le hat ht; rw [div_mul_eq_mul_div, le_div_iff₀ ht] at hsec
    have : Φ a / a * t ≤ Φ t := by rw [div_mul_eq_mul_div, div_le_iff₀ ha]; linarith
    linarith [hΦ.nonneg a]

/-- The inverse of `Φ : ℝ → ℝ` on `[0, ∞)`, extended by `0` on `(-∞, 0]`. -/
def nFunctionInv (Φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then sSup {t : ℝ | 0 ≤ t ∧ Φ t ≤ s} else 0

theorem nFunctionInv_def (Φ : ℝ → ℝ) (s : ℝ) :
    nFunctionInv Φ s = if 0 < s then sSup {t : ℝ | 0 ≤ t ∧ Φ t ≤ s} else 0 := (rfl)

/-- For `s ≤ 0`, `nFunctionInv Φ s = 0` unconditionally. -/
theorem nFunctionInv_of_nonpos (Φ : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) : nFunctionInv Φ s = 0 :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 hs)

@[simp, grind =] theorem nFunctionInv_zero (Φ : ℝ → ℝ) : nFunctionInv Φ 0 = 0 :=
  nFunctionInv_of_nonpos Φ le_rfl

private lemma IsNFunction.bddAbove_sublevel {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (s : ℝ) :
    BddAbove {t : ℝ | 0 ≤ t ∧ Φ t ≤ s} := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hΦ.tendsto_atTop (s + 1))
  refine ⟨max M 0, fun t ht ↦ ?_⟩; by_contra hgt; push Not at hgt
  linarith [hM t (le_trans (le_max_left M 0) hgt.le), ht.2]

/-- Nonnegativity of `nFunctionInv Φ s` for any $N$-function `Φ`. -/
theorem IsNFunction.nFunctionInv_nonneg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (s : ℝ) :
    0 ≤ nFunctionInv Φ s := by
  rw [nFunctionInv_def]; split_ifs with hs
  · exact le_csSup (hΦ.bddAbove_sublevel s) ⟨le_rfl, by rw [hΦ.map_zero]; exact hs.le⟩
  · exact le_rfl

/-- Right-inverse property: `Φ (nFunctionInv Φ s) = s` for every `s ≥ 0`. -/
theorem IsNFunction.apply_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {s : ℝ} (hs : 0 ≤ s) :
    Φ (nFunctionInv Φ s) = s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos; · simp [hΦ.map_zero]
  obtain ⟨t₀, ht₀, hΦt₀⟩ := hΦ.surjOn_Ici hs
  suffices nFunctionInv Φ s = t₀ by rw [this, hΦt₀]
  rw [nFunctionInv_def, ite_eq_left_iff.2 fun h ↦ (h hs_pos).elim]
  refine le_antisymm (csSup_le ⟨t₀, ht₀, hΦt₀.le⟩ fun t ht ↦ ?_)
    (le_csSup (hΦ.bddAbove_sublevel s) ⟨ht₀, hΦt₀.le⟩)
  by_contra hgt; push Not at hgt; linarith [hΦ.strictMonoOn_Ici ht₀ ht.1 hgt, ht.2]

/-- Left-inverse property: `nFunctionInv Φ (Φ t) = |t|` for every `t : ℝ`. -/
theorem IsNFunction.nFunctionInv_apply {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (t : ℝ) :
    nFunctionInv Φ (Φ t) = |t| :=
  hΦ.strictMonoOn_Ici.injOn (hΦ.nFunctionInv_nonneg (Φ t)) (abs_nonneg t)
    (by rw [hΦ.apply_nFunctionInv (hΦ.nonneg t), hΦ.abs t])

/-- Strict monotonicity of `nFunctionInv Φ` on `[0, ∞)`. -/
theorem IsNFunction.strictMonoOn_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    StrictMonoOn (nFunctionInv Φ) (Ici 0) := fun a ha b hb hab ↦ by
  by_contra hge; push Not at hge
  have := hΦ.strictMonoOn_Ici.monotoneOn (hΦ.nFunctionInv_nonneg b) (hΦ.nFunctionInv_nonneg a) hge
  rw [hΦ.apply_nFunctionInv ha, hΦ.apply_nFunctionInv hb] at this; linarith

/-- Continuity of `nFunctionInv Φ` on `[0, ∞)`. -/
theorem IsNFunction.continuousOn_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    ContinuousOn (nFunctionInv Φ) (Ici 0) := fun s hs ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set t := nFunctionInv Φ s; have ht := hΦ.nFunctionInv_nonneg s
  have hΦt := hΦ.apply_nFunctionInv hs; have hte : 0 ≤ t + ε := by linarith
  have hup_lt : s < Φ (t + ε) := hΦt ▸ hΦ.strictMonoOn_Ici ht hte (by linarith)
  have hup : ∀ {y}, 0 ≤ y → y < Φ (t + ε) → nFunctionInv Φ y < t + ε := fun hy hlt ↦ by
    have h := hΦ.strictMonoOn_nFunctionInv hy (hΦ.nonneg _) hlt
    rwa [hΦ.nFunctionInv_apply, abs_of_nonneg hte] at h
  rcases eq_or_lt_of_le ht with ht0 | ht_pos
  · refine ⟨Φ (t + ε) - s, sub_pos.2 hup_lt, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    exact ⟨by linarith [hΦ.nFunctionInv_nonneg y], by linarith [hup hy (by linarith)]⟩
  · set a := max 0 (t - ε); have ha0 : 0 ≤ a := le_max_left _ _
    have hlo_lt : Φ a < s := hΦt ▸ hΦ.strictMonoOn_Ici ha0 ht (max_lt ht_pos (by linarith))
    refine ⟨min (s - Φ a) (Φ (t + ε) - s), lt_min (sub_pos.2 hlo_lt) (sub_pos.2 hup_lt),
      fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have h1 := hΦ.strictMonoOn_nFunctionInv (hΦ.nonneg a) hy
      (by linarith [min_le_left (s - Φ a) (Φ (t + ε) - s)])
    rw [hΦ.nFunctionInv_apply, abs_of_nonneg ha0] at h1
    exact ⟨by linarith [le_max_right (0 : ℝ) (t - ε)],
      by linarith [hup hy (by linarith [min_le_right (s - Φ a) (Φ (t + ε) - s)])]⟩

/-- Global continuity of `nFunctionInv Φ` on `ℝ`. -/
@[fun_prop] theorem IsNFunction.continuous_nFunctionInv {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Continuous (nFunctionInv Φ) := by
  rw [← continuousOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp]
  exact ContinuousOn.union_of_isClosed (continuousOn_const.congr fun _ hx ↦
    nFunctionInv_of_nonpos Φ hx) hΦ.continuousOn_nFunctionInv isClosed_Iic isClosed_Ici

/-- Coercivity of `nFunctionInv Φ` at `+∞`. -/
theorem IsNFunction.tendsto_nFunctionInv_atTop {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    Tendsto (nFunctionInv Φ) atTop atTop :=
  Filter.tendsto_atTop.2 fun M ↦ eventually_atTop.2 ⟨Φ (max M 0), fun s hs ↦ by
    have hle := hΦ.strictMonoOn_nFunctionInv.monotoneOn (hΦ.nonneg _) (le_trans (hΦ.nonneg _) hs) hs
    rw [hΦ.nFunctionInv_apply, abs_of_nonneg (le_max_right M 0)] at hle; linarith [le_max_left M 0]⟩

end NFunctionBasics

section YoungBridgeAndComplement

/-- Canonical conversion of `Φ : ℝ → ℝ` into an extended Young profile `ℝ≥0 → ℝ≥0∞`. -/
def toYoungFunction (Φ : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Φ t)

theorem toYoungFunction_def (Φ : ℝ → ℝ) :
    toYoungFunction Φ = fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t) := (rfl)

@[simp, grind =] theorem toYoungFunction_apply (Φ : ℝ → ℝ) (t : ℝ≥0) :
    toYoungFunction Φ t = ENNReal.ofReal (Φ t) := (rfl)

/-- Every real $N$-function yields an extended Young function in the sense of `OrliczSpace`. -/
theorem IsNFunction.isYoungFunction {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    IsYoungFunction (toYoungFunction Φ) := by
  refine isYoungFunction_iff.2 ⟨by simp [hΦ.map_zero], fun a b t₁ t₂ ht ↦ ?_, fun x ↦
    (ENNReal.continuous_ofReal.comp (hΦ.continuous.comp NNReal.continuous_coe)).continuousWithinAt,
    ⟨⟨1, zero_lt_one, by simp⟩, ⟨1, by simp [hΦ.pos_of_ne_zero one_ne_zero]⟩⟩⟩
  have hc := hΦ.convexOn.2 (mem_univ (a : ℝ)) (mem_univ (b : ℝ))
    t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
  simp only [smul_eq_mul] at hc; simp only [toYoungFunction_apply, NNReal.coe_add, NNReal.coe_mul]
  exact (ENNReal.ofReal_le_ofReal hc).trans_eq (by
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hΦ.nonneg a))
      (mul_nonneg t₂.coe_nonneg (hΦ.nonneg b)), ENNReal.ofReal_mul t₁.coe_nonneg,
      ENNReal.ofReal_mul t₂.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])

/-- The real Legendre–Fenchel complementary $N$-function
`nComplement Φ s = sSup {y : ℝ | ∃ t ≥ 0, y = t * |s| - Φ t}`. -/
def nComplement (Φ : ℝ → ℝ) (s : ℝ) : ℝ := sSup {y : ℝ | ∃ t ≥ 0, y = t * |s| - Φ t}

theorem nComplement_def (Φ : ℝ → ℝ) (s : ℝ) :
    nComplement Φ s = sSup {y : ℝ | ∃ t ≥ 0, y = t * |s| - Φ t} := (rfl)

@[simp] theorem nComplement_neg (Φ : ℝ → ℝ) (s : ℝ) : nComplement Φ (-s) = nComplement Φ s := by
  simp [nComplement_def]

theorem nComplement_even (Φ : ℝ → ℝ) : Function.Even (nComplement Φ) := nComplement_neg Φ

@[simp] theorem nComplement_abs (Φ : ℝ → ℝ) (s : ℝ) : nComplement Φ |s| = nComplement Φ s := by
  simp [nComplement_def]

private lemma IsNFunction.bddAbove_complementSet {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (s : ℝ) :
    BddAbove {y : ℝ | ∃ t ≥ 0, y = t * |s| - Φ t} := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hΦ.tendsto_div_atTop |s|)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := max T₀ 1)).image
    ((continuous_id.mul continuous_const).sub hΦ.continuous)).bddAbove
  refine ⟨max M 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  rcases le_or_gt t (max T₀ 1) with htT | htT
  · exact le_trans (hM ⟨t, ⟨ht, htT⟩, rfl⟩) (le_max_left M 0)
  · have ht_pos := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T₀ 1) htT.le)
    have hle : t * |s| ≤ Φ t := by
      rw [mul_comm]; exact (le_div_iff₀ ht_pos).1 (hT₀ t (le_trans (le_max_left T₀ 1) htT.le))
    exact le_trans (sub_nonpos.2 hle) (le_max_right M 0)

/-- Fundamental lower bound: `t * |s| - Φ t ≤ nComplement Φ s` for `t ≥ 0`. -/
theorem IsNFunction.sub_le_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {t : ℝ} (ht : 0 ≤ t)
    (s : ℝ) : t * |s| - Φ t ≤ nComplement Φ s :=
  le_csSup (hΦ.bddAbove_complementSet s) ⟨t, ht, rfl⟩

/-- **Young's inequality for real $N$-functions**: `|t * s| ≤ Φ t + nComplement Φ s`. -/
theorem abs_mul_le_add_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (t s : ℝ) :
    |t * s| ≤ Φ t + nComplement Φ s := by
  have h := hΦ.sub_le_nComplement (abs_nonneg t) s; rw [hΦ.abs t, ← abs_mul] at h; linarith

/-- Nonnegativity of `nComplement Φ`. -/
theorem IsNFunction.nComplement_nonneg {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (s : ℝ) :
    0 ≤ nComplement Φ s := by simpa [hΦ.map_zero] using hΦ.sub_le_nComplement le_rfl s

/-- At `0`, `nComplement Φ 0 = 0` for any $N$-function `Φ`. -/
theorem IsNFunction.nComplement_zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) : nComplement Φ 0 = 0 := by
  refine le_antisymm ?_ (hΦ.nComplement_nonneg 0); rw [nComplement_def]
  exact csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ fun _ ⟨t, _, h⟩ ↦ by
    simpa [h] using hΦ.nonneg t

/-- **The real Legendre–Fenchel complement of an $N$-function is an $N$-function.** -/
theorem IsNFunction.nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    IsNFunction (MeasureTheory.nComplement Φ) := by
  refine ⟨nComplement_even Φ, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, ?_, ?_⟩
  · simp only [smul_eq_mul]; rw [nComplement_def Φ (a * x + b * y)]
    refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_; rintro _ ⟨t, ht, rfl⟩
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hx := hΦ.sub_le_nComplement ht x; have hy := hΦ.sub_le_nComplement ht y
    have h1 := mul_le_mul_of_nonneg_left htri ht
    have h2 : (a + b) * Φ t = Φ t := by rw [hab, one_mul]
    nlinarith
  · intro s
    refine ⟨fun hs0 ↦ by_contra fun hs ↦ ?_, fun h ↦ by rw [h, hΦ.nComplement_zero]⟩
    obtain ⟨t, ht_pos, ht_lt⟩ := (eventually_mem_nhdsWithin.and ((tendsto_order.1
      hΦ.tendsto_div_nhdsWithin_zero).2 (|s| / 2) (half_pos (abs_pos.2 hs)))).exists
    linarith [hΦ.sub_le_nComplement ht_pos.le s, (div_lt_iff₀ ht_pos).1 ht_lt,
      mul_pos ht_pos (half_pos (abs_pos.2 hs))]
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε; let δ := Φ (ε / 2) / (ε / 2)
    refine ⟨δ, div_pos (hΦ.pos_of_ne_zero hε2.ne') hε2, fun s hs hs_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hs_dist
    have hcomp : MeasureTheory.nComplement Φ s ≤ s * (ε / 2) := by
      rw [nComplement_def]; refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_
      rintro _ ⟨t, ht, rfl⟩; rw [abs_of_pos hs]
      rcases le_or_gt t (ε / 2) with ht_le | ht_gt
      · linarith [hΦ.nonneg t, mul_le_mul_of_nonneg_right ht_le hs.le]
      · have hsec := (le_div_iff₀ (lt_trans hε2 ht_gt)).1 (by
          simpa [div_mul_eq_mul_div] using hΦ.le_div_mul_of_le hε2.le ht_gt.le (lt_trans hε2 ht_gt))
        have : δ * t ≤ Φ t := by dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hε2]; linarith
        linarith [mul_le_mul_of_nonneg_right hs_dist.le ht, mul_nonneg hs.le hε2.le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hΦ.nComplement_nonneg s) hs.le)]
    linarith [(div_le_iff₀ hs).2 (by linarith : MeasureTheory.nComplement Φ s ≤ ε / 2 * s)]
  · rw [Filter.tendsto_atTop]; intro B; let T := max B 0 + 1
    refine eventually_atTop.2 ⟨max (Φ T) 1, fun s hs ↦ ?_⟩
    have hs_pos := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hs)
    have hsub := hΦ.sub_le_nComplement (by linarith [le_max_right B 0] : 0 ≤ T) s
    rw [abs_of_pos hs_pos] at hsub
    have := mul_le_mul_of_nonneg_right (show B + 1 ≤ T by linarith [le_max_left B 0]) hs_pos.le
    rw [le_div_iff₀ hs_pos]; linarith [le_trans (le_max_left (Φ T) 1) hs]

/-- **Secant complement estimate**: `nComplement Φ (Φ a / a) ≤ Φ a` for any `a > 0`. -/
theorem IsNFunction.nComplement_div_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {a : ℝ} (ha : 0 < a) :
    MeasureTheory.nComplement Φ (Φ a / a) ≤ Φ a := by
  rw [nComplement_def]; refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_
  rintro _ ⟨t, _, rfl⟩; rw [abs_of_nonneg (div_nonneg (hΦ.nonneg a) ha.le), mul_comm]
  linarith [hΦ.secant_mul_le_add (t := t) ha]

/-- **Exact bridge between real and extended Legendre–Fenchel complements**:
`toYoungFunction (nComplement Φ) = youngComplement (toYoungFunction Φ)`. -/
theorem toYoungFunction_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    toYoungFunction (nComplement Φ) = youngComplement (toYoungFunction Φ) := by
  ext s; rw [toYoungFunction_apply, youngComplement_apply]
  have hle_sup : (⨆ t : ℝ≥0, (t : ℝ≥0∞) * (s : ℝ≥0∞) - toYoungFunction Φ t) ≤
      ENNReal.ofReal (nComplement Φ s) := iSup_le fun t ↦ by
    rw [toYoungFunction_apply, ← ENNReal.ofReal_coe_nnreal (p := t),
      ← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_mul t.coe_nonneg,
      ← ENNReal.ofReal_sub _ (hΦ.nonneg t)]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [abs_of_nonneg s.coe_nonneg] using hΦ.sub_le_nComplement t.coe_nonneg (s : ℝ))
  refine le_antisymm ?_ hle_sup
  have hne := (hle_sup.trans_lt ENNReal.ofReal_lt_top).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hne, nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ fun _ ⟨t, ht, h⟩ ↦ ?_
  subst h; rw [abs_of_nonneg s.coe_nonneg]; lift t to ℝ≥0 using ht
  refine (ENNReal.ofReal_le_iff_le_toReal hne).1 ?_
  rw [ENNReal.ofReal_sub _ (hΦ.nonneg t), ENNReal.ofReal_mul t.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal, ← toYoungFunction_apply]
  exact le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (s : ℝ≥0∞) - toYoungFunction Φ u) t

/-- **Exact bridge for the global `Δ₂` condition**: for an $N$-function `Φ`,
`SatisfiesDelta2 (toYoungFunction Φ) ↔ ∃ K > 0, ∀ t, Φ (2 * t) ≤ K * Φ t`. -/
theorem satisfiesDelta2_toYoungFunction_iff {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    SatisfiesDelta2 (toYoungFunction Φ) ↔ ∃ K > 0, ∀ t : ℝ, Φ (2 * t) ≤ K * Φ t := by
  rw [satisfiesDelta2_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨max (K : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩,
    fun ⟨K, hK, hbound⟩ ↦ ⟨⟨K, hK.le⟩, fun t ↦ ?_⟩⟩
  · rw [← hΦ.abs (2 * t), ← hΦ.abs t, abs_mul, abs_of_pos zero_lt_two]
    set u : ℝ≥0 := ⟨|t|, abs_nonneg t⟩
    have hu := hK u; simp only [toYoungFunction_apply, NNReal.coe_mul, NNReal.coe_ofNat] at hu
    rw [← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul K.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg (hΦ.nonneg u))] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΦ.nonneg u))
  · let Knn : ℝ≥0 := ⟨K, hK.le⟩
    simp only [toYoungFunction_apply, NNReal.coe_mul, NNReal.coe_ofNat]
    rw [← ENNReal.ofReal_coe_nnreal (p := Knn), ← ENNReal.ofReal_mul Knn.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hbound t)

end YoungBridgeAndComplement

section DensityAndSimonenko
/-- The $N$-function generated by a density `ϕ : ℝ → ℝ`: `Φ(t) = ∫ s in 0..|t|, s * ϕ s`. -/
def nFunctionOfDensity (ϕ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..|t|, s * ϕ s

theorem nFunctionOfDensity_def (ϕ : ℝ → ℝ) (t : ℝ) :
    nFunctionOfDensity ϕ t = ∫ s in (0 : ℝ)..|t|, s * ϕ s := (rfl)

@[simp, grind =] theorem nFunctionOfDensity_zero (ϕ : ℝ → ℝ) :
    nFunctionOfDensity ϕ 0 = 0 := by simp [nFunctionOfDensity_def]

@[simp, grind =] theorem nFunctionOfDensity_neg (ϕ : ℝ → ℝ) (t : ℝ) :
    nFunctionOfDensity ϕ (-t) = nFunctionOfDensity ϕ t := by simp [nFunctionOfDensity_def]

@[simp, grind =] theorem nFunctionOfDensity_abs (ϕ : ℝ → ℝ) (t : ℝ) :
    nFunctionOfDensity ϕ |t| = nFunctionOfDensity ϕ t := by simp [nFunctionOfDensity_def]

theorem nFunctionOfDensity_of_nonneg (ϕ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    nFunctionOfDensity ϕ t = ∫ s in (0 : ℝ)..t, s * ϕ s := by
  rw [nFunctionOfDensity_def, abs_of_nonneg ht]

/-- A density `ϕ : ℝ → ℝ` generates a $C^1$ $N$-function via `t ↦ ∫ s in 0..|t|, s * ϕ s` if `ϕ`
is continuous and strictly positive on `(0, ∞)`, `t ↦ t * ϕ t` is monotone on `(0, ∞)`,
`t * ϕ t → 0` as `t → 0⁺`, and `t * ϕ t → +∞` as `t → +∞`. -/
def IsNFunctionDensity (ϕ : ℝ → ℝ) : Prop :=
  ContinuousOn ϕ (Ioi 0) ∧ (∀ t > 0, 0 < ϕ t) ∧ MonotoneOn (fun t ↦ t * ϕ t) (Ioi 0) ∧
    Tendsto (fun t ↦ t * ϕ t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun t ↦ t * ϕ t) atTop atTop

@[simp, grind =] theorem isNFunctionDensity_iff {ϕ : ℝ → ℝ} : IsNFunctionDensity ϕ ↔
    ContinuousOn ϕ (Ioi 0) ∧ (∀ t > 0, 0 < ϕ t) ∧ MonotoneOn (fun t ↦ t * ϕ t) (Ioi 0) ∧
      Tendsto (fun t ↦ t * ϕ t) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun t ↦ t * ϕ t) atTop atTop := Iff.rfl

private lemma IsNFunctionDensity.continuousOn_mul_Ici {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) :
    ContinuousOn (fun s ↦ s * ϕ s) (Ici 0) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [ContinuousWithinAt, zero_mul,
      show (Ici (0 : ℝ)) = insert 0 (Ioi 0) by ext y; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert, tendsto_sup]
    exact ⟨by simpa [zero_mul] using tendsto_pure_nhds (fun s ↦ s * ϕ s) 0, hϕ.2.2.2.1⟩
  · exact (continuousAt_id.mul (hϕ.1.continuousAt (Ioi_mem_nhds hx_pos))).continuousWithinAt

private lemma IsNFunctionDensity.intervalIntegrable {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (fun s ↦ s * ϕ s) volume a b :=
  (hϕ.continuousOn_mul_Ici.mono fun _ (hx : _ ∈ uIcc a b) ↦
    le_trans (le_min ha hb) hx.1).intervalIntegrable

private lemma IsNFunctionDensity.monotoneOn_mul_Ici {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) :
    MonotoneOn (fun s ↦ s * ϕ s) (Ici 0) := fun a ha b hb hab ↦
  (eq_or_lt_of_le ha).elim (fun h ↦ (eq_or_lt_of_le hb).elim (fun h' ↦ by simp [← h, ← h'])
    (fun h' ↦ by simp only [← h, zero_mul]; exact mul_nonneg h'.le (hϕ.2.1 b h').le))
    (fun h ↦ hϕ.2.2.1 h (lt_of_lt_of_le h hab) hab)

private lemma IsNFunctionDensity.sub_bounds {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * ϕ a * (b - a) ≤ nFunctionOfDensity ϕ b - nFunctionOfDensity ϕ a ∧
      nFunctionOfDensity ϕ b - nFunctionOfDensity ϕ a ≤ b * ϕ b * (b - a) := by
  have hb := le_trans ha hab
  rw [nFunctionOfDensity_of_nonneg ϕ ha, nFunctionOfDensity_of_nonneg ϕ hb,
    integral_interval_sub_left (hϕ.intervalIntegrable le_rfl hb) (hϕ.intervalIntegrable le_rfl ha)]
  exact ⟨(by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
      a * ϕ a * (b - a) = ∫ _ in a..b, a * ϕ a).trans_le
      (integral_mono_on hab intervalIntegrable_const (hϕ.intervalIntegrable ha hb)
        fun _ hs ↦ hϕ.monotoneOn_mul_Ici ha (le_trans ha hs.1) hs.1),
    (integral_mono_on hab (hϕ.intervalIntegrable ha hb) intervalIntegrable_const
      fun _ hs ↦ hϕ.monotoneOn_mul_Ici (le_trans ha hs.1) hb hs.2).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)⟩

/-- Fundamental Theorem of Calculus on `(0, ∞)` for `nFunctionOfDensity ϕ`. -/
theorem IsNFunctionDensity.hasDerivAt {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (nFunctionOfDensity ϕ) (t * ϕ t) t :=
  (integral_hasDerivAt_right (hϕ.intervalIntegrable le_rfl ht.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (continuousOn_id.mul hϕ.1) t ht)
    (continuousAt_id.mul (hϕ.1.continuousAt (Ioi_mem_nhds ht)))).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds ht) fun _ hx ↦ nFunctionOfDensity_of_nonneg ϕ hx.le)

/-- Global differentiability of `nFunctionOfDensity ϕ` on `ℝ` with derivative `t * ϕ |t|`. -/
theorem IsNFunctionDensity.hasDerivAt_all {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) (t : ℝ) :
    HasDerivAt (nFunctionOfDensity ϕ) (t * ϕ |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 := (hϕ.hasDerivAt (neg_pos.2 ht)).comp t (hasDerivAt_neg t)
    rw [show nFunctionOfDensity ϕ ∘ Neg.neg = nFunctionOfDensity ϕ from
      funext (nFunctionOfDensity_neg ϕ)] at h1
    convert h1 using 1; rw [abs_of_neg ht]; ring
  · rw [zero_mul, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ |x| * ϕ |x|) ?_ (hϕ.2.2.2.1.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hx ↦ abs_pos.2 hx)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hnn, hle⟩ := hϕ.sub_bounds le_rfl (abs_nonneg x)
    simp only [smul_eq_mul, zero_add, nFunctionOfDensity_zero, sub_zero, zero_mul, Real.norm_eq_abs,
      abs_mul, abs_inv] at hnn hle ⊢
    rw [← nFunctionOfDensity_abs, abs_of_nonneg hnn, inv_mul_le_iff₀ (abs_pos.2 hx)]; linarith
  · rw [abs_of_pos ht]; exact hϕ.hasDerivAt ht

/-- **Every density-generated profile `nFunctionOfDensity ϕ` is an $N$-function.** -/
theorem IsNFunctionDensity.isNFunction {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ) :
    IsNFunction (nFunctionOfDensity ϕ) := by
  have hderiv_mono : Monotone (deriv (nFunctionOfDensity ϕ)) := by
    rw [show deriv (nFunctionOfDensity ϕ) = fun t ↦ t * ϕ |t| from
      funext fun t ↦ (hϕ.hasDerivAt_all t).deriv]
    intro a b hab; dsimp only
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha, abs_of_nonneg (le_trans ha hab)]
      exact hϕ.monotoneOn_mul_Ici ha (le_trans ha hab) hab
    · rcases le_or_gt 0 b with hb | hb
      · exact (mul_nonpos_of_nonpos_of_nonneg ha.le (hϕ.2.1 |a| (abs_pos.2 ha.ne)).le).trans
          ((eq_or_lt_of_le hb).elim (fun h ↦ by simp [← h])
            (fun h ↦ mul_nonneg h.le (hϕ.2.1 |b| (abs_pos.2 h.ne')).le))
      · have h1 := hϕ.monotoneOn_mul_Ici (neg_nonneg.2 hb.le) (neg_nonneg.2 ha.le) (neg_le_neg hab)
        rw [abs_of_neg ha, abs_of_neg hb]; linarith
  refine ⟨nFunctionOfDensity_neg ϕ,
    hderiv_mono.convexOn_univ_of_deriv fun t ↦ (hϕ.hasDerivAt_all t).differentiableAt, ?_, ?_, ?_⟩
  · intro t; refine ⟨fun h0 ↦ by_contra fun ht ↦ ?_, fun h ↦ by rw [h, nFunctionOfDensity_zero]⟩
    have ht_pos : 0 < |t| := abs_pos.2 ht
    have h1 := (hϕ.sub_bounds (half_pos ht_pos).le (half_le_self ht_pos.le)).1
    have h2 := (hϕ.sub_bounds le_rfl (half_pos ht_pos).le).1
    rw [nFunctionOfDensity_zero, sub_zero, zero_mul] at h2
    rw [nFunctionOfDensity_abs, h0] at h1
    linarith [mul_pos (mul_pos (half_pos ht_pos) (hϕ.2.1 _ (half_pos ht_pos)))
      (show 0 < |t| - |t| / 2 by linarith)]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hϕ.2.2.2.1
      (eventually_nhdsWithin_of_forall fun t ht ↦ div_nonneg
        (by simpa using (hϕ.sub_bounds le_rfl ht.le).1) ht.le)
      (eventually_nhdsWithin_of_forall fun t ht ↦ (div_le_iff₀ ht).2
        (by have h := (hϕ.sub_bounds le_rfl ht.le).2; rw [nFunctionOfDensity_zero, sub_zero] at h
            linarith))
  · rw [Filter.tendsto_atTop]; intro B
    obtain ⟨T, hT⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hϕ.2.2.2.2 (2 * max B 0))
    refine eventually_atTop.2 ⟨max (2 * T) 1, fun t ht ↦ ?_⟩
    have ht_pos := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    have h1 := (hϕ.sub_bounds le_rfl (half_pos ht_pos).le).1
    have h2 := (hϕ.sub_bounds (half_pos ht_pos).le (half_le_self ht_pos.le)).1
    simp only [nFunctionOfDensity_zero, sub_zero, zero_mul] at h1
    have hB := hT (t / 2) (by linarith [le_trans (le_max_left (2 * T) 1) ht])
    rw [le_div_iff₀ ht_pos]; have := le_max_left B 0; nlinarith

/-- Two-sided **Simonenko index bounds**: `ℓ * Φ t ≤ ϕ t * t ^ 2 ≤ m * Φ t` for all `t > 0`. -/
def HasSimonenkoBounds (ϕ Φ : ℝ → ℝ) (ℓ m : ℝ) : Prop :=
  ∀ t > 0, ℓ * Φ t ≤ ϕ t * t ^ 2 ∧ ϕ t * t ^ 2 ≤ m * Φ t

@[simp, grind =] theorem hasSimonenkoBounds_iff {ϕ Φ : ℝ → ℝ} {ℓ m : ℝ} :
    HasSimonenkoBounds ϕ Φ ℓ m ↔ ∀ t > 0, ℓ * Φ t ≤ ϕ t * t ^ 2 ∧ ϕ t * t ^ 2 ≤ m * Φ t := Iff.rfl

/-- Lower Simonenko scaling envelope `simonenkoLower ℓ m t = min (t ^ ℓ) (t ^ m)`. -/
def simonenkoLower (ℓ m t : ℝ) : ℝ := min (t ^ ℓ) (t ^ m)

theorem simonenkoLower_def (ℓ m t : ℝ) : simonenkoLower ℓ m t = min (t ^ ℓ) (t ^ m) := (rfl)

/-- Upper Simonenko scaling envelope `simonenkoUpper ℓ m t = max (t ^ ℓ) (t ^ m)`. -/
def simonenkoUpper (ℓ m t : ℝ) : ℝ := max (t ^ ℓ) (t ^ m)

theorem simonenkoUpper_def (ℓ m t : ℝ) : simonenkoUpper ℓ m t = max (t ^ ℓ) (t ^ m) := (rfl)

@[simp, grind =] theorem simonenkoLower_one (ℓ m : ℝ) : simonenkoLower ℓ m 1 = 1 := by
  simp [simonenkoLower_def]

@[simp, grind =] theorem simonenkoUpper_one (ℓ m : ℝ) : simonenkoUpper ℓ m 1 = 1 := by
  simp [simonenkoUpper_def]

theorem simonenkoLower_zero {ℓ m : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) : simonenkoLower ℓ m 0 = 0 := by
  simp [simonenkoLower_def, Real.zero_rpow hℓ.ne', Real.zero_rpow hm.ne']

theorem simonenkoUpper_zero {ℓ m : ℝ} (hℓ : 0 < ℓ) (hm : 0 < m) : simonenkoUpper ℓ m 0 = 0 := by
  simp [simonenkoUpper_def, Real.zero_rpow hℓ.ne', Real.zero_rpow hm.ne']

theorem simonenkoLower_nonneg (ℓ m : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ simonenkoLower ℓ m t :=
  le_min (Real.rpow_nonneg ht _) (Real.rpow_nonneg ht _)

theorem simonenkoUpper_nonneg (ℓ m : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ simonenkoUpper ℓ m t :=
  le_max_of_le_left (Real.rpow_nonneg ht _)

theorem simonenkoLower_of_le_one {ℓ m t : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : simonenkoLower ℓ m t = t ^ m := (eq_or_lt_of_le ht0).elim
  (fun h ↦ by simp [← h, simonenkoLower_zero hℓ (lt_of_lt_of_le hℓ hℓm),
    Real.zero_rpow (lt_of_lt_of_le hℓ hℓm).ne'])
  (fun ht ↦ min_eq_right (Real.rpow_le_rpow_of_exponent_ge ht ht1 hℓm))

theorem simonenkoUpper_of_le_one {ℓ m t : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : simonenkoUpper ℓ m t = t ^ ℓ := (eq_or_lt_of_le ht0).elim
  (fun h ↦ by simp [← h, simonenkoUpper_zero hℓ (lt_of_lt_of_le hℓ hℓm), Real.zero_rpow hℓ.ne'])
  (fun ht ↦ max_eq_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 hℓm))

theorem simonenkoLower_of_one_le {ℓ m t : ℝ} (hℓm : ℓ ≤ m) (ht1 : 1 ≤ t) :
    simonenkoLower ℓ m t = t ^ ℓ := min_eq_left (Real.rpow_le_rpow_of_exponent_le ht1 hℓm)

theorem simonenkoUpper_of_one_le {ℓ m t : ℝ} (hℓm : ℓ ≤ m) (ht1 : 1 ≤ t) :
    simonenkoUpper ℓ m t = t ^ m := max_eq_right (Real.rpow_le_rpow_of_exponent_le ht1 hℓm)

/-- **Fukagai–Narukawa two-sided scaling bounds** for a general profile `Φ : ℝ → ℝ`:
`simonenkoLower ℓ m t * Φ ρ ≤ Φ (ρ * t) ≤ simonenkoUpper ℓ m t * Φ ρ` for all `ρ, t ≥ 0`. -/
def HasScalingBounds (Φ : ℝ → ℝ) (ℓ m : ℝ) : Prop :=
  ∀ ρ ≥ 0, ∀ t ≥ 0,
    simonenkoLower ℓ m t * Φ ρ ≤ Φ (ρ * t) ∧ Φ (ρ * t) ≤ simonenkoUpper ℓ m t * Φ ρ

@[simp, grind =] theorem hasScalingBounds_iff {Φ : ℝ → ℝ} {ℓ m : ℝ} : HasScalingBounds Φ ℓ m ↔
    ∀ ρ ≥ 0, ∀ t ≥ 0,
      simonenkoLower ℓ m t * Φ ρ ≤ Φ (ρ * t) ∧ Φ (ρ * t) ≤ simonenkoUpper ℓ m t * Φ ρ := Iff.rfl

private lemma IsNFunctionDensity.hasDerivAt_mul_rpow_neg {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ nFunctionOfDensity ϕ τ * τ ^ (-p))
      (t ^ (-p - 1) * (ϕ t * t ^ 2 - p * nFunctionOfDensity ϕ t)) t := by
  convert (hϕ.hasDerivAt ht).mul (Real.hasDerivAt_rpow_const (p := -p) (Or.inl ht.ne')) using 1
  have hrpow : t * t ^ (-p) = t ^ (-p - 1) * t ^ 2 := by
    rw [mul_comm t, ← Real.rpow_add_one ht.ne', ← Real.rpow_two, ← Real.rpow_add ht]; ring_nf
  linear_combination -(ϕ t) * hrpow

private lemma rpow_cancel_le {ρ t p A B : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    (A * ρ ^ (-p) ≤ B * (ρ * t) ^ (-p) → t ^ p * A ≤ B) ∧
      (B * (ρ * t) ^ (-p) ≤ A * ρ ^ (-p) → B ≤ t ^ p * A) := by
  have hρt := mul_pos hρ ht
  have h2 : ρ ^ (-p) * (ρ * t) ^ p = t ^ p := by
    rw [Real.mul_rpow hρ.le ht.le, ← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have h3 : (ρ * t) ^ (-p) * (ρ * t) ^ p = 1 := by
    rw [← Real.rpow_add hρt, neg_add_cancel, Real.rpow_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have hm := mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hρt p).le
    rwa [mul_assoc A, h2, mul_assoc B, h3, mul_one, mul_comm A] at hm

/-- **Fukagai–Narukawa scaling inequalities**: if `ϕ` is an $N$-function density satisfying
`HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m` with `0 < ℓ ≤ m`, then `nFunctionOfDensity ϕ`
satisfies `HasScalingBounds (nFunctionOfDensity ϕ) ℓ m`. -/
theorem IsNFunctionDensity.hasScalingBounds {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m)
    (hsim : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m) :
    HasScalingBounds (nFunctionOfDensity ϕ) ℓ m := by
  have hcont : ∀ p : ℝ, ContinuousOn (fun τ ↦ nFunctionOfDensity ϕ τ * τ ^ (-p)) (Ioi 0) :=
    fun p _ hx ↦ (hϕ.hasDerivAt_mul_rpow_neg p hx).continuousAt.continuousWithinAt
  have hdiff : ∀ p : ℝ,
      DifferentiableOn ℝ (fun τ ↦ nFunctionOfDensity ϕ τ * τ ^ (-p)) (interior (Ioi 0)) :=
    fun p ↦ by rw [interior_Ioi]; exact fun _ hx ↦
      (hϕ.hasDerivAt_mul_rpow_neg p hx).differentiableAt.differentiableWithinAt
  have hmon : MonotoneOn (fun τ ↦ nFunctionOfDensity ϕ τ * τ ^ (-ℓ)) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) (hcont ℓ) (hdiff ℓ) (by
      rw [interior_Ioi]; intro x hx; rw [(hϕ.hasDerivAt_mul_rpow_neg ℓ hx).deriv]
      exact mul_nonneg (Real.rpow_pos_of_pos hx _).le (sub_nonneg.2 (hsim x hx).1))
  have hant : AntitoneOn (fun τ ↦ nFunctionOfDensity ϕ τ * τ ^ (-m)) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hcont m) (hdiff m) (by
      rw [interior_Ioi]; intro x hx; rw [(hϕ.hasDerivAt_mul_rpow_neg m hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_pos_of_pos hx _).le (sub_nonpos.2 (hsim x hx).2))
  intro ρ hρ t ht
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos; · simp
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [simonenkoLower_zero hℓ (lt_of_lt_of_le hℓ hℓm),
      simonenkoUpper_zero hℓ (lt_of_lt_of_le hℓ hℓm)]
  have hρt := mul_pos hρ_pos ht_pos
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [simonenkoLower_of_le_one hℓ hℓm ht ht1, simonenkoUpper_of_le_one hℓ hℓm ht ht1]
    have hle := mul_le_of_le_one_right hρ_pos.le ht1
    exact ⟨(rpow_cancel_le hρ_pos ht_pos).1 (hant hρt hρ_pos hle),
      (rpow_cancel_le hρ_pos ht_pos).2 (hmon hρt hρ_pos hle)⟩
  · rw [simonenkoLower_of_one_le hℓm ht1.le, simonenkoUpper_of_one_le hℓm ht1.le]
    have hle := le_mul_of_one_le_right hρ_pos.le ht1.le
    exact ⟨(rpow_cancel_le hρ_pos ht_pos).1 (hmon hρ_pos hρt hle),
      (rpow_cancel_le hρ_pos ht_pos).2 (hant hρ_pos hρt hle)⟩

/-- **Global `Δ₂` from scaling bounds**: any $N$-function with `HasScalingBounds Φ ℓ m`
(`ℓ ≤ m`) satisfies `SatisfiesDelta2 (toYoungFunction Φ)` with doubling constant `2 ^ m`. -/
theorem HasScalingBounds.satisfiesDelta2 {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) : SatisfiesDelta2 (toYoungFunction Φ) := by
  rw [satisfiesDelta2_toYoungFunction_iff hΦ]
  refine ⟨2 ^ m, Real.rpow_pos_of_pos zero_lt_two m, fun t ↦ ?_⟩
  rw [← hΦ.abs (2 * t), ← hΦ.abs t, abs_mul, abs_of_pos zero_lt_two, mul_comm 2 |t|]
  simpa [simonenkoUpper_of_one_le hℓm one_le_two] using (hsc |t| (abs_nonneg t) 2 zero_le_two).2

/-- **Inverse scaling bounds** on `nFunctionInv Φ` with reciprocal exponents `(1 / m, 1 / ℓ)`. -/
theorem HasScalingBounds.nFunctionInv_mul_bounds {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) :
    simonenkoLower (1 / m) (1 / ℓ) s * nFunctionInv Φ ρ ≤ nFunctionInv Φ (ρ * s) ∧
      nFunctionInv Φ (ρ * s) ≤ simonenkoUpper (1 / m) (1 / ℓ) s * nFunctionInv Φ ρ := by
  have hm := lt_of_lt_of_le hℓ hℓm; have hinv_le := one_div_le_one_div_of_le hℓ hℓm
  have hinv_m := one_div_pos.2 hm; have hinv_ℓ := one_div_pos.2 hℓ
  rcases eq_or_lt_of_le hρ with rfl | _; · simp
  rcases eq_or_lt_of_le hs with rfl | _
  · rw [mul_zero, nFunctionInv_zero, simonenkoLower_zero hinv_m hinv_ℓ,
      simonenkoUpper_zero hinv_m hinv_ℓ, zero_mul]; exact ⟨le_rfl, le_rfl⟩
  have hx := hΦ.nFunctionInv_nonneg ρ; have hlo_nn := simonenkoLower_nonneg (1 / m) (1 / ℓ) hs
  have hhi_nn := simonenkoUpper_nonneg (1 / m) (1 / ℓ) hs
  have hle_iff : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a ≤ b ↔ Φ a ≤ Φ b) := fun ha hb ↦
    ⟨fun h ↦ hΦ.strictMonoOn_Ici.monotoneOn ha hb h, fun h ↦ by
      by_contra hgt; push Not at hgt; exact (hΦ.strictMonoOn_Ici hb ha hgt).not_ge h⟩
  have hcancel : ∀ {p : ℝ}, p ≠ 0 → (s ^ (1 / p)) ^ p * ρ = ρ * s := fun hp ↦ by
    rw [← Real.rpow_mul hs, one_div_mul_cancel hp, Real.rpow_one, mul_comm]
  rw [hle_iff (mul_nonneg hlo_nn hx) (hΦ.nFunctionInv_nonneg _),
    hle_iff (hΦ.nFunctionInv_nonneg _) (mul_nonneg hhi_nn hx),
    hΦ.apply_nFunctionInv (mul_nonneg hρ hs), mul_comm _ (nFunctionInv Φ ρ),
    mul_comm (simonenkoUpper (1 / m) (1 / ℓ) s)]
  refine ⟨(hsc (nFunctionInv Φ ρ) hx _ hlo_nn).2.trans ?_,
    le_trans ?_ (hsc (nFunctionInv Φ ρ) hx _ hhi_nn).1⟩ <;> rw [hΦ.apply_nFunctionInv hρ]
  · rcases le_or_gt s 1 with hs1 | hs1
    · rw [simonenkoLower_of_le_one hinv_m hinv_le hs hs1, simonenkoUpper_of_le_one hℓ hℓm
        (Real.rpow_nonneg hs _) (Real.rpow_le_one hs hs1 hinv_ℓ.le), hcancel hℓ.ne']
    · rw [simonenkoLower_of_one_le hinv_le hs1.le,
        simonenkoUpper_of_one_le hℓm (Real.one_le_rpow hs1.le hinv_m.le), hcancel hm.ne']
  · rcases le_or_gt s 1 with hs1 | hs1
    · rw [simonenkoUpper_of_le_one hinv_m hinv_le hs hs1, simonenkoLower_of_le_one hℓ hℓm
        (Real.rpow_nonneg hs _) (Real.rpow_le_one hs hs1 hinv_m.le), hcancel hm.ne']
    · rw [simonenkoUpper_of_one_le hinv_le hs1.le,
        simonenkoLower_of_one_le hℓm (Real.one_le_rpow hs1.le hinv_ℓ.le), hcancel hℓ.ne']

private lemma nComplement_mul_le_of_lower {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p : ℝ} (hp1 : 1 < p)
    {ρ t : ℝ} (ht : 0 < t)
    (hlow : ∀ v ≥ 0, (t ^ (1 / (p - 1))) ^ p * Φ v ≤ Φ (v * t ^ (1 / (p - 1)))) :
    nComplement Φ (ρ * t) ≤ t ^ (p / (p - 1)) * nComplement Φ ρ := by
  have hp_sub : 0 < p - 1 := sub_pos.2 hp1
  rw [nComplement_def Φ (ρ * t)]
  refine csSup_le ⟨0, 0, le_rfl, by simp [hΦ.map_zero]⟩ ?_; rintro _ ⟨u, hu, rfl⟩
  let r := t ^ (1 / (p - 1)); have hr_pos : 0 < r := Real.rpow_pos_of_pos ht _
  let v := u / r; have hv : 0 ≤ v := div_nonneg hu hr_pos.le
  have hvr : v * r = u := div_mul_cancel₀ u hr_pos.ne'
  have hrp : r ^ p = t ^ (p / (p - 1)) := by rw [← Real.rpow_mul ht.le, one_div_mul_eq_div]
  have htu : t * u = t ^ (p / (p - 1)) * v := by
    rw [← hvr, ← mul_assoc, mul_comm t v, mul_assoc, ← Real.rpow_one_add' ht.le (by positivity),
      show (1 : ℝ) + 1 / (p - 1) = p / (p - 1) by field_simp [hp_sub.ne']; ring, mul_comm]
  have hΦ_le : t ^ (p / (p - 1)) * Φ v ≤ Φ u := by
    have h := hlow v hv; change r ^ p * Φ v ≤ Φ (v * r) at h; rwa [hrp, hvr] at h
  have hv_le := mul_le_mul_of_nonneg_left (hΦ.sub_le_nComplement hv ρ)
    (Real.rpow_pos_of_pos ht (p / (p - 1))).le
  have habs : u * |ρ * t| = t ^ (p / (p - 1)) * (v * |ρ|) := by
    rw [abs_mul, abs_of_pos ht]; linear_combination |ρ| * htu
  linarith

/-- **Complementary upper scaling for `t ∈ [0, 1]`**: if `Φ` is an $N$-function with
`HasScalingBounds Φ ℓ m`, `0 < ℓ ≤ m`, and `1 < m`, then
`nComplement Φ (ρ * t) ≤ t ^ (m / (m - 1)) * nComplement Φ ρ` for all `ρ : ℝ` and `t ∈ [0, 1]`. -/
theorem HasScalingBounds.nComplement_mul_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm1 : 1 < m) (hsc : HasScalingBounds Φ ℓ m)
    (ρ : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    nComplement Φ (ρ * t) ≤ t ^ (m / (m - 1)) * nComplement Φ ρ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Real.zero_rpow (div_pos (lt_trans zero_lt_one hm1) (sub_pos.2 hm1)).ne',
      hΦ.nComplement_zero]
  refine nComplement_mul_le_of_lower hΦ hm1 ht_pos fun v hv ↦ ?_
  have hr_pos : 0 < t ^ (1 / (m - 1)) := Real.rpow_pos_of_pos ht_pos _
  have h := (hsc v hv _ hr_pos.le).1
  rwa [simonenkoLower_of_le_one hℓ hℓm hr_pos.le
    (Real.rpow_le_one ht_pos.le ht1 (one_div_pos.2 (sub_pos.2 hm1)).le)] at h

/-- **Full complementary scaling bounds**: if `Φ` is an $N$-function with `HasScalingBounds Φ ℓ m`
and `1 < ℓ ≤ m`, then `nComplement Φ` satisfies
`HasScalingBounds (nComplement Φ) (m / (m - 1)) (ℓ / (ℓ - 1))`. -/
theorem HasScalingBounds.hasScalingBounds_nComplement {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ1 : 1 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) :
    HasScalingBounds (nComplement Φ) (m / (m - 1)) (ℓ / (ℓ - 1)) := by
  have hℓ := lt_trans zero_lt_one hℓ1; have hm1 := lt_of_lt_of_le hℓ1 hℓm
  have hℓ_sub := sub_pos.2 hℓ1; have hm_sub := sub_pos.2 hm1
  have hℓ' := div_pos hℓ hℓ_sub; have hm' := div_pos (lt_trans zero_lt_one hm1) hm_sub
  have hconj_le : m / (m - 1) ≤ ℓ / (ℓ - 1) := by rw [div_le_div_iff₀ hm_sub hℓ_sub]; nlinarith
  have hup_ge1 : ∀ {ρ t : ℝ}, 1 ≤ t →
      nComplement Φ (ρ * t) ≤ t ^ (ℓ / (ℓ - 1)) * nComplement Φ ρ := fun {ρ t} ht1 ↦
    nComplement_mul_le_of_lower hΦ hℓ1 (lt_of_lt_of_le zero_lt_one ht1) fun v hv ↦ by
      have h := (hsc v hv (t ^ (1 / (ℓ - 1)))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one ht1) _).le).1
      rwa [simonenkoLower_of_one_le hℓm (Real.one_le_rpow ht1 (one_div_pos.2 hℓ_sub).le)] at h
  have hinv_lower : ∀ {ρ t q : ℝ}, 0 < t →
      nComplement Φ (ρ * t * t⁻¹) ≤ t⁻¹ ^ q * nComplement Φ (ρ * t) →
      t ^ q * nComplement Φ ρ ≤ nComplement Φ (ρ * t) := fun {ρ t q} ht h1 ↦ by
    rw [mul_assoc, mul_inv_cancel₀ ht.ne', mul_one, Real.inv_rpow ht.le] at h1
    have hm := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos ht q).le
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht q).ne', one_mul] at hm
  intro ρ hρ t ht
  rcases eq_or_lt_of_le hρ with rfl | _; · simp [hΦ.nComplement_zero]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hΦ.nComplement_zero, simonenkoLower_zero hm' hℓ', simonenkoUpper_zero hm' hℓ']
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [simonenkoLower_of_le_one hm' hconj_le ht ht1, simonenkoUpper_of_le_one hm' hconj_le ht ht1]
    exact ⟨hinv_lower ht_pos (hup_ge1 ((one_le_inv₀ ht_pos).2 ht1)),
      hsc.nComplement_mul_le hΦ hℓ hℓm hm1 ρ ht ht1⟩
  · rw [simonenkoLower_of_one_le hconj_le ht1.le, simonenkoUpper_of_one_le hconj_le ht1.le]
    exact ⟨hinv_lower ht_pos (hsc.nComplement_mul_le hΦ hℓ hℓm hm1 (ρ * t)
      (inv_nonneg.2 ht_pos.le) (inv_le_one_of_one_le₀ ht1.le)), hup_ge1 ht1.le⟩

/-- Exact attainment of `nComplement (nFunctionOfDensity ϕ)` at `u * ϕ u` for `u ≥ 0`. -/
theorem IsNFunctionDensity.nComplement_mul_density_eq {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {u : ℝ} (hu : 0 ≤ u) :
    nComplement (nFunctionOfDensity ϕ) (u * ϕ u) = ϕ u * u ^ 2 - nFunctionOfDensity ϕ u := by
  have hu_nn : 0 ≤ u * ϕ u := (eq_or_lt_of_le hu).elim (fun h ↦ by simp [← h])
    (fun h ↦ mul_nonneg h.le (hϕ.2.1 u h).le)
  refine le_antisymm ?_ (by have h := hϕ.isNFunction.sub_le_nComplement hu (u * ϕ u)
                            rw [abs_of_nonneg hu_nn] at h; linarith)
  rw [nComplement_def]; refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨t, ht, rfl⟩; rw [abs_of_nonneg hu_nn]
  exact (le_total u t).elim (fun h ↦ by linarith [(hϕ.sub_bounds hu h).1])
    (fun h ↦ by linarith [(hϕ.sub_bounds ht h).2])

/-- Under `HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m`, for `t > 0`,
`nComplement (nFunctionOfDensity ϕ) (ϕ t * t) ≤ (m - 1) * nFunctionOfDensity ϕ t`. -/
theorem IsNFunctionDensity.nComplement_mul_density_le {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {ℓ m : ℝ} (hsim : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m) {t : ℝ} (ht : 0 < t) :
    nComplement (nFunctionOfDensity ϕ) (ϕ t * t) ≤ (m - 1) * nFunctionOfDensity ϕ t := by
  rw [mul_comm (ϕ t) t, hϕ.nComplement_mul_density_eq ht.le]; linarith [(hsim t ht).2]

/-- **Scaled complementary derivative estimate**: for `IsNFunctionDensity ϕ`, `0 < ℓ ≤ m`, `1 < m`,
`HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m`, `t > 0`, and `τ ∈ [0, 1]`,
`nComplement (nFunctionOfDensity ϕ) (τ * ϕ t * t) ≤
  (m - 1) * τ ^ (m / (m - 1)) * nFunctionOfDensity ϕ t`. -/
theorem IsNFunctionDensity.nComplement_density_mul_le {ϕ : ℝ → ℝ} (hϕ : IsNFunctionDensity ϕ)
    {ℓ m : ℝ} (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hm1 : 1 < m)
    (hsim : HasSimonenkoBounds ϕ (nFunctionOfDensity ϕ) ℓ m)
    {t τ : ℝ} (ht : 0 < t) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    nComplement (nFunctionOfDensity ϕ) (τ * ϕ t * t) ≤
      (m - 1) * τ ^ (m / (m - 1)) * nFunctionOfDensity ϕ t := by
  have h1 := (hϕ.hasScalingBounds hℓ hℓm hsim).nComplement_mul_le hϕ.isNFunction hℓ hℓm hm1
    (ϕ t * t) hτ0 hτ1
  have h2 := mul_le_mul_of_nonneg_left (hϕ.nComplement_mul_density_le hsim ht)
    (Real.rpow_nonneg hτ0 (m / (m - 1)))
  rw [show τ * ϕ t * t = ϕ t * t * τ by ring]; linarith

end DensityAndSimonenko

section LuxemburgAndModularComparison

variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

/-- Real-valued Luxemburg norm `(eLuxemburgNorm (toYoungFunction Φ) f μ).toReal`. -/
def luxemburgNorm (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) : ℝ :=
  (eLuxemburgNorm (toYoungFunction Φ) f μ).toReal

theorem luxemburgNorm_def (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) :
    luxemburgNorm Φ f μ = (eLuxemburgNorm (toYoungFunction Φ) f μ).toReal := (rfl)

theorem luxemburgNorm_nonneg (Φ : ℝ → ℝ) (f : α → E) (μ : Measure α) :
    0 ≤ luxemburgNorm Φ f μ := ENNReal.toReal_nonneg

/-- **Triangle inequality for `luxemburgNorm`** on `MemOrlicz`. -/
theorem luxemburgNorm_add_le {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f g : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hg : MemOrlicz (toYoungFunction Φ) g μ) :
    luxemburgNorm Φ (f + g) μ ≤ luxemburgNorm Φ f μ + luxemburgNorm Φ g μ := by
  simp only [luxemburgNorm_def]
  rw [← ENNReal.toReal_add hf.eLuxemburgNorm_lt_top.ne hg.eLuxemburgNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hf.eLuxemburgNorm_lt_top.ne, hg.eLuxemburgNorm_lt_top.ne⟩)
    (eLuxemburgNorm_add_le hΦ.isYoungFunction hf.aestronglyMeasurable hg.aestronglyMeasurable)

/-- **Scalar homogeneity for `luxemburgNorm`.** -/
theorem luxemburgNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) (k : 𝕜) (f : α → E) (μ : Measure α) :
    luxemburgNorm Φ (k • f) μ = ‖k‖ * luxemburgNorm Φ f μ := by
  simp only [luxemburgNorm_def, eLuxemburgNorm_const_smul hΦ.isYoungFunction, ENNReal.toReal_mul,
    toReal_eNorm]

/-- **Nullity characterization for `luxemburgNorm`** on `MemOrlicz` over a normed group `F`. -/
theorem luxemburgNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {f : α → F} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    luxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [luxemburgNorm_def, ENNReal.toReal_eq_zero_iff, or_iff_left hf.eLuxemburgNorm_lt_top.ne,
    eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.isYoungFunction hf.aestronglyMeasurable]

/-- **Bochner Orlicz–Hölder inequality**: for `f ∈ L^Φ(μ)` and `g ∈ L^{\tilde{Φ}}(μ)`,
`∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ 2 * luxemburgNorm Φ f μ * luxemburgNorm (nComplement Φ) g μ`. -/
theorem integral_norm_mul_le_two_mul_luxemburgNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction (nComplement Φ)) g μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ 2 * luxemburgNorm Φ f μ * luxemburgNorm (nComplement Φ) g μ := by
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.isYoungFunction
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [← toYoungFunction_nComplement hΦ] at hholder
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm),
    lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]]
  simpa [luxemburgNorm_def, ENNReal.toReal_mul] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2))
      hf.eLuxemburgNorm_lt_top.ne) hg.eLuxemburgNorm_lt_top.ne) hholder

private lemma aestronglyMeasurable_comp_norm_div {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : α → E}
    {μ : Measure α} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    AEStronglyMeasurable (fun x ↦ Φ (‖f x‖ / c)) μ :=
  (hΦ.continuous.comp (continuous_id.div_const c)).comp_aestronglyMeasurable hf.norm

private lemma integrable_comp_norm_div_of_scaling {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x ↦ Φ (‖f x‖ / c)) μ := by
  let cnn : ℝ≥0 := ⟨c, hc.le⟩
  have hlt := (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦ.isYoungFunction
    (hsc.satisfiesDelta2 hΦ hℓm) hf.aestronglyMeasurable).1 hf.eLuxemburgNorm_lt_top cnn hc
  refine (lintegral_ofReal_ne_top_iff_integrable
    (aestronglyMeasurable_comp_norm_div hΦ hf.aestronglyMeasurable c)
    (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).1 ?_
  rw [lintegral_congr fun x ↦ (by rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl :
    ENNReal.ofReal (Φ (‖f x‖ / c)) = toYoungFunction Φ (‖f x‖₊ / cnn))]
  exact hlt.ne

/-- **Unit modular attainment**: under `HasScalingBounds Φ ℓ m` (`ℓ ≤ m`), if
`f ∈ L^Φ(μ)` has strictly positive Luxemburg norm `r = luxemburgNorm Φ f μ > 0`, then
`∫ x, Φ (‖f x‖ / r) ∂μ = 1`. -/
theorem integral_div_luxemburgNorm_eq_one {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hr : 0 < luxemburgNorm Φ f μ) :
    ∫ x, Φ (‖f x‖ / luxemburgNorm Φ f μ) ∂μ = 1 := by
  have he_ne0 : eLuxemburgNorm (toYoungFunction Φ) f μ ≠ 0 := fun h0 ↦ by
    rw [luxemburgNorm_def, h0, ENNReal.toReal_zero] at hr; exact lt_irrefl 0 hr
  set r := luxemburgNorm Φ f μ with hr_def
  have hle1 : ∫ x, Φ (‖f x‖ / r) ∂μ ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ hΦ.nonneg _)
      (aestronglyMeasurable_comp_norm_div hΦ hf.aestronglyMeasurable r),
      lintegral_congr fun x ↦ (by
        rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, ENNReal.coe_toNNReal_eq_toReal,
          hr_def, luxemburgNorm_def] : ENNReal.ofReal (Φ (‖f x‖ / r)) =
        toYoungFunction Φ (‖f x‖₊ / (eLuxemburgNorm (toYoungFunction Φ) f μ).toNNReal))]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (lintegral_div_eLuxemburgNorm_le_one
      hΦ.isYoungFunction hf.aestronglyMeasurable he_ne0 hf.eLuxemburgNorm_lt_top.ne)).trans_eq
      ENNReal.toReal_one
  refine le_antisymm hle1 ?_; by_contra hlt; push Not at hlt
  let cSeq : ℕ → ℝ := fun n ↦ r * (1 - 1 / ((n : ℝ) + 2))
  have hc_half : ∀ n, r / 2 ≤ cSeq n ∧ cSeq n < r := fun n ↦ by
    have h1 := one_div_le_one_div_of_le zero_lt_two
      (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [cSeq]; nlinarith, mul_lt_of_lt_one_right hr (sub_lt_self 1 (by positivity))⟩
  have htend_c : Tendsto cSeq atTop (𝓝 r) := by
    simpa [cSeq] using (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))) :
      Tendsto (fun n : ℕ ↦ r * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 (r * (1 - 0))))
  have htend_int : Tendsto (fun n ↦ ∫ x, Φ (‖f x‖ / cSeq n) ∂μ) atTop
      (𝓝 (∫ x, Φ (‖f x‖ / r) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ Φ (‖f x‖ / (r / 2)))
      (fun n ↦ aestronglyMeasurable_comp_norm_div hΦ hf.aestronglyMeasurable (cSeq n))
      (integrable_comp_norm_div_of_scaling hΦ hℓm hsc hf (half_pos hr))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hΦ.nonneg _)]
        exact hΦ.strictMonoOn_Ici.monotoneOn
          (div_nonneg (norm_nonneg _) (lt_of_lt_of_le (half_pos hr) (hc_half n).1).le)
          (div_nonneg (norm_nonneg _) (half_pos hr).le)
          (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) (hc_half n).1))
      (Eventually.of_forall fun x ↦
        (hΦ.continuous.tendsto _).comp (tendsto_const_nhds.div htend_c hr.ne'))
  obtain ⟨n, hn⟩ := (htend_int.eventually (Iio_mem_nhds hlt)).exists
  have hcn_pos : 0 < cSeq n := lt_of_lt_of_le (half_pos hr) (hc_half n).1
  let cnn : ℝ≥0 := ⟨cSeq n, hcn_pos.le⟩
  have hle_c : eLuxemburgNorm (toYoungFunction Φ) f μ ≤ (cnn : ℝ≥0∞) := by
    rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hf.aestronglyMeasurable hcn_pos,
      lintegral_congr fun x ↦ (by rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl :
        toYoungFunction Φ (‖f x‖₊ / cnn) = ENNReal.ofReal (Φ (‖f x‖ / cSeq n))),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_comp_norm_div_of_scaling hΦ hℓm hsc hf hcn_pos)
        (Eventually.of_forall fun _ ↦ hΦ.nonneg _)]
    exact (ENNReal.ofReal_le_ofReal hn.le).trans_eq ENNReal.ofReal_one
  have hr_le : r ≤ cSeq n := by
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top hle_c; rwa [ENNReal.coe_toReal] at h
  linarith [(hc_half n).2]

private lemma modular_bounds_pos {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ} (hℓm : ℓ ≤ m)
    (hsc : HasScalingBounds Φ ℓ m) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) (hr : 0 < luxemburgNorm Φ f μ) :
    simonenkoLower ℓ m (luxemburgNorm Φ f μ) ≤ ∫ x, Φ ‖f x‖ ∂μ ∧
      ∫ x, Φ ‖f x‖ ∂μ ≤ simonenkoUpper ℓ m (luxemburgNorm Φ f μ) := by
  set r := luxemburgNorm Φ f μ
  have h1 := integral_div_luxemburgNorm_eq_one hΦ hℓm hsc hf hr
  have hint1 := integrable_comp_norm_div_of_scaling hΦ hℓm hsc hf zero_lt_one
  have hintr := integrable_comp_norm_div_of_scaling hΦ hℓm hsc hf hr
  simp only [div_one] at hint1
  exact ⟨(by rw [integral_const_mul, h1, mul_one] :
      simonenkoLower ℓ m r = ∫ x, simonenkoLower ℓ m r * Φ (‖f x‖ / r) ∂μ).trans_le
      (integral_mono (hintr.const_mul _) hint1 fun x ↦ by
        have h := (hsc (‖f x‖ / r) (div_nonneg (norm_nonneg _) hr.le) r hr.le).1
        rwa [div_mul_cancel₀ _ hr.ne'] at h),
    (integral_mono hint1 (hintr.const_mul _) fun x ↦ by
      have h := (hsc (‖f x‖ / r) (div_nonneg (norm_nonneg _) hr.le) r hr.le).2
      rwa [div_mul_cancel₀ _ hr.ne'] at h).trans_eq (by rw [integral_const_mul, h1, mul_one])⟩

/-- **Modular–norm lower comparison**: under `HasScalingBounds Φ ℓ m` (`0 < ℓ ≤ m`), for every
`f ∈ L^Φ(μ)`, `simonenkoLower ℓ m (luxemburgNorm Φ f μ) ≤ ∫ x, Φ ‖f x‖ ∂μ`. -/
theorem simonenkoLower_luxemburgNorm_le_integral {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    simonenkoLower ℓ m (luxemburgNorm Φ f μ) ≤ ∫ x, Φ ‖f x‖ ∂μ :=
  (eq_or_lt_of_le (luxemburgNorm_nonneg Φ f μ)).elim
    (fun hr0 ↦ by rw [← hr0, simonenkoLower_zero hℓ (lt_of_lt_of_le hℓ hℓm)]
                  exact integral_nonneg fun _ ↦ hΦ.nonneg _)
    (fun hr ↦ (modular_bounds_pos hΦ hℓm hsc hf hr).1)

/-- **Modular–norm upper comparison**: under `HasScalingBounds Φ ℓ m` (`0 < ℓ ≤ m`), for every
`f ∈ L^Φ(μ)`, `∫ x, Φ ‖f x‖ ∂μ ≤ simonenkoUpper ℓ m (luxemburgNorm Φ f μ)`. -/
theorem integral_le_simonenkoUpper_luxemburgNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {ℓ m : ℝ}
    (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hsc : HasScalingBounds Φ ℓ m) {f : α → E} {μ : Measure α}
    (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    ∫ x, Φ ‖f x‖ ∂μ ≤ simonenkoUpper ℓ m (luxemburgNorm Φ f μ) :=
  (eq_or_lt_of_le (luxemburgNorm_nonneg Φ f μ)).elim (fun hr0 ↦ by
    rw [← hr0, simonenkoUpper_zero hℓ (lt_of_lt_of_le hℓ hℓm)]
    have he0 : eLuxemburgNorm (toYoungFunction Φ) f μ = 0 := by
      have h := hr0.symm
      rwa [luxemburgNorm_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left hf.eLuxemburgNorm_lt_top.ne] at h
    have hae0 : (fun x ↦ Φ ‖f x‖) =ᵐ[μ] fun _ ↦ 0 :=
      ((eLuxemburgNorm_eq_zero_iff hΦ.isYoungFunction hf.aestronglyMeasurable).1 he0).mono
        fun _ hx ↦ by dsimp only; rw [hx, hΦ.map_zero]
    rw [integral_congr_ae hae0, integral_zero])
    (fun hr ↦ (modular_bounds_pos hΦ hℓm hsc hf hr).2)

end LuxemburgAndModularComparison

section Witnesses
/-- For every `p > 1`, `nFunctionOfDensity (fun s ↦ s ^ (p - 2)) t = |t| ^ p / p`. -/
theorem nFunctionOfDensity_rpow_sub_two {p : ℝ} (hp : 1 < p) (t : ℝ) :
    nFunctionOfDensity (fun s : ℝ ↦ s ^ (p - 2)) t = |t| ^ p / p := by
  rw [nFunctionOfDensity_def, integral_congr (g := fun s : ℝ ↦ s ^ (p - 1)) fun s hs ↦ by
    rw [uIcc_of_le (abs_nonneg t)] at hs
    exact (eq_or_lt_of_le hs.1).elim
      (fun h ↦ by simp [← h, Real.zero_rpow (by linarith : p - 1 ≠ 0)])
      (fun h ↦ by rw [mul_comm, ← Real.rpow_add_one h.ne']; ring_nf),
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  simp [Real.zero_rpow (by linarith : p ≠ 0), sub_add_cancel]

/-- **Positive density witness**: for `p > 1`, `ϕ(t) = t ^ (p - 2)` satisfies
`IsNFunctionDensity`. -/
theorem isNFunctionDensity_rpow_sub_two {p : ℝ} (hp : 1 < p) :
    IsNFunctionDensity (fun t : ℝ ↦ t ^ (p - 2)) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hrpow : ∀ {x : ℝ}, 0 < x → x * x ^ (p - 2) = x ^ (p - 1) := fun hx ↦ by
    rw [mul_comm, ← Real.rpow_add_one hx.ne']; ring_nf
  refine ⟨ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx),
    fun _ ht ↦ Real.rpow_pos_of_pos ht _, fun _ ha _ hb hab ↦ by
      dsimp only; rw [hrpow ha, hrpow hb]; exact Real.rpow_le_rpow ha.le hab hp1.le,
    by rw [tendsto_congr' (eventually_nhdsWithin_of_forall fun _ ht ↦ hrpow ht)]
       simpa [Real.zero_rpow hp1.ne'] using (Real.continuousAt_rpow_const 0 (p - 1)
         (Or.inr hp1.le)).tendsto.mono_left nhdsWithin_le_nhds,
    by rw [tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ hrpow ht)]
       exact tendsto_rpow_atTop hp1⟩

/-- **Positive $N$-function witness**: for `p > 1`, `t ↦ |t| ^ p / p` is an $N$-function. -/
theorem isNFunction_rpow_div {p : ℝ} (hp : 1 < p) : IsNFunction (fun t : ℝ ↦ |t| ^ p / p) := by
  rw [show (fun t : ℝ ↦ |t| ^ p / p) = nFunctionOfDensity (fun s : ℝ ↦ s ^ (p - 2)) from
    funext fun t ↦ (nFunctionOfDensity_rpow_sub_two hp t).symm]
  exact (isNFunctionDensity_rpow_sub_two hp).isNFunction

/-- **Sharp Simonenko bounds witness**: `ϕ(t) = t ^ (p - 2)` and `Φ(t) = |t| ^ p / p` satisfy
`HasSimonenkoBounds` with sharp indices `ℓ = m = p`. -/
theorem hasSimonenkoBounds_rpow_sub_two {p : ℝ} (hp : 1 < p) :
    HasSimonenkoBounds (fun t : ℝ ↦ t ^ (p - 2))
      (nFunctionOfDensity (fun s : ℝ ↦ s ^ (p - 2))) p p := fun t ht ↦ by
  rw [nFunctionOfDensity_rpow_sub_two hp t, abs_of_pos ht, mul_div_cancel₀ _ (by linarith : p ≠ 0),
    ← Real.rpow_two, ← Real.rpow_add ht, sub_add_cancel]; exact ⟨le_rfl, le_rfl⟩

/-- **Negative witness**: the identically zero function is not an $N$-function. -/
theorem not_isNFunction_zero : ¬ IsNFunction (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦
  one_ne_zero (h.eq_zero_iff.1 rfl)

/-- **Negative witness**: `abs : ℝ → ℝ` fails superlinearity at `0` and `+∞`. -/
theorem not_isNFunction_abs : ¬ IsNFunction (abs : ℝ → ℝ) := fun h ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (h.tendsto_div_nhdsWithin_zero.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      rw [abs_of_pos ht, div_self (ne_of_gt ht)])))

/-- Positive non-vacuity witness for `MeasureTheory.IsNFunction`. -/
theorem exists_isNFunction : ∃ Φ : ℝ → ℝ, IsNFunction Φ :=
  ⟨fun t ↦ |t| ^ (2 : ℝ) / 2, isNFunction_rpow_div one_lt_two⟩

/-- Negative non-tautology witness for `MeasureTheory.IsNFunction`. -/
theorem exists_not_isNFunction : ∃ Φ : ℝ → ℝ, ¬ IsNFunction Φ := ⟨abs, not_isNFunction_abs⟩

/-- Negative witness: the identically zero density fails `IsNFunctionDensity`. -/
theorem not_isNFunctionDensity_zero : ¬ IsNFunctionDensity (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦
  lt_irrefl 0 (h.2.1 1 zero_lt_one)

/-- Negative witness: `HasSimonenkoBounds` is not tautological (`p = 2` fails `[3, 4]`). -/
theorem not_hasSimonenkoBounds_rpow_two :
    ¬ HasSimonenkoBounds (fun t : ℝ ↦ t ^ ((2 : ℝ) - 2))
      (nFunctionOfDensity (fun s : ℝ ↦ s ^ ((2 : ℝ) - 2))) 3 4 := fun h ↦ by
  have h1 := (h 1 zero_lt_one).1; rw [nFunctionOfDensity_rpow_sub_two one_lt_two] at h1
  norm_num at h1
end Witnesses
end MeasureTheory
