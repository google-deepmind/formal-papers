/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Directionally Lipschitzian Functions, Hypertangent Cones, and Exact Distance Penalization

Rockafellar's class of directionally Lipschitzian extended-real and real-valued functions, Clarke
hypertangent vectors, exact metric-distance penalization for constrained local minimizers beyond
local Lipschitz continuity, and the odd cube-root benchmark separating directional from local
Lipschitzness and demonstrating the necessity of common inward hypertangent directions:

1. **Attentive neighborhoods and directional Lipschitzness**: `nhdsAttentive`, `dirLipSlope`,
   `IsDirectionallyLipschitzAlongAt`, `IsDirectionallyLipschitzAt`, `IsDirectionallyLipschitz`,
   lower semicontinuity projections, and sufficiency of `IsLocallyLipschitzAt`.
2. **Quantitative neighborhood-estimate characterizations**: exact `δ`-`L` ball equivalences
   `isDirectionallyLipschitzAlongAt_iff_exists_pos_le` and
   `isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le`, with existential projections.
3. **Sum and maximum calculus along a common unit direction**: `IsDirectionallyLipschitzAlongAt`
   closure under addition (`add_coe`), binary maxima (`max_coe`, `max_coe_of_continuousAt`,
   `max_coe_of_eq`), and finite suprema
   (`isDirectionallyLipschitzAlongAt_sup'_coe_of_continuousAt`).
4. **Clarke hypertangents and exact distance penalization**: `IsClarkeHypertangentAt`, inclusion in
   `clarkeTangentCone`, convex interior criterion, hypertangent exact distance penalization, and
   locally Lipschitz exact penalization (`isLocalMin_add_mul_infDist`).
5. **Odd real cube root (`realCbrt`) and sharpness witnesses**: algebraic/analytic APIs, failure of
   local Lipschitzness at `0`, directional Lipschitzness along `-1` vs. failure along `+1`, global
   directional Lipschitzness on `ℝ`, and penalty failure on `Set.Ici (0 : ℝ)` for every `τ : ℝ`.

## Main declarations

- `VariationalAnalysis.nhdsAttentive`, `VariationalAnalysis.dirLipSlope`,
  `VariationalAnalysis.IsDirectionallyLipschitzAlongAt`,
  `VariationalAnalysis.IsDirectionallyLipschitzAt`, `VariationalAnalysis.IsDirectionallyLipschitz`,
  `VariationalAnalysis.IsLocallyLipschitzAt.isDirectionallyLipschitzAlongAt_coe`,
  `VariationalAnalysis.IsLocallyLipschitzAt.isDirectionallyLipschitzAt_coe`.
- `VariationalAnalysis.isDirectionallyLipschitzAlongAt_iff_exists_pos_le`,
  `VariationalAnalysis.isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le`,
  `VariationalAnalysis.IsDirectionallyLipschitzAt.exists_ball_le`,
  `VariationalAnalysis.IsDirectionallyLipschitzAt.exists_ball_coe_sub_le`.
- `VariationalAnalysis.IsDirectionallyLipschitzAlongAt.add_coe`,
  `VariationalAnalysis.IsDirectionallyLipschitzAlongAt.max_coe`,
  `VariationalAnalysis.IsDirectionallyLipschitzAlongAt.max_coe_of_continuousAt`,
  `VariationalAnalysis.IsDirectionallyLipschitzAlongAt.max_coe_of_eq`,
  `VariationalAnalysis.isDirectionallyLipschitzAlongAt_sup'_coe_of_continuousAt`.
- `VariationalAnalysis.IsClarkeHypertangentAt`,
  `VariationalAnalysis.IsClarkeHypertangentAt.mem_clarkeTangentCone`,
  `VariationalAnalysis.isClarkeHypertangentAt_of_convex_of_mem_interior`,
  `VariationalAnalysis.exists_penalty_isLocalMin_add_mul_infDist_of_isClarkeHypertangentAt`,
  `VariationalAnalysis.IsLocallyLipschitzWithAt.isLocalMin_add_mul_infDist`,
  `VariationalAnalysis.IsLocallyLipschitzAt.exists_pos_isLocalMin_add_mul_infDist`.
- `VariationalAnalysis.realCbrt`, `VariationalAnalysis.continuous_realCbrt`,
  `VariationalAnalysis.strictMono_realCbrt`, `VariationalAnalysis.hasDerivAt_realCbrt`,
  `VariationalAnalysis.not_isLocallyLipschitzAt_realCbrt_zero`,
  `VariationalAnalysis.isDirectionallyLipschitzAlongAt_realCbrt_zero_neg_one`,
  `VariationalAnalysis.not_isDirectionallyLipschitzAlongAt_realCbrt_zero_one`,
  `VariationalAnalysis.isDirectionallyLipschitz_realCbrt`,
  `VariationalAnalysis.not_isLocalMin_realCbrt_add_mul_infDist_Ici_zero`.

## References

* G. C. Bento, J. X. Cruz Neto, J. O. Lopes, B. S. Mordukhovich, P. R. Silva Filho, *Regularized
  Multiobjective Optimization with Directionally Lipschitzian Data*, arXiv:2511.16336 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace VariationalAnalysis

/-! ### Private Helpers -/

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma lowerSemicontinuousAt_coe_iff {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x : X} :
    LowerSemicontinuousAt (fun z ↦ (g z : EReal)) x ↔ LowerSemicontinuousAt g x := by
  refine ⟨fun h y hy ↦ (h (y : EReal) (EReal.coe_lt_coe_iff.2 hy)).mono fun _ hz ↦
      EReal.coe_lt_coe_iff.1 hz, fun h a ha ↦ ?_⟩
  induction a with
  | bot => exact Eventually.of_forall fun z ↦ EReal.bot_lt_coe (g z)
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r => exact (h r (EReal.coe_lt_coe_iff.1 ha)).mono fun _ hz ↦ EReal.coe_lt_coe_iff.2 hz

private lemma ereal_le_add_of_inv_mul_sub_le {a : EReal} {b t L : ℝ} (ht : 0 < t)
    (hle : ((t⁻¹ : ℝ) : EReal) * (a - (b : EReal)) ≤ (L : EReal)) :
    a ≤ ((b + t * L : ℝ) : EReal) := by
  induction a with
  | bot => exact bot_le
  | top =>
    rw [EReal.top_sub_coe, EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 ht))] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top L))
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
    have hm := mul_le_mul_of_nonneg_left hle ht.le
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hm
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma ereal_inv_mul_sub_le_of_le_add {a : EReal} {b t L : ℝ} (ht : 0 < t)
    (hle : a ≤ ((b + t * L : ℝ) : EReal)) :
    ((t⁻¹ : ℝ) : EReal) * (a - (b : EReal)) ≤ (L : EReal) := by
  induction a with
  | bot =>
    rw [EReal.bot_sub, EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 ht))]; exact bot_le
  | top => exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have hr : r - b ≤ t * L := by linarith [EReal.coe_le_coe_iff.1 hle]
    exact (mul_le_mul_of_nonneg_left hr (inv_pos.2 ht).le).trans_eq (inv_mul_cancel_left₀ ht.ne' L)

private lemma continuousAt_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {g : ι → X → ℝ} {xBar : X} (hcont : ∀ i ∈ s, ContinuousAt (g i) xBar) :
    ContinuousAt (fun x ↦ s.sup' hs (fun i ↦ g i x)) xBar := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hcont a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hcont a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hcont i (Finset.mem_cons_of_mem hi))

private lemma exists_pos_cube_lt_and_mul_cube_lt {r : ℝ} (hr : 0 < r) (L : ℝ) :
    ∃ s > (0 : ℝ), s ^ 3 < r ∧ L * s ^ 3 < s := by
  let M : ℝ := max L 0 + 1
  have hM : 0 < M := by positivity
  let s : ℝ := min (min (1 / 2) (r / 2)) (1 / (2 * M))
  have hs_pos : 0 < s := lt_min (lt_min (by norm_num) (half_pos hr)) (by positivity)
  have hs_lt_one : s < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hs3_le_s : s ^ 3 ≤ s := by
    calc s ^ 3 = s * s ^ 2 := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left (by nlinarith) hs_pos.le
      _ = s := mul_one s
  have hMs : M * s ≤ 1 / 2 := by
    calc M * s ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = 1 / 2 := by field_simp
  refine ⟨s, hs_pos, hs3_le_s.trans_lt
    (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr)), ?_⟩
  calc L * s ^ 3 ≤ M * s ^ 3 :=
        mul_le_mul_of_nonneg_right ((le_max_left L 0).trans (by dsimp [M]; linarith))
          (pow_nonneg hs_pos.le 3)
    _ = s * (s * (M * s)) := by ring
    _ < s * 1 := mul_lt_mul_of_pos_left (by nlinarith) hs_pos
    _ = s := mul_one s

/-! ### 1. Attentive Filter, Difference Quotient, and Directionally Lipschitzian Functions -/

section AttentiveAndSlope
/-- The `f`-attentive neighborhood filter `𝓝 xBar ⊓ Filter.comap f (𝓝 (f xBar))` at `xBar : E`. -/
noncomputable def nhdsAttentive {E : Type*} [TopologicalSpace E] (f : E → EReal) (xBar : E) :
    Filter E := 𝓝 xBar ⊓ Filter.comap f (𝓝 (f xBar))

/-- Definitional unfolding of `VariationalAnalysis.nhdsAttentive`. -/
theorem nhdsAttentive_def {E : Type*} [TopologicalSpace E] (f : E → EReal) (xBar : E) :
    nhdsAttentive f xBar = 𝓝 xBar ⊓ Filter.comap f (𝓝 (f xBar)) := rfl

/-- Filter-membership characterization for `VariationalAnalysis.nhdsAttentive`. -/
@[simp, grind =] theorem mem_nhdsAttentive_iff {E : Type*} [TopologicalSpace E] {f : E → EReal}
    {xBar : E} {s : Set E} :
    s ∈ nhdsAttentive f xBar ↔ s ∈ 𝓝 xBar ⊓ Filter.comap f (𝓝 (f xBar)) := Iff.rfl

/-- `nhdsAttentive f xBar` is nontrivial because it contains `pure xBar`. -/
instance instNeBotNhdsAttentive {E : Type*} [TopologicalSpace E] (f : E → EReal) (xBar : E) :
    (nhdsAttentive f xBar).NeBot := by
  refine Filter.neBot_of_le (f := pure xBar) (le_inf (pure_le_nhds xBar) ?_)
  rintro s ⟨t, ht, hts⟩; exact Filter.mem_pure.2 (hts (show f xBar ∈ t from mem_of_mem_nhds ht))

/-- When `g : E → ℝ` is continuous at `xBar`, `nhdsAttentive (g · : EReal) xBar = 𝓝 xBar`. -/
theorem nhdsAttentive_coe_eq_nhds_of_continuousAt {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    {xBar : E} (hg : ContinuousAt g xBar) :
    nhdsAttentive (fun x ↦ (g x : EReal)) xBar = 𝓝 xBar :=
  inf_eq_left.2 <| Filter.tendsto_iff_comap.1 <|
    (continuous_coe_real_ereal.tendsto (g xBar)).comp hg.tendsto

/-- Extended-real directional difference quotient `t⁻¹ * (f (z + t • v) - (f z).toReal)` at
`p = (z, v, t) : E × E × ℝ`. -/
noncomputable def dirLipSlope {E : Type*} [Add E] [SMul ℝ E] (f : E → EReal) (p : E × E × ℝ) :
    EReal := ((p.2.2⁻¹ : ℝ) : EReal) * (f (p.1 + p.2.2 • p.2.1) - ((f p.1).toReal : EReal))

/-- Definitional unfolding of `VariationalAnalysis.dirLipSlope`. -/
theorem dirLipSlope_def {E : Type*} [Add E] [SMul ℝ E] (f : E → EReal) (p : E × E × ℝ) :
    dirLipSlope f p =
      ((p.2.2⁻¹ : ℝ) : EReal) * (f (p.1 + p.2.2 • p.2.1) - ((f p.1).toReal : EReal)) := rfl

/-- Pointwise evaluation formula for `VariationalAnalysis.dirLipSlope`. -/
@[simp, grind =] theorem dirLipSlope_apply {E : Type*} [Add E] [SMul ℝ E] (f : E → EReal)
    (p : E × E × ℝ) : dirLipSlope f p =
      ((p.2.2⁻¹ : ℝ) : EReal) * (f (p.1 + p.2.2 • p.2.1) - ((f p.1).toReal : EReal)) := rfl

/-- For `g : E → ℝ`, `dirLipSlope (g · : EReal) p` equals the coerced real difference quotient. -/
theorem dirLipSlope_coe {E : Type*} [Add E] [SMul ℝ E] (g : E → ℝ) (p : E × E × ℝ) :
    dirLipSlope (fun x ↦ (g x : EReal)) p =
      (((g (p.1 + p.2.2 • p.2.1) - g p.1) / p.2.2 : ℝ) : EReal) := by
  rw [dirLipSlope_apply, EReal.toReal_coe, ← EReal.coe_sub, ← EReal.coe_mul, div_eq_inv_mul]
end AttentiveAndSlope

section DirectionalLipschitz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Rockafellar's directional Lipschitz property of `f : E → EReal` at `xBar : E` along a unit
direction `u : E`: `f` never takes the value `⊥`, is finite at `xBar`, is lower semicontinuous at
every point in a neighborhood of `xBar`, satisfies `‖u‖ = 1`, and has upper limit `< ⊤` of
`dirLipSlope f` along `nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)`. -/
def IsDirectionallyLipschitzAlongAt (f : E → EReal) (xBar u : E) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ f xBar ≠ ⊤ ∧ (∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) ∧ ‖u‖ = 1 ∧
    Filter.limsup (dirLipSlope f) (nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) < ⊤

/-- Definitional unfolding of `VariationalAnalysis.IsDirectionallyLipschitzAlongAt`. -/
theorem isDirectionallyLipschitzAlongAt_def (f : E → EReal) (xBar u : E) :
    IsDirectionallyLipschitzAlongAt f xBar u ↔
      (∀ x, f x ≠ ⊥) ∧ f xBar ≠ ⊤ ∧ (∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) ∧ ‖u‖ = 1 ∧
        Filter.limsup (dirLipSlope f) (nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) < ⊤ := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsDirectionallyLipschitzAlongAt`. -/
@[simp, grind =] theorem isDirectionallyLipschitzAlongAt_iff {f : E → EReal} {xBar u : E} :
    IsDirectionallyLipschitzAlongAt f xBar u ↔
      (∀ x, f x ≠ ⊥) ∧ f xBar ≠ ⊤ ∧ (∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) ∧ ‖u‖ = 1 ∧
        Filter.limsup (dirLipSlope f) (nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) < ⊤ := Iff.rfl

/-- If `IsDirectionallyLipschitzAlongAt f xBar u`, then `f x ≠ ⊥` for every `x : E`. -/
theorem IsDirectionallyLipschitzAlongAt.ne_bot {f : E → EReal} {xBar u : E}
    (hf : IsDirectionallyLipschitzAlongAt f xBar u) (x : E) : f x ≠ ⊥ := hf.1 x

/-- If `IsDirectionallyLipschitzAlongAt f xBar u`, then `f xBar ≠ ⊤`. -/
theorem IsDirectionallyLipschitzAlongAt.ne_top {f : E → EReal} {xBar u : E}
    (hf : IsDirectionallyLipschitzAlongAt f xBar u) : f xBar ≠ ⊤ := hf.2.1

/-- If `IsDirectionallyLipschitzAlongAt f xBar u`, then `f` is lower semicontinuous eventually
near `xBar`. -/
theorem IsDirectionallyLipschitzAlongAt.eventually_lowerSemicontinuousAt {f : E → EReal}
    {xBar u : E} (hf : IsDirectionallyLipschitzAlongAt f xBar u) :
    ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x := hf.2.2.1

/-- If `IsDirectionallyLipschitzAlongAt f xBar u`, then `f` is lower semicontinuous at `xBar`. -/
theorem IsDirectionallyLipschitzAlongAt.lowerSemicontinuousAt {f : E → EReal} {xBar u : E}
    (hf : IsDirectionallyLipschitzAlongAt f xBar u) : LowerSemicontinuousAt f xBar :=
  hf.eventually_lowerSemicontinuousAt.self_of_nhds

/-- If `IsDirectionallyLipschitzAlongAt f xBar u`, then `u` is a unit vector (`‖u‖ = 1`). -/
theorem IsDirectionallyLipschitzAlongAt.norm_eq_one {f : E → EReal} {xBar u : E}
    (hf : IsDirectionallyLipschitzAlongAt f xBar u) : ‖u‖ = 1 := hf.2.2.2.1

/-- Directional Lipschitzness of `f : E → EReal` at `xBar : E` along some unit vector `u : E`. -/
def IsDirectionallyLipschitzAt (f : E → EReal) (xBar : E) : Prop :=
  ∃ u : E, IsDirectionallyLipschitzAlongAt f xBar u

/-- Definitional unfolding of `VariationalAnalysis.IsDirectionallyLipschitzAt`. -/
theorem isDirectionallyLipschitzAt_def (f : E → EReal) (xBar : E) :
    IsDirectionallyLipschitzAt f xBar ↔ ∃ u : E, IsDirectionallyLipschitzAlongAt f xBar u := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsDirectionallyLipschitzAt`. -/
@[simp, grind =] theorem isDirectionallyLipschitzAt_iff {f : E → EReal} {xBar : E} :
    IsDirectionallyLipschitzAt f xBar ↔ ∃ u : E, IsDirectionallyLipschitzAlongAt f xBar u := Iff.rfl

/-- If `IsDirectionallyLipschitzAt f xBar`, then `f x ≠ ⊥` for every `x : E`. -/
theorem IsDirectionallyLipschitzAt.ne_bot {f : E → EReal} {xBar : E}
    (hf : IsDirectionallyLipschitzAt f xBar) (x : E) : f x ≠ ⊥ := let ⟨_, hu⟩ := hf; hu.ne_bot x

/-- If `IsDirectionallyLipschitzAt f xBar`, then `f xBar ≠ ⊤`. -/
theorem IsDirectionallyLipschitzAt.ne_top {f : E → EReal} {xBar : E}
    (hf : IsDirectionallyLipschitzAt f xBar) : f xBar ≠ ⊤ := let ⟨_, hu⟩ := hf; hu.ne_top

/-- If `IsDirectionallyLipschitzAt f xBar`, then `f` is lower semicontinuous near `xBar`. -/
theorem IsDirectionallyLipschitzAt.eventually_lowerSemicontinuousAt {f : E → EReal} {xBar : E}
    (hf : IsDirectionallyLipschitzAt f xBar) : ∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x :=
  let ⟨_, hu⟩ := hf; hu.eventually_lowerSemicontinuousAt

/-- If `IsDirectionallyLipschitzAt f xBar`, then `f` is lower semicontinuous at `xBar`. -/
theorem IsDirectionallyLipschitzAt.lowerSemicontinuousAt {f : E → EReal} {xBar : E}
    (hf : IsDirectionallyLipschitzAt f xBar) : LowerSemicontinuousAt f xBar :=
  let ⟨_, hu⟩ := hf; hu.lowerSemicontinuousAt

/-- Global directional Lipschitzness of `f : E → EReal` at every `x : E`. -/
def IsDirectionallyLipschitz (f : E → EReal) : Prop := ∀ x : E, IsDirectionallyLipschitzAt f x

/-- Definitional unfolding of `VariationalAnalysis.IsDirectionallyLipschitz`. -/
theorem isDirectionallyLipschitz_def (f : E → EReal) :
    IsDirectionallyLipschitz f ↔ ∀ x : E, IsDirectionallyLipschitzAt f x := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsDirectionallyLipschitz`. -/
@[simp, grind =] theorem isDirectionallyLipschitz_iff {f : E → EReal} :
    IsDirectionallyLipschitz f ↔ ∀ x : E, IsDirectionallyLipschitzAt f x := Iff.rfl

/-- Every globally directionally Lipschitzian function `f : E → EReal` is lower semicontinuous. -/
theorem IsDirectionallyLipschitz.lowerSemicontinuous {f : E → EReal}
    (hf : IsDirectionallyLipschitz f) : LowerSemicontinuous f :=
  fun x ↦ (hf x).lowerSemicontinuousAt

/-- If `(g · : EReal)` is globally directionally Lipschitzian, then `g` is lower semicontinuous. -/
theorem lowerSemicontinuous_of_isDirectionallyLipschitz_coe {g : E → ℝ}
    (hg : IsDirectionallyLipschitz (fun x ↦ (g x : EReal))) : LowerSemicontinuous g :=
  fun x ↦ lowerSemicontinuousAt_coe_iff.1 (hg x).lowerSemicontinuousAt

/-! ### 2. Quantitative Neighborhood-Estimate Characterizations -/

/-- Extended-real quantitative ball characterization of `IsDirectionallyLipschitzAlongAt`:
upper-limit finiteness of `dirLipSlope f` along `nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] 0` is
equivalent to the existence of `δ > 0` and `L : ℝ` bounding `f (z + t • v)` by
`(f z).toReal + t * L` across `v ∈ ball u δ`, `z ∈ ball xBar δ` with `f z ≠ ⊤` and
`(f z).toReal ∈ ball (f xBar).toReal δ`, and `t ∈ Ioc 0 δ`. -/
theorem isDirectionallyLipschitzAlongAt_iff_exists_pos_le {f : E → EReal} {xBar u : E} :
    IsDirectionallyLipschitzAlongAt f xBar u ↔
      (∀ x, f x ≠ ⊥) ∧ f xBar ≠ ⊤ ∧ (∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt f x) ∧ ‖u‖ = 1 ∧
        ∃ δ > (0 : ℝ), ∃ L : ℝ, ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
          f z ≠ ⊤ → (f z).toReal ∈ Metric.ball (f xBar).toReal δ →
            ∀ t ∈ Set.Ioc (0 : ℝ) δ, f (z + t • v) ≤ (((f z).toReal + t * L : ℝ) : EReal) := by
  rw [isDirectionallyLipschitzAlongAt_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hlim ↦ ?_, fun ⟨δ, hδ, L, hbd⟩ ↦ ?_⟩
  · have hexL : ∃ L : ℝ,
        Filter.limsup (dirLipSlope f) (nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) <
          (L : EReal) := by
      generalize hS :
        Filter.limsup (dirLipSlope f) (nhdsAttentive f xBar ×ˢ 𝓝 u ×ˢ 𝓝[>] (0 : ℝ)) = S at hlim
      induction S with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | top => exact absurd hlim (lt_irrefl ⊤)
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨L, hL⟩ := hexL
    obtain ⟨A, hA, Q, hQ, hAQ⟩ := Filter.mem_prod_iff.1 (eventually_lt_of_limsup_lt hL)
    obtain ⟨B, hB, C, hC, hBC⟩ := Filter.mem_prod_iff.1 hQ
    obtain ⟨U, hU, W, ⟨V, hV, hVW⟩, hUW⟩ := Filter.mem_inf_iff_superset.1 hA
    have hfx : ((f xBar).toReal : EReal) = f xBar := EReal.coe_toReal htop (hbot xBar)
    have hV' : ((fun r : ℝ ↦ (r : EReal)) ⁻¹' V) ∈ 𝓝 (f xBar).toReal :=
      (continuous_coe_real_ereal.tendsto (f xBar).toReal).eventually (hfx.symm ▸ hV)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.1 hV'
    obtain ⟨δ₃, hδ₃, hb₃⟩ := Metric.mem_nhds_iff.1 hB
    obtain ⟨δ₄, hδ₄, hb₄⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hC
    let δ : ℝ := min (min δ₁ δ₂) (min δ₃ (δ₄ / 2))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (half_pos hδ₄))
    refine ⟨δ, hδ_pos, L, fun v hv z hz hfz_top hfz_val t ht ↦ ?_⟩
    have hzU : z ∈ U :=
      hb₁ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz)
    have hzW : z ∈ W := hVW <| by
      change f z ∈ V; rw [← EReal.coe_toReal hfz_top (hbot z)]
      exact hb₂ (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hfz_val)
    have hzA : z ∈ A := hUW ⟨hzU, hzW⟩
    have hvB : v ∈ B :=
      hb₃ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv)
    have htC : t ∈ C := hb₄ ⟨ht.1, ht.2.trans_lt
      (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₄))⟩
    have hlt : dirLipSlope f (z, v, t) < (L : EReal) := hAQ ⟨hzA, hBC ⟨hvB, htC⟩⟩
    exact ereal_le_add_of_inv_mul_sub_le ht.1 hlt.le
  · refine (ereal_limsup_le_of_eventually_le (b := (L : EReal)) ?_).trans_lt (EReal.coe_lt_top L)
    have hfx : f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal htop (hbot xBar)).symm
    let V : Set EReal :=
      Set.Ioo (((f xBar).toReal - δ : ℝ) : EReal) (((f xBar).toReal + δ : ℝ) : EReal)
    have hV : V ∈ 𝓝 (f xBar) := by
      rw [hfx]
      exact Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith))
        (EReal.coe_lt_coe_iff.2 (by linarith))
    have hA : Metric.ball xBar δ ∩ f ⁻¹' V ∈ nhdsAttentive f xBar :=
      Filter.inter_mem (Filter.mem_inf_of_left (Metric.ball_mem_nhds xBar hδ))
        (Filter.mem_inf_of_right ⟨V, hV, Subset.rfl⟩)
    filter_upwards [prod_mem_prod hA (prod_mem_prod (Metric.ball_mem_nhds u hδ)
      (Ioc_mem_nhdsGT hδ))] with ⟨z, v, t⟩ ⟨⟨hz_ball, hfzV⟩, hv_ball, ht_Ioc⟩
    have hfz_top : f z ≠ ⊤ := (hfzV.2.trans (EReal.coe_lt_top _)).ne
    have hfz_eq : ((f z).toReal : EReal) = f z := EReal.coe_toReal hfz_top (hbot z)
    have hfz_ball : (f z).toReal ∈ Metric.ball (f xBar).toReal δ := by
      have hlo : (f xBar).toReal - δ < (f z).toReal :=
        EReal.coe_lt_coe_iff.1 (hfz_eq.symm ▸ hfzV.1)
      have hhi : (f z).toReal < (f xBar).toReal + δ :=
        EReal.coe_lt_coe_iff.1 (hfz_eq.symm ▸ hfzV.2)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    exact ereal_inv_mul_sub_le_of_le_add ht_Ioc.1
      (hbd v hv_ball z hz_ball hfz_top hfz_ball t ht_Ioc)

/-- Real-valued quantitative ball characterization of `IsDirectionallyLipschitzAlongAt` for
`x ↦ (g x : EReal)`: eventual lower semicontinuity near `xBar`, `‖u‖ = 1`, and existence of
`δ > 0` and `L : ℝ` such that `g (z + t • v) - g z ≤ t * L` whenever `v ∈ ball u δ`,
`z ∈ ball xBar δ`, `g z ∈ ball (g xBar) δ`, and `t ∈ Ioc 0 δ`. -/
theorem isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le {g : E → ℝ} {xBar u : E} :
    IsDirectionallyLipschitzAlongAt (fun x ↦ (g x : EReal)) xBar u ↔
      (∀ᶠ x in 𝓝 xBar, LowerSemicontinuousAt g x) ∧ ‖u‖ = 1 ∧
        ∃ δ > (0 : ℝ), ∃ L : ℝ, ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
          g z ∈ Metric.ball (g xBar) δ →
            ∀ t ∈ Set.Ioc (0 : ℝ) δ, g (z + t • v) - g z ≤ t * L := by
  rw [isDirectionallyLipschitzAlongAt_iff_exists_pos_le,
    and_iff_right (fun x ↦ EReal.coe_ne_bot (g x)), and_iff_right (EReal.coe_ne_top (g xBar))]
  simp_rw [lowerSemicontinuousAt_coe_iff, EReal.toReal_coe, EReal.coe_le_coe_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun δ ↦ and_congr_right fun _ ↦ exists_congr fun L ↦
    forall₂_congr fun v _ ↦ forall₂_congr fun z _ ↦ ?_
  exact ⟨fun h hgz t ht ↦ by linarith [h (EReal.coe_ne_top (g z)) hgz t ht],
    fun h _ hgz t ht ↦ by linarith [h hgz t ht]⟩

/-- Existential ball-estimate projection from `IsDirectionallyLipschitzAt` for extended-real
functions. -/
theorem IsDirectionallyLipschitzAt.exists_ball_le {f : E → EReal} {xBar : E}
    (hf : IsDirectionallyLipschitzAt f xBar) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ δ > (0 : ℝ), ∃ L : ℝ, ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
      f z ≠ ⊤ → (f z).toReal ∈ Metric.ball (f xBar).toReal δ →
        ∀ t ∈ Set.Ioc (0 : ℝ) δ, f (z + t • v) ≤ (((f z).toReal + t * L : ℝ) : EReal) :=
  let ⟨u, hu⟩ := hf
  let ⟨_, _, _, hnorm, hball⟩ := isDirectionallyLipschitzAlongAt_iff_exists_pos_le.1 hu
  ⟨u, hnorm, hball⟩

/-- Existential ball-estimate projection from `IsDirectionallyLipschitzAt` for real-valued
functions coerced to `EReal`. -/
theorem IsDirectionallyLipschitzAt.exists_ball_coe_sub_le {g : E → ℝ} {xBar : E}
    (hg : IsDirectionallyLipschitzAt (fun x ↦ (g x : EReal)) xBar) :
    ∃ u : E, ‖u‖ = 1 ∧ ∃ δ > (0 : ℝ), ∃ L : ℝ, ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
      g z ∈ Metric.ball (g xBar) δ →
        ∀ t ∈ Set.Ioc (0 : ℝ) δ, g (z + t • v) - g z ≤ t * L :=
  let ⟨u, hu⟩ := hg
  let ⟨_, hnorm, hball⟩ := isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hu
  ⟨u, hnorm, hball⟩

/-- Every function `g : E → ℝ` locally Lipschitz at `xBar` is directionally Lipschitzian at `xBar`
along every unit vector `u : E`. -/
theorem IsLocallyLipschitzAt.isDirectionallyLipschitzAlongAt_coe {g : E → ℝ} {xBar u : E}
    (hg : IsLocallyLipschitzAt g xBar) (hu : ‖u‖ = 1) :
    IsDirectionallyLipschitzAlongAt (fun x ↦ (g x : EReal)) xBar u := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.1 hg
  obtain ⟨hK_nn, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.1 hK
  rw [isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
  refine ⟨?_, hu, ?_⟩
  · filter_upwards [interior_mem_nhds.2 hU] with x hx
    exact (isLocallyLipschitzWithAt_iff.2
      ⟨hK_nn, U, mem_interior_iff_mem_nhds.1 hx, hlip⟩).continuousAt.lowerSemicontinuousAt
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    let δ : ℝ := min 1 (r / 4)
    refine ⟨δ, lt_min zero_lt_one (by positivity), 2 * K, fun v hv z hz _ t ht ↦ ?_⟩
    have hz_norm : ‖z - xBar‖ < r / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        Metric.ball_subset_ball (min_le_right 1 (r / 4)) hz
    have hv_norm : ‖v‖ < 2 := by
      have hvu : ‖v - u‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using
          Metric.ball_subset_ball (min_le_left 1 (r / 4)) hv
      calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
        _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
        _ < 1 + 1 := by rw [hu]; linarith
        _ = 2 := one_add_one_eq_two
    have ht_le : t ≤ r / 4 := ht.2.trans (min_le_right 1 (r / 4))
    have hzU : z ∈ U := hball (Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith))
    have hztvU : z + t • v ∈ U := hball <| Metric.mem_ball.2 <| by
      rw [dist_eq_norm, show z + t • v - xBar = (z - xBar) + t • v by abel]
      have htv : ‖t • v‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]; nlinarith [ht.1, norm_nonneg v]
      linarith [norm_add_le (z - xBar) (t • v)]
    calc g (z + t • v) - g z ≤ |g (z + t • v) - g z| := le_abs_self _
      _ ≤ K * ‖z + t • v - z‖ := hlip _ hztvU _ hzU
      _ = t * (K * ‖v‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
      _ ≤ t * (2 * K) := mul_le_mul_of_nonneg_left (by nlinarith [hK_nn, hv_norm]) ht.1.le

/-- On any nontrivial real normed space `E`, every function `g : E → ℝ` locally Lipschitz at
`xBar` is directionally Lipschitzian at `xBar`. -/
theorem IsLocallyLipschitzAt.isDirectionallyLipschitzAt_coe [Nontrivial E] {g : E → ℝ} {xBar : E}
    (hg : IsLocallyLipschitzAt g xBar) :
    IsDirectionallyLipschitzAt (fun x ↦ (g x : EReal)) xBar :=
  let ⟨v, hv⟩ := exists_ne (0 : E)
  ⟨‖v‖⁻¹ • v, hg.isDirectionallyLipschitzAlongAt_coe (norm_smul_inv_norm hv)⟩

/-! ### 3. Sum and Maximum Calculus Along a Common Unit Vector -/

/-- Sum rule for real-valued directionally Lipschitzian functions sharing a common unit direction
`u : E`: lower semicontinuity at `xBar` upgrades `(ψ + φ)`-attentive convergence to simultaneous
`ψ`- and `φ`-attentive convergence. -/
theorem IsDirectionallyLipschitzAlongAt.add_coe {ψ φ : E → ℝ} {xBar u : E}
    (hψ : IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u) :
    IsDirectionallyLipschitzAlongAt (fun x ↦ ((ψ x + φ x : ℝ) : EReal)) xBar u := by
  obtain ⟨hψ_lsc, hu, δ₁, hδ₁, L₁, hbd₁⟩ :=
    isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hψ
  obtain ⟨hφ_lsc, _, δ₂, hδ₂, L₂, hbd₂⟩ :=
    isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hφ
  rw [isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
  refine ⟨(hψ_lsc.and hφ_lsc).mono fun x ⟨h₁, h₂⟩ ↦ h₁.add h₂, hu, ?_⟩
  let η : ℝ := min δ₁ δ₂
  have hη : 0 < η := lt_min hδ₁ hδ₂
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1
    (hψ_lsc.self_of_nhds (ψ xBar - η / 3) (by linarith))
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1
    (hφ_lsc.self_of_nhds (φ xBar - η / 3) (by linarith))
  let δ : ℝ := min (η / 3) (min r₁ r₂)
  refine ⟨δ, lt_min (by positivity) (lt_min hr₁ hr₂), L₁ + L₂, fun v hv z hz hsum t ht ↦ ?_⟩
  have hδ_le_η : δ ≤ η := (min_le_left _ _).trans (by linarith)
  have hψ_lo : ψ xBar - η / 3 < ψ z :=
    hb₁ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
  have hφ_lo : φ xBar - η / 3 < φ z :=
    hb₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
  have hsum_abs : |(ψ z + φ z) - (ψ xBar + φ xBar)| < η / 3 :=
    (Metric.mem_ball.1 hsum).trans_le (min_le_left _ _)
  rw [abs_lt] at hsum_abs
  have hψ_ball : ψ z ∈ Metric.ball (ψ xBar) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩
  have hφ_ball : φ z ∈ Metric.ball (φ xBar) δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [min_le_right δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩
  have h₁ := hbd₁ v (Metric.ball_subset_ball (hδ_le_η.trans (min_le_left _ _)) hv)
    z (Metric.ball_subset_ball (hδ_le_η.trans (min_le_left _ _)) hz) hψ_ball
    t ⟨ht.1, ht.2.trans (hδ_le_η.trans (min_le_left _ _))⟩
  have h₂ := hbd₂ v (Metric.ball_subset_ball (hδ_le_η.trans (min_le_right _ _)) hv)
    z (Metric.ball_subset_ball (hδ_le_η.trans (min_le_right _ _)) hz) hφ_ball
    t ⟨ht.1, ht.2.trans (hδ_le_η.trans (min_le_right _ _))⟩
  linarith

private lemma dirLip_max_strict_left {ψ φ : E → ℝ} {xBar u : E} {δ₂ L₂ : ℝ}
    (hu : ‖u‖ = 1) (hδ₂ : 0 < δ₂) (hlt : ψ xBar < φ xBar)
    (hψ_cont : ContinuousAt ψ xBar) (hφ_lsc : LowerSemicontinuousAt φ xBar)
    (hbd₂ : ∀ v ∈ Metric.ball u δ₂, ∀ z ∈ Metric.ball xBar δ₂,
      φ z ∈ Metric.ball (φ xBar) δ₂ → ∀ t ∈ Set.Ioc (0 : ℝ) δ₂, φ (z + t • v) - φ z ≤ t * L₂) :
    ∃ δ > (0 : ℝ), ∃ L : ℝ, ∀ v ∈ Metric.ball u δ, ∀ z ∈ Metric.ball xBar δ,
      max (ψ z) (φ z) ∈ Metric.ball (max (ψ xBar) (φ xBar)) δ →
        ∀ t ∈ Set.Ioc (0 : ℝ) δ,
          max (ψ (z + t • v)) (φ (z + t • v)) - max (ψ z) (φ z) ≤ t * L := by
  let gap : ℝ := (φ xBar - ψ xBar) / 2
  have hev_ψ : ∀ᶠ x in 𝓝 xBar, ψ x < ψ xBar + gap :=
    hψ_cont.tendsto.eventually (Iio_mem_nhds (by dsimp [gap]; linarith))
  have hev_φ : ∀ᶠ x in 𝓝 xBar, φ xBar - gap < φ x :=
    hφ_lsc (φ xBar - gap) (by dsimp [gap]; linarith)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hev_ψ.and hev_φ)
  have hmax_eq : ∀ x ∈ Metric.ball xBar r, max (ψ x) (φ x) = φ x := fun x hx ↦ by
    obtain ⟨h₁, h₂⟩ := hball hx; exact max_eq_right (by dsimp [gap] at h₁ h₂; linarith)
  let δ : ℝ := min (min 1 δ₂) (r / 4)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ, lt_min (lt_min zero_lt_one hδ₂) (by positivity), L₂, fun v hv z hz hmax_z t ht ↦ ?_⟩
  have hz_r : ‖z - xBar‖ < r / 4 := by
    simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hz
  have hv_norm : ‖v‖ < 2 := by
    have hvu : ‖v - u‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hv
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ < 1 + 1 := by rw [hu]; linarith
      _ = 2 := one_add_one_eq_two
  have ht_le : t ≤ r / 4 := ht.2.trans (min_le_right _ _)
  have hzr : z ∈ Metric.ball xBar r := Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith)
  have hztvr : z + t • v ∈ Metric.ball xBar r := Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show z + t • v - xBar = (z - xBar) + t • v by abel]
    have htv : ‖t • v‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]; nlinarith [ht.1, norm_nonneg v]
    linarith [norm_add_le (z - xBar) (t • v)]
  rw [hmax_eq z hzr, max_eq_right hlt.le] at hmax_z
  rw [hmax_eq (z + t • v) hztvr, hmax_eq z hzr]
  exact hbd₂ v (Metric.ball_subset_ball hδ_le₂ hv) z (Metric.ball_subset_ball hδ_le₂ hz)
    (Metric.ball_subset_ball hδ_le₂ hmax_z) t ⟨ht.1, ht.2.trans hδ_le₂⟩

/-- Pointwise maximum rule for real-valued directionally Lipschitzian functions along a common unit
vector `u : E`: assuming continuity only of whichever branch is strictly inactive at `xBar`
(`ψ xBar < φ xBar → ContinuousAt ψ xBar` and `φ xBar < ψ xBar → ContinuousAt φ xBar`),
`x ↦ max (ψ x) (φ x)` is directionally Lipschitzian along `u` at `xBar`. -/
theorem IsDirectionallyLipschitzAlongAt.max_coe {ψ φ : E → ℝ} {xBar u : E}
    (hψ : IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u)
    (hψc : ψ xBar < φ xBar → ContinuousAt ψ xBar)
    (hφc : φ xBar < ψ xBar → ContinuousAt φ xBar) :
    IsDirectionallyLipschitzAlongAt (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) xBar u := by
  obtain ⟨hψ_lsc, hu, δ₁, hδ₁, L₁, hbd₁⟩ :=
    isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hψ
  obtain ⟨hφ_lsc, _, δ₂, hδ₂, L₂, hbd₂⟩ :=
    isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hφ
  rw [isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
  refine ⟨(hψ_lsc.and hφ_lsc).mono fun x ⟨h₁, h₂⟩ ↦ h₁.sup h₂, hu, ?_⟩
  rcases lt_trichotomy (ψ xBar) (φ xBar) with hlt | heq | hgt
  · exact dirLip_max_strict_left hu hδ₂ hlt (hψc hlt) hφ_lsc.self_of_nhds hbd₂
  · let η : ℝ := min δ₁ δ₂
    have hη : 0 < η := lt_min hδ₁ hδ₂
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 (hψ_lsc.self_of_nhds (ψ xBar - η) (by linarith))
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1 (hφ_lsc.self_of_nhds (φ xBar - η) (by linarith))
    let δ : ℝ := min η (min r₁ r₂)
    refine ⟨δ, lt_min hη (lt_min hr₁ hr₂), max L₁ L₂, fun v hv z hz hmax_z t ht ↦ ?_⟩
    have hδ_le_η : δ ≤ η := min_le_left _ _
    have hψ_lo : ψ xBar - η < ψ z :=
      hb₁ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
    have hφ_lo : φ xBar - η < φ z :=
      hb₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
    have hmax_hi : max (ψ z) (φ z) < ψ xBar + η := by
      have hm := (Metric.mem_ball.1 hmax_z).trans_le hδ_le_η
      rw [heq, max_self, Real.dist_eq, abs_lt] at hm; linarith [hm.2]
    have hψ_ball : ψ z ∈ Metric.ball (ψ xBar) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_left δ₁ δ₂],
        by linarith [le_max_left (ψ z) (φ z), min_le_left δ₁ δ₂]⟩
    have hφ_ball : φ z ∈ Metric.ball (φ xBar) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [min_le_right δ₁ δ₂],
        by linarith [le_max_right (ψ z) (φ z), min_le_right δ₁ δ₂, heq]⟩
    have h₁ := hbd₁ v (Metric.ball_subset_ball (hδ_le_η.trans (min_le_left _ _)) hv)
      z (Metric.ball_subset_ball (hδ_le_η.trans (min_le_left _ _)) hz) hψ_ball
      t ⟨ht.1, ht.2.trans (hδ_le_η.trans (min_le_left _ _))⟩
    have h₂ := hbd₂ v (Metric.ball_subset_ball (hδ_le_η.trans (min_le_right _ _)) hv)
      z (Metric.ball_subset_ball (hδ_le_η.trans (min_le_right _ _)) hz) hφ_ball
      t ⟨ht.1, ht.2.trans (hδ_le_η.trans (min_le_right _ _))⟩
    exact sub_le_iff_le_add'.2 <| max_le
      (by linarith [le_max_left (ψ z) (φ z),
        mul_le_mul_of_nonneg_left (le_max_left L₁ L₂) ht.1.le])
      (by linarith [le_max_right (ψ z) (φ z),
        mul_le_mul_of_nonneg_left (le_max_right L₁ L₂) ht.1.le])
  · obtain ⟨δ, hδ, L, hbd⟩ := dirLip_max_strict_left hu hδ₁ hgt (hφc hgt) hψ_lsc.self_of_nhds hbd₁
    refine ⟨δ, hδ, L, fun v hv z hz hmax_z t ht ↦ ?_⟩
    rw [max_comm (ψ z), max_comm (ψ xBar)] at hmax_z
    simpa only [max_comm (ψ (z + t • v)), max_comm (ψ z)] using hbd v hv z hz hmax_z t ht

/-- Pointwise maximum rule along `u` when both `ψ` and `φ` are continuous at `xBar`. -/
theorem IsDirectionallyLipschitzAlongAt.max_coe_of_continuousAt {ψ φ : E → ℝ} {xBar u : E}
    (hψ : IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u)
    (hψc : ContinuousAt ψ xBar) (hφc : ContinuousAt φ xBar) :
    IsDirectionallyLipschitzAlongAt (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) xBar u :=
  hψ.max_coe hφ (fun _ ↦ hψc) (fun _ ↦ hφc)

/-- Pointwise maximum rule along `u` at a tie point `ψ xBar = φ xBar`, requiring no continuity
beyond directional Lipschitzness. -/
theorem IsDirectionallyLipschitzAlongAt.max_coe_of_eq {ψ φ : E → ℝ} {xBar u : E}
    (hψ : IsDirectionallyLipschitzAlongAt (fun x ↦ (ψ x : EReal)) xBar u)
    (hφ : IsDirectionallyLipschitzAlongAt (fun x ↦ (φ x : EReal)) xBar u)
    (heq : ψ xBar = φ xBar) :
    IsDirectionallyLipschitzAlongAt (fun x ↦ ((max (ψ x) (φ x) : ℝ) : EReal)) xBar u :=
  hψ.max_coe hφ (fun h ↦ absurd heq h.ne) (fun h ↦ absurd heq.symm h.ne)

/-- Finite `Finset.sup'` maximum rule along a common unit direction `u : E` for families of
real-valued functions continuous at `xBar`. -/
theorem isDirectionallyLipschitzAlongAt_sup'_coe_of_continuousAt {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {g : ι → E → ℝ} {xBar u : E}
    (hdir : ∀ i ∈ s, IsDirectionallyLipschitzAlongAt (fun x ↦ (g i x : EReal)) xBar u)
    (hcont : ∀ i ∈ s, ContinuousAt (g i) xBar) :
    IsDirectionallyLipschitzAlongAt
      (fun x ↦ ((s.sup' hs (fun i ↦ g i x) : ℝ) : EReal)) xBar u := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hdir a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hdir a (Finset.mem_cons_self a t)).max_coe_of_continuousAt
      (ih (fun i hi ↦ hdir i (Finset.mem_cons_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_cons_of_mem hi)))
      (hcont a (Finset.mem_cons_self a t))
      (continuousAt_sup' ht fun i hi ↦ hcont i (Finset.mem_cons_of_mem hi))
end DirectionalLipschitz

/-! ### 4. Clarke Hypertangents and Exact Distance Penalization -/

section HypertangentAndPenalty
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Clarke hypertangent condition for `u : E` to `Ω : Set E` at `xBar : E`: `xBar ∈ Ω` and there
exists `ε > 0` such that `y + t • v ∈ Ω` for every `y ∈ Ω` with `‖y - xBar‖ < ε`, every `v : E`
with `‖v - u‖ < ε`, and every `t ∈ Set.Ioo 0 ε`. -/
def IsClarkeHypertangentAt (Ω : Set E) (xBar u : E) : Prop :=
  xBar ∈ Ω ∧ ∃ ε > (0 : ℝ), ∀ y ∈ Ω, ‖y - xBar‖ < ε →
    ∀ v, ‖v - u‖ < ε → ∀ t ∈ Set.Ioo (0 : ℝ) ε, y + t • v ∈ Ω

/-- Definitional unfolding of `VariationalAnalysis.IsClarkeHypertangentAt`. -/
theorem isClarkeHypertangentAt_def (Ω : Set E) (xBar u : E) :
    IsClarkeHypertangentAt Ω xBar u ↔
      xBar ∈ Ω ∧ ∃ ε > (0 : ℝ), ∀ y ∈ Ω, ‖y - xBar‖ < ε →
        ∀ v, ‖v - u‖ < ε → ∀ t ∈ Set.Ioo (0 : ℝ) ε, y + t • v ∈ Ω := Iff.rfl

/-- Logical characterization of `VariationalAnalysis.IsClarkeHypertangentAt`. -/
@[simp, grind =] theorem isClarkeHypertangentAt_iff {Ω : Set E} {xBar u : E} :
    IsClarkeHypertangentAt Ω xBar u ↔
      xBar ∈ Ω ∧ ∃ ε > (0 : ℝ), ∀ y ∈ Ω, ‖y - xBar‖ < ε →
        ∀ v, ‖v - u‖ < ε → ∀ t ∈ Set.Ioo (0 : ℝ) ε, y + t • v ∈ Ω := Iff.rfl

/-- Base-point membership projection `IsClarkeHypertangentAt Ω xBar u → xBar ∈ Ω`. -/
theorem IsClarkeHypertangentAt.mem {Ω : Set E} {xBar u : E}
    (hhyp : IsClarkeHypertangentAt Ω xBar u) : xBar ∈ Ω := hhyp.1

/-- For a convex set `Ω : Set E` containing `xBar`, any direction `u : E` admitting `c > 0` with
`xBar + c • u ∈ interior Ω` is a Clarke hypertangent to `Ω` at `xBar`. -/
theorem isClarkeHypertangentAt_of_convex_of_mem_interior {Ω : Set E} (hΩ : Convex ℝ Ω) {xBar u : E}
    (hx : xBar ∈ Ω) (hint : ∃ c > (0 : ℝ), xBar + c • u ∈ interior Ω) :
    IsClarkeHypertangentAt Ω xBar u := by
  obtain ⟨c, hc, hmem⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hmem)
  let ε : ℝ := min c (r / (1 + c))
  refine ⟨hx, ε, lt_min hc (div_pos hr (by positivity)), fun y hy hy_norm v hv_norm t ht ↦ ?_⟩
  have htc_pos : 0 < t / c := div_pos ht.1 hc
  have htc_lt : t / c < 1 := (div_lt_one hc).2 (ht.2.trans_le (min_le_left _ _))
  have hw_mem : y + c • v ∈ Ω := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show y + c • v - (xBar + c • u) = (y - xBar) + c • (v - u) by
      rw [smul_sub]; abel]
    have hε_le : (1 + c) * ε ≤ r :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ r (by positivity))
    calc ‖(y - xBar) + c • (v - u)‖ ≤ ‖y - xBar‖ + ‖c • (v - u)‖ := norm_add_le _ _
      _ = ‖y - xBar‖ + c * ‖v - u‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ < (1 + c) * ε := by nlinarith
      _ ≤ r := hε_le
  have hconv : (1 - t / c) • y + (t / c) • (y + c • v) ∈ Ω :=
    hΩ hy hw_mem (sub_nonneg.2 htc_lt.le) htc_pos.le (sub_add_cancel 1 (t / c))
  convert hconv using 1
  rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ t hc.ne']; abel

/-- **Exact metric-distance penalization under directional Lipschitzness and hypertangent
inwardness**: if `Ω` is closed, `xBar` is a local minimizer of `f` on `Ω`, `f` is continuous at
`xBar`, and `f` is directionally Lipschitzian at `xBar` along a Clarke hypertangent `u` to `Ω` at
`xBar`, then there exists `τ₀ ≥ 0` such that `x ↦ f x + τ * Metric.infDist x Ω` has an
unconstrained local minimum at `xBar` for every `τ ≥ τ₀`. -/
theorem exists_penalty_isLocalMin_add_mul_infDist_of_isClarkeHypertangentAt {Ω : Set E}
    (hΩ : IsClosed Ω) {f : E → ℝ} {xBar u : E} (hmin : IsLocalMinOn f Ω xBar)
    (hcont : ContinuousAt f xBar)
    (hdir : IsDirectionallyLipschitzAlongAt (fun x ↦ (f x : EReal)) xBar u)
    (hhyp : IsClarkeHypertangentAt Ω xBar u) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ τ ≥ τ₀, IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar := by
  obtain ⟨hx, ε, hε, hhyp_in⟩ := isClarkeHypertangentAt_iff.1 hhyp
  obtain ⟨_, hu_norm, δ, hδ, L, hbd⟩ := isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hdir
  obtain ⟨r_min, hr_min, hb_min⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hmin)
  obtain ⟨r_cont, hr_cont, hb_cont⟩ :=
    Metric.mem_nhds_iff.1 (hcont.tendsto.eventually (Metric.ball_mem_nhds (f xBar) hδ))
  let β : ℝ := 4 / ε
  have hβ_pos : 0 < β := div_pos (by norm_num) hε
  let τ₀ : ℝ := max 0 (β * L)
  refine ⟨τ₀, le_max_left _ _, fun τ hτ ↦ ?_⟩
  let ρ₁ : ℝ := min (min (ε / 4) δ) r_cont
  let ρ₂ : ℝ := min (min (ε / 2) δ / (β + 1)) (r_min / (β + 2))
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min (lt_min (lt_min (by positivity) hδ) hr_cont)
    (lt_min (div_pos (lt_min (half_pos hε) hδ) (by positivity)) (div_pos hr_min (by positivity)))
  refine Filter.mem_of_superset (Metric.ball_mem_nhds xBar hρ) fun z hz ↦ ?_
  change f xBar + τ * Metric.infDist xBar Ω ≤ f z + τ * Metric.infDist z Ω
  rw [Metric.infDist_zero_of_mem hx, mul_zero, add_zero]
  have hz_norm : ‖z - xBar‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hρ_ε4 : ρ ≤ ε / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hρ_δ : ρ ≤ δ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hρ_cont : ρ ≤ r_cont := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_t : (β + 1) * ρ ≤ min (ε / 2) δ :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hρ_min : (β + 2) * ρ ≤ r_min :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  by_cases hzΩ : z ∈ Ω
  · have hz_rmin : z ∈ Metric.ball xBar r_min := Metric.mem_ball.2 (by
      rw [dist_eq_norm]; nlinarith [hβ_pos])
    linarith [hb_min hz_rmin hzΩ,
      mul_nonneg ((le_max_left 0 (β * L)).trans hτ) (Metric.infDist_nonneg (x := z) (s := Ω))]
  · set d : ℝ := Metric.infDist z Ω
    have hd_pos : 0 < d := (hΩ.notMem_iff_infDist_pos ⟨xBar, hx⟩).1 hzΩ
    have hd_lt_ρ : d < ρ := (Metric.infDist_le_dist_of_mem hx).trans_lt (by rwa [dist_eq_norm])
    obtain ⟨y, hyΩ, hzy⟩ := (Metric.infDist_lt_iff ⟨xBar, hx⟩).1 (lt_two_mul_self hd_pos)
    rw [dist_eq_norm] at hzy
    let t : ℝ := β * d
    have ht_pos : 0 < t := mul_pos hβ_pos hd_pos
    have ht_lt : t < min (ε / 2) δ := (by dsimp [t]; nlinarith [hβ_pos, hd_pos] :
      t < (β + 1) * ρ).trans_le hρ_t
    let w : E := u + t⁻¹ • (z - y)
    have hwu : ‖w - u‖ < ε := by
      dsimp [w]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_pos.2 ht_pos).le]
      have hmul : t⁻¹ * ‖z - y‖ < t⁻¹ * (2 * d) := mul_lt_mul_of_pos_left hzy (inv_pos.2 ht_pos)
      have hval : t⁻¹ * (2 * d) = ε / 2 := by dsimp [t, β]; field_simp [hd_pos.ne', hε.ne']; ring
      linarith
    have hy_norm : ‖y - xBar‖ < ε := by
      calc ‖y - xBar‖ = ‖(y - z) + (z - xBar)‖ := by abel_nf
        _ ≤ ‖y - z‖ + ‖z - xBar‖ := norm_add_le _ _
        _ < ε := by rw [norm_sub_rev]; linarith
    have hztu_eq : y + t • w = z + t • u := by
      dsimp [w]; rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
    have ht_ε : t < ε := ht_lt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
    have hztu_rmin : z + t • u ∈ Metric.ball xBar r_min := Metric.mem_ball.2 <| by
      rw [dist_eq_norm, show z + t • u - xBar = (z - xBar) + t • u by abel]
      have htu : ‖t • u‖ = β * d := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      linarith [norm_add_le (z - xBar) (t • u), show ρ + β * d < (β + 2) * ρ by nlinarith]
    have hfx_le_ztu : f xBar ≤ f (z + t • u) :=
      hb_min hztu_rmin (hztu_eq ▸ hhyp_in y hyΩ hy_norm w hwu t ⟨ht_pos, ht_ε⟩)
    have hfz_diff : f (z + t • u) - f z ≤ t * L :=
      hbd u (Metric.mem_ball_self hδ) z (Metric.ball_subset_ball hρ_δ hz)
        (hb_cont (Metric.ball_subset_ball hρ_cont hz)) t ⟨ht_pos, ht_lt.le.trans (min_le_right _ _)⟩
    have hpen : t * L ≤ τ * d := by
      dsimp [t]; rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right ((le_max_right 0 (β * L)).trans hτ) hd_pos.le
    linarith
end HypertangentAndPenalty

section HypertangentHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Every Clarke hypertangent to `Ω : Set H` at `xBar` belongs to `clarkeTangentCone Ω xBar`. -/
theorem IsClarkeHypertangentAt.mem_clarkeTangentCone {Ω : Set H} {xBar u : H}
    (hhyp : IsClarkeHypertangentAt Ω xBar u) : u ∈ clarkeTangentCone Ω xBar := by
  obtain ⟨hx, ε, hε, hin⟩ := isClarkeHypertangentAt_iff.1 hhyp
  rw [mem_clarkeTangentCone_iff]
  refine ⟨hx, fun δ hδ ↦ ?_⟩
  filter_upwards [prod_mem_prod
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds xBar hε)))
    (Ioo_mem_nhdsGT hε)] with ⟨y, t⟩ ⟨⟨hyΩ, hy_ball⟩, ht_Ioo⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  exact ⟨u, by simpa using hδ, hin y hyΩ hy_ball u (by simpa using hε) t ht_Ioo⟩
end HypertangentHilbert

section LocallyLipschitzPenalty
variable {E : Type*} [SeminormedAddCommGroup E]
/-- **Exact distance penalization for locally `K`-Lipschitz functions**: if `xBar ∈ Ω`,
`IsLocalMinOn f Ω xBar`, `IsLocallyLipschitzWithAt K f xBar`, and `K ≤ τ`, then `xBar` is an
unconstrained local minimizer of `x ↦ f x + τ * Metric.infDist x Ω` without any closedness or
hypertangent assumption on `Ω`. -/
theorem IsLocallyLipschitzWithAt.isLocalMin_add_mul_infDist {Ω : Set E} {K τ : ℝ} {f : E → ℝ}
    {xBar : E} (hx : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hlip : IsLocallyLipschitzWithAt K f xBar) (hKτ : K ≤ τ) :
    IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar := by
  obtain ⟨hK0, U, hU, hlipU⟩ := isLocallyLipschitzWithAt_iff.1 hlip
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (Filter.inter_mem hU (eventually_nhdsWithin_iff.1 hmin))
  refine Filter.mem_of_superset (Metric.ball_mem_nhds xBar (div_pos hr (by norm_num : (0 : ℝ) < 3)))
    fun y hy ↦ ?_
  have hy_dist : dist y xBar < r / 3 := Metric.mem_ball.1 hy
  change f xBar + τ * Metric.infDist xBar Ω ≤ f y + τ * Metric.infDist y Ω
  rw [Metric.infDist_zero_of_mem hx, mul_zero, add_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (r / 3) (ε / (K + 1))
  obtain ⟨s, hsΩ, hys⟩ := (Metric.infDist_lt_iff ⟨xBar, hx⟩).1
    (lt_add_of_pos_right (Metric.infDist y Ω) (lt_min (by positivity) (by positivity) : 0 < δ))
  have hdy_le : Metric.infDist y Ω ≤ dist y xBar := Metric.infDist_le_dist_of_mem hx
  have hs_ball : s ∈ Metric.ball xBar r := by
    rw [Metric.mem_ball]; have htri := dist_triangle s y xBar; rw [dist_comm s y] at htri
    linarith [min_le_left (r / 3) (ε / (K + 1))]
  have hy_ball : y ∈ Metric.ball xBar r := Metric.ball_subset_ball (by linarith) hy
  have hfs_diff : f s - f y ≤ K * dist y s := by
    rw [dist_comm, dist_eq_norm]
    exact (le_abs_self _).trans (hlipU s (hball hs_ball).1 y (hball hy_ball).1)
  have hKδ : K * δ ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  nlinarith [(hball hs_ball).2 hsΩ,
    mul_le_mul_of_nonneg_right hKτ (Metric.infDist_nonneg (x := y) (s := Ω))]

/-- If `xBar ∈ Ω`, `IsLocalMinOn f Ω xBar`, and `IsLocallyLipschitzAt f xBar`, then there exists a
strictly positive threshold `τ₀ > 0` such that `x ↦ f x + τ * Metric.infDist x Ω` has an
unconstrained local minimum at `xBar` for all `τ ≥ τ₀`. -/
theorem IsLocallyLipschitzAt.exists_pos_isLocalMin_add_mul_infDist {Ω : Set E} {f : E → ℝ}
    {xBar : E} (hx : xBar ∈ Ω) (hmin : IsLocalMinOn f Ω xBar)
    (hlip : IsLocallyLipschitzAt f xBar) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ≥ τ₀, IsLocalMin (fun x ↦ f x + τ * Metric.infDist x Ω) xBar := by
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.1 hlip
  exact ⟨K + 1, by linarith [hK.nonneg], fun τ hτ ↦
    hK.isLocalMin_add_mul_infDist hx hmin (by linarith)⟩
end LocallyLipschitzPenalty

/-! ### 5. Odd Real Cube Root and Rockafellar Benchmark Witnesses -/

section RealCbrt
/-- The odd real cube-root function `ℝ → ℝ`, mapping `x ≥ 0` to `x ^ (1 / 3 : ℝ)` and `x < 0` to
`-((-x) ^ (1 / 3 : ℝ))`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `VariationalAnalysis.realCbrt`. -/
theorem realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) := rfl

/-- At `0`, `realCbrt 0 = 0`. -/
@[simp, grind =] theorem realCbrt_zero : realCbrt 0 = 0 := by simp [realCbrt_def]

/-- On `[0, ∞)`, `realCbrt x = x ^ (1 / 3 : ℝ)`. -/
theorem realCbrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) : realCbrt x = x ^ (1 / 3 : ℝ) := by
  simp [realCbrt_def, hx]

/-- On `(-∞, 0]`, `realCbrt x = -((-x) ^ (1 / 3 : ℝ))`. -/
theorem realCbrt_of_nonpos {x : ℝ} (hx : x ≤ 0) : realCbrt x = -((-x) ^ (1 / 3 : ℝ)) := by
  rcases eq_or_lt_of_le hx with rfl | hlt; · simp
  · simp [realCbrt_def, not_le.2 hlt]

/-- Odd symmetry of `realCbrt`: `realCbrt (-x) = -realCbrt x` for all `x : ℝ`. -/
@[simp, grind =] theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realCbrt_of_nonneg (by linarith), realCbrt_of_nonpos hx.le, neg_neg]
  · simp
  · rw [realCbrt_of_nonpos (by linarith), realCbrt_of_nonneg hx.le, neg_neg]

/-- Right-inverse cubing identity: `(realCbrt x) ^ 3 = x` for every `x : ℝ`. -/
@[simp, grind =] theorem pow_three_realCbrt (x : ℝ) : realCbrt x ^ 3 = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [realCbrt_of_nonneg hx, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  · have hpos : 0 ≤ -x := by linarith
    have h1 : realCbrt (-x) ^ 3 = -x := by
      rw [realCbrt_of_nonneg hpos, ← Real.rpow_natCast, ← Real.rpow_mul hpos]; norm_num
    rw [realCbrt_neg, Odd.neg_pow (by decide : Odd 3)] at h1; linarith

/-- Left-inverse cubing identity: `realCbrt (x ^ 3) = x` for every `x : ℝ`. -/
@[simp, grind =] theorem realCbrt_pow_three (x : ℝ) : realCbrt (x ^ 3) = x :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective (pow_three_realCbrt (x ^ 3))

/-- `realCbrt` is continuous on `ℝ`. -/
theorem continuous_realCbrt : Continuous realCbrt := by
  have hc : Continuous (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)
  refine Continuous.if_le hc (hc.comp continuous_neg).neg continuous_const continuous_id ?_
  rintro x rfl; simp

/-- `realCbrt` is strictly increasing on `ℝ`. -/
theorem strictMono_realCbrt : StrictMono realCbrt := fun x y hxy ↦ by
  by_contra hle
  have hcube := (Odd.strictMono_pow (by decide : Odd 3)).monotone (not_lt.1 hle)
  rw [pow_three_realCbrt, pow_three_realCbrt] at hcube; linarith

private lemma hasStrictDerivAt_realCbrt {x : ℝ} (hx : x ≠ 0) :
    HasStrictDerivAt realCbrt (1 / (3 * realCbrt x ^ 2)) x := by
  have hne : realCbrt x ≠ 0 := fun h0 ↦ hx (by rw [← pow_three_realCbrt x, h0]; norm_num)
  have hpow : HasStrictDerivAt (fun y : ℝ ↦ y ^ 3) (3 * realCbrt x ^ 2) (realCbrt x) := by
    simpa using hasStrictDerivAt_pow 3 (realCbrt x)
  rw [one_div]
  exact HasStrictDerivAt.of_local_left_inverse continuous_realCbrt.continuousAt hpow
    (mul_ne_zero three_ne_zero (pow_ne_zero 2 hne)) (Eventually.of_forall pow_three_realCbrt)

/-- Away from `0`, `realCbrt` has derivative `1 / (3 * realCbrt x ^ 2)` at `x`. -/
theorem hasDerivAt_realCbrt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt realCbrt (1 / (3 * realCbrt x ^ 2)) x := (hasStrictDerivAt_realCbrt hx).hasDerivAt

/-- At every nonzero point `x ≠ 0`, `realCbrt` is locally Lipschitz. -/
theorem isLocallyLipschitzAt_realCbrt_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    IsLocallyLipschitzAt realCbrt x := by
  have hstrict := (hasStrictDerivAt_realCbrt hx).hasStrictFDerivAt
  let L : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight (1 / (3 * realCbrt x ^ 2))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hstrict.isLittleO.bound zero_lt_one)
  refine isLocallyLipschitzAt_iff.2 ⟨‖L‖ + 1, isLocallyLipschitzWithAt_iff.2
    ⟨by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr, fun y hy z hz ↦ ?_⟩⟩
  have hmem : (y, z) ∈ Metric.ball (x, x) r := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
  have hbd : |realCbrt y - realCbrt z - L (y - z)| ≤ ‖y - z‖ := by
    simpa [L, one_mul, Real.norm_eq_abs] using hball hmem
  have h1 : |realCbrt y - realCbrt z| ≤ |realCbrt y - realCbrt z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (realCbrt y - realCbrt z - L (y - z)) (L (y - z))
  have h2 : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

/-- At `0`, `realCbrt` is not locally Lipschitz because its difference quotients blow up at rate
`t ^ (-2 / 3)`. -/
theorem not_isLocallyLipschitzAt_realCbrt_zero : ¬ IsLocallyLipschitzAt realCbrt 0 := by
  intro hlip
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_iff.1 hlip
  obtain ⟨_, U, hU, hlipU⟩ := isLocallyLipschitzWithAt_iff.1 hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨s, hs_pos, hs3_lt_r, hKs3⟩ := exists_pos_cube_lt_and_mul_cube_lt hr K
  have hs3_mem : s ^ 3 ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hs_pos 3)]; exact hs3_lt_r
  have hineq := hlipU (s ^ 3) hs3_mem 0 (hball (Metric.mem_ball_self hr))
  rw [realCbrt_pow_three, realCbrt_zero, sub_zero, sub_zero, Real.norm_eq_abs,
    abs_of_pos hs_pos, abs_of_pos (pow_pos hs_pos 3)] at hineq; linarith

/-- Despite failing to be locally Lipschitz at `0`, `realCbrt` is directionally Lipschitzian at `0`
along `-1` because `realCbrt` is monotone increasing and steps near `-1` decrease the argument. -/
theorem isDirectionallyLipschitzAlongAt_realCbrt_zero_neg_one :
    IsDirectionallyLipschitzAlongAt (fun x : ℝ ↦ (realCbrt x : EReal)) 0 (-1) := by
  rw [isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le]
  refine ⟨Eventually.of_forall fun x ↦ continuous_realCbrt.continuousAt.lowerSemicontinuousAt,
    by norm_num, 1 / 2, by norm_num, 0, fun v hv z _ _ t ht ↦ ?_⟩
  have hv_neg : v < 0 := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv; linarith
  linarith [strictMono_realCbrt (show z + t • v < z by rw [smul_eq_mul]; nlinarith [ht.1])]

/-- Along the opposite unit direction `+1`, `realCbrt` is not directionally Lipschitzian at `0`. -/
theorem not_isDirectionallyLipschitzAlongAt_realCbrt_zero_one :
    ¬ IsDirectionallyLipschitzAlongAt (fun x : ℝ ↦ (realCbrt x : EReal)) 0 1 := by
  intro hdir
  obtain ⟨_, _, δ, hδ, L, hbd⟩ := isDirectionallyLipschitzAlongAt_coe_iff_exists_pos_le.1 hdir
  obtain ⟨s, hs_pos, hs3_lt_δ, hLs3⟩ := exists_pos_cube_lt_and_mul_cube_lt hδ L
  have hineq := hbd 1 (Metric.mem_ball_self hδ) 0 (Metric.mem_ball_self hδ)
    (by rw [realCbrt_zero]; exact Metric.mem_ball_self hδ) (s ^ 3) ⟨pow_pos hs_pos 3, hs3_lt_δ.le⟩
  rw [zero_add, smul_eq_mul, mul_one, realCbrt_pow_three, realCbrt_zero, sub_zero] at hineq
  linarith

/-- `x ↦ (realCbrt x : EReal)` is globally directionally Lipschitzian on `ℝ`, strictly separating
`IsDirectionallyLipschitz` from `LocallyLipschitz`. -/
theorem isDirectionallyLipschitz_realCbrt :
    IsDirectionallyLipschitz (fun x : ℝ ↦ (realCbrt x : EReal)) := fun x ↦
  (eq_or_ne x 0).elim (fun h ↦ h ▸ ⟨-1, isDirectionallyLipschitzAlongAt_realCbrt_zero_neg_one⟩)
    fun hx ↦ (isLocallyLipschitzAt_realCbrt_of_ne_zero hx).isDirectionallyLipschitzAt_coe

/-- On `Set.Ici (0 : ℝ)`, `0` is a global minimizer of `realCbrt`. -/
theorem isMinOn_realCbrt_Ici_zero : IsMinOn realCbrt (Set.Ici (0 : ℝ)) 0 := fun _ hx ↦ by
  simpa using strictMono_realCbrt.monotone hx

/-- `-1` is not a Clarke hypertangent to `Set.Ici (0 : ℝ)` at `0`. -/
theorem not_isClarkeHypertangentAt_Ici_zero_neg_one :
    ¬ IsClarkeHypertangentAt (Set.Ici (0 : ℝ)) 0 (-1) := by
  rintro ⟨_, ε, hε, hin⟩
  have hmem := hin 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (by simpa using hε) (-1)
    (by simpa using hε) (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  rw [zero_add, smul_eq_mul, mul_neg_one, mem_Ici] at hmem; linarith

/-- Sharpness of the common hypertangent direction in
`exists_penalty_isLocalMin_add_mul_infDist_of_isClarkeHypertangentAt`: although `Set.Ici (0 : ℝ)`
is closed, `0` minimizes the continuous function `realCbrt` on `Set.Ici (0 : ℝ)`, and `realCbrt` is
directionally Lipschitzian at `0` (along `-1`), `x ↦ realCbrt x + τ * Metric.infDist x (Set.Ici 0)`
fails to have a local minimum at `0` for every real penalty weight `τ : ℝ`. -/
theorem not_isLocalMin_realCbrt_add_mul_infDist_Ici_zero (τ : ℝ) :
    ¬ IsLocalMin (fun x : ℝ ↦ realCbrt x + τ * Metric.infDist x (Set.Ici (0 : ℝ))) 0 := by
  intro hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hmin
  obtain ⟨s, hs_pos, hs3_lt_r, hτs3⟩ := exists_pos_cube_lt_and_mul_cube_lt hr τ
  have hx_mem : -(s ^ 3) ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (pow_pos hs_pos 3)]
    exact hs3_lt_r
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hineq := hball hx_mem
  have hdist_le : Metric.infDist (-(s ^ 3)) (Set.Ici (0 : ℝ)) ≤ s ^ 3 :=
    (Metric.infDist_le_dist_of_mem h0_mem).trans_eq
      (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (pow_pos hs_pos 3)])
  have hdist_ge : s ^ 3 ≤ Metric.infDist (-(s ^ 3)) (Set.Ici (0 : ℝ)) :=
    (Metric.le_infDist ⟨0, h0_mem⟩).2 fun y hy ↦ by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [pow_pos hs_pos 3, mem_Ici.1 hy])]
      linarith [mem_Ici.1 hy]
  change realCbrt 0 + τ * Metric.infDist (0 : ℝ) (Set.Ici (0 : ℝ)) ≤
    realCbrt (-(s ^ 3)) + τ * Metric.infDist (-(s ^ 3)) (Set.Ici (0 : ℝ)) at hineq
  rw [realCbrt_zero, Metric.infDist_zero_of_mem h0_mem, mul_zero, add_zero,
    realCbrt_neg, realCbrt_pow_three, le_antisymm hdist_le hdist_ge] at hineq; linarith
end RealCbrt

end VariationalAnalysis
