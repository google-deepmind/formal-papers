module

public import PaperLib.Analysis.Wave.AcousticOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Minkowski Causal Cylinders, Causal Diamonds, Null Segments, and Truncated Light-Ray Integrals

This module develops the $(1 + 3)$-dimensional Minkowski causal domain geometry on
`TauCeti.Spacetime3 := WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)` and the truncated light-ray
integral transform along future-pointing unit-time-speed null segments:

1. **Observation Cylinders and Causal Diamonds**:
   `obsCylinder`, `causalDiamond`, `innerObsCylinder`, and `innerCausalDiamond`, together with
   non-emptiness, nestedness, explicit closure identities (`closure_innerCausalDiamond_eq`,
   `closure_causalDiamond_eq`), compactness of closed causal diamonds, convexity of observation
   cylinders, and causal convexity between causally related endpoints.
2. **Future-Pointing Light-Like Pairs, Null Segments, and Broken Light-Ray Triples**:
   `IsLightlikePair`, `lightlikeSegment`, `IsBrokenRayTriple`, Euclidean velocity norm
   `‖γ'(s)‖ = √2` (`hasDerivAt_lightlikeSegment`, `norm_deriv_lightlikeSegment`), affine segment
   reparametrization, and inward radial light-like reachability from `closure (𝔻ᵢ) \ ℧` into
   `closure (℧ᵢ)` (`exists_inward_lightlike_to_closure_innerObsCylinder`).
3. **Truncated Light-Ray Integral Transform**:
   `truncatedRayIntegral`, its linearity (`truncatedRayIntegral_zero`, `truncatedRayIntegral_neg`,
   `truncatedRayIntegral_add`, `truncatedRayIntegral_sub`, `truncatedRayIntegral_smul`), uniform
   supremum bounds (`abs_truncatedRayIntegral_le`, `abs_truncatedRayIntegral_le_mul_time`),
   adjacent interval splitting along null segments (`truncatedRayIntegral_split`,
   `truncatedRayIntegral_split_endpoint`), and vanishing of exterior tail integrals for functions
   vanishing on `obsCylinder` (`truncatedRayIntegral_eq_of_support_outside_obsCylinder`).

## Main declarations

* `TauCeti.mkSpacetime`, `TauCeti.obsCylinder`, `TauCeti.causalDiamond`,
  `TauCeti.innerObsCylinder`, `TauCeti.innerCausalDiamond`
* `TauCeti.closure_innerCausalDiamond_eq`, `TauCeti.closure_causalDiamond_eq`,
  `TauCeti.isCompact_closure_innerCausalDiamond`, `TauCeti.isCompact_closure_causalDiamond`,
  `TauCeti.mem_closure_innerCausalDiamond_of_causal_between`,
  `TauCeti.mem_closure_causalDiamond_of_causal_between`,
  `TauCeti.convex_obsCylinder`
* `TauCeti.IsLightlikePair`, `TauCeti.lightlikeSegment`, `TauCeti.IsBrokenRayTriple`,
  `TauCeti.hasDerivAt_lightlikeSegment`, `TauCeti.norm_deriv_lightlikeSegment`,
  `TauCeti.exists_inward_lightlike_to_closure_innerObsCylinder`
* `TauCeti.truncatedRayIntegral`, `TauCeti.abs_truncatedRayIntegral_le`,
  `TauCeti.abs_truncatedRayIntegral_le_mul_time`, `TauCeti.truncatedRayIntegral_split`,
  `TauCeti.truncatedRayIntegral_split_endpoint`,
  `TauCeti.truncatedRayIntegral_eq_of_support_outside_obsCylinder`

## References

* Xi Chen, Shuai Lu, Ruochong Zhang, *Stable inversion of potential in nonlinear wave equations
  with cubic nonlinearity*, arXiv:2501.00748 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology WithLp
open scoped RealInnerProductSpace

namespace TauCeti

/-- Three-dimensional Euclidean spacetime `PaperLib.Spacetime 3`. -/
abbrev Spacetime3 : Type := PaperLib.Spacetime 3

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma spacetime3_ext {x y : Spacetime3} (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd) :
    x = y :=
  (WithLp.ext_iff 2).mpr (Prod.ext hfst hsnd)

/-! ### 1. Spacetime constructor, observation cylinders, and causal diamonds -/

section CausalDomains

/-- Construct a spacetime point `(x', t)` in `Spacetime3` from its time coordinate `t : ℝ` and
spatial coordinate `x' : EuclideanSpace ℝ (Fin 3)`. -/
def mkSpacetime (t : ℝ) (x' : EuclideanSpace ℝ (Fin 3)) : Spacetime3 :=
  toLp 2 (x', t)

/-- Definitional unfolding of `TauCeti.mkSpacetime`. -/
theorem mkSpacetime_def (t : ℝ) (x' : EuclideanSpace ℝ (Fin 3)) :
    mkSpacetime t x' = toLp 2 (x', t) := (rfl)

@[simp, grind =]
theorem mkSpacetime_fst (t : ℝ) (x' : EuclideanSpace ℝ (Fin 3)) :
    (mkSpacetime t x').fst = x' := (rfl)

@[simp, grind =]
theorem mkSpacetime_snd (t : ℝ) (x' : EuclideanSpace ℝ (Fin 3)) :
    (mkSpacetime t x').snd = t := (rfl)

@[simp]
theorem mkSpacetime_snd_fst (z : Spacetime3) :
    mkSpacetime z.snd z.fst = z := (rfl)

/-- The open observation cylinder
`℧(T, ρ) = {(x', t) ∈ Spacetime3 | 0 < t ∧ t < T ∧ ‖x'‖ < ρ}` of temporal horizon `T` and
spatial radius `ρ`. -/
def obsCylinder (T ρ : ℝ) : Set Spacetime3 :=
  {z : Spacetime3 | 0 < z.snd ∧ z.snd < T ∧ ‖z.fst‖ < ρ}

/-- Definitional unfolding of `TauCeti.obsCylinder`. -/
theorem obsCylinder_def (T ρ : ℝ) :
    obsCylinder T ρ = {z : Spacetime3 | 0 < z.snd ∧ z.snd < T ∧ ‖z.fst‖ < ρ} := (rfl)

@[simp, grind =]
theorem mem_obsCylinder_iff {T ρ : ℝ} {z : Spacetime3} :
    z ∈ obsCylinder T ρ ↔ 0 < z.snd ∧ z.snd < T ∧ ‖z.fst‖ < ρ := (Iff.rfl)

/-- The causal diamond
`𝔻(T, ρ) = {(x', t) ∈ Spacetime3 | 0 < t ∧ t < T ∧ ‖x'‖ ≤ t + ρ ∧ ‖x'‖ ≤ ρ + T - t}`
associated with `obsCylinder T ρ`. -/
def causalDiamond (T ρ : ℝ) : Set Spacetime3 :=
  {z : Spacetime3 |
    0 < z.snd ∧ z.snd < T ∧ ‖z.fst‖ ≤ z.snd + ρ ∧ ‖z.fst‖ ≤ ρ + T - z.snd}

/-- Definitional unfolding of `TauCeti.causalDiamond`. -/
theorem causalDiamond_def (T ρ : ℝ) :
    causalDiamond T ρ =
      {z : Spacetime3 |
        0 < z.snd ∧ z.snd < T ∧ ‖z.fst‖ ≤ z.snd + ρ ∧ ‖z.fst‖ ≤ ρ + T - z.snd} := (rfl)

@[simp, grind =]
theorem mem_causalDiamond_iff {T ρ : ℝ} {z : Spacetime3} :
    z ∈ causalDiamond T ρ ↔
      0 < z.snd ∧ z.snd < T ∧ ‖z.fst‖ ≤ z.snd + ρ ∧ ‖z.fst‖ ≤ ρ + T - z.snd := (Iff.rfl)

/-- The shrunk open observation cylinder
`℧ᵢ = {(x', t) ∈ Spacetime3 | tᵢ < t ∧ t < T - tᵢ ∧ ‖x'‖ < ρᵢ}` with temporal margin `tᵢ` and
spatial radius `ρᵢ`. -/
def innerObsCylinder (T t_i ρ_i : ℝ) : Set Spacetime3 :=
  {z : Spacetime3 | t_i < z.snd ∧ z.snd < T - t_i ∧ ‖z.fst‖ < ρ_i}

/-- Definitional unfolding of `TauCeti.innerObsCylinder`. -/
theorem innerObsCylinder_def (T t_i ρ_i : ℝ) :
    innerObsCylinder T t_i ρ_i =
      {z : Spacetime3 | t_i < z.snd ∧ z.snd < T - t_i ∧ ‖z.fst‖ < ρ_i} := (rfl)

@[simp, grind =]
theorem mem_innerObsCylinder_iff {T t_i ρ_i : ℝ} {z : Spacetime3} :
    z ∈ innerObsCylinder T t_i ρ_i ↔
      t_i < z.snd ∧ z.snd < T - t_i ∧ ‖z.fst‖ < ρ_i := (Iff.rfl)

/-- The shrunk causal diamond
`𝔻ᵢ = {(x', t) ∈ Spacetime3 | tᵢ < t < T - tᵢ, ‖x'‖ ≤ t - tᵢ + ρᵢ, ‖x'‖ ≤ ρᵢ + T - tᵢ - t}`
associated with `innerObsCylinder T t_i ρ_i`. -/
def innerCausalDiamond (T t_i ρ_i : ℝ) : Set Spacetime3 :=
  {z : Spacetime3 |
    t_i < z.snd ∧ z.snd < T - t_i ∧
      ‖z.fst‖ ≤ z.snd - t_i + ρ_i ∧ ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd}

/-- Definitional unfolding of `TauCeti.innerCausalDiamond`. -/
theorem innerCausalDiamond_def (T t_i ρ_i : ℝ) :
    innerCausalDiamond T t_i ρ_i =
      {z : Spacetime3 |
        t_i < z.snd ∧ z.snd < T - t_i ∧
          ‖z.fst‖ ≤ z.snd - t_i + ρ_i ∧ ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd} := (rfl)

@[simp, grind =]
theorem mem_innerCausalDiamond_iff {T t_i ρ_i : ℝ} {z : Spacetime3} :
    z ∈ innerCausalDiamond T t_i ρ_i ↔
      t_i < z.snd ∧ z.snd < T - t_i ∧
        ‖z.fst‖ ≤ z.snd - t_i + ρ_i ∧ ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd := (Iff.rfl)

/-- Whenever `0 < T` and `0 < ρ`, the observation cylinder `obsCylinder T ρ` is nonempty,
witnessed by the spatial-origin midpoint `(T / 2, 0)`. -/
theorem exists_mem_obsCylinder {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    ∃ z : Spacetime3, z ∈ obsCylinder T ρ :=
  ⟨mkSpacetime (T / 2) 0, by simp; constructor <;> linarith⟩

/-- The spacetime origin `0` does not belong to `obsCylinder T ρ`. -/
theorem zero_notMem_obsCylinder (T ρ : ℝ) :
    (0 : Spacetime3) ∉ obsCylinder T ρ := by
  simp

/-- The observation cylinder `obsCylinder T ρ` is contained in `causalDiamond T ρ`. -/
theorem obsCylinder_subset_causalDiamond (T ρ : ℝ) :
    obsCylinder T ρ ⊆ causalDiamond T ρ := by
  intro z hz
  rcases hz with ⟨ht0, htT, hx⟩
  exact ⟨ht0, htT, by linarith, by linarith⟩

/-- Whenever `0 < T` and `0 < ρ`, the causal diamond `causalDiamond T ρ` is nonempty. -/
theorem exists_mem_causalDiamond {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    ∃ z : Spacetime3, z ∈ causalDiamond T ρ := by
  obtain ⟨z, hz⟩ := exists_mem_obsCylinder hT hρ
  exact ⟨z, obsCylinder_subset_causalDiamond T ρ hz⟩

/-- The spacetime origin `0` does not belong to `causalDiamond T ρ`. -/
theorem zero_notMem_causalDiamond (T ρ : ℝ) :
    (0 : Spacetime3) ∉ causalDiamond T ρ := by
  simp

/-- Each shrunk cylinder `innerObsCylinder T t_i ρ_i` lies inside `innerCausalDiamond T t_i ρ_i`. -/
theorem innerObsCylinder_subset_innerCausalDiamond (T t_i ρ_i : ℝ) :
    innerObsCylinder T t_i ρ_i ⊆ innerCausalDiamond T t_i ρ_i := by
  intro z hz
  rcases hz with ⟨ht0, htT, hx⟩
  exact ⟨ht0, htT, by linarith, by linarith⟩

/-- Nestedness of shrunk observation cylinders: if `t₁ ≤ t₂` and `ρ₂ ≤ ρ₁`, then
`innerObsCylinder T t₂ ρ₂ ⊆ innerObsCylinder T t₁ ρ₁`. -/
theorem innerObsCylinder_subset_innerObsCylinder {T t₁ t₂ ρ₁ ρ₂ : ℝ}
    (ht : t₁ ≤ t₂) (hρ : ρ₂ ≤ ρ₁) :
    innerObsCylinder T t₂ ρ₂ ⊆ innerObsCylinder T t₁ ρ₁ := by
  intro z hz
  rcases hz with ⟨ht0, htT, hx⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Inclusion of a shrunk cylinder into the outer cylinder when `0 ≤ t_i` and `ρ_i ≤ ρ`. -/
theorem innerObsCylinder_subset_obsCylinder {T ρ t_i ρ_i : ℝ}
    (ht : 0 ≤ t_i) (hρ : ρ_i ≤ ρ) :
    innerObsCylinder T t_i ρ_i ⊆ obsCylinder T ρ := by
  intro z hz
  rcases hz with ⟨ht0, htT, hx⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Nestedness of shrunk causal diamonds: if `t₁ ≤ t₂` and `ρ₂ ≤ ρ₁`, then
`innerCausalDiamond T t₂ ρ₂ ⊆ innerCausalDiamond T t₁ ρ₁`. -/
theorem innerCausalDiamond_subset_innerCausalDiamond {T t₁ t₂ ρ₁ ρ₂ : ℝ}
    (ht : t₁ ≤ t₂) (hρ : ρ₂ ≤ ρ₁) :
    innerCausalDiamond T t₂ ρ₂ ⊆ innerCausalDiamond T t₁ ρ₁ := by
  intro z hz
  rcases hz with ⟨ht0, htT, hx1, hx2⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inclusion of a shrunk causal diamond into the outer causal diamond when `0 ≤ t_i` and
`ρ_i ≤ ρ`. -/
theorem innerCausalDiamond_subset_causalDiamond {T ρ t_i ρ_i : ℝ}
    (ht : 0 ≤ t_i) (hρ : ρ_i ≤ ρ) :
    innerCausalDiamond T t_i ρ_i ⊆ causalDiamond T ρ := by
  intro z hz
  rcases hz with ⟨ht0, htT, hx1, hx2⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Closure monotonicity for shrunk causal diamonds: if `t₁ ≤ t₂` and `ρ₂ ≤ ρ₁`, then
`closure (innerCausalDiamond T t₂ ρ₂) ⊆ closure (innerCausalDiamond T t₁ ρ₁)`. -/
theorem closure_innerCausalDiamond_subset_closure_innerCausalDiamond {T t₁ t₂ ρ₁ ρ₂ : ℝ}
    (ht : t₁ ≤ t₂) (hρ : ρ₂ ≤ ρ₁) :
    closure (innerCausalDiamond T t₂ ρ₂) ⊆ closure (innerCausalDiamond T t₁ ρ₁) :=
  closure_mono (innerCausalDiamond_subset_innerCausalDiamond ht hρ)

/-- Closure inclusion of a shrunk causal diamond into the closure of the outer causal diamond. -/
theorem closure_innerCausalDiamond_subset_closure_causalDiamond {T ρ t_i ρ_i : ℝ}
    (ht : 0 ≤ t_i) (hρ : ρ_i ≤ ρ) :
    closure (innerCausalDiamond T t_i ρ_i) ⊆ closure (causalDiamond T ρ) :=
  closure_mono (innerCausalDiamond_subset_causalDiamond ht hρ)

private lemma continuous_spacetime_fst : Continuous (fun z : Spacetime3 ↦ z.fst) :=
  (WithLp.fstL 2 ℝ E3 ℝ).continuous

private lemma continuous_spacetime_snd : Continuous (fun z : Spacetime3 ↦ z.snd) :=
  (WithLp.sndL 2 ℝ E3 ℝ).continuous

private lemma isClosed_closedInnerDiamond (T t_i ρ_i : ℝ) :
    IsClosed {z : Spacetime3 |
      t_i ≤ z.snd ∧ z.snd ≤ T - t_i ∧
        ‖z.fst‖ ≤ z.snd - t_i + ρ_i ∧ ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd} := by
  have h1 : IsClosed {z : Spacetime3 | t_i ≤ z.snd} :=
    isClosed_le continuous_const continuous_spacetime_snd
  have h2 : IsClosed {z : Spacetime3 | z.snd ≤ T - t_i} :=
    isClosed_le continuous_spacetime_snd continuous_const
  have h3 : IsClosed {z : Spacetime3 | ‖z.fst‖ ≤ z.snd - t_i + ρ_i} :=
    isClosed_le continuous_spacetime_fst.norm
      ((continuous_spacetime_snd.sub continuous_const).add continuous_const)
  have h4 : IsClosed {z : Spacetime3 | ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd} :=
    isClosed_le continuous_spacetime_fst.norm
      (continuous_const.sub continuous_spacetime_snd)
  exact h1.inter (h2.inter (h3.inter h4))

/-- Shrink a spacetime point `z` with `t_i ≤ z.snd ≤ T - t_i` (`2 * t_i < T`) slightly toward the
spatial-origin midpoint `mkSpacetime (T / 2) 0` within any `ε > 0`. -/
private lemma exists_inward_shrink {T t_i : ℝ} (ht : 2 * t_i < T) (z : Spacetime3)
    (ht1 : t_i ≤ z.snd) (ht2 : z.snd ≤ T - t_i) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      t_i < (1 - θ) * z.snd + θ * (T / 2) ∧
      (1 - θ) * z.snd + θ * (T / 2) < T - t_i ∧
      dist z ((1 - θ) • z + θ • mkSpacetime (T / 2) 0) < ε := by
  let c : Spacetime3 := mkSpacetime (T / 2) 0
  let θ : ℝ := min (1 / 2) (ε / (2 * (‖z - c‖ + 1)))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_one : θ < 1 := by
    have hle : θ ≤ 1 / 2 := min_le_left _ _
    linarith
  refine ⟨θ, hθ_pos, hθ_lt_one, by nlinarith, by nlinarith, ?_⟩
  have hzw : z - ((1 - θ) • z + θ • c) = θ • (z - c) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, hzw, norm_smul, Real.norm_of_nonneg hθ_pos.le]
  have hθ_bound : θ ≤ ε / (2 * (‖z - c‖ + 1)) := min_le_right _ _
  have hzc_pos : 0 < 2 * (‖z - c‖ + 1) := by positivity
  have hmul : θ * (2 * (‖z - c‖ + 1)) ≤ ε := (le_div_iff₀ hzc_pos).mp hθ_bound
  nlinarith [norm_nonneg (z - c)]

/-- Explicit description of `closure (innerCausalDiamond T t_i ρ_i)` when `2 * t_i < T` and
`0 < ρ_i`: it is defined by replacing strict time inequalities with non-strict ones. -/
theorem closure_innerCausalDiamond_eq {T t_i ρ_i : ℝ} (ht : 2 * t_i < T) (hρ : 0 < ρ_i) :
    closure (innerCausalDiamond T t_i ρ_i) =
      {z : Spacetime3 |
        t_i ≤ z.snd ∧ z.snd ≤ T - t_i ∧
          ‖z.fst‖ ≤ z.snd - t_i + ρ_i ∧ ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd} := by
  apply Subset.antisymm
  · refine closure_minimal ?_ (isClosed_closedInnerDiamond T t_i ρ_i)
    intro z hz
    rcases hz with ⟨ht1, ht2, hx1, hx2⟩
    exact ⟨ht1.le, ht2.le, hx1, hx2⟩
  · intro z hz
    rcases hz with ⟨ht1, ht2, hx1, hx2⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨θ, hθ_pos, hθ_lt_one, hwt1, hwt2, hdist⟩ :=
      exists_inward_shrink ht z ht1 ht2 hε
    let w : Spacetime3 := (1 - θ) • z + θ • mkSpacetime (T / 2) 0
    have hw_snd : w.snd = (1 - θ) * z.snd + θ * (T / 2) := by simp [w]
    have hw_norm : ‖w.fst‖ = (1 - θ) * ‖z.fst‖ := by
      have hfst : w.fst = (1 - θ) • z.fst := by simp [w]
      rw [hfst, norm_smul, Real.norm_of_nonneg (by linarith)]
    refine ⟨w, ⟨?_, ?_, ?_, ?_⟩, hdist⟩
    · rw [hw_snd]; exact hwt1
    · rw [hw_snd]; exact hwt2
    · rw [hw_norm, hw_snd]; nlinarith
    · rw [hw_norm, hw_snd]; nlinarith

/-- Explicit description of `closure (causalDiamond T ρ)` when `0 < T` and `0 < ρ`. -/
theorem closure_causalDiamond_eq {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    closure (causalDiamond T ρ) =
      {z : Spacetime3 |
        0 ≤ z.snd ∧ z.snd ≤ T ∧ ‖z.fst‖ ≤ z.snd + ρ ∧ ‖z.fst‖ ≤ ρ + T - z.snd} := by
  have heq : causalDiamond T ρ = innerCausalDiamond T 0 ρ := by
    ext z
    simp
  rw [heq, closure_innerCausalDiamond_eq (by linarith) hρ]
  ext z
  simp

/-- The closure of `innerCausalDiamond T t_i ρ_i` is compact in `Spacetime3`. -/
theorem isCompact_closure_innerCausalDiamond (T t_i ρ_i : ℝ) :
    IsCompact (closure (innerCausalDiamond T t_i ρ_i)) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine Metric.isBounded_closure_of_isBounded ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * |T| + 3 * |t_i| + |ρ_i|, fun z hz ↦ ?_⟩
  rcases hz with ⟨ht1, ht2, hx1, _⟩
  have hx_le : ‖z.fst‖ ≤ |T| + 2 * |t_i| + |ρ_i| := by
    linarith [le_abs_self T, neg_le_abs t_i, le_abs_self ρ_i]
  have hsnd_le : ‖z.snd‖ ≤ |T| + |t_i| := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le T, le_abs_self T, neg_abs_le t_i, le_abs_self t_i]
  have hnorm_prod : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := WithLp.prod_norm_le_norm_fst_add_norm_snd z
  linarith

/-- The closure of `causalDiamond T ρ` is compact in `Spacetime3`. -/
theorem isCompact_closure_causalDiamond (T ρ : ℝ) :
    IsCompact (closure (causalDiamond T ρ)) := by
  have heq : causalDiamond T ρ = innerCausalDiamond T 0 ρ := by
    ext z
    simp
  rw [heq]
  exact isCompact_closure_innerCausalDiamond T 0 ρ

private lemma spatial_norm_le_of_causal_between {T t_i ρ_i : ℝ} {x y z : Spacetime3}
    (hxx1 : ‖x.fst‖ ≤ x.snd - t_i + ρ_i) (hzx2 : ‖z.fst‖ ≤ ρ_i + T - t_i - z.snd)
    (hxy : ‖y.fst - x.fst‖ ≤ y.snd - x.snd) (hyz : ‖z.fst - y.fst‖ ≤ z.snd - y.snd) :
    x.snd ≤ y.snd ∧ y.snd ≤ z.snd ∧
      ‖y.fst‖ ≤ y.snd - t_i + ρ_i ∧ ‖y.fst‖ ≤ ρ_i + T - t_i - y.snd := by
  have htri1 : ‖y.fst‖ ≤ ‖x.fst‖ + ‖y.fst - x.fst‖ := by
    simpa only [add_sub_cancel] using norm_add_le x.fst (y.fst - x.fst)
  have htri2 : ‖y.fst‖ ≤ ‖z.fst‖ + ‖z.fst - y.fst‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z.fst (z.fst - y.fst)
  exact ⟨by linarith [norm_nonneg (y.fst - x.fst)], by linarith [norm_nonneg (z.fst - y.fst)],
    by linarith, by linarith⟩

/-- Causal convexity of `innerCausalDiamond`: if `x, z ∈ innerCausalDiamond T t_i ρ_i` and `y` lies
in the causal future of `x` and causal past of `z` (`‖y_x - x_x‖ ≤ y_t - x_t` and
`‖z_x - y_x‖ ≤ z_t - y_t`), then `y ∈ innerCausalDiamond T t_i ρ_i`. -/
theorem mem_innerCausalDiamond_of_causal_between {T t_i ρ_i : ℝ}
    {x y z : Spacetime3}
    (hx : x ∈ innerCausalDiamond T t_i ρ_i)
    (hz : z ∈ innerCausalDiamond T t_i ρ_i)
    (hxy : ‖y.fst - x.fst‖ ≤ y.snd - x.snd)
    (hyz : ‖z.fst - y.fst‖ ≤ z.snd - y.snd) :
    y ∈ innerCausalDiamond T t_i ρ_i := by
  rcases hx with ⟨hxt1, _, hxx1, _⟩
  rcases hz with ⟨_, hzt2, _, hzx2⟩
  rcases spatial_norm_le_of_causal_between hxx1 hzx2 hxy hyz with ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, h3, h4⟩

/-- Causal convexity of `causalDiamond`: any point causally between two points of
`causalDiamond T ρ` belongs to `causalDiamond T ρ`. -/
theorem mem_causalDiamond_of_causal_between {T ρ : ℝ}
    {x y z : Spacetime3}
    (hx : x ∈ causalDiamond T ρ)
    (hz : z ∈ causalDiamond T ρ)
    (hxy : ‖y.fst - x.fst‖ ≤ y.snd - x.snd)
    (hyz : ‖z.fst - y.fst‖ ≤ z.snd - y.snd) :
    y ∈ causalDiamond T ρ := by
  have heq : causalDiamond T ρ = innerCausalDiamond T 0 ρ := by ext w; simp
  rw [heq] at hx hz ⊢
  exact mem_innerCausalDiamond_of_causal_between hx hz hxy hyz

/-- Causal convexity of `closure (innerCausalDiamond T t_i ρ_i)` when `2 * t_i < T` and
`0 < ρ_i`. -/
theorem mem_closure_innerCausalDiamond_of_causal_between {T t_i ρ_i : ℝ}
    (ht : 2 * t_i < T) (hρ : 0 < ρ_i)
    {x y z : Spacetime3}
    (hx : x ∈ closure (innerCausalDiamond T t_i ρ_i))
    (hz : z ∈ closure (innerCausalDiamond T t_i ρ_i))
    (hxy : ‖y.fst - x.fst‖ ≤ y.snd - x.snd)
    (hyz : ‖z.fst - y.fst‖ ≤ z.snd - y.snd) :
    y ∈ closure (innerCausalDiamond T t_i ρ_i) := by
  rw [closure_innerCausalDiamond_eq ht hρ] at hx hz ⊢
  rcases hx with ⟨hxt1, _, hxx1, _⟩
  rcases hz with ⟨_, hzt2, _, hzx2⟩
  rcases spatial_norm_le_of_causal_between hxx1 hzx2 hxy hyz with ⟨h1, h2, h3, h4⟩
  exact ⟨by linarith, by linarith, h3, h4⟩

/-- Causal convexity of `closure (causalDiamond T ρ)` when `0 < T` and `0 < ρ`. -/
theorem mem_closure_causalDiamond_of_causal_between {T ρ : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ)
    {x y z : Spacetime3}
    (hx : x ∈ closure (causalDiamond T ρ))
    (hz : z ∈ closure (causalDiamond T ρ))
    (hxy : ‖y.fst - x.fst‖ ≤ y.snd - x.snd)
    (hyz : ‖z.fst - y.fst‖ ≤ z.snd - y.snd) :
    y ∈ closure (causalDiamond T ρ) := by
  have heq : causalDiamond T ρ = innerCausalDiamond T 0 ρ := by ext w; simp
  rw [heq] at hx hz ⊢
  exact mem_closure_innerCausalDiamond_of_causal_between (by linarith) hρ hx hz hxy hyz

/-- Compact closure inclusion of a strictly shrunk observation cylinder into `obsCylinder T ρ`:
when `0 < t_i` and `ρ_i < ρ`, `closure (innerObsCylinder T t_i ρ_i) ⊆ obsCylinder T ρ`. -/
theorem closure_innerObsCylinder_subset_obsCylinder {T ρ t_i ρ_i : ℝ}
    (ht : 0 < t_i) (hρ : ρ_i < ρ) :
    closure (innerObsCylinder T t_i ρ_i) ⊆ obsCylinder T ρ := by
  let S : Set Spacetime3 :=
    {z : Spacetime3 | t_i ≤ z.snd ∧ z.snd ≤ T - t_i ∧ ‖z.fst‖ ≤ ρ_i}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {z : Spacetime3 | t_i ≤ z.snd} :=
      isClosed_le continuous_const continuous_spacetime_snd
    have h2 : IsClosed {z : Spacetime3 | z.snd ≤ T - t_i} :=
      isClosed_le continuous_spacetime_snd continuous_const
    have h3 : IsClosed {z : Spacetime3 | ‖z.fst‖ ≤ ρ_i} :=
      isClosed_le continuous_spacetime_fst.norm continuous_const
    exact h1.inter (h2.inter h3)
  have hsub1 : closure (innerObsCylinder T t_i ρ_i) ⊆ S := by
    refine closure_minimal ?_ hS_closed
    intro z hz
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  intro z hz
  rcases hsub1 hz with ⟨ht1, ht2, hx⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The observation cylinder `obsCylinder T ρ` is convex in `Spacetime3`. -/
theorem convex_obsCylinder (T ρ : ℝ) : Convex ℝ (obsCylinder T ρ) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  have hsnd : (a • x + b • y).snd = a * x.snd + b * y.snd := rfl
  have hfst : (a • x + b • y).fst = a • x.fst + b • y.fst := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hsnd]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx1) (mul_nonneg hb hy1.le)
  · rw [hsnd]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hy2
    · have h1 : a * x.snd < a * T := mul_lt_mul_of_pos_left hx2 ha_pos
      have h2 : b * y.snd ≤ b * T := mul_le_mul_of_nonneg_left hy2.le hb
      have habT : a * T + b * T = T := by linear_combination T * hab
      linarith
  · rw [hfst]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_smul, zero_add]
      have hb1 : b = 1 := by linarith
      rw [hb1, one_smul]
      exact hy3
    · calc
        ‖a • x.fst + b • y.fst‖ ≤ ‖a • x.fst‖ + ‖b • y.fst‖ := norm_add_le _ _
        _ = a * ‖x.fst‖ + b * ‖y.fst‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < a * ρ + b * ρ := by
          have h1 : a * ‖x.fst‖ < a * ρ := mul_lt_mul_of_pos_left hx3 ha_pos
          have h2 : b * ‖y.fst‖ ≤ b * ρ := mul_le_mul_of_nonneg_left hy3.le hb
          linarith
        _ = ρ := by linear_combination ρ * hab

/-- Whenever `0 < ρ₂ < ρ` and `2 * (ρ - ρ₂ + t₂) < T`, the exterior region
`closure (innerCausalDiamond T t₂ ρ₂) \ obsCylinder T ρ` is nonempty. -/
theorem exists_mem_closure_innerCausalDiamond_diff_obsCylinder
    {T ρ t₂ ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) (hρ : ρ₂ < ρ) (hT : 2 * (ρ - ρ₂ + t₂) < T) :
    ∃ y : Spacetime3, y ∈ closure (innerCausalDiamond T t₂ ρ₂) \ obsCylinder T ρ := by
  have ht2_lt : 2 * t₂ < T := by linarith
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y : Spacetime3 := mkSpacetime (T / 2) (ρ • e₀)
  have hy_norm : ‖y.fst‖ = ρ := by
    simp [y, norm_smul, he₀, Real.norm_of_nonneg (show 0 ≤ ρ by linarith)]
  refine ⟨y, ?_, ?_⟩
  · rw [closure_innerCausalDiamond_eq ht2_lt hρ₂]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [y, mkSpacetime_snd, hy_norm] <;> linarith
  · intro hy_obs
    exact (lt_irrefl ρ) (hy_norm ▸ hy_obs.2.2)

end CausalDomains

/-! ### 2. Future-pointing light-like pairs, null segments, and broken light-ray triples -/

section LightlikeAndBrokenRays

/-- Two points `x, y ∈ D` form a future-pointing light-like pair in `D ⊆ Spacetime3` when
`x ∈ D`, `y ∈ D`, `x.snd < y.snd`, and `‖y.fst - x.fst‖ = y.snd - x.snd`. -/
def IsLightlikePair (D : Set Spacetime3) (x y : Spacetime3) : Prop :=
  x ∈ D ∧ y ∈ D ∧ x.snd < y.snd ∧ ‖y.fst - x.fst‖ = y.snd - x.snd

/-- Definitional unfolding of `TauCeti.IsLightlikePair`. -/
theorem isLightlikePair_def (D : Set Spacetime3) (x y : Spacetime3) :
    IsLightlikePair D x y =
      (x ∈ D ∧ y ∈ D ∧ x.snd < y.snd ∧ ‖y.fst - x.fst‖ = y.snd - x.snd) := (rfl)

@[simp, grind =]
theorem isLightlikePair_iff {D : Set Spacetime3} {x y : Spacetime3} :
    IsLightlikePair D x y ↔
      x ∈ D ∧ y ∈ D ∧ x.snd < y.snd ∧ ‖y.fst - x.fst‖ = y.snd - x.snd := (Iff.rfl)

/-- Monotonicity of `IsLightlikePair` in the ambient spacetime domain `D`. -/
theorem IsLightlikePair.mono {D₁ D₂ : Set Spacetime3} (hsub : D₁ ⊆ D₂)
    {x y : Spacetime3} (hxy : IsLightlikePair D₁ x y) :
    IsLightlikePair D₂ x y :=
  ⟨hsub hxy.1, hsub hxy.2.1, hxy.2.2.1, hxy.2.2.2⟩

/-- Whenever `0 < T` and `0 < ρ`, `causalDiamond T ρ` contains a future-pointing light-like
pair. -/
theorem exists_isLightlikePair {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    ∃ x y : Spacetime3, IsLightlikePair (causalDiamond T ρ) x y := by
  let δ : ℝ := min (T / 4) (ρ / 2)
  have hδ : 0 < δ := by positivity
  have hδT : δ ≤ T / 4 := min_le_left _ _
  have hδρ : δ ≤ ρ / 2 := min_le_right _ _
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x : Spacetime3 := mkSpacetime δ 0
  let y : Spacetime3 := mkSpacetime (2 * δ) (δ • e₀)
  have hy_norm : ‖y.fst‖ = δ := by
    simp [y, norm_smul, he₀, Real.norm_of_nonneg hδ.le]
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [x]; linarith, by simp [x]; linarith, ?_, ?_⟩ <;>
      simp only [x, mkSpacetime_fst, mkSpacetime_snd, norm_zero] <;> linarith
  · refine ⟨by simp [y]; linarith, by simp [y]; linarith, ?_, ?_⟩ <;>
      simp only [y, mkSpacetime_snd, hy_norm] <;> linarith
  · simp [x, y]; linarith
  · have hx_fst : x.fst = 0 := rfl
    rw [hx_fst, sub_zero, hy_norm]
    simp only [x, y, mkSpacetime_snd]
    ring

/-- No spacetime point forms a future-pointing light-like pair with itself. -/
theorem not_isLightlikePair_self (D : Set Spacetime3) (x : Spacetime3) :
    ¬ IsLightlikePair D x x := by
  intro h
  exact (lt_irrefl x.snd) h.2.2.1

/-- The unit-time-speed affine segment `s ↦ y + (s / (z_t - y_t)) • (z - y)` joining `y` at
`s = 0` to `z` at `s = z.snd - y.snd` when `y.snd ≠ z.snd` (returning the constant curve `y` in
the degenerate equal-time case `y.snd = z.snd`). -/
def lightlikeSegment (y z : Spacetime3) (s : ℝ) : Spacetime3 :=
  if z.snd = y.snd then y else y + (s / (z.snd - y.snd)) • (z - y)

/-- Definitional unfolding of `TauCeti.lightlikeSegment`. -/
theorem lightlikeSegment_def (y z : Spacetime3) (s : ℝ) :
    lightlikeSegment y z s =
      if z.snd = y.snd then y else y + (s / (z.snd - y.snd)) • (z - y) := (rfl)

@[simp, grind =]
theorem lightlikeSegment_fst {y z : Spacetime3} (h : y.snd < z.snd) (s : ℝ) :
    (lightlikeSegment y z s).fst = y.fst + (s / (z.snd - y.snd)) • (z.fst - y.fst) := by
  have hne : z.snd ≠ y.snd := ne_of_gt h
  simp [lightlikeSegment, hne]

@[simp, grind =]
theorem lightlikeSegment_snd {y z : Spacetime3} (h : y.snd < z.snd) (s : ℝ) :
    (lightlikeSegment y z s).snd = y.snd + s := by
  have hne : z.snd ≠ y.snd := ne_of_gt h
  have hsub : z.snd - y.snd ≠ 0 := sub_ne_zero.mpr hne
  simp only [lightlikeSegment, hne, ↓reduceIte]
  change y.snd + s / (z.snd - y.snd) * (z.snd - y.snd) = y.snd + s
  rw [div_mul_cancel₀ s hsub]

@[simp]
theorem lightlikeSegment_zero (y z : Spacetime3) :
    lightlikeSegment y z 0 = y := by
  by_cases h : z.snd = y.snd
  · simp [lightlikeSegment, h]
  · simp [lightlikeSegment, h]

@[simp]
theorem lightlikeSegment_endpoint {y z : Spacetime3} (h : y.snd < z.snd) :
    lightlikeSegment y z (z.snd - y.snd) = z := by
  have hne : z.snd ≠ y.snd := ne_of_gt h
  have hsub : z.snd - y.snd ≠ 0 := sub_ne_zero.mpr hne
  simp [lightlikeSegment, hne, div_self hsub]

/-- Derivative of `lightlikeSegment y z` at any parameter `s : ℝ` when `y.snd < z.snd`. -/
theorem hasDerivAt_lightlikeSegment {y z : Spacetime3} (h : y.snd < z.snd) (s : ℝ) :
    HasDerivAt (lightlikeSegment y z) ((z.snd - y.snd)⁻¹ • (z - y)) s := by
  have hne : z.snd ≠ y.snd := ne_of_gt h
  have heq : lightlikeSegment y z = fun τ ↦ y + (τ * (z.snd - y.snd)⁻¹) • (z - y) := by
    ext τ
    exact spacetime3_ext (by simp [lightlikeSegment, hne, div_eq_mul_inv])
      (by simp [lightlikeSegment, hne, div_eq_mul_inv])
  rw [heq]
  have hd1 : HasDerivAt (fun τ : ℝ ↦ τ * (z.snd - y.snd)⁻¹) (1 * (z.snd - y.snd)⁻¹) s :=
    (hasDerivAt_id s).mul_const _
  rw [one_mul] at hd1
  simpa using (hd1.smul_const (z - y)).const_add y

/-- For any future-pointing light-like pair `(y, z)`, the Euclidean spacetime velocity vector of
`lightlikeSegment y z` has norm `√2`. -/
theorem norm_deriv_lightlikeSegment {D : Set Spacetime3} {y z : Spacetime3}
    (hyz : IsLightlikePair D y z) :
    ‖(z.snd - y.snd)⁻¹ • (z - y)‖ = Real.sqrt 2 := by
  rcases hyz with ⟨_, _, hlt, hnull⟩
  have hpos : 0 < z.snd - y.snd := sub_pos.mpr hlt
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hsq : ‖z - y‖ ^ 2 = (Real.sqrt 2 * (z.snd - y.snd)) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (z - y).fst = z.fst - y.fst := rfl
    have hsnd : (z - y).snd = z.snd - y.snd := rfl
    rw [hfst, hsnd, hnull, Real.norm_of_nonneg hpos.le, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hzy_norm : ‖z - y‖ = Real.sqrt 2 * (z.snd - y.snd) := by
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  rw [hzy_norm]
  field_simp [hpos.ne']

private lemma lightlikeSegment_fst_sub_right {y z : Spacetime3} (h : y.snd < z.snd) (s : ℝ) :
    z.fst - (lightlikeSegment y z s).fst =
      ((z.snd - y.snd - s) / (z.snd - y.snd)) • (z.fst - y.fst) := by
  have hne : z.snd - y.snd ≠ 0 := (sub_pos.mpr h).ne'
  have h1 : (1 : ℝ) - s / (z.snd - y.snd) = (z.snd - y.snd - s) / (z.snd - y.snd) := by
    field_simp [hne]
  rw [lightlikeSegment_fst h]
  calc z.fst - (y.fst + (s / (z.snd - y.snd)) • (z.fst - y.fst))
      = (1 : ℝ) • (z.fst - y.fst) - (s / (z.snd - y.snd)) • (z.fst - y.fst) := by
          rw [one_smul]; abel
    _ = ((1 : ℝ) - s / (z.snd - y.snd)) • (z.fst - y.fst) := (sub_smul _ _ _).symm
    _ = ((z.snd - y.snd - s) / (z.snd - y.snd)) • (z.fst - y.fst) := by rw [h1]

/-- Every point on `lightlikeSegment y z` for `s ∈ [0, z_t - y_t]` lies in
`closure (innerCausalDiamond T t_i ρ_i)` whenever `y` and `z` lie in that closed causal diamond and
`(y, z)` is future-pointing light-like. -/
theorem lightlikeSegment_mem_closure_innerCausalDiamond {T t_i ρ_i : ℝ}
    (ht : 2 * t_i < T) (hρ : 0 < ρ_i)
    {y z : Spacetime3}
    (hy : y ∈ closure (innerCausalDiamond T t_i ρ_i))
    (hz : z ∈ closure (innerCausalDiamond T t_i ρ_i))
    (hyz : IsLightlikePair univ y z)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ z.snd - y.snd) :
    lightlikeSegment y z s ∈ closure (innerCausalDiamond T t_i ρ_i) := by
  rcases hyz with ⟨_, _, hlt, hnull⟩
  have hpos : 0 < z.snd - y.snd := sub_pos.mpr hlt
  refine mem_closure_innerCausalDiamond_of_causal_between ht hρ hy hz ?_ ?_
  · rw [lightlikeSegment_fst hlt, lightlikeSegment_snd hlt, add_sub_cancel_left,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hs0 hpos.le), hnull,
      div_mul_cancel₀ _ hpos.ne']
  · rw [lightlikeSegment_fst_sub_right hlt, lightlikeSegment_snd hlt, norm_smul,
      Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hs1) hpos.le), hnull,
      div_mul_cancel₀ _ hpos.ne']
    linarith

/-- Affine reparametrization identity along `lightlikeSegment`: starting from the intermediate
point `y* = lightlikeSegment y z s*` (`0 ≤ s* < z_t - y_t`) shifts the parameter by `s*`. -/
theorem lightlikeSegment_shift {y z : Spacetime3} (h : y.snd < z.snd)
    {sStar : ℝ} (hs1 : sStar < z.snd - y.snd) (u : ℝ) :
    lightlikeSegment (lightlikeSegment y z sStar) z u = lightlikeSegment y z (sStar + u) := by
  have hlt_star : (lightlikeSegment y z sStar).snd < z.snd := by
    rw [lightlikeSegment_snd h]; linarith
  have hpos : 0 < z.snd - y.snd := sub_pos.mpr h
  apply spacetime3_ext
  · rw [lightlikeSegment_fst hlt_star, lightlikeSegment_fst_sub_right h,
      lightlikeSegment_fst h sStar, lightlikeSegment_fst h (sStar + u),
      lightlikeSegment_snd h, smul_smul]
    have hden : z.snd - (y.snd + sStar) = z.snd - y.snd - sStar := by ring
    have hsub_ne : z.snd - y.snd - sStar ≠ 0 := by linarith
    have hmul : u / (z.snd - y.snd - sStar) * ((z.snd - y.snd - sStar) / (z.snd - y.snd)) =
        u / (z.snd - y.snd) := by
      field_simp [hpos.ne', hsub_ne]
    rw [hden, hmul, add_div, add_smul, add_assoc]
  · simp only [lightlikeSegment_snd hlt_star, lightlikeSegment_snd h]
    ring

/-- Any strict intermediate point `y* = lightlikeSegment y z s*` (`s* < z_t - y_t`) on a
future-pointing light-like segment forms a future-pointing light-like pair `(y*, z)` in `univ`. -/
theorem isLightlikePair_univ_lightlikeSegment_left {y z : Spacetime3}
    (hyz : IsLightlikePair univ y z)
    {sStar : ℝ} (hs1 : sStar < z.snd - y.snd) :
    IsLightlikePair univ (lightlikeSegment y z sStar) z := by
  rcases hyz with ⟨_, _, hlt, hnull⟩
  have hpos : 0 < z.snd - y.snd := sub_pos.mpr hlt
  have hlt_star : (lightlikeSegment y z sStar).snd < z.snd := by
    rw [lightlikeSegment_snd hlt]; linarith
  refine ⟨trivial, trivial, hlt_star, ?_⟩
  rw [lightlikeSegment_fst_sub_right hlt, lightlikeSegment_snd hlt, norm_smul,
    Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le), hnull,
    div_mul_cancel₀ _ hpos.ne']
  ring

/-- Any strict intermediate point `y* = lightlikeSegment y z s*` (`0 ≤ s* < z_t - y_t`) on a
future-pointing light-like segment in `closure (innerCausalDiamond T t_i ρ_i)` forms a
future-pointing light-like pair `(y*, z)` in `closure (innerCausalDiamond T t_i ρ_i)`. -/
theorem isLightlikePair_lightlikeSegment_left {T t_i ρ_i : ℝ}
    (ht : 2 * t_i < T) (hρ : 0 < ρ_i)
    {y z : Spacetime3}
    (hyz : IsLightlikePair (closure (innerCausalDiamond T t_i ρ_i)) y z)
    {sStar : ℝ} (hs0 : 0 ≤ sStar) (hs1 : sStar < z.snd - y.snd) :
    IsLightlikePair (closure (innerCausalDiamond T t_i ρ_i))
      (lightlikeSegment y z sStar) z := by
  have hyz_u : IsLightlikePair univ y z := hyz.mono (subset_univ _)
  have hpair_u := isLightlikePair_univ_lightlikeSegment_left hyz_u hs1
  exact ⟨lightlikeSegment_mem_closure_innerCausalDiamond ht hρ hyz.1 hyz.2.1 hyz_u hs0 hs1.le,
    hyz.2.1, hpair_u.2.2.1, hpair_u.2.2.2⟩

/-- The broken light-ray set `𝕊⁺(℧)`: triples `(x, y, z) ∈ (𝔻(T, ρ))³` such that `(x, y)` and
`(y, z)` are future-pointing light-like pairs in `𝔻(T, ρ)`, the source `x` and receiver `z` lie in
`obsCylinder T ρ`, and the scatter point `y` lies outside `obsCylinder T ρ`. -/
def IsBrokenRayTriple (T ρ : ℝ) (x y z : Spacetime3) : Prop :=
  IsLightlikePair (causalDiamond T ρ) x y ∧
    IsLightlikePair (causalDiamond T ρ) y z ∧
    x ∈ obsCylinder T ρ ∧
    z ∈ obsCylinder T ρ ∧
    y ∉ obsCylinder T ρ

/-- Definitional unfolding of `TauCeti.IsBrokenRayTriple`. -/
theorem isBrokenRayTriple_def (T ρ : ℝ) (x y z : Spacetime3) :
    IsBrokenRayTriple T ρ x y z =
      (IsLightlikePair (causalDiamond T ρ) x y ∧
        IsLightlikePair (causalDiamond T ρ) y z ∧
        x ∈ obsCylinder T ρ ∧
        z ∈ obsCylinder T ρ ∧
        y ∉ obsCylinder T ρ) := (rfl)

@[simp, grind =]
theorem isBrokenRayTriple_iff {T ρ : ℝ} {x y z : Spacetime3} :
    IsBrokenRayTriple T ρ x y z ↔
      IsLightlikePair (causalDiamond T ρ) x y ∧
        IsLightlikePair (causalDiamond T ρ) y z ∧
        x ∈ obsCylinder T ρ ∧
        z ∈ obsCylinder T ρ ∧
        y ∉ obsCylinder T ρ := (Iff.rfl)

/-- Whenever `0 < ρ` and `2 * ρ < T`, there exists a broken light-ray triple `(x, y, z)` in
`causalDiamond T ρ` that departs `obsCylinder T ρ` to scatter at `‖y_x‖ = ρ` and returns to
`obsCylinder T ρ`. -/
theorem exists_isBrokenRayTriple {T ρ : ℝ} (hρ : 0 < ρ) (hT : 2 * ρ < T) :
    ∃ x y z : Spacetime3, IsBrokenRayTriple T ρ x y z := by
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let x : Spacetime3 := mkSpacetime (T / 2 - ρ) 0
  let y : Spacetime3 := mkSpacetime (T / 2) (ρ • e₀)
  let z : Spacetime3 := mkSpacetime (T / 2 + ρ) 0
  have hy_norm : ‖y.fst‖ = ρ := by
    simp [y, norm_smul, he₀, Real.norm_of_nonneg hρ.le]
  have hx_obs : x ∈ obsCylinder T ρ := by
    refine ⟨by simp [x]; linarith, by simp [x]; linarith, by simp [x, hρ]⟩
  have hz_obs : z ∈ obsCylinder T ρ := by
    refine ⟨by simp [z]; linarith, by simp [z]; linarith, by simp [z, hρ]⟩
  have hx_D : x ∈ causalDiamond T ρ := obsCylinder_subset_causalDiamond T ρ hx_obs
  have hz_D : z ∈ causalDiamond T ρ := obsCylinder_subset_causalDiamond T ρ hz_obs
  have hy_D : y ∈ causalDiamond T ρ := by
    refine ⟨by simp [y]; linarith, by simp [y]; linarith, ?_, ?_⟩ <;>
      simp only [y, mkSpacetime_snd, hy_norm] <;> linarith
  have hy_not_obs : y ∉ obsCylinder T ρ := by
    intro hmem
    exact (lt_irrefl ρ) (hy_norm ▸ hmem.2.2)
  refine ⟨x, y, z, ?_, ?_, hx_obs, hz_obs, hy_not_obs⟩
  · refine ⟨hx_D, hy_D, by simp [x, y]; linarith, ?_⟩
    have hx_fst : x.fst = 0 := rfl
    rw [hx_fst, sub_zero, hy_norm]
    simp only [x, y, mkSpacetime_snd]
    ring
  · refine ⟨hy_D, hz_D, by simp [y, z]; linarith, ?_⟩
    have hz_fst : z.fst = 0 := rfl
    rw [hz_fst, zero_sub, norm_neg, hy_norm]
    simp only [y, z, mkSpacetime_snd]
    ring

/-- No triple `(x, y, z)` with `y ∈ obsCylinder T ρ` is a broken light-ray triple. -/
theorem not_isBrokenRayTriple_of_mem_obsCylinder {T ρ : ℝ} {x y z : Spacetime3}
    (hy : y ∈ obsCylinder T ρ) :
    ¬ IsBrokenRayTriple T ρ x y z :=
  fun h ↦ h.2.2.2.2 hy

/-- **Inward radial light-like reachability**: for `0 < ρ_i < ρ`, `0 < t_i`, and `2 * t_i < T`,
every exterior point `y ∈ closure (innerCausalDiamond T t_i ρ_i) \ obsCylinder T ρ` admits a
future-pointing light-like receiver `z ∈ closure (innerObsCylinder T t_i ρ_i)`. -/
theorem exists_inward_lightlike_to_closure_innerObsCylinder
    {T ρ t_i ρ_i : ℝ}
    (hρ_i : 0 < ρ_i) (hρ : ρ_i < ρ) (ht_i : 0 < t_i) (hT : 2 * t_i < T)
    {y : Spacetime3}
    (hy : y ∈ closure (innerCausalDiamond T t_i ρ_i) \ obsCylinder T ρ) :
    ∃ z : Spacetime3,
      z ∈ closure (innerObsCylinder T t_i ρ_i) ∧
        IsLightlikePair (closure (innerCausalDiamond T t_i ρ_i)) y z := by
  rcases hy with ⟨hy_cl, hy_not_obs⟩
  have hy_mem := hy_cl
  rw [closure_innerCausalDiamond_eq hT hρ_i] at hy_mem
  rcases hy_mem with ⟨hyt1, hyt2, _, hyx2⟩
  have hy_norm_ge : ρ ≤ ‖y.fst‖ := by
    by_contra hlt
    push Not at hlt
    exact hy_not_obs ⟨by linarith, by linarith, hlt⟩
  have hy_norm_pos : 0 < ‖y.fst‖ := by linarith
  have hs_pos : 0 < ‖y.fst‖ - ρ_i := by linarith
  let s_out : ℝ := ‖y.fst‖ - ρ_i
  let z : Spacetime3 := mkSpacetime (y.snd + s_out) ((ρ_i / ‖y.fst‖) • y.fst)
  have hz_fst_sub : z.fst - y.fst = (-(s_out / ‖y.fst‖)) • y.fst := by
    have hcoef : ρ_i / ‖y.fst‖ - 1 = -(s_out / ‖y.fst‖) := by
      dsimp only [s_out]
      field_simp [hy_norm_pos.ne']
      ring
    calc z.fst - y.fst
        = (ρ_i / ‖y.fst‖) • y.fst - (1 : ℝ) • y.fst := by simp [z]
      _ = (ρ_i / ‖y.fst‖ - 1) • y.fst := (sub_smul _ _ _).symm
      _ = (-(s_out / ‖y.fst‖)) • y.fst := by rw [hcoef]
  have hz_norm : ‖z.fst‖ = ρ_i := by
    simp only [z, mkSpacetime_fst, norm_smul,
      Real.norm_of_nonneg (div_nonneg hρ_i.le hy_norm_pos.le),
      div_mul_cancel₀ _ hy_norm_pos.ne']
  have hz_t1 : t_i ≤ z.snd := by simp [z]; linarith
  have hz_t2 : z.snd ≤ T - t_i := by simp [z, s_out]; linarith
  have hz_cl_obs : z ∈ closure (innerObsCylinder T t_i ρ_i) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨θ, hθ_pos, hθ_lt_one, hwt1, hwt2, hdist⟩ :=
      exists_inward_shrink hT z hz_t1 hz_t2 hε
    let w : Spacetime3 := (1 - θ) • z + θ • mkSpacetime (T / 2) 0
    have hw_snd : w.snd = (1 - θ) * z.snd + θ * (T / 2) := by simp [w]
    have hw_norm : ‖w.fst‖ = (1 - θ) * ρ_i := by
      have hfst : w.fst = (1 - θ) • z.fst := by simp [w]
      rw [hfst, norm_smul, Real.norm_of_nonneg (by linarith), hz_norm]
    refine ⟨w, ⟨?_, ?_, ?_⟩, hdist⟩
    · rw [hw_snd]; exact hwt1
    · rw [hw_snd]; exact hwt2
    · rw [hw_norm]; nlinarith
  have hz_cl_diam : z ∈ closure (innerCausalDiamond T t_i ρ_i) :=
    closure_mono (innerObsCylinder_subset_innerCausalDiamond T t_i ρ_i) hz_cl_obs
  refine ⟨z, hz_cl_obs, hy_cl, hz_cl_diam, ?_, ?_⟩
  · simp [z]; linarith
  · rw [hz_fst_sub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hs_pos.le hy_norm_pos.le), div_mul_cancel₀ _ hy_norm_pos.ne']
    simp [z, s_out]

end LightlikeAndBrokenRays

/-! ### 3. Truncated light-ray integral transform and interval splitting -/

section TruncatedRayIntegral

/-- The truncated light-ray integral transform
`I_f(y, z) = ∫ s in 0..(z.snd - y.snd), f (lightlikeSegment y z s)` along the affine segment from
`y` to `z`. -/
def truncatedRayIntegral (f : Spacetime3 → ℝ) (y z : Spacetime3) : ℝ :=
  ∫ s in (0 : ℝ)..(z.snd - y.snd), f (lightlikeSegment y z s)

/-- Definitional unfolding of `TauCeti.truncatedRayIntegral`. -/
theorem truncatedRayIntegral_def (f : Spacetime3 → ℝ) (y z : Spacetime3) :
    truncatedRayIntegral f y z =
      ∫ s in (0 : ℝ)..(z.snd - y.snd), f (lightlikeSegment y z s) := (rfl)

@[simp, grind =]
theorem truncatedRayIntegral_self (f : Spacetime3 → ℝ) (y : Spacetime3) :
    truncatedRayIntegral f y y = 0 := by
  rw [truncatedRayIntegral_def]
  simp

@[simp, grind =]
theorem truncatedRayIntegral_zero (y z : Spacetime3) :
    truncatedRayIntegral (0 : Spacetime3 → ℝ) y z = 0 := by
  rw [truncatedRayIntegral_def]
  exact intervalIntegral.integral_zero

/-- Non-degeneracy witness for `truncatedRayIntegral`: on a canonical future-pointing light-like
pair `((0, 0), (1, e₀))`, `truncatedRayIntegral` of the constant function `1` equals `1 ≠ 0`. -/
theorem truncatedRayIntegral_const_one_ne_zero :
    ∃ y z : Spacetime3,
      IsLightlikePair univ y z ∧
        truncatedRayIntegral (fun _ ↦ (1 : ℝ)) y z = 1 ∧
        truncatedRayIntegral (fun _ ↦ (1 : ℝ)) y z ≠ 0 := by
  let y : Spacetime3 := mkSpacetime 0 0
  let z : Spacetime3 := mkSpacetime 1 (EuclideanSpace.single 0 (1 : ℝ))
  have hyz : IsLightlikePair univ y z := by
    refine ⟨trivial, trivial, by simp [y, z], by simp [y, z]⟩
  have hval : truncatedRayIntegral (fun _ ↦ (1 : ℝ)) y z = 1 := by
    rw [truncatedRayIntegral_def, mkSpacetime_snd, mkSpacetime_snd, sub_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact ⟨y, z, hyz, hval, by rw [hval]; exact one_ne_zero⟩

/-- Negation linearity of `truncatedRayIntegral`. -/
theorem truncatedRayIntegral_neg (f : Spacetime3 → ℝ) (y z : Spacetime3) :
    truncatedRayIntegral (-f) y z = -truncatedRayIntegral f y z := by
  simp [truncatedRayIntegral, intervalIntegral.integral_neg]

/-- Scalar multiplication linearity of `truncatedRayIntegral`. -/
theorem truncatedRayIntegral_smul (c : ℝ) (f : Spacetime3 → ℝ) (y z : Spacetime3) :
    truncatedRayIntegral (c • f) y z = c * truncatedRayIntegral f y z := by
  simp [truncatedRayIntegral, Pi.smul_apply, intervalIntegral.integral_const_mul]

private lemma continuous_lightlikeSegment (y z : Spacetime3) :
    Continuous (lightlikeSegment y z) := by
  by_cases h : z.snd = y.snd
  · have heq : lightlikeSegment y z = fun _ ↦ y := by
      ext s
      simp [lightlikeSegment, h]
    rw [heq]
    exact continuous_const
  · have heq : lightlikeSegment y z = fun s ↦ y + (s / (z.snd - y.snd)) • (z - y) := by
      ext s
      simp [lightlikeSegment, h]
    rw [heq]
    exact continuous_const.add ((continuous_id.div_const _).smul continuous_const)

private lemma intervalIntegrable_comp_lightlikeSegment {K : Set Spacetime3} {f : Spacetime3 → ℝ}
    (hf : ContinuousOn f K) {y z : Spacetime3} {a b : ℝ}
    (hseg : ∀ s ∈ Set.uIcc a b, lightlikeSegment y z s ∈ K) :
    IntervalIntegrable (fun s ↦ f (lightlikeSegment y z s)) volume a b :=
  (hf.comp (continuous_lightlikeSegment y z).continuousOn hseg).intervalIntegrable

/-- Addition linearity of `truncatedRayIntegral` for functions continuous on a domain `K`
containing the affine segment between `y` and `z`. -/
theorem truncatedRayIntegral_add {K : Set Spacetime3} {f g : Spacetime3 → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) {y z : Spacetime3}
    (hseg : ∀ s ∈ Set.uIcc (0 : ℝ) (z.snd - y.snd), lightlikeSegment y z s ∈ K) :
    truncatedRayIntegral (f + g) y z =
      truncatedRayIntegral f y z + truncatedRayIntegral g y z :=
  intervalIntegral.integral_add
    (intervalIntegrable_comp_lightlikeSegment hf hseg)
    (intervalIntegrable_comp_lightlikeSegment hg hseg)

/-- Subtraction linearity of `truncatedRayIntegral` for functions continuous on a domain `K`
containing the affine segment between `y` and `z`. -/
theorem truncatedRayIntegral_sub {K : Set Spacetime3} {f g : Spacetime3 → ℝ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) {y z : Spacetime3}
    (hseg : ∀ s ∈ Set.uIcc (0 : ℝ) (z.snd - y.snd), lightlikeSegment y z s ∈ K) :
    truncatedRayIntegral (f - g) y z =
      truncatedRayIntegral f y z - truncatedRayIntegral g y z :=
  intervalIntegral.integral_sub
    (intervalIntegrable_comp_lightlikeSegment hf hseg)
    (intervalIntegrable_comp_lightlikeSegment hg hseg)

/-- Algebraic decomposition `h(y) I_V(y, z) - h̃(y) I_{Ṽ}(y, z) = h(y) I_{V - Ṽ}(y, z) +
(h(y) - h̃(y)) I_{Ṽ}(y, z)` for continuous potentials `V, Ṽ` on `K`. -/
theorem mul_truncatedRayIntegral_sub_eq {K : Set Spacetime3}
    {V Vtilde : Spacetime3 → ℝ} (hV : ContinuousOn V K) (hVt : ContinuousOn Vtilde K)
    (hy_val htilde_val : ℝ) {y z : Spacetime3}
    (hseg : ∀ s ∈ Set.uIcc (0 : ℝ) (z.snd - y.snd), lightlikeSegment y z s ∈ K) :
    hy_val * truncatedRayIntegral V y z - htilde_val * truncatedRayIntegral Vtilde y z =
      hy_val * truncatedRayIntegral (V - Vtilde) y z +
        (hy_val - htilde_val) * truncatedRayIntegral Vtilde y z := by
  rw [truncatedRayIntegral_sub hV hVt hseg]
  ring

/-- Uniform bound `|I_f(y, z)| ≤ B * (z_t - y_t)` when `y_t ≤ z_t` and `|f| ≤ B` along the
segment. -/
theorem abs_truncatedRayIntegral_le_mul_time {K : Set Spacetime3} {f : Spacetime3 → ℝ}
    (hf : ContinuousOn f K) {y z : Spacetime3} (hle : y.snd ≤ z.snd)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) (z.snd - y.snd), lightlikeSegment y z s ∈ K)
    {B : ℝ} (hB : ∀ p ∈ K, |f p| ≤ B) :
    |truncatedRayIntegral f y z| ≤ B * (z.snd - y.snd) := by
  have hlen : 0 ≤ z.snd - y.snd := sub_nonneg.mpr hle
  have huIcc : Set.uIcc (0 : ℝ) (z.snd - y.snd) = Set.Icc 0 (z.snd - y.snd) :=
    Set.uIcc_of_le hlen
  have hint : IntervalIntegrable (fun s ↦ f (lightlikeSegment y z s)) volume 0 (z.snd - y.snd) :=
    intervalIntegrable_comp_lightlikeSegment hf (huIcc.symm ▸ hseg)
  rw [truncatedRayIntegral_def, ← Real.norm_eq_abs]
  calc
    ‖∫ s in (0 : ℝ)..(z.snd - y.snd), f (lightlikeSegment y z s)‖
      ≤ ∫ s in (0 : ℝ)..(z.snd - y.snd), ‖f (lightlikeSegment y z s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hlen
    _ ≤ ∫ _ in (0 : ℝ)..(z.snd - y.snd), B := by
        refine intervalIntegral.integral_mono_on hlen hint.norm intervalIntegrable_const ?_
        intro s hs
        rw [Real.norm_eq_abs]
        exact hB _ (hseg s hs)
    _ = B * (z.snd - y.snd) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

/-- Horizon-uniform bound `|I_f(y, z)| ≤ T * B` on any closed causal diamond of temporal duration
at most `T`. -/
theorem abs_truncatedRayIntegral_le {T t_i ρ_i : ℝ}
    (ht_i : 0 ≤ t_i) (ht : 2 * t_i < T) (hρ : 0 < ρ_i)
    {f : Spacetime3 → ℝ}
    (hf : ContinuousOn f (closure (innerCausalDiamond T t_i ρ_i)))
    {y z : Spacetime3}
    (hyz : IsLightlikePair (closure (innerCausalDiamond T t_i ρ_i)) y z)
    {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hB : ∀ p ∈ closure (innerCausalDiamond T t_i ρ_i), |f p| ≤ B) :
    |truncatedRayIntegral f y z| ≤ T * B := by
  have hy_mem := hyz.1
  have hz_mem := hyz.2.1
  rw [closure_innerCausalDiamond_eq ht hρ] at hy_mem hz_mem
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) (z.snd - y.snd),
      lightlikeSegment y z s ∈ closure (innerCausalDiamond T t_i ρ_i) := fun s hs ↦
    lightlikeSegment_mem_closure_innerCausalDiamond ht hρ hyz.1 hyz.2.1
      (hyz.mono (subset_univ _)) hs.1 hs.2
  have h1 := abs_truncatedRayIntegral_le_mul_time hf hyz.2.2.1.le hseg hB
  have hdt : z.snd - y.snd ≤ T := by linarith [hy_mem.1, hz_mem.2.1]
  have h2 : B * (z.snd - y.snd) ≤ B * T := mul_le_mul_of_nonneg_left hdt hB_nonneg
  linarith

/-- Adjacent interval splitting along `lightlikeSegment`: for `s* < z_t - y_t`,
`I_f(y, z) - I_f(y*, z) = ∫ s in 0..s*, f(lightlikeSegment y z s)`. -/
theorem truncatedRayIntegral_split {K : Set Spacetime3} {f : Spacetime3 → ℝ}
    (hf : ContinuousOn f K) {y z : Spacetime3} (hlt : y.snd < z.snd)
    {sStar : ℝ} (hs0 : 0 ≤ sStar) (hs1 : sStar < z.snd - y.snd)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) (z.snd - y.snd), lightlikeSegment y z s ∈ K) :
    truncatedRayIntegral f y z - truncatedRayIntegral f (lightlikeSegment y z sStar) z =
      ∫ s in (0 : ℝ)..sStar, f (lightlikeSegment y z s) := by
  have huIcc_left : Set.uIcc (0 : ℝ) sStar = Set.Icc 0 sStar := Set.uIcc_of_le hs0
  have huIcc_right : Set.uIcc sStar (z.snd - y.snd) = Set.Icc sStar (z.snd - y.snd) :=
    Set.uIcc_of_le hs1.le
  have hint1 : IntervalIntegrable (fun s ↦ f (lightlikeSegment y z s)) volume 0 sStar :=
    intervalIntegrable_comp_lightlikeSegment hf fun s hs ↦ by
      rw [huIcc_left] at hs
      exact hseg s ⟨hs.1, hs.2.trans hs1.le⟩
  have hint2 : IntervalIntegrable (fun s ↦ f (lightlikeSegment y z s)) volume sStar
      (z.snd - y.snd) :=
    intervalIntegrable_comp_lightlikeSegment hf fun s hs ↦ by
      rw [huIcc_right] at hs
      exact hseg s ⟨hs0.trans hs.1, hs.2⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have htail : truncatedRayIntegral f (lightlikeSegment y z sStar) z =
      ∫ s in sStar..(z.snd - y.snd), f (lightlikeSegment y z s) := by
    rw [truncatedRayIntegral_def, lightlikeSegment_snd hlt]
    have hsub : z.snd - (y.snd + sStar) = z.snd - y.snd - sStar := by ring
    rw [hsub]
    have hshift : (fun u ↦ f (lightlikeSegment (lightlikeSegment y z sStar) z u)) =
        fun u ↦ f (lightlikeSegment y z (u + sStar)) := by
      ext u
      rw [add_comm u sStar, ← lightlikeSegment_shift hlt hs1 u]
    rw [hshift,
      intervalIntegral.integral_comp_add_right (fun s ↦ f (lightlikeSegment y z s)) sStar,
      zero_add, sub_add_cancel]
  rw [truncatedRayIntegral_def, htail, ← hadj]
  ring

/-- Endpoint-inclusive splitting: for any `s* ∈ [0, z_t - y_t]`,
`I_f(y, z) - I_f(y*, z) = ∫ s in 0..s*, f(lightlikeSegment y z s)`. -/
theorem truncatedRayIntegral_split_endpoint {K : Set Spacetime3} {f : Spacetime3 → ℝ}
    (hf : ContinuousOn f K) {y z : Spacetime3} (hlt : y.snd < z.snd)
    {sStar : ℝ} (hs0 : 0 ≤ sStar) (hs1 : sStar ≤ z.snd - y.snd)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) (z.snd - y.snd), lightlikeSegment y z s ∈ K) :
    truncatedRayIntegral f y z - truncatedRayIntegral f (lightlikeSegment y z sStar) z =
      ∫ s in (0 : ℝ)..sStar, f (lightlikeSegment y z s) := by
  rcases lt_or_eq_of_le hs1 with hs_lt | rfl
  · exact truncatedRayIntegral_split hf hlt hs0 hs_lt hseg
  · rw [lightlikeSegment_endpoint hlt, truncatedRayIntegral_self, sub_zero,
      truncatedRayIntegral_def]

/-- If `f` vanishes identically on `obsCylinder T ρ` and both `y*` and `z` lie in
`obsCylinder T ρ` with `y*_t ≤ z_t`, then `I_f(y*, z) = 0`. -/
theorem truncatedRayIntegral_eq_of_support_outside_obsCylinder {T ρ : ℝ}
    {f : Spacetime3 → ℝ} (hf_obs : ∀ p ∈ obsCylinder T ρ, f p = 0)
    {yStar z : Spacetime3}
    (hy : yStar ∈ obsCylinder T ρ) (hz : z ∈ obsCylinder T ρ)
    (hle : yStar.snd ≤ z.snd) :
    truncatedRayIntegral f yStar z = 0 := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · simp [truncatedRayIntegral, heq]
  · rw [truncatedRayIntegral_def]
    have hpos : 0 < z.snd - yStar.snd := sub_pos.mpr hlt
    have hzero : ∀ s ∈ Set.uIcc (0 : ℝ) (z.snd - yStar.snd),
        f (lightlikeSegment yStar z s) = 0 := by
      rw [Set.uIcc_of_le hpos.le]
      intro s hs
      refine hf_obs _ ?_
      let θ : ℝ := s / (z.snd - yStar.snd)
      have hθ0 : 0 ≤ θ := div_nonneg hs.1 hpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr hs.2
      have hconv : lightlikeSegment yStar z s = (1 - θ) • yStar + θ • z := by
        have hne : z.snd ≠ yStar.snd := hlt.ne'
        simp only [lightlikeSegment_def, hne, ↓reduceIte]
        rw [sub_smul, one_smul, smul_sub]
        dsimp only [θ]
        abel
      rw [hconv]
      exact convex_obsCylinder T ρ hy hz (sub_nonneg.mpr hθ1) hθ0 (by ring)
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

end TruncatedRayIntegral

end TauCeti
